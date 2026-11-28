use nexus_stats_core::DataError;
use nexus_stats_core::math::MulAdd;
use nexus_stats_core::storage::Ring;

/// Kaufman's adaptive moving average: an average that follows a trend
/// closely and holds still through noise.
///
/// It is an exponential average whose speed is set, sample by sample, by
/// the efficiency ratio of the last `period` price changes: how far the
/// price went over how far it traveled.
///
/// ```text
/// ratio = |price - price `period` ago| / sum of the last `period` |changes|
/// sc    = (ratio (fast - slow) + slow)^2
/// kama  = kama + sc (price - kama)
/// ```
///
/// with `fast = 2 / (fast_span + 1)` and `slow = 2 / (slow_span + 1)`. A
/// clean move has a ratio near 1 and the average follows at the fast
/// speed. Chop that ends where it began has a ratio near 0 and the
/// average all but stops.
///
/// # Where it comes from
///
/// Perry Kaufman's *Smarter Trading* (1995). It is a practitioner's rule
/// and not derived from a model, so nothing here is optimal in any stated
/// sense. For a smoother whose gain comes from a noise model, see
/// `Kalman1d`. This type follows the common form, as TA-Lib has it: a
/// period of `n` is `n` changes over `n + 1` prices.
///
/// Three points the rule leaves open, and what this type does:
///
/// - **A flat window.** With every price the same the ratio is 0 over 0.
///   It is taken as 1: a price that has not moved has no noise in it, so
///   the average goes to it at the fast speed. TA-Lib and Tulip do the
///   same. The `ta` Python library takes 0.
/// - **The first value.** Nothing until `period + 1` prices have arrived.
///   The price that completes the window is the first value, and the
///   smoothing starts from the next. TA-Lib starts one price earlier, so
///   its first few values differ a little.
/// - **The ratio is kept to 1.** It cannot pass 1 but for rounding.
///
/// The window is allocated once, in `build`. An update costs the period:
/// the path is summed afresh each time and so cannot drift.
///
/// # Examples
///
/// ```
/// use nexus_stats_smoothing::Kama;
///
/// let mut kama = Kama::builder().period(3).build().unwrap();
/// for price in [10.0, 11.0, 12.0] {
///     assert_eq!(kama.update(price), None); // three changes are needed
/// }
/// // The fourth price completes the window and is the first value. It
/// // was a clean move: 3 net over a path of 3.
/// let first = kama.update(13.0).unwrap();
/// assert_eq!((first.value, first.efficiency_ratio), (13.0, 1.0));
/// // At a ratio of 1 the next step is the fast one, (2/3)^2 of the gap.
/// let next = kama.update(14.0).unwrap();
/// assert!((next.value - (13.0 + 4.0 / 9.0)).abs() < 1e-12);
/// assert_eq!(kama.reading(), Some(next));
/// ```
#[derive(Clone)]
pub struct Kama {
    /// The last `period + 1` prices.
    prices: Ring<f64>,
    /// What `update` last returned.
    reading: KamaReading,
    speeds: Speeds,
    count: u64,
}

/// A [`Kama`] reading: the average, and the efficiency ratio that set its
/// speed.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct KamaReading {
    /// The average.
    pub value: f64,
    /// How far the price went over how far it traveled across the window,
    /// from 0 to 1.
    ///
    /// | Value | Reads as |
    /// |---|---|
    /// | near 1 | a clean move, all one way. The average follows at the fast speed |
    /// | near 0 | chop that goes nowhere. The average all but stops |
    /// | 1 on a flat window | no movement and so no noise |
    ///
    /// It is a reading in its own right, known as Kaufman's efficiency
    /// ratio: high in a trend and low in a range.
    pub efficiency_ratio: f64,
}

impl KamaReading {
    /// The placeholder before the window is full. Never reported.
    const REST: Self = Self {
        value: 0.0,
        efficiency_ratio: 0.0,
    };
}

/// Builder for [`Kama`].
#[derive(Debug, Clone)]
pub struct KamaBuilder {
    period: Option<usize>,
    fast_span: u64,
    slow_span: u64,
}

impl Kama {
    /// Creates a builder. The spans default to Kaufman's 2 and 30. The
    /// period must be set. His is 10.
    #[inline]
    #[must_use]
    pub fn builder() -> KamaBuilder {
        KamaBuilder {
            period: None,
            fast_span: 2,
            slow_span: 30,
        }
    }

    /// Feeds a price and returns the average with its efficiency ratio,
    /// or `None` until `period + 1` prices have arrived.
    ///
    /// Does not validate `price`. A NaN or an infinity makes the average
    /// NaN, and it stays NaN. The efficiency ratio is a number again once
    /// that price has left the window. See
    /// [`checked_update`](Self::checked_update).
    #[inline]
    pub fn update(&mut self, price: f64) -> Option<KamaReading> {
        self.prices.replace(price);
        self.count += 1;
        let window = self.prices.capacity() as u64;
        if self.count < window {
            return None;
        }
        let efficiency_ratio = self.window_ratio();
        // The price that completes the window is the first value. From
        // the next, each closes part of the gap.
        let value = if self.count == window {
            price
        } else {
            let step = self.speeds.at(efficiency_ratio);
            step.fma(price - self.reading.value, self.reading.value)
        };
        self.reading = KamaReading {
            value,
            efficiency_ratio,
        };
        Some(self.reading)
    }

    /// Checked update. Feeds a price as [`update`](Self::update) does, or
    /// returns an error and leaves the average unchanged.
    ///
    /// # Errors
    ///
    /// - [`DataError::NotANumber`] if `price` is NaN.
    /// - [`DataError::Infinite`] if it is infinite.
    #[inline]
    pub fn checked_update(&mut self, price: f64) -> Result<Option<KamaReading>, DataError> {
        nexus_stats_core::math::check_input(price, f64::MAX)?;
        Ok(self.update(price))
    }

    /// The average and its efficiency ratio as [`update`](Self::update)
    /// last returned them, or `None` until `period + 1` prices have
    /// arrived.
    #[inline]
    #[must_use]
    pub fn reading(&self) -> Option<KamaReading> {
        self.is_primed().then_some(self.reading)
    }

    /// The number of price changes the efficiency ratio is taken over.
    #[inline]
    #[must_use]
    pub fn period(&self) -> usize {
        self.prices.capacity() - 1
    }

    /// Prices taken since construction or `reset`.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Whether `period + 1` prices have arrived.
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.count >= self.prices.capacity() as u64
    }

    /// Forgets every price. The settings are kept.
    #[inline]
    pub fn reset(&mut self) {
        self.prices.clear(0.0);
        self.reading = KamaReading::REST;
        self.count = 0;
    }

    /// The efficiency ratio of a full window: the net move over the path.
    #[inline]
    fn window_ratio(&self) -> f64 {
        let path = self.path();
        // A price that has not moved has no noise in it.
        if path == 0.0 {
            return 1.0;
        }
        at_most_one(self.net_move() / path)
    }

    /// How far the newest price is from the oldest in the window.
    #[inline]
    fn net_move(&self) -> f64 {
        let (Some(oldest), Some(newest)) = (self.prices.oldest(), self.prices.newest()) else {
            return 0.0;
        };
        (newest - oldest).abs()
    }

    /// The sum of the absolute changes across a full window.
    #[inline]
    fn path(&self) -> f64 {
        // PERF: a full ring is two contiguous runs split at `oldest`, so
        // the loops need no modular index and unroll. One term joins them.
        let (prices, oldest) = self.prices.raw();
        // The older prices run from `oldest` to the end of the buffer, and
        // the newer ones follow from its start.
        let (older, newer) = (&prices[oldest..], &prices[..oldest]);
        let mut path = 0.0;
        for pair in older.windows(2) {
            path += (pair[1] - pair[0]).abs();
        }
        if let (Some(last), Some(first)) = (older.last(), newer.first()) {
            path += (first - last).abs();
        }
        for pair in newer.windows(2) {
            path += (pair[1] - pair[0]).abs();
        }
        path
    }
}

impl KamaBuilder {
    /// The number of price changes the efficiency ratio is taken over.
    /// Required, and at least 1. Kaufman's is 10. The window holds one
    /// more price than this.
    #[inline]
    #[must_use]
    pub fn period(mut self, changes: usize) -> Self {
        self.period = Some(changes);
        self
    }

    /// The span of the fastest average, used at a ratio of 1. At least 1.
    /// Default 2.
    #[inline]
    #[must_use]
    pub fn fast_span(mut self, span: u64) -> Self {
        self.fast_span = span;
        self
    }

    /// The span of the slowest average, used at a ratio of 0. Above the
    /// fast span. Default 30.
    #[inline]
    #[must_use]
    pub fn slow_span(mut self, span: u64) -> Self {
        self.slow_span = span;
        self
    }

    /// Builds the average.
    ///
    /// # Errors
    ///
    /// - `Missing` if the period was not set.
    /// - `Invalid` if the period is 0, the fast span is 0, or the slow
    ///   span is not above the fast span.
    #[inline]
    pub fn build(self) -> Result<Kama, nexus_stats_core::ConfigError> {
        use nexus_stats_core::ConfigError::{Invalid, Missing};

        let period = self.period.ok_or(Missing("period"))?;
        if period == 0 {
            return Err(Invalid("Kama period must be at least 1"));
        }
        if self.fast_span == 0 {
            return Err(Invalid("Kama fast_span must be at least 1"));
        }
        if self.slow_span <= self.fast_span {
            return Err(Invalid("Kama slow_span must be above fast_span"));
        }
        let window = period
            .checked_add(1)
            .ok_or(Invalid("Kama period is too large"))?;
        Ok(Kama {
            prices: Ring::new(window, 0.0)?,
            reading: KamaReading::REST,
            speeds: Speeds::between(self.fast_span, self.slow_span),
            count: 0,
        })
    }
}

/// `ratio`, or 1 where rounding has taken it a hair past. A NaN stays a
/// NaN, where `f64::min` would turn it into 1.
#[inline]
fn at_most_one(ratio: f64) -> f64 {
    if ratio > 1.0 {
        return 1.0;
    }
    ratio
}

/// The two speeds the average moves between: the smoothing constants of
/// the slowest average and of the fastest.
#[derive(Debug, Clone, Copy)]
struct Speeds {
    slow: f64,
    /// `fast - slow`.
    range: f64,
}

impl Speeds {
    /// The speeds of averages with these spans: `2 / (span + 1)` each.
    fn between(fast_span: u64, slow_span: u64) -> Self {
        use nexus_stats_core::math::alpha_from_span;

        let slow = alpha_from_span(slow_span);
        Self {
            slow,
            range: alpha_from_span(fast_span) - slow,
        }
    }

    /// The share of the gap to the price that one update closes at this
    /// efficiency ratio: `(ratio (fast - slow) + slow)^2`.
    #[inline]
    fn at(self, ratio: f64) -> f64 {
        let blended = ratio.fma(self.range, self.slow);
        blended * blended
    }
}

impl core::fmt::Debug for Kama {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Kama")
            .field("period", &self.period())
            .field("count", &self.count)
            .field("reading", &self.reading())
            .finish()
    }
}

#[cfg(test)]
#[allow(
    clippy::unreadable_literal,
    clippy::excessive_precision,
    clippy::suboptimal_flops
)]
mod tests {
    use super::*;

    fn kama(period: usize) -> Kama {
        Kama::builder().period(period).build().unwrap()
    }

    /// A drifting random walk with a flat stretch.
    const INPUT: [f64; 40] = [
        49.96, 49.9, 50.34, 49.92, 50.26, 49.87, 49.79, 49.5, 50.13, 50.41, 51.43, 51.74, 52.13,
        52.51, 52.32, 52.34, 52.93, 52.82, 52.95, 52.99, 53.29, 53.29, 53.29, 53.29, 53.29, 53.29,
        53.29, 53.29, 52.63, 52.17, 52.6, 52.51, 52.17, 51.77, 51.98, 51.61, 51.15, 51.45, 51.02,
        50.94,
    ];

    /// The average for a period of 5 with spans of 2 and 30, from an
    /// independent NumPy implementation of the rule in the type's docs.
    const EXPECTED: [Option<f64>; 40] = [
        None,
        None,
        None,
        None,
        None,
        Some(49.87),
        Some(49.8691317432223),
        Some(49.81087012823825),
        Some(49.81691329511981),
        Some(49.82525584094629),
        Some(50.184179325859766),
        Some(50.6189434539195),
        Some(51.29052414106639),
        Some(51.83251341170355),
        Some(51.98909487607178),
        Some(52.07310286623777),
        Some(52.30563133428622),
        Some(52.38250731608619),
        Some(52.44035450704812),
        Some(52.587735369680175),
        Some(52.802837483084),
        Some(52.89640970147518),
        Some(53.07133872304176),
        Some(53.16852151280098),
        Some(53.2225119515561),
        Some(53.25250663975339),
        Some(53.26917035541855),
        Some(53.27842797523253),
        Some(52.990237764018076),
        Some(52.62568764667671),
        Some(52.62284651681375),
        Some(52.60895125370075),
        Some(52.5369072779991),
        Some(52.43440469812085),
        Some(52.42519749088874),
        Some(52.231617516450136),
        Some(51.93396645216891),
        Some(51.886345936799245),
        Some(51.79781794746561),
        Some(51.626902770365355),
    ];

    /// The efficiency ratio at each sample, from the same source.
    const RATIO: [Option<f64>; 40] = [
        None,
        None,
        None,
        None,
        None,
        Some(0.05454545454545642),
        Some(0.06586826347305348),
        Some(0.5526315789473721),
        Some(0.12138728323699494),
        Some(0.08982035928143657),
        Some(0.6782608695652192),
        Some(0.7707509881422933),
        Some(1.0),
        Some(1.0),
        Some(0.834061135371181),
        Some(0.7054263565891506),
        Some(0.7579617834394923),
        Some(0.5348837209302341),
        Some(0.42307692307692807),
        Some(0.7528089887640463),
        Some(0.8119658119658121),
        Some(0.6206896551724146),
        Some(1.0),
        Some(1.0),
        Some(1.0),
        Some(1.0),
        Some(1.0),
        Some(1.0),
        Some(1.0),
        Some(1.0),
        Some(0.44516129032258),
        Some(0.4756097560975615),
        Some(0.5656565656565653),
        Some(0.5),
        Some(0.1292517006802761),
        Some(0.7021276595744748),
        Some(0.76404494382023),
        Some(0.4137931034482764),
        Some(0.42372881355932296),
        Some(0.6341463414634112),
    ];

    fn close(got: Option<f64>, want: Option<f64>) -> bool {
        match (got, want) {
            (Some(got), Some(want)) => (got - want).abs() <= 1e-12 * want.abs().max(1.0),
            (None, None) => true,
            _ => false,
        }
    }

    #[test]
    fn it_matches_the_reference_on_every_sample() {
        let mut kama = kama(5);
        for (index, &price) in INPUT.iter().enumerate() {
            let got = kama.update(price);
            let (value, ratio) = (got.map(|r| r.value), got.map(|r| r.efficiency_ratio));
            assert!(close(value, EXPECTED[index]), "value at {index}: {value:?}");
            assert!(close(ratio, RATIO[index]), "ratio at {index}: {ratio:?}");
            assert_eq!(kama.reading(), got);
        }
    }

    /// A period of `n` is `n` changes, so `n + 1` prices.
    #[test]
    fn a_period_counts_changes_not_prices() {
        let mut kama = kama(3);
        for price in [10.0, 11.0, 12.0] {
            assert_eq!(kama.update(price), None);
            assert_eq!(kama.reading(), None);
        }
        assert!(!kama.is_primed());
        assert_eq!(kama.update(13.0).map(|r| r.value), Some(13.0));
        assert!(kama.is_primed());
        assert_eq!((kama.period(), kama.count()), (3, 4));
    }

    /// The price that completes the window is the first value, and the
    /// smoothing starts from the next.
    #[test]
    fn the_first_value_is_the_price_that_completes_the_window() {
        let mut kama = kama(2);
        kama.update(5.0);
        kama.update(9.0);
        assert_eq!(kama.update(6.0).unwrap().value, 6.0);
        // The window is 9, 6, 8: a net move of 1 over a path of 5.
        let slow = 2.0_f64 / 31.0;
        let step = (0.2 * (2.0 / 3.0 - slow) + slow).powi(2);
        let next = kama.update(8.0).unwrap();
        assert_eq!(next.efficiency_ratio, 0.2);
        assert!((next.value - (6.0 + step * 2.0)).abs() < 1e-12);
    }

    #[test]
    fn a_clean_move_is_followed_at_the_fast_speed() {
        let mut kama = kama(4);
        for price in [1.0, 2.0, 3.0, 4.0, 5.0] {
            kama.update(price);
        }
        assert_eq!(kama.reading().unwrap().efficiency_ratio, 1.0);
        let next = kama.update(6.0).unwrap();
        // (2/3)^2 of the gap from 5 to 6.
        assert!((next.value - (5.0 + 4.0 / 9.0)).abs() < 1e-12);
    }

    #[test]
    fn chop_that_goes_nowhere_is_followed_at_the_slow_speed() {
        let mut kama = kama(4);
        for price in [10.0, 12.0, 10.0, 12.0, 10.0] {
            kama.update(price);
        }
        assert_eq!(kama.reading().unwrap().efficiency_ratio, 0.0);
        let next = kama.update(12.0).unwrap();
        // The window is now 12, 10, 12, 10, 12: still no net move.
        assert_eq!(next.efficiency_ratio, 0.0);
        let slow = 2.0_f64 / 31.0;
        assert!((next.value - (10.0 + slow * slow * 2.0)).abs() < 1e-12);
    }

    /// A price that has not moved has no noise in it: a ratio of 1, and
    /// the average goes to it at the fast speed.
    #[test]
    fn a_flat_window_has_a_ratio_of_one() {
        let mut kama = kama(3);
        for price in [10.0, 14.0, 9.0, 13.0, 8.0, 12.0] {
            kama.update(price);
        }
        for _ in 0..3 {
            kama.update(20.0);
        }
        let before = kama.reading().unwrap().value;
        // The window is 20 four times over.
        let after = kama.update(20.0).unwrap();
        assert_eq!(after.efficiency_ratio, 1.0);
        assert!((after.value - (before + (4.0 / 9.0) * (20.0 - before))).abs() < 1e-12);
        // A dozen more and it is there.
        for _ in 0..12 {
            kama.update(20.0);
        }
        assert!((kama.reading().unwrap().value - 20.0).abs() < 1e-2);
    }

    /// The cap takes a ratio a hair past 1 back to 1, and leaves a NaN.
    #[test]
    fn the_cap_holds_the_ratio_at_one_and_lets_a_nan_through() {
        assert_eq!(at_most_one(1.0 + f64::EPSILON), 1.0);
        assert_eq!(at_most_one(1.0), 1.0);
        assert_eq!(at_most_one(0.25), 0.25);
        assert!(at_most_one(f64::NAN).is_nan());
    }

    /// On prices whose changes do not round exactly, the ratio still
    /// stays within 0 and 1.
    #[test]
    fn the_ratio_stays_within_zero_and_one() {
        let mut kama = kama(7);
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        let mut price = 0.1;
        for _ in 0..20_000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            // Mostly one way, by steps that are not exact in binary.
            price += (state % 1_000) as f64 * 1e-7 + 0.1;
            if let Some(reading) = kama.update(price) {
                let ratio = reading.efficiency_ratio;
                assert!((0.0..=1.0).contains(&ratio), "{ratio}");
            }
        }
    }

    /// One price change: the net move is the path, so the ratio is 1.
    #[test]
    fn a_period_of_one_always_has_a_ratio_of_one() {
        let mut kama = kama(1);
        assert_eq!(kama.update(5.0), None);
        for price in [7.0, 3.0, 3.0, 9.5] {
            assert_eq!(kama.update(price).unwrap().efficiency_ratio, 1.0);
        }
    }

    /// An infinity makes the average NaN for good. The ratio is a number
    /// again once the infinity has left the window.
    #[test]
    fn update_takes_an_infinity_as_the_arithmetic_gives_it() {
        let mut kama = kama(2);
        for price in [1.0, 2.0, 3.0, f64::INFINITY] {
            kama.update(price);
        }
        assert!(kama.reading().unwrap().value.is_nan());
        for price in [4.0, 5.0, 6.0] {
            kama.update(price);
        }
        let reading = kama.reading().unwrap();
        assert!(reading.value.is_nan());
        assert_eq!(reading.efficiency_ratio, 1.0);
    }

    #[test]
    fn checked_update_refuses_what_is_not_a_finite_number() {
        let mut kama = kama(2);
        for price in [1.0, 2.0, 3.0] {
            assert!(kama.checked_update(price).is_ok());
        }
        let before = (kama.reading(), kama.count());
        assert_eq!(kama.checked_update(f64::NAN), Err(DataError::NotANumber));
        assert_eq!(kama.checked_update(f64::INFINITY), Err(DataError::Infinite));
        assert_eq!((kama.reading(), kama.count()), before);
        assert!(kama.checked_update(4.0).unwrap().is_some());
    }

    /// Through plain `update` a NaN enters the average and stays in it.
    #[test]
    fn update_takes_a_nan_as_the_arithmetic_gives_it() {
        let mut kama = kama(2);
        for price in [1.0, 2.0, 3.0, f64::NAN] {
            kama.update(price);
        }
        let reading = kama.reading().unwrap();
        assert!(reading.value.is_nan() && reading.efficiency_ratio.is_nan());
    }

    #[test]
    fn reset_forgets_the_prices_and_keeps_the_settings() {
        let mut kama = kama(2);
        for price in [1.0, 2.0, 3.0, 4.0] {
            kama.update(price);
        }
        kama.reset();
        assert_eq!((kama.reading(), kama.count()), (None, 0));
        assert_eq!(kama.period(), 2);
        kama.update(7.0);
        kama.update(8.0);
        assert_eq!(kama.update(9.0).unwrap().value, 9.0);
    }

    #[test]
    fn the_builder_checks_its_settings() {
        use nexus_stats_core::ConfigError::Missing;

        assert_eq!(Kama::builder().build().err(), Some(Missing("period")));
        assert!(Kama::builder().period(0).build().is_err());
        assert!(Kama::builder().period(10).fast_span(0).build().is_err());
        assert!(
            Kama::builder()
                .period(10)
                .fast_span(5)
                .slow_span(5)
                .build()
                .is_err()
        );
        assert!(
            Kama::builder()
                .period(10)
                .fast_span(5)
                .slow_span(4)
                .build()
                .is_err()
        );
        assert!(Kama::builder().period(1).build().is_ok());
    }
}
