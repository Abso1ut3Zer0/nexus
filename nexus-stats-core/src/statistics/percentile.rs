use crate::math::{MulAdd, POWER_LIMIT, check_input};
use crate::{ConfigError, DataError, Number};

/// An estimate of one percentile of a stream, in fixed memory.
///
/// The P² algorithm of Jain and Chlamtac, "The P² Algorithm for Dynamic
/// Calculation of Quantiles and Histograms Without Storing Observations",
/// Communications of the ACM 28(10), 1985. Five markers follow the
/// minimum, the maximum, the target percentile and the points halfway to
/// it on each side. After each sample, a marker that is a whole position
/// from where it should be moves one position, along a parabola through
/// its neighbors.
///
/// The percentile is given as a fraction: `0.99` for the 99th.
///
/// A sample is any [`Number`]: `f64`, `i64`, `u64` or `i128`. The estimate
/// is an `f64` for all of them: a marker sits between samples, so the
/// estimate from whole numbers is not one. An integer above 2^53 in
/// magnitude is rounded on the way in.
///
/// # Examples
///
/// ```
/// use nexus_stats_core::statistics::Percentile;
///
/// // The 99th percentile of latencies in nanoseconds.
/// let mut p99 = Percentile::new(0.99).unwrap();
/// for latency in 1..=10_000_i64 {
///     p99.update(latency);
/// }
/// let estimate = p99.percentile().unwrap();
/// assert!((estimate - 9_900.0).abs() < 100.0);
/// ```
#[derive(Debug, Clone)]
pub struct Percentile {
    /// What each marker estimates: the value at its position.
    heights: [f64; 5],
    /// Where each marker is: how many samples are at or below it. An
    /// `f64` for the interpolation.
    positions: [f64; 5],
    /// Where each marker should be.
    desired: [f64; 5],
    /// How far `desired` moves for each sample.
    steps: [f64; 5],
    /// The target percentile, as a fraction in (0, 1).
    p: f64,
    min_samples: u64,
    count: u64,
}

impl Percentile {
    /// An estimator of the percentile `p`, given as a fraction: `0.99`
    /// for the 99th.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` unless `p` is more than 0 and less than 1.
    #[inline]
    pub fn new(p: f64) -> Result<Self, ConfigError> {
        let inside = p > 0.0 && p < 1.0;
        if !inside {
            return Err(ConfigError::Invalid(
                "percentile must be in (0, 1) exclusive",
            ));
        }
        Ok(Self {
            heights: [0.0; 5],
            positions: [0.0; 5],
            desired: [0.0; 5],
            steps: [0.0, p / 2.0, p, f64::midpoint(1.0, p), 1.0],
            p,
            min_samples: samples_to_prime(p),
            count: 0,
        })
    }

    /// Adds a sample: an `f64`, `i64`, `u64` or `i128`.
    ///
    /// The method is generic, not the type, as `Path::join` is: the
    /// estimate is an `f64` whichever goes in. An integer is converted as
    /// `sample as f64` would, so one above 2^53 in magnitude is rounded to
    /// the nearest `f64`.
    ///
    /// A NaN or an infinity can stay in a marker and spoil the estimate
    /// from then on. [`checked_update`](Self::checked_update) refuses
    /// them.
    #[inline]
    pub fn update<T: Number>(&mut self, sample: T) {
        let sample = sample.to_f64();
        self.count += 1;
        if self.count <= 5 {
            self.seed(sample);
            return;
        }

        // The markers above the sample are one further along.
        let cell = self.place(sample);
        for position in &mut self.positions[cell + 1..] {
            *position += 1.0;
        }
        for (desired, step) in self.desired.iter_mut().zip(self.steps) {
            *desired += step;
        }
        for marker in 1..4 {
            self.adjust(marker);
        }
    }

    /// [`update`](Self::update), refusing a sample that would spoil the
    /// estimate.
    ///
    /// # Errors
    ///
    /// `DataError::NotANumber` or `Infinite` for such a sample, and
    /// `OutOfRange` for one larger in magnitude than `1e240`, where the
    /// difference of two markers times a position could overflow. The
    /// type is unchanged. An integer is never refused.
    #[inline]
    pub fn checked_update<T: Number>(&mut self, sample: T) -> Result<(), DataError> {
        check_input(sample.to_f64(), POWER_LIMIT)?;
        self.update(sample);
        Ok(())
    }

    /// The estimate, or `None` until [`min_samples`](Self::min_samples)
    /// have been seen.
    #[inline]
    #[must_use]
    pub fn percentile(&self) -> Option<f64> {
        if !self.is_primed() {
            return None;
        }
        Some(self.heights[2])
    }

    /// The smallest sample seen, or `None` before the first. A NaN among
    /// the first four is passed over.
    #[inline]
    #[must_use]
    pub fn min(&self) -> Option<f64> {
        if self.count >= 5 {
            return Some(self.heights[0]);
        }
        // The first five are held unsorted.
        self.seeds().iter().copied().reduce(f64::min)
    }

    /// The largest sample seen, or `None` before the first. A NaN among
    /// the first four is passed over.
    #[inline]
    #[must_use]
    pub fn max(&self) -> Option<f64> {
        if self.count >= 5 {
            return Some(self.heights[4]);
        }
        self.seeds().iter().copied().reduce(f64::max)
    }

    /// The target percentile, as the fraction given to [`new`](Self::new).
    #[inline]
    #[must_use]
    pub fn target(&self) -> f64 {
        self.p
    }

    /// Samples seen since construction or `reset`.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Whether there is an estimate: [`min_samples`](Self::min_samples)
    /// have been seen.
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.count >= self.min_samples
    }

    /// Samples needed before there is an estimate: `1 / (p (1 - p))`, and
    /// at least 5. That is 5 for the median, 101 for the 99th percentile
    /// and 1001 for the 99.9th, since a percentile far into a tail needs
    /// more samples before any fall beyond it. For a `p` within about
    /// `1e-19` of 0 it is more than can ever be counted.
    #[inline]
    #[must_use]
    pub fn min_samples(&self) -> u64 {
        self.min_samples
    }

    /// Resets to the state of a new one, for the same percentile.
    #[inline]
    pub fn reset(&mut self) {
        self.heights = [0.0; 5];
        self.positions = [0.0; 5];
        self.desired = [0.0; 5];
        self.count = 0;
    }

    /// The samples held before the markers are set: the first four.
    #[inline]
    fn seeds(&self) -> &[f64] {
        &self.heights[..self.count as usize]
    }

    /// Holds one of the first five samples, and sets the markers from
    /// them at the fifth.
    #[inline]
    fn seed(&mut self, sample: f64) {
        self.heights[self.count as usize - 1] = sample;
        if self.count < 5 {
            return;
        }
        self.heights.sort_unstable_by(f64::total_cmp);
        self.positions = [1.0, 2.0, 3.0, 4.0, 5.0];
        let p = self.p;
        self.desired = [
            1.0,
            2.0f64.fma(p, 1.0),
            4.0f64.fma(p, 1.0),
            2.0f64.fma(p, 3.0),
            5.0,
        ];
    }

    /// Which pair of markers `sample` falls between, as the index of the
    /// lower one. A sample beyond an end marker becomes that marker.
    #[inline]
    fn place(&mut self, sample: f64) -> usize {
        let heights = &mut self.heights;
        if sample < heights[0] {
            heights[0] = sample;
            return 0;
        }
        if sample < heights[1] {
            return 0;
        }
        if sample < heights[2] {
            return 1;
        }
        if sample < heights[3] {
            return 2;
        }
        if sample <= heights[4] {
            return 3;
        }
        heights[4] = sample;
        3
    }

    /// Moves a middle marker one position toward where it should be, if
    /// it is a whole position off and has room to move.
    #[inline]
    fn adjust(&mut self, marker: usize) {
        let positions = &self.positions;
        let off = self.desired[marker] - positions[marker];
        let room_above = positions[marker + 1] - positions[marker] > 1.0;
        let room_below = positions[marker - 1] - positions[marker] < -1.0;
        let moves = (off >= 1.0 && room_above) || (off <= -1.0 && room_below);
        if !moves {
            return;
        }
        let direction = if off > 0.0 { 1.0 } else { -1.0 };

        // The parabola, unless it would pass a neighbor.
        let height = self.parabolic(marker, direction);
        let between = self.heights[marker - 1] < height && height < self.heights[marker + 1];
        self.heights[marker] = if between {
            height
        } else {
            self.linear(marker, direction)
        };
        self.positions[marker] += direction;
    }

    /// The marker's height one position along, on the parabola through
    /// it and its two neighbors: the paper's P² formula.
    #[inline]
    fn parabolic(&self, i: usize, d: f64) -> f64 {
        let ni = self.positions[i];
        let nim1 = self.positions[i - 1];
        let nip1 = self.positions[i + 1];
        let qi = self.heights[i];
        let qim1 = self.heights[i - 1];
        let qip1 = self.heights[i + 1];

        let term1 = (ni - nim1 + d) * (qip1 - qi) / (nip1 - ni);
        let term2 = (nip1 - ni - d) * (qi - qim1) / (ni - nim1);
        (d / (nip1 - nim1)).fma(term1 + term2, qi)
    }

    /// The same on the straight line to the neighbor in that direction.
    #[inline]
    fn linear(&self, i: usize, d: f64) -> f64 {
        let j = if d > 0.0 { i + 1 } else { i - 1 };
        self.heights[i]
            + d * (self.heights[j] - self.heights[i]) / (self.positions[j] - self.positions[i])
    }
}

/// How many samples before a percentile has an estimate: `1 / (p (1 - p))`,
/// and at least the five that set the markers.
fn samples_to_prime(p: f64) -> u64 {
    ((1.0 / (p * (1.0 - p))) as u64).max(5)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn p50_converges_to_median() {
        let mut p = Percentile::new(0.50).unwrap();
        for i in 1..=1000u64 {
            p.update(i as f64);
        }
        let est = p.percentile().unwrap();
        assert!((est - 500.0).abs() < 50.0, "p50 = {est}, expected ~500");
    }

    #[test]
    fn p99_converges() {
        let mut p = Percentile::new(0.99).unwrap();
        for i in 1..=10000u64 {
            p.update(i as f64);
        }
        let est = p.percentile().unwrap();
        assert!((est - 9900.0).abs() < 200.0, "p99 = {est}, expected ~9900");
    }

    #[test]
    fn not_primed_until_5_observations() {
        let mut p = Percentile::new(0.50).unwrap();
        for i in 0..4 {
            p.update(i as f64);
            assert!(p.percentile().is_none());
        }
        p.update(4.0);
        assert!(p.percentile().is_some());
    }

    #[test]
    #[allow(clippy::float_cmp)]
    fn tracks_min_max() {
        let mut p = Percentile::new(0.50).unwrap();
        for v in [5.0, 1.0, 9.0, 3.0, 7.0] {
            p.update(v);
        }
        assert_eq!(p.min(), Some(1.0));
        assert_eq!(p.max(), Some(9.0));
    }

    #[test]
    fn reset_clears_state() {
        let mut p = Percentile::new(0.50).unwrap();
        for i in 0..100 {
            p.update(i as f64);
        }
        p.reset();
        assert_eq!(p.count(), 0);
        assert!(p.percentile().is_none());
        assert!((p.target() - 0.50).abs() < f64::EPSILON);
    }

    #[test]
    #[allow(clippy::float_cmp)]
    fn constant_input() {
        let mut p = Percentile::new(0.50).unwrap();
        for _ in 0..100 {
            p.update(42.0);
        }
        assert_eq!(p.percentile(), Some(42.0));
    }

    #[test]
    fn rejects_invalid_percentile() {
        assert!(Percentile::new(0.0).is_err());
        assert!(Percentile::new(1.0).is_err());
        assert!(Percentile::new(-0.5).is_err());
        assert!(Percentile::new(1.5).is_err());
    }

    #[test]
    fn p90_reasonable() {
        let mut p = Percentile::new(0.90).unwrap();
        for i in 1..=1000u64 {
            p.update(i as f64);
        }
        let est = p.percentile().unwrap();
        assert!((est - 900.0).abs() < 50.0, "p90 = {est}, expected ~900");
    }

    #[test]
    fn skewed_distribution() {
        let mut p = Percentile::new(0.99).unwrap();
        for i in 0..10000u64 {
            if i % 100 == 99 {
                p.update(1000.0);
            } else {
                p.update(10.0);
            }
        }
        let est = p.percentile().unwrap();
        assert!(est < 500.0, "p99 = {est}, expected well below 1000");
    }

    /// Whole-number samples give the estimate their `f64` values would.
    #[test]
    fn an_integer_sample_is_its_float_value() {
        let (mut whole, mut float) = (Percentile::new(0.9).unwrap(), Percentile::new(0.9).unwrap());
        let mut state = 7_i64;
        for _ in 0..5_000 {
            state = (state * 48_271) % 2_147_483_647;
            whole.update(state % 10_000);
            float.update((state % 10_000) as f64);
        }
        assert_eq!(whole.percentile(), float.percentile());
        assert_eq!((whole.min(), whole.max()), (float.min(), float.max()));
    }

    /// Each kind of number goes in as the same `f64`.
    #[test]
    fn every_sample_type_gives_the_same_estimate() {
        let mut estimates = [0.0; 4];
        for (kind, estimate) in estimates.iter_mut().enumerate() {
            let mut p = Percentile::new(0.75).unwrap();
            for i in 0..2_000_u64 {
                let sample = (i * 7_919) % 1_009;
                match kind {
                    0 => p.update(sample),
                    1 => p.update(sample as i64),
                    2 => p.update(i128::from(sample)),
                    _ => p.update(sample as f64),
                }
            }
            *estimate = p.percentile().unwrap();
        }
        assert!(estimates.iter().all(|&e| e == estimates[0]));
    }

    #[test]
    fn checked_update_refuses_what_would_spoil_the_estimate() {
        let mut p = Percentile::new(0.5).unwrap();
        for i in 0..50 {
            p.update(f64::from(i));
        }
        let before = (p.percentile(), p.min(), p.max(), p.count());
        for (sample, error) in [
            (f64::NAN, DataError::NotANumber),
            (f64::INFINITY, DataError::Infinite),
            (f64::NEG_INFINITY, DataError::Infinite),
            (1e241, DataError::OutOfRange),
            (-1e241, DataError::OutOfRange),
        ] {
            assert_eq!(p.checked_update(sample), Err(error));
            assert_eq!((p.percentile(), p.min(), p.max(), p.count()), before);
        }
        // At the limit, and every integer.
        assert_eq!(p.checked_update(1e240), Ok(()));
        assert_eq!(p.checked_update(i64::MIN), Ok(()));
        assert_eq!(p.checked_update(u64::MAX), Ok(()));
        assert_eq!(p.checked_update(i128::MAX), Ok(()));
        assert_eq!(p.count(), 54);
    }

    /// What `update` does with one, and why there is a checked form: a
    /// NaN takes the top marker, and stays while samples fall below it.
    #[test]
    fn an_unchecked_nan_can_stay_in_a_marker() {
        let mut p = Percentile::new(0.5).unwrap();
        for i in 0..50 {
            p.update(f64::from(i));
        }
        p.update(f64::NAN);
        for i in 0..50 {
            p.update(f64::from(i % 10));
            assert!(p.max().unwrap().is_nan());
        }
    }

    #[test]
    fn a_nan_among_the_first_samples_is_passed_over_by_min_and_max() {
        let mut p = Percentile::new(0.5).unwrap();
        p.update(f64::NAN);
        p.update(1.0);
        p.update(4.0);
        assert_eq!((p.min(), p.max()), (Some(1.0), Some(4.0)));
    }

    #[test]
    fn a_reset_one_is_a_new_one() {
        let (mut reused, mut fresh) =
            (Percentile::new(0.9).unwrap(), Percentile::new(0.9).unwrap());
        for i in 0..500 {
            reused.update(f64::from(i).sin() * 1e3);
        }
        reused.reset();
        assert_eq!(
            (reused.min(), reused.max(), reused.count()),
            (None, None, 0)
        );
        for i in 0..500_i64 {
            reused.update((i * 37) % 101);
            fresh.update((i * 37) % 101);
        }
        assert_eq!(reused.percentile(), fresh.percentile());
        assert_eq!((reused.min(), reused.max()), (fresh.min(), fresh.max()));
    }

    #[test]
    fn min_and_max_before_the_markers_are_set() {
        let mut p = Percentile::new(0.5).unwrap();
        assert_eq!((p.min(), p.max()), (None, None));
        p.update(3.0);
        p.update(-1.0);
        p.update(2.0);
        assert_eq!((p.min(), p.max()), (Some(-1.0), Some(3.0)));
        assert_eq!(p.percentile(), None);
    }

    #[test]
    fn extreme_percentiles_need_more_samples() {
        for (target, samples) in [(0.5, 5), (0.25, 5), (0.99, 101), (0.999, 1_001)] {
            assert_eq!(Percentile::new(target).unwrap().min_samples(), samples);
        }
    }
}
