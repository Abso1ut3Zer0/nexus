use crate::WindowedMedian;
use nexus_stats_core::DataError;

/// The Hampel filter: replaces a spike with the median of the recent
/// samples, and leaves every other sample as it was.
///
/// For each sample it takes the median of the window and the window's
/// MAD, the median distance from that median. A sample further from the
/// median than `threshold` scaled MADs is an outlier:
///
/// ```text
/// sigma   = 1.4826 MAD
/// outlier = |sample - median| > threshold sigma
/// ```
///
/// An outlier is reported as the window median. Any other sample is
/// reported unchanged. One spike can shift the median and the MAD by a
/// rank at most, however large it is, so the spike is judged against a
/// yardstick it has hardly bent. `1.4826` makes the MAD read as a
/// standard deviation on normal data, and a threshold of 3 is Pearson's
/// three-sigma rule. See Hampel (1974), and the
/// [median absolute deviation](https://en.wikipedia.org/wiki/Median_absolute_deviation).
///
/// This is the filter as R's `pracma::hampel`, MATLAB's `hampel` and
/// Julia's `HampelOutliers` have it, with one difference a stream forces.
/// They center the window on the sample and so read ahead. This window
/// is the latest `window_size` samples, the one being judged included.
///
/// # A window that is mostly one value
///
/// When more than half the window holds the same value the MAD is zero,
/// and so is the limit: every sample that differs from the median is an
/// outlier. The filter is then a plain median filter. No reference guards
/// against this, and neither does this type. On data that repeats, such
/// as a quote that sits still, the first moves away from the repeated
/// value are replaced until they are more than half the window.
///
/// # Examples
///
/// ```
/// use nexus_stats_smoothing::{Classification, Hampel};
///
/// let mut filter = Hampel::builder().window_size(5).build().unwrap();
/// for sample in [10.0, 10.2, 9.9, 10.1] {
///     assert!(filter.update(sample).is_none()); // the window is filling
/// }
/// // A spike. The window is 10.0, 10.2, 9.9, 10.1, 40.0, with a median
/// // of 10.1.
/// let spike = filter.update(40.0).unwrap();
/// assert_eq!(spike.class(), Classification::Outlier);
/// assert_eq!(spike.value(), 10.1);
/// assert_eq!(filter.value(), Some(10.1));
/// ```
#[derive(Debug, Clone)]
pub struct Hampel {
    window: WindowedMedian<f64>,
    threshold: f64,
    /// What `update` last reported.
    value: f64,
}

/// Builder for [`Hampel`].
#[derive(Debug, Clone)]
pub struct HampelBuilder {
    window_size: usize,
    threshold: f64,
}

/// What [`Hampel::update`] reports for one sample: the filtered value, and
/// whether the sample was an outlier.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Filtered {
    value: f64,
    class: Classification,
}

/// How [`Hampel`] judged a sample.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Classification {
    /// Within the threshold of the window median.
    Inlier,
    /// Beyond the threshold of the window median.
    Outlier,
}

impl Filtered {
    /// A sample within the threshold, reported as it came.
    #[inline]
    const fn inlier(sample: f64) -> Self {
        Self {
            value: sample,
            class: Classification::Inlier,
        }
    }

    /// A sample beyond the threshold, reported as the window median.
    #[inline]
    const fn outlier(median: f64) -> Self {
        Self {
            value: median,
            class: Classification::Outlier,
        }
    }

    /// The filtered value: the sample itself for an inlier, and the window
    /// median for an outlier. The sample is not kept here. The caller
    /// passed it in and still has it.
    #[inline]
    #[must_use]
    pub const fn value(&self) -> f64 {
        self.value
    }

    /// Whether the sample was an inlier or an outlier.
    #[inline]
    #[must_use]
    pub const fn class(&self) -> Classification {
        self.class
    }

    /// Whether the sample was an outlier, and so replaced by the median.
    #[inline]
    #[must_use]
    pub const fn is_outlier(&self) -> bool {
        matches!(self.class, Classification::Outlier)
    }
}

impl Hampel {
    /// What a MAD is multiplied by to read as a standard deviation on
    /// normal data: `1 / Phi^-1(3/4)`, rounded as R's `pracma`, sktime
    /// and the Python `hampel` package have it.
    const MAD_TO_SIGMA: f64 = 1.4826;

    /// Creates a builder. The window defaults to 7 samples and the
    /// threshold to 3, as in MATLAB's `hampel`.
    #[inline]
    #[must_use]
    pub fn builder() -> HampelBuilder {
        HampelBuilder {
            window_size: 7,
            threshold: 3.0,
        }
    }

    /// Feeds a sample and reports the filtered value, with whether the
    /// sample was an outlier. `None` until the window is full.
    ///
    /// Does not validate `sample`. A NaN does not enter the window or the
    /// count. Once the window is full it is reported back as given, an
    /// inlier, and [`value`](Self::value) is NaN until the next sample.
    /// See [`checked_update`](Self::checked_update).
    #[inline]
    pub fn update(&mut self, sample: f64) -> Option<Filtered> {
        self.window.update(sample);
        if !self.window.is_primed() {
            return None;
        }
        let filtered = self.filter(sample)?;
        self.value = filtered.value;
        Some(filtered)
    }

    /// Checked update. Feeds a sample as [`update`](Self::update) does, or
    /// returns an error and leaves the filter unchanged.
    ///
    /// # Errors
    ///
    /// - [`DataError::NotANumber`] if `sample` is NaN.
    /// - [`DataError::Infinite`] if it is infinite. An infinite sample
    ///   in the window can make its median infinite, and nothing can be
    ///   judged against that.
    #[inline]
    pub fn checked_update(&mut self, sample: f64) -> Result<Option<Filtered>, DataError> {
        nexus_stats_core::math::check_input(sample, f64::MAX)?;
        Ok(self.update(sample))
    }

    /// The filtered value [`update`](Self::update) last reported, or
    /// `None` until the window is full.
    #[inline]
    #[must_use]
    pub fn value(&self) -> Option<f64> {
        self.window.is_primed().then_some(self.value)
    }

    /// The median of the window, or `None` before the first sample.
    #[inline]
    #[must_use]
    pub fn median(&self) -> Option<f64> {
        self.window.median()
    }

    /// The number of samples in a full window.
    #[inline]
    #[must_use]
    pub fn window_size(&self) -> usize {
        self.window.window_size()
    }

    /// How many scaled MADs from the median a sample may be.
    #[inline]
    #[must_use]
    pub fn threshold(&self) -> f64 {
        self.threshold
    }

    /// Samples taken into the window since construction or `reset`. A
    /// NaN is not one.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.window.count()
    }

    /// Whether the window is full.
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.window.is_primed()
    }

    /// Forgets every sample. The settings are kept.
    #[inline]
    pub fn reset(&mut self) {
        self.window.reset();
        self.value = 0.0;
    }

    /// Judges `sample` against the window, which already holds it.
    #[inline]
    fn filter(&self, sample: f64) -> Option<Filtered> {
        let median = self.window.median()?;
        let limit = self.threshold * Self::MAD_TO_SIGMA * self.window.mad()?;
        if (sample - median).abs() > limit {
            return Some(Filtered::outlier(median));
        }
        Some(Filtered::inlier(sample))
    }
}

impl HampelBuilder {
    /// The number of samples in the window, the one being judged
    /// included. At least 3. Default 7.
    ///
    /// The references count `k` neighbors on each side, a window of
    /// `2k + 1`. MATLAB's default `k` of 3 is this 7.
    #[inline]
    #[must_use]
    pub fn window_size(mut self, samples: usize) -> Self {
        self.window_size = samples;
        self
    }

    /// How many scaled MADs from the median a sample may be before it is
    /// an outlier. Not negative. Default 3. At 0 this is a median filter.
    #[inline]
    #[must_use]
    pub fn threshold(mut self, threshold: f64) -> Self {
        self.threshold = threshold;
        self
    }

    /// Builds the filter.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` if the window is under 3 samples, or the
    /// threshold is negative or not finite.
    #[inline]
    pub fn build(self) -> Result<Hampel, nexus_stats_core::ConfigError> {
        use nexus_stats_core::ConfigError::Invalid;

        if self.window_size < 3 {
            return Err(Invalid("Hampel window_size must be at least 3"));
        }
        if !nexus_stats_core::math::nonnegative_finite(self.threshold) {
            return Err(Invalid(
                "Hampel threshold must be finite and not below zero",
            ));
        }
        Ok(Hampel {
            window: WindowedMedian::new(self.window_size)?,
            threshold: self.threshold,
            value: 0.0,
        })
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

    fn filter(window_size: usize, threshold: f64) -> Hampel {
        Hampel::builder()
            .window_size(window_size)
            .threshold(threshold)
            .build()
            .unwrap()
    }

    /// A random walk with three spikes and a flat stretch.
    const INPUT: [f64; 48] = [
        99.76, 99.36, 99.29, 99.41, 99.75, 99.79, 99.62, 99.39, 99.61, 100.1, 106.1, 99.81, 99.53,
        100.01, 100.07, 99.55, 99.52, 99.17, 98.98, 98.84, 98.62, 98.79, 98.77, 93.77, 93.57,
        98.97, 98.47, 98.4, 98.1, 98.05, 97.66, 97.66, 97.66, 97.66, 97.66, 97.66, 97.67, 97.66,
        96.47, 96.13, 96.48, 96.7, 96.1, 96.18, 95.85, 95.86, 95.87, 95.28,
    ];

    /// `(filtered value, outlier)` for a trailing window of 7 and a
    /// threshold of 3, from NumPy's `median` and SciPy 1.18.1's
    /// `median_abs_deviation`: an outlier where
    /// `|x - median| > 3 * 1.4826 * MAD`.
    const EXPECTED: [Option<(f64, bool)>; 48] = [
        None,
        None,
        None,
        None,
        None,
        None,
        Some((99.62, false)),
        Some((99.39, false)),
        Some((99.61, false)),
        Some((100.1, false)),
        Some((99.75, true)),
        Some((99.81, false)),
        Some((99.53, false)),
        Some((100.01, false)),
        Some((100.07, false)),
        Some((99.55, false)),
        Some((99.52, false)),
        Some((99.17, false)),
        Some((98.98, false)),
        Some((98.84, false)),
        Some((98.62, false)),
        Some((98.79, false)),
        Some((98.77, false)),
        Some((98.79, true)),
        Some((98.77, true)),
        Some((98.97, false)),
        Some((98.47, false)),
        Some((98.4, false)),
        Some((98.1, false)),
        Some((98.05, false)),
        Some((97.66, false)),
        Some((97.66, false)),
        Some((97.66, false)),
        Some((97.66, false)),
        Some((97.66, false)),
        Some((97.66, false)),
        Some((97.66, true)),
        Some((97.66, false)),
        Some((97.66, true)),
        Some((97.66, true)),
        Some((97.66, true)),
        Some((96.7, false)),
        Some((96.1, false)),
        Some((96.18, false)),
        Some((95.85, false)),
        Some((95.86, false)),
        Some((95.87, false)),
        Some((95.28, false)),
    ];

    #[test]
    fn it_matches_the_reference_on_every_sample() {
        let mut hampel = filter(7, 3.0);
        for (index, (&sample, want)) in INPUT.iter().zip(EXPECTED).enumerate() {
            let got = hampel
                .update(sample)
                .map(|filtered| (filtered.value(), filtered.is_outlier()));
            assert_eq!(got, want, "sample {index}: {sample}");
            assert_eq!(hampel.value(), want.map(|(value, _)| value));
        }
    }

    #[test]
    fn there_is_no_value_until_the_window_is_full() {
        let mut hampel = filter(5, 3.0);
        assert_eq!(hampel.value(), None);
        for sample in [1.0, 2.0, 3.0, 4.0] {
            assert_eq!(hampel.update(sample), None);
            assert_eq!(hampel.value(), None);
        }
        assert!(!hampel.is_primed());
        assert!(hampel.update(5.0).is_some());
        assert!(hampel.is_primed());
    }

    /// An inlier is reported as it came, and an outlier as the median.
    #[test]
    fn an_outlier_is_reported_as_the_median_and_an_inlier_as_itself() {
        let mut hampel = filter(5, 3.0);
        for sample in [10.0, 10.2, 9.9, 10.1] {
            hampel.update(sample);
        }
        let kept = hampel.update(10.3).unwrap();
        assert_eq!((kept.value(), kept.class()), (10.3, Classification::Inlier));
        assert!(!kept.is_outlier());
        // The window is 10.2, 9.9, 10.1, 10.3, 40.0: a median of 10.2.
        let spike = hampel.update(40.0).unwrap();
        assert_eq!(
            (spike.value(), spike.class()),
            (10.2, Classification::Outlier)
        );
        assert!(spike.is_outlier());
        assert_eq!(hampel.value(), Some(10.2));
        assert_eq!(hampel.median(), Some(10.2));
    }

    /// The raw sample stays in the window: a level shift is an outlier at
    /// first and is accepted once it is most of the window.
    #[test]
    fn the_window_holds_the_raw_samples_so_a_new_level_is_accepted() {
        let mut hampel = filter(5, 3.0);
        for sample in [1.0, 1.1, 0.9, 1.0, 1.1] {
            hampel.update(sample);
        }
        let verdicts: [bool; 5] = core::array::from_fn(|step| {
            hampel
                .update(50.0 + step as f64 * 0.1)
                .unwrap()
                .is_outlier()
        });
        assert_eq!(verdicts, [true, true, false, false, false]);
    }

    /// More than half the window one value: the MAD is zero, so anything
    /// else is an outlier, as in every reference.
    #[test]
    fn a_window_that_is_mostly_one_value_is_a_median_filter() {
        let mut hampel = filter(5, 3.0);
        for _ in 0..5 {
            hampel.update(7.0);
        }
        let moved = hampel.update(7.01).unwrap();
        assert_eq!((moved.value(), moved.is_outlier()), (7.0, true));
        // A sample at the median is kept, since 0 is not above a limit of 0.
        let same = hampel.update(7.0).unwrap();
        assert_eq!((same.value(), same.is_outlier()), (7.0, false));
    }

    /// At a threshold of 0 every sample off the median is replaced.
    #[test]
    fn a_threshold_of_zero_is_a_median_filter() {
        let mut hampel = filter(3, 0.0);
        hampel.update(1.0);
        hampel.update(5.0);
        assert_eq!(hampel.update(2.0).unwrap().value(), 2.0);
        assert_eq!(hampel.update(9.0).unwrap().value(), 5.0);
        assert_eq!(hampel.update(3.0).unwrap().value(), 3.0);
    }

    #[test]
    fn checked_update_refuses_what_is_not_a_finite_number() {
        let mut hampel = filter(3, 3.0);
        for sample in [1.0, 2.0, 3.0] {
            assert!(hampel.checked_update(sample).is_ok());
        }
        let before = (hampel.value(), hampel.median(), hampel.count());
        assert_eq!(hampel.checked_update(f64::NAN), Err(DataError::NotANumber));
        assert_eq!(
            hampel.checked_update(f64::INFINITY),
            Err(DataError::Infinite)
        );
        assert_eq!(
            hampel.checked_update(f64::NEG_INFINITY),
            Err(DataError::Infinite)
        );
        assert_eq!((hampel.value(), hampel.median(), hampel.count()), before);
        let next = hampel.checked_update(2.5).unwrap().unwrap();
        assert_eq!(next.value(), 2.5);
    }

    /// Through plain `update` a NaN stays out of the window and comes
    /// back as given.
    #[test]
    fn update_reports_a_nan_back_and_keeps_it_out_of_the_window() {
        let mut hampel = filter(3, 3.0);
        for sample in [1.0, 2.0, 3.0] {
            hampel.update(sample);
        }
        let reported = hampel.update(f64::NAN).unwrap();
        assert!(reported.value().is_nan() && !reported.is_outlier());
        assert_eq!((hampel.median(), hampel.count()), (Some(2.0), 3));
    }

    /// A NaN while the window fills is dropped, so the window fills one
    /// sample later. After one on a full window the stored value is NaN.
    #[test]
    fn a_nan_is_not_a_sample() {
        let mut hampel = filter(3, 3.0);
        for sample in [1.0, f64::NAN, 2.0] {
            assert_eq!(hampel.update(sample), None);
        }
        assert_eq!(hampel.count(), 2);
        assert!(hampel.update(3.0).is_some());
        hampel.update(f64::NAN);
        assert!(hampel.value().unwrap().is_nan());
        assert_eq!(hampel.update(2.5).unwrap().value(), 2.5);
    }

    /// An even window: the median is the midpoint of the middle two, and
    /// so is the MAD, as in SciPy.
    #[test]
    fn an_even_window_takes_midpoints() {
        let mut hampel = filter(4, 3.0);
        for sample in [1.0, 2.0, 4.0] {
            hampel.update(sample);
        }
        // 1, 2, 4, 30: a median of 3. The deviations 2, 1, 1, 27 have a
        // MAD of 1.5, so the limit is 3 * 1.4826 * 1.5 = 6.67.
        let spike = hampel.update(30.0).unwrap();
        assert_eq!((spike.value(), spike.is_outlier()), (3.0, true));
    }

    /// One infinity among finite samples is an outlier like any other.
    #[test]
    fn update_takes_an_infinity_as_the_arithmetic_gives_it() {
        let mut hampel = filter(5, 3.0);
        for sample in [1.0, 2.0, 3.0, 2.0] {
            hampel.update(sample);
        }
        let reported = hampel.update(f64::INFINITY).unwrap();
        assert_eq!((reported.value(), reported.is_outlier()), (2.0, true));
    }

    #[test]
    fn reset_forgets_the_samples_and_keeps_the_settings() {
        let mut hampel = filter(3, 2.5);
        for sample in [1.0, 2.0, 3.0] {
            hampel.update(sample);
        }
        hampel.reset();
        assert_eq!(
            (hampel.value(), hampel.median(), hampel.count()),
            (None, None, 0)
        );
        assert_eq!((hampel.window_size(), hampel.threshold()), (3, 2.5));
    }

    #[test]
    fn the_builder_checks_its_settings() {
        let build = |window_size, threshold| {
            Hampel::builder()
                .window_size(window_size)
                .threshold(threshold)
                .build()
        };
        assert!(build(3, 0.0).is_ok());
        assert!(build(2, 3.0).is_err());
        for bad in [-0.1, f64::NAN, f64::INFINITY] {
            assert!(build(7, bad).is_err(), "threshold {bad}");
        }
        // The defaults are MATLAB's: 3 neighbors a side, and 3 sigmas.
        let default = Hampel::builder().build().unwrap();
        assert_eq!((default.window_size(), default.threshold()), (7, 3.0));
    }
}
