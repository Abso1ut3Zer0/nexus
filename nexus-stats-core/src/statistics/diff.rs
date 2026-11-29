use crate::Sample;

/// The change from one sample to the next, `x[n] - x[n-1]`.
///
/// `update` returns `None` for the first sample, which has nothing before
/// it. A NaN sample gives a NaN change for itself and for the sample after
/// it, and nothing is left of it after that. An `i64` change beyond the
/// `i64` range saturates at `i64::MIN` or `i64::MAX`.
///
/// # Examples
///
/// ```
/// use nexus_stats_core::statistics::FirstDiff;
///
/// let mut change = FirstDiff::<f64>::new();
/// assert_eq!(change.update(100.0), None);
/// assert_eq!(change.update(110.0), Some(10.0));
/// assert_eq!(change.update(105.0), Some(-5.0));
/// ```
#[derive(Debug, Clone)]
pub struct FirstDiff<T: Sample> {
    prev: T,
    /// Samples processed; the first one seeds the state.
    count: u64,
}

impl<T: Sample> FirstDiff<T> {
    /// Creates a new differencer.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            prev: T::ZERO,
            count: 0,
        }
    }

    /// Feeds a sample. Returns `x[n] - x[n-1]`, or `None` on the first
    /// sample.
    #[inline]
    pub fn update(&mut self, sample: T) -> Option<T> {
        self.count += 1;
        let prev = core::mem::replace(&mut self.prev, sample);
        if self.count == 1 {
            return None;
        }
        Some(sample.sat_sub(prev))
    }

    /// Samples processed since construction or `reset`.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.count
    }

    /// Whether a difference is available (two samples seen).
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.count >= 2
    }

    /// Resets to the state of a new one.
    #[inline]
    pub fn reset(&mut self) {
        *self = Self::new();
    }
}

impl<T: Sample> Default for FirstDiff<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

/// The change in the change, `x[n] - 2*x[n-1] + x[n-2]`.
///
/// Computed as the difference of the two first differences. `update`
/// returns `None` for the first two samples. A NaN sample gives NaN for
/// itself and for the two samples after it, and nothing is left of it
/// after that. Each `i64` subtraction saturates at the `i64` bounds.
///
/// # Examples
///
/// ```
/// use nexus_stats_core::statistics::SecondDiff;
///
/// // 1, 4, 9, 16: the squares, whose second difference is always 2.
/// let mut curve = SecondDiff::<f64>::new();
/// assert_eq!(curve.update(1.0), None);
/// assert_eq!(curve.update(4.0), None);
/// assert_eq!(curve.update(9.0), Some(2.0));
/// assert_eq!(curve.update(16.0), Some(2.0));
/// ```
#[derive(Debug, Clone)]
pub struct SecondDiff<T: Sample> {
    /// The change from one sample to the next.
    samples: FirstDiff<T>,
    /// The change from one of those changes to the next.
    changes: FirstDiff<T>,
}

impl<T: Sample> SecondDiff<T> {
    /// Creates a new second differencer.
    #[inline]
    #[must_use]
    pub const fn new() -> Self {
        Self {
            samples: FirstDiff::new(),
            changes: FirstDiff::new(),
        }
    }

    /// Feeds a sample. Returns the second difference, or `None` on the
    /// first two samples.
    #[inline]
    pub fn update(&mut self, sample: T) -> Option<T> {
        let change = self.samples.update(sample)?;
        self.changes.update(change)
    }

    /// Samples processed since construction or `reset`.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.samples.count()
    }

    /// Whether a second difference is available (three samples seen).
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.changes.is_primed()
    }

    /// Resets to the state of a new one.
    #[inline]
    pub fn reset(&mut self) {
        *self = Self::new();
    }
}

impl<T: Sample> Default for SecondDiff<T> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i64_differences_saturate_instead_of_overflowing() {
        let mut fd = FirstDiff::<i64>::new();
        assert_eq!(fd.update(i64::MIN), None);
        assert_eq!(fd.update(i64::MAX), Some(i64::MAX));
        assert_eq!(fd.update(i64::MIN), Some(i64::MIN));

        let mut sd = SecondDiff::<i64>::new();
        assert_eq!(sd.update(i64::MAX), None);
        assert_eq!(sd.update(i64::MIN), None);
        assert_eq!(sd.update(i64::MAX), Some(i64::MAX));
        assert_eq!(sd.count(), 3);
    }

    #[test]
    #[allow(clippy::float_cmp)]
    fn second_diff_is_the_difference_of_first_differences() {
        // 1, 4, 9, 16, 30: first differences 3, 5, 7, 14; second 2, 2, 7.
        let mut sd = SecondDiff::<f64>::new();
        let out: Vec<_> = [1.0, 4.0, 9.0, 16.0, 30.0]
            .into_iter()
            .map(|x| sd.update(x))
            .collect();
        assert_eq!(out, [None, None, Some(2.0), Some(2.0), Some(7.0)]);
    }

    // First diff
    #[test]
    fn first_diff_none_on_first() {
        let mut fd = FirstDiff::<f64>::new();
        assert!(fd.update(100.0).is_none());
    }

    #[test]
    #[allow(clippy::float_cmp)]
    fn first_diff_computes() {
        let mut fd = FirstDiff::<f64>::new();
        let _ = fd.update(100.0);
        assert_eq!(fd.update(110.0), Some(10.0));
        assert_eq!(fd.update(105.0), Some(-5.0));
    }

    #[test]
    fn first_diff_i64() {
        let mut fd = FirstDiff::<i64>::new();
        let _ = fd.update(100);
        assert_eq!(fd.update(130), Some(30));
    }

    #[test]
    fn first_diff_reset() {
        let mut fd = FirstDiff::<f64>::new();
        let _ = fd.update(100.0);
        fd.reset();
        assert!(fd.update(50.0).is_none()); // re-initialized
    }

    // Second diff
    #[test]
    fn second_diff_none_until_third() {
        let mut sd = SecondDiff::<f64>::new();
        assert!(sd.update(1.0).is_none());
        assert!(sd.update(2.0).is_none());
        assert!(sd.update(3.0).is_some());
    }

    #[test]
    #[allow(clippy::float_cmp)]
    fn second_diff_linear_is_zero() {
        let mut sd = SecondDiff::<f64>::new();
        let _ = sd.update(10.0);
        let _ = sd.update(20.0);
        // Linear: 10, 20, 30 → second diff = 30 - 2*20 + 10 = 0
        assert_eq!(sd.update(30.0), Some(0.0));
    }

    #[test]
    #[allow(clippy::float_cmp)]
    fn second_diff_quadratic() {
        let mut sd = SecondDiff::<f64>::new();
        // x^2: 1, 4, 9 → 9 - 2*4 + 1 = 2
        let _ = sd.update(1.0);
        let _ = sd.update(4.0);
        assert_eq!(sd.update(9.0), Some(2.0));
    }

    #[test]
    fn second_diff_i64() {
        let mut sd = SecondDiff::<i64>::new();
        let _ = sd.update(10);
        let _ = sd.update(20);
        assert_eq!(sd.update(30), Some(0)); // linear
        assert_eq!(sd.update(50), Some(10)); // acceleration
    }

    #[test]
    fn second_diff_reset() {
        let mut sd = SecondDiff::<f64>::new();
        let _ = sd.update(1.0);
        let _ = sd.update(2.0);
        sd.reset();
        assert!(sd.update(5.0).is_none());
    }

    /// A NaN shows in each difference it is part of and in no other.
    #[test]
    fn a_nan_passes_through_and_is_gone() {
        let mut fd = FirstDiff::<f64>::new();
        let out = [1.0, f64::NAN, 3.0, 5.0].map(|x| fd.update(x));
        assert!(out[0].is_none() && out[1].unwrap().is_nan() && out[2].unwrap().is_nan());
        assert_eq!(out[3], Some(2.0));

        let mut sd = SecondDiff::<f64>::new();
        let out = [1.0, 2.0, f64::NAN, 3.0, 5.0, 8.0, 12.0].map(|x| sd.update(x));
        assert!(out[2..5].iter().all(|d| d.unwrap().is_nan()));
        // 3, 5, 8, 12: changes 2, 3, 4.
        assert_eq!(out[5..], [Some(1.0), Some(1.0)]);
    }

    /// An infinite sample is arithmetic like any other.
    #[test]
    fn an_infinite_sample_gives_an_infinite_change() {
        let mut fd = FirstDiff::<f64>::new();
        assert_eq!(fd.update(1.0), None);
        assert_eq!(fd.update(f64::INFINITY), Some(f64::INFINITY));
        assert_eq!(fd.update(1.0), Some(f64::NEG_INFINITY));
        assert_eq!(fd.update(4.0), Some(3.0));
    }

    #[test]
    fn primed_follows_the_samples_seen() {
        let (mut fd, mut sd) = (FirstDiff::<i64>::new(), SecondDiff::<i64>::new());
        for (seen, sample) in [(1, 5), (2, 9), (3, 9)] {
            let _ = (fd.update(sample), sd.update(sample));
            assert_eq!((fd.count(), sd.count()), (seen, seen));
            assert_eq!((fd.is_primed(), sd.is_primed()), (seen >= 2, seen >= 3));
        }
    }
}
