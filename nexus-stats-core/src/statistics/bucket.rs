//! Buckets: runs of samples, each summarized as it closes.

use crate::math::{MulAdd, positive_finite};
use crate::{ConfigError, DataError, Span, Tick};

/// What a closed [`CountBucket`] or [`TimeBucket`] held.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct BucketSummary {
    sum: f64,
    count: u64,
    first: f64,
    last: f64,
}

impl BucketSummary {
    const EMPTY: Self = Self {
        sum: 0.0,
        count: 0,
        first: 0.0,
        last: 0.0,
    };

    /// The sum of the values.
    #[inline]
    #[must_use]
    pub fn sum(&self) -> f64 {
        self.sum
    }

    /// How many values.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.count
    }

    /// The mean of the values.
    #[inline]
    #[must_use]
    pub fn mean(&self) -> f64 {
        self.sum / self.count as f64
    }

    /// The first value.
    #[inline]
    #[must_use]
    pub fn first(&self) -> f64 {
        self.first
    }

    /// The last value.
    #[inline]
    #[must_use]
    pub fn last(&self) -> f64 {
        self.last
    }

    /// The last value less the first.
    #[inline]
    #[must_use]
    pub fn change(&self) -> f64 {
        self.last - self.first
    }

    #[inline]
    fn record(&mut self, value: f64) {
        if self.count == 0 {
            self.first = value;
        }
        self.last = value;
        self.sum += value;
        self.count += 1;
    }

    /// What is held, or `None` of nothing.
    #[inline]
    fn held(&self) -> Option<Self> {
        if self.count == 0 {
            return None;
        }
        Some(*self)
    }

    /// Takes what is held and leaves nothing.
    #[inline]
    fn take(&mut self) -> Option<Self> {
        let held = self.held();
        *self = Self::EMPTY;
        held
    }
}

/// Closes a bucket at every `size` values.
///
/// # Examples
///
/// ```
/// use nexus_stats_core::statistics::CountBucket;
///
/// let mut buckets = CountBucket::new(3).unwrap();
/// assert!(buckets.update(10.0).is_none());
/// assert!(buckets.update(14.0).is_none());
/// let bucket = buckets.update(12.0).unwrap();
/// assert_eq!((bucket.mean(), bucket.change()), (12.0, 2.0));
/// ```
#[derive(Debug, Clone)]
pub struct CountBucket {
    size: u64,
    open: BucketSummary,
}

impl CountBucket {
    /// A bucket of `size` values.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` if `size` is zero.
    #[inline]
    pub const fn new(size: u64) -> Result<Self, ConfigError> {
        if size == 0 {
            return Err(ConfigError::Invalid("CountBucket size must be at least 1"));
        }
        Ok(Self {
            size,
            open: BucketSummary::EMPTY,
        })
    }

    /// Adds a value. Returns the bucket if this value fills it.
    #[inline]
    pub fn update(&mut self, value: f64) -> Option<BucketSummary> {
        self.open.record(value);
        if self.open.count < self.size {
            return None;
        }
        self.open.take()
    }

    /// The open bucket so far, or `None` if it has no value yet.
    #[inline]
    #[must_use]
    pub fn summary(&self) -> Option<BucketSummary> {
        self.open.held()
    }

    /// Closes the open bucket early and returns it, or `None` if it has no
    /// value yet.
    #[inline]
    pub fn take(&mut self) -> Option<BucketSummary> {
        self.open.take()
    }

    /// How many values fill a bucket.
    #[inline]
    #[must_use]
    pub fn size(&self) -> u64 {
        self.size
    }

    /// Empties the open bucket.
    #[inline]
    pub fn reset(&mut self) {
        self.open = BucketSummary::EMPTY;
    }
}

/// Closes a bucket once `span` has passed since its first value.
///
/// A bucket starts at the time of its first value. A value at `span` or
/// more after that closes the bucket and is the first of the next one. It
/// is not in the bucket it closes. A stretch with no values has no
/// buckets.
///
/// # Examples
///
/// ```
/// use core::time::Duration;
/// use nexus_stats_core::statistics::TimeBucket;
///
/// // Time in nanoseconds.
/// let mut buckets = TimeBucket::<i64>::new(Duration::from_nanos(100)).unwrap();
/// assert!(buckets.update(1_000, 10.0).is_none());
/// assert!(buckets.update(1_060, 14.0).is_none());
/// // 100 after the first: closes that bucket and starts the next.
/// let bucket = buckets.update(1_100, 50.0).unwrap();
/// assert_eq!((bucket.count(), bucket.mean()), (2, 12.0));
/// assert_eq!(buckets.summary().unwrap().first(), 50.0);
/// ```
#[derive(Debug, Clone)]
pub struct TimeBucket<T: Tick> {
    span: T::Span,
    /// When the open bucket started, if it has a value.
    start: Option<T>,
    open: BucketSummary,
}

impl<T: Tick> TimeBucket<T> {
    /// A bucket `span` long.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` unless `span` is more than zero.
    #[inline]
    pub fn new(span: T::Span) -> Result<Self, ConfigError> {
        let positive = span.as_f64() > 0.0;
        if !positive {
            return Err(ConfigError::Invalid("TimeBucket span must be positive"));
        }
        Ok(Self {
            span,
            start: None,
            open: BucketSummary::EMPTY,
        })
    }

    /// Adds a value at `time`. Returns the bucket before it if `time` is
    /// past that bucket's end.
    ///
    /// A time before the bucket's start is in the bucket.
    #[inline]
    pub fn update(&mut self, time: T, value: f64) -> Option<BucketSummary> {
        let closed = self.close_if_past(time);
        if self.start.is_none() {
            self.start = Some(time);
        }
        self.open.record(value);
        closed
    }

    /// The open bucket so far, or `None` if it has no value yet.
    #[inline]
    #[must_use]
    pub fn summary(&self) -> Option<BucketSummary> {
        self.open.held()
    }

    /// Closes the open bucket early and returns it, or `None` if it has no
    /// value yet. The next value starts a bucket at its own time.
    #[inline]
    pub fn take(&mut self) -> Option<BucketSummary> {
        self.start = None;
        self.open.take()
    }

    /// How long a bucket is.
    #[inline]
    #[must_use]
    pub fn span(&self) -> T::Span {
        self.span
    }

    /// Empties the open bucket.
    #[inline]
    pub fn reset(&mut self) {
        let _ = self.take();
    }

    /// Closes the open bucket if `time` is `span` or more after its start.
    #[inline]
    fn close_if_past(&mut self, time: T) -> Option<BucketSummary> {
        let start = self.start?;
        if time.since(start) < self.span {
            return None;
        }
        self.take()
    }
}

/// 2^63: the most buckets one value may close.
const MOST_BUCKETS: f64 = 9_223_372_036_854_775_808.0;

/// What a closed [`WeightBucket`] held.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct WeightBucketSummary {
    weight: f64,
    /// The sum of each value times its weight.
    weighted_sum: f64,
    count: u64,
    first: f64,
    last: f64,
}

impl WeightBucketSummary {
    const EMPTY: Self = Self {
        weight: 0.0,
        weighted_sum: 0.0,
        count: 0,
        first: 0.0,
        last: 0.0,
    };

    /// The weight in the bucket: the threshold, unless it was closed early.
    #[inline]
    #[must_use]
    pub fn weight(&self) -> f64 {
        self.weight
    }

    /// The mean of the values, each by its weight in this bucket. NaN if
    /// the weight is zero.
    #[inline]
    #[must_use]
    pub fn mean(&self) -> f64 {
        self.weighted_sum / self.weight
    }

    /// How many values have weight in this bucket. A value split between
    /// buckets counts in each.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.count
    }

    /// The first value.
    #[inline]
    #[must_use]
    pub fn first(&self) -> f64 {
        self.first
    }

    /// The last value.
    #[inline]
    #[must_use]
    pub fn last(&self) -> f64 {
        self.last
    }

    /// The last value less the first.
    #[inline]
    #[must_use]
    pub fn change(&self) -> f64 {
        self.last - self.first
    }

    /// A bucket of one value and all its weight.
    #[inline]
    fn of(weight: f64, value: f64) -> Self {
        Self {
            weight,
            weighted_sum: weight * value,
            count: 1,
            first: value,
            last: value,
        }
    }

    #[inline]
    fn record(&mut self, weight: f64, value: f64) {
        if self.count == 0 {
            self.first = value;
        }
        self.last = value;
        self.weighted_sum = weight.fma(value, self.weighted_sum);
        self.weight += weight;
        self.count += 1;
    }

    /// What is held, or `None` of nothing.
    #[inline]
    fn held(&self) -> Option<Self> {
        if self.count == 0 {
            return None;
        }
        Some(*self)
    }

    /// Takes what is held and leaves nothing.
    #[inline]
    fn take(&mut self) -> Option<Self> {
        let held = self.held();
        *self = Self::EMPTY;
        held
    }
}

/// Closes a bucket at every `threshold` of weight.
///
/// Each bucket holds exactly the threshold. A value whose weight runs past
/// the end of the open bucket is split: the bucket takes what it has room
/// for and the rest goes on to the next, so one value can close several
/// buckets. [`checked_update`](Self::checked_update) returns them in order.
///
/// # Examples
///
/// ```
/// use nexus_stats_core::statistics::WeightBucket;
///
/// let mut buckets = WeightBucket::new(100.0).unwrap();
/// assert!(buckets.checked_update(75.0, 10.0)?.is_empty());
///
/// // 25 of this fills the bucket, and 25 starts the next.
/// let mut closed = buckets.checked_update(50.0, 20.0)?;
/// assert_eq!(closed.len(), 1);
/// let bucket = closed.next().unwrap();
/// assert_eq!((bucket.weight(), bucket.mean()), (100.0, 12.5));
/// assert!(closed.next().is_none());
/// assert_eq!(buckets.summary().unwrap().weight(), 25.0);
/// # Ok::<(), nexus_stats_core::DataError>(())
/// ```
#[derive(Debug, Clone)]
pub struct WeightBucket {
    threshold: f64,
    /// Holds less than the threshold.
    open: WeightBucketSummary,
}

impl WeightBucket {
    /// A bucket of `threshold` weight.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` unless `threshold` is positive and finite.
    #[inline]
    pub fn new(threshold: f64) -> Result<Self, ConfigError> {
        if !positive_finite(threshold) {
            return Err(ConfigError::Invalid(
                "WeightBucket threshold must be positive and finite",
            ));
        }
        Ok(Self {
            threshold,
            open: WeightBucketSummary::EMPTY,
        })
    }

    /// Adds a value with its weight. Returns the buckets it closes, of
    /// which there are usually none.
    ///
    /// The type is up to date when this returns, whether or not the
    /// buckets are read.
    ///
    /// There is no unchecked `update`. The weight decides how many buckets
    /// close, so a bad one is a loop that does not end, not a wrong number.
    ///
    /// # Errors
    ///
    /// The type is unchanged.
    ///
    /// - `DataError::NotANumber`, `Infinite` or `Negative` for such a
    ///   weight.
    /// - `DataError::OutOfRange` for a weight of more than 2^63 buckets.
    ///   A smaller weight can still close a great many:
    ///   [`ClosedBuckets::len`] says how many before they are read.
    #[inline]
    pub fn checked_update(&mut self, weight: f64, value: f64) -> Result<ClosedBuckets, DataError> {
        // Capped, so that an infinite weight is over it at any threshold.
        let most = (self.threshold * MOST_BUCKETS).min(f64::MAX);
        crate::math::check_input(weight, most)?;
        if weight < 0.0 {
            return Err(DataError::Negative);
        }
        if self.open.weight + weight < self.threshold {
            self.open.record(weight, value);
            return Ok(ClosedBuckets::none());
        }
        Ok(self.fill(weight, value))
    }

    /// The open bucket so far, or `None` if it has no value yet.
    #[inline]
    #[must_use]
    pub fn summary(&self) -> Option<WeightBucketSummary> {
        self.open.held()
    }

    /// Closes the open bucket early and returns it, or `None` if it has no
    /// value yet.
    #[inline]
    pub fn take(&mut self) -> Option<WeightBucketSummary> {
        self.open.take()
    }

    /// The weight that fills a bucket.
    #[inline]
    #[must_use]
    pub fn threshold(&self) -> f64 {
        self.threshold
    }

    /// Empties the open bucket.
    #[inline]
    pub fn reset(&mut self) {
        self.open = WeightBucketSummary::EMPTY;
    }

    /// Fills the open bucket from a value with enough weight to, and
    /// spreads what is over across the buckets after it.
    fn fill(&mut self, weight: f64, value: f64) -> ClosedBuckets {
        let room = self.threshold - self.open.weight;
        self.open.record(room, value);
        // Exactly full, whatever the sum rounded to.
        self.open.weight = self.threshold;
        let first = self.open.take();

        // `%` on floats is exact.
        let over = weight - room;
        let left = over % self.threshold;
        // A whole number but for rounding; the cast drops the half.
        let whole = ((over - left) / self.threshold + 0.5) as u64;
        if left > 0.0 {
            self.open.record(left, value);
        }
        ClosedBuckets {
            first,
            whole,
            threshold: self.threshold,
            value,
        }
    }
}

/// The buckets one [`WeightBucket::checked_update`] closed, in order.
#[derive(Debug, Clone)]
#[must_use = "the closed buckets are lost unless read"]
pub struct ClosedBuckets {
    /// The bucket that was open, now full.
    first: Option<WeightBucketSummary>,
    /// How many more buckets the value fills by itself.
    whole: u64,
    threshold: f64,
    value: f64,
}

impl ClosedBuckets {
    /// How many buckets are left to read.
    #[inline]
    #[must_use]
    pub fn len(&self) -> u64 {
        self.whole + u64::from(self.first.is_some())
    }

    /// Whether none is left to read.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    const fn none() -> Self {
        Self {
            first: None,
            whole: 0,
            threshold: 0.0,
            value: 0.0,
        }
    }
}

impl Iterator for ClosedBuckets {
    type Item = WeightBucketSummary;

    #[inline]
    fn next(&mut self) -> Option<WeightBucketSummary> {
        if let Some(first) = self.first.take() {
            return Some(first);
        }
        if self.whole == 0 {
            return None;
        }
        self.whole -= 1;
        Some(WeightBucketSummary::of(self.threshold, self.value))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let exact = usize::try_from(self.len()).ok();
        (exact.unwrap_or(usize::MAX), exact)
    }
}

#[cfg(test)]
#[allow(clippy::float_cmp, clippy::suboptimal_flops)]
mod tests {
    use super::*;
    use core::time::Duration;

    // ---- CountBucket ----

    #[test]
    fn a_count_bucket_closes_at_its_size_and_starts_again() {
        let mut buckets = CountBucket::new(3).unwrap();
        assert_eq!(buckets.update(10.0), None);
        assert_eq!(buckets.update(20.0), None);
        let bucket = buckets.update(30.0).unwrap();
        assert_eq!(
            (bucket.sum(), bucket.count(), bucket.mean()),
            (60.0, 3, 20.0)
        );
        assert_eq!(
            (bucket.first(), bucket.last(), bucket.change()),
            (10.0, 30.0, 20.0)
        );
        assert_eq!(buckets.summary(), None);

        assert_eq!(buckets.update(1.0), None);
        assert_eq!(buckets.summary().unwrap().first(), 1.0);
    }

    #[test]
    fn a_count_bucket_of_one_closes_on_every_value() {
        let mut buckets = CountBucket::new(1).unwrap();
        assert_eq!(buckets.update(7.0).unwrap().mean(), 7.0);
        assert_eq!(buckets.update(9.0).unwrap().mean(), 9.0);
    }

    #[test]
    fn take_closes_early_and_nothing_gives_none() {
        let mut buckets = CountBucket::new(10).unwrap();
        assert_eq!(buckets.take(), None);
        let _ = (buckets.update(4.0), buckets.update(6.0));
        assert_eq!(buckets.summary().unwrap().count(), 2);
        let bucket = buckets.take().unwrap();
        assert_eq!((bucket.count(), bucket.mean()), (2, 5.0));
        assert_eq!((buckets.summary(), buckets.take()), (None, None));
    }

    #[test]
    fn reset_empties_the_open_bucket() {
        let mut buckets = CountBucket::new(3).unwrap();
        let _ = (buckets.update(4.0), buckets.update(6.0));
        buckets.reset();
        assert_eq!(buckets.summary(), None);
        assert_eq!(buckets.update(1.0), None);
        assert_eq!(buckets.update(1.0), None);
        assert!(buckets.update(1.0).is_some());
    }

    /// A NaN is in the bucket it arrived in and no other.
    #[test]
    fn a_nan_value_stays_in_its_bucket() {
        let mut buckets = CountBucket::new(2).unwrap();
        let _ = buckets.update(f64::NAN);
        assert!(buckets.update(1.0).unwrap().mean().is_nan());
        let _ = buckets.update(1.0);
        assert_eq!(buckets.update(3.0).unwrap().mean(), 2.0);
    }

    #[test]
    fn a_count_bucket_needs_a_size() {
        assert!(matches!(CountBucket::new(0), Err(ConfigError::Invalid(_))));
        assert_eq!(CountBucket::new(5).unwrap().size(), 5);
    }

    // ---- TimeBucket ----

    fn time_buckets(span: u64) -> TimeBucket<i64> {
        TimeBucket::new(Duration::from_nanos(span)).unwrap()
    }

    /// The value that arrives past the end is the next bucket's first.
    #[test]
    fn a_late_value_closes_the_bucket_and_is_not_in_it() {
        let mut buckets = time_buckets(100);
        assert_eq!(buckets.update(1_000, 1.0), None);
        assert_eq!(buckets.update(1_099, 2.0), None);
        let bucket = buckets.update(1_100, 50.0).unwrap();
        assert_eq!((bucket.count(), bucket.sum(), bucket.last()), (2, 3.0, 2.0));

        let open = buckets.summary().unwrap();
        assert_eq!((open.count(), open.first()), (1, 50.0));
    }

    /// The next bucket is timed from the value that started it.
    #[test]
    fn a_bucket_starts_at_its_first_value() {
        let mut buckets = time_buckets(100);
        let _ = buckets.update(0, 1.0);
        // Starts a bucket at 250, which runs to 350.
        assert!(buckets.update(250, 2.0).is_some());
        assert_eq!(buckets.update(349, 3.0), None);
        let bucket = buckets.update(350, 4.0).unwrap();
        assert_eq!((bucket.count(), bucket.sum()), (2, 5.0));
    }

    /// One value a long way on closes one bucket, not one for each span.
    #[test]
    fn a_quiet_stretch_has_no_buckets() {
        let mut buckets = time_buckets(100);
        let _ = buckets.update(0, 1.0);
        assert_eq!(buckets.update(10_000, 2.0).unwrap().count(), 1);
        assert_eq!(buckets.update(10_050, 3.0), None);
    }

    #[test]
    fn a_time_before_the_start_is_in_the_bucket() {
        let mut buckets = time_buckets(100);
        let _ = buckets.update(1_000, 1.0);
        assert_eq!(buckets.update(900, 2.0), None);
        assert_eq!(buckets.summary().unwrap().count(), 2);
    }

    /// After an early close the next value starts the clock again.
    #[test]
    fn take_restarts_the_time_bucket() {
        let mut buckets = time_buckets(100);
        assert_eq!(buckets.take(), None);
        let _ = buckets.update(0, 1.0);
        assert_eq!(buckets.take().unwrap().count(), 1);
        // 500 would have closed a bucket started at 0.
        assert_eq!(buckets.update(500, 2.0), None);
        assert_eq!(buckets.update(599, 3.0), None);
        assert!(buckets.update(600, 4.0).is_some());

        buckets.reset();
        assert_eq!(buckets.summary(), None);
        assert_eq!(buckets.update(9_000, 1.0), None);
    }

    #[test]
    fn a_time_bucket_needs_a_span() {
        assert!(TimeBucket::<i64>::new(Duration::ZERO).is_err());
        let span = Duration::from_millis(5);
        assert_eq!(TimeBucket::<i64>::new(span).unwrap().span(), span);
    }

    // ---- WeightBucket ----

    fn feed(buckets: &mut WeightBucket, weight: f64, value: f64) -> ClosedBuckets {
        buckets.checked_update(weight, value).unwrap()
    }

    fn all(closed: ClosedBuckets) -> [Option<WeightBucketSummary>; 4] {
        let mut closed = closed;
        [closed.next(), closed.next(), closed.next(), closed.next()]
    }

    #[test]
    fn a_weight_bucket_closes_at_exactly_its_threshold() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        assert_eq!(all(feed(&mut buckets, 40.0, 10.0)), [None; 4]);
        assert_eq!(all(feed(&mut buckets, 59.0, 20.0)), [None; 4]);
        let [Some(bucket), None, ..] = all(feed(&mut buckets, 1.0, 30.0)) else {
            panic!("one bucket");
        };
        assert_eq!((bucket.weight(), bucket.count()), (100.0, 3));
        // (40 * 10 + 59 * 20 + 1 * 30) / 100
        assert_eq!(bucket.mean(), 16.1);
        assert_eq!(
            (bucket.first(), bucket.last(), bucket.change()),
            (10.0, 30.0, 20.0)
        );
        assert_eq!(buckets.summary(), None);
    }

    /// 75 held and 50 more: 25 fills the bucket and 25 starts the next.
    #[test]
    fn a_value_past_the_threshold_is_split() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        let _ = feed(&mut buckets, 75.0, 10.0);
        let [Some(bucket), None, ..] = all(feed(&mut buckets, 50.0, 20.0)) else {
            panic!("one bucket");
        };
        assert_eq!(
            (bucket.weight(), bucket.mean(), bucket.count()),
            (100.0, 12.5, 2)
        );

        let open = buckets.summary().unwrap();
        assert_eq!((open.weight(), open.mean(), open.count()), (25.0, 20.0, 1));
        assert_eq!((open.first(), open.last()), (20.0, 20.0));
    }

    /// 250 into an empty bucket of 100: two full ones and 50 left open.
    #[test]
    fn one_value_can_close_several_buckets() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        let closed = feed(&mut buckets, 250.0, 8.0);
        assert_eq!(closed.size_hint(), (2, Some(2)));
        let [Some(first), Some(second), None, None] = all(closed) else {
            panic!("two buckets");
        };
        assert_eq!(first, second);
        assert_eq!(
            (first.weight(), first.mean(), first.count()),
            (100.0, 8.0, 1)
        );
        assert_eq!(buckets.summary().unwrap().weight(), 50.0);

        // 90 held and 310 more: 10 fills it, then three whole, none left.
        let mut buckets = WeightBucket::new(100.0).unwrap();
        let _ = feed(&mut buckets, 90.0, 1.0);
        let closed = feed(&mut buckets, 310.0, 2.0);
        assert_eq!(closed.clone().count(), 4);
        let [Some(first), Some(second), ..] = all(closed) else {
            panic!("four buckets");
        };
        // (90 * 1 + 10 * 2) / 100
        assert_eq!((first.mean(), first.count()), (1.1, 2));
        assert_eq!((second.mean(), second.count()), (2.0, 1));
        assert_eq!(buckets.summary(), None);
    }

    /// The buckets close whether or not the caller reads them.
    #[test]
    fn unread_buckets_still_closed() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        let _ = feed(&mut buckets, 260.0, 5.0);
        assert_eq!(buckets.summary().unwrap().weight(), 60.0);
    }

    /// Weight over many values adds up to the buckets closed.
    #[test]
    fn no_weight_is_lost_or_made() {
        let mut buckets = WeightBucket::new(7.5).unwrap();
        let (mut fed, mut closed) = (0.0, 0.0);
        for step in 0..2_000u32 {
            let weight = f64::from(step % 13) * 0.75;
            fed += weight;
            for bucket in feed(&mut buckets, weight, f64::from(step)) {
                assert_eq!(bucket.weight(), 7.5);
                closed += bucket.weight();
            }
        }
        let open = buckets.summary().map_or(0.0, |open| open.weight());
        assert!(open < 7.5);
        assert!((closed + open - fed).abs() < 1e-9);
    }

    #[test]
    fn a_value_of_no_weight_is_counted_and_adds_none() {
        let mut buckets = WeightBucket::new(10.0).unwrap();
        assert_eq!(feed(&mut buckets, 0.0, 3.0).count(), 0);
        let open = buckets.summary().unwrap();
        assert_eq!((open.weight(), open.count(), open.first()), (0.0, 1, 3.0));
        assert!(open.mean().is_nan());
    }

    #[test]
    fn take_closes_a_weight_bucket_early() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        assert_eq!(buckets.take(), None);
        let _ = feed(&mut buckets, 30.0, 4.0);
        let bucket = buckets.take().unwrap();
        assert_eq!((bucket.weight(), bucket.mean()), (30.0, 4.0));
        assert_eq!(buckets.summary(), None);

        let _ = feed(&mut buckets, 30.0, 4.0);
        buckets.reset();
        assert_eq!(buckets.summary(), None);
    }

    #[test]
    fn a_weight_that_is_not_one_is_refused() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        let _ = feed(&mut buckets, 30.0, 4.0);
        let before = buckets.summary();
        for (weight, error) in [
            (f64::NAN, DataError::NotANumber),
            (f64::INFINITY, DataError::Infinite),
            (-1.0, DataError::Negative),
            // More than 2^63 buckets of 100.
            (1e21, DataError::OutOfRange),
            (1e300, DataError::OutOfRange),
        ] {
            assert_eq!(buckets.checked_update(weight, 1.0).unwrap_err(), error);
            assert_eq!(buckets.summary(), before);
        }
        assert_eq!(feed(&mut buckets, 80.0, 1.0).len(), 1);
        // A NaN value is arithmetic, and is not refused.
        assert!(buckets.checked_update(1.0, f64::NAN).is_ok());
    }

    /// At a threshold so large that the limit overflows, an infinite
    /// weight is still refused.
    #[test]
    fn an_infinite_weight_is_refused_at_any_threshold() {
        let mut buckets = WeightBucket::new(1e300).unwrap();
        assert_eq!(
            buckets.checked_update(f64::INFINITY, 1.0).unwrap_err(),
            DataError::Infinite
        );
        assert_eq!(feed(&mut buckets, f64::MAX, 1.0).len(), 179_769_313);
    }

    /// A large weight says how many buckets it closed before any is read.
    #[test]
    fn len_counts_the_buckets_left_to_read() {
        let mut buckets = WeightBucket::new(100.0).unwrap();
        assert!(feed(&mut buckets, 99.0, 1.0).is_empty());
        let mut closed = feed(&mut buckets, 1e15, 2.0);
        assert_eq!(closed.len(), 10_000_000_000_000);
        let _ = closed.next();
        assert_eq!(closed.len(), 9_999_999_999_999);
        assert_eq!(buckets.summary().unwrap().weight(), 99.0);
    }

    #[test]
    fn a_weight_bucket_needs_a_threshold() {
        for threshold in [0.0, -1.0, f64::NAN, f64::INFINITY] {
            assert!(WeightBucket::new(threshold).is_err());
        }
        assert_eq!(WeightBucket::new(2.5).unwrap().threshold(), 2.5);
    }
}
