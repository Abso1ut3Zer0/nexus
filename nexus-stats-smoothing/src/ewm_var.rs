use nexus_stats_core::parts::{EwWeight, MeanSquares, Warmup, Weight, WeightSums};

/// Exponentially weighted mean and variance.
///
/// Sample `i` of `n` carries weight `(1 - alpha)^(n - i)`. The mean is the
/// weighted mean and the variance is the unbiased weighted variance. This is
/// what pandas computes by default, `ewm(alpha=a).mean()` and
/// `ewm(alpha=a).var()`, and what Polars computes as `ewm_mean` and
/// `ewm_var`.
///
/// # Seeding
///
/// `seed(mean, variance)` starts the tracker as if it had already converged
/// on a stream with that mean and variance: a reading is available at once,
/// `count()` still counts only samples fed, and `reset()` returns to the
/// seed.
///
/// # Examples
///
/// ```
/// use nexus_stats_smoothing::EwmVar;
///
/// let mut ew = EwmVar::builder().alpha(0.5).build().unwrap();
/// assert_eq!(ew.update(0.0), None); // one sample has no variance
/// let reading = ew.update(2.0).unwrap();
/// // Weights 0.5 and 1: mean 4/3, variance 2.
/// assert!((reading.mean - 4.0 / 3.0).abs() < 1e-12);
/// assert!((reading.variance - 2.0).abs() < 1e-12);
/// ```
#[derive(Debug, Clone)]
pub struct EwmVar {
    /// `alpha`, and `1 - alpha`: what one sample does to every earlier
    /// weight.
    weight: Weight,
    /// The mean, and the weighted sum of squared deviations from it.
    spread: MeanSquares,
    /// The sum of the weights, and of their squares.
    sums: WeightSums,
    warmup: Warmup,
    /// What `reset` restores.
    seed: Option<MeanVariance>,
}

/// An [`EwmVar`] reading.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MeanVariance {
    /// Exponentially weighted mean.
    pub mean: f64,
    /// Unbiased exponentially weighted variance.
    pub variance: f64,
}

impl MeanVariance {
    /// Standard deviation: the square root of the variance.
    #[inline]
    #[must_use]
    #[cfg(any(feature = "std", feature = "libm"))]
    pub fn std_dev(&self) -> f64 {
        nexus_stats_core::math::sqrt(self.variance)
    }
}

/// Builder for [`EwmVar`].
#[derive(Debug, Clone)]
pub struct EwmVarBuilder {
    weight: Option<EwWeight>,
    min_samples: u64,
    seed: Option<MeanVariance>,
}

impl EwmVar {
    /// Creates a builder.
    #[must_use]
    pub fn builder() -> EwmVarBuilder {
        EwmVarBuilder {
            weight: None,
            min_samples: 2,
            seed: None,
        }
    }

    /// Feeds a sample. Returns the reading once primed.
    ///
    /// Does not validate `sample`; arithmetic follows IEEE 754. See
    /// [`checked_update`](Self::checked_update).
    #[inline]
    pub fn update(&mut self, sample: f64) -> Option<MeanVariance> {
        self.warmup.tick();

        // Every earlier weight decays; the new sample enters at weight 1.
        let decay = self.weight.complement();
        let share = self.sums.admit_adjusted(decay);
        self.spread.record_fading(sample, share, decay);

        self.value()
    }

    /// Checked update. Feeds `sample` and returns the reading, or returns an
    /// error and leaves the tracker unchanged if `sample` is NaN, infinite,
    /// or above `1e120` in magnitude (see [input limits](nexus_stats_core#input-limits)).
    ///
    /// # Errors
    ///
    /// - [`DataError::NotANumber`](nexus_stats_core::DataError::NotANumber) if `sample`
    ///   is NaN.
    /// - [`DataError::Infinite`](nexus_stats_core::DataError::Infinite) if `sample` is
    ///   infinite.
    /// - [`DataError::OutOfRange`](nexus_stats_core::DataError::OutOfRange) if `sample`
    ///   is finite and above the limit.
    ///
    /// # Examples
    ///
    /// ```
    /// use nexus_stats_core::DataError;
    /// use nexus_stats_smoothing::EwmVar;
    ///
    /// let mut ew = EwmVar::builder().alpha(0.5).build().unwrap();
    /// assert_eq!(ew.checked_update(1.0), Ok(None));
    /// assert_eq!(ew.checked_update(f64::NAN), Err(DataError::NotANumber));
    /// assert_eq!(ew.count(), 1);
    /// ```
    #[inline]
    pub fn checked_update(
        &mut self,
        sample: f64,
    ) -> Result<Option<MeanVariance>, nexus_stats_core::DataError> {
        nexus_stats_core::math::check_input(sample, nexus_stats_core::math::LIMIT_FOR_SQUARES)?;
        Ok(self.update(sample))
    }

    /// The current reading, or `None` if not primed.
    ///
    /// Also `None` while the weights leave no degrees of freedom, as pandas
    /// reports no value there. That takes an `alpha` so close to 1 that
    /// every earlier sample's weight rounds away.
    #[inline]
    #[must_use]
    pub fn value(&self) -> Option<MeanVariance> {
        if !self.is_primed() {
            return None;
        }

        // The unbiased divisor for weighted samples: W - W2 / W.
        let divisor = self.sums.divisor();

        // No degrees of freedom: no reading, as pandas' `ewmcov`.
        if divisor <= 0.0 {
            return None;
        }

        Some(MeanVariance {
            mean: self.spread.mean(),
            variance: self.spread.squares() / divisor,
        })
    }

    /// The smoothing factor alpha.
    #[must_use]
    pub fn alpha(&self) -> f64 {
        self.weight.alpha()
    }

    /// Number of samples fed since construction or `reset`. A seed is not a
    /// sample.
    #[must_use]
    pub fn count(&self) -> u64 {
        self.warmup.count()
    }

    /// Whether a reading is available: `min_samples` reached, or seeded.
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.warmup.is_primed()
    }

    /// Returns to no samples, and to the seed if there is one. Parameters
    /// unchanged.
    pub fn reset(&mut self) {
        self.warmup.reset();

        let Some(seed) = self.seed else {
            self.spread = MeanSquares::new();
            self.sums = WeightSums::new();
            return;
        };

        // As if the seed had come from a long history.
        self.sums = WeightSums::converged_adjusted(self.weight.alpha());
        self.spread = MeanSquares::from_parts(seed.mean, seed.variance * self.sums.divisor());
    }

    /// Resets to no samples, starting from `mean` and `variance` as a new
    /// seed.
    ///
    /// A reading is available at once (`min_samples` no longer applies), and
    /// later calls to [`reset`](Self::reset) return to this seed.
    ///
    /// # Errors
    ///
    /// `Invalid` if `mean` is above `1e120` in magnitude or `variance` is
    /// not from 0 to `1e240`: beyond what
    /// [`checked_update`](Self::checked_update) can keep finite. A NaN is
    /// neither. The tracker is left unchanged.
    ///
    /// # Examples
    ///
    /// ```
    /// use nexus_stats_smoothing::EwmVar;
    ///
    /// let mut ew = EwmVar::builder().alpha(0.1).build().unwrap();
    /// ew.update(3.0);
    /// ew.reset_with_seed(100.0, 25.0).unwrap();
    /// let reading = ew.value().unwrap();
    /// assert!((reading.mean - 100.0).abs() < 1e-12);
    /// assert!((reading.variance - 25.0).abs() < 1e-12);
    /// ```
    pub fn reset_with_seed(
        &mut self,
        mean: f64,
        variance: f64,
    ) -> Result<(), nexus_stats_core::ConfigError> {
        let seed = MeanVariance { mean, variance };
        check_seed(seed)?;
        self.seed = Some(seed);
        self.warmup.reset_seeded();
        self.reset();
        Ok(())
    }
}

impl EwmVarBuilder {
    /// Direct smoothing factor. Must be in (0, 1) exclusive.
    #[must_use]
    pub fn alpha(mut self, alpha: f64) -> Self {
        self.weight = Some(EwWeight::Alpha(alpha));
        self
    }

    /// Samples for weight to decay by half. Must be positive and finite.
    #[must_use]
    #[cfg(any(feature = "std", feature = "libm"))]
    pub fn halflife(mut self, halflife: f64) -> Self {
        self.weight = Some(EwWeight::Halflife(halflife));
        self
    }

    /// Span in samples (the pandas `span` convention, `alpha = 2 / (n + 1)`).
    /// Must be at least 2.
    #[must_use]
    pub fn span(mut self, n: u64) -> Self {
        self.weight = Some(EwWeight::Span(n));
        self
    }

    /// Minimum samples before a reading is returned. Default and minimum: 2
    /// (one sample has no variance).
    #[must_use]
    pub fn min_samples(mut self, min: u64) -> Self {
        self.min_samples = min;
        self
    }

    /// Starts the tracker converged on this mean and variance.
    ///
    /// A reading is available at once (`min_samples` no longer applies) and
    /// `reset()` returns to the seed. `build` refuses a mean above `1e120`
    /// in magnitude or a variance not from 0 to `1e240`.
    #[must_use]
    pub fn seed(mut self, mean: f64, variance: f64) -> Self {
        self.seed = Some(MeanVariance { mean, variance });
        self
    }

    /// Builds the tracker.
    ///
    /// # Errors
    ///
    /// - `Missing("alpha")` if none of `alpha`, `halflife`, `span` was set.
    /// - `Invalid` if `alpha` is outside (0, 1), `halflife` is not positive
    ///   and finite, or `span` is below 2; the message names the knob set.
    /// - `Invalid` if `min_samples` is below 2, or the seed is not a mean
    ///   within `1e120` and a variance from 0 to `1e240`.
    pub fn build(self) -> Result<EwmVar, nexus_stats_core::ConfigError> {
        let alpha = self
            .weight
            .ok_or(nexus_stats_core::ConfigError::Missing("alpha"))?
            .resolve()?;
        if self.min_samples < 2 {
            return Err(nexus_stats_core::ConfigError::Invalid(
                "min_samples must be >= 2: one sample has no variance",
            ));
        }
        if let Some(seed) = self.seed {
            check_seed(seed)?;
        }

        let mut tracker = EwmVar {
            weight: Weight::new(alpha),
            spread: MeanSquares::new(),
            sums: WeightSums::new(),
            warmup: Warmup::new(self.min_samples, self.seed.is_some()),
            seed: self.seed,
        };
        tracker.reset();
        Ok(tracker)
    }
}

/// `Ok` if a seed is within what a checked update keeps finite: a mean a
/// sample can be subtracted from and squared, and a variance of such
/// samples.
fn check_seed(seed: MeanVariance) -> Result<(), nexus_stats_core::ConfigError> {
    use nexus_stats_core::math::{LIMIT_FOR_SQUARES, POWER_LIMIT};
    // Written so that a NaN fails both.
    let mean_fits = seed.mean.abs() <= LIMIT_FOR_SQUARES;
    let variance_fits = (0.0..=POWER_LIMIT).contains(&seed.variance);
    if !(mean_fits && variance_fits) {
        return Err(nexus_stats_core::ConfigError::Invalid(
            "seed needs a mean within 1e120 and a variance from 0 to 1e240",
        ));
    }
    Ok(())
}

#[cfg(test)]
// Expected values are written as plain arithmetic, independent of the fused
// forms the code under test uses.
#[allow(clippy::suboptimal_flops)]
mod tests {
    use super::*;

    fn close(a: f64, b: f64) -> bool {
        (a - b).abs() <= 1e-12 * b.abs().max(1.0)
    }

    fn assert_close(got: MeanVariance, want: MeanVariance, context: &str) {
        assert!(
            close(got.mean, want.mean) && close(got.variance, want.variance),
            "{context}: {got:?} vs {want:?}"
        );
    }

    /// The defining formulas, computed from the stored samples: weights
    /// `(1 - alpha)^(n - i)`, weighted mean, unbiased weighted variance.
    fn reference(samples: &[f64], alpha: f64) -> MeanVariance {
        let n = samples.len();
        let weights: [f64; 64] = core::array::from_fn(|i| {
            if i < n {
                (1.0 - alpha).powi((n - 1 - i) as i32)
            } else {
                0.0
            }
        });
        let w: f64 = weights.iter().sum();
        let w2: f64 = weights.iter().map(|x| x * x).sum();
        let mean = samples
            .iter()
            .zip(&weights)
            .map(|(x, w)| x * w)
            .sum::<f64>()
            / w;
        let ss: f64 = samples
            .iter()
            .zip(&weights)
            .map(|(x, w)| w * (x - mean) * (x - mean))
            .sum();
        MeanVariance {
            mean,
            variance: ss / (w - w2 / w),
        }
    }

    #[test]
    fn matches_hand_computed_values() {
        // alpha 0.5, samples 0, 2, 4.
        // After two: weights 0.5, 1. Mean 4/3. Sum of squared deviations
        // 0.5 * (4/3)^2 + (2/3)^2 = 4/3; W - W2/W = 1.5 - 1.25/1.5 = 2/3.
        // After three: weights 0.25, 0.5, 1. Mean 20/7; variance 26/7.
        let mut ew = EwmVar::builder().alpha(0.5).build().unwrap();
        assert_eq!(ew.update(0.0), None);
        let r = ew.update(2.0).unwrap();
        assert!(close(r.mean, 4.0 / 3.0) && close(r.variance, 2.0), "{r:?}");
        let r = ew.update(4.0).unwrap();
        assert!(
            close(r.mean, 20.0 / 7.0) && close(r.variance, 26.0 / 7.0),
            "{r:?}"
        );
    }

    #[test]
    fn matches_the_defining_formulas_at_every_step() {
        let samples: [f64; 40] =
            core::array::from_fn(|i| 100.0 + ((i * 37 % 11) as f64 - 5.0) * 1.5 + (i / 13) as f64);
        for alpha in [0.02, 0.1, 0.5, 0.9] {
            let mut ew = EwmVar::builder().alpha(alpha).build().unwrap();
            for (i, &x) in samples.iter().enumerate() {
                let got = ew.update(x);
                if i == 0 {
                    assert_eq!(got, None);
                    continue;
                }
                assert_close(
                    got.unwrap(),
                    reference(&samples[..=i], alpha),
                    &format!("alpha {alpha} step {i}"),
                );
            }
        }
    }

    #[test]
    fn matches_pandas_reference_values() {
        // pandas 3.1.1: s.ewm(alpha=0.1).mean() / .var() on these samples.
        let samples = [
            99.932_122_668_392_3,
            104.556_595_384_052_86,
            104.065_758_219_926_12,
        ];
        let want = [
            (102.366_055_676_634_7, 10.692_873_948_944_445),
            (102.993_252_187_074_35, 6.077_790_683_504_025),
        ];
        let mut ew = EwmVar::builder().alpha(0.1).build().unwrap();
        let _ = ew.update(samples[0]);
        for (x, (mean, variance)) in samples[1..].iter().zip(want) {
            let r = ew.update(*x).unwrap();
            assert_close(r, MeanVariance { mean, variance }, "pandas");
        }
    }

    #[test]
    fn matches_the_defining_formulas_on_a_long_stream() {
        // At alpha 0.5 the 64 newest samples carry all the weight an f64
        // can resolve.
        let alpha = 0.5;
        let mut ew = EwmVar::builder().alpha(alpha).build().unwrap();
        let mut window = [0.0f64; 64];
        for i in 0..5_000u32 {
            let x = f64::from(i * 7 % 13);
            window.copy_within(1.., 0);
            window[63] = x;
            let _ = ew.update(x);
        }
        assert_close(ew.value().unwrap(), reference(&window, alpha), "long");
    }

    #[test]
    fn no_reading_when_the_weights_leave_no_degrees_of_freedom() {
        // The largest alpha below 1: each earlier weight rounds away, so the
        // weight sum stays at exactly 1.
        let alpha = 1.0 - f64::EPSILON / 2.0;
        let mut ew = EwmVar::builder().alpha(alpha).build().unwrap();
        for x in [1.0, 2.0, 5.0] {
            assert_eq!(ew.update(x), None);
        }
        assert!(ew.is_primed());

        // One step lower, the second sample has a reading.
        let mut ew = EwmVar::builder().alpha(1.0 - f64::EPSILON).build().unwrap();
        ew.update(1.0);
        assert!(ew.update(2.0).is_some());
    }

    #[test]
    fn update_returns_what_value_reads() {
        let mut ew = EwmVar::builder().alpha(0.3).build().unwrap();
        for x in [1.0, 5.0, 2.0, 8.0] {
            assert_eq!(ew.update(x), ew.value());
        }
    }

    #[test]
    fn constant_input_has_zero_variance() {
        let mut ew = EwmVar::builder().alpha(0.1).build().unwrap();
        for _ in 0..200 {
            let _ = ew.update(100.0);
        }
        let r = ew.value().unwrap();
        assert_eq!(r.mean, 100.0);
        assert_eq!(r.variance, 0.0);
    }

    #[test]
    #[cfg(any(feature = "std", feature = "libm"))]
    fn std_dev_is_the_root_of_the_variance() {
        let r = MeanVariance {
            mean: 1.0,
            variance: 25.0,
        };
        assert_eq!(r.std_dev(), 5.0);
    }

    #[test]
    fn seed_is_a_converged_state_not_samples() {
        let seed = MeanVariance {
            mean: 100.0,
            variance: 25.0,
        };
        let mut ew = EwmVar::builder()
            .alpha(0.1)
            .min_samples(50)
            .seed(seed.mean, seed.variance)
            .build()
            .unwrap();
        assert!(ew.is_primed());
        assert_eq!(ew.count(), 0);
        assert_close(ew.value().unwrap(), seed, "as built");

        // A sample is blended at the converged weight, alpha.
        let r = ew.update(110.0).unwrap();
        assert!(close(r.mean, 101.0), "{r:?}");
        assert_eq!(ew.count(), 1);

        ew.reset();
        assert_eq!(ew.count(), 0);
        assert_close(ew.value().unwrap(), seed, "after reset");
    }

    #[test]
    fn a_seed_evolves_as_a_converged_tracker_would() {
        // Converge an unseeded tracker on a long stream, seed a second one
        // with its reading, then feed both the same samples: they agree.
        let alpha = 0.2;
        let mut warm = EwmVar::builder().alpha(alpha).build().unwrap();
        for i in 0..2_000u32 {
            let _ = warm.update(50.0 + f64::from(i * 7 % 13));
        }
        let at = warm.value().unwrap();
        let mut seeded = EwmVar::builder()
            .alpha(alpha)
            .seed(at.mean, at.variance)
            .build()
            .unwrap();
        for x in [48.0, 61.0, 55.5, 30.0, 58.0] {
            assert_close(seeded.update(x).unwrap(), warm.update(x).unwrap(), "seeded");
        }
    }

    #[test]
    fn reset_with_seed_starts_from_the_new_seed() {
        let seed = MeanVariance {
            mean: 100.0,
            variance: 25.0,
        };
        let mut ew = EwmVar::builder().alpha(0.1).min_samples(5).build().unwrap();
        ew.update(3.0);
        assert_eq!(ew.value(), None);

        ew.reset_with_seed(seed.mean, seed.variance).unwrap();
        assert_eq!(ew.count(), 0);
        assert_close(ew.value().unwrap(), seed, "reseeded");

        // A plain reset now returns to the new seed.
        ew.update(140.0);
        ew.reset();
        assert_close(ew.value().unwrap(), seed, "after reset");
    }

    #[test]
    fn reset_with_seed_refuses_a_bad_seed_and_changes_nothing() {
        let mut ew = EwmVar::builder().alpha(0.5).build().unwrap();
        ew.update(1.0);
        let before = ew.update(3.0);
        for (mean, variance) in [
            (f64::NAN, 1.0),
            (0.0, -1.0),
            (0.0, f64::INFINITY),
            (0.0, f64::NAN),
            (f64::INFINITY, 1.0),
            // Finite, and beyond what a checked update keeps finite.
            (1e121, 1.0),
            (-1e121, 1.0),
            (0.0, 1e241),
        ] {
            assert!(ew.reset_with_seed(mean, variance).is_err());
            assert!(
                EwmVar::builder()
                    .alpha(0.5)
                    .seed(mean, variance)
                    .build()
                    .is_err()
            );
        }
        assert_eq!((ew.count(), ew.value()), (2, before));
    }

    /// At the limits a seed is taken, and no checked sample can then
    /// carry the variance past what an `f64` holds.
    #[test]
    fn a_seed_at_the_limits_keeps_checked_updates_finite() {
        let mut ew = EwmVar::builder()
            .alpha(0.5)
            .seed(1e120, 1e240)
            .build()
            .unwrap();
        assert_eq!(ew.value().unwrap().variance, 1e240);
        // The farthest a checked sample can be from that mean.
        for _ in 0..200 {
            let reading = ew.checked_update(-1e120).unwrap().unwrap();
            assert!(reading.mean.is_finite() && reading.variance.is_finite());
        }
        assert!(ew.reset_with_seed(-1e120, 0.0).is_ok());
    }

    #[test]
    fn unseeded_reset_starts_over() {
        let mut ew = EwmVar::builder().alpha(0.5).build().unwrap();
        for x in [5.0, 9.0, 1.0] {
            let _ = ew.update(x);
        }
        ew.reset();
        assert_eq!(ew.count(), 0);
        assert_eq!(ew.value(), None);
        assert_eq!(ew.update(0.0), None);
        let r = ew.update(2.0).unwrap();
        assert!(close(r.mean, 4.0 / 3.0) && close(r.variance, 2.0), "{r:?}");
    }

    #[test]
    fn min_samples_withholds_the_reading() {
        let mut ew = EwmVar::builder().alpha(0.1).min_samples(5).build().unwrap();
        for i in 0..4 {
            assert_eq!(ew.update(f64::from(i)), None);
            assert!(!ew.is_primed());
        }
        assert!(ew.update(4.0).is_some());
    }

    #[test]
    fn builder_validation() {
        use nexus_stats_core::ConfigError::{Invalid, Missing};
        let b = EwmVar::builder;
        assert_eq!(b().build().unwrap_err(), Missing("alpha"));
        assert_eq!(
            b().alpha(1.0).build().unwrap_err(),
            Invalid("alpha must be in (0, 1)")
        );
        assert_eq!(
            b().span(1).build().unwrap_err(),
            Invalid("span must be at least 2")
        );
        for min in [0, 1] {
            assert_eq!(
                b().alpha(0.1).min_samples(min).build().unwrap_err(),
                Invalid("min_samples must be >= 2: one sample has no variance")
            );
        }
        for (mean, variance) in [
            (f64::NAN, 1.0),
            (0.0, -1.0),
            (0.0, f64::INFINITY),
            (0.0, f64::NAN),
        ] {
            assert_eq!(
                b().alpha(0.1).seed(mean, variance).build().unwrap_err(),
                Invalid("seed needs a mean within 1e120 and a variance from 0 to 1e240")
            );
        }
        assert!(b().alpha(0.1).seed(0.0, 0.0).build().is_ok());
    }

    #[test]
    fn checked_update_refuses_bad_input_and_changes_nothing() {
        use nexus_stats_core::DataError::{Infinite, NotANumber, OutOfRange};

        let mut ew = EwmVar::builder().alpha(0.1).build().unwrap();
        ew.checked_update(1.0).unwrap();
        ew.checked_update(3.0).unwrap();
        let before = ew.value();

        assert_eq!(ew.checked_update(f64::NAN), Err(NotANumber));
        assert_eq!(ew.checked_update(f64::INFINITY), Err(Infinite));
        assert_eq!(ew.checked_update(f64::NEG_INFINITY), Err(Infinite));
        assert_eq!(ew.checked_update(1e121), Err(OutOfRange));
        assert_eq!(ew.checked_update(-1e121), Err(OutOfRange));

        assert_eq!((ew.count(), ew.value()), (2, before));
    }

    #[test]
    fn checked_update_accepts_the_limit_without_overflow() {
        let limit = nexus_stats_core::math::LIMIT_FOR_SQUARES;
        let mut ew = EwmVar::builder().alpha(1e-9).build().unwrap();
        for i in 0..10_000u32 {
            let x = if i % 2 == 0 { limit } else { -limit };
            ew.checked_update(x).unwrap();
        }
        let r = ew.value().unwrap();
        assert!(r.mean.is_finite() && r.variance.is_finite(), "{r:?}");
    }

    #[test]
    fn checked_update_gives_the_same_result_as_update() {
        let mut checked = EwmVar::builder().alpha(0.2).build().unwrap();
        let mut unchecked = checked.clone();
        for x in [2.0, 0.5, 1e9, 3.25] {
            assert_eq!(checked.checked_update(x), Ok(unchecked.update(x)));
        }
    }

    #[test]
    fn update_does_not_validate() {
        let mut ew = EwmVar::builder().alpha(0.5).build().unwrap();
        let _ = ew.update(1.0);
        let r = ew.update(f64::NAN).unwrap();
        assert!(r.mean.is_nan());
        assert_eq!(ew.count(), 2);
    }
}
