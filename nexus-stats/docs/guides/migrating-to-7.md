# Migrating to nexus-stats 7

7.0 is one change applied everywhere: **one naming convention**. The numeric
suffix (`F64`, `I64`, `U64`, `F32`) is gone from every type and builder name.
Where an algorithm existed for one numeric type, the name is the algorithm
(`EmaF64` → `Ema`). Where it existed for two, the two types are one generic
type (`DeadBandF64` / `DeadBandI64` → `DeadBand<f64>` / `DeadBand<i64>`). A
few callerless types are removed. The crates move together:

| Crate | 6.x | 7.0 |
|-------|-----|-----|
| `nexus-stats` (umbrella) | 6.x | 7.0 |
| `nexus-stats-core` | 3.x | 4.0 |
| `nexus-stats-smoothing`, `-detection`, `-control`, `-regression` | 2.x | 3.0 |

Most of the migration is search and replace. The tables below are the
complete map (generated from the inventory; nothing is renamed that is not
listed here). The sections after them cover the generics' two caller rules
and the behavior changes that are not renames.

## 1. Renames

The algorithm existed for one numeric type; the suffix carried no
information. Builders follow their type: `EmaF64Builder` → `EmaBuilder`,
`HoltF64Builder` → `HoltBuilder`. Import lists shrink the same way:
`use nexus_stats::smoothing::EmaF64;` → `use nexus_stats::smoothing::Ema;`.

### nexus-stats-core

| 6.x | 7.0 |
|-----|-----|
| `AmihudF64` | `Amihud` |
| `AsymEmaF64` | `AsymEma` |
| `BipowerVariationF64` | `BipowerVariation` |
| `CovarianceF64` | `Covariance` |
| `CusumF64` | `Cusum` |
| `CvarF64` | `Cvar` |
| `DebounceU64` | `Debounce` |
| `DistributionShiftF64` | `DistributionShift` |
| `EmaF64` | `Ema` |
| `ErrorRateF64` | `ErrorRate` |
| `EventRateU64` | `EventRate<T>` (see the time section) |
| `EwmaVarF64` | `EwmVar` (renamed, see below) |
| `HalfLifeF64` | `HalfLife` |
| `HarmonicMeanF64` | `HarmonicMean` |
| `HawkesIntensityF64` | `HawkesModel<T>`, now in `estimation` (see the time section) |
| `HitRateF64` | `HitRate` |
| `HurstF64` | `Hurst` |
| `LivenessU64` | `Liveness<T>` (see the time section) |
| `LpmF64` | `Lpm` |
| `MomentsF64` | `Moments` |
| `OnlineCovarianceF64` | `EwmCovariance` in the new covariance crate (see the section below); `CovarianceMatrix` is now the matrix it lends |
| `WallClock` | `MonotonicClock`, now deprecated; pass an `Instant` or an integer time (see the time section) |
| `CoDelBuilder::window(n)` | `interval(n)` |
| `BucketAccumulator` | `CountBucket`, `TimeBucket`, `WeightBucket` (see the section below) |
| `PercentileF64` | `Percentile` |
| `RollSpreadF64` | `RollSpread` |
| `TwoScaleRvF64` | `TwoScaleRv` |
| `VarianceRatioF64` | `VarianceRatio` |
| `WelfordF64` | `Welford` |

### nexus-stats-smoothing

| 6.x | 7.0 |
|-----|-----|
| `HampelF64` | `Hampel` |
| `HoltF64` | `Holt` |
| `HuberEmaF64` | `HuberEma` |
| `Kalman1dF64` | `Kalman1d` |
| `KamaF64` | `Kama` |
| `SpringF64` | `Spring` |

### nexus-stats-detection

| 6.x | 7.0 |
|-----|-----|
| `AdaptiveThresholdF64` | `AdaptiveThreshold` |
| `AdwinF64` | `Adwin` |
| `AutocorrelationF64` | `Autocorrelation` |
| `BocpdF64` | `Bocpd` |
| `CrossCorrelationF64` | `CrossCorrelation` |
| `DistDriftF64` | `DistDrift` |
| `EntropyF64` | `Entropy` |
| `MosumF64` | `Mosum` |
| `MultiGateF64` | `MultiGate` |
| `PageHinkleyF64` | `PageHinkley` |
| `PredictiveInfoBoundF64` | `PredictiveInfoBound` |
| `ShiryaevRobertsF64` | `ShiryaevRoberts` |
| `TransferEntropyF64` | `TransferEntropy` |
| `TrendAlertF64` | `TrendAlert` |

### nexus-stats-control

| 6.x | 7.0 |
|-----|-----|
| `DecayAccumU64` | `DecayAccum` |
| `TopK::total()` | `TopK::count()` |
| `TopK::top(&mut buf) -> usize` | `TopK::top() -> impl ExactSizeIterator<Item = Counter<'_, K>>` (`key`, `count`, `error`, `guaranteed()`), a view of the sorted table; `top().take(k)` is the top k; `guaranteed_top()` says how many leading ranks are exact. `K: Eq + Hash` (was `Eq + Clone`) |

### nexus-stats-regression

| 6.x | 7.0 |
|-----|-----|
| `AdaGradF64` | `AdaGrad` |
| `AdamF64` | `Adam` |
| `BetaBinomialF64` | `BernoulliEstimator`, with `BernoulliModel` beside it (see below) |
| `CoefficientsF64` | `Coefficients` |
| `EpsilonGreedyF64` | `EpsilonGreedy` |
| `EwExponentialRegressionF64` | `EwExponentialRegression` |
| `EwLinearRegressionF64` | `EwLinearRegression` |
| `EwLogarithmicRegressionF64` | `EwLogarithmicRegression` |
| `EwPolynomialRegressionF64` | `EwPolynomialRegression` |
| `EwPowerRegressionF64` | `EwPowerRegression` |
| `Exp3F64` | `Exp3` |
| `ExponentialRegressionF64` | `ExponentialRegression` |
| `GammaPoissonF64` | `PoissonEstimator<T>`, generic over the clock, with `PoissonModel<T>` beside it (see below) |
| `HuberRegressionF64` | `HuberRegression` |
| `Kalman2dF64` | `Kalman2d` |
| `Kalman3dF64` | `Kalman3d` |
| `KyleLambdaF64` | `KyleLambda` |
| `LinearRegressionF64` | `LinearRegression` |
| `LmsFilterF64` | `LmsFilter` |
| `LogarithmicRegressionF64` | `LogarithmicRegression` |
| `LogisticRegressionF64` | `LogisticRegression` |
| `NlmsFilterF64` | `NlmsFilter` |
| `OnlineGdF64` | `OnlineGd` |
| `OnlineKMeansF64` | `OnlineKMeans` |
| `PolynomialRegressionF64` | `PolynomialRegression` |
| `PowerRegressionF64` | `PowerRegression` |
| `RlsFilterF64` | `RlsFilter` |
| `ThompsonBetaF64` | `ThompsonBeta` |
| `ThompsonGammaF64` | `ThompsonGamma` |
| `Ucb1F64` | `Ucb1` |
| `intercept_value()` (linear, EW and transformed regressions) | `intercept()` |
| `total_pulls()` on the bandits | `count()` |

## 1a. Types that moved

Every concept now lives in one crate, and the trading measures have their own. Through the umbrella crate only the module changes:

| Type | Was | Now |
|---|---|---|
| `VarianceRatio`, `TwoScaleRv`, `BipowerVariation`, `Amihud`, `RollSpread`, `Lpm`, `Cvar` | `statistics` | `trading` |
| `KyleLambda` | `regression` | `trading` |
| `Hurst`, `HalfLife` | `statistics` | `signal` |
| `HitRate` | `statistics` | `regression` |
| `Kalman1d` | `smoothing` | `estimation` |
| `FirstDiff`, `SecondDiff` | `control` | `statistics` |
| `EwmVar` (with `MeanVariance`) | `statistics` | `smoothing` |

Three modules keep their names but now come from their own crates, each behind a feature of the same name: `monitoring` (`nexus-stats-monitoring`), `normalization` (`nexus-stats-normalization`), and all of `control` (`nexus-stats-control`, which gains `DeadBand`, `Hysteresis`, `Debounce` and `LevelCrossing`). Through the umbrella with default features nothing changes. Code that named `nexus_stats_core::monitoring`, `nexus_stats_core::normalization` or `nexus_stats_core::control` uses the new crate, or the umbrella path.

The same goes for `smoothing` and `detection`: `Ema`, `AsymEma` and `Slew` are now in `nexus-stats-smoothing` with the other smoothers, and `Cusum` and `DistributionShift` in `nexus-stats-detection` with the other detectors. `nexus-stats-core` is left with the shared foundation and the descriptive statistics.

`trading` is the new `nexus-stats-trading` crate, behind the `trading` feature. Depending on a sub-crate directly, the paths are `nexus_stats_trading::VarianceRatio`, `nexus_stats_detection::signal::Hurst`, `nexus_stats_regression::regression::HitRate` and `nexus_stats_regression::estimation::Kalman1d`.

**Every feature is on by default.** `nexus-stats` used to enable only `std`; it now enables `full` as well. To compile less, set `default-features = false` and name what you need: `std`, plus any of `smoothing`, `detection`, `regression`, `control`, `trading`, `monitoring`, `normalization`.

## 2. Pairs become one generic type

Where the `F64` and `I64` (or `F64` and `F32`) forms were the same algorithm,
there is now one type, generic over a sealed trait: `Sample` for `f64` /
`i64`, `Float` for `f64` / `f32`. Builders follow: `PeakHoldF64Builder` /
`PeakHoldI64Builder` → `PeakHoldBuilder<f64>` / `PeakHoldBuilder<i64>`.

| 6.x | 7.0 | Bound | Crate |
|-----|-----|-------|-------|
| `CoDelF64` / `CoDelI64` | `CoDel<T>`, generic over the clock; the sojourn is a `Duration` (see the time section) | `Timestamp` | nexus-stats-monitoring |
| `DeadBandF64` / `DeadBandI64` | `DeadBand<f64>` / `DeadBand<i64>` | `Sample` | nexus-stats-core |
| `DrawdownF64` / `DrawdownI64` | `PeakToTrough<f64>` / `PeakToTrough<i64>` (renamed, see below) | any comparable, subtractable type | nexus-stats-monitoring |
| `FirstDiffF64` / `FirstDiffI64` | `FirstDiff<f64>` / `FirstDiff<i64>` | `Sample` | nexus-stats-core |
| `HysteresisF64` / `HysteresisI64` | `Hysteresis<f64>` / `Hysteresis<i64>` | `Sample` | nexus-stats-core |
| `JitterF64` / `JitterI64` | `Jitter<f64>` / `Jitter<i64>` (now RFC 3550, see below) | `f64`, `i64` | nexus-stats-monitoring |
| `LevelCrossingF64` / `LevelCrossingI64` | `LevelCrossing<f64>` / `LevelCrossing<i64>` | `Sample` | nexus-stats-core |
| `MinMaxNormF64` / `MinMaxNormF32` | `MinMaxNorm<f64, T>` / `MinMaxNorm<f32, T>`, `T` the clock | `Float` | nexus-stats-normalization |
| `PeakHoldF64` / `PeakHoldI64` | `PeakHold<f64>` / `PeakHold<i64>` | `Sample` | nexus-stats-core |
| `QuantileNormF64` / `QuantileNormF32` | `QuantileNorm<f64>` / `QuantileNorm<f32>` | `Float` | nexus-stats-core |
| `SecondDiffF64` / `SecondDiffI64` | `SecondDiff<f64>` / `SecondDiff<i64>` | `Sample` | nexus-stats-core |
| `WindowedMaxF64` / `WindowedMaxI64` | `WindowedMax<f64, T>` / `WindowedMax<i64, T>`, `T` the clock | `Sample` | nexus-stats-monitoring |
| `WindowedMinF64` / `WindowedMinI64` | `WindowedMin<f64, T>` / `WindowedMin<i64, T>`, `T` the clock | `Sample` | nexus-stats-monitoring |
| `ZScoreNormF64` / `ZScoreNormF32` | `ZScoreNorm<f64>` / `ZScoreNorm<f32>` | `Float` | nexus-stats-core |
| `WindowedMedianF64` / `WindowedMedianI64` | `WindowedMedian<f64>` / `WindowedMedian<i64>` | `Sample` | nexus-stats-smoothing |
| `RobustZScoreF64` / `RobustZScoreF32` | `RobustZScore<f64>` / `RobustZScore<f32>` | `Float` | nexus-stats-detection |
| `PeakDetectorF64` / `PeakDetectorI64` | `PeakDetector<f64>` / `PeakDetector<i64>` | `Sample` | nexus-stats-control |

The body is written once; methods whose signature differs by type are
implemented per instantiation, so on a type not yet converted
`DeadBand<f64>::update` still returns a `Result` (NaN and infinity
rejected) and `DeadBand<i64>::update` the plain value. The arithmetic is unchanged and
the codegen is cycle-identical to 6.x (verified against the perf harness and
the disassembly).

Two rules fall out of the shared constructors:

1. **Name `T` at construction.** Constructors and builders live on the
   generic type, so `WindowedMax::new(window)` alone is ambiguous. Write
   `WindowedMax::<i64, i128>::new(window)`, or annotate the binding:
   `let wm: WindowedMax<f64, i128> = WindowedMax::new(window)?;`.
2. **`T` must be known before the first `update`.** There are two `update`s,
   one per instantiation; inference cannot pick one from the sample alone
   while the binding is still untyped. In practice rule 1 covers this.

```rust
// 6.x
use nexus_stats::monitoring::{WindowedMaxF64, WindowedMinI64};
let mut lo = WindowedMinI64::new(1_000_000).unwrap();
let mut wm = WindowedMaxF64::new(1_000_000).unwrap();

// 7.0
use nexus_stats::monitoring::{WindowedMax, WindowedMin};
let window = Duration::from_millis(1);   // was 1_000_000 nanosecond ticks
let mut lo = WindowedMin::<i64, i128>::new(window).unwrap();
let mut wm = WindowedMax::<f64, i128>::new(window).unwrap();
lo.update(now, 42);                  // Option<i64>
wm.update(now, 3.5);                 // Option<f64>
```

Code that works over both forms names the bound:
`fn drain<V: Sample, T: Timestamp>(wm: &mut WindowedMax<V, T>)`. Through the bound you can call
the shared surface (constructors, builders, `count`, `is_primed`, `reset`,
the getters); `update` and the other per-instantiation methods need a
concrete `T`, since their signatures differ. `Sample` and `Float` are
exported from `nexus_stats` and `nexus_stats_core`; they are sealed (`f64` /
`i64` and `f64` / `f32` only), so you name them, you never implement them.

What the merge adds: `WindowedMedian<i64>` gains `quantile`, `mad`,
`quartiles` and `modified_z_score` (they were `f64` only).

### `Float` generics have `f64` internals

`ZScoreNorm<f32>`, `MinMaxNorm<f32>`, `QuantileNorm<f32>` and
`RobustZScore<f32>` take and return `f32` but accumulate in `f64`: they are
boundary types for `f32` feature vectors, no longer `f32` accumulators.
Results may differ from 6.x in the last bits (for the better); if you relied
on `f32` accumulation for speed, measure: the hot path gains a convert.

## 3. Removed

| 6.x | Use instead |
|-----|-------------|
| `SaturationF64` | `Ema` on the utilization fraction and compare against your threshold (it was exactly that, with an unvalidated threshold), or `PollSaturation` / `SojournSaturation` for a consumer thread's own saturation ([#761](https://github.com/Abso1ut3Zer0/nexus/issues/761)) |
| `LivenessF64`, `LivenessI64` | `Liveness<i128>` or `Liveness<Instant>` (see below) |
| `EventRateI64` | `EventRate<i128>` or `EventRate<Instant>` (see below) |
| `MosumI64` | `Mosum` on `f64` ([#379](https://github.com/Abso1ut3Zer0/nexus/issues/379)) |
| `AutocorrelationI64` | `Autocorrelation` on `f64` (correlation is fractional) ([#379](https://github.com/Abso1ut3Zer0/nexus/issues/379)) |
| `DecayAccumF64` | `DecayAccum` (`u64` ticks) |
| `update_i64(timestamp, ..)` on `WindowedMax`, `WindowedMin`, `CoDel` | `update(time, ..)` with any `Timestamp` |
| `CoDel::builder()`, `min_samples`, `is_primed()`, and the `Option` and `Result` around its `update` | `CoDel::new(target, interval)`; `update` returns the `Condition` |
| `HalfLifeBuilder` | `HalfLife::new()` (the builder had no knobs) |
| `Liveness`'s `span`, `deadline_multiple`, `deadline_absolute`, `min_samples`, `interval()`, `effective_span()`, and the `bool` from `update` and `check` | `check(now)` returns a `Suspicion`; compare `ratio()` and `silence()` to your own limits |
| `EventRate::builder()`, `rate()`, `interval()`, `effective_span()`, `reset()` | `EventRate::new(start)`, `take(now)?.rate()`, `reset_at(now)` |
| `HawkesIntensityF64Builder::min_samples` | nothing; no reading used it |
| `Jitter::builder()`, its `span` / `alpha` / `halflife` / `seed`, `jitter_ratio()`, `last_deviation()`, `effective_span()` | `Jitter::<f64>::new()` or `Jitter::<i64>::new()`. The type is the RFC 3550 estimator with its fixed gain of 1/16. For a ratio, divide by an `Ema` of the same samples |
| `ErrorRateBuilder::threshold`, `ErrorRate::reconfigure_threshold`, the `Condition` returned by `update` | compare `smoothed_ratio()` or `take().ratio()` to your own limit |
| `ErrorRate::update_weighted` | no replacement; feed an `Ema` the weighted value yourself |
| `ErrorRate::error_rate()` | `smoothed_ratio()` |
| `SlewF64` | `Slew` |
| `SlewI64` | `Slew` on `as f64` (exact up to 2^53); the integer form is gone |
| `RunningMaxF64`, `RunningMaxI64` | a variable and `max = max.max(x)` |
| `RunningMinF64`, `RunningMinI64` | a variable and `min = min.min(x)` |
| `MaxGaugeF64`, `MaxGaugeI64` | an `Option<T>`: `gauge = Some(gauge.map_or(x, \|m\| m.max(x)))` to update, `gauge.take()` to read and clear |
| `ConditionalEmaF64` | `Ema`, with `update` called only when the condition holds (the type was that `if` plus two counters) |
| `CoDel::min_sojourn()` | the detector no longer keeps a windowed minimum (it implements RFC 8289 directly); keep a `WindowedMin` beside it if you report one |

## 4. Behavior changes

- **`DeadBand<T>::new(threshold)` returns `Result<_, ConfigError>`** and
  rejects a negative or non-finite threshold. `DeadBand<i64>` takes an `i64`
  threshold (was `u64`); the `abs_diff` arithmetic is the same.
- **`PeakHold<T>`**: after the hold expires, a sample *equal* to the decayed
  peak restarts the hold (`>=`, was `>`).
- **Normalizers** accumulate in `f64` for both `T` (above).
- **`FlexProportionEntity` is `FlexProportionLocal`**, the kernel's name, and
  the protocol changed with the algorithm fix below: `global.update(&mut
  local)` records an event (one call, was `global.update()` plus
  `local.update(global.period())`), and `local.fraction(&global)` reads the
  share (was `local.fraction(global.total(), global.period())`). The global's
  `total()` is `events()`.
- **`TopK<K, CAP>` is `TopK<K>`** with the capacity given at construction:
  `TopK::new(capacity)` returns `Result` (zero is rejected), `capacity()`
  reads it back, and the `Default` impl is gone. The table is one boxed
  slice allocated in `new`, so `TopK` now needs the `alloc` feature, like
  every other runtime-sized type. The last const generic in the family.

Fixes in the same release that change reported numbers, each with its own
CHANGELOG entry in `nexus-stats-core`:

- `WindowedMin` / `WindowedMax` are now a literal port of the kernel's
  `win_minmax`; the old code disagreed with an exact window on 11 to 22% of
  updates on stationary input ([#758](https://github.com/Abso1ut3Zer0/nexus/issues/758)).
- `CoDel` implements RFC 8289's `first_above_time` rule and no longer reports
  `Degraded` on a single sample above target ([#759](https://github.com/Abso1ut3Zer0/nexus/issues/759)).
  A sojourn equal to the target counts as above, as in the RFC
  ([#791](https://github.com/Abso1ut3Zer0/nexus/issues/791)).
- `Liveness` no longer has deadlines; see the time section below
  ([#760](https://github.com/Abso1ut3Zer0/nexus/issues/760) is moot).
- `PeakHold<f64>` seeds from the first sample (a negative-only stream reported
  `0.0`)
  ([#763](https://github.com/Abso1ut3Zer0/nexus/issues/763)).
- `FlexProportion` shares no longer decay toward zero: the global count now
  halves at every period like the locals do, as in the kernel. A key with
  every event reads 1.0 instead of 0.5 after one half-life.

### Construction validation (code-quality audit, second PR)

- Builders reject NaN and infinite parameters everywhere; the old `x <= 0.0`
  tests let NaN through (Cusum, MultiGate, RobustZScore, AdaptiveThreshold,
  Mosum, ShiryaevRoberts, LMS/NLMS, RLS, Kalman2d/3d, logistic regression).
- `min_samples(0)` is rejected (`is_primed()` was true before any sample and
  getters reported `Some(0.0)`): Ema, EwmVar, BipowerVariation, Lpm,
  RollSpread, Holt, HuberEma, Kalman1d; `Jitter` needs 2.
- The `Ema`, `AsymEma`, `ZScoreNorm` and `RollSpread` builders refuse an
  `alpha` or `span` whose weight is below about `1.1e-16`: `1 - alpha`
  rounds to 1 there, so nothing would ever be forgotten. `halflife` already
  refused it.
- Fallible constructors return `Result<_, ConfigError>` instead of panicking or
  returning a bare type: `WindowedMedian::new`, `LevelCrossing::new`,
  `DistributionShiftBuilder::build`, `BipowerVariationBuilder::build`,
  `Welford::from_parts`, `Cusum::reset_with_target`. Infallible builders stay
  bare; that is the rule.
- EW regressions reject `alpha >= 1 / (number of coefficients)`: such a fit
  could never prime (`effective_n` approaches `1/alpha` from below).
- `RlsFilter`'s `max_covariance` must be finite and above `initial_covariance`.

### Data policy

- `DataError::OutOfRange` is new: `HarmonicMean::checked_update` returns
  it for a non-positive sample (in 6.x `update` panicked on one); ThompsonBeta/Exp3 use it for a
  reward outside `[0, 1]` (and Exp3 for `prob` outside `(0, 1]`),
  ThompsonGamma for a non-positive reward. `Negative` is kept for strictly
  negative inputs (Amihud volume, PoissonEstimator exposure).
- `HitRate::hit_rate` / `ew_hit_rate` and `Amihud::illiq` return `Option<f64>`
  (`None` before any observation; a rate over nothing is not zero).
- Float *slices* (features, observation vectors) are the caller's to validate:
  `debug_assert!`ed only, as in every mainstream numeric library.

### Numerics

- `PolynomialRegression` / `EwPolynomialRegression` fit in
  `u = (x - x_ref) / x_scale` about an anchor that follows the data, so a
  large x or y offset no longer cancels. `Coefficients` are on powers of
  `u`: use `eval(x)`, or `to_raw_basis()` for powers of `x`. A fit needs as
  many distinct x as coefficients, `r_squared` is `None` past what rounding
  explains (before, it could leave `[0, 1]`), and singularity is judged
  relative to the matrix scale, never giving NaN coefficients.
  `LinearRegression` / `EwLinearRegression` keep means and co-moments
  instead of raw power sums, so a large x or y offset (unix timestamps, a
  price level) no longer cancels, and return `None` for constant x instead
  of a rounding-noise slope.
- `ShiryaevRoberts` saturates its statistic at `1e300` instead of overflowing
  to `+inf`, turning NaN and reporting `false` forever.
- `RobustZScore` scales by `sqrt(2/π)` (its spread is a *mean* absolute
  deviation, not a median one); `mad()` is `mean_abs_dev()`.
- `PredictiveInfoBound` applies the Miller-Madow correction with the right
  sign (`(Kx + Ky - Kxy - 1) / 2N`, usually negative).
- ThompsonBeta/ThompsonGamma decay toward the prior, not toward zero, so an
  un-pulled arm never degenerates; `beta_sample` has no `0.5` sentinel.
- Kalman2d/3d: a non-positive innovation covariance restores P and skips the
  measurement instead of applying a `1/EPSILON` gain; P is re-symmetrized
  after every update. `RlsFilter` does the same for its denominator.
- `AdaptiveThreshold::seed(mean, std_dev)` now seeds the spread estimate
  (the `std_dev` was stored and ignored).
- `Hurst` primes at its configured window, not at a fixed 20 samples.

### Surface consistency (code-quality audit, fourth PR)

- **`Adwin::update` / `PageHinkley::update` return `Result<Option<bool>, _>`:**
  `Ok(None)` while priming, `Ok(Some(changed))` after. Replace
  `if det.update(x)? {` with `if det.update(x)? == Some(true) {`.
- **`Debounce::count()` is the number of updates.** The consecutive-`true`
  run that `update` compares to the threshold is `consecutive()`; rename
  that call.
- **`Exp3::select` takes `&mut self`** (it fills a scratch buffer); bind the
  bandit mutably. `Exp3` is `Sync` and `Clone` now.
- Additive, no action needed: `count()` / `is_primed()` on 24 more types,
  `halflife(h)` on every builder that has `alpha(a)`,
  `Covariance::variance_x` / `variance_y`, `Coefficients::eval`, and a
  `libm` feature on `nexus-stats-smoothing` (the umbrella forwards it).

### Core foundations (blind audit, PR C1)

- **`LevelCrossing::update` returns the direction.** `Result<Option<Direction>, _>`
  for `f64`, `Option<Direction>` for `i64`: `Some(Rising)` / `Some(Falling)`
  on a crossing, `None` otherwise. Replace `if lc.update(x)? {` with
  `if lc.update(x)?.is_some() {`. A sample exactly on the threshold is no
  longer "above": touching the threshold and going back is not a crossing.
- **A seed is a value, not samples** (`Ema`, `Cusum`). `count()` starts at 0
  on a seeded instance instead of at `min_samples`, and `reset()` returns to
  the seed instead of discarding it. Code that read `count()` to mean
  "primed" should call `is_primed()`.
- **`Cusum` seeds must be non-negative**, and `Cusum::builder(0.0)` without
  explicit thresholds is rejected at `build()` with the message that names
  the cause. When both sides are over threshold the side further over is
  reported (it was always `Rising`).
- **`Slew::value()` returns `Option<f64>`**: `None` before the first sample
  (it was a fabricated 0).
- **`Ema::builder().span(n)` needs `n >= 2`** and `.halflife(h)` a positive
  finite `h`; the error names the knob that was set. `AsymEma`'s
  `span_up(n)` / `span_down(n)` need `n >= 2` as well, and it rejects
  `min_samples(0)`.
- **`SecondDiff<f64>`** is computed as the difference of first differences;
  results can differ from 7.0 pre-releases in the last bit.
- **`Hysteresis::new` rejects infinite thresholds.**
- Additive: `CusumBuilder::restart_on_alarm()`, `SecondDiff::count()`,
  `math::alpha_from_span`. The `i64` forms of `FirstDiff` and `SecondDiff`
  saturate instead of overflowing.

### Normalizers and DistributionShift (blind audit, PR C2)

- **`normalize(value)` returns `Result<Option<T>, DataError>`** on
  `MinMaxNorm` and `QuantileNorm`: NaN and infinity are rejected as
  `update` rejects them. Add a `?` or `.unwrap()` before the existing
  `Option` handling. (`ZScoreNorm` has moved on to `normalize` /
  `checked_normalize`; see "`update` and `checked_update`" below.)
- **`ZScoreNorm::update` scores the sample against the statistics before
  it**, then folds it in. Scores are larger than before (the old score was
  capped at `sqrt((1 - alpha) / alpha)`) and the first score arrives one
  sample later. A stream with no spread (every sample the same so far) has
  no score: `None`, not `0.0`, the convention of NumPy, pandas and SciPy.
  A sample that jumps out of a flat stream therefore also gets `None`; treat
  `None` on a primed normalizer as that signal if it should alarm.
  Thresholds tuned against the old capped values need retuning.
- **`QuantileNorm` is a P² histogram.** Ranks reach exactly 0 and 1
  outside the range seen and prime after `resolution + 2` samples.
  `min_samples` below `resolution + 2` is an error (it was silently raised).
  Values differ from the old estimator grid.
- **`DistributionShift::update` returns `Result<Option<ShapeShift>, _>`**:
  `Some` on the sample that completes a window, with that window compared
  against the baseline before it, and `last()` returns the most recent one.
  `kurtosis_shift()`, `skewness_shift()` and `is_shifted(t)` are removed:
  read `shift.excess_kurtosis` and `shift.skewness` and test each against
  its own threshold. `is_primed()` is true once the first window has
  completed. `fast_window` must be at least 4.
- Additive: `DistributionShift::last()` / `fast_window()`, `ShapeShift`,
  `QuantileNorm` accepts `resolution(1)`.

### `update` and `checked_update`

The types are moving, one at a time, to the shape of the standard
library's `+` and `checked_add`:

- `update` does the arithmetic and nothing else. It does not validate its
  input, follows IEEE 754, and returns no `Result`.
- `checked_update` validates first and returns the `Result`. It refuses
  NaN, infinity and a magnitude above `1e120`, and leaves
  the state unchanged.

To migrate a call: where the value comes from your own arithmetic on data
you already trust, drop the `?` or `.unwrap()`. Where it comes from
outside, rename the call to `checked_update` and keep the error handling.

Moved so far: `Welford`, `HarmonicMean` (its `checked_update` also
refuses a sample below `1e-120`, which covers zero and negatives),
`Covariance`, `Moments` (its limit is `1e60`),
`Lpm` (its `checked_update` refuses the sample that would overflow the
sum, with no fixed input limit), `HalfLife`, `BipowerVariation` (its
`checked_update` refuses a zero or negative price, with no magnitude
limit), `VarianceRatio`, `Hurst` and `TwoScaleRv` (a price: NaN, infinity,
zero and negatives refused), `Ema`, `AsymEma` and `HuberEma` (NaN and
infinity only),
`EwmVar`, `ZScoreNorm`, `Amihud` (also refuses a negative volume and a
ratio that overflows), `HitRate` (NaN and infinity only).

`Amihud::update` takes the period's return, signed or not, and uses its
magnitude; drop the `.abs()` at the call site if you like.

`Ema` and `EwmVar` are transforms, so `update` still returns the value,
without the `Result`:

```rust
// before
if let Some(smoothed) = ema.update(x)? { /* ... */ }
// after
if let Some(smoothed) = ema.update(x) { /* ... */ }          // trusted input
if let Some(smoothed) = ema.checked_update(x)? { /* ... */ } // outside input
```

`EwmaVar` is now `EwmVar`, and changed in four ways:

- The name follows Polars (`ewm_var`) and pandas (`ewm().var()`). The
  `Ew*Regression` types will be renamed to `Ewm*` later in this series.
- The variance is the unbiased weighted variance those libraries compute.
  The old recursion read low (about 5% in steady state, far more in the
  first samples), so readings rise. `ZScoreNorm` is built on it and
  shifts with it.
- `update` returns a `MeanVariance`, and `value()` replaces the readers on
  the tracker:

```rust
// before
if let Some((mean, variance)) = ew.update(x)? { /* ... */ }
let sd = ew.std_dev()?;
// after
if let Some(reading) = ew.update(x) {
    let (mean, variance) = (reading.mean, reading.variance);
}
let sd = ew.value()?.std_dev();
```

- `min_samples` must be at least 2, and a seed no longer counts as
  samples: `count()` starts at 0 and `reset()` returns to the seed.
  `ZScoreNorm` is built on `EwmVar` and changes the same way.

`AsymEma` and `HuberEma` follow `Ema`: `update` returns `Option<f64>`,
`checked_update` validates, and both gain `seed` semantics that match
(`HuberEma`'s seed no longer counts as a sample, and `reset()` returns to
it) plus `reset_with_seed`. `HuberEma` results differ from 6.x in the last
bit: its step is now one fused multiply-add.

`ZScoreNorm` has moved too. `update` and `normalize` return `Option<T>`;
`checked_update` and `checked_normalize` are the validating forms:

```rust
// before
if let Some(z) = zs.update(x)? { /* ... */ }
// after
if let Some(z) = zs.update(x) { /* ... */ }          // trusted input
if let Some(z) = zs.checked_update(x)? { /* ... */ } // outside input
```

`VarianceRatio`, `Hurst` and `TwoScaleRv` were rebuilt on their published
definitions. All three take a price and log it themselves; their old
readings are not comparable with the new ones.

`VarianceRatio` is now the Lo and MacKinlay statistic over a sliding
window (it was a ratio of two exponentially weighted variances):

```rust
// before
let mut vr = VarianceRatio::builder().q(5).alpha(0.0035).build()?;
vr.update(price)?;
let ratio = vr.variance_ratio()?;
// after
let mut vr = VarianceRatio::builder().horizon(5).window(2000).build()?;
vr.update(price);
let estimate = vr.estimate()?;       // ratio and z_statistic together
```

- `q` is now `horizon`.
- Replace `alpha` with a `window`, in returns. There is no exact
  equivalent: the old weights faded, the new window is a hard cut.
- `is_mean_reverting()` and `is_trending()` are gone. Compare
  `z_statistic` with a level: beyond about ±2 is significant at 5%.
- `update` returns an `Accuracy`. When it is `Accuracy::ResyncRequired`, call
  `resync()` on a slow path: the running totals have lost digits, to a
  collapse in volatility or a price far off the market. `estimate()`
  returns `None` until you do.

`Hurst` is the multi-scale rescaled-range estimate (it was one window's
`ln(R/S) / ln(n)`), and it takes prices, not returns:

```rust
// before
let mut h = Hurst::builder().window_size(100).build()?;
h.update(bar_return)?;
let exponent = h.hurst()?;
// after
let mut h = Hurst::builder().window(1024).build()?;
h.update(bar_close);
let exponent = h.exponent()?;
```

- Feed prices. Feeding returns, as before, is now wrong.
- Use a window of several hundred or more; below about 128 the estimate
  is too noisy.
- `is_mean_reverting()` and `is_trending()` are gone; compare the exponent
  with 0.5 and leave a margin for its spread.

`TwoScaleRv` works on log prices with the paper's small-sample adjustment,
and reads through one struct:

```rust
// before
let variance = tsrv.realized_variance()?;
let noise = tsrv.noise_variance()?;
// after
let estimate = tsrv.estimate()?;
let (variance, noise) = (estimate.variance, estimate.noise_variance);
```

- The variance is of log returns, so it has no price units: a squared
  proportional move, where it was in price units squared.
- It is no longer clamped at zero; `estimate.volatility()` takes a
  negative estimate as zero.

`BipowerVariation` changed in three ways:

- It takes the logarithm of each price itself and works on log returns, as
  the definitions do. It differenced raw prices.
- Realized variance and bipower variation are totals since the last
  `reset()`, not per-step averages. Reset at the start of each period.
- The readers on the tracker are replaced by a `JumpDecomposition`, read
  with `decomposition()`:

```rust
// before
let rv = bv.realized_variance()?;
let jump = bv.jump_ratio()?;
// after
let reading = bv.decomposition()?;
let rv = reading.realized_variance;
let jump = reading.jump_ratio()?;
```

`reading.bipower_variation` is the original definition;
`reading.debiased_bipower_variation()` scales it by `M / (M - 1)` to be
comparable with realized variance, and the two jump readings use that.
`min_samples` must be at least 3, and the type needs `std` or `libm`.

`RollSpread` is also moved (its `checked_update` refuses a zero or negative
price), and changed:

- It takes the logarithm of each price and works on log changes, so the
  spread is a proportion of the price (`0.0005` is 5 basis points). For a
  spread in price units, multiply by the price.
- The mean change is removed from the autocovariance, and early estimates
  are no longer low.
- `spread()` and `autocovariance()` are replaced by `estimate()`:

```rust
// before
if let Some(spread) = rs.spread() { /* ... */ }
// after
if let Some(estimate) = rs.estimate() {
    // estimate.spread is 0.0 when estimate.autocovariance >= 0.0
}
```

- `hasbrouck_spread()` is removed; no published estimator has its form.
- `min_samples` must be at least 3.

**Which types return a value from `update`:** only transforms, whose result
is used for each sample (smoothers, normalizers). A type that summarizes
many samples returns nothing from `update` and is read by a named method.

`HalfLife::autocorrelation()` is now `coefficient()`, and `half_life()` is
replaced by `reversion()`, which says why there is no half-life when there
is none:

```rust
// before
if let Some(h) = hl.half_life() { /* ... */ }
// after
if let Some(Reversion::Reverting { half_life }) = hl.reversion() { /* ... */ }
```

The numbers change on short or decaying series: the coefficient divided by
the wrong variance (see the changelog).

`Moments::skewness()`, `excess_kurtosis()` and `kurtosis()` are replaced
by `shape()`, which returns both in a `Shape`:

```rust
// before
let skew = m.skewness()?;
let kurt = m.kurtosis()?;
// after
let shape = m.shape()?;
let (skew, kurt) = (shape.skewness, shape.kurtosis());
```

`shape()` needs four samples (skewness alone needed three), and is `None`
where the old readers returned NaN or noise: data too close to constant
for its shape to be resolved.

`Covariance::correlation` is now always within `[-1, 1]` and no longer
reads 0 or `None` for very large or very small inputs.

### Windowed extremes and `PeakHold`

`WindowedMax`, `WindowedMin` and `PeakHold` have one `update` for `f64`
and `i64`, returning `Option<T>`:

```rust
// before
let max = wm.update(tick, x)?;          // f64: Result<f64, DataError>
let max = wm.update(tick, n);           // i64: i64
// after
let max = wm.update(tick, x);           // Option<T>, None before the first value
```

- A NaN is ignored, as `f64::max` ignores one, and so is a timestamp
  before the last one taken. To be told, call `checked_update`: it
  returns `DataError::NotANumber` or `DataError::NonMonotonicTime` and
  leaves the tracker unchanged. A run of `NonMonotonicTime` errors means a
  bad timestamp got ahead of your clock: call `reset()`.
- Infinity is accepted. In a window it ages out like any value.
- Timestamps are compared plainly. A `u64` tick counter that wraps is no
  longer followed across the wrap.

`PeakHold` tracks the magnitude of each sample, so `-5` is a level of `5`.
If you fed it signed values and read a signed peak, track the sign
yourself. `peak()` returns `Option<T>` (`None` before the first sample),
and `PeakHold::<i64>::builder().build()` returns the tracker with no
`Result`. To refuse NaN and infinity on the float form, call
`checked_update`.

### `Slew`, `Holt` and `Spring`

**`Slew`** is `f64` only, and `update` returns the value:

```rust
// before
let out = slew.update(x)?;              // Slew<f64>: Result<f64, DataError>
// after
let out = slew.update(x);               // f64
let out = slew.checked_update(x)?;      // refuses NaN and infinity
```

`Slew::with_limits(rising, falling)` sets the two limits separately.

**`Holt`** returns a `Trend` in place of a tuple, and has one reader:

```rust
// before
if let Some((level, trend)) = holt.update(x)? { /* ... */ }
let level = holt.level();
// after
if let Some(Trend { level, slope }) = holt.update(x) { /* ... */ }
let level = holt.reading().map(|r| r.level);
```

- `min_samples` below 2 is refused: one sample gives no slope.
- A seed is a value, not samples, as on `Ema`: `count()` starts at 0,
  `reset()` returns to the seed, and `reset_with_seed` replaces it.

**`Spring`** now uses the published approximation of the decay
(*Game Programming Gems 4*, as in Unity's `SmoothDamp`) and holds at the
target if a step would cross it, so its values differ from 6.x.

```rust
// before
let value = spring.update(target, dt)?;
let velocity = spring.velocity();
spring.reset_to(v);
// after
let value = spring.update(target, dt);           // or checked_update(..)?
let velocity = spring.reading().map(|m| m.velocity);
spring.reset_with_seed(v)?;
```

`checked_update` refuses a NaN or infinite `target`, a NaN, infinite or
negative `dt`, and a step that overflows.

### `PeakToTrough`, `Jitter` and `ErrorRate`

**`Drawdown` is now `PeakToTrough`.** It is the fall from a running high,
for any number type that can be compared and subtracted, your own decimal
type included. On P&L or equity the current fall is the drawdown and the
largest fall is the maximum drawdown.

```rust
// before
let dd = drawdown.update(pnl)?;         // Drawdown<f64>: Result<f64, DataError>
let worst = drawdown.max_drawdown();
// after
let fall = falls.update(pnl);           // Fall { high, current, largest }
let (dd, worst) = (fall.current, fall.largest);
let fall = falls.checked_update(pnl)?;  // refuses NaN, infinity, |x| > f64::MAX / 2
```

`reading()` is `None` before the first sample, where `drawdown()` and
`max_drawdown()` returned zero. `PeakToTrough<i64>::checked_update` refuses
a fall that would overflow.

**`Jitter` is the RFC 3550 interarrival jitter estimator,** in the two
forms of the RFC's appendix A.8. Feed each packet's transit time.

```rust
// before
let mut jitter = Jitter::<f64>::builder().span(16).build()?;
let j = jitter.update(transit)?;
// after
let mut jitter = Jitter::<f64>::new();
let j = jitter.update(transit);         // Option<f64>, None for the first
```

- The gain is fixed at 1/16 and the estimate starts at zero, so values
  differ from 6.x, which seeded it with the first difference.
- `Jitter<i64>` keeps the estimate scaled and rounds as the RFC does.
- `checked_update` refuses NaN, infinity and a magnitude above
  `f64::MAX / 2` (`f64`), or a difference above `i64::MAX / 32` (`i64`).

**`ErrorRate` reports numbers, not a verdict.**

```rust
// before
let mut errors = ErrorRate::builder().span(100).threshold(0.05).build()?;
if let Some(Condition::Degraded) = errors.update(ok) { /* ... */ }
// after
let mut errors = ErrorRate::builder().span(100).build()?;
errors.update(ok);
if errors.smoothed_ratio().is_some_and(|r| r > 0.05) { /* ... */ }

let interval = errors.take();           // since the last take
interval.errors();                      // the count of errors (USE method)
interval.ratio();                       // the share that failed (SRE)
errors.total_errors();                  // since the start
```

### Time: the clocked types

The caller brings the clock, and a clocked type is generic over it, so an
instance lives on one clock. Physical time is a `Timestamp`:

| Clock | Means |
|---|---|
| `i128`, `i64` | nanoseconds |
| `Nanos`, `Micros`, `Millis`, `Seconds` | the named unit |
| `Instant` | the std monotonic clock |
| your own type | implement `Tick` with `Span = Duration` |

```rust
// before: u64 ticks in any unit
liveness.update(now);
// after: say what the number is
liveness.update(now_ns as i64);         // nanoseconds
liveness.update(Micros(now_us));        // or name the unit
liveness.update(Instant::now());        // a Liveness<Instant>
```

A raw `u64` is no longer a time. It is a plain count, a `Tick` for a model
such as `HawkesModel`, and a type bound by `Timestamp` will not accept
it. (`DecayAccum` has not moved yet and still takes `u64` ticks in the old
sense.)

Two things to expect at compile time:

- **An integer literal may need a suffix.** Where nothing else names the
  clock, `liveness.update(0)` is ambiguous now that both `i128` and `i64`
  are timestamps. Write `0_i64`, or name the type (`Liveness<i64>`).
- **`since` is a method of `Tick`.** Import `Tick` to call it on a
  concrete type. Generic code bound by `Timestamp` already has it.

`Clock`, `MonotonicClock`, `EpochClock` and `clock::elapsed` are deprecated.
The converted types take a tick directly, so with `Instant` you pass
`Instant::now()`. The two types still on `u64` ticks need a number from
your own clock until they convert, for example
`epoch.elapsed().as_nanos() as u64`.

**`Liveness`** follows Cassandra's failure detector and returns a number:

```rust
// before
let mut live = Liveness::builder().span(15).deadline_multiple(5).build()?;
if !live.check(now) { reconnect(); }
// after
let mut live = Liveness::builder().build()?;      // mean of the last 1,000 gaps
if live.check(now).is_some_and(|s| s.ratio() > 5.0) { reconnect(); }
```

`Suspicion` also gives `probability_alive()` (which needs `std` or `libm`),
`phi()` (Cassandra's scale), `silence()` and `mean_gap()`. The mean is over
a window of gaps, not an exponential average, so its values differ. The
type needs `alloc`.

**`EventRate`** counts events and reports on `take`:

```rust
// before
let mut rate = EventRate::builder().span(15).build()?;
rate.update(now);
let r = rate.rate();                    // 1 / the average gap
// after
let mut rate = EventRate::new(start);
rate.update();                          // reads no clock
let window = rate.take(now)?;           // on your timer
window.rate();                          // events per second, exact
window.load_average();                  // 1, 5 and 15 minute averages
```

`take` returns an error for a `now` that is not after the previous `take`.
`summary(now)` returns the window `take(now)` would, without closing it.
The old `rate()` was one over the average gap, which is not the same
quantity, so values change. `EventRate` needs `std` or `libm`.

**`WindowedMax`, `WindowedMin` and `MinMaxNorm`** take a second type
parameter, the clock, and the window as a `Duration`:

```rust
// before
let mut wm = WindowedMax::<f64>::new(1_000_000_000).unwrap();   // ticks
wm.update(now_ticks, value);
// after
let mut wm = WindowedMax::<f64, i128>::new(Duration::from_secs(1)).unwrap();
wm.update(now_ns, value);
```

A window of `Duration::MAX` means forever. A tick counter that wraps is no
longer supported; a `Timestamp` does not wrap.

**`CoDel`** takes the sojourn as a `Duration` and has no `f64` or `i64` form:

```rust
// before
let mut qd = CoDel::<i64>::builder().target(10_000).interval(100_000_000).build()?;
if let Some(Condition::Degraded) = qd.update(now, sojourn_ns) { slow_down(); }
// after
let mut qd = CoDel::<i128>::new(Duration::from_micros(10), Duration::from_millis(100))?;
if qd.update(now_ns, sojourn) == Condition::Degraded { slow_down(); }
```

There is no warm-up, as in RFC 8289, so `min_samples` and `is_primed()` are
gone and `update` returns the `Condition` directly.

**`PollSaturation` and `SojournSaturation`** take time and spans the same
way, and their summaries are read through methods:

```rust
// before
let mut sat = PollSaturation::new(50_000);            // budget in ticks
let behind: u64 = sat.on_work(now_ticks, 1);
let w = sat.take();
w.max_behind_ticks; w.messages_seen;
sojourn.update(wait as i64);
// after
let mut sat = PollSaturation::<Instant>::new(Duration::from_micros(50));
let behind: Duration = sat.on_work(Instant::now(), 1);
let w = sat.take();
w.max_behind(); w.messages_seen();
sojourn.update(dequeued.since(enqueued));             // a Duration
```

- **`summary()` peeks.** It returns the period so far and changes nothing,
  so you can alert between `take`s. The fields of `PollSummary` and
  `SojournSummary` are private; hand-written merges of two summaries go
  away in favor of peeking.
- **`max_backlog_messages()` counts only messages that queued behind
  another.** It used to include the first message after an empty poll, so
  a healthy thread read 1. It now reads 0.
- **`PollSaturation::on_work` wants this thread's own monotonic clock,**
  not a message's timestamp. `checked_on_work` reports a time before the
  floor.
- `SojournSummary::min_sojourn()` and `max_sojourn()` are `None` for an
  empty period (they were `u64::MAX` and 0).
- `count()` and `is_primed()` are removed from both. Read
  `summary().messages_seen()`.

`EventRate::load()` is renamed `load_average()`, and `Load` is
`LoadAverage`.

**`GammaPoisson` and `BetaBinomial`** are each two types now. The
estimator fits a parameter from data. The model takes a parameter and
says what to expect.

| 6.x | 7.0 estimator | 7.0 model |
|---|---|---|
| `GammaPoissonF64` | `PoissonEstimator<T>` | `PoissonModel<T>` |
| `BetaBinomialF64` | `BernoulliEstimator` | `BernoulliModel` |

```rust
// before
let mut gp = GammaPoissonF64::with_prior(2.0, 3.0)?;
gp.update(100, 10.0)?;                            // f64 exposure, Result
let rate = gp.rate();
let (lo, hi) = gp.credible_interval(0.95)?;       // Option<(f64, f64)>

// after
const NINETY_FIVE: Confidence = Confidence::new(0.95);   // checked at compile time

let mut est = PoissonEstimator::<i64>::builder().alpha(2.0).beta(3.0).build()?;
est.update(100, Duration::from_secs(10));         // a Duration on physical time
est.checked_update(100, exposure)?;               // refuses a bad exposure

let summary = est.summary();                      // everything about the fit
let rate = summary.rate();
let interval = summary.credible_interval(NINETY_FIVE);    // Option<CredibleInterval>
let interval = interval.expect("this prior always has one");
let (lo, hi) = (interval.lower(), interval.upper());

let model = est.model()?;                         // what to expect next
let count = model.expected(Duration::from_secs(5));
let range = model.interval(Duration::from_secs(5), NINETY_FIVE);
```

```rust
// before
let mut bb = BetaBinomialF64::new();
bb.update(true);
let p = bb.mean();
let (lo, hi) = bb.credible_interval(0.95)?;

// after
let mut est = BernoulliEstimator::builder().build()?;
est.update(true);
let summary = est.summary();
let p = summary.probability();
let interval = summary.credible_interval(NINETY_FIVE);    // Option<CredibleInterval>

// A model from a probability you already know.
let model = BernoulliModel::new(Probability::new(0.25));
let fills = model.expected(200);                  // 50.0
```

- **The estimator only takes data in.** It has `update`, `summary()`,
  `model()` and `reset()`, with `checked_update` on Poisson and
  `update_batch` on Bernoulli. Every reading is on the summary.
  `PoissonEstimator::model()` returns a `Result`: an error only after a
  corrupt exposure taken through plain `update`.
- **What moved where:**

  | 6.x | 7.0 |
  |---|---|
  | `gp.rate()`, `bb.mean()` | `summary.rate()`, `summary.probability()` |
  | `variance()` | `summary.variance()`, and `summary.standard_error()` |
  | `credible_interval(0.95)` | `summary.credible_interval(Confidence)` |
  | `total_count()`, `total_exposure()` | `summary.events()` (an exact `u64`), `summary.exposure()` |
  | `count()` | `summary.events()` on Poisson, `summary.trials()` on Bernoulli |
  | `successes()`, `failures()`, `total()` | `summary.successes()`, `failures()`, `trials()`, all exact `u64`s |
  | `mode()`, `is_primed()` | removed |
  | `new()`, `with_prior(a, b)`, `Default` | `builder().alpha(a).beta(b).build()`, prior (1, 1) by default |

- The Poisson rate is in events per unit of the clock: per second on a
  `Timestamp`. To keep a plain number as the exposure, use
  `PoissonEstimator::<f64>`.
- **The intervals are closed-form estimates** (Wilson and Hilferty for
  the rate, Abramowitz and Stegun 26.5.22 for the probability), in place
  of a normal approximation. They are far closer. At 95% with 10 events
  the old Poisson lower end was 18% off and this one is 0.14% off, and
  it is within one part in a million from a thousand events. At a
  thousand trials with a 1% rate the old Bernoulli interval was 18% off
  and this one is 0.23% off. They are not exact quantiles. For an exact
  interval on a small sample, use SciPy offline:
  `scipy.stats.gamma.interval(confidence, alpha + k, scale=1 / (beta + t))`
  or `scipy.stats.beta.interval(confidence, alpha + s, beta + f)`.
- **`credible_interval` takes a `Confidence` and returns an `Option`.**
  Make the level with `Confidence::new(level)`, which in a `const` is
  checked when the program compiles, or `Confidence::checked_new(level)?`
  for one known only at run time. The result is `None` only where there
  is too little evidence for the closed form, which the default prior
  never is. It returned `None` for a bad level and for no data alike.
- **An interval is a type, not a tuple:** `lower()`, `upper()`, `width()`,
  `midpoint()`, `contains(x)`. `CredibleInterval` is where the parameter
  lies given the prior and the data. `ConfidenceInterval`, from
  `summary.confidence_interval(..)`, is the classical one from the data
  alone. `PredictionInterval`, from a model, is where a future count
  will fall.
- **New on the summary: a test of the fit.** `dispersion()` and
  `p_value()` on Poisson say whether the counts scatter as a Poisson
  process does. `runs()`, `expected_runs()` and `p_value()` on Bernoulli
  say whether the outcomes come in streaks.
- **A zero exposure is refused by `checked_update`.** Through plain
  `update` it leaves the rate sound and the test of the fit NaN until
  `reset`. A Poisson process has no two events at one instant.

**`HawkesIntensity`** is now `HawkesModel`, in `estimation`
(`nexus_stats::estimation::HawkesModel`), and runs on any `Tick`. It is
the model of its family, as `PoissonModel` is: you give it `mu`, `alpha`
and `beta`. Its
rates are per unit of the clock, which is the second on a `Timestamp`.
Two ways to move old code:

- **Keep a `u64` clock and change only the name.** A `HawkesModel<u64>`
  counts in your ticks as before, so `mu`, `alpha` and `beta` stay per
  tick.
- **Move to a `Timestamp`** (`i64`, `Nanos`, `Micros`, an `Instant`). The
  rates become per second. If the old ticks were nanoseconds, multiply
  the old `mu`, `alpha` and `beta` by `1e9`. All three were per tick, and
  `alpha / beta` is unchanged.

### `WindowedMedian`

`update` returns the median for `f64` and `i64`, and the three quartile
readers are one:

```rust
// before
wm.update(x)?;                          // f64: Result<(), DataError>
let (q1, q3, iqr) = (wm.q1(), wm.q3(), wm.iqr());
// after
let median = wm.update(x);              // Option<T>
let q = wm.quartiles();                 // Option<Quartiles<T>>
let (q1, q3, iqr) = (q.map(|q| q.q1), q.map(|q| q.q3), q.map(|q| q.iqr()));
```

- Every quantile follows Hyndman and Fan's type 7, NumPy's and R's
  default, so `quantile`, `q1` and `q3` values change; `quantile(0.5)` is
  now `median()` at every length. `quartiles()` needs one sample, not four.
- A NaN is ignored by `update` and refused by `checked_update`; infinity
  is accepted.
- `quantile(q)` still panics on a NaN or out-of-range `q`;
  `checked_quantile(q)` returns the error instead.

### `Hampel` and `Kama`

Both gave values that no reference implementation gives, and both now
follow their sources. Expect different numbers from each.

**`Hampel`** is the published filter: one threshold, and an outlier is
replaced by the window median.

```rust
// before
let mut filter = HampelF64::builder()
    .window_size(21)
    .inner_threshold(2.0)
    .outer_threshold(3.5)
    .build()?;
let value = filter.update(x)?;                    // f64, a Result

// after
let mut filter = Hampel::builder().window_size(21).threshold(3.0).build()?;
if let Some(filtered) = filter.update(x) {        // None until the window is full
    let value = filtered.value();                 // always the filtered value
    if filtered.is_outlier() { /* x was replaced by the median */ }
}
```

- The middle zone is gone. Between the two old thresholds a sample was
  moved part of the way toward the median. No reference does that. A
  sample is now kept as it came or replaced by the median.
- `inner_threshold`, `outer_threshold` and `mad_scale` are replaced by
  `threshold`, default 3. The MAD scale is fixed at 1.4826.
- `update` returns `None` while the window fills, where it passed samples
  through. Use `.map_or(x, |f| f.value())` to keep the old pass-through.
- `update` reports whether the sample was an outlier, as the references
  do. `value()` returns the filtered value alone.
- With more than half the window one value, any sample that differs from
  the median is replaced. The old code passed it through. On data that
  repeats, such as a quote that sits still, the first moves away are
  replaced until they are more than half the window.
- The default window is 7, not 21.

**`Kama`** counts its period in price changes, as Kaufman's rule does.

```rust
// before
let mut kama = KamaF64::builder().window_size(10).build()?;
let value = kama.update(price)?;                  // Option<f64>, a Result
let ratio = kama.efficiency_ratio();

// after
let mut kama = Kama::builder().period(10).build()?;
if let Some(reading) = kama.update(price) {       // None until 11 prices
    let (value, ratio) = (reading.value, reading.efficiency_ratio);
}
let latest = kama.reading();                      // the same, without an update
```

- `window_size(n)` took the efficiency ratio over `n - 1` changes.
  `period(n)` takes it over `n`, as TA-Lib and Tulip do. `period(n - 1)`
  covers the same changes as before, though a flat window still reads
  differently (the next point).
- A flat window has an efficiency ratio of 1, not 0, so the average goes
  to a price that has stopped moving at the fast speed.
- `value()` and `efficiency_ratio()` are one `reading()`, a `KamaReading`.
- `min_samples` is removed. There is no value until `period + 1` prices
  have arrived, and the price that completes the window is the first.

On both, `update` returns no `Result`. `checked_update` refuses NaN and
infinity.

### `FirstDiff` and `SecondDiff`

`update` does the subtraction and returns `Option<T>` for either sample
type. The `f64` forms no longer validate or return a `Result`.

```rust
// Before
let change = diff.update(price)?;          // Result<Option<f64>, DataError>

// After
let change = diff.update(price);           // Option<f64>
```

A NaN sample gives a NaN difference for itself and the next sample (the
next two for `SecondDiff`), and nothing is left of it after that. There
is no `checked_update`, since no input damages the type. To keep a NaN
out, test the sample before the call.

### `CountBucket`, `TimeBucket` and `WeightBucket`

`BucketAccumulator` and `BucketPolicy` are gone. Each rule for closing a
bucket is its own type, with one method that takes what that rule needs.
Before, a call that did not match the policy never closed a bucket.

| Before | After |
|---|---|
| `BucketPolicy::Count(n)` with `update(value)` | `CountBucket::new(n)` with `update(value)` |
| `BucketPolicy::Ticks(n)` with `update_at(value, time)` | `TimeBucket::new(span, origin)` with `update(time, value)` |
| `BucketPolicy::Volume(v)` with `update_volume(value, volume)` | `WeightBucket::new(v)` with `checked_update(weight, value)` |
| `close()` | `take()` |
| `current_count()`, `current_sum()`, `is_primed()` | `summary()`, an `Option` of the open bucket |

`CountBucket::update` and `TimeBucket::update` do the arithmetic and
return no `Result`. Three things behave differently:

- **`TimeBucket`: buckets sit on a grid, and a late value is not in the
  bucket it closes.** `new` takes an origin, and bucket `k` runs from
  `origin + k * span`. Each bucket used to start at its first value, so
  the boundaries depended on when values arrived. A value in a later
  bucket closes the open one and is the first of its own, where it used
  to be added to the bucket it closed. Time is any `Timestamp`
  (nanoseconds as `i64` or `i128`, an `Instant`, or one of the named
  units) and the span a `Duration`, where they were raw `u64`s. A value
  whose time is before the last one taken is ignored, as every clocked
  type does, and `checked_update` reports it. It used to be added to
  the open bucket.
- **`WeightBucket`: a value is split at the threshold.** Each bucket holds
  exactly the threshold. Weight past it used to be dropped; now it goes on
  to the next bucket, and one value can close several. `checked_update`
  returns them as an iterator.
- **`WeightBucket`: the summary is weighted.** `WeightBucketSummary::mean`
  is the mean by weight and there is a `weight()`. It has no `sum()`.

```rust
// Before
if let Some(bucket) = buckets.update_volume(price, volume)? { /* ... */ }

// After
for bucket in buckets.checked_update(volume, price)? { /* ... */ }
```

`WeightBucket` has no unchecked `update`. Its weight decides how many
buckets close, so a bad one is a loop that does not end, not a wrong
number. `checked_update` refuses a weight that is negative, NaN, infinite,
or more than 2^63 buckets. `ClosedBuckets::len` says how many buckets a
value closed before they are read.

### `Percentile`

`update` does the arithmetic and returns nothing. It takes an `f64`,
`i64`, `u64` or `i128`, so integer latencies need no cast. The estimate
is an `f64` for all of them.

```rust
// Before
let mut p99 = Percentile::builder().percentile(0.99).build()?;
p99.update(latency_ns as f64)?;

// After
let mut p99 = Percentile::new(0.99)?;
p99.update(latency_ns);
```

A NaN or an infinity can stay in one of the five markers and spoil the
estimate from then on. `checked_update` refuses those, and a sample above
`1e240` in magnitude, and leaves the type unchanged. The estimates
themselves have not changed.

### `CovarianceMatrix` and `EwmCovariance`

Covariance matrices have their own crate, `nexus-stats-covariance`,
reached as `nexus_stats::covariance` behind the `covariance` feature (on
by default). The exponentially weighted estimator that was called
`statistics::CovarianceMatrix` is now `covariance::EwmCovariance`.
`covariance::CovarianceMatrix` is a new type with the old name: the
matrix as a value, which the estimator keeps and lends.

```rust
// Before
let mut cov = CovarianceMatrix::builder().dim(3).alpha(0.06).build()?;
cov.update(&returns)?;
let c = cov.covariance(0, 1);           // Option<f64>
let flat = cov.as_matrix();

// After
let mut cov = EwmCovariance::builder().dim(3).alpha(0.06).build()?;
cov.update(&returns);
if let Some(matrix) = cov.matrix() {    // &CovarianceMatrix, no copy
    let c = matrix.covariance(0, 1);    // f64
    let flat = matrix.as_slice();
}
```

| Before | After |
|---|---|
| `update` validated and returned a `Result` | `update` does the arithmetic; `checked_update` refuses a NaN, an infinity or a value above `1e120` |
| each reader returned an `Option` | `matrix()` is the one `Option`, and the readers on the matrix return numbers |
| `correlation` was `None` for a variance under `f64::EPSILON` | NaN where a variance is zero, as in NumPy and pandas |
| `as_matrix()` | `matrix()?.as_slice()` |
| `mean(i)`, from the first sample | `matrix()?.means()`, once there is a matrix: `min_samples`, at least 2 |

**The numbers change.** The old type gave a new sample the weight `alpha`
from the first one on and did not correct for bias: pandas'
`adjust=False, bias=True`. The default is now pandas' own default,
`adjust=True, bias=False`, which agrees with `EwmVar` on the diagonal.
For the old numbers, to within rounding:

```rust
let mut cov = EwmCovariance::builder().dim(3).alpha(0.06)
    .unadjusted().population().build()?;   // EwmCovariance<Unadjusted, Population>
```

The two choices are type parameters, since they decide what is computed.
The size and the decay are values on the builder.

New with it: a seed (`.seed(matrix)`, an estimate at once),
`reset_with_seed`,
`min_samples`, a decay by `span`, and on the matrix
`variance_of`, `covariance_of`, `times`, `row`, `diagonal`, `std_dev`,
`copy_from`, and `Serialize` and `Deserialize` behind the `serde` feature.

## 5. Checklist

1. Replace the names in tables 1 and 2, builders included.
2. Turbofish or annotate every constructor of a generic type.
3. Replace the removed types from table 3.
4. `cargo build`. What remains is section 4: `DeadBand::new` now returns
   `Result`, any `i64` `DeadBand` threshold changes type, `Adwin` /
   `PageHinkley` verdicts are `Option<bool>`, `Debounce::count()` is
   `consecutive()`, `Exp3::select` needs a `&mut` bandit, `TopK::top()`
   returns an iterator instead of filling a buffer, and the method renames in
   the section 1 tables (`intercept`, `count`, `interval`).
