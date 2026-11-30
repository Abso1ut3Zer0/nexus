# Type Matrix

Every public algorithm type: its numeric form, the Cargo feature it needs, and
the crate and module that own it. Module paths are under `nexus_stats::`; the
umbrella re-exports every sub-crate, so a type from `nexus-stats-detection` is
`nexus_stats::detection::Mosum` once the umbrella's `detection` feature (or
`full`) is on. The Feature column is the sub-crate's own gate: `—` is always
available, `alloc` is implied by `std`, `std|libm` means one of the two math
providers, `alloc + std|libm` means both.

Numeric forms:

- **`f64`**: a plain name, one instantiation.
- **`T: Sample`**: one generic type for `f64` and `i64` (`PeakHold<f64>`, `PeakHold<i64>`). On a type not yet migrated, `update` returns `Result` on `f64` (NaN and infinity rejected) and the plain value on `i64`. Name `T` at construction: `PeakHold::<i64>::builder()`.
- **`T: Float`**: one generic type for `f64` and `f32`; takes and returns `T`, accumulates in `f64`.
- **`T: Timestamp`**: physical time: `i128` or `i64` nanoseconds, `Nanos` / `Micros` / `Millis` / `Seconds`, an `Instant`, or your own type; one clock per value.
- **`T: Tick`**: any clock that only moves forward: a timestamp, a count (`u64`, `u32`), or a quantity such as volume (`f64`).
- **`u64` ticks**: the types not yet moved to `Timestamp`; the same clock for every stamp into one value.

See [Integer vs Float](../guides/integer-vs-float.md) for the caller rules and
[Migrating to 7.0](../guides/migrating-to-7.md) for the 6.x names.

## Change detection

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `Cusum` | `f64` | — | detection (`detection`) |
| `DistributionShift` | `f64` | `std\|libm` | detection (`detection`) |
| `Mosum` | `f64` | `alloc` | detection (`detection`) |
| `ShiryaevRoberts` | `f64` | `std\|libm` | detection (`detection`) |
| `MultiGate` | `f64` | — | detection (`detection`) |
| `RobustZScore<T>` | `T: Float` | — | detection (`detection`) |
| `AdaptiveThreshold` | `f64` | `std\|libm` | detection (`detection`) |
| `TrendAlert` | `f64` | — | detection (`detection`) |
| `PageHinkley` | `f64` | — | detection (`detection`) |
| `Adwin` | `f64` | `alloc + std\|libm` | detection (`detection`) |
| `Bocpd` | `f64` | `alloc + std\|libm` | detection (`detection`) |
| `DistDrift` | `f64` | `alloc + std\|libm` | detection (`detection`) |

## Smoothing

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `Ema` | `f64` | — | smoothing |
| `AsymEma` | `f64` | — | smoothing |
| `Slew` | `f64` | — | smoothing |
| `Holt` | `f64` | — | smoothing |
| `Kalman1d` | `f64` | — | regression (`estimation`) |
| `Spring` | `f64` | — | smoothing |
| `HuberEma` | `f64` | — | smoothing |
| `Kama` | `f64` | `alloc` | smoothing |
| `Hampel` | `f64` | `alloc` | smoothing |
| `WindowedMedian<T>` | `T: Sample` | `alloc` | smoothing |

## Statistics

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `Welford` | `f64` | — | core (`statistics`) |
| `Moments` | `f64` | — | core (`statistics`) |
| `EwmVar` | `f64` | — | smoothing |
| `Covariance` | `f64` | — | core (`statistics`) |
| `CovarianceMatrix` (a value, not an estimator) | `f64` | `alloc`; `serde` to read and write | covariance |
| `EwmCovariance<A, B>` (→ `&CovarianceMatrix`) | `&[f64]` | `alloc` | covariance |
| `HarmonicMean` | `f64` | — | core (`statistics`) |
| `Percentile` | `f64`, `i64`, `u64` or `i128` in (`Number`), `f64` out | — | core (`statistics`) |
| `Lpm` | `f64` | — | trading |
| `Cvar` | `f64` | — | trading |
| `HitRate` | `f64` pairs (signs compared) | — | regression (`regression`) |
| `CountBucket`, `TimeBucket<T>` (→ `BucketSummary`) | `f64`; `T: Timestamp` | — | core (`statistics`) |
| `WeightBucket` (→ `WeightBucketSummary`) | `f64` | — | core (`statistics`) |
| `Amihud` | `f64` | — | trading |
| `BipowerVariation` (→ `JumpDecomposition`) | `f64` | `std\|libm` | trading |
| `RollSpread` (→ `RollEstimate`) | `f64` | `std\|libm` | trading |
| `HalfLife` | `f64` | `std\|libm` | detection (`signal`) |
| `Hurst` | `f64` | `alloc + std\|libm` | detection (`signal`) |
| `VarianceRatio` (→ `VarianceRatioEstimate`) | `f64` | `alloc + std\|libm` | trading |
| `TwoScaleRv` (→ `TwoScaleEstimate`) | `f64` | `alloc + std\|libm` | trading |

## Normalization

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `MinMaxNorm<V, T>` | `V: Float`, `T: Timestamp` | — | normalization |
| `ZScoreNorm<T>` | `T: Float` | `std\|libm` | normalization |
| `QuantileNorm<T>` | `T: Float` | `alloc` | normalization |

## Monitoring

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `PeakToTrough<T>` | any `Copy + PartialOrd + Sub` | — | monitoring |
| `WindowedMax<V, T>`, `WindowedMin<V, T>` | `V: Sample`, `T: Timestamp` | — | monitoring |
| `PeakHold<T>` | `T: Sample` | — | monitoring |
| `CoDel<T>` | `T: Timestamp`; sojourn as `Duration` | — | monitoring |
| `Jitter<T>` | `f64`, `i64` | — | monitoring |
| `Liveness<T>` | `T: Timestamp` | `alloc` | monitoring |
| `EventRate<T>` | `T: Timestamp` | `std\|libm` | monitoring |
| `PollSaturation<T>` (→ `PollSummary`) | `T: Timestamp`, counts | — | monitoring |
| `SojournSaturation` (→ `SojournSummary`) | sojourn as `Duration` | — | monitoring |
| `ErrorRate` | `bool` outcomes | — | monitoring |
| `HawkesModel<T>` | `T: Tick` | `std\|libm` | regression (`estimation`) |
| `HawkesEstimator<T>` | `T: Tick`; event times, a window as the clock's span | `std\|libm` | regression (`estimation`) |

## Control

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `DeadBand<T>` | `T: Sample` | — | control (`control`) |
| `Hysteresis<T>` | `T: Sample` | — | control (`control`) |
| `LevelCrossing<T>` | `T: Sample` | — | control (`control`) |
| `FirstDiff<T>`, `SecondDiff<T>` | `T: Sample` | — | core (`statistics`) |
| `Debounce` | `u64` count | — | control (`control`) |
| `PeakDetector<T>` (→ `Peak<T>`) | `T: Sample` | — | control (`control`) |
| `BoolWindow` | `bool` | `alloc` | control (`control`) |

## Frequency

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `TopK<K>` | any `K: Eq + Hash`, `u64` counts | `alloc` | control (`frequency`) |
| `FlexProportionGlobal`, `FlexProportionLocal` | `u64` counts | — | control (`frequency`) |
| `DecayAccum` | `u64` ticks, `f64` weights | `std\|libm` | control (`frequency`) |

## Regression

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `LinearRegression`, `EwLinearRegression` | `f64` | — | regression (`regression`) |
| `PolynomialRegression`, `EwPolynomialRegression` | `f64` | — | regression (`regression`) |
| `ExponentialRegression`, `LogarithmicRegression`, `PowerRegression` (+ `Ew*`) | `f64` | `std\|libm` | regression (`regression`) |
| `LogisticRegression` | `f64` | `alloc + std\|libm` | regression (`regression`) |
| `KyleLambda` | `f64` | — | trading |
| `LaggedPredictor` | `f64` | `alloc + std\|libm` | regression (`regression`) |
| `SignalDecayCurve` | `f64` | `alloc + std\|libm` | regression (`regression`) |

## Learning and optimization

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `LmsFilter`, `NlmsFilter`, `RlsFilter` | `f64` | `alloc` | regression (`learning`) |
| `HuberRegression` | `f64` | `alloc` | regression (`learning`) |
| `OnlineKMeans` | `f64` | `alloc` | regression (`learning`) |
| `OnlineGd` | `f64` | `alloc` | regression (`learning`) |
| `AdaGrad`, `Adam` | `f64` | `alloc + std\|libm` | regression (`learning`) |
| `Ucb1`, `ThompsonBeta`, `ThompsonGamma`, `EpsilonGreedy`, `Exp3` | `f64` rewards | `alloc + std\|libm` | regression (`learning`) |

## Estimation and hypothesis testing

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `Kalman2d`, `Kalman3d` | `f64` | — | regression (`estimation`) |
| `BernoulliEstimator` | `bool` / `u64` counts | intervals, `standard_error`, `p_value`: `std\|libm` | regression (`estimation`) |
| `BernoulliModel` | a `Probability`; `u64` trials | interval: `std\|libm` | regression (`estimation`) |
| `PoissonEstimator<T>` | `T: Tick`; `u64` counts, exposure as the clock's span | intervals, `standard_error`, `p_value`: `std\|libm` | regression (`estimation`) |
| `PoissonModel<T>` | `T: Tick`; a rate, exposure as the clock's span | interval: `std\|libm` | regression (`estimation`) |
| `SprtBernoulli` | `bool` | `std\|libm` | detection (`estimation`) |
| `SprtGaussian` | `f64` | `std\|libm` | detection (`estimation`) |

## Signal analysis and information theory

| Type | Numeric | Feature | Crate (module) |
|------|---------|---------|----------------|
| `Autocorrelation` | `f64` | `alloc` | detection (`signal`) |
| `CrossCorrelation` | `f64` | `alloc` | detection (`signal`) |
| `Entropy` | category index | `alloc + std\|libm` | detection (`signal`) |
| `TransferEntropy` | bin indices | `alloc + std\|libm` | detection (`signal`) |
| `PredictiveInfoBound` | bin indices | `alloc + std\|libm` | detection (`signal`) |

## Clocks

| Type | What | Feature | Crate (module) |
|------|------|---------|----------------|
| `Tick`, `Span`, `Timestamp` | the clock traits; open | — | core (`clock`) |
| `Nanos`, `Micros`, `Millis`, `Seconds` | physical time in a named unit | — | core (`clock`) |
| `Clock`, `MonotonicClock`, `EpochClock` | deprecated `u64` clock sources | `std` for `MonotonicClock` | core (`clock`) |

## Feature-gated summary

| Feature | What it enables |
|---------|-----------------|
| `std` (default) | Hardware `sqrt` / `exp` / `ln`, the clocks, and `alloc` |
| `libm` | Pure Rust `sqrt` / `exp` / `ln` for `no_std`; the `std\|libm` rows above |
| `alloc` | Runtime-sized windows and buffers: MOSUM, WindowedMedian, KAMA, Hampel, BoolWindow, the correlations and entropies, the adaptive filters, optimizers and bandits, Hurst, VarianceRatio, TwoScaleRv, CovarianceMatrix, EwmCovariance, QuantileNorm |
