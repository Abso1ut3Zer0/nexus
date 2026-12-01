# Changelog

All notable changes to nexus-stats-covariance are documented here.

The format is based on [Keep a Changelog](https://keepachangelog.com/),
and this project adheres to [Semantic Versioning](https://semver.org/),
with the project-specific allowance that a minor bump may carry small,
narrowly-scoped breaking changes when external blast radius is
contained.

## [Unreleased]

### Changed (internal)

- `EwmCovariance` keeps its weight in the shared `Weight` part and the
  sums of its weights in the new `WeightSums`, which `EwmVar` shares. No
  change in results.

### Added

- The crate, for covariance matrices. It takes over from
  `nexus-stats-core`'s `CovarianceMatrix`, an exponentially weighted
  estimator, which is split into the two types here.
- **`CovarianceMatrix`**: a covariance matrix as a value, not an
  estimator. Build one with `from_rows`, `from_slice` or `zeros`, add
  `with_means`, and read it: `as_slice` (the whole `dim * dim`, both
  triangles the same bits, for a linear algebra library to view in
  place), `row`, `diagonal`, `means`, `covariance`, `variance`,
  `std_dev`, `correlation` (NaN where a variance is zero, as in NumPy
  and pandas), `variance_of` (`wᵀΣw`), `covariance_of` (`uᵀΣv`), `times`
  (`Σw`) and `copy_from`. Construction checks that it is square, finite,
  symmetric to within rounding and has no negative variance, and checks
  the size before allocating. It does not check that it is positive
  semi-definite.
- **`EwmCovariance<A = Adjusted, B = Unbiased>`**: a covariance matrix
  that follows recent samples. It keeps a whole `CovarianceMatrix` and
  `matrix()` lends it with no copy, to read or to pass to a linear
  algebra library on the tick it was updated. The recurrence is pandas'
  `ewm(...).cov()`, tested against it for all four combinations of its
  two options, which are the type parameters: `Adjusted` or `Unadjusted`
  (`adjust`), and `Unbiased` or `Population` (`bias`), with pandas'
  defaults. The builder sets them with `.unadjusted()` and
  `.population()`. The old type computed `Unadjusted` and `Population`.
  `update` does the arithmetic and `checked_update` refuses a NaN, an
  infinity or a value above `1e120`, leaving the whole sample out. A
  decay by `alpha`, `halflife` or `span`, `min_samples`, a `seed` matrix
  that gives an estimate at once, `reset` and `reset_with_seed`. A seed
  is checked where it is given.
- A `serde` feature: `Serialize` and `Deserialize` for `CovarianceMatrix`
  in a self-describing format such as JSON, reading the entries as one
  list or as rows and running the constructors' checks. A key it does
  not know is refused, and so is writing a matrix that is not finite,
  which could not be read back.
- `ConfigError` and `DataError` are re-exported, so the crate can be used
  without a direct dependency on `nexus-stats-core`.
