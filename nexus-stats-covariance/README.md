# nexus-stats-covariance

Covariance matrices for [nexus-stats](https://crates.io/crates/nexus-stats): how several streams vary together.

A matrix as a value you hold and read, and an estimator that keeps one up to date from a stream in fixed memory.

## Guarantees

- **Fixed memory.** A type allocates only when it is built. `update` never allocates.
- **Configuration is checked once, when the type is built,** and reported as a `ConfigError`. A seed is configuration.
- **`update` does the arithmetic and nothing else.** No validation, no `Result`. Floats follow IEEE 754, as `+` does.
- **`checked_update` protects the state.** It refuses a sample with a NaN, an infinity or a value above `1e120`, and leaves the whole sample out.
- **A reading is an `Option`.** `None` until there is an estimate, never a placeholder matrix.
- **A reader reports what the arithmetic gives,** NaN included where the true answer is undefined: the correlation with a variable that does not vary is NaN, as in NumPy and pandas.
- **A matrix is exactly symmetric.** Both triangles are stored and are the same bits, so a library that reads one triangle and a library that reads the other see the same matrix.
- **A published form is implemented as published.** `EwmCovariance` is pandas' `ewm(...).cov()`, and is tested against it for every combination of its options.

## Which type do I use?

- **CovarianceMatrix**: a covariance matrix as a value. Build it from known numbers or get one from an estimator, and read it: entries, correlations, the variance of a weighted sum, or the whole matrix as a slice.
- **EwmCovariance**: a covariance matrix that follows recent samples. It is updated and read on the same tick, and lends the matrix it keeps with no copy.

For one stream, `EwmVar` in `nexus-stats-smoothing` is the mean and variance that follow recent samples. For two streams over all samples, `Covariance` in `nexus-stats-core`.

## Example

```rust
use nexus_stats_covariance::{CovarianceMatrix, EwmCovariance};

// Follow three return streams, weighting recent samples more.
let mut live = EwmCovariance::builder().dim(3).span(60).build().unwrap();

let ticks = (0..100).map(|t| [f64::from(t % 7), f64::from(t % 5), f64::from(t % 3)]);
for returns in ticks {
    live.update(&returns);

    // None until there is an estimate.
    let Some(matrix) = live.matrix() else { continue };

    // The variance of a position, on the tick it was updated.
    let risk = matrix.variance_of(&[1.0, -0.5, 0.25]);
    let rho = matrix.correlation(0, 1);
    assert!(risk >= 0.0 && rho.abs() <= 1.0);
}

// Hold a matrix still while the live one moves on.
let mut held = CovarianceMatrix::zeros(3).unwrap();
held.copy_from(live.matrix().unwrap());
```

## Built for small matrices

A covariance matrix of many variables fitted from a limited number of samples is mostly noise. That is a result of random matrix theory (the Marchenko-Pastur law): unless there are many more samples than variables, only the few largest directions of variation are real.

The usual practice is therefore several small matrices, each of variables that belong together, and not one large one. These types are built for that. A matrix is stored whole, `dim * dim` numbers, and `EwmCovariance` writes all of them on each update, which is what lets the matrix be used at once.

## With a linear algebra library

Nothing here factors, inverts or solves. `CovarianceMatrix::as_slice` is the whole matrix, `dim * dim` numbers row by row. A symmetric matrix reads the same by rows and by columns, so a library views it in place whichever order it uses:

```rust,ignore
let view = nalgebra::DMatrixView::from_slice(matrix.as_slice(), dim, dim);
let view = ndarray::ArrayView2::from_shape((dim, dim), matrix.as_slice())?;
let view = faer::MatRef::from_row_major_slice(matrix.as_slice(), dim, dim);
```

No copy is made, and this crate depends on none of them. Nothing checks that a matrix is positive semi-definite: a Cholesky factorization does, and reports it.

## The two choices in `EwmCovariance`

Its two type parameters are pandas' two options, with pandas' defaults. They are part of the type because they decide what is computed, which is fixed for a kind of data. What is tuned for each instance, the size and the decay, is a value on the builder.

| Parameter | Values | pandas | Builder |
|---|---|---|---|
| Weighting | `Adjusted` (default), `Unadjusted` | `adjust=True`, `adjust=False` | `.unadjusted()` |
| Estimate | `Unbiased` (default), `Population` | `bias=False`, `bias=True` | `.population()` |

```rust
use nexus_stats_covariance::{EwmCovariance, Population, Unadjusted};

let classic: EwmCovariance<Unadjusted, Population> = EwmCovariance::builder()
    .dim(3)
    .alpha(0.06)
    .unadjusted()
    .population()
    .build()
    .unwrap();
assert_eq!(classic.dim(), 3);
```

## Starting from a known matrix

A matrix from a file, a replay or another process can seed the estimator. There is an estimate at once, and new samples blend into it as into a long history.

```rust
use nexus_stats_covariance::{CovarianceMatrix, EwmCovariance};

let known = CovarianceMatrix::from_rows(&[[4.0, 1.0], [1.0, 9.0]]).unwrap();
let live = EwmCovariance::builder().halflife(120.0).seed(known).build().unwrap();
assert!(live.matrix().is_some());
```

## Features

| Feature | Default | Enables |
|---------|---------|---------|
| `std` | yes | Hardware `sqrt`; implies `alloc` |
| `alloc` | no (implied by `std`) | Every type here |
| `libm` | no | Pure Rust `sqrt` for `no_std`: `std_dev`, `correlation`, a decay by half-life |
| `serde` | no | `Serialize` and `Deserialize` for `CovarianceMatrix`, in a self-describing format such as JSON |

`ConfigError` and `DataError` are re-exported, so this crate can be used without depending on `nexus-stats-core` directly.

## Usage

Enable the `covariance` feature on `nexus-stats` for unified import paths:

```rust,ignore
use nexus_stats::covariance::{CovarianceMatrix, EwmCovariance};
```

Or depend on this crate directly:

```rust
use nexus_stats_covariance::{CovarianceMatrix, EwmCovariance};
```

## License

Licensed under either of [Apache License, Version 2.0](LICENSE-APACHE) or [MIT license](LICENSE-MIT) at your option.
