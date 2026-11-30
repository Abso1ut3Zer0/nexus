#![cfg_attr(not(feature = "std"), no_std)]
#![warn(missing_docs)]

//! Covariance matrices for [`nexus-stats`](https://docs.rs/nexus-stats):
//! how several streams vary together.
//!
//! # Which type do I use?
//!
//! - [`CovarianceMatrix`]: a covariance matrix as a value. Build it from
//!   known numbers, or get one from an estimator, and read it: entries,
//!   correlations, the variance of a weighted sum, or the whole matrix as
//!   a slice for a linear algebra library.
//! - [`EwmCovariance`]: a covariance matrix that follows recent samples,
//!   updated and read on the same tick. It keeps a [`CovarianceMatrix`]
//!   and lends it with no copy.
//!
//! For one stream, `EwmVar` in the smoothing crate is the mean and
//! variance that follow recent samples, and for two over all samples,
//! `Covariance` in the core crate.
//!
//! # Built for small matrices
//!
//! A covariance matrix of many variables fitted from a limited number of
//! samples is mostly noise. That is a result of random matrix theory (the
//! Marchenko-Pastur law): unless there are many more samples than
//! variables, only the few largest directions of variation are real. The
//! usual practice is therefore several small matrices, each of variables
//! that belong together, and not one large one. These types are built for
//! that. A matrix is stored whole, `dim * dim` numbers, so that it can be
//! used at once.
//!
//! # Not a linear algebra library
//!
//! Nothing here factors, inverts or solves. A matrix hands over its
//! entries as one slice, which nalgebra, ndarray and faer each view in
//! place: see [`CovarianceMatrix`].
//!
//! # Features
//!
//! Every type needs `alloc`. Square roots (`std_dev`, `correlation`, a
//! decay by half-life) need `std` or `libm`. `serde` adds `Serialize` and
//! `Deserialize` to [`CovarianceMatrix`].

#[cfg(feature = "alloc")]
extern crate alloc;

#[cfg(feature = "alloc")]
mod ewm;
#[cfg(feature = "alloc")]
mod matrix;

#[cfg(feature = "alloc")]
pub use ewm::{
    Adjusted, Bias, EwmCovariance, EwmCovarianceBuilder, Population, Unadjusted, Unbiased,
    Weighting,
};
#[cfg(feature = "alloc")]
pub use matrix::CovarianceMatrix;

/// The errors of construction and of a checked update.
pub use nexus_stats_core::{ConfigError, DataError};

// Compile the README's examples as doctests.
#[cfg(all(doctest, feature = "std"))]
#[doc = include_str!("../README.md")]
struct ReadmeDoctests;
