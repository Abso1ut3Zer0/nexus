//! A covariance matrix as a value: built from known numbers or produced by
//! an estimator, then read.

use alloc::boxed::Box;
use alloc::vec;
use nexus_stats_core::ConfigError;
use nexus_stats_core::math::MulAdd;

/// A covariance matrix of `dim` variables, with their means if known.
///
/// This is the matrix as a value you hold and read. It does not estimate
/// anything: build it from known numbers with [`from_rows`](Self::from_rows)
/// or [`from_slice`](Self::from_slice), or get one from an estimator such
/// as [`EwmCovariance`](crate::EwmCovariance).
///
/// # Size
///
/// It is stored whole, `dim * dim` numbers, and meant for a modest number
/// of variables. A covariance matrix of many variables fitted from a
/// limited number of samples is mostly noise (the Marchenko-Pastur result
/// of random matrix theory), so the usual practice is several small
/// matrices of variables that belong together, not one large one.
///
/// # With a linear algebra library
///
/// The matrix does not factor, invert or solve. [`as_slice`](Self::as_slice)
/// is `dim * dim` numbers, row by row, with both triangles filled and
/// exactly equal. A symmetric matrix reads the same by rows and by columns,
/// so a library can view the slice in place whichever order it uses:
///
/// ```text
/// nalgebra::DMatrixView::from_slice(matrix.as_slice(), dim, dim)
/// ndarray::ArrayView2::from_shape((dim, dim), matrix.as_slice())
/// faer::MatRef::from_row_major_slice(matrix.as_slice(), dim, dim)
/// ```
///
/// Nothing checks that the matrix is positive semi-definite. A
/// factorization does, and reports it.
///
/// # From a file
///
/// With the `serde` feature it reads and writes in a self-describing
/// `serde` format, such as JSON. A format that does not carry its own
/// structure, such as bincode, cannot tell the two shapes apart and is
/// not supported. The entries are one list of `dim * dim` with a `dim`,
/// or a list of rows, and `means` is optional:
///
/// ```json
/// { "dim": 2, "values": [4.0, 1.0, 1.0, 9.0], "means": [0.5, -0.5] }
/// { "values": [[4.0, 1.0], [1.0, 9.0]] }
/// ```
///
/// Reading runs the same checks as the constructors, and refuses a key
/// it does not know. Writing refuses a matrix that is not finite, which
/// could not be read back.
///
/// # Examples
///
/// ```
/// use nexus_stats_covariance::CovarianceMatrix;
///
/// let matrix = CovarianceMatrix::from_rows(&[[4.0, 1.0], [1.0, 9.0]]).unwrap();
/// assert_eq!(matrix.variance(1), 9.0);
/// assert_eq!(matrix.covariance(0, 1), 1.0);
///
/// // The variance of holding 1 of the first and 2 of the second.
/// assert_eq!(matrix.variance_of(&[1.0, 2.0]), 4.0 + 2.0 * 2.0 * 1.0 + 4.0 * 9.0);
/// ```
#[derive(Clone, PartialEq)]
pub struct CovarianceMatrix {
    dim: usize,
    /// `dim * dim` entries, row by row, then `dim` means.
    data: Box<[f64]>,
    has_means: bool,
}

impl CovarianceMatrix {
    /// A matrix of zeros, to be filled by [`copy_from`](Self::copy_from):
    /// one to hold still while an estimator's own moves on.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` if `dim` is zero, or too large for its
    /// square to be a length.
    pub fn zeros(dim: usize) -> Result<Self, ConfigError> {
        if dim == 0 {
            return Err(ConfigError::Invalid("CovarianceMatrix dim must be > 0"));
        }
        let Some(len) = entries_in(dim).and_then(|entries| entries.checked_add(dim)) else {
            return Err(ConfigError::Invalid("CovarianceMatrix dim is too large"));
        };
        Ok(Self {
            dim,
            data: vec![0.0; len].into_boxed_slice(),
            has_means: false,
        })
    }

    /// A matrix from its `dim * dim` entries, row by row.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` unless there are `dim * dim` finite entries
    /// that are symmetric to within rounding, with no negative variance on
    /// the diagonal. The entry above the diagonal is the one kept for both
    /// sides.
    pub fn from_slice(dim: usize, values: &[f64]) -> Result<Self, ConfigError> {
        // Before allocating: `dim` may come from a file.
        if entries_in(dim) != Some(values.len()) {
            return Err(ConfigError::Invalid(
                "CovarianceMatrix needs dim * dim entries",
            ));
        }
        let mut matrix = Self::zeros(dim)?;
        matrix.data[..dim * dim].copy_from_slice(values);
        matrix.check_and_mirror()?;
        Ok(matrix)
    }

    /// A matrix from its rows.
    ///
    /// # Errors
    ///
    /// As [`from_slice`](Self::from_slice), and if a row's length is not
    /// the number of rows.
    pub fn from_rows<R: AsRef<[f64]>>(rows: &[R]) -> Result<Self, ConfigError> {
        let dim = rows.len();
        // Before allocating: the rows may come from a file.
        if !rows.iter().all(|row| row.as_ref().len() == dim) {
            return Err(ConfigError::Invalid(
                "CovarianceMatrix needs as many columns as rows",
            ));
        }
        let mut matrix = Self::zeros(dim)?;
        for (row, into) in rows.iter().zip(matrix.data.chunks_exact_mut(dim)) {
            into.copy_from_slice(row.as_ref());
        }
        matrix.check_and_mirror()?;
        Ok(matrix)
    }

    /// The same matrix with the variables' means.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` unless there are `dim` finite means.
    pub fn with_means(mut self, means: &[f64]) -> Result<Self, ConfigError> {
        let valid = means.len() == self.dim && means.iter().all(|mean| mean.is_finite());
        if !valid {
            return Err(ConfigError::Invalid(
                "CovarianceMatrix needs dim finite means",
            ));
        }
        self.data[self.dim * self.dim..].copy_from_slice(means);
        self.has_means = true;
        Ok(self)
    }

    /// How many variables.
    #[inline]
    #[must_use]
    pub fn dim(&self) -> usize {
        self.dim
    }

    /// Every entry, row by row: `dim * dim` numbers. Both triangles are
    /// filled and exactly equal.
    #[inline]
    #[must_use]
    pub fn as_slice(&self) -> &[f64] {
        &self.data[..self.dim * self.dim]
    }

    /// One variable's covariances with each of the others.
    ///
    /// # Panics
    ///
    /// If `i` is not less than `dim`.
    #[inline]
    #[must_use]
    pub fn row(&self, i: usize) -> &[f64] {
        assert!(i < self.dim, "CovarianceMatrix index out of range");
        &self.data[i * self.dim..(i + 1) * self.dim]
    }

    /// The variables' means, or `None` if the matrix was built without
    /// them.
    #[inline]
    #[must_use]
    pub fn means(&self) -> Option<&[f64]> {
        if !self.has_means {
            return None;
        }
        Some(&self.data[self.dim * self.dim..])
    }

    /// The variances, in order: the diagonal.
    #[inline]
    pub fn diagonal(&self) -> impl Iterator<Item = f64> + '_ {
        self.as_slice().iter().step_by(self.dim + 1).copied()
    }

    /// The covariance of variables `i` and `j`.
    ///
    /// # Panics
    ///
    /// If either is not less than `dim`.
    #[inline]
    #[must_use]
    pub fn covariance(&self, i: usize, j: usize) -> f64 {
        self.row(i)[j]
    }

    /// The variance of variable `i`.
    ///
    /// # Panics
    ///
    /// If `i` is not less than `dim`.
    #[inline]
    #[must_use]
    pub fn variance(&self, i: usize) -> f64 {
        self.covariance(i, i)
    }

    /// The standard deviation of variable `i`.
    ///
    /// # Panics
    ///
    /// If `i` is not less than `dim`.
    #[cfg(any(feature = "std", feature = "libm"))]
    #[inline]
    #[must_use]
    pub fn std_dev(&self, i: usize) -> f64 {
        nexus_stats_core::math::sqrt(self.variance(i))
    }

    /// The correlation of variables `i` and `j`. NaN if either has no
    /// variance, as in NumPy and pandas.
    ///
    /// # Panics
    ///
    /// If either is not less than `dim`.
    #[cfg(any(feature = "std", feature = "libm"))]
    #[inline]
    #[must_use]
    pub fn correlation(&self, i: usize, j: usize) -> f64 {
        use nexus_stats_core::math::{at_least, at_most};
        // Two roots: the product of the variances can overflow.
        let scale = self.std_dev(i) * self.std_dev(j);
        // Undefined, whatever the covariance over it would come to.
        let varies = scale > 0.0;
        if !varies {
            return f64::NAN;
        }
        // Rounding can leave the quotient just outside [-1, 1].
        at_most(at_least(self.covariance(i, j) / scale, -1.0), 1.0)
    }

    /// The variance of a weighted sum of the variables: `wᵀ Σ w`.
    ///
    /// # Panics
    ///
    /// If `weights` does not have `dim` entries.
    #[inline]
    #[must_use]
    pub fn variance_of(&self, weights: &[f64]) -> f64 {
        self.covariance_of(weights, weights)
    }

    /// The covariance of two weighted sums of the variables: `uᵀ Σ v`.
    ///
    /// # Panics
    ///
    /// If either does not have `dim` entries.
    #[must_use]
    pub fn covariance_of(&self, u: &[f64], v: &[f64]) -> f64 {
        assert_eq!(u.len(), self.dim, "weights must have dim entries");
        self.times(v)
            .zip(u)
            .fold(0.0, |sum, (row, weight)| weight.fma(row, sum))
    }

    /// The matrix times a vector, `Σ w`, one entry at a time: each
    /// variable's covariance with the weighted sum.
    ///
    /// # Panics
    ///
    /// If `weights` does not have `dim` entries.
    pub fn times<'a>(&'a self, weights: &'a [f64]) -> impl Iterator<Item = f64> + 'a {
        assert_eq!(weights.len(), self.dim, "weights must have dim entries");
        self.as_slice()
            .chunks_exact(self.dim)
            .map(|row| dot(row, weights))
    }

    /// Takes the entries and means of `other`, without allocating.
    ///
    /// # Panics
    ///
    /// If the two differ in `dim`.
    pub fn copy_from(&mut self, other: &Self) {
        assert_eq!(self.dim, other.dim, "CovarianceMatrix dims differ");
        self.data.copy_from_slice(&other.data);
        self.has_means = other.has_means;
    }

    /// The entries and the means, for an estimator to write. The caller
    /// keeps the two triangles equal.
    #[inline]
    pub(crate) fn parts_mut(&mut self) -> (&mut [f64], &mut [f64]) {
        self.data.split_at_mut(self.dim * self.dim)
    }

    /// Whether the means are known.
    #[inline]
    pub(crate) fn set_has_means(&mut self, has_means: bool) {
        self.has_means = has_means;
    }

    /// Checks the entries, and copies the upper triangle over the lower.
    fn check_and_mirror(&mut self) -> Result<(), ConfigError> {
        let dim = self.dim;
        let values = &mut self.data[..dim * dim];
        if !values.iter().all(|value| value.is_finite()) {
            return Err(ConfigError::Invalid(
                "CovarianceMatrix entries must be finite",
            ));
        }
        // The whole diagonal first: the symmetry check reads it.
        if values
            .iter()
            .step_by(dim + 1)
            .any(|&variance| variance < 0.0)
        {
            return Err(ConfigError::Invalid(
                "CovarianceMatrix has a negative variance",
            ));
        }
        for i in 0..dim {
            for j in i + 1..dim {
                let (upper, lower) = (values[i * dim + j], values[j * dim + i]);
                let variances = (values[i * dim + i], values[j * dim + j]);
                if !symmetric(upper, lower, variances) {
                    return Err(ConfigError::Invalid("CovarianceMatrix is not symmetric"));
                }
                values[j * dim + i] = upper;
            }
        }
        Ok(())
    }
}

impl core::fmt::Debug for CovarianceMatrix {
    /// The size and the variances. The entries are `dim * dim` numbers.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("CovarianceMatrix")
            .field("dim", &self.dim)
            .field("variances", &DebugDiagonal(self))
            .field("means", &self.means())
            .finish_non_exhaustive()
    }
}

struct DebugDiagonal<'a>(&'a CovarianceMatrix);

impl core::fmt::Debug for DebugDiagonal<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_list().entries(self.0.diagonal()).finish()
    }
}

/// The serialized form: the size, the entries and the means.
#[cfg(feature = "serde")]
mod wire {
    use super::CovarianceMatrix;
    use alloc::vec::Vec;
    use serde::de::Error;
    use serde::{Deserialize, Deserializer, Serialize, Serializer};

    #[derive(Serialize)]
    struct Written<'a> {
        dim: usize,
        values: &'a [f64],
        #[serde(skip_serializing_if = "Option::is_none")]
        means: Option<&'a [f64]>,
    }

    /// A misspelt key is an error, not a matrix without its means.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Read {
        #[serde(default)]
        dim: Option<usize>,
        values: Entries,
        #[serde(default)]
        means: Option<Vec<f64>>,
    }

    /// The entries as one list of `dim * dim`, or as a list of rows.
    #[derive(Deserialize)]
    #[serde(untagged)]
    enum Entries {
        Flat(Vec<f64>),
        Rows(Vec<Vec<f64>>),
    }

    impl Serialize for CovarianceMatrix {
        /// Refuses a matrix that reading would refuse: one with a NaN or
        /// an infinity, which an unchecked update can leave.
        fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
            if !self.data.iter().all(|value| value.is_finite()) {
                return Err(serde::ser::Error::custom(
                    "CovarianceMatrix entries must be finite",
                ));
            }
            let written = Written {
                dim: self.dim(),
                values: self.as_slice(),
                means: self.means(),
            };
            written.serialize(serializer)
        }
    }

    impl<'de> Deserialize<'de> for CovarianceMatrix {
        /// Runs the checks of the constructors.
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            let read = Read::deserialize(deserializer)?;
            let matrix = match (&read.values, read.dim) {
                (Entries::Flat(_), None) => return Err(D::Error::missing_field("dim")),
                (Entries::Flat(values), Some(dim)) => Self::from_slice(dim, values),
                (Entries::Rows(rows), Some(dim)) if dim != rows.len() => {
                    return Err(D::Error::custom("dim is not the number of rows"));
                }
                (Entries::Rows(rows), _) => Self::from_rows(rows),
            };
            let matrix = matrix.map_err(D::Error::custom)?;
            let Some(means) = read.means else {
                return Ok(matrix);
            };
            matrix.with_means(&means).map_err(D::Error::custom)
        }
    }
}

/// How many rounding errors apart two entries that should be equal may be.
const SYMMETRY_ULPS: f64 = 8.0;

/// Whether two entries across the diagonal are the same to within
/// rounding: of their own size, or for an entry near zero, of the size of
/// its two variances. No squares, which overflow.
fn symmetric(upper: f64, lower: f64, variances: (f64, f64)) -> bool {
    let gap = (upper - lower).abs();
    let tolerance = SYMMETRY_ULPS * f64::EPSILON;
    if gap <= tolerance * upper.abs().max(lower.abs()) {
        return true;
    }
    // gap^2 <= tolerance^2 * s_ii * s_jj, as two quotients, with the
    // variances either way round: the answer must not depend on which
    // variable is first.
    let apart = gap / tolerance;
    within(apart, variances.0, variances.1) || within(apart, variances.1, variances.0)
}

/// Whether `apart / divided <= over / apart`. A quotient that overflows,
/// or a variance of zero, settles nothing.
fn within(apart: f64, divided: f64, over: f64) -> bool {
    let (needed, allowed) = (apart / divided, over / apart);
    needed.is_finite() && allowed > 0.0 && needed <= allowed
}

/// `dim * dim`, if it is a length.
fn entries_in(dim: usize) -> Option<usize> {
    dim.checked_mul(dim)
}

/// The sum of the products of two slices of one length.
#[inline]
fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).fold(0.0, |sum, (&x, &y)| x.fma(y, sum))
}

#[cfg(test)]
#[allow(clippy::float_cmp, clippy::suboptimal_flops)]
mod tests {
    use super::*;
    use alloc::format;
    use alloc::vec::Vec;

    fn three() -> CovarianceMatrix {
        CovarianceMatrix::from_rows(&[[4.0, 1.0, -2.0], [1.0, 9.0, 0.5], [-2.0, 0.5, 16.0]])
            .unwrap()
    }

    #[test]
    fn reads_what_it_was_built_from() {
        let matrix = three();
        assert_eq!(matrix.dim(), 3);
        assert_eq!(matrix.as_slice().len(), 9);
        assert_eq!(matrix.row(2), [-2.0, 0.5, 16.0]);
        assert_eq!(matrix.covariance(0, 2), -2.0);
        assert_eq!(matrix.covariance(2, 0), -2.0);
        assert_eq!(matrix.variance(1), 9.0);
        assert_eq!(matrix.diagonal().collect::<Vec<_>>(), [4.0, 9.0, 16.0]);
        assert_eq!(matrix.means(), None);
    }

    #[test]
    fn rows_and_a_flat_slice_build_the_same_matrix() {
        let flat = [4.0, 1.0, -2.0, 1.0, 9.0, 0.5, -2.0, 0.5, 16.0];
        assert_eq!(CovarianceMatrix::from_slice(3, &flat).unwrap(), three());
        let nested: Vec<Vec<f64>> = flat.chunks(3).map(<[f64]>::to_vec).collect();
        assert_eq!(CovarianceMatrix::from_rows(&nested).unwrap(), three());
    }

    #[cfg(any(feature = "std", feature = "libm"))]
    #[test]
    fn correlation_and_standard_deviation() {
        let matrix = three();
        assert_eq!(matrix.std_dev(2), 4.0);
        assert_eq!(matrix.correlation(0, 1), 1.0 / 6.0);
        assert_eq!(matrix.correlation(0, 2), -0.25);
        assert_eq!(matrix.correlation(1, 1), 1.0);
    }

    /// A variable that does not vary has no correlation, as in NumPy.
    #[cfg(any(feature = "std", feature = "libm"))]
    #[test]
    fn no_variance_has_no_correlation() {
        let matrix = CovarianceMatrix::from_rows(&[[4.0, 0.0], [0.0, 0.0]]).unwrap();
        assert!(matrix.correlation(0, 1).is_nan());
        assert!(matrix.correlation(1, 1).is_nan());
        assert_eq!(matrix.correlation(0, 0), 1.0);

        // Nor with a covariance over it, which no data gives but a
        // hand-built matrix can.
        for covariance in [1.0, -1.0] {
            let rows = [[0.0, covariance], [covariance, 4.0]];
            let matrix = CovarianceMatrix::from_rows(&rows).unwrap();
            assert!(matrix.correlation(0, 1).is_nan());
        }
    }

    #[test]
    fn weighted_sums() {
        let matrix = three();
        let (u, v) = ([1.0, 2.0, 0.0], [0.0, 1.0, -1.0]);
        // Σ v, by hand.
        assert_eq!(matrix.times(&v).collect::<Vec<_>>(), [3.0, 8.5, -15.5]);
        assert_eq!(matrix.covariance_of(&u, &v), 3.0 + 2.0 * 8.5);
        assert_eq!(matrix.covariance_of(&v, &u), matrix.covariance_of(&u, &v));
        // 4 + 4 * 9 + 2 * 2 * 1
        assert_eq!(matrix.variance_of(&u), 44.0);
        // One variable alone is its variance.
        assert_eq!(matrix.variance_of(&[0.0, 0.0, 1.0]), 16.0);
    }

    #[test]
    fn means_are_kept_when_given() {
        let matrix = three().with_means(&[1.0, -2.0, 0.5]).unwrap();
        assert_eq!(matrix.means(), Some(&[1.0, -2.0, 0.5][..]));
        assert_eq!(matrix.as_slice(), three().as_slice());
        assert!(three().with_means(&[1.0, 2.0]).is_err());
        assert!(three().with_means(&[1.0, f64::NAN, 2.0]).is_err());
    }

    #[test]
    fn copy_from_takes_everything_and_keeps_its_buffer() {
        let source = three().with_means(&[1.0, 2.0, 3.0]).unwrap();
        let mut target = CovarianceMatrix::zeros(3).unwrap();
        let buffer = target.as_slice().as_ptr();
        target.copy_from(&source);
        assert_eq!(target, source);
        assert_eq!(target.as_slice().as_ptr(), buffer);

        target.copy_from(&three());
        assert_eq!(target.means(), None);
    }

    /// The two triangles are the same bits, whatever was passed in.
    #[test]
    fn both_triangles_are_exactly_equal() {
        let above = 0.1 + 0.2;
        let below = 0.3;
        assert_ne!(above, below);
        let matrix = CovarianceMatrix::from_rows(&[[1.0, above], [below, 1.0]]).unwrap();
        assert_eq!(matrix.covariance(0, 1).to_bits(), above.to_bits());
        assert_eq!(matrix.covariance(1, 0).to_bits(), above.to_bits());
    }

    /// An entry near zero is judged at the size of its variances.
    #[test]
    fn symmetry_allows_rounding_and_no_more() {
        let rounded = CovarianceMatrix::from_rows(&[[1e6, 1e-12], [-1e-12, 1e6]]);
        assert!(rounded.is_ok());
        let apart = CovarianceMatrix::from_rows(&[[1.0, 0.5], [0.500_000_1, 1.0]]);
        assert!(apart.is_err());
        let flipped = CovarianceMatrix::from_rows(&[[1.0, 0.5], [-0.5, 1.0]]);
        assert!(flipped.is_err());
    }

    /// Where a square would overflow, the check still holds.
    #[test]
    fn symmetry_holds_at_large_magnitudes() {
        let flipped = CovarianceMatrix::from_rows(&[[1.0, 1e160], [-1e160, 1.0]]);
        assert!(flipped.is_err());
        let apart = CovarianceMatrix::from_rows(&[[1e200, 1e199], [2e199, 1e200]]);
        assert!(apart.is_err());
        let same = CovarianceMatrix::from_rows(&[[1e200, 1e160], [1e160, 1e200]]);
        assert!(same.is_ok());
        // Rounding at the size of large variances, around a zero.
        let rounded = CovarianceMatrix::from_rows(&[[1e200, 1e184], [-1e184, 1e200]]);
        assert!(rounded.is_ok());

        // A quotient that underflows beside a variance of zero, or two
        // that overflow, do not pass for agreement.
        let beside_zero = CovarianceMatrix::from_rows(&[[1e300, 1e-39], [0.0, 0.0]]);
        assert!(beside_zero.is_err());
        let far_apart = CovarianceMatrix::from_rows(&[[5e-324, 8.9e-19], [0.0, 5e306]]);
        assert!(far_apart.is_err());

        // The same pair is judged the same whichever variable is first.
        let gap = 1e-11 * 8.0 * f64::EPSILON;
        let small_first = CovarianceMatrix::from_rows(&[[1e-320, gap], [0.0, 1e300]]);
        let large_first = CovarianceMatrix::from_rows(&[[1e300, gap], [0.0, 1e-320]]);
        assert!(small_first.is_ok() && large_first.is_ok());
    }

    /// A size whose square is not a length, or is not the number of
    /// entries given, is refused before anything is allocated.
    #[test]
    fn a_size_that_does_not_fit_the_entries_is_refused() {
        assert!(CovarianceMatrix::zeros(usize::MAX).is_err());
        assert!(CovarianceMatrix::from_slice(usize::MAX, &[1.0]).is_err());
        assert!(CovarianceMatrix::from_slice(1 << 40, &[]).is_err());
        let rows = alloc::vec![[0.0_f64; 0]; 100_000];
        assert!(CovarianceMatrix::from_rows(&rows).is_err());
    }

    #[test]
    fn refuses_what_is_not_a_covariance_matrix() {
        assert!(CovarianceMatrix::zeros(0).is_err());
        assert!(CovarianceMatrix::from_slice(2, &[1.0, 0.0, 0.0]).is_err());
        assert!(CovarianceMatrix::from_rows(&[[1.0, 0.0], [0.0, -1.0]]).is_err());
        assert!(CovarianceMatrix::from_rows(&[[1.0, f64::NAN], [f64::NAN, 1.0]]).is_err());
        assert!(
            CovarianceMatrix::from_rows(&[[1.0, f64::INFINITY], [f64::INFINITY, 1.0]]).is_err()
        );
        let ragged: [&[f64]; 2] = [&[1.0, 0.0], &[0.0]];
        assert!(CovarianceMatrix::from_rows(&ragged).is_err());
        let empty: [[f64; 0]; 0] = [];
        assert!(CovarianceMatrix::from_rows(&empty).is_err());
    }

    /// A negative variance is named as that, wherever it is.
    #[test]
    fn a_negative_variance_is_reported_as_one() {
        for rows in [[[1.0, 1e-20], [0.0, -1.0]], [[-1.0, 0.5], [0.5, 1.0]]] {
            let refused = CovarianceMatrix::from_rows(&rows).unwrap_err();
            assert_eq!(
                refused,
                ConfigError::Invalid("CovarianceMatrix has a negative variance")
            );
        }
    }

    #[test]
    fn one_variable() {
        let matrix = CovarianceMatrix::from_rows(&[[2.5]]).unwrap();
        assert_eq!(
            (matrix.dim(), matrix.as_slice(), matrix.row(0)),
            (1, &[2.5][..], &[2.5][..])
        );
        assert_eq!(matrix.diagonal().collect::<Vec<_>>(), [2.5]);
        assert_eq!(matrix.variance_of(&[2.0]), 10.0);
    }

    #[test]
    #[should_panic(expected = "CovarianceMatrix index out of range")]
    fn a_row_out_of_range_panics() {
        let _ = three().row(3);
    }

    /// Not positive semi-definite, and not our business.
    #[test]
    fn does_not_check_that_it_is_positive_semi_definite() {
        assert!(CovarianceMatrix::from_rows(&[[1.0, 5.0], [5.0, 1.0]]).is_ok());
    }

    #[test]
    fn debug_shows_the_size_and_not_every_entry() {
        let shown = format!("{:?}", three());
        assert!(shown.contains("dim: 3") && shown.contains("16.0"));
        assert!(!shown.contains("0.5"));
    }

    #[cfg(feature = "serde")]
    #[test]
    fn reads_and_writes_through_serde() {
        let matrix = three().with_means(&[1.0, 2.0, 3.0]).unwrap();
        let written = serde_json::to_string(&matrix).unwrap();
        assert_eq!(
            serde_json::from_str::<CovarianceMatrix>(&written).unwrap(),
            matrix
        );

        // Rows, with no `dim` and no means.
        let rows = "{\"values\": [[4.0, 1.0, -2.0], [1.0, 9.0, 0.5], [-2.0, 0.5, 16.0]]}";
        assert_eq!(
            serde_json::from_str::<CovarianceMatrix>(rows).unwrap(),
            three()
        );
        let flat = "{\"dim\": 2, \"values\": [4.0, 1.0, 1.0, 9.0]}";
        let two = serde_json::from_str::<CovarianceMatrix>(flat).unwrap();
        assert_eq!(
            (two.dim(), two.covariance(0, 1), two.means()),
            (2, 1.0, None)
        );
    }

    /// A matrix that could not be read back is not written.
    #[cfg(feature = "serde")]
    #[test]
    fn serde_does_not_write_a_matrix_that_is_not_finite() {
        let mut matrix = three();
        matrix.parts_mut().0[0] = f64::NAN;
        assert!(serde_json::to_string(&matrix).is_err());
        let mut matrix = three().with_means(&[1.0, 2.0, 3.0]).unwrap();
        matrix.parts_mut().1[2] = f64::INFINITY;
        assert!(serde_json::to_string(&matrix).is_err());
    }

    #[cfg(feature = "serde")]
    #[test]
    fn serde_reads_the_shapes_it_documents() {
        let read = |text: &str| serde_json::from_str::<CovarianceMatrix>(text);
        // Rows with a `dim` that agrees, and means given as null.
        let rows = "{\"dim\": 2, \"values\": [[4.0, 1.0], [1.0, 9.0]], \"means\": null}";
        assert_eq!(read(rows).unwrap().means(), None);
        // A misspelt key is not passed over.
        assert!(read("{\"values\": [[4.0, 1.0], [1.0, 9.0]], \"mean\": [1.0, 2.0]}").is_err());
        assert!(read("{\"dim\": 0, \"values\": []}").is_err());
    }

    /// Reading runs the constructors' checks.
    #[cfg(feature = "serde")]
    #[test]
    fn serde_refuses_what_the_constructors_refuse() {
        for bad in [
            "{\"values\": [4.0, 1.0, 1.0, 9.0]}",
            "{\"dim\": 3, \"values\": [4.0, 1.0, 1.0, 9.0]}",
            "{\"dim\": 3, \"values\": [[4.0, 1.0], [1.0, 9.0]]}",
            "{\"values\": [[4.0, 1.0], [2.0, 9.0]]}",
            "{\"values\": [[4.0, 1.0], [1.0, -9.0]]}",
            "{\"values\": [[4.0, 1.0], [1.0, 9.0]], \"means\": [1.0]}",
            "{\"dim\": 1000000000000, \"values\": []}",
            "{\"dim\": 18446744073709551615, \"values\": [1.0]}",
        ] {
            assert!(
                serde_json::from_str::<CovarianceMatrix>(bad).is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    #[should_panic(expected = "weights must have dim entries")]
    fn weights_of_the_wrong_length_panic() {
        let _ = three().variance_of(&[1.0, 2.0]);
    }

    #[test]
    #[should_panic(expected = "CovarianceMatrix dims differ")]
    fn copying_from_another_size_panics() {
        CovarianceMatrix::zeros(2).unwrap().copy_from(&three());
    }
}
