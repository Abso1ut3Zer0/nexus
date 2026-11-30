//! A covariance matrix that follows recent samples.

use crate::CovarianceMatrix;
use alloc::boxed::Box;
use alloc::vec;
use core::marker::PhantomData;
use nexus_stats_core::math::{LIMIT_FOR_SQUARES, MulAdd, POWER_LIMIT, check_input};
use nexus_stats_core::parts::{EwWeight, Warmup};
use nexus_stats_core::{ConfigError, DataError};

/// What the marker types do. Private, so that the public traits can be
/// named as bounds and nothing of this can be called or implemented from
/// outside.
mod sealed {
    use super::Weights;

    pub trait Weighting {
        /// Takes in one sample's weight, and returns its share of the
        /// total.
        fn admit(weights: &mut Weights, alpha: f64, decay: f64) -> f64;

        /// The weights after a long history.
        fn converged(alpha: f64) -> Weights;
    }

    pub trait Bias {
        /// What the kept matrix is the weighted covariance divided by,
        /// given the degrees of freedom the weights leave. 1 where it is
        /// the weighted covariance itself.
        fn divisor(freedom: f64) -> f64;

        /// Whether there is an estimate at that many degrees of freedom.
        fn defined(freedom: f64) -> bool;
    }
}

/// How an [`EwmCovariance`] weights its samples: [`Adjusted`] or
/// [`Unadjusted`]. Sealed.
pub trait Weighting: sealed::Weighting + 'static {}

/// Which estimate an [`EwmCovariance`] keeps: [`Unbiased`] or
/// [`Population`]. Sealed.
pub trait Bias: sealed::Bias + 'static {}

impl Weighting for Adjusted {}
impl Weighting for Unadjusted {}
impl Bias for Unbiased {}
impl Bias for Population {}

/// Each sample's weight is a power of the decay, and the estimate divides
/// by their sum: pandas' `adjust=True`, its default. Early estimates are
/// not pulled toward the first sample.
#[derive(Debug, Clone, Copy)]
pub struct Adjusted;

/// A new sample has the weight `alpha` from the first one on: pandas'
/// `adjust=False`, and the classic recursion. The first sample stands for
/// all the history before it.
#[derive(Debug, Clone, Copy)]
pub struct Unadjusted;

/// The weighted covariance corrected for the samples' means having been
/// estimated from the same samples: pandas' `bias=False`, its default.
/// With equal weights it is the division by `n - 1`.
#[derive(Debug, Clone, Copy)]
pub struct Unbiased;

/// The weighted covariance as it is: pandas' `bias=True`. With equal
/// weights it is the division by `n`.
#[derive(Debug, Clone, Copy)]
pub struct Population;

/// The sum of the samples' weights and of their squares.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Weights {
    sum: f64,
    squares: f64,
}

impl Weights {
    const NONE: Self = Self {
        sum: 0.0,
        squares: 0.0,
    };

    /// One sample, which is all there is.
    const ONE: Self = Self {
        sum: 1.0,
        squares: 1.0,
    };

    /// The degrees of freedom left for a covariance, as a fraction of the
    /// weight: `1 - W2 / W^2`. Zero for one sample.
    #[inline]
    fn freedom(self) -> f64 {
        1.0 - self.squares / (self.sum * self.sum)
    }
}

impl sealed::Weighting for Adjusted {
    #[inline]
    fn admit(weights: &mut Weights, _alpha: f64, decay: f64) -> f64 {
        // Every earlier weight decays; the new sample enters at weight 1.
        weights.sum = decay.fma(weights.sum, 1.0);
        weights.squares = (decay * decay).fma(weights.squares, 1.0);
        1.0 / weights.sum
    }

    #[inline]
    fn converged(alpha: f64) -> Weights {
        Weights {
            sum: 1.0 / alpha,
            squares: 1.0 / (alpha * (2.0 - alpha)),
        }
    }
}

impl sealed::Weighting for Unadjusted {
    #[inline]
    fn admit(weights: &mut Weights, alpha: f64, decay: f64) -> f64 {
        if weights.sum == 0.0 {
            *weights = Weights::ONE;
            return 1.0;
        }
        // The weights always sum to 1: the old ones to `decay`, and the
        // new one is `alpha`.
        weights.squares = (decay * decay).fma(weights.squares, alpha * alpha);
        alpha
    }

    #[inline]
    fn converged(alpha: f64) -> Weights {
        Weights {
            sum: 1.0,
            squares: alpha / (2.0 - alpha),
        }
    }
}

impl sealed::Bias for Unbiased {
    #[inline]
    fn divisor(freedom: f64) -> f64 {
        // With none, the weighted covariance is kept until there is some.
        if freedom > 0.0 { freedom } else { 1.0 }
    }

    #[inline]
    fn defined(freedom: f64) -> bool {
        freedom > 0.0
    }
}

impl sealed::Bias for Population {
    #[inline]
    fn divisor(_freedom: f64) -> f64 {
        1.0
    }

    #[inline]
    fn defined(_freedom: f64) -> bool {
        true
    }
}

/// A covariance matrix that follows recent samples: exponentially
/// weighted, so that a sample's weight fades as newer ones arrive.
///
/// It is updated and read on the same tick. [`matrix`](Self::matrix) lends
/// the [`CovarianceMatrix`] it keeps, with no copy: a whole `dim * dim`
/// matrix, ready to read or to pass to a linear algebra library as it is.
/// To hold a matrix still while this one moves on, clone it, or
/// [`copy_from`](CovarianceMatrix::copy_from) it into one you already
/// have.
///
/// The recurrence is pandas' `ewm(...).cov()`, and the two type parameters
/// are its two options, with the same defaults:
///
/// | Parameter | Values | pandas |
/// |---|---|---|
/// | `A` | [`Adjusted`] (default), [`Unadjusted`] | `adjust=True`, `adjust=False` |
/// | `B` | [`Unbiased`] (default), [`Population`] | `bias=False`, `bias=True` |
///
/// They are part of the type because they choose what is computed, which
/// is fixed for a kind of data. The builder sets them:
/// [`unadjusted`](EwmCovarianceBuilder::unadjusted) and
/// [`population`](EwmCovarianceBuilder::population). What is tuned for
/// each instance, the size and the decay, is set on the builder as values.
///
/// # Cost
///
/// Each update writes all `dim * dim` entries, which is what keeps the
/// matrix whole and usable at once. It is meant for a modest number of
/// variables: see [`CovarianceMatrix`] on why several small matrices are
/// the usual practice.
///
/// # Examples
///
/// ```
/// use nexus_stats_covariance::EwmCovariance;
///
/// let mut live = EwmCovariance::builder().dim(2).span(20).build().unwrap();
/// assert!(live.matrix().is_none());
///
/// for step in 0..50 {
///     let x = f64::from(step % 7);
///     live.update(&[x, 2.0 * x + f64::from(step % 3)]);
/// }
/// let matrix = live.matrix().unwrap();
/// // The second moves with the first.
/// assert!(matrix.correlation(0, 1) > 0.9);
/// // The variance of holding 2 of the first against 1 of the second.
/// let _ = matrix.variance_of(&[2.0, -1.0]);
/// ```
#[derive(Clone)]
pub struct EwmCovariance<A = Adjusted, B = Unbiased> {
    /// The estimate, in the form `B` keeps, with the means.
    matrix: CovarianceMatrix,
    /// Each variable's distance from its mean, for the sample in hand.
    deviations: Box<[f64]>,
    alpha: f64,
    decay: f64,
    weights: Weights,
    min_samples: u64,
    warmup: Warmup,
    /// A seed without means takes them from the first sample.
    awaits_means: bool,
    form: PhantomData<(A, B)>,
}

/// Builds an [`EwmCovariance`].
#[derive(Debug, Clone)]
pub struct EwmCovarianceBuilder<A = Adjusted, B = Unbiased> {
    dim: Option<usize>,
    weight: Option<EwWeight>,
    min_samples: u64,
    seed: Option<CovarianceMatrix>,
    form: PhantomData<(A, B)>,
}

impl EwmCovariance {
    /// A builder, for the default form: [`Adjusted`] and [`Unbiased`].
    #[must_use]
    pub fn builder() -> EwmCovarianceBuilder {
        EwmCovarianceBuilder {
            dim: None,
            weight: None,
            min_samples: 2,
            seed: None,
            form: PhantomData,
        }
    }
}

impl<A: Weighting, B: Bias> EwmCovariance<A, B> {
    /// Adds a sample: one value for each variable.
    ///
    /// A NaN or an infinity in the sample stays in the matrix. A
    /// [`checked_update`](Self::checked_update) refuses them.
    ///
    /// # Panics
    ///
    /// If `sample` does not have `dim` values.
    pub fn update(&mut self, sample: &[f64]) {
        let dim = self.dim();
        assert_eq!(sample.len(), dim, "sample must have dim values");
        self.warmup.tick();
        if self.awaits_means {
            self.take_means(sample);
            return;
        }

        let step = self.admit();
        let (entries, means) = self.matrix.parts_mut();
        move_means(means, &mut self.deviations, sample, step.share);
        fade_and_add(entries, &self.deviations, step.kept, step.added);
        self.matrix.set_has_means(true);
    }

    /// [`update`](Self::update), refusing a sample that would stay in the
    /// matrix as a NaN or an infinity.
    ///
    /// # Errors
    ///
    /// `DataError::NotANumber` or `Infinite` for such a value, and
    /// `OutOfRange` for one above `1e120` in magnitude, whose product with
    /// another could overflow. Nothing is changed.
    ///
    /// # Panics
    ///
    /// If `sample` does not have `dim` values.
    pub fn checked_update(&mut self, sample: &[f64]) -> Result<(), DataError> {
        assert_eq!(sample.len(), self.dim(), "sample must have dim values");
        // All of it first: a refusal leaves no part of the sample behind.
        for &value in sample {
            check_input(value, LIMIT_FOR_SQUARES)?;
        }
        self.update(sample);
        Ok(())
    }

    /// The matrix as it stands, or `None` until there is an estimate:
    /// [`min_samples`](Self::min_samples) seen, and for [`Unbiased`] more
    /// than one sample's worth of weight. A seed gives one at once, with
    /// no means until the first sample if the seed had none.
    #[inline]
    #[must_use]
    pub fn matrix(&self) -> Option<&CovarianceMatrix> {
        if !self.is_primed() {
            return None;
        }
        Some(&self.matrix)
    }

    /// Whether there is an estimate.
    #[inline]
    #[must_use]
    pub fn is_primed(&self) -> bool {
        self.warmup.is_primed() && B::defined(self.weights.freedom())
    }

    /// Samples needed before there is an estimate.
    #[inline]
    #[must_use]
    pub fn min_samples(&self) -> u64 {
        self.min_samples
    }

    /// Samples seen since construction or a reset.
    #[inline]
    #[must_use]
    pub fn count(&self) -> u64 {
        self.warmup.count()
    }

    /// How many variables.
    #[inline]
    #[must_use]
    pub fn dim(&self) -> usize {
        self.matrix.dim()
    }

    /// The weight of a new sample once the history is long.
    #[inline]
    #[must_use]
    pub fn alpha(&self) -> f64 {
        self.alpha
    }

    /// Resets to no samples. A seed is forgotten:
    /// [`reset_with_seed`](Self::reset_with_seed) gives it another.
    pub fn reset(&mut self) {
        let (entries, means) = self.matrix.parts_mut();
        entries.fill(0.0);
        means.fill(0.0);
        self.matrix.set_has_means(false);
        self.weights = Weights::NONE;
        self.warmup = Warmup::new(self.min_samples, false);
        self.awaits_means = false;
    }

    /// Starts again from `seed`, as if it had come from a long history.
    /// There is an estimate at once, and new samples blend into it. A seed
    /// with no means takes them from the next sample.
    ///
    /// The seed is read as the form this type keeps: [`Unbiased`] or
    /// [`Population`]. Nothing is allocated.
    ///
    /// # Errors
    ///
    /// `ConfigError::Invalid` if `seed` is of another `dim`, or has a mean
    /// above `1e120` or an entry above `1e240` in magnitude: beyond what
    /// [`checked_update`](Self::checked_update) can keep finite. Nothing
    /// is changed.
    pub fn reset_with_seed(&mut self, seed: &CovarianceMatrix) -> Result<(), ConfigError> {
        check_seed(seed, self.dim())?;
        self.seed_from(seed);
        Ok(())
    }

    /// Takes a seed that has been checked.
    fn seed_from(&mut self, seed: &CovarianceMatrix) {
        self.matrix.copy_from(seed);
        self.awaits_means = seed.means().is_none();
        self.weights = A::converged(self.alpha);
        self.warmup = Warmup::new(self.min_samples, true);
    }

    /// Takes in one sample's weight, and says how the sample moves the
    /// means and the entries.
    ///
    /// The weighted covariance `C` steps to `(1 - share) (C + share d dᵀ)`,
    /// for `d` the sample's distance from the old means. The matrix is
    /// kept as `C` over a divisor, the degrees of freedom for
    /// [`Unbiased`], so the divisor's change goes into the two
    /// coefficients.
    #[inline]
    fn admit(&mut self) -> Step {
        let divisor_before = B::divisor(self.weights.freedom());
        let share = A::admit(&mut self.weights, self.alpha, self.decay);
        let divisor = B::divisor(self.weights.freedom());
        Step {
            share,
            kept: (1.0 - share) * (divisor_before / divisor),
            added: (1.0 - share) * share / divisor,
        }
    }

    /// Takes the first sample after a seed with no means as the means.
    fn take_means(&mut self, sample: &[f64]) {
        let (_, means) = self.matrix.parts_mut();
        means.copy_from_slice(sample);
        self.matrix.set_has_means(true);
        self.awaits_means = false;
    }
}

impl<A, B> core::fmt::Debug for EwmCovariance<A, B> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("EwmCovariance")
            .field("matrix", &self.matrix)
            .field("alpha", &self.alpha)
            .field("count", &self.warmup.count())
            .finish_non_exhaustive()
    }
}

impl<A: Weighting, B: Bias> EwmCovarianceBuilder<A, B> {
    /// How many variables. Required.
    #[must_use]
    pub fn dim(mut self, dim: usize) -> Self {
        self.dim = Some(dim);
        self
    }

    /// The weight of a new sample once the history is long, in `(0, 1)`.
    #[must_use]
    pub fn alpha(mut self, alpha: f64) -> Self {
        self.weight = Some(EwWeight::Alpha(alpha));
        self
    }

    /// Samples for a weight to decay by half.
    #[must_use]
    #[cfg(any(feature = "std", feature = "libm"))]
    pub fn halflife(mut self, halflife: f64) -> Self {
        self.weight = Some(EwWeight::Halflife(halflife));
        self
    }

    /// Pandas `span`: `alpha = 2 / (span + 1)`.
    #[must_use]
    pub fn span(mut self, n: u64) -> Self {
        self.weight = Some(EwWeight::Span(n));
        self
    }

    /// Samples before there is an estimate. At least 2, the default.
    #[must_use]
    pub fn min_samples(mut self, min: u64) -> Self {
        self.min_samples = min;
        self
    }

    /// A matrix to start from, as if it had come from a long history.
    /// There is an estimate at once, and new samples blend into it. A seed
    /// with no means takes them from the first sample. `dim` is the
    /// seed's, if not set.
    #[must_use]
    pub fn seed(mut self, seed: CovarianceMatrix) -> Self {
        self.seed = Some(seed);
        self
    }

    /// Weights a new sample at `alpha` from the first: see [`Unadjusted`].
    #[must_use]
    pub fn unadjusted(self) -> EwmCovarianceBuilder<Unadjusted, B> {
        self.into_form()
    }

    /// Keeps the weighted covariance uncorrected: see [`Population`].
    #[must_use]
    pub fn population(self) -> EwmCovarianceBuilder<A, Population> {
        self.into_form()
    }

    /// Builds it.
    ///
    /// # Errors
    ///
    /// - `ConfigError::Missing` without a `dim` (or a seed) or a decay.
    /// - `ConfigError::Invalid` for a `dim` of zero or one that is not the
    ///   seed's, a decay out of range, `min_samples` under 2, or a seed
    ///   [`reset_with_seed`](EwmCovariance::reset_with_seed) would refuse.
    pub fn build(self) -> Result<EwmCovariance<A, B>, ConfigError> {
        let seeded_dim = self.seed.as_ref().map(CovarianceMatrix::dim);
        let dim = self.dim.or(seeded_dim).ok_or(ConfigError::Missing("dim"))?;
        if let Some(seed) = &self.seed {
            check_seed(seed, dim)?;
        }
        let alpha = self
            .weight
            .ok_or(ConfigError::Missing("alpha"))?
            .resolve()?;
        if self.min_samples < 2 {
            return Err(ConfigError::Invalid(
                "min_samples must be >= 2: one sample has no covariance",
            ));
        }

        let mut live = EwmCovariance {
            matrix: CovarianceMatrix::zeros(dim)?,
            deviations: vec![0.0; dim].into_boxed_slice(),
            alpha,
            decay: 1.0 - alpha,
            weights: Weights::NONE,
            min_samples: self.min_samples,
            warmup: Warmup::new(self.min_samples, false),
            awaits_means: false,
            form: PhantomData,
        };
        match &self.seed {
            Some(seed) => live.seed_from(seed),
            None => live.reset(),
        }
        Ok(live)
    }

    fn into_form<A2, B2>(self) -> EwmCovarianceBuilder<A2, B2> {
        EwmCovarianceBuilder {
            dim: self.dim,
            weight: self.weight,
            min_samples: self.min_samples,
            seed: self.seed,
            form: PhantomData,
        }
    }
}

/// How one sample moves the estimate.
struct Step {
    /// The sample's weight over the total: how far the means move to it.
    share: f64,
    /// What an entry keeps of itself.
    kept: f64,
    /// What it gains of the product of two distances from the old means.
    added: f64,
}

/// Moves each mean `share` of the way to its sample, and leaves the
/// distance it was at in `deviations`.
#[inline]
fn move_means(means: &mut [f64], deviations: &mut [f64], sample: &[f64], share: f64) {
    for ((deviation, mean), &value) in deviations.iter_mut().zip(means).zip(sample) {
        *deviation = value - *mean;
        *mean = deviation.fma(share, *mean);
    }
}

/// `Ok` if `seed` can start a matrix of `dim` variables: the right size,
/// and within what a checked update keeps finite.
fn check_seed(seed: &CovarianceMatrix, dim: usize) -> Result<(), ConfigError> {
    if seed.dim() != dim {
        return Err(ConfigError::Invalid("dim is not the seed's"));
    }
    let within = |values: &[f64], limit: f64| values.iter().all(|value| value.abs() <= limit);
    let means = seed.means().unwrap_or(&[]);
    if !within(means, LIMIT_FOR_SQUARES) || !within(seed.as_slice(), POWER_LIMIT) {
        return Err(ConfigError::Invalid(
            "seed is too large: a mean above 1e120 or an entry above 1e240",
        ));
    }
    Ok(())
}

/// Steps every entry to `kept * entry + added * d[i] * d[j]`. Each pair is
/// computed once and written to both sides, so the two triangles stay the
/// same bits.
///
/// PERF: this is the whole cost of an update, `dim * (dim + 1) / 2` fused
/// multiply-adds. `added * d[i]` is taken out of the inner loop.
#[inline]
fn fade_and_add(entries: &mut [f64], deviations: &[f64], kept: f64, added: f64) {
    let dim = deviations.len();
    for (i, &deviation) in deviations.iter().enumerate() {
        let scaled = added * deviation;
        for j in i..dim {
            let entry = scaled.fma(deviations[j], kept * entries[i * dim + j]);
            entries[i * dim + j] = entry;
            entries[j * dim + i] = entry;
        }
    }
}

#[cfg(test)]
#[allow(
    clippy::float_cmp,
    clippy::suboptimal_flops,
    clippy::unreadable_literal
)]
mod tests {
    use super::*;
    use nexus_stats_smoothing::EwmVar;

    const ALPHA: f64 = 0.2;
    const STEPS: [usize; 4] = [2, 3, 10, 40];

    // Generated by scratchpad ewmcov/gen.py with pandas 3.1.1, numpy 2.5.5.
    // alpha = 0.2, 3 variables, rows are the upper triangle after [2, 3, 10, 40] samples.
    const ADJUSTED_UNBIASED: [[f64; 6]; 4] = [
        [
            0.12499999999999999,
            0.12499999999999999,
            0.12499999999999999,
            0.12499999999999999,
            0.12499999999999999,
            0.12499999999999999,
        ],
        [
            0.6577868852458956,
            2.3073770491803134,
            -1.6987704918032727,
            8.47540983606555,
            -6.50409836065574,
            5.1659836065573925,
        ],
        [
            10.43126586595037,
            -3.71421115025004,
            -3.5588611362617844,
            8.02649287932805,
            -2.416191166524859,
            8.084637054424299,
        ],
        [
            6.0377764170052535,
            -0.5223341791040899,
            -3.5777361647251125,
            5.681637693603966,
            -1.8312233529701054,
            8.714958566927615,
        ],
    ];
    const ADJUSTED_POPULATION: [[f64; 6]; 4] = [
        [
            0.06172839506172839,
            0.06172839506172839,
            0.06172839506172839,
            0.06172839506172839,
            0.06172839506172839,
            0.06172839506172839,
        ],
        [
            0.431335662456325,
            1.5130341306100417,
            -1.113947863477556,
            5.557645794141345,
            -4.264982531577535,
            3.3875302338081266,
        ],
        [
            8.993396419805538,
            -3.2022358254807277,
            -3.0682996112596714,
            6.920102818984843,
            -2.0831378727984022,
            6.970232268551462,
        ],
        [
            5.366734000707551,
            -0.4642816171255298,
            -3.180104229549278,
            5.050176767739609,
            -1.6276999929303273,
            7.746372377115349,
        ],
    ];
    const ADJUSTED_MEANS: [[f64; 3]; 4] = [
        [100.27777777777777, 204.77777777777777, 300.77777777777777],
        [99.75409836065572, 202.81967213114754, 302.3032786885246],
        [101.51903356284907, 202.42998496394824, 302.7567258713357],
        [102.55906700431325, 202.51342329592677, 301.3454843447429],
    ];
    const UNADJUSTED_UNBIASED: [[f64; 6]; 4] = [
        [
            0.12500000000000008,
            0.12500000000000008,
            0.12500000000000008,
            0.12500000000000008,
            0.12500000000000008,
            0.12500000000000008,
        ],
        [
            0.4298780487804842,
            1.6036585365853662,
            -1.2469512195121812,
            6.512195121951287,
            -5.408536585365851,
            4.698170731707265,
        ],
        [
            9.45024916740039,
            -3.6199587334978403,
            -2.761311565217673,
            7.547181756316916,
            -2.6432139305164495,
            7.687150238092858,
        ],
        [
            6.037752554849935,
            -0.5230075243272363,
            -3.576818304713121,
            5.681283898380429,
            -1.831170273161216,
            8.713617668827315,
        ],
    ];
    const UNADJUSTED_POPULATION: [[f64; 6]; 4] = [
        [0.04, 0.04, 0.04, 0.04, 0.04, 0.04],
        [
            0.22559999999999802,
            0.8415999999999999,
            -0.6543999999999924,
            3.417600000000034,
            -2.8383999999999974,
            2.465599999999972,
        ],
        [
            8.248896544786612,
            -3.1597754260308717,
            -2.410282842909334,
            6.587754503586783,
            -2.307198241267833,
            6.7099296447125285,
        ],
        [
            5.366891011702922,
            -0.46489556434540014,
            -3.1793939608603994,
            5.050029992477606,
            -1.6277068645405552,
            7.745437714018308,
        ],
    ];
    const UNADJUSTED_MEANS: [[f64; 3]; 4] = [
        [100.1, 204.60000000000002, 300.6],
        [99.88, 203.68000000000004, 301.38],
        [101.35592857600003, 202.65225113600007, 302.514411776],
        [102.55872684596275, 202.51368735726396, 301.3453719605968],
    ];

    /// The stream the reference values were computed from: exact in `f64`.
    fn sample(t: usize, k: usize) -> f64 {
        100.0 * (k + 1) as f64 + ((t * 37 + k * 11) % 17) as f64 * 0.5 - ((t * t + k) % 5) as f64
    }

    fn row(t: usize) -> [f64; 3] {
        [sample(t, 0), sample(t, 1), sample(t, 2)]
    }

    fn upper(matrix: &CovarianceMatrix) -> [f64; 6] {
        let c = |i, j| matrix.covariance(i, j);
        [c(0, 0), c(0, 1), c(0, 2), c(1, 1), c(1, 2), c(2, 2)]
    }

    fn close(ours: &[f64], theirs: &[f64]) {
        for (a, b) in ours.iter().zip(theirs) {
            assert!((a - b).abs() < 1e-9, "{ours:?} is not {theirs:?}");
        }
    }

    /// Feeds the stream and compares with pandas at each recorded step.
    fn follows_pandas<A: Weighting, B: Bias>(
        mut live: EwmCovariance<A, B>,
        entries: &[[f64; 6]; 4],
        means: &[[f64; 3]; 4],
    ) {
        for t in 0..40 {
            live.update(&row(t));
            let Some(at) = STEPS.iter().position(|&n| n == t + 1) else {
                continue;
            };
            let matrix = live.matrix().unwrap();
            close(&upper(matrix), &entries[at]);
            close(matrix.means().unwrap(), &means[at]);
        }
    }

    fn builder() -> EwmCovarianceBuilder {
        EwmCovariance::builder().dim(3).alpha(ALPHA)
    }

    #[test]
    fn adjusted_unbiased_is_pandas_default() {
        follows_pandas(
            builder().build().unwrap(),
            &ADJUSTED_UNBIASED,
            &ADJUSTED_MEANS,
        );
    }

    #[test]
    fn adjusted_population_is_pandas_bias_true() {
        let live = builder().population().build().unwrap();
        follows_pandas(live, &ADJUSTED_POPULATION, &ADJUSTED_MEANS);
    }

    #[test]
    fn unadjusted_unbiased_is_pandas_adjust_false() {
        let live = builder().unadjusted().build().unwrap();
        follows_pandas(live, &UNADJUSTED_UNBIASED, &UNADJUSTED_MEANS);
    }

    #[test]
    fn unadjusted_population_is_pandas_adjust_false_bias_true() {
        let live = builder().unadjusted().population().build().unwrap();
        follows_pandas(live, &UNADJUSTED_POPULATION, &UNADJUSTED_MEANS);
    }

    /// Each variable alone is the scalar `EwmVar` of its stream, from the
    /// first samples, where the unadjusted form is somewhere else.
    #[test]
    fn the_diagonal_is_ewm_var() {
        let mut live = builder().build().unwrap();
        let mut unadjusted = builder().unadjusted().build().unwrap();
        let mut scalars: [EwmVar; 3] =
            core::array::from_fn(|_| EwmVar::builder().alpha(ALPHA).build().unwrap());
        for t in 0..12 {
            live.update(&row(t));
            unadjusted.update(&row(t));
            for (k, scalar) in scalars.iter_mut().enumerate() {
                let _ = scalar.update(sample(t, k));
            }
            let Some(matrix) = live.matrix() else {
                continue;
            };
            for (k, scalar) in scalars.iter().enumerate() {
                let reading = scalar.value().unwrap();
                assert!((matrix.variance(k) / reading.variance - 1.0).abs() < 1e-11);
                assert!((matrix.means().unwrap()[k] - reading.mean).abs() < 1e-11);
            }
        }
        let (ours, theirs) = (live.matrix().unwrap(), unadjusted.matrix().unwrap());
        assert!((ours.variance(0) / theirs.variance(0) - 1.0).abs() > 1e-3);
    }

    /// The matrix can go to a library as it is: both sides the same bits.
    #[test]
    fn the_two_triangles_are_the_same_bits() {
        let mut live = builder().build().unwrap();
        for t in 0..60 {
            live.update(&[sample(t, 0) / 3.0, sample(t, 1) * 0.1, sample(t, 2) / 7.0]);
            let Some(matrix) = live.matrix() else {
                continue;
            };
            for (i, j) in [(0, 1), (0, 2), (1, 2)] {
                assert_eq!(
                    matrix.covariance(i, j).to_bits(),
                    matrix.covariance(j, i).to_bits()
                );
            }
        }
    }

    #[test]
    fn the_matrix_is_lent_in_place() {
        let mut live = builder().build().unwrap();
        live.update(&row(0));
        live.update(&row(1));
        let at = live.matrix().unwrap().as_slice().as_ptr();
        live.update(&row(2));
        assert_eq!(live.matrix().unwrap().as_slice().as_ptr(), at);
    }

    /// One sample has a mean and no covariance, in either form.
    #[test]
    fn no_matrix_until_there_is_an_estimate() {
        let mut unbiased = builder().build().unwrap();
        let mut population = builder().population().build().unwrap();
        assert!(unbiased.matrix().is_none() && population.matrix().is_none());
        unbiased.update(&row(0));
        population.update(&row(0));
        assert!(unbiased.matrix().is_none() && population.matrix().is_none());
        assert!(!unbiased.is_primed());
        unbiased.update(&row(1));
        population.update(&row(1));
        assert!(unbiased.matrix().is_some() && population.matrix().is_some());
        assert_eq!((unbiased.count(), unbiased.min_samples()), (2, 2));
    }

    #[test]
    fn min_samples_holds_the_matrix_back() {
        let mut live = builder().min_samples(5).build().unwrap();
        for t in 0..4 {
            live.update(&row(t));
            assert!(live.matrix().is_none());
        }
        live.update(&row(4));
        assert!(live.matrix().is_some());
    }

    /// The first sample must not leave a NaN behind where the unbiased
    /// correction has nothing to divide by.
    #[test]
    fn the_first_sample_leaves_no_nan() {
        let mut live = builder().build().unwrap();
        live.update(&row(0));
        live.update(&row(1));
        assert!(
            live.matrix()
                .unwrap()
                .as_slice()
                .iter()
                .all(|v| v.is_finite())
        );
    }

    fn seed() -> CovarianceMatrix {
        CovarianceMatrix::from_rows(&[[4.0, 1.0, 0.0], [1.0, 9.0, -2.0], [0.0, -2.0, 16.0]])
            .unwrap()
    }

    /// A seed is an estimate at once, and a sample at its means with the
    /// decay's weight moves it by the decay.
    #[test]
    fn a_seed_is_the_matrix_at_once_and_fades() {
        let means = [100.0, 200.0, 300.0];
        let seeded = seed().with_means(&means).unwrap();
        let mut live = builder().population().seed(seeded.clone()).build().unwrap();
        assert_eq!(live.matrix().unwrap(), &seeded);
        assert_eq!(live.count(), 0);

        // A sample at the means adds nothing, so every entry fades.
        live.update(&means);
        let matrix = live.matrix().unwrap();
        close(
            &upper(matrix),
            &upper(&seeded).map(|entry| entry * (1.0 - ALPHA)),
        );
        assert_eq!(matrix.means().unwrap(), means);
    }

    /// An unbiased seed is read as unbiased. After a long history a sample
    /// `d` from the means steps a variance `v` to
    /// `(1 - alpha) v + alpha (2 - alpha) / 2 * d^2`, in either weighting.
    #[test]
    fn an_unbiased_seed_takes_a_sample_as_a_long_history_would() {
        let means = [100.0, 200.0, 300.0];
        let moved = [103.0, 200.0, 298.0];
        let seeded = seed().with_means(&means).unwrap();
        let gain = ALPHA * (2.0 - ALPHA) / 2.0;
        let step = |variance: f64, d: f64| (1.0 - ALPHA) * variance + gain * d * d;

        let mut adjusted = builder().seed(seeded.clone()).build().unwrap();
        let mut unadjusted = builder().unadjusted().seed(seeded).build().unwrap();
        adjusted.update(&moved);
        unadjusted.update(&moved);
        for matrix in [adjusted.matrix().unwrap(), unadjusted.matrix().unwrap()] {
            close(
                &[matrix.variance(0), matrix.variance(1), matrix.variance(2)],
                &[step(4.0, 3.0), step(9.0, 0.0), step(16.0, -2.0)],
            );
            // The cross term of the two that moved, from a covariance of 0.
            close(&[matrix.covariance(0, 2)], &[gain * 3.0 * -2.0]);
            close(matrix.means().unwrap(), &[100.6, 200.0, 299.6]);
        }
    }

    /// With no means in the seed, the first sample is the means and the
    /// matrix is left as it was.
    #[test]
    fn a_seed_without_means_takes_them_from_the_first_sample() {
        let mut live = builder().seed(seed()).build().unwrap();
        assert_eq!(live.matrix().unwrap().means(), None);
        assert_eq!(live.matrix().unwrap().as_slice(), seed().as_slice());

        live.update(&[100.0, 200.0, 300.0]);
        let matrix = live.matrix().unwrap();
        assert_eq!(matrix.means().unwrap(), [100.0, 200.0, 300.0]);
        assert_eq!(matrix.as_slice(), seed().as_slice());

        // The next sample is a step from those means.
        live.update(&[103.0, 200.0, 300.0]);
        let matrix = live.matrix().unwrap();
        let stepped = (1.0 - ALPHA) * 4.0 + ALPHA * (2.0 - ALPHA) / 2.0 * 9.0;
        close(
            &[matrix.variance(0), matrix.variance(1)],
            &[stepped, 0.8 * 9.0],
        );
        close(matrix.means().unwrap(), &[100.6, 200.0, 300.0]);
        assert_eq!(live.count(), 2);
    }

    #[test]
    fn the_seed_gives_the_dim() {
        let live = EwmCovariance::builder()
            .alpha(ALPHA)
            .seed(seed())
            .build()
            .unwrap();
        assert_eq!(live.dim(), 3);
        let wrong = EwmCovariance::builder()
            .dim(2)
            .alpha(ALPHA)
            .seed(seed())
            .build();
        assert!(matches!(wrong, Err(ConfigError::Invalid(_))));
    }

    #[test]
    fn reset_forgets_everything_and_reset_with_seed_seeds_again() {
        let mut live = builder().seed(seed()).build().unwrap();
        live.update(&row(0));
        live.reset();
        assert!(live.matrix().is_none());
        assert_eq!(live.count(), 0);

        // From here it is a new one.
        let mut fresh = builder().build().unwrap();
        for t in 0..10 {
            live.update(&row(t));
            fresh.update(&row(t));
        }
        assert_eq!(live.matrix().unwrap(), fresh.matrix().unwrap());

        assert_eq!(live.reset_with_seed(&seed()), Ok(()));
        assert_eq!(live.matrix().unwrap().as_slice(), seed().as_slice());
        assert_eq!(live.count(), 0);
    }

    /// A seed a checked update could not keep finite is refused where it
    /// is given, and leaves what was there.
    #[test]
    fn a_seed_out_of_range_is_refused() {
        let far = seed().with_means(&[1e121, 0.0, 0.0]).unwrap();
        assert!(builder().seed(far.clone()).build().is_err());
        let huge = CovarianceMatrix::from_rows(&[[1e241, 0.0], [0.0, 1.0]]).unwrap();
        assert!(
            EwmCovariance::builder()
                .alpha(ALPHA)
                .seed(huge)
                .build()
                .is_err()
        );

        let mut live = builder().seed(seed()).build().unwrap();
        let other_size = CovarianceMatrix::zeros(2).unwrap();
        for bad in [&far, &other_size] {
            assert!(matches!(
                live.reset_with_seed(bad),
                Err(ConfigError::Invalid(_))
            ));
            assert_eq!(live.matrix().unwrap().as_slice(), seed().as_slice());
        }
        // At the limits it is taken.
        let edge = seed().with_means(&[1e120, -1e120, 0.0]).unwrap();
        assert_eq!(live.reset_with_seed(&edge), Ok(()));
    }

    /// With a decay so fast that the weight of every sample but the last
    /// is lost to rounding, the weights never amount to more than one
    /// sample: there is no unbiased estimate, and the population one is
    /// zeros.
    #[test]
    fn a_weight_of_all_but_one_never_has_an_unbiased_estimate() {
        let alpha = 1.0 - f64::EPSILON / 2.0;
        let mut unbiased = EwmCovariance::builder()
            .dim(3)
            .alpha(alpha)
            .build()
            .unwrap();
        let population = EwmCovariance::builder().dim(3).alpha(alpha).population();
        let mut population = population.build().unwrap();
        for t in 0..20 {
            unbiased.update(&row(t));
            population.update(&row(t));
        }
        assert!(unbiased.matrix().is_none());
        assert!(
            population
                .matrix()
                .unwrap()
                .as_slice()
                .iter()
                .all(|v| v.is_finite())
        );
    }

    #[test]
    fn checked_update_refuses_the_whole_sample() {
        let mut live = builder().build().unwrap();
        for t in 0..5 {
            live.update(&row(t));
        }
        let before = live.matrix().unwrap().clone();
        for (bad, error) in [
            (f64::NAN, DataError::NotANumber),
            (f64::INFINITY, DataError::Infinite),
            (1e121, DataError::OutOfRange),
        ] {
            // The last value is the bad one: the first two must not land.
            assert_eq!(live.checked_update(&[1.0, 2.0, bad]), Err(error));
            assert_eq!(live.matrix().unwrap(), &before);
            assert_eq!(live.count(), 5);
        }
        assert_eq!(live.checked_update(&row(5)), Ok(()));
        assert_eq!(live.count(), 6);
    }

    /// What `update` does with one, and why there is a checked form.
    #[test]
    fn an_unchecked_nan_stays_in_the_matrix() {
        let mut live = builder().build().unwrap();
        for t in 0..5 {
            live.update(&row(t));
        }
        live.update(&[f64::NAN, 1.0, 2.0]);
        for t in 5..50 {
            live.update(&row(t));
        }
        let matrix = live.matrix().unwrap();
        assert!(matrix.variance(0).is_nan() && matrix.covariance(0, 1).is_nan());
        assert!(matrix.variance(1).is_finite() && matrix.covariance(1, 2).is_finite());
    }

    #[test]
    fn the_builder_needs_a_size_and_a_decay() {
        let alpha_only = EwmCovariance::builder().alpha(ALPHA).build();
        assert!(matches!(alpha_only, Err(ConfigError::Missing("dim"))));
        let dim_only = EwmCovariance::builder().dim(3).build();
        assert!(matches!(dim_only, Err(ConfigError::Missing("alpha"))));
        assert!(
            EwmCovariance::builder()
                .dim(0)
                .alpha(ALPHA)
                .build()
                .is_err()
        );
        assert!(builder().min_samples(1).build().is_err());
        assert!(EwmCovariance::builder().dim(3).alpha(1.5).build().is_err());
        assert_eq!(
            EwmCovariance::builder()
                .dim(3)
                .span(9)
                .build()
                .unwrap()
                .alpha(),
            0.2
        );
    }

    #[test]
    #[should_panic(expected = "sample must have dim values")]
    fn a_sample_of_the_wrong_length_panics() {
        builder().build().unwrap().update(&[1.0, 2.0]);
    }

    /// A reset clears a wait for means too: the next sample is a first
    /// sample, not the means of a seed that is gone.
    #[test]
    fn reset_while_awaiting_means_is_a_new_one() {
        let mut live = builder().seed(seed()).build().unwrap();
        live.reset();
        let mut fresh = builder().build().unwrap();
        for t in 0..6 {
            live.update(&row(t));
            fresh.update(&row(t));
            assert_eq!(live.matrix(), fresh.matrix());
        }
        assert_eq!(live.count(), 6);
    }

    /// From any state, a seed is the whole of the new state.
    #[test]
    fn reset_with_seed_from_each_state() {
        let with_means = seed().with_means(&[100.0, 200.0, 300.0]).unwrap();

        // Awaiting means, to a seed that has them.
        let mut live = builder().seed(seed()).build().unwrap();
        assert_eq!(live.reset_with_seed(&with_means), Ok(()));
        assert_eq!(live.matrix().unwrap(), &with_means);
        live.update(&[100.0, 200.0, 300.0]);
        assert!(live.matrix().unwrap().variance(0) < 4.0);

        // Primed from samples, to a seed that has none.
        let mut live = builder().build().unwrap();
        for t in 0..5 {
            live.update(&row(t));
        }
        assert_eq!(live.reset_with_seed(&seed()), Ok(()));
        assert_eq!(live.matrix().unwrap().means(), None);
        assert_eq!(live.count(), 0);
        live.update(&row(0));
        assert_eq!(live.matrix().unwrap().means().unwrap(), row(0));
        assert_eq!(live.matrix().unwrap().as_slice(), seed().as_slice());
    }

    /// A seed is an estimate, however many samples were asked for.
    #[test]
    fn a_seed_does_not_wait_for_min_samples() {
        let live = builder().min_samples(10).seed(seed()).build().unwrap();
        assert!(live.is_primed());
        assert_eq!(live.min_samples(), 10);

        // Without one, after a reset, it waits again.
        let mut live = live;
        live.reset();
        for t in 0..9 {
            live.update(&row(t));
            assert!(live.matrix().is_none());
        }
        live.update(&row(9));
        assert!(live.matrix().is_some());
    }

    /// The unadjusted form's first sample is a first sample again after a
    /// reset: it takes the whole weight.
    #[test]
    fn the_unadjusted_form_starts_again_after_a_reset() {
        let mut live = builder().unadjusted().population().build().unwrap();
        for t in 0..8 {
            live.update(&row(t));
        }
        live.reset();
        let reference = (&UNADJUSTED_POPULATION, &UNADJUSTED_MEANS);
        follows_pandas(live, reference.0, reference.1);
    }

    /// One variable: the matrix is its variance.
    #[test]
    fn one_variable_is_ewm_var() {
        let mut live = EwmCovariance::builder()
            .dim(1)
            .alpha(ALPHA)
            .build()
            .unwrap();
        let mut scalar = EwmVar::builder().alpha(ALPHA).build().unwrap();
        for t in 0..15 {
            live.update(&[sample(t, 0)]);
            let _ = scalar.update(sample(t, 0));
        }
        let (matrix, reading) = (live.matrix().unwrap(), scalar.value().unwrap());
        assert_eq!(matrix.as_slice().len(), 1);
        assert!((matrix.variance(0) / reading.variance - 1.0).abs() < 1e-11);
        assert_eq!(matrix.correlation(0, 0), 1.0);
    }

    #[test]
    fn a_decay_by_half_life() {
        let live = EwmCovariance::builder()
            .dim(2)
            .halflife(1.0)
            .build()
            .unwrap();
        assert_eq!(live.alpha(), 0.5);
    }

    /// Before any sample there are no means to show.
    #[test]
    fn a_new_one_has_no_means_yet() {
        use alloc::format;
        let live = builder().build().unwrap();
        assert!(format!("{live:?}").contains("means: None"));
    }

    /// The length is misuse whatever the values are.
    #[test]
    #[should_panic(expected = "sample must have dim values")]
    fn a_checked_sample_of_the_wrong_length_panics_before_it_is_read() {
        let _ = builder().build().unwrap().checked_update(&[1.0, f64::NAN]);
    }
}
