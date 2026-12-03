module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential Cancellation and Turan-Type Bounds for Reciprocal-Frequency Exponential Sums

We resolve MathOverflow question 516735 (asked by Pedro Caceres on November 6, 2026) in the
negative and establish a two-sided structural and asymptotic theory for the extremal cancellation
constant `c(theta, u, n)` of normalized exponential sums with coefficients tied to the reciprocal
frequencies `1 / lambda_j`.

For `theta in (0, 1)`, `u > 0`, and `n >= 1`, an `n`-tuple `lambda : Fin n -> C` is admissible if
its leading frequency is `1` and every entry satisfies `0 < Re(lambda_j) <= 1`. Writing
`f_lambda(ell) = sum_{j < n} exp(lambda_j * ell) / lambda_j`,
`M_{theta, u}(lambda) = sup_{ell in [theta * u, u]} exp(-ell) * ||f_lambda(ell)||`, and
`c(theta, u, n) = inf_{lambda admissible} M_{theta, u}(lambda)`, Caceres asked whether there exists
a polynomial lower bound `c(theta, u, n) >= C(theta) * (u * n)^(-A)` or whether `c(theta, u, n)`
decays exponentially in `n` or in `u`, and requested an explicit family of configurations forcing
exponential decay.

## Main results

1. **Structural properties and backward-average Laplace representation**
   (`backward_average_laplace_integral`, `turanConst_le_one`, `turanConst_antitone_theta`,
   `turanConst_antitone_n`, `turanConst_eq_one_of_n_eq_one`): continuity and compactness attainment
   of `normSup`, the improper Laplace integral identity
   `int_{t > 0} exp(-t) * Q_lambda(ell - t) dt = exp(-ell) * f_lambda(ell)` for
   `Q_lambda(s) = sum_{j < n} exp((lambda_j - 1) * s)`, comparison across the full half-strip
   `(0, 1]`, every closed substrip `[sigma_0, 1]`, and the critical line `Re(lambda) = 1`,
   monotonicity in `theta` and `n`, and the identity `c(theta, u, 1) = 1`.
2. **Inverted-horocycle family and all-positive Laguerre expansion**
   (`horocycleConfig_properties`, `laguerre_generating_function`, `horocycle_laguerre_expansion`,
   `horocycle_two_sided_sandwich`): for `n >= 2` and `rho in (0, 1)`, the pairwise-distinct
   conjugate-symmetric configuration `lambda_j = (1 - rho) / (1 - rho * exp(2 * pi * i * j / n))`
   lies on the tangent horocycle `|lambda - 1 / (1 + rho)| = rho / (1 + rho)` inside
   `[(1 - rho) / (1 + rho), 1] x i R`, yields a strictly positive real sum governed by an explicit
   all-positive Laguerre coefficient series, and satisfies a sharp two-sided exponential sandwich.
3. **Universal harmonic-mean bound, saddle-point rate, and negative resolution**
   (`turanConst_harmonic_exp_upper`, `turanConst_saddle_upper`, `turanConst_uniform_n_saddle_upper`,
   `turanConst_full_u_decay`, `stripTuranConst_harmonic_exp_upper`,
   `mathoverflow_516735_disproof_per_theta`, `mathoverflow_516735`): for all `theta in (0, 1)`,
   `u > 0`, and `n >= 2`,
   `c(theta, u, n) <= 2 * n * exp(-(theta / e) * (n * u / (n + u)))`; optimizing the saddle-point
   equilibrium `(1 - alpha) * kappa - log kappa = 1` yields the uniform-in-`u` upper bound
   `inf_{u >= 1} c(theta, u, n) <= 2 * n * exp(-theta * kappa_*(theta) * n)`; letting `n` scale
   linearly with `u` achieves the full exponential `u`-decay rate `-theta`; the exponential decay
   persists inside every closed strip `[sigma_0, 1] x i R`; and for every `theta in (0, 1)` no
   polynomial lower bound `C * (u * n)^(-A)` holds.
4. **Self-contained Turan Second Main Theorem and two-sided uniform exponential law**
   (`turan_second_main_theorem`, `turanConst_uniform_lower`, `turanConst_uniform_two_sided_log`):
   an elementary Chebyshev-minimax and discrete root-of-unity interpolation proof (valid for
   arbitrary, repeated, or zero nodes) yields
   `c(theta, u, n) >= (4 / n) * ((1 - theta) / (8 * e * (2 - theta)))^n` and
   `c(theta, u, n) >= 2 * ((1 - theta) / (10 * e * (2 - theta)))^n` uniformly for all `u > 0`,
   pinning down `inf_{u >= 1} c(theta, u, n) = exp(-Theta_theta(n))`.
5. **Critical-line regular arithmetic progressions and strict Poisson minimax**
   (`regularAP_poisson_tendsto`, `regularAP_uniform_error`, `poissonSup_strict_lower`,
   `poissonSup_minimax`, `critTuranConst_exp_u_decay`): equally spaced critical-line pairs
   `1 +- i * k * d` converge to the periodic exponential kernel of period `T = 2 * pi / d` with
   uniform `O(1 / (m + 1))` error on compact subintervals of `(0, T)`, their limiting supremum
   has strict unattained infimum `min(1, (u / (1 - exp(-u))) * exp(-theta * u))` over `d > 0`
   (exceeding `1` whenever `d >= 2 * pi / u`), and calibrated spacings force exponential `u`-decay
   on the critical line itself.
6. **Sharp dual phase transitions for two frequencies**
   (`turanConst_two_eq_one_iff`, `turanConst_two_ge_sin`, `critTuranConst_two_eq_one_iff`,
   `critTuranConst_two_ge_two_sin`, `critTuranConst_two_tendsto`): for `n = 2`, cancellation below
   `1` fails for all `u > 0` if and only if `theta <= 1 / 3` on `(0, 1] x i R` (with universal
   lower bound `sin(pi * (1 - theta) / (1 + theta))` for `theta in [1 / 3, 1)`), whereas on the
   critical line `Re(lambda) = 1` the threshold shifts to `theta <= 1 / 2`, with universal lower
   bound and exact `u -> infinity` limit `2 * sin(pi * (1 - theta) / (2 * (1 + theta)))` for
   `theta in (1 / 2, 1)`.
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Mathoverflow516735

private lemma div_neg_iff_num {a b : ℝ} (hb : 0 < b) : a / b < 0 ↔ a < 0 :=
  ⟨fun h => by
    have := mul_lt_mul_of_pos_right h hb; rwa [div_mul_cancel₀ _ hb.ne', zero_mul] at this,
   fun h => div_neg_of_neg_of_pos h hb⟩

private lemma div_pos_iff_num {a b : ℝ} (hb : 0 < b) : 0 < a / b ↔ 0 < a :=
  ⟨fun h => by
    have := mul_lt_mul_of_pos_right h hb; rwa [div_mul_cancel₀ _ hb.ne', zero_mul] at this,
   fun h => div_pos h hb⟩

private lemma hasSum_fin_sum {ι : Type*} [Fintype ι] {f : ι → ℕ → ℂ} {a : ι → ℂ}
    (h : ∀ i : ι, HasSum (f i) (a i)) :
    HasSum (fun k : ℕ => ∑ i : ι, f i k) (∑ i : ι, a i) :=
  hasSum_sum fun i _ => h i

private lemma hasSum_cauchy_antidiag {f g : ℕ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hnf : Summable (fun n => ‖f n‖))
    (hg : HasSum g b) (hng : Summable (fun n => ‖g n‖)) :
    HasSum (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) (a * b) := by
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p.1 * g p.2‖) :=
    (hnf.mul_of_nonneg hng (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr
      fun p => (norm_mul _ _).symm
  have hprod : HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (a * b) := by
    refine hprod_norm.of_norm.hasSum_iff.mpr ?_
    rw [Summable.tsum_prod' hprod_norm.of_norm fun i => (hg.mul_left (f i)).summable]
    have hrow : ∀ i : ℕ, (∑' j : ℕ, f i * g j) = f i * b := fun i => (hg.mul_left (f i)).tsum_eq
    simp_rw [hrow]
    exact (hf.mul_right b).tsum_eq
  let e : (Σ n : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal n}) ≃ ℕ × ℕ :=
    { toFun := fun x => x.2.1
      invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
      left_inv := fun ⟨n, ⟨p, hp⟩⟩ => by
        have hn : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp; subst hn; rfl
      right_inv := fun _ => rfl }
  refine ((e.hasSum_iff.mpr hprod).sigma fun n =>
    hasSum_fintype (fun q : {p : ℕ × ℕ // p ∈ Finset.antidiagonal n} => f q.1.1 * g q.1.2))
    |>.congr_fun fun n => (Finset.sum_coe_sort (Finset.antidiagonal n)
      (fun p => f p.1 * g p.2)).symm

/-! ## Section 1: Problem definitions, structural bounds, and Laplace representation -/

/-- A frequency tuple `lam : Fin n -> C` is admissible if its index-`0` entry equals `1` and every
entry lies in the half-strip `0 < Re(z) <= 1`. -/
def IsAdmissible {n : ℕ} (lam : Fin n → ℂ) : Prop :=
  (∀ i : Fin n, i.val = 0 → lam i = 1) ∧
    ∀ j : Fin n, 0 < (lam j).re ∧ (lam j).re ≤ 1

/-- A frequency tuple `lam : Fin n -> C` is `σ₀`-strip admissible if its index-`0` entry equals
`1` and every entry satisfies `σ₀ <= Re(z) <= 1`. -/
def IsStripAdmissible {n : ℕ} (σ₀ : ℝ) (lam : Fin n → ℂ) : Prop :=
  (∀ i : Fin n, i.val = 0 → lam i = 1) ∧
    ∀ j : Fin n, σ₀ ≤ (lam j).re ∧ (lam j).re ≤ 1

/-- A frequency tuple `lam : Fin n -> C` is critical-line admissible if its index-`0` entry equals
`1` and every entry has real part equal to `1`. -/
def IsCriticalLineAdmissible {n : ℕ} (lam : Fin n → ℂ) : Prop :=
  (∀ i : Fin n, i.val = 0 → lam i = 1) ∧
    ∀ j : Fin n, (lam j).re = 1

/-- The reciprocal-frequency exponential sum `f_lam(ℓ) = sum_{j < n} exp(lam_j * ℓ) / lam_j`. -/
noncomputable def expSum {n : ℕ} (lam : Fin n → ℂ) (ℓ : ℝ) : ℂ :=
  ∑ j : Fin n, Complex.exp (lam j * (ℓ : ℂ)) / lam j

/-- The normalized modulus `exp(-ℓ) * ||f_lam(ℓ)||`. -/
noncomputable def normExpSum {n : ℕ} (lam : Fin n → ℂ) (ℓ : ℝ) : ℝ :=
  Real.exp (-ℓ) * ‖expSum lam ℓ‖

/-- The shifted unit-coefficient exponential sum `Q_lam(s) = sum_{j < n} exp((lam_j - 1) * s)`. -/
noncomputable def unitExpSum {n : ℕ} (lam : Fin n → ℂ) (s : ℝ) : ℂ :=
  ∑ j : Fin n, Complex.exp ((lam j - 1) * (s : ℂ))

/-- The normalized supremum `M_{θ, u}(lam) = sup_{ℓ in [θ * u, u]} exp(-ℓ) * ||f_lam(ℓ)||`. -/
noncomputable def normSup {n : ℕ} (θ u : ℝ) (lam : Fin n → ℂ) : ℝ :=
  sSup (normExpSum lam '' Set.Icc (θ * u) u)

/-- The extremal cancellation constant `c(θ, u, n)` over all admissible `n`-tuples. -/
noncomputable def turanConst (θ u : ℝ) (n : ℕ) : ℝ :=
  sInf (normSup θ u '' {lam : Fin n → ℂ | IsAdmissible lam})

/-- The restricted cancellation constant `c_{σ₀}(θ, u, n)` over `σ₀`-strip admissible tuples. -/
noncomputable def stripTuranConst (σ₀ θ u : ℝ) (n : ℕ) : ℝ :=
  sInf (normSup θ u '' {lam : Fin n → ℂ | IsStripAdmissible σ₀ lam})

/-- The critical-line cancellation constant `c_crit(θ, u, n)` over `Re(lam_j) = 1` tuples. -/
noncomputable def critTuranConst (θ u : ℝ) (n : ℕ) : ℝ :=
  sInf (normSup θ u '' {lam : Fin n → ℂ | IsCriticalLineAdmissible lam})

theorem IsStripAdmissible.isAdmissible {n : ℕ} {σ₀ : ℝ} {lam : Fin n → ℂ}
    (hσ : 0 < σ₀) (h : IsStripAdmissible σ₀ lam) : IsAdmissible lam :=
  ⟨h.1, fun j => ⟨lt_of_lt_of_le hσ (h.2 j).1, (h.2 j).2⟩⟩

theorem IsCriticalLineAdmissible.isStripAdmissible {n : ℕ} {σ₀ : ℝ} {lam : Fin n → ℂ}
    (hσ : σ₀ ≤ 1) (h : IsCriticalLineAdmissible lam) : IsStripAdmissible σ₀ lam :=
  ⟨h.1, fun j => ⟨by linarith [h.2 j], by linarith [h.2 j]⟩⟩

theorem IsCriticalLineAdmissible.isAdmissible {n : ℕ} {lam : Fin n → ℂ}
    (h : IsCriticalLineAdmissible lam) : IsAdmissible lam :=
  (h.isStripAdmissible (by norm_num : (1 : ℝ) ≤ 1)).isAdmissible one_pos

theorem IsAdmissible.ne_zero {n : ℕ} {lam : Fin n → ℂ} (h : IsAdmissible lam) (j : Fin n) :
    lam j ≠ 0 := by
  intro hj
  have hre := (h.2 j).1
  rw [hj, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

theorem IsAdmissible.inv_re_pos {n : ℕ} {lam : Fin n → ℂ} (h : IsAdmissible lam) (j : Fin n) :
    0 < ((lam j)⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos (h.2 j).1 (Complex.normSq_pos.mpr (h.ne_zero j))

/-- Shifted exponential-sum representation pulling `exp(-ℓ)` inside each summand. -/
theorem cexp_neg_mul_expSum {n : ℕ} (lam : Fin n → ℂ) (ℓ : ℝ) :
    (Real.exp (-ℓ) : ℂ) * expSum lam ℓ =
      ∑ j : Fin n, Complex.exp ((lam j - 1) * (ℓ : ℂ)) / lam j := by
  rw [Complex.ofReal_exp, Complex.ofReal_neg, expSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_div_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem normExpSum_eq_norm_shifted {n : ℕ} (lam : Fin n → ℂ) (ℓ : ℝ) :
    normExpSum lam ℓ = ‖∑ j : Fin n, Complex.exp ((lam j - 1) * (ℓ : ℂ)) / lam j‖ := by
  rw [← cexp_neg_mul_expSum, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, normExpSum]

theorem normExpSum_nonneg {n : ℕ} (lam : Fin n → ℂ) (ℓ : ℝ) :
    0 ≤ normExpSum lam ℓ :=
  mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

theorem continuous_expSum {n : ℕ} (lam : Fin n → ℂ) :
    Continuous (expSum lam) := by
  unfold expSum
  refine continuous_finsetSum _ fun j _ => ?_
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).div_const _

theorem continuous_normExpSum {n : ℕ} (lam : Fin n → ℂ) :
    Continuous (normExpSum lam) :=
  (Real.continuous_exp.comp continuous_neg).mul (continuous_expSum lam).norm

private lemma interval_nonempty {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    (Set.Icc (θ * u) u).Nonempty :=
  ⟨u, mul_le_of_le_one_left hu hθ, le_rfl⟩

private lemma normExpSum_image_bddAbove {n : ℕ} (θ u : ℝ) (lam : Fin n → ℂ) :
    BddAbove (normExpSum lam '' Set.Icc (θ * u) u) :=
  (isCompact_Icc.image (continuous_normExpSum lam)).bddAbove

/-- Compactness attainment and elementary properties of `normSup`. -/
theorem normSup_attained {n : ℕ} {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) (lam : Fin n → ℂ) :
    ∃ ℓ₀ ∈ Set.Icc (θ * u) u, normExpSum lam ℓ₀ = normSup θ u lam := by
  have hne := (interval_nonempty hθ hu).image (normExpSum lam)
  have hcomp : IsCompact (normExpSum lam '' Set.Icc (θ * u) u) :=
    isCompact_Icc.image (continuous_normExpSum lam)
  exact hcomp.sSup_mem hne

theorem le_normSup_of_mem {n : ℕ} {θ u ℓ : ℝ} (lam : Fin n → ℂ)
    (hℓ : ℓ ∈ Set.Icc (θ * u) u) : normExpSum lam ℓ ≤ normSup θ u lam :=
  le_csSup (normExpSum_image_bddAbove θ u lam) ⟨ℓ, hℓ, rfl⟩

theorem normSup_le_iff {n : ℕ} {θ u B : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) (lam : Fin n → ℂ) :
    normSup θ u lam ≤ B ↔ ∀ ℓ ∈ Set.Icc (θ * u) u, normExpSum lam ℓ ≤ B := by
  constructor
  · intro h ℓ hℓ
    exact (le_normSup_of_mem lam hℓ).trans h
  · intro h
    exact csSup_le ((interval_nonempty hθ hu).image _) (by rintro _ ⟨ℓ, hℓ, rfl⟩; exact h ℓ hℓ)

theorem normSup_nonneg {n : ℕ} {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) (lam : Fin n → ℂ) :
    0 ≤ normSup θ u lam :=
  (normExpSum_nonneg lam u).trans
    (le_normSup_of_mem lam ⟨mul_le_of_le_one_left hu hθ, le_rfl⟩)

theorem normSup_le_sum_inv_norm {n : ℕ} {θ u : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hu : 0 ≤ u)
    {lam : Fin n → ℂ} (hlam : IsAdmissible lam) :
    normSup θ u lam ≤ ∑ j : Fin n, 1 / ‖lam j‖ := by
  rw [normSup_le_iff hθ₁ hu]
  intro ℓ hℓ
  have hℓ0 : 0 ≤ ℓ := (mul_nonneg hθ₀ hu).trans hℓ.1
  rw [normExpSum_eq_norm_shifted]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_div, Complex.norm_exp]
  have hre : ((lam j - 1) * (ℓ : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlam.2 j).2) hℓ0
  have hexp : Real.exp (((lam j - 1) * (ℓ : ℂ)).re) ≤ 1 := Real.exp_le_one_iff.mpr hre
  exact div_le_div_of_nonneg_right hexp (norm_nonneg _)

/-- Improper Laplace integral representation `int_{t > 0} exp(-t) * Q_lam(ℓ - t) dt =
exp(-ℓ) * f_lam(ℓ)`, identifying `exp(-ℓ) * f_lam(ℓ)` with the exponentially weighted backward
average of the unit-coefficient exponential sum `Q_lam`. -/
theorem backward_average_laplace_integral {n : ℕ} {lam : Fin n → ℂ}
    (hre : ∀ j : Fin n, 0 < (lam j).re) (ℓ : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(t : ℂ)) * unitExpSum lam (ℓ - t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * unitExpSum lam (ℓ - t)) =
        (Real.exp (-ℓ) : ℂ) * expSum lam ℓ := by
  have hne : ∀ j : Fin n, lam j ≠ 0 := by
    intro j hj
    have := hre j
    rw [hj, Complex.zero_re] at this
    exact lt_irrefl 0 this
  have hterm_eq : ∀ (j : Fin n) (t : ℝ),
      Complex.exp (-(t : ℂ)) * Complex.exp ((lam j - 1) * ((ℓ - t : ℝ) : ℂ)) =
        Complex.exp ((lam j - 1) * (ℓ : ℂ)) * Complex.exp (-lam j * (t : ℂ)) := by
    intro j t
    rw [← Complex.exp_add, ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have hterm_int : ∀ j : Fin n,
      IntegrableOn (fun t : ℝ => Complex.exp (-lam j * (t : ℂ))) (Set.Ioi 0) := by
    intro j
    have hσ : 0 < (lam j).re := hre j
    have hreal : IntegrableOn (fun t : ℝ => Real.exp (-(lam j).re * t)) (Set.Ioi 0) := by
      have hbase : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_neg_Ioi 0
      have hcomp : IntegrableOn (fun t : ℝ => Real.exp (-((lam j).re * t))) (Set.Ioi 0) := by
        have h1 := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun x : ℝ => Real.exp (-x)) 0 hσ).mpr (by simpa only [mul_zero] using hbase)
        exact h1
      exact hcomp.congr_fun (fun t _ => by dsimp; congr 1; ring) measurableSet_Ioi
    refine hreal.mono' ?_ ?_
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, le_refl]
  have hterm_val : ∀ j : Fin n,
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-lam j * (t : ℂ))) = (lam j)⁻¹ := by
    intro j
    let F : ℝ → ℂ := fun t => -(Complex.exp (-lam j * (t : ℂ)) / lam j)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (Complex.exp (-lam j * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => -lam j * (x : ℂ)) (-lam j) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-lam j)
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-lam j * (x : ℂ)))
          (Complex.exp (-lam j * (t : ℂ)) * (-lam j)) t := h1.cexp
      have h3 := (h2.div_const (lam j)).neg
      have hsimp : -(Complex.exp (-lam j * (t : ℂ)) * (-lam j) / lam j) =
          Complex.exp (-lam j * (t : ℂ)) := by
        field_simp [hne j]
      rwa [hsimp] at h3
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : (fun t : ℝ => ‖F t‖) =
          fun t : ℝ => Real.exp (-(lam j).re * t) / ‖lam j‖ := by
        ext t
        simp only [F, norm_neg, norm_div, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hnorm]
      have hlin : Tendsto (fun t : ℝ => (lam j).re * t) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (hre j) tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (-(lam j).re * t)) atTop (𝓝 0) := by
        have hsub : ∀ t : ℝ, -(lam j).re * t = -((lam j).re * t) := fun t => by ring
        simp_rw [hsub]
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)
      simpa using hexp.div_const ‖lam j‖
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hterm_int j) htend
    have hF0 : (0 : ℂ) - F 0 = (lam j)⁻¹ := by
      simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div, sub_neg_eq_add,
        zero_add]
    rwa [hF0] at hint
  have hfn : (fun t : ℝ => Complex.exp (-(t : ℂ)) * unitExpSum lam (ℓ - t)) =
      fun t : ℝ => ∑ j : Fin n,
        Complex.exp ((lam j - 1) * (ℓ : ℂ)) * Complex.exp (-lam j * (t : ℂ)) := by
    ext t
    simp only [unitExpSum, Finset.mul_sum, hterm_eq]
  rw [hfn]
  refine ⟨integrable_finsetSum _ fun j _ => (hterm_int j).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun j _ => (hterm_int j).const_mul _, cexp_neg_mul_expSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, hterm_val j, div_eq_mul_inv]

private lemma critAdmissible_nonempty (n : ℕ) :
    {lam : Fin n → ℂ | IsCriticalLineAdmissible lam}.Nonempty :=
  ⟨fun _ => 1, fun _ _ => rfl, fun _ => Complex.one_re⟩

private lemma stripAdmissible_nonempty {σ₀ : ℝ} (hσ : σ₀ ≤ 1) (n : ℕ) :
    {lam : Fin n → ℂ | IsStripAdmissible σ₀ lam}.Nonempty :=
  let ⟨lam, h⟩ := critAdmissible_nonempty n
  ⟨lam, h.isStripAdmissible hσ⟩

private lemma admissible_nonempty (n : ℕ) :
    {lam : Fin n → ℂ | IsAdmissible lam}.Nonempty :=
  let ⟨lam, h⟩ := critAdmissible_nonempty n
  ⟨lam, h.isAdmissible⟩

private lemma bddBelow_normSup_image {n : ℕ} {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u)
    (S : Set (Fin n → ℂ)) : BddBelow (normSup θ u '' S) :=
  ⟨0, by rintro _ ⟨lam, _, rfl⟩; exact normSup_nonneg hθ hu lam⟩

theorem turanConst_le_of_isAdmissible {n : ℕ} {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u)
    {lam : Fin n → ℂ} (hlam : IsAdmissible lam) :
    turanConst θ u n ≤ normSup θ u lam :=
  csInf_le (bddBelow_normSup_image hθ hu _) ⟨lam, hlam, rfl⟩

theorem stripTuranConst_le_of_isStripAdmissible {n : ℕ} {σ₀ θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u)
    {lam : Fin n → ℂ} (hlam : IsStripAdmissible σ₀ lam) :
    stripTuranConst σ₀ θ u n ≤ normSup θ u lam :=
  csInf_le (bddBelow_normSup_image hθ hu _) ⟨lam, hlam, rfl⟩

theorem critTuranConst_le_of_isCriticalLineAdmissible {n : ℕ} {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u)
    {lam : Fin n → ℂ} (hlam : IsCriticalLineAdmissible lam) :
    critTuranConst θ u n ≤ normSup θ u lam :=
  csInf_le (bddBelow_normSup_image hθ hu _) ⟨lam, hlam, rfl⟩

theorem le_turanConst_iff {n : ℕ} {θ u B : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    B ≤ turanConst θ u n ↔ ∀ lam : Fin n → ℂ, IsAdmissible lam → B ≤ normSup θ u lam := by
  constructor
  · intro h lam hlam
    exact h.trans (turanConst_le_of_isAdmissible hθ hu hlam)
  · intro h
    exact le_csInf ((admissible_nonempty n).image _)
      (by rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam)

theorem le_critTuranConst_iff {n : ℕ} {θ u B : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    B ≤ critTuranConst θ u n ↔
      ∀ lam : Fin n → ℂ, IsCriticalLineAdmissible lam → B ≤ normSup θ u lam := by
  constructor
  · intro h lam hlam
    exact h.trans (critTuranConst_le_of_isCriticalLineAdmissible hθ hu hlam)
  · intro h
    exact le_csInf ((critAdmissible_nonempty n).image _)
      (by rintro _ ⟨lam, hlam, rfl⟩; exact h lam hlam)

/-- Comparison across the full half-strip, closed substrips, and the critical line. -/
theorem turanConst_le_stripTuranConst {σ₀ θ u : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ ≤ 1)
    (hθ : θ ≤ 1) (hu : 0 ≤ u) (n : ℕ) :
    turanConst θ u n ≤ stripTuranConst σ₀ θ u n :=
  csInf_le_csInf (bddBelow_normSup_image hθ hu _) ((stripAdmissible_nonempty hσ₁ n).image _)
    (Set.image_mono fun _ h => h.isAdmissible hσ₀)

theorem stripTuranConst_le_critTuranConst {σ₀ θ u : ℝ} (hσ₁ : σ₀ ≤ 1)
    (hθ : θ ≤ 1) (hu : 0 ≤ u) (n : ℕ) :
    stripTuranConst σ₀ θ u n ≤ critTuranConst θ u n :=
  csInf_le_csInf (bddBelow_normSup_image hθ hu _) ((critAdmissible_nonempty n).image _)
    (Set.image_mono fun _ h => h.isStripAdmissible hσ₁)

theorem turanConst_le_critTuranConst {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) (n : ℕ) :
    turanConst θ u n ≤ critTuranConst θ u n :=
  csInf_le_csInf (bddBelow_normSup_image hθ hu _) ((critAdmissible_nonempty n).image _)
    (Set.image_mono fun _ h => h.isAdmissible)

private lemma pad_normSup_le {θ u ε : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) (hε : 0 < ε)
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) (lam : Fin n₁ → ℂ) :
    let M : ℝ := ((n₂ : ℝ) + 1) / ε
    let ext : Fin n₂ → ℂ := fun j =>
      if h : j.val < n₁ then lam ⟨j.val, h⟩
      else 1 + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ)
    (∀ i : Fin n₁, i.val = 0 → lam i = 1) →
      (∀ i : Fin n₂, i.val = 0 → ext i = 1) ∧
        normSup θ u ext ≤ normSup θ u lam + ε := by
  intro M ext h0
  have hMpos : 0 < M := div_pos (by positivity) hε
  refine ⟨fun i hi => ?_, ?_⟩
  · have hlt : i.val < n₁ := by omega
    simp only [ext, dif_pos hlt]
    exact h0 ⟨i.val, hlt⟩ hi
  · rw [normSup_le_iff hθ hu]
    intro ℓ hℓ
    rw [normExpSum_eq_norm_shifted]
    have hsplit : (∑ j : Fin n₂, Complex.exp ((ext j - 1) * (ℓ : ℂ)) / ext j) =
        (∑ i : Fin n₁, Complex.exp ((lam i - 1) * (ℓ : ℂ)) / lam i) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁),
            Complex.exp ((ext j - 1) * (ℓ : ℂ)) / ext j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n₂ => j.val < n₁)]
      congr 1
      refine (Finset.sum_nbij' (fun i : Fin n₁ => (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin n₂))
        (fun j : Fin n₂ => ⟨j.val % n₁, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_ ?_).symm
      · intro i _; simp [i.isLt]
      · intro _ _; exact Finset.mem_univ _
      · intro i _; ext; exact Nat.mod_eq_of_lt i.isLt
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        ext; exact Nat.mod_eq_of_lt hj
      · intro i _
        simp only [ext, dif_pos i.isLt]
    rw [hsplit]
    have hmain : ‖∑ i : Fin n₁, Complex.exp ((lam i - 1) * (ℓ : ℂ)) / lam i‖ ≤
        normSup θ u lam := by
      rw [← normExpSum_eq_norm_shifted]
      exact le_normSup_of_mem lam hℓ
    have htail : ‖∑ j ∈ Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁),
        Complex.exp ((ext j - 1) * (ℓ : ℂ)) / ext j‖ ≤ ε := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁),
          ‖Complex.exp ((ext j - 1) * (ℓ : ℂ)) / ext j‖ ≤ ε / ((n₂ : ℝ) + 1) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [ext, dif_neg hj, norm_div, Complex.norm_exp]
        have hre0 : ((1 + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ) - 1) * (ℓ : ℂ)).re =
            0 := by
          simp [Complex.mul_re]
        rw [hre0, Real.exp_zero]
        have hy : M ≤ ((j.val : ℝ) + 1) * M :=
          le_mul_of_one_le_left hMpos.le (by linarith [j.val.cast_nonneg (α := ℝ)])
        have hnorm : M ≤ ‖(1 : ℂ) + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ)‖ := by
          have him : ((1 : ℂ) + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ)).im =
              ((j.val : ℝ) + 1) * M := by simp
          calc M ≤ ((j.val : ℝ) + 1) * M := hy
            _ ≤ |((j.val : ℝ) + 1) * M| := le_abs_self _
            _ = |((1 : ℂ) + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ)).im| := by rw [him]
            _ ≤ ‖(1 : ℂ) + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ)‖ :=
                Complex.abs_im_le_norm _
        have hinv : 1 / ‖(1 : ℂ) + Complex.I * ((((j.val : ℝ) + 1) * M : ℝ) : ℂ)‖ ≤ 1 / M :=
          one_div_le_one_div_of_le hMpos hnorm
        have hMeq : 1 / M = ε / ((n₂ : ℝ) + 1) := by
          simp only [M, one_div_div]
        rwa [hMeq] at hinv
      calc ‖∑ j ∈ Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁),
              Complex.exp ((ext j - 1) * (ℓ : ℂ)) / ext j‖
          ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁),
              ‖Complex.exp ((ext j - 1) * (ℓ : ℂ)) / ext j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁),
              (ε / ((n₂ : ℝ) + 1)) := Finset.sum_le_sum hterm
        _ ≤ ((n₂ : ℝ) * (ε / ((n₂ : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard : ((Finset.univ.filter (fun j : Fin n₂ => ¬ j.val < n₁)).card : ℝ) ≤
                (n₂ : ℝ) := by
              exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ ε := by
            rw [← mul_div_assoc]
            exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact (norm_add_le _ _).trans (add_le_add hmain htail)

/-- Adding high-frequency critical-line terms shows `critTuranConst` and `turanConst` are antitone
in `n` for `n >= 1`. -/
theorem critTuranConst_antitone_n {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) :
    critTuranConst θ u n₂ ≤ critTuranConst θ u n₁ := by
  refine le_csInf ((critAdmissible_nonempty n₁).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h0, hsup⟩ := pad_normSup_le hθ hu hε hn₁ hn lam hlam.1
  refine (critTuranConst_le_of_isCriticalLineAdmissible hθ hu ⟨h0, fun j => ?_⟩).trans hsup
  split_ifs with hj
  · exact hlam.2 ⟨j.val, hj⟩
  · simp

theorem turanConst_antitone_n {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) :
    turanConst θ u n₂ ≤ turanConst θ u n₁ := by
  refine le_csInf ((admissible_nonempty n₁).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h0, hsup⟩ := pad_normSup_le hθ hu hε hn₁ hn lam hlam.1
  refine (turanConst_le_of_isAdmissible hθ hu ⟨h0, fun j => ?_⟩).trans hsup
  split_ifs with hj
  · exact hlam.2 ⟨j.val, hj⟩
  · simp

/-- Exact value `c(θ, u, 1) = c_crit(θ, u, 1) = 1`, and consequent universal upper bound `<= 1`. -/
theorem turanConst_eq_one_of_n_eq_one {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    turanConst θ u 1 = 1 := by
  have hval : ∀ lam : Fin 1 → ℂ, IsAdmissible lam → normSup θ u lam = 1 := by
    intro lam hlam
    have h0 : lam 0 = 1 := hlam.1 0 rfl
    have hfn : normExpSum lam = fun _ => 1 := by
      ext ℓ
      rw [normExpSum_eq_norm_shifted, Fin.sum_univ_one, h0]
      simp
    rw [normSup, hfn, Set.Nonempty.image_const (interval_nonempty hθ hu), csSup_singleton]
  have himg : normSup θ u '' {lam : Fin 1 → ℂ | IsAdmissible lam} = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hlam, rfl⟩; exact hval lam hlam
    · rintro rfl
      obtain ⟨lam, hlam⟩ := admissible_nonempty 1
      exact ⟨lam, hlam, hval lam hlam⟩
  rw [turanConst, himg, csInf_singleton]

theorem critTuranConst_eq_one_of_n_eq_one {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) :
    critTuranConst θ u 1 = 1 := by
  have hval : ∀ lam : Fin 1 → ℂ, IsCriticalLineAdmissible lam → normSup θ u lam = 1 := by
    intro lam hlam
    have h0 : lam 0 = 1 := hlam.1 0 rfl
    have hfn : normExpSum lam = fun _ => 1 := by
      ext ℓ
      rw [normExpSum_eq_norm_shifted, Fin.sum_univ_one, h0]
      simp
    rw [normSup, hfn, Set.Nonempty.image_const (interval_nonempty hθ hu), csSup_singleton]
  have himg : normSup θ u '' {lam : Fin 1 → ℂ | IsCriticalLineAdmissible lam} = {1} := by
    ext x
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨lam, hlam, rfl⟩; exact hval lam hlam
    · rintro rfl
      obtain ⟨lam, hlam⟩ := critAdmissible_nonempty 1
      exact ⟨lam, hlam, hval lam hlam⟩
  rw [critTuranConst, himg, csInf_singleton]

theorem critTuranConst_le_one {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    critTuranConst θ u n ≤ 1 :=
  (critTuranConst_antitone_n hθ hu le_rfl hn).trans (critTuranConst_eq_one_of_n_eq_one hθ hu).le

theorem stripTuranConst_le_one {σ₀ θ u : ℝ} (hσ : σ₀ ≤ 1) (hθ : θ ≤ 1) (hu : 0 ≤ u)
    {n : ℕ} (hn : 1 ≤ n) : stripTuranConst σ₀ θ u n ≤ 1 :=
  (stripTuranConst_le_critTuranConst hσ hθ hu n).trans (critTuranConst_le_one hθ hu hn)

theorem turanConst_le_one {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    turanConst θ u n ≤ 1 :=
  (turanConst_le_critTuranConst hθ hu n).trans (critTuranConst_le_one hθ hu hn)

theorem turanConst_nonneg {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ turanConst θ u n :=
  (le_turanConst_iff hθ hu).mpr fun lam _ => normSup_nonneg hθ hu lam

/-- Monotonicity of `turanConst` and `critTuranConst` with respect to `θ` (larger `θ` shrinks the
interval `[θ * u, u]`). -/
theorem turanConst_antitone_theta {θ₁ θ₂ u : ℝ} (hθ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 1) (hu : 0 ≤ u)
    (n : ℕ) : turanConst θ₂ u n ≤ turanConst θ₁ u n := by
  refine le_csInf ((admissible_nonempty n).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine (turanConst_le_of_isAdmissible hθ₂ hu hlam).trans ?_
  exact csSup_le_csSup (normExpSum_image_bddAbove θ₁ u lam)
    ((interval_nonempty hθ₂ hu).image _)
    (Set.image_mono (Set.Icc_subset_Icc_left (mul_le_mul_of_nonneg_right hθ hu)))

theorem critTuranConst_antitone_theta {θ₁ θ₂ u : ℝ} (hθ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 1) (hu : 0 ≤ u)
    (n : ℕ) : critTuranConst θ₂ u n ≤ critTuranConst θ₁ u n := by
  refine le_csInf ((critAdmissible_nonempty n).image _) ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine (critTuranConst_le_of_isCriticalLineAdmissible hθ₂ hu hlam).trans ?_
  exact csSup_le_csSup (normExpSum_image_bddAbove θ₁ u lam)
    ((interval_nonempty hθ₂ hu).image _)
    (Set.image_mono (Set.Icc_subset_Icc_left (mul_le_mul_of_nonneg_right hθ hu)))


/-! ## Section 2: Inverted-horocycle family and all-positive Laguerre expansion -/

/-- The `n`-th root of unity `exp(2 * pi * I * j / n)` indexed by `j : Fin n`. -/
noncomputable def rootOfUnity (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (n : ℂ))

/-- The inverted-horocycle frequency configuration
`lam^{(n, ρ)}_j = (1 - ρ) / (1 - ρ * exp(2 * pi * I * j / n))`. -/
noncomputable def horocycleConfig (n : ℕ) (ρ : ℝ) (j : Fin n) : ℂ :=
  ((1 - ρ : ℝ) : ℂ) / (1 - (ρ : ℂ) * rootOfUnity n j)

/-- The `k`-th positive Laguerre expansion coefficient
`c_k(s) = sum_{r = 2}^k choose(k - 2, r - 2) * s^r / r!` of `(1 - t) * exp(s * t / (1 - t))`. -/
noncomputable def laguerreCoeff (k : ℕ) (s : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 k, (Nat.choose (k - 2) (r - 2) : ℝ) * s ^ r / (Nat.factorial r : ℝ)

private lemma norm_rootOfUnity {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ‖rootOfUnity n j‖ = 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (j.val : ℂ) / (n : ℂ) =
      (((2 * Real.pi * (j.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [hn']
  rw [rootOfUnity, harg, Complex.norm_exp_ofReal_mul_I]

private lemma rootOfUnity_zero {n : ℕ} (j : Fin n) (hj : j.val = 0) :
    rootOfUnity n j = 1 := by
  simp [rootOfUnity, hj]

private lemma rootOfUnity_injective (n : ℕ) : Function.Injective (rootOfUnity n) := by
  intro j₁ j₂ h
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => Fin.elim0 (hn0 ▸ j₁)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [rootOfUnity] at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨m, hm⟩ := h
  have hmul : (j₁.val : ℂ) = (j₂.val : ℂ) + (m : ℂ) * (n : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
    apply mul_left_cancel₀ h2piI
    have h1 : (2 * (Real.pi : ℂ) * Complex.I * (j₁.val : ℂ) / (n : ℂ)) * (n : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * (j₂.val : ℂ) / (n : ℂ) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (n : ℂ) := by
      rw [hm]
    rw [div_mul_cancel₀ _ hn', add_mul, div_mul_cancel₀ _ hn'] at h1
    linear_combination h1
  have hint : (j₁.val : ℤ) = (j₂.val : ℤ) + m * (n : ℤ) := by
    have hre := congr_arg Complex.re hmul
    simp only [Complex.natCast_re, Complex.add_re, Complex.mul_re, Complex.intCast_re,
      Complex.intCast_im, Complex.natCast_im, mul_zero, sub_zero] at hre
    exact_mod_cast hre
  have hm0 : m = 0 := by
    have h1 : (0 : ℤ) ≤ j₁.val := Int.natCast_nonneg _
    have h2 : (j₁.val : ℤ) < n := Int.ofNat_lt.mpr j₁.isLt
    have h3 : (0 : ℤ) ≤ j₂.val := Int.natCast_nonneg _
    have h4 : (j₂.val : ℤ) < n := Int.ofNat_lt.mpr j₂.isLt
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : m * (n : ℤ) ≤ -(n : ℤ) := by
        have : m ≤ -1 := by omega
        nlinarith
      linarith
    · have : (n : ℤ) ≤ m * (n : ℤ) := by
        have : 1 ≤ m := by omega
        nlinarith
      linarith
  subst hm0
  ext
  omega

private lemma rootOfUnity_denom_ne_zero {n : ℕ} {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (j : Fin n) : (1 : ℂ) - (ρ : ℂ) * rootOfUnity n j ≠ 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => Fin.elim0 (hn0 ▸ j)
  intro h
  have h1 : (ρ : ℂ) * rootOfUnity n j = 1 := (sub_eq_zero.mp h).symm
  have hnorm := congr_arg norm h1
  rw [norm_mul, norm_one, norm_rootOfUnity hn j, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hρ₀.le] at hnorm
  linarith

/-- Orthogonality of powers of `n`-th roots of unity: `sum_{j < n} (zeta_n^j)^k` equals `n` when
`n | k` and `0` otherwise. -/
private lemma sum_rootOfUnity_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ j : Fin n, rootOfUnity n j ^ k) = if n ∣ k then (n : ℂ) else 0 := by
  have hn0 : 0 < n := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  let ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))
  have hpow : ∀ j : Fin n, rootOfUnity n j ^ k = ω ^ j.val := by
    intro j
    simp only [rootOfUnity, ω, ← Complex.exp_nat_mul]
    congr 1
    field_simp [hnc]
  simp_rw [hpow]
  have hrange : (∑ j : Fin n, ω ^ j.val) = ∑ m ∈ Finset.range n, ω ^ m :=
    Fin.sum_univ_eq_sum_range (fun m => ω ^ m) n
  rw [hrange]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    have hω1 : ω = 1 := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((n * q : ℕ) : ℂ) / (n : ℂ) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        field_simp [hnc]
      simp only [ω, harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    simp [hω1]
  · have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
      have hmul : (k : ℂ) = (m : ℂ) * (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have h2 : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) * (n : ℂ) =
            ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (n : ℂ) := by rw [hm]
        rw [div_mul_cancel₀ _ hnc] at h2
        linear_combination h2
      have hint : (k : ℤ) = m * (n : ℤ) := by
        have hre := congr_arg Complex.re hmul
        simp only [Complex.natCast_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
          Complex.natCast_im, mul_zero, sub_zero] at hre
        exact_mod_cast hre
      have hm_nonneg : 0 ≤ m := by
        by_contra hneg
        push Not at hneg
        have : m * (n : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (by exact_mod_cast hn0)
        have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
        linarith
      refine hdvd ⟨m.toNat, ?_⟩
      have : (k : ℤ) = (n : ℤ) * (m.toNat : ℤ) := by
        rw [Int.toNat_of_nonneg hm_nonneg]; linarith
      exact_mod_cast this
    have hωn : ω ^ n = 1 := by
      simp only [ω, ← Complex.exp_nat_mul]
      have harg : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ)) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        field_simp [hnc]
      rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
    rw [geom_sum_eq hωne, hωn, sub_self, zero_div]

/-- Geometric and admissibility properties of the inverted-horocycle configuration: strip
admissibility in `[(1 - ρ) / (1 + ρ), 1]`, full admissibility, pairwise distinctness, exact
horocycle circle equation `|lam_j - 1 / (1 + ρ)| = ρ / (1 + ρ)`, conjugate symmetry, and
reciprocal real-part lower bound `Re(1 / lam_j) >= 1`. -/
theorem horocycleConfig_properties {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    IsStripAdmissible ((1 - ρ) / (1 + ρ)) (horocycleConfig n ρ) ∧
      IsAdmissible (horocycleConfig n ρ) ∧
      Function.Injective (horocycleConfig n ρ) ∧
      (∀ j : Fin n,
        ‖horocycleConfig n ρ j - ((1 / (1 + ρ) : ℝ) : ℂ)‖ = ρ / (1 + ρ)) ∧
      (∀ j : Fin n,
        starRingEnd ℂ (horocycleConfig n ρ j) =
          horocycleConfig n ρ ⟨(n - j.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt hn)⟩) ∧
      (∀ j : Fin n, 1 ≤ ((horocycleConfig n ρ j)⁻¹).re) := by
  have hn0 : 0 < n := by omega
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h1p : 0 < 1 + ρ := by linarith
  have h1mc : ((1 - ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1m.ne'
  have h1pc : ((1 + ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1p.ne'
  have hcircle : ∀ j : Fin n,
      ‖horocycleConfig n ρ j - ((1 / (1 + ρ) : ℝ) : ℂ)‖ = ρ / (1 + ρ) := by
    intro j
    have hden := rootOfUnity_denom_ne_zero hρ₀ hρ₁ j
    let ζ : ℂ := rootOfUnity n j
    have hζ : ‖ζ‖ = 1 := norm_rootOfUnity hn0 j
    have hζne : ζ ≠ 0 := fun h => by simp [h] at hζ
    have hbar : starRingEnd ℂ ζ = ζ⁻¹ := by
      apply mul_left_cancel₀ hζne
      rw [mul_inv_cancel₀ hζne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
      simp
    have halg : horocycleConfig n ρ j - ((1 / (1 + ρ) : ℝ) : ℂ) =
        ((ρ / (1 + ρ) : ℝ) : ℂ) * ((ζ - (ρ : ℂ)) / (1 - (ρ : ℂ) * ζ)) := by
      have h1pc' : (1 : ℂ) + (ρ : ℂ) ≠ 0 := by exact_mod_cast h1p.ne'
      simp only [horocycleConfig, ζ]
      push_cast
      rw [div_sub_div _ _ hden h1pc', div_mul_div_comm]
      congr 1 <;> ring
    have hmöb : ‖(ζ - (ρ : ℂ)) / (1 - (ρ : ℂ) * ζ)‖ = 1 := by
      rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
      have hfactor : ζ - (ρ : ℂ) = ζ * starRingEnd ℂ (1 - (ρ : ℂ) * ζ) := by
        simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, hbar]
        rw [mul_sub, mul_one, mul_comm (ρ : ℂ) ζ⁻¹, ← mul_assoc, mul_inv_cancel₀ hζne, one_mul]
      rw [hfactor, norm_mul, hζ, one_mul, Complex.norm_conj]
    rw [halg, norm_mul, hmöb, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hρ₀ h1p).le]
  have hstrip : IsStripAdmissible ((1 - ρ) / (1 + ρ)) (horocycleConfig n ρ) := by
    refine ⟨fun i hi => ?_, fun j => ?_⟩
    · simp only [horocycleConfig, rootOfUnity_zero i hi, mul_one]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact div_self h1mc
    · have hc := hcircle j
      have habs : |(horocycleConfig n ρ j).re - 1 / (1 + ρ)| ≤ ρ / (1 + ρ) := by
        have hre : (horocycleConfig n ρ j - ((1 / (1 + ρ) : ℝ) : ℂ)).re =
            (horocycleConfig n ρ j).re - 1 / (1 + ρ) := by
          rw [Complex.sub_re, Complex.ofReal_re]
        rw [← hre, ← hc]
        exact Complex.abs_re_le_norm _
      rw [abs_le] at habs
      have hlo : 1 / (1 + ρ) - ρ / (1 + ρ) = (1 - ρ) / (1 + ρ) := by ring
      have hhi : 1 / (1 + ρ) + ρ / (1 + ρ) = 1 := by field_simp [h1p.ne']
      exact ⟨by linarith [habs.1, hlo], by linarith [habs.2, hhi]⟩
  have hadm : IsAdmissible (horocycleConfig n ρ) := hstrip.isAdmissible (div_pos h1m h1p)
  have hinj : Function.Injective (horocycleConfig n ρ) := by
    intro j₁ j₂ h
    simp only [horocycleConfig] at h
    have hd1 := rootOfUnity_denom_ne_zero hρ₀ hρ₁ j₁
    have hd2 := rootOfUnity_denom_ne_zero hρ₀ hρ₁ j₂
    rw [div_eq_div_iff hd1 hd2] at h
    have hsub := mul_left_cancel₀ h1mc h
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ₀.ne'
    have hζ : rootOfUnity n j₁ = rootOfUnity n j₂ :=
      mul_left_cancel₀ hρc (by linear_combination hsub)
    exact rootOfUnity_injective n hζ
  have hconj : ∀ j : Fin n,
      starRingEnd ℂ (horocycleConfig n ρ j) =
        horocycleConfig n ρ ⟨(n - j.val) % n, Nat.mod_lt _ hn0⟩ := by
    intro j
    have hζconj : starRingEnd ℂ (rootOfUnity n j) =
        rootOfUnity n ⟨(n - j.val) % n, Nat.mod_lt _ hn0⟩ := by
      simp only [rootOfUnity, ← Complex.exp_conj, map_div₀, map_mul, map_ofNat,
        Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
      have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · have hmod : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega)
        rw [hmod, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨-1, ?_⟩
        have hcast : ((n - j.val : ℕ) : ℂ) = (n : ℂ) - (j.val : ℂ) :=
          Nat.cast_sub j.isLt.le
        rw [hcast]
        push_cast
        field_simp [hnc]
        ring
    simp only [horocycleConfig, map_div₀, map_sub, map_one, map_mul, Complex.conj_ofReal, hζconj]
  have hinv : ∀ j : Fin n, 1 ≤ ((horocycleConfig n ρ j)⁻¹).re := by
    intro j
    have hinv_eq : (horocycleConfig n ρ j)⁻¹ =
        (1 - (ρ : ℂ) * rootOfUnity n j) / ((1 - ρ : ℝ) : ℂ) := by
      simp [horocycleConfig]
    have hreζ : (rootOfUnity n j).re ≤ 1 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (norm_rootOfUnity hn0 j).le)
    rw [hinv_eq, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    rw [le_mul_inv_iff₀ h1m]
    nlinarith
  exact ⟨hstrip, hadm, hinj, hcircle, hconj, hinv⟩

/-- Strict positivity of every Laguerre coefficient `c_k(s)` for `k >= 2` and `s > 0`. -/
theorem laguerreCoeff_pos {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s) :
    0 < laguerreCoeff k s := by
  unfold laguerreCoeff
  refine Finset.sum_pos (fun r hr => ?_) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  rw [Finset.mem_Icc] at hr
  have hch : 0 < Nat.choose (k - 2) (r - 2) := Nat.choose_pos (by omega)
  have hfac : 0 < Nat.factorial r := Nat.factorial_pos r
  exact div_pos (mul_pos (by exact_mod_cast hch) (pow_pos hs r)) (by exact_mod_cast hfac)

theorem laguerreCoeff_nonneg (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ laguerreCoeff k s :=
  Finset.sum_nonneg fun r _ => by positivity

/-- Negative-binomial power series `HasSum (fun m => choose(m + d, d) * t^m) ((1 - t)^(-(d + 1)))`
on the open complex unit disk `||t|| < 1`. -/
private lemma hasSum_choose_mul_pow (d : ℕ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun m : ℕ => (Nat.choose (m + d) d : ℂ) * t ^ m) (((1 - t) ^ (d + 1))⁻¹) := by
  induction d with
  | zero =>
    simpa [pow_one] using hasSum_geometric_of_norm_lt_one ht
  | succ d ih =>
    have hgeom : HasSum (fun m : ℕ => t ^ m) ((1 - t)⁻¹) :=
      hasSum_geometric_of_norm_lt_one ht
    have hnorm1 : Summable (fun m : ℕ => ‖(Nat.choose (m + d) d : ℂ) * t ^ m‖) := by
      have hdom : ∀ (k : ℕ) (m : ℕ), (Nat.choose (m + k) k : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k := by
        intro k
        induction k with
        | zero => intro m; simp
        | succ e ihe =>
          intro m
          have hstep : Nat.choose (m + (e + 1)) (e + 1) ≤ (m + 1) * Nat.choose (m + e) e := by
            have hid : (e + 1) * Nat.choose (m + e + 1) (e + 1) =
                (m + e + 1) * Nat.choose (m + e) e := by
              have h := Nat.add_one_mul_choose_eq (m + e) e
              linarith
            have hle : m + e + 1 ≤ (e + 1) * (m + 1) := by nlinarith
            have hmul : (e + 1) * Nat.choose (m + (e + 1)) (e + 1) ≤
                (e + 1) * ((m + 1) * Nat.choose (m + e) e) := by
              calc (e + 1) * Nat.choose (m + (e + 1)) (e + 1)
                  = (m + e + 1) * Nat.choose (m + e) e := by simpa [Nat.add_assoc] using hid
                _ ≤ ((e + 1) * (m + 1)) * Nat.choose (m + e) e := Nat.mul_le_mul_right _ hle
                _ = (e + 1) * ((m + 1) * Nat.choose (m + e) e) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos e)
          calc (Nat.choose (m + (e + 1)) (e + 1) : ℝ)
              ≤ ((m + 1 : ℕ) : ℝ) * (Nat.choose (m + e) e : ℝ) := by exact_mod_cast hstep
            _ ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ e :=
                mul_le_mul_of_nonneg_left (ihe m) (Nat.cast_nonneg _)
            _ = ((m + 1 : ℕ) : ℝ) ^ (e + 1) := by ring
      have hpoly : Summable (fun m : ℕ => ((m : ℝ) ^ d) * ‖t‖ ^ m) :=
        summable_pow_mul_geometric_of_norm_lt_one d (by rwa [Real.norm_of_nonneg (norm_nonneg t)])
      have hshift : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ d) * ‖t‖ ^ m) := by
        by_cases ht0 : ‖t‖ = 0
        · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
          have hm0 : m ≠ 0 := by simpa using hm
          simp [ht0, zero_pow hm0]
        · have htpos : 0 < ‖t‖ := lt_of_le_of_ne (norm_nonneg t) (Ne.symm ht0)
          have h1 := (summable_nat_add_iff 1).mpr hpoly
          have h2 := h1.mul_right ‖t‖⁻¹
          refine h2.congr fun m => ?_
          simp only [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc,
            mul_inv_cancel₀ htpos.ne', mul_one]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hshift
      rw [norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_right (hdom d m) (pow_nonneg (norm_nonneg t) m)
    have hnorm2 : Summable (fun m : ℕ => ‖t ^ m‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg t) ht
    have hcauchy := hasSum_cauchy_antidiag ih hnorm1 hgeom hnorm2
    have hcoeff : ∀ n : ℕ,
        (∑ p ∈ Finset.antidiagonal n, (Nat.choose (p.1 + d) d : ℂ) * t ^ p.1 * t ^ p.2) =
          (Nat.choose (n + (d + 1)) (d + 1) : ℂ) * t ^ n := by
      intro n
      have hrew : (∑ p ∈ Finset.antidiagonal n,
            (Nat.choose (p.1 + d) d : ℂ) * t ^ p.1 * t ^ p.2) =
          (∑ k ∈ Finset.range (n + 1), (Nat.choose (k + d) d : ℂ)) * t ^ n := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => (Nat.choose (i + d) d : ℂ) * t ^ i * t ^ j), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range_succ_iff] at hk
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
      rw [hrew]
      congr 1
      have hhockey : ∀ N : ℕ,
          (∑ k ∈ Finset.range (N + 1), Nat.choose (k + d) d) =
            Nat.choose (N + (d + 1)) (d + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [Finset.sum_range_succ, ihN]
          have : N + 1 + (d + 1) = (N + (d + 1)) + 1 := by omega
          have h2 : N + 1 + d = N + (d + 1) := by omega
          rw [this, h2, Nat.choose_succ_succ, add_comm]
      exact_mod_cast hhockey n
    have hrhs : ((1 - t) ^ (d + 1))⁻¹ * (1 - t)⁻¹ = ((1 - t) ^ (d + 1 + 1))⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    simp_rw [hcoeff] at hcauchy
    rwa [hrhs] at hcauchy

/-- Exact generating function `(1 - t) * exp(s * t / (1 - t)) = 1 + (s - 1) * t +
sum_{k >= 2} c_k(s) * t^k` valid for every `s : R` and every `t : C` with `||t|| < 1`. -/
theorem laguerre_generating_function (s : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum
      (fun k : ℕ =>
        if k = 0 then (1 : ℂ)
        else if k = 1 then ((s - 1 : ℝ) : ℂ) * t
        else (laguerreCoeff k s : ℂ) * t ^ k)
      ((1 - t) * Complex.exp ((s : ℂ) * t / (1 - t))) := by
  have h1t : 1 - t ≠ 0 := by
    intro h
    have : t = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at ht
    exact lt_irrefl 1 ht
  have h1nt : 0 < 1 - ‖t‖ := sub_pos.mpr ht
  let z : ℂ := (s : ℂ) * t / (1 - t)
  have hexp : HasSum (fun r : ℕ => z ^ r / (Nat.factorial r : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp z
  have hexp2 : HasSum (fun r : ℕ => (1 - t) * (z ^ (r + 2) / (Nat.factorial (r + 2) : ℂ)))
      ((1 - t) * Complex.exp z - (1 + ((s - 1 : ℝ) : ℂ) * t)) := by
    have hmul := hexp.mul_left (1 - t)
    have hsh := (hasSum_nat_add_iff' 2).mpr hmul
    have hinit : (∑ i ∈ Finset.range 2, (1 - t) * (z ^ i / (Nat.factorial i : ℂ))) =
        1 + ((s - 1 : ℝ) : ℂ) * t := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, z]
      push_cast
      field_simp [h1t]
      ring
    rwa [hinit] at hsh
  let F : ℕ × ℕ → ℂ := fun p =>
    ((s : ℂ) ^ (p.1 + 2) / (Nat.factorial (p.1 + 2) : ℂ)) *
      ((Nat.choose (p.2 + p.1) p.1 : ℂ) * t ^ (p.2 + p.1 + 2))
  have hrow : ∀ r : ℕ,
      HasSum (fun m : ℕ => F (r, m))
        ((1 - t) * (z ^ (r + 2) / (Nat.factorial (r + 2) : ℂ))) := by
    intro r
    have hnb := (hasSum_choose_mul_pow r ht).mul_right (t ^ (r + 2))
    have hnb2 := hnb.mul_left ((s : ℂ) ^ (r + 2) / (Nat.factorial (r + 2) : ℂ))
    have hfn : (fun m : ℕ =>
          ((s : ℂ) ^ (r + 2) / (Nat.factorial (r + 2) : ℂ)) *
            ((Nat.choose (m + r) r : ℂ) * t ^ m * t ^ (r + 2))) =
        fun m : ℕ => F (r, m) := by
      ext m
      simp only [F, mul_assoc, ← pow_add, add_assoc]
    have hval : ((s : ℂ) ^ (r + 2) / (Nat.factorial (r + 2) : ℂ)) *
          (((1 - t) ^ (r + 1))⁻¹ * t ^ (r + 2)) =
        (1 - t) * (z ^ (r + 2) / (Nat.factorial (r + 2) : ℂ)) := by
      simp only [z, div_pow, mul_pow]
      have h1tp1 : (1 - t) ^ (r + 1) ≠ 0 := pow_ne_zero _ h1t
      have h1tp2 : (1 - t) ^ (r + 2) ≠ 0 := pow_ne_zero _ h1t
      have hfac : (Nat.factorial (r + 2) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1tp1, h1tp2, hfac]
      ring
    rwa [hfn, hval] at hnb2
  have hsummF : Summable (fun p : ℕ × ℕ => ‖F p‖) := by
    let w : ℝ := |s| * ‖t‖ / (1 - ‖t‖)
    have hrow_norm : ∀ r : ℕ,
        HasSum (fun m : ℕ => ‖F (r, m)‖)
          ((1 - ‖t‖) * (w ^ (r + 2) / (Nat.factorial (r + 2) : ℝ))) := by
      intro r
      have htc : ‖(‖t‖ : ℂ)‖ < 1 := by
        rwa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
      have hnb_c := hasSum_choose_mul_pow r htc
      have hnb_r : HasSum (fun m : ℕ => (Nat.choose (m + r) r : ℝ) * ‖t‖ ^ m)
          (((1 - ‖t‖) ^ (r + 1))⁻¹) := by
        have hre := Complex.reCLM.hasSum hnb_c
        have h1 : (fun m : ℕ => Complex.reCLM ((Nat.choose (m + r) r : ℂ) * (‖t‖ : ℂ) ^ m)) =
            fun m : ℕ => (Nat.choose (m + r) r : ℝ) * ‖t‖ ^ m := by
          ext m
          change ((Nat.choose (m + r) r : ℂ) * (‖t‖ : ℂ) ^ m).re = _
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        have h2 : Complex.reCLM (((1 - (‖t‖ : ℂ)) ^ (r + 1))⁻¹) = ((1 - ‖t‖) ^ (r + 1))⁻¹ := by
          change (((1 - (‖t‖ : ℂ)) ^ (r + 1))⁻¹).re = _
          have : ((1 - (‖t‖ : ℂ)) ^ (r + 1))⁻¹ = ((((1 - ‖t‖) ^ (r + 1))⁻¹ : ℝ) : ℂ) := by
            push_cast; rfl
          rw [this, Complex.ofReal_re]
        rwa [h1, h2] at hre
      have hm1 := (hnb_r.mul_right (‖t‖ ^ (r + 2))).mul_left
        (|s| ^ (r + 2) / (Nat.factorial (r + 2) : ℝ))
      have hfn : (fun m : ℕ =>
            (|s| ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) *
              ((Nat.choose (m + r) r : ℝ) * ‖t‖ ^ m * ‖t‖ ^ (r + 2))) =
          fun m : ℕ => ‖F (r, m)‖ := by
        ext m
        simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast, mul_assoc, ← pow_add, add_assoc]
      have hval : (|s| ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) *
            (((1 - ‖t‖) ^ (r + 1))⁻¹ * ‖t‖ ^ (r + 2)) =
          (1 - ‖t‖) * (w ^ (r + 2) / (Nat.factorial (r + 2) : ℝ)) := by
        simp only [w, div_pow, mul_pow]
        have hfac : (Nat.factorial (r + 2) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1nt.ne', hfac]
        ring
      rwa [hfn, hval] at hm1
    have houter : Summable
        (fun r : ℕ => (1 - ‖t‖) * (w ^ (r + 2) / (Nat.factorial (r + 2) : ℝ))) := by
      have hexpw : Summable (fun r : ℕ => w ^ r / (Nat.factorial r : ℝ)) :=
        Real.summable_pow_div_factorial w
      exact ((summable_nat_add_iff 2).mpr hexpw).mul_left (1 - ‖t‖)
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun r => (hrow_norm r).summable,
        by simpa only [(hrow_norm _).tsum_eq] using houter⟩
  have hF_sum : HasSum F ((1 - t) * Complex.exp z - (1 + ((s - 1 : ℝ) : ℂ) * t)) :=
    hsummF.of_norm.hasSum_iff.mpr
      (by
        rw [hsummF.of_norm.tsum_prod' fun r => (hrow r).summable]
        simp_rw [(hrow _).tsum_eq]
        exact hexp2.tsum_eq)
  have hdiag : HasSum (fun d : ℕ => ∑ p ∈ Finset.antidiagonal d, F p)
      ((1 - t) * Complex.exp z - (1 + ((s - 1 : ℝ) : ℂ) * t)) := by
    let e : (Σ d : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal d}) ≃ ℕ × ℕ :=
      { toFun := fun x => x.2.1
        invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨d, ⟨p, hp⟩⟩ => by
          have hd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
          subst hd; rfl
        right_inv := fun _ => rfl }
    have hsig : HasSum (fun x : Σ d : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal d} => F (e x))
        ((1 - t) * Complex.exp z - (1 + ((s - 1 : ℝ) : ℂ) * t)) :=
      e.hasSum_iff.mpr hF_sum
    have hfib := hsig.sigma fun d => hasSum_fintype
      (fun q : {p : ℕ × ℕ // p ∈ Finset.antidiagonal d} => F q.1)
    refine hfib.congr_fun fun d => ?_
    exact (Finset.sum_coe_sort (Finset.antidiagonal d) F).symm
  have hdiag_eq : ∀ d : ℕ,
      (∑ p ∈ Finset.antidiagonal d, F p) = (laguerreCoeff (d + 2) s : ℂ) * t ^ (d + 2) := by
    intro d
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r m => F (r, m)),
      laguerreCoeff, Complex.ofReal_sum, Finset.sum_mul]
    have hbij : (∑ r ∈ Finset.Icc 2 (d + 2),
          (((Nat.choose (d + 2 - 2) (r - 2) : ℝ) * s ^ r / (Nat.factorial r : ℝ) : ℝ) : ℂ) *
            t ^ (d + 2)) =
        ∑ r ∈ Finset.range (d + 1),
          (((Nat.choose d r : ℝ) * s ^ (r + 2) / (Nat.factorial (r + 2) : ℝ) : ℝ) : ℂ) *
            t ^ (d + 2) := by
      refine Finset.sum_nbij' (fun a => a - 2) (fun b => b + 2) ?_ ?_ ?_ ?_ ?_
      · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
      · intro b hb; rw [Finset.mem_range] at hb; rw [Finset.mem_Icc]; omega
      · intro a ha; rw [Finset.mem_Icc] at ha; omega
      · intro b _; omega
      · intro a ha
        rw [Finset.mem_Icc] at ha
        have ha2 : a - 2 + 2 = a := by omega
        simp [ha2]
    rw [hbij]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range_succ_iff] at hr
    have hsum : d - r + r = d := Nat.sub_add_cancel hr
    simp only [F, hsum]
    push_cast
    ring
  simp_rw [hdiag_eq] at hdiag
  let g : ℕ → ℂ := fun k =>
    if k = 0 then (1 : ℂ)
    else if k = 1 then ((s - 1 : ℝ) : ℂ) * t
    else (laguerreCoeff k s : ℂ) * t ^ k
  have hshift : HasSum (fun d : ℕ => g (d + 2))
      ((1 - t) * Complex.exp z - ∑ i ∈ Finset.range 2, g i) := by
    have hinit : (∑ i ∈ Finset.range 2, g i) = 1 + ((s - 1 : ℝ) : ℂ) * t := by
      simp [g, Finset.sum_range_succ]
    rw [hinit]
    exact hdiag
  exact (hasSum_nat_add_iff' 2).mp hshift

/-- Positive real Laguerre power series identity: for `s : R` and `r in [0, 1)`,
`sum_{k >= 2} c_k(s) * r^k = (1 - r) * exp(s * r / (1 - r)) - 1 - (s - 1) * r`. -/
theorem laguerre_real_hasSum (s : ℝ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun d : ℕ => laguerreCoeff (d + 2) s * r ^ (d + 2))
      ((1 - r) * Real.exp (s * r / (1 - r)) - 1 - (s - 1) * r) := by
  have hrc : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg hr₀]
  have hgen := laguerre_generating_function s hrc
  have hsh := (hasSum_nat_add_iff' 2).mpr hgen
  have hre := Complex.reCLM.hasSum hsh
  have hfn : (fun d : ℕ => Complex.reCLM
        (if d + 2 = 0 then (1 : ℂ)
         else if d + 2 = 1 then ((s - 1 : ℝ) : ℂ) * (r : ℂ)
         else (laguerreCoeff (d + 2) s : ℂ) * (r : ℂ) ^ (d + 2))) =
      fun d : ℕ => laguerreCoeff (d + 2) s * r ^ (d + 2) := by
    ext d
    change (if d + 2 = 0 then (1 : ℂ)
      else if d + 2 = 1 then ((s - 1 : ℝ) : ℂ) * (r : ℂ)
      else (laguerreCoeff (d + 2) s : ℂ) * (r : ℂ) ^ (d + 2)).re = _
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show d + 2 ≠ 1 by omega]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hval : Complex.reCLM
        ((1 - (r : ℂ)) * Complex.exp ((s : ℂ) * (r : ℂ) / (1 - (r : ℂ))) -
          ∑ i ∈ Finset.range 2,
            if i = 0 then (1 : ℂ)
            else if i = 1 then ((s - 1 : ℝ) : ℂ) * (r : ℂ)
            else (laguerreCoeff i s : ℂ) * (r : ℂ) ^ i) =
      (1 - r) * Real.exp (s * r / (1 - r)) - 1 - (s - 1) * r := by
    change ((1 - (r : ℂ)) * Complex.exp ((s : ℂ) * (r : ℂ) / (1 - (r : ℂ))) - _).re = _
    have harg : (s : ℂ) * (r : ℂ) / (1 - (r : ℂ)) = ((s * r / (1 - r) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [harg, ← Complex.ofReal_exp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ↓reduceIte,
      one_ne_zero]
    have htot : (1 - (r : ℂ)) * ((Real.exp (s * r / (1 - r)) : ℝ) : ℂ) -
          (1 + ((s - 1 : ℝ) : ℂ) * (r : ℂ)) =
        (((1 - r) * Real.exp (s * r / (1 - r)) - 1 - (s - 1) * r : ℝ) : ℂ) := by
      push_cast; ring
    rw [htot, Complex.ofReal_re]
  rwa [hfn, hval] at hre

/-- Exact discrete-Fourier / Laguerre expansion of the inverted-horocycle exponential sum: for
every `n >= 2`, `ρ in (0, 1)`, and `ℓ : R`, `exp(-ℓ) * f_{lam^{(n, ρ)}}(ℓ)` is purely real and
equals `(n / (1 - ρ)) * exp(-ρ * ℓ) * (1 + sum_{m >= 1} c_{m * n}((1 - ρ) * ℓ) * ρ^(m * n))`. -/
theorem horocycle_laguerre_expansion {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (ℓ : ℝ) :
    Summable (fun m : ℕ =>
        laguerreCoeff ((m + 1) * n) ((1 - ρ) * ℓ) * ρ ^ ((m + 1) * n)) ∧
      (Real.exp (-ℓ) : ℂ) * expSum (horocycleConfig n ρ) ℓ =
        ((((n : ℝ) / (1 - ρ)) * Real.exp (-ρ * ℓ) *
          (1 + ∑' m : ℕ,
            laguerreCoeff ((m + 1) * n) ((1 - ρ) * ℓ) * ρ ^ ((m + 1) * n)) : ℝ) : ℂ) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h1mc : ((1 - ρ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1m.ne'
  let s : ℝ := (1 - ρ) * ℓ
  let g : ℕ → ℝ := fun k =>
    if k = 0 then 1
    else if k = 1 then (s - 1) * ρ
    else laguerreCoeff k s * ρ ^ k
  have hsumm_abs : Summable (fun m : ℕ => laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) := by
    have hfull : Summable (fun d : ℕ => laguerreCoeff (d + 2) |s| * ρ ^ (d + 2)) :=
      (laguerre_real_hasSum |s| hρ₀.le hρ₁).summable
    have hfull' : Summable (fun k : ℕ => if 2 ≤ k then laguerreCoeff k |s| * ρ ^ k else 0) := by
      refine (summable_nat_add_iff 2).mp ?_
      exact hfull.congr fun d => by simp
    have hinj : Function.Injective (fun m : ℕ => (m + 1) * n) := fun a b hab => by
      have := Nat.eq_of_mul_eq_mul_right hn0 hab; omega
    have hsub := hfull'.comp_injective hinj
    refine Summable.of_norm_bounded (g := fun m =>
        if 2 ≤ (m + 1) * n then laguerreCoeff ((m + 1) * n) |s| * ρ ^ ((m + 1) * n) else 0)
      hsub fun m => ?_
    have h2 : 2 ≤ (m + 1) * n := by nlinarith
    simp only [if_pos h2, Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ₀ _)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ₀.le _)
    unfold laguerreCoeff
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_div, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose ((m + 1) * n - 2) (r - 2))),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial r))]
  refine ⟨hsumm_abs, ?_⟩
  have hterm : ∀ j : Fin n,
      let t : ℂ := (ρ : ℂ) * rootOfUnity n j
      Complex.exp ((horocycleConfig n ρ j - 1) * (ℓ : ℂ)) / horocycleConfig n ρ j =
        (((1 - ρ)⁻¹ * Real.exp (-ρ * ℓ) : ℝ) : ℂ) *
          ((1 - t) * Complex.exp ((s : ℂ) * t / (1 - t))) := by
    intro j t
    have hden : 1 - t ≠ 0 := rootOfUnity_denom_ne_zero hρ₀ hρ₁ j
    have hinv : (horocycleConfig n ρ j)⁻¹ = (1 - t) / ((1 - ρ : ℝ) : ℂ) := by
      simp [horocycleConfig, t]
    have hexp_arg : (horocycleConfig n ρ j - 1) * (ℓ : ℂ) =
        ((-ρ * ℓ : ℝ) : ℂ) + (s : ℂ) * t / (1 - t) := by
      change (((1 - ρ : ℝ) : ℂ) / (1 - t) - 1) * (ℓ : ℂ) =
        ((-ρ * ℓ : ℝ) : ℂ) + (((1 - ρ) * ℓ : ℝ) : ℂ) * t / (1 - t)
      push_cast
      field_simp [hden]
      ring
    rw [div_eq_mul_inv, hinv, hexp_arg, Complex.exp_add, ← Complex.ofReal_exp]
    have h1mc' : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by simpa using h1mc
    push_cast
    field_simp [h1mc']
  have hsum_j : ∀ j : Fin n,
      HasSum
        (fun k : ℕ =>
          if k = 0 then (1 : ℂ)
          else if k = 1 then ((s - 1 : ℝ) : ℂ) * ((ρ : ℂ) * rootOfUnity n j)
          else (laguerreCoeff k s : ℂ) * ((ρ : ℂ) * rootOfUnity n j) ^ k)
        ((1 - (ρ : ℂ) * rootOfUnity n j) *
          Complex.exp ((s : ℂ) * ((ρ : ℂ) * rootOfUnity n j) /
            (1 - (ρ : ℂ) * rootOfUnity n j))) := by
    intro j
    refine laguerre_generating_function s ?_
    rw [norm_mul, norm_rootOfUnity hn0 j, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ₀.le]
    exact hρ₁
  have havg : HasSum
      (fun k : ℕ => ∑ j : Fin n,
        if k = 0 then (1 : ℂ)
        else if k = 1 then ((s - 1 : ℝ) : ℂ) * ((ρ : ℂ) * rootOfUnity n j)
        else (laguerreCoeff k s : ℂ) * ((ρ : ℂ) * rootOfUnity n j) ^ k)
      (∑ j : Fin n,
        (1 - (ρ : ℂ) * rootOfUnity n j) *
          Complex.exp ((s : ℂ) * ((ρ : ℂ) * rootOfUnity n j) /
            (1 - (ρ : ℂ) * rootOfUnity n j))) :=
    hasSum_fin_sum hsum_j
  have hcoeff_k : ∀ k : ℕ,
      (∑ j : Fin n,
        if k = 0 then (1 : ℂ)
        else if k = 1 then ((s - 1 : ℝ) : ℂ) * ((ρ : ℂ) * rootOfUnity n j)
        else (laguerreCoeff k s : ℂ) * ((ρ : ℂ) * rootOfUnity n j) ^ k) =
      if k = 0 then (n : ℂ)
      else if n ∣ k then (n : ℂ) * ((laguerreCoeff k s * ρ ^ k : ℝ) : ℂ)
      else 0 := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hk1 : k = 1
      · subst hk1
        have hndvd : ¬ n ∣ 1 := fun h => by have := Nat.le_of_dvd one_pos h; omega
        simp only [one_ne_zero, ↓reduceIte, hndvd, ← Finset.mul_sum]
        have horth := sum_rootOfUnity_pow hn1 1
        simp only [pow_one, hndvd, ↓reduceIte] at horth
        simp [horth]
      · simp only [hk0, hk1, ↓reduceIte, mul_pow, ← mul_assoc]
        have hpull : (∑ j : Fin n, (laguerreCoeff k s : ℂ) * (ρ : ℂ) ^ k * rootOfUnity n j ^ k) =
            ((laguerreCoeff k s : ℂ) * (ρ : ℂ) ^ k) * ∑ j : Fin n, rootOfUnity n j ^ k := by
          rw [Finset.mul_sum]
        rw [hpull, sum_rootOfUnity_pow hn1 k]
        split_ifs with hdvd
        · push_cast; ring
        · simp
  simp_rw [hcoeff_k] at havg
  have hsub_sum : HasSum
      (fun m : ℕ =>
        if m = 0 then (n : ℂ)
        else (n : ℂ) * ((laguerreCoeff (m * n) s * ρ ^ (m * n) : ℝ) : ℂ))
      ((n : ℂ) * (((1 + ∑' m : ℕ,
        laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) : ℝ) : ℂ)) := by
    have htail_r : HasSum (fun m : ℕ => laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n))
        (∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) := hsumm_abs.hasSum
    have htail_c : HasSum
        (fun m : ℕ => (n : ℂ) *
          ((laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n) : ℝ) : ℂ))
        ((n : ℂ) * ((∑' m : ℕ,
          laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.hasSum htail_r).mul_left (n : ℂ)
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    have hval_eq : (n : ℂ) * (((1 + ∑' m : ℕ,
          laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) : ℝ) : ℂ) - (n : ℂ) =
        (n : ℂ) * ((∑' m : ℕ,
          laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n) : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_one]; ring
    rwa [hval_eq]
  have hinj_mul : Function.Injective (fun m : ℕ => m * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_right hn0 hab
  have hlift : HasSum
      (fun k : ℕ =>
        if k = 0 then (n : ℂ)
        else if n ∣ k then (n : ℂ) * ((laguerreCoeff k s * ρ ^ k : ℝ) : ℂ)
        else 0)
      ((n : ℂ) * (((1 + ∑' m : ℕ,
        laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) : ℝ) : ℂ)) := by
    refine (Function.Injective.hasSum_iff hinj_mul ?_).mp ?_
    · intro k hk
      by_cases hk0 : k = 0
      · exfalso; exact hk ⟨0, by simp [hk0]⟩
      · have hndvd : ¬ n ∣ k := by
          rintro ⟨q, rfl⟩
          exact hk ⟨q, mul_comm q n⟩
        simp [hk0, hndvd]
    · refine hsub_sum.congr_fun fun m => ?_
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0.ne'
        have hdvd : n ∣ m * n := dvd_mul_left n m
        simp [hm0, hmn0, hdvd]
  have heq_sum := havg.unique hlift
  rw [cexp_neg_mul_expSum]
  simp_rw [hterm]
  rw [← Finset.mul_sum, heq_sum]
  have h1mc' : (1 : ℂ) - (ρ : ℂ) ≠ 0 := by simpa using h1mc
  push_cast
  field_simp [h1mc']
  ring

/-- Universal two-sided exponential sandwich for the inverted-horocycle configuration: for all
`n >= 2`, `0 < ρ < R < 1`, and `ℓ > 0`, `normExpSum (horocycleConfig n ρ) ℓ` lies strictly above
`(n / (1 - ρ)) * exp(-ρ * ℓ)` and strictly below
`(n / (1 - ρ)) * exp(-ρ * ℓ) + n * ((1 - R) / (1 - ρ)) * (ρ / R)^n * exp(((R - ρ) / (1 - R)) * ℓ)`.
-/
theorem horocycle_two_sided_sandwich {n : ℕ} (hn : 2 ≤ n) {ρ R : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hR : R < 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) < normExpSum (horocycleConfig n ρ) ℓ ∧
      normExpSum (horocycleConfig n ρ) ℓ <
        (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) +
          (n : ℝ) * ((1 - R) / (1 - ρ)) * (ρ / R) ^ n *
            Real.exp (((R - ρ) / (1 - R)) * ℓ) := by
  have hρ1 : ρ < 1 := hρR.trans hR
  have hR0 : 0 < R := hρ.trans hρR
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  have hn0 : 0 < n := by omega
  let s : ℝ := (1 - ρ) * ℓ
  have hs : 0 < s := mul_pos h1ρ hℓ
  obtain ⟨hsumm, hexp⟩ := horocycle_laguerre_expansion hn hρ hρ1 ℓ
  have htail_pos : 0 < ∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n) := by
    have h0 : 0 < laguerreCoeff ((0 + 1) * n) s * ρ ^ ((0 + 1) * n) := by
      simp only [zero_add, one_mul]
      exact mul_pos (laguerreCoeff_pos hn hs) (pow_pos hρ n)
    exact lt_of_lt_of_le h0
      (hsumm.le_tsum 0 fun m _ =>
        mul_nonneg (laguerreCoeff_nonneg _ hs.le) (pow_nonneg hρ.le _))
  have hpref_pos : 0 < (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) :=
    mul_pos (div_pos (by exact_mod_cast hn0) h1ρ) (Real.exp_pos _)
  have hnorm_eq : normExpSum (horocycleConfig n ρ) ℓ =
      (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) *
        (1 + ∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) := by
    rw [normExpSum_eq_norm_shifted, ← cexp_neg_mul_expSum, hexp, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hpref_pos.le (by linarith))]
  rw [hnorm_eq]
  refine ⟨by nlinarith, ?_⟩
  have hfullR := laguerre_real_hasSum s hR0.le hR
  have hfullR' : Summable (fun k : ℕ => if 2 ≤ k then laguerreCoeff k s * R ^ k else 0) := by
    refine (summable_nat_add_iff 2).mp ?_
    exact hfullR.summable.congr fun d => by simp
  have htsumR' : (∑' k : ℕ, if 2 ≤ k then laguerreCoeff k s * R ^ k else 0) =
      (1 - R) * Real.exp (s * R / (1 - R)) - 1 - (s - 1) * R := by
    have hsh : HasSum (fun d : ℕ => if 2 ≤ d + 2 then laguerreCoeff (d + 2) s * R ^ (d + 2) else 0)
        ((1 - R) * Real.exp (s * R / (1 - R)) - 1 - (s - 1) * R) :=
      hfullR.congr_fun fun d => by simp
    have h0 : HasSum (fun k : ℕ => if 2 ≤ k then laguerreCoeff k s * R ^ k else 0)
        ((1 - R) * Real.exp (s * R / (1 - R)) - 1 - (s - 1) * R) := by
      refine (hasSum_nat_add_iff' 2).mp ?_
      have hinit : (∑ i ∈ Finset.range 2,
          if 2 ≤ i then laguerreCoeff i s * R ^ i else 0) = 0 := by
        simp [Finset.sum_range_succ]
      simpa [hinit] using hsh
    exact h0.tsum_eq
  have hinj : Function.Injective (fun m : ℕ => (m + 1) * n) := fun a b hab => by
    have := Nat.eq_of_mul_eq_mul_right hn0 hab; omega
  have hsubR : Summable (fun m : ℕ => laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n)) :=
    (hfullR'.comp_injective hinj).congr fun m => by
      have h2 : 2 ≤ (m + 1) * n := by nlinarith
      simp [h2]
  have hratio_le : ∀ m : ℕ,
      laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n) ≤
        (ρ / R) ^ n * (laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n)) := by
    intro m
    have hq0 : 0 ≤ ρ / R := div_nonneg hρ.le hR0.le
    have hq1 : ρ / R ≤ 1 := (div_le_one hR0).mpr hρR.le
    have hnle : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos m)
    have hqpow : (ρ / R) ^ ((m + 1) * n) ≤ (ρ / R) ^ n := pow_le_pow_of_le_one hq0 hq1 hnle
    have hρeq : ρ ^ ((m + 1) * n) = (ρ / R) ^ ((m + 1) * n) * R ^ ((m + 1) * n) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hR0.ne')]
    rw [hρeq]
    have hc0 : 0 ≤ laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n) :=
      mul_nonneg (laguerreCoeff_nonneg _ hs.le) (pow_nonneg hR0.le _)
    calc laguerreCoeff ((m + 1) * n) s * ((ρ / R) ^ ((m + 1) * n) * R ^ ((m + 1) * n))
        = (ρ / R) ^ ((m + 1) * n) * (laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n)) := by
            ring
      _ ≤ (ρ / R) ^ n * (laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n)) :=
            mul_le_mul_of_nonneg_right hqpow hc0
  have hsubR_le : (∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n)) ≤
      (1 - R) * Real.exp (s * R / (1 - R)) - 1 - (s - 1) * R := by
    rw [← htsumR']
    have hcomp_le : (∑' m : ℕ,
          if 2 ≤ (m + 1) * n then laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n) else 0) ≤
        ∑' k : ℕ, if 2 ≤ k then laguerreCoeff k s * R ^ k else 0 :=
      (hfullR'.comp_injective hinj).tsum_le_tsum_of_inj (fun m => (m + 1) * n) hinj
        (fun k _ => by
          split_ifs
          · exact mul_nonneg (laguerreCoeff_nonneg k hs.le) (pow_nonneg hR0.le k)
          · exact le_rfl) (fun _ => le_rfl) hfullR'
    refine le_trans (le_of_eq ?_) hcomp_le
    refine tsum_congr fun m => ?_
    have h2 : 2 ≤ (m + 1) * n := by nlinarith
    simp [h2]
  have hdrop : (1 - R) * Real.exp (s * R / (1 - R)) - 1 - (s - 1) * R <
      (1 - R) * Real.exp (s * R / (1 - R)) := by
    have : 0 < (1 - R) + s * R := add_pos h1R (mul_pos hs hR0)
    linarith
  have htail_lt : (∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) <
      (ρ / R) ^ n * ((1 - R) * Real.exp (s * R / (1 - R))) := by
    have h1 : (∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * ρ ^ ((m + 1) * n)) ≤
        (ρ / R) ^ n * ∑' m : ℕ, laguerreCoeff ((m + 1) * n) s * R ^ ((m + 1) * n) := by
      rw [← hsubR.tsum_mul_left]
      exact hsumm.tsum_le_tsum hratio_le (hsubR.mul_left _)
    have hqn : 0 < (ρ / R) ^ n := pow_pos (div_pos hρ hR0) n
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left (lt_of_le_of_lt hsubR_le hdrop) hqn)
  have hcomb : (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) *
        ((ρ / R) ^ n * ((1 - R) * Real.exp (s * R / (1 - R)))) =
      (n : ℝ) * ((1 - R) / (1 - ρ)) * (ρ / R) ^ n *
        Real.exp (((R - ρ) / (1 - R)) * ℓ) := by
    have hexp_eq : Real.exp (-ρ * ℓ) * Real.exp (s * R / (1 - R)) =
        Real.exp (((R - ρ) / (1 - R)) * ℓ) := by
      rw [← Real.exp_add]
      congr 1
      simp only [s]
      field_simp [h1R.ne']
      ring
    calc (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) *
            ((ρ / R) ^ n * ((1 - R) * Real.exp (s * R / (1 - R))))
        = (n : ℝ) * ((1 - R) / (1 - ρ)) * (ρ / R) ^ n *
            (Real.exp (-ρ * ℓ) * Real.exp (s * R / (1 - R))) := by ring
      _ = (n : ℝ) * ((1 - R) / (1 - ρ)) * (ρ / R) ^ n *
            Real.exp (((R - ρ) / (1 - R)) * ℓ) := by rw [hexp_eq]
  rw [mul_add, mul_one, ← hcomb]
  linarith [mul_lt_mul_of_pos_left htail_lt hpref_pos]

/-! ## Section 3: Universal harmonic-mean bound, saddle-point rate, and main disproof -/

/-- Free-parameter `κ in (0, 1)` horocycle supremum bound with `ρ = κ * n / (n + u)` and
`R = n / (n + u)`: the scale `u` cancels identically in the tail exponent. -/
theorem horocycle_kappa_normSup_le {θ u κ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hu : 0 < u) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) {n : ℕ} (hn : 2 ≤ n) :
    let ρ : ℝ := κ * (n : ℝ) / ((n : ℝ) + u)
    let R : ℝ := (n : ℝ) / ((n : ℝ) + u)
    normSup θ u (horocycleConfig n ρ) ≤
      (n : ℝ) / (1 - ρ) * Real.exp (-θ * κ * ((n : ℝ) * u / ((n : ℝ) + u))) +
        (n : ℝ) * ((1 - R) / (1 - ρ)) * (κ * Real.exp (1 - κ)) ^ n := by
  intro ρ R
  have hnr : 0 < (n : ℝ) := by positivity
  have hnu : 0 < (n : ℝ) + u := add_pos hnr hu
  have hρ : 0 < ρ := div_pos (mul_pos hκ₀ hnr) hnu
  have hρR : ρ < R := (div_lt_div_iff_of_pos_right hnu).mpr (mul_lt_of_lt_one_left hnr hκ₁)
  have hR : R < 1 := (div_lt_one hnu).mpr (by linarith)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr (hρR.trans hR)
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  rw [normSup_le_iff hθ₁.le hu.le]
  intro ℓ hℓ
  have hℓpos : 0 < ℓ := lt_of_lt_of_le (mul_pos hθ₀ hu) hℓ.1
  have hup := (horocycle_two_sided_sandwich hn hρ hρR hR hℓpos).2.le
  refine hup.trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_pos hnr h1ρ).le
    have h1 : -ρ * ℓ ≤ -ρ * (θ * u) := by nlinarith [hℓ.1]
    have h2 : -ρ * (θ * u) = -θ * κ * ((n : ℝ) * u / ((n : ℝ) + u)) := by
      simp only [ρ]; ring
    linarith
  · have hq : ρ / R = κ := by
      simp only [ρ, R]
      field_simp [hnr.ne', hnu.ne']
    have h1Req : 1 - R = u / ((n : ℝ) + u) := by
      simp only [R]; field_simp [hnu.ne']; ring
    have hslope : (R - ρ) / (1 - R) = (1 - κ) * (n : ℝ) / u := by
      rw [h1Req]
      simp only [ρ, R]
      field_simp [hu.ne', hnu.ne']
    have hexp_le : Real.exp (((R - ρ) / (1 - R)) * ℓ) ≤ Real.exp (1 - κ) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, hslope]
      have hpos : 0 < (1 - κ) * (n : ℝ) / u := div_pos (mul_pos (sub_pos.mpr hκ₁) hnr) hu
      calc (1 - κ) * (n : ℝ) / u * ℓ
          ≤ (1 - κ) * (n : ℝ) / u * u := mul_le_mul_of_nonneg_left hℓ.2 hpos.le
        _ = (n : ℝ) * (1 - κ) := by field_simp [hu.ne']
    rw [hq, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma two_sub_div_one_sub_exp_neg_one_le {R : ℝ} (hR₀ : 0 ≤ R) (hR₁ : R ≤ 1) :
    (2 - R) / (1 - R * Real.exp (-1)) ≤ 2 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have heinv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    simpa using he2
  have hden : 0 < 1 - R * Real.exp (-1) := by nlinarith
  rw [div_le_iff₀ hden]
  nlinarith

/-- Universal all-parameter harmonic-mean exponential upper bound: for every `θ in (0, 1)`,
`u > 0`, and `n >= 2`, the explicit pairwise-distinct conjugate-symmetric horocycle configuration
with `ρ = n / (e * (n + u))` forces
`c(θ, u, n) <= 2 * n * exp(-(θ / e) * (n * u / (n + u)))`. -/
theorem horocycle_harmonic_exp_upper {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 2 ≤ n) :
    let ρ : ℝ := Real.exp (-1) * (n : ℝ) / ((n : ℝ) + u)
    IsAdmissible (horocycleConfig n ρ) ∧
      Function.Injective (horocycleConfig n ρ) ∧
      normSup θ u (horocycleConfig n ρ) ≤
        2 * (n : ℝ) * Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u))) := by
  intro ρ
  have hnr : 0 < (n : ℝ) := by positivity
  have hnu : 0 < (n : ℝ) + u := add_pos hnr hu
  have hκ₀ : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hκ₁ : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hρ₀ : 0 < ρ := div_pos (mul_pos hκ₀ hnr) hnu
  have hρ₁ : ρ < 1 := (div_lt_one hnu).mpr (by nlinarith)
  have hprops := horocycleConfig_properties (by omega : 1 ≤ n) hρ₀ hρ₁
  refine ⟨hprops.2.1, hprops.2.2.1, ?_⟩
  have hbase := horocycle_kappa_normSup_le hθ₀ hθ₁ hu hκ₀ hκ₁ hn
  let R : ℝ := (n : ℝ) / ((n : ℝ) + u)
  have hR₀ : 0 ≤ R := div_nonneg hnr.le hnu.le
  have hR₁ : R ≤ 1 := (div_le_one hnu).mpr (by linarith)
  have hρeq : ρ = R * Real.exp (-1) := by simp only [ρ, R]; ring
  have htail_exp : (Real.exp (-1) * Real.exp (1 - Real.exp (-1))) ^ n ≤
      Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u))) := by
    have hid : Real.exp (-1) * Real.exp (1 - Real.exp (-1)) = Real.exp (-Real.exp (-1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hid, ← Real.exp_nat_mul, Real.exp_le_exp]
    have hfrac : θ * u / ((n : ℝ) + u) ≤ 1 := (div_le_one hnu).mpr (by nlinarith)
    have hrew1 : (n : ℝ) * -Real.exp (-1) = -(n : ℝ) * Real.exp (-1) := by ring
    have hrew2 : -(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u)) =
        -(n : ℝ) * Real.exp (-1) * (θ * u / ((n : ℝ) + u)) := by
      rw [Real.exp_neg]; ring
    rw [hrew1, hrew2]
    nlinarith [mul_pos hnr hκ₀]
  have hlead_eq : -θ * Real.exp (-1) * ((n : ℝ) * u / ((n : ℝ) + u)) =
      -(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u)) := by
    rw [Real.exp_neg]; ring
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h1R : 0 ≤ 1 - R := sub_nonneg.mpr hR₁
  have hcoef : (2 - R) / (1 - ρ) ≤ 2 := by
    rw [hρeq]
    exact two_sub_div_one_sub_exp_neg_one_le hR₀ hR₁
  let E : ℝ := Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u)))
  calc normSup θ u (horocycleConfig n ρ)
      ≤ (n : ℝ) / (1 - ρ) * E +
          (n : ℝ) * ((1 - R) / (1 - ρ)) *
            (Real.exp (-1) * Real.exp (1 - Real.exp (-1))) ^ n := by
          simpa only [ρ, R, E, hlead_eq] using hbase
    _ ≤ (n : ℝ) / (1 - ρ) * E + (n : ℝ) * ((1 - R) / (1 - ρ)) * E := by
          refine add_le_add_right ?_ _
          exact mul_le_mul_of_nonneg_left htail_exp (mul_nonneg hnr.le (div_nonneg h1R h1ρ.le))
    _ = ((2 - R) / (1 - ρ)) * (n : ℝ) * E := by field_simp [h1ρ.ne']; ring
    _ ≤ 2 * (n : ℝ) * E := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef hnr.le) (Real.exp_pos _).le

theorem turanConst_harmonic_exp_upper {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 2 ≤ n) :
    turanConst θ u n ≤
      2 * (n : ℝ) * Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u))) := by
  obtain ⟨hadm, _, hsup⟩ := horocycle_harmonic_exp_upper hθ₀ hθ₁ hu hn
  exact (turanConst_le_of_isAdmissible hθ₁.le hu.le hadm).trans hsup

/-- Strict-strip persistence: inside every closed strip `[σ₀, 1] x i R` (`0 < σ₀ < 1`), the
exact same harmonic-mean exponential bound holds for all `u >= (2 * σ₀ / (1 - σ₀)) * n`. -/
theorem stripTuranConst_harmonic_exp_upper {σ₀ θ u : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {n : ℕ} (hn : 2 ≤ n)
    (hu : 2 * σ₀ / (1 - σ₀) * (n : ℝ) ≤ u) :
    stripTuranConst σ₀ θ u n ≤
      2 * (n : ℝ) * Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u))) := by
  have h1σ : 0 < 1 - σ₀ := sub_pos.mpr hσ₁
  have hnr : 0 < (n : ℝ) := by positivity
  have hupos : 0 < u := lt_of_lt_of_le (mul_pos (div_pos (by linarith) h1σ) hnr) hu
  have hnu : 0 < (n : ℝ) + u := add_pos hnr hupos
  let ρ : ℝ := Real.exp (-1) * (n : ℝ) / ((n : ℝ) + u)
  have hκ₀ : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hκ₁ : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hρ₀ : 0 < ρ := div_pos (mul_pos hκ₀ hnr) hnu
  have hρ_le : ρ ≤ (1 - σ₀) / (1 + σ₀) := by
    have hnu_ge : (1 + σ₀) / (1 - σ₀) * (n : ℝ) ≤ (n : ℝ) + u := by
      have hid : (n : ℝ) + 2 * σ₀ / (1 - σ₀) * (n : ℝ) = (1 + σ₀) / (1 - σ₀) * (n : ℝ) := by
        field_simp [h1σ.ne']; ring
      linarith
    have hR_le : (n : ℝ) / ((n : ℝ) + u) ≤ (1 - σ₀) / (1 + σ₀) := by
      rw [div_le_div_iff₀ hnu (by linarith)]
      have hmul := (div_le_iff₀ h1σ).mp
        (show (1 + σ₀) * (n : ℝ) / (1 - σ₀) ≤ (n : ℝ) + u by
          simpa [div_mul_eq_mul_div] using hnu_ge)
      linarith
    have : ρ < (n : ℝ) / ((n : ℝ) + u) :=
      (div_lt_div_iff_of_pos_right hnu).mpr (mul_lt_of_lt_one_left hnr hκ₁)
    exact this.le.trans hR_le
  have hρ₁ : ρ < 1 := lt_of_le_of_lt hρ_le ((div_lt_one (by linarith)).mpr (by linarith))
  have hσ_le : σ₀ ≤ (1 - ρ) / (1 + ρ) := by
    rw [le_div_iff₀ (by linarith)]
    have h := (le_div_iff₀ (by linarith : 0 < 1 + σ₀)).mp hρ_le
    nlinarith
  have hstrip0 := (horocycleConfig_properties (by omega : 1 ≤ n) hρ₀ hρ₁).1
  have hstrip : IsStripAdmissible σ₀ (horocycleConfig n ρ) :=
    ⟨hstrip0.1, fun j => ⟨hσ_le.trans (hstrip0.2 j).1, (hstrip0.2 j).2⟩⟩
  obtain ⟨_, _, hsup⟩ := horocycle_harmonic_exp_upper hθ₀ hθ₁ hupos hn
  exact (stripTuranConst_le_of_isStripAdmissible hθ₁.le hupos.le hstrip).trans hsup

/-- Existence and uniqueness of the saddle-point parameter `κ_*(α) in (e^(-1), 1)` solving
`(1 - α) * κ - log κ = 1` for every `α in (0, 1)`. -/
theorem saddle_kappa_exists_unique {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃! κ : ℝ, κ ∈ Set.Ioo (Real.exp (-1)) 1 ∧ (1 - α) * κ - Real.log κ = 1 := by
  let φ : ℝ → ℝ := fun κ => (1 - α) * κ - Real.log κ
  have hanti : StrictAntiOn φ (Set.Ioc 0 1) := by
    intro x hx y hy hxy
    have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt φ ((1 - α) - t⁻¹) t := by
      intro t ht
      have ht0 : 0 < t := hx.1.trans ht.1
      simpa [φ] using
            ((hasDerivAt_id' t).const_mul (1 - α)).fun_sub (Real.hasDerivAt_log ht0.ne')
    have hcont : ContinuousOn φ (Set.Icc x y) :=
      (continuousOn_const.mul continuousOn_id).sub
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hx.1 ht.1).ne')
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun t => (1 - α) - t⁻¹) hxy hcont hderiv
    have hc0 : 0 < c := hx.1.trans hc.1
    have hc1 : c < 1 := lt_of_lt_of_le hc.2 hy.2
    have hinv : 1 < c⁻¹ := one_lt_inv₀ hc0 |>.mpr hc1
    have hneg : (1 - α) - c⁻¹ < 0 := by linarith
    have hslope := (div_neg_iff_num (sub_pos.mpr hxy)).mp (hmv ▸ hneg)
    linarith
  have he0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlo : 1 < φ (Real.exp (-1)) := by
    simp only [φ, Real.log_exp]
    have : 0 < (1 - α) * Real.exp (-1) := mul_pos (sub_pos.mpr hα₁) he0
    linarith
  have hhi : φ 1 < 1 := by simp only [φ, Real.log_one]; linarith
  have hcont : ContinuousOn φ (Set.Icc (Real.exp (-1)) 1) :=
    (continuousOn_const.mul continuousOn_id).sub
      (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le he0 ht.1).ne')
  have hmem : (1 : ℝ) ∈ Set.Icc (φ 1) (φ (Real.exp (-1))) := ⟨hhi.le, hlo.le⟩
  obtain ⟨κ, hκ, hφκ⟩ := intermediate_value_Icc' he1.le hcont hmem
  have hκ_gt : Real.exp (-1) < κ := lt_of_le_of_ne hκ.1 fun h => by rw [← h] at hφκ; linarith
  have hκ_lt : κ < 1 := lt_of_le_of_ne hκ.2 fun h => by rw [h] at hφκ; linarith
  refine ⟨κ, ⟨⟨hκ_gt, hκ_lt⟩, hφκ⟩, ?_⟩
  rintro κ' ⟨hκ', hφκ'⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti ⟨he0.trans hκ'.1, hκ'.2.le⟩ ⟨he0.trans hκ_gt, hκ_lt.le⟩ hlt
    linarith
  · have := hanti ⟨he0.trans hκ_gt, hκ_lt.le⟩ ⟨he0.trans hκ'.1, hκ'.2.le⟩ hgt
    linarith

/-- The optimal saddle-point parameter `κ_*(α)` solving `(1 - α) * κ - log κ = 1` for
`α in (0, 1)`, defaulting to `e^(-1)` outside `(0, 1)`. -/
noncomputable def saddleKappa (α : ℝ) : ℝ :=
  if h : 0 < α ∧ α < 1 then (saddle_kappa_exists_unique h.1 h.2).choose else Real.exp (-1)

/-- The saddle-point exponential decay rate `β_*(α) = α * κ_*(α)`. -/
noncomputable def saddleRate (α : ℝ) : ℝ :=
  α * saddleKappa α

theorem saddleKappa_spec {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (Real.exp (-1) < saddleKappa α ∧ saddleKappa α < 1) ∧
      (1 - α) * saddleKappa α - Real.log (saddleKappa α) = 1 := by
  have h : 0 < α ∧ α < 1 := ⟨hα₀, hα₁⟩
  simpa only [saddleKappa, dif_pos h, Set.mem_Ioo] using
    (saddle_kappa_exists_unique h.1 h.2).choose_spec.1

theorem saddleKappa_pos {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : 0 < saddleKappa α :=
  (Real.exp_pos (-1)).trans (saddleKappa_spec hα₀ hα₁).1.1

/-- Strict monotonicity, bounds, and boundary limits of `saddleKappa` and `saddleRate`. -/
theorem saddleKappa_strictAnti : StrictAntiOn saddleKappa (Set.Ioo 0 1) := by
  intro α₁ h₁ α₂ h₂ hlt
  obtain ⟨⟨hk1_lo, hk1_hi⟩, heq1⟩ := saddleKappa_spec h₁.1 h₁.2
  obtain ⟨⟨hk2_lo, hk2_hi⟩, heq2⟩ := saddleKappa_spec h₂.1 h₂.2
  have hk1_pos : 0 < saddleKappa α₁ := (Real.exp_pos (-1)).trans hk1_lo
  have hk2_pos : 0 < saddleKappa α₂ := (Real.exp_pos (-1)).trans hk2_lo
  by_contra hle
  push Not at hle
  have hlog : Real.log (saddleKappa α₁) ≤ Real.log (saddleKappa α₂) :=
    Real.log_le_log hk1_pos hle
  have hdiff : (1 - α₂) * saddleKappa α₂ - Real.log (saddleKappa α₂) <
      (1 - α₁) * saddleKappa α₁ - Real.log (saddleKappa α₁) := by
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [← heq]
      have : α₁ * saddleKappa α₁ < α₂ * saddleKappa α₁ := mul_lt_mul_of_pos_right hlt hk1_pos
      linarith
    · let φ : ℝ → ℝ := fun t => (1 - α₂) * t - Real.log t
      obtain ⟨c, hc, hcmv⟩ := exists_hasDerivAt_eq_slope φ (fun t => (1 - α₂) - t⁻¹) hgt
        ((continuousOn_const.mul continuousOn_id).sub
          (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hk1_pos ht.1).ne'))
        (fun t ht => by
          have ht0 : 0 < t := hk1_pos.trans ht.1
          simpa [φ] using
            ((hasDerivAt_id' t).const_mul (1 - α₂)).fun_sub (Real.hasDerivAt_log ht0.ne'))
      have hc0 : 0 < c := hk1_pos.trans hc.1
      have hinv : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr (hc.2.trans hk2_hi)
      have hneg : (φ (saddleKappa α₂) - φ (saddleKappa α₁)) /
          (saddleKappa α₂ - saddleKappa α₁) < 0 := by
        rw [← hcmv]; linarith [h₂.1]
      have hneg' := (div_neg_iff_num (sub_pos.mpr hgt)).mp hneg
      dsimp only [φ] at hneg'
      have hαmul : (1 - α₂) * saddleKappa α₁ < (1 - α₁) * saddleKappa α₁ :=
        mul_lt_mul_of_pos_right (by linarith) hk1_pos
      linarith
  linarith

theorem saddleRate_eq_self_sub_one_sub_log {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    saddleRate α = saddleKappa α - 1 - Real.log (saddleKappa α) := by
  have heq := (saddleKappa_spec hα₀ hα₁).2
  unfold saddleRate
  linarith

theorem saddleRate_strictMono : StrictMonoOn saddleRate (Set.Ioo 0 1) := by
  intro α₁ h₁ α₂ h₂ hlt
  have hk_lt : saddleKappa α₂ < saddleKappa α₁ := saddleKappa_strictAnti h₁ h₂ hlt
  rw [saddleRate_eq_self_sub_one_sub_log h₁.1 h₁.2,
    saddleRate_eq_self_sub_one_sub_log h₂.1 h₂.2]
  have hk2_pos : 0 < saddleKappa α₂ := saddleKappa_pos h₂.1 h₂.2
  have hk1_lt : saddleKappa α₁ < 1 := (saddleKappa_spec h₁.1 h₁.2).1.2
  let ψ : ℝ → ℝ := fun t => t - 1 - Real.log t
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ (fun t => 1 - t⁻¹) hk_lt
    ((continuousOn_id.sub continuousOn_const).sub
      (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hk2_pos ht.1).ne'))
    (fun t ht => by
      have ht0 : 0 < t := hk2_pos.trans ht.1
      simpa [ψ] using ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1)).fun_sub
        (Real.hasDerivAt_log ht0.ne'))
  have hc0 : 0 < c := hk2_pos.trans hc.1
  have hinv : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr (hc.2.trans hk1_lt)
  have hneg := (div_neg_iff_num (sub_pos.mpr hk_lt)).mp (hmv ▸ show 1 - c⁻¹ < 0 by linarith)
  simp only [ψ] at hneg
  linarith

theorem saddleRate_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    α / Real.exp 1 < saddleRate α ∧ saddleRate α < α ∧ saddleRate α < Real.exp (-1) := by
  obtain ⟨⟨hlo, hhi⟩, _⟩ := saddleKappa_spec hα₀ hα₁
  refine ⟨?_, ?_, ?_⟩
  · unfold saddleRate
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_lt_mul_of_pos_left hlo hα₀
  · unfold saddleRate
    exact mul_lt_of_lt_one_right hα₀ hhi
  · rw [saddleRate_eq_self_sub_one_sub_log hα₀ hα₁]
    let ψ : ℝ → ℝ := fun t => t - 1 - Real.log t
    have he0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ (fun t => 1 - t⁻¹) hlo
      ((continuousOn_id.sub continuousOn_const).sub
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le he0 ht.1).ne'))
      (fun t ht => by
        have ht0 : 0 < t := he0.trans ht.1
        simpa [ψ] using ((hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1)).fun_sub
          (Real.hasDerivAt_log ht0.ne'))
    have hinv : 1 < c⁻¹ := (one_lt_inv₀ (he0.trans hc.1)).mpr (hc.2.trans hhi)
    have hneg := (div_neg_iff_num (sub_pos.mpr hlo)).mp (hmv ▸ show 1 - c⁻¹ < 0 by linarith)
    simp only [ψ, Real.log_exp] at hneg
    linarith

theorem saddleKappa_tendsto_zero : Tendsto saddleKappa (𝓝[>] 0) (𝓝 1) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let r : ℝ := max (Real.exp (-1)) (1 - ε / 2)
  have hr_lt : r < 1 := max_lt (Real.exp_lt_one_iff.mpr (by norm_num)) (by linarith)
  have hr_pos : 0 < r := (Real.exp_pos (-1)).trans_le (le_max_left _ _)
  have hnum_pos : 0 < r - 1 - Real.log r := by
    have h := Real.log_lt_sub_one_of_pos hr_pos hr_lt.ne
    linarith
  let δ : ℝ := min (1 / 2) ((r - 1 - Real.log r) / r)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hnum_pos hr_pos)
  refine ⟨δ, hδ, fun α hαpos hαdist => ?_⟩
  simp only [Set.mem_Ioi] at hαpos
  rw [Real.dist_eq, sub_zero, abs_of_pos hαpos] at hαdist
  have hα₁ : α < 1 := lt_of_lt_of_le hαdist ((min_le_left _ _).trans (by norm_num))
  obtain ⟨⟨hk_lo, hk_hi⟩, heq⟩ := saddleKappa_spec hαpos hα₁
  have hαr : α * r < r - 1 - Real.log r := by
    have := hαdist.trans_le (min_le_right _ _)
    exact (lt_div_iff₀ hr_pos).mp this
  have hφr : 1 < (1 - α) * r - Real.log r := by linarith
  have hr_lt_k : r < saddleKappa α := by
    by_contra hle
    push Not at hle
    have hk_pos : 0 < saddleKappa α := (Real.exp_pos (-1)).trans hk_lo
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq] at heq; linarith
    · let φ : ℝ → ℝ := fun t => (1 - α) * t - Real.log t
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun t => (1 - α) - t⁻¹) hlt
        ((continuousOn_const.mul continuousOn_id).sub
          (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hk_pos ht.1).ne'))
        (fun t ht => by
          have ht0 : 0 < t := hk_pos.trans ht.1
          simpa [φ] using
            ((hasDerivAt_id' t).const_mul (1 - α)).fun_sub (Real.hasDerivAt_log ht0.ne'))
      have hinv : 1 < c⁻¹ := (one_lt_inv₀ (hk_pos.trans hc.1)).mpr (hc.2.trans hr_lt)
      have hneg := (div_neg_iff_num (sub_pos.mpr hlt)).mp
        (hmv ▸ show (1 - α) - c⁻¹ < 0 by linarith [hαpos])
      simp only [φ] at hneg
      linarith
  have h1 : 1 - ε / 2 < saddleKappa α := (le_max_right _ _).trans_lt hr_lt_k
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

theorem saddleKappa_tendsto_one : Tendsto saddleKappa (𝓝[<] 1) (𝓝 (Real.exp (-1))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let r : ℝ := min (1 - (1 - Real.exp (-1)) / 2) (Real.exp (-1) + ε / 2)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hr_gt : Real.exp (-1) < r := lt_min (by linarith) (by linarith)
  have hr_lt : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_pos : 0 < r := he0.trans hr_gt
  have hlog : -1 < Real.log r := by
    rw [← Real.log_exp (-1)]
    exact Real.log_lt_log he0 hr_gt
  let δ : ℝ := min (1 / 2) ((1 + Real.log r) / r)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) hr_pos)
  refine ⟨δ, hδ, fun α hαlt hαdist => ?_⟩
  simp only [Set.mem_Iio] at hαlt
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hαlt), neg_sub] at hαdist
  have hα₀ : 0 < α := by
    have := hαdist.trans_le (min_le_left _ _); linarith
  obtain ⟨⟨hk_lo, hk_hi⟩, heq⟩ := saddleKappa_spec hα₀ hαlt
  have h1α : (1 - α) * r < 1 + Real.log r :=
    (lt_div_iff₀ hr_pos).mp (hαdist.trans_le (min_le_right _ _))
  have hk_lt_r : saddleKappa α < r := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hgt
    · rw [← hEq] at heq; linarith
    · let φ : ℝ → ℝ := fun t => (1 - α) * t - Real.log t
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun t => (1 - α) - t⁻¹) hgt
        ((continuousOn_const.mul continuousOn_id).sub
          (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hr_pos ht.1).ne'))
        (fun t ht => by
          have ht0 : 0 < t := hr_pos.trans ht.1
          simpa [φ] using
            ((hasDerivAt_id' t).const_mul (1 - α)).fun_sub (Real.hasDerivAt_log ht0.ne'))
      have hinv : 1 < c⁻¹ := (one_lt_inv₀ (hr_pos.trans hc.1)).mpr (hc.2.trans hk_hi)
      have hneg := (div_neg_iff_num (sub_pos.mpr hgt)).mp
        (hmv ▸ show (1 - α) - c⁻¹ < 0 by linarith [hα₀])
      simp only [φ] at hneg
      linarith
  have h2 : saddleKappa α < Real.exp (-1) + ε / 2 := hk_lt_r.trans_le (min_le_right _ _)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_saddleKappa : ContinuousOn saddleKappa (Set.Ioo 0 1) := by
  intro α₀ hα₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨⟨hk_lo, hk_hi⟩, heq₀⟩ := saddleKappa_spec hα₀.1 hα₀.2
  have he0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  let r₁ : ℝ := max ((Real.exp (-1) + saddleKappa α₀) / 2) (saddleKappa α₀ - ε / 2)
  let r₂ : ℝ := min ((saddleKappa α₀ + 1) / 2) (saddleKappa α₀ + ε / 2)
  have hr₁_gt : Real.exp (-1) < r₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr₁_lt : r₁ < saddleKappa α₀ := max_lt (by linarith) (by linarith)
  have hr₂_gt : saddleKappa α₀ < r₂ := lt_min (by linarith) (by linarith)
  have hr₂_lt : r₂ < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₁_pos : 0 < r₁ := he0.trans hr₁_gt
  have hr₂_pos : 0 < r₂ := (he0.trans hk_lo).trans hr₂_gt
  have hφ_anti : ∀ {x y : ℝ}, 0 < x → x < y → y < 1 →
      (1 - α₀) * y - Real.log y < (1 - α₀) * x - Real.log x := by
    intro x y hx hxy hy
    let φ : ℝ → ℝ := fun t => (1 - α₀) * t - Real.log t
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun t => (1 - α₀) - t⁻¹) hxy
      ((continuousOn_const.mul continuousOn_id).sub
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hx ht.1).ne'))
      (fun t ht => by
        have ht0 : 0 < t := hx.trans ht.1
        simpa [φ] using
            ((hasDerivAt_id' t).const_mul (1 - α₀)).fun_sub (Real.hasDerivAt_log ht0.ne'))
    have hinv : 1 < c⁻¹ := (one_lt_inv₀ (hx.trans hc.1)).mpr (hc.2.trans hy)
    have hneg := (div_neg_iff_num (sub_pos.mpr hxy)).mp
      (hmv ▸ show (1 - α₀) - c⁻¹ < 0 by linarith [hα₀.1])
    simp only [φ] at hneg
    linarith
  have hgap₁ : 0 < ((1 - α₀) * r₁ - Real.log r₁) - 1 := by
    have := hφ_anti hr₁_pos hr₁_lt hk_hi; linarith
  have hgap₂ : 0 < 1 - ((1 - α₀) * r₂ - Real.log r₂) := by
    have := hφ_anti (he0.trans hk_lo) hr₂_gt hr₂_lt; linarith
  let δ : ℝ := min (((1 - α₀) * r₁ - Real.log r₁ - 1) / r₁)
    ((1 - ((1 - α₀) * r₂ - Real.log r₂)) / r₂)
  have hδ : 0 < δ := lt_min (div_pos hgap₁ hr₁_pos) (div_pos hgap₂ hr₂_pos)
  refine ⟨δ, hδ, fun α hα hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  obtain ⟨⟨hk_lo', hk_hi'⟩, heq⟩ := saddleKappa_spec hα.1 hα.2
  have hα_anti : ∀ {x y : ℝ}, 0 < x → x < y → y < 1 →
      (1 - α) * y - Real.log y < (1 - α) * x - Real.log x := by
    intro x y hx hxy hy
    let φ : ℝ → ℝ := fun t => (1 - α) * t - Real.log t
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun t => (1 - α) - t⁻¹) hxy
      ((continuousOn_const.mul continuousOn_id).sub
        (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le hx ht.1).ne'))
      (fun t ht => by
        have ht0 : 0 < t := hx.trans ht.1
        simpa [φ] using
            ((hasDerivAt_id' t).const_mul (1 - α)).fun_sub (Real.hasDerivAt_log ht0.ne'))
    have hinv : 1 < c⁻¹ := (one_lt_inv₀ (hx.trans hc.1)).mpr (hc.2.trans hy)
    have hneg := (div_neg_iff_num (sub_pos.mpr hxy)).mp
      (hmv ▸ show (1 - α) - c⁻¹ < 0 by linarith [hα.1])
    simp only [φ] at hneg
    linarith
  have hlo' : r₁ < saddleKappa α := by
    have hd1 : (α - α₀) * r₁ < (1 - α₀) * r₁ - Real.log r₁ - 1 :=
      (lt_div_iff₀ hr₁_pos).mp ((le_abs_self _).trans_lt (hdist.trans_le (min_le_left _ _)))
    have h1 : 1 < (1 - α) * r₁ - Real.log r₁ := by linarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hlt
    · rw [hEq] at heq; linarith
    · linarith [hα_anti (he0.trans hk_lo') hlt (hr₁_lt.trans hk_hi)]
  have hhi' : saddleKappa α < r₂ := by
    have hd2 : (α₀ - α) * r₂ < 1 - ((1 - α₀) * r₂ - Real.log r₂) := by
      have : α₀ - α ≤ |α - α₀| := by rw [abs_sub_comm]; exact le_abs_self _
      exact (lt_div_iff₀ hr₂_pos).mp (this.trans_lt (hdist.trans_le (min_le_right _ _)))
    have h2 : (1 - α) * r₂ - Real.log r₂ < 1 := by linarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hgt
    · rw [← hEq] at heq; linarith
    · linarith [hα_anti hr₂_pos hgt hk_hi']
  rw [abs_lt]
  have hm1 : saddleKappa α₀ - ε / 2 ≤ r₁ := le_max_right _ _
  have hm2 : r₂ ≤ saddleKappa α₀ + ε / 2 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- Exact saddle-point upper bound equalizing the main and Laguerre-tail exponents at
`α = θ * u / (n + u)`. -/
theorem turanConst_saddle_upper {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 2 ≤ n) :
    let α : ℝ := θ * u / ((n : ℝ) + u)
    turanConst θ u n ≤
      ((n : ℝ) + 2 * u) / ((1 - saddleKappa α) * (n : ℝ) + u) *
        (n : ℝ) * Real.exp (-saddleRate α * (n : ℝ)) := by
  intro α
  have hnr : 0 < (n : ℝ) := by positivity
  have hnu : 0 < (n : ℝ) + u := add_pos hnr hu
  have hα₀ : 0 < α := div_pos (mul_pos hθ₀ hu) hnu
  have hα₁ : α < 1 := (div_lt_one hnu).mpr (by nlinarith)
  obtain ⟨⟨hk_lo, hk_hi⟩, heq⟩ := saddleKappa_spec hα₀ hα₁
  have hk_pos : 0 < saddleKappa α := (Real.exp_pos (-1)).trans hk_lo
  let ρ : ℝ := saddleKappa α * (n : ℝ) / ((n : ℝ) + u)
  let R : ℝ := (n : ℝ) / ((n : ℝ) + u)
  have hρ₀ : 0 < ρ := div_pos (mul_pos hk_pos hnr) hnu
  have hρ₁ : ρ < 1 := (div_lt_one hnu).mpr (by nlinarith)
  have hadm := (horocycleConfig_properties (by omega : 1 ≤ n) hρ₀ hρ₁).2.1
  have hbase := horocycle_kappa_normSup_le hθ₀ hθ₁ hu hk_pos hk_hi hn
  have hlead : -θ * saddleKappa α * ((n : ℝ) * u / ((n : ℝ) + u)) = -saddleRate α * (n : ℝ) := by
    simp only [saddleRate, α]; ring
  have htail : (saddleKappa α * Real.exp (1 - saddleKappa α)) ^ n =
      Real.exp (-saddleRate α * (n : ℝ)) := by
    have h1 : saddleKappa α * Real.exp (1 - saddleKappa α) =
        Real.exp (Real.log (saddleKappa α) + (1 - saddleKappa α)) := by
      rw [Real.exp_add, Real.exp_log hk_pos]
    rw [h1, ← Real.exp_nat_mul]
    congr 1
    have h2 : Real.log (saddleKappa α) + (1 - saddleKappa α) = -α * saddleKappa α := by linarith
    rw [h2]
    simp only [saddleRate]
    ring
  have hden : 0 < (1 - saddleKappa α) * (n : ℝ) + u :=
    add_pos (mul_pos (sub_pos.mpr hk_hi) hnr) hu
  have h1ρ : 1 - ρ = ((1 - saddleKappa α) * (n : ℝ) + u) / ((n : ℝ) + u) := by
    simp only [ρ]; field_simp [hnu.ne']; ring
  have h1R : 1 - R = u / ((n : ℝ) + u) := by
    simp only [R]; field_simp [hnu.ne']; ring
  have hpref : (n : ℝ) / (1 - ρ) + (n : ℝ) * ((1 - R) / (1 - ρ)) =
      ((n : ℝ) + 2 * u) / ((1 - saddleKappa α) * (n : ℝ) + u) * (n : ℝ) := by
    rw [h1ρ, h1R]
    field_simp [hnu.ne', hden.ne']
    ring
  refine (turanConst_le_of_isAdmissible hθ₁.le hu.le hadm).trans ?_
  calc normSup θ u (horocycleConfig n ρ)
      ≤ (n : ℝ) / (1 - ρ) * Real.exp (-saddleRate α * (n : ℝ)) +
          (n : ℝ) * ((1 - R) / (1 - ρ)) * Real.exp (-saddleRate α * (n : ℝ)) := by
          simpa only [ρ, R, hlead, htail] using hbase
    _ = ((n : ℝ) + 2 * u) / ((1 - saddleKappa α) * (n : ℝ) + u) *
          (n : ℝ) * Real.exp (-saddleRate α * (n : ℝ)) := by
          rw [← add_mul, hpref]

/-- Sharp uniform-in-`u` exponential upper bound in `n`: sending `u -> infinity` in
`turanConst_saddle_upper` yields `inf_{u >= 1} c(θ, u, n) <= 2 * n * exp(-saddleRate θ * n)` for
every `θ in (0, 1)` and `n >= 2`, together with uniform exponential decay on every ray
`u >= γ * n`. -/
theorem turanConst_uniform_n_saddle_upper {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    sInf ((fun u : ℝ => turanConst θ u n) '' Set.Ici 1) ≤
      2 * (n : ℝ) * Real.exp (-saddleRate θ * (n : ℝ)) := by
  have hnr : 0 < (n : ℝ) := by positivity
  have hα_tend : Tendsto (fun u : ℝ => θ * u / ((n : ℝ) + u)) atTop (𝓝 θ) := by
    have hrew : ∀ᶠ u : ℝ in atTop,
        θ * u / ((n : ℝ) + u) = θ / ((n : ℝ) / u + 1) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have h0 : Tendsto (fun u : ℝ => (n : ℝ) / u + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    have hres : Tendsto (fun u : ℝ => θ / ((n : ℝ) / u + 1)) atTop (𝓝 (θ / (0 + 1))) :=
      tendsto_const_nhds.div h0 (by norm_num)
    simpa using hres
  have hα_mem : ∀ᶠ u : ℝ in atTop, θ * u / ((n : ℝ) + u) ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    have hnu : 0 < (n : ℝ) + u := add_pos hnr hu
    exact ⟨div_pos (mul_pos hθ₀ hu) hnu, (div_lt_one hnu).mpr (by nlinarith)⟩
  have hκ_tend : Tendsto (fun u : ℝ => saddleKappa (θ * u / ((n : ℝ) + u))) atTop
      (𝓝 (saddleKappa θ)) :=
    (continuousOn_saddleKappa.continuousAt (Ioo_mem_nhds hθ₀ hθ₁)).tendsto.comp hα_tend
  have hβ_tend : Tendsto (fun u : ℝ => saddleRate (θ * u / ((n : ℝ) + u))) atTop
      (𝓝 (saddleRate θ)) := hα_tend.mul hκ_tend
  have hpref_tend : Tendsto
      (fun u : ℝ =>
        ((n : ℝ) + 2 * u) /
          ((1 - saddleKappa (θ * u / ((n : ℝ) + u))) * (n : ℝ) + u))
      atTop (𝓝 2) := by
    have hrew : ∀ᶠ u : ℝ in atTop,
        ((n : ℝ) + 2 * u) /
            ((1 - saddleKappa (θ * u / ((n : ℝ) + u))) * (n : ℝ) + u) =
          ((n : ℝ) / u + 2) /
            ((1 - saddleKappa (θ * u / ((n : ℝ) + u))) * ((n : ℝ) / u) + 1) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
      field_simp [hu.ne']
    refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
    have hinv : Tendsto (fun u : ℝ => (n : ℝ) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hnum : Tendsto (fun u : ℝ => (n : ℝ) / u + 2) atTop (𝓝 (0 + 2)) :=
      hinv.add tendsto_const_nhds
    have hden : Tendsto
        (fun u : ℝ => (1 - saddleKappa (θ * u / ((n : ℝ) + u))) * ((n : ℝ) / u) + 1)
        atTop (𝓝 ((1 - saddleKappa θ) * 0 + 1)) :=
      ((tendsto_const_nhds.sub hκ_tend).mul hinv).add tendsto_const_nhds
    have hres : Tendsto
        (fun u : ℝ => ((n : ℝ) / u + 2) /
          ((1 - saddleKappa (θ * u / ((n : ℝ) + u))) * ((n : ℝ) / u) + 1))
        atTop (𝓝 ((0 + 2) / ((1 - saddleKappa θ) * 0 + 1))) :=
      hnum.div hden (by norm_num)
    simpa using hres
  have hrhs_tend : Tendsto
      (fun u : ℝ =>
        ((n : ℝ) + 2 * u) /
            ((1 - saddleKappa (θ * u / ((n : ℝ) + u))) * (n : ℝ) + u) *
          (n : ℝ) * Real.exp (-saddleRate (θ * u / ((n : ℝ) + u)) * (n : ℝ)))
      atTop (𝓝 (2 * (n : ℝ) * Real.exp (-saddleRate θ * (n : ℝ)))) :=
    (hpref_tend.mul tendsto_const_nhds).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hβ_tend.neg.mul tendsto_const_nhds))
  have hbdd : BddBelow ((fun u : ℝ => turanConst θ u n) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨u, hu : 1 ≤ u, rfl⟩; exact turanConst_nonneg hθ₁.le (by linarith) n⟩
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs_tend ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
  have hupos : 0 < u := lt_of_lt_of_le one_pos hu
  exact (csInf_le hbdd ⟨u, hu, rfl⟩).trans
    (turanConst_saddle_upper hθ₀ hθ₁ hupos hn)

theorem turanConst_ray_saddle_decay {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε : 0 < ε) :
    ∃ γ : ℝ, 1 ≤ γ ∧ ∀ n : ℕ, 2 ≤ n → ∀ u : ℝ, γ * (n : ℝ) ≤ u →
      turanConst θ u n ≤ 3 * (n : ℝ) * Real.exp (-(saddleRate θ - ε) * (n : ℝ)) := by
  have hcont : ContinuousAt saddleRate θ :=
    continuousAt_id.mul (continuousOn_saddleKappa.continuousAt (Ioo_mem_nhds hθ₀ hθ₁))
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont ε hε
  let γ : ℝ := max 2 (θ / min δ (θ / 2))
  have hγ1 : 1 ≤ γ := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
  have hγ2 : 2 ≤ γ := le_max_left _ _
  refine ⟨γ, hγ1, fun n hn u hu => ?_⟩
  have hnr : 0 < (n : ℝ) := by positivity
  have hupos : 0 < u := lt_of_lt_of_le (mul_pos (by linarith) hnr) hu
  have hnu : 0 < (n : ℝ) + u := add_pos hnr hupos
  let α : ℝ := θ * u / ((n : ℝ) + u)
  have hα₀ : 0 < α := div_pos (mul_pos hθ₀ hupos) hnu
  have hα₁ : α < 1 := (div_lt_one hnu).mpr (by nlinarith)
  have hgap : θ - α < δ := by
    have heq : θ - α = θ * (n : ℝ) / ((n : ℝ) + u) := by
      simp only [α]; field_simp [hnu.ne']; ring
    rw [heq, div_lt_iff₀ hnu]
    have hm : 0 < min δ (θ / 2) := lt_min hδ (half_pos hθ₀)
    have hγm : θ ≤ γ * min δ (θ / 2) := (div_le_iff₀ hm).mp (le_max_right _ _)
    have h1 : θ * (n : ℝ) ≤ min δ (θ / 2) * (γ * (n : ℝ)) := by
      calc θ * (n : ℝ) ≤ (γ * min δ (θ / 2)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hγm hnr.le
        _ = min δ (θ / 2) * (γ * (n : ℝ)) := by ring
    have h2 : min δ (θ / 2) * (γ * (n : ℝ)) ≤ δ * u :=
      mul_le_mul (min_le_left _ _) hu (by positivity) hδ.le
    have : 0 < δ * (n : ℝ) := mul_pos hδ hnr
    linarith
  have hα_lt_θ : α < θ := by
    have : θ - α = θ * (n : ℝ) / ((n : ℝ) + u) := by
      simp only [α]; field_simp [hnu.ne']; ring
    have : 0 < θ - α := by rw [this]; exact div_pos (mul_pos hθ₀ hnr) hnu
    linarith
  have hrate : saddleRate θ - ε < saddleRate α := by
    have hd : dist α θ < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    have hc := hclose hd
    rw [Real.dist_eq, abs_lt] at hc
    linarith
  have hpref : ((n : ℝ) + 2 * u) / ((1 - saddleKappa α) * (n : ℝ) + u) ≤ 3 := by
    have hk_hi : saddleKappa α < 1 := (saddleKappa_spec hα₀ hα₁).1.2
    have hpos : 0 < (1 - saddleKappa α) * (n : ℝ) := mul_pos (sub_pos.mpr hk_hi) hnr
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine (turanConst_saddle_upper hθ₀ hθ₁ hupos hn).trans ?_
  have hexp : Real.exp (-saddleRate α * (n : ℝ)) ≤
      Real.exp (-(saddleRate θ - ε) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hpref hnr.le) hexp (Real.exp_pos _).le
    (by positivity)

/-- Full exponential `u`-decay at rate `-θ`: for every `θ in (0, 1)`, `ρ in (0, 1)`, and `u >= 1`,
choosing `n(u) = max 2 (ceil(4 * u / (1 - ρ)))` forces `c(θ, u, n(u))` below
`(2 / (1 - ρ)) * n(u) * exp(-ρ * θ * u)`, whence
`limsup_{u -> infinity} (1 / u) * log(inf_{n >= 1} c(θ, u, n)) <= -θ`. -/
theorem turanConst_full_u_decay {θ ρ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hu : 0 < u) :
    let n : ℕ := max 2 (Nat.ceil (4 * u / (1 - ρ)))
    turanConst θ u n ≤ (2 / (1 - ρ)) * (n : ℝ) * Real.exp (-ρ * θ * u) := by
  intro n
  have hn2 : 2 ≤ n := le_max_left _ _
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hnr_ge : 4 * u / (1 - ρ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (4 * u / (1 - ρ))))
  have hnr : 0 < (n : ℝ) := by positivity
  let R : ℝ := (1 + ρ) / 2
  have hρR : ρ < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  have hR0 : 0 < R := hρ₀.trans hρR
  have hadm := (horocycleConfig_properties (by omega : 1 ≤ n) hρ₀ hρ₁).2.1
  refine (turanConst_le_of_isAdmissible hθ₁.le hu.le hadm).trans ?_
  rw [normSup_le_iff hθ₁.le hu.le]
  intro ℓ hℓ
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (mul_pos hθ₀ hu) hℓ.1
  have hsw := (horocycle_two_sided_sandwich hn2 hρ₀ hρR hR1 hℓ0).2.le
  have hlead : (n : ℝ) / (1 - ρ) * Real.exp (-ρ * ℓ) ≤
      (n : ℝ) / (1 - ρ) * Real.exp (-ρ * θ * u) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hℓ.1])) (by positivity)
  have htail_exp : (ρ / R) ^ n * Real.exp (((R - ρ) / (1 - R)) * ℓ) ≤
      Real.exp (-ρ * θ * u) := by
    have hlog : Real.log (ρ / R) ≤ -(1 - ρ) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hρ₀ hR0)
      have h2 : ρ / R - 1 = -(1 - ρ) / (1 + ρ) := by
        simp only [R]; field_simp [show (1 + ρ) ≠ 0 by linarith]; ring
      have h3 : (1 - ρ) / 2 ≤ (1 - ρ) / (1 + ρ) :=
        div_le_div_of_nonneg_left h1ρ.le (by linarith) (by linarith)
      have h2' : ρ / R - 1 = -((1 - ρ) / (1 + ρ)) := by rw [h2]; ring
      have h4 : -(1 - ρ) / 2 = -((1 - ρ) / 2) := by ring
      linarith
    have hpow : (ρ / R) ^ n ≤ Real.exp (-(n : ℝ) * (1 - ρ) / 2) := by
      have heq : (ρ / R) ^ n = Real.exp ((n : ℝ) * Real.log (ρ / R)) := by
        rw [Real.exp_nat_mul, Real.exp_log (div_pos hρ₀ hR0)]
      rw [heq, Real.exp_le_exp]
      calc (n : ℝ) * Real.log (ρ / R)
          ≤ (n : ℝ) * (-(1 - ρ) / 2) := mul_le_mul_of_nonneg_left hlog hnr.le
        _ = -(n : ℝ) * (1 - ρ) / 2 := by ring
    have hslope : (R - ρ) / (1 - R) = 1 := by
      have h1 : R - ρ = (1 - ρ) / 2 := by simp only [R]; ring
      have h2 : 1 - R = (1 - ρ) / 2 := by simp only [R]; ring
      rw [h1, h2, div_self (half_pos h1ρ).ne']
    rw [hslope, one_mul]
    calc (ρ / R) ^ n * Real.exp ℓ
        ≤ Real.exp (-(n : ℝ) * (1 - ρ) / 2) * Real.exp ℓ :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos ℓ).le
      _ = Real.exp (-(n : ℝ) * (1 - ρ) / 2 + ℓ) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-ρ * θ * u) := by
            rw [Real.exp_le_exp]
            have hnu_ge : 4 * u ≤ (n : ℝ) * (1 - ρ) := (div_le_iff₀ h1ρ).mp hnr_ge
            have hρθ : ρ * θ ≤ 1 := (mul_lt_one_of_nonneg_of_lt_one_left hρ₀.le hρ₁ hθ₁.le).le
            have hρθu : ρ * θ * u ≤ u := mul_le_of_le_one_left hu.le hρθ
            have hℓu : ℓ ≤ u := hℓ.2
            linarith
  have h1R_le : (1 - R) / (1 - ρ) ≤ 1 / (1 - ρ) :=
    div_le_div_of_nonneg_right (by linarith) h1ρ.le
  calc normExpSum (horocycleConfig n ρ) ℓ
      ≤ (n : ℝ) / (1 - ρ) * Real.exp (-ρ * θ * u) +
          (n : ℝ) * ((1 - R) / (1 - ρ)) * Real.exp (-ρ * θ * u) :=
          hsw.trans (add_le_add hlead
            (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htail_exp (by positivity)))
    _ ≤ (n : ℝ) / (1 - ρ) * Real.exp (-ρ * θ * u) +
          (n : ℝ) * (1 / (1 - ρ)) * Real.exp (-ρ * θ * u) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1R_le hnr.le) (Real.exp_pos _).le)
    _ = (2 / (1 - ρ)) * (n : ℝ) * Real.exp (-ρ * θ * u) := by ring

theorem turanConst_u_decay_rate {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε : 0 < ε) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      sInf ((fun n : ℕ => turanConst θ u n) '' Set.Ici 1) ≤ Real.exp (-(θ - ε) * u) := by
  let ρ : ℝ := max (1 / 2) (1 - min (1 / 2) (ε / (2 * θ)))
  have hm : 0 < min (1 / 2) (ε / (2 * θ)) := lt_min (by norm_num) (div_pos hε (by linarith))
  have hρ₀ : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ₁ : ρ < 1 := max_lt (by norm_num) (by linarith)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hgap : (1 - ρ) * θ ≤ ε / 2 := by
    have hle : 1 - ρ ≤ ε / (2 * θ) := by
      have : 1 - min (1 / 2) (ε / (2 * θ)) ≤ ρ := le_max_right _ _
      have : 1 - ρ ≤ min (1 / 2) (ε / (2 * θ)) := by linarith
      exact this.trans (min_le_right _ _)
    calc (1 - ρ) * θ ≤ ε / (2 * θ) * θ := mul_le_mul_of_nonneg_right hle hθ₀.le
      _ = ε / 2 := by field_simp [hθ₀.ne']
  let K : ℝ := (2 / (1 - ρ)) * (4 / (1 - ρ) + 2)
  have hK : 0 < K := by positivity
  let U : ℝ := max 1 (8 * K / (ε ^ 2))
  refine ⟨U, le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huK : 8 * K / (ε ^ 2) ≤ u := (le_max_right _ _).trans hu
  let n : ℕ := max 2 (Nat.ceil (4 * u / (1 - ρ)))
  have hn1 : 1 ≤ n := (by omega : 1 ≤ 2).trans (le_max_left _ _)
  have hbdd : BddBelow ((fun m : ℕ => turanConst θ u m) '' Set.Ici 1) :=
    ⟨0, by rintro _ ⟨m, _, rfl⟩; exact turanConst_nonneg hθ₁.le (by linarith) m⟩
  have hup := turanConst_full_u_decay hθ₀ hθ₁ hρ₀ hρ₁ (by linarith : 0 < u)
  have hn_le : (n : ℝ) ≤ (4 / (1 - ρ) + 2) * u := by
    have hc : (Nat.ceil (4 * u / (1 - ρ)) : ℝ) ≤ 4 * u / (1 - ρ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmax : (n : ℝ) = max (2 : ℝ) (Nat.ceil (4 * u / (1 - ρ)) : ℝ) := by
      simp [n]
    rw [hmax]
    refine max_le ?_ ?_
    · have : 0 < 4 / (1 - ρ) * u := by positivity
      nlinarith
    · have : 4 * u / (1 - ρ) = 4 / (1 - ρ) * u := by ring
      nlinarith
  have hpref_le : (2 / (1 - ρ)) * (n : ℝ) ≤ Real.exp ((ε / 2) * u) := by
    have hquad : 1 + (ε / 2) * u + ((ε / 2) * u) ^ 2 / 2 ≤ Real.exp ((ε / 2) * u) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (ε / 2) * u by positivity) 3
      have h3 : (∑ i ∈ Finset.range 3, ((ε / 2) * u) ^ i / (Nat.factorial i : ℝ)) =
          1 + (ε / 2) * u + ((ε / 2) * u) ^ 2 / 2 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one]
        norm_num
      linarith
    have hKu : K * u ≤ ((ε / 2) * u) ^ 2 / 2 := by
      have hmul : 8 * K ≤ ε ^ 2 * u := by linarith [(div_le_iff₀ (pow_pos hε 2)).mp huK]
      have : ((ε / 2) * u) ^ 2 / 2 = (ε ^ 2 * u) * u / 8 := by ring
      rw [this]
      have h8Ku : 8 * (K * u) ≤ (ε ^ 2 * u) * u := by
        have := mul_le_mul_of_nonneg_right hmul (show 0 ≤ u by linarith)
        linarith
      linarith
    have h1 : (2 / (1 - ρ)) * (n : ℝ) ≤ K * u := by
      calc (2 / (1 - ρ)) * (n : ℝ) ≤ (2 / (1 - ρ)) * ((4 / (1 - ρ) + 2) * u) :=
            mul_le_mul_of_nonneg_left hn_le (by positivity)
        _ = K * u := by simp only [K]; ring
    have : 0 < (ε / 2) * u := by positivity
    linarith
  refine (csInf_le hbdd ⟨n, hn1, rfl⟩).trans (hup.trans ?_)
  calc (2 / (1 - ρ)) * (n : ℝ) * Real.exp (-ρ * θ * u)
      ≤ Real.exp ((ε / 2) * u) * Real.exp (-ρ * θ * u) :=
          mul_le_mul_of_nonneg_right hpref_le (Real.exp_pos _).le
    _ = Real.exp ((ε / 2 - ρ * θ) * u) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(θ - ε) * u) := by
          rw [Real.exp_le_exp]
          have : ε / 2 - ρ * θ ≤ -(θ - ε) := by linarith
          exact mul_le_mul_of_nonneg_right this (by linarith)

/-- Polynomial-vs-exponential dominance helper: for every `c > 0`, `B > 0`, and `M > 0`,
`M * x^B < exp(c * x)` for sufficiently large `x >= 2`. -/
private lemma exists_nat_mul_rpow_lt_exp {c B M : ℝ} (hc : 0 < c) (_hB : 0 < B) (_hM : 0 < M) :
    ∃ n : ℕ, 2 ≤ n ∧ M * (n : ℝ) ^ B < Real.exp (c * (n : ℝ)) := by
  let k : ℕ := Nat.ceil B + 1
  have hkB : B + 1 ≤ (k : ℝ) := by
    have := Nat.le_ceil B
    push_cast [k]
    linarith
  have hfac : 0 < (Nat.factorial k : ℝ) := by positivity
  have hck : 0 < c ^ k := pow_pos hc k
  let n : ℕ := max 2 (Nat.ceil (M * (Nat.factorial k : ℝ) / c ^ k) + 1)
  refine ⟨n, le_max_left _ _, ?_⟩
  have hn_gt : M * (Nat.factorial k : ℝ) / c ^ k < (n : ℝ) := by
    have h1 : M * (Nat.factorial k : ℝ) / c ^ k <
        (Nat.ceil (M * (Nat.factorial k : ℝ) / c ^ k) : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have h2 : (Nat.ceil (M * (Nat.factorial k : ℝ) / c ^ k) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (M * (Nat.factorial k : ℝ) / c ^ k) + 1)
    exact h1.trans_le h2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := le_max_left _ _; exact_mod_cast (show 1 ≤ n by omega)
  have hnr : 0 < (n : ℝ) := by linarith
  have hrpow : (n : ℝ) ^ (B + 1) ≤ (n : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hkB
  have hsplit : (n : ℝ) ^ (B + 1) = (n : ℝ) ^ B * (n : ℝ) := by
    rw [Real.rpow_add hnr, Real.rpow_one]
  have hterm_lt : M * (n : ℝ) ^ B < (c * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
    have hmul : M * (Nat.factorial k : ℝ) < c ^ k * (n : ℝ) := by
      linarith [(div_lt_iff₀ hck).mp hn_gt]
    rw [lt_div_iff₀ hfac, mul_pow]
    calc M * (n : ℝ) ^ B * (Nat.factorial k : ℝ)
        = (M * (Nat.factorial k : ℝ)) * (n : ℝ) ^ B := by ring
      _ < (c ^ k * (n : ℝ)) * (n : ℝ) ^ B :=
            mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hnr B)
      _ = c ^ k * (n : ℝ) ^ (B + 1) := by rw [hsplit]; ring
      _ ≤ c ^ k * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hrpow hck.le
  have hterm_le : (c * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * (n : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (n : ℝ)) (mul_pos hc hnr).le k
  exact hterm_lt.trans_le hterm_le

/-- Strong per-`θ` negative resolution of MathOverflow 516735: for every `θ in (0, 1)`, no
constants `C > 0` and `A > 0` satisfy `c(θ, u, n) >= C * (u * n)^(-A)` for all `u >= 1` and
`n >= 1`; in fact even inside any arbitrarily narrow closed strip `[σ₀, 1] x i R` (`0 < σ₀ < 1`),
explicit pairwise-distinct horocycle configurations refute every polynomial lower bound. -/
theorem stripTuranConst_no_poly_lower_bound {σ₀ θ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
        ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
          C * (u * (n : ℝ)) ^ (-A) ≤ stripTuranConst σ₀ θ u n := by
  rintro ⟨C, hC, A, hA, hbound⟩
  let γ : ℝ := max 1 (2 * σ₀ / (1 - σ₀))
  have hγ1 : 1 ≤ γ := le_max_left _ _
  have hγpos : 0 < γ := lt_of_lt_of_le one_pos hγ1
  have hc : 0 < (θ / Real.exp 1) * (γ / (1 + γ)) := by positivity
  have hB : 0 < 2 * A + 1 := by linarith
  have hM : 0 < 2 * γ ^ A / C := div_pos (mul_pos two_pos (Real.rpow_pos_of_pos hγpos A)) hC
  obtain ⟨n, hn2, hlt⟩ := exists_nat_mul_rpow_lt_exp hc hB hM
  have hn1 : 1 ≤ n := by omega
  have hnr : 0 < (n : ℝ) := by positivity
  let u : ℝ := γ * (n : ℝ)
  have hu1 : 1 ≤ u := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have huσ : 2 * σ₀ / (1 - σ₀) * (n : ℝ) ≤ u :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hnr.le
  have hlo := hbound u hu1 n hn1
  have hup := stripTuranConst_harmonic_exp_upper hσ₀ hσ₁ hθ₀ hθ₁ hn2 huσ
  have hharm : (n : ℝ) * u / ((n : ℝ) + u) = (γ / (1 + γ)) * (n : ℝ) := by
    simp only [u]
    have h1γ : (1 : ℝ) + γ ≠ 0 := by linarith
    have hnu : (n : ℝ) + γ * (n : ℝ) = (1 + γ) * (n : ℝ) := by ring
    rw [hnu]
    field_simp [h1γ, hnr.ne']
  rw [hharm] at hup
  have hcomb : C * (u * (n : ℝ)) ^ (-A) ≤
      2 * (n : ℝ) * Real.exp (-((θ / Real.exp 1) * (γ / (1 + γ)) * (n : ℝ))) := by
    have hexp_eq : -(θ / Real.exp 1) * (γ / (1 + γ) * (n : ℝ)) =
        -((θ / Real.exp 1) * (γ / (1 + γ)) * (n : ℝ)) := by ring
    rw [← hexp_eq]
    exact hlo.trans hup
  have hun : u * (n : ℝ) = γ * (n : ℝ) ^ (2 : ℝ) := by
    simp only [u, Real.rpow_two]; ring
  have hrpow_id : (u * (n : ℝ)) ^ (-A) = γ ^ (-A) * (n : ℝ) ^ (-(2 * A)) := by
    rw [hun, Real.mul_rpow hγpos.le (Real.rpow_nonneg hnr.le 2),
      ← Real.rpow_mul hnr.le]
    congr 2; ring
  have hmul_exp : Real.exp ((θ / Real.exp 1) * (γ / (1 + γ)) * (n : ℝ)) ≤
      (2 * γ ^ A / C) * (n : ℝ) ^ (2 * A + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hcomb
      (Real.exp_pos ((θ / Real.exp 1) * (γ / (1 + γ)) * (n : ℝ))).le
    rw [mul_assoc (2 * (n : ℝ)), Real.exp_neg,
      inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, hrpow_id] at h1
    have hpos_f : 0 < C * γ ^ (-A) * (n : ℝ) ^ (-(2 * A)) :=
      mul_pos (mul_pos hC (Real.rpow_pos_of_pos hγpos _)) (Real.rpow_pos_of_pos hnr _)
    have h2 : Real.exp ((θ / Real.exp 1) * (γ / (1 + γ)) * (n : ℝ)) ≤
        2 * (n : ℝ) / (C * γ ^ (-A) * (n : ℝ) ^ (-(2 * A))) := by
      rw [le_div_iff₀ hpos_f]
      linarith
    refine h2.trans_eq ?_
    have hγinv : (γ ^ (-A))⁻¹ = γ ^ A := by rw [Real.rpow_neg hγpos.le, inv_inv]
    have hninv : ((n : ℝ) ^ (-(2 * A)))⁻¹ = (n : ℝ) ^ (2 * A) := by
      rw [Real.rpow_neg hnr.le, inv_inv]
    have hnadd : (n : ℝ) * (n : ℝ) ^ (2 * A) = (n : ℝ) ^ (2 * A + 1) := by
      rw [Real.rpow_add hnr, Real.rpow_one, mul_comm]
    calc 2 * (n : ℝ) / (C * γ ^ (-A) * (n : ℝ) ^ (-(2 * A)))
        = (2 * (γ ^ (-A))⁻¹ / C) * ((n : ℝ) * ((n : ℝ) ^ (-(2 * A)))⁻¹) := by ring
      _ = (2 * γ ^ A / C) * (n : ℝ) ^ (2 * A + 1) := by rw [hγinv, hninv, hnadd]
  linarith

theorem mathoverflow_516735_disproof_per_theta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
        ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
          C * (u * (n : ℝ)) ^ (-A) ≤ turanConst θ u n := by
  rintro ⟨C, hC, A, hA, hbound⟩
  refine stripTuranConst_no_poly_lower_bound (σ₀ := 1 / 2) (by norm_num) (by norm_num)
    hθ₀ hθ₁ ⟨C, hC, A, hA, fun u hu n hn => ?_⟩
  exact (hbound u hu n hn).trans
    (turanConst_le_stripTuranConst (by norm_num) (by norm_num) hθ₁.le (by linarith) n)

/-- Main negative answer to MathOverflow 516735 in terms of `turanConst`. -/
theorem mathoverflow_516735 :
    ¬ ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
          ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
            C * (u * (n : ℝ)) ^ (-A) ≤ turanConst θ u n := by
  intro h
  exact mathoverflow_516735_disproof_per_theta (θ := 1 / 2) (by norm_num) (by norm_num)
    (h (1 / 2) (by norm_num) (by norm_num))

/-- Exact equivalence between the `turanConst` lower-bound statement and the pointwise-in-`lam`
lower-bound statement without an outer infimum. -/
theorem poly_lower_bound_iff_forall_admissible :
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
        ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
          C * (u * (n : ℝ)) ^ (-A) ≤ turanConst θ u n) ↔
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
        ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
          ∀ lam : Fin n → ℂ, IsAdmissible lam →
            C * (u * (n : ℝ)) ^ (-A) ≤ normSup θ u lam) := by
  refine forall_congr' fun θ => imp_congr_right fun _ => imp_congr_right fun hθ₁ => ?_
  refine exists_congr fun C => and_congr_right fun _ =>
    exists_congr fun A => and_congr_right fun _ =>
    forall_congr' fun u => imp_congr_right fun hu =>
    forall_congr' fun n => imp_congr_right fun _ => ?_
  exact le_turanConst_iff hθ₁.le (by linarith)



/-! ## Section 4: Self-contained Turan Second Main Theorem and two-sided uniform law -/

/-- Version-safe product comparison over a finite set by direct `Finset.induction_on`. -/
private lemma multiset_prod_le_prod {ι : Type*} (m : Multiset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ m, 0 ≤ f i) (hfg : ∀ i ∈ m, f i ≤ g i) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    have hfa : 0 ≤ f a := hf a (Multiset.mem_cons_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Multiset.mem_cons_self a t))
    have hfp : 0 ≤ (t.map f).prod := Multiset.prod_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact hf i (Multiset.mem_cons_of_mem hi)
    exact mul_le_mul (hfg a (Multiset.mem_cons_self a t))
      (ih (fun i hi => hf i (Multiset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Multiset.mem_cons_of_mem hi))) hfp hga

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
  multiset_prod_le_prod s.val hf hfg

/-- Elementary Chebyshev polynomials `T_k` over `R` defined directly by the three-term recurrence,
satisfying `T_k(cos φ) = cos(k * φ)` and leading coefficient `2^(k - 1)` for `k >= 1`. -/
private noncomputable def chebPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => Polynomial.C 2 * Polynomial.X * chebPoly (k + 1) - chebPoly k

private lemma chebPoly_eval_cos : ∀ (k : ℕ) (φ : ℝ),
    (chebPoly k).eval (Real.cos φ) = Real.cos ((k : ℝ) * φ)
  | 0, φ => by simp [chebPoly]
  | 1, φ => by simp [chebPoly]
  | k + 2, φ => by
    simp only [chebPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, chebPoly_eval_cos (k + 1) φ, chebPoly_eval_cos k φ]
    have h1 : ((k + 2 : ℕ) : ℝ) * φ = (((k + 1 : ℕ) : ℝ) * φ) + φ := by push_cast; ring
    have h2 : ((k : ℕ) : ℝ) * φ = (((k + 1 : ℕ) : ℝ) * φ) - φ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebPoly_degree_coeff : ∀ k : ℕ, 1 ≤ k →
    (chebPoly k).natDegree = k ∧ (chebPoly k).coeff k = (2 : ℝ) ^ (k - 1) ∧
      ∀ m : ℕ, k < m → (chebPoly k).coeff m = 0 := by
  intro k hk
  have haux : ∀ d : ℕ,
      (∀ m : ℕ, d < m → (chebPoly d).coeff m = 0) ∧
        (1 ≤ d → (chebPoly d).coeff d = (2 : ℝ) ^ (d - 1)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      rcases d with _ | _ | d
      · refine ⟨fun m hm => ?_, fun h => by omega⟩
        simp [chebPoly, Polynomial.coeff_one, show m ≠ 0 by omega]
      · refine ⟨fun m hm => ?_, fun _ => by simp [chebPoly]⟩
        simp [chebPoly, Polynomial.coeff_X, show 1 ≠ m by omega]
      · have ih1 := ih (d + 1) (by omega)
        have ih0 := ih d (by omega)
        have hcoeff_mul : ∀ j : ℕ,
            (Polynomial.C (2 : ℝ) * Polynomial.X * chebPoly (d + 1)).coeff (j + 1) =
              2 * (chebPoly (d + 1)).coeff j := by
          intro j
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        refine ⟨fun m hm => ?_, fun _ => ?_⟩
        · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          simp only [chebPoly, Polynomial.coeff_sub, hcoeff_mul,
            ih1.1 j (by omega), ih0.1 (j + 1) (by omega), mul_zero, sub_zero]
        · simp only [chebPoly, Polynomial.coeff_sub, hcoeff_mul,
            ih1.2 (by omega), ih0.1 (d + 2) (by omega), sub_zero]
          have : d + 2 - 1 = (d + 1 - 1) + 1 := by omega
          rw [this, pow_succ]
          ring
  obtain ⟨hhi, hlead⟩ := haux k
  have hck : (chebPoly k).coeff k = (2 : ℝ) ^ (k - 1) := hlead hk
  have hle : (chebPoly k).natDegree ≤ k := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hhi
  have hge : k ≤ (chebPoly k).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hck]; positivity)
  exact ⟨le_antisymm hle hge, hck, hhi⟩

/-- Chebyshev minimax inequality on `[a, b]`: for every `N >= 1` and any real nodes `r_0, ...,
r_{N - 1}`, one of the `N + 1` Chebyshev extrema in `[a, b]` achieves
`prod_{j < N} |x - r_j| >= 2 * ((b - a) / 4)^N`. -/
private lemma chebyshev_minimax_Icc {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a < b)
    (r : Fin N → ℝ) :
    ∃ R ∈ Set.Icc a b, 2 * ((b - a) / 4) ^ N ≤ ∏ j : Fin N, |R - r j| := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hNr : 0 < (N : ℝ) := by positivity
  let node : ℕ → ℝ := fun t => (a + b) / 2 + ((b - a) / 2) * Real.cos (Real.pi * (t : ℝ) / (N : ℝ))
  have hnode_mem : ∀ t ≤ N, node t ∈ Set.Icc a b := by
    intro t _
    have hc := Real.cos_mem_Icc (Real.pi * (t : ℝ) / (N : ℝ))
    simp only [Set.mem_Icc, node] at hc ⊢
    exact ⟨by nlinarith [hc.1], by nlinarith [hc.2]⟩
  have hnode_anti : ∀ t < N, node (t + 1) < node t := by
    intro t ht
    simp only [node]
    have h1 : 0 ≤ Real.pi * (t : ℝ) / (N : ℝ) := by positivity
    have h2 : Real.pi * (t : ℝ) / (N : ℝ) < Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ) := by
      refine (div_lt_div_iff_of_pos_right hNr).mpr (mul_lt_mul_of_pos_left ?_ Real.pi_pos)
      exact_mod_cast Nat.lt_succ_self t
    have h3 : Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNr]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) Real.pi_pos.le
    have hcos : Real.cos (Real.pi * ((t + 1 : ℕ) : ℝ) / (N : ℝ)) <
        Real.cos (Real.pi * (t : ℝ) / (N : ℝ)) :=
      Real.strictAntiOn_cos ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ h2
    nlinarith
  by_contra hall
  push Not at hall
  let L : Polynomial ℝ :=
    Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))
  let Cpoly : Polynomial ℝ :=
    Polynomial.C (2 * ((b - a) / 4) ^ N) * (chebPoly N).comp L
  let Ppoly : Polynomial ℝ := ∏ j : Fin N, (Polynomial.X - Polynomial.C (r j))
  let D : Polynomial ℝ := Cpoly - Ppoly
  obtain ⟨hTdeg, hTlead, hThi⟩ := chebPoly_degree_coeff N hN
  have hLdeg : L.natDegree = 1 := by
    simp only [L]
    have hc : (2 / (b - a) : ℝ) ≠ 0 := div_ne_zero two_ne_zero hba.ne'
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X]
    · rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_X, Polynomial.natDegree_C]
      exact zero_lt_one
  have hLlead : L.leadingCoeff = 2 / (b - a) := by
    rw [Polynomial.leadingCoeff, hLdeg]
    simp [L]
  have hCdeg : Cpoly.natDegree = N := by
    simp only [Cpoly]
    have hc : (2 * ((b - a) / 4) ^ N : ℝ) ≠ 0 := by positivity
    rw [Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp, hTdeg, hLdeg, mul_one]
  have hClead : Cpoly.coeff N = 1 := by
    have hlc : Cpoly.leadingCoeff = 1 := by
      simp only [Cpoly]
      have hTlc : (chebPoly N).leadingCoeff = (2 : ℝ) ^ (N - 1) := by
        rw [Polynomial.leadingCoeff, hTdeg, hTlead]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_comp
        (by rw [hLdeg]; exact one_ne_zero), hTlc, hLlead]
      obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ, div_pow]
      rw [hTdeg]
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      rw [h4, pow_succ (2 : ℝ) k, pow_succ (b - a) k]
      field_simp [hba.ne']
      ring
    rwa [← hCdeg, ← Polynomial.leadingCoeff]
  have hPmonic : Ppoly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)
  have hPdeg : Ppoly.natDegree = N := by
    simp only [Ppoly]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (r j)]
    simp
  have hD_hi : ∀ m : ℕ, N ≤ m → D.coeff m = 0 := by
    intro m hm
    simp only [D, Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hPN : Ppoly.coeff N = 1 := by rw [← hPdeg]; exact hPmonic.leadingCoeff
      rw [hClead, hPN, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hCdeg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hPdeg ▸ hgt), sub_zero]
  have hD_sign : ∀ t ≤ N, 0 < (-1 : ℝ) ^ t * D.eval (node t) := by
    intro t ht
    have hLeval : L.eval (node t) = Real.cos (Real.pi * (t : ℝ) / (N : ℝ)) := by
      simp only [L, node, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      field_simp [hba.ne']
      ring
    have hCeval : Cpoly.eval (node t) = (-1 : ℝ) ^ t * (2 * ((b - a) / 4) ^ N) := by
      simp only [Cpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hLeval,
        chebPoly_eval_cos]
      have harg : (N : ℝ) * (Real.pi * (t : ℝ) / (N : ℝ)) = (t : ℝ) * Real.pi := by
        field_simp [hNr.ne']
      rw [harg, Real.cos_nat_mul_pi, mul_comm]
    have hPeval : |Ppoly.eval (node t)| < 2 * ((b - a) / 4) ^ N := by
      simp only [Ppoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Finset.abs_prod]
      exact hall (node t) (hnode_mem t ht)
    have hsign_sq : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by
      rw [← pow_add, ← two_mul, even_two.mul_right t |>.neg_one_pow]
    have hPbound : (-1 : ℝ) ^ t * Ppoly.eval (node t) ≤ |Ppoly.eval (node t)| := by
      have : |(-1 : ℝ) ^ t * Ppoly.eval (node t)| = |Ppoly.eval (node t)| := by
        rw [abs_mul, abs_neg_one_pow, one_mul]
      exact (le_abs_self _).trans_eq this
    simp only [D, Polynomial.eval_sub, hCeval, mul_sub, ← mul_assoc, hsign_sq, one_mul]
    linarith
  have hroot : ∀ t < N, ∃ y ∈ Set.Ioo (node (t + 1)) (node t), D.eval y = 0 := by
    intro t ht
    have hs0 := hD_sign t ht.le
    have hs1 := hD_sign (t + 1) ht
    rw [pow_succ, mul_comm ((-1 : ℝ) ^ t) (-1), mul_assoc, neg_one_mul, neg_pos] at hs1
    have hlt := hnode_anti t ht
    have hcont : ContinuousOn (fun x => D.eval x) (Set.Icc (node (t + 1)) (node t)) := by
      have hc : Continuous (fun x : ℝ => D.eval x) := by
        have hfn : (fun x : ℝ => D.eval x) =
            fun x : ℝ => ∑ i ∈ Finset.range (D.natDegree + 1), D.coeff i * x ^ i := by
          ext x; exact D.eval_eq_sum_range x
        rw [hfn]
        exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_pow i)
      exact hc.continuousOn
    rcases Nat.even_or_odd t with hev | hodd
    · rw [hev.neg_one_pow, one_mul] at hs0 hs1
      obtain ⟨y, hy, h0⟩ := intermediate_value_Icc hlt.le hcont ⟨hs1.le, hs0.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 fun h => by rw [← h] at h0; linarith,
        lt_of_le_of_ne hy.2 fun h => by rw [h] at h0; linarith⟩, h0⟩
    · rw [hodd.neg_one_pow, neg_one_mul] at hs0 hs1
      have ha : 0 < D.eval (node (t + 1)) := by linarith
      have hb : D.eval (node t) < 0 := by linarith
      obtain ⟨y, hy, h0⟩ := intermediate_value_Icc' hlt.le hcont ⟨hb.le, ha.le⟩
      exact ⟨y, ⟨lt_of_le_of_ne hy.1 fun h => by rw [← h] at h0; linarith,
        lt_of_le_of_ne hy.2 fun h => by rw [h] at h0; linarith⟩, h0⟩
  have hDne : D ≠ 0 := by
    intro h0
    have := hD_sign 0 (by omega)
    simp [h0] at this
  have hDdeg : D.natDegree < N := by
    have : D.natDegree ≤ N - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm =>
      hD_hi m (by omega)
    omega
  let yfn : Fin N → ℝ := fun i => (hroot i.val i.isLt).choose
  have hy_spec : ∀ i : Fin N,
      yfn i ∈ Set.Ioo (node (i.val + 1)) (node i.val) ∧ D.eval (yfn i) = 0 :=
    fun i => (hroot i.val i.isLt).choose_spec
  have hnode_le : ∀ {s t : ℕ}, s ≤ t → t ≤ N → node t ≤ node s := by
    intro s t hst htN
    induction hst with
    | refl => exact le_rfl
    | @step m hsm ih => exact (hnode_anti m (by omega)).le.trans (ih (by omega))
  have hy_inj : Function.Injective yfn := by
    intro i₁ i₂ hEq
    by_contra hne
    have hval : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have h1 := (hy_spec i₁).1.1
      have h2 := (hy_spec i₂).1.2
      have h3 : node i₂.val ≤ node (i₁.val + 1) := hnode_le hlt i₂.isLt.le
      linarith
    · have h1 := (hy_spec i₂).1.1
      have h2 := (hy_spec i₁).1.2
      have h3 : node i₁.val ≤ node (i₂.val + 1) := hnode_le hgt i₁.isLt.le
      linarith
  have hsub : Finset.univ.image yfn ⊆ D.roots.toFinset := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hDne]
    exact (hy_spec i).2
  have hcard1 : N = (Finset.univ.image yfn).card := by
    rw [Finset.card_image_of_injective _ hy_inj, Finset.card_fin]
  have hcard2 : (Finset.univ.image yfn).card ≤ D.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' D))
  omega

/-- Coefficient `ℓ^1`-norm of a complex polynomial and its submultiplicativity. -/
private noncomputable def polyL1 (P : Polynomial ℂ) : ℝ :=
  ∑ i ∈ P.support, ‖P.coeff i‖

private lemma polyL1_eq_sum_range (P : Polynomial ℂ) {L : ℕ} (hL : ∀ i ≥ L, P.coeff i = 0) :
    polyL1 P = ∑ i ∈ Finset.range L, ‖P.coeff i‖ := by
  unfold polyL1
  refine Finset.sum_subset (fun i hi => ?_) (fun i _ hi => ?_)
  · rw [Finset.mem_range]
    by_contra hge; push Not at hge
    exact (Polynomial.mem_support_iff.mp hi) (hL i hge)
  · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]

private lemma polyL1_nonneg (P : Polynomial ℂ) : 0 ≤ polyL1 P :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private lemma polyL1_add_le (P Q : Polynomial ℂ) : polyL1 (P + Q) ≤ polyL1 P + polyL1 Q := by
  let L : ℕ := max P.natDegree Q.natDegree + 2
  have hP : ∀ i ≥ L, P.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hQ : ∀ i ≥ L, Q.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hPQ : ∀ i ≥ L, (P + Q).coeff i = 0 := fun i hi => by simp [hP i hi, hQ i hi]
  rw [polyL1_eq_sum_range (P + Q) hPQ, polyL1_eq_sum_range P hP, polyL1_eq_sum_range Q hQ,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact norm_add_le _ _

private lemma polyL1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyL1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1 (f i) := by
  change polyL1 (s.val.map f).sum ≤ (s.val.map (fun i => polyL1 (f i))).sum
  induction s.val using Multiset.induction_on with
  | empty => simp [polyL1]
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (polyL1_add_le _ _).trans (add_le_add_right ih _)

private lemma polyL1_C_mul (c : ℂ) (P : Polynomial ℂ) :
    polyL1 (Polynomial.C c * P) = ‖c‖ * polyL1 P := by
  let L : ℕ := P.natDegree + 2
  have hP : ∀ i ≥ L, P.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcP : ∀ i ≥ L, (Polynomial.C c * P).coeff i = 0 := fun i hi => by
    rw [Polynomial.coeff_C_mul, hP i hi, mul_zero]
  rw [polyL1_eq_sum_range _ hcP, polyL1_eq_sum_range P hP, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.coeff_C_mul, norm_mul]

private lemma polyL1_mul_le (P Q : Polynomial ℂ) : polyL1 (P * Q) ≤ polyL1 P * polyL1 Q := by
  unfold polyL1
  calc (∑ k ∈ (P * Q).support, ‖(P * Q).coeff k‖)
      ≤ ∑ k ∈ (P * Q).support, ∑ p ∈ Finset.antidiagonal k, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Polynomial.coeff_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_mul _ _).le)
    _ ≤ ∑ p ∈ P.support ×ˢ Q.support, ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ := by
        rw [Finset.sum_sigma']
        let S1 := (P * Q).support.sigma fun k => Finset.antidiagonal k
        have hdrop : (∑ x ∈ S1, ‖P.coeff x.2.1‖ * ‖Q.coeff x.2.2‖) =
            ∑ x ∈ S1.filter (fun x => P.coeff x.2.1 ≠ 0 ∧ Q.coeff x.2.2 ≠ 0),
              ‖P.coeff x.2.1‖ * ‖Q.coeff x.2.2‖ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x _ hnot => ?_
          rw [Finset.mem_filter] at hnot
          by_cases h1 : P.coeff x.2.1 = 0
          · simp [h1]
          · have h2 : Q.coeff x.2.2 = 0 := by
              by_contra h2; exact hnot ⟨‹_›, h1, h2⟩
            simp [h2]
        rw [hdrop]
        let S2 := S1.filter (fun x => P.coeff x.2.1 ≠ 0 ∧ Q.coeff x.2.2 ≠ 0)
        have hinj : Set.InjOn (fun x : Σ _k : ℕ, ℕ × ℕ => x.2) S2 := by
          intro x₁ hx₁ x₂ hx₂ hEq
          have h1 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hx₁).1).2
          have h2 := (Finset.mem_sigma.mp (Finset.mem_filter.mp hx₂).1).2
          rw [Finset.mem_antidiagonal] at h1 h2
          rcases x₁ with ⟨k₁, p₁⟩; rcases x₂ with ⟨k₂, p₂⟩
          dsimp at hEq h1 h2
          subst hEq
          have hk : k₁ = k₂ := h1.symm.trans h2
          subst hk; rfl
        have himg : (∑ x ∈ S2, ‖P.coeff x.2.1‖ * ‖Q.coeff x.2.2‖) =
            ∑ p ∈ S2.image (fun x => x.2), ‖P.coeff p.1‖ * ‖Q.coeff p.2‖ :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => ‖P.coeff p.1‖ * ‖Q.coeff p.2‖) hinj).symm
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        have hne := (Finset.mem_filter.mp hx).2
        exact Finset.mem_product.mpr
          ⟨Polynomial.mem_support_iff.mpr hne.1, Polynomial.mem_support_iff.mpr hne.2⟩
    _ = (∑ i ∈ P.support, ‖P.coeff i‖) * ∑ j ∈ Q.support, ‖Q.coeff j‖ := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum Q.support _ (‖P.coeff i‖)).symm

private lemma polyL1_one : polyL1 1 = 1 := by
  rw [polyL1_eq_sum_range 1 (L := 1) fun i hi => by
    rw [Polynomial.coeff_one, if_neg (by omega)]]
  simp

private lemma polyL1_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyL1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyL1 (f i) := by
  change polyL1 (s.val.map f).prod ≤ (s.val.map (fun i => polyL1 (f i))).prod
  induction s.val using Multiset.induction_on with
  | empty => simp [polyL1_one]
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (polyL1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (polyL1_nonneg _))

private lemma polyL1_X_pow (m : ℕ) : polyL1 ((Polynomial.X : Polynomial ℂ) ^ m) = 1 := by
  rw [polyL1_eq_sum_range _ (L := m + 1) fun i hi => by
    rw [Polynomial.coeff_X_pow, if_neg (by omega)]]
  simp_rw [Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi])
    (fun hm => absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm)]
  simp

private lemma polyL1_X_sub_C_le (z : ℂ) :
    polyL1 (Polynomial.X - Polynomial.C z) ≤ 1 + ‖z‖ := by
  have h : Polynomial.X - Polynomial.C z = Polynomial.X ^ 1 + Polynomial.C (-z) * 1 := by
    simp [sub_eq_add_neg]
  rw [h]
  refine (polyL1_add_le _ _).trans ?_
  rw [polyL1_X_pow 1, polyL1_C_mul, norm_neg, polyL1_one, mul_one]

private lemma polyL1_one_sub_C_mul_X_le (c : ℂ) :
    polyL1 (1 - Polynomial.C c * Polynomial.X) ≤ 1 + ‖c‖ := by
  have h : (1 : Polynomial ℂ) - Polynomial.C c * Polynomial.X =
      Polynomial.X ^ 0 + Polynomial.C (-c) * Polynomial.X ^ 1 := by
    simp [sub_eq_add_neg]
  rw [h]
  refine (polyL1_add_le _ _).trans ?_
  rw [polyL1_X_pow 0, polyL1_C_mul, polyL1_X_pow 1, norm_neg, mul_one]

/-- Telescoping polynomial quotient for `A(z) = prod_{j in S} (1 - z / z_j)`: constructs the exact
polynomial `divDiff S z w` with `(X - C w) * divDiff S z w = A(X) - C(A(w))`, degree `< |S|`, and
coefficient `ℓ^1`-norm at most `(|S| / R) * (1 + 1 / R)^(|S| - 1)` when `||w|| = R < ||z_j||`. -/
private noncomputable def prodQuot : List ℂ → ℂ → Polynomial ℂ
  | [], _ => 0
  | z₀ :: zs, w =>
    Polynomial.C (-z₀⁻¹) * (zs.map fun u => 1 - Polynomial.C u⁻¹ * Polynomial.X).prod +
      Polynomial.C (1 - w * z₀⁻¹) * prodQuot zs w

private lemma prodQuot_spec (L : List ℂ) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hL : ∀ u ∈ L, R < ‖u‖) {w : ℂ} (hw : ‖w‖ = R) :
    let A : Polynomial ℂ := (L.map fun u => 1 - Polynomial.C u⁻¹ * Polynomial.X).prod
    (Polynomial.X - Polynomial.C w) * prodQuot L w = A - Polynomial.C (A.eval w) ∧
      (∀ i ≥ L.length, (prodQuot L w).coeff i = 0) ∧
      polyL1 (prodQuot L w) ≤
        (L.length : ℝ) * R⁻¹ * (1 + R⁻¹) ^ (L.length - 1) := by
  induction L with
  | nil =>
    simp [prodQuot, polyL1]
  | cons z₀ zs ih =>
    have hz₀ : R < ‖z₀‖ := hL z₀ (List.mem_cons_self ..)
    have hzs : ∀ u ∈ zs, R < ‖u‖ := fun u hu => hL u (List.mem_cons_of_mem z₀ hu)
    obtain ⟨hid, hdeg, hl1⟩ := ih hzs
    let Azs : Polynomial ℂ := (zs.map fun u => 1 - Polynomial.C u⁻¹ * Polynomial.X).prod
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, prodQuot, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      change (Polynomial.X - Polynomial.C w) *
            (Polynomial.C (-z₀⁻¹) * Azs + Polynomial.C (1 - w * z₀⁻¹) * prodQuot zs w) =
          (1 - Polynomial.C z₀⁻¹ * Polynomial.X) * Azs -
            Polynomial.C ((1 - z₀⁻¹ * w) * Azs.eval w)
      have hstep : (Polynomial.X - Polynomial.C w) * Polynomial.C (1 - w * z₀⁻¹) * prodQuot zs w =
          Polynomial.C (1 - w * z₀⁻¹) * (Azs - Polynomial.C (Azs.eval w)) := by
        rw [mul_comm (Polynomial.X - Polynomial.C w), mul_assoc, hid]
      have hlin : (Polynomial.X - Polynomial.C w) * Polynomial.C (-z₀⁻¹) =
          (1 - Polynomial.C z₀⁻¹ * Polynomial.X) - Polynomial.C (1 - w * z₀⁻¹) := by
        simp only [map_neg, map_sub, map_one, map_mul]; ring
      calc (Polynomial.X - Polynomial.C w) *
              (Polynomial.C (-z₀⁻¹) * Azs + Polynomial.C (1 - w * z₀⁻¹) * prodQuot zs w)
          = ((Polynomial.X - Polynomial.C w) * Polynomial.C (-z₀⁻¹)) * Azs +
              (Polynomial.X - Polynomial.C w) * Polynomial.C (1 - w * z₀⁻¹) * prodQuot zs w := by
              ring
        _ = ((1 - Polynomial.C z₀⁻¹ * Polynomial.X) - Polynomial.C (1 - w * z₀⁻¹)) * Azs +
              Polynomial.C (1 - w * z₀⁻¹) * (Azs - Polynomial.C (Azs.eval w)) := by
              rw [hlin, hstep]
        _ = (1 - Polynomial.C z₀⁻¹ * Polynomial.X) * Azs -
              Polynomial.C ((1 - z₀⁻¹ * w) * Azs.eval w) := by
              simp only [map_mul, map_sub, map_one, mul_comm z₀⁻¹ w]; ring
    · intro i hi
      simp only [List.length_cons] at hi
      simp only [prodQuot, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hAzs_deg : ∀ L' : List ℂ, ∀ m > L'.length,
          ((L'.map fun u => (1 : Polynomial ℂ) - Polynomial.C u⁻¹ * Polynomial.X).prod).coeff m =
            0 := by
        intro L'
        induction L' with
        | nil =>
          intro m hm; simp [Polynomial.coeff_one, show m ≠ 0 by omega]
        | cons a as iha =>
          intro m hm
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          simp only [List.map_cons, List.prod_cons, sub_mul, one_mul, Polynomial.coeff_sub,
            mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
          rw [iha (j + 1) (by simp only [List.length_cons] at hm; omega),
            iha j (by simp only [List.length_cons] at hm; omega), mul_zero, sub_zero]
      change -z₀⁻¹ * Azs.coeff i + (1 - w * z₀⁻¹) * (prodQuot zs w).coeff i = 0
      rw [hAzs_deg zs i (by omega), hdeg i (by omega), mul_zero, mul_zero, add_zero]
    · have hAzs_l1 : ∀ L' : List ℂ, (∀ u ∈ L', R < ‖u‖) →
          polyL1 ((L'.map fun u => (1 : Polynomial ℂ) - Polynomial.C u⁻¹ * Polynomial.X).prod) ≤
            (1 + R⁻¹) ^ L'.length := by
        intro L' hL'
        induction L' with
        | nil => simp [polyL1_one]
        | cons a as iha =>
          have ha : R < ‖a‖ := hL' a (List.mem_cons_self ..)
          have hinv : ‖a⁻¹‖ ≤ R⁻¹ := by
            rw [norm_inv]; exact inv_anti₀ hR ha.le
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
          refine (polyL1_mul_le _ _).trans ?_
          have h1 : polyL1 (1 - Polynomial.C a⁻¹ * Polynomial.X) ≤ 1 + R⁻¹ :=
            (polyL1_one_sub_C_mul_X_le a⁻¹).trans (by linarith)
          have h2 := iha fun u hu => hL' u (List.mem_cons_of_mem a hu)
          rw [mul_comm ((1 + R⁻¹) ^ as.length)]
          exact mul_le_mul h1 h2 (polyL1_nonneg _) (by positivity)
      have hz₀_inv : ‖z₀⁻¹‖ ≤ R⁻¹ := by rw [norm_inv]; exact inv_anti₀ hR hz₀.le
      have hw_fac : ‖1 - w * z₀⁻¹‖ ≤ 1 + R⁻¹ := by
        have h1 : ‖1 - w * z₀⁻¹‖ ≤ 1 + ‖w‖ * ‖z₀⁻¹‖ := by
          simpa [norm_mul] using norm_sub_le (1 : ℂ) (w * z₀⁻¹)
        have h2 : ‖w‖ * ‖z₀⁻¹‖ ≤ 1 := by
          rw [hw]; exact (mul_le_mul_of_nonneg_left hz₀_inv hR.le).trans_eq (mul_inv_cancel₀ hR.ne')
        have h3 : 1 ≤ R⁻¹ := (one_le_inv₀ hR).mpr hR1
        linarith
      simp only [prodQuot, List.length_cons, Nat.add_sub_cancel]
      refine (polyL1_add_le _ _).trans ?_
      rw [polyL1_C_mul, polyL1_C_mul, norm_neg]
      have ht1 : ‖z₀⁻¹‖ * polyL1 Azs ≤ R⁻¹ * (1 + R⁻¹) ^ zs.length :=
        mul_le_mul hz₀_inv (hAzs_l1 zs hzs) (polyL1_nonneg _) (inv_pos.mpr hR).le
      have ht2 : ‖1 - w * z₀⁻¹‖ * polyL1 (prodQuot zs w) ≤
          (zs.length : ℝ) * R⁻¹ * (1 + R⁻¹) ^ zs.length := by
        rcases zs with _ | ⟨z₁, zs'⟩
        · simp [prodQuot, polyL1]
        · have hmul := mul_le_mul hw_fac hl1 (polyL1_nonneg _) (by positivity)
          simp only [List.length_cons, Nat.add_sub_cancel] at hmul ⊢
          calc ‖1 - w * z₀⁻¹‖ * polyL1 (prodQuot (z₁ :: zs') w)
              ≤ (1 + R⁻¹) * ((((zs'.length + 1 : ℕ) : ℝ) * R⁻¹) * (1 + R⁻¹) ^ zs'.length) := by
                  simpa [mul_assoc] using hmul
            _ = ((zs'.length + 1 : ℕ) : ℝ) * R⁻¹ * (1 + R⁻¹) ^ (zs'.length + 1) := by
                  rw [pow_succ]; ring
      push_cast
      linarith

/-- Discrete root-of-unity Cauchy residue lemma: if `||z|| > R > 0`, `m >= 1`, and every root `u`
in `L` satisfies `||u|| < R`, then averaging `w / ((z - w) * w^m * prod_{u in L} (w - u))` over
`w = R * exp(2 * pi * I * r / K)` converges as `K -> infinity` to
`1 / (z^m * prod_{u in L} (z - u))`. -/
private lemma inv_prod_power_series (L' : List ℂ) {R : ℝ} (hR : 0 < R)
    (hL' : ∀ u ∈ L', ‖u‖ < R) :
    ∃ c : ℕ → ℂ, Summable (fun d : ℕ => ‖c d‖ * R⁻¹ ^ d) ∧
      ∀ x : ℂ, R ≤ ‖x‖ →
        HasSum (fun d : ℕ => c d * x⁻¹ ^ (L'.length + d))
          (((L'.map fun u => Polynomial.X - Polynomial.C u).prod.eval x)⁻¹) := by
  induction L' with
  | nil =>
    refine ⟨fun d => if d = 0 then 1 else 0, ?_, fun x _ => ?_⟩
    · refine summable_of_ne_finset_zero (s := {0}) fun d hd => ?_
      have hd0 : d ≠ 0 := by simpa using hd
      simp [hd0]
    · simp only [List.map_nil, List.prod_nil, Polynomial.eval_one, inv_one, List.length_nil,
        zero_add]
      simpa using hasSum_single (f := fun d : ℕ => (if d = 0 then (1 : ℂ) else 0) * x⁻¹ ^ d) 0
        (fun d hd => by simp [hd])
  | cons u us ihu =>
    have hu : ‖u‖ < R := hL' u (List.mem_cons_self ..)
    obtain ⟨c, hcsum, hcx⟩ := ihu fun v hv => hL' v (List.mem_cons_of_mem u hv)
    let c' : ℕ → ℂ := fun d => ∑ p ∈ Finset.antidiagonal d, u ^ p.1 * c p.2
    have hgeomR : Summable (fun a : ℕ => ‖u ^ a‖ * R⁻¹ ^ a) := by
      have hlt : ‖u‖ * R⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hR]; exact hu
      exact (summable_geometric_of_lt_one (by positivity) hlt).congr fun a => by
        rw [norm_pow, mul_pow]
    have hcsum' : Summable (fun d : ℕ => ‖c' d‖ * R⁻¹ ^ d) := by
      have hdiag : Summable (fun d : ℕ =>
          ∑ p ∈ Finset.antidiagonal d, (‖u ^ p.1‖ * R⁻¹ ^ p.1) * (‖c p.2‖ * R⁻¹ ^ p.2)) := by
        have hpr := hgeomR.mul_of_nonneg hcsum (fun _ => by positivity) (fun _ => by positivity)
        let e : (Σ d : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal d}) ≃ ℕ × ℕ :=
          { toFun := fun x => x.2.1
            invFun := fun p => ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
            left_inv := fun ⟨d, ⟨p, hp⟩⟩ => by
              have hd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp; subst hd; rfl
            right_inv := fun _ => rfl }
        have hfib := (e.hasSum_iff.mpr hpr.hasSum).sigma fun d =>
          hasSum_fintype (fun q : {p : ℕ × ℕ // p ∈ Finset.antidiagonal d} =>
            (‖u ^ q.1.1‖ * R⁻¹ ^ q.1.1) * (‖c q.1.2‖ * R⁻¹ ^ q.1.2))
        exact hfib.summable.congr fun d =>
          Finset.sum_coe_sort (Finset.antidiagonal d)
            (fun p => (‖u ^ p.1‖ * R⁻¹ ^ p.1) * (‖c p.2‖ * R⁻¹ ^ p.2))
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun d => ?_) hdiag
      simp only [c']
      calc ‖∑ p ∈ Finset.antidiagonal d, u ^ p.1 * c p.2‖ * R⁻¹ ^ d
          ≤ (∑ p ∈ Finset.antidiagonal d, ‖u ^ p.1‖ * ‖c p.2‖) * R⁻¹ ^ d :=
              mul_le_mul_of_nonneg_right
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_mul _ _).le))
                (by positivity)
        _ = ∑ p ∈ Finset.antidiagonal d,
              (‖u ^ p.1‖ * R⁻¹ ^ p.1) * (‖c p.2‖ * R⁻¹ ^ p.2) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p hp => ?_
              have hpd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
              rw [← hpd, pow_add]; ring
    refine ⟨c', hcsum', fun x hx => ?_⟩
    have hxpos : 0 < ‖x‖ := hR.trans_le hx
    have hxne : x ≠ 0 := norm_ne_zero_iff.mp hxpos.ne'
    have hux : ‖u * x⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one hxpos]
      exact hu.trans_le hx
    have hg1 : HasSum (fun a : ℕ => u ^ a * x⁻¹ ^ a) ((1 - u * x⁻¹)⁻¹) :=
      (hasSum_geometric_of_norm_lt_one hux).congr_fun fun a => (mul_pow u x⁻¹ a).symm
    have hng1 : Summable (fun a : ℕ => ‖u ^ a * x⁻¹ ^ a‖) :=
      (summable_geometric_of_lt_one (norm_nonneg _) hux).congr fun a => by
        rw [← mul_pow, norm_pow]
    have hg2 : HasSum (fun b : ℕ => c b * x⁻¹ ^ b)
        (((us.map fun v => Polynomial.X - Polynomial.C v).prod.eval x)⁻¹ * x ^ us.length) := by
      have h := (hcx x hx).mul_right (x ^ us.length)
      refine h.congr_fun fun b => ?_
      rw [pow_add, mul_assoc, mul_comm (x⁻¹ ^ us.length), mul_assoc,
        inv_pow x us.length, inv_mul_cancel₀ (pow_ne_zero _ hxne), mul_one]
    have hng2 : Summable (fun b : ℕ => ‖c b * x⁻¹ ^ b‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_) hcsum
      rw [norm_mul, norm_pow, norm_inv]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ hR hx) b) (norm_nonneg _)
    have hcp := (hasSum_cauchy_antidiag hg1 hng1 hg2 hng2).mul_right (x⁻¹ ^ (us.length + 1))
    have hfn : (fun d : ℕ =>
          (∑ p ∈ Finset.antidiagonal d,
            (u ^ p.1 * x⁻¹ ^ p.1) * (c p.2 * x⁻¹ ^ p.2)) * x⁻¹ ^ (us.length + 1)) =
        fun d : ℕ => c' d * x⁻¹ ^ ((u :: us).length + d) := by
      ext d
      simp only [c', List.length_cons, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpd : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
      have hexp : p.1 + p.2 + (us.length + 1) = us.length + 1 + d := by omega
      calc u ^ p.1 * x⁻¹ ^ p.1 * (c p.2 * x⁻¹ ^ p.2) * x⁻¹ ^ (us.length + 1)
          = u ^ p.1 * c p.2 * (x⁻¹ ^ p.1 * x⁻¹ ^ p.2 * x⁻¹ ^ (us.length + 1)) := by ring
        _ = u ^ p.1 * c p.2 * x⁻¹ ^ (us.length + 1 + d) := by
              rw [← pow_add, ← pow_add, hexp]
    have hval : (1 - u * x⁻¹)⁻¹ *
          (((us.map fun v => Polynomial.X - Polynomial.C v).prod.eval x)⁻¹ *
            x ^ us.length) * x⁻¹ ^ (us.length + 1) =
        (((u :: us).map fun v => Polynomial.X - Polynomial.C v).prod.eval x)⁻¹ := by
      simp only [List.map_cons, List.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_inv]
      have h1 : (1 - u * x⁻¹)⁻¹ * x⁻¹ = (x - u)⁻¹ := by
        rw [← mul_inv]
        congr 1
        rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hxne, mul_one]
      have h2 : x ^ us.length * x⁻¹ ^ (us.length + 1) = x⁻¹ := by
        rw [pow_succ, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hxne), one_mul]
      calc (1 - u * x⁻¹)⁻¹ *
              (((us.map fun v => Polynomial.X - Polynomial.C v).prod.eval x)⁻¹ *
                x ^ us.length) * x⁻¹ ^ (us.length + 1)
          = (1 - u * x⁻¹)⁻¹ * (x ^ us.length * x⁻¹ ^ (us.length + 1)) *
              ((us.map fun v => Polynomial.X - Polynomial.C v).prod.eval x)⁻¹ := by ring
        _ = (x - u)⁻¹ * ((us.map fun v => Polynomial.X - Polynomial.C v).prod.eval x)⁻¹ := by
              rw [h2, h1]
    rwa [hfn, hval] at hcp
private lemma hasSum_prod_factor {f h : ℕ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hh : HasSum h b)
    (habs : Summable (fun p : ℕ × ℕ => ‖f p.1 * h p.2‖)) :
    HasSum (fun p : ℕ × ℕ => f p.1 * h p.2) (a * b) := by
  have hsc : Summable (fun p : ℕ × ℕ => f p.1 * h p.2) := habs.of_norm
  rw [hsc.hasSum_iff, hsc.tsum_prod' fun i => (hh.mul_left (f i)).summable]
  have hrow : (fun i : ℕ => ∑' j : ℕ, f i * h j) = fun i : ℕ => f i * b :=
    funext fun i => (hh.mul_left (f i)).tsum_eq
  rw [hrow]
  exact (hf.mul_right b).tsum_eq

private lemma discrete_cauchy_inv_B (L : List ℂ) {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (hL : ∀ u ∈ L, ‖u‖ < R) {z : ℂ} (hz : R < ‖z‖) :
    let B : Polynomial ℂ :=
      Polynomial.X ^ m * (L.map fun u => Polynomial.X - Polynomial.C u).prod
    Tendsto
      (fun K : ℕ =>
        if K = 0 then (0 : ℂ)
        else ((K : ℂ)⁻¹) * ∑ r : Fin K,
          let w : ℂ := (R : ℂ) * rootOfUnity K r
          w / ((z - w) * B.eval w))
      atTop (𝓝 ((B.eval z)⁻¹)) := by
  intro B
  have hzne : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  obtain ⟨c, hcsum, hcx⟩ := inv_prod_power_series L hR hL
  let D : ℕ := m + L.length
  have hD1 : 1 ≤ D := by omega
  have hBz : HasSum (fun b : ℕ => c b * z⁻¹ ^ (D + b)) ((B.eval z)⁻¹) := by
    have h := (hcx z hz.le).mul_right (z⁻¹ ^ m)
    simp only [B, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_inv]
    rw [mul_comm ((z ^ m)⁻¹), ← inv_pow]
    refine h.congr_fun fun b => ?_
    simp only [D, mul_assoc, ← pow_add]
    congr 2; omega
  let q : ℝ := R / ‖z‖
  have hq0 : 0 < q := div_pos hR (hR.trans hz)
  have hq1 : q < 1 := (div_lt_one (hR.trans hz)).mpr hz
  let g : ℕ × ℕ → ℂ := fun p =>
    z⁻¹ ^ (p.1 + 1) * c p.2 * (R : ℂ) ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
  have hg_norm : ∀ p : ℕ × ℕ,
      ‖g p‖ = R⁻¹ ^ D * (q ^ (p.1 + 1) * (‖c p.2‖ * R⁻¹ ^ p.2)) := by
    intro p
    simp only [g, norm_mul, norm_pow, norm_inv, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg hR.le, q, div_pow]
    have h1 : ((p.1 + 1 : ℤ) : ℤ) = ((p.1 + 1 : ℕ) : ℤ) := by push_cast; rfl
    have h2 : ((D + p.2 : ℤ) : ℤ) = ((D + p.2 : ℕ) : ℤ) := by push_cast; rfl
    rw [zpow_sub₀ hR.ne', ← Nat.cast_add_one, ← Nat.cast_add, zpow_natCast, zpow_natCast,
      inv_pow, inv_pow, inv_pow]
    rw [pow_add R D p.2]
    field_simp [hR.ne']
  have hsumm_g : Summable (fun p : ℕ × ℕ => ‖g p‖) := by
    have hga : Summable (fun a : ℕ => q ^ (a + 1)) :=
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hq0.le hq1)
    have hprod := (hga.mul_of_nonneg hcsum (fun _ => by positivity)
      (fun _ => by positivity)).mul_left (R⁻¹ ^ D)
    exact hprod.congr fun p => (hg_norm p).symm
  have hpoint : ∀ {K : ℕ} (hK : 1 ≤ K) (r : Fin K),
      let w : ℂ := (R : ℂ) * rootOfUnity K r
      let ζ : ℂ := rootOfUnity K r
      HasSum (fun p : ℕ × ℕ => g p * ζ ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)))
        (w / ((z - w) * B.eval w)) := by
    intro K hK r w ζ
    have hζ : ‖ζ‖ = 1 := norm_rootOfUnity (by omega) r
    have hζne : ζ ≠ 0 := fun h => by simp [h] at hζ
    have hw : ‖w‖ = R := by
      change ‖(R : ℂ) * ζ‖ = R
      rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have hwz : ‖w * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, hw, ← div_eq_mul_inv]; exact hq1
    have hs1 : HasSum (fun a : ℕ => z⁻¹ ^ (a + 1) * w ^ (a + 1)) (w / (z - w)) := by
      have h := (hasSum_geometric_of_norm_lt_one hwz).mul_left (w * z⁻¹)
      have hfn : (fun a : ℕ => w * z⁻¹ * (w * z⁻¹) ^ a) =
          fun a : ℕ => z⁻¹ ^ (a + 1) * w ^ (a + 1) := by
        ext a; rw [pow_succ, pow_succ, mul_pow]; ring
      have hval : w * z⁻¹ * (1 - w * z⁻¹)⁻¹ = w / (z - w) := by
        have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun hEq => by rw [hEq, hw] at hz; linarith
        have h1 : 1 - w * z⁻¹ ≠ 0 := fun h0 => hzw (by
          have := congr_arg (fun t : ℂ => t * z) (sub_eq_zero.mp h0)
          simp only [one_mul, mul_assoc, inv_mul_cancel₀ hzne, mul_one] at this
          exact sub_eq_zero.mpr this)
        field_simp [hzne, hzw, h1]
      rwa [hfn, hval] at h
    have hs2 : HasSum (fun b : ℕ => c b * w⁻¹ ^ (D + b)) ((B.eval w)⁻¹) := by
      have h := (hcx w hw.ge).mul_right (w⁻¹ ^ m)
      simp only [B, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_inv]
      rw [mul_comm ((w ^ m)⁻¹), ← inv_pow]
      refine h.congr_fun fun b => ?_
      simp only [D, mul_assoc, ← pow_add]; congr 2; omega
    have hwne : w ≠ 0 := mul_ne_zero hRc hζne
    have hfn_eq : ∀ p : ℕ × ℕ,
        g p * ζ ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) =
          (z⁻¹ ^ (p.1 + 1) * w ^ (p.1 + 1)) * (c p.2 * w⁻¹ ^ (D + p.2)) := by
      intro p
      have hw_zpow : ((R : ℂ) ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))) *
          (ζ ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))) = w ^ (p.1 + 1) * w⁻¹ ^ (D + p.2) := by
        rw [← mul_zpow, show (R : ℂ) * ζ = w from rfl, zpow_sub₀ hwne,
          ← Nat.cast_add_one, ← Nat.cast_add, zpow_natCast, zpow_natCast,
          div_eq_mul_inv, inv_pow]
      calc g p * ζ ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
          = z⁻¹ ^ (p.1 + 1) * c p.2 *
              ((R : ℂ) ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) *
                ζ ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))) := by dsimp only [g]; ring
        _ = (z⁻¹ ^ (p.1 + 1) * w ^ (p.1 + 1)) * (c p.2 * w⁻¹ ^ (D + p.2)) := by
              rw [hw_zpow]; ring
    have hsumm_p : Summable (fun p : ℕ × ℕ =>
        ‖(z⁻¹ ^ (p.1 + 1) * w ^ (p.1 + 1)) * (c p.2 * w⁻¹ ^ (D + p.2))‖) :=
      hsumm_g.congr fun p => by
        have h1 : ‖g p * ζ ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))‖ = ‖g p‖ := by
          rw [norm_mul, norm_zpow, hζ, one_zpow, mul_one]
        rw [← h1, hfn_eq p]
    have hval : (w / (z - w)) * (B.eval w)⁻¹ = w / ((z - w) * B.eval w) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    exact (hval ▸ hasSum_prod_factor hs1 hs2 hsumm_p).congr_fun fun p => hfn_eq p
  have horth_int : ∀ {K : ℕ} (hK : 1 ≤ K) (e : ℤ),
      ((K : ℂ)⁻¹) * (∑ r : Fin K, rootOfUnity K r ^ e) =
        if (K : ℤ) ∣ e then 1 else 0 := by
    intro K hK e
    have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases Int.eq_nat_or_neg e with ⟨k, rfl | rfl⟩
    · simp only [zpow_natCast, sum_rootOfUnity_pow hK k, Int.ofNat_dvd]
      split_ifs <;> simp [hKc]
    · have hconj : ∀ r : Fin K, rootOfUnity K r ^ (-(k : ℤ)) =
          starRingEnd ℂ (rootOfUnity K r ^ k) := by
        intro r
        have h1 : ‖rootOfUnity K r‖ = 1 := norm_rootOfUnity (by omega) r
        have hne : rootOfUnity K r ≠ 0 := fun h => by simp [h] at h1
        have hbar : (rootOfUnity K r)⁻¹ = starRingEnd ℂ (rootOfUnity K r) := by
          apply mul_left_cancel₀ hne
          rw [mul_inv_cancel₀ hne, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
        rw [zpow_neg, zpow_natCast, ← inv_pow, hbar, map_pow]
      simp_rw [hconj, ← map_sum, sum_rootOfUnity_pow hK k, dvd_neg, Int.ofNat_dvd]
      split_ifs <;> simp [hKc]
  have havg_eq : ∀ {K : ℕ} (hK : 1 ≤ K),
      ((K : ℂ)⁻¹) * (∑ r : Fin K,
          let w : ℂ := (R : ℂ) * rootOfUnity K r
          w / ((z - w) * B.eval w)) - (B.eval z)⁻¹ =
        ∑' p : ℕ × ℕ,
          if p.1 + 1 ≠ D + p.2 ∧ (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
          then g p else 0 := by
    intro K hK
    have hsK : HasSum
        (fun p : ℕ × ℕ => if (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) then g p else 0)
        (((K : ℂ)⁻¹) * ∑ r : Fin K,
          let w : ℂ := (R : ℂ) * rootOfUnity K r
          w / ((z - w) * B.eval w)) := by
      have h1 : HasSum
          (fun p : ℕ × ℕ => ∑ r : Fin K, g p * rootOfUnity K r ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)))
          (∑ r : Fin K, ((R : ℂ) * rootOfUnity K r) /
            ((z - (R : ℂ) * rootOfUnity K r) * B.eval ((R : ℂ) * rootOfUnity K r))) :=
        hasSum_sum fun r _ => hpoint hK r
      refine (h1.mul_left ((K : ℂ)⁻¹)).congr_fun fun p => ?_
      have hpull : (K : ℂ)⁻¹ *
            (∑ r : Fin K, g p * rootOfUnity K r ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))) =
          g p * ((K : ℂ)⁻¹ *
            ∑ r : Fin K, rootOfUnity K r ^ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))) := by
        rw [← Finset.mul_sum]; ring
      rw [hpull, horth_int hK]
      split_ifs <;> simp
    have hs0 : HasSum (fun p : ℕ × ℕ => if p.1 + 1 = D + p.2 then g p else 0)
        ((B.eval z)⁻¹) := by
      have hinj : Function.Injective (fun b : ℕ => (D + b - 1, b)) :=
        fun b₁ b₂ h => congr_arg Prod.snd h
      refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
      · intro p hp
        have hne : p.1 + 1 ≠ D + p.2 := fun hEq => hp ⟨p.2, by ext <;> dsimp; omega⟩
        simp [hne]
      · refine hBz.congr_fun fun b => ?_
        have hEq : D + b - 1 + 1 = D + b := by omega
        dsimp only [Function.comp_def, g]
        rw [if_pos hEq, hEq]
        have hsub : ((D + b - 1 : ℕ) : ℤ) + 1 - ((D + b : ℤ)) = 0 := by omega
        rw [hsub, zpow_zero, mul_one]
        ring
    refine (hsK.sub hs0).tsum_eq.symm.trans (tsum_congr fun p => ?_)
    by_cases hEq : p.1 + 1 = D + p.2
    · have hdvd : (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) := by
        have hzero : ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) = 0 := by omega
        simp [hzero]
      simp [hEq, hdvd]
    · by_cases hdvd : (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
      · simp [hEq, hdvd]
      · simp [hEq, hdvd]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp
    (tendsto_tsum_compl_atTop_zero (fun p : ℕ × ℕ => ‖g p‖))).2 ε hε)
  let K₀ : ℕ := S.sup (fun p : ℕ × ℕ => p.1 + 1 + D + p.2) + 1
  refine ⟨K₀, fun K hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  rw [if_neg (by omega : K ≠ 0), dist_eq_norm, havg_eq hK1]
  have hvanish : ∀ p ∈ S,
      (if p.1 + 1 ≠ D + p.2 ∧ (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
       then g p else 0) = 0 := by
    intro p hp
    split_ifs with hcond
    · exfalso
      rcases hcond with ⟨hne, hdvd⟩
      have hneZ : ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) ≠ 0 := by omega
      have hdvd_abs : (K : ℤ) ∣ |(p.1 + 1 : ℤ) - (D + p.2 : ℤ)| := by
        rcases le_or_gt 0 ((p.1 + 1 : ℤ) - (D + p.2 : ℤ)) with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rw [abs_of_neg h0]; exact hdvd.neg_right
      have hleZ : (K : ℤ) ≤ |(p.1 + 1 : ℤ) - (D + p.2 : ℤ)| :=
        Int.le_of_dvd (abs_pos.mpr hneZ) hdvd_abs
      have hsup : p.1 + 1 + D + p.2 ≤ S.sup (fun q : ℕ × ℕ => q.1 + 1 + D + q.2) :=
        Finset.le_sup (f := fun q : ℕ × ℕ => q.1 + 1 + D + q.2) hp
      have habs : |(p.1 + 1 : ℤ) - (D + p.2 : ℤ)| < (K : ℤ) := by
        rw [abs_lt]; omega
      linarith
    · rfl
  have hsum_sub : Summable (fun p : ℕ × ℕ =>
      ‖if p.1 + 1 ≠ D + p.2 ∧ (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
       then g p else 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun p => by split_ifs <;> simp) hsumm_g
  calc ‖∑' p : ℕ × ℕ,
          if p.1 + 1 ≠ D + p.2 ∧ (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
          then g p else 0‖
      ≤ ∑' p : ℕ × ℕ,
          ‖if p.1 + 1 ≠ D + p.2 ∧ (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
           then g p else 0‖ := norm_tsum_le_tsum_norm hsum_sub
    _ = ∑' p : {q : ℕ × ℕ // q ∉ S},
          ‖if p.1.1 + 1 ≠ D + p.1.2 ∧ (K : ℤ) ∣ ((p.1.1 + 1 : ℤ) - (D + p.1.2 : ℤ))
           then g p.1 else 0‖ := by
          symm
          exact tsum_subtype_eq_of_support_subset
            (f := fun p : ℕ × ℕ =>
              ‖if p.1 + 1 ≠ D + p.2 ∧ (K : ℤ) ∣ ((p.1 + 1 : ℤ) - (D + p.2 : ℤ))
               then g p else 0‖)
            (s := (↑S : Set (ℕ × ℕ))ᶜ) (fun p hp hpS => by
              simp only [Function.mem_support, ne_eq, norm_eq_zero] at hp
              exact hp (hvanish p hpS))
    _ ≤ ∑' p : {q : ℕ × ℕ // q ∉ S}, ‖g p.1‖ :=
          (hsum_sub.subtype _).tsum_le_tsum (fun p => by split_ifs <;> simp)
            (hsumm_g.subtype _)
    _ < ε := hS S Finset.Subset.rfl

/-- Self-contained Turan Second Main Theorem for arbitrary complex nodes (allowing repeated and
zero nodes): if `N >= 1`, `M >= 0`, `1 = ||z_0|| >= ||z_1|| >= ... >= ||z_{N - 1}||`, and
`b_0, ..., b_{N - 1}` are complex numbers with `min_{1 <= k <= N} ||sum_{j < k} b_j|| >= S_min`,
then some integer `ν in [M + 1, M + N]` satisfies
`||sum_{j < N} b_j * z_j^ν|| >= (4 / N) * (N / (8 * e * (M + 2 * N)))^N * S_min`. -/
theorem turan_second_main_theorem {N : ℕ} (hN : 1 ≤ N) (M : ℕ)
    (b z : Fin N → ℂ) (hz0 : ∀ i : Fin N, i.val = 0 → ‖z i‖ = 1)
    (hz_anti : Antitone (fun j : Fin N => ‖z j‖))
    {Smin : ℝ} (hS : ∀ k : Fin N, Smin ≤ ‖∑ j : Fin N, if j.val ≤ k.val then b j else 0‖) :
    ∃ ν ∈ Finset.Icc (M + 1) (M + N),
      (4 / (N : ℝ)) * ((N : ℝ) / (8 * Real.exp 1 * ((M + 2 * N : ℕ) : ℝ))) ^ N * Smin ≤
        ‖∑ j : Fin N, b j * z j ^ ν‖ := by
  have hNr : 0 < (N : ℝ) := by positivity
  have hMN : 0 < ((M + 2 * N : ℕ) : ℝ) := by positivity
  have hz_le1 : ∀ j : Fin N, ‖z j‖ ≤ 1 := fun j =>
    (hz_anti (show (⟨0, by omega⟩ : Fin N) ≤ j from Nat.zero_le _)).trans
      (hz0 ⟨0, by omega⟩ rfl).le
  let η : ℝ := (N : ℝ) / ((M + 2 * N : ℕ) : ℝ)
  have hη0 : 0 < η := div_pos hNr hMN
  have hη1 : η ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMN two_pos]; push_cast; linarith
  obtain ⟨R, hRmem, hcheb⟩ :=
    chebyshev_minimax_Icc hN (show 1 - η < 1 by linarith) (fun j => ‖z j‖)
  have hR0 : 0 < R := by linarith [hRmem.1]
  have hR1 : R ≤ 1 := hRmem.2
  have hprod_pos : 0 < 2 * (η / 4) ^ N := by positivity
  have hgap_ne : ∀ j : Fin N, ‖z j‖ ≠ R := by
    intro j hj
    have h0 : (∏ i : Fin N, |R - ‖z i‖|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    have hcb : 2 * (η / 4) ^ N ≤ ∏ i : Fin N, |R - ‖z i‖| := by
      simpa [show (1 : ℝ) - (1 - η) = η by ring] using hcheb
    linarith
  have hR_lt1 : R < 1 := lt_of_le_of_ne hR1 fun h =>
    hgap_ne ⟨0, by omega⟩ ((hz0 ⟨0, by omega⟩ rfl).trans h.symm)
  let above : Finset (Fin N) := Finset.univ.filter fun j => R < ‖z j‖
  let below : Finset (Fin N) := Finset.univ.filter fun j => ‖z j‖ < R
  have habove_ne : above.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hz0 ⟨0, by omega⟩ rfl]⟩⟩
  let kmax : Fin N := above.max' habove_ne
  have habove_iff : ∀ j : Fin N, j ∈ above ↔ j.val ≤ kmax.val := by
    intro j
    constructor
    · intro hj; exact Finset.le_max' above j hj
    · intro hj
      have hk : R < ‖z kmax‖ := (Finset.mem_filter.mp (Finset.max'_mem above habove_ne)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans_le (hz_anti hj)⟩
  have hbelow_iff : ∀ j : Fin N, j ∈ below ↔ ¬ j.val ≤ kmax.val := by
    intro j
    rw [← habove_iff]
    simp only [above, below, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 h2 => lt_irrefl R (h2.trans h1),
      fun h => lt_of_le_of_ne (not_lt.mp h) (hgap_ne j)⟩
  have hcard_sum : above.card + below.card = N := by
    have hdisj : Disjoint above below := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : above ∪ below = Finset.univ := by
      ext j
      simp only [above, below, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact (lt_or_gt_of_ne (hgap_ne j)).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
  let La : List ℂ := above.toList.map z
  let Lb : List ℂ := below.toList.map z
  have hLa_len : La.length = above.card := by simp [La]
  have hLb_len : Lb.length = below.card := by simp [Lb]
  have hLa_gt : ∀ u ∈ La, R < ‖u‖ := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
  have hLb_lt : ∀ u ∈ Lb, ‖u‖ < R := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
  let A : Polynomial ℂ := (La.map fun u => 1 - Polynomial.C u⁻¹ * Polynomial.X).prod
  let B : Polynomial ℂ :=
    Polynomial.X ^ (M + 1) * (Lb.map fun u => Polynomial.X - Polynomial.C u).prod
  have hA_prod : A = ∏ j ∈ above, (1 - Polynomial.C (z j)⁻¹ * Polynomial.X) := by
    simp only [A, La, List.map_map]
    exact above.prod_map_toList (fun j => 1 - Polynomial.C (z j)⁻¹ * Polynomial.X)
  have hB_prod : B = Polynomial.X ^ (M + 1) * ∏ j ∈ below, (Polynomial.X - Polynomial.C (z j)) := by
    dsimp only [B, Lb]
    congr 1
    rw [List.map_map]
    exact below.prod_map_toList (fun j => Polynomial.X - Polynomial.C (z j))
  have hA_zero : ∀ j ∈ above, A.eval (z j) = 0 := by
    intro j hj
    rw [hA_prod, Polynomial.eval_prod]
    refine Finset.prod_eq_zero hj ?_
    have hzne : z j ≠ 0 := fun h => by
      have := (Finset.mem_filter.mp hj).2; simp [h] at this; linarith
    simp [inv_mul_cancel₀ hzne]
  have hB_zero : ∀ j ∈ below, B.eval (z j) = 0 := by
    intro j hj
    rw [hB_prod, Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hj (by simp))
  have hAB_lower : ∀ w : ℂ, ‖w‖ = R →
      R ^ (M + 1) * (2 * (η / 4) ^ N) ≤ ‖A.eval w * B.eval w‖ := by
    intro w hw
    rw [norm_mul, hA_prod, hB_prod, Polynomial.eval_prod, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, norm_mul, norm_pow, hw,
      norm_prod, norm_prod]
    have hA_lb : (∏ j ∈ above, |R - ‖z j‖|) ≤
        ∏ j ∈ above, ‖(1 - Polynomial.C (z j)⁻¹ * Polynomial.X).eval w‖ := by
      refine finset_prod_le_prod above (fun _ _ => abs_nonneg _) fun j hj => ?_
      have hjR : R < ‖z j‖ := (Finset.mem_filter.mp hj).2
      have hj1 : ‖z j‖ ≤ 1 := hz_le1 j
      have hzne : z j ≠ 0 := fun h => by simp [h] at hjR; linarith
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      have h1 : 1 - ‖z j‖⁻¹ * R ≤ ‖(1 : ℂ) - (z j)⁻¹ * w‖ := by
        have h0 := norm_sub_norm_le (1 : ℂ) ((z j)⁻¹ * w)
        rw [norm_one, norm_mul, norm_inv, hw] at h0
        exact h0
      rw [abs_of_neg (by linarith), neg_sub]
      have h2 : ‖z j‖ - R ≤ 1 - ‖z j‖⁻¹ * R := by
        have h3 : (‖z j‖ - R) / ‖z j‖ = 1 - ‖z j‖⁻¹ * R := by
          field_simp [(hR0.trans hjR).ne']
        rw [← h3]
        exact le_div_self (by linarith) (hR0.trans hjR) hj1
      linarith
    have hB_lb : (∏ j ∈ below, |R - ‖z j‖|) ≤
        ∏ j ∈ below, ‖(Polynomial.X - Polynomial.C (z j)).eval w‖ := by
      refine finset_prod_le_prod below (fun _ _ => abs_nonneg _) fun j hj => ?_
      have hjR : ‖z j‖ < R := (Finset.mem_filter.mp hj).2
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [abs_of_pos (by linarith)]
      have := norm_sub_norm_le w (z j)
      rwa [hw] at this
    have hdisj : Disjoint above below := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : above ∪ below = Finset.univ := by
      ext j
      simp only [above, below, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact (lt_or_gt_of_ne (hgap_ne j)).symm
    have hprod_eq : (∏ j ∈ above, |R - ‖z j‖|) * (∏ j ∈ below, |R - ‖z j‖|) =
        ∏ j : Fin N, |R - ‖z j‖| := by
      rw [← Finset.prod_union hdisj, hunion]
    have hcb : 2 * (η / 4) ^ N ≤ ∏ j : Fin N, |R - ‖z j‖| := by
      simpa [show (1 : ℝ) - (1 - η) = η by ring] using hcheb
    calc R ^ (M + 1) * (2 * (η / 4) ^ N)
        ≤ R ^ (M + 1) * ((∏ j ∈ above, |R - ‖z j‖|) * (∏ j ∈ below, |R - ‖z j‖|)) :=
          mul_le_mul_of_nonneg_left (hcb.trans_eq hprod_eq.symm) (by positivity)
      _ = (∏ j ∈ above, |R - ‖z j‖|) * (R ^ (M + 1) * ∏ j ∈ below, |R - ‖z j‖|) := by ring
      _ ≤ (∏ j ∈ above, ‖(1 - Polynomial.C (z j)⁻¹ * Polynomial.X).eval w‖) *
            (R ^ (M + 1) * ∏ j ∈ below, ‖(Polynomial.X - Polynomial.C (z j)).eval w‖) :=
          mul_le_mul hA_lb (mul_le_mul_of_nonneg_left hB_lb (by positivity))
            (by positivity) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = _ := by rfl
  have hB_l1 : polyL1 B ≤ (1 + R) ^ below.card := by
    rw [hB_prod]
    refine (polyL1_mul_le _ _).trans ?_
    rw [polyL1_X_pow, one_mul]
    refine (polyL1_prod_le below _).trans ?_
    calc (∏ j ∈ below, polyL1 (Polynomial.X - Polynomial.C (z j)))
        ≤ ∏ _j ∈ below, (1 + R) :=
          finset_prod_le_prod below (fun _ _ => polyL1_nonneg _) fun j hj =>
            (polyL1_X_sub_C_le _).trans (by linarith [(Finset.mem_filter.mp hj).2])
      _ = (1 + R) ^ below.card := by simp
  let Lbound : ℝ := (N : ℝ) / 4 * (8 * Real.exp 1 * ((M + 2 * N : ℕ) : ℝ) / (N : ℝ)) ^ N
  have hLbound_pos : 0 < Lbound := by positivity
  have hcoeff_bound : (above.card : ℝ) * (1 + R) ^ (N - 1) /
      (R ^ (M + above.card) * (2 * (η / 4) ^ N)) ≤ Lbound := by
    have hk1 : 1 ≤ above.card := Finset.card_pos.mpr habove_ne
    have hkN : above.card ≤ N := by omega
    have hnum1 : (1 + R) ^ (N - 1) ≤ (2 : ℝ) ^ (N - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) (N - 1)
    have hRpow : (1 - η) ^ (M + N) ≤ R ^ (M + above.card) :=
      (pow_le_pow_of_le_one (by linarith) hR1 (by omega)).trans'
        (pow_le_pow_left₀ (by linarith) hRmem.1 (M + N))
    have hexpN : ((1 - η) ^ (M + N))⁻¹ ≤ Real.exp 1 ^ N := by
      have h1η : (1 - η)⁻¹ = 1 + (N : ℝ) / ((M + N : ℕ) : ℝ) := by
        have hMN1 : (0 : ℝ) < ((M + N : ℕ) : ℝ) := by positivity
        have hsub : 1 - η = ((M + N : ℕ) : ℝ) / ((M + 2 * N : ℕ) : ℝ) := by
          simp only [η]; field_simp [hMN.ne']; push_cast; ring
        rw [hsub, inv_div]
        field_simp [hMN1.ne']
        push_cast; ring
      rw [← inv_pow, h1η, ← Real.exp_nat_mul]
      have h1 : 1 + (N : ℝ) / ((M + N : ℕ) : ℝ) ≤
          Real.exp ((N : ℝ) / ((M + N : ℕ) : ℝ)) := by
        linarith [Real.add_one_le_exp ((N : ℝ) / ((M + N : ℕ) : ℝ))]
      calc (1 + (N : ℝ) / ((M + N : ℕ) : ℝ)) ^ (M + N)
          ≤ Real.exp ((N : ℝ) / ((M + N : ℕ) : ℝ)) ^ (M + N) :=
            pow_le_pow_left₀ (by positivity) h1 (M + N)
        _ = Real.exp ((N : ℝ) * 1) := by
            rw [← Real.exp_nat_mul]
            congr 1
            have hMN1 : ((M + N : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hMN1]
    have h8 : (2 : ℝ) ^ (N - 1) / (2 * (η / 4) ^ N) =
        (1 / 4) * (8 * ((M + 2 * N : ℕ) : ℝ) / (N : ℝ)) ^ N := by
      obtain ⟨d, rfl⟩ : ∃ d, N = d + 1 := ⟨N - 1, by omega⟩
      have hηinv : (η / 4)⁻¹ = 4 * ((M + 2 * (d + 1) : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) := by
        simp only [η]; field_simp [hNr.ne', hMN.ne']
      rw [Nat.add_sub_cancel, div_eq_mul_inv, mul_inv, ← inv_pow, hηinv]
      have h8pow : (8 * ((M + 2 * (d + 1) : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) =
          (2 : ℝ) ^ (d + 1) *
            (4 * ((M + 2 * (d + 1) : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) ^ (d + 1) := by
        rw [← mul_pow]; congr 1; ring
      rw [h8pow, pow_succ (2 : ℝ) d]
      ring
    calc (above.card : ℝ) * (1 + R) ^ (N - 1) / (R ^ (M + above.card) * (2 * (η / 4) ^ N))
        ≤ (N : ℝ) * (2 : ℝ) ^ (N - 1) / ((1 - η) ^ (M + N) * (2 * (η / 4) ^ N)) := by
          refine div_le_div₀ (by positivity)
            (mul_le_mul (by exact_mod_cast hkN) hnum1 (by positivity) hNr.le)
            (mul_pos (pow_pos (by linarith : 0 < 1 - η) _) hprod_pos)
            (mul_le_mul_of_nonneg_right hRpow hprod_pos.le)
      _ = (N : ℝ) * ((2 : ℝ) ^ (N - 1) / (2 * (η / 4) ^ N)) * ((1 - η) ^ (M + N))⁻¹ := by
          ring
      _ ≤ (N : ℝ) * ((1 / 4) * (8 * ((M + 2 * N : ℕ) : ℝ) / (N : ℝ)) ^ N) *
            Real.exp 1 ^ N := by
          rw [h8]
          exact mul_le_mul_of_nonneg_left hexpN (by positivity)
      _ = Lbound := by
          simp only [Lbound]
          have hpow_eq : (8 * ((M + 2 * N : ℕ) : ℝ) / (N : ℝ)) ^ N * Real.exp 1 ^ N =
              (8 * Real.exp 1 * ((M + 2 * N : ℕ) : ℝ) / (N : ℝ)) ^ N := by
            rw [← mul_pow]; congr 1; ring
          rw [← hpow_eq]; ring
  have hIcc_ne : (Finset.Icc (M + 1) (M + N)).Nonempty :=
    Finset.nonempty_Icc.mpr (by omega)
  let Smax : ℝ := (Finset.Icc (M + 1) (M + N)).sup' hIcc_ne
    (fun ν => ‖∑ j : Fin N, b j * z j ^ ν‖)
  have hSmax_ge : ∀ ν ∈ Finset.Icc (M + 1) (M + N), ‖∑ j : Fin N, b j * z j ^ ν‖ ≤ Smax :=
    fun ν hν => Finset.le_sup' (fun ν => ‖∑ j : Fin N, b j * z j ^ ν‖) hν
  have hSmax_nn : 0 ≤ Smax :=
    (norm_nonneg _).trans (hSmax_ge (M + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
  let FK : ℕ → Polynomial ℂ := fun K =>
    if K = 0 then 0
    else B * (Polynomial.C ((K : ℂ)⁻¹) * ∑ r : Fin K,
      let w : ℂ := (R : ℂ) * rootOfUnity K r
      Polynomial.C (-w / (A.eval w * B.eval w)) * prodQuot La w)
  have hFK_bound : ∀ {K : ℕ}, 1 ≤ K →
      ‖∑ j : Fin N, b j * (FK K).eval (z j)‖ ≤ Lbound * Smax := by
    intro K hK
    have hK0 : K ≠ 0 := by omega
    have hFK_supp : ∀ ν : ℕ, ν ∉ Finset.Icc (M + 1) (M + N) → (FK K).coeff ν = 0 := by
      intro ν hν
      rw [Finset.mem_Icc, not_and_or] at hν
      simp only [FK, if_neg hK0]
      let QK : Polynomial ℂ := Polynomial.C ((K : ℂ)⁻¹) * ∑ r : Fin K,
        let w : ℂ := (R : ℂ) * rootOfUnity K r
        Polynomial.C (-w / (A.eval w * B.eval w)) * prodQuot La w
      change (B * QK).coeff ν = 0
      have hQ_hi : ∀ i ≥ above.card, QK.coeff i = 0 := by
        intro i hi
        simp only [QK, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_zero fun r _ => ?_, mul_zero]
        have hw : ‖(R : ℂ) * rootOfUnity K r‖ = R := by
          rw [norm_mul, norm_rootOfUnity (by omega) r, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hR0.le]
        rw [(prodQuot_spec La hR0 hR1 hLa_gt hw).2.1 i (by rwa [hLa_len]), mul_zero]
      have hB_lo : ∀ i < M + 1, B.coeff i = 0 := by
        intro i hi
        simp only [B, Polynomial.coeff_X_pow_mul']
        exact if_neg (by omega)
      have hB_hi : ∀ i > M + 1 + below.card, B.coeff i = 0 := by
        intro i hi
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        rw [hB_prod]
        have hdeg1 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial ℂ) ^ (M + 1))
          (q := ∏ j ∈ below, (Polynomial.X - Polynomial.C (z j)))
        have hdeg2 : (∏ j ∈ below, (Polynomial.X - Polynomial.C (z j))).natDegree = below.card := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (z j)]
          simp
        rw [Polynomial.natDegree_X_pow, hdeg2] at hdeg1
        omega
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpd : p.1 + p.2 = ν := Finset.mem_antidiagonal.mp hp
      rcases hν with hlo | hhi
      · rw [hB_lo p.1 (by omega), zero_mul]
      · by_cases hp2 : p.2 ≥ above.card
        · rw [hQ_hi p.2 hp2, mul_zero]
        · rw [hB_hi p.1 (by omega), zero_mul]
    have hFK_l1 : polyL1 (FK K) ≤ Lbound := by
      simp only [FK, if_neg hK0]
      refine (polyL1_mul_le _ _).trans ?_
      rw [polyL1_C_mul, norm_inv, Complex.norm_natCast]
      have hsum_q : polyL1 (∑ r : Fin K,
            Polynomial.C (-((R : ℂ) * rootOfUnity K r) /
              (A.eval ((R : ℂ) * rootOfUnity K r) * B.eval ((R : ℂ) * rootOfUnity K r))) *
              prodQuot La ((R : ℂ) * rootOfUnity K r)) ≤
          (K : ℝ) * ((above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
            (R ^ (M + 1) * (2 * (η / 4) ^ N))) := by
        refine (polyL1_sum_le _ _).trans ?_
        calc (∑ r : Fin K, polyL1 _)
            ≤ ∑ _r : Fin K, ((above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
                (R ^ (M + 1) * (2 * (η / 4) ^ N))) := by
              refine Finset.sum_le_sum fun r _ => ?_
              let w : ℂ := (R : ℂ) * rootOfUnity K r
              have hw : ‖w‖ = R := by
                simp only [w, norm_mul, norm_rootOfUnity (by omega) r, mul_one,
                  Complex.norm_real, Real.norm_of_nonneg hR0.le]
              rw [polyL1_C_mul, norm_div, norm_neg, hw]
              have hq_l1 := (prodQuot_spec La hR0 hR1 hLa_gt hw).2.2
              rw [hLa_len] at hq_l1
              have hden := hAB_lower w hw
              have h1 : R / ‖A.eval w * B.eval w‖ ≤ R / (R ^ (M + 1) * (2 * (η / 4) ^ N)) :=
                div_le_div_of_nonneg_left hR0.le (by positivity) hden
              have h2 := mul_le_mul h1 hq_l1 (polyL1_nonneg _)
                (by positivity)
              refine h2.trans_eq ?_
              field_simp [hR0.ne']
          _ = (K : ℝ) * ((above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
                (R ^ (M + 1) * (2 * (η / 4) ^ N))) := by simp
      have hKcancel : (K : ℝ)⁻¹ *
            ((K : ℝ) * ((above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
              (R ^ (M + 1) * (2 * (η / 4) ^ N)))) =
          (above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
            (R ^ (M + 1) * (2 * (η / 4) ^ N)) :=
        inv_mul_cancel_left₀ (by positivity) _
      have halg : (1 + R) ^ below.card *
            ((above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
              (R ^ (M + 1) * (2 * (η / 4) ^ N))) =
          (above.card : ℝ) * (1 + R) ^ (N - 1) /
            (R ^ (M + above.card) * (2 * (η / 4) ^ N)) := by
        have hk1 : 1 ≤ above.card := Finset.card_pos.mpr habove_ne
        have h1Rinv : (1 + R⁻¹) ^ (above.card - 1) =
            (1 + R) ^ (above.card - 1) / R ^ (above.card - 1) := by
          rw [← div_pow]; congr 1; field_simp [hR0.ne']; ring
        have hexp1 : below.card + (above.card - 1) = N - 1 := by omega
        have hexp2 : (M + 1) + (above.card - 1) = M + above.card := by omega
        rw [h1Rinv]
        have hnum : (1 + R) ^ below.card * (1 + R) ^ (above.card - 1) = (1 + R) ^ (N - 1) := by
          rw [← pow_add, hexp1]
        have hden : R ^ (M + 1) * R ^ (above.card - 1) = R ^ (M + above.card) := by
          rw [← pow_add, hexp2]
        calc (1 + R) ^ below.card *
                ((above.card : ℝ) * ((1 + R) ^ (above.card - 1) / R ^ (above.card - 1)) /
                  (R ^ (M + 1) * (2 * (η / 4) ^ N)))
            = (above.card : ℝ) * ((1 + R) ^ below.card * (1 + R) ^ (above.card - 1)) /
                ((R ^ (M + 1) * R ^ (above.card - 1)) * (2 * (η / 4) ^ N)) := by ring
          _ = (above.card : ℝ) * (1 + R) ^ (N - 1) /
                (R ^ (M + above.card) * (2 * (η / 4) ^ N)) := by rw [hnum, hden]
      calc polyL1 B * ((K : ℝ)⁻¹ * polyL1 _)
          ≤ (1 + R) ^ below.card *
              ((above.card : ℝ) * (1 + R⁻¹) ^ (above.card - 1) /
                (R ^ (M + 1) * (2 * (η / 4) ^ N))) := by
              refine mul_le_mul hB_l1 ?_
                (mul_nonneg (by positivity) (polyL1_nonneg _)) (by positivity)
              exact (mul_le_mul_of_nonneg_left hsum_q (by positivity)).trans_eq hKcancel
        _ ≤ Lbound := halg.le.trans hcoeff_bound
    have hexpand : (∑ j : Fin N, b j * (FK K).eval (z j)) =
        ∑ ν ∈ Finset.Icc (M + 1) (M + N), (FK K).coeff ν * ∑ j : Fin N, b j * z j ^ ν := by
      have heval : ∀ j : Fin N, (FK K).eval (z j) =
          ∑ ν ∈ Finset.Icc (M + 1) (M + N), (FK K).coeff ν * z j ^ ν := by
        intro j
        rw [Polynomial.eval_eq_sum]
        unfold Polynomial.sum
        refine Finset.sum_subset (fun ν hν => ?_) (fun ν _ hnot => ?_)
        · by_contra h; exact (Polynomial.mem_support_iff.mp hν) (hFK_supp ν h)
        · dsimp only; rw [Polynomial.notMem_support_iff.mp hnot, zero_mul]
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexpand]
    calc ‖∑ ν ∈ Finset.Icc (M + 1) (M + N), (FK K).coeff ν * ∑ j : Fin N, b j * z j ^ ν‖
        ≤ ∑ ν ∈ Finset.Icc (M + 1) (M + N),
            ‖(FK K).coeff ν‖ * ‖∑ j : Fin N, b j * z j ^ ν‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ => (norm_mul _ _).le)
      _ ≤ (∑ ν ∈ Finset.Icc (M + 1) (M + N), ‖(FK K).coeff ν‖) * Smax := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun ν hν =>
            mul_le_mul_of_nonneg_left (hSmax_ge ν hν) (norm_nonneg _)
      _ ≤ polyL1 (FK K) * Smax := by
          refine mul_le_mul_of_nonneg_right ?_ hSmax_nn
          have hsub_l1 : polyL1 (FK K) = ∑ ν ∈ Finset.Icc (M + 1) (M + N), ‖(FK K).coeff ν‖ := by
            unfold polyL1
            refine Finset.sum_subset (fun ν hν => ?_) (fun ν _ hnot => ?_)
            · by_contra h; exact (Polynomial.mem_support_iff.mp hν) (hFK_supp ν h)
            · rw [Polynomial.notMem_support_iff.mp hnot, norm_zero]
          exact hsub_l1.symm.le
      _ ≤ Lbound * Smax := mul_le_mul_of_nonneg_right hFK_l1 hSmax_nn
  have hFK_tend : ∀ j : Fin N,
      Tendsto (fun K : ℕ => (FK K).eval (z j)) atTop
        (𝓝 (if j.val ≤ kmax.val then (1 : ℂ) else 0)) := by
    intro j
    by_cases hj : j.val ≤ kmax.val
    · rw [if_pos hj]
      have hja : j ∈ above := (habove_iff j).mpr hj
      have hjR : R < ‖z j‖ := (Finset.mem_filter.mp hja).2
      have hBz_ne : B.eval (z j) ≠ 0 := by
        rw [hB_prod, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_prod]
        refine mul_ne_zero (pow_ne_zero _ fun h => by simp [h] at hjR; linarith) ?_
        rw [Finset.prod_ne_zero_iff]
        intro i hi
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr fun hEq => by
          have := (Finset.mem_filter.mp hi).2; rw [← hEq] at this; linarith
      have hcauchy := (discrete_cauchy_inv_B Lb (m := M + 1) (by omega) hR0 hLb_lt hjR).const_mul
        (B.eval (z j))
      rw [mul_inv_cancel₀ hBz_ne] at hcauchy
      refine hcauchy.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hK0 : K ≠ 0 := by omega
      simp only [FK, if_neg hK0, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finsetSum]
      congr 2
      refine Finset.sum_congr rfl fun r _ => ?_
      let w : ℂ := (R : ℂ) * rootOfUnity K r
      have hw : ‖w‖ = R := by
        simp only [w, norm_mul, norm_rootOfUnity (by omega) r, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hR0.le]
      have hq_id := congr_arg (Polynomial.eval (z j)) (prodQuot_spec La hR0 hR1 hLa_gt hw).1
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hq_id
      have hAzj : A.eval (z j) = 0 := hA_zero j hja
      have hzw : z j - w ≠ 0 := sub_ne_zero.mpr fun hEq => by rw [hEq, hw] at hjR; linarith
      have hABw : A.eval w * B.eval w ≠ 0 := norm_ne_zero_iff.mp
        (lt_of_lt_of_le (by positivity) (hAB_lower w hw)).ne'
      have hAw : A.eval w ≠ 0 := left_ne_zero_of_mul hABw
      have hBw : B.eval w ≠ 0 := right_ne_zero_of_mul hABw
      have hq_val : (prodQuot La w).eval (z j) = -A.eval w / (z j - w) := by
        rw [eq_div_iff hzw, mul_comm]
        change (z j - w) * (prodQuot La w).eval (z j) = -A.eval w
        rw [hq_id, hAzj, zero_sub]
      rw [← Polynomial.eval_mul]
      change w / ((z j - w) * B.eval w) = (-w / (A.eval w * B.eval w)) * (prodQuot La w).eval (z j)
      rw [hq_val]
      field_simp [hzw, hAw, hBw]
    · rw [if_neg hj]
      have hjb : j ∈ below := (hbelow_iff j).mpr hj
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      simp only [FK, if_neg (show K ≠ 0 by omega), Polynomial.eval_mul, hB_zero j hjb, zero_mul]
  have hsum_tend : Tendsto (fun K : ℕ => ‖∑ j : Fin N, b j * (FK K).eval (z j)‖) atTop
      (𝓝 ‖∑ j : Fin N, if j.val ≤ kmax.val then b j else 0‖) := by
    refine Filter.Tendsto.norm ?_
    have h := tendsto_finsetSum Finset.univ fun j _ => (hFK_tend j).const_mul (b j)
    have hlim : (∑ j : Fin N, b j * (if j.val ≤ kmax.val then (1 : ℂ) else 0)) =
        ∑ j : Fin N, if j.val ≤ kmax.val then b j else 0 :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rwa [hlim] at h
  have hlim_le : ‖∑ j : Fin N, if j.val ≤ kmax.val then b j else 0‖ ≤ Lbound * Smax :=
    le_of_tendsto hsum_tend (by
      filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      exact hFK_bound hK)
  have hSmin_le : Smin ≤ Lbound * Smax := (hS kmax).trans hlim_le
  obtain ⟨ν, hν, hνeq⟩ := Finset.exists_mem_eq_sup' hIcc_ne
    (fun ν => ‖∑ j : Fin N, b j * z j ^ ν‖)
  refine ⟨ν, hν, ?_⟩
  rw [← hνeq]
  have hinv_eq : (4 / (N : ℝ)) *
      ((N : ℝ) / (8 * Real.exp 1 * ((M + 2 * N : ℕ) : ℝ))) ^ N = Lbound⁻¹ := by
    simp only [Lbound, mul_inv, ← inv_pow, inv_div]
  rw [hinv_eq, inv_mul_le_iff₀ hLbound_pos]
  exact hSmin_le

private lemma nat_le_two_mul_five_div_four_pow (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ≤ 2 * (5 / 4 : ℝ) ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have ihm : ((k + 4 : ℕ) : ℝ) ≤ 2 * (5 / 4 : ℝ) ^ (k + 4) := ih (by omega)
      have hstep : ((k + 4 + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * ((k + 4 : ℕ) : ℝ) := by
        push_cast; linarith
      calc ((k + 4 + 1 : ℕ) : ℝ)
          ≤ (5 / 4 : ℝ) * ((k + 4 : ℕ) : ℝ) := hstep
        _ ≤ (5 / 4 : ℝ) * (2 * (5 / 4 : ℝ) ^ (k + 4)) := by linarith
        _ = 2 * (5 / 4 : ℝ) ^ (k + 4 + 1) := by rw [pow_succ]; ring

/-- Uniform-in-`u` exponential lower bound on `c(θ, u, n)` for all `θ in (0, 1)`, `u > 0`, and
`n >= 1`, deduced directly from the self-contained Turan Second Main Theorem by arithmetic
progression sampling on `[θ * u, u]` and positivity of `Re(1 / lam_j)`. -/
theorem turanConst_uniform_lower {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 1 ≤ n) :
    (4 / (n : ℝ)) * ((1 - θ) / (8 * Real.exp 1 * (2 - θ))) ^ n ≤ turanConst θ u n ∧
      2 * ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n ≤ turanConst θ u n := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h2θ : 0 < 2 - θ := by linarith
  have hnr : 0 < (n : ℝ) := by positivity
  have hfirst : (4 / (n : ℝ)) * ((1 - θ) / (8 * Real.exp 1 * (2 - θ))) ^ n ≤
      turanConst θ u n := by
    rw [le_turanConst_iff hθ₁.le hu.le]
    intro lam hlam
    let δ : ℝ := (1 - θ) * u / (n : ℝ)
    have hδ : 0 < δ := div_pos (mul_pos h1θ hu) hnr
    let M : ℕ := Nat.floor (θ * (n : ℝ) / (1 - θ))
    let z0 : Fin n → ℂ := fun j => Complex.exp ((lam j - 1) * (δ : ℂ))
    let b0 : Fin n → ℂ := fun j => (lam j)⁻¹
    let rkey : Fin n → ℝ := fun j => if j.val = 0 then 2 else ‖z0 j‖
    have hsort : ∃ σ : Fin n ≃ Fin n, Antitone (rkey ∘ σ) := by
      have hgen : ∀ (k : ℕ) (f : Fin k → ℝ), ∃ τ : Fin k ≃ Fin k, Antitone (f ∘ τ) := by
        intro k
        induction k with
        | zero => intro f; exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
        | succ m ih =>
          intro f
          obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
          let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
          obtain ⟨τ', hτ'⟩ := ih (fun j : Fin m => f (sw j.succ))
          let lift : Fin (m + 1) ≃ Fin (m + 1) :=
            { toFun := Fin.cases 0 (fun j => (τ' j).succ)
              invFun := Fin.cases 0 (fun j => (τ'.symm j).succ)
              left_inv := fun i => Fin.cases rfl (fun j => by simp) i
              right_inv := fun i => Fin.cases rfl (fun j => by simp) i }
          refine ⟨lift.trans sw, fun a b hab => ?_⟩
          revert hab
          refine Fin.cases ?_ (fun a' => Fin.cases ?_ (fun b' => ?_) b) a
          · intro _; simpa [lift, sw] using hi₀ (sw (lift b)) (Finset.mem_univ _)
          · intro hab; exact absurd hab (not_le_of_gt (Fin.succ_pos a'))
          · intro hab
            have hle : a' ≤ b' := Fin.succ_le_succ_iff.mp hab
            simpa [lift] using hτ' hle
      exact hgen n rkey
    obtain ⟨σ, hσ_anti⟩ := hsort
    let z : Fin n → ℂ := z0 ∘ σ
    let b : Fin n → ℂ := b0 ∘ σ
    have hz0_norm_le : ∀ j : Fin n, ‖z0 j‖ ≤ 1 := by
      intro j
      simp only [z0, Complex.norm_exp, Real.exp_le_one_iff, Complex.mul_re, Complex.sub_re,
        Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hlam.2 j).2) hδ.le
    have hσ0 : (σ ⟨0, by omega⟩).val = 0 := by
      by_contra hne
      let i0 : Fin n := σ.symm ⟨0, by omega⟩
      have hi0 : σ i0 = ⟨0, by omega⟩ := σ.apply_symm_apply _
      have h1 : rkey (σ i0) = 2 := by simp [rkey, hi0]
      have h2 : rkey (σ ⟨0, by omega⟩) ≤ 1 := by
        simp only [rkey, if_neg hne]; exact hz0_norm_le _
      have hmono' : rkey (σ i0) ≤ rkey (σ ⟨0, by omega⟩) :=
        hσ_anti (show (⟨0, by omega⟩ : Fin n) ≤ i0 from Nat.zero_le _)
      linarith
    have hz_zero : ∀ i : Fin n, i.val = 0 → ‖z i‖ = 1 := by
      intro i hi
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi_eq]
      simp only [z, Function.comp_def, z0, hlam.1 _ hσ0, sub_self, zero_mul, Complex.exp_zero,
        norm_one]
    have hz_anti : Antitone (fun j : Fin n => ‖z j‖) := by
      intro i j hij
      by_cases hi0 : i.val = 0
      · dsimp only; rw [hz_zero i hi0]; exact hz0_norm_le (σ j)
      · have hj0 : j.val ≠ 0 := by omega
        have hσi : (σ i).val ≠ 0 := fun h => hi0 (by
          have : σ i = σ ⟨0, by omega⟩ := Fin.ext (h.trans hσ0.symm)
          exact congr_arg Fin.val (σ.injective this))
        have hσj : (σ j).val ≠ 0 := fun h => hj0 (by
          have : σ j = σ ⟨0, by omega⟩ := Fin.ext (h.trans hσ0.symm)
          exact congr_arg Fin.val (σ.injective this))
        have hmono : rkey (σ j) ≤ rkey (σ i) := hσ_anti hij
        simpa only [rkey, if_neg hσi, if_neg hσj, z, Function.comp_def] using hmono
    have hS1 : ∀ k : Fin n, (1 : ℝ) ≤ ‖∑ j : Fin n, if j.val ≤ k.val then b j else 0‖ := by
      intro k
      have hre_ge : 1 ≤ (∑ j : Fin n, if j.val ≤ k.val then b j else 0).re := by
        rw [Complex.re_sum]
        let i0 : Fin n := ⟨0, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hlead : (if i0.val ≤ k.val then b i0 else 0).re = 1 := by
          simp [i0, b, b0, hlam.1 _ hσ0]
        have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i0, (if j.val ≤ k.val then b j else 0).re := by
          refine Finset.sum_nonneg fun j _ => ?_
          split_ifs
          · exact (hlam.inv_re_pos (σ j)).le
          · simp
        linarith
      exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    obtain ⟨ν, hν, hturan⟩ := turan_second_main_theorem hn M b z hz_zero hz_anti hS1
    rw [mul_one] at hturan
    rw [Finset.mem_Icc] at hν
    let ℓ : ℝ := (ν : ℝ) * δ
    have hℓ_mem : ℓ ∈ Set.Icc (θ * u) u := by
      have hM_lt : θ * (n : ℝ) / (1 - θ) < ((M + 1 : ℕ) : ℝ) := by
        simpa [M] using Nat.lt_floor_add_one (θ * (n : ℝ) / (1 - θ))
      have hM_le : (M : ℝ) ≤ θ * (n : ℝ) / (1 - θ) :=
        Nat.floor_le (div_nonneg (mul_nonneg hθ₀.le hnr.le) h1θ.le)
      refine ⟨?_, ?_⟩
      · have hνge : ((M + 1 : ℕ) : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν.1
        have h1 : θ * (n : ℝ) / (1 - θ) * δ < (ν : ℝ) * δ :=
          mul_lt_mul_of_pos_right (hM_lt.trans_le hνge) hδ
        have h2 : θ * (n : ℝ) / (1 - θ) * δ = θ * u := by
          simp only [δ]; field_simp [h1θ.ne', hnr.ne']
        exact (h2 ▸ h1).le
      · have hνle : (ν : ℝ) ≤ (M : ℝ) + (n : ℝ) := by exact_mod_cast hν.2
        have hsum : θ * (n : ℝ) / (1 - θ) + (n : ℝ) = (n : ℝ) / (1 - θ) := by
          field_simp [h1θ.ne']; ring
        calc (ν : ℝ) * δ ≤ (θ * (n : ℝ) / (1 - θ) + (n : ℝ)) * δ :=
              mul_le_mul_of_nonneg_right (by linarith) hδ.le
          _ = u := by rw [hsum]; simp only [δ]; field_simp [h1θ.ne', hnr.ne']
    have hsum_eq : ‖∑ j : Fin n, b j * z j ^ ν‖ = normExpSum lam ℓ := by
      rw [normExpSum_eq_norm_shifted]
      congr 1
      have hperm := Equiv.sum_comp σ
        (fun j : Fin n => Complex.exp ((lam j - 1) * (ℓ : ℂ)) / lam j)
      rw [← hperm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b, z, b0, z0, Function.comp_def, ← Complex.exp_nat_mul, ℓ, div_eq_mul_inv]
      rw [mul_comm]
      congr 2; push_cast; ring
    have hbase_le : (1 - θ) / (8 * Real.exp 1 * (2 - θ)) ≤
        (n : ℝ) / (8 * Real.exp 1 * ((M + 2 * n : ℕ) : ℝ)) := by
      have hM_le : (M : ℝ) ≤ θ * (n : ℝ) / (1 - θ) :=
        Nat.floor_le (div_nonneg (mul_nonneg hθ₀.le hnr.le) h1θ.le)
      have hM2n : ((M + 2 * n : ℕ) : ℝ) ≤ (2 - θ) / (1 - θ) * (n : ℝ) := by
        have hid : θ * (n : ℝ) / (1 - θ) + 2 * (n : ℝ) = (2 - θ) / (1 - θ) * (n : ℝ) := by
          field_simp [h1θ.ne']; ring
        push_cast; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul : (1 - θ) * ((M + 2 * n : ℕ) : ℝ) ≤ (2 - θ) * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hM2n h1θ.le
        have hsimp : (1 - θ) * ((2 - θ) / (1 - θ) * (n : ℝ)) = (2 - θ) * (n : ℝ) := by
          field_simp [h1θ.ne']
        rwa [hsimp] at this
      have he8 : 0 < 8 * Real.exp 1 := by positivity
      calc (1 - θ) * (8 * Real.exp 1 * ((M + 2 * n : ℕ) : ℝ))
          = 8 * Real.exp 1 * ((1 - θ) * ((M + 2 * n : ℕ) : ℝ)) := by ring
        _ ≤ 8 * Real.exp 1 * ((2 - θ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hmul he8.le
        _ = (n : ℝ) * (8 * Real.exp 1 * (2 - θ)) := by ring
    calc (4 / (n : ℝ)) * ((1 - θ) / (8 * Real.exp 1 * (2 - θ))) ^ n
        ≤ (4 / (n : ℝ)) * ((n : ℝ) / (8 * Real.exp 1 * ((M + 2 * n : ℕ) : ℝ))) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le n) (by positivity)
      _ ≤ normExpSum lam ℓ := hsum_eq ▸ hturan
      _ ≤ normSup θ u lam := le_normSup_of_mem lam hℓ_mem
  refine ⟨hfirst, le_trans ?_ hfirst⟩
  have h54 : 2 * (1 / (5 / 4 : ℝ)) ^ n ≤ 4 / (n : ℝ) := by
    have hpow : 0 < (5 / 4 : ℝ) ^ n := by positivity
    have h1 : 2 * (1 / (5 / 4 : ℝ)) ^ n = 2 / (5 / 4 : ℝ) ^ n := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
    have h2 := nat_le_two_mul_five_div_four_pow n hn
    rw [h1, div_le_div_iff₀ hpow hnr]
    linarith
  have hsplit : ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n =
      (1 / (5 / 4 : ℝ)) ^ n * ((1 - θ) / (8 * Real.exp 1 * (2 - θ))) ^ n := by
    rw [← mul_pow]; congr 1
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [he, h2θ.ne']; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h54 (by positivity)

theorem turanConst_pos {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 1 ≤ n) : 0 < turanConst θ u n :=
  lt_of_lt_of_le (by
    have : 0 < 1 - θ := sub_pos.mpr hθ₁
    have : 0 < 2 - θ := by linarith
    positivity) (turanConst_uniform_lower hθ₀ hθ₁ hu hn).2

/-- Two-sided uniform-in-`u` exponential law for `inf_{u >= 1} c(θ, u, n)`: for every `θ in (0, 1)`
and `n >= 2`, the uniform infimum lies strictly between positive exponential functions of `n`, with
explicit normalized logarithmic lower and upper exponents `-log(10 * e * (2 - θ) / (1 - θ))` and
`-saddleRate θ + log(2 * n) / n` (and asymptotic lower exponent `-log(8 * e * (2 - θ) / (1 - θ))`).
-/
theorem turanConst_uniform_two_sided_log {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    let cInf : ℝ := sInf ((fun u : ℝ => turanConst θ u n) '' Set.Ici 1)
    2 * ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n ≤ cInf ∧
      cInf ≤ 2 * (n : ℝ) * Real.exp (-saddleRate θ * (n : ℝ)) ∧
      -Real.log (10 * Real.exp 1 * (2 - θ) / (1 - θ)) ≤ Real.log cInf / (n : ℝ) ∧
      Real.log cInf / (n : ℝ) ≤ -saddleRate θ + Real.log (2 * (n : ℝ)) / (n : ℝ) := by
  intro cInf
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have h2θ : 0 < 2 - θ := by linarith
  have hnr : 0 < (n : ℝ) := by positivity
  have hlo : 2 * ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n ≤ cInf := by
    refine le_csInf ((Set.nonempty_Ici (a := (1 : ℝ))).image _) ?_
    rintro _ ⟨u, hu : 1 ≤ u, rfl⟩
    exact (turanConst_uniform_lower hθ₀ hθ₁ (by linarith) (by omega)).2
  have hhi : cInf ≤ 2 * (n : ℝ) * Real.exp (-saddleRate θ * (n : ℝ)) :=
    turanConst_uniform_n_saddle_upper hθ₀ hθ₁ hn
  have hbase_pos : 0 < (1 - θ) / (10 * Real.exp 1 * (2 - θ)) := by positivity
  have hcInf_pos : 0 < cInf := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hlo, hhi, ?_, ?_⟩
  · have h1 : ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n ≤ cInf :=
      (by linarith [pow_pos hbase_pos n] :
        ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n ≤
          2 * ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n).trans hlo
    have hlog := Real.log_le_log (pow_pos hbase_pos n) h1
    rw [Real.log_pow] at hlog
    rw [le_div_iff₀ hnr, mul_comm (-Real.log _)]
    have hinv : Real.log ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) =
        -Real.log (10 * Real.exp 1 * (2 - θ) / (1 - θ)) := by
      rw [← Real.log_inv, inv_div]
    rwa [hinv] at hlog
  · have hlog := Real.log_le_log hcInf_pos hhi
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [div_le_iff₀ hnr]
    have hrhs : (-saddleRate θ + Real.log (2 * (n : ℝ)) / (n : ℝ)) * (n : ℝ) =
        Real.log (2 * (n : ℝ)) + -saddleRate θ * (n : ℝ) := by
      field_simp [hnr.ne']; ring
    linarith



/-! ## Section 5: Critical-line regular AP family and strict Poisson minimax -/

/-- The symmetric regular arithmetic-progression configuration on the critical line `Re(lam) = 1`:
`lam_0 = 1`, `lam_{2k - 1} = 1 + I * k * d`, and `lam_{2k} = 1 - I * k * d` for `1 <= k <= m`. -/
noncomputable def regularAPConfig (m : ℕ) (d : ℝ) (j : Fin (2 * m + 1)) : ℂ :=
  if j.val = 0 then 1
  else if j.val % 2 = 1 then
    1 + Complex.I * ((((j.val + 1) / 2 : ℕ) : ℝ) : ℂ) * (d : ℂ)
  else
    1 - Complex.I * (((j.val / 2 : ℕ) : ℝ) : ℂ) * (d : ℂ)

open Classical in
/-- The pointwise Poisson-Fourier limit of `exp(-ℓ) * expSum (regularAPConfig m d) ℓ` as
`m -> infinity`, periodic of period `T = 2 * pi / d`, equal to
`(T / (1 - exp(-T))) * exp(-(ℓ - floor(ℓ / T) * T))` away from `T * Z` and the midpoint average
`(T / (1 - exp(-T))) * (1 + exp(-T)) / 2` on `T * Z`. -/
noncomputable def poissonLimit (d ℓ : ℝ) : ℝ :=
  let T : ℝ := 2 * Real.pi / d
  if ∃ k : ℤ, ℓ = (k : ℝ) * T then
    (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2)
  else
    (T / (1 - Real.exp (-T))) * Real.exp (-(ℓ - (Int.floor (ℓ / T) : ℝ) * T))

/-- The limiting regular-AP supremum `sup_{ℓ in [θ * u, u]} poissonLimit d ℓ`. -/
noncomputable def poissonSup (θ u d : ℝ) : ℝ :=
  sSup (poissonLimit d '' Set.Icc (θ * u) u)

/-- Critical-line admissibility, pairwise distinctness, and exact real cosine-sine representation
of `regularAPConfig m d`. -/
theorem regularAPConfig_properties (m : ℕ) {d : ℝ} (hd : 0 < d) :
    IsCriticalLineAdmissible (regularAPConfig m d) ∧
      Function.Injective (regularAPConfig m d) ∧
      ∀ ℓ : ℝ, (Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ =
        ((1 + ∑ k ∈ Finset.Icc 1 m,
          2 * (Real.cos ((k : ℝ) * d * ℓ) + (k : ℝ) * d * Real.sin ((k : ℝ) * d * ℓ)) /
            (1 + ((k : ℝ) * d) ^ 2) : ℝ) : ℂ) := by
  have hcrit : IsCriticalLineAdmissible (regularAPConfig m d) := by
    refine ⟨fun i hi => by simp [regularAPConfig, hi], fun j => ?_⟩
    simp only [regularAPConfig]
    split_ifs <;> simp [mul_assoc]
  have him : ∀ j : Fin (2 * m + 1), (regularAPConfig m d j).im =
      if j.val = 0 then 0
      else if j.val % 2 = 1 then (((j.val + 1) / 2 : ℕ) : ℝ) * d
      else -(((j.val / 2 : ℕ) : ℝ) * d) := by
    intro j
    simp only [regularAPConfig]
    split_ifs <;> simp [mul_assoc]
  have hinj : Function.Injective (regularAPConfig m d) := by
    intro j₁ j₂ h
    have hi := congr_arg Complex.im h
    rw [him j₁, him j₂] at hi
    ext
    by_cases h1 : j₁.val = 0
    · by_cases h2 : j₂.val = 0
      · omega
      · simp only [h1, h2, ↓reduceIte] at hi
        split_ifs at hi with hp2
        · have hk : 0 < (j₂.val + 1) / 2 := by omega
          have : 0 < (((j₂.val + 1) / 2 : ℕ) : ℝ) * d := mul_pos (by exact_mod_cast hk) hd
          linarith
        · have hk : 0 < j₂.val / 2 := by omega
          have : 0 < (((j₂.val / 2 : ℕ) : ℝ) * d) := mul_pos (by exact_mod_cast hk) hd
          linarith
    · by_cases h2 : j₂.val = 0
      · simp only [h1, h2, ↓reduceIte] at hi
        split_ifs at hi with hp1
        · have hk : 0 < (j₁.val + 1) / 2 := by omega
          have : 0 < (((j₁.val + 1) / 2 : ℕ) : ℝ) * d := mul_pos (by exact_mod_cast hk) hd
          linarith
        · have hk : 0 < j₁.val / 2 := by omega
          have : 0 < (((j₁.val / 2 : ℕ) : ℝ) * d) := mul_pos (by exact_mod_cast hk) hd
          linarith
      · simp only [h1, h2, ↓reduceIte] at hi
        split_ifs at hi with hp1 hp2 hp2
        · have hnat : (j₁.val + 1) / 2 = (j₂.val + 1) / 2 := by
            exact_mod_cast mul_right_cancel₀ hd.ne' hi
          omega
        · have hk1 : 0 < (j₁.val + 1) / 2 := by omega
          have hk2 : 0 < j₂.val / 2 := by omega
          have : 0 < (((j₁.val + 1) / 2 : ℕ) : ℝ) * d := mul_pos (by exact_mod_cast hk1) hd
          have : 0 < (((j₂.val / 2 : ℕ) : ℝ) * d) := mul_pos (by exact_mod_cast hk2) hd
          linarith
        · have hk1 : 0 < j₁.val / 2 := by omega
          have hk2 : 0 < (j₂.val + 1) / 2 := by omega
          have : 0 < (((j₁.val / 2 : ℕ) : ℝ) * d) := mul_pos (by exact_mod_cast hk1) hd
          have : 0 < (((j₂.val + 1) / 2 : ℕ) : ℝ) * d := mul_pos (by exact_mod_cast hk2) hd
          linarith
        · have hnat : j₁.val / 2 = j₂.val / 2 := by
            exact_mod_cast mul_right_cancel₀ hd.ne' (neg_injective hi)
          omega
  have hpair : ∀ (ω ℓ : ℝ),
      Complex.exp (Complex.I * (ω : ℂ) * (ℓ : ℂ)) / (1 + Complex.I * (ω : ℂ)) +
        Complex.exp (-(Complex.I * (ω : ℂ)) * (ℓ : ℂ)) / (1 - Complex.I * (ω : ℂ)) =
        ((2 * (Real.cos (ω * ℓ) + ω * Real.sin (ω * ℓ)) / (1 + ω ^ 2) : ℝ) : ℂ) := by
    intro ω ℓ
    have hd1 : (1 : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp at this
    have hd2 : (1 : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := by
      intro h
      have := congr_arg Complex.re h
      simp at this
    have hd12 : ((1 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hprod : ((1 : ℂ) + Complex.I * (ω : ℂ)) * (1 - Complex.I * (ω : ℂ)) =
        ((1 + ω ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -((ω : ℂ) ^ 2) * Complex.I_sq
    have he1 : Complex.exp (Complex.I * (ω : ℂ) * (ℓ : ℂ)) =
        (Real.cos (ω * ℓ) : ℂ) + (Real.sin (ω * ℓ) : ℂ) * Complex.I := by
      have : Complex.I * (ω : ℂ) * (ℓ : ℂ) = ((ω * ℓ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have he2 : Complex.exp (-(Complex.I * (ω : ℂ)) * (ℓ : ℂ)) =
        (Real.cos (ω * ℓ) : ℂ) - (Real.sin (ω * ℓ) : ℂ) * Complex.I := by
      have : -(Complex.I * (ω : ℂ)) * (ℓ : ℂ) = ((-(ω * ℓ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      push_cast; ring
    rw [div_add_div _ _ hd1 hd2, hprod, he1, he2]
    push_cast
    field_simp [hd12]
    have hIsq : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
    simp only [mul_add, add_mul, mul_sub, ← mul_assoc, mul_comm _ Complex.I, hIsq]
    ring
  refine ⟨hcrit, hinj, fun ℓ => ?_⟩
  rw [cexp_neg_mul_expSum]
  have hsum_ind : ∀ M : ℕ,
      (∑ j ∈ Finset.range (2 * M + 1),
        let lamj : ℂ :=
          if j = 0 then 1
          else if j % 2 = 1 then 1 + Complex.I * ((((j + 1) / 2 : ℕ) : ℝ) : ℂ) * (d : ℂ)
          else 1 - Complex.I * (((j / 2 : ℕ) : ℝ) : ℂ) * (d : ℂ)
        Complex.exp ((lamj - 1) * (ℓ : ℂ)) / lamj) =
      ((1 + ∑ k ∈ Finset.Icc 1 M,
        2 * (Real.cos ((k : ℝ) * d * ℓ) + (k : ℝ) * d * Real.sin ((k : ℝ) * d * ℓ)) /
          (1 + ((k : ℝ) * d) ^ 2) : ℝ) : ℂ) := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      have hsplit : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : 2 * k + 1 ≠ 0 := by omega
      have h1p : (2 * k + 1) % 2 = 1 := by omega
      have h1q : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : 2 * k + 1 + 1 ≠ 0 := by omega
      have h2p : (2 * k + 1 + 1) % 2 ≠ 1 := by omega
      have h2q : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      simp only [h1, h1p, h1q, h2, h2p, ↓reduceIte, add_sub_cancel_left]
      have hsub2 : (1 : ℂ) - Complex.I * (((k + 1 : ℕ) : ℝ) : ℂ) * (d : ℂ) - 1 =
          -(Complex.I * (((k + 1 : ℕ) : ℝ) : ℂ) * (d : ℂ)) := by ring
      rw [hsub2, add_assoc]
      have hp := hpair (((k + 1 : ℕ) : ℝ) * d) ℓ
      simp only [Complex.ofReal_mul, ← mul_assoc] at hp
      rw [hp]
      push_cast; ring
  have hfin := hsum_ind m
  rw [← Fin.sum_univ_eq_sum_range _ (2 * m + 1)] at hfin
  exact hfin

/-- Dirichlet-kernel trigonometric identity and integral representation of the finite regular-AP
sum over one period. -/
private noncomputable def dirichletKernel (m : ℕ) (φ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * φ)

private lemma dirichletKernel_mul_sin (m : ℕ) (φ : ℝ) :
    dirichletKernel m φ * Real.sin (φ / 2) = Real.sin (((m : ℝ) + 1 / 2) * φ) := by
  induction m with
  | zero =>
    simp only [dirichletKernel, Nat.cast_zero, zero_add, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.sum_empty, mul_zero, add_zero, one_mul]
    congr 1; ring
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    have hsplit : dirichletKernel (k + 1) φ * Real.sin (φ / 2) =
        dirichletKernel k φ * Real.sin (φ / 2) +
          2 * Real.cos (((k + 1 : ℕ) : ℝ) * φ) * Real.sin (φ / 2) := by
      simp only [dirichletKernel, hIcc, Finset.sum_insert hnot]; ring
    rw [hsplit, ih]
    have ha : (((k + 1 : ℕ) : ℝ) + 1 / 2) * φ = (((k + 1 : ℕ) : ℝ) * φ) + φ / 2 := by ring
    have hb : ((k : ℝ) + 1 / 2) * φ = (((k + 1 : ℕ) : ℝ) * φ) - φ / 2 := by push_cast; ring
    rw [ha, hb, Real.sin_add, Real.sin_sub]
    ring

private lemma integral_dirichletKernel_zero_pi (m : ℕ) :
    (∫ φ in (0 : ℝ)..Real.pi, dirichletKernel m φ) = Real.pi := by
  unfold dirichletKernel
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 Real.pi :=
    intervalIntegrable_const
  have hintk : ∀ k ∈ Finset.Icc 1 m,
      IntervalIntegrable (fun φ : ℝ => Real.cos ((k : ℝ) * φ)) volume 0 Real.pi := fun k _ =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ : ℝ => 2 * ∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * φ))
      volume 0 Real.pi :=
    (IntervalIntegrable.sum (Finset.Icc 1 m) (f := fun k φ => Real.cos ((k : ℝ) * φ)) hintk)
      |>.const_mul 2 |> fun h => by simpa [Finset.sum_apply] using h
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hintk]
  have hzero : (∑ k ∈ Finset.Icc 1 m, ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * φ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by rw [Finset.mem_Icc] at hk; omega)
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk0, integral_cos]
    simp [Real.sin_nat_mul_pi]
  simp [hzero]

private lemma integral_dirichletKernel_neg_pi_zero (m : ℕ) :
    (∫ φ in (-Real.pi)..(0 : ℝ), dirichletKernel m φ) = Real.pi := by
  have heven : ∀ φ : ℝ, dirichletKernel m (-φ) = dirichletKernel m φ := by
    intro φ; simp [dirichletKernel, Real.cos_neg]
  have hcomp := intervalIntegral.integral_comp_neg (fun φ => dirichletKernel m φ)
    (a := -Real.pi) (b := 0)
  simp only [heven, neg_zero, neg_neg] at hcomp
  rw [hcomp, integral_dirichletKernel_zero_pi]

private lemma integral_dirichletKernel_period (m : ℕ) (a : ℝ) :
    (∫ φ in a..(a + 2 * Real.pi), dirichletKernel m φ) = 2 * Real.pi := by
  have hper : Function.Periodic (dirichletKernel m) (2 * Real.pi) := by
    intro φ
    simp only [dirichletKernel]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (k : ℝ) * (φ + 2 * Real.pi) = (k : ℝ) * φ + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [this, Real.cos_add_int_mul_two_pi]
  have hcont : Continuous (dirichletKernel m) :=
    continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hdiff : (∫ φ in a..(a + 2 * Real.pi), dirichletKernel m φ) =
      ∫ φ in (-Real.pi)..(-Real.pi + 2 * Real.pi), dirichletKernel m φ := by
    let G : ℝ → ℝ := fun x => ∫ φ in x..(x + 2 * Real.pi), dirichletKernel m φ
    have hconst : ∀ x : ℝ, G x = G (-Real.pi) := by
      intro x
      have h1 : (∫ φ in (-Real.pi)..x, dirichletKernel m φ) + G x =
          (∫ φ in (-Real.pi)..(-Real.pi + 2 * Real.pi), dirichletKernel m φ) +
            ∫ φ in (-Real.pi + 2 * Real.pi)..(x + 2 * Real.pi), dirichletKernel m φ := by
        simp only [G]
        rw [intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have h2 : (∫ φ in (-Real.pi + 2 * Real.pi)..(x + 2 * Real.pi), dirichletKernel m φ) =
          ∫ φ in (-Real.pi)..x, dirichletKernel m φ := by
        have hc := intervalIntegral.integral_comp_add_right (dirichletKernel m) (2 * Real.pi)
          (a := -Real.pi) (b := x)
        have hp : (fun φ => dirichletKernel m (φ + 2 * Real.pi)) = dirichletKernel m :=
          funext hper
        rw [hp] at hc
        exact hc.symm
      rw [h2] at h1
      simp only [G] at h1 ⊢; linarith
    exact hconst a
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hdiff, h1, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi),
    integral_dirichletKernel_neg_pi_zero, integral_dirichletKernel_zero_pi]
  ring

private lemma regularAP_dirichlet_integral (m : ℕ) {d : ℝ} (hd : 0 < d) (r : ℝ) :
    let T : ℝ := 2 * Real.pi / d
    1 + (∑ k ∈ Finset.Icc 1 m,
        2 * (Real.cos ((k : ℝ) * d * r) + (k : ℝ) * d * Real.sin ((k : ℝ) * d * r)) /
          (1 + ((k : ℝ) * d) ^ 2)) =
      (Real.exp (-r) / (d * (1 - Real.exp (-T)))) *
        ∫ φ in (-d * r)..(-d * r + 2 * Real.pi),
          Real.exp (-φ / d) * dirichletKernel m φ := by
  intro T
  have hTpos : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hd
  have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hcos_int : ∀ k : ℕ,
      (∫ t in (0 : ℝ)..T, Real.exp (-t) * Real.cos ((k : ℝ) * d * (t - r))) =
        (1 - Real.exp (-T)) *
          ((Real.cos ((k : ℝ) * d * r) + (k : ℝ) * d * Real.sin ((k : ℝ) * d * r)) /
            (1 + ((k : ℝ) * d) ^ 2)) := by
    intro k
    let ω : ℝ := (k : ℝ) * d
    let F : ℝ → ℝ := fun t =>
      Real.exp (-t) * ((-Real.cos (ω * (t - r)) + ω * Real.sin (ω * (t - r))) / (1 + ω ^ 2))
    have h1ω : (0 : ℝ) < 1 + ω ^ 2 := by positivity
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt F (Real.exp (-t) * Real.cos (ω * (t - r))) t := by
      intro t _
      have hlin : HasDerivAt (fun x : ℝ => ω * (x - r)) ω t := by
        simpa using ((hasDerivAt_id' t).sub_const r).const_mul ω
      have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).neg.exp
      have hd_num : HasDerivAt (fun x : ℝ => -Real.cos (ω * (x - r)) + ω * Real.sin (ω * (x - r)))
          (ω * Real.sin (ω * (t - r)) + ω ^ 2 * Real.cos (ω * (t - r))) t := by
        have hc : HasDerivAt (fun x : ℝ => -Real.cos (ω * (x - r)))
            (ω * Real.sin (ω * (t - r))) t := (hlin.cos.fun_neg).congr_deriv (by ring)
        have hs : HasDerivAt (fun x : ℝ => ω * Real.sin (ω * (x - r)))
            (ω ^ 2 * Real.cos (ω * (t - r))) t := (hlin.sin.const_mul ω).congr_deriv (by ring)
        exact hc.fun_add hs
      have hd_prod := hd_exp.fun_mul (hd_num.div_const (1 + ω ^ 2))
      refine hd_prod.congr_deriv ?_
      field_simp [h1ω.ne']
      ring
    have hint : IntervalIntegrable (fun t : ℝ => Real.exp (-t) * Real.cos (ω * (t - r)))
        volume 0 T :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        |>.intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hωT : ω * (T - r) = -ω * r + (k : ℤ) * (2 * Real.pi) := by
      simp only [ω, T]; push_cast; field_simp [hd.ne']; ring
    simp only [F, hωT, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, zero_sub,
      mul_neg, neg_mul, Real.cos_neg, Real.sin_neg, neg_zero, Real.exp_zero, one_mul]
    ring
  have hsum_int : (∫ t in (0 : ℝ)..T, Real.exp (-t) * dirichletKernel m (d * (t - r))) =
      (1 - Real.exp (-T)) *
        (1 + ∑ k ∈ Finset.Icc 1 m,
          2 * (Real.cos ((k : ℝ) * d * r) + (k : ℝ) * d * Real.sin ((k : ℝ) * d * r)) /
            (1 + ((k : ℝ) * d) ^ 2)) := by
    have hrew : (fun t : ℝ => Real.exp (-t) * dirichletKernel m (d * (t - r))) =
        fun t : ℝ => Real.exp (-t) * Real.cos ((0 : ℕ) * d * (t - r)) +
          2 * ∑ k ∈ Finset.Icc 1 m, Real.exp (-t) * Real.cos ((k : ℝ) * d * (t - r)) := by
      ext t
      simp only [dirichletKernel, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, mul_add,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc (k : ℝ)]; ring
    rw [hrew]
    have hi0 : IntervalIntegrable
        (fun t : ℝ => Real.exp (-t) * Real.cos ((0 : ℕ) * d * (t - r))) volume 0 T :=
      ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        |>.intervalIntegrable 0 T
    have hik : ∀ k ∈ Finset.Icc 1 m,
        IntervalIntegrable (fun t : ℝ => Real.exp (-t) * Real.cos ((k : ℝ) * d * (t - r)))
          volume 0 T := fun k _ =>
      ((Real.continuous_exp.comp continuous_neg).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.sub continuous_const))))
        |>.intervalIntegrable 0 T
    have hisum : IntervalIntegrable
        (fun t : ℝ => 2 * ∑ k ∈ Finset.Icc 1 m,
          Real.exp (-t) * Real.cos ((k : ℝ) * d * (t - r))) volume 0 T := by
      have hs := IntervalIntegrable.sum (Finset.Icc 1 m)
        (f := fun k t => Real.exp (-t) * Real.cos ((k : ℝ) * d * (t - r))) hik
      simpa [Finset.sum_apply] using hs.const_mul 2
    rw [intervalIntegral.integral_add hi0 hisum,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hik, hcos_int 0]
    simp_rw [hcos_int]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, add_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_one, ← Finset.mul_sum, mul_add,
      mul_one]
    congr 1
    rw [← mul_assoc, mul_comm 2 (1 - Real.exp (-T)), mul_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hsub_var : (∫ t in (0 : ℝ)..T, Real.exp (-t) * dirichletKernel m (d * (t - r))) =
      (Real.exp (-r) / d) *
        ∫ φ in (-d * r)..(-d * r + 2 * Real.pi),
          Real.exp (-φ / d) * dirichletKernel m φ := by
    have hcomp := intervalIntegral.integral_comp_mul_sub
      (fun φ : ℝ => Real.exp (-r) * (Real.exp (-φ / d) * dirichletKernel m φ)) hd.ne' (d * r)
      (a := 0) (b := T)
    simp only [mul_zero, zero_sub, show d * T - d * r = -d * r + 2 * Real.pi by
      simp only [T]; field_simp [hd.ne']; ring, smul_eq_mul] at hcomp
    have hlhs : (fun x : ℝ =>
          Real.exp (-r) * (Real.exp (-(d * x - d * r) / d) * dirichletKernel m (d * x - d * r))) =
        fun x : ℝ => Real.exp (-x) * dirichletKernel m (d * (x - r)) := by
      ext x
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      · congr 1; field_simp [hd.ne']; ring
      · congr 1; ring
    rw [hlhs, intervalIntegral.integral_const_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_comm d⁻¹ (Real.exp (-r)), div_eq_mul_inv, neg_mul]
  rw [hsub_var] at hsum_int
  have hsolve : 1 + (∑ k ∈ Finset.Icc 1 m,
        2 * (Real.cos ((k : ℝ) * d * r) + (k : ℝ) * d * Real.sin ((k : ℝ) * d * r)) /
          (1 + ((k : ℝ) * d) ^ 2)) =
      (1 - Real.exp (-T))⁻¹ * ((Real.exp (-r) / d) *
        ∫ φ in (-d * r)..(-d * r + 2 * Real.pi),
          Real.exp (-φ / d) * dirichletKernel m φ) := by
    rw [hsum_int, inv_mul_cancel_left₀ h1e.ne']
  rw [hsolve, ← mul_assoc]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Uniform `O(1 / (m + 1))` integration-by-parts estimate for
`int_α^β (exp(-φ / d) - 1) * D_m(φ) dφ` over all subintervals `[α, β] subset [-(2 * pi - η),
2 * pi - η]` (`0 < η <= pi`), handling the removable singularity at `φ = 0` directly via
elementary Taylor bounds with zero singular integrals. -/
private lemma dirichlet_remainder_bound {d η : ℝ} (hd : 0 < d) (hη₀ : 0 < η) (hη₁ : η ≤ Real.pi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) {α β : ℝ},
      -(2 * Real.pi - η) ≤ α → α ≤ β → β ≤ 2 * Real.pi - η →
        |∫ φ in α..β, (Real.exp (-φ / d) - 1) * dirichletKernel m φ| ≤
          C / ((m + 1 : ℕ) : ℝ) := by
  let B : ℝ := 2 * Real.pi - η
  have hB_pos : 0 < B := by linarith [Real.pi_pos]
  have hB_lt : B < 2 * Real.pi := by linarith
  have hsin_lb : ∀ φ : ℝ, |φ| ≤ B → (η / Real.pi ^ 2) * (|φ| / 2) ≤ |Real.sin (φ / 2)| := by
    intro φ hφ
    have h0 : 0 ≤ |φ| / 2 := by positivity
    have hhalf : |φ| / 2 ≤ Real.pi - η / 2 := by simp only [B] at hφ; linarith
    have habs_sin : |Real.sin (φ / 2)| = Real.sin (|φ| / 2) := by
      rcases le_or_gt 0 φ with hnn | hneg
      · have hs : 0 ≤ Real.sin (φ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by rw [abs_of_nonneg hnn] at hhalf; linarith)
        rw [abs_of_nonneg hnn, abs_of_nonneg hs]
      · have hs : 0 ≤ Real.sin (-φ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by rw [abs_of_neg hneg] at hhalf; linarith)
        have hneg_s : Real.sin (φ / 2) = -Real.sin (-φ / 2) := by
          rw [← Real.sin_neg]; congr 1; ring
        rw [abs_of_neg hneg, hneg_s, abs_neg, abs_of_nonneg hs]
    rw [habs_sin]
    by_cases hle : |φ| / 2 ≤ Real.pi / 2
    · have hmul := Real.mul_le_sin h0 hle
      have hcoef : η / Real.pi ^ 2 ≤ 2 / Real.pi := by
        rw [div_le_div_iff₀ (pow_pos Real.pi_pos 2) Real.pi_pos]
        nlinarith [Real.pi_pos]
      exact (mul_le_mul_of_nonneg_right hcoef h0).trans hmul
    · push Not at hle
      rw [← Real.sin_pi_sub]
      have hmul := Real.mul_le_sin (by linarith) (by linarith : Real.pi - |φ| / 2 ≤ Real.pi / 2)
      calc η / Real.pi ^ 2 * (|φ| / 2)
          ≤ η / Real.pi ^ 2 * Real.pi := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 / Real.pi) * (η / 2) := by field_simp [Real.pi_pos.ne']
        _ ≤ (2 / Real.pi) * (Real.pi - |φ| / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ Real.sin (Real.pi - |φ| / 2) := hmul
  let c0 : ℝ := η / (2 * Real.pi ^ 2)
  have hc0 : 0 < c0 := by positivity
  have hsin_c0 : ∀ φ : ℝ, |φ| ≤ B → c0 * |φ| ≤ |Real.sin (φ / 2)| := fun φ hφ =>
    (show c0 * |φ| = (η / Real.pi ^ 2) * (|φ| / 2) by simp only [c0]; ring).le.trans (hsin_lb φ hφ)
  have hexp_lip : ∀ φ : ℝ, |φ| ≤ B →
      |Real.exp (-φ / d) - 1| ≤ (Real.exp (B / d) / d) * |φ| := by
    intro φ hφ
    by_cases hφ0 : φ = 0
    · simp [hφ0]
    · have hbound : |Real.exp (-φ / d) - Real.exp 0| ≤
          Real.exp (B / d) * |-φ / d - 0| := by
        rcases lt_or_gt_of_ne hφ0 with hneg | hpos
        · have hlt : (0 : ℝ) < -φ / d := div_pos (by linarith) hd
          obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
            Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
          have hξle : Real.exp ξ ≤ Real.exp (B / d) := Real.exp_le_exp.mpr
            (hξ.2.le.trans ((div_le_div_iff_of_pos_right hd).mpr (by rw [abs_le] at hφ; linarith)))
          have heq : Real.exp (-φ / d) - Real.exp 0 = Real.exp ξ * (-φ / d) := by
            rw [eq_comm, div_eq_iff (show -φ / d - 0 ≠ 0 by linarith)] at hmv; linarith
          rw [heq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos ξ)]
          exact mul_le_mul_of_nonneg_right hξle (abs_nonneg _)
        · have hlt : -φ / d < 0 := div_neg_of_neg_of_pos (by linarith) hd
          obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
            Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
          have hξle : Real.exp ξ ≤ Real.exp (B / d) := Real.exp_le_exp.mpr
            (hξ.2.le.trans (div_nonneg hB_pos.le hd.le))
          have heq : Real.exp 0 - Real.exp (-φ / d) = Real.exp ξ * (0 - (-φ / d)) := by
            rw [eq_comm, div_eq_iff (sub_pos.mpr hlt).ne'] at hmv; linarith
          rw [abs_sub_comm, heq, abs_mul, abs_of_pos (Real.exp_pos ξ), sub_zero, zero_sub, abs_neg]
          exact mul_le_mul_of_nonneg_right hξle (abs_nonneg _)
      simpa only [Real.exp_zero, sub_zero, abs_div, abs_neg, abs_of_pos hd, mul_div_assoc,
        div_mul_eq_mul_div] using hbound
  let M0 : ℝ := (Real.exp (B / d) / d) / c0
  have hM0 : 0 < M0 := by positivity
  let Q : ℝ → ℝ := fun φ => (Real.exp (-φ / d) - 1) / Real.sin (φ / 2)
  let Q' : ℝ → ℝ := fun φ =>
    ((-Real.exp (-φ / d) / d) * Real.sin (φ / 2) -
      (Real.exp (-φ / d) - 1) * (Real.cos (φ / 2) / 2)) / (Real.sin (φ / 2)) ^ 2
  have hQ_le : ∀ φ : ℝ, φ ≠ 0 → |φ| ≤ B → |Q φ| ≤ M0 := by
    intro φ hφ0 hφB
    have hs_pos : 0 < |Real.sin (φ / 2)| :=
      lt_of_lt_of_le (mul_pos hc0 (abs_pos.mpr hφ0)) (hsin_c0 φ hφB)
    simp only [Q, abs_div, M0]
    rw [div_le_iff₀ hs_pos]
    calc |Real.exp (-φ / d) - 1|
        ≤ (Real.exp (B / d) / d) * |φ| := hexp_lip φ hφB
      _ = (Real.exp (B / d) / d / c0) * (c0 * |φ|) := by field_simp [hc0.ne']
      _ ≤ (Real.exp (B / d) / d / c0) * |Real.sin (φ / 2)| :=
          mul_le_mul_of_nonneg_left (hsin_c0 φ hφB) hM0.le
  let M1 : ℝ := (Real.exp (B / d) / (d ^ 2) + Real.exp (B / d) / (2 * d)) / (c0 ^ 2)
  have hM1 : 0 < M1 := by positivity
  have hQ'_le : ∀ φ : ℝ, φ ≠ 0 → |φ| ≤ B → |Q' φ| ≤ M1 := by
    intro φ hφ0 hφB
    have hs_lb := hsin_c0 φ hφB
    have hs_pos : 0 < |Real.sin (φ / 2)| :=
      lt_of_lt_of_le (mul_pos hc0 (abs_pos.mpr hφ0)) hs_lb
    let num : ℝ → ℝ := fun x =>
      (-Real.exp (-x / d) / d) * Real.sin (x / 2) -
        (Real.exp (-x / d) - 1) * (Real.cos (x / 2) / 2)
    have hnum_deriv : ∀ x : ℝ,
        HasDerivAt num
          ((Real.exp (-x / d) / d ^ 2) * Real.sin (x / 2) +
            (Real.exp (-x / d) - 1) * (Real.sin (x / 2) / 4)) x := by
      intro x
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t / d)) (-Real.exp (-x / d) / d) x := by
        have h1 : HasDerivAt (fun t : ℝ => -t / d) (-1 / d) x := by
          simpa [neg_div] using (hasDerivAt_id' x).neg.div_const d
        convert h1.exp using 1; ring
      have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (x / 2) / 2) x := by
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id' x).div_const 2
        convert h1.sin using 1; ring
      have hc : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (x / 2) / 2) x := by
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id' x).div_const 2
        convert h1.cos using 1; ring
      have hneg_he : HasDerivAt (fun t : ℝ => -Real.exp (-t / d) / d)
          (Real.exp (-x / d) / d ^ 2) x := by
        refine (he.fun_neg.div_const d).congr_deriv ?_
        field_simp [hd.ne']
      have hterm1 := hneg_he.fun_mul hs
      have hterm2 := (he.fun_sub (hasDerivAt_const x 1)).fun_mul (hc.div_const 2)
      refine (hterm1.fun_sub hterm2).congr_deriv ?_
      ring
    have hnum_dbound : ∀ x : ℝ, |x| ≤ |φ| →
        |(Real.exp (-x / d) / d ^ 2) * Real.sin (x / 2) +
          (Real.exp (-x / d) - 1) * (Real.sin (x / 2) / 4)| ≤
          (Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ| := by
      intro x hx
      have hxB : |x| ≤ B := hx.trans hφB
      have hsin_le : |Real.sin (x / 2)| ≤ |x| / 2 := by
        simpa [abs_div] using (Real.abs_sin_le_abs (x := x / 2))
      have hexp_le : Real.exp (-x / d) ≤ Real.exp (B / d) := Real.exp_le_exp.mpr
        ((div_le_div_iff_of_pos_right hd).mpr (by rw [abs_le] at hxB; linarith))
      have ht1 : |(Real.exp (-x / d) / d ^ 2) * Real.sin (x / 2)| ≤
          (Real.exp (B / d) / d ^ 2) * |φ| := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have hx_le : |x| / 2 ≤ |φ| := by linarith [abs_nonneg x, hx]
        refine (mul_le_mul_of_nonneg_left (hsin_le.trans hx_le) (by positivity)).trans ?_
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hexp_le (by positivity)) (abs_nonneg φ)
      have ht2 : |(Real.exp (-x / d) - 1) * (Real.sin (x / 2) / 4)| ≤
          (Real.exp (B / d) / (2 * d)) * |φ| := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hsin1 : |Real.sin (x / 2)| / 4 ≤ 1 / 2 := by
          linarith [Real.abs_sin_le_one (x / 2)]
        calc |Real.exp (-x / d) - 1| * (|Real.sin (x / 2)| / 4)
            ≤ ((Real.exp (B / d) / d) * |x|) * (1 / 2) :=
              mul_le_mul (hexp_lip x hxB) hsin1 (by positivity) (by positivity)
          _ ≤ ((Real.exp (B / d) / d) * |φ|) * (1 / 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hx (by positivity)) (by norm_num)
          _ = (Real.exp (B / d) / (2 * d)) * |φ| := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hnum_le : |num φ| ≤
        (Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ| ^ 2 := by
      have hnum0 : num 0 = 0 := by simp [num]
      have hcont : Continuous num := by fun_prop
      rcases lt_or_gt_of_ne hφ0 with hneg | hpos
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope num _ hneg hcont.continuousOn
          fun x _ => hnum_deriv x
        have hξabs : |ξ| ≤ |φ| := by
          rw [abs_of_neg hneg, abs_le]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have heq : num 0 - num φ = ((Real.exp (-ξ / d) / d ^ 2) * Real.sin (ξ / 2) +
            (Real.exp (-ξ / d) - 1) * (Real.sin (ξ / 2) / 4)) * (-φ) := by
          rw [eq_comm, div_eq_iff (sub_pos.mpr hneg).ne'] at hmv; linarith
        rw [hnum0, zero_sub] at heq
        have habs := congr_arg abs heq
        rw [abs_neg, abs_mul, abs_neg] at habs
        rw [habs]
        calc |((Real.exp (-ξ / d) / d ^ 2) * Real.sin (ξ / 2) +
                (Real.exp (-ξ / d) - 1) * (Real.sin (ξ / 2) / 4))| * |φ|
            ≤ ((Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ|) * |φ| :=
                mul_le_mul_of_nonneg_right (hnum_dbound ξ hξabs) (abs_nonneg φ)
          _ = (Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ| ^ 2 := by ring
      · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope num _ hpos hcont.continuousOn
          fun x _ => hnum_deriv x
        have hξabs : |ξ| ≤ |φ| := by
          rw [abs_of_pos hpos, abs_le]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have heq : num φ - num 0 = ((Real.exp (-ξ / d) / d ^ 2) * Real.sin (ξ / 2) +
            (Real.exp (-ξ / d) - 1) * (Real.sin (ξ / 2) / 4)) * φ := by
          rw [eq_comm, div_eq_iff (by linarith : φ - 0 ≠ 0)] at hmv; linarith
        rw [hnum0, sub_zero] at heq
        rw [heq, abs_mul]
        calc |((Real.exp (-ξ / d) / d ^ 2) * Real.sin (ξ / 2) +
                (Real.exp (-ξ / d) - 1) * (Real.sin (ξ / 2) / 4))| * |φ|
            ≤ ((Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ|) * |φ| :=
                mul_le_mul_of_nonneg_right (hnum_dbound ξ hξabs) (abs_nonneg φ)
          _ = (Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ| ^ 2 := by ring
    have hsq_pos : 0 < (Real.sin (φ / 2)) ^ 2 := by
      have : Real.sin (φ / 2) ≠ 0 := abs_pos.mp hs_pos; positivity
    have hsq_lb : c0 ^ 2 * |φ| ^ 2 ≤ (Real.sin (φ / 2)) ^ 2 := by
      rw [← sq_abs (Real.sin (φ / 2)), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hs_lb 2
    simp only [Q', abs_div, abs_of_pos hsq_pos, M1]
    rw [div_le_iff₀ hsq_pos]
    calc |num φ|
        ≤ (Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) * |φ| ^ 2 := hnum_le
      _ = ((Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) / c0 ^ 2) *
            (c0 ^ 2 * |φ| ^ 2) := by field_simp [hc0.ne']
      _ ≤ ((Real.exp (B / d) / d ^ 2 + Real.exp (B / d) / (2 * d)) / c0 ^ 2) *
            (Real.sin (φ / 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq_lb hM1.le
  have hno_zero : ∀ (m : ℕ) {u v : ℝ},
      -B ≤ u → u ≤ v → v ≤ B → (∀ φ ∈ Set.Icc u v, φ ≠ 0) →
        |∫ φ in u..v, (Real.exp (-φ / d) - 1) * dirichletKernel m φ| ≤
          (2 * M0 + (v - u) * M1) / ((m : ℝ) + 1 / 2) := by
    intro m u v hu huv hv hnz
    let Ω : ℝ := (m : ℝ) + 1 / 2
    have hΩ : 0 < Ω := by positivity
    have hsin_nz : ∀ φ ∈ Set.Icc u v, Real.sin (φ / 2) ≠ 0 := fun φ hφ =>
      abs_pos.mp (lt_of_lt_of_le (mul_pos hc0 (abs_pos.mpr (hnz φ hφ)))
        (hsin_c0 φ (abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)))
    have hQ_deriv : ∀ φ ∈ Set.Icc u v, HasDerivAt Q (Q' φ) φ := by
      intro φ hφ
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t / d) - 1) (-Real.exp (-φ / d) / d) φ := by
        have h1 : HasDerivAt (fun t : ℝ => -t / d) (-1 / d) φ := by
          simpa [neg_div] using (hasDerivAt_id' φ).neg.div_const d
        exact (h1.exp.fun_sub (hasDerivAt_const φ 1)).congr_deriv (by ring)
      have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (φ / 2) / 2) φ := by
        have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) φ := by
          simpa using (hasDerivAt_id' φ).div_const 2
        convert h1.sin using 1; ring
      exact he.div hs (hsin_nz φ hφ)
    let F : ℝ → ℝ := fun φ => -Q φ * Real.cos (Ω * φ) / Ω
    have hF_deriv : ∀ φ ∈ Set.uIcc u v,
        HasDerivAt F
          (Q φ * Real.sin (Ω * φ) - Q' φ * Real.cos (Ω * φ) / Ω) φ := by
      intro φ hφ
      rw [Set.uIcc_of_le huv] at hφ
      have hq := hQ_deriv φ hφ
      have hc : HasDerivAt (fun t : ℝ => Real.cos (Ω * t)) (-Ω * Real.sin (Ω * φ)) φ := by
        have h1 : HasDerivAt (fun t : ℝ => Ω * t) Ω φ := by
          simpa using (hasDerivAt_id' φ).const_mul Ω
        convert h1.cos using 1; ring
      refine ((hq.fun_neg.fun_mul hc).div_const Ω).congr_deriv ?_
      field_simp [hΩ.ne']; ring
    have hQ_cont : ContinuousOn Q (Set.Icc u v) :=
      ((Real.continuous_exp.comp (continuous_neg.div_const d)).sub continuous_const).continuousOn
        |>.div (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn hsin_nz
    have hQ'_cont : ContinuousOn Q' (Set.Icc u v) := by
      refine ContinuousOn.div ?_
        (((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2).continuousOn)
        (fun φ hφ => pow_ne_zero 2 (hsin_nz φ hφ))
      fun_prop
    have hi1 : IntervalIntegrable (fun φ : ℝ => Q φ * Real.sin (Ω * φ)) volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        ((hQ_cont.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id)).continuousOn).integrableOn_Icc)
    have hi2 : IntervalIntegrable (fun φ : ℝ => Q' φ * Real.cos (Ω * φ) / Ω) volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
        (((hQ'_cont.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)).continuousOn).div_const Ω).integrableOn_Icc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2] at hftc
    have hibp : (∫ φ in u..v, Q φ * Real.sin (Ω * φ)) =
        (F v - F u) + ∫ φ in u..v, Q' φ * Real.cos (Ω * φ) / Ω := by linarith
    have heq_int : (∫ φ in u..v, (Real.exp (-φ / d) - 1) * dirichletKernel m φ) =
        ∫ φ in u..v, Q φ * Real.sin (Ω * φ) := by
      refine intervalIntegral.integral_congr fun φ hφ => ?_
      rw [Set.uIcc_of_le huv] at hφ
      have hs := hsin_nz φ hφ
      simp only [Q, Ω]
      rw [← dirichletKernel_mul_sin m φ]
      field_simp [hs]
    rw [heq_int, hibp]
    have hFv : |F v| ≤ M0 / Ω := by
      simp only [F, abs_div, abs_mul, abs_neg, abs_of_pos hΩ]
      refine div_le_div_of_nonneg_right ?_ hΩ.le
      calc |Q v| * |Real.cos (Ω * v)|
          ≤ M0 * 1 := mul_le_mul (hQ_le v (hnz v ⟨huv, le_rfl⟩)
              (abs_le.mpr ⟨by linarith, by linarith⟩))
              (Real.abs_cos_le_one _) (abs_nonneg _) hM0.le
        _ = M0 := mul_one M0
    have hFu : |F u| ≤ M0 / Ω := by
      simp only [F, abs_div, abs_mul, abs_neg, abs_of_pos hΩ]
      refine div_le_div_of_nonneg_right ?_ hΩ.le
      calc |Q u| * |Real.cos (Ω * u)|
          ≤ M0 * 1 := mul_le_mul (hQ_le u (hnz u ⟨le_rfl, huv⟩)
              (abs_le.mpr ⟨by linarith, by linarith⟩))
              (Real.abs_cos_le_one _) (abs_nonneg _) hM0.le
        _ = M0 := mul_one M0
    have hint_le : |∫ φ in u..v, Q' φ * Real.cos (Ω * φ) / Ω| ≤ (v - u) * (M1 / Ω) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := M1 / Ω)
        (a := u) (b := v) (f := fun φ => Q' φ * Real.cos (Ω * φ) / Ω) fun φ hφ => by
          rw [Set.uIoc_of_le huv] at hφ
          have hmem : φ ∈ Set.Icc u v := ⟨hφ.1.le, hφ.2⟩
          rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hΩ]
          refine div_le_div_of_nonneg_right ?_ hΩ.le
          calc |Q' φ| * |Real.cos (Ω * φ)|
              ≤ M1 * 1 := mul_le_mul (hQ'_le φ (hnz φ hmem)
                  (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩))
                  (Real.abs_cos_le_one _) (abs_nonneg _) hM1.le
            _ = M1 := mul_one M1
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv), mul_comm] at h
    calc |(F v - F u) + ∫ φ in u..v, Q' φ * Real.cos (Ω * φ) / Ω|
        ≤ (|F v| + |F u|) + |∫ φ in u..v, Q' φ * Real.cos (Ω * φ) / Ω| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (M0 / Ω + M0 / Ω) + (v - u) * (M1 / Ω) :=
          add_le_add (add_le_add hFv hFu) hint_le
      _ = (2 * M0 + (v - u) * M1) / Ω := by field_simp [hΩ.ne']; ring
  have hhalf_pos : ∀ (m : ℕ) {v : ℝ}, 0 ≤ v → v ≤ B →
      |∫ φ in (0 : ℝ)..v, (Real.exp (-φ / d) - 1) * dirichletKernel m φ| ≤
        (2 * M0 + v * M1) / ((m : ℝ) + 1 / 2) := by
    intro m v hv0 hvB
    rcases eq_or_lt_of_le hv0 with rfl | hvpos
    · rw [intervalIntegral.integral_same, abs_zero]; positivity
    · let g : ℝ → ℝ := fun φ => (Real.exp (-φ / d) - 1) * dirichletKernel m φ
      have hg_cont : Continuous g :=
        ((Real.continuous_exp.comp (continuous_neg.div_const d)).sub continuous_const).mul
          (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
            Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have hdm : 0 < (2 * (m : ℝ) + 1) := by positivity
      let Msup : ℝ := (Real.exp (B / d) + 1) * (2 * (m : ℝ) + 1)
      have hMsup : 0 < Msup := by positivity
      let ε : ℝ := min (v / 2) (δ / Msup)
      have hε : 0 < ε := lt_min (half_pos hvpos) (div_pos hδ hMsup)
      have hεv : ε ≤ v := (min_le_left _ _).trans (by linarith)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 ε) (hg_cont.intervalIntegrable ε v)]
      have hsmall : |∫ φ in (0 : ℝ)..ε, g φ| ≤ δ := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Msup)
          (a := 0) (b := ε) (f := g) fun φ hφ => by
            rw [Set.uIoc_of_le hε.le] at hφ
            rw [Real.norm_eq_abs, abs_mul]
            have hφB : |φ| ≤ B := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
            have he_le : |Real.exp (-φ / d) - 1| ≤ Real.exp (B / d) + 1 :=
              (abs_sub _ _).trans (by
                rw [abs_of_pos (Real.exp_pos _), abs_one]
                have : Real.exp (-φ / d) ≤ Real.exp (B / d) := Real.exp_le_exp.mpr
                  ((div_le_div_iff_of_pos_right hd).mpr (by rw [abs_le] at hφB; linarith))
                linarith)
            have hD_le : |dirichletKernel m φ| ≤ 2 * (m : ℝ) + 1 := by
              unfold dirichletKernel
              refine (abs_add_le _ _).trans ?_
              rw [abs_one, abs_mul, abs_of_pos two_pos]
              have hs : |∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * φ)| ≤ (m : ℝ) := by
                calc |∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * φ)|
                    ≤ ∑ k ∈ Finset.Icc 1 m, |Real.cos ((k : ℝ) * φ)| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _k ∈ Finset.Icc 1 m, (1 : ℝ) :=
                      Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
                  _ = (m : ℝ) := by simp
              linarith
            exact mul_le_mul he_le hD_le (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hε] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hMsup.le).trans_eq
          (mul_div_cancel₀ δ hMsup.ne'))
      have hmain := hno_zero m (by linarith) hεv hvB fun φ hφ => by linarith [hφ.1]
      have hmain' : |∫ φ in ε..v, g φ| ≤ (2 * M0 + v * M1) / ((m : ℝ) + 1 / 2) :=
        hmain.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      exact (abs_add_le _ _).trans (by linarith)
  have hhalf_neg : ∀ (m : ℕ) {u : ℝ}, -B ≤ u → u ≤ 0 →
      |∫ φ in u..(0 : ℝ), (Real.exp (-φ / d) - 1) * dirichletKernel m φ| ≤
        (2 * M0 + (-u) * M1) / ((m : ℝ) + 1 / 2) := by
    intro m u huB hu0
    rcases eq_or_lt_of_le hu0 with rfl | huneg
    · rw [intervalIntegral.integral_same, abs_zero]; positivity
    · let g : ℝ → ℝ := fun φ => (Real.exp (-φ / d) - 1) * dirichletKernel m φ
      have hg_cont : Continuous g :=
        ((Real.continuous_exp.comp (continuous_neg.div_const d)).sub continuous_const).mul
          (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
            Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      let Msup : ℝ := (Real.exp (B / d) + 1) * (2 * (m : ℝ) + 1)
      have hMsup : 0 < Msup := by positivity
      let ε : ℝ := min ((-u) / 2) (δ / Msup)
      have hε : 0 < ε := lt_min (half_pos (by linarith)) (div_pos hδ hMsup)
      have huε : u ≤ -ε := by have := min_le_left ((-u) / 2) (δ / Msup); linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable u (-ε)) (hg_cont.intervalIntegrable (-ε) 0)]
      have hsmall : |∫ φ in (-ε)..(0 : ℝ), g φ| ≤ δ := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := Msup)
          (a := -ε) (b := 0) (f := g) fun φ hφ => by
            rw [Set.uIoc_of_le (by linarith)] at hφ
            rw [Real.norm_eq_abs, abs_mul]
            have hφB : |φ| ≤ B := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
            have he_le : |Real.exp (-φ / d) - 1| ≤ Real.exp (B / d) + 1 :=
              (abs_sub _ _).trans (by
                rw [abs_of_pos (Real.exp_pos _), abs_one]
                have : Real.exp (-φ / d) ≤ Real.exp (B / d) := Real.exp_le_exp.mpr
                  ((div_le_div_iff_of_pos_right hd).mpr (by rw [abs_le] at hφB; linarith))
                linarith)
            have hD_le : |dirichletKernel m φ| ≤ 2 * (m : ℝ) + 1 := by
              unfold dirichletKernel
              refine (abs_add_le _ _).trans ?_
              rw [abs_one, abs_mul, abs_of_pos two_pos]
              have hs : |∑ k ∈ Finset.Icc 1 m, Real.cos ((k : ℝ) * φ)| ≤ (m : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  ((Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _).trans (by simp))
              linarith
            exact mul_le_mul he_le hD_le (abs_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, sub_neg_eq_add, zero_add, abs_of_pos hε] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hMsup.le).trans_eq
          (mul_div_cancel₀ δ hMsup.ne'))
      have hmain := hno_zero m huB huε (by linarith) fun φ hφ => by linarith [hφ.2]
      have hmain' : |∫ φ in u..(-ε), g φ| ≤ (2 * M0 + (-u) * M1) / ((m : ℝ) + 1 / 2) :=
        hmain.trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      exact (abs_add_le _ _).trans (by linarith)
  refine ⟨2 * (4 * M0 + 2 * B * M1), by positivity, fun m α β hα hαβ hβ => ?_⟩
  have hraw : |∫ φ in α..β, (Real.exp (-φ / d) - 1) * dirichletKernel m φ| ≤
      (4 * M0 + 2 * B * M1) / ((m : ℝ) + 1 / 2) := by
    by_cases h0α : 0 < α
    · exact (hno_zero m hα hαβ hβ fun φ hφ => by linarith [hφ.1]).trans
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
    · by_cases hβ0 : β < 0
      · exact (hno_zero m hα hαβ hβ fun φ hφ => by linarith [hφ.2]).trans
          (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
      · have hα0 : α ≤ 0 := not_lt.mp h0α
        have h0β : 0 ≤ β := not_lt.mp hβ0
        have hg_cont : Continuous (fun φ : ℝ => (Real.exp (-φ / d) - 1) * dirichletKernel m φ) :=
          ((Real.continuous_exp.comp (continuous_neg.div_const d)).sub continuous_const).mul
            (continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
              Real.continuous_cos.comp (continuous_const.mul continuous_id))))
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.intervalIntegrable α 0) (hg_cont.intervalIntegrable 0 β)]
        refine (abs_add_le _ _).trans ?_
        have h1 := hhalf_neg m hα hα0
        have h2 := hhalf_pos m h0β hβ
        calc |∫ φ in α..(0 : ℝ), _| + |∫ φ in (0 : ℝ)..β, _|
            ≤ (2 * M0 + (-α) * M1) / ((m : ℝ) + 1 / 2) +
                (2 * M0 + β * M1) / ((m : ℝ) + 1 / 2) := add_le_add h1 h2
          _ = (4 * M0 + (β - α) * M1) / ((m : ℝ) + 1 / 2) := by ring
          _ ≤ (4 * M0 + 2 * B * M1) / ((m : ℝ) + 1 / 2) :=
              div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  refine hraw.trans ?_
  have h1 : (4 * M0 + 2 * B * M1) / ((m : ℝ) + 1 / 2) =
      2 * (4 * M0 + 2 * B * M1) / (2 * (m : ℝ) + 1) := by
    have hd1 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hd2 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  rw [h1]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  push_cast; linarith

/-- Uniform `O(1 / (m + 1))` convergence of `exp(-ℓ) * expSum (regularAPConfig m d) ℓ` to
`(T / (1 - exp(-T))) * exp(-ℓ)` on every compact `[a, b] subset (0, T)` (`T = 2 * pi / d`).
-/
theorem regularAP_uniform_error {d a b : ℝ} (hd : 0 < d)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 2 * Real.pi / d) :
    let T : ℝ := 2 * Real.pi / d
    ∃ K : ℝ, 0 < K ∧ ∀ (m : ℕ), ∀ ℓ ∈ Set.Icc a b,
      |((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re -
        (T / (1 - Real.exp (-T))) * Real.exp (-ℓ)| ≤ K / ((m + 1 : ℕ) : ℝ) ∧
      |normExpSum (regularAPConfig m d) ℓ -
        (T / (1 - Real.exp (-T))) * Real.exp (-ℓ)| ≤ K / ((m + 1 : ℕ) : ℝ) := by
  intro T
  have hTpos : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hd
  have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let η : ℝ := min Real.pi (min (d * a) (2 * Real.pi - d * b))
  have h2db : 0 < 2 * Real.pi - d * b := by
    linarith [(lt_div_iff₀ hd).mp hb]
  have hη₀ : 0 < η := lt_min Real.pi_pos (lt_min (mul_pos hd ha) h2db)
  have hη₁ : η ≤ Real.pi := min_le_left _ _
  obtain ⟨C, hC, hrem⟩ := dirichlet_remainder_bound hd hη₀ hη₁
  let K : ℝ := C / (d * (1 - Real.exp (-T)))
  refine ⟨K, by positivity, fun m ℓ hℓ => ?_⟩
  have hre_eq : ((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re =
      (Real.exp (-ℓ) / (d * (1 - Real.exp (-T)))) *
        ∫ φ in (-d * ℓ)..(-d * ℓ + 2 * Real.pi),
          Real.exp (-φ / d) * dirichletKernel m φ := by
    rw [(regularAPConfig_properties m hd).2.2 ℓ, Complex.ofReal_re]
    exact regularAP_dirichlet_integral m hd ℓ
  have hdiff_eq : ((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re -
        (T / (1 - Real.exp (-T))) * Real.exp (-ℓ) =
      (Real.exp (-ℓ) / (d * (1 - Real.exp (-T)))) *
        ∫ φ in (-d * ℓ)..(-d * ℓ + 2 * Real.pi),
          (Real.exp (-φ / d) - 1) * dirichletKernel m φ := by
    have hcontD : Continuous (dirichletKernel m) :=
      continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
        Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hcontE : Continuous (fun φ : ℝ => (Real.exp (-φ / d) - 1) * dirichletKernel m φ) :=
      ((Real.continuous_exp.comp (continuous_neg.div_const d)).sub continuous_const).mul hcontD
    have hsplit : (∫ φ in (-d * ℓ)..(-d * ℓ + 2 * Real.pi),
          Real.exp (-φ / d) * dirichletKernel m φ) =
        2 * Real.pi + ∫ φ in (-d * ℓ)..(-d * ℓ + 2 * Real.pi),
          (Real.exp (-φ / d) - 1) * dirichletKernel m φ := by
      have hfn : (fun φ : ℝ => Real.exp (-φ / d) * dirichletKernel m φ) =
          fun φ : ℝ => dirichletKernel m φ + (Real.exp (-φ / d) - 1) * dirichletKernel m φ := by
        ext φ; ring
      rw [hfn, intervalIntegral.integral_add (hcontD.intervalIntegrable _ _)
        (hcontE.intervalIntegrable _ _), integral_dirichletKernel_period]
    rw [hre_eq, hsplit, mul_add]
    have hlead : (Real.exp (-ℓ) / (d * (1 - Real.exp (-T)))) * (2 * Real.pi) =
        (T / (1 - Real.exp (-T))) * Real.exp (-ℓ) := by
      simp only [T]; field_simp [hd.ne', h1e.ne']
    rw [hlead, add_sub_cancel_left]
  have hα : -(2 * Real.pi - η) ≤ -d * ℓ := by
    have h1 : η ≤ 2 * Real.pi - d * b := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : d * ℓ ≤ d * b := mul_le_mul_of_nonneg_left hℓ.2 hd.le
    linarith
  have hβ : -d * ℓ + 2 * Real.pi ≤ 2 * Real.pi - η := by
    have h1 : η ≤ d * a := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : d * a ≤ d * ℓ := mul_le_mul_of_nonneg_left hℓ.1 hd.le
    linarith
  have hℓpos : 0 < ℓ := lt_of_lt_of_le ha hℓ.1
  have hexp_le1 : Real.exp (-ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1 : |((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re -
        (T / (1 - Real.exp (-T))) * Real.exp (-ℓ)| ≤ K / ((m + 1 : ℕ) : ℝ) := by
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity)]
    calc (Real.exp (-ℓ) / (d * (1 - Real.exp (-T)))) *
            |∫ φ in (-d * ℓ)..(-d * ℓ + 2 * Real.pi),
              (Real.exp (-φ / d) - 1) * dirichletKernel m φ|
        ≤ (1 / (d * (1 - Real.exp (-T)))) * (C / ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul (div_le_div_of_nonneg_right hexp_le1 (by positivity))
            (hrem m hα (by linarith [Real.pi_pos]) hβ) (abs_nonneg _) (by positivity)
      _ = K / ((m + 1 : ℕ) : ℝ) := by simp only [K]; ring
  have h2 : |normExpSum (regularAPConfig m d) ℓ -
        (T / (1 - Real.exp (-T))) * Real.exp (-ℓ)| ≤ K / ((m + 1 : ℕ) : ℝ) := by
    have hnorm_abs : normExpSum (regularAPConfig m d) ℓ =
        |((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re| := by
      have hc := (regularAPConfig_properties m hd).2.2 ℓ
      rw [normExpSum_eq_norm_shifted, ← cexp_neg_mul_expSum, hc, Complex.ofReal_re,
        Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < (T / (1 - Real.exp (-T))) * Real.exp (-ℓ) := by positivity
    rw [hnorm_abs, ← abs_of_pos hpos]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans h1
  exact ⟨h1, h2⟩

/-- Pointwise Poisson-Fourier convergence of `exp(-ℓ) * expSum (regularAPConfig m d) ℓ` and
`normExpSum (regularAPConfig m d) ℓ` to `poissonLimit d ℓ` for every `d > 0` and every `ℓ : R`
(both off the period lattice `T * Z` and at the jump points `T * Z`). -/
theorem regularAP_poisson_tendsto {d : ℝ} (hd : 0 < d) (ℓ : ℝ) :
    Tendsto (fun m : ℕ => ((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re)
        atTop (𝓝 (poissonLimit d ℓ)) ∧
      Tendsto (fun m : ℕ => normExpSum (regularAPConfig m d) ℓ)
        atTop (𝓝 (poissonLimit d ℓ)) := by
  let T : ℝ := 2 * Real.pi / d
  have hTpos : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hd
  have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  let k0 : ℤ := Int.floor (ℓ / T)
  let r : ℝ := ℓ - (k0 : ℝ) * T
  have hr0 : 0 ≤ r := by
    simp only [r, k0, sub_nonneg]
    exact (le_div_iff₀ hTpos).mp (Int.floor_le (ℓ / T))
  have hrT : r < T := by
    simp only [r, k0, sub_lt_iff_lt_add]
    have := (div_lt_iff₀ hTpos).mp (Int.lt_floor_add_one (ℓ / T))
    linarith
  have hper_re : ∀ m : ℕ,
      ((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re =
        ((Real.exp (-r) : ℂ) * expSum (regularAPConfig m d) r).re := by
    intro m
    rw [(regularAPConfig_properties m hd).2.2 ℓ, (regularAPConfig_properties m hd).2.2 r,
      Complex.ofReal_re, Complex.ofReal_re]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : (k : ℝ) * d * ℓ = (k : ℝ) * d * r + ((k : ℤ) * k0 : ℤ) * (2 * Real.pi) := by
      have hdT : d * T = 2 * Real.pi := by simp only [T]; field_simp [hd.ne']
      have hrl : ℓ = r + (k0 : ℝ) * T := by simp only [r]; ring
      rw [hrl]; push_cast
      calc (k : ℝ) * d * (r + (k0 : ℝ) * T)
          = (k : ℝ) * d * r + (k : ℝ) * (k0 : ℝ) * (d * T) := by ring
        _ = (k : ℝ) * d * r + (k : ℝ) * (k0 : ℝ) * (2 * Real.pi) := by rw [hdT]
    rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  have hre_tend : Tendsto (fun m : ℕ => ((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re)
      atTop (𝓝 (poissonLimit d ℓ)) := by
    simp_rw [hper_re]
    by_cases hlat : ∃ k : ℤ, ℓ = (k : ℝ) * T
    · have hr_zero : r = 0 := by
        obtain ⟨k, hk⟩ := hlat
        have hdiv : ℓ / T = (k : ℝ) := by rw [hk, mul_div_cancel_right₀ _ hTpos.ne']
        have hk0_eq : k0 = k := by simp only [k0, hdiv, Int.floor_intCast]
        simp only [r, hk0_eq, hk, sub_self]
      have hpl : poissonLimit d ℓ = (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2) := by
        unfold poissonLimit; dsimp only; rw [if_pos hlat]
      rw [hr_zero, hpl]
      obtain ⟨C, hC, hrem⟩ := dirichlet_remainder_bound hd Real.pi_pos le_rfl
      have hbound : ∀ m : ℕ,
          |((Real.exp (-(0 : ℝ)) : ℂ) * expSum (regularAPConfig m d) 0).re -
              (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2)| ≤
            ((1 + Real.exp (-T)) * C / (d * (1 - Real.exp (-T)))) / ((m + 1 : ℕ) : ℝ) := by
        intro m
        have hre0 : ((Real.exp (-(0 : ℝ)) : ℂ) * expSum (regularAPConfig m d) 0).re =
            (1 / (d * (1 - Real.exp (-T)))) *
              ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.exp (-φ / d) * dirichletKernel m φ := by
          rw [(regularAPConfig_properties m hd).2.2 0, Complex.ofReal_re]
          simpa using regularAP_dirichlet_integral m hd 0
        have hcontD : Continuous (dirichletKernel m) :=
          continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
            Real.continuous_cos.comp (continuous_const.mul continuous_id)))
        have hcontF : Continuous (fun φ : ℝ => Real.exp (-φ / d) * dirichletKernel m φ) :=
          (Real.continuous_exp.comp (continuous_neg.div_const d)).mul hcontD
        have hcontR : Continuous (fun φ : ℝ => (Real.exp (-φ / d) - 1) * dirichletKernel m φ) :=
          ((Real.continuous_exp.comp (continuous_neg.div_const d)).sub continuous_const).mul hcontD
        have hpart1 : (∫ φ in (0 : ℝ)..Real.pi, Real.exp (-φ / d) * dirichletKernel m φ) =
            Real.pi + ∫ φ in (0 : ℝ)..Real.pi, (Real.exp (-φ / d) - 1) * dirichletKernel m φ := by
          have hfn : (fun φ : ℝ => Real.exp (-φ / d) * dirichletKernel m φ) =
              fun φ : ℝ => dirichletKernel m φ + (Real.exp (-φ / d) - 1) * dirichletKernel m φ := by
            ext φ; ring
          rw [hfn, intervalIntegral.integral_add (hcontD.intervalIntegrable _ _)
            (hcontR.intervalIntegrable _ _), integral_dirichletKernel_zero_pi]
        have hpart2 : (∫ φ in Real.pi..(2 * Real.pi), Real.exp (-φ / d) * dirichletKernel m φ) =
            Real.exp (-T) * (Real.pi +
              ∫ ψ in (-Real.pi)..(0 : ℝ), (Real.exp (-ψ / d) - 1) * dirichletKernel m ψ) := by
          have hsh := intervalIntegral.integral_comp_sub_right
            (fun ψ : ℝ => Real.exp (-T) * (Real.exp (-ψ / d) * dirichletKernel m ψ))
            (2 * Real.pi) (a := Real.pi) (b := 2 * Real.pi)
          have h1 : Real.pi - 2 * Real.pi = -Real.pi := by ring
          rw [h1, sub_self, intervalIntegral.integral_const_mul] at hsh
          have hlhs : (fun φ : ℝ => Real.exp (-T) *
                (Real.exp (-(φ - 2 * Real.pi) / d) * dirichletKernel m (φ - 2 * Real.pi))) =
              fun φ : ℝ => Real.exp (-φ / d) * dirichletKernel m φ := by
            ext φ
            rw [← mul_assoc, ← Real.exp_add]
            congr 1
            · congr 1; simp only [T]; field_simp [hd.ne']; ring
            · simp only [dirichletKernel]
              congr 2
              refine Finset.sum_congr rfl fun k _ => ?_
              have : (k : ℝ) * (φ - 2 * Real.pi) =
                  (k : ℝ) * φ + (-(k : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
              rw [this, Real.cos_add_int_mul_two_pi]
          have hsh' : (∫ φ in Real.pi..(2 * Real.pi), Real.exp (-φ / d) * dirichletKernel m φ) =
              Real.exp (-T) *
                ∫ ψ in (-Real.pi)..(0 : ℝ), Real.exp (-ψ / d) * dirichletKernel m ψ := by
            rw [← intervalIntegral.integral_const_mul, ← hsh,
              ← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun φ _ => (congr_fun hlhs φ).symm
          rw [hsh']
          congr 1
          have hfn : (fun ψ : ℝ => Real.exp (-ψ / d) * dirichletKernel m ψ) =
              fun ψ : ℝ => dirichletKernel m ψ + (Real.exp (-ψ / d) - 1) * dirichletKernel m ψ := by
            ext ψ; ring
          rw [hfn, intervalIntegral.integral_add (hcontD.intervalIntegrable _ _)
            (hcontR.intervalIntegrable _ _), integral_dirichletKernel_neg_pi_zero]
        have htot : ((Real.exp (-(0 : ℝ)) : ℂ) * expSum (regularAPConfig m d) 0).re -
              (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2) =
            (1 / (d * (1 - Real.exp (-T)))) *
              ((∫ φ in (0 : ℝ)..Real.pi, (Real.exp (-φ / d) - 1) * dirichletKernel m φ) +
                Real.exp (-T) *
                  ∫ ψ in (-Real.pi)..(0 : ℝ), (Real.exp (-ψ / d) - 1) * dirichletKernel m ψ) := by
          rw [hre0, ← intervalIntegral.integral_add_adjacent_intervals
            (hcontF.intervalIntegrable 0 Real.pi) (hcontF.intervalIntegrable Real.pi (2 * Real.pi)),
            hpart1, hpart2]
          have hlead : (1 / (d * (1 - Real.exp (-T)))) * (Real.pi + Real.exp (-T) * Real.pi) =
              (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2) := by
            simp only [T]; field_simp [hd.ne', h1e.ne']
          linarith
        rw [htot, abs_mul, abs_of_pos (by positivity)]
        have hpi : 0 < Real.pi := Real.pi_pos
        have hr1 := hrem m (α := 0) (β := Real.pi) (by linarith) hpi.le (by linarith)
        have hr2 := hrem m (α := -Real.pi) (β := 0) (by linarith) (by linarith) (by linarith)
        let I1 : ℝ := ∫ φ in (0 : ℝ)..Real.pi, (Real.exp (-φ / d) - 1) * dirichletKernel m φ
        let I2 : ℝ := ∫ ψ in (-Real.pi)..(0 : ℝ), (Real.exp (-ψ / d) - 1) * dirichletKernel m ψ
        have hsum_le : |I1 + Real.exp (-T) * I2| ≤
            (1 + Real.exp (-T)) * (C / ((m + 1 : ℕ) : ℝ)) := by
          refine (abs_add_le I1 (Real.exp (-T) * I2)).trans ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc |I1| + Real.exp (-T) * |I2|
              ≤ C / ((m + 1 : ℕ) : ℝ) + Real.exp (-T) * (C / ((m + 1 : ℕ) : ℝ)) :=
                add_le_add hr1 (mul_le_mul_of_nonneg_left hr2 (Real.exp_pos _).le)
            _ = (1 + Real.exp (-T)) * (C / ((m + 1 : ℕ) : ℝ)) := by ring
        calc 1 / (d * (1 - Real.exp (-T))) * _
            ≤ 1 / (d * (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) * (C / ((m + 1 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = ((1 + Real.exp (-T)) * C / (d * (1 - Real.exp (-T)))) / ((m + 1 : ℕ) : ℝ) := by
              ring
      have h0 : Tendsto
          (fun m : ℕ =>
            ((1 + Real.exp (-T)) * C / (d * (1 - Real.exp (-T)))) / ((m + 1 : ℕ) : ℝ))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      rw [Metric.tendsto_atTop] at h0 ⊢
      intro ε hε
      obtain ⟨N0, hN0⟩ := h0 ε hε
      refine ⟨N0, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hm' := hN0 m hm
      rw [Real.dist_eq, sub_zero] at hm'
      exact (hbound m).trans_lt ((le_abs_self _).trans_lt hm')
    · have hrpos : 0 < r := lt_of_le_of_ne hr0 fun h => hlat ⟨k0, by simp only [r] at h; linarith⟩
      have hpl : poissonLimit d ℓ = (T / (1 - Real.exp (-T))) * Real.exp (-r) := by
        unfold poissonLimit; dsimp only; rw [if_neg hlat]
      rw [hpl]
      obtain ⟨K, _, hK⟩ := regularAP_uniform_error hd hrpos le_rfl hrT
      have h0 : Tendsto (fun m : ℕ => K / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      rw [Metric.tendsto_atTop] at h0 ⊢
      intro ε hε
      obtain ⟨N0, hN0⟩ := h0 ε hε
      refine ⟨N0, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hm' := hN0 m hm
      rw [Real.dist_eq, sub_zero] at hm'
      exact (hK m r ⟨le_rfl, le_rfl⟩).1.trans_lt ((le_abs_self _).trans_lt hm')
  refine ⟨hre_tend, ?_⟩
  have hpl_pos : 0 < poissonLimit d ℓ := by
    unfold poissonLimit; dsimp only
    split_ifs <;> positivity
  have hnorm_eq : ∀ m : ℕ, normExpSum (regularAPConfig m d) ℓ =
      |((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re| := by
    intro m
    have hc := (regularAPConfig_properties m hd).2.2 ℓ
    rw [normExpSum_eq_norm_shifted, ← cexp_neg_mul_expSum, hc, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm_eq]
  simpa [abs_of_pos hpl_pos] using hre_tend.abs

private lemma poisson_midpoint_gt_one {T : ℝ} (hT : 0 < T) :
    1 < (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2) := by
  have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_mul_div_comm, one_lt_div (mul_pos h1e two_pos)]
  let g : ℝ → ℝ := fun x => x * (1 + Real.exp (-x)) - 2 * (1 - Real.exp (-x))
  have hg0 : g 0 = 0 := by simp [g]
  have hgd : ∀ x : ℝ, HasDerivAt g (1 - (1 + x) * Real.exp (-x)) x := by
    intro x
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    have h1 := (hasDerivAt_id' x).fun_mul ((hasDerivAt_const x 1).fun_add he)
    have h2 := ((hasDerivAt_const x 1).fun_sub he).const_mul 2
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hcont : Continuous g := by fun_prop
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g _ hT hcont.continuousOn fun x _ => hgd x
  have hc_pos : 0 < 1 - (1 + c) * Real.exp (-c) := by
    have hlt : 1 + c < Real.exp c := by
      have := Real.add_one_lt_exp hc.1.ne'; linarith
    have hmul := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-c))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  have hgT : 0 < g T := by
    have : g T - g 0 = (1 - (1 + c) * Real.exp (-c)) * (T - 0) :=
      (div_eq_iff (by linarith : T - 0 ≠ 0)).mp hmv.symm
    rw [hg0] at this
    nlinarith [mul_pos hc_pos hT]
  simp only [g] at hgT
  linarith

private lemma poissonLimit_bddAbove {θ u d : ℝ} (hd : 0 < d) :
    BddAbove (poissonLimit d '' Set.Icc (θ * u) u) := by
  let T : ℝ := 2 * Real.pi / d
  have hT : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hd
  have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨T / (1 - Real.exp (-T)), ?_⟩
  rintro _ ⟨ℓ, _, rfl⟩
  unfold poissonLimit
  dsimp only
  split_ifs
  · have : (1 + Real.exp (-T)) / 2 ≤ 1 := by
      have := Real.exp_le_one_iff.mpr (show -T ≤ 0 by linarith); linarith
    exact mul_le_of_le_one_right (by positivity) this
  · have hr0 : 0 ≤ ℓ - (Int.floor (ℓ / T) : ℝ) * T :=
      sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (ℓ / T)))
    have hneg_r : -(ℓ - (Int.floor (ℓ / T) : ℝ) * T) ≤ 0 := neg_nonpos.mpr hr0
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr hneg_r)

/-- Strict unattained lower bound on `poissonSup θ u d` for every spacing `d > 0`, and strict
non-cancellation `1 < poissonSup θ u d` whenever `d >= 2 * pi / u` (including every uncalibrated
large spacing `d >= 2 * pi / ((1 - θ) * u)`). -/
theorem poissonSup_strict_lower {θ u d : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    (hd : 0 < d) :
    min 1 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u)) < poissonSup θ u d ∧
      (2 * Real.pi / u ≤ d →
        1 < poissonSup θ u d ∨
          (u / (1 - Real.exp (-u))) * Real.exp (-θ * u) < poissonSup θ u d) ∧
      (2 * Real.pi / ((1 - θ) * u) ≤ d → 1 < poissonSup θ u d) := by
  let T : ℝ := 2 * Real.pi / d
  have hT : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hd
  have h1eT : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h1eu : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hbdd := poissonLimit_bddAbove (θ := θ) (u := u) hd
  have hlat_gt1 : (∃ k : ℤ, (k : ℝ) * T ∈ Set.Icc (θ * u) u) → 1 < poissonSup θ u d := by
    rintro ⟨k, hk⟩
    have hval : poissonLimit d ((k : ℝ) * T) =
        (T / (1 - Real.exp (-T))) * ((1 + Real.exp (-T)) / 2) := by
      unfold poissonLimit; dsimp only; rw [if_pos ⟨k, rfl⟩]
    exact (poisson_midpoint_gt_one hT).trans_le (hval ▸ le_csSup hbdd ⟨(k : ℝ) * T, hk, rfl⟩)
  have hmain : 1 < poissonSup θ u d ∨
      (u / (1 - Real.exp (-u))) * Real.exp (-θ * u) < poissonSup θ u d := by
    by_cases hlat : ∃ k : ℤ, (k : ℝ) * T ∈ Set.Icc (θ * u) u
    · exact Or.inl (hlat_gt1 hlat)
    · right
      let k : ℤ := Int.floor (θ * u / T)
      have hk_nn : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
      have hk_lo : (k : ℝ) * T < θ * u := by
        have hle : (k : ℝ) * T ≤ θ * u := (le_div_iff₀ hT).mp (Int.floor_le _)
        exact lt_of_le_of_ne hle fun h => hlat ⟨k, h.symm.le, h.le.trans (by nlinarith)⟩
      have hk_hi : u < ((k + 1 : ℤ) : ℝ) * T := by
        by_contra hge; push Not at hge
        have hlt : θ * u < ((k + 1 : ℤ) : ℝ) * T := by
          have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (θ * u / T))
          push_cast; linarith
        exact hlat ⟨k + 1, hlt.le, hge⟩
      have hnot_lat : ¬ ∃ m : ℤ, θ * u = (m : ℝ) * T := fun ⟨m, hm⟩ =>
        hlat ⟨m, hm.le, hm.symm.le.trans (by nlinarith)⟩
      have hval : poissonLimit d (θ * u) =
          (T / (1 - Real.exp (-T))) * Real.exp ((k : ℝ) * T) * Real.exp (-θ * u) := by
        unfold poissonLimit; dsimp only; rw [if_neg hnot_lat]
        change (T / (1 - Real.exp (-T))) * Real.exp (-(θ * u - (k : ℝ) * T)) = _
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hmem : θ * u ∈ Set.Icc (θ * u) u := ⟨le_rfl, by nlinarith⟩
      suffices hgt : u / (1 - Real.exp (-u)) <
          (T / (1 - Real.exp (-T))) * Real.exp ((k : ℝ) * T) by
        exact (mul_lt_mul_of_pos_right hgt (Real.exp_pos _)).trans_le
          (hval ▸ le_csSup hbdd ⟨θ * u, hmem, rfl⟩)
      have hphi_mono : ∀ {x y : ℝ}, 0 < x → x < y →
          x / (1 - Real.exp (-x)) < y / (1 - Real.exp (-y)) := by
        intro x y hx hxy
        have h1x : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        have h1y : 0 < 1 - Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
        rw [div_lt_div_iff₀ h1x h1y]
        let ψ : ℝ → ℝ := fun t => (Real.exp t - 1) / t
        have hψ : ψ x < ψ y := by
          have hψd : ∀ t ∈ Set.Ioo x y,
              HasDerivAt ψ (((t - 1) * Real.exp t + 1) / t ^ 2) t := by
            intro t ht
            have ht0 : 0 < t := hx.trans ht.1
            refine (((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t 1)).fun_div
              (hasDerivAt_id' t) ht0.ne').congr_deriv (by ring)
          have hcont : ContinuousOn ψ (Set.Icc x y) :=
            (Real.continuous_exp.sub continuous_const).continuousOn.div continuousOn_id
              fun t ht => (lt_of_lt_of_le hx ht.1).ne'
          obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ _ hxy hcont hψd
          have hc0 : 0 < c := hx.trans hc.1
          have hnum : 0 < (c - 1) * Real.exp c + 1 := by
            have hlt : 1 - c < Real.exp (-c) := by
              have := Real.add_one_lt_exp (neg_ne_zero.mpr hc0.ne'); linarith
            have hm := mul_lt_mul_of_pos_right hlt (Real.exp_pos c)
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
            linarith
          have hpos : 0 < ((c - 1) * Real.exp c + 1) / c ^ 2 := by positivity
          have := (div_pos_iff_num (sub_pos.mpr hxy)).mp (hmv ▸ hpos)
          linarith
        have hrew : ∀ t : ℝ, 0 < t → (1 - Real.exp (-t)) / t = Real.exp (-t) * ψ t := by
          intro t _; simp only [ψ]
          rw [mul_div_assoc', mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have hanti : (1 - Real.exp (-y)) / y < (1 - Real.exp (-x)) / x := by
          have hy : 0 < y := hx.trans hxy
          have hinv : ∀ t : ℝ, 0 < t → t / (1 - Real.exp (-t)) = Real.exp t / ψ t := by
            intro t ht
            have h1t : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
            simp only [ψ]
            have he1 : 0 < Real.exp t - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
            have hid : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
              rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
            field_simp [ht.ne', h1t.ne', he1.ne']
            linarith
          let ω : ℝ → ℝ := fun t => (Real.exp (-t) - 1 + t)
          have hω : ∀ t > 0, (1 - Real.exp (-t)) / t = (Real.exp t - 1) / (t * Real.exp t) := by
            intro t ht
            have hid : Real.exp t * (1 - Real.exp (-t)) = Real.exp t - 1 := by
              rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
            field_simp [ht.ne', (Real.exp_pos t).ne']; linarith
          let χ : ℝ → ℝ := fun t => (1 - Real.exp (-t)) / t
          have hχd : ∀ t ∈ Set.Ioo x y,
              HasDerivAt χ (((1 + t) * Real.exp (-t) - 1) / t ^ 2) t := by
            intro t ht
            have ht0 : 0 < t := hx.trans ht.1
            have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
              simpa using (hasDerivAt_id' t).neg.exp
            refine (((hasDerivAt_const t 1).fun_sub he).fun_div
              (hasDerivAt_id' t) ht0.ne').congr_deriv (by ring)
          obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope χ _ hxy
            ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn.div
              continuousOn_id fun t ht => (lt_of_lt_of_le hx ht.1).ne') hχd
          have hc0 : 0 < c := hx.trans hc.1
          have hnum : (1 + c) * Real.exp (-c) - 1 < 0 := by
            have hlt : 1 + c < Real.exp c := by
              have := Real.add_one_lt_exp hc0.ne'; linarith
            have hm := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-c))
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm; linarith
          have hneg : ((1 + c) * Real.exp (-c) - 1) / c ^ 2 < 0 :=
            div_neg_of_neg_of_pos hnum (by positivity)
          have := (div_neg_iff_num (sub_pos.mpr hxy)).mp (hmv ▸ hneg)
          simp only [χ] at this; linarith
        have hy : 0 < y := hx.trans hxy
        rw [div_lt_div_iff₀ hy hx] at hanti
        linarith
      obtain ⟨m, hkm⟩ : ∃ m : ℕ, k = (m : ℤ) := Int.eq_ofNat_of_zero_le hk_nn
      rw [hkm] at hk_hi ⊢
      rcases m with _ | m
      · have hk_hi' : u < T := by push_cast at hk_hi; linarith
        simpa using hphi_mono hu hk_hi'
      · let T0 : ℝ := u / ((m + 2 : ℕ) : ℝ)
        have hT0_pos : 0 < T0 := by positivity
        have hT0_lt : T0 < T := by
          rw [div_lt_iff₀ (by positivity)]
          have hk_hi' : u < ((m + 2 : ℕ) : ℝ) * T := by push_cast at hk_hi ⊢; linarith
          linarith
        have h1 : T0 / (1 - Real.exp (-T0)) * Real.exp (((m + 1 : ℕ) : ℝ) * T0) <
            T / (1 - Real.exp (-T)) * Real.exp (((m + 1 : ℕ) : ℝ) * T) :=
          mul_lt_mul (hphi_mono hT0_pos hT0_lt)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT0_lt.le (by positivity)))
            (Real.exp_pos _) (by
              have : 0 < 1 - Real.exp (-T) := h1eT; positivity)
        have h2 : u / (1 - Real.exp (-u)) <
            T0 / (1 - Real.exp (-T0)) * Real.exp (((m + 1 : ℕ) : ℝ) * T0) := by
          let x : ℝ := Real.exp (-T0)
          have hx0 : 0 < x := Real.exp_pos _
          have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have h1x : 0 < 1 - x := sub_pos.mpr hx1
          have hxm : x ^ (m + 2) = Real.exp (-u) := by
            simp only [x, ← Real.exp_nat_mul, T0]
            congr 1
            have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [this]
          have hsum_gt : ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) < ∑ j ∈ Finset.range (m + 2), x ^ j := by
            have hcard : ((m + 2 : ℕ) : ℝ) * x ^ (m + 1) =
                ∑ _j ∈ Finset.range (m + 2), x ^ (m + 1) := by simp
            rw [hcard]
            refine Finset.sum_lt_sum (fun j hj => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
            · exact pow_le_pow_of_le_one hx0.le hx1.le (by rw [Finset.mem_range] at hj; omega)
            · rw [pow_zero]; exact pow_lt_one₀ hx0.le hx1 (by omega)
          have hgeom : (1 - x) * (∑ j ∈ Finset.range (m + 2), x ^ j) = 1 - Real.exp (-u) := by
            rw [mul_comm, geom_sum_mul_neg, hxm]
          have hineq : ((m + 2 : ℕ) : ℝ) * (1 - x) * x ^ (m + 1) < 1 - Real.exp (-u) := by
            have := mul_lt_mul_of_pos_left hsum_gt h1x
            rw [hgeom] at this; linarith
          have hexp_inv : (Real.exp (((m + 1 : ℕ) : ℝ) * T0))⁻¹ = x ^ (m + 1) := by
            simp only [x, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ h1eu h1x]
          have hmul := mul_lt_mul_of_pos_right hineq (Real.exp_pos (((m + 1 : ℕ) : ℝ) * T0))
          rw [← hexp_inv, mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one] at hmul
          have hT0eq : u = ((m + 2 : ℕ) : ℝ) * T0 := by
            simp only [T0]
            have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [this]
          have := mul_lt_mul_of_pos_left hmul hT0_pos
          simp only [x] at this
          nlinarith [hT0eq]
        simpa [Int.ofNat_eq_natCast] using h2.trans h1
  refine ⟨?_, fun _ => hmain, fun hd_big => ?_⟩
  · rcases hmain with h1 | h2
    · exact (min_le_left _ _).trans_lt h1
    · exact (min_le_right _ _).trans_lt h2
  · have hT_le : T ≤ (1 - θ) * u := by
      have h1θu : 0 < (1 - θ) * u := mul_pos (sub_pos.mpr hθ₁) hu
      simp only [T]
      rw [div_le_iff₀ hd]
      have := (div_le_iff₀ h1θu).mp hd_big
      linarith
    apply hlat_gt1
    let k : ℤ := Int.floor (u / T)
    refine ⟨k, ?_, (le_div_iff₀ hT).mp (Int.floor_le _)⟩
    have hlt : u < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
    linarith

/-- Strict non-cancellation for regular critical-line AP configurations when `d >= 2 * pi / u`
is strict-thresholded to `d >= 2 * pi / ((1 - θ) * u)` (or any `d` with a period multiple in
`[θ * u, u]`), showing `normSup θ u (regularAPConfig m d)` stays bounded strictly above `1`
and whenever `exists k : Z, k * (2 * pi / d) in [θ * u, u]`. -/
theorem regularAP_eventually_gt_one {θ u d : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    (hd : 2 * Real.pi / ((1 - θ) * u) ≤ d) :
    ∃ c > 1, ∃ M : ℕ, ∀ m ≥ M, c ≤ normSup θ u (regularAPConfig m d) := by
  have hd_pos : 0 < d := lt_of_lt_of_le (div_pos (mul_pos two_pos Real.pi_pos)
    (mul_pos (sub_pos.mpr hθ₁) hu)) hd
  have hgt : 1 < poissonSup θ u d := (poissonSup_strict_lower hθ₀ hθ₁ hu hd_pos).2.2 hd
  let c : ℝ := (1 + poissonSup θ u d) / 2
  have hc1 : 1 < c := by simp only [c]; linarith
  have hclt : c < poissonSup θ u d := by simp only [c]; linarith
  have hne : (poissonLimit d '' Set.Icc (θ * u) u).Nonempty :=
    (interval_nonempty hθ₁.le hu.le).image _
  obtain ⟨_, ⟨ℓ₀, hℓ₀, rfl⟩, hℓgt⟩ := exists_lt_of_lt_csSup hne hclt
  have htend := (regularAP_poisson_tendsto hd_pos ℓ₀).2
  have hev : ∀ᶠ m : ℕ in atTop, c ≤ normExpSum (regularAPConfig m d) ℓ₀ :=
    (tendsto_order.mp htend).1 c hℓgt |>.mono fun _ h => h.le
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  exact ⟨c, hc1, M, fun m hm => (hM m hm).trans (le_normSup_of_mem _ hℓ₀)⟩

/-- Exact minimax theorem for the Poisson limit of regular critical-line AP configurations:
`inf_{d > 0} poissonSup θ u d = min(1, (u / (1 - exp(-u))) * exp(-θ * u))` for all `θ in (0, 1)`
and `u > 0`. -/
theorem poissonSup_minimax {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    sInf (poissonSup θ u '' Set.Ioi 0) =
      min 1 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u)) := by
  let target : ℝ := min 1 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u))
  apply le_antisymm
  · have hbdd : BddBelow (poissonSup θ u '' Set.Ioi 0) :=
      ⟨target, by rintro _ ⟨d, hd, rfl⟩; exact (poissonSup_strict_lower hθ₀ hθ₁ hu hd).1.le⟩
    have hle1 : sInf (poissonSup θ u '' Set.Ioi 0) ≤ 1 := by
      have htend : Tendsto (fun T : ℝ => T / (1 - Real.exp (-T))) (𝓝[>] 0) (𝓝 1) := by
        have hd0 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
          have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-0)) 0 := by
            simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp
          have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub he
          simpa using h
        have hslope : Tendsto (fun T : ℝ => (1 - Real.exp (-T)) / T) (𝓝[≠] 0) (𝓝 1) := by
          simpa [div_eq_inv_mul] using hd0.tendsto_slope_zero
        have hmono : Tendsto (fun T : ℝ => (1 - Real.exp (-T)) / T) (𝓝[>] 0) (𝓝 1) :=
          hslope.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
        simpa [inv_div] using hmono.inv₀ one_ne_zero
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
      filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
      let d : ℝ := 2 * Real.pi / T
      have hd : 0 < d := div_pos (mul_pos two_pos Real.pi_pos) hT
      have hTeq : 2 * Real.pi / d = T := by simp only [d]; field_simp [hT.ne', Real.pi_pos.ne']
      refine (csInf_le hbdd ⟨d, hd, rfl⟩).trans ?_
      refine csSup_le ((interval_nonempty hθ₁.le hu.le).image _) ?_
      rintro _ ⟨ℓ, _, rfl⟩
      unfold poissonLimit; dsimp only; rw [hTeq]
      have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      split_ifs
      · exact mul_le_of_le_one_right (by positivity)
          (by linarith [Real.exp_le_one_iff.mpr (show -T ≤ 0 by linarith)])
      · have hr0 : 0 ≤ ℓ - (Int.floor (ℓ / T) : ℝ) * T :=
          sub_nonneg.mpr ((le_div_iff₀ hT).mp (Int.floor_le (ℓ / T)))
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
    have hle2 : sInf (poissonSup θ u '' Set.Ioi 0) ≤
        (u / (1 - Real.exp (-u))) * Real.exp (-θ * u) := by
      have h1eu : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      have htend : Tendsto (fun T : ℝ => (T / (1 - Real.exp (-T))) * Real.exp (-θ * u))
          (𝓝[>] u) (𝓝 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u))) := by
        have hc : ContinuousAt (fun T : ℝ => (T / (1 - Real.exp (-T))) * Real.exp (-θ * u)) u :=
          (continuousAt_id.div
            (continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt)
            h1eu.ne').mul continuousAt_const
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
      filter_upwards [self_mem_nhdsWithin] with T (hT : u < T)
      have hT0 : 0 < T := hu.trans hT
      let d : ℝ := 2 * Real.pi / T
      have hd : 0 < d := div_pos (mul_pos two_pos Real.pi_pos) hT0
      have hTeq : 2 * Real.pi / d = T := by simp only [d]; field_simp [hT0.ne', Real.pi_pos.ne']
      refine (csInf_le hbdd ⟨d, hd, rfl⟩).trans ?_
      refine csSup_le ((interval_nonempty hθ₁.le hu.le).image _) ?_
      rintro _ ⟨ℓ, hℓ, rfl⟩
      have hℓ0 : 0 < ℓ := lt_of_lt_of_le (mul_pos hθ₀ hu) hℓ.1
      have hℓT : ℓ < T := hℓ.2.trans_lt hT
      have hfl : Int.floor (ℓ / T) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using (div_pos hℓ0 hT0).le,
          by simpa using (div_lt_one hT0).mpr hℓT⟩
      have hnlat : ¬ ∃ k : ℤ, ℓ = (k : ℝ) * T := by
        rintro ⟨k, hk⟩
        have : ℓ / T = (k : ℝ) := by rw [hk]; field_simp [hT0.ne']
        have hk0 : k = 0 := by rw [this, Int.floor_intCast] at hfl; exact hfl
        rw [hk0] at hk; simp at hk; linarith
      have h1e : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
      unfold poissonLimit; dsimp only
      rw [hTeq, if_neg hnlat, hfl, Int.cast_zero, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hℓ.1])) (by positivity)
    exact le_min hle1 hle2
  · refine le_csInf ((Set.nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨d, hd, rfl⟩
    exact (poissonSup_strict_lower hθ₀ hθ₁ hu hd).1.le

/-- Critical-line exponential `u`-decay: choosing calibrated regular AP spacings `d = 2 * pi / T`
with `T > u` close to `u` and large `m` yields
`inf_{n >= 1} c_crit(θ, u, n) <= min(1, (u / (1 - exp(-u))) * exp(-θ * u))` for all `θ in (0, 1)`
and `u > 0`, forcing exponential decay in `u` even when all frequencies satisfy `Re(lam_j) = 1`
and have equally spaced imaginary parts. -/
theorem critTuranConst_exp_u_decay {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    sInf ((fun n : ℕ => critTuranConst θ u n) '' Set.Ici 1) ≤
      min 1 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u)) := by
  have hbdd : BddBelow ((fun n : ℕ => critTuranConst θ u n) '' Set.Ici 1) :=
    ⟨0, by
      rintro _ ⟨n, _, rfl⟩
      exact (turanConst_nonneg hθ₁.le hu.le n).trans
        (turanConst_le_critTuranConst hθ₁.le hu.le n)⟩
  refine le_min ((csInf_le hbdd ⟨1, (le_rfl : 1 ≤ 1), rfl⟩).trans
    (critTuranConst_le_one hθ₁.le hu.le le_rfl))
    ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1eu : 0 < 1 - Real.exp (-u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hc : ContinuousAt (fun T : ℝ => (T / (1 - Real.exp (-T))) * Real.exp (-θ * u)) u :=
    (continuousAt_id.div
      (continuousAt_const.sub (Real.continuous_exp.comp continuous_neg).continuousAt)
      h1eu.ne').mul continuousAt_const
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hclose⟩ := hc (ε / 2) (half_pos hε)
  let T : ℝ := u + δ / 2
  have hT_gt : u < T := by simp only [T]; linarith
  have hT0 : 0 < T := hu.trans hT_gt
  have hT_val : (T / (1 - Real.exp (-T))) * Real.exp (-θ * u) ≤
      (u / (1 - Real.exp (-u))) * Real.exp (-θ * u) + ε / 2 := by
    have hdT : dist T u < δ := by
      simp only [T, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
    have := hclose hdT
    rw [Real.dist_eq, abs_lt] at this
    linarith
  let d : ℝ := 2 * Real.pi / T
  have hd : 0 < d := div_pos (mul_pos two_pos Real.pi_pos) hT0
  have hTeq : 2 * Real.pi / d = T := by simp only [d]; field_simp [hT0.ne', Real.pi_pos.ne']
  obtain ⟨K, hK, herr⟩ := regularAP_uniform_error hd (mul_pos hθ₀ hu)
    (by nlinarith : θ * u ≤ u) (by rwa [hTeq])
  let m : ℕ := Nat.ceil (2 * K / ε)
  have hKm : K / ((m + 1 : ℕ) : ℝ) ≤ ε / 2 := by
    have hm_ge : 2 * K / ε ≤ ((m + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ m)
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have := (div_le_iff₀ hε).mp hm_ge
    linarith
  have hcrit := (regularAPConfig_properties m hd).1
  refine (csInf_le hbdd ⟨2 * m + 1, (by omega : 1 ≤ 2 * m + 1), rfl⟩).trans
    ((critTuranConst_le_of_isCriticalLineAdmissible hθ₁.le hu.le hcrit).trans ?_)
  rw [normSup_le_iff hθ₁.le hu.le]
  intro ℓ hℓ
  have he := (herr m ℓ hℓ).2
  rw [hTeq, abs_le] at he
  have h1eT : 0 < 1 - Real.exp (-T) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hmono : (T / (1 - Real.exp (-T))) * Real.exp (-ℓ) ≤
      (T / (1 - Real.exp (-T))) * Real.exp (-θ * u) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hℓ.1])) (by positivity)
  linarith


/-! ## Section 6: Sharp dual phase transitions for two frequencies -/

/-- Polar-phase representation of `normExpSum lam ℓ ^ 2` for a two-frequency admissible tuple
`lam = (1, x + I * y)` with `x > 0` and `y > 0`. -/
private lemma two_freq_norm_sq {lam : Fin 2 → ℂ} (h0 : lam 0 = 1)
    {x y : ℝ} (hx : 0 < x) (h1 : lam 1 = (x : ℂ) + (y : ℂ) * Complex.I) (ℓ : ℝ) :
    let r : ℝ := Real.exp ((x - 1) * ℓ) / Real.sqrt (x ^ 2 + y ^ 2)
    let α : ℝ := Real.arctan (y / x)
    normExpSum lam ℓ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos (y * ℓ - α) := by
  intro r α
  have hsq_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hsq_pos
  have hcos_α : Real.cos α = x / Real.sqrt (x ^ 2 + y ^ 2) := by
    simp only [α, Real.cos_arctan]
    have hid : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx.ne']
    rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [hx.ne', hsqrt_pos.ne']
  have hsin_α : Real.sin α = y / Real.sqrt (x ^ 2 + y ^ 2) := by
    simp only [α, Real.sin_arctan]
    have hid : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp [hx.ne']
    rw [hid, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [hx.ne', hsqrt_pos.ne']
  have hterm : Complex.exp ((lam 1 - 1) * (ℓ : ℂ)) / lam 1 =
      ((r * Real.cos (y * ℓ - α) : ℝ) : ℂ) +
        ((r * Real.sin (y * ℓ - α) : ℝ) : ℂ) * Complex.I := by
    have hlam1_ne : lam 1 ≠ 0 := by
      intro h; have := congr_arg Complex.re (h1.symm.trans h); simp at this; linarith
    have hexp : Complex.exp ((lam 1 - 1) * (ℓ : ℂ)) =
        ((Real.exp ((x - 1) * ℓ) : ℝ) : ℂ) *
          ((Real.cos (y * ℓ) : ℂ) + (Real.sin (y * ℓ) : ℂ) * Complex.I) := by
      have harg : (lam 1 - 1) * (ℓ : ℂ) =
          (((x - 1) * ℓ : ℝ) : ℂ) + ((y * ℓ : ℝ) : ℂ) * Complex.I := by
        rw [h1]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.ofReal_exp, Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
    rw [div_eq_iff hlam1_ne, hexp, h1, Real.cos_sub, Real.sin_sub, hcos_α, hsin_α]
    have hss : Real.sqrt (x ^ 2 + y ^ 2) * Real.sqrt (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 :=
      Real.mul_self_sqrt hsq_pos.le
    simp only [r]
    have hss2 : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hsq_pos.le
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
      field_simp [hsqrt_pos.ne', hsq_pos.ne']
      rw [hss2]; ring
    · simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
      field_simp [hsqrt_pos.ne', hsq_pos.ne']
      rw [hss2]; ring
  rw [normExpSum_eq_norm_shifted, Fin.sum_univ_two, h0]
  simp only [sub_self, zero_mul, Complex.exp_zero, div_one, hterm]
  have hz : (1 : ℂ) + (((r * Real.cos (y * ℓ - α) : ℝ) : ℂ) +
        ((r * Real.sin (y * ℓ - α) : ℝ) : ℂ) * Complex.I) =
      ((1 + r * Real.cos (y * ℓ - α) : ℝ) : ℂ) +
        ((r * Real.sin (y * ℓ - α) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hsc := Real.sin_sq_add_cos_sq (y * ℓ - α)
  nlinarith [hsc]

/-- Phase-trapping lemma: if `φ₀ <= φ₁` and `cos φ < 0` for all `φ in [φ₀, φ₁]`, then both `φ₀`
and `φ₁` lie in a single open negative half-period `((2 * k + 1 / 2) * pi, (2 * k + 3 / 2) * pi)`
for some `k : Z`. -/
private lemma neg_cos_interval_trapped {φ₀ φ₁ : ℝ} (hφ : φ₀ ≤ φ₁)
    (hneg : ∀ φ ∈ Set.Icc φ₀ φ₁, Real.cos φ < 0) :
    ∃ k : ℤ, (2 * (k : ℝ) + 1 / 2) * Real.pi < φ₀ ∧
      φ₁ < (2 * (k : ℝ) + 3 / 2) * Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let m : ℤ := Int.floor ((φ₀ - Real.pi / 2) / Real.pi)
  have hm_lo : ((m : ℝ) + 1 / 2) * Real.pi ≤ φ₀ := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le ((φ₀ - Real.pi / 2) / Real.pi))
    linarith
  have hm_hi : φ₀ < ((m : ℝ) + 3 / 2) * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one ((φ₀ - Real.pi / 2) / Real.pi))
    linarith
  have hm_strict : ((m : ℝ) + 1 / 2) * Real.pi < φ₀ := by
    refine lt_of_le_of_ne hm_lo fun h => ?_
    have hc : Real.cos φ₀ < 0 := hneg φ₀ ⟨le_rfl, hφ⟩
    rw [← h] at hc
    have h0 : Real.cos (((m : ℝ) + 1 / 2) * Real.pi) = 0 := by
      have : ((m : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (m : ℝ) * Real.pi := by ring
      rw [this, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    linarith
  have hφ1_lt : φ₁ < ((m : ℝ) + 3 / 2) * Real.pi := by
    by_contra hge; push Not at hge
    have hmem : ((m : ℝ) + 3 / 2) * Real.pi ∈ Set.Icc φ₀ φ₁ := ⟨hm_hi.le, hge⟩
    have hc := hneg _ hmem
    have h0 : Real.cos (((m : ℝ) + 3 / 2) * Real.pi) = 0 := by
      have : ((m : ℝ) + 3 / 2) * Real.pi = Real.pi / 2 + ((m + 1 : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [this, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
    linarith
  have hm_even : ∃ k : ℤ, m = 2 * k := by
    rcases Int.even_or_odd m with ⟨k, hmk⟩ | ⟨k, hmk⟩
    · exact ⟨k, by omega⟩
    · exfalso
      have hmk' : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hmk
      have harg : φ₀ - (2 * (k : ℝ) + 2) * Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
        rw [hmk'] at hm_strict hm_hi
        exact ⟨by linarith, by linarith⟩
      have hpos : 0 < Real.cos (φ₀ - (2 * (k : ℝ) + 2) * Real.pi) :=
        Real.cos_pos_of_mem_Ioo harg
      have hper : Real.cos φ₀ = Real.cos (φ₀ - (2 * (k : ℝ) + 2) * Real.pi) := by
        have : φ₀ = (φ₀ - (2 * (k : ℝ) + 2) * Real.pi) + ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        conv_lhs => rw [this]
        exact Real.cos_add_int_mul_two_pi _ (k + 1)
      linarith [hneg φ₀ ⟨le_rfl, hφ⟩]
  obtain ⟨k, hmk⟩ := hm_even
  have hmk' : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hmk
  rw [hmk'] at hm_strict hφ1_lt
  exact ⟨k, by linarith, by linarith⟩

/-- Conjugation invariance of `normExpSum` and `normSup`. -/
private lemma normSup_conj {n : ℕ} (θ u : ℝ) (lam : Fin n → ℂ) :
    normSup θ u (fun j => starRingEnd ℂ (lam j)) = normSup θ u lam := by
  have hfn : normExpSum (fun j => starRingEnd ℂ (lam j)) = normExpSum lam := by
    ext ℓ
    simp only [normExpSum, expSum]
    congr 1
    have hsum : (∑ j : Fin n, Complex.exp (starRingEnd ℂ (lam j) * (ℓ : ℂ)) /
          starRingEnd ℂ (lam j)) =
        starRingEnd ℂ (∑ j : Fin n, Complex.exp (lam j * (ℓ : ℂ)) / lam j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    rw [hsum, Complex.norm_conj]
  simp [normSup, hfn]

/-- For `n = 2`, every admissible configuration satisfies the strict inequality `1 < M_{θ, u}(lam)`
when `θ in (0, 1 / 3]` (hence `c(θ, u, 2) = 1` for all `u > 0`), and satisfies
`sin(pi * (1 - θ) / (1 + θ)) < M_{θ, u}(lam)` when `θ in [1 / 3, 1)` (hence
`c(θ, u, 2) >= sin(pi * (1 - θ) / (1 + θ))` for all `u > 0`). -/
theorem turanConst_two_lower {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    (θ ≤ 1 / 3 →
      (∀ lam : Fin 2 → ℂ, IsAdmissible lam → 1 < normSup θ u lam) ∧
        turanConst θ u 2 = 1) ∧
    (1 / 3 ≤ θ →
      (∀ lam : Fin 2 → ℂ, IsAdmissible lam →
        Real.sin (Real.pi * (1 - θ) / (1 + θ)) < normSup θ u lam) ∧
        Real.sin (Real.pi * (1 - θ) / (1 + θ)) ≤ turanConst θ u 2) := by
  have hwlog_pos : ∀ (lam : Fin 2 → ℂ), IsAdmissible lam →
      (1 < normSup θ u lam) ∨
        ∃ x y : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 < y ∧
          let α : ℝ := Real.arctan (y / x)
          ∃ k : ℤ, 0 ≤ k ∧
            (2 * (k : ℝ) + 1 / 2) * Real.pi < y * (θ * u) - α ∧
            y * u - α < (2 * (k : ℝ) + 3 / 2) * Real.pi ∧
            |Real.sin (y * (θ * u) - α)| ≤ normSup θ u lam ∧
            |Real.sin (y * u - α)| ≤ normSup θ u lam := by
    intro lam hlam
    by_cases hgt : 1 < normSup θ u lam
    · exact Or.inl hgt
    right
    have hle1 : normSup θ u lam ≤ 1 := not_lt.mp hgt
    have hy_ne : (lam 1).im ≠ 0 := by
      intro hy0
      have hx : 0 < (lam 1).re := (hlam.2 1).1
      have h1eq : lam 1 = ((lam 1).re : ℂ) := Complex.ext rfl (by simpa using hy0)
      have hval : 1 < normExpSum lam u := by
        rw [normExpSum_eq_norm_shifted, Fin.sum_univ_two, hlam.1 0 rfl, h1eq]
        simp only [sub_self, zero_mul, Complex.exp_zero, div_one]
        have hreal : (1 : ℂ) + Complex.exp ((((lam 1).re : ℂ) - 1) * (u : ℂ)) / ((lam 1).re : ℂ) =
            ((1 + Real.exp (((lam 1).re - 1) * u) / (lam 1).re : ℝ) : ℂ) := by
          have : (((lam 1).re : ℂ) - 1) * (u : ℂ) = ((((lam 1).re - 1) * u : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, ← Complex.ofReal_exp]; push_cast; rfl
        have hpos : 0 < Real.exp (((lam 1).re - 1) * u) / (lam 1).re := by positivity
        rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have hmem_u : u ∈ Set.Icc (θ * u) u := ⟨by nlinarith, le_rfl⟩
      linarith [hval.trans_le (le_normSup_of_mem lam hmem_u)]
    let μ : Fin 2 → ℂ := if 0 < (lam 1).im then lam else fun j => starRingEnd ℂ (lam j)
    have hμ_sup : normSup θ u μ = normSup θ u lam := by
      simp only [μ]; split_ifs with h
      · rfl
      · exact normSup_conj θ u lam
    have hμ0 : μ 0 = 1 := by
      simp only [μ]; split_ifs <;> simp [hlam.1 0 rfl]
    let x : ℝ := (μ 1).re
    let y : ℝ := (μ 1).im
    have hx0 : 0 < x := by
      simp only [x, μ]; split_ifs <;> simpa using (hlam.2 1).1
    have hx1 : x ≤ 1 := by
      simp only [x, μ]; split_ifs <;> simpa using (hlam.2 1).2
    have hy0 : 0 < y := by
      simp only [y, μ]; split_ifs with h
      · exact h
      · simp only [Complex.conj_im, neg_pos]
        exact lt_of_le_of_ne (not_lt.mp h) hy_ne
    have hμ1 : μ 1 = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im (μ 1)).symm
    let α : ℝ := Real.arctan (y / x)
    have hα0 : 0 < α := Real.arctan_pos.mpr (div_pos hy0 hx0)
    have hα_hi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hcos_neg : ∀ φ ∈ Set.Icc (y * (θ * u) - α) (y * u - α), Real.cos φ < 0 := by
      intro φ hφ
      let ℓ : ℝ := (φ + α) / y
      have hℓ : ℓ ∈ Set.Icc (θ * u) u := by
        refine ⟨?_, ?_⟩
        · rw [le_div_iff₀ hy0]; linarith [hφ.1]
        · rw [div_le_iff₀ hy0]; linarith [hφ.2]
      have hφeq : y * ℓ - α = φ := by simp only [ℓ]; field_simp [hy0.ne']; ring
      have hsq := two_freq_norm_sq hμ0 hx0 hμ1 ℓ
      have hle : normExpSum μ ℓ ≤ 1 := (le_normSup_of_mem μ hℓ).trans (hμ_sup.le.trans hle1)
      have hsq_le : normExpSum μ ℓ ^ 2 ≤ 1 := by
        nlinarith [normExpSum_nonneg μ ℓ]
      let r : ℝ := Real.exp ((x - 1) * ℓ) / Real.sqrt (x ^ 2 + y ^ 2)
      have hr : 0 < r := by positivity
      change normExpSum μ ℓ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos (y * ℓ - α) at hsq
      rw [hφeq] at hsq
      have : 2 * r * Real.cos φ < 0 := by nlinarith [sq_pos_of_pos hr]
      nlinarith
    obtain ⟨k, hk_lo, hk_hi⟩ := neg_cos_interval_trapped (by nlinarith [mul_pos hy0 hu]) hcos_neg
    have hk_nn : 0 ≤ k := by
      by_contra hneg; push Not at hneg
      have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      have : y * u - α < -Real.pi / 2 := by nlinarith [Real.pi_pos]
      have : -Real.pi / 2 < y * u - α := by nlinarith [mul_pos hy0 hu]
      linarith
    have hsin_le : ∀ ℓ ∈ Set.Icc (θ * u) u, |Real.sin (y * ℓ - α)| ≤ normSup θ u lam := by
      intro ℓ hℓ
      have hsq := two_freq_norm_sq hμ0 hx0 hμ1 ℓ
      let r : ℝ := Real.exp ((x - 1) * ℓ) / Real.sqrt (x ^ 2 + y ^ 2)
      change normExpSum μ ℓ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos (y * ℓ - α) at hsq
      have hsc := Real.sin_sq_add_cos_sq (y * ℓ - α)
      have hge : Real.sin (y * ℓ - α) ^ 2 ≤ normExpSum μ ℓ ^ 2 := by
        have : 0 ≤ (r + Real.cos (y * ℓ - α)) ^ 2 := sq_nonneg _
        nlinarith
      have habs : |Real.sin (y * ℓ - α)| ≤ normExpSum μ ℓ := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (normExpSum_nonneg μ ℓ)]
        exact Real.sqrt_le_sqrt hge
      exact habs.trans ((le_normSup_of_mem μ hℓ).trans_eq hμ_sup)
    exact ⟨x, y, hx0, hx1, hy0, k, hk_nn, hk_lo, hk_hi,
      hsin_le (θ * u) ⟨le_rfl, by nlinarith⟩, hsin_le u ⟨by nlinarith, le_rfl⟩⟩
  have hthird : θ ≤ 1 / 3 → ∀ lam : Fin 2 → ℂ, IsAdmissible lam → 1 < normSup θ u lam := by
    intro hθ3 lam hlam
    rcases hwlog_pos lam hlam with hgt | ⟨x, y, hx0, _, hy0, k, hk_nn, hk_lo, hk_hi, _, _⟩
    · exact hgt
    · exfalso
      have hα0 : 0 < Real.arctan (y / x) := Real.arctan_pos.mpr (div_pos hy0 hx0)
      have hkr : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg_iff.mpr hk_nn
      have h1 : Real.pi / 2 < y * (θ * u) := by nlinarith [Real.pi_pos]
      have h2 : y * ((1 - θ) * u) < Real.pi := by linarith
      have h3 : 2 * (y * (θ * u)) ≤ y * ((1 - θ) * u) := by nlinarith [mul_pos hy0 hu]
      linarith
  have hge_third : 1 / 3 ≤ θ → ∀ lam : Fin 2 → ℂ, IsAdmissible lam →
      Real.sin (Real.pi * (1 - θ) / (1 + θ)) < normSup θ u lam := by
    intro hθ3 lam hlam
    rcases eq_or_lt_of_le hθ3 with rfl | hθ3_lt
    · have harg : Real.pi * (1 - (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ)) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
      exact hthird le_rfl lam hlam
    · have hsin_lt1 : Real.sin (Real.pi * (1 - θ) / (1 + θ)) < 1 := by
        have hlt : Real.pi * (1 - θ) / (1 + θ) < Real.pi / 2 := by
          rw [div_lt_div_iff₀ (by linarith) two_pos]; nlinarith [Real.pi_pos]
        have hpos : 0 < Real.pi * (1 - θ) / (1 + θ) :=
          div_pos (mul_pos Real.pi_pos (sub_pos.mpr hθ₁)) (by linarith)
        have hlt' := Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [hpos, Real.pi_pos]) le_rfl hlt
        rwa [Real.sin_pi_div_two] at hlt'
      rcases hwlog_pos lam hlam with hgt |
        ⟨x, y, hx0, _, hy0, k, hk_nn, hk_lo, hk_hi, hs_lo, hs_hi⟩
      · exact hsin_lt1.trans hgt
      · let α : ℝ := Real.arctan (y / x)
        have hα0 : 0 < α := Real.arctan_pos.mpr (div_pos hy0 hx0)
        have hkr : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg_iff.mpr hk_nn
        let δ₁ : ℝ := (y * (θ * u) - α) - (2 * (k : ℝ) + 1 / 2) * Real.pi
        let δ₂ : ℝ := (2 * (k : ℝ) + 3 / 2) * Real.pi - (y * u - α)
        have hδ₁ : 0 < δ₁ := sub_pos.mpr hk_lo
        have hδ₂ : 0 < δ₂ := sub_pos.mpr hk_hi
        have hsum : δ₁ + δ₂ = Real.pi - y * ((1 - θ) * u) := by simp only [δ₁, δ₂]; ring
        have hyθ : Real.pi / 2 + δ₁ < y * (θ * u) := by
          have : y * (θ * u) = (2 * (k : ℝ) + 1 / 2) * Real.pi + α + δ₁ := by simp only [δ₁]; ring
          nlinarith [Real.pi_pos]
        have hcomb : δ₁ + θ * δ₂ < (3 * θ - 1) / 2 * Real.pi := by
          have h1 : (1 - θ) * (Real.pi / 2 + δ₁) < θ * (y * ((1 - θ) * u)) := by
            have := mul_lt_mul_of_pos_left hyθ (sub_pos.mpr hθ₁)
            linarith
          have h2 : θ * (δ₁ + δ₂) = θ * Real.pi - θ * (y * ((1 - θ) * u)) := by rw [hsum]; ring
          linarith
        let δmin : ℝ := min δ₁ δ₂
        have hδmin_pos : 0 < δmin := lt_min hδ₁ hδ₂
        have hδmin_lt : δmin < Real.pi / 2 - Real.pi * (1 - θ) / (1 + θ) := by
          have h1 : (1 + θ) * δmin ≤ δ₁ + θ * δ₂ := by
            have := min_le_left δ₁ δ₂
            have := mul_le_mul_of_nonneg_left (min_le_right δ₁ δ₂) hθ₀.le
            linarith
          have h2 : δmin < (3 * θ - 1) / (2 * (1 + θ)) * Real.pi := by
            rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; linarith
          have h3 : (3 * θ - 1) / (2 * (1 + θ)) * Real.pi =
              Real.pi / 2 - Real.pi * (1 - θ) / (1 + θ) := by
            field_simp [show (1 + θ) ≠ 0 by linarith]; ring
          rwa [h3] at h2
        have hcos_gt : Real.sin (Real.pi * (1 - θ) / (1 + θ)) < Real.cos δmin := by
          have hgoal : Real.sin (Real.pi * (1 - θ) / (1 + θ)) =
              Real.cos (Real.pi / 2 - Real.pi * (1 - θ) / (1 + θ)) :=
            (Real.cos_pi_div_two_sub _).symm
          rw [hgoal]
          have hhi_le : Real.pi / 2 - Real.pi * (1 - θ) / (1 + θ) ≤ Real.pi := by
            have : 0 < Real.pi * (1 - θ) / (1 + θ) := by
              have : 0 < 1 - θ := sub_pos.mpr hθ₁; positivity
            linarith [Real.pi_pos]
          exact Real.strictAntiOn_cos ⟨hδmin_pos.le, hδmin_lt.le.trans hhi_le⟩
            ⟨(hδmin_pos.trans hδmin_lt).le, hhi_le⟩ hδmin_lt
        rcases le_total δ₁ δ₂ with hle | hle
        · have hm : δmin = δ₁ := min_eq_left hle
          rw [hm] at hcos_gt
          have hs_eq : |Real.sin (y * (θ * u) - α)| = Real.cos δ₁ := by
            have hrew : y * (θ * u) - α = (δ₁ + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
              simp only [δ₁]; ring
            rw [hrew, Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two,
              abs_of_pos ((Real.sin_nonneg_of_nonneg_of_le_pi
                (div_nonneg (mul_nonneg Real.pi_pos.le (sub_pos.mpr hθ₁).le) (by linarith))
                ((div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))).trans_lt
                hcos_gt)]
          exact hcos_gt.trans_le (hs_eq ▸ hs_lo)
        · have hm : δmin = δ₂ := min_eq_right hle
          rw [hm] at hcos_gt
          have hs_eq : |Real.sin (y * u - α)| = Real.cos δ₂ := by
            have hrew : y * u - α =
                (Real.pi / 2 - δ₂) + ((2 * k + 1 : ℤ) : ℝ) * Real.pi := by
              simp only [δ₂]; push_cast; ring
            rw [hrew, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
              one_mul, Real.sin_pi_div_two_sub,
              abs_of_pos ((Real.sin_nonneg_of_nonneg_of_le_pi
                (div_nonneg (mul_nonneg Real.pi_pos.le (sub_pos.mpr hθ₁).le) (by linarith))
                ((div_le_iff₀ (by linarith)).mpr (by nlinarith [Real.pi_pos]))).trans_lt
                hcos_gt)]
          exact hcos_gt.trans_le (hs_eq ▸ hs_hi)
  refine ⟨fun h3 => ⟨hthird h3, le_antisymm (turanConst_le_one hθ₁.le hu.le (by omega))
      ((le_turanConst_iff hθ₁.le hu.le).mpr fun lam hlam => (hthird h3 lam hlam).le)⟩,
    fun h3 => ⟨hge_third h3,
      (le_turanConst_iff hθ₁.le hu.le).mpr fun lam hlam => (hge_third h3 lam hlam).le⟩⟩

/-- Eventual strict cancellation `c(θ, u, 2) < 1` for every `θ in (1 / 3, 1)`, completing the
exact threshold characterization `(forall u > 0, c(θ, u, 2) = 1) <-> θ <= 1 / 3`. -/
theorem turanConst_two_eventually_lt_one {θ : ℝ} (hθ₃ : 1 / 3 < θ) (hθ₁ : θ < 1) :
    ∃ U : ℝ, 1 ≤ U ∧ ∃ c < 1, ∀ u : ℝ, U ≤ u → turanConst θ u 2 ≤ c := by
  have hθ₀ : 0 < θ := by linarith
  let δ : ℝ := (3 * θ - 1) / (2 * (1 + θ)) * Real.pi
  have hδ₀ : 0 < δ := mul_pos (div_pos (by linarith) (by linarith)) Real.pi_pos
  have hδ_hi : δ < Real.pi / 2 := by
    have : (3 * θ - 1) / (2 * (1 + θ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) two_pos]; linarith
    nlinarith [Real.pi_pos]
  let sd : ℝ := Real.sin (δ / 2)
  have hsd₀ : 0 < sd := Real.sin_pos_of_pos_of_lt_pi (half_pos hδ₀) (by linarith)
  have hsd₁ : sd < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl (by linarith)
  let s : ℝ := -Real.log sd / θ
  have hs₀ : 0 < s := div_pos (neg_pos.mpr (Real.log_neg hsd₀ hsd₁)) hθ₀
  have hesθ : Real.exp (-s * θ) = sd := by
    have : -s * θ = Real.log sd := by simp only [s]; field_simp [hθ₀.ne']
    rw [this, Real.exp_log hsd₀]
  have hes_lt : Real.exp (-s) < sd := by
    rw [← hesθ]; exact Real.exp_lt_exp.mpr (by nlinarith)
  let ω : ℝ := 2 * Real.pi / (1 + θ)
  have hω₀ : 0 < ω := div_pos (mul_pos two_pos Real.pi_pos) (by linarith)
  let U : ℝ := max 1 (max (3 * s) (4 * ω / δ))
  have hc_val_lt : 1 - (1 / 4) * Real.exp (-2 * s) < 1 := by
    have : 0 < Real.exp (-2 * s) := Real.exp_pos _; linarith
  have hc_val_pos : 0 < 1 - (1 / 4) * Real.exp (-2 * s) := by
    have : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith
  refine ⟨U, le_max_left _ _, Real.sqrt (1 - (1 / 4) * Real.exp (-2 * s)),
    by simpa using Real.sqrt_lt_sqrt hc_val_pos.le hc_val_lt, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu3s : 3 * s ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hu
  have huω : 4 * ω / δ ≤ u := ((le_max_right _ _).trans (le_max_right _ _)).trans hu
  have hupos : 0 < u := by linarith
  let x : ℝ := 1 - s / u
  let y : ℝ := ω / u
  have hx_23 : 2 / 3 ≤ x := by
    simp only [x]
    have : s / u ≤ 1 / 3 := by rw [div_le_div_iff₀ hupos (by norm_num)]; linarith
    linarith
  have hx0 : 0 < x := by linarith
  have hx1 : x ≤ 1 := by simp only [x]; linarith [div_pos hs₀ hupos]
  have hy0 : 0 < y := div_pos hω₀ hupos
  let lam : Fin 2 → ℂ := fun j => if j.val = 0 then 1 else (x : ℂ) + (y : ℂ) * Complex.I
  have hlam : IsAdmissible lam := by
    refine ⟨fun i hi => by dsimp only [lam]; rw [if_pos hi], fun j => ?_⟩
    fin_cases j <;> simp [lam, hx0, hx1]
  refine (turanConst_le_of_isAdmissible hθ₁.le hupos.le hlam).trans ?_
  rw [normSup_le_iff hθ₁.le hupos.le]
  intro ℓ hℓ
  let α : ℝ := Real.arctan (y / x)
  have hα_lt : α ≤ δ / 2 := by
    have h1 : α ≤ y / x := by
      have ht : 0 < y / x := div_pos hy0 hx0
      obtain ⟨c, _, h⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun z => 1 / (1 + z ^ 2)) ht
        Real.continuous_arctan.continuousOn fun z _ => Real.hasDerivAt_arctan z
      have hle : 1 / (1 + c ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith [sq_nonneg c]) (by positivity)
      have : Real.arctan (y / x) - Real.arctan 0 = (1 / (1 + c ^ 2)) * (y / x - 0) :=
        (div_eq_iff (by linarith : y / x - 0 ≠ 0)).mp h.symm
      rw [Real.arctan_zero, sub_zero, sub_zero] at this
      nlinarith
    have h2 : y / x ≤ 2 * ω / u := by
      simp only [y, div_div]
      have hu2 : u / 2 ≤ u * x := by
        have := mul_le_mul_of_nonneg_left hx_23 hupos.le; linarith
      calc ω / (u * x) ≤ ω / (u / 2) := div_le_div_of_nonneg_left hω₀.le (half_pos hupos) hu2
        _ = 2 * ω / u := by ring
    have h3 : 2 * ω / u ≤ δ / 2 := by
      rw [div_le_div_iff₀ hupos two_pos]
      have := (div_le_iff₀ hδ₀).mp huω; linarith
    exact h1.trans (h2.trans h3)
  have hφ_lo : Real.pi / 2 + δ / 2 ≤ y * ℓ - α := by
    have hyℓ : ω * θ ≤ y * ℓ := by
      have : y * (θ * u) = ω * θ := by simp only [y]; field_simp [hupos.ne']
      nlinarith [hℓ.1]
    have hid : ω * θ = Real.pi / 2 + δ := by
      simp only [ω, δ]; field_simp [show (1 + θ) ≠ 0 by linarith]; ring
    linarith
  have hφ_hi : y * ℓ - α ≤ 3 * Real.pi / 2 - δ := by
    have hyℓ : y * ℓ ≤ ω := by
      have : y * u = ω := by simp only [y]; field_simp [hupos.ne']
      nlinarith [hℓ.2]
    have hid : ω = 3 * Real.pi / 2 - δ := by
      simp only [ω, δ]; field_simp [show (1 + θ) ≠ 0 by linarith]; ring
    have : 0 < α := Real.arctan_pos.mpr (div_pos hy0 hx0)
    linarith
  have hcos_le : Real.cos (y * ℓ - α) ≤ -sd := by
    by_cases hpi : y * ℓ - α ≤ Real.pi
    · have h := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, hpi⟩ hφ_lo
      rwa [add_comm (Real.pi / 2), Real.cos_add_pi_div_two] at h
    · push Not at hpi
      have hsym : Real.cos (y * ℓ - α) = Real.cos (2 * Real.pi - (y * ℓ - α)) := by
        exact (Real.cos_two_pi_sub (y * ℓ - α)).symm
      rw [hsym]
      have h := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ (show Real.pi / 2 + δ / 2 ≤ 2 * Real.pi - (y * ℓ - α) by
          linarith)
      rwa [add_comm (Real.pi / 2), Real.cos_add_pi_div_two] at h
  let r : ℝ := Real.exp ((x - 1) * ℓ) / Real.sqrt (x ^ 2 + y ^ 2)
  have hr0 : 0 < r := by positivity
  have hsq := two_freq_norm_sq (lam := lam) rfl hx0 rfl ℓ
  change normExpSum lam ℓ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos (y * ℓ - α) at hsq
  have hsqrt_ge : x ≤ Real.sqrt (x ^ 2 + y ^ 2) :=
    (Real.sqrt_sq hx0.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg y]))
  have hsqrt_le : Real.sqrt (x ^ 2 + y ^ 2) ≤ 2 := by
    have h4 : x ^ 2 + y ^ 2 ≤ 4 := by
      have hxsq : x ^ 2 ≤ 1 := by
        calc x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hx0.le hx1 2
          _ = 1 := one_pow 2
      have hy1 : y ≤ 1 := by
        have hδ2 : δ ≤ 2 := hδ_hi.le.trans (by linarith [Real.pi_le_four])
        have h1 : 4 * ω ≤ u * δ := (div_le_iff₀ hδ₀).mp huω
        have h2 : u * δ ≤ u * 2 := mul_le_mul_of_nonneg_left hδ2 hupos.le
        exact (div_le_one hupos).mpr (by linarith)
      have hysq : y ^ 2 ≤ 1 := (pow_le_pow_left₀ hy0.le hy1 2).trans_eq (one_pow 2)
      linarith
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
    exact (Real.sqrt_le_sqrt h4).trans_eq hs4
  have hx1_eq : x - 1 = -(s / u) := by simp only [x]; ring
  have hxneg : x - 1 ≤ 0 := by rw [hx1_eq]; linarith [div_pos hs₀ hupos]
  have hr_hi : r ≤ (3 / 2) * sd := by
    have hexp_le : Real.exp ((x - 1) * ℓ) ≤ sd := by
      rw [← hesθ]; refine Real.exp_le_exp.mpr ?_
      have h1 : (x - 1) * ℓ ≤ (x - 1) * (θ * u) := mul_le_mul_of_nonpos_left hℓ.1 hxneg
      have h2 : (x - 1) * (θ * u) = -s * θ := by rw [hx1_eq]; field_simp [hupos.ne']
      linarith
    calc r ≤ Real.exp ((x - 1) * ℓ) / x :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hx0 hsqrt_ge
      _ ≤ sd / (2 / 3) := div_le_div₀ hsd₀.le hexp_le (by norm_num) hx_23
      _ = (3 / 2) * sd := by ring
  have hr_lo : Real.exp (-s) / 2 ≤ r := by
    have hexp_ge : Real.exp (-s) ≤ Real.exp ((x - 1) * ℓ) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (x - 1) * u ≤ (x - 1) * ℓ := mul_le_mul_of_nonpos_left hℓ.2 hxneg
      have h2 : (x - 1) * u = -s := by rw [hx1_eq]; field_simp [hupos.ne']
      linarith
    exact div_le_div₀ (Real.exp_pos _).le hexp_ge (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
  have hsq_le : normExpSum lam ℓ ^ 2 ≤ 1 - (1 / 4) * Real.exp (-2 * s) := by
    have h1 : normExpSum lam ℓ ^ 2 ≤ 1 - r * (2 * sd - r) := by
      have hm : 2 * r * Real.cos (y * ℓ - α) ≤ 2 * r * (-sd) :=
        mul_le_mul_of_nonneg_left hcos_le (by linarith)
      linarith [hsq]
    have h2 : (Real.exp (-s) / 2) * (sd / 2) ≤ r * (2 * sd - r) :=
      mul_le_mul hr_lo (by linarith) (by positivity) hr0.le
    have h3 : (1 / 4) * Real.exp (-2 * s) ≤ (Real.exp (-s) / 2) * (sd / 2) := by
      have he2 : Real.exp (-2 * s) = Real.exp (-s) * Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hm := mul_le_mul_of_nonneg_left hes_lt.le (Real.exp_pos (-s)).le
      rw [he2]; linarith
    linarith
  rw [← Real.sqrt_sq (normExpSum_nonneg lam ℓ)]
  exact Real.sqrt_le_sqrt hsq_le

/-- Exact phase-transition equivalence for `c(θ, u, 2)` at `θ = 1 / 3`. -/
theorem turanConst_two_eq_one_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∀ u : ℝ, 0 < u → turanConst θ u 2 = 1) ↔ θ ≤ 1 / 3 := by
  constructor
  · intro h
    by_contra hgt; push Not at hgt
    obtain ⟨U, hU1, c, hc1, hle⟩ := turanConst_two_eventually_lt_one hgt hθ₁
    have := hle U le_rfl
    rw [h U (by linarith)] at this
    linarith
  · intro h u hu
    exact (turanConst_two_lower hθ₀ hθ₁ hu).1 h |>.2

/-- Elementary triple-angle and quasiconcavity inequalities driving the exact critical-line `n = 2`
threshold `θ = 1 / 2` and sharp lower bound `2 * sin(pi * (1 - θ) / (2 * (1 + θ)))`. -/
private lemma sin_lt_half_sin_three_mul {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < Real.pi / 6) :
    Real.sin t < Real.sin (3 * t) / 2 := by
  have hid : Real.sin (3 * t) - 2 * Real.sin t = Real.sin t * (1 - 4 * Real.sin t ^ 2) := by
    rw [Real.sin_three_mul]; ring
  have hs0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht₀ (by linarith)
  have hs_half : Real.sin t < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) ht₁
  have hsq : 4 * Real.sin t ^ 2 < 1 := by nlinarith
  have hpos : 0 < Real.sin (3 * t) - 2 * Real.sin t := by rw [hid]; exact mul_pos hs0 (by linarith)
  linarith

private lemma crit_two_quasiconcave_ineq {a g₀ : ℝ} (ha₀ : 0 < a) (ha₁ : a < Real.pi / 2)
    (hg₀ : 0 < g₀) (hg₁ : g₀ < Real.pi / 3) :
    4 * Real.sin (g₀ / 2) ^ 2 <
      (1 - Real.cos a) ^ 2 + 4 * Real.cos a * Real.sin (g₀ * (1 + a / Real.pi) / 2) ^ 2 := by
  let c : ℝ := 1 + a / Real.pi
  have hc1 : 1 < c := by simp only [c]; linarith [div_pos ha₀ Real.pi_pos]
  have hc32 : c < 3 / 2 := by
    simp only [c]
    have : a / Real.pi < 1 / 2 := by rw [div_lt_div_iff₀ Real.pi_pos two_pos]; linarith
    linarith
  have hca_pos : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha₁⟩
  have hca_lt1 : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ha₀.le, by linarith⟩ ha₀
  let H : ℝ → ℝ := fun u =>
    Real.cos a ^ 2 - 1 + 2 * Real.cos u - 2 * Real.cos a * Real.cos (c * u)
  have hH_eq : H g₀ = (1 - Real.cos a) ^ 2 +
      4 * Real.cos a * Real.sin (g₀ * c / 2) ^ 2 - 4 * Real.sin (g₀ / 2) ^ 2 := by
    have hcos1 : Real.cos g₀ = 1 - 2 * Real.sin (g₀ / 2) ^ 2 := by
      have h := Real.cos_two_mul (g₀ / 2)
      have hsc := Real.sin_sq_add_cos_sq (g₀ / 2)
      rw [show 2 * (g₀ / 2) = g₀ by ring] at h
      linarith
    have hcos2 : Real.cos (c * g₀) = 1 - 2 * Real.sin (g₀ * c / 2) ^ 2 := by
      have h := Real.cos_two_mul (g₀ * c / 2)
      have hsc := Real.sin_sq_add_cos_sq (g₀ * c / 2)
      rw [show 2 * (g₀ * c / 2) = c * g₀ by ring] at h
      linarith
    simp only [H, hcos1, hcos2]; ring
  suffices hpos : 0 < H g₀ by linarith
  have hH0 : 0 < H 0 := by
    simp only [H, mul_zero, Real.cos_zero]
    have : Real.cos a ^ 2 - 1 + 2 * 1 - 2 * Real.cos a * 1 = (1 - Real.cos a) ^ 2 := by ring
    rw [this]; exact sq_pos_of_pos (by linarith)
  have hH1 : 0 < H (Real.pi / 3) := by
    have hcpi : c * (Real.pi / 3) = Real.pi / 3 + a / 3 := by
      simp only [c]; field_simp [Real.pi_pos.ne']
    let t : ℝ := Real.pi / 6 - a / 3
    have ht0 : 0 < t := by simp only [t]; linarith
    have ht1 : t < Real.pi / 6 := by simp only [t]; linarith
    have hca_eq : Real.cos a = Real.sin (3 * t) := by
      have : 3 * t = Real.pi / 2 - a := by simp only [t]; ring
      rw [this, Real.sin_pi_div_two_sub]
    have hcc_eq : Real.cos (Real.pi / 3 + a / 3) = Real.sin t := by
      have : Real.pi / 3 + a / 3 = Real.pi / 2 - t := by simp only [t]; ring
      rw [this, Real.cos_pi_div_two_sub]
    simp only [H, Real.cos_pi_div_three, hcpi, hcc_eq]
    have hfac : Real.cos a ^ 2 - 1 + 2 * (1 / 2) - 2 * Real.cos a * Real.sin t =
        Real.cos a * (Real.sin (3 * t) - 2 * Real.sin t) := by rw [← hca_eq]; ring
    rw [hfac]
    exact mul_pos hca_pos (by linarith [sin_lt_half_sin_three_mul ht0 ht1])
  have htan : ∀ u ∈ Set.Ioo (0 : ℝ) (Real.pi / 3), c * Real.tan u < Real.tan (c * u) := by
    intro u hu
    let k : ℝ → ℝ := fun s => Real.tan (c * s) - c * Real.tan s
    have hk_d : ∀ s ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt k (c * ((Real.cos (c * s) ^ 2)⁻¹ - (Real.cos s ^ 2)⁻¹)) s := by
      intro s hs
      have hcs : Real.cos s ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos],
          by linarith [hs.2, hu.2]⟩).ne'
      have hccs : Real.cos (c * s) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_nonneg (by linarith : 0 ≤ c) hs.1, Real.pi_pos],
          by nlinarith [hs.2, hu.2, hc32, Real.pi_pos]⟩).ne'
      have h1 : HasDerivAt (fun x : ℝ => Real.tan (c * x))
          (c * (Real.cos (c * s) ^ 2)⁻¹) s := by
        refine ((Real.hasDerivAt_tan hccs).comp s ((hasDerivAt_id' s).const_mul c)).congr_deriv ?_
        simp only [one_div]; ring
      have h2 : HasDerivAt (fun x : ℝ => c * Real.tan x) (c * (Real.cos s ^ 2)⁻¹) s := by
        simpa only [one_div] using (Real.hasDerivAt_tan hcs).const_mul c
      exact (h1.fun_sub h2).congr_deriv (by ring)
    have hk_cont : ContinuousOn k (Set.Icc 0 u) := fun s hs =>
      (hk_d s hs).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope k _ hu.1 hk_cont
      fun s hs => hk_d s ⟨hs.1.le, hs.2.le⟩
    have hcξ_lt : Real.cos (c * ξ) < Real.cos ξ :=
      Real.strictAntiOn_cos ⟨hξ.1.le, by linarith [hξ.2, hu.2]⟩
        ⟨(mul_pos (by linarith) hξ.1).le, by nlinarith [hξ.2, hu.2, hc32, Real.pi_pos]⟩
        (by nlinarith [hξ.1, hc1])
    have hccξ_pos : 0 < Real.cos (c * ξ) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [hξ.1, hc1, Real.pi_pos], by nlinarith [hξ.2, hu.2, hc32, Real.pi_pos]⟩
    have hsq_lt : Real.cos (c * ξ) ^ 2 < Real.cos ξ ^ 2 :=
      pow_lt_pow_left₀ hcξ_lt hccξ_pos.le two_ne_zero
    have hinv_gt : (Real.cos ξ ^ 2)⁻¹ < (Real.cos (c * ξ) ^ 2)⁻¹ :=
      inv_strictAnti₀ (sq_pos_of_pos hccξ_pos) hsq_lt
    have hd_pos : 0 < c * ((Real.cos (c * ξ) ^ 2)⁻¹ - (Real.cos ξ ^ 2)⁻¹) :=
      mul_pos (by linarith) (sub_pos.mpr hinv_gt)
    have hk0 : k 0 = 0 := by simp [k]
    have : k u - k 0 = c * ((Real.cos (c * ξ) ^ 2)⁻¹ - (Real.cos ξ ^ 2)⁻¹) * (u - 0) :=
      (div_eq_iff (sub_ne_zero.mpr hu.1.ne')).mp hmv.symm
    rw [hk0, sub_zero, sub_zero] at this
    have hku : 0 < k u := by linarith [mul_pos hd_pos hu.1]
    simp only [k] at hku; linarith
  have hq_anti : StrictAntiOn (fun u : ℝ => Real.sin (c * u) / Real.sin u)
      (Set.Ioc 0 (Real.pi / 3)) := by
    intro u₁ hu₁ u₂ hu₂ hlt
    have hqd : ∀ s ∈ Set.Ioo u₁ u₂,
        HasDerivAt (fun u : ℝ => Real.sin (c * u) / Real.sin u)
          ((c * Real.cos (c * s) * Real.sin s - Real.sin (c * s) * Real.cos s) /
            Real.sin s ^ 2) s := by
      intro s hs
      have hs_nz : Real.sin s ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (hu₁.1.trans hs.1)
          (by linarith [hs.2, hu₂.2])).ne'
      have h1 : HasDerivAt (fun u : ℝ => Real.sin (c * u)) (c * Real.cos (c * s)) s := by
        convert ((hasDerivAt_id' s).const_mul c).sin using 1; ring
      exact h1.div (Real.hasDerivAt_sin s) hs_nz
    have hq_cont : ContinuousOn (fun u : ℝ => Real.sin (c * u) / Real.sin u) (Set.Icc u₁ u₂) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
        Real.continuous_sin.continuousOn fun s hs =>
          (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hu₁.1 hs.1)
            (by linarith [hs.2, hu₂.2])).ne'
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope _ _ hlt hq_cont hqd
    have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) (Real.pi / 3) :=
      ⟨hu₁.1.trans hξ.1, lt_of_lt_of_le hξ.2 hu₂.2⟩
    have hcξ : 0 < Real.cos ξ := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hξ_mem.1, Real.pi_pos], by linarith [hξ_mem.2]⟩
    have hccξ : 0 < Real.cos (c * ξ) := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [hξ_mem.1, hc1, Real.pi_pos], by nlinarith [hξ_mem.2, hc32, Real.pi_pos]⟩
    have hsξ : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ_mem.1 (by linarith [hξ_mem.2])
    have ht := htan ξ hξ_mem
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, mul_div_assoc',
      div_lt_div_iff₀ hcξ hccξ] at ht
    have hd_neg : (c * Real.cos (c * ξ) * Real.sin ξ - Real.sin (c * ξ) * Real.cos ξ) /
        Real.sin ξ ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hsξ)
    have := (div_neg_iff_num (sub_pos.mpr hlt)).mp (hmv ▸ hd_neg)
    linarith
  let H' : ℝ → ℝ := fun u => -2 * Real.sin u + 2 * c * Real.cos a * Real.sin (c * u)
  have hHd : ∀ u : ℝ, HasDerivAt H (H' u) u := by
    intro u
    have h1 : HasDerivAt (fun s : ℝ => 2 * Real.cos s) (-2 * Real.sin u) u := by
      refine ((Real.hasDerivAt_cos u).const_mul 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.cos (c * s)) (-c * Real.sin (c * u)) u := by
      refine (((hasDerivAt_id' u).const_mul c).cos).congr_deriv (by ring)
    exact (((hasDerivAt_const u (Real.cos a ^ 2 - 1)).fun_add h1).fun_sub
      (h2.const_mul (2 * Real.cos a))).congr_deriv (by dsimp only [H']; ring)
  have hHcont : Continuous H := by fun_prop
  by_cases hsign : 0 ≤ H' g₀
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope H H' hg₀ hHcont.continuousOn
      fun u _ => hHd u
    have hq_gt := hq_anti ⟨hξ.1, (hξ.2.trans hg₁).le⟩ ⟨hg₀, hg₁.le⟩ hξ.2
    have hsξ : 0 < Real.sin ξ := Real.sin_pos_of_pos_of_lt_pi hξ.1 (by linarith [hξ.2, hg₁])
    have hsg : 0 < Real.sin g₀ := Real.sin_pos_of_pos_of_lt_pi hg₀ (by linarith)
    have hfac_g : 1 ≤ c * Real.cos a * (Real.sin (c * g₀) / Real.sin g₀) := by
      have hH'eq : H' g₀ = 2 * c * Real.cos a * Real.sin (c * g₀) - 2 * Real.sin g₀ := by
        dsimp only [H']; ring
      have hge : Real.sin g₀ ≤ c * Real.cos a * Real.sin (c * g₀) := by linarith
      rw [mul_div_assoc', le_div_iff₀ hsg]; linarith
    have hfac_ξ : 1 < c * Real.cos a * (Real.sin (c * ξ) / Real.sin ξ) :=
      lt_of_le_of_lt hfac_g (mul_lt_mul_of_pos_left hq_gt (by positivity))
    have hH'ξ : 0 < H' ξ := by
      rw [mul_div_assoc', one_lt_div hsξ] at hfac_ξ
      dsimp only [H']; linarith
    have := (div_pos_iff_num (show g₀ - 0 > 0 by linarith)).mp (hmv ▸ hH'ξ)
    linarith
  · push Not at hsign
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope H H' hg₁ hHcont.continuousOn
      fun u _ => hHd u
    have hq_lt := hq_anti ⟨hg₀, hg₁.le⟩ ⟨hg₀.trans hξ.1, hξ.2.le⟩ hξ.1
    have hsξ : 0 < Real.sin ξ :=
      Real.sin_pos_of_pos_of_lt_pi (hg₀.trans hξ.1) (by linarith [hξ.2])
    have hsg : 0 < Real.sin g₀ := Real.sin_pos_of_pos_of_lt_pi hg₀ (by linarith)
    have hfac_g : c * Real.cos a * (Real.sin (c * g₀) / Real.sin g₀) < 1 := by
      have hlt : c * Real.cos a * Real.sin (c * g₀) < Real.sin g₀ := by
        dsimp only [H'] at hsign; linarith
      rw [mul_div_assoc', div_lt_one hsg]; exact hlt
    have hfac_ξ : c * Real.cos a * (Real.sin (c * ξ) / Real.sin ξ) < 1 :=
      (mul_lt_mul_of_pos_left hq_lt (by positivity)).trans hfac_g
    have hH'ξ : H' ξ < 0 := by
      rw [mul_div_assoc', div_lt_one hsξ] at hfac_ξ
      dsimp only [H']; linarith
    have hdiff := (div_neg_iff_num (sub_pos.mpr hg₁)).mp (hmv ▸ hH'ξ)
    linarith

/-- Sharp critical-line `n = 2` lower bounds: for `θ in (0, 1 / 2]` every critical-line admissible
configuration satisfies `1 < M_{θ, u}(lam)` (hence `c_crit(θ, u, 2) = 1` for all `u > 0`), and for
`θ in [1 / 2, 1)` every critical-line admissible configuration satisfies
`2 * sin(pi * (1 - θ) / (2 * (1 + θ))) < M_{θ, u}(lam)` (hence
`c_crit(θ, u, 2) >= 2 * sin(pi * (1 - θ) / (2 * (1 + θ)))` for all `u > 0`). -/
private lemma crit_two_phase_dichotomy {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    (lam : Fin 2 → ℂ) (hlam : IsCriticalLineAdmissible lam) :
    (1 < normSup θ u lam) ∨
      ∃ y : ℝ, 0 < y ∧
        let α : ℝ := Real.arctan y
        let r : ℝ := Real.cos α
        (∀ φ ∈ Set.Icc (y * (θ * u) - α) (y * u - α), Real.cos φ ≤ -r / 2) ∧
        ∃ k : ℤ, 0 ≤ k ∧
          (2 * (k : ℝ) + 1 / 2) * Real.pi < y * (θ * u) - α ∧
          y * u - α < (2 * (k : ℝ) + 3 / 2) * Real.pi ∧
          1 + r ^ 2 + 2 * r * Real.cos (y * (θ * u) - α) ≤ normSup θ u lam ^ 2 ∧
          1 + r ^ 2 + 2 * r * Real.cos (y * u - α) ≤ normSup θ u lam ^ 2 := by
  by_cases hgt : 1 < normSup θ u lam
  · exact Or.inl hgt
  right
  have hle1 : normSup θ u lam ≤ 1 := not_lt.mp hgt
  have hy_ne : (lam 1).im ≠ 0 := by
    intro hy0
    have h1eq : lam 1 = 1 := Complex.ext (by simpa using hlam.2 1) (by simpa using hy0)
    have hval : normExpSum lam u = 2 := by
      rw [normExpSum_eq_norm_shifted, Fin.sum_univ_two, hlam.1 0 rfl, h1eq]
      norm_num
    have hmem_u : u ∈ Set.Icc (θ * u) u := ⟨by nlinarith, le_rfl⟩
    linarith [le_normSup_of_mem lam hmem_u]
  let μ : Fin 2 → ℂ := if 0 < (lam 1).im then lam else fun j => starRingEnd ℂ (lam j)
  have hμ_sup : normSup θ u μ = normSup θ u lam := by
    simp only [μ]; split_ifs
    · rfl
    · exact normSup_conj θ u lam
  have hμ0 : μ 0 = 1 := by simp only [μ]; split_ifs <;> simp [hlam.1 0 rfl]
  have hμ1_re : (μ 1).re = 1 := by simp only [μ]; split_ifs <;> simpa using hlam.2 1
  let y : ℝ := (μ 1).im
  have hy0 : 0 < y := by
    simp only [y, μ]; split_ifs with h
    · exact h
    · simp only [Complex.conj_im, neg_pos]; exact lt_of_le_of_ne (not_lt.mp h) hy_ne
  have hμ1 : μ 1 = ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
    have := (Complex.re_add_im (μ 1)).symm; rwa [hμ1_re] at this
  let α : ℝ := Real.arctan y
  let r : ℝ := Real.cos α
  have hr_pos : 0 < r := Real.cos_pos_of_mem_Ioo
    ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
  have hsq_eq : ∀ ℓ : ℝ, normExpSum μ ℓ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos (y * ℓ - α) := by
    intro ℓ
    have h := two_freq_norm_sq hμ0 one_pos hμ1 ℓ
    have hreq : Real.exp ((1 - 1) * ℓ) / Real.sqrt (1 ^ 2 + y ^ 2) = r := by
      simp only [sub_self, zero_mul, Real.exp_zero, one_pow, r, α, Real.cos_arctan]
    simpa only [div_one, hreq] using h
  have hcos_le : ∀ φ ∈ Set.Icc (y * (θ * u) - α) (y * u - α), Real.cos φ ≤ -r / 2 := by
    intro φ hφ
    let ℓ : ℝ := (φ + α) / y
    have hℓ : ℓ ∈ Set.Icc (θ * u) u :=
      ⟨(le_div_iff₀ hy0).mpr (by linarith [hφ.1]), (div_le_iff₀ hy0).mpr (by linarith [hφ.2])⟩
    have hφeq : y * ℓ - α = φ := by simp only [ℓ]; field_simp [hy0.ne']; ring
    have hle : normExpSum μ ℓ ≤ 1 := (le_normSup_of_mem μ hℓ).trans (hμ_sup.le.trans hle1)
    have hsq : 1 + r ^ 2 + 2 * r * Real.cos φ ≤ 1 := by
      rw [← hφeq, ← hsq_eq ℓ]; nlinarith [normExpSum_nonneg μ ℓ]
    have h1 : 2 * r * Real.cos φ ≤ -r ^ 2 := by linarith
    have h2 : Real.cos φ ≤ -r ^ 2 / (2 * r) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    exact h2.trans_eq (by field_simp [hr_pos.ne'])
  have hcos_neg : ∀ φ ∈ Set.Icc (y * (θ * u) - α) (y * u - α), Real.cos φ < 0 :=
    fun φ hφ => (hcos_le φ hφ).trans_lt (by linarith)
  obtain ⟨k, hk_lo, hk_hi⟩ := neg_cos_interval_trapped (by nlinarith [mul_pos hy0 hu]) hcos_neg
  have hk_nn : 0 ≤ k := by
    by_contra hneg; push Not at hneg
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    have hα_hi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two y
    nlinarith [Real.pi_pos, mul_pos hy0 hu]
  have hend : ∀ ℓ ∈ Set.Icc (θ * u) u,
      1 + r ^ 2 + 2 * r * Real.cos (y * ℓ - α) ≤ normSup θ u lam ^ 2 := by
    intro ℓ hℓ
    rw [← hsq_eq ℓ, ← hμ_sup]
    exact pow_le_pow_left₀ (normExpSum_nonneg μ ℓ) (le_normSup_of_mem μ hℓ) 2
  exact ⟨y, hy0, hcos_le, k, hk_nn, hk_lo, hk_hi,
    hend (θ * u) ⟨le_rfl, by nlinarith⟩, hend u ⟨by nlinarith, le_rfl⟩⟩

theorem critTuranConst_two_lower {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    (θ ≤ 1 / 2 →
      (∀ lam : Fin 2 → ℂ, IsCriticalLineAdmissible lam → 1 < normSup θ u lam) ∧
        critTuranConst θ u 2 = 1) ∧
    (1 / 2 ≤ θ →
      (∀ lam : Fin 2 → ℂ, IsCriticalLineAdmissible lam →
        2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) < normSup θ u lam) ∧
        2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) ≤ critTuranConst θ u 2) := by
  have hhalf : θ ≤ 1 / 2 →
      ∀ lam : Fin 2 → ℂ, IsCriticalLineAdmissible lam → 1 < normSup θ u lam := by
    intro hθ2 lam hlam
    rcases crit_two_phase_dichotomy hθ₀ hθ₁ hu lam hlam with
      hgt | ⟨y, hy0, hcos_le, k, hk_nn, hk_lo, hk_hi, _, _⟩
    · exact hgt
    · exfalso
      let α : ℝ := Real.arctan y
      have hα0 : 0 < α := Real.arctan_pos.mpr hy0
      have hα_hi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two y
      let ψ : ℝ := Real.pi / 2 - α
      have hψ0 : 0 < ψ := by simp only [ψ]; linarith
      have hψ_hi : ψ < Real.pi / 2 := by simp only [ψ]; linarith
      have htriple : Real.sin (ψ / 3) < Real.cos α / 2 := by
        have h1 : Real.cos α = Real.sin (3 * (ψ / 3)) := by
          have : 3 * (ψ / 3) = Real.pi / 2 - α := by simp only [ψ]; ring
          rw [this, Real.sin_pi_div_two_sub]
        rw [h1]
        exact sin_lt_half_sin_three_mul (by linarith) (by linarith)
      have hlo_shift : (2 * (k : ℝ) + 1 / 2) * Real.pi + ψ / 3 < y * (θ * u) - α := by
        by_contra hle; push Not at hle
        have hc := hcos_le (y * (θ * u) - α) ⟨le_rfl, by nlinarith [mul_pos hy0 hu]⟩
        let d1 : ℝ := (y * (θ * u) - α) - (2 * (k : ℝ) + 1 / 2) * Real.pi
        have hd1_pos : 0 < d1 := sub_pos.mpr hk_lo
        have hd1_le : d1 ≤ ψ / 3 := by simp only [d1]; linarith
        have hceq : Real.cos (y * (θ * u) - α) = -Real.sin d1 := by
          have : y * (θ * u) - α = (d1 + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by
            simp only [d1]; ring
          rw [this, Real.cos_add_int_mul_two_pi, Real.cos_add_pi_div_two]
        have hsle : Real.sin d1 ≤ Real.sin (ψ / 3) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hd1_le
        linarith
      have hhi_shift : y * u - α < (2 * (k : ℝ) + 3 / 2) * Real.pi - ψ / 3 := by
        by_contra hge; push Not at hge
        have hc := hcos_le (y * u - α) ⟨by nlinarith [mul_pos hy0 hu], le_rfl⟩
        let d2 : ℝ := (2 * (k : ℝ) + 3 / 2) * Real.pi - (y * u - α)
        have hd2_pos : 0 < d2 := sub_pos.mpr hk_hi
        have hd2_le : d2 ≤ ψ / 3 := by simp only [d2]; linarith
        have hceq : Real.cos (y * u - α) = -Real.sin d2 := by
          have : y * u - α = (Real.pi / 2 - d2) + ((k : ℝ) * (2 * Real.pi) + Real.pi) := by
            simp only [d2]; ring
          have h2 : y * u - α = ((Real.pi / 2 - d2) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
            simp only [d2]; ring
          rw [h2, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two_sub]
        have hsle : Real.sin d2 ≤ Real.sin (ψ / 3) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hd2_le
        linarith
      have hyθ : (2 * (k : ℝ) + 1) * Real.pi - 2 * ψ / 3 < y * (θ * u) := by
        have : α = Real.pi / 2 - ψ := by simp only [ψ]; ring
        linarith
      have hyu : y * u < (2 * (k : ℝ) + 2) * Real.pi - 4 * ψ / 3 := by
        have : α = Real.pi / 2 - ψ := by simp only [ψ]; ring
        linarith
      have hkr : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg_iff.mpr hk_nn
      have h2θ : 2 * (y * (θ * u)) ≤ y * u := by nlinarith [mul_pos hy0 hu]
      nlinarith [Real.pi_pos]
  have hge_half : 1 / 2 ≤ θ → ∀ lam : Fin 2 → ℂ, IsCriticalLineAdmissible lam →
      2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) < normSup θ u lam := by
    intro hθ2 lam hlam
    rcases eq_or_lt_of_le hθ2 with rfl | hθ2_lt
    · have harg : Real.pi * (1 - (1 / 2 : ℝ)) / (2 * (1 + (1 / 2 : ℝ))) = Real.pi / 6 := by ring
      rw [harg, Real.sin_pi_div_six]
      simpa using hhalf le_rfl lam hlam
    · let g₀ : ℝ := Real.pi * (1 - θ) / (1 + θ)
      have hg₀_pos : 0 < g₀ := div_pos (mul_pos Real.pi_pos (sub_pos.mpr hθ₁)) (by linarith)
      have hg₀_lt : g₀ < Real.pi / 3 := by
        simp only [g₀]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
      have harg_eq : Real.pi * (1 - θ) / (2 * (1 + θ)) = g₀ / 2 := by
        simp only [g₀]; rw [mul_comm 2 (1 + θ), div_mul_eq_div_div]
      rw [harg_eq]
      have htarget_pos : 0 < 2 * Real.sin (g₀ / 2) :=
        mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (half_pos hg₀_pos) (by linarith))
      have htarget_lt1 : 2 * Real.sin (g₀ / 2) < 1 := by
        have : Real.sin (g₀ / 2) < 1 / 2 := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith [Real.pi_pos]) (by linarith) (by linarith)
        linarith
      rcases crit_two_phase_dichotomy hθ₀ hθ₁ hu lam hlam with hgt |
        ⟨y, hy0, _, k, hk_nn, hk_lo, hk_hi, hend_lo, hend_hi⟩
      · exact htarget_lt1.trans hgt
      · let α : ℝ := Real.arctan y
        have hα0 : 0 < α := Real.arctan_pos.mpr hy0
        have hα_hi : α < Real.pi / 2 := Real.arctan_lt_pi_div_two y
        let r : ℝ := Real.cos α
        have hr0 : 0 < r := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_hi⟩
        let c0 : ℝ := (2 * (k : ℝ) + 1) * Real.pi
        let γ : ℝ := max (c0 - (y * (θ * u) - α)) ((y * u - α) - c0)
        have hγ0 : 0 ≤ γ := by
          have : (c0 - (y * (θ * u) - α)) + ((y * u - α) - c0) = y * ((1 - θ) * u) := by ring
          have hpos : 0 < y * ((1 - θ) * u) := mul_pos hy0 (mul_pos (sub_pos.mpr hθ₁) hu)
          have := le_max_left (c0 - (y * (θ * u) - α)) ((y * u - α) - c0)
          have := le_max_right (c0 - (y * (θ * u) - α)) ((y * u - α) - c0)
          linarith
        have hγ_hi : γ < Real.pi / 2 := max_lt (by simp only [c0]; linarith)
          (by simp only [c0]; linarith)
        have hγ_lb : g₀ * (1 + α / Real.pi) ≤ γ := by
          have h1 : c0 - γ ≤ y * (θ * u) - α := by
            have := le_max_left (c0 - (y * (θ * u) - α)) ((y * u - α) - c0); linarith
          have h2 : y * u - α ≤ c0 + γ := by
            have := le_max_right (c0 - (y * (θ * u) - α)) ((y * u - α) - c0); linarith
          have hkr : (0 : ℝ) ≤ (k : ℝ) := Int.cast_nonneg_iff.mpr hk_nn
          have hc0_ge : Real.pi ≤ c0 := by simp only [c0]; nlinarith [Real.pi_pos]
          have hyθ : Real.pi + α - γ ≤ y * (θ * u) := by linarith
          have hdiff : y * ((1 - θ) * u) ≤ 2 * γ := by linarith
          have hcomb : (1 - θ) * (Real.pi + α - γ) ≤ 2 * θ * γ := by
            have := mul_le_mul_of_nonneg_left hyθ (sub_pos.mpr hθ₁).le
            have := mul_le_mul_of_nonneg_left hdiff hθ₀.le
            linarith
          have hge : (1 - θ) * (Real.pi + α) ≤ (1 + θ) * γ := by linarith
          have hrew : g₀ * (1 + α / Real.pi) = (1 - θ) * (Real.pi + α) / (1 + θ) := by
            simp only [g₀]; field_simp [Real.pi_pos.ne', show (1 + θ) ≠ 0 by linarith]
          rw [hrew, div_le_iff₀ (by linarith)]
          linarith
        have hsq_lb : (1 - r) ^ 2 + 4 * r * Real.sin (γ / 2) ^ 2 ≤ normSup θ u lam ^ 2 := by
          have hid : 1 + r ^ 2 - 2 * r * Real.cos γ =
              (1 - r) ^ 2 + 4 * r * Real.sin (γ / 2) ^ 2 := by
            have h := Real.cos_two_mul (γ / 2)
            have hsc := Real.sin_sq_add_cos_sq (γ / 2)
            rw [show 2 * (γ / 2) = γ by ring] at h
            nlinarith
          rw [← hid]
          rcases le_total (c0 - (y * (θ * u) - α)) ((y * u - α) - c0) with hle | hle
          · have hγeq : γ = (y * u - α) - c0 := max_eq_right hle
            have hcos_eq : Real.cos (y * u - α) = -Real.cos γ := by
              have : y * u - α = (γ + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
                simp only [hγeq, c0]; ring
              rw [this, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
            rw [hcos_eq] at hend_hi; linarith
          · have hγeq : γ = c0 - (y * (θ * u) - α) := max_eq_left hle
            have hcos_eq : Real.cos (y * (θ * u) - α) = -Real.cos γ := by
              have : y * (θ * u) - α = (-γ + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
                simp only [hγeq, c0]; ring
              rw [this, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]
            rw [hcos_eq] at hend_lo; linarith
        have hsin_mono : Real.sin (g₀ * (1 + α / Real.pi) / 2) ^ 2 ≤ Real.sin (γ / 2) ^ 2 := by
          have hs_le : Real.sin (g₀ * (1 + α / Real.pi) / 2) ≤ Real.sin (γ / 2) :=
            Real.sin_le_sin_of_le_of_le_pi_div_two
              (by linarith [mul_pos hg₀_pos (show 0 < 1 + α / Real.pi by positivity)])
              (by linarith) (by linarith)
          exact pow_le_pow_left₀
            (Real.sin_pos_of_pos_of_lt_pi
              (half_pos (mul_pos hg₀_pos (by positivity))) (by linarith)).le hs_le 2
        have hqc := crit_two_quasiconcave_ineq hα0 hα_hi hg₀_pos hg₀_lt
        have hmono4 := mul_le_mul_of_nonneg_left hsin_mono (show 0 ≤ 4 * r by linarith)
        have hsq_gt : (2 * Real.sin (g₀ / 2)) ^ 2 < normSup θ u lam ^ 2 := by
          have h4 : (2 * Real.sin (g₀ / 2)) ^ 2 = 4 * Real.sin (g₀ / 2) ^ 2 := by ring
          linarith
        rw [← Real.sqrt_sq htarget_pos.le, ← Real.sqrt_sq (normSup_nonneg hθ₁.le hu.le lam)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
  refine ⟨fun h2 => ⟨hhalf h2, le_antisymm (critTuranConst_le_one hθ₁.le hu.le (by omega))
      ((le_critTuranConst_iff hθ₁.le hu.le).mpr fun lam hlam => (hhalf h2 lam hlam).le)⟩,
    fun h2 => ⟨hge_half h2,
      (le_critTuranConst_iff hθ₁.le hu.le).mpr fun lam hlam => (hge_half h2 lam hlam).le⟩⟩

/-- Exact asymptotic limit `lim_{u -> infinity} c_crit(θ, u, 2) =
2 * sin(pi * (1 - θ) / (2 * (1 + θ)))` for every `θ in (1 / 2, 1)`, attained along the calibrated
critical-line pair `lam = (1, 1 + I * (2 * pi / ((1 + θ) * u)))`. -/
theorem critTuranConst_two_tendsto {θ : ℝ} (hθ₂ : 1 / 2 < θ) (hθ₁ : θ < 1) :
    Tendsto (fun u : ℝ => critTuranConst θ u 2) atTop
      (𝓝 (2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))))) := by
  have hθ₀ : 0 < θ := by linarith
  let g₀ : ℝ := Real.pi * (1 - θ) / (1 + θ)
  have hg₀_pos : 0 < g₀ := div_pos (mul_pos Real.pi_pos (sub_pos.mpr hθ₁)) (by linarith)
  have hg₀_lt : g₀ < Real.pi / 3 := by
    simp only [g₀]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
  let ω : ℝ := 2 * Real.pi / (1 + θ)
  have hω₀ : 0 < ω := div_pos (mul_pos two_pos Real.pi_pos) (by linarith)
  let L : ℝ := 2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ)))
  have hL_eq : L = 2 * Real.sin (g₀ / 2) := by
    simp only [L, g₀]; congr 1; congr 1
    field_simp [show (1 + θ) ≠ 0 by linarith]
  let upper : ℝ → ℝ := fun u =>
    let y : ℝ := ω / u
    let α : ℝ := Real.arctan y
    let r : ℝ := Real.cos α
    Real.sqrt ((1 - r) ^ 2 + 4 * r * Real.sin ((g₀ + α) / 2) ^ 2)
  have hupper_tend : Tendsto upper atTop (𝓝 L) := by
    have hy : Tendsto (fun u : ℝ => ω / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hα : Tendsto (fun u : ℝ => Real.arctan (ω / u)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.arctan_zero] using
        (Real.continuous_arctan.tendsto 0).comp hy
    have hr : Tendsto (fun u : ℝ => Real.cos (Real.arctan (ω / u))) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.cos_zero] using
        (Real.continuous_cos.tendsto 0).comp hα
    have hs : Tendsto (fun u : ℝ => Real.sin ((g₀ + Real.arctan (ω / u)) / 2)) atTop
        (𝓝 (Real.sin (g₀ / 2))) := by
      have h1 : Tendsto (fun u : ℝ => (g₀ + Real.arctan (ω / u)) / 2) atTop (𝓝 (g₀ / 2)) := by
        simpa using (tendsto_const_nhds.add hα).div_const 2
      exact Real.continuous_sin.continuousAt.tendsto.comp h1
    have hrad : Tendsto
        (fun u : ℝ =>
          (1 - Real.cos (Real.arctan (ω / u))) ^ 2 +
            4 * Real.cos (Real.arctan (ω / u)) *
              Real.sin ((g₀ + Real.arctan (ω / u)) / 2) ^ 2)
        atTop (𝓝 (4 * Real.sin (g₀ / 2) ^ 2)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hr).pow 2).add
        (((tendsto_const_nhds (x := (4 : ℝ))).mul hr).mul (hs.pow 2))
      simpa using h
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hrad
    have hval : Real.sqrt (4 * Real.sin (g₀ / 2) ^ 2) = L := by
      have hs0 : 0 ≤ Real.sin (g₀ / 2) :=
        (Real.sin_pos_of_pos_of_lt_pi (half_pos hg₀_pos) (by linarith)).le
      have : 4 * Real.sin (g₀ / 2) ^ 2 = (2 * Real.sin (g₀ / 2)) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith), hL_eq]
    simpa only [upper, Function.comp_def, hval] using hsq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with u hu
    exact (critTuranConst_two_lower hθ₀ hθ₁ hu).2 hθ₂.le |>.2
  · filter_upwards [Filter.eventually_gt_atTop (max 1 (6 * ω / Real.pi))] with u hu
    have hu1 : 1 < u := (le_max_left _ _).trans_lt hu
    have huω : 6 * ω / Real.pi < u := (le_max_right _ _).trans_lt hu
    have hupos : 0 < u := by linarith
    let y : ℝ := ω / u
    have hy0 : 0 < y := div_pos hω₀ hupos
    let α : ℝ := Real.arctan y
    have hα0 : 0 < α := Real.arctan_pos.mpr hy0
    have hα_lt : α < Real.pi / 6 := by
      have h1 : α ≤ y := by
        obtain ⟨c, _, h⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun z => 1 / (1 + z ^ 2)) hy0
          Real.continuous_arctan.continuousOn fun z _ => Real.hasDerivAt_arctan z
        have hle : 1 / (1 + c ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith [sq_nonneg c]) (by positivity)
        have : Real.arctan y - Real.arctan 0 = (1 / (1 + c ^ 2)) * (y - 0) :=
          (div_eq_iff (by linarith : y - 0 ≠ 0)).mp h.symm
        rw [Real.arctan_zero, sub_zero, sub_zero] at this
        nlinarith
      have h2 : y < Real.pi / 6 := by
        simp only [y]; rw [div_lt_div_iff₀ hupos (by norm_num)]
        have := (div_lt_iff₀ Real.pi_pos).mp huω; linarith
      exact h1.trans_lt h2
    let r : ℝ := Real.cos α
    have hr0 : 0 < r := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    let lam : Fin 2 → ℂ := fun j => if j.val = 0 then 1 else ((1 : ℝ) : ℂ) + (y : ℂ) * Complex.I
    have hlam : IsCriticalLineAdmissible lam := by
      refine ⟨fun i hi => by dsimp only [lam]; rw [if_pos hi], fun j => ?_⟩
      fin_cases j <;> simp [lam]
    refine (critTuranConst_le_of_isCriticalLineAdmissible hθ₁.le hupos.le hlam).trans ?_
    rw [normSup_le_iff hθ₁.le hupos.le]
    intro ℓ hℓ
    have hsq := two_freq_norm_sq (lam := lam) rfl one_pos rfl ℓ
    have hreq : Real.exp ((1 - 1) * ℓ) / Real.sqrt (1 ^ 2 + y ^ 2) = r := by
      simp only [sub_self, zero_mul, Real.exp_zero, one_pow, r, α, Real.cos_arctan]
    change normExpSum lam ℓ ^ 2 = _ at hsq
    simp only [div_one, hreq] at hsq
    have hφ_lo : Real.pi - (g₀ + α) ≤ y * ℓ - α := by
      have : ω * θ = Real.pi - g₀ := by
        simp only [ω, g₀]; field_simp [show (1 + θ) ≠ 0 by linarith]; ring
      have : y * (θ * u) = ω * θ := by simp only [y]; field_simp [hupos.ne']
      nlinarith [hℓ.1]
    have hφ_hi : y * ℓ - α ≤ Real.pi + (g₀ + α) := by
      have : ω = Real.pi + g₀ := by
        simp only [ω, g₀]; field_simp [show (1 + θ) ≠ 0 by linarith]; ring
      have : y * u = ω := by simp only [y]; field_simp [hupos.ne']
      nlinarith [hℓ.2]
    have hcos_le : Real.cos (y * ℓ - α) ≤ -Real.cos (g₀ + α) := by
      have hga_lt : g₀ + α < Real.pi / 2 := by linarith
      by_cases hpi : y * ℓ - α ≤ Real.pi
      · have h := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, hpi⟩ hφ_lo
        rwa [Real.cos_pi_sub] at h
      · push Not at hpi
        have hsym : Real.cos (y * ℓ - α) = Real.cos (2 * Real.pi - (y * ℓ - α)) := by
          exact (Real.cos_two_pi_sub (y * ℓ - α)).symm
        rw [hsym]
        have h := Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
          ⟨by linarith, by linarith⟩
          (show Real.pi - (g₀ + α) ≤ 2 * Real.pi - (y * ℓ - α) by linarith)
        rwa [Real.cos_pi_sub] at h
    have hid : 1 + r ^ 2 - 2 * r * Real.cos (g₀ + α) =
        (1 - r) ^ 2 + 4 * r * Real.sin ((g₀ + α) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((g₀ + α) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((g₀ + α) / 2)
      rw [show 2 * ((g₀ + α) / 2) = g₀ + α by ring] at h
      nlinarith
    rw [← Real.sqrt_sq (normExpSum_nonneg lam ℓ)]
    exact Real.sqrt_le_sqrt (by nlinarith [hsq, hcos_le, hid])

/-- Exact critical-line phase-transition equivalence for `c_crit(θ, u, 2)` at `θ = 1 / 2`. -/
theorem critTuranConst_two_eq_one_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∀ u : ℝ, 0 < u → critTuranConst θ u 2 = 1) ↔ θ ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hgt; push Not at hgt
    have hlim := critTuranConst_two_tendsto hgt hθ₁
    have hlt1 : 2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) < 1 := by
      have harg : Real.pi * (1 - θ) / (2 * (1 + θ)) < Real.pi / 6 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith [Real.pi_pos]
      have hs : Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) < 1 / 2 := by
        rw [← Real.sin_pi_div_six]
        have harg_pos : 0 < Real.pi * (1 - θ) / (2 * (1 + θ)) :=
          div_pos (mul_pos Real.pi_pos (sub_pos.mpr hθ₁)) (by linarith)
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) harg
      linarith
    have hev := (tendsto_order.mp hlim).2 1 hlt1
    obtain ⟨u, hu⟩ := (hev.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
    rw [h u hu.2] at hu
    exact lt_irrefl 1 hu.1
  · intro h u hu
    exact (critTuranConst_two_lower hθ₀ hθ₁ hu).1 h |>.2

end Mathoverflow516735
