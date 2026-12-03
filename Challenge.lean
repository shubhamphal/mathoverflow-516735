module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Filter Topology MeasureTheory

namespace Mathoverflow516735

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

/-- Improper Laplace integral representation `int_{t > 0} exp(-t) * Q_lam(ℓ - t) dt =
exp(-ℓ) * f_lam(ℓ)`, identifying `exp(-ℓ) * f_lam(ℓ)` with the exponentially weighted backward
average of the unit-coefficient exponential sum `Q_lam`. -/
theorem backward_average_laplace_integral {n : ℕ} {lam : Fin n → ℂ}
    (hre : ∀ j : Fin n, 0 < (lam j).re) (ℓ : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(t : ℂ)) * unitExpSum lam (ℓ - t)) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(t : ℂ)) * unitExpSum lam (ℓ - t)) =
        (Real.exp (-ℓ) : ℂ) * expSum lam ℓ := by
  sorry

/-- Adding high-frequency critical-line terms shows `critTuranConst` and `turanConst` are antitone
in `n` for `n >= 1`. -/
theorem critTuranConst_antitone_n {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) :
    critTuranConst θ u n₂ ≤ critTuranConst θ u n₁ := by
  sorry

theorem turanConst_antitone_n {θ u : ℝ} (hθ : θ ≤ 1) (hu : 0 ≤ u) {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn : n₁ ≤ n₂) :
    turanConst θ u n₂ ≤ turanConst θ u n₁ := by
  sorry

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
  sorry

/-- Exact generating function `(1 - t) * exp(s * t / (1 - t)) = 1 + (s - 1) * t +
sum_{k >= 2} c_k(s) * t^k` valid for every `s : R` and every `t : C` with `||t|| < 1`. -/
theorem laguerre_generating_function (s : ℝ) {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum
      (fun k : ℕ =>
        if k = 0 then (1 : ℂ)
        else if k = 1 then ((s - 1 : ℝ) : ℂ) * t
        else (laguerreCoeff k s : ℂ) * t ^ k)
      ((1 - t) * Complex.exp ((s : ℂ) * t / (1 - t))) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem turanConst_harmonic_exp_upper {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 2 ≤ n) :
    turanConst θ u n ≤
      2 * (n : ℝ) * Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u))) := by
  sorry

/-- Strict-strip persistence: inside every closed strip `[σ₀, 1] x i R` (`0 < σ₀ < 1`), the
exact same harmonic-mean exponential bound holds for all `u >= (2 * σ₀ / (1 - σ₀)) * n`. -/
theorem stripTuranConst_harmonic_exp_upper {σ₀ θ u : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) {n : ℕ} (hn : 2 ≤ n)
    (hu : 2 * σ₀ / (1 - σ₀) * (n : ℝ) ≤ u) :
    stripTuranConst σ₀ θ u n ≤
      2 * (n : ℝ) * Real.exp (-(θ / Real.exp 1) * ((n : ℝ) * u / ((n : ℝ) + u))) := by
  sorry

/-- Existence and uniqueness of the saddle-point parameter `κ_*(α) in (e^(-1), 1)` solving
`(1 - α) * κ - log κ = 1` for every `α in (0, 1)`. -/
theorem saddle_kappa_exists_unique {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃! κ : ℝ, κ ∈ Set.Ioo (Real.exp (-1)) 1 ∧ (1 - α) * κ - Real.log κ = 1 := by
  sorry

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
  sorry

theorem saddleRate_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    α / Real.exp 1 < saddleRate α ∧ saddleRate α < α ∧ saddleRate α < Real.exp (-1) := by
  sorry

/-- Exact saddle-point upper bound equalizing the main and Laguerre-tail exponents at
`α = θ * u / (n + u)`. -/
theorem turanConst_saddle_upper {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 2 ≤ n) :
    let α : ℝ := θ * u / ((n : ℝ) + u)
    turanConst θ u n ≤
      ((n : ℝ) + 2 * u) / ((1 - saddleKappa α) * (n : ℝ) + u) *
        (n : ℝ) * Real.exp (-saddleRate α * (n : ℝ)) := by
  sorry

/-- Sharp uniform-in-`u` exponential upper bound in `n`: sending `u -> infinity` in
`turanConst_saddle_upper` yields `inf_{u >= 1} c(θ, u, n) <= 2 * n * exp(-saddleRate θ * n)` for
every `θ in (0, 1)` and `n >= 2`, together with uniform exponential decay on every ray
`u >= γ * n`. -/
theorem turanConst_uniform_n_saddle_upper {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    sInf ((fun u : ℝ => turanConst θ u n) '' Set.Ici 1) ≤
      2 * (n : ℝ) * Real.exp (-saddleRate θ * (n : ℝ)) := by
  sorry

theorem turanConst_ray_saddle_decay {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε : 0 < ε) :
    ∃ γ : ℝ, 1 ≤ γ ∧ ∀ n : ℕ, 2 ≤ n → ∀ u : ℝ, γ * (n : ℝ) ≤ u →
      turanConst θ u n ≤ 3 * (n : ℝ) * Real.exp (-(saddleRate θ - ε) * (n : ℝ)) := by
  sorry

/-- Full exponential `u`-decay at rate `-θ`: for every `θ in (0, 1)`, `ρ in (0, 1)`, and `u >= 1`,
choosing `n(u) = max 2 (ceil(4 * u / (1 - ρ)))` forces `c(θ, u, n(u))` below
`(2 / (1 - ρ)) * n(u) * exp(-ρ * θ * u)`, whence
`limsup_{u -> infinity} (1 / u) * log(inf_{n >= 1} c(θ, u, n)) <= -θ`. -/
theorem turanConst_full_u_decay {θ ρ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1)
    (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) (hu : 0 < u) :
    let n : ℕ := max 2 (Nat.ceil (4 * u / (1 - ρ)))
    turanConst θ u n ≤ (2 / (1 - ρ)) * (n : ℝ) * Real.exp (-ρ * θ * u) := by
  sorry

theorem turanConst_u_decay_rate {θ ε : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hε : 0 < ε) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ u : ℝ, U ≤ u →
      sInf ((fun n : ℕ => turanConst θ u n) '' Set.Ici 1) ≤ Real.exp (-(θ - ε) * u) := by
  sorry

/-- Strong per-`θ` negative resolution of MathOverflow 516735: for every `θ in (0, 1)`, no
constants `C > 0` and `A > 0` satisfy `c(θ, u, n) >= C * (u * n)^(-A)` for all `u >= 1` and
`n >= 1`; in fact even inside any arbitrarily narrow closed strip `[σ₀, 1] x i R` (`0 < σ₀ < 1`),
explicit pairwise-distinct horocycle configurations refute every polynomial lower bound. -/
theorem stripTuranConst_no_poly_lower_bound {σ₀ θ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : σ₀ < 1)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
        ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
          C * (u * (n : ℝ)) ^ (-A) ≤ stripTuranConst σ₀ θ u n := by
  sorry

theorem mathoverflow_516735_disproof_per_theta {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
        ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
          C * (u * (n : ℝ)) ^ (-A) ≤ turanConst θ u n := by
  sorry

/-- Main negative answer to MathOverflow 516735 in terms of `turanConst`. -/
theorem mathoverflow_516735 :
    ¬ ∀ θ : ℝ, 0 < θ → θ < 1 →
        ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 < A ∧
          ∀ u : ℝ, 1 ≤ u → ∀ n : ℕ, 1 ≤ n →
            C * (u * (n : ℝ)) ^ (-A) ≤ turanConst θ u n := by
  sorry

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
  sorry

/-- Uniform-in-`u` exponential lower bound on `c(θ, u, n)` for all `θ in (0, 1)`, `u > 0`, and
`n >= 1`, deduced directly from the self-contained Turan Second Main Theorem by arithmetic
progression sampling on `[θ * u, u]` and positivity of `Re(1 / lam_j)`. -/
theorem turanConst_uniform_lower {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u)
    {n : ℕ} (hn : 1 ≤ n) :
    (4 / (n : ℝ)) * ((1 - θ) / (8 * Real.exp 1 * (2 - θ))) ^ n ≤ turanConst θ u n ∧
      2 * ((1 - θ) / (10 * Real.exp 1 * (2 - θ))) ^ n ≤ turanConst θ u n := by
  sorry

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
  sorry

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
  sorry

/-- Pointwise Poisson-Fourier convergence of `exp(-ℓ) * expSum (regularAPConfig m d) ℓ` and
`normExpSum (regularAPConfig m d) ℓ` to `poissonLimit d ℓ` for every `d > 0` and every `ℓ : R`
(both off the period lattice `T * Z` and at the jump points `T * Z`). -/
theorem regularAP_poisson_tendsto {d : ℝ} (hd : 0 < d) (ℓ : ℝ) :
    Tendsto (fun m : ℕ => ((Real.exp (-ℓ) : ℂ) * expSum (regularAPConfig m d) ℓ).re)
        atTop (𝓝 (poissonLimit d ℓ)) ∧
      Tendsto (fun m : ℕ => normExpSum (regularAPConfig m d) ℓ)
        atTop (𝓝 (poissonLimit d ℓ)) := by
  sorry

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
  sorry

/-- Exact minimax theorem for the Poisson limit of regular critical-line AP configurations:
`inf_{d > 0} poissonSup θ u d = min(1, (u / (1 - exp(-u))) * exp(-θ * u))` for all `θ in (0, 1)`
and `u > 0`. -/
theorem poissonSup_minimax {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    sInf (poissonSup θ u '' Set.Ioi 0) =
      min 1 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u)) := by
  sorry

/-- Critical-line exponential `u`-decay: choosing calibrated regular AP spacings `d = 2 * pi / T`
with `T > u` close to `u` and large `m` yields
`inf_{n >= 1} c_crit(θ, u, n) <= min(1, (u / (1 - exp(-u))) * exp(-θ * u))` for all `θ in (0, 1)`
and `u > 0`, forcing exponential decay in `u` even when all frequencies satisfy `Re(lam_j) = 1`
and have equally spaced imaginary parts. -/
theorem critTuranConst_exp_u_decay {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    sInf ((fun n : ℕ => critTuranConst θ u n) '' Set.Ici 1) ≤
      min 1 ((u / (1 - Real.exp (-u))) * Real.exp (-θ * u)) := by
  sorry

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
  sorry

/-- Exact phase-transition equivalence for `c(θ, u, 2)` at `θ = 1 / 3`. -/
theorem turanConst_two_eq_one_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∀ u : ℝ, 0 < u → turanConst θ u 2 = 1) ↔ θ ≤ 1 / 3 := by
  sorry

theorem critTuranConst_two_lower {θ u : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hu : 0 < u) :
    (θ ≤ 1 / 2 →
      (∀ lam : Fin 2 → ℂ, IsCriticalLineAdmissible lam → 1 < normSup θ u lam) ∧
        critTuranConst θ u 2 = 1) ∧
    (1 / 2 ≤ θ →
      (∀ lam : Fin 2 → ℂ, IsCriticalLineAdmissible lam →
        2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) < normSup θ u lam) ∧
        2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))) ≤ critTuranConst θ u 2) := by
  sorry

/-- Exact asymptotic limit `lim_{u -> infinity} c_crit(θ, u, 2) =
2 * sin(pi * (1 - θ) / (2 * (1 + θ)))` for every `θ in (1 / 2, 1)`, attained along the calibrated
critical-line pair `lam = (1, 1 + I * (2 * pi / ((1 + θ) * u)))`. -/
theorem critTuranConst_two_tendsto {θ : ℝ} (hθ₂ : 1 / 2 < θ) (hθ₁ : θ < 1) :
    Tendsto (fun u : ℝ => critTuranConst θ u 2) atTop
      (𝓝 (2 * Real.sin (Real.pi * (1 - θ) / (2 * (1 + θ))))) := by
  sorry

/-- Exact critical-line phase-transition equivalence for `c_crit(θ, u, 2)` at `θ = 1 / 2`. -/
theorem critTuranConst_two_eq_one_iff {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    (∀ u : ℝ, 0 < u → critTuranConst θ u 2 = 1) ↔ θ ≤ 1 / 2 := by
  sorry

end Mathoverflow516735
