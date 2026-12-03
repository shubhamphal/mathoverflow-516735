# Exponential Cancellation and Sharp Regimes for Inverse-Weighted Turan Exponential Sums (MathOverflow 516735)

This repository contains a self-contained Lean 4 negative resolution of [MathOverflow question 516735](https://mathoverflow.net/questions/516735) (posed by Pedro Caceres on November 6, 2026), together with the companion 13-page AMS paper in [`paper/mathoverflow_516735.pdf`](paper/mathoverflow_516735.pdf) ([LaTeX source](paper/mathoverflow_516735.tex)).

## Mathematical summary

For $\theta \in (0, 1)$, $u > 0$, $n \ge 1$, and admissible frequency tuples $\lambda = (\lambda_0, \ldots, \lambda_{n-1}) \in \mathbb{C}^n$ with $\lambda_0 = 1$ and $0 < \mathrm{Re}\,\lambda_j \le 1$, define $M_{\theta, u}(\lambda) = \sup_{\ell \in [\theta u, u]} e^{-\ell}\bigl|\sum_{j=0}^{n-1} e^{\lambda_j \ell}/\lambda_j\bigr|$ and $c(\theta, u, n) = \inf_\lambda M_{\theta, u}(\lambda)$, along with the closed-strip constant $c_{\sigma_0}(\theta, u, n)$ ($\sigma_0 \le \mathrm{Re}\,\lambda_j \le 1$) and the critical-line constant $c_{\mathrm{crit}}(\theta, u, n)$ ($\mathrm{Re}\,\lambda_j = 1$). MathOverflow question 516735 asks whether $c(\theta, u, n)$ satisfies a polynomial lower bound $C(\theta)(u n)^{-A(\theta)}$ for all $u \ge 1$ and $n \ge 1$ or decays exponentially.

Over the single Mathlib import `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`, we prove:

1. **Inverted-horocycle expansion, harmonic-mean and saddle-point bounds, and negative resolution** (`horocycle_laguerre_expansion`, `horocycle_two_sided_sandwich`, `turanConst_harmonic_exp_upper`, `stripTuranConst_harmonic_exp_upper`, `turanConst_saddle_upper`, `turanConst_uniform_n_saddle_upper`, `turanConst_u_decay_rate`, `stripTuranConst_no_poly_lower_bound`, `mathoverflow_516735_disproof_per_theta`, `mathoverflow_516735`): The distinct-frequency inverted horocycle $\lambda_j = (1 - \rho)/(1 - \rho e^{2\pi i j / n})$ ($\rho \in (0, 1)$) yields a positive real Laguerre series, proving $c(\theta, u, n) \le 2 n \exp(-(\theta/e)\, n u / (n + u))$ for all $u > 0$ and $n \ge 2$ (and likewise for $c_{\sigma_0}(\theta, u, n)$ once $u \ge \frac{2\sigma_0}{1 - \sigma_0} n$), the saddle-point bound $\inf_{u \ge 1} c(\theta, u, n) \le 2 n e^{-\beta_*(\theta) n}$ where $\beta_*(\theta) = \theta\kappa_*(\theta)$ and $(1 - \theta)\kappa_*(\theta) - \log\kappa_*(\theta) = 1$, full $-\theta u$ decay $\inf_{n \ge 1} c(\theta, u, n) \le e^{-(\theta - \varepsilon) u}$, and the refutation of polynomial lower bounds $C(u n)^{-A}$ for every $\theta \in (0, 1)$.
2. **Self-contained Turan lower bound and uniform exponential law** (`turan_second_main_theorem`, `turanConst_uniform_lower`, `turanConst_uniform_two_sided_log`): A discrete-Cauchy proof of Turan's second main theorem yields $c(\theta, u, n) \ge \frac{4}{n}\bigl(\frac{1 - \theta}{8 e (2 - \theta)}\bigr)^n \ge 2\bigl(\frac{1 - \theta}{10 e (2 - \theta)}\bigr)^n$ uniformly for all $u > 0$ and $n \ge 1$, pinning down $-\frac{1}{n}\log \inf_{u \ge 1} c(\theta, u, n) = \Theta_\theta(1)$.
3. **Critical-line Poisson minimax and dual two-frequency phase transitions** (`regularAP_uniform_error`, `regularAP_poisson_tendsto`, `poissonSup_minimax`, `critTuranConst_exp_u_decay`, `turanConst_two_eq_one_iff`, `critTuranConst_two_tendsto`, `critTuranConst_two_eq_one_iff`): Symmetric critical-line progressions $\{1 + i k d : |k| \le m\}$ converge to the $2\pi/d$-periodic exponential sawtooth $L_d$ with strict minimax $\inf_{d > 0} \sup_{[\theta u, u]} L_d = \min\bigl(1, \frac{u}{1 - e^{-u}} e^{-\theta u}\bigr)$, giving exponential decay in $u$ even when $\mathrm{Re}\,\lambda_j = 1$. For $n = 2$, $(\forall u > 0,\; c(\theta, u, 2) = 1) \iff \theta \le 1/3$ while $(\forall u > 0,\; c_{\mathrm{crit}}(\theta, u, 2) = 1) \iff \theta \le 1/2$, with $\lim_{u \to \infty} c_{\mathrm{crit}}(\theta, u, 2) = 2\sin\bigl(\frac{\pi(1 - \theta)}{2(1 + \theta)}\bigr)$ for $\theta \in (1/2, 1)$.

## Repository layout

- `Mathoverflow516735.lean` (6,530 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow516735`: 18 tactic-free public definitions, 80 public theorems, 59 private helpers) over one Mathlib import, using only `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` (421 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying the thirty-four main theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_516735.tex`, `paper/mathoverflow_516735.pdf`: Companion 13-page AMS paper aligned with `Mathoverflow516735.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
