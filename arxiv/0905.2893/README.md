# Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics (`arXiv:0905.2893v1`)

Lean 4 (`v4.36.0`) formalization of Fucai Li, *"Quasineutral limit of the electro-diffusion
model arising in Electrohydrodynamics"*, `arXiv:0905.2893v1` (*Journal of Differential Equations*
246 (2009), 3620–3641).

## Formalization Notes

This section records mathematical discrepancies noted in the compiled source preprint
`main.tex` (`arXiv:0905.2893v1`: Fucai Li, *"Quasineutral limit
of the electro-diffusion model arising in Electrohydrodynamics"*, *Journal of Differential
Equations* 246 (2009), 3620–3641) during formalization. All cited locations refer to
`arXiv:0905.2893v1`.

### 1. Lemma 3.1 (`main.tex:1508–1520`, eqs. (3.10)–(3.11)): Omitted initial bound on `Γ^λ(0)` and quantifier order for `σ`

### Summary

In Section 3 (`main.tex`, lines 1491–1520), the paper derives the relative entropy-production
integral inequality (3.8):
$$
\Gamma^\lambda(t) + c_0 \int_0^t G^\lambda(s)\,ds \le K \bar\Gamma^\lambda(0) + K (\Gamma^\lambda(t))^2 + K\lambda^4 + K \int_0^t \Gamma^\lambda(s) G^\lambda(s)\,ds + K \int_0^t \bigl(\Gamma^\lambda(s) + (\Gamma^\lambda(s))^2\bigr)\,ds,
$$
where `\bar\Gamma^\lambda(0)` (eq. (3.9), lines 1499–1505) includes only low-order and
time-derivative initial norms and omits the spatial derivative norms
`‖∇ z̃^λ(0)‖²`, `‖Δ z̃^λ(0)‖²`, `‖∇ ṽ^λ(0)‖²`, `‖Δ ṽ^λ(0)‖²`, `λ² ‖∇ div Ẽ^λ(0)‖²`,
`‖Ẽ^λ(0)‖²`, and `‖div Ẽ^λ(0)‖²` that appear in `Γ^\lambda(0)`.

Lemma 3.1 (lines 1508–1520) states:
> Suppose that `\bar\Gamma^\lambda(t=0) ≤ \bar K \lambda^2` (eq. (3.10)), where `\bar K` is a
> positive constant, independent of `\lambda`. Then for any `T ∈ (0, T_max)`, `T_max ≤ +∞`,
> there exists a positive constant `\lambda_0 ≪ 1` such that for any `\lambda ≤ \lambda_0` the
> inequality `\Gamma^\lambda(t) ≤ \bar K \lambda^{2 - \sigma}` (eq. (3.11)) holds for any
> `\sigma ∈ (0, 2)` and `0 ≤ t ≤ T`.

As stated, Lemma 3.1 has two mathematical issues:

1. **Missing `O(λ²)` initial bound on `Γ^λ(0)`**:
   Because eq. (3.8) contains the quadratic term `K (Γ^\lambda(t))^2` on the right-hand side
   and `\bar\Gamma^\lambda(0)` does not control all terms of `Γ^\lambda(0)`, eqs. (3.8) and
   (3.10) alone do not force `Γ^\lambda(t)` to be small even at `t = 0`. In fact, for
   `c_0 = K = \bar K = T = \lambda_1 = 1`, the constant nonnegative continuous functions
   `Γ(λ, t) = 2`, `G(λ, t) = 0`, and `GammaBar0(λ) = 0` satisfy eq. (3.10) (`0 ≤ λ²`) and
   eq. (3.8) at all `t ∈ [0, 1]`, because `2 ≤ 4 + λ⁴ + 6t`, while `Γ(λ, 0) = 2 > λ = \bar K λ^{2-1}`
   for all `λ ∈ (0, 1)`.
   - Compiling Lean counterexample: `Papers.arxiv_0905_2893.errata_lemma_3_1_missing_init_lyapunov_counterexample` (`Papers/arxiv_0905_2893/QuasineutralLimit.lean`).

2. **Quantifier order for `σ ∈ (0, 2)` and fixed constant `\bar K`**:
   Even after supplying the additional hypothesis `Γ^\lambda(0) ≤ C_0 \lambda^2` (which indeed
   holds under the well-prepared initial data (1.14) of Theorem 1.1), the conclusion
   `\Gamma^\lambda(t) ≤ \bar K \lambda^{2-\sigma}` cannot hold with `\lambda_0` independent of
   `\sigma` and with the same constant `\bar K` from eq. (3.10) uniformly for all
   `\sigma ∈ (0, 2)`. Taking `c_0 = K = C_0 = \bar K = T = 1`, `\lambda_1 = 1/2`,
   `Γ(λ, t) = λ^2 e^t`, `G(λ, t) = 0`, and `GammaBar0(λ) = λ^2`, every hypothesis holds (since
   `λ² e^t ≤ λ² + λ⁴ e^{2t} + λ⁴ + λ²(e^t - 1) + ∫₀^t λ⁴ e^{2s} ds`), yet for any `λ₀ > 0`,
   picking `λ = min(λ₀ / 2, 1 / 4)` and `σ = min(1, 1 / (2 log(1/λ))) ∈ (0, 2)` yields
   `\bar K λ^{2 - σ} = λ² (1/λ)^σ ≤ λ² e^{1/2} < λ² e^1 = Γ(λ, 1)`.
   - Compiling Lean counterexample: `Papers.arxiv_0905_2893.errata_lemma_3_1_quantifier_order_counterexample` (`Papers/arxiv_0905_2893/QuasineutralLimit.lean`).

### Adjusted formulations and Impact on Theorem 1.1

- **Repaired `O(λ^{2-σ})` bound for fixed `σ`** (`Papers.arxiv_0905_2893.entropyProduction_gronwall_sigma`, `Papers.arxiv_0905_2893.lemma_3_1_gronwall`): Assuming both `\bar\Gamma^\lambda(0) ≤ \bar K \lambda^2` and `\Gamma^\lambda(0) ≤ C_0 \lambda^2`, for each fixed `\sigma ∈ (0, 2)` and `T > 0` there exists `\lambda_0(σ) > 0` such that `\Gamma^\lambda(t) ≤ \bar K \lambda^{2 - \sigma}` for all `\lambda ∈ (0, \lambda_0(σ))` and `t ∈ [0, T]`.
- **Uniform `O(λ²)` quadratic bound (`σ`-independent `\lambda_0`)** (`Papers.arxiv_0905_2893.entropyProduction_bootstrap_single`, `Papers.arxiv_0905_2893.entropyProduction_gronwall_quadratic`, `Papers.arxiv_0905_2893.lemma_3_1_gronwall_quadratic`): Under the same assumptions (`\Gamma^\lambda(0) ≤ C_0 \lambda^2` and `\bar\Gamma^\lambda(0) ≤ \bar K \lambda^2`), bootstrapping the quadratic barrier directly yields a `T`-dependent constant `C > 0` and a threshold `\lambda_0 > 0` independent of `\sigma` such that `\Gamma^\lambda(t) ≤ C \lambda^2` for all `\lambda ∈ (0, \lambda_0)` and `t ∈ [0, T]`.
- **Theorem 1.1 holds verbatim**: Under the well-prepared initial data (1.14), all spatial and time-derivative terms of `Γ^\lambda(0)` satisfy `Γ^\lambda(0) ≤ C_0 \lambda^2` (`Papers.arxiv_0905_2893.uniform_initial_lyapunov_bounds`), and the uniform quadratic estimate `Γ^\lambda(t) ≤ C \lambda^2` yields the full convergence bound (1.15) (`quasineutralErrorNorm ... ≤ K \lambda^{1 - \sigma/2}`) with both `K` and `\lambda_0 ≤ 1` independent of `\lambda` and `\sigma ∈ (0, 2)` (`Papers.arxiv_0905_2893.theorem_1_1_quasineutral_limit`).

## Source & Attribution

- **Title**: *Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics*
- **Author(s)**: Fucai Li
- **Copyright**: Copyright © 2009 Fucai Li (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0905.2893 (`arXiv:0905.2893v1`); *Journal of Differential Equations*, 246(2009) 3620-3641
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion Formalization Notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled paper coverage**: All mathematical definitions, equations, intermediate lemmas, and main convergence results from the compiled source `main.tex` (`arXiv:0905.2893v1`) are formalized in `namespace Papers.arxiv_0905_2893` on `TauCeti.UnitAddTorus (Fin 3)` and `PaperLib` periodic Sobolev carriers:
  - Coupled Nernst–Planck–Poisson–Navier–Stokes electro-diffusion system (eqs. (1.1)–(1.6), (1.13)), quasineutral limit system (eqs. (1.7)–(1.11)), well-prepared initial data (eq. (1.14)), and equivalent reduced error equations (eqs. (2.1)–(2.5), (2.6)–(2.10)).
  - Weighted Lyapunov functional `Γ^λ(t)` (eq. (1.16)), dissipation functional `G^λ(t)` (eq. (1.17)), full weighted Sobolev norm (eq. (2.11)), elliptic norm equivalence (eqs. (3.1)–(3.7)), and reduced initial functional `\bar{Γ}^λ(0)` (eq. (3.9)).
  - Section 2 energy estimates: Lemma 2.1 (eq. (2.12)), Lemma 2.2 (eq. (2.13)), Lemma 2.3 (eq. (2.30)), Lemma 2.4 (eq. (2.49)), Lemma 2.5 (eq. (2.50)), and Lemma 2.6 (eq. (2.65)).
  - Section 3 closure: entropy-production integral inequality (eqs. (3.8), (1.18)), amended Lemma 3.1 (eqs. (3.10)–(3.11)), and Theorem 1.1 (eqs. (1.14)–(1.15)) together with an explicit smooth non-constant 3D torus witness (`theorem_1_1_quasineutral_limit_witness`).
- **Prose remarks**: The four remarks in Section 1 of `main.tex` (2D extensions, initial-layer discussion without well-prepared data, Grönwall-type remark, and Lyapunov motivation) are expository prose without formal theorem statements.
- **Formalization notes**: Lemma 3.1 (`main.tex:1508–1520`, eqs. (3.10)–(3.11)) contains two minor statement discrepancies regarding the omitted initial bound on `Γ^λ(0)` and the quantifier position of `σ ∈ (0, 2)`; both are documented with compiling Lean counterexamples and amended forms in `## Formalization Notes`. Theorem 1.1 holds verbatim.

## Module Map

Root re-export module: `Papers/arxiv_0905_2893.lean` (`Papers.arxiv_0905_2893`).

| Module | Main Mathematical Content |
|---|---|
| `TorusSobolev.lean` | Bridges from smooth functions on `UnitAddTorus (Fin 3)` to `PeriodicSobolev` and Lemma 2.1 (eq. (2.12)) |
| `TorusCalculus.lean` | Smooth spatial calculus, vector differential operators, `H¹`/`H²` norms, and elliptic regularity (eqs. (3.1)–(3.6)) |
| `TorusTimeCalculus.lean` | Time-dependent smooth calculus on `[0, TMax) × 𝕋³`, time derivatives, and Leibniz/integration-by-parts rules |
| `GronwallBootstrap.lean` | Generalized entropy-production Grönwall bootstrap (`entropyProduction_bootstrap_single`, amended Lemma 3.1 forms) |
| `ElectroDiffusionSystem.lean` | Electro-diffusion and quasineutral limit PDE solutions, reduced error variables, and time-differentiated error equations |
| `WeightedEnergy.lean` | Weighted Lyapunov/dissipation functionals (eqs. (1.16), (1.17), (2.11)), norm equivalence (eq. (3.7)), initial bounds, and witness |
| `EnergyHelpers.lean` | Shared bilinear Sobolev inequalities and background `H¹`/`H²` controls for energy estimates |
| `InitialBounds.lean` | Uniform-in-`λ` initial bounds for `Γ^λ(0)` and `\bar{Γ}^λ(0)` (eq. (3.9)) and functional assembly helpers |
| `LowOrderComponentEstimates.lean` | Component `L²` differential inequalities for `z̃^λ`, `√λ Ẽ^λ`, `Ẽ^λ`, and `ṽ^λ` |
| `LowOrderEstimates.lean` | Combined low-order `L²` energy estimate: Lemma 2.2 (eq. (2.13)) |
| `LowOrderH1Estimates.lean` | Pointwise low-order spatial `H¹` and `div Ẽ^λ` estimate: Lemma 2.4 (eq. (2.49)) |
| `LowOrderTimeHelpers.lean` | Time-differentiated product bounds and `∂_t z̃^λ` `L²` estimate (eq. (2.31)) |
| `LowOrderElectricTimeEstimates.lean` | `L²` differential estimate for `√λ ∂_t Ẽ^λ` (eq. (2.38)) |
| `LowOrderTimeEstimates.lean` | `L²` estimate for `∂_t ṽ^λ` and combined low-order time-derivative estimate: Lemma 2.3 (eq. (2.30)) |
| `HighOrderSpatialHelpers.lean` | High-order test-function bounds, `Δ`-energy identities, and `Δ z̃^λ` estimate |
| `HighOrderSpatialEstimates.lean` | `∇ div Ẽ^λ`, `Δ ṽ^λ`, and combined high-order spatial estimate: Lemma 2.5 (eq. (2.50)) |
| `HighOrderTimeHelpers.lean` | High-order time-derivative estimates for `∇ ∂_t z̃^λ` and `∇ ∂_t ṽ^λ` |
| `HighOrderDivElectricTimeEstimates.lean` | High-order time-derivative estimate for `λ div ∂_t Ẽ^λ` |
| `HighOrderTimeEstimates.lean` | Combined high-order time-derivative estimate: Lemma 2.6 (eq. (2.65)) |
| `EntropyInequality.lean` | Relative entropy-production integral inequality (eqs. (3.8), (1.18)) |
| `QuasineutralLimit.lean` | Amended Lemma 3.1 (eqs. (3.10)–(3.11)), formalization notes counterexamples, Theorem 1.1 (eqs. (1.14)–(1.15)), and non-vacuity witness |
