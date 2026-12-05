# Formalization of `arXiv:0911.4256v1`

Lean 4 formalization of the improved variational approach for the radial Schrödinger equation with
the Cornell potential from V. V. Kudryashov and V. I. Reshetnyak (*Improved variational approach
for the Cornell potential*, `arXiv:0911.4256v1`).

## Source & Attribution

- **Title**: *Improved variational approach for the Cornell potential*
- **Author(s)**: V. V. Kudryashov, V. I. Reshetnyak
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0911.4256 (`arXiv:0911.4256v1`); Nonlinear Dynamics and Applications. Proceedingsof the Fifteenth   Annual Seminar NPCS'2008, Minsk, 2008, pp. 77-80
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live strictly in `namespace Papers.arxiv_0911_4256` and are exported via the root
import module [Papers/arxiv_0911_4256.lean](Papers/arxiv_0911_4256/).

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_0911_4256/Defs.lean) | Potentials, radial Schrödinger & virial operators (Eqs (1)–(2), (5)), generalized-Laguerre trial states (Eqs (3)–(4)), scaling integrals `u₂(b)`, `u₃(b)`, Cardano formula `a₀(b)` (Eq (7)), variational observables (Eqs (9)–(16)), and Cardano cubic uniqueness |
| [TrialSpace.lean](Papers/arxiv_0911_4256/TrialSpace.lean) | Smoothness and asymptotic decay of `trialCore` / `trialWave`, `L²((0, ∞))` membership and normalization `‖ψ_{l,n}(a, b)‖ = 1`, integration-by-parts positivity `coreKineticInt > 0`, moment positivity, `a`-scaling formulas, and `H ψ ∈ L²((0, ∞))` for `1 < 2 l + 2 b` |
| [VirialVariational.lean](Papers/arxiv_0911_4256/VirialVariational.lean) | Equivalence of virial condition (5), cubic (6), and Cardano root (7); equivalence with `∂_a E = 0` (Eq (8)); strict global minimization in `a`; linear-potential (`k = 0`) positivity |
| [Discrepancy.lean](Papers/arxiv_0911_4256/Discrepancy.lean) | Variance bound `\|E^(1)\| ≤ E^(2)` (Eq (10)), integral & local discrepancy identity `d_{l,n}(b) = ‖D_{l,n}(b)‖² ≥ 0` (Eqs (11)–(13)), `d_{l,n}(b) = 0 ↔` exact eigenfunction, stationarity for Eqs (14)–(15), radial kinetic expectation `⟨v²⟩_{l,n}` (Eq (16)), and `k = 0` ground-state witness |
| [Coulomb.lean](Papers/arxiv_0911_4256/Coulomb.lean) | Exact `b = 1` Coulomb specialization: Laguerre ODE identity, Laguerre recurrence moment ratios `u₂(1) = 1 / (2 (n + l + 1))`, Coulomb virial matching, exact bound-state eigenfunction & zero discrepancy, and `(k = 1, l = 0, n = 0)` witness |

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:0911.4256v1`) | Formalized Declarations |
|:--- |:--- |
| Eq (1)–(2): Radial Schrödinger operator & Cornell potential | `radialSchrodingerOp`, `cornellPotential`, `cornellSchrodingerOp` |
| Eq (3)–(4): Generalized-Laguerre trial wavefunctions & `L²` normalization | `trialCore`, `coreL2NormSq`, `trialNormConst`, `trialWave`, `trialWaveL2`, `integral_sq_trialWave_eq_one`, `norm_trialWaveL2_eq_one` |
| Line 71: Exact Coulomb specialization at `b = 1` | `coulombSchrodingerOp`, `coreKineticOp_trialCore_one`, `u2_one`, `coulomb_virial_eq_zero_iff`, `coulomb_b_one_exact_eigenfunction`, `coulomb_ground_witness` |
| Eq (5) & unnumbered `u₂(b), u₃(b)`: Virial theorem | `virialOp`, `virialExpectation`, `u2`, `u3`, `virialExpectation_eq_zero_iff_cubic` |
| Eq (6)–(7): Virial cubic equation & Cardano root `a₀(b)` | `virialScaleParam`, `virialScaleParam_eq_cardanoRoot`, `virialScaleParam_cubic`, `virialExpectation_eq_zero_iff_eq_virialScaleParam`, `existsUnique_virialExpectation_eq_zero` |
| Eq (8): Equivalence of `∂_a ⟨ψ \| H \| ψ⟩ = 0` and virial theorem | `hasDerivAt_trialEnergy`, `deriv_trialEnergy_eq_zero_iff_virial`, `trialEnergy_sub_energyFirst_eq`, `energyFirst_le_trialEnergy`, `energyFirst_lt_trialEnergy` |
| Eq (9)–(10): Reduced energy `E^(1)` and RMS Hamiltonian `E^(2)` | `reducedWave`, `energyFirst`, `hamiltonianSqExpectation`, `energySecond`, `energyFirst_sq_le_hamiltonianSqExpectation`, `abs_energyFirst_le_energySecond` |
| Eq (11)–(13) & exactness prose: Integral & local discrepancy | `integralDiscrepancy`, `localDiscrepancy`, `localDiscrepancyL2`, `integral_localDiscrepancy_sq_eq`, `norm_localDiscrepancyL2_sq_eq`, `integralDiscrepancy_nonneg`, `integralDiscrepancy_eq_zero_iff_eigenfunction` |
| Eq (14)–(15): Minimal discrepancy & minimal sensitivity stationarity | `IsMinimalDiscrepancyPoint`, `isMinimalDiscrepancyPoint_of_isLocalMin`, `IsMinimalSensitivityPoint`, `isMinimalSensitivityPoint_of_isLocalMin` |
| Eq (16): Radial kinetic expectation `⟨v²⟩_{l,n}` | `kineticExpectation`, `kineticExpectation_eq`, `kineticExpectation_le_virial_kinetic`, `kineticExpectation_zero_angMom`, `energyFirst_linear_zero_angMom`, `kineticExpectation_pos` |
| Tables 1–2 & numerical comparison (lines 171–229) | Analytic properties & non-vacuity witnesses (`energyFirst_linear_pos`, `energyFirst_linear_zero_angMom`, `linear_ground_b_one_witness`); 4-digit decimal float tables comparing numerical quadrature/optimization values against literature `[1, 2]` are empirical computations outside the symbolic proofs |

## Canonical Carriers

Reuses `ODE.schrodingerOp` (`PaperLib.Analysis.ODE.CrumDarboux`), `Polynomial.genLaguerre` and Laguerre orthogonality/recurrences (`PaperLib.Analysis.OrthogonalPolynomials.{GenLaguerre,Laguerre.Basic}`), `Real.cardanoRoot` (`PaperLib.Analysis.Real.CardanoCubic`), `TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi` (`TauCeti.MeasureTheory.Integral.RpowLaplace`), and `MeasureTheory.Lp` (`Mathlib.MeasureTheory.Function.L2Space`).

## Formalization Notes

- **Variational parameter positivity**: Trial-space positivity and integrability make the implicit standing conditions `0 < a`, `0 < b`, and `0 ≤ k` explicit.
- **Equations (10)–(13) (`L²` domain regularity)**: Membership `H ψ ∈ L²((0, ∞))` for `E^(2)` and `d_{l,n}` requires the radial boundary regularity `1 < 2 * l + 2 * b` near `r = 0⁺`, ensuring `G_{l,n}'' ∈ L²((0, 1))` when `l = 0` (automatically satisfied for all `l ≥ 1`, and `b > 1/2` for `l = 0`).
- **Equations (11)–(13) (non-vanishing energy denominator)**: Because Equations (11)–(13) divide by `E^(1)_{l,n}(b)`, nonnegativity, `d_{l,n}(b) = ‖D_{l,n}(b)‖²`, and `d_{l,n}(b) = 0 ↔ exact eigenfunction` carry the explicit hypothesis `energyFirst l n k b ≠ 0` (while `hamiltonianSqExpectation_eq_energyFirst_sq_iff` and `energySecond_eq_abs_energyFirst_iff` establish the unconditional variance equivalence without dividing by `E^(1)`).
- **Equations (12) and (14) (notation clarifications)**: In Equation (12), the source denominator `⟨ψ⁰_{l,n}(b, r) | H | ψ⁰_{l,n}(b, r)⟩` denotes the scalar expectation value `E^(1)_{l,n}(b) = ⟨ψ⁰_{l,n}(b) | H | ψ⁰_{l,n}(b)⟩`; in Equation (14), `d_{nl}(b)` denotes `d_{l,n}(b)`.
