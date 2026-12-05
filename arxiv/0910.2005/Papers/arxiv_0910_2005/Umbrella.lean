module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0910_2005.Defs
public import Papers.arxiv_0910_2005.SystemModel
public import Papers.arxiv_0910_2005.SelfRandomizedCode
public import Papers.arxiv_0910_2005.SelfRandomizedConcentration
public import Papers.arxiv_0910_2005.SelfRandomizedSkipConcentration
public import Papers.arxiv_0910_2005.RandomLoading
public import Papers.arxiv_0910_2005.RaabSteger
public import Papers.arxiv_0910_2005.RaabStegerLinear
public import Papers.arxiv_0910_2005.SelfRandomizedEfficiency
public import Papers.arxiv_0910_2005.LoadBalancingCode
public import Papers.arxiv_0910_2005.LoadBalancingAsymptotics

/-!
# Modulation Codes for Flash Memory Based on Load-Balancing Theory

Lean 4 formalization of Fan Zhang and Henry D. Pfister,
*Modulation Codes for Flash Memory Based on Load-Balancing Theory*,
`arXiv:0910.2005v1` (`cs.IT` / `math.IT`, 2009).

## Scope and Axiom Profile

All proved theorems and lemmas in this formalization hold under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Conjecture 1 (`thm:gamma2`) in Section IV-B
of the paper is stated as an explicit `Prop` definition
(`Papers.«arxiv-0910.2005».LoadBalancingEfficiencyConjecture`), while all algebraic
reductions, affine-permutation 2-transitivity properties, and asymptotic comparisons
(Remarks 8 and 9) in its proof sketch and accompanying discussion are proved under standard
Lean axioms.

## Module Structure

* `Papers.«arxiv-0910.2005».Defs` — Shared core definitions for Section II and Section V:
  cell-state vectors $\bar{s}_t$, valid modulation code class $\mathcal{Q}$, storage
  efficiency $\gamma$, total information bound $W$, stopping times $t_i, T$ via
  `TauCeti.orderStatistic`, minimum order-statistic survival/CDF/PDF, single-cell unit
  increments, and loss factor $\eta$.
* `Papers.«arxiv-0910.2005».SystemModel` — Section II (*System Model*) and Section V
  (*Simulation Results* loss factor $\eta$): i.i.d. minimum order-statistic CDF/survival via
  `TauCeti.Probability`, Fubini expectation proof linking Equation (4) (`eq:opt`) to
  `TauCeti.orderStatistic` and its $N = 1$ Equation (5) (`eq:opt2`) and discrete/continuous
  $N \to \infty$ worst-case limits, Shannon-entropy storage efficiency bounds — Equation (6)
  (`eq:storage_efficiency_bound2`) and Equation (7) (`eq:storage_efficiency_bound`) — via
  `PaperLib.InformationTheory.Entropy.Shannon`,
  vector-scalar alphabet equivalence $\mathbb{Z}_l^k \simeq \mathbb{Z}_{l^k}$, and
  single-cell unit-increment decodability bounds $n \ge kl - 1$, $n \ge k(l-1)$, and
  $n \ge l^k - 1$.
* `Papers.«arxiv-0910.2005».SelfRandomizedCode`, `SelfRandomizedConcentration`, &
  `SelfRandomizedSkipConcentration` — Section III (*Self-randomized Modulation Codes*):
  self-randomized decoder and encoders on $n = l^k$ cells, exact decodability and monotonicity,
  periodic shift randomization, write-trace measure-preserving bijection onto `Fin m → Fin n`,
  stutter-compression and stationary balance for the skip encoder, McDiarmid
  bounded-differences concentration, universal expectation bound
  $\mathbb{E}[\bar{s}_m(j)] \le m/n + 2$, Theorem 1 high-probability capacity guarantees for
  $\lceil l^k(q - q^{2/3}) \rceil$ rewrites on both `selfRandEncode` and the literal Step-1
  skip-on-repeat encoder `selfRandEncodeSkip` across all input distributions, Remark 2
  storage-efficiency limit, and Remark 4 impossibility on $n = l^k - 1$ cells.
* `Papers.«arxiv-0910.2005».RandomLoading`, `RaabSteger`, `RaabStegerLinear`, &
  `SelfRandomizedEfficiency` — Section IV-A (*Analysis for Moderately Large $q$*):
  balls-into-bins model bridged to `Measure.pi`, Equation (8) (`eq:maxload_ub`), Theorem 2
  (`thm:random_loading`) in all three regimes (plus proof-step witnesses), Remark 6, Lambert-$W$
  relation, Raab–Steger (1998) Theorem 1 two-sided concentration in both logarithmic and linear
  regimes, end-to-end Theorem 3 (`thm:gamma1`) on both `BallsConfig` and `selfRandEncode`
  stopping-time realized efficiency, literal $\theta = d(1) - 1$ / $c$ / constant-$q$ overflow
  witnesses, and Remarks 7–8.
* `Papers.«arxiv-0910.2005».LoadBalancingCode` & `LoadBalancingAsymptotics` — Section IV-B
  (*Load-balancing Modulation Codes*): encoder/decoder on $n = l^{k+1}$ cells over
  $\mathrm{GF}(l^{k+1})$, exact decodability, 2-transitivity of $\pi_x^{(a,b)}$, CRT
  full-period discrepancy witnesses and repaired full-period schedule, stopping-time bounds for
  both schedules, parameter-free Conjecture 1 (`thm:gamma2`) and constant-$q$ witness, Remark 8,
  and Remark 9 (`rem:If--is`) asymptotic dominance $\gamma_1(n)/\gamma_2(n) \to 0$.
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

end Papers.arxiv_0910_2005
