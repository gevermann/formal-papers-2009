module

/- Source paper attribution (adapted work):
Author: S. Moradi.
Title: "Fixed-Point Theorem For Mappings Satisfying a General Contractive Condition Of Integral
Type Depended an Another Function", arXiv:0903.1574v1 (https://arxiv.org/abs/0903.1574).
Copyright (c) 2009 S. Moradi. Licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0):
https://creativecommons.org/licenses/by/3.0/
Legal code: https://creativecommons.org/licenses/by/3.0/legalcode
Provided without warranties of any kind (see Sections 5-6 of the CC BY 3.0 license for the
disclaimer of warranties and limitation of liability).
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted and modified from the
source preprint above. No endorsement by the original author or licensor is implied. -/

public import PaperLib.Topology.FixedPoint.IntegralContraction
public import Papers.arxiv_0903_1574.Defs

/-!
# Moradi's Fixed-Point Theorem for Integral-Type Contractions Depending on Another Function

This module formalizes the fixed-point theorems of Section 1 and Section 2 of S. Moradi,
*Fixed-Point Theorem For Mappings Satisfying a General Contractive Condition Of Integral Type
Depended an Another Function* (`arXiv:0903.1574v1`):

1. **Branciari's and Rhoades's integral-type fixed-point theorems** (`branciari_fixedPoint_theorem`,
   `rhoades_fixedPoint_theorem`) on nonempty complete metric spaces.
2. **Range-conjugation bridge and intermediate orbit estimates**
   (`isRhoadesIntegralContraction_rangeConjMap`, `dist_lt_depCiricMax_of_ne`,
   `integral_step_le_of_moradi`, `integral_iterate_step_le_of_moradi`,
   `tendsto_dist_comp_iterate_succ`, `isBounded_range_comp_iterate`, `cauchySeq_comp_iterate`,
   `moradi_eq_of_isFixedPt`), showing that conjugating $S$ onto $\mathrm{range}(T)$ along an
   injective $T$ yields a Rhoades integral-type contraction on $\mathrm{range}(T)$ and establishes
   all transformed Picard-orbit decay, boundedness, and Cauchy properties.
3. **Moradi's main fixed-point theorem** (`moradi_fixedPoint_theorem`,
   `moradi_existsUnique_fixedPt`, `moradiFixedPoint`) on nonempty complete metric spaces, proving
   existence and uniqueness of the fixed point of $S$ under subsequential convergence of $T$ and
   global convergence of Picard iterates $S^n x \to b$ when $T$ is sequentially convergent, under
   standard Lean axioms.
4. **Specialization at $T = \mathrm{id}$** (`moradi_id_integral_ineq_iff`, `rhoades_of_moradi_id`)
   recovering Rhoades's theorem directly from `moradi_fixedPoint_theorem`.
5. **Discontinuous witness** (`moradi_discontinuous_counterexample`) demonstrating that the
   contractive integral inequality does not force continuity of $S$, while the main theorem itself
   holds unconditionally without assuming continuity of $S$.

## Main declarations

- `branciari_fixedPoint_theorem`, `rhoades_fixedPoint_theorem`: Section 1 baseline integral-type
  fixed-point theorems of Branciari and Rhoades.
- `isRhoadesIntegralContraction_rangeConjMap`: transfers Moradi's $T$-dependent integral inequality
  on $X$ to `IsRhoadesIntegralContraction` for `rangeConjMap hT_inj S` on $\mathrm{range}(T)$.
- `dist_lt_depCiricMax_of_ne`, `integral_step_le_of_moradi`,
  `integral_iterate_step_le_of_moradi`, `tendsto_dist_comp_iterate_succ`,
  `isBounded_range_comp_iterate`, `cauchySeq_comp_iterate`, `moradi_eq_of_isFixedPt`: intermediate
  strict inequality, step decay, boundedness, Cauchy property, and fixed-point uniqueness.
- `moradi_fixedPoint_theorem`, `moradi_existsUnique_fixedPt`, `moradiFixedPoint`,
  `tendsto_comp_iterate_moradiFixedPoint`, `tendsto_iterate_moradiFixedPoint`: Moradi's main
  fixed-point theorem and distinguished fixed-point API.
- `moradi_id_integral_ineq_iff`, `rhoades_of_moradi_id`: specialization to $T = \mathrm{id}$.
- `moradi_discontinuous_counterexample`: concrete witness on $\mathbb{R}$ satisfying all hypotheses
  of `moradi_fixedPoint_theorem` for which $S$ is discontinuous.

## Source correspondence

- Source preprint: `arXiv:0903.1574v1` (`main.tex`).
- Theorem 1.1 (lines 99–112): `branciari_fixedPoint_theorem`.
- Theorem 1.2 (lines 117–130): `rhoades_fixedPoint_theorem`.
- Theorem 2.1 and proof Steps 1–4 (lines 163–319):
  `isRhoadesIntegralContraction_rangeConjMap`, `dist_lt_depCiricMax_of_ne`,
  `integral_step_le_of_moradi`, `integral_iterate_step_le_of_moradi`,
  `tendsto_dist_comp_iterate_succ`, `isBounded_range_comp_iterate`, `cauchySeq_comp_iterate`,
  `moradi_eq_of_isFixedPt`, `moradi_existsUnique_fixedPt`, `moradiFixedPoint`,
  `moradiFixedPoint_def`, `isFixedPt_moradiFixedPoint`, `eq_moradiFixedPoint_of_isFixedPt`,
  `tendsto_comp_iterate_moradiFixedPoint`, `tendsto_iterate_moradiFixedPoint`,
  `moradi_fixedPoint_theorem`.
- Remark 2.2 and Equation (34) (lines 320–328): `moradi_id_integral_ineq_iff`,
  `rhoades_of_moradi_id`.
- Step 4 continuity formalization note (lines 182, 309–310):
  `moradi_discontinuous_counterexample`.

## Formalization notes

- **Proof-step note on continuity of $S$ (lines 182 and 309–310)**: At the beginning of the proof of
  Theorem 2.1 (line 182) and in Step 4 (lines 309–310), the text asserts that Inequality (4) implies
  continuity of $S$ and passes to the limit $S^{n(k)+1}(x) \to S(b)$ along a convergent subsequence
  $S^{n(k)}(x) \to b$. Because $m'(Tx, Ty)$ contains the self-displacement terms $d(Tx, TSx)$ and
  $d(Ty, TSy)$, Inequality (4) does not imply continuity of $S$: on $X = \mathbb{R}$, taking
  $T = \mathrm{id}$, $\varphi \equiv 1$, $k = 1/2$, and Kannan's piecewise map
  `kannanDiscontinuousMap` ($S(x) = 0$ for $x \le 2$ and $S(x) = -1/2$ for $x > 2$) satisfies all
  hypotheses of Theorem 2.1 while $S$ is discontinuous at $x = 2$
  (`moradi_discontinuous_counterexample`). The statement of Theorem 2.1 nevertheless holds
  unconditionally as written (`moradi_fixedPoint_theorem`): continuity and subsequential convergence
  of $T$ imply that $\mathrm{range}(T)$ is complete (`IsSubseqConvergentMap.completeSpace_range`),
  and the conjugated map `rangeConjMap hT_inj S` satisfies Rhoades's contractive condition on
  $\mathrm{range}(T)$, whose fixed-point proof requires no continuity assumption on $S$
  (`IsRhoadesIntegralContraction.dist_apply_eq_zero_of_tendsto_iterate`).
-/

public section

namespace Papers.arxiv_0903_1574

/-! ### Section 1: Branciari's and Rhoades's Integral-Type Fixed-Point Theorems -/

section BaselineTheorems

/-- Branciari's integral-type fixed-point theorem on a nonempty complete metric space: if
$k \in [0, 1)$, $\varphi$ is a positive integral kernel on $[0, \infty)$, and
$\int_0^{d(Sx, Sy)} \varphi(t)\,dt \le k \int_0^{d(x, y)} \varphi(t)\,dt$ for all $x, y \in X$,
then $S$ has a unique fixed point $b \in X$ and $\lim_{n \to \infty} S^n x = b$ for every
$x \in X$. -/
theorem branciari_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ)
    (hS : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ k * ∫ t in (0 : ℝ)..dist x y, φ t) :
    ∃ b : X, Function.IsFixedPt S b ∧ (∀ y : X, Function.IsFixedPt S y → y = b) ∧
      ∀ x : X, Filter.Tendsto (fun n ↦ S^[n] x) Filter.atTop (nhds b) := by
  have hB : IsBranciariContraction φ k S :=
    isBranciariContraction_iff.mpr ⟨hk₀, hk₁, hφ, hS⟩
  exact ⟨hB.fixedPoint, hB.isFixedPt_fixedPoint, fun _ hy ↦ hB.eq_fixedPoint_of_isFixedPt hy,
    hB.tendsto_iterate⟩

/-- Rhoades's Ćirić-integral-type fixed-point theorem on a nonempty complete metric space: if
$k \in [0, 1)$, $\varphi$ is a positive integral kernel on $[0, \infty)$, and
$\int_0^{d(Sx, Sy)} \varphi(t)\,dt \le k \int_0^{m(x, y)} \varphi(t)\,dt$ for all $x, y \in X$,
then $S$ has a unique fixed point $b \in X$ and $\lim_{n \to \infty} S^n x = b$ for every
$x \in X$. -/
theorem rhoades_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ)
    (hS : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t) :
    ∃ b : X, Function.IsFixedPt S b ∧ (∀ y : X, Function.IsFixedPt S y → y = b) ∧
      ∀ x : X, Filter.Tendsto (fun n ↦ S^[n] x) Filter.atTop (nhds b) := by
  have hR : IsRhoadesIntegralContraction φ k S :=
    isRhoadesIntegralContraction_iff.mpr ⟨hk₀, hk₁, hφ, hS⟩
  exact ⟨hR.fixedPoint, hR.isFixedPt_fixedPoint, fun _ hy ↦ hR.eq_fixedPoint_of_isFixedPt hy,
    hR.tendsto_iterate⟩

end BaselineTheorems

/-! ### Section 2: Range-Conjugation Bridge and Orbit Estimates -/

section MoradiPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- If $(T, S)$ satisfies Moradi's contractive integral inequality with $k \in [0, 1)$, positive
integral kernel $\varphi$, and injective auxiliary map $T : X \to X$, then the conjugated mapping
`rangeConjMap hT_inj S` on $\mathrm{range}(T)$ is a Rhoades integral-type contraction. -/
theorem isRhoadesIntegralContraction_rangeConjMap {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1)
    {S T : X → X} {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ)
    (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t) :
    IsRhoadesIntegralContraction φ k (rangeConjMap hT_inj S) := by
  refine isRhoadesIntegralContraction_iff.mpr ⟨hk₀, hk₁, hφ, fun u v ↦ ?_⟩
  let x : X := (Equiv.ofInjective T hT_inj).symm u
  let y : X := (Equiv.ofInjective T hT_inj).symm v
  have hu : u = Equiv.ofInjective T hT_inj x :=
    ((Equiv.ofInjective T hT_inj).apply_symm_apply u).symm
  have hv : v = Equiv.ofInjective T hT_inj y :=
    ((Equiv.ofInjective T hT_inj).apply_symm_apply v).symm
  rw [hu, hv, dist_rangeConjMap_ofInjective, ciricMax_rangeConjMap_ofInjective]
  exact hST x y

/-- Single-step integral contraction along a $T$-transformed Picard step:
$\int_0^{d(TSx, TS^2 x)} \varphi(t)\,dt \le k \int_0^{d(Tx, TSx)} \varphi(t)\,dt$. -/
theorem integral_step_le_of_moradi {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X}
    {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) :
    (∫ t in (0 : ℝ)..dist (T (S x)) (T (S (S x))), φ t) ≤
      k * ∫ t in (0 : ℝ)..dist (T x) (T (S x)), φ t := by
  have hstep := (isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST).integral_step_le
    (Equiv.ofInjective T hT_inj x)
  rw [rangeConjMap_ofInjective, rangeConjMap_ofInjective, Subtype.dist_eq, Subtype.dist_eq]
    at hstep
  simpa only [Equiv.ofInjective_apply] using hstep

/-- Iterated step-distance integral bound along a $T$-transformed Picard orbit:
$\int_0^{d(TS^n x, TS^{n+1} x)} \varphi(t)\,dt \le k^n \int_0^{d(Tx, TSx)} \varphi(t)\,dt$. -/
theorem integral_iterate_step_le_of_moradi {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X}
    {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) (n : ℕ) :
    (∫ t in (0 : ℝ)..dist (T (S^[n] x)) (T (S^[n + 1] x)), φ t) ≤
      k ^ n * ∫ t in (0 : ℝ)..dist (T x) (T (S x)), φ t := by
  have hiter :=
    (isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST).integral_iterate_step_le
      (Equiv.ofInjective T hT_inj x) n
  rw [Subtype.dist_eq, coe_rangeConjMap_iterate_ofInjective, coe_rangeConjMap_iterate_ofInjective,
    Subtype.dist_eq, coe_rangeConjMap_ofInjective] at hiter
  simpa only [Equiv.ofInjective_apply] using hiter

/-- Consecutive $T$-transformed Picard iterate distances converge to zero:
$\lim_{n \to \infty} d(T(S^n x), T(S^{n+1} x)) = 0$. -/
theorem tendsto_dist_comp_iterate_succ {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X}
    {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) :
    Filter.Tendsto (fun n ↦ dist (T (S^[n] x)) (T (S^[n + 1] x))) Filter.atTop (nhds 0) := by
  have htend :=
    (isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST).tendsto_dist_iterate_succ
      (Equiv.ofInjective T hT_inj x)
  simpa only [Subtype.dist_eq, coe_rangeConjMap_iterate_ofInjective] using htend

/-- Every $T$-transformed Picard orbit $\{T(S^n x) : n \in \mathbb{N}\}$ is metrically bounded. -/
theorem isBounded_range_comp_iterate {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X}
    {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ T (S^[n] x)) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp
    ((isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST).isBounded_range_iterate
      (Equiv.ofInjective T hT_inj x))
  refine Metric.isBounded_iff.mpr ⟨C, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  simpa only [Subtype.dist_eq, coe_rangeConjMap_iterate_ofInjective] using
    hC (Set.mem_range_self m) (Set.mem_range_self n)

/-- Every $T$-transformed Picard orbit $(T(S^n x))_{n \ge 0}$ is a Cauchy sequence. -/
theorem cauchySeq_comp_iterate {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X}
    {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) :
    CauchySeq (fun n : ℕ ↦ T (S^[n] x)) := by
  have hcauchy :=
    (isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST).cauchySeq_iterate
      (Equiv.ofInjective T hT_inj x)
  rw [Metric.cauchySeq_iff] at hcauchy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hcauchy ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  simpa only [Subtype.dist_eq, coe_rangeConjMap_iterate_ofInjective] using hN m hm n hn

end MoradiPseudoMetric

section MoradiMetric

variable {X : Type*} [MetricSpace X]

/-- On a metric space, under Moradi's contractive integral inequality with injective $T$, every pair
of distinct points $x \neq y$ satisfies $d(T(Sx), T(Sy)) < m'(Tx, Ty)$. -/
theorem dist_lt_depCiricMax_of_ne {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X}
    {φ : ℝ → ℝ} (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    {x y : X} (hne : x ≠ y) :
    dist (T (S x)) (T (S y)) < depCiricMax T S x y := by
  have hR := isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST
  have hpos : 0 < ciricMax (rangeConjMap hT_inj S)
      (Equiv.ofInjective T hT_inj x) (Equiv.ofInjective T hT_inj y) := by
    rw [ciricMax_rangeConjMap_ofInjective]
    exact (dist_pos.mpr (hT_inj.ne hne)).trans_le (dist_le_depCiricMax T S x y)
  simpa only [dist_rangeConjMap_ofInjective, ciricMax_rangeConjMap_ofInjective] using
    hR.dist_lt_ciricMax hpos

/-- Uniqueness of fixed points of $S$ on a metric space under Moradi's contractive integral
inequality with $k < 1$, positive integral kernel $\varphi$, and injective $T$. -/
theorem moradi_eq_of_isFixedPt {k : ℝ} (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_inj : Function.Injective T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    {b c : X} (hb : Function.IsFixedPt S b) (hc : Function.IsFixedPt S c) : b = c := by
  have hcm : depCiricMax T S b c = dist (T b) (T c) := by
    refine le_antisymm ?_ (dist_le_depCiricMax T S b c)
    rw [depCiricMax_le_iff, hb.eq, hc.eq, dist_self, dist_self]
    refine ⟨le_rfl, dist_nonneg, dist_nonneg, ?_⟩
    rw [dist_comm (T c) (T b)]
    linarith
  have hle : (∫ t in (0 : ℝ)..dist (T b) (T c), φ t) ≤
      k * ∫ t in (0 : ℝ)..dist (T b) (T c), φ t := by
    simpa only [hb.eq, hc.eq, hcm] using hST b c
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..dist (T b) (T c), φ t := hφ.integral_nonneg dist_nonneg
  have heq0 : (∫ t in (0 : ℝ)..dist (T b) (T c), φ t) = 0 := by nlinarith
  exact hT_inj (dist_eq_zero.mp ((hφ.integral_eq_zero_iff dist_nonneg).mp heq0))

end MoradiMetric

/-! ### Section 3: Moradi's Main Fixed-Point Theorem -/

section MoradiMainTheorem

/-- Existence and uniqueness of a fixed point of $S$ on a nonempty complete metric space under
Moradi's contractive integral inequality when $T$ is continuous, injective, and subsequentially
convergent. -/
theorem moradi_existsUnique_fixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t) :
    ∃! b : X, Function.IsFixedPt S b := by
  have hcomp : CompleteSpace (Set.range T) := hT_subseq.completeSpace_range hT_cont
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : Nonempty (Set.range T) := ⟨⟨T x₀, x₀, rfl⟩⟩
  have hR : IsRhoadesIntegralContraction φ k (rangeConjMap hT_inj S) :=
    isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST
  exact (existsUnique_isFixedPt_rangeConjMap_iff hT_inj S).mp hR.existsUnique_fixedPt

/-- Distinguished unique fixed point of $S$ furnished by `moradi_existsUnique_fixedPt`. -/
@[expose] noncomputable def moradiFixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t) : X :=
  (moradi_existsUnique_fixedPt hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST).choose

lemma moradiFixedPoint_def {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t) :
    moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST =
      (moradi_existsUnique_fixedPt hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST).choose :=
  rfl

/-- `moradiFixedPoint` is a fixed point of $S$. -/
@[simp]
theorem isFixedPt_moradiFixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t) :
    Function.IsFixedPt S (moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST) :=
  (moradi_existsUnique_fixedPt hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST).choose_spec.1

/-- Every fixed point of $S$ coincides with `moradiFixedPoint`. -/
theorem eq_moradiFixedPoint_of_isFixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    {c : X} (hc : Function.IsFixedPt S c) :
    c = moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST :=
  (moradi_existsUnique_fixedPt hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST).choose_spec.2 c hc

/-- Under subsequential convergence of $T$, every $T$-transformed Picard orbit $T(S^n x)$ converges
to $T(b)$, where $b$ is `moradiFixedPoint`. -/
theorem tendsto_comp_iterate_moradiFixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) :
    Filter.Tendsto (fun n ↦ T (S^[n] x)) Filter.atTop
      (nhds (T (moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST))) := by
  have hcomp : CompleteSpace (Set.range T) := hT_subseq.completeSpace_range hT_cont
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : Nonempty (Set.range T) := ⟨⟨T x₀, x₀, rfl⟩⟩
  let b : X := moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST
  have hR : IsRhoadesIntegralContraction φ k (rangeConjMap hT_inj S) :=
    isRhoadesIntegralContraction_rangeConjMap hk₀ hk₁ hφ hT_inj hST
  have hfix_sub : Function.IsFixedPt (rangeConjMap hT_inj S) (Equiv.ofInjective T hT_inj b) :=
    (isFixedPt_rangeConjMap_ofInjective_iff hT_inj S b).mpr
      (isFixedPt_moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST)
  have hb_eq : Equiv.ofInjective T hT_inj b = hR.fixedPoint :=
    hR.eq_fixedPoint_of_isFixedPt hfix_sub
  have htend_sub :
      Filter.Tendsto
        (fun n ↦ (rangeConjMap hT_inj S)^[n] (Equiv.ofInjective T hT_inj x))
        Filter.atTop (nhds (Equiv.ofInjective T hT_inj b)) := by
    rw [hb_eq]
    exact hR.tendsto_iterate (Equiv.ofInjective T hT_inj x)
  have htend_val := (continuous_subtype_val.tendsto (Equiv.ofInjective T hT_inj b)).comp htend_sub
  have hfn : ((↑) ∘ fun n ↦ (rangeConjMap hT_inj S)^[n] (Equiv.ofInjective T hT_inj x)) =
      fun n ↦ T (S^[n] x) :=
    funext fun n ↦ coe_rangeConjMap_iterate_ofInjective hT_inj S n x
  rw [hfn] at htend_val
  simpa only [Equiv.ofInjective_apply] using htend_val

/-- When $T$ is sequentially convergent, every Picard orbit $S^n x$ converges to
`moradiFixedPoint`. -/
theorem tendsto_iterate_moradiFixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_seq : IsSeqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t)
    (x : X) :
    Filter.Tendsto (fun n ↦ S^[n] x) Filter.atTop
      (nhds (moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_seq.isSubseqConvergentMap hST)) :=
  hT_seq.tendsto_of_tendsto_comp hT_cont hT_inj
    (tendsto_comp_iterate_moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj
      hT_seq.isSubseqConvergentMap hST x)

/-- Moradi's fixed-point theorem for mappings satisfying an integral-type contractive inequality
depending on an auxiliary function: on a nonempty complete metric space, if $k \in [0, 1)$,
$\varphi$ is a positive integral kernel, $T : X \to X$ is continuous, injective, and
subsequentially convergent, and
$\int_0^{d(TSx, TSy)} \varphi(t)\,dt \le k \int_0^{m'(Tx, Ty)} \varphi(t)\,dt$ for all $x, y \in X$,
then $S$ admits a unique fixed point $b \in X$, and if $T$ is sequentially convergent then
$\lim_{n \to \infty} S^n x = b$ for every $x \in X$. -/
theorem moradi_fixedPoint_theorem {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S T : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ) (hT_cont : Continuous T)
    (hT_inj : Function.Injective T) (hT_subseq : IsSubseqConvergentMap T)
    (hST : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (T (S x)) (T (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax T S x y, φ t) :
    ∃ b : X, Function.IsFixedPt S b ∧ (∀ y : X, Function.IsFixedPt S y → y = b) ∧
      (IsSeqConvergentMap T →
        ∀ x : X, Filter.Tendsto (fun n ↦ S^[n] x) Filter.atTop (nhds b)) :=
  ⟨moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST,
    isFixedPt_moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST,
    fun _ hy ↦ eq_moradiFixedPoint_of_isFixedPt hk₀ hk₁ hφ hT_cont hT_inj hT_subseq hST hy,
    fun hT_seq x ↦ tendsto_iterate_moradiFixedPoint hk₀ hk₁ hφ hT_cont hT_inj hT_seq hST x⟩

end MoradiMainTheorem

/-! ### Section 4: Specialization to $T = \mathrm{id}$ and Discontinuous Witness -/

section SpecializationAndWitness

/-- At $T = \mathrm{id}$, Moradi's contractive integral inequality is equivalent to Rhoades's
Ćirić-integral-type contractive inequality. -/
theorem moradi_id_integral_ineq_iff {X : Type*} [PseudoMetricSpace X] {k : ℝ} {S : X → X}
    {φ : ℝ → ℝ} :
    (∀ x y : X,
      (∫ t in (0 : ℝ)..dist ((id : X → X) (S x)) ((id : X → X) (S y)), φ t) ≤
        k * ∫ t in (0 : ℝ)..depCiricMax (id : X → X) S x y, φ t) ↔
    (∀ x y : X,
      (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤
        k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t) := by
  simp only [id_eq, depCiricMax_id_left]

/-- Rhoades's fixed-point theorem recovered directly as the $T = \mathrm{id}$ specialization of
`moradi_fixedPoint_theorem`. -/
theorem rhoades_of_moradi_id {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {k : ℝ} (hk₀ : 0 ≤ k) (hk₁ : k < 1) {S : X → X} {φ : ℝ → ℝ}
    (hφ : IsPositiveIntegralKernel φ)
    (hS : ∀ x y : X,
      (∫ t in (0 : ℝ)..dist (S x) (S y), φ t) ≤ k * ∫ t in (0 : ℝ)..ciricMax S x y, φ t) :
    ∃ b : X, Function.IsFixedPt S b ∧ (∀ y : X, Function.IsFixedPt S y → y = b) ∧
      ∀ x : X, Filter.Tendsto (fun n ↦ S^[n] x) Filter.atTop (nhds b) := by
  obtain ⟨b, hb_fix, hb_uniq, hb_tend⟩ :=
    moradi_fixedPoint_theorem hk₀ hk₁ hφ continuous_id Function.injective_id
      isSubseqConvergentMap_id (moradi_id_integral_ineq_iff.mpr hS)
  exact ⟨b, hb_fix, hb_uniq, hb_tend isSeqConvergentMap_id⟩

/-- Concrete witness on $\mathbb{R}$ (`S = kannanDiscontinuousMap`, `T = id`, $\varphi \equiv 1$,
$k = 1/2$) satisfying every hypothesis of `moradi_fixedPoint_theorem` (including sequential
convergence of $T$) while $S$ is discontinuous, showing that the $T$-dependent Ćirić-integral
contractive inequality does not imply continuity of $S$. -/
theorem moradi_discontinuous_counterexample :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      IsPositiveIntegralKernel (fun _ : ℝ ↦ (1 : ℝ)) ∧
      Continuous (id : ℝ → ℝ) ∧
      Function.Injective (id : ℝ → ℝ) ∧
      IsSubseqConvergentMap (id : ℝ → ℝ) ∧
      IsSeqConvergentMap (id : ℝ → ℝ) ∧
      (∀ x y : ℝ,
        (∫ t in (0 : ℝ)..dist ((id : ℝ → ℝ) (kannanDiscontinuousMap x))
            ((id : ℝ → ℝ) (kannanDiscontinuousMap y)), (fun _ : ℝ ↦ (1 : ℝ)) t) ≤
          (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..depCiricMax (id : ℝ → ℝ) kannanDiscontinuousMap x y,
            (fun _ : ℝ ↦ (1 : ℝ)) t) ∧
      ¬ Continuous kannanDiscontinuousMap := by
  have hR := isRhoadesIntegralContraction_kannanDiscontinuousMap
  exact ⟨hR.k_nonneg, hR.k_lt_one, hR.isPositiveIntegralKernel, continuous_id,
    Function.injective_id, isSubseqConvergentMap_id, isSeqConvergentMap_id,
    moradi_id_integral_ineq_iff.mpr hR.integral_dist_le, not_continuous_kannanDiscontinuousMap⟩

end SpecializationAndWitness

end Papers.arxiv_0903_1574

end
