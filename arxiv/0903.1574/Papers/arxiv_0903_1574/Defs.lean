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

public import PaperLib.Topology.FixedPoint.FixedCircle

/-!
# Sequentially Convergent Mappings, Dependent Ćirić Maxima, and Range Conjugation

This module develops the foundational definitions and structural lemmas for S. Moradi's fixed-point
theorem on integral-type contractions depending on an auxiliary self-mapping (`arXiv:0903.1574v1`):

1. **Sequentially and subsequentially convergent self-mappings** (`IsSeqConvergentMap`,
   `IsSubseqConvergentMap`) at topological generality, their closure under composition and
   homeomorphisms, sequential closedness, closedness, and metric completeness of $\mathrm{range}(T)$
   under continuity, Picard limit pullbacks along injective sequentially convergent maps, and
   positive/negative benchmark checks on $\mathbb{R}$ (`abs`, constant maps).
2. **Auxiliary-map Ćirić displacement quantity** `depCiricMax T S x y`
   ($m'(Tx, Ty)$) on pseudometric spaces, recovering `ciricMax S x y` when $T = \mathrm{id}$,
   together with its component bounds, symmetry, diagonal evaluation, and Picard-iterate expansion.
3. **Range conjugation** `rangeConjMap hT S` of $S : X \to X$ onto $\mathrm{range}(T)$ along an
   injective map $T : X \to X$, transporting iterates, subtype distances, `ciricMax` to
   `depCiricMax`, and fixed points between $\mathrm{range}(T)$ and $X$.

## Main declarations

- `IsSeqConvergentMap`, `IsSubseqConvergentMap`: sequentially and subsequentially convergent
  self-mappings on topological spaces.
- `IsSubseqConvergentMap.isSeqClosed_range`, `IsSubseqConvergentMap.isClosed_range`,
  `IsSubseqConvergentMap.completeSpace_range`: sequential closedness, closedness, and completeness
  of $\mathrm{range}(T)$ for continuous subsequentially convergent mappings.
- `IsSeqConvergentMap.tendsto_of_tendsto_comp`: pulling back sequential convergence along a
  continuous injective sequentially convergent mapping on a Hausdorff space.
- `isSubseqConvergentMap_abs`, `not_isSeqConvergentMap_abs`,
  `not_isSubseqConvergentMap_const_zero`: separating witnesses on $\mathbb{R}$.
- `depCiricMax`, `depCiricMax_id_left`, `depCiricMax_iterate`: $T$-dependent Ćirić displacement
  quantity $m'(Tx, Ty)$, specialization to `ciricMax`, and iterate expansion.
- `rangeConjMap`, `ciricMax_rangeConjMap_ofInjective`, `isFixedPt_rangeConjMap_ofInjective_iff`:
  conjugation of $S$ onto $\mathrm{range}(T)$ along an injective $T$, identifying `ciricMax` on
  $\mathrm{range}(T)$ with `depCiricMax` on $X$ and preserving fixed points.

## Source correspondence

- Source preprint: `arXiv:0903.1574v1` (`main.tex`).
- Definition 1.3 (lines 144–151): `IsSeqConvergentMap`, `isSeqConvergentMap_def`,
  `isSeqConvergentMap_iff`, `IsSubseqConvergentMap`, `isSubseqConvergentMap_def`,
  `isSubseqConvergentMap_iff`, `IsSeqConvergentMap.isSubseqConvergentMap`,
  `isSeqConvergentMap_id`, `isSubseqConvergentMap_id`, `IsSeqConvergentMap.comp`,
  `IsSubseqConvergentMap.comp`, `Homeomorph.isSeqConvergentMap`,
  `Homeomorph.isSubseqConvergentMap`, `IsSubseqConvergentMap.isSeqClosed_range`,
  `IsSubseqConvergentMap.isClosed_range`, `IsSubseqConvergentMap.completeSpace_range`,
  `IsSeqConvergentMap.tendsto_of_tendsto_comp`, `isSubseqConvergentMap_abs`,
  `not_isSeqConvergentMap_abs`, `not_isSubseqConvergentMap_const_zero`.
- Equation (5) (line 168) and Equation (8) (lines 185–189): `depCiricMax`, `depCiricMax_def`,
  `depCiricMax_apply`, `depCiricMax_id_left`, `depCiricMax_nonneg`, `dist_le_depCiricMax`,
  `dist_self_left_le_depCiricMax`, `dist_self_right_le_depCiricMax`, `dist_avg_le_depCiricMax`,
  `depCiricMax_le_iff`, `depCiricMax_comm`, `depCiricMax_self`, `depCiricMax_iterate`,
  `rangeConjMap`, `rangeConjMap_def`, `rangeConjMap_ofInjective`, `rangeConjMap_mk`,
  `coe_rangeConjMap_ofInjective`, `rangeConjMap_iterate_ofInjective`, `rangeConjMap_iterate_mk`,
  `coe_rangeConjMap_iterate_ofInjective`, `isFixedPt_rangeConjMap_ofInjective_iff`,
  `isFixedPt_rangeConjMap_mk_iff`, `isFixedPt_rangeConjMap_iff`,
  `existsUnique_isFixedPt_rangeConjMap_iff`, `dist_rangeConjMap_ofInjective`,
  `ciricMax_rangeConjMap_ofInjective`.
-/

public section

namespace Papers.arxiv_0903_1574

section SeqConvergent

variable {X : Type*} [TopologicalSpace X] {T S : X → X}

/-- A self-mapping $T : X \to X$ on a topological space is *sequentially convergent* if every
sequence $(y_n)$ in $X$ whose image $(T(y_n))$ converges in $X$ itself converges in $X$. -/
@[expose] def IsSeqConvergentMap (T : X → X) : Prop :=
  ∀ y : ℕ → X, (∃ a : X, Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds a)) →
    ∃ b : X, Filter.Tendsto y Filter.atTop (nhds b)

lemma isSeqConvergentMap_def (T : X → X) :
    IsSeqConvergentMap T =
      ∀ y : ℕ → X, (∃ a : X, Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds a)) →
        ∃ b : X, Filter.Tendsto y Filter.atTop (nhds b) := rfl

@[grind =]
lemma isSeqConvergentMap_iff :
    IsSeqConvergentMap T ↔
      ∀ y : ℕ → X, (∃ a : X, Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds a)) →
        ∃ b : X, Filter.Tendsto y Filter.atTop (nhds b) := Iff.rfl

/-- A self-mapping $T : X \to X$ on a topological space is *subsequentially convergent* if every
sequence $(y_n)$ in $X$ whose image $(T(y_n))$ converges in $X$ admits a convergent subsequence. -/
@[expose] def IsSubseqConvergentMap (T : X → X) : Prop :=
  ∀ y : ℕ → X, (∃ a : X, Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds a)) →
    ∃ (b : X) (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (y ∘ φ) Filter.atTop (nhds b)

lemma isSubseqConvergentMap_def (T : X → X) :
    IsSubseqConvergentMap T =
      ∀ y : ℕ → X, (∃ a : X, Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds a)) →
        ∃ (b : X) (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (y ∘ φ) Filter.atTop (nhds b) :=
  rfl

@[grind =]
lemma isSubseqConvergentMap_iff :
    IsSubseqConvergentMap T ↔
      ∀ y : ℕ → X, (∃ a : X, Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds a)) →
        ∃ (b : X) (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (y ∘ φ) Filter.atTop (nhds b) :=
  Iff.rfl

/-- Every sequentially convergent self-mapping is subsequentially convergent. -/
theorem IsSeqConvergentMap.isSubseqConvergentMap (hT : IsSeqConvergentMap T) :
    IsSubseqConvergentMap T := by
  intro y hy
  obtain ⟨b, hb⟩ := hT y hy
  exact ⟨b, id, strictMono_id, hb⟩

@[simp]
lemma isSeqConvergentMap_id : IsSeqConvergentMap (id : X → X) := fun _ h ↦ h

@[simp]
lemma isSubseqConvergentMap_id : IsSubseqConvergentMap (id : X → X) :=
  isSeqConvergentMap_id.isSubseqConvergentMap

/-- Sequentially convergent self-mappings are closed under composition. -/
theorem IsSeqConvergentMap.comp (hT : IsSeqConvergentMap T) (hS : IsSeqConvergentMap S) :
    IsSeqConvergentMap (T ∘ S) :=
  fun y hy ↦ hS y (hT (S ∘ y) hy)

/-- Subsequentially convergent self-mappings are closed under composition. -/
theorem IsSubseqConvergentMap.comp (hT : IsSubseqConvergentMap T) (hS : IsSubseqConvergentMap S) :
    IsSubseqConvergentMap (T ∘ S) := by
  intro y hy
  obtain ⟨c, φ, hφ, hc⟩ := hT (S ∘ y) hy
  obtain ⟨b, ψ, hψ, hb⟩ := hS (y ∘ φ) ⟨c, hc⟩
  exact ⟨b, φ ∘ ψ, hφ.comp hψ, hb⟩

/-- Every self-homeomorphism of a topological space is sequentially convergent. -/
theorem Homeomorph.isSeqConvergentMap (e : X ≃ₜ X) : IsSeqConvergentMap e := by
  rintro y ⟨a, ha⟩
  refine ⟨e.symm a, ?_⟩
  have hsymm := (e.continuous_symm.tendsto a).comp ha
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using hsymm

/-- Every self-homeomorphism of a topological space is subsequentially convergent. -/
theorem Homeomorph.isSubseqConvergentMap (e : X ≃ₜ X) : IsSubseqConvergentMap e :=
  (Homeomorph.isSeqConvergentMap e).isSubseqConvergentMap

end SeqConvergent

section SeqConvergentT2

variable {X : Type*} [TopologicalSpace X] [T2Space X] {T : X → X}

/-- On a Hausdorff space, the range of a continuous subsequentially convergent self-mapping is
sequentially closed. -/
theorem IsSubseqConvergentMap.isSeqClosed_range (hT : IsSubseqConvergentMap T)
    (hcont : Continuous T) : IsSeqClosed (Set.range T) := by
  intro x p hx hp
  choose y hy using hx
  have hTy : Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds p) := by
    simpa only [hy] using hp
  obtain ⟨b, φ, hφ, hb⟩ := hT y ⟨p, hTy⟩
  have hsub₁ : Filter.Tendsto (fun k ↦ T (y (φ k))) Filter.atTop (nhds (T b)) :=
    (hcont.tendsto b).comp hb
  have hsub₂ : Filter.Tendsto (fun k ↦ T (y (φ k))) Filter.atTop (nhds p) :=
    hTy.comp hφ.tendsto_atTop
  exact ⟨b, tendsto_nhds_unique hsub₁ hsub₂⟩

/-- On a Hausdorff space, if $T$ is continuous, injective, and sequentially convergent, then
$T(y_n) \to T(b)$ implies $y_n \to b$. -/
theorem IsSeqConvergentMap.tendsto_of_tendsto_comp (hT : IsSeqConvergentMap T)
    (hcont : Continuous T) (hinj : Function.Injective T) {y : ℕ → X} {b : X}
    (hy : Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds (T b))) :
    Filter.Tendsto y Filter.atTop (nhds b) := by
  obtain ⟨c, hc⟩ := hT y ⟨T b, hy⟩
  have hTc : Filter.Tendsto (fun n ↦ T (y n)) Filter.atTop (nhds (T c)) :=
    (hcont.tendsto c).comp hc
  exact hinj (tendsto_nhds_unique hTc hy) ▸ hc

end SeqConvergentT2

section SeqConvergentFirstCountable

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [T2Space X] {T : X → X}

/-- On a first-countable Hausdorff space (in particular, any metric space), the range of a
continuous subsequentially convergent self-mapping is closed. -/
theorem IsSubseqConvergentMap.isClosed_range (hT : IsSubseqConvergentMap T)
    (hcont : Continuous T) : IsClosed (Set.range T) :=
  (hT.isSeqClosed_range hcont).isClosed

end SeqConvergentFirstCountable

section SeqConvergentCompleteMetric

variable {X : Type*} [MetricSpace X] [CompleteSpace X] {T : X → X}

/-- On a complete metric space, the range of a continuous subsequentially convergent self-mapping
is a complete metric subspace. -/
theorem IsSubseqConvergentMap.completeSpace_range (hT : IsSubseqConvergentMap T)
    (hcont : Continuous T) : CompleteSpace (Set.range T) :=
  (hT.isClosed_range hcont).completeSpace_coe

end SeqConvergentCompleteMetric

section SeqConvergentBenchmarks

/-- The absolute value map $\mathrm{abs} : \mathbb{R} \to \mathbb{R}$ is subsequentially
convergent: every sequence with convergent absolute values is bounded and therefore admits a
convergent subsequence by sequential compactness of closed intervals. -/
theorem isSubseqConvergentMap_abs : IsSubseqConvergentMap (abs : ℝ → ℝ) := by
  rintro y ⟨a, ha⟩
  have hbdd : Bornology.IsBounded (Set.range fun n ↦ |y n|) :=
    Metric.isBounded_range_of_tendsto _ ha
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd
  have hmem : ∀ n, y n ∈ Set.Icc (-R) R := by
    intro n
    have hn : |y n| ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_abs] at hn
    exact abs_le.mp hn
  obtain ⟨b, _, φ, hφ, hb⟩ := isCompact_Icc.isSeqCompact hmem
  exact ⟨b, φ, hφ, hb⟩

/-- The absolute value map $\mathrm{abs} : \mathbb{R} \to \mathbb{R}$ is not sequentially
convergent, as witnessed by the alternating sequence $y_n = (-1)^n$. -/
theorem not_isSeqConvergentMap_abs : ¬ IsSeqConvergentMap (abs : ℝ → ℝ) := by
  intro h
  have habs : Filter.Tendsto (fun n : ℕ ↦ |((-1 : ℝ) ^ n)|) Filter.atTop (nhds 1) := by
    simpa only [abs_pow, abs_neg, abs_one, one_pow] using tendsto_const_nhds
  obtain ⟨b, hb⟩ := h (fun n ↦ (-1 : ℝ) ^ n) ⟨1, habs⟩
  have heven_mono : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ hlt ↦ by dsimp; omega
  have hodd_mono : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun _ _ hlt ↦ by dsimp; omega
  have heven_lim : Filter.Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) Filter.atTop (nhds b) :=
    hb.comp heven_mono.tendsto_atTop
  have heven_one : Filter.Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) Filter.atTop (nhds 1) := by
    simpa only [pow_mul, neg_one_sq, one_pow] using tendsto_const_nhds
  have hodd_lim : Filter.Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) Filter.atTop (nhds b) :=
    hb.comp hodd_mono.tendsto_atTop
  have hodd_eq : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) = fun _ ↦ -1 :=
    funext fun k ↦ by rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  have hodd_neg : Filter.Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) Filter.atTop (nhds (-1)) :=
    hodd_eq ▸ tendsto_const_nhds
  have hb₁ : b = 1 := tendsto_nhds_unique heven_lim heven_one
  have hb₂ : b = -1 := tendsto_nhds_unique hodd_lim hodd_neg
  linarith

/-- The constant zero map on $\mathbb{R}$ is not subsequentially convergent, as witnessed by the
unbounded sequence $y_n = n$. -/
theorem not_isSubseqConvergentMap_const_zero : ¬ IsSubseqConvergentMap (fun _ : ℝ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨b, φ, hφ, hb⟩ := h (fun n : ℕ ↦ (n : ℝ)) ⟨0, tendsto_const_nhds⟩
  have htop : Filter.Tendsto ((fun n : ℕ ↦ (n : ℝ)) ∘ φ) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  exact not_tendsto_nhds_of_tendsto_atTop htop b hb

end SeqConvergentBenchmarks

section DepCiricMax

variable {X : Type*} [PseudoMetricSpace X]

/-- Auxiliary-map Ćirić displacement quantity
$m'(Tx, Ty) = \max \{d(Tx, Ty), d(Tx, TSx), d(Ty, TSy), \tfrac{1}{2}(d(Tx, TSy) + d(Ty, TSx))\}$
associated with self-mappings $T, S : X \to X$ on a pseudometric space. -/
@[expose] noncomputable def depCiricMax (T S : X → X) (x y : X) : ℝ :=
  max (dist (T x) (T y))
    (max (dist (T x) (T (S x)))
      (max (dist (T y) (T (S y))) ((dist (T x) (T (S y)) + dist (T y) (T (S x))) / 2)))

lemma depCiricMax_def (T S : X → X) : depCiricMax T S = fun x y ↦
    max (dist (T x) (T y))
      (max (dist (T x) (T (S x)))
        (max (dist (T y) (T (S y))) ((dist (T x) (T (S y)) + dist (T y) (T (S x))) / 2))) :=
  rfl

@[grind =]
lemma depCiricMax_apply (T S : X → X) (x y : X) : depCiricMax T S x y =
    max (dist (T x) (T y))
      (max (dist (T x) (T (S x)))
        (max (dist (T y) (T (S y))) ((dist (T x) (T (S y)) + dist (T y) (T (S x))) / 2))) :=
  rfl

/-- Specializing `depCiricMax T S` to $T = \mathrm{id}$ recovers Ćirić's `ciricMax S`. -/
@[simp]
lemma depCiricMax_id_left (S : X → X) (x y : X) : depCiricMax id S x y = ciricMax S x y := by
  rw [depCiricMax_apply, ciricMax_apply]
  rfl

/-- `depCiricMax T S x y` is nonnegative for all $x, y \in X$. -/
lemma depCiricMax_nonneg (T S : X → X) (x y : X) : 0 ≤ depCiricMax T S x y :=
  le_max_of_le_left dist_nonneg

/-- First component bound $d(Tx, Ty) \le m'(Tx, Ty)$. -/
lemma dist_le_depCiricMax (T S : X → X) (x y : X) : dist (T x) (T y) ≤ depCiricMax T S x y :=
  le_max_left _ _

/-- Second component bound $d(Tx, TSx) \le m'(Tx, Ty)$. -/
lemma dist_self_left_le_depCiricMax (T S : X → X) (x y : X) :
    dist (T x) (T (S x)) ≤ depCiricMax T S x y :=
  le_trans (le_max_left _ _) (le_max_right _ _)

/-- Third component bound $d(Ty, TSy) \le m'(Tx, Ty)$. -/
lemma dist_self_right_le_depCiricMax (T S : X → X) (x y : X) :
    dist (T y) (T (S y)) ≤ depCiricMax T S x y :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Fourth component bound $\tfrac{1}{2}(d(Tx, TSy) + d(Ty, TSx)) \le m'(Tx, Ty)$. -/
lemma dist_avg_le_depCiricMax (T S : X → X) (x y : X) :
    (dist (T x) (T (S y)) + dist (T y) (T (S x))) / 2 ≤ depCiricMax T S x y :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma depCiricMax_le_iff {T S : X → X} {x y : X} {c : ℝ} :
    depCiricMax T S x y ≤ c ↔ dist (T x) (T y) ≤ c ∧ dist (T x) (T (S x)) ≤ c ∧
      dist (T y) (T (S y)) ≤ c ∧ (dist (T x) (T (S y)) + dist (T y) (T (S x))) / 2 ≤ c := by
  simp only [depCiricMax_apply, max_le_iff]

private lemma depCiricMax_le_swap (T S : X → X) (x y : X) :
    depCiricMax T S x y ≤ depCiricMax T S y x := by
  rw [depCiricMax_le_iff]
  refine ⟨?_, dist_self_right_le_depCiricMax T S y x, dist_self_left_le_depCiricMax T S y x, ?_⟩
  · simpa only [dist_comm] using dist_le_depCiricMax T S y x
  · simpa only [add_comm] using dist_avg_le_depCiricMax T S y x

/-- Symmetry of `depCiricMax T S x y` in $x$ and $y$. -/
lemma depCiricMax_comm (T S : X → X) (x y : X) : depCiricMax T S x y = depCiricMax T S y x :=
  le_antisymm (depCiricMax_le_swap T S x y) (depCiricMax_le_swap T S y x)

@[simp]
lemma depCiricMax_self (T S : X → X) (x : X) : depCiricMax T S x x = dist (T x) (T (S x)) := by
  refine le_antisymm ?_ (dist_self_left_le_depCiricMax T S x x)
  rw [depCiricMax_le_iff, dist_self]
  refine ⟨dist_nonneg, le_rfl, le_rfl, ?_⟩
  linarith

/-- Expansion of `depCiricMax T S` along Picard iterates $S^m x$ and $S^n x$. -/
theorem depCiricMax_iterate (T S : X → X) (x : X) (m n : ℕ) :
    depCiricMax T S (S^[m] x) (S^[n] x) =
      max (dist (T (S^[m] x)) (T (S^[n] x)))
        (max (dist (T (S^[m] x)) (T (S^[m + 1] x)))
          (max (dist (T (S^[n] x)) (T (S^[n + 1] x)))
            ((dist (T (S^[m] x)) (T (S^[n + 1] x)) +
              dist (T (S^[n] x)) (T (S^[m + 1] x))) / 2))) := by
  simp only [depCiricMax_apply, Function.iterate_succ_apply']

end DepCiricMax

section RangeConjMap

variable {X : Type*}

/-- Conjugation of a self-mapping $S : X \to X$ onto $\mathrm{range}(T)$ along an injective map
$T : X \to X$, sending $T(x) \in \mathrm{range}(T)$ to $T(S(x)) \in \mathrm{range}(T)$. -/
@[expose] noncomputable def rangeConjMap {T : X → X} (hT : Function.Injective T) (S : X → X) :
    Set.range T → Set.range T :=
  fun z ↦ Equiv.ofInjective T hT (S ((Equiv.ofInjective T hT).symm z))

lemma rangeConjMap_def {T : X → X} (hT : Function.Injective T) (S : X → X) :
    rangeConjMap hT S = fun z ↦ Equiv.ofInjective T hT (S ((Equiv.ofInjective T hT).symm z)) :=
  rfl

/-- `rangeConjMap hT S` transports `Equiv.ofInjective T hT x` to `Equiv.ofInjective T hT (S x)`. -/
@[grind =]
lemma rangeConjMap_ofInjective {T : X → X} (hT : Function.Injective T) (S : X → X) (x : X) :
    rangeConjMap hT S (Equiv.ofInjective T hT x) = Equiv.ofInjective T hT (S x) := by
  simp only [rangeConjMap_def, Equiv.symm_apply_apply]

@[simp]
lemma rangeConjMap_mk {T : X → X} (hT : Function.Injective T) (S : X → X) (x : X)
    (hx : T x ∈ Set.range T) :
    rangeConjMap hT S ⟨T x, hx⟩ = ⟨T (S x), Set.mem_range_self (S x)⟩ := by
  have hmk : (⟨T x, hx⟩ : Set.range T) = Equiv.ofInjective T hT x := by
    simp only [Equiv.ofInjective_apply]
  rw [hmk, rangeConjMap_ofInjective, Equiv.ofInjective_apply]

/-- Underlying ambient value of `rangeConjMap hT S` on `Equiv.ofInjective T hT x`. -/
@[grind =]
lemma coe_rangeConjMap_ofInjective {T : X → X} (hT : Function.Injective T) (S : X → X) (x : X) :
    (rangeConjMap hT S (Equiv.ofInjective T hT x) : X) = T (S x) := by
  rw [rangeConjMap_ofInjective, Equiv.ofInjective_apply]

/-- Iterating `rangeConjMap hT S` transports `Equiv.ofInjective T hT x` to
`Equiv.ofInjective T hT (S^[n] x)`. -/
@[grind =]
lemma rangeConjMap_iterate_ofInjective {T : X → X} (hT : Function.Injective T) (S : X → X)
    (n : ℕ) (x : X) :
    (rangeConjMap hT S)^[n] (Equiv.ofInjective T hT x) = Equiv.ofInjective T hT (S^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, rangeConjMap_ofInjective, ih, ← Function.iterate_succ_apply]

@[simp]
lemma rangeConjMap_iterate_mk {T : X → X} (hT : Function.Injective T) (S : X → X)
    (n : ℕ) (x : X) (hx : T x ∈ Set.range T) :
    (rangeConjMap hT S)^[n] ⟨T x, hx⟩ = ⟨T (S^[n] x), Set.mem_range_self (S^[n] x)⟩ := by
  have hmk : (⟨T x, hx⟩ : Set.range T) = Equiv.ofInjective T hT x := by
    simp only [Equiv.ofInjective_apply]
  rw [hmk, rangeConjMap_iterate_ofInjective, Equiv.ofInjective_apply]

/-- Ambient value of the $n$-th iterate of `rangeConjMap hT S` at `Equiv.ofInjective T hT x`. -/
@[grind =]
lemma coe_rangeConjMap_iterate_ofInjective {T : X → X} (hT : Function.Injective T) (S : X → X)
    (n : ℕ) (x : X) :
    ((rangeConjMap hT S)^[n] (Equiv.ofInjective T hT x) : X) = T (S^[n] x) := by
  rw [rangeConjMap_iterate_ofInjective, Equiv.ofInjective_apply]

/-- `Equiv.ofInjective T hT b` is a fixed point of `rangeConjMap hT S` if and only if $b$ is a
fixed point of $S$. -/
@[grind =]
lemma isFixedPt_rangeConjMap_ofInjective_iff {T : X → X} (hT : Function.Injective T) (S : X → X)
    (b : X) :
    Function.IsFixedPt (rangeConjMap hT S) (Equiv.ofInjective T hT b) ↔
      Function.IsFixedPt S b := by
  rw [Function.IsFixedPt, rangeConjMap_ofInjective, Equiv.apply_eq_iff_eq, Function.IsFixedPt]

@[simp]
lemma isFixedPt_rangeConjMap_mk_iff {T : X → X} (hT : Function.Injective T) (S : X → X)
    (b : X) (hb : T b ∈ Set.range T) :
    Function.IsFixedPt (rangeConjMap hT S) ⟨T b, hb⟩ ↔ Function.IsFixedPt S b := by
  have hmk : (⟨T b, hb⟩ : Set.range T) = Equiv.ofInjective T hT b := by
    simp only [Equiv.ofInjective_apply]
  rw [hmk, isFixedPt_rangeConjMap_ofInjective_iff]

/-- A point $z \in \mathrm{range}(T)$ is fixed by `rangeConjMap hT S` if and only if its unique
$T$-preimage is fixed by $S$. -/
lemma isFixedPt_rangeConjMap_iff {T : X → X} (hT : Function.Injective T) (S : X → X)
    (z : Set.range T) :
    Function.IsFixedPt (rangeConjMap hT S) z ↔
      Function.IsFixedPt S ((Equiv.ofInjective T hT).symm z) := by
  conv_lhs => rw [← (Equiv.ofInjective T hT).apply_symm_apply z]
  exact isFixedPt_rangeConjMap_ofInjective_iff hT S _

/-- Unique fixed points of `rangeConjMap hT S` on $\mathrm{range}(T)$ correspond to unique fixed
points of $S$ on $X$. -/
theorem existsUnique_isFixedPt_rangeConjMap_iff {T : X → X} (hT : Function.Injective T)
    (S : X → X) :
    (∃! z : Set.range T, Function.IsFixedPt (rangeConjMap hT S) z) ↔
      ∃! b : X, Function.IsFixedPt S b :=
  ((Equiv.ofInjective T hT).existsUnique_congr fun b ↦
    (isFixedPt_rangeConjMap_ofInjective_iff hT S b).symm).symm

end RangeConjMap

section RangeConjMapPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Subtype distance between `rangeConjMap hT S` images of `Equiv.ofInjective T hT x` and
`Equiv.ofInjective T hT y` equals $d(T(S(x)), T(S(y)))$. -/
lemma dist_rangeConjMap_ofInjective {T : X → X} (hT : Function.Injective T) (S : X → X)
    (x y : X) :
    dist (rangeConjMap hT S (Equiv.ofInjective T hT x))
      (rangeConjMap hT S (Equiv.ofInjective T hT y)) = dist (T (S x)) (T (S y)) := by
  rw [Subtype.dist_eq, coe_rangeConjMap_ofInjective, coe_rangeConjMap_ofInjective]

/-- Evaluating `ciricMax` of `rangeConjMap hT S` on $\mathrm{range}(T)$ at
`Equiv.ofInjective T hT x` and `Equiv.ofInjective T hT y` recovers `depCiricMax T S x y`. -/
theorem ciricMax_rangeConjMap_ofInjective {T : X → X} (hT : Function.Injective T) (S : X → X)
    (x y : X) :
    ciricMax (rangeConjMap hT S) (Equiv.ofInjective T hT x) (Equiv.ofInjective T hT y) =
      depCiricMax T S x y := by
  rw [ciricMax_apply, depCiricMax_apply]
  simp only [Subtype.dist_eq, coe_rangeConjMap_ofInjective]
  simp only [Equiv.ofInjective_apply]

end RangeConjMapPseudoMetric

end Papers.arxiv_0903_1574

end
