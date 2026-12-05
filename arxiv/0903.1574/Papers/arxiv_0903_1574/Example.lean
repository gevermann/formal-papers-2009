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

public import Papers.arxiv_0903_1574.MainTheorem

/-!
# Separating Square-Root and Logarithmic Example on $[1, \infty)$

This module formalizes the separating example on $X = [1, \infty)$ (`Set.Ici (1 : ℝ)` equipped
with the induced Euclidean metric) from S. Moradi (`arXiv:0903.1574v1`), demonstrating that
integral-type Ćirić contractions depending on an auxiliary self-mapping strictly extend Rhoades's
integral-type contraction condition:

1. **Square-root mapping and unique fixed point**: $S : [1, \infty) \to [1, \infty)$ defined by
   $S(x) = 4\sqrt{x}$ is continuous on the nonempty complete metric space $[1, \infty)$ and has
   unique fixed point $b = 16$.
2. **Failure of Rhoades's integral contraction condition**: Every Rhoades integral-type contraction
   on a metric space satisfies $d(Sx, Sy) < m_S(x, y)$ for all $x \neq y$, whereas at $x = 1$ and
   $y = 4$ one has $d(S(1), S(4)) = 4 = m_S(1, 4)$, refuting `IsRhoadesIntegralContraction φ k S`
   (and hence `IsBranciariContraction φ k S`) for every $(\varphi, k)$.
3. **Logarithmic auxiliary mapping**: $T : [1, \infty) \to [1, \infty)$ defined by
   $T(x) = \ln(e \cdot x) = 1 + \ln x$ is continuous, injective, sequentially convergent, and
   subsequentially convergent.
4. **Auxiliary-map contraction identity and integral inequality**: For all $x, y \in [1, \infty)$,
   \[
     d(TSx, TSy) = \frac{1}{2}\left|\ln\!\left(\frac{e \cdot x}{e \cdot y}\right)\right|
       = \frac{1}{2} d(Tx, Ty) \le \frac{1}{2} m'(Tx, Ty),
   \]
   yielding the integral-type contraction inequality with constant kernel $\varphi \equiv 1$ and
   constant $k = 1/2$, as well as `IsBranciariContraction` and `IsRhoadesIntegralContraction` for
   the conjugated mapping on $\mathrm{range}(T)$.

## Main declarations

- `moradiExampleS`, `moradiExampleFixedPt`, `isFixedPt_moradiExampleS_sixteen`,
  `isFixedPt_moradiExampleS_iff`, `existsUnique_fixedPt_moradiExampleS`: the mapping
  $S(x) = 4\sqrt{x}$ on $[1, \infty)$ and its unique fixed point $b = 16$.
- `dist_lt_ciricMax_of_rhoades_ne`, `dist_moradiExampleS_one_four`,
  `ciricMax_moradiExampleS_one_four`, `dist_moradiExampleS_one_four_eq_ciricMax`,
  `not_isRhoadesIntegralContraction_moradiExampleS`,
  `not_isBranciariContraction_moradiExampleS`: strict Ćirić bound for Rhoades contractions and
  refutation of Rhoades's and Branciari's conditions for $S$ via $(x, y) = (1, 4)$.
- `moradiExampleT`, `coe_moradiExampleT_eq_one_add_log`, `continuous_moradiExampleT`,
  `injective_moradiExampleT`, `isSeqConvergentMap_moradiExampleT`,
  `isSubseqConvergentMap_moradiExampleT`: the auxiliary mapping $T(x) = \ln(e \cdot x)$ on
  $[1, \infty)$ and its regularity, injectivity, and sequential convergence properties.
- `dist_moradiExampleT_moradiExampleS_eq_half_abs_log_div`,
  `half_abs_log_div_eq_half_dist_moradiExampleT`,
  `dist_moradiExampleT_moradiExampleS_eq_half_dist`,
  `dist_moradiExampleT_moradiExampleS_le_half_depCiricMax`, `moradiExample_integral_ineq`,
  `isBranciariContraction_rangeConjMap_moradiExample`,
  `isRhoadesIntegralContraction_rangeConjMap_moradiExample`,
  `moradiFixedPoint_moradiExample_eq`, `moradiExample_via_main_theorem`,
  `tendsto_iterate_moradiExampleS`: algebraic chain, integral-type contraction verification with
  $\varphi \equiv 1$ and $k = 1/2$, and instantiation of `moradi_fixedPoint_theorem` yielding
  global Picard convergence $S^n x \to 16$.

## Source correspondence

- Source preprint: `arXiv:0903.1574v1` (S. Moradi).
- Example 2.3 (lines 332–335): `completeSpace_Ici_one`, `moradiExampleS_mem`, `moradiExampleS`,
  `moradiExampleS_def`, `coe_moradiExampleS`, `continuous_moradiExampleS`, `moradiExampleFixedPt`,
  `moradiExampleFixedPt_def`, `coe_moradiExampleFixedPt`, `isFixedPt_moradiExampleS_sixteen`,
  `isFixedPt_moradiExampleS_iff`, `fixedPoints_moradiExampleS`,
  `existsUnique_fixedPt_moradiExampleS`.
- Example 2.3 and Equation (35) (lines 336–341): `dist_lt_ciricMax_of_rhoades_ne`,
  `dist_moradiExampleS_one_four`, `ciricMax_moradiExampleS_one_four`,
  `dist_moradiExampleS_one_four_eq_ciricMax`, `not_isRhoadesIntegralContraction_moradiExampleS`,
  `not_isBranciariContraction_moradiExampleS`.
- Example 2.3 (lines 342–343): `moradiExampleT_mem`, `moradiExampleT`, `moradiExampleT_def`,
  `coe_moradiExampleT`, `coe_moradiExampleT_eq_one_add_log`, `continuous_moradiExampleT`,
  `injective_moradiExampleT`, `isSeqConvergentMap_moradiExampleT`,
  `isSubseqConvergentMap_moradiExampleT`.
- Example 2.3 and Equation (36) (lines 344–346):
  `dist_moradiExampleT_moradiExampleS_eq_half_abs_log_div`,
  `half_abs_log_div_eq_half_dist_moradiExampleT`,
  `dist_moradiExampleT_moradiExampleS_eq_half_dist`,
  `dist_moradiExampleT_moradiExampleS_le_half_depCiricMax`, `moradiExample_integral_ineq`,
  `isBranciariContraction_rangeConjMap_moradiExample`,
  `isRhoadesIntegralContraction_rangeConjMap_moradiExample`,
  `moradiFixedPoint_moradiExample_eq`, `moradiExample_via_main_theorem`,
  `tendsto_iterate_moradiExampleS`.
-/

public section

namespace Papers.arxiv_0903_1574

section MoradiExample

open Filter Function MeasureTheory Set
open scoped Topology

private lemma one_le_coe_Ici (x : Set.Ici (1 : ℝ)) : (1 : ℝ) ≤ x.1 :=
  Set.mem_Ici.mp x.2

private lemma coe_Ici_pos (x : Set.Ici (1 : ℝ)) : (0 : ℝ) < x.1 :=
  lt_of_lt_of_le zero_lt_one (one_le_coe_Ici x)

/-- Range invariance of $x \mapsto 4\sqrt{x}$ on $[1, \infty)$. -/
lemma moradiExampleS_mem (x : Set.Ici (1 : ℝ)) :
    4 * Real.sqrt x.1 ∈ Set.Ici (1 : ℝ) := by
  rw [Set.mem_Ici]
  have h1 : (1 : ℝ) ≤ Real.sqrt x.1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (one_le_coe_Ici x)
  linarith

/-- Range invariance of $x \mapsto \ln(e \cdot x)$ on $[1, \infty)$. -/
lemma moradiExampleT_mem (x : Set.Ici (1 : ℝ)) :
    Real.log (Real.exp 1 * x.1) ∈ Set.Ici (1 : ℝ) := by
  rw [Set.mem_Ici, Real.log_mul (Real.exp_pos 1).ne' (coe_Ici_pos x).ne', Real.log_exp]
  linarith [Real.log_nonneg (one_le_coe_Ici x)]

/-- The Euclidean half-line $[1, \infty) \subseteq \mathbb{R}$ is a complete metric subspace. -/
theorem completeSpace_Ici_one : CompleteSpace (Set.Ici (1 : ℝ)) :=
  isClosed_Ici.completeSpace_coe

/-! ### Part 1: Mapping $S(x) = 4\sqrt{x}$ on $[1, \infty)$ and Unique Fixed Point $b = 16$ -/

/-- Self-mapping $S : [1, \infty) \to [1, \infty)$ defined by $S(x) = 4\sqrt{x}$. -/
@[expose] noncomputable def moradiExampleS (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨4 * Real.sqrt x.1, moradiExampleS_mem x⟩

/-- Explicit unfolding identity for `moradiExampleS`. -/
lemma moradiExampleS_def :
    moradiExampleS = fun x : Set.Ici (1 : ℝ) ↦ ⟨4 * Real.sqrt x.1, moradiExampleS_mem x⟩ :=
  rfl

/-- Underlying real value of `moradiExampleS x`. -/
@[simp, grind =]
lemma coe_moradiExampleS (x : Set.Ici (1 : ℝ)) : (moradiExampleS x : ℝ) = 4 * Real.sqrt x.1 :=
  rfl

/-- `moradiExampleS` is continuous on $[1, \infty)$. -/
theorem continuous_moradiExampleS : Continuous moradiExampleS :=
  Continuous.subtype_mk (continuous_const.mul (Real.continuous_sqrt.comp continuous_subtype_val))
    moradiExampleS_mem

/-- Distinguished point $b = 16 \in [1, \infty)$, the unique fixed point of `moradiExampleS`. -/
@[expose] def moradiExampleFixedPt : Set.Ici (1 : ℝ) := ⟨16, Set.mem_Ici.mpr (by norm_num)⟩

/-- Explicit unfolding identity for `moradiExampleFixedPt`. -/
lemma moradiExampleFixedPt_def :
    moradiExampleFixedPt = ⟨16, Set.mem_Ici.mpr (by norm_num)⟩ :=
  rfl

/-- Underlying real value of `moradiExampleFixedPt`. -/
@[simp, grind =]
lemma coe_moradiExampleFixedPt : (moradiExampleFixedPt : ℝ) = 16 := rfl

/-- $b = 16$ is a fixed point of $S(x) = 4\sqrt{x}$ on $[1, \infty)$. -/
@[simp]
theorem isFixedPt_moradiExampleS_sixteen : IsFixedPt moradiExampleS moradiExampleFixedPt := by
  apply Subtype.ext
  rw [coe_moradiExampleS, coe_moradiExampleFixedPt]
  have h16 : (16 : ℝ) = 4 ^ 2 := by norm_num
  rw [h16, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- A point $x \in [1, \infty)$ is fixed by `moradiExampleS` if and only if $x = 16$. -/
theorem isFixedPt_moradiExampleS_iff (x : Set.Ici (1 : ℝ)) :
    IsFixedPt moradiExampleS x ↔ x = moradiExampleFixedPt := by
  refine ⟨fun hx ↦ Subtype.ext ?_, fun hx ↦ hx ▸ isFixedPt_moradiExampleS_sixteen⟩
  have hval : 4 * Real.sqrt x.1 = x.1 := by
    simpa only [coe_moradiExampleS] using congrArg Subtype.val hx
  have hx0 : 0 ≤ x.1 := (coe_Ici_pos x).le
  have hsq : 16 * x.1 = x.1 ^ 2 := by
    calc 16 * x.1 = 16 * (Real.sqrt x.1) ^ 2 := by rw [Real.sq_sqrt hx0]
      _ = (4 * Real.sqrt x.1) ^ 2 := by ring
      _ = x.1 ^ 2 := by rw [hval]
  have hfac : x.1 * (x.1 - 16) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hx_zero | hx_sixteen
  · linarith [one_le_coe_Ici x]
  · rw [coe_moradiExampleFixedPt]; linarith

/-- The fixed-point set of `moradiExampleS` on $[1, \infty)$ is the singleton $\{16\}$. -/
@[simp]
theorem fixedPoints_moradiExampleS : fixedPoints moradiExampleS = {moradiExampleFixedPt} :=
  Set.ext fun x ↦ isFixedPt_moradiExampleS_iff x

/-- `moradiExampleS` admits a unique fixed point $b = 16$ in $[1, \infty)$. -/
theorem existsUnique_fixedPt_moradiExampleS :
    ∃! b : Set.Ici (1 : ℝ), IsFixedPt moradiExampleS b :=
  ⟨moradiExampleFixedPt, isFixedPt_moradiExampleS_sixteen,
    fun x hx ↦ (isFixedPt_moradiExampleS_iff x).mp hx⟩

/-! ### Part 2: Strict Ćirić Bound and Failure of Rhoades's Condition for $S$ -/

/-- On any metric space, if $S : X \to X$ satisfies Rhoades's integral-type contraction condition
for some positive integral kernel $\varphi$ and constant $k \in [0, 1)$, then
$d(Sx, Sy) < m_S(x, y)$ for all distinct points $x \neq y$. -/
theorem dist_lt_ciricMax_of_rhoades_ne {X : Type*} [MetricSpace X] {φ : ℝ → ℝ} {k : ℝ}
    {S : X → X} (h : IsRhoadesIntegralContraction φ k S) {x y : X} (hxy : x ≠ y) :
    dist (S x) (S y) < ciricMax S x y :=
  h.dist_lt_ciricMax ((dist_pos.mpr hxy).trans_le (dist_le_ciricMax S x y))

/-- Evaluation of $d(S(1), S(4)) = |4 - 8| = 4$ for $S(x) = 4\sqrt{x}$ on $[1, \infty)$. -/
theorem dist_moradiExampleS_one_four :
    dist (moradiExampleS ⟨1, le_rfl⟩) (moradiExampleS ⟨4, by norm_num⟩) = 4 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Subtype.dist_eq, coe_moradiExampleS, coe_moradiExampleS]
  dsimp only
  rw [Real.sqrt_one, hsqrt4, Real.dist_eq]
  norm_num

/-- Evaluation of Ćirić's quantity $m_S(1, 4) = \max\{3, 3, 4, 7/2\} = 4$ for $S(x) = 4\sqrt{x}$
on $[1, \infty)$. -/
theorem ciricMax_moradiExampleS_one_four :
    ciricMax moradiExampleS ⟨1, le_rfl⟩ ⟨4, by norm_num⟩ = 4 := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [ciricMax_apply]
  simp only [Subtype.dist_eq, coe_moradiExampleS]
  rw [Real.sqrt_one, hsqrt4]
  simp only [Real.dist_eq]
  norm_num

/-- At $(x, y) = (1, 4)$, `moradiExampleS` satisfies $d(S(1), S(4)) = m_S(1, 4) = 4$. -/
theorem dist_moradiExampleS_one_four_eq_ciricMax :
    dist (moradiExampleS ⟨1, le_rfl⟩) (moradiExampleS ⟨4, by norm_num⟩) =
      ciricMax moradiExampleS ⟨1, le_rfl⟩ ⟨4, by norm_num⟩ := by
  rw [dist_moradiExampleS_one_four, ciricMax_moradiExampleS_one_four]

/-- `moradiExampleS` is not a Rhoades integral-type contraction on $[1, \infty)$ for any kernel
$\varphi : \mathbb{R} \to \mathbb{R}$ and any constant $k \in \mathbb{R}$. -/
theorem not_isRhoadesIntegralContraction_moradiExampleS (φ : ℝ → ℝ) (k : ℝ) :
    ¬ IsRhoadesIntegralContraction φ k moradiExampleS := by
  intro h
  have hne : (⟨1, le_rfl⟩ : Set.Ici (1 : ℝ)) ≠ ⟨4, by norm_num⟩ := by
    intro heq
    have hval : (1 : ℝ) = 4 := congrArg Subtype.val heq
    norm_num at hval
  exact (dist_lt_ciricMax_of_rhoades_ne h hne).ne dist_moradiExampleS_one_four_eq_ciricMax

/-- `moradiExampleS` is not a Branciari integral-type contraction on $[1, \infty)$ for any kernel
$\varphi : \mathbb{R} \to \mathbb{R}$ and any constant $k \in \mathbb{R}$. -/
theorem not_isBranciariContraction_moradiExampleS (φ : ℝ → ℝ) (k : ℝ) :
    ¬ IsBranciariContraction φ k moradiExampleS :=
  fun h ↦ not_isRhoadesIntegralContraction_moradiExampleS φ k h.isRhoadesIntegralContraction

/-! ### Part 3: Auxiliary Mapping $T(x) = \ln(e \cdot x)$ on $[1, \infty)$ -/

/-- Auxiliary self-mapping $T : [1, \infty) \to [1, \infty)$ defined by $T(x) = \ln(e \cdot x)$. -/
@[expose] noncomputable def moradiExampleT (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨Real.log (Real.exp 1 * x.1), moradiExampleT_mem x⟩

/-- Explicit unfolding identity for `moradiExampleT`. -/
lemma moradiExampleT_def :
    moradiExampleT = fun x : Set.Ici (1 : ℝ) ↦
      ⟨Real.log (Real.exp 1 * x.1), moradiExampleT_mem x⟩ :=
  rfl

/-- Underlying real value of `moradiExampleT x`. -/
@[simp, grind =]
lemma coe_moradiExampleT (x : Set.Ici (1 : ℝ)) :
    (moradiExampleT x : ℝ) = Real.log (Real.exp 1 * x.1) :=
  rfl

/-- Simplified logarithmic expansion $(T(x) : \mathbb{R}) = 1 + \ln x$ on $[1, \infty)$. -/
theorem coe_moradiExampleT_eq_one_add_log (x : Set.Ici (1 : ℝ)) :
    (moradiExampleT x : ℝ) = 1 + Real.log x.1 := by
  rw [coe_moradiExampleT, Real.log_mul (Real.exp_pos 1).ne' (coe_Ici_pos x).ne', Real.log_exp]

/-- `moradiExampleT` is continuous on $[1, \infty)$. -/
theorem continuous_moradiExampleT : Continuous moradiExampleT :=
  Continuous.subtype_mk
    (Continuous.log (continuous_const.mul continuous_subtype_val) fun x ↦
      mul_ne_zero (Real.exp_pos 1).ne' (coe_Ici_pos x).ne')
    moradiExampleT_mem

/-- `moradiExampleT` is injective (one-to-one) on $[1, \infty)$. -/
theorem injective_moradiExampleT : Injective moradiExampleT := by
  intro x y hxy
  apply Subtype.ext
  have hval : (moradiExampleT x : ℝ) = (moradiExampleT y : ℝ) := congrArg Subtype.val hxy
  rw [coe_moradiExampleT_eq_one_add_log, coe_moradiExampleT_eq_one_add_log] at hval
  have hlog : Real.log x.1 = Real.log y.1 := by linarith
  rw [← Real.exp_log (coe_Ici_pos x), ← Real.exp_log (coe_Ici_pos y), hlog]

/-- `moradiExampleT` is sequentially convergent on $[1, \infty)$: whenever $T(y_n) \to L$ in
$[1, \infty)$, the sequence $y_n$ converges to $e^{L - 1} \in [1, \infty)$. -/
theorem isSeqConvergentMap_moradiExampleT : IsSeqConvergentMap moradiExampleT := by
  rw [isSeqConvergentMap_iff]
  rintro y ⟨L, hL⟩
  have hcoe : Tendsto (fun n ↦ 1 + Real.log (y n).1) atTop (𝓝 L.1) := by
    refine ((continuous_subtype_val.tendsto L).comp hL).congr fun n ↦ ?_
    exact coe_moradiExampleT_eq_one_add_log (y n)
  have hlog : Tendsto (fun n ↦ Real.log (y n).1) atTop (𝓝 (L.1 - 1)) := by
    simpa only [add_sub_cancel_left] using hcoe.sub_const (1 : ℝ)
  have hexp : Tendsto (fun n ↦ (y n).1) atTop (𝓝 (Real.exp (L.1 - 1))) := by
    refine ((Real.continuous_exp.tendsto (L.1 - 1)).comp hlog).congr fun n ↦ ?_
    exact Real.exp_log (coe_Ici_pos (y n))
  have hb_mem : Real.exp (L.1 - 1) ∈ Set.Ici (1 : ℝ) :=
    Set.mem_Ici.mpr (Real.one_le_exp (by linarith [one_le_coe_Ici L]))
  exact ⟨⟨Real.exp (L.1 - 1), hb_mem⟩, tendsto_subtype_rng.mpr hexp⟩

/-- `moradiExampleT` is subsequentially convergent on $[1, \infty)$. -/
theorem isSubseqConvergentMap_moradiExampleT : IsSubseqConvergentMap moradiExampleT :=
  isSeqConvergentMap_moradiExampleT.isSubseqConvergentMap

/-! ### Part 4: Logarithmic Contraction Identity and Integral Contraction Inequality -/

/-- Logarithmic distance identity
$d(TSx, TSy) = \frac{1}{2}\bigl|\ln\bigl(\frac{e \cdot x}{e \cdot y}\bigr)\bigr|$ on
$[1, \infty)$. -/
theorem dist_moradiExampleT_moradiExampleS_eq_half_abs_log_div (x y : Set.Ici (1 : ℝ)) :
    dist (moradiExampleT (moradiExampleS x)) (moradiExampleT (moradiExampleS y)) =
      (1 / 2) * |Real.log ((Real.exp 1 * x.1) / (Real.exp 1 * y.1))| := by
  have hx_pos : 0 < x.1 := coe_Ici_pos x
  have hy_pos : 0 < y.1 := coe_Ici_pos y
  have hsqrt_x_ne : Real.sqrt x.1 ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
  have hsqrt_y_ne : Real.sqrt y.1 ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
  have hexp_x_ne : Real.exp 1 * x.1 ≠ 0 := mul_ne_zero (Real.exp_pos 1).ne' hx_pos.ne'
  have hexp_y_ne : Real.exp 1 * y.1 ≠ 0 := mul_ne_zero (Real.exp_pos 1).ne' hy_pos.ne'
  have hTSx : (moradiExampleT (moradiExampleS x) : ℝ) = 1 + Real.log 4 + Real.log x.1 / 2 := by
    rw [coe_moradiExampleT_eq_one_add_log, coe_moradiExampleS,
      Real.log_mul (by norm_num) hsqrt_x_ne, Real.log_sqrt hx_pos.le]
    ring
  have hTSy : (moradiExampleT (moradiExampleS y) : ℝ) = 1 + Real.log 4 + Real.log y.1 / 2 := by
    rw [coe_moradiExampleT_eq_one_add_log, coe_moradiExampleS,
      Real.log_mul (by norm_num) hsqrt_y_ne, Real.log_sqrt hy_pos.le]
    ring
  have hdiv : Real.log ((Real.exp 1 * x.1) / (Real.exp 1 * y.1)) =
      Real.log x.1 - Real.log y.1 := by
    rw [Real.log_div hexp_x_ne hexp_y_ne, Real.log_mul (Real.exp_pos 1).ne' hx_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hy_pos.ne']
    ring
  rw [Subtype.dist_eq, Real.dist_eq, hTSx, hTSy, hdiv]
  have hdiff : 1 + Real.log 4 + Real.log x.1 / 2 - (1 + Real.log 4 + Real.log y.1 / 2) =
      (1 / 2 : ℝ) * (Real.log x.1 - Real.log y.1) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Quotient-to-difference logarithmic identity
$\frac{1}{2}\bigl|\ln\bigl(\frac{e \cdot x}{e \cdot y}\bigr)\bigr| = \frac{1}{2} d(Tx, Ty)$ on
$[1, \infty)$. -/
theorem half_abs_log_div_eq_half_dist_moradiExampleT (x y : Set.Ici (1 : ℝ)) :
    (1 / 2) * |Real.log ((Real.exp 1 * x.1) / (Real.exp 1 * y.1))| =
      (1 / 2) * dist (moradiExampleT x) (moradiExampleT y) := by
  have hexp_x_ne : Real.exp 1 * x.1 ≠ 0 :=
    mul_ne_zero (Real.exp_pos 1).ne' (coe_Ici_pos x).ne'
  have hexp_y_ne : Real.exp 1 * y.1 ≠ 0 :=
    mul_ne_zero (Real.exp_pos 1).ne' (coe_Ici_pos y).ne'
  rw [Subtype.dist_eq, Real.dist_eq, coe_moradiExampleT, coe_moradiExampleT,
    Real.log_div hexp_x_ne hexp_y_ne]

/-- Exact contraction identity $d(TSx, TSy) = \frac{1}{2} d(Tx, Ty)$ on $[1, \infty)$. -/
theorem dist_moradiExampleT_moradiExampleS_eq_half_dist (x y : Set.Ici (1 : ℝ)) :
    dist (moradiExampleT (moradiExampleS x)) (moradiExampleT (moradiExampleS y)) =
      (1 / 2) * dist (moradiExampleT x) (moradiExampleT y) :=
  (dist_moradiExampleT_moradiExampleS_eq_half_abs_log_div x y).trans
    (half_abs_log_div_eq_half_dist_moradiExampleT x y)

/-- Auxiliary-map Ćirić bound $d(TSx, TSy) \le \frac{1}{2} m'(Tx, Ty)$ on $[1, \infty)$. -/
theorem dist_moradiExampleT_moradiExampleS_le_half_depCiricMax (x y : Set.Ici (1 : ℝ)) :
    dist (moradiExampleT (moradiExampleS x)) (moradiExampleT (moradiExampleS y)) ≤
      (1 / 2) * depCiricMax moradiExampleT moradiExampleS x y := by
  rw [dist_moradiExampleT_moradiExampleS_eq_half_dist]
  exact mul_le_mul_of_nonneg_left (dist_le_depCiricMax moradiExampleT moradiExampleS x y)
    (by norm_num)

/-- Integral-type contraction inequality on $[1, \infty)$ for `moradiExampleT` and
`moradiExampleS` with constant kernel $\varphi \equiv 1$ and contraction constant $k = 1/2$:
$\int_0^{d(TSx, TSy)} 1\,dt \le \frac{1}{2} \int_0^{m'(Tx, Ty)} 1\,dt$. -/
theorem moradiExample_integral_ineq (x y : Set.Ici (1 : ℝ)) :
    (∫ _ in (0 : ℝ)..dist (moradiExampleT (moradiExampleS x))
        (moradiExampleT (moradiExampleS y)), (1 : ℝ)) ≤
      (1 / 2) * ∫ _ in (0 : ℝ)..depCiricMax moradiExampleT moradiExampleS x y, (1 : ℝ) := by
  simpa using dist_moradiExampleT_moradiExampleS_le_half_depCiricMax x y

/-- Conjugating `moradiExampleS` onto $\mathrm{range}(T)$ via `rangeConjMap` yields a Branciari
integral-type contraction with $\varphi \equiv 1$ and $k = 1/2$. -/
theorem isBranciariContraction_rangeConjMap_moradiExample :
    IsBranciariContraction (fun _ ↦ (1 : ℝ)) (1 / 2)
      (rangeConjMap injective_moradiExampleT moradiExampleS) := by
  refine isBranciariContraction_const_one_iff.mpr ⟨by norm_num, by norm_num, fun u v ↦ ?_⟩
  let e := Equiv.ofInjective moradiExampleT injective_moradiExampleT
  have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
  have hv : v = e (e.symm v) := (e.apply_symm_apply v).symm
  rw [hu, hv, dist_rangeConjMap_ofInjective]
  have hd : dist (e (e.symm u)) (e (e.symm v)) =
      dist (moradiExampleT (e.symm u)) (moradiExampleT (e.symm v)) := by
    simp only [e, Subtype.dist_eq, Equiv.ofInjective_apply]
  rw [hd, dist_moradiExampleT_moradiExampleS_eq_half_dist]

/-- Conjugating `moradiExampleS` onto $\mathrm{range}(T)$ via `rangeConjMap` yields a Rhoades
integral-type contraction with $\varphi \equiv 1$ and $k = 1/2$. -/
theorem isRhoadesIntegralContraction_rangeConjMap_moradiExample :
    IsRhoadesIntegralContraction (fun _ ↦ (1 : ℝ)) (1 / 2)
      (rangeConjMap injective_moradiExampleT moradiExampleS) :=
  isBranciariContraction_rangeConjMap_moradiExample.isRhoadesIntegralContraction

/-- Evaluating `moradiFixedPoint` on `(moradiExampleS, moradiExampleT, 1, 1/2)` recovers the
unique fixed point $b = 16 \in [1, \infty)$. -/
theorem moradiFixedPoint_moradiExample_eq :
    @moradiFixedPoint (Set.Ici (1 : ℝ)) inferInstance completeSpace_Ici_one inferInstance (1 / 2)
      (by norm_num) (by norm_num) moradiExampleS moradiExampleT (fun _ ↦ 1)
      isPositiveIntegralKernel_const_one continuous_moradiExampleT injective_moradiExampleT
      isSubseqConvergentMap_moradiExampleT moradiExample_integral_ineq =
      moradiExampleFixedPt := by
  have hcomp : CompleteSpace (Set.Ici (1 : ℝ)) := completeSpace_Ici_one
  exact (eq_moradiFixedPoint_of_isFixedPt (by norm_num) (by norm_num)
    isPositiveIntegralKernel_const_one continuous_moradiExampleT injective_moradiExampleT
    isSubseqConvergentMap_moradiExampleT moradiExample_integral_ineq
    isFixedPt_moradiExampleS_sixteen).symm

/-- Direct instantiation of `moradi_fixedPoint_theorem` on $[1, \infty)$ for
$S(x) = 4\sqrt{x}$, $T(x) = \ln(e \cdot x)$, $\varphi \equiv 1$, and $k = 1/2$, establishing
existence, uniqueness, and global Picard iterate convergence of the fixed point of $S$. -/
theorem moradiExample_via_main_theorem :
    ∃ b : Set.Ici (1 : ℝ), IsFixedPt moradiExampleS b ∧
      (∀ y : Set.Ici (1 : ℝ), IsFixedPt moradiExampleS y → y = b) ∧
      ∀ x : Set.Ici (1 : ℝ), Tendsto (fun n ↦ moradiExampleS^[n] x) atTop (𝓝 b) := by
  have hcomp : CompleteSpace (Set.Ici (1 : ℝ)) := completeSpace_Ici_one
  obtain ⟨b, hb_fix, hb_uniq, hb_tend⟩ :=
    moradi_fixedPoint_theorem (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      isPositiveIntegralKernel_const_one continuous_moradiExampleT injective_moradiExampleT
      isSubseqConvergentMap_moradiExampleT moradiExample_integral_ineq
  exact ⟨b, hb_fix, hb_uniq, hb_tend isSeqConvergentMap_moradiExampleT⟩

/-- Global Picard convergence on $[1, \infty)$: for every $x \in [1, \infty)$, the iterates of
$S(x) = 4\sqrt{x}$ converge to $b = 16$. -/
theorem tendsto_iterate_moradiExampleS (x : Set.Ici (1 : ℝ)) :
    Tendsto (fun n ↦ moradiExampleS^[n] x) atTop (𝓝 moradiExampleFixedPt) := by
  obtain ⟨b, _, hb_uniq, hb_tend⟩ := moradiExample_via_main_theorem
  rw [hb_uniq moradiExampleFixedPt isFixedPt_moradiExampleS_sixteen]
  exact hb_tend x

end MoradiExample

end Papers.arxiv_0903_1574

end
