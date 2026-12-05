module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José R. Morales and Edixon Rojas,
   "T-Zamfirescu and T-weak contraction mappings on cone metric spaces", arXiv:0909.1255v1,
   https://arxiv.org/abs/0909.1255 (Notas de Matemática 5(1) (2009), 64–71). Original paper
   copyright (c) 2009 José R. Morales and Edixon Rojas, licensed under Creative Commons
   Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0909_1255.MainResults

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Formalization-Notes Counterexamples and Infinite-Dimensional Banach Cone Metric Witnesses

This module establishes two families of concrete witnesses for Morales and Rojas, *"T-Zamfirescu
and T-weak contraction mappings on cone metric spaces"* (`arXiv:0909.1255v1`):

1. **Counterexamples for unmodified source statements on genuine cone metric carriers**:
   - `Papers.«arxiv-0909.1255».counterexample_unconditional_fixedPt_existence`: on the complete
     cone metric space $M = \mathbb{R}$ over the solid normal cone $P = [0, \infty) \subseteq
     \mathbb{R}$ (normal constant $K = 1$), the continuous injective map $T(x) = e^{-x}$ and the
     continuous translation $S(x) = x + 1$ satisfy every standing assumption and every stated
     hypothesis of the fixed-point theorems for $T$-Zamfirescu mappings, continuous $T$-weak
     contractions, and $(\theta, L_1)$ $T$-weak contractions, yet $S$ has no fixed point because
     $T$ is not cone-subsequentially convergent.
   - `Papers.«arxiv-0909.1255».counterexample_uniform_limit_tWeakContraction`: on the compact unit
     interval $M = [0, 1]$ over $(\mathbb{R}, [0, \infty))$, $T = S = \mathrm{id}$ satisfies all
     hypotheses of part (v) of the continuous $T$-weak contraction theorem (including cone
     sequential convergence of $T$), yet no single $x_0$-independent limit $z_0 \in [0, 1]$
     receives every Picard sequence $(S^n x_0)$.
2. **Infinite-dimensional intended-domain witnesses on $C([0, 1], \mathbb{R})$**:
   - `Papers.«arxiv-0909.1255».scaleTwoContMap` and
     `Papers.«arxiv-0909.1255».affineThirdContMap`: non-identity, non-constant operators
     $T(f) = 2 f$ and $S(f)(t) = \frac{1}{3} f(t) + t$ on the infinite-dimensional Banach cone
     metric space $\bigl(C([0, 1], \mathbb{R}), d_{C([0, 1])}\bigr)$ over
     `ConeMetric.posConeContinuousMap (Set.Icc (0 : ℝ) 1)` jointly inhabiting all hypotheses of the
     main theorems with unique fixed point $z_0(t) = \frac{3}{2} t$.
   - `Papers.«arxiv-0909.1255».jumpKannanContMap`: a genuinely discontinuous $T$-Kannan /
     $T$-Zamfirescu / $T$-weak contraction on $C([0, 1], \mathbb{R})$ satisfying all hypotheses of
     the continuity-free $(\theta, L_1)$ unique fixed-point theorem while failing both
     `ConeMetric.IsConeSeqContinuous` and `Papers.«arxiv-0909.1255».IsTBContraction`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0909.1255»`.

- `Papers.«arxiv-0909.1255».isTBContractionWith_exp_neg_add_one`,
  `Papers.«arxiv-0909.1255».counterexample_unconditional_fixedPt_existence`,
  `Papers.«arxiv-0909.1255».counterexample_uniform_limit_tWeakContraction`: compiling disproofs of
  the unmodified source statements on genuine carriers satisfying all standing paper assumptions.
- `Papers.«arxiv-0909.1255».normalConstant_posConeContinuousMap`,
  `Papers.«arxiv-0909.1255».scaleTwoContMap`, `Papers.«arxiv-0909.1255».coordContMap`,
  `Papers.«arxiv-0909.1255».affineThirdContMap`,
  `Papers.«arxiv-0909.1255».infiniteDim_tZamfirescu_and_tWeak_witness`: continuous
  infinite-dimensional Banach cone metric witness on $C([0, 1], \mathbb{R})$.
- `Papers.«arxiv-0909.1255».jumpKannanContMap`,
  `Papers.«arxiv-0909.1255».isTKContractionWith_jumpKannanContMap`,
  `Papers.«arxiv-0909.1255».not_isConeSeqContinuous_jumpKannanContMap`,
  `Papers.«arxiv-0909.1255».not_isTBContraction_jumpKannanContMap`,
  `Papers.«arxiv-0909.1255».infiniteDim_discontinuous_tWeak_unique_witness`: discontinuous
  non-Banach infinite-dimensional witness on $C([0, 1], \mathbb{R})$.

## Source correspondence

- Source file: `main.tex` (`arXiv:0909.1255v1`)
- Theorem 3.2 (`main.tex:280-301`), Theorem 3.4 (`main.tex:412-435`), Example 1
  (`main.tex:442-454`), and Theorem 3.5 (`main.tex:458-485`): formalization-notes counterexamples
  and infinite-dimensional joint non-vacuity witnesses.

## Formalization Notes

See `Papers/arxiv-0909.1255/README.md` (`## Formalization Notes`) for full documentation of the
source statement discrepancies witnessed by
`Papers.«arxiv-0909.1255».not_exists_coneLt_zero_and_eq_zero_iff`,
`Papers.«arxiv-0909.1255».counterexample_unconditional_fixedPt_existence`, and
`Papers.«arxiv-0909.1255».counterexample_uniform_limit_tWeakContraction`.
-/

public section

namespace Papers.arxiv_0909_1255

open Filter Set PaperLib.ConeMetric
open scoped Topology

/-! ### Counterexamples on $(\mathbb{R}, |\cdot|)$ and $([0, 1], |\cdot|)$ -/

/-- On $(\mathbb{R}, |\cdot|)$ over $(\mathbb{R}, [0, \infty))$, the translation $S(x) = x + 1$ is
a $T$-Banach contraction with constant $e^{-1} \in [0, 1)$ with respect to $T(x) = e^{-x}$. -/
theorem isTBContractionWith_exp_neg_add_one :
    IsTBContractionWith (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) (Real.exp (-1))
      (fun x : ℝ ↦ Real.exp (-x)) (fun x : ℝ ↦ x + 1) := by
  rw [isTBContractionWith_iff]
  refine ⟨(Real.exp_pos (-1)).le, Real.exp_lt_one_iff.mpr (by norm_num), fun x y ↦ ?_⟩
  rw [coneLe_iff, Set.mem_Ici, sub_nonneg, Real.dist_eq, Real.dist_eq, smul_eq_mul]
  have hx : Real.exp (-(x + 1)) = Real.exp (-1) * Real.exp (-x) := by
    rw [show -(x + 1) = -1 + -x by ring, Real.exp_add]
  have hy : Real.exp (-(y + 1)) = Real.exp (-1) * Real.exp (-y) := by
    rw [show -(y + 1) = -1 + -y by ring, Real.exp_add]
  rw [hx, hy, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos (-1))]

/-- Counterexample showing that fixed-point existence in the cone fixed-point theorems cannot omit
subsequential convergence of $T$: on the nonempty complete cone metric space $M = \mathbb{R}$ over
the solid normal cone $P = [0, \infty) \subseteq \mathbb{R}$ (with normal constant $1$), the
continuous injective map $T(x) = e^{-x}$ and continuous map $S(x) = x + 1$ make $S$ simultaneously
a $TB$-contraction, a $T$-Zamfirescu mapping, a $T$-weak contraction, and an operator satisfying
the $(\theta, L_1)$ uniqueness estimate, yet $S$ has no fixed point in $\mathbb{R}$. -/
theorem counterexample_unconditional_fixedPt_existence :
    let P : Set ℝ := Set.Ici 0
    let d : ℝ → ℝ → ℝ := dist
    let T : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let S : ℝ → ℝ := fun x ↦ x + 1
    IsCone P ∧ (interior P).Nonempty ∧ IsNormalCone P ∧ normalConstant P = 1 ∧
      IsConeMetric P d ∧ IsComplete P d ∧
      IsConeSeqContinuous P d T ∧ Function.Injective T ∧ IsConeSeqContinuous P d S ∧
      IsTBContraction P d T S ∧ IsTZamfirescu P d T S ∧ IsTWeakContraction P d T S ∧
      (∃ θ L₁ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ L₁ ∧
        ∀ x y : ℝ, coneLe P (d (T (S x)) (T (S y)))
          (θ • d (T x) (T y) + L₁ • d (T x) (T (S x)))) ∧
      ¬ IsConeSubsequentiallyConvergent P d T ∧
      ¬ ∃ z₀ : ℝ, Function.IsFixedPt S z₀ := by
  dsimp only
  have hsolid : (interior (Set.Ici (0 : ℝ))).Nonempty :=
    ⟨1, by rw [interior_Ici_zero]; exact zero_lt_one⟩
  have hTBw : IsTBContractionWith (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ) (Real.exp (-1))
      (fun x ↦ Real.exp (-x)) (fun x ↦ x + 1) := isTBContractionWith_exp_neg_add_one
  have hTB : IsTBContraction (Set.Ici (0 : ℝ)) (dist : ℝ → ℝ → ℝ)
      (fun x ↦ Real.exp (-x)) (fun x ↦ x + 1) := ⟨Real.exp (-1), hTBw⟩
  refine ⟨isCone_Ici, hsolid, isNormalCone_Ici, normalConstant_Ici, isConeMetric_dist,
    isComplete_dist_iff.mpr inferInstance,
    isConeSeqContinuous_dist_iff.mpr continuous_exp_neg, injective_exp_neg,
    isConeSeqContinuous_dist_iff.mpr (continuous_id.add continuous_const),
    hTB, hTB.isTZamfirescu, hTB.isTWeakContraction isCone_Ici isConeMetric_dist,
    ⟨Real.exp (-1), 0, Real.exp_pos (-1), Real.exp_lt_one_iff.mpr (by norm_num), le_rfl,
      fun x y ↦ by simpa using (isTBContractionWith_iff.mp hTBw).2.2 x y⟩,
    not_isConeSubsequentiallyConvergent_exp_neg, ?_⟩
  rintro ⟨z₀, hz₀⟩
  have heq : z₀ + 1 = z₀ := hz₀.eq
  linarith

/-- Counterexample showing that for a continuous $T$-weak contraction with sequentially convergent
$T$, the Picard limit $z_0$ cannot be chosen independently of the initial point $x_0 \in M$: on the
complete cone metric space $M = [0, 1]$ over $(\mathbb{R}, [0, \infty))$ with $T = S = \mathrm{id}$,
all standing and theorem hypotheses hold, yet there is no single $z_0 \in [0, 1]$ to which
$(S^n x_0)$ converges for every $x_0 \in [0, 1]$. -/
theorem counterexample_uniform_limit_tWeakContraction :
    let P : Set ℝ := Set.Ici 0
    let d : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ := dist
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    let S : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    Nonempty (Set.Icc (0 : ℝ) 1) ∧ IsCone P ∧ (interior P).Nonempty ∧ IsNormalCone P ∧
      IsConeMetric P d ∧ IsComplete P d ∧
      IsConeSeqContinuous P d T ∧ Function.Injective T ∧ IsConeSequentiallyConvergent P d T ∧
      IsTWeakContraction P d T S ∧ IsConeSeqContinuous P d S ∧
      (∀ x₀ : Set.Icc (0 : ℝ) 1,
        ∃ z₀ : Set.Icc (0 : ℝ) 1, Function.IsFixedPt S z₀ ∧
          ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀) ∧
      ¬ ∃ z₀ : Set.Icc (0 : ℝ) 1, ∀ x₀ : Set.Icc (0 : ℝ) 1,
          ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀ := by
  dsimp only
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨p₀⟩
  have hsolid : (interior (Set.Ici (0 : ℝ))).Nonempty :=
    ⟨1, by rw [interior_Ici_zero]; exact zero_lt_one⟩
  have hcomp_coe : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
  have hcomp : IsComplete (Set.Ici (0 : ℝ))
      (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ) := isComplete_dist_iff.mpr hcomp_coe
  refine ⟨hne, isCone_Ici, hsolid, isNormalCone_Ici, isConeMetric_dist, hcomp,
    isConeSeqContinuous_id _ _, Function.injective_id, isConeSequentiallyConvergent_id _ _,
    isTWeakContraction_id_unitInterval, isConeSeqContinuous_id _ _,
    IsTWeakContraction.exists_fixedPt_and_convergesTo_iterate isCone_Ici hsolid isConeMetric_dist
      hcomp isNormalCone_Ici (isConeSeqContinuous_id _ _) Function.injective_id
      (isConeSequentiallyConvergent_id _ _) isTWeakContraction_id_unitInterval
      (isConeSeqContinuous_id _ _), ?_⟩
  rintro ⟨z₀, hz₀⟩
  have h0 : p₀ = z₀ := convergesTo_unique isCone_Ici hsolid isNormalCone_Ici isConeMetric_dist
    (by simpa using convergesTo_const (P := Set.Ici (0 : ℝ)) isConeMetric_dist p₀) (hz₀ p₀)
  have h1 : p₁ = z₀ := convergesTo_unique isCone_Ici hsolid isNormalCone_Ici isConeMetric_dist
    (by simpa using convergesTo_const (P := Set.Ici (0 : ℝ)) isConeMetric_dist p₁) (hz₀ p₁)
  have hp01 : (0 : ℝ) = 1 := congrArg Subtype.val (h0.trans h1.symm)
  norm_num at hp01

/-! ### Infinite-Dimensional Intended-Domain Witnesses on $C([0, 1], \mathbb{R})$ -/

/-- On any nonempty compact space $K$, the pointwise nonnegative cone `posConeContinuousMap K` in
$C(K, \mathbb{R})$ has normal constant equal to $1$. -/
theorem normalConstant_posConeContinuousMap (K : Type*) [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] : normalConstant (posConeContinuousMap K) = 1 :=
  le_antisymm
    (isNormalConeWith_posConeContinuousMap.normalConstant_le isCone_posConeContinuousMap)
    (isNormalCone_posConeContinuousMap.one_le_normalConstant isCone_posConeContinuousMap)

/-- Doubling operator $T(f) = 2 f$ on $C([0, 1], \mathbb{R})$. -/
noncomputable def scaleTwoContMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (2 : ℝ) • f

lemma scaleTwoContMap_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : scaleTwoContMap f = (2 : ℝ) • f := by
  rfl

@[simp, grind =]
lemma scaleTwoContMap_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    scaleTwoContMap f t = 2 * f t := by
  rfl

/-- Coordinate inclusion function $t \mapsto t$ in $C([0, 1], \mathbb{R})$. -/
def coordContMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨Subtype.val, continuous_subtype_val⟩

lemma coordContMap_def : coordContMap = ⟨Subtype.val, continuous_subtype_val⟩ := by
  rfl

@[simp, grind =]
lemma coordContMap_apply (t : Set.Icc (0 : ℝ) 1) : coordContMap t = (t : ℝ) := by
  rfl

/-- Non-constant, non-identity affine operator $S(f)(t) = \frac{1}{3} f(t) + t$ on
$C([0, 1], \mathbb{R})$. -/
noncomputable def affineThirdContMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (1 / 3 : ℝ) • f + coordContMap

lemma affineThirdContMap_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    affineThirdContMap f = (1 / 3 : ℝ) • f + coordContMap := by
  rfl

@[simp, grind =]
lemma affineThirdContMap_apply (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    affineThirdContMap f t = (1 / 3 : ℝ) * f t + (t : ℝ) := by
  rfl

/-- `scaleTwoContMap` is injective on $C([0, 1], \mathbb{R})$. -/
theorem injective_scaleTwoContMap : Function.Injective scaleTwoContMap := by
  intro f g hfg
  ext t
  have ht : 2 * f t = 2 * g t := DFunLike.congr_fun hfg t
  linarith

/-- `scaleTwoContMap` is cone-sequentially continuous on $C([0, 1], \mathbb{R})$. -/
theorem isConeSeqContinuous_scaleTwoContMap :
    IsConeSeqContinuous (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
      scaleTwoContMap := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  rw [isConeSeqContinuous_iff]
  intro u f hu
  rw [convergesTo_absSubContinuousMap_iff] at hu ⊢
  exact hu.const_smul (2 : ℝ)

/-- `scaleTwoContMap` is cone-sequentially convergent on $C([0, 1], \mathbb{R})$. -/
theorem isConeSequentiallyConvergent_scaleTwoContMap :
    IsConeSequentiallyConvergent (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
      scaleTwoContMap := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  rw [isConeSequentiallyConvergent_iff]
  rintro y ⟨w, hw⟩
  rw [convergesTo_absSubContinuousMap_iff] at hw
  refine ⟨(1 / 2 : ℝ) • w, convergesTo_absSubContinuousMap_iff.mpr ?_⟩
  have hsmul : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) • scaleTwoContMap (y n)) atTop
      (𝓝 ((1 / 2 : ℝ) • w)) := hw.const_smul (1 / 2 : ℝ)
  have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) • scaleTwoContMap (y n)) = y := by
    ext n t
    simp [scaleTwoContMap_apply]
  rwa [heq] at hsmul

/-- `affineThirdContMap` is cone-sequentially continuous on $C([0, 1], \mathbb{R})$. -/
theorem isConeSeqContinuous_affineThirdContMap :
    IsConeSeqContinuous (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
      affineThirdContMap := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  rw [isConeSeqContinuous_iff]
  intro u f hu
  rw [convergesTo_absSubContinuousMap_iff] at hu ⊢
  exact (hu.const_smul (1 / 3 : ℝ)).add_const coordContMap

/-- `affineThirdContMap` is a $T$-Banach contraction with constant $1/3$ with respect to
`scaleTwoContMap` on $\bigl(C([0, 1], \mathbb{R}), d_{C([0, 1])}\bigr)$. -/
theorem isTBContractionWith_affineThirdContMap :
    IsTBContractionWith (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap (1 / 3)
      scaleTwoContMap affineThirdContMap := by
  rw [isTBContractionWith_iff]
  refine ⟨by norm_num, by norm_num, fun f g ↦ ?_⟩
  rw [coneLe_posConeContinuousMap_iff]
  intro t
  simp only [absSubContinuousMap_apply, scaleTwoContMap_apply, affineThirdContMap_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  have hrew : 2 * (1 / 3 * f t + (t : ℝ)) - 2 * (1 / 3 * g t + (t : ℝ)) =
      (1 / 3 : ℝ) * (2 * f t - 2 * g t) := by ring
  rw [hrew, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- Joint intended-domain non-vacuity on the infinite-dimensional Banach cone metric space
$C([0, 1], \mathbb{R})$: the non-identity, non-constant operators $T = \mathrm{scaleTwoContMap}$
and $S = \mathrm{affineThirdContMap}$ jointly satisfy all hypotheses of the $T$-Zamfirescu,
continuous $T$-weak, and $(\theta, L_1)$ $T$-weak fixed-point theorems, with unique fixed point
$z_0 = \frac{3}{2} \mathrm{coordContMap}$ and global Picard convergence from every initial function
$f_0 \in C([0, 1], \mathbb{R})$. -/
theorem infiniteDim_tZamfirescu_and_tWeak_witness :
    let P := posConeContinuousMap (Set.Icc (0 : ℝ) 1)
    let d := absSubContinuousMap (K := Set.Icc (0 : ℝ) 1)
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      scaleTwoContMap ≠ id ∧ affineThirdContMap ≠ id ∧
      IsCone P ∧ (interior P).Nonempty ∧ IsNormalCone P ∧ IsConeMetric P d ∧ IsComplete P d ∧
      IsConeSeqContinuous P d scaleTwoContMap ∧ Function.Injective scaleTwoContMap ∧
      IsConeSequentiallyConvergent P d scaleTwoContMap ∧
      IsTZamfirescu P d scaleTwoContMap affineThirdContMap ∧
      IsTWeakContraction P d scaleTwoContMap affineThirdContMap ∧
      IsConeSeqContinuous P d affineThirdContMap ∧
      Function.IsFixedPt affineThirdContMap ((3 / 2 : ℝ) • coordContMap) ∧
      (∀ f₀ : C(Set.Icc (0 : ℝ) 1, ℝ),
        ConvergesTo P d (fun n : ℕ ↦ affineThirdContMap^[n] f₀) ((3 / 2 : ℝ) • coordContMap)) := by
  dsimp only
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hT_ne : scaleTwoContMap ≠ id := by
    intro h
    have ht := DFunLike.congr_fun (congrFun h (ContinuousMap.const _ 1)) t₁
    norm_num [scaleTwoContMap_apply] at ht
  have hS_ne : affineThirdContMap ≠ id := by
    intro h
    have ht := DFunLike.congr_fun (congrFun h 0) t₁
    norm_num [affineThirdContMap_apply, t₁] at ht
  have hTB : IsTBContraction (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
      scaleTwoContMap affineThirdContMap := ⟨1 / 3, isTBContractionWith_affineThirdContMap⟩
  have hTZ := hTB.isTZamfirescu
  have hTW := hTZ.isTWeakContraction isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
  have hfix : Function.IsFixedPt affineThirdContMap ((3 / 2 : ℝ) • coordContMap) := by
    ext t
    simp only [affineThirdContMap_apply, ContinuousMap.smul_apply, smul_eq_mul,
      coordContMap_apply]
    ring
  obtain ⟨z₀, ⟨hz₀_fix, hz₀_conv⟩, hz₀_uniq⟩ :=
    hTZ.existsUnique_fixedPt_and_convergesTo_iterate isCone_posConeContinuousMap
      interior_posConeContinuousMap_nonempty isConeMetric_absSubContinuousMap
      isComplete_absSubContinuousMap isNormalCone_posConeContinuousMap
      isConeSeqContinuous_scaleTwoContMap injective_scaleTwoContMap
      isConeSequentiallyConvergent_scaleTwoContMap isConeSeqContinuous_affineThirdContMap
  have hz_eq : (3 / 2 : ℝ) • coordContMap = z₀ :=
    hTZ.eq_of_isFixedPt isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
      injective_scaleTwoContMap hfix hz₀_fix
  refine ⟨not_finiteDimensional_continuousMap_unitInterval, hT_ne, hS_ne,
    isCone_posConeContinuousMap, interior_posConeContinuousMap_nonempty,
    isNormalCone_posConeContinuousMap, isConeMetric_absSubContinuousMap,
    isComplete_absSubContinuousMap, isConeSeqContinuous_scaleTwoContMap, injective_scaleTwoContMap,
    isConeSequentiallyConvergent_scaleTwoContMap, hTZ, hTW,
    isConeSeqContinuous_affineThirdContMap, hfix, fun f₀ ↦ ?_⟩
  rw [hz_eq]
  exact hz₀_conv f₀

/-! ### Discontinuous Infinite-Dimensional Witness Separating Continuity-Free Uniqueness -/

/-- Discontinuous operator on $C([0, 1], \mathbb{R})$ mapping functions strictly above $2$ to the
constant function $-1/4$ and all other functions to $0$. -/
noncomputable def jumpKannanContMap (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) := by
  classical
  exact if ∀ t : Set.Icc (0 : ℝ) 1, 2 < f t then ContinuousMap.const _ (-1 / 4) else 0

lemma jumpKannanContMap_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    jumpKannanContMap f = by
      classical
      exact if ∀ t : Set.Icc (0 : ℝ) 1, 2 < f t then ContinuousMap.const _ (-1 / 4) else 0 := by
  rfl

/-- `jumpKannanContMap` evaluates to the constant function $-1/4$ on any $f$ satisfying
$2 < f(t)$ for all $t \in [0, 1]$. -/
lemma jumpKannanContMap_of_forall_gt {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : ∀ t : Set.Icc (0 : ℝ) 1, 2 < f t) :
    jumpKannanContMap f = ContinuousMap.const _ (-1 / 4) := by
  rw [jumpKannanContMap_def]
  split_ifs
  rfl

/-- `jumpKannanContMap` evaluates to $0$ on any $f$ that is not strictly above $2$ everywhere on
$[0, 1]$. -/
lemma jumpKannanContMap_of_not_forall_gt {f : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : ¬ ∀ t : Set.Icc (0 : ℝ) 1, 2 < f t) : jumpKannanContMap f = 0 := by
  rw [jumpKannanContMap_def]
  split_ifs
  rfl

/-- `jumpKannanContMap` is a $T$-Kannan contraction with constant $1/4 \in [0, 1/2)$ with respect
to `scaleTwoContMap` on $\bigl(C([0, 1], \mathbb{R}), d_{C([0, 1])}\bigr)$. -/
theorem isTKContractionWith_jumpKannanContMap :
    IsTKContractionWith (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap (1 / 4)
      scaleTwoContMap jumpKannanContMap := by
  classical
  rw [isTKContractionWith_iff]
  refine ⟨by norm_num, by norm_num, fun f g ↦ ?_⟩
  rw [coneLe_posConeContinuousMap_iff]
  intro t
  simp only [absSubContinuousMap_apply, scaleTwoContMap_apply, ContinuousMap.smul_apply,
    ContinuousMap.add_apply, smul_eq_mul]
  by_cases hf : ∀ s : Set.Icc (0 : ℝ) 1, 2 < f s
  · rw [jumpKannanContMap_of_forall_gt hf]
    by_cases hg : ∀ s : Set.Icc (0 : ℝ) 1, 2 < g s
    · rw [jumpKannanContMap_of_forall_gt hg]
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * (|2 * f t - 2 * (-1 / 4)| + |g t - 2 * (-1 / 4)|) := by
        positivity
      simpa using hnonneg
    · rw [jumpKannanContMap_of_not_forall_gt hg]
      simp only [ContinuousMap.const_apply, ContinuousMap.zero_apply, mul_zero, sub_zero]
      have hft : 2 < f t := hf t
      have hleft : 9 / 2 ≤ |2 * f t - 2 * (-1 / 4)| := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hright : 0 ≤ |g t| := abs_nonneg (g t)
      have hgoal : |2 * (-1 / 4 : ℝ)| = 1 / 2 := by norm_num
      linarith
  · rw [jumpKannanContMap_of_not_forall_gt hf]
    by_cases hg : ∀ s : Set.Icc (0 : ℝ) 1, 2 < g s
    · rw [jumpKannanContMap_of_forall_gt hg]
      simp only [ContinuousMap.zero_apply, ContinuousMap.const_apply, mul_zero, zero_sub, sub_zero]
      have hgt : 2 < g t := hg t
      have hleft : 0 ≤ |2 * f t| := abs_nonneg (2 * f t)
      have hright : 5 / 2 ≤ |g t - 2 * (-1 / 4)| := by
        rw [abs_of_pos (by linarith)]
        linarith
      have hgoal : |-(2 * (-1 / 4 : ℝ))| = 1 / 2 := by norm_num
      linarith
    · rw [jumpKannanContMap_of_not_forall_gt hg]
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * (|2 * f t - 0| + |g t - 0|) := by positivity
      simpa using hnonneg

/-- `jumpKannanContMap` is not cone-sequentially continuous on $C([0, 1], \mathbb{R})$. -/
theorem not_isConeSeqContinuous_jumpKannanContMap :
    ¬ IsConeSeqContinuous (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
        jumpKannanContMap := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  intro hcont
  let u : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun n ↦ ContinuousMap.const _ (2 + 1 / ((n : ℝ) + 1))
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 2
  have hu_conv :
      ConvergesTo (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap u f := by
    rw [convergesTo_absSubContinuousMap_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, (u n - f).norm_lt_iff hε]
    intro t
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, u, f, add_sub_cancel_left,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))]
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hle.trans_lt hN
  have himg := isConeSeqContinuous_iff.mp hcont u f hu_conv
  have hu_val : (fun n : ℕ ↦ jumpKannanContMap (u n)) =
      fun _ ↦ ContinuousMap.const _ (-1 / 4) := by
    ext n t
    have hgt : ∀ s : Set.Icc (0 : ℝ) 1, 2 < u n s := fun _ ↦ by
      dsimp only [u, ContinuousMap.const_apply]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    rw [jumpKannanContMap_of_forall_gt hgt]
  have hf_val : jumpKannanContMap f = 0 := by
    apply jumpKannanContMap_of_not_forall_gt
    intro hall
    have ht := hall t₀
    dsimp only [f, ContinuousMap.const_apply] at ht
    linarith
  rw [hu_val, hf_val] at himg
  have hconst := convergesTo_const (P := posConeContinuousMap (Set.Icc (0 : ℝ) 1))
    isConeMetric_absSubContinuousMap (ContinuousMap.const (Set.Icc (0 : ℝ) 1) (-1 / 4))
  have heq := convergesTo_unique isCone_posConeContinuousMap interior_posConeContinuousMap_nonempty
    isNormalCone_posConeContinuousMap isConeMetric_absSubContinuousMap hconst himg
  have ht₀ := DFunLike.congr_fun heq t₀
  norm_num at ht₀

/-- `jumpKannanContMap` is not a $T$-Banach contraction with respect to `scaleTwoContMap` on
$C([0, 1], \mathbb{R})$. -/
theorem not_isTBContraction_jumpKannanContMap :
    ¬ IsTBContraction (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
        scaleTwoContMap jumpKannanContMap := by
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  rintro ⟨a, ha⟩
  obtain ⟨_, ha1, hle⟩ := isTBContractionWith_iff.mp ha
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ (21 / 10)
  let g : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 2
  have hf : jumpKannanContMap f = ContinuousMap.const _ (-1 / 4) :=
    jumpKannanContMap_of_forall_gt fun _ ↦ by norm_num [f]
  have hg : jumpKannanContMap g = 0 :=
    jumpKannanContMap_of_not_forall_gt fun hall ↦ by
      have ht := hall t₀
      norm_num [g] at ht
  have ht := (coneLe_posConeContinuousMap_iff.mp (hle f g)) t₀
  rw [hf, hg] at ht
  simp only [absSubContinuousMap_apply, scaleTwoContMap_apply, ContinuousMap.const_apply,
    ContinuousMap.zero_apply, ContinuousMap.smul_apply, smul_eq_mul, f, g] at ht
  have hleft : |2 * (-1 / 4 : ℝ) - 2 * 0| = 1 / 2 := by norm_num
  have hright : |2 * (21 / 10 : ℝ) - 2 * 2| = 1 / 5 := by norm_num
  linarith

/-- Infinite-dimensional witness on $C([0, 1], \mathbb{R})$ jointly inhabiting every hypothesis of
the continuity-free $(\theta, L_1)$ unique fixed-point theorem while strictly separating it from
the continuous-$S$ and $T$-Banach hypotheses: `jumpKannanContMap` is a discontinuous non-Banach
$T$-Kannan / $T$-Zamfirescu / $T$-weak contraction with unique fixed point $0$ and global Picard
convergence from every initial function $f_0 \in C([0, 1], \mathbb{R})$. -/
theorem infiniteDim_discontinuous_tWeak_unique_witness :
    let P := posConeContinuousMap (Set.Icc (0 : ℝ) 1)
    let d := absSubContinuousMap (K := Set.Icc (0 : ℝ) 1)
    ¬ FiniteDimensional ℝ C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      IsTKContraction P d scaleTwoContMap jumpKannanContMap ∧
      IsTZamfirescu P d scaleTwoContMap jumpKannanContMap ∧
      IsTWeakContraction P d scaleTwoContMap jumpKannanContMap ∧
      ¬ IsConeSeqContinuous P d jumpKannanContMap ∧
      ¬ IsTBContraction P d scaleTwoContMap jumpKannanContMap ∧
      (∃! z₀ : C(Set.Icc (0 : ℝ) 1, ℝ), Function.IsFixedPt jumpKannanContMap z₀ ∧
        ∀ f₀ : C(Set.Icc (0 : ℝ) 1, ℝ),
          ConvergesTo P d (fun n : ℕ ↦ jumpKannanContMap^[n] f₀) z₀) := by
  dsimp only
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hTK : IsTKContraction (posConeContinuousMap (Set.Icc (0 : ℝ) 1)) absSubContinuousMap
      scaleTwoContMap jumpKannanContMap := ⟨1 / 4, isTKContractionWith_jumpKannanContMap⟩
  have hTZ := hTK.isTZamfirescu isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
  have hTW := hTZ.isTWeakContraction isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
  obtain ⟨δ₀, hδ₀, hδ₁, hleft⟩ :=
    hTZ.exists_coneLe_add_two_mul_left isCone_posConeContinuousMap isConeMetric_absSubContinuousMap
  let θ : ℝ := max δ₀ (1 / 2)
  have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right δ₀ (1 / 2))
  have hθ1 : θ < 1 := max_lt hδ₁ (by norm_num)
  have haux : ∃ θ L₁ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ L₁ ∧
      ∀ f g : C(Set.Icc (0 : ℝ) 1, ℝ),
        coneLe (posConeContinuousMap (Set.Icc (0 : ℝ) 1))
          (absSubContinuousMap (scaleTwoContMap (jumpKannanContMap f))
            (scaleTwoContMap (jumpKannanContMap g)))
          (θ • absSubContinuousMap (scaleTwoContMap f) (scaleTwoContMap g) +
            L₁ • absSubContinuousMap (scaleTwoContMap f)
              (scaleTwoContMap (jumpKannanContMap f))) := by
    refine ⟨θ, 2 * δ₀, hθ0, hθ1, mul_nonneg zero_le_two hδ₀, fun f g ↦ ?_⟩
    refine isCone_posConeContinuousMap.coneLe_trans (hleft f g)
      (isCone_posConeContinuousMap.coneLe_add_add ?_ (isCone_posConeContinuousMap.coneLe_refl _))
    rw [coneLe_iff, ← sub_smul]
    exact isCone_posConeContinuousMap.smul_mem (sub_nonneg.mpr (le_max_left _ _))
      (isConeMetric_absSubContinuousMap.mem_cone _ _)
  have hmain := tWeakContraction_unique_fixedPoint_characteristics isCone_posConeContinuousMap
    interior_posConeContinuousMap_nonempty isConeMetric_absSubContinuousMap
    isComplete_absSubContinuousMap isNormalCone_posConeContinuousMap
    isConeSeqContinuous_scaleTwoContMap injective_scaleTwoContMap hTW haux
  exact ⟨not_finiteDimensional_continuousMap_unitInterval, hTK, hTZ, hTW,
    not_isConeSeqContinuous_jumpKannanContMap, not_isTBContraction_jumpKannanContMap,
    hmain.2.2.2.2 isConeSequentiallyConvergent_scaleTwoContMap⟩

end Papers.arxiv_0909_1255
