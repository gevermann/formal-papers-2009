module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewout van den Berg, Michael P. Friedlander,
   "Joint-sparse recovery from multiple measurements", arXiv:0904.2051 (v1),
   https://arxiv.org/abs/0904.2051v1, DOI: https://doi.org/10.1109/TIT.2010.2043876. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Analysis.Normed.SubmultiplicativeRay
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Convex.L1Ball

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Definitions for Joint-Sparse Recovery (`arXiv:0904.2051v1`)

Defines the vector/matrix sparsity predicates, canonical $\ell_1$ and $\ell_2$ seminorms,
$\ell_0$ and $\ell_1$ optimization problems, cross-polytope face sets, KKT dual conditions, and
signed general linear position used throughout `Papers.arxiv_0904_2051`, built directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.row`, `Matrix.col`,
`LinearMap.ker A.mulVecLin`, `TauCeti.l1Ball`, `Matrix.spark`, `Matrix.InGeneralLinearPosition`,
`Matrix.nonzeroRowFinset`, `Seminorm.IsDefinite`, and `WithLp`).

## Main declarations

- `Papers.arxiv_0904_2051.vecSupport`, `Papers.arxiv_0904_2051.l1Seminorm`,
  `Papers.arxiv_0904_2051.l2Seminorm`, `Papers.arxiv_0904_2051.isDefinite_l1Seminorm`,
  `Papers.arxiv_0904_2051.isDefinite_l2Seminorm`,
  `Papers.arxiv_0904_2051.norm_toLp_one_single_one`
- `Papers.arxiv_0904_2051.realSign`, `Papers.arxiv_0904_2051.SameSignPattern`,
  `Papers.arxiv_0904_2051.signPatternVec`
- `Papers.arxiv_0904_2051.IsL0Minimizer`, `Papers.arxiv_0904_2051.UniqueL0Recovery`,
  `Papers.arxiv_0904_2051.IsL1Minimizer`, `Papers.arxiv_0904_2051.UniqueL1Recovery`,
  `Papers.arxiv_0904_2051.UniformL1RecoveryOn`
- `Papers.arxiv_0904_2051.crossPolytopeVertices`, `Papers.arxiv_0904_2051.crossPolytope`,
  `Papers.arxiv_0904_2051.crossPolytopeFace`,
  `Papers.arxiv_0904_2051.mappedCrossPolytope`,
  `Papers.arxiv_0904_2051.recoverableSignPatterns`,
  `Papers.arxiv_0904_2051.recoverableSizeSPatterns`,
  `Papers.arxiv_0904_2051.l1RecoveryProb`, `Papers.arxiv_0904_2051.l1RecoveryProbCard`
- `Papers.arxiv_0904_2051.IsL1DualFeasible`, `Papers.arxiv_0904_2051.l1Lagrangian`,
  `Papers.arxiv_0904_2051.l1Subdiff`, `Papers.arxiv_0904_2051.IsL1KKTDual`,
  `Papers.arxiv_0904_2051.SignedGeneralLinearPosition`

## Source correspondence

- `\label{Eq:L0}`, Notation (`vdBergFriedlander09.tex:113–201`):
  `vecSupport`, `IsL0Minimizer`, `UniqueL0Recovery`, `IsL1Minimizer`, `UniqueL1Recovery`,
  `l1Seminorm`, `l2Seminorm`.
- Section 2.1, `\label{Eq:Pl1AI}` (`vdBergFriedlander09.tex:237–286`):
  `crossPolytopeVertices`, `crossPolytope`, `crossPolytopeFace`, `mappedCrossPolytope`,
  `SameSignPattern`, `signPatternVec`, `recoverableSignPatterns`, `recoverableSizeSPatterns`,
  `l1RecoveryProb`, `l1RecoveryProbCard`.
- Section 2.2 (`vdBergFriedlander09.tex:288–314`): `UniformL1RecoveryOn`.
- Section 2.3, `\label{Eq:KKTNSC}` (`vdBergFriedlander09.tex:226–228`,
  `317–358`): `IsL1DualFeasible`, `l1Lagrangian`, `l1Subdiff`, `IsL1KKTDual`,
  `SignedGeneralLinearPosition`.

## Formalization Notes

None in definitions (the unsigned vs. signed general-position distinction from
`vdBergFriedlander09.tex:352–357` is recorded in `Basic.lean`).
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_0904_2051

section Primitives

variable {m n r : ℕ}

/-- The finite support $\mathrm{Supp}(x) = \{j \mid x_j \neq 0\}$ of a real vector
$x \in \mathbb{R}^n$ (`vdBergFriedlander09.tex:294`). -/
noncomputable def vecSupport (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ x j ≠ 0

@[simp]
lemma mem_vecSupport_iff {x : Fin n → ℝ} {j : Fin n} : j ∈ vecSupport x ↔ x j ≠ 0 := by
  classical
  simp [vecSupport]

lemma notMem_vecSupport_iff {x : Fin n → ℝ} {j : Fin n} : j ∉ vecSupport x ↔ x j = 0 := by
  rw [mem_vecSupport_iff, not_ne_iff]

lemma coe_vecSupport (x : Fin n → ℝ) :
    (vecSupport x : Set (Fin n)) = Function.support x := by
  ext j
  simp [mem_vecSupport_iff, Function.mem_support]

lemma card_vecSupport_eq_ncard_support (x : Fin n → ℝ) :
    (vecSupport x).card = (Function.support x).ncard := by
  rw [← Set.ncard_coe_finset, coe_vecSupport]

@[simp]
lemma vecSupport_zero : vecSupport (0 : Fin n → ℝ) = ∅ := by
  ext j
  simp

@[simp]
lemma vecSupport_neg (x : Fin n → ℝ) : vecSupport (-x) = vecSupport x := by
  ext j
  simp

lemma vecSupport_smul {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    vecSupport (c • x) = vecSupport x := by
  ext j
  simp [hc]

lemma vecSupport_add_subset (x y : Fin n → ℝ) :
    vecSupport (x + y) ⊆ vecSupport x ∪ vecSupport y := by
  intro j hj
  rw [Finset.mem_union, mem_vecSupport_iff, mem_vecSupport_iff]
  rw [mem_vecSupport_iff] at hj
  by_contra h
  push Not at h
  exact hj (by simp [h.1, h.2])

lemma vecSupport_sub_subset (x y : Fin n → ℝ) :
    vecSupport (x - y) ⊆ vecSupport x ∪ vecSupport y := by
  rw [sub_eq_add_neg, ← vecSupport_neg y]
  exact vecSupport_add_subset x (-y)

lemma ncard_support_sub_le (x y : Fin n → ℝ) :
    (Function.support (x - y)).ncard ≤
      (Function.support x).ncard + (Function.support y).ncard := by
  simp_rw [← card_vecSupport_eq_ncard_support]
  exact (Finset.card_le_card (vecSupport_sub_subset x y)).trans (Finset.card_union_le _ _)

/-- The $\ell_1$ norm on $\mathbb{R}^r$, obtained by pulling back the canonical `PiLp 1` norm
(`WithLp.toLp 1`) as a `Seminorm ℝ (Fin r → ℝ)`. -/
noncomputable def l1Seminorm : Seminorm ℝ (Fin r → ℝ) :=
  (normSeminorm ℝ (PiLp 1 (fun _ : Fin r ↦ ℝ))).comp
    (WithLp.linearEquiv 1 ℝ (Fin r → ℝ)).symm.toLinearMap

lemma l1Seminorm_def (x : Fin r → ℝ) :
    l1Seminorm x = ‖WithLp.toLp 1 x‖ := by
  unfold l1Seminorm; rfl

@[simp]
lemma l1Seminorm_apply (x : Fin r → ℝ) : l1Seminorm x = ‖WithLp.toLp 1 x‖ := by
  unfold l1Seminorm; rfl

lemma l1Seminorm_eq_sum_abs (x : Fin r → ℝ) :
    l1Seminorm x = ∑ j : Fin r, |x j| := by
  simp [l1Seminorm, PiLp.norm_eq_of_L1, Real.norm_eq_abs]

lemma l1Seminorm_eq_gauge_l1Ball (x : Fin r → ℝ) :
    l1Seminorm x = gauge (TauCeti.l1Ball (Fin r)) x := by
  rw [l1Seminorm_eq_sum_abs, TauCeti.gauge_l1Ball]

/-- Positive definiteness (`Seminorm.IsDefinite`) of the $\ell_1$ seminorm on $\mathbb{R}^r$. -/
lemma isDefinite_l1Seminorm : (l1Seminorm (r := r)).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro x hx
  rw [l1Seminorm_apply, norm_eq_zero] at hx
  exact (WithLp.linearEquiv 1 ℝ (Fin r → ℝ)).symm.injective hx

lemma norm_toLp_one_single_one (j : Fin n) :
    ‖WithLp.toLp 1 (Pi.single j (1 : ℝ) : Fin n → ℝ)‖ = 1 := by
  rw [← l1Seminorm_apply, l1Seminorm_eq_sum_abs, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · simp

/-- The Euclidean $\ell_2$ norm on $\mathbb{R}^r$, obtained by pulling back the canonical
`EuclideanSpace ℝ (Fin r)` norm as a `Seminorm ℝ (Fin r → ℝ)`. -/
noncomputable def l2Seminorm : Seminorm ℝ (Fin r → ℝ) :=
  (normSeminorm ℝ (EuclideanSpace ℝ (Fin r))).comp
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap

lemma l2Seminorm_def (x : Fin r → ℝ) :
    l2Seminorm x = ‖WithLp.toLp 2 x‖ := by
  unfold l2Seminorm; rfl

@[simp]
lemma l2Seminorm_apply (x : Fin r → ℝ) : l2Seminorm x = ‖WithLp.toLp 2 x‖ := by
  unfold l2Seminorm; rfl

lemma l2Seminorm_eq_sqrt (x : Fin r → ℝ) :
    l2Seminorm x = Real.sqrt (∑ j : Fin r, x j ^ 2) := by
  simp [l2Seminorm, PiLp.norm_eq_of_L2, Real.norm_eq_abs]

lemma l2Seminorm_sq (x : Fin r → ℝ) : l2Seminorm x ^ 2 = ∑ j : Fin r, x j ^ 2 := by
  rw [l2Seminorm_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Positive definiteness (`Seminorm.IsDefinite`) of the Euclidean $\ell_2$ seminorm on
$\mathbb{R}^r$. -/
lemma isDefinite_l2Seminorm : (l2Seminorm (r := r)).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro x hx
  rw [l2Seminorm_apply, norm_eq_zero] at hx
  exact (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.injective hx

lemma dotProduct_le_norm_toLp_two_mul (x y : Fin r → ℝ) :
    x ⬝ᵥ y ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have hinner : ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = x ⬝ᵥ y := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [← hinner]
  exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)

/-- Real sign function returning $1$ for $t > 0$, $-1$ for $t < 0$, and $0$ for $t = 0$. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0

lemma realSign_def (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := by
  unfold realSign; rfl

@[simp]
lemma realSign_zero : realSign 0 = 0 := by
  simp [realSign]

lemma realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by
  simp [realSign, ht]

lemma realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by
  simp [realSign, not_lt.mpr ht.le, ht]

@[simp]
lemma realSign_neg (t : ℝ) : realSign (-t) = -realSign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, realSign_of_pos (neg_pos.mpr ht), neg_neg]
  · simp
  · rw [realSign_of_pos ht, realSign_of_neg (neg_lt_zero.mpr ht)]

lemma realSign_mul_self (t : ℝ) : realSign t * t = |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [realSign_of_pos ht, abs_of_pos ht]; ring

lemma abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [realSign_of_neg ht]
  · simp
  · simp [realSign_of_pos ht]

lemma abs_realSign_eq_one {t : ℝ} (ht : t ≠ 0) : |realSign t| = 1 := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [realSign_of_neg h]
  · simp [realSign_of_pos h]

lemma realSign_mul_pos {c t : ℝ} (hc : 0 < c) : realSign (c * t) = realSign t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, realSign_of_neg (mul_neg_of_pos_of_neg hc ht)]
  · simp
  · rw [realSign_of_pos ht, realSign_of_pos (mul_pos hc ht)]

lemma self_eq_realSign_mul_abs (t : ℝ) : t = realSign t * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [realSign_of_neg ht, abs_of_neg ht]; ring
  · simp
  · rw [realSign_of_pos ht, abs_of_pos ht]; ring

lemma inv_abs_mul_self {t : ℝ} (ht : t ≠ 0) : |t|⁻¹ * t = realSign t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, realSign_of_neg hlt, mul_comm]
    rw [← div_eq_mul_inv, div_eq_iff (neg_pos.mpr hlt).ne']
    ring
  · exact (ht rfl).elim
  · rw [abs_of_pos hgt, realSign_of_pos hgt, inv_mul_cancel₀ hgt.ne']

end Primitives

section ProblemDefs

variable {m n : ℕ}

/-- A vector $x^*$ is a solution of the $\ell_0$ recovery problem `\eqref{Eq:L0}` for $(A, b)$
if $Ax^* = b$ and $|\mathrm{Supp}(x^*)| \le |\mathrm{Supp}(x)|$ for all $x$ with $Ax = b$
(`vdBergFriedlander09.tex:113–117`). -/
def IsL0Minimizer (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar : Fin n → ℝ) : Prop :=
  A.mulVec xStar = b ∧ ∀ x : Fin n → ℝ, A.mulVec x = b →
    (Function.support xStar).ncard ≤ (Function.support x).ncard

lemma isL0Minimizer_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar : Fin n → ℝ) :
    IsL0Minimizer A b xStar ↔
      A.mulVec xStar = b ∧ ∀ x : Fin n → ℝ, A.mulVec x = b →
        (Function.support xStar).ncard ≤ (Function.support x).ncard := Iff.rfl

/-- A vector $x_0$ is uniquely recovered from $b = Ax_0$ by $\ell_0$ minimization `\eqref{Eq:L0}`
if every feasible $x \neq x_0$ with $Ax = Ax_0$ has strictly larger $\ell_0$ support size. -/
def UniqueL0Recovery (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, A.mulVec x = A.mulVec x₀ → x ≠ x₀ →
    (Function.support x₀).ncard < (Function.support x).ncard

lemma uniqueL0Recovery_def (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    UniqueL0Recovery A x₀ ↔
      ∀ x : Fin n → ℝ, A.mulVec x = A.mulVec x₀ → x ≠ x₀ →
        (Function.support x₀).ncard < (Function.support x).ncard := Iff.rfl

/-- A vector $x^*$ is an optimal solution of the basis pursuit problem `\eqref{Eq:L1}` for $(A, b)$
if $Ax^* = b$ and $\|x^*\|_1 \le \|x\|_1$ for all $x$ with $Ax = b$
(`vdBergFriedlander09.tex:125–127`). -/
def IsL1Minimizer (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar : Fin n → ℝ) : Prop :=
  A.mulVec xStar = b ∧ ∀ x : Fin n → ℝ, A.mulVec x = b →
    ‖WithLp.toLp 1 xStar‖ ≤ ‖WithLp.toLp 1 x‖

lemma isL1Minimizer_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (xStar : Fin n → ℝ) :
    IsL1Minimizer A b xStar ↔
      A.mulVec xStar = b ∧ ∀ x : Fin n → ℝ, A.mulVec x = b →
        ‖WithLp.toLp 1 xStar‖ ≤ ‖WithLp.toLp 1 x‖ := Iff.rfl

/-- A vector $x_0 \in \mathbb{R}^n$ is uniquely recovered from $b = Ax_0$ by basis pursuit
`\eqref{Eq:L1}` if every feasible $x \neq x_0$ with $Ax = Ax_0$ satisfies $\|x_0\|_1 < \|x\|_1$. -/
def UniqueL1Recovery (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, A.mulVec x = A.mulVec x₀ → x ≠ x₀ →
    ‖WithLp.toLp 1 x₀‖ < ‖WithLp.toLp 1 x‖

lemma uniqueL1Recovery_def (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    UniqueL1Recovery A x₀ ↔
      ∀ x : Fin n → ℝ, A.mulVec x = A.mulVec x₀ → x ≠ x₀ →
        ‖WithLp.toLp 1 x₀‖ < ‖WithLp.toLp 1 x‖ := Iff.rfl

lemma UniqueL1Recovery.isL1Minimizer {A : Matrix (Fin m) (Fin n) ℝ} {x₀ : Fin n → ℝ}
    (h : UniqueL1Recovery A x₀) : IsL1Minimizer A (A.mulVec x₀) x₀ := by
  refine ⟨rfl, fun x hx ↦ ?_⟩
  by_cases hne : x = x₀
  · subst hne; exact le_rfl
  · exact (h x hx hne).le

/-- Uniform recovery on a support $\mathcal{I} \subseteq \{1, \ldots, n\}$ via basis pursuit
`\eqref{Eq:L1}` (`vdBergFriedlander09.tex:296`). -/
def UniformL1RecoveryOn (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) : Prop :=
  ∀ x₀ : Fin n → ℝ, vecSupport x₀ ⊆ I → UniqueL1Recovery A x₀

lemma uniformL1RecoveryOn_def (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    UniformL1RecoveryOn A I ↔ ∀ x₀ : Fin n → ℝ, vecSupport x₀ ⊆ I → UniqueL1Recovery A x₀ :=
  Iff.rfl

end ProblemDefs

section CrossPolytopeAndFaces

variable {m n : ℕ}

/-- The vertices $\{\pm e_j\}_{j \in \mathrm{Fin}\ n}$ of the cross-polytope in $\mathbb{R}^n$
(`vdBergFriedlander09.tex:241–244`). -/
def crossPolytopeVertices : Set (Fin n → ℝ) :=
  {v | ∃ j : Fin n, v = Pi.single j (1 : ℝ) ∨ v = -Pi.single j (1 : ℝ)}

lemma crossPolytopeVertices_def :
    (crossPolytopeVertices : Set (Fin n → ℝ)) =
      {v | ∃ j : Fin n, v = Pi.single j (1 : ℝ) ∨ v = -Pi.single j (1 : ℝ)} := by
  unfold crossPolytopeVertices; rfl

/-- The cross-polytope $\mathcal{C} = \mathrm{conv}\{\pm e_1, \ldots, \pm e_n\}$
(`vdBergFriedlander09.tex:243`). -/
def crossPolytope : Set (Fin n → ℝ) :=
  convexHull ℝ crossPolytopeVertices

lemma crossPolytope_def :
    (crossPolytope : Set (Fin n → ℝ)) = convexHull ℝ crossPolytopeVertices := by
  unfold crossPolytope; rfl

/-- The signed face of the cross-polytope $\mathcal{C}$ indexed by support $\mathcal{I}$ and
sign choice $\sigma : \mathcal{I} \to \mathrm{Bool}$, given by the convex hull of the
antipodal-free vertex set $\{\sigma(j) e_j\}_{j \in \mathcal{I}}$
(`vdBergFriedlander09.tex:246–250`, `282–285`). -/
def crossPolytopeFace (I : Finset (Fin n)) (σ : I → Bool) : Set (Fin n → ℝ) :=
  convexHull ℝ (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ))

lemma crossPolytopeFace_def (I : Finset (Fin n)) (σ : I → Bool) :
    crossPolytopeFace I σ =
      convexHull ℝ
        (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) := by
  unfold crossPolytopeFace; rfl

/-- The mapped polytope $\mathcal{P} = A\mathcal{C} = \{Ax \mid x \in \mathcal{C}\}$
(`vdBergFriedlander09.tex:245`), defined on the canonical $\ell_1$ unit ball `TauCeti.l1Ball`. -/
def mappedCrossPolytope (A : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  A.mulVec '' TauCeti.l1Ball (Fin n)

lemma mappedCrossPolytope_def (A : Matrix (Fin m) (Fin n) ℝ) :
    mappedCrossPolytope A = A.mulVec '' TauCeti.l1Ball (Fin n) := by
  unfold mappedCrossPolytope; rfl

/-- Two vectors $x_0, x_0' \in \mathbb{R}^n$ have the same sign pattern if
$\mathrm{sign}(x_{0,j}) = \mathrm{sign}(x'_{0,j})$ for every coordinate $j$. -/
def SameSignPattern (x₀ x₀' : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, realSign (x₀ j) = realSign (x₀' j)

lemma sameSignPattern_def (x₀ x₀' : Fin n → ℝ) :
    SameSignPattern x₀ x₀' ↔ ∀ j : Fin n, realSign (x₀ j) = realSign (x₀' j) := Iff.rfl

lemma SameSignPattern.symm {x₀ x₀' : Fin n → ℝ} (h : SameSignPattern x₀ x₀') :
    SameSignPattern x₀' x₀ :=
  fun j ↦ (h j).symm

lemma SameSignPattern.vecSupport_eq {x₀ x₀' : Fin n → ℝ} (h : SameSignPattern x₀ x₀') :
    vecSupport x₀ = vecSupport x₀' := by
  ext j
  simp only [mem_vecSupport_iff]
  constructor <;> intro hj <;> intro h0
  · have h1 := abs_realSign_eq_one hj
    rw [h j, h0, realSign_zero, abs_zero] at h1
    norm_num at h1
  · have h1 := abs_realSign_eq_one hj
    rw [← h j, h0, realSign_zero, abs_zero] at h1
    norm_num at h1

/-- Embedding of a sign pattern $\sigma : \mathcal{I} \to \mathrm{Bool}$ on support $\mathcal{I}$
into $\mathbb{R}^n$, taking value $+1$ when $\sigma(j) = \mathrm{true}$, $-1$ when
$\sigma(j) = \mathrm{false}$, and $0$ for $j \notin \mathcal{I}$. -/
def signPatternVec (I : Finset (Fin n)) (σ : I → Bool) : Fin n → ℝ :=
  fun j ↦ if hj : j ∈ I then (if σ ⟨j, hj⟩ then 1 else -1) else 0

lemma signPatternVec_def (I : Finset (Fin n)) (σ : I → Bool) :
    signPatternVec I σ =
      fun j ↦ if hj : j ∈ I then (if σ ⟨j, hj⟩ then 1 else -1) else 0 := by
  unfold signPatternVec; rfl

@[simp]
lemma signPatternVec_apply_mem {I : Finset (Fin n)} (σ : I → Bool) {j : Fin n} (hj : j ∈ I) :
    signPatternVec I σ j = if σ ⟨j, hj⟩ then 1 else -1 := by
  unfold signPatternVec; simp [hj]

@[simp]
lemma signPatternVec_apply_notMem {I : Finset (Fin n)} (σ : I → Bool) {j : Fin n} (hj : j ∉ I) :
    signPatternVec I σ j = 0 := by
  unfold signPatternVec; simp [hj]

@[simp]
lemma signPatternVec_neg_pattern (I : Finset (Fin n)) (σ : I → Bool) :
    signPatternVec I (fun j ↦ !σ j) = -signPatternVec I σ := by
  ext j
  by_cases hj : j ∈ I
  · simp only [signPatternVec_apply_mem _ hj, Pi.neg_apply]
    cases σ ⟨j, hj⟩ <;> norm_num
  · simp [hj]

@[simp]
lemma vecSupport_signPatternVec (I : Finset (Fin n)) (σ : I → Bool) :
    vecSupport (signPatternVec I σ) = I := by
  ext j
  simp only [mem_vecSupport_iff]
  by_cases hj : j ∈ I
  · rw [signPatternVec_apply_mem σ hj]
    simp only [hj, iff_true]
    cases σ ⟨j, hj⟩ <;> norm_num
  · rw [signPatternVec_apply_notMem σ hj]; simp [hj]

/-- The set $\mathcal{F}_{\mathcal{I}}(A\mathcal{C})$ of sign patterns on support $\mathcal{I}$
whose corresponding cross-polytope face is uniquely recovered by $\ell_1$
(`vdBergFriedlander09.tex:278–286`). -/
noncomputable def recoverableSignPatterns (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    Finset (I → Bool) := by
  classical
  exact Finset.univ.filter fun σ ↦ UniqueL1Recovery A (signPatternVec I σ)

@[simp]
lemma mem_recoverableSignPatterns_iff {A : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin n)}
    {σ : I → Bool} :
    σ ∈ recoverableSignPatterns A I ↔ UniqueL1Recovery A (signPatternVec I σ) := by
  classical
  simp [recoverableSignPatterns]

/-- All recoverable $(s - 1)$-faces of $\mathcal{C}$ (pairs $(I, \sigma)$ with $|I| = s$) under
linear map $A$ (`vdBergFriedlander09.tex:268–274`). -/
noncomputable def recoverableSizeSPatterns (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    Finset (Σ I : {I : Finset (Fin n) // I.card = s}, (I.1 → Bool)) := by
  classical
  exact Finset.univ.filter fun p ↦ p.2 ∈ recoverableSignPatterns A p.1.1

@[simp]
lemma mem_recoverableSizeSPatterns_iff {A : Matrix (Fin m) (Fin n) ℝ} {s : ℕ}
    {p : Σ I : {I : Finset (Fin n) // I.card = s}, (I.1 → Bool)} :
    p ∈ recoverableSizeSPatterns A s ↔ p.2 ∈ recoverableSignPatterns A p.1.1 := by
  classical
  simp [recoverableSizeSPatterns]

/-- Support-restricted $\ell_1$ recovery probability
$P_{\ell_1}(A, \mathcal{I}) = |\mathcal{F}_{\mathcal{I}}(A\mathcal{C})| / 2^{|\mathcal{I}|}$
(`\label{Eq:Pl1AI}`, `vdBergFriedlander09.tex:278`). -/
noncomputable def l1RecoveryProb (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) : ℝ :=
  ((recoverableSignPatterns A I).card : ℝ) / (2 ^ I.card : ℝ)

lemma l1RecoveryProb_def (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    l1RecoveryProb A I = ((recoverableSignPatterns A I).card : ℝ) / (2 ^ I.card : ℝ) := by
  unfold l1RecoveryProb; rfl

lemma l1RecoveryProb_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    0 ≤ l1RecoveryProb A I := by
  rw [l1RecoveryProb]
  positivity

lemma l1RecoveryProb_le_one (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    l1RecoveryProb A I ≤ 1 := by
  rw [l1RecoveryProb, div_le_one (by positivity)]
  have hcard : (recoverableSignPatterns A I).card ≤ 2 ^ I.card := by
    calc
      (recoverableSignPatterns A I).card ≤ Fintype.card (I → Bool) := Finset.card_le_univ _
      _ = 2 ^ I.card := by simp [Fintype.card_pi]
  exact_mod_cast hcard

/-- Unconditional sparsity-$s$ recovery probability
$P_{\ell_1}(A, s) = |\mathcal{F}_{s-1}(A\mathcal{C})| / (\binom{n}{s} 2^s)$
(`vdBergFriedlander09.tex:272–274`). -/
noncomputable def l1RecoveryProbCard (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) : ℝ :=
  ((recoverableSizeSPatterns A s).card : ℝ) / ((Nat.choose n s * 2 ^ s : ℕ) : ℝ)

lemma l1RecoveryProbCard_def (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    l1RecoveryProbCard A s =
      ((recoverableSizeSPatterns A s).card : ℝ) / ((Nat.choose n s * 2 ^ s : ℕ) : ℝ) := by
  unfold l1RecoveryProbCard; rfl

end CrossPolytopeAndFaces

section KKTAndDual

variable {m n : ℕ}

/-- Dual feasibility $\|A^T y\|_\infty \le 1$ for the $\ell_1$ dual problem `\eqref{Eq:L1Dual}`
(`vdBergFriedlander09.tex:227`). -/
def IsL1DualFeasible (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ j : Fin n, |Aᵀ.mulVec y j| ≤ 1

lemma isL1DualFeasible_def (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsL1DualFeasible A y ↔ ∀ j : Fin n, |Aᵀ.mulVec y j| ≤ 1 := Iff.rfl

@[simp]
lemma isL1DualFeasible_iff {A : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} :
    IsL1DualFeasible A y ↔ ∀ j : Fin n, |Aᵀ.mulVec y j| ≤ 1 := Iff.rfl

/-- The Lagrangian $\mathcal{L}(x, y) = \|x\|_1 - y^T (Ax - b)$ for the $\ell_1$ problem
`\eqref{Eq:L1}` (`vdBergFriedlander09.tex:326`). -/
noncomputable def l1Lagrangian (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ‖WithLp.toLp 1 x‖ - y ⬝ᵥ (A.mulVec x - b)

lemma l1Lagrangian_def (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    l1Lagrangian A b x y = ‖WithLp.toLp 1 x‖ - y ⬝ᵥ (A.mulVec x - b) := by
  unfold l1Lagrangian; rfl

/-- The set-valued signum subdifferential $\mathrm{sgn}(\gamma)$ of $|\cdot|$ at
$\gamma \in \mathbb{R}$, equal to $\{\mathrm{sign}(\gamma)\}$ for $\gamma \neq 0$ and $[-1, 1]$
for $\gamma = 0$ (`vdBergFriedlander09.tex:339–344`). -/
noncomputable def l1Subdiff (γ : ℝ) : Set ℝ :=
  if γ ≠ 0 then {realSign γ} else Set.Icc (-1) 1

lemma l1Subdiff_def (γ : ℝ) :
    l1Subdiff γ = if γ ≠ 0 then {realSign γ} else Set.Icc (-1) 1 := by
  unfold l1Subdiff; rfl

@[simp]
lemma mem_l1Subdiff_iff {γ s : ℝ} :
    s ∈ l1Subdiff γ ↔ (γ ≠ 0 → s = realSign γ) ∧ |s| ≤ 1 := by
  by_cases hγ : γ = 0
  · subst hγ
    simp [l1Subdiff, abs_le]
  · simp only [l1Subdiff, Ne, hγ, not_false_eq_true, ↓reduceIte, Set.mem_singleton_iff,
      forall_true_left, iff_self_and]
    rintro rfl
    exact abs_realSign_le_one γ

/-- The KKT dual certificate condition $0 \in \mathrm{sgn}(x^*) - A^T y$ (`\label{Eq:KKTNSC}`,
`vdBergFriedlander09.tex:330–349`): $(A^T y)_j = \mathrm{sign}(x^*_j)$ for
$j \in \mathrm{Supp}(x^*)$ and $|(A^T y)_j| \le 1$ for $j \notin \mathrm{Supp}(x^*)$. -/
def IsL1KKTDual (A : Matrix (Fin m) (Fin n) ℝ) (xStar : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  (∀ j ∈ vecSupport xStar, Aᵀ.mulVec y j = realSign (xStar j)) ∧
    ∀ j ∉ vecSupport xStar, |Aᵀ.mulVec y j| ≤ 1

lemma isL1KKTDual_def (A : Matrix (Fin m) (Fin n) ℝ) (xStar : Fin n → ℝ) (y : Fin m → ℝ) :
    IsL1KKTDual A xStar y ↔
      (∀ j ∈ vecSupport xStar, Aᵀ.mulVec y j = realSign (xStar j)) ∧
        ∀ j ∉ vecSupport xStar, |Aᵀ.mulVec y j| ≤ 1 := Iff.rfl

/-- Signed general linear position for uniqueness of basis pursuit solutions under KKT conditions
(`vdBergFriedlander09.tex:352–357`): the columns of $A$ are in general linear position and no
$m + 1$ signed columns $\{\sigma_j A^{\downarrow j}\}_{j \in S}$ lie in a common affine hyperplane
$\{u \in \mathbb{R}^m \mid \langle u, y \rangle = 1\}$. -/
def SignedGeneralLinearPosition (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  A.InGeneralLinearPosition ∧
    ∀ (S : Finset (Fin n)) (σ : S → Bool) (y : Fin m → ℝ),
      S.card = m + 1 → ¬ ∀ j : S, (if σ j then (1 : ℝ) else -1) * (A.col j.1 ⬝ᵥ y) = 1

lemma signedGeneralLinearPosition_def (A : Matrix (Fin m) (Fin n) ℝ) :
    SignedGeneralLinearPosition A ↔
      A.InGeneralLinearPosition ∧
        ∀ (S : Finset (Fin n)) (σ : S → Bool) (y : Fin m → ℝ),
          S.card = m + 1 →
            ¬ ∀ j : S, (if σ j then (1 : ℝ) else -1) * (A.col j.1 ⬝ᵥ y) = 1 :=
  Iff.rfl

end KKTAndDual

end Papers.arxiv_0904_2051
