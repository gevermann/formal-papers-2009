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

public import Papers.arxiv_0904_2051.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Measurement-Vector Sparse Recovery: Geometry, Null-Space, and Optimality

Formalizes Sections 1 and 2 of Ewout van den Berg and Michael P. Friedlander,
*Joint-sparse recovery from multiple measurements* (`arXiv:0904.2051v1`):

1. **Spark and $\ell_0$ recovery (Section 1)**:
   - `uniqueL0Recovery_of_spark` (`vdBergFriedlander09.tex:118`, `909`): if
     $2 |\mathrm{Supp}(x_0)| < \mathrm{Spark}(A)$, then $x_0$ is the unique $\ell_0$ solution.
   - `spark_eq_of_generalPosition` (`vdBergFriedlander09.tex:912–913`): for $m < n$ and
     `A.InGeneralLinearPosition`, $\mathrm{Spark}(A) = m + 1$.
2. **Geometry of $\ell_1$ recovery (Subsection 2.1)**:
   - `l1Ball_eq_crossPolytope` (`vdBergFriedlander09.tex:239–244`): for $n \ge 1$, the canonical
     unit $\ell_1$ ball `TauCeti.l1Ball (Fin n)` equals the cross-polytope
     $\mathcal{C} = \mathrm{conv}\{\pm e_1, \ldots, \pm e_n\}$.
   - `isExposed_crossPolytopeFace` and `isExposed_mappedCrossPolytopeFace_of_strictDualCertificate`
     (`vdBergFriedlander09.tex:246–263`): faces of $\mathcal{C}$ are exposed, and any face
     admitting a strict dual certificate maps to an exposed face of $\mathcal{P} = A\mathcal{C}$.
   - `uniqueL1Recovery_iff_of_sameSignPattern` (`vdBergFriedlander09.tex:263–265`),
     `neg_mem_recoverableSignPatterns_iff`, `even_card_recoverableSignPatterns`, and
     `l1RecoveryProbCard_eq_avg` (`\label{Eq:Pl1AI}`, `vdBergFriedlander09.tex:272–286`).
3. **Null-space property for uniform $\ell_1$ recovery (Subsection 2.2)**:
   - `uniformL1RecoveryOn_iff_nullSpace` (`\label{Thm:NullSpaceL1}`,
     `vdBergFriedlander09.tex:302–314`).
4. **Optimality, KKT, and Fuchs strict dual conditions (Subsection 2.3)**:
   - Weak duality `dotProduct_le_norm_toLp_one_of_isL1DualFeasible`,
     necessary and sufficient KKT conditions `isL1Minimizer_iff_exists_kktDual`, Fuchs'
     sufficient uniqueness condition
     `uniqueL1Recovery_of_strictDualCertificate`, and signed general-position KKT uniqueness
     `uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition` with counterexample
     `not_uniqueL1Recovery_of_inGeneralLinearPosition_counterexample`
     (`vdBergFriedlander09.tex:352–357`).

## Main declarations

- `Papers.arxiv_0904_2051.uniqueL0Recovery_of_spark`,
  `Papers.arxiv_0904_2051.spark_eq_of_generalPosition`
- `Papers.arxiv_0904_2051.l1Ball_eq_crossPolytope`,
  `Papers.arxiv_0904_2051.isExposed_crossPolytopeFace`,
  `Papers.arxiv_0904_2051.isExposed_mappedCrossPolytopeFace_of_strictDualCertificate`,
  `Papers.arxiv_0904_2051.uniqueL1Recovery_iff_of_sameSignPattern`,
  `Papers.arxiv_0904_2051.neg_mem_recoverableSignPatterns_iff`,
  `Papers.arxiv_0904_2051.l1RecoveryProbCard_eq_avg`
- `Papers.arxiv_0904_2051.uniformL1RecoveryOn_iff_nullSpace`
- `Papers.arxiv_0904_2051.isL1Minimizer_iff_exists_kktDual`,
  `Papers.arxiv_0904_2051.uniqueL1Recovery_of_strictDualCertificate`,
  `Papers.arxiv_0904_2051.uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition`,
  `Papers.arxiv_0904_2051.not_uniqueL1Recovery_of_inGeneralLinearPosition_counterexample`

## Source correspondence

- `\label{Eq:L0}` (`vdBergFriedlander09.tex:113–121`, `906–914`): `uniqueL0Recovery_of_spark`,
  `spark_eq_of_generalPosition`
- `\label{Eq:L1}`, `\label{Eq:L1Dual}` (`vdBergFriedlander09.tex:125–127`, `226–228`):
  `uniqueL1Recovery_iff_ker`, `dotProduct_le_norm_toLp_one_of_isL1DualFeasible`
- Section 2.1, `\label{Eq:Pl1AI}` (`vdBergFriedlander09.tex:237–286`): `l1Ball_eq_crossPolytope`,
  `isExposed_crossPolytopeFace`, `isExposed_mappedCrossPolytopeFace_of_strictDualCertificate`,
  `uniqueL1Recovery_iff_of_sameSignPattern`, `neg_mem_recoverableSignPatterns_iff`,
  `even_card_recoverableSignPatterns`, `l1RecoveryProbCard_eq_avg`
- `\label{Thm:NullSpaceL1}`, `\label{Eq:NullSpaceCondL1}` (`vdBergFriedlander09.tex:302–314`):
  `uniformL1RecoveryOn_iff_nullSpace`
- `\label{Sec:OptimalityCondL1}`, `\label{Eq:KKTNSC}` (`vdBergFriedlander09.tex:317–358`):
  `isL1Minimizer_iff_exists_kktDual`, `uniqueL1Recovery_of_strictDualCertificate`,
  `uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition`,
  `not_uniqueL1Recovery_of_inGeneralLinearPosition_counterexample`

## Formalization Notes

- **General-position parenthetical (`vdBergFriedlander09.tex:352–357`)**: the prose states
  that when the columns of $A$ are in general position (defined parenthetically as no $k + 1$
  columns spanning the same $(k - 1)$-dimensional hyperplane for $k \le n$), the solution of
  `\eqref{Eq:L1}` is always unique, making the KKT condition `\eqref{Eq:KKTNSC}` necessary and
  sufficient. Under standard linear general position (`Matrix.InGeneralLinearPosition`), the
  $2 \times 3$ matrix $A = \begin{bmatrix} 1 & 0 & 1/2 \\ 0 & 1 & 1/2 \end{bmatrix}$ has all
  $2 \times 2$ minors nonzero, yet $x_0 = (1, 1, 0)^T$ and $x_1 = (0, 0, 2)^T$ both solve
  `\eqref{Eq:L1}` for $b = (1, 1)^T$
  (`not_uniqueL1Recovery_of_inGeneralLinearPosition_counterexample`). Uniqueness holds under
  `SignedGeneralLinearPosition A` (`uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_0904_2051

section L0AndSpark

variable {m n : ℕ}

/-- If $2 |\mathrm{Supp}(x_0)| < \mathrm{Spark}(A)$ (i.e. $\|x_0\|_0 < \mathrm{Spark}(A)/2$),
then $x_0$ is the unique solution of the $\ell_0$ problem `\eqref{Eq:L0}`
(`vdBergFriedlander09.tex:118`, `909`). -/
theorem uniqueL0Recovery_of_spark {A : Matrix (Fin m) (Fin n) ℝ} {x₀ : Fin n → ℝ}
    (hspark : (2 * (Function.support x₀).ncard : ℕ∞) < A.spark) :
    UniqueL0Recovery A x₀ := by
  rw [uniqueL0Recovery_def]
  intro x hx hne
  have hker : A.mulVec (x - x₀) = 0 := by rw [Matrix.mulVec_sub, hx, sub_self]
  have hzne : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
  have hle_spark : A.spark ≤ ((Function.support (x - x₀)).ncard : ℕ∞) :=
    Matrix.spark_le_of_mulVec_eq_zero hzne hker
  have hlt_enat : (2 * (Function.support x₀).ncard : ℕ∞) <
      ((Function.support (x - x₀)).ncard : ℕ∞) :=
    lt_of_lt_of_le hspark hle_spark
  have hlt : 2 * (Function.support x₀).ncard < (Function.support (x - x₀)).ncard := by
    exact_mod_cast hlt_enat
  have hsub := ncard_support_sub_le x x₀
  omega

/-- Under the general-position assumption on $A \in \mathbb{R}^{m \times n}$ with $m < n$,
`A.spark = m + 1`, i.e., every nonzero vector in $\mathrm{Ker}(A)$ has support size at least
$m + 1$ and there exists a nonzero kernel vector with support size $m + 1$
(`vdBergFriedlander09.tex:912–913`). -/
theorem spark_eq_of_generalPosition {A : Matrix (Fin m) (Fin n) ℝ}
    (hgp : A.InGeneralLinearPosition) (hmn : m < n) :
    A.spark = ((m + 1 : ℕ) : ℕ∞) ∧
      (∀ z ∈ LinearMap.ker A.mulVecLin, z ≠ 0 → m + 1 ≤ (Function.support z).ncard) ∧
      ∃ z ∈ LinearMap.ker A.mulVecLin, z ≠ 0 ∧ (Function.support z).ncard = m + 1 := by
  have hmn' : Fintype.card (Fin m) < Fintype.card (Fin n) := by simpa using hmn
  have hspark : A.spark = ((m + 1 : ℕ) : ℕ∞) := by
    simpa using (Matrix.inGeneralLinearPosition_iff_spark_eq_card_add_one (A := A) hmn').mp hgp
  refine ⟨hspark, ?_, ?_⟩
  · intro z hz hzne
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ ((Function.support z).ncard : ℕ∞) :=
      hspark ▸ Matrix.spark_le_of_mulVec_eq_zero hzne hz
    exact_mod_cast hle
  · by_contra hno
    push Not at hno
    have hge : ((m + 2 : ℕ) : ℕ∞) ≤ A.spark := by
      rw [Matrix.le_spark_iff]
      intro z hzne hAz
      have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ ((Function.support z).ncard : ℕ∞) :=
        hspark ▸ Matrix.spark_le_of_mulVec_eq_zero hzne hAz
      have h1' : m + 1 ≤ (Function.support z).ncard := by exact_mod_cast h1
      have hne' : (Function.support z).ncard ≠ m + 1 := hno z hAz hzne
      have h2' : m + 2 ≤ (Function.support z).ncard := by omega
      exact_mod_cast h2'
    rw [hspark] at hge
    have : m + 2 ≤ m + 1 := by exact_mod_cast hge
    omega

end L0AndSpark

section L1GeometryAndNullSpace

variable {m n : ℕ}

lemma uniqueL1Recovery_iff_ker {A : Matrix (Fin m) (Fin n) ℝ} {x₀ : Fin n → ℝ} :
    UniqueL1Recovery A x₀ ↔
      ∀ z ∈ LinearMap.ker A.mulVecLin, z ≠ 0 →
        ‖WithLp.toLp 1 x₀‖ < ‖WithLp.toLp 1 (x₀ + z)‖ := by
  rw [uniqueL1Recovery_def]
  constructor
  · intro h z hz hzne
    have hAz : A.mulVec z = 0 := LinearMap.mem_ker.mp hz
    refine h (x₀ + z) ?_ (fun heq ↦ hzne (by simpa using congr_arg (· - x₀) heq))
    rw [Matrix.mulVec_add, hAz, add_zero]
  · intro h x hx hne
    have hz : x - x₀ ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker]
      change A.mulVec (x - x₀) = 0
      rw [Matrix.mulVec_sub, hx, sub_self]
    simpa using h (x - x₀) hz (sub_ne_zero.mpr hne)

/-- The canonical unit $\ell_1$-ball `TauCeti.l1Ball (Fin n)` ($n \ge 1$) coincides with the
cross-polytope $\mathcal{C} = \mathrm{conv}\{\pm e_1, \ldots, \pm e_n\}$
(`vdBergFriedlander09.tex:239–244`). -/
theorem l1Ball_eq_crossPolytope (hn : 0 < n) :
    TauCeti.l1Ball (Fin n) = crossPolytope := by
  rw [crossPolytope_def, crossPolytopeVertices_def]
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [TauCeti.mem_l1Ball, ← l1Seminorm_eq_sum_abs] at hx
    let j₀ : Fin n := ⟨0, hn⟩
    have h0_mem : (0 : Fin n → ℝ) ∈
        convexHull ℝ {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1} := by
      have hePos := subset_convexHull ℝ
        {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1} ⟨j₀, Or.inl rfl⟩
      have heNeg := subset_convexHull ℝ
        {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1} ⟨j₀, Or.inr rfl⟩
      have hcomb := (convex_convexHull ℝ
        {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1}) hePos heNeg
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hzero : (1 / 2 : ℝ) • Pi.single j₀ (1 : ℝ) +
          (1 / 2 : ℝ) • (-Pi.single j₀ (1 : ℝ)) = 0 := by
        ext k; simp
      rwa [hzero] at hcomb
    by_cases hs : l1Seminorm x = 0
    · rw [isDefinite_l1Seminorm.eq_zero_iff.mp hs]
      exact h0_mem
    · have hs_pos : 0 < l1Seminorm x := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hs)
      let v : Fin n → (Fin n → ℝ) := fun j ↦
        if 0 ≤ x j then Pi.single j (1 : ℝ) else -Pi.single j (1 : ℝ)
      let w : Fin n → ℝ := fun j ↦ |x j| / l1Seminorm x
      have hv_mem : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          v j ∈ convexHull ℝ
            {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1} := by
        intro j _
        apply subset_convexHull ℝ
        dsimp [v]
        split_ifs
        · exact ⟨j, Or.inl rfl⟩
        · exact ⟨j, Or.inr rfl⟩
      have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w j := fun j _ ↦
        div_nonneg (abs_nonneg _) hs_pos.le
      have hw_sum : ∑ j ∈ (Finset.univ : Finset (Fin n)), w j = 1 := by
        dsimp [w]
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← l1Seminorm_eq_sum_abs, mul_inv_cancel₀ hs]
      have hy_mem : ∑ j ∈ (Finset.univ : Finset (Fin n)), w j • v j ∈
          convexHull ℝ {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1} :=
        (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hv_mem
      have hscaled := (convex_convexHull ℝ
        {v : Fin n → ℝ | ∃ j : Fin n, v = Pi.single j 1 ∨ v = -Pi.single j 1})
        hy_mem h0_mem hs_pos.le (sub_nonneg.mpr hx) (by ring)
      have hxeq : l1Seminorm x • (∑ j ∈ (Finset.univ : Finset (Fin n)), w j • v j) +
          (1 - l1Seminorm x) • (0 : Fin n → ℝ) = x := by
        rw [smul_zero, add_zero, Finset.smul_sum]
        ext k
        rw [Finset.sum_apply]
        have hterm : ∀ j : Fin n, (l1Seminorm x • (w j • v j)) k =
            if j = k then x k else 0 := by
          intro j
          simp only [w, v, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hs]
          by_cases hjk : j = k
          · subst hjk
            rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
            rcases le_or_gt 0 (x j) with hsign | hsign
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h hsign).elim), abs_of_nonneg hsign,
                Pi.single_eq_same, mul_one]
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hsign.not_ge h).elim), abs_of_neg hsign,
                Pi.neg_apply, Pi.single_eq_same]; ring
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hjk h).elim)]
            split_ifs <;> simp [Pi.single_eq_of_ne (Ne.symm hjk)]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp
      rwa [hxeq] at hscaled
  · refine convexHull_min ?_ (TauCeti.convex_l1Ball (Fin n))
    rintro v ⟨j, rfl | rfl⟩
    · rw [TauCeti.mem_l1Ball, ← l1Seminorm_eq_sum_abs, l1Seminorm_apply,
        norm_toLp_one_single_one]
    · rw [TauCeti.mem_l1Ball, ← l1Seminorm_eq_sum_abs, map_neg_eq_map, l1Seminorm_apply,
        norm_toLp_one_single_one]

/-- Every face `crossPolytopeFace I σ` generated by an antipodal-free subset
$\{\sigma(j) e_j\}_{j \in \mathcal{I}}$ is an exposed face of `TauCeti.l1Ball (Fin n)`
(`vdBergFriedlander09.tex:246–250`). -/
theorem isExposed_crossPolytopeFace (I : Finset (Fin n)) (σ : I → Bool) :
    IsExposed ℝ (TauCeti.l1Ball (Fin n)) (crossPolytopeFace I σ) := by
  rw [crossPolytopeFace_def]
  by_cases hI : I.Nonempty
  · let l : StrongDual ℝ (Fin n → ℝ) :=
      ∑ j : I, (if σ j then (1 : ℝ) else -1) • ContinuousLinearMap.proj j.1
    have hl_apply : ∀ x : Fin n → ℝ, l x = ∑ j : I, (if σ j then (1 : ℝ) else -1) * x j.1 := by
      intro x
      simp only [l, FunLike.coe_sum, FunLike.coe_smul,
        Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hl_le_one : ∀ y ∈ TauCeti.l1Ball (Fin n), l y ≤ 1 := by
      intro y hy
      rw [TauCeti.mem_l1Ball] at hy
      rw [hl_apply]
      calc
        ∑ j : I, (if σ j then (1 : ℝ) else -1) * y j.1
          ≤ ∑ j : I, |(if σ j then (1 : ℝ) else -1) * y j.1| :=
            Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ j : I, |y j.1| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul]
            cases σ j <;> simp
        _ = ∑ j ∈ I, |y j| := Finset.sum_coe_sort I (fun j ↦ |y j|)
        _ ≤ ∑ j : Fin n, |y j| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ ↦ abs_nonneg _
        _ ≤ 1 := hy
    have hv_mem_ball : ∀ j : I,
        (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ) ∈ TauCeti.l1Ball (Fin n) := by
      intro j
      rw [TauCeti.mem_l1Ball, ← l1Seminorm_eq_sum_abs, map_smul_eq_mul, Real.norm_eq_abs,
        l1Seminorm_apply, norm_toLp_one_single_one]
      cases σ j <;> norm_num
    have hv_eval : ∀ j : I,
        l ((if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) = 1 := by
      intro j
      rw [hl_apply, Finset.sum_eq_single j]
      · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        cases σ j <;> norm_num
      · intro i _ hij
        have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
      · simp
    have hface_sub : convexHull ℝ
        (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) ⊆
        l.toExposed (TauCeti.l1Ball (Fin n)) := by
      refine convexHull_min ?_ ((ContinuousLinearMap.toExposed.isExposed (l := l)
        (A := TauCeti.l1Ball (Fin n))).convex (TauCeti.convex_l1Ball (Fin n)))
      rintro _ ⟨j, rfl⟩
      exact ⟨hv_mem_ball j, fun y hy ↦ (hl_le_one y hy).trans_eq (hv_eval j).symm⟩
    have hexp_sub : l.toExposed (TauCeti.l1Ball (Fin n)) ⊆ convexHull ℝ
        (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) := by
      intro x hx
      obtain ⟨i₀, hi₀⟩ := hI
      have hx_ball : x ∈ TauCeti.l1Ball (Fin n) := hx.1
      have h1_le : 1 ≤ l x := (hv_eval ⟨i₀, hi₀⟩).symm.trans_le
        (hx.2 _ (hv_mem_ball ⟨i₀, hi₀⟩))
      have hlx : l x = 1 := le_antisymm (hl_le_one x hx_ball) h1_le
      rw [TauCeti.mem_l1Ball] at hx_ball
      have hsum_split : ∑ j : Fin n, |x j| = (∑ j ∈ I, |x j|) + ∑ j ∈ Iᶜ, |x j| :=
        (Finset.sum_add_sum_compl I (fun j ↦ |x j|)).symm
      have hterm_le : ∀ j : I, (if σ j then (1 : ℝ) else -1) * x j.1 ≤ |x j.1| := by
        intro j
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        cases σ j <;> simp
      have hI_sum_eq : ∑ j : I, (if σ j then (1 : ℝ) else -1) * x j.1 = l x := (hl_apply x).symm
      have hsumI_ge : 1 ≤ ∑ j : I, |x j.1| := by
        rw [← hlx, ← hI_sum_eq]
        exact Finset.sum_le_sum fun j _ ↦ hterm_le j
      have hcompl0 : ∑ j ∈ Iᶜ, |x j| = 0 := by
        have hnn : 0 ≤ ∑ j ∈ Iᶜ, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hsumI_le : ∑ j : I, |x j.1| ≤ 1 := by
          rw [Finset.sum_coe_sort I (fun j ↦ |x j|)]
          linarith
        rw [Finset.sum_coe_sort I (fun j ↦ |x j|)] at hsumI_ge
        linarith
      have hx_out : ∀ j ∉ I, x j = 0 := by
        intro j hj
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hcompl0
          j (Finset.mem_compl.mpr hj)
        exact abs_eq_zero.mp h0
      have hterm_eq : ∀ j ∈ (Finset.univ : Finset I),
          (if σ j then (1 : ℝ) else -1) * x j.1 = |x j.1| := by
        refine (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp ?_
        have hsumI_le : ∑ j : I, |x j.1| ≤ 1 := by
          rw [Finset.sum_coe_sort I (fun j ↦ |x j|)]
          linarith
        rw [hI_sum_eq, hlx]
        exact le_antisymm hsumI_ge hsumI_le
      have hw_sum : ∑ j : I, |x j.1| = 1 := by
        have hsumI_le : ∑ j : I, |x j.1| ≤ 1 := by
          rw [Finset.sum_coe_sort I (fun j ↦ |x j|)]
          linarith
        exact le_antisymm hsumI_le hsumI_ge
      have hx_comb : ∑ j : I, |x j.1| •
          ((if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) = x := by
        ext k
        rw [Finset.sum_apply]
        by_cases hk : k ∈ I
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            have htk := hterm_eq ⟨k, hk⟩ (Finset.mem_univ _)
            cases hσk : σ ⟨k, hk⟩ <;> simp only [hσk, ↓reduceIte, Bool.false_eq_true,
              one_mul, neg_one_mul] at htk ⊢ <;> linarith
          · intro j _ hjk
            have hne : k ≠ j.1 := fun h ↦ hjk (Subtype.ext h.symm)
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
          · simp
        · rw [hx_out k hk, Finset.sum_eq_zero]
          intro j _
          have hne : k ≠ j.1 := fun h ↦ hk (h ▸ j.2)
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
      rw [← hx_comb]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ abs_nonneg _) hw_sum fun j _ ↦
        subset_convexHull ℝ _ ⟨j, rfl⟩
    rw [Set.Subset.antisymm hface_sub hexp_sub]
    exact ContinuousLinearMap.toExposed.isExposed
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    have hemp : convexHull ℝ
        (Set.range fun j : (∅ : Finset (Fin n)) ↦
          (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) = ∅ := by
      simp [Set.range_eq_empty]
    rw [hemp]
    exact isExposed_empty

/-- **Donoho's geometric face criterion (`vdBergFriedlander09.tex:261–263`)**: if there exists a
strict dual certificate $y \in \mathbb{R}^m$ with $(A^T y)_j = \mathrm{sign}(\sigma_j)$ for
$j \in \mathcal{I}$ and $|(A^T y)_j| < 1$ for $j \notin \mathcal{I}$, then the image
$A(\mathrm{face}(\mathcal{I}, \sigma))$ is an exposed face of $\mathcal{P} = A\mathcal{C}$. -/
theorem isExposed_mappedCrossPolytopeFace_of_strictDualCertificate
    {A : Matrix (Fin m) (Fin n) ℝ} {I : Finset (Fin n)} {σ : I → Bool} {y : Fin m → ℝ}
    (hOn : ∀ j : I, Aᵀ.mulVec y j.1 = if σ j then 1 else -1)
    (hOff : ∀ j ∉ I, |Aᵀ.mulVec y j| < 1) :
    IsExposed ℝ (mappedCrossPolytope A) (A.mulVec '' crossPolytopeFace I σ) := by
  rw [mappedCrossPolytope_def, crossPolytopeFace_def]
  by_cases hI : I.Nonempty
  · let ly : StrongDual ℝ (Fin m → ℝ) :=
      ∑ i : Fin m, (y i) • ContinuousLinearMap.proj i
    have hly_apply : ∀ b : Fin m → ℝ, ly b = b ⬝ᵥ y := by
      intro b
      simp [ly, dotProduct, mul_comm]
    have hy_feas : ∀ j : Fin n, |Aᵀ.mulVec y j| ≤ 1 := by
      intro j
      by_cases hj : j ∈ I
      · rw [hOn ⟨j, hj⟩]
        cases σ ⟨j, hj⟩ <;> norm_num
      · exact (hOff j hj).le
    have hly_le_one : ∀ b ∈ A.mulVec '' TauCeti.l1Ball (Fin n), ly b ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩
      rw [hly_apply]
      have h1 : A.mulVec x ⬝ᵥ y = x ⬝ᵥ Aᵀ.mulVec y := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [h1, dotProduct]
      calc
        ∑ j : Fin n, x j * Aᵀ.mulVec y j
          ≤ ∑ j : Fin n, |x j * Aᵀ.mulVec y j| := Finset.sum_le_sum fun _ _ ↦ le_abs_self _
        _ = ∑ j : Fin n, |x j| * |Aᵀ.mulVec y j| := by simp_rw [abs_mul]
        _ ≤ ∑ j : Fin n, |x j| * 1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_feas j) (abs_nonneg _)
        _ = ∑ j : Fin n, |x j| := by simp
        _ ≤ 1 := (TauCeti.mem_l1Ball (Fin n) x).mp hx
    have hv_mem_ball : ∀ j : I,
        (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ) ∈ TauCeti.l1Ball (Fin n) := by
      intro j
      rw [TauCeti.mem_l1Ball, ← l1Seminorm_eq_sum_abs, map_smul_eq_mul, Real.norm_eq_abs,
        l1Seminorm_apply, norm_toLp_one_single_one]
      cases σ j <;> norm_num
    have hv_eval : ∀ j : I,
        ly (A.mulVec ((if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ))) = 1 := by
      intro j
      let v : Fin n → ℝ := (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)
      have hdot : A.mulVec v ⬝ᵥ y = v ⬝ᵥ Aᵀ.mulVec y := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hly_apply]
      change A.mulVec v ⬝ᵥ y = 1
      rw [hdot, dotProduct, Finset.sum_eq_single j.1]
      · simp only [v, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, hOn j]
        cases σ j <;> norm_num
      · intro k _ hkj
        simp only [v, Pi.smul_apply, smul_eq_mul]
        rw [Pi.single_eq_of_ne hkj, mul_zero, zero_mul]
      · simp
    have hface_sub : A.mulVec '' convexHull ℝ
        (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) ⊆
        ly.toExposed (A.mulVec '' TauCeti.l1Ball (Fin n)) := by
      rintro _ ⟨x, hx, rfl⟩
      have hconv_img : Convex ℝ (ly.toExposed (A.mulVec '' TauCeti.l1Ball (Fin n))) :=
        (ContinuousLinearMap.toExposed.isExposed (l := ly)
          (A := A.mulVec '' TauCeti.l1Ball (Fin n))).convex
          ((TauCeti.convex_l1Ball (Fin n)).linear_image A.mulVecLin)
      have hpre : convexHull ℝ
          (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) ⊆
          A.mulVec ⁻¹' ly.toExposed (A.mulVec '' TauCeti.l1Ball (Fin n)) := by
        refine convexHull_min ?_ (hconv_img.linear_preimage A.mulVecLin)
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨_, hv_mem_ball j, rfl⟩, fun b hb ↦ (hly_le_one b hb).trans_eq (hv_eval j).symm⟩
      exact hpre hx
    have hexp_sub : ly.toExposed (A.mulVec '' TauCeti.l1Ball (Fin n)) ⊆
        A.mulVec '' convexHull ℝ
          (Set.range fun j : I ↦ (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) := by
      rintro b ⟨⟨x, hx_ball, rfl⟩, hmax⟩
      obtain ⟨i₀, hi₀⟩ := hI
      have h1_le : 1 ≤ ly (A.mulVec x) :=
        (hv_eval ⟨i₀, hi₀⟩).symm.trans_le (hmax _ ⟨_, hv_mem_ball ⟨i₀, hi₀⟩, rfl⟩)
      have hly_eq : ly (A.mulVec x) = 1 := le_antisymm (hly_le_one _ ⟨x, hx_ball, rfl⟩) h1_le
      have hdot_x : x ⬝ᵥ Aᵀ.mulVec y = 1 := by
        have h1 : x ⬝ᵥ Aᵀ.mulVec y = A.mulVec x ⬝ᵥ y := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h1, ← hly_apply, hly_eq]
      have hsum_eq : ∑ j : Fin n, x j * Aᵀ.mulVec y j = ∑ j : Fin n, |x j| := by
        have hle1 : ∑ j : Fin n, |x j| ≤ 1 := (TauCeti.mem_l1Ball (Fin n) x).mp hx_ball
        have hle2 : ∑ j : Fin n, x j * Aᵀ.mulVec y j ≤ ∑ j : Fin n, |x j| := by
          refine Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hy_feas j)
        change ∑ j : Fin n, x j * Aᵀ.mulVec y j = 1 at hdot_x
        linarith
      have hterm_le : ∀ j : Fin n, x j * Aᵀ.mulVec y j ≤ |x j| := fun j ↦
        (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hy_feas j)
      have hterm_eq : ∀ j ∈ (Finset.univ : Finset (Fin n)), x j * Aᵀ.mulVec y j = |x j| :=
        (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq
      have hx_out : ∀ j ∉ I, x j = 0 := by
        intro j hj
        by_contra hxj
        have hlt : x j * Aᵀ.mulVec y j < |x j| := (le_abs_self _).trans_lt <| by
          rw [abs_mul]
          exact mul_lt_of_lt_one_right (abs_pos.mpr hxj) (hOff j hj)
        exact hlt.ne (hterm_eq j (Finset.mem_univ j))
      have hw_sum : ∑ j : I, |x j.1| = 1 := by
        have htot : ∑ j : Fin n, |x j| = 1 := by
          rw [← hsum_eq]
          exact hdot_x
        rw [Finset.sum_coe_sort I (fun j ↦ |x j|), ← htot, ← Finset.sum_add_sum_compl I]
        have hc0 : ∑ j ∈ Iᶜ, |x j| = 0 := Finset.sum_eq_zero fun j hj ↦ by
          simp [hx_out j (Finset.mem_compl.mp hj)]
        linarith
      have hx_comb : ∑ j : I, |x j.1| •
          ((if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) = x := by
        ext k
        rw [Finset.sum_apply]
        by_cases hk : k ∈ I
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
            have htk := hterm_eq k (Finset.mem_univ k)
            rw [hOn ⟨k, hk⟩] at htk
            cases hσk : σ ⟨k, hk⟩ <;> simp only [hσk, ↓reduceIte, Bool.false_eq_true,
              mul_one, mul_neg_one] at htk ⊢ <;> linarith
          · intro j _ hjk
            have hne : k ≠ j.1 := fun h ↦ hjk (Subtype.ext h.symm)
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
          · simp
        · rw [hx_out k hk, Finset.sum_eq_zero]
          intro j _
          have hne : k ≠ j.1 := fun h ↦ hk (h ▸ j.2)
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hne, mul_zero]
      refine ⟨x, ?_, rfl⟩
      rw [← hx_comb]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ abs_nonneg _) hw_sum fun j _ ↦
        subset_convexHull ℝ _ ⟨j, rfl⟩
    rw [Set.Subset.antisymm hface_sub hexp_sub]
    exact ContinuousLinearMap.toExposed.isExposed
  · rw [Finset.not_nonempty_iff_eq_empty] at hI
    subst hI
    have hemp : A.mulVec '' convexHull ℝ
        (Set.range fun j : (∅ : Finset (Fin n)) ↦
          (if σ j then (1 : ℝ) else -1) • Pi.single j.1 (1 : ℝ)) = ∅ := by
      simp [Set.range_eq_empty]
    rw [hemp]
    exact isExposed_empty

private lemma abs_add_sub_abs_eq_realSign_mul {a b : ℝ} (hab : |b| ≤ |a|) :
    |a + b| - |a| = realSign a * b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha] at hab
    have h1 : a + b ≤ 0 := by linarith [(abs_le.mp hab).2]
    rw [abs_of_nonpos h1, abs_of_neg ha, realSign_of_neg ha]
    ring
  · have hb0 : b = 0 := abs_nonpos_iff.mp (by simpa using hab)
    simp [hb0]
  · rw [abs_of_pos ha] at hab
    have h1 : 0 ≤ a + b := by linarith [(abs_le.mp hab).1]
    rw [abs_of_nonneg h1, abs_of_pos ha, realSign_of_pos ha]
    ring

/-- Unique $\ell_1$ recovery depends only on the sign pattern (and support) of $x_0$
(`vdBergFriedlander09.tex:263–265`). -/
theorem uniqueL1Recovery_iff_of_sameSignPattern {A : Matrix (Fin m) (Fin n) ℝ}
    {x₀ x₀' : Fin n → ℝ} (hsign : SameSignPattern x₀ x₀') :
    UniqueL1Recovery A x₀ ↔ UniqueL1Recovery A x₀' := by
  suffices ∀ {u v : Fin n → ℝ}, SameSignPattern u v → UniqueL1Recovery A u →
      UniqueL1Recovery A v by
    exact ⟨this hsign, this hsign.symm⟩
  intro u v huv hu
  rw [uniqueL1Recovery_iff_ker] at hu ⊢
  intro z hz hzne
  by_contra hle
  push Not at hle
  let f : Fin n → ℝ := fun k ↦ |z k| / |u k| + |z k| / |v k|
  have hf_nonneg : ∀ k : Fin n, 0 ≤ f k := fun k ↦ by dsimp [f]; positivity
  let B : ℝ := 1 + ∑ k : Fin n, f k
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ hf_nonneg k)]
  let t : ℝ := 1 / B
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := div_le_one_of_le₀ hB_pos (by positivity)
  have htz_u : ∀ j ∈ vecSupport u, |t * z j| ≤ |u j| := by
    intro j hj
    rw [mem_vecSupport_iff] at hj
    have huj : 0 < |u j| := abs_pos.mpr hj
    have hterm : |z j| / |u j| ≤ B := by
      have h1 : |z j| / |u j| ≤ f j :=
        le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (abs_nonneg _))
      have h2 : f j ≤ ∑ k : Fin n, f k :=
        Finset.single_le_sum (fun k _ ↦ hf_nonneg k) (Finset.mem_univ j)
      dsimp [B]; linarith
    rw [abs_mul, abs_of_pos ht_pos]
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ huj).mp hterm
  have htz_v : ∀ j ∈ vecSupport v, |t * z j| ≤ |v j| := by
    intro j hj
    rw [mem_vecSupport_iff] at hj
    have hvj : 0 < |v j| := abs_pos.mpr hj
    have hterm : |z j| / |v j| ≤ B := by
      have h1 : |z j| / |v j| ≤ f j :=
        le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (abs_nonneg _))
      have h2 : f j ≤ ∑ k : Fin n, f k :=
        Finset.single_le_sum (fun k _ ↦ hf_nonneg k) (Finset.mem_univ j)
      dsimp [B]; linarith
    rw [abs_mul, abs_of_pos ht_pos]
    dsimp [t]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ hvj).mp hterm
  have hdiff_eq : ‖WithLp.toLp 1 (u + t • z)‖ - ‖WithLp.toLp 1 u‖ =
      ‖WithLp.toLp 1 (v + t • z)‖ - ‖WithLp.toLp 1 v‖ := by
    simp only [← l1Seminorm_apply, l1Seminorm_eq_sum_abs, ← Finset.sum_sub_distrib,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ vecSupport u
    · have hjv : j ∈ vecSupport v := huv.vecSupport_eq ▸ hj
      rw [abs_add_sub_abs_eq_realSign_mul (htz_u j hj),
        abs_add_sub_abs_eq_realSign_mul (htz_v j hjv), (sameSignPattern_def u v).mp huv j]
    · have hjv : j ∉ vecSupport v := huv.vecSupport_eq ▸ hj
      rw [notMem_vecSupport_iff] at hj hjv
      simp [hj, hjv]
  have hconv : ‖WithLp.toLp 1 (v + t • z)‖ ≤ ‖WithLp.toLp 1 v‖ := by
    have hsplit : v + t • z = (1 - t) • v + t • (v + z) := by
      ext j; simp [Pi.add_apply, Pi.smul_apply]; ring
    simp only [← l1Seminorm_apply] at hle ⊢
    rw [hsplit]
    calc
      l1Seminorm ((1 - t) • v + t • (v + z))
        ≤ l1Seminorm ((1 - t) • v) + l1Seminorm (t • (v + z)) := map_add_le_add _ _ _
      _ = (1 - t) * l1Seminorm v + t * l1Seminorm (v + z) := by
          rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht_le_one), abs_of_pos ht_pos]
      _ ≤ (1 - t) * l1Seminorm v + t * l1Seminorm v := by
          linarith [mul_le_mul_of_nonneg_left hle ht_pos.le]
      _ = l1Seminorm v := by ring
  have hu_le : ‖WithLp.toLp 1 (u + t • z)‖ ≤ ‖WithLp.toLp 1 u‖ := by linarith
  have htz_ker : t • z ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, map_smul, LinearMap.mem_ker.mp hz, smul_zero]
  exact (hu (t • z) htz_ker (smul_ne_zero ht_pos.ne' hzne)).not_ge hu_le

/-- Negation symmetry of recoverable sign patterns (`vdBergFriedlander09.tex:278–286`, `994`):
$\sigma \in \mathcal{F}_{\mathcal{I}}(A\mathcal{C})$ if and only if
$-\sigma \in \mathcal{F}_{\mathcal{I}}(A\mathcal{C})$. -/
theorem neg_mem_recoverableSignPatterns_iff (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n)) (σ : I → Bool) :
    (fun j ↦ !σ j) ∈ recoverableSignPatterns A I ↔ σ ∈ recoverableSignPatterns A I := by
  simp only [mem_recoverableSignPatterns_iff, signPatternVec_neg_pattern, uniqueL1Recovery_iff_ker]
  constructor
  · intro h z hz hzne
    have hneg_ker : -z ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, map_neg, LinearMap.mem_ker.mp hz, neg_zero]
    have hlt := h (-z) hneg_ker (neg_ne_zero.mpr hzne)
    have h1 : ‖WithLp.toLp 1 (-signPatternVec I σ)‖ = ‖WithLp.toLp 1 (signPatternVec I σ)‖ := by
      rw [← l1Seminorm_apply, map_neg_eq_map, l1Seminorm_apply]
    have h2 : ‖WithLp.toLp 1 (-signPatternVec I σ + -z)‖ =
        ‖WithLp.toLp 1 (signPatternVec I σ + z)‖ := by
      have : -signPatternVec I σ + -z = -(signPatternVec I σ + z) := by ext j; simp; ring
      rw [this, ← l1Seminorm_apply, map_neg_eq_map, l1Seminorm_apply]
    linarith
  · intro h z hz hzne
    have hneg_ker : -z ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, map_neg, LinearMap.mem_ker.mp hz, neg_zero]
    have hlt := h (-z) hneg_ker (neg_ne_zero.mpr hzne)
    have h1 : ‖WithLp.toLp 1 (-signPatternVec I σ)‖ = ‖WithLp.toLp 1 (signPatternVec I σ)‖ := by
      rw [← l1Seminorm_apply, map_neg_eq_map, l1Seminorm_apply]
    have h2 : ‖WithLp.toLp 1 (-signPatternVec I σ + z)‖ =
        ‖WithLp.toLp 1 (signPatternVec I σ + -z)‖ := by
      have : -signPatternVec I σ + z = -(signPatternVec I σ + -z) := by ext j; simp; ring
      rw [this, ← l1Seminorm_apply, map_neg_eq_map, l1Seminorm_apply]
    linarith

/-- On any nonempty support $\mathcal{I}$, $\mathcal{F}_{\mathcal{I}}(A\mathcal{C})$ is
partitioned into antipodal pairs $\{\sigma, -\sigma\}$ and therefore has even cardinality. -/
theorem even_card_recoverableSignPatterns (A : Matrix (Fin m) (Fin n) ℝ)
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    Even (recoverableSignPatterns A I).card := by
  classical
  obtain ⟨j₀, hj₀⟩ := hI
  let f : (I → Bool) → (I → Bool) := fun σ j ↦ !σ j
  let S₀ := (recoverableSignPatterns A I).filter fun σ ↦ σ ⟨j₀, hj₀⟩ = true
  let S₁ := S₀.image f
  have hS_disj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    rw [Finset.mem_filter] at hx₀
    rw [Finset.mem_image] at hx₁
    obtain ⟨y, hy, rfl⟩ := hx₁
    rw [Finset.mem_filter] at hy
    simp [f, hy.2] at hx₀
  have hS_union : S₀ ∪ S₁ = recoverableSignPatterns A I := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, S₀, S₁]
    constructor
    · rintro (⟨hσ, _⟩ | ⟨τ, ⟨hτ, _⟩, rfl⟩)
      · exact hσ
      · exact (neg_mem_recoverableSignPatterns_iff A I τ).mpr hτ
    · intro hσ
      cases h0 : σ ⟨j₀, hj₀⟩
      · refine Or.inr ⟨f σ, ⟨(neg_mem_recoverableSignPatterns_iff A I σ).mpr hσ, ?_⟩, ?_⟩
        · simp [f, h0]
        · ext j; simp [f]
      · exact Or.inl ⟨hσ, by simp⟩
  have hcard_eq : S₁.card = S₀.card := by
    refine Finset.card_image_of_injective _ fun x y hxy ↦ ?_
    have := congr_arg f hxy
    simpa [show ∀ z, f (f z) = z from fun z ↦ by ext j; simp [f]] using this
  rw [← hS_union, Finset.card_union_of_disjoint hS_disj, hcard_eq, ← two_mul]
  exact even_two_mul _

/-- **Theorem 2.1** (Donoho and Elad [11], Gribonval and Nielsen [19];
`\label{Thm:NullSpaceL1}`, `vdBergFriedlander09.tex:302–314`):
All $x_0 \in \mathbb{R}^n$ with $\mathrm{Supp}(x_0) \subseteq \mathcal{I}$ can be uniquely recovered
from $b = Ax_0$ using basis pursuit `\eqref{Eq:L1}` if and only if for all
$z \in \mathrm{Ker}(A) \setminus \{0\}$,
$$\sum_{j \in \mathcal{I}} |z_j| < \sum_{j \notin \mathcal{I}} |z_j|.$$ -/
theorem uniformL1RecoveryOn_iff_nullSpace (A : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin n)) :
    UniformL1RecoveryOn A I ↔
      ∀ z ∈ LinearMap.ker A.mulVecLin, z ≠ 0 →
        ∑ j ∈ I, |z j| < ∑ j ∈ Iᶜ, |z j| := by
  rw [uniformL1RecoveryOn_def]
  constructor
  · intro hunif z hz hzne
    let x₀ : Fin n → ℝ := fun j ↦ if j ∈ I then z j else 0
    have hx₀_supp : vecSupport x₀ ⊆ I := by
      intro j hj
      rw [mem_vecSupport_iff] at hj
      by_contra hnot
      exact hj (by simp [x₀, hnot])
    have hrec := hunif x₀ hx₀_supp
    rw [uniqueL1Recovery_iff_ker] at hrec
    have hneg_ker : -z ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, map_neg, LinearMap.mem_ker.mp hz, neg_zero]
    have hlt := hrec (-z) hneg_ker (neg_ne_zero.mpr hzne)
    simp only [← l1Seminorm_apply, l1Seminorm_eq_sum_abs] at hlt
    have hlhs : ∑ j : Fin n, |x₀ j| = ∑ j ∈ I, |z j| := by
      rw [← Finset.sum_add_sum_compl I]
      have h1 : ∑ j ∈ I, |x₀ j| = ∑ j ∈ I, |z j| :=
        Finset.sum_congr rfl fun j hj ↦ by simp [x₀, hj]
      have h2 : ∑ j ∈ Iᶜ, |x₀ j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [x₀, Finset.mem_compl.mp hj]
      linarith
    have hrhs : ∑ j : Fin n, |(x₀ + -z) j| = ∑ j ∈ Iᶜ, |z j| := by
      rw [← Finset.sum_add_sum_compl I]
      have h1 : ∑ j ∈ I, |(x₀ + -z) j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [x₀, hj]
      have h2 : ∑ j ∈ Iᶜ, |(x₀ + -z) j| = ∑ j ∈ Iᶜ, |z j| :=
        Finset.sum_congr rfl fun j hj ↦ by simp [x₀, Finset.mem_compl.mp hj]
      linarith
    linarith
  · intro hns x₀ hx₀_supp
    rw [uniqueL1Recovery_iff_ker]
    intro z hz hzne
    simp only [← l1Seminorm_apply, l1Seminorm_eq_sum_abs]
    have hlt := hns z hz hzne
    have hI : ∑ j ∈ I, |x₀ j| - ∑ j ∈ I, |z j| ≤ ∑ j ∈ I, |(x₀ + z) j| := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have htri := abs_add_le (x₀ j + z j) (-z j)
      have hsimp : x₀ j + z j + -z j = x₀ j := by ring
      rw [hsimp, abs_neg] at htri
      dsimp
      linarith
    have hIc_x₀ : ∑ j ∈ Iᶜ, |x₀ j| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : j ∉ vecSupport x₀ := fun hmem ↦ Finset.mem_compl.mp hj (hx₀_supp hmem)
      simp [notMem_vecSupport_iff.mp hnot]
    have hIc_xz : ∑ j ∈ Iᶜ, |(x₀ + z) j| = ∑ j ∈ Iᶜ, |z j| := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hnot : j ∉ vecSupport x₀ := fun hmem ↦ Finset.mem_compl.mp hj (hx₀_supp hmem)
      simp [notMem_vecSupport_iff.mp hnot]
    have hx₀_sum : ∑ j : Fin n, |x₀ j| = ∑ j ∈ I, |x₀ j| := by
      rw [← Finset.sum_add_sum_compl I, hIc_x₀, add_zero]
    have hxz_sum : ∑ j : Fin n, |(x₀ + z) j| = ∑ j ∈ I, |(x₀ + z) j| + ∑ j ∈ Iᶜ, |z j| := by
      rw [← Finset.sum_add_sum_compl I, hIc_xz]
    linarith

lemma l1RecoveryProb_eq_one_of_uniformL1RecoveryOn {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)} (h : UniformL1RecoveryOn A I) : l1RecoveryProb A I = 1 := by
  have hall : recoverableSignPatterns A I = Finset.univ := by
    ext σ
    simp only [mem_recoverableSignPatterns_iff, Finset.mem_univ, iff_true]
    exact (uniformL1RecoveryOn_def A I).mp h (signPatternVec I σ) (by simp)
  have hcard : (Finset.univ : Finset (I → Bool)).card = 2 ^ I.card := by
    simp [Fintype.card_pi]
  rw [l1RecoveryProb_def, hall, hcard]
  push_cast
  exact div_self (by positivity)

/-- Decomposition of the unconditional sparsity-$s$ recovery rate $P_{\ell_1}(A, s)$ as the
average of $P_{\ell_1}(A, \mathcal{I})$ over all $\binom{n}{s}$ supports of cardinality $s$
(`vdBergFriedlander09.tex:272–278`). -/
theorem l1RecoveryProbCard_eq_avg (A : Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    l1RecoveryProbCard A s =
      (∑ I : {I : Finset (Fin n) // I.card = s}, l1RecoveryProb A I.1) /
        (Nat.choose n s : ℝ) := by
  rw [l1RecoveryProbCard_def]
  have hcard_sigma : (recoverableSizeSPatterns A s).card =
      ∑ I : {I : Finset (Fin n) // I.card = s}, (recoverableSignPatterns A I.1).card := by
    classical
    have heq : recoverableSizeSPatterns A s =
        Finset.univ.sigma fun I : {I : Finset (Fin n) // I.card = s} ↦
          recoverableSignPatterns A I.1 := by
      ext ⟨I, σ⟩
      simp
    rw [heq, Finset.card_sigma]
  rw [hcard_sigma, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_div :
      (∑ I : {I : Finset (Fin n) // I.card = s}, ((recoverableSignPatterns A I.1).card : ℝ)) /
        (2 ^ s : ℝ) =
      ∑ I : {I : Finset (Fin n) // I.card = s}, l1RecoveryProb A I.1 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [l1RecoveryProb_def, I.2]
  rw [← hsum_div, div_div, mul_comm]

end L1GeometryAndNullSpace

section L1OptimalityKKT

variable {m n : ℕ}

/-- Weak duality between `\eqref{Eq:L1}` and `\eqref{Eq:L1Dual}`: for any $x$ and dual feasible $y$
with $\|A^T y\|_\infty \le 1$, we have $(Ax)^T y \le \|x\|_1$ (`vdBergFriedlander09.tex:226`). -/
theorem dotProduct_le_norm_toLp_one_of_isL1DualFeasible {A : Matrix (Fin m) (Fin n) ℝ}
    {x : Fin n → ℝ} {y : Fin m → ℝ} (hy : IsL1DualFeasible A y) :
    A.mulVec x ⬝ᵥ y ≤ ‖WithLp.toLp 1 x‖ := by
  rw [isL1DualFeasible_def] at hy
  have h1 : A.mulVec x ⬝ᵥ y = x ⬝ᵥ Aᵀ.mulVec y := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, dotProduct, ← l1Seminorm_apply, l1Seminorm_eq_sum_abs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    x j * Aᵀ.mulVec y j ≤ |x j * Aᵀ.mulVec y j| := le_abs_self _
    _ = |x j| * |Aᵀ.mulVec y j| := abs_mul _ _
    _ ≤ |x j| * 1 := mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
    _ = |x j| := mul_one _

lemma isL1KKTDual_iff_mem_l1Subdiff {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : Fin n → ℝ} {y : Fin m → ℝ} :
    IsL1KKTDual A xStar y ↔ ∀ j : Fin n, Aᵀ.mulVec y j ∈ l1Subdiff (xStar j) := by
  simp only [isL1KKTDual_def, mem_l1Subdiff_iff, mem_vecSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩ j
    by_cases hj : xStar j ≠ 0
    · exact ⟨fun _ ↦ h1 j hj, by rw [h1 j hj]; exact abs_realSign_le_one _⟩
    · exact ⟨fun h ↦ (hj h).elim, h2 j hj⟩
  · intro h
    exact ⟨fun j hj ↦ (h j).1 hj, fun j hj ↦ (h j).2⟩

lemma IsL1KKTDual.isL1DualFeasible {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsL1KKTDual A xStar y) : IsL1DualFeasible A y :=
  (isL1DualFeasible_def A y).mpr fun j ↦
    (mem_l1Subdiff_iff.mp (isL1KKTDual_iff_mem_l1Subdiff.mp h j)).2

lemma IsL1KKTDual.dotProduct_eq_norm_toLp_one {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : Fin n → ℝ} {y : Fin m → ℝ}
    (h : IsL1KKTDual A xStar y) :
    A.mulVec xStar ⬝ᵥ y = ‖WithLp.toLp 1 xStar‖ := by
  rw [isL1KKTDual_def] at h
  have h1 : A.mulVec xStar ⬝ᵥ y = xStar ⬝ᵥ Aᵀ.mulVec y := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, dotProduct, ← l1Seminorm_apply, l1Seminorm_eq_sum_abs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ vecSupport xStar
  · rw [h.1 j hj, mul_comm, realSign_mul_self]
  · rw [notMem_vecSupport_iff] at hj
    simp [hj]

private lemma exists_matrix_factor_of_ker_le {A : Matrix (Fin m) (Fin n) ℝ}
    (g : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hker : ∀ z : Fin n → ℝ, A.mulVec z = 0 → g z = 0) :
    ∃ y : Fin m → ℝ, ∀ x : Fin n → ℝ, g x = A.mulVec x ⬝ᵥ y := by
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) := A.mulVecLin
  have hle : LinearMap.ker L ≤ LinearMap.ker g := fun z hz ↦ hker z hz
  let fRange : LinearMap.range L →ₗ[ℝ] ℝ :=
    (LinearMap.ker L).liftQ g hle ∘ₗ (L.quotKerEquivRange).symm.toLinearMap
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let hFull : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    fRange ∘ₗ (LinearMap.range L).projectionOnto C hC
  let y : Fin m → ℝ := fun i ↦ hFull (Pi.single i 1)
  refine ⟨y, fun x ↦ ?_⟩
  have hgx : g x = hFull (A.mulVec x) := by
    have hproj : (LinearMap.range L).projectionOnto C hC (L x) =
        ⟨L x, LinearMap.mem_range_self L x⟩ :=
      Submodule.projectionOnto_apply_left hC ⟨L x, LinearMap.mem_range_self L x⟩
    have h1 : hFull (A.mulVec x) = fRange ((LinearMap.range L).projectionOnto C hC (L x)) := rfl
    rw [h1, hproj]
    dsimp [fRange]
    have hq : L.quotKerEquivRange.symm ⟨L x, LinearMap.mem_range_self L x⟩ =
        Submodule.Quotient.mk x := by
      apply L.quotKerEquivRange.injective
      simp
    rw [hq, Submodule.liftQ_apply]
  rw [hgx]
  have hsum : A.mulVec x = ∑ i : Fin m, A.mulVec x i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum]
  rw [map_sum]
  simp [dotProduct, y, smul_eq_mul]

/-- **Necessary and sufficient KKT conditions for $\ell_1$ recovery** (`\label{Eq:KKTNSC}`,
`vdBergFriedlander09.tex:345–349`):
$x^*$ is an optimal solution of the basis pursuit problem `\eqref{Eq:L1}` if and only if
$Ax^* = b$ and there exists $y \in \mathbb{R}^m$ satisfying `IsL1KKTDual A xStar y`. -/
theorem isL1Minimizer_iff_exists_kktDual (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (xStar : Fin n → ℝ) :
    IsL1Minimizer A b xStar ↔
      A.mulVec xStar = b ∧ ∃ y : Fin m → ℝ, IsL1KKTDual A xStar y := by
  rw [isL1Minimizer_def]
  constructor
  · rintro ⟨hAx, hmin⟩
    refine ⟨hAx, ?_⟩
    let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker A.mulVecLin
    by_cases hxK : xStar ∈ K
    · have hb0 : b = 0 := by rw [← hAx]; exact hxK
      have hx0 : ‖WithLp.toLp 1 xStar‖ ≤ 0 := by
        simpa [hb0] using hmin 0 (by simp [hb0])
      have hzero : xStar = 0 :=
        isDefinite_l1Seminorm.eq_zero_iff.mp
          (by rw [l1Seminorm_apply]; exact le_antisymm hx0 (norm_nonneg _))
      refine ⟨0, ?_⟩
      subst hzero
      rw [isL1KKTDual_def]
      simp
    · let p0 : (Fin n → ℝ) →ₗ.[ℝ] ℝ := ⟨K, 0⟩
      let p : (Fin n → ℝ) →ₗ.[ℝ] ℝ :=
        p0.supSpanSingleton xStar ‖WithLp.toLp 1 xStar‖ hxK
      have hp_le : ∀ u : p.domain, p u ≤ l1Seminorm (u : Fin n → ℝ) := by
        rintro ⟨u, hu⟩
        have hu' : u ∈ K ⊔ Submodule.span ℝ {xStar} := hu
        rcases Submodule.mem_sup.mp hu' with ⟨z, hz, w, hw, rfl⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        rw [LinearPMap.supSpanSingleton_apply_mk p0 xStar ‖WithLp.toLp 1 xStar‖ hxK z hz c]
        change (0 : K →ₗ[ℝ] ℝ) ⟨z, hz⟩ + c * ‖WithLp.toLp 1 xStar‖ ≤ l1Seminorm (z + c • xStar)
        rw [LinearMap.zero_apply, zero_add]
        rcases le_or_gt c 0 with hc | hc
        · exact (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)).trans (apply_nonneg _ _)
        · have hcinv : A.mulVec (xStar + c⁻¹ • z) = b := by
            have hzA : A.mulVec z = 0 := hz
            rw [Matrix.mulVec_add, hAx, Matrix.mulVec_smul, hzA, smul_zero, add_zero]
          have hle := hmin (xStar + c⁻¹ • z) hcinv
          have h1 : l1Seminorm (z + c • xStar) = c * ‖WithLp.toLp 1 (xStar + c⁻¹ • z)‖ := by
            have hsmul : c • (xStar + c⁻¹ • z) = z + c • xStar := by
              rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_comm]
            rw [← hsmul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc, l1Seminorm_apply]
          linarith [mul_le_mul_of_nonneg_left hle hc.le]
      obtain ⟨g, hg_ext, hg_le⟩ :=
        exists_extension_of_le_sublinear p l1Seminorm
          (fun c hc x ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc])
          (map_add_le_add l1Seminorm) hp_le
      have hg_ker : ∀ z : Fin n → ℝ, A.mulVec z = 0 → g z = 0 := by
        intro z hz
        have hmem : z ∈ p.domain := Submodule.mem_sup_left hz
        rw [hg_ext ⟨z, hmem⟩]
        exact LinearPMap.supSpanSingleton_apply_mk_of_mem p0 ‖WithLp.toLp 1 xStar‖ hxK hz
      have hg_xStar : g xStar = ‖WithLp.toLp 1 xStar‖ := by
        have h01 : (0 : Fin n → ℝ) + (1 : ℝ) • xStar = xStar := by simp
        have hmem : (0 : Fin n → ℝ) + (1 : ℝ) • xStar ∈ p.domain :=
          Submodule.add_mem_sup K.zero_mem
            (Submodule.smul_mem _ (1 : ℝ) (Submodule.mem_span_singleton_self xStar))
        have h1 := hg_ext ⟨(0 : Fin n → ℝ) + (1 : ℝ) • xStar, hmem⟩
        have h2 := LinearPMap.supSpanSingleton_apply_mk p0 xStar
          ‖WithLp.toLp 1 xStar‖ hxK (0 : Fin n → ℝ) K.zero_mem 1
        simpa [p0, h01] using h1.trans h2
      obtain ⟨y, hy⟩ := exists_matrix_factor_of_ker_le g hg_ker
      have hy_bound : ∀ j : Fin n, |Aᵀ.mulVec y j| ≤ 1 := by
        intro j
        have hgj : g (Pi.single j 1) = Aᵀ.mulVec y j := by
          rw [hy (Pi.single j 1)]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [abs_le]
        constructor
        · have hneg := hg_le (-Pi.single j 1)
          rw [map_neg, hgj, map_neg_eq_map, l1Seminorm_apply, norm_toLp_one_single_one] at hneg
          linarith
        · have hpos := hg_le (Pi.single j 1)
          rw [hgj, l1Seminorm_apply, norm_toLp_one_single_one] at hpos
          exact hpos
      refine ⟨y, (isL1KKTDual_def A xStar y).mpr ⟨?_, fun j _ ↦ hy_bound j⟩⟩
      intro j hj
      have hsum_eq : ∑ k : Fin n, xStar k * Aᵀ.mulVec y k = ∑ k : Fin n, |xStar k| := by
        have h1 : A.mulVec xStar ⬝ᵥ y = xStar ⬝ᵥ Aᵀ.mulVec y := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [← dotProduct, ← h1, ← hy xStar, hg_xStar, ← l1Seminorm_apply, l1Seminorm_eq_sum_abs]
      have hterm_le : ∀ k : Fin n, xStar k * Aᵀ.mulVec y k ≤ |xStar k| := fun k ↦
        (le_abs_self _).trans <| by
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hy_bound k)
      have hterm_eq : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          xStar k * Aᵀ.mulVec y k = |xStar k| :=
        (Finset.sum_eq_sum_iff_of_le fun k _ ↦ hterm_le k).mp hsum_eq
      have hjeq := hterm_eq j (Finset.mem_univ j)
      rw [mem_vecSupport_iff] at hj
      rw [← realSign_mul_self (xStar j)] at hjeq
      have hmul_eq : xStar j * (Aᵀ.mulVec y j * realSign (xStar j)) =
          xStar j * (realSign (xStar j) * realSign (xStar j)) := by
        calc
          xStar j * (Aᵀ.mulVec y j * realSign (xStar j)) =
              (xStar j * Aᵀ.mulVec y j) * realSign (xStar j) := by ring
          _ = (realSign (xStar j) * xStar j) * realSign (xStar j) := by rw [hjeq]
          _ = xStar j * (realSign (xStar j) * realSign (xStar j)) := by ring
      have hsq : realSign (xStar j) * realSign (xStar j) = 1 := by
        rw [← sq, ← sq_abs, abs_realSign_eq_one hj, one_pow]
      have hcancel := mul_left_cancel₀ hj hmul_eq
      rw [hsq] at hcancel
      calc
        Aᵀ.mulVec y j = (Aᵀ.mulVec y j * realSign (xStar j)) * realSign (xStar j) := by
          rw [mul_assoc, hsq, mul_one]
        _ = 1 * realSign (xStar j) := by rw [hcancel]
        _ = realSign (xStar j) := one_mul _
  · rintro ⟨hAx, y, hy⟩
    refine ⟨hAx, fun x hx ↦ ?_⟩
    calc
      ‖WithLp.toLp 1 xStar‖ = A.mulVec xStar ⬝ᵥ y := hy.dotProduct_eq_norm_toLp_one.symm
      _ = A.mulVec x ⬝ᵥ y := by rw [hAx, hx]
      _ ≤ ‖WithLp.toLp 1 x‖ := dotProduct_le_norm_toLp_one_of_isL1DualFeasible hy.isL1DualFeasible

/-- **Fuchs' sufficient conditions for unique $\ell_1$ recovery**
(`vdBergFriedlander09.tex:349–352`):
If there exists $y \in \mathbb{R}^m$ such that $(A^T y)_j = \mathrm{sign}(x^*_j)$ for all
$j \in \mathrm{Supp}(x^*)$ and $|(A^T y)_j| < 1$ for all $j \notin \mathrm{Supp}(x^*)$, and the
columns of $A$ on $\mathrm{Supp}(x^*)$ are linearly independent, then $x^*$ is the unique
solution of `\eqref{Eq:L1}`. -/
theorem uniqueL1Recovery_of_strictDualCertificate {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : Fin n → ℝ} {y : Fin m → ℝ}
    (hOn : ∀ j ∈ vecSupport xStar, Aᵀ.mulVec y j = realSign (xStar j))
    (hOff : ∀ j ∉ vecSupport xStar, |Aᵀ.mulVec y j| < 1)
    (hLI : LinearIndependent ℝ (fun j : vecSupport xStar ↦ A.col j.1)) :
    UniqueL1Recovery A xStar := by
  have hkkt : IsL1KKTDual A xStar y :=
    (isL1KKTDual_def A xStar y).mpr ⟨hOn, fun j hj ↦ (hOff j hj).le⟩
  rw [uniqueL1Recovery_def]
  intro x hx hne
  have hle : ‖WithLp.toLp 1 xStar‖ ≤ ‖WithLp.toLp 1 x‖ := by
    calc
      ‖WithLp.toLp 1 xStar‖ = A.mulVec xStar ⬝ᵥ y := hkkt.dotProduct_eq_norm_toLp_one.symm
      _ = A.mulVec x ⬝ᵥ y := by rw [hx]
      _ ≤ ‖WithLp.toLp 1 x‖ :=
          dotProduct_le_norm_toLp_one_of_isL1DualFeasible hkkt.isL1DualFeasible
  refine lt_of_le_of_ne hle fun heq ↦ hne ?_
  have hsum_eq : ∑ j : Fin n, x j * Aᵀ.mulVec y j = ∑ j : Fin n, |x j| := by
    have h1 : x ⬝ᵥ Aᵀ.mulVec y = A.mulVec x ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [← dotProduct, h1, hx, hkkt.dotProduct_eq_norm_toLp_one, heq, ← l1Seminorm_apply,
      l1Seminorm_eq_sum_abs]
  have hterm_le : ∀ j : Fin n, x j * Aᵀ.mulVec y j ≤ |x j| := fun j ↦
    (le_abs_self _).trans <| by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        ((isL1DualFeasible_def A y).mp hkkt.isL1DualFeasible j)
  have hterm_eq : ∀ j ∈ (Finset.univ : Finset (Fin n)), x j * Aᵀ.mulVec y j = |x j| :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq
  have hx_off : ∀ j ∉ vecSupport xStar, x j = 0 := by
    intro j hj
    by_contra hxj
    have hpos : 0 < |x j| := abs_pos.mpr hxj
    have hlt : x j * Aᵀ.mulVec y j < |x j| :=
      (le_abs_self _).trans_lt <| by
        rw [abs_mul]
        exact mul_lt_of_lt_one_right hpos (hOff j hj)
    exact hlt.ne (hterm_eq j (Finset.mem_univ j))
  have hsum_col : ∑ j : vecSupport xStar, (x j.1 - xStar j.1) • A.col j.1 = 0 := by
    ext i
    have hdiff : A.mulVec (x - xStar) = 0 := by
      rw [Matrix.mulVec_sub, hx, sub_self]
    have hi := congr_fun hdiff i
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply] at hi
    have hi' : ∑ j : Fin n, (x j - xStar j) * A i j = 0 := by
      simpa [mul_comm] using hi
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
    rw [Finset.sum_coe_sort (vecSupport xStar) (fun j ↦ (x j - xStar j) * A i j), ← hi']
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [hx_off j hj, notMem_vecSupport_iff.mp hj, sub_self, zero_mul]
  have hall := (Fintype.linearIndependent_iff.mp hLI) (fun j ↦ x j.1 - xStar j.1) hsum_col
  ext j
  by_cases hj : j ∈ vecSupport xStar
  · exact sub_eq_zero.mp (hall ⟨j, hj⟩)
  · rw [hx_off j hj, notMem_vecSupport_iff.mp hj]

/-- **Repaired signed general-position KKT uniqueness (`vdBergFriedlander09.tex:352–357`)**:
when $A \in \mathbb{R}^{m \times n}$ satisfies `SignedGeneralLinearPosition A`, $x_0$ is uniquely
recovered from $b = Ax_0$ by basis pursuit `\eqref{Eq:L1}` if and only if there exists a KKT
dual multiplier $y \in \mathbb{R}^m$ satisfying `IsL1KKTDual A x₀ y`. -/
theorem uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition
    {A : Matrix (Fin m) (Fin n) ℝ} (hsgp : SignedGeneralLinearPosition A) (x₀ : Fin n → ℝ) :
    UniqueL1Recovery A x₀ ↔ ∃ y : Fin m → ℝ, IsL1KKTDual A x₀ y := by
  rw [signedGeneralLinearPosition_def] at hsgp
  constructor
  · intro huniq
    exact ((isL1Minimizer_iff_exists_kktDual A (A.mulVec x₀) x₀).mp huniq.isL1Minimizer).2
  · rintro ⟨y, hkkt⟩
    rw [uniqueL1Recovery_def]
    intro x hx hne
    have hle : ‖WithLp.toLp 1 x₀‖ ≤ ‖WithLp.toLp 1 x‖ := by
      calc
        ‖WithLp.toLp 1 x₀‖ = A.mulVec x₀ ⬝ᵥ y := hkkt.dotProduct_eq_norm_toLp_one.symm
        _ = A.mulVec x ⬝ᵥ y := by rw [hx]
        _ ≤ ‖WithLp.toLp 1 x‖ :=
            dotProduct_le_norm_toLp_one_of_isL1DualFeasible hkkt.isL1DualFeasible
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hsum_eq : ∑ j : Fin n, x j * Aᵀ.mulVec y j = ∑ j : Fin n, |x j| := by
      have h1 : x ⬝ᵥ Aᵀ.mulVec y = A.mulVec x ⬝ᵥ y := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [← dotProduct, h1, hx, hkkt.dotProduct_eq_norm_toLp_one, heq, ← l1Seminorm_apply,
        l1Seminorm_eq_sum_abs]
    have hterm_le : ∀ j : Fin n, x j * Aᵀ.mulVec y j ≤ |x j| := fun j ↦
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          ((isL1DualFeasible_def A y).mp hkkt.isL1DualFeasible j)
    have hterm_eq : ∀ j ∈ (Finset.univ : Finset (Fin n)), x j * Aᵀ.mulVec y j = |x j| :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq
    let U : Finset (Fin n) := vecSupport x ∪ vecSupport x₀
    have hU_hyper : ∀ j ∈ U, |Aᵀ.mulVec y j| = 1 := by
      intro j hj
      rcases Finset.mem_union.mp hj with hxj | hx₀j
      · rw [mem_vecSupport_iff] at hxj
        have hjeq := hterm_eq j (Finset.mem_univ j)
        have habs : |x j| * |Aᵀ.mulVec y j| = |x j| * 1 := by
          calc
            |x j| * |Aᵀ.mulVec y j| = |x j * Aᵀ.mulVec y j| := (abs_mul _ _).symm
            _ = |(|x j|)| := by rw [hjeq]
            _ = |x j| * 1 := by rw [abs_abs, mul_one]
        exact mul_left_cancel₀ (abs_ne_zero.mpr hxj) habs
      · rw [(isL1KKTDual_def A x₀ y).mp hkkt |>.1 j hx₀j]
        exact abs_realSign_eq_one (mem_vecSupport_iff.mp hx₀j)
    have hU_card : U.card ≤ m := by
      by_contra hgt
      push Not at hgt
      obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
      let σ : S → Bool := fun j ↦ decide (0 < Aᵀ.mulVec y j.1)
      apply hsgp.2 S σ y hScard
      intro j
      have hj1 := hU_hyper j.1 (hSU j.2)
      have hdot : Aᵀ.mulVec y j.1 = A.col j.1 ⬝ᵥ y := by
        simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
      rw [← hdot]
      rcases abs_eq (zero_le_one : (0 : ℝ) ≤ 1) |>.mp hj1 with hpos | hneg
      · have hσ : σ j = true := decide_eq_true (by linarith)
        simp [hσ, hpos]
      · have hσ : σ j = false := decide_eq_false (by linarith)
        simp [hσ, hneg]
    have hLI : LinearIndependent ℝ (fun j : U ↦ A.col j.1) :=
      (Matrix.inGeneralLinearPosition_iff A).mp hsgp.1 U (by simpa using hU_card)
    have hsum_col : ∑ j : U, (x j.1 - x₀ j.1) • A.col j.1 = 0 := by
      ext i
      have hdiff : A.mulVec (x - x₀) = 0 := by
        rw [Matrix.mulVec_sub, hx, sub_self]
      have hi := congr_fun hdiff i
      simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply] at hi
      have hi' : ∑ j : Fin n, (x j - x₀ j) * A i j = 0 := by
        simpa [mul_comm] using hi
      rw [Finset.sum_apply, Pi.zero_apply]
      simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
      rw [Finset.sum_coe_sort U (fun j ↦ (x j - x₀ j) * A i j), ← hi']
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hnotx : x j = 0 := notMem_vecSupport_iff.mp fun hm ↦ hj (Finset.mem_union_left _ hm)
      have hnotx₀ : x₀ j = 0 := notMem_vecSupport_iff.mp fun hm ↦ hj (Finset.mem_union_right _ hm)
      simp [hnotx, hnotx₀]
    have hall := (Fintype.linearIndependent_iff.mp hLI) (fun j ↦ x j.1 - x₀ j.1) hsum_col
    ext j
    by_cases hj : j ∈ U
    · exact sub_eq_zero.mp (hall ⟨j, hj⟩)
    · have hnotx : x j = 0 := notMem_vecSupport_iff.mp fun hm ↦ hj (Finset.mem_union_left _ hm)
      have hnotx₀ : x₀ j = 0 := notMem_vecSupport_iff.mp fun hm ↦ hj (Finset.mem_union_right _ hm)
      rw [hnotx, hnotx₀]

/-- **Counterexample to unsigned general-position uniqueness (`vdBergFriedlander09.tex:352–357`)**:
the $2 \times 3$ matrix $A = \begin{bmatrix} 1 & 0 & 1/2 \\ 0 & 1 & 1/2 \end{bmatrix}$ has all
columns in general linear position (`Matrix.InGeneralLinearPosition`), yet $x_0 = (1, 1, 0)^T$
admits a KKT dual certificate $y = (1, 1)^T$ while failing unique $\ell_1$ recovery because
$x_1 = (0, 0, 2)^T$ achieves the same objective value $\|x_1\|_1 = 2 = \|x_0\|_1$. -/
theorem not_uniqueL1Recovery_of_inGeneralLinearPosition_counterexample :
    let A : Matrix (Fin 2) (Fin 3) ℝ :=
      !![1, 0, 1 / 2; 0, 1, 1 / 2]
    let x₀ : Fin 3 → ℝ := ![1, 1, 0]
    let y : Fin 2 → ℝ := ![1, 1]
    A.InGeneralLinearPosition ∧ IsL1KKTDual A x₀ y ∧ ¬UniqueL1Recovery A x₀ := by
  intro A x₀ y
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by decide)]
    intro f
    have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq]
    revert hne
    generalize f 0 = a
    generalize f 1 = b
    fin_cases a <;> fin_cases b <;> simp [A]
  · rw [isL1KKTDual_def]
    constructor
    · intro j hj
      rw [mem_vecSupport_iff] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fin_cases j <;> simp [A, x₀, y, realSign_of_pos] at hj ⊢
    · intro j hj
      rw [notMem_vecSupport_iff] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fin_cases j <;> simp [A, x₀, y] at hj ⊢
      norm_num
  · rw [uniqueL1Recovery_def]
    intro huniq
    have hlt := huniq (![0, 0, 2])
      (by ext i; fin_cases i <;> simp [A, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by intro heq; have := congr_fun heq 0; simp [x₀] at this)
    simp only [← l1Seminorm_apply, l1Seminorm_eq_sum_abs, Fin.sum_univ_three] at hlt
    norm_num [x₀] at hlt

/-- **Unconditional non-degenerate SMV witness (`vdBergFriedlander09.tex:75–365`)**:
for $A = \begin{bmatrix} 1 & 0 & 1/3 \\ 0 & 1 & 1/3 \end{bmatrix} \in \mathbb{R}^{2 \times 3}$,
$x_0 = (1, 0, 0)^T$, $x_0' = (2, 0, 0)^T$, and $y = (1, 0)^T$:
- $A$ satisfies `SignedGeneralLinearPosition A`,
- $(2 |\mathrm{Supp}(x_0)| : \mathbb{N}\infty) < \mathrm{spark}(A)$,
- $x_0$ is an $\ell_0$ minimizer (`IsL0Minimizer`) and uniquely recovered (`UniqueL0Recovery`),
- $x_0'$ shares $x_0$'s sign pattern (`SameSignPattern x₀ x₀'`, $x_0 \neq x_0'$), and
- $y$ is a KKT dual certificate (`IsL1KKTDual`) yielding `UniqueL1Recovery A x₀`. -/
theorem exists_smv_recovery_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (x₀ x₀' : Fin 3 → ℝ) (y : Fin 2 → ℝ),
      SignedGeneralLinearPosition A ∧
      ((2 * (Function.support x₀).ncard : ℕ) : ℕ∞) < A.spark ∧
      IsL0Minimizer A (A.mulVec x₀) x₀ ∧
      UniqueL0Recovery A x₀ ∧
      SameSignPattern x₀ x₀' ∧
      x₀ ≠ x₀' ∧
      IsL1KKTDual A x₀ y ∧
      UniqueL1Recovery A x₀ := by
  let A : Matrix (Fin 2) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else 1 / 3)
      else (if j = 0 then 0 else if j = 1 then 1 else 1 / 3)
  let x₀ : Fin 3 → ℝ := ![1, 0, 0]
  let x₀' : Fin 3 → ℝ := ![2, 0, 0]
  let y : Fin 2 → ℝ := ![1, 0]
  have hgp : A.InGeneralLinearPosition := by
    rw [Matrix.inGeneralLinearPosition_iff_forall_submatrix_det_ne_zero (by decide)]
    intro f
    have hne : f 0 ≠ f 1 := f.injective.ne (by decide)
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq]
    revert hne
    generalize f 0 = a
    generalize f 1 = b
    fin_cases a <;> fin_cases b <;> norm_num [A]
  have hsgp : SignedGeneralLinearPosition A := by
    rw [signedGeneralLinearPosition_def]
    refine ⟨hgp, fun S σ y' hScard hsys ↦ ?_⟩
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hScard)
    subst hSuniv
    have h0 := hsys ⟨0, Finset.mem_univ 0⟩
    have h1 := hsys ⟨1, Finset.mem_univ 1⟩
    have h2 := hsys ⟨2, Finset.mem_univ 2⟩
    have hd0 : A.col 0 ⬝ᵥ y' = y' 0 := by
      simp [A, dotProduct, Matrix.col_apply]
    have hd1 : A.col 1 ⬝ᵥ y' = y' 1 := by
      simp [A, dotProduct, Matrix.col_apply]
    have hd2 : A.col 2 ⬝ᵥ y' = (1 / 3 : ℝ) * y' 0 + (1 / 3 : ℝ) * y' 1 := by
      simp [A, dotProduct, Matrix.col_apply]
    rw [hd0] at h0
    rw [hd1] at h1
    rw [hd2] at h2
    cases hσ0 : σ ⟨0, Finset.mem_univ 0⟩ <;>
      cases hσ1 : σ ⟨1, Finset.mem_univ 1⟩ <;>
      cases hσ2 : σ ⟨2, Finset.mem_univ 2⟩ <;>
      simp [hσ0] at h0 <;> simp [hσ1] at h1 <;> simp [hσ2] at h2 <;> linarith
  have hspark_eq : A.spark = ((3 : ℕ) : ℕ∞) :=
    (spark_eq_of_generalPosition hgp (by decide)).1
  have hsupp_card : (Function.support x₀).ncard = 1 := by
    have hsupp : Function.support x₀ = {0} := by
      ext j
      fin_cases j <;> simp [x₀]
    rw [hsupp, Set.ncard_singleton]
  have hspark_lt : ((2 * (Function.support x₀).ncard : ℕ) : ℕ∞) < A.spark := by
    rw [hspark_eq, hsupp_card]
    norm_num
  have hl0_uniq : UniqueL0Recovery A x₀ := uniqueL0Recovery_of_spark hspark_lt
  have hl0_min : IsL0Minimizer A (A.mulVec x₀) x₀ := by
    rw [isL0Minimizer_def]
    refine ⟨rfl, fun x hx ↦ ?_⟩
    by_cases hxx₀ : x = x₀
    · rw [hxx₀]
    · exact ((uniqueL0Recovery_def A x₀).mp hl0_uniq x hx hxx₀).le
  have hsame : SameSignPattern x₀ x₀' := by
    rw [sameSignPattern_def]
    intro j
    fin_cases j <;> simp [x₀, x₀', realSign_of_pos, realSign_zero]
  have hne : x₀ ≠ x₀' := by
    intro heq
    have := congr_fun heq 0
    norm_num [x₀, x₀'] at this
  have hkkt : IsL1KKTDual A x₀ y := by
    rw [isL1KKTDual_def]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [mem_vecSupport_iff] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fin_cases j <;> simp [A, x₀, y, realSign_of_pos] at hj ⊢
    · rw [notMem_vecSupport_iff] at hj
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      fin_cases j <;> simp [A, x₀, y] at hj ⊢
      norm_num
  have hl1_uniq : UniqueL1Recovery A x₀ :=
    (uniqueL1Recovery_iff_exists_kktDual_of_signedGeneralPosition hsgp x₀).mpr ⟨y, hkkt⟩
  exact ⟨A, x₀, x₀', y, hsgp, hspark_lt, hl0_min, hl0_uniq, hsame, hne, hkkt, hl1_uniq⟩

end L1OptimalityKKT

end Papers.arxiv_0904_2051
