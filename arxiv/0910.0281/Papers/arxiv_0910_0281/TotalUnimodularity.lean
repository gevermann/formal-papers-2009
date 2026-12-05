module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Jochen Koenemann,
   David Pritchard, "Hypergraphic LP Relaxations for Steiner Trees", arXiv:0910.0281,
   https://arxiv.org/abs/0910.0281. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import TauCeti.Data.Finset.Laminar
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total Unimodularity, Ghouila-Houri's Theorem, and Laminar Incidence Matrices

This module proves the total unimodularity results needed for Section 3.3 and Appendix A of
Deeparnab Chakrabarty, Jochen Könemann, and David Pritchard, *"Hypergraphic LP Relaxations for
Steiner Trees"* (`arXiv:0910.0281`):

## Main results

* `Papers.«arxiv-0910.0281».exists_int_solution_of_isTotallyUnimodular`: basic solutions of
  totally unimodular integer systems are integral.
* `Papers.«arxiv-0910.0281».exists_int_opt_of_isTotallyUnimodular`: every LP in standard form with
  totally unimodular constraint matrix and integral RHS attaining its optimum has an integral
  optimal solution.
* `Papers.«arxiv-0910.0281».isTotallyUnimodular_iff_ghouilaHouri`: **Ghouila-Houri's Theorem
  (1962)** (`main.tex:1494`) characterizing totally unimodular integer matrices by $\pm 1$ row
  bicoloring.
* `Papers.«arxiv-0910.0281».laminar_with_allOnes_isTotallyUnimodular` and
  `Papers.«arxiv-0910.0281».liftingDualMatrix_isTotallyUnimodular`: **Lemma `lemma:tu`**
  (`main.tex:1481-1517`), proving total unimodularity of the lifting dual incidence matrix
  defined by `(D2')` and `(D3)`.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset Matrix

/-! ### Helper lemmas for totally unimodular matrices -/

section TUHelpers

variable {m n R : Type*} [CommRing R]

/-- Negating a totally unimodular matrix preserves total unimodularity. -/
theorem isTotallyUnimodular_neg {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (-A).IsTotallyUnimodular := by
  intro k f g hf hg
  have hsub : (-A).submatrix f g = -(A.submatrix f g) := rfl
  rw [hsub, Matrix.det_neg]
  obtain ⟨s, hs⟩ := hA k f g hf hg
  rw [← hs]
  refine ⟨(-1 : SignType) ^ k * s, ?_⟩
  have hpow : (((-1 : SignType) ^ k : SignType) : R) = (-1 : R) ^ k := by
    change SignType.castHom ((-1 : SignType) ^ k) = (-1 : R) ^ k
    rw [map_pow]
    simp
  rw [SignType.coe_mul, hpow, Fintype.card_fin]

/-- Stacking `A` and `-A` preserves total unimodularity. -/
theorem isTotallyUnimodular_fromRows_neg {A : Matrix m n R} (hA : A.IsTotallyUnimodular) :
    (Matrix.fromRows A (-A)).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  let f' : Fin k → m := fun i => Sum.elim id id (f i)
  let sgn : Fin k → R := fun i => Sum.elim (fun _ => 1) (fun _ => -1) (f i)
  have hsub : (Matrix.fromRows A (-A)).submatrix f g =
      Matrix.diagonal sgn * A.submatrix f' g := by
    ext i j
    cases hfi : f i with
    | inl r => simp [f', sgn, hfi]
    | inr r => simp [f', sgn, hfi]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  obtain ⟨s, hs⟩ := hA k f' g
  have hprod : ∏ i : Fin k, sgn i ∈ Set.range (SignType.cast : SignType → R) := by
    have : ∀ t : Finset (Fin k), ∏ i ∈ t, sgn i ∈ Set.range (SignType.cast : SignType → R) := by
      intro t
      induction t using Finset.induction with
      | empty => exact ⟨1, by simp⟩
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        obtain ⟨s₁, hs₁⟩ := ih
        have ha_sgn : sgn a ∈ Set.range (SignType.cast : SignType → R) := by
          cases hfa : f a with
          | inl _ => exact ⟨1, by simp [sgn, hfa]⟩
          | inr _ => exact ⟨-1, by simp [sgn, hfa]⟩
        obtain ⟨s₂, hs₂⟩ := ha_sgn
        exact ⟨s₂ * s₁, by rw [SignType.coe_mul, hs₂, hs₁]⟩
    exact this Finset.univ
  obtain ⟨s₁, hs₁⟩ := hprod
  exact ⟨s₁ * s, by rw [SignType.coe_mul, hs₁, hs]⟩

/-- Scaling rows by `±1` preserves total unimodularity. -/
theorem isTotallyUnimodular_of_row_signs {A : Matrix m n R} (hA : A.IsTotallyUnimodular)
    (d : m → SignType) :
    (Matrix.of fun i j => (d i : R) * A i j).IsTotallyUnimodular := by
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  have hsub : (Matrix.of fun i j => (d i : R) * A i j).submatrix f g =
      Matrix.diagonal (fun i => (d (f i) : R)) * A.submatrix f g := by
    ext i j
    simp
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]
  obtain ⟨s, hs⟩ := hA k f g
  have hprod : ∏ i : Fin k, (d (f i) : R) = ((∏ i : Fin k, d (f i) : SignType) : R) := by
    change ∏ i : Fin k, SignType.castHom (d (f i)) = SignType.castHom (∏ i : Fin k, d (f i))
    rw [map_prod]
  rw [hprod, ← hs]
  exact ⟨(∏ i : Fin k, d (f i)) * s, by simp [SignType.coe_mul]⟩

/-- Casting an integer sign into `ℤ` yields `-1`, `0`, or `1`. -/
theorem int_signType_cases {z : ℤ} (hz : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨s, rfl⟩ := hz
  cases s <;> simp

end TUHelpers

/-! ### Integrality of basic and optimal solutions of TU systems -/

section TUIntegrality

variable {m n : Type*} [Finite m] [Fintype n]

/-- Every basic solution (no nonzero kernel vector supported inside its support) of a totally
unimodular integer system `A *ᵥ x = b` is integral. -/
theorem exists_int_solution_of_isTotallyUnimodular {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular)
    {b : m → ℤ} {x : n → ℝ}
    (hAx : A.map (Int.cast : ℤ → ℝ) *ᵥ x = fun i => (b i : ℝ))
    (hmin : ∀ w : n → ℝ, (∀ j, x j = 0 → w j = 0) →
      A.map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w = 0) :
    ∃ z : n → ℤ, x = fun j => (z j : ℝ) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let S := {j : n // x j ≠ 0}
  let Aℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let M : Matrix m S ℝ := Aℝ.submatrix id Subtype.val
  have hMx : M *ᵥ (fun s : S => x s.1) = fun i => (b i : ℝ) := by
    funext i
    rw [← congrFun hAx i]
    simp only [M, Aℝ, mulVec, dotProduct, submatrix_apply, id_eq, Matrix.map_apply]
    have hsub : ∑ s : S, (A i s.1 : ℝ) * x s.1 =
        ∑ j ∈ Finset.univ.filter (fun j : n => x j ≠ 0), (A i j : ℝ) * x j :=
      (Finset.sum_subtype (Finset.univ.filter fun j : n => x j ≠ 0) (p := fun j => x j ≠ 0)
        (by simp) (fun j => (A i j : ℝ) * x j)).symm
    rw [hsub]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hMinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let w : n → ℝ := fun j => if hj : x j ≠ 0 then v ⟨j, hj⟩ else 0
    have hw0 : ∀ j, x j = 0 → w j = 0 := fun j hj => by simp [w, hj]
    have hAw : Aℝ *ᵥ w = 0 := by
      funext i
      simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      have hvi' : (M *ᵥ v) i = 0 := congrFun hv i
      simp only [Pi.zero_apply]
      rw [← hvi']
      simp only [M, Aℝ, mulVec, dotProduct, submatrix_apply, id_eq, Matrix.map_apply]
      have hsub : ∑ s : S, (A i s.1 : ℝ) * v s =
          ∑ j ∈ Finset.univ.filter (fun j : n => x j ≠ 0), (A i j : ℝ) * w j := by
        rw [Finset.sum_subtype (Finset.univ.filter fun j : n => x j ≠ 0) (p := fun j => x j ≠ 0)
          (by simp) (fun j => (A i j : ℝ) * w j)]
        refine Finset.sum_congr rfl fun s _ => by simp [w, s.2]
      rw [hsub]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
      simp [w, hj]
    have hw : w = 0 := hmin w hw0 hAw
    funext s
    have := congrFun hw s.1
    simpa [w, s.2] using this
  have hrank : Mᵀ.rank = Fintype.card S := by
    rw [Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hMinj,
      Module.finrank_pi]
  have hspan_top : Submodule.span ℝ (Set.range (fun i : m => M i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrange :
        LinearMap.range Mᵀ.mulVecLin = Submodule.span ℝ (Set.range (fun i : m => M i)) := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
        Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext s
        simp [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      · rintro ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        funext s
        simp [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [← hrange]
    change Mᵀ.rank = Module.finrank ℝ (S → ℝ)
    rw [hrank, Module.finrank_pi]
  obtain ⟨t, ht_sub, hspan_t, hlin_t⟩ := exists_linearIndependent ℝ (Set.range (fun i : m => M i))
  rw [hspan_top] at hspan_t
  let B : Module.Basis t ℝ (S → ℝ) := Module.Basis.mk hlin_t (by
    rw [Subtype.range_coe_subtype]
    exact le_of_eq hspan_t.symm)
  have ht_fin : Set.Finite t := (Set.finite_range (fun i : m => M i)).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have hcard : Fintype.card S = Fintype.card t := by
    have h1 := Module.finrank_eq_card_basis B
    rw [Module.finrank_pi] at h1
    exact h1
  let e : S ≃ t := Fintype.equivOfCardEq hcard
  have hf_ex : ∀ s : S, ∃ i : m, M i = (e s).1 := fun s => ht_sub (e s).2
  choose f hf using hf_ex
  let Bℤ : Matrix S S ℤ := A.submatrix f Subtype.val
  let Bℝ : Matrix S S ℝ := Bℤ.map (Int.cast : ℤ → ℝ)
  have hBℝ_eq : Bℝ = M.submatrix f id := by
    ext s₁ s₂
    simp [Bℝ, Bℤ, M, Aℝ]
  have hBℝ_det : Bℝ.det ≠ 0 := by
    intro hdet0
    rw [← Matrix.det_transpose] at hdet0
    obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlin' : LinearIndependent ℝ (fun s : S => (e s).1) := hlin_t.comp e e.injective
    have hsum : ∑ s : S, v s • (e s).1 = 0 := by
      funext s'
      have hs' := congrFun hBv s'
      rw [hBℝ_eq] at hs'
      simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id_eq, Pi.zero_apply] at hs'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      trans ∑ s : S, M (f s) s' * v s
      · refine Finset.sum_congr rfl fun s _ => by rw [← hf s, mul_comm]
      · exact hs'
    have hvz : ∀ s, v s = 0 := fun s =>
      Fintype.linearIndependent_iff.mp hlin' v hsum s
    exact hv0 (funext hvz)
  have hBℤ_det_ne : Bℤ.det ≠ 0 := by
    intro h0
    have hcast : ((Bℤ.det : ℤ) : ℝ) = Bℝ.det := (Int.castRingHom ℝ).map_det Bℤ
    rw [h0, Int.cast_zero] at hcast
    exact hBℝ_det hcast.symm
  have hBℤ_tu : Bℤ.det ∈ Set.range (SignType.cast : SignType → ℤ) :=
    (Matrix.isTotallyUnimodular_iff_fintype A).mp hA S f Subtype.val
  have hBℤ_unit : Bℤ.det = 1 ∨ Bℤ.det = -1 := by
    rcases int_signType_cases hBℤ_tu with h0 | h1 | hm1
    · exact absurd h0 hBℤ_det_ne
    · exact Or.inl h1
    · exact Or.inr hm1
  have hBℝ_x : Bℝ *ᵥ (fun s : S => x s.1) = fun s => (b (f s) : ℝ) := by
    funext s
    rw [hBℝ_eq]
    exact congrFun hMx (f s)
  have hcramer : (fun s : S => (Bℤ.cramer (b ∘ f) s : ℝ)) =
      (Bℤ.det : ℝ) • (fun s : S => x s.1) := by
    have h1 := (Int.castRingHom ℝ).map_mulVec (Matrix.adjugate Bℤ) (b ∘ f)
    simp only [eq_intCast, Int.coe_castRingHom] at h1
    have hadj : (Matrix.adjugate Bℤ).map (Int.cast : ℤ → ℝ) = Matrix.adjugate Bℝ :=
      (Int.castRingHom ℝ).map_adjugate Bℤ
    have hdet : ((Bℤ.det : ℤ) : ℝ) = Bℝ.det := (Int.castRingHom ℝ).map_det Bℤ
    calc (fun s : S => (Bℤ.cramer (b ∘ f) s : ℝ))
        = (Matrix.adjugate Bℤ).map (Int.cast : ℤ → ℝ) *ᵥ (fun s => (b (f s) : ℝ)) := by
          rw [Matrix.cramer_eq_adjugate_mulVec]
          exact funext h1
      _ = (Bℤ.det : ℝ) • (fun s : S => x s.1) := by
          rw [← hBℝ_x, Matrix.mulVec_mulVec, hadj, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec, hdet]
  refine ⟨fun j => if hj : x j ≠ 0 then Bℤ.det * Bℤ.cramer (b ∘ f) ⟨j, hj⟩ else 0, ?_⟩
  funext j
  dsimp only
  split_ifs with hj
  · rw [Int.cast_mul]
    have hs := congrFun hcramer ⟨j, hj⟩
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    rw [hs]
    rcases hBℤ_unit with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · rw [Int.cast_zero]
    exact not_not.mp hj

/-- If a totally unimodular LP in standard form `min {c ⬝ᵥ x | 0 ≤ x, A *ᵥ x = b}` with integral
RHS attains its optimum, then it attains its optimum at an integral vector. -/
theorem exists_int_opt_of_isTotallyUnimodular {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular)
    {b : m → ℤ} {c : n → ℝ} {x₀ : n → ℝ}
    (hx₀_nn : 0 ≤ x₀)
    (hx₀_eq : A.map (Int.cast : ℤ → ℝ) *ᵥ x₀ = fun i => (b i : ℝ))
    (hx₀_opt : ∀ x : n → ℝ, 0 ≤ x → A.map (Int.cast : ℤ → ℝ) *ᵥ x = (fun i => (b i : ℝ)) →
      c ⬝ᵥ x₀ ≤ c ⬝ᵥ x) :
    ∃ z : n → ℤ, 0 ≤ z ∧ A *ᵥ z = b ∧ c ⬝ᵥ (fun j => (z j : ℝ)) = c ⬝ᵥ x₀ := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let Aℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let IsOpt (x : n → ℝ) : Prop :=
    0 ≤ x ∧ Aℝ *ᵥ x = (fun i => (b i : ℝ)) ∧ c ⬝ᵥ x = c ⬝ᵥ x₀
  have hex : ∃ k, ∃ x, IsOpt x ∧ #{j | x j ≠ 0} = k :=
    ⟨#{j | x₀ j ≠ 0}, x₀, ⟨hx₀_nn, hx₀_eq, rfl⟩, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨x, ⟨hx_nn, hx_eq, hx_val⟩, hx_card⟩ := Nat.find_spec hex
  have hmin : ∀ w : n → ℝ, (∀ j, x j = 0 → w j = 0) → Aℝ *ᵥ w = 0 → w = 0 := by
    intro w hw0 hAw
    by_contra hw_ne
    have hcw : c ⬝ᵥ w = 0 := by
      by_contra hcw_ne
      obtain ⟨w', hw'0, hAw', hcw_lt⟩ :
          ∃ w' : n → ℝ, (∀ j, x j = 0 → w' j = 0) ∧ Aℝ *ᵥ w' = 0 ∧ c ⬝ᵥ w' < 0 := by
        rcases lt_or_gt_of_ne hcw_ne with h | h
        · exact ⟨w, hw0, hAw, h⟩
        · exact ⟨-w, fun j hj => neg_eq_zero.mpr (hw0 j hj), by simp [mulVec_neg, hAw],
            by simp [dotProduct_neg, h]⟩
      let negIdx := Finset.univ.filter fun j : n => w' j < 0
      obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, 0 ≤ x j + ε * w' j := by
        by_cases hne : negIdx.Nonempty
        · obtain ⟨j₁, hj₁, hmin_j⟩ := Finset.exists_min_image negIdx (fun j => x j / (-w' j)) hne
          have hw'j₁ : w' j₁ < 0 := (Finset.mem_filter.mp hj₁).2
          have hxj₁_ne : x j₁ ≠ 0 := fun h => by linarith [hw'0 j₁ h]
          have hxj₁_pos : 0 < x j₁ := lt_of_le_of_ne (hx_nn j₁) (Ne.symm hxj₁_ne)
          refine ⟨x j₁ / (-w' j₁), div_pos hxj₁_pos (neg_pos.mpr hw'j₁), fun j => ?_⟩
          have hxj : 0 ≤ x j := hx_nn j
          by_cases hj : w' j < 0
          · have hj_mem : j ∈ negIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            have hle := hmin_j j hj_mem
            have hmul := (le_div_iff₀ (neg_pos.mpr hj)).mp hle
            linarith
          · have hnonneg : 0 ≤ w' j := not_lt.mp hj
            have hdiv_nn : 0 ≤ x j₁ / (-w' j₁) :=
              div_nonneg (hx_nn j₁) (neg_nonneg.mpr hw'j₁.le)
            nlinarith
        · refine ⟨1, zero_lt_one, fun j => ?_⟩
          have hxj : 0 ≤ x j := hx_nn j
          have hnonneg : 0 ≤ w' j := by
            by_contra hlt
            exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩⟩
          linarith
      have hfeas_nn : 0 ≤ x + ε • w' := fun j => by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hε_le j
      have hfeas_eq : Aℝ *ᵥ (x + ε • w') = fun i => (b i : ℝ) := by
        simp [mulVec_add, mulVec_smul, hAw', hx_eq]
      have hlt : c ⬝ᵥ (x + ε • w') < c ⬝ᵥ x₀ := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hx_val]
        nlinarith
      linarith [hx₀_opt (x + ε • w') hfeas_nn hfeas_eq]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw_ne
    obtain ⟨w', hw'0, hAw', hcw', j₀, hw'j₀⟩ :
        ∃ w' : n → ℝ, (∀ j, x j = 0 → w' j = 0) ∧ Aℝ *ᵥ w' = 0 ∧ c ⬝ᵥ w' = 0 ∧
          ∃ j₀, 0 < w' j₀ := by
      rcases lt_or_gt_of_ne hj₀ with h | h
      · exact ⟨-w, fun j hj => neg_eq_zero.mpr (hw0 j hj), by simp [mulVec_neg, hAw],
          by simp [dotProduct_neg, hcw], j₀, neg_pos.mpr h⟩
      · exact ⟨w, hw0, hAw, hcw, j₀, h⟩
    have hs : ({j | 0 < w' j} : Finset n).Nonempty := ⟨j₀, by simp [hw'j₀]⟩
    obtain ⟨j₁, hj₁s, hj₁⟩ := Finset.exists_min_image _ (fun j => x j / w' j) hs
    have hw'j₁ : 0 < w' j₁ := by simpa using hj₁s
    let t := x j₁ / w' j₁
    have ht : 0 ≤ t := div_nonneg (hx_nn j₁) hw'j₁.le
    let x' := x - t • w'
    have hx'_nn : 0 ≤ x' := fun j => by
      simp only [x', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_nonneg]
      rcases le_or_gt (w' j) 0 with h | h
      · exact (mul_nonpos_of_nonneg_of_nonpos ht h).trans (hx_nn j)
      · exact (le_div_iff₀ h).mp (hj₁ j (by simp [h]))
    have hx'_eq : Aℝ *ᵥ x' = fun i => (b i : ℝ) := by
      simp [x', mulVec_sub, mulVec_smul, hAw', hx_eq]
    have hx'_val : c ⬝ᵥ x' = c ⬝ᵥ x₀ := by
      simp [x', dotProduct_sub, dotProduct_smul, hcw', hx_val]
    have hsub : ∀ j, x j = 0 → x' j = 0 := fun j hj => by simp [x', hj, hw'0 j hj]
    have hx'j₁ : x' j₁ = 0 := by simp [x', t, div_mul_cancel₀ _ hw'j₁.ne']
    have hxj₁ : x j₁ ≠ 0 := fun h => hw'j₁.ne' (hw'0 j₁ h)
    have hlt_card : #{j | x' j ≠ 0} < Nat.find hex := by
      rw [← hx_card]
      refine Finset.card_lt_card ⟨fun j => by simpa using mt (hsub j), fun h => ?_⟩
      simpa [hx'j₁] using h (show j₁ ∈ ({j | x j ≠ 0} : Finset n) by simp [hxj₁])
    exact Nat.find_min hex hlt_card ⟨x', ⟨hx'_nn, hx'_eq, hx'_val⟩, rfl⟩
  obtain ⟨z, hz⟩ := exists_int_solution_of_isTotallyUnimodular hA hx_eq hmin
  refine ⟨z, fun j => ?_, ?_, by rw [← hz, hx_val]⟩
  · have hzj : (0 : ℝ) ≤ (z j : ℝ) := by simpa [hz] using hx_nn j
    exact_mod_cast hzj
  · funext i
    apply Int.cast_injective (α := ℝ)
    have hcast : ((A *ᵥ z) i : ℝ) = (Aℝ *ᵥ (fun j => (z j : ℝ))) i := by
      simp [Aℝ, mulVec, dotProduct]
    rw [hcast, ← hz]
    exact congrFun hx_eq i

/-- If `A` is totally unimodular and `l ≤ x ≤ u`, `l' ≤ A *ᵥ x ≤ u'` has a real solution with
integer bounds `l, u, l', u'`, then it has an integer solution. -/
theorem exists_int_of_box_bounds_of_isTotallyUnimodular {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) {l u : n → ℤ} {l' u' : m → ℤ} {x : n → ℝ}
    (hl : ∀ j, (l j : ℝ) ≤ x j) (hu : ∀ j, x j ≤ (u j : ℝ))
    (hl' : ∀ i, (l' i : ℝ) ≤ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i)
    (hu' : ∀ i, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (u' i : ℝ)) :
    ∃ z : n → ℤ, (∀ j, l j ≤ z j) ∧ (∀ j, z j ≤ u j) ∧
      (∀ i, l' i ≤ (A *ᵥ z) i) ∧ (∀ i, (A *ᵥ z) i ≤ u' i) := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let B : Matrix (n ⊕ (m ⊕ m)) n ℤ := Matrix.fromRows 1 (Matrix.fromRows A (-A))
  have hB_tu : B.IsTotallyUnimodular :=
    (isTotallyUnimodular_fromRows_neg hA).one_fromRows
  let M : Matrix (n ⊕ (m ⊕ m)) (n ⊕ (n ⊕ (m ⊕ m))) ℤ := Matrix.fromCols B 1
  have hM_tu : M.IsTotallyUnimodular := hB_tu.fromCols_one
  let rhs : n ⊕ (m ⊕ m) → ℤ :=
    Sum.elim (fun j => u j - l j)
      (Sum.elim (fun i => u' i - (A *ᵥ l) i) (fun i => (A *ᵥ l) i - l' i))
  let y : n → ℝ := fun j => x j - (l j : ℝ)
  let s : n ⊕ (m ⊕ m) → ℝ :=
    Sum.elim (fun j => (u j : ℝ) - x j)
      (Sum.elim (fun i => (u' i : ℝ) - (A.map Int.cast *ᵥ x) i)
        (fun i => (A.map Int.cast *ᵥ x) i - (l' i : ℝ)))
  let v : n ⊕ (n ⊕ (m ⊕ m)) → ℝ := Sum.elim y s
  have hv_nn : 0 ≤ v := by
    rintro (j | (j | (i | i)))
    · exact sub_nonneg.mpr (hl j)
    · exact sub_nonneg.mpr (hu j)
    · exact sub_nonneg.mpr (hu' i)
    · exact sub_nonneg.mpr (hl' i)
  have hAl : ∀ i, (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (l j : ℝ))) i = ((A *ᵥ l) i : ℝ) := by
    intro i
    simp [mulVec, dotProduct]
  have hMv : M.map (Int.cast : ℤ → ℝ) *ᵥ v = fun r => (rhs r : ℝ) := by
    funext r
    have hmap : M.map (Int.cast : ℤ → ℝ) = Matrix.fromCols (B.map Int.cast) 1 := by
      ext a b
      cases b with
      | inl j => simp [M]
      | inr k => simp [M, Matrix.one_apply]
    rw [hmap, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec]
    have hBmap : B.map (Int.cast : ℤ → ℝ) =
        Matrix.fromRows 1 (Matrix.fromRows (A.map Int.cast) (-(A.map Int.cast))) := by
      ext a b
      cases a with
      | inl j => simp [B, Matrix.one_apply]
      | inr a' => cases a' <;> simp [B]
    rw [hBmap]
    rcases r with j | (i | i)
    · simp [rhs, s, y]
    · have hsub : (A.map (Int.cast : ℤ → ℝ) *ᵥ y) i =
          (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - ((A *ᵥ l) i : ℝ) := by
        have hy_eq : y = x - fun j => (l j : ℝ) := rfl
        rw [hy_eq, Matrix.mulVec_sub, Pi.sub_apply, hAl i]
      simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Sum.elim_inl, Pi.add_apply, hsub, s, rhs,
        Int.cast_sub]
      ring
    · have hsub : (A.map (Int.cast : ℤ → ℝ) *ᵥ y) i =
          (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - ((A *ᵥ l) i : ℝ) := by
        have hy_eq : y = x - fun j => (l j : ℝ) := rfl
        rw [hy_eq, Matrix.mulVec_sub, Pi.sub_apply, hAl i]
      simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Pi.add_apply, Matrix.neg_mulVec,
        Pi.neg_apply, hsub, s, rhs, Int.cast_sub]
      ring
  obtain ⟨v', hv'_nn, hMv', _, hv'_min⟩ :=
    Matrix.exists_nonneg_mulVec_eq_forall_mulVec_eq_zero hv_nn hMv
  obtain ⟨w, hw⟩ := exists_int_solution_of_isTotallyUnimodular hM_tu hMv' hv'_min
  have hw_nn : ∀ k, 0 ≤ w k := fun k => by
    have hwk : (0 : ℝ) ≤ (w k : ℝ) := by simpa [hw] using hv'_nn k
    exact_mod_cast hwk
  have hMw : M *ᵥ w = rhs := by
    funext r
    apply Int.cast_injective (α := ℝ)
    have hcast : ((M *ᵥ w) r : ℝ) = (M.map (Int.cast : ℤ → ℝ) *ᵥ (fun k => (w k : ℝ))) r := by
      simp [mulVec, dotProduct]
    rw [hcast, ← hw]
    exact congrFun hMv' r
  let z : n → ℤ := fun j => l j + w (.inl j)
  refine ⟨z, fun j => by linarith [hw_nn (.inl j)], fun j => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := congrFun hMw (.inl j)
    have h1' : w (.inl j) + w (.inr (.inl j)) = u j - l j := by
      simpa [M, B, rhs, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec] using h1
    linarith [hw_nn (.inr (.inl j))]
  · have h2 := congrFun hMw (.inr (.inr i))
    have h2' : -(A *ᵥ (w ∘ Sum.inl)) i + w (.inr (.inr (.inr i))) = (A *ᵥ l) i - l' i := by
      simpa [M, B, rhs, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec, Matrix.neg_mulVec] using h2
    have hAz : (A *ᵥ z) i = (A *ᵥ l) i + (A *ᵥ (w ∘ Sum.inl)) i := by
      change (A *ᵥ (l + w ∘ Sum.inl)) i = _
      rw [Matrix.mulVec_add, Pi.add_apply]
    linarith [hw_nn (.inr (.inr (.inr i)))]
  · have h3 := congrFun hMw (.inr (.inl i))
    have h3' : (A *ᵥ (w ∘ Sum.inl)) i + w (.inr (.inr (.inl i))) = u' i - (A *ᵥ l) i := by
      simpa [M, B, rhs, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec] using h3
    have hAz : (A *ᵥ z) i = (A *ᵥ l) i + (A *ᵥ (w ∘ Sum.inl)) i := by
      change (A *ᵥ (l + w ∘ Sum.inl)) i = _
      rw [Matrix.mulVec_add, Pi.add_apply]
    linarith [hw_nn (.inr (.inr (.inl i)))]

end TUIntegrality

/-! ### Ghouila-Houri's Theorem (1962) -/

section GhouilaHouri

private theorem int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {d : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD d]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD d] := by
  classical
  induction s using Finset.induction with
  | empty => exact Int.ModEq.refl 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Ghouila-Houri's Theorem (1962)** (`main.tex:1494`): an integer matrix `A` is totally
unimodular if and only if for every subset `ℛ` of rows there exist weights `w : m → ℤ` taking
values in `{-1, +1}` on `ℛ` such that `∑ r ∈ ℛ, w r * A r j ∈ {-1, 0, 1}` for every column `j`. -/
theorem isTotallyUnimodular_iff_ghouilaHouri {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔
      ∀ ℛ : Finset m, ∃ w : m → ℤ,
        (∀ i ∈ ℛ, w i = 1 ∨ w i = -1) ∧
        ∀ j : n, |∑ i ∈ ℛ, w i * A i j| ≤ 1 := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype n := Fintype.ofFinite n
  constructor
  · intro hA ℛ
    let B : Matrix n ℛ ℤ := (A.submatrix Subtype.val id)ᵀ
    have hB_tu : B.IsTotallyUnimodular := (hA.submatrix Subtype.val id).transpose
    let s : n → ℤ := fun j => ∑ i ∈ ℛ, A i j
    let l' : n → ℤ := fun j => s j / 2
    let u' : n → ℤ := fun j => (s j + 1) / 2
    let x : ℛ → ℝ := fun _ => (1 : ℝ) / 2
    have hBx : ∀ j : n, (B.map (Int.cast : ℤ → ℝ) *ᵥ x) j = (s j : ℝ) / 2 := by
      intro j
      simp only [B, s, x, mulVec, dotProduct, map_apply, transpose_apply, submatrix_apply, id_eq]
      rw [← Finset.sum_mul, Int.cast_sum]
      have hcoe : (∑ i : ℛ, (A i.1 j : ℝ)) = ∑ i ∈ ℛ, (A i j : ℝ) :=
        Finset.sum_coe_sort ℛ (fun i => (A i j : ℝ))
      rw [hcoe]
      ring
    have hl' : ∀ j, (l' j : ℝ) ≤ (B.map (Int.cast : ℤ → ℝ) *ᵥ x) j := by
      intro j
      rw [hBx j]
      have hdiv : 2 * (s j / 2) ≤ s j := by omega
      have hdiv' : (2 : ℝ) * (s j / 2 : ℤ) ≤ (s j : ℝ) := by exact_mod_cast hdiv
      linarith
    have hu' : ∀ j, (B.map (Int.cast : ℤ → ℝ) *ᵥ x) j ≤ (u' j : ℝ) := by
      intro j
      rw [hBx j]
      have hdiv : s j ≤ 2 * ((s j + 1) / 2) := by omega
      have hdiv' : (s j : ℝ) ≤ (2 : ℝ) * ((s j + 1) / 2 : ℤ) := by exact_mod_cast hdiv
      linarith
    obtain ⟨z, hzl, hzu, hBl', hBu'⟩ := exists_int_of_box_bounds_of_isTotallyUnimodular hB_tu
      (l := fun _ => 0) (u := fun _ => 1) (l' := l') (u' := u') (x := x)
      (fun _ => by norm_num [x]) (fun _ => by norm_num [x]) hl' hu'
    refine ⟨fun i => if hi : i ∈ ℛ then 2 * z ⟨i, hi⟩ - 1 else 0, fun i hi => ?_, fun j => ?_⟩
    · simp only [hi, ↓reduceDIte]
      have h0 := hzl ⟨i, hi⟩
      have h1 := hzu ⟨i, hi⟩
      omega
    · have hsum : ∑ i ∈ ℛ, (if hi : i ∈ ℛ then 2 * z ⟨i, hi⟩ - 1 else 0) * A i j =
          2 * (B *ᵥ z) j - s j := by
        have h1 : ∑ i ∈ ℛ, (if hi : i ∈ ℛ then 2 * z ⟨i, hi⟩ - 1 else 0) * A i j =
            ∑ i : ℛ, (2 * z i - 1) * A i.1 j := by
          rw [← Finset.sum_attach ℛ]
          refine Finset.sum_congr rfl fun i _ => by simp [i.2]
        rw [h1]
        have hBz : (B *ᵥ z) j = ∑ i : ℛ, z i * A i.1 j := by
          simp only [B, mulVec, dotProduct, transpose_apply, submatrix_apply, id_eq]
          refine Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hs' : s j = ∑ i : ℛ, A i.1 j :=
          (Finset.sum_coe_sort ℛ (fun i => A i j)).symm
        rw [hBz, hs', Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum]
      have hlow := hBl' j
      have hhigh := hBu' j
      have h1 : s j - 1 ≤ 2 * l' j := by simp only [l']; omega
      have h2 : 2 * u' j ≤ s j + 1 := by simp only [u']; omega
      rw [abs_le]
      omega
  · intro hGH k
    induction k with
    | zero =>
      intro f g _ _
      exact ⟨1, by simp⟩
    | succ k ih =>
      intro f g hf hg
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := A.submatrix f g
      by_cases hdet : B.det = 0
      · exact ⟨0, by simp [B, hdet]⟩
      have hadj_range : ∀ i j : Fin (k + 1),
          B.adjugate i j ∈ Set.range (SignType.cast : SignType → ℤ) := by
        intro i j
        rw [Matrix.adjugate_apply, Matrix.det_succ_row _ j]
        rw [Fintype.sum_eq_single i]
        · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
          have hminor : ((B.updateRow j (Pi.single i 1)).submatrix j.succAbove i.succAbove) =
              A.submatrix (f ∘ j.succAbove) (g ∘ i.succAbove) := by
            ext a b
            simp [B]
          rw [hminor]
          obtain ⟨s, hs⟩ := ih (f ∘ j.succAbove) (g ∘ i.succAbove)
            (hf.comp (Fin.succAbove_right_injective)) (hg.comp (Fin.succAbove_right_injective))
          rw [← hs]
          refine ⟨(-1 : SignType) ^ ((j : ℕ) + (i : ℕ)) * s, ?_⟩
          have hpow : (((-1 : SignType) ^ ((j : ℕ) + (i : ℕ)) : SignType) : ℤ) =
              (-1 : ℤ) ^ ((j : ℕ) + (i : ℕ)) := by
            change SignType.castHom ((-1 : SignType) ^ ((j : ℕ) + (i : ℕ))) = _
            rw [map_pow]; simp
          rw [SignType.coe_mul, hpow]
        · intro x hxi
          simp [Matrix.updateRow_self, Pi.single_eq_of_ne hxi]
      let R_idx : Finset (Fin (k + 1)) := Finset.univ.filter fun i => B.adjugate 0 i ≠ 0
      have hR_nonempty : R_idx.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hrow0 : ∀ i, B.adjugate 0 i = 0 := fun i => by
          by_contra hne
          have : i ∈ R_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hemp] at this
          exact Finset.notMem_empty _ this
        have hmul := congrFun (congrFun (Matrix.adjugate_mul B) 0) 0
        simp only [Matrix.mul_apply, hrow0, zero_mul, Finset.sum_const_zero, Matrix.smul_apply,
          Matrix.one_apply_eq, smul_eq_mul, mul_one] at hmul
        exact hdet hmul.symm
      obtain ⟨w, hw_pm, hw_sum⟩ := hGH (R_idx.image f)
      let v : Fin (k + 1) → ℤ := fun i => if i ∈ R_idx then w (f i) else 0
      have hparity : ∀ i : Fin (k + 1), v i ≡ B.adjugate 0 i [ZMOD 2] := by
        intro i
        by_cases hi : i ∈ R_idx
        · have hvpm : v i = 1 ∨ v i = -1 := by
            simpa [v, hi] using hw_pm (f i) (Finset.mem_image_of_mem f hi)
          have hapm : B.adjugate 0 i = 1 ∨ B.adjugate 0 i = -1 := by
            rcases int_signType_cases (hadj_range 0 i) with h0 | h1 | hm1
            · exact absurd h0 (Finset.mem_filter.mp hi).2
            · exact Or.inl h1
            · exact Or.inr hm1
          rcases hvpm with h1 | h1 <;> rcases hapm with h2 | h2 <;>
            simp [h1, h2, Int.ModEq]
        · have ha0 : B.adjugate 0 i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simp [v, hi, ha0, Int.ModEq]
      let y : Fin (k + 1) → ℤ := v ᵥ* B
      have hy_abs : ∀ j : Fin (k + 1), |y j| ≤ 1 := by
        intro j
        have heq : y j = ∑ r ∈ R_idx.image f, w r * A r (g j) := by
          rw [Finset.sum_image (fun a _ b _ h => hf h)]
          simp only [y, vecMul, dotProduct, v, B, submatrix_apply, ite_mul, zero_mul,
            ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i; simp
        rw [heq]
        exact hw_sum (g j)
      have hy_mod : ∀ j : Fin (k + 1),
          y j ≡ (if (0 : Fin (k + 1)) = j then B.det else 0) [ZMOD 2] := by
        intro j
        have h1 : y j ≡ ∑ i : Fin (k + 1), B.adjugate 0 i * B i j [ZMOD 2] := by
          simp only [y, vecMul, dotProduct]
          exact int_modEq_sum Finset.univ fun i _ => (hparity i).mul_right (B i j)
        have h2 : ∑ i : Fin (k + 1), B.adjugate 0 i * B i j =
            if (0 : Fin (k + 1)) = j then B.det else 0 := by
          have hmul := congrFun (congrFun (Matrix.adjugate_mul B) 0) j
          simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using hmul
        rwa [h2] at h1
      have hy_zero : ∀ j : Fin (k + 1), j ≠ 0 → y j = 0 := by
        intro j hj
        have hmod := hy_mod j
        simp only [hj.symm, ↓reduceIte] at hmod
        have habs := hy_abs j
        rw [Int.modEq_zero_iff_dvd] at hmod
        obtain ⟨q, hq⟩ := hmod
        rw [abs_le] at habs
        omega
      have hy_eq : y = Pi.single 0 (y 0) := by
        funext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, hy_zero j hj]
      have hv_ne : v ≠ 0 := by
        intro hv0
        obtain ⟨i₀, hi₀⟩ := hR_nonempty
        have hvi₀ : v i₀ = 0 := congrFun hv0 i₀
        have hvpm : v i₀ = 1 ∨ v i₀ = -1 := by
          simpa [v, hi₀] using hw_pm (f i₀) (Finset.mem_image_of_mem f hi₀)
        omega
      have hy0_ne : y 0 ≠ 0 := by
        intro hy0
        have hy_all : v ᵥ* B = 0 := by
          change y = 0
          rw [hy_eq, hy0, Pi.single_zero]
        have hmul : B.det • v = 0 := by
          calc B.det • v = v ᵥ* (B * B.adjugate) := by
                rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
            _ = (v ᵥ* B) ᵥ* B.adjugate := by rw [Matrix.vecMul_vecMul]
            _ = 0 := by rw [hy_all, Matrix.zero_vecMul]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
        have h0 := congrFun hmul i₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
        exact h0.elim hdet hi₀
      have hy0_pm : y 0 = 1 ∨ y 0 = -1 := by
        have habs := hy_abs 0
        rw [abs_le] at habs
        omega
      have hkey : B.det • v = y 0 • B.adjugate 0 := by
        calc B.det • v
            = v ᵥ* (B * B.adjugate) := by
              rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
          _ = (v ᵥ* B) ᵥ* B.adjugate := by rw [Matrix.vecMul_vecMul]
          _ = Pi.single 0 (y 0) ᵥ* B.adjugate := by
              change y ᵥ* B.adjugate = _
              conv_lhs => rw [hy_eq]
          _ = y 0 • B.adjugate 0 := by
              funext j
              simp [vecMul, dotProduct, Pi.single_apply]
      obtain ⟨i₀, hi₀⟩ := hR_nonempty
      have hi₀_eq := congrFun hkey i₀
      simp only [Pi.smul_apply, smul_eq_mul] at hi₀_eq
      have hvpm : v i₀ = 1 ∨ v i₀ = -1 := by
        simpa [v, hi₀] using hw_pm (f i₀) (Finset.mem_image_of_mem f hi₀)
      have hapm : B.adjugate 0 i₀ = 1 ∨ B.adjugate 0 i₀ = -1 := by
        rcases int_signType_cases (hadj_range 0 i₀) with h0 | h1 | hm1
        · exact absurd h0 (Finset.mem_filter.mp hi₀).2
        · exact Or.inl h1
        · exact Or.inr hm1
      change B.det ∈ Set.range SignType.cast
      rcases hvpm with h1 | h1 <;> rcases hapm with h2 | h2 <;> rcases hy0_pm with h3 | h3
      all_goals
        rw [h1, h2, h3] at hi₀_eq
        first
        | exact ⟨1, by simp; omega⟩
        | exact ⟨-1, by simp; omega⟩

end GhouilaHouri

/-! ### Laminar incidence matrices and Lemma `lemma:tu` -/

section LaminarTU

/-- A family `S : ι → Finset V` is laminar if any two of its sets are nested or disjoint. -/
def IsLaminarFamily {ι V : Type*} (S : ι → Finset V) : Prop :=
  ∀ i j : ι, Finset.NestedOrDisjoint (S i) (S j)

theorem isLaminarFamily_iff {ι V : Type*} {S : ι → Finset V} :
    IsLaminarFamily S ↔ ∀ i j : ι, Finset.NestedOrDisjoint (S i) (S j) :=
  Iff.rfl

/-- Exact value of the alternating sum `∑ k ∈ range n, (-1)^(k + 1)`. -/
private theorem altSum_range_eq (n : ℕ) :
    (∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1)) = if Even n then 0 else -1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : Even (m + m) := ⟨m, rfl⟩
      have h2 : ¬ Even (m + m + 1) := by
        rw [← two_mul]; exact Nat.not_even_two_mul_add_one m
      simp only [h1, h2, ↓reduceIte, zero_add]
      rw [← two_mul, pow_succ, pow_mul]
      norm_num
    · have h1 : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      have h2 : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
      simp only [h1, h2, ↓reduceIte]
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
      norm_num

/-- In a laminar finite set of finsets `𝒟`, for any element `u`, the depth function
`T ↦ #{T' ∈ 𝒟 | T ⊂ T'}` maps `{T ∈ 𝒟 | u ∈ T}` bijectively onto `Finset.range #{T ∈ 𝒟 | u ∈ T}`. -/
private theorem sum_depth_sign_laminar {V : Type*} [DecidableEq V]
    (𝒟 : Finset (Finset V))
    (hlam : ∀ T₁ ∈ 𝒟, ∀ T₂ ∈ 𝒟, Finset.NestedOrDisjoint T₁ T₂) (u : V) :
    (∑ T ∈ 𝒟.filter (fun T => u ∈ T),
      (-1 : ℤ) ^ ((𝒟.filter (fun T' => T ⊂ T')).card + 1)) = 0 ∨
    (∑ T ∈ 𝒟.filter (fun T => u ∈ T),
      (-1 : ℤ) ^ ((𝒟.filter (fun T' => T ⊂ T')).card + 1)) = -1 := by
  let 𝒟u := 𝒟.filter (fun T => u ∈ T)
  have hchain : ∀ T₁ ∈ 𝒟u, ∀ T₂ ∈ 𝒟u, T₁ ⊆ T₂ ∨ T₂ ⊆ T₁ := by
    intro T₁ h₁ T₂ h₂
    obtain ⟨h₁D, h₁u⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂D, h₂u⟩ := Finset.mem_filter.mp h₂
    rcases (Finset.nestedOrDisjoint_def.mp (hlam T₁ h₁D T₂ h₂D)) with h | h | hdisj
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h₂u (Finset.disjoint_left.mp hdisj h₁u)
  have hdepth_eq : ∀ T ∈ 𝒟u,
      (𝒟.filter (fun T' => T ⊂ T')).card = (𝒟u.filter (fun T' => T ⊂ T')).card := by
    intro T hT
    congr 1
    ext T'
    simp only [𝒟u, Finset.mem_filter]
    constructor
    · rintro ⟨hT'D, hss⟩
      exact ⟨⟨hT'D, hss.1 (Finset.mem_filter.mp hT).2⟩, hss⟩
    · rintro ⟨⟨hT'D, _⟩, hss⟩
      exact ⟨hT'D, hss⟩
  let d : Finset V → ℕ := fun T => (𝒟u.filter (fun T' => T ⊂ T')).card
  have hd_lt : ∀ T ∈ 𝒟u, d T < 𝒟u.card := by
    intro T hT
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have hmem := hsub hT
    exact (Finset.mem_filter.mp hmem).2.2 (Finset.Subset.refl T)
  have hd_inj : Set.InjOn d (𝒟u : Set (Finset V)) := by
    intro T₁ h₁ T₂ h₂ heq
    by_contra hne
    rcases hchain T₁ h₁ T₂ h₂ with h12 | h21
    · have hss : T₁ ⊂ T₂ := Finset.ssubset_iff_subset_ne.mpr ⟨h12, hne⟩
      have hlt : d T₂ < d T₁ := by
        refine Finset.card_lt_card ⟨fun X hX => ?_, fun hsub => ?_⟩
        · obtain ⟨hXD, hT₂X⟩ := Finset.mem_filter.mp hX
          exact Finset.mem_filter.mpr ⟨hXD, hss.trans hT₂X⟩
        · have hmem : T₂ ∈ 𝒟u.filter (fun T' => T₁ ⊂ T') := Finset.mem_filter.mpr ⟨h₂, hss⟩
          exact (Finset.mem_filter.mp (hsub hmem)).2.2 (Finset.Subset.refl T₂)
      omega
    · have hss : T₂ ⊂ T₁ := Finset.ssubset_iff_subset_ne.mpr ⟨h21, Ne.symm hne⟩
      have hlt : d T₁ < d T₂ := by
        refine Finset.card_lt_card ⟨fun X hX => ?_, fun hsub => ?_⟩
        · obtain ⟨hXD, hT₁X⟩ := Finset.mem_filter.mp hX
          exact Finset.mem_filter.mpr ⟨hXD, hss.trans hT₁X⟩
        · have hmem : T₁ ∈ 𝒟u.filter (fun T' => T₂ ⊂ T') := Finset.mem_filter.mpr ⟨h₁, hss⟩
          exact (Finset.mem_filter.mp (hsub hmem)).2.2 (Finset.Subset.refl T₁)
      omega
  have himage : 𝒟u.image d = Finset.range 𝒟u.card := by
    refine Finset.eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (hd_lt T hT)
    · rw [Finset.card_range, Finset.card_image_of_injOn hd_inj]
  have hsum_eq : (∑ T ∈ 𝒟u, (-1 : ℤ) ^ ((𝒟.filter (fun T' => T ⊂ T')).card + 1)) =
      ∑ k ∈ Finset.range 𝒟u.card, (-1 : ℤ) ^ (k + 1) := by
    rw [← himage, Finset.sum_image (fun T₁ h₁ T₂ h₂ h => hd_inj h₁ h₂ h)]
    refine Finset.sum_congr rfl fun T hT => by rw [hdepth_eq T hT]
  rw [hsum_eq, altSum_range_eq]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Given a laminar family `S : ι → Finset V` and ground set `Γ : Finset V`, the incidence matrix
with `ι` rows having `1` on `u ∈ S i` (duplicated into `α`- and `β`-columns) plus one all-ones
row on the `β`-columns is totally unimodular (`main.tex:1481-1517`). -/
theorem laminar_with_allOnes_isTotallyUnimodular {ι V : Type*} [Finite ι] [DecidableEq V]
    (Γ : Finset V) (S : ι → Finset V) (hlam : IsLaminarFamily S) :
    (Matrix.of fun (r : ι ⊕ Unit) (c : Γ ⊕ Γ) =>
      match r, c with
      | .inl i, .inl u => if u.1 ∈ S i then (1 : ℤ) else 0
      | .inl i, .inr u => if u.1 ∈ S i then (1 : ℤ) else 0
      | .inr (), .inl _ => 0
      | .inr (), .inr _ => 1).IsTotallyUnimodular := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [isTotallyUnimodular_iff_ghouilaHouri]
  intro ℛ
  let ℛ₁ : Finset ι := Finset.univ.filter fun i => Sum.inl i ∈ ℛ
  let sets : Finset (Finset V) := ℛ₁.image S
  let fib (T : Finset V) : Finset ι := ℛ₁.filter fun i => S i = T
  let 𝒟 : Finset (Finset V) := sets.filter fun T => Odd (fib T).card
  let baseSign (T : Finset V) : ℤ := (-1 : ℤ) ^ ((𝒟.filter (fun T' => T ⊂ T')).card + 1)
  have hfib_weights : ∀ T : Finset V, ∃ f : ι → ℤ,
      (∀ i ∈ fib T, f i = 1 ∨ f i = -1) ∧
      (∑ i ∈ fib T, f i) = if Odd (fib T).card then baseSign T else 0 := by
    intro T
    let e := (fib T).equivFin
    refine ⟨fun i =>
      if hi : i ∈ fib T then
        let k := (e ⟨i, hi⟩).1
        if k = 0 ∧ Odd (fib T).card then baseSign T
        else if Even (if Odd (fib T).card then k - 1 else k) then 1 else -1
      else 0, ?_, ?_⟩
    · intro i hi
      simp only [hi, ↓reduceDIte]
      by_cases h1 : (e ⟨i, hi⟩).1 = 0 ∧ Odd (fib T).card
      · simp only [h1, ↓reduceIte, baseSign]
        rcases Nat.even_or_odd ((𝒟.filter (fun T' => T ⊂ T')).card + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; rw [hm, ← two_mul, pow_mul]; norm_num
        · right; rw [hm, pow_succ, pow_mul]; norm_num
      · simp only [h1, ↓reduceIte]
        split_ifs <;> simp
    · have hsum : (∑ i ∈ fib T,
          if hi : i ∈ fib T then
            let k := (e ⟨i, hi⟩).1
            if k = 0 ∧ Odd (fib T).card then baseSign T
            else if Even (if Odd (fib T).card then k - 1 else k) then 1 else -1
          else 0) =
          ∑ k : Fin (fib T).card,
            if k.1 = 0 ∧ Odd (fib T).card then baseSign T
            else if Even (if Odd (fib T).card then k.1 - 1 else k.1) then 1 else -1 := by
        rw [← Finset.sum_attach (fib T)]
        refine Finset.sum_bij (fun x _ => e x) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => e.injective h)
          (fun k _ => ⟨e.symm k, Finset.mem_univ _, e.apply_symm_apply k⟩)
          (fun x _ => by simp [x.2])
      rw [hsum, Fin.sum_univ_eq_sum_range (fun k =>
        if k = 0 ∧ Odd (fib T).card then baseSign T
        else if Even (if Odd (fib T).card then k - 1 else k) then 1 else -1)]
      have heven_pair : ∀ m : ℕ,
          (∑ k ∈ Finset.range (2 * m), (if Even k then (1 : ℤ) else -1)) = 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihm]
          have h1 : Even (2 * m) := ⟨m, two_mul m⟩
          have h2 : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
          simp [h1, h2]
      by_cases hodd : Odd (fib T).card
      · obtain ⟨m, hm⟩ := hodd
        have hodd' : Odd (fib T).card := ⟨m, hm⟩
        simp only [hodd', ↓reduceIte, and_true]
        rw [hm, Finset.sum_range_succ']
        simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [heven_pair m, zero_add]
      · have hev : Even (fib T).card := Nat.not_odd_iff_even.mp hodd
        obtain ⟨m, hm⟩ := hev
        simp only [hodd, ↓reduceIte, and_false]
        rw [hm, ← two_mul, heven_pair m]
  choose wf hwf_pm hwf_sum using hfib_weights
  let w : ι ⊕ Unit → ℤ := fun r =>
    match r with
    | .inl i => wf (S i) i
    | .inr () => 1
  refine ⟨w, ?_, ?_⟩
  · intro r hr
    cases r with
    | inl i =>
      have hi : i ∈ fib (S i) := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      exact hwf_pm (S i) i hi
    | inr u =>
      cases u
      exact Or.inl rfl
  · intro c
    have hlamD : ∀ T₁ ∈ 𝒟, ∀ T₂ ∈ 𝒟, Finset.NestedOrDisjoint T₁ T₂ := by
      intro T₁ h₁ T₂ h₂
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
      exact hlam i₁ i₂
    have hinl_sum : ∀ u : Γ,
        (∑ i ∈ ℛ₁, wf (S i) i * (if u.1 ∈ S i then (1 : ℤ) else 0)) =
          ∑ T ∈ 𝒟.filter (fun T => u.1 ∈ T), baseSign T := by
      intro u
      have hgroup : (∑ i ∈ ℛ₁, wf (S i) i * (if u.1 ∈ S i then (1 : ℤ) else 0)) =
          ∑ T ∈ sets, ∑ i ∈ fib T, wf (S i) i * (if u.1 ∈ S i then (1 : ℤ) else 0) := by
        simpa [sets, fib] using
          (Finset.sum_fiberwise_of_maps_to (s := ℛ₁) (t := sets) (g := S)
            (fun i hi => Finset.mem_image_of_mem S hi)
            (fun i => wf (S i) i * (if u.1 ∈ S i then (1 : ℤ) else 0))).symm
      rw [hgroup]
      have hterm : ∀ T ∈ sets,
          (∑ i ∈ fib T, wf (S i) i * (if u.1 ∈ S i then (1 : ℤ) else 0)) =
            if Odd (fib T).card ∧ u.1 ∈ T then baseSign T else 0 := by
        intro T _
        have h1 : (∑ i ∈ fib T, wf (S i) i * (if u.1 ∈ S i then (1 : ℤ) else 0)) =
            (∑ i ∈ fib T, wf T i) * (if u.1 ∈ T then (1 : ℤ) else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
        rw [h1, hwf_sum T]
        by_cases ho : Odd (fib T).card <;> by_cases hu : u.1 ∈ T <;> simp [ho, hu]
      rw [Finset.sum_congr rfl hterm]
      simp only [𝒟, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => by
        by_cases ho : Odd (fib T).card <;> by_cases hu : u.1 ∈ T <;> simp [ho, hu]
    have hsplit : ∀ f : ι ⊕ Unit → ℤ,
        ∑ r ∈ ℛ, f r = (∑ i ∈ ℛ₁, f (.inl i)) + if Sum.inr () ∈ ℛ then f (.inr ()) else 0 := by
      intro f
      by_cases hr : Sum.inr () ∈ ℛ
      · simp only [hr, ↓reduceIte]
        have hpart : ℛ = (ℛ₁.image Sum.inl) ∪ {Sum.inr ()} := by
          ext r
          cases r with
          | inl i => simp [ℛ₁]
          | inr u => cases u; simp [hr]
        have hdisj : Disjoint (ℛ₁.image Sum.inl) {Sum.inr ()} := by simp
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
          Finset.sum_singleton]
      · simp only [hr, ↓reduceIte, add_zero]
        have hpart : ℛ = ℛ₁.image Sum.inl := by
          ext r
          cases r with
          | inl i => simp [ℛ₁]
          | inr u => cases u; simp [hr]
        rw [hpart, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    cases c with
    | inl u =>
      rw [hsplit]
      simp only [w, Matrix.of_apply, mul_zero, ite_self, add_zero, hinl_sum u]
      change |∑ T ∈ 𝒟.filter (fun T => u.1 ∈ T),
        (-1 : ℤ) ^ ((𝒟.filter (fun T' => T ⊂ T')).card + 1)| ≤ 1
      rcases sum_depth_sign_laminar 𝒟 hlamD u.1 with h | h <;> rw [h] <;> norm_num
    | inr u =>
      rw [hsplit]
      simp only [w, Matrix.of_apply, mul_one, hinl_sum u]
      change |(∑ T ∈ 𝒟.filter (fun T => u.1 ∈ T),
        (-1 : ℤ) ^ ((𝒟.filter (fun T' => T ⊂ T')).card + 1)) +
        if Sum.inr () ∈ ℛ then 1 else 0| ≤ 1
      rcases sum_depth_sign_laminar 𝒟 hlamD u.1 with h | h <;> rw [h] <;> split_ifs <;> norm_num

/-- **Lemma `lemma:tu`** (`main.tex:1481-1517`): the full incidence matrix defined by `(D2')` and
`(D3)` (including the `λ_U` unit columns and `-1` signs on `α_u, β_u` in `(D2')`) is totally
unimodular. -/
theorem liftingDualMatrix_isTotallyUnimodular {ι V : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq V] (Γ : Finset V) (S : ι → Finset V) (hlam : IsLaminarFamily S) :
    (Matrix.of fun (r : ι ⊕ Unit) (c : ι ⊕ (Γ ⊕ Γ)) =>
      match r, c with
      | .inl i, .inl i' => if i = i' then (1 : ℤ) else 0
      | .inl i, .inr (.inl u) => if u.1 ∈ S i then (-1 : ℤ) else 0
      | .inl i, .inr (.inr u) => if u.1 ∈ S i then (-1 : ℤ) else 0
      | .inr (), .inl _ => 0
      | .inr (), .inr (.inl _) => 0
      | .inr (), .inr (.inr _) => 1).IsTotallyUnimodular := by
  classical
  let A₀ : Matrix (ι ⊕ Unit) (Γ ⊕ Γ) ℤ := Matrix.of fun r c =>
    match r, c with
    | .inl i, .inl u => if u.1 ∈ S i then (1 : ℤ) else 0
    | .inl i, .inr u => if u.1 ∈ S i then (1 : ℤ) else 0
    | .inr (), .inl _ => 0
    | .inr (), .inr _ => 1
  have hA₀ : A₀.IsTotallyUnimodular := laminar_with_allOnes_isTotallyUnimodular Γ S hlam
  let d : ι ⊕ Unit → SignType := Sum.elim (fun _ => -1) (fun _ => 1)
  let A₁ : Matrix (ι ⊕ Unit) (Γ ⊕ Γ) ℤ := Matrix.of fun r c => (d r : ℤ) * A₀ r c
  have hA₁ : A₁.IsTotallyUnimodular := isTotallyUnimodular_of_row_signs hA₀ d
  let B : Matrix (ι ⊕ Unit) ι ℤ := Matrix.of fun r i' =>
    match r with
    | .inl i => if i = i' then (1 : ℤ) else 0
    | .inr () => 0
  have hBA₁ : (Matrix.fromCols B A₁).IsTotallyUnimodular := by
    rw [← Matrix.transpose_isTotallyUnimodular_iff, Matrix.transpose_fromCols]
    have hunit : Nonempty (ι ⊕ Unit) → ∀ i' : ι, ∃ r : ι ⊕ Unit, ∃ s : SignType,
        Bᵀ i' = Pi.single r s.cast := by
      intro _ i'
      refine ⟨Sum.inl i', 1, ?_⟩
      funext r
      cases r with
      | inl i => simp [B, Pi.single_apply, eq_comm]
      | inr u => cases u; simp [B]
    have hre : Matrix.fromRows Bᵀ A₁ᵀ =
        (Matrix.fromRows A₁ᵀ Bᵀ).reindex (Equiv.sumComm _ _) (Equiv.refl _) := by
      ext r c; cases r <;> rfl
    rw [hre, Matrix.reindex_isTotallyUnimodular]
    exact hA₁.transpose.fromRows_unitlike hunit
  have heq : (Matrix.of fun (r : ι ⊕ Unit) (c : ι ⊕ (Γ ⊕ Γ)) =>
      match r, c with
      | .inl i, .inl i' => if i = i' then (1 : ℤ) else 0
      | .inl i, .inr (.inl u) => if u.1 ∈ S i then (-1 : ℤ) else 0
      | .inl i, .inr (.inr u) => if u.1 ∈ S i then (-1 : ℤ) else 0
      | .inr (), .inl _ => 0
      | .inr (), .inr (.inl _) => 0
      | .inr (), .inr (.inr _) => 1) = Matrix.fromCols B A₁ := by
    ext r c
    rcases r with i | ⟨⟩ <;> rcases c with i' | (u | u) <;>
      simp [B, A₁, A₀, d]
  rw [heq]
  exact hBA₁

/-- Corollary: the incidence matrix of a laminar family of subsets of `R` together with the
all-ones row is totally unimodular (used for integrality of crossing-supermodular base polyhedra
in Appendix A). -/
theorem laminar_incidence_with_allOnes_isTotallyUnimodular {ι R : Type*} [Finite ι] [Finite R]
    [DecidableEq R] (S : ι → Finset R) (hlam : IsLaminarFamily S) :
    (Matrix.of fun (r : ι ⊕ Unit) (v : R) =>
      match r with
      | .inl i => if v ∈ S i then (1 : ℤ) else 0
      | .inr () => 1).IsTotallyUnimodular := by
  let _ : Fintype R := Fintype.ofFinite R
  have hA₀ := laminar_with_allOnes_isTotallyUnimodular (Finset.univ : Finset R) S hlam
  have hsub := hA₀.submatrix id
    (fun v : R => Sum.inr (⟨v, Finset.mem_univ v⟩ : (Finset.univ : Finset R)))
  convert hsub using 1
  ext r v
  cases r <;> rfl

end LaminarTU

end Papers.arxiv_0910_0281
