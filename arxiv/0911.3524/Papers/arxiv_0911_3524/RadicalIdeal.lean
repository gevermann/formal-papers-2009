module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Papers.arxiv_0911_3524.DualCellular
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Cell Product Ideals, Index Sets, and Nilpotency of `I^Λ`

Formalizes the cell-product ideal constructions and index-set partitions of Section 4
of Yanbo Li, *Radicals of symmetric cellular algebras* (`arXiv:0911.3524v1`),
together with the ring-general square-zero nilpotency of `I^λ` and `I^Λ`, inclusion in the
Jacobson radical `Ring.jacobson A`, and non-vanishing of `I^λ` for nonempty cells, proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Algebra.WeakCellularBasis`, `LinearMap.IsSymmetricPerfTrace`, `Ideal`, `Ring.jacobson`).

## Main declarations

* `Papers.«arxiv-0911.3524».cellProdIdeal`, `Papers.«arxiv-0911.3524».mem_cellProdIdeal_iff`,
  `Papers.«arxiv-0911.3524».basis_mul_dualCellElem_mem_cellProdIdeal`,
  `Papers.«arxiv-0911.3524».cellProdIdeal_le_iff`,
  `Papers.«arxiv-0911.3524».mem_cellProdIdeal_iff_exists_sum`: two-sided cell product ideal `I^λ`
  (Lemma 4.1).
* `Papers.«arxiv-0911.3524».dualCellProdIdeal`,
  `Papers.«arxiv-0911.3524».mem_dualCellProdIdeal_iff`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_basis_mem_dualCellProdIdeal`,
  `Papers.«arxiv-0911.3524».dualCellProdIdeal_le_iff`,
  `Papers.«arxiv-0911.3524».mem_dualCellProdIdeal_iff_exists_sum`: dual cell product ideal
  `I_D^λ`.
* `Papers.«arxiv-0911.3524».zeroScalarIdeal`, `Papers.«arxiv-0911.3524».dualZeroScalarIdeal`,
  `Papers.«arxiv-0911.3524».radicalSubIdeal`: the two-sided ideals `I^Λ`, `I_D^Λ`, and
  `I = I^Λ + I_D^Λ`.
* `Papers.«arxiv-0911.3524».lambdaZero`, `Papers.«arxiv-0911.3524».lambdaOne`,
  `Papers.«arxiv-0911.3524».lambdaTwo`, `Papers.«arxiv-0911.3524».lambdaThree`,
  `Papers.«arxiv-0911.3524».lambdaFour`: cell-index subsets `Λ_0, Λ_1, Λ_2, Λ_3, Λ_4`.
* `Papers.«arxiv-0911.3524».cellProdIdeal_le_geDualSpan`,
  `Papers.«arxiv-0911.3524».dualCellProdIdeal_le_geDualSpan`,
  `basis_mul_dualCellElem_mul_basis_mul_dualCellElem_eq_zero_of_cellScalar_eq_zero`,
  `Papers.«arxiv-0911.3524».cellProdIdeal_sq_eq_bot`,
  `Papers.«arxiv-0911.3524».cellProdIdeal_le_jacobson_of_cellScalar_eq_zero`,
  `Papers.«arxiv-0911.3524».zeroScalarIdeal_sq_eq_bot`,
  `Papers.«arxiv-0911.3524».zeroScalarIdeal_le_jacobson`,
  `Papers.«arxiv-0911.3524».cellProdIdeal_ne_bot_of_nonempty`: square-zero nilpotency
  `(I^Λ)^2 = 0` and Jacobson radical inclusion `I^Λ ≤ rad A` over any commutative ring `R`, plus
  non-vanishing of `I^λ` for nonempty cells over nontrivial `R`.

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 4):
  * Lemma 4.1 (`main.tex:480-499`)
  * Definitions of `I^Λ`, `I_D^λ`, `I_D^Λ`, `I`, and `Λ_1..Λ_4` (`main.tex:501-512`)
  * Proof of `(I^Λ)^2 = 0` in Theorem 4.2(1) (`main.tex:536-563`)
  * Non-vanishing `I^λ ≠ 0` in Corollary 5.1 `(1) ⇒ (2)` (`main.tex:731-733`)
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule Algebra

section RadicalIdeals

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

private def mkTwoSidedSpanIdeal {S : Set A} (hL : ∀ a : A, ∀ y ∈ S, a * y ∈ span R S)
    (hR : ∀ a : A, ∀ y ∈ S, y * a ∈ span R S) :
    Σ' I : Ideal A, I.IsTwoSided ∧ ∀ x, x ∈ I ↔ x ∈ span R S :=
  let I : Ideal A :=
    { carrier := span R S
      add_mem' := (span R S).add_mem
      zero_mem' := (span R S).zero_mem
      smul_mem' := fun a _ hx ↦ Submodule.span_induction (hx := hx)
        (p := fun y _ ↦ a * y ∈ span R S) (hL a) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [mul_smul_comm]; exact smul_mem _ r h₁) }
  ⟨I, { mul_mem_of_left := fun {x} b hx ↦ Submodule.span_induction (hx := hx)
          (p := fun y _ ↦ y * b ∈ span R S) (hR b) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun r _ _ h₁ ↦ by rw [smul_mul_assoc]; exact smul_mem _ r h₁) },
    fun _ ↦ Iff.rfl⟩

private noncomputable def cellProdIdealAux (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :=
  mkTwoSidedSpanIdeal (R := R)
    (S := {x | ∃ s v u : M lam, x = c.basis ⟨lam, s, v⟩ * dualCellElem c hτ lam v u})
    (fun a _ hy ↦ by
      obtain ⟨s, v, u, rfl⟩ := hy
      have hkill := mul_dualCellElem_eq_zero_of_mem_lowerSpan c hτ
        (c.mul_basis_sub_sum_mem a lam s v) v u
      rw [sub_mul, sub_eq_zero, Finset.sum_mul] at hkill; rw [← mul_assoc, hkill]
      exact sum_mem fun s' _ ↦ by
        rw [smul_mul_assoc]; exact smul_mem _ _ (subset_span ⟨s', v, u, rfl⟩))
    (fun a _ hy ↦ by
      obtain ⟨s, v, u, rfl⟩ := hy
      have hkill := basis_mul_eq_zero_of_mem_upperDualSpan c hτ s v
        (dualCellElem_mul_sub_sum_mem c hτ a lam v u)
      rw [mul_sub, sub_eq_zero, Finset.mul_sum] at hkill; rw [mul_assoc, hkill]
      exact sum_mem fun u' _ ↦ by
        rw [mul_smul_comm]; exact smul_mem _ _ (subset_span ⟨s, v, u', rfl⟩))

/-- The two-sided ideal `I^λ` of `A` spanned over `R` by `{C_{S, V}^λ * D_{V, U}^λ | S, V, U}`. -/
noncomputable def cellProdIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) : Ideal A :=
  (cellProdIdealAux c hτ lam).1

instance instIsTwoSidedCellProdIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) : (cellProdIdeal c hτ lam).IsTwoSided :=
  (cellProdIdealAux c hτ lam).2.1

theorem mem_cellProdIdeal_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (x : A) :
    x ∈ cellProdIdeal c hτ lam ↔
      x ∈ span R {y | ∃ s v u : M lam, y = c.basis ⟨lam, s, v⟩ * dualCellElem c hτ lam v u} :=
  (cellProdIdealAux c hτ lam).2.2 x

theorem basis_mul_dualCellElem_mem_cellProdIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s v u : M lam) :
    c.basis ⟨lam, s, v⟩ * dualCellElem c hτ lam v u ∈ cellProdIdeal c hτ lam :=
  (mem_cellProdIdeal_iff c hτ lam _).mpr (subset_span ⟨s, v, u, rfl⟩)

theorem cellProdIdeal_le_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (J : Ideal A) :
    cellProdIdeal c hτ lam ≤ J ↔
      ∀ s v u : M lam, c.basis ⟨lam, s, v⟩ * dualCellElem c hτ lam v u ∈ J :=
  ⟨fun h s v u ↦ h (basis_mul_dualCellElem_mem_cellProdIdeal c hτ lam s v u),
   fun h _ hx ↦ (Submodule.span_le (R := R) (M := A) (p := J.restrictScalars R)).mpr
     (fun _ hm ↦ by obtain ⟨s, v, u, rfl⟩ := hm; exact h s v u)
     ((mem_cellProdIdeal_iff c hτ lam _).mp hx)⟩

/-- Explicit `R`-linear expansion of elements of `I^λ` for any fixed `v ∈ M(λ)`. -/
theorem mem_cellProdIdeal_iff_exists_sum (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (v : M lam) (x : A) :
    x ∈ cellProdIdeal c hτ lam ↔
      ∃ r : M lam → M lam → R,
        x = ∑ s : M lam, ∑ u : M lam,
          r s u • (c.basis ⟨lam, s, v⟩ * dualCellElem c hτ lam v u) := by
  rw [mem_cellProdIdeal_iff, show {y | ∃ s v' u : M lam, y = c.basis ⟨lam, s, v'⟩ *
      dualCellElem c hτ lam v' u} = Set.range (fun p : M lam × M lam ↦
      c.basis ⟨lam, p.1, v⟩ * dualCellElem c hτ lam v p.2) from Set.ext fun _ ↦
    ⟨fun ⟨s, v', u, hy⟩ ↦
        ⟨(s, u), (basis_mul_dualCellElem_indep c hτ lam s v v' u).trans hy.symm⟩,
     fun ⟨⟨s, u⟩, hy⟩ ↦ ⟨s, v, u, hy.symm⟩⟩, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨fun s u ↦ f (s, u), hf.symm.trans (Fintype.sum_prod_type _)⟩,
    fun ⟨r, hr⟩ ↦ ⟨fun p ↦ r p.1 p.2, (Fintype.sum_prod_type _).trans hr.symm⟩⟩

private noncomputable def dualCellProdIdealAux (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :=
  mkTwoSidedSpanIdeal (R := R)
    (S := {x | ∃ u v s : M lam, x = dualCellElem c hτ lam u v * c.basis ⟨lam, v, s⟩})
    (fun a _ hy ↦ by
      obtain ⟨u, v, s, rfl⟩ := hy
      have hkill := mul_basis_eq_zero_of_mem_upperDualSpan c hτ v s
        (mul_dualCellElem_sub_sum_mem c hτ a lam u v)
      rw [sub_mul, sub_eq_zero, Finset.sum_mul] at hkill; rw [← mul_assoc, hkill]
      exact sum_mem fun u' _ ↦ by
        rw [smul_mul_assoc]; exact smul_mem _ _ (subset_span ⟨u', v, s, rfl⟩))
    (fun a _ hy ↦ by
      obtain ⟨u, v, s, rfl⟩ := hy
      have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
        (c.basis_mul_sub_sum_mem a lam v s) u v
      rw [mul_sub, sub_eq_zero, Finset.mul_sum] at hkill; rw [mul_assoc, hkill]
      exact sum_mem fun s' _ ↦ by
        rw [mul_smul_comm]; exact smul_mem _ _ (subset_span ⟨u, v, s', rfl⟩))

/-- The two-sided ideal `I_D^λ` of `A` spanned over `R` by `{D_{U, V}^λ * C_{V, S}^λ | U, V, S}`.
-/
noncomputable def dualCellProdIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) : Ideal A :=
  (dualCellProdIdealAux c hτ lam).1

instance instIsTwoSidedDualCellProdIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) : (dualCellProdIdeal c hτ lam).IsTwoSided :=
  (dualCellProdIdealAux c hτ lam).2.1

theorem mem_dualCellProdIdeal_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (x : A) :
    x ∈ dualCellProdIdeal c hτ lam ↔
      x ∈ span R {y | ∃ u v s : M lam, y = dualCellElem c hτ lam u v * c.basis ⟨lam, v, s⟩} :=
  (dualCellProdIdealAux c hτ lam).2.2 x

theorem dualCellElem_mul_basis_mem_dualCellProdIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (u v s : M lam) :
    dualCellElem c hτ lam u v * c.basis ⟨lam, v, s⟩ ∈ dualCellProdIdeal c hτ lam :=
  (mem_dualCellProdIdeal_iff c hτ lam _).mpr (subset_span ⟨u, v, s, rfl⟩)

theorem dualCellProdIdeal_le_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (J : Ideal A) :
    dualCellProdIdeal c hτ lam ≤ J ↔
      ∀ u v s : M lam, dualCellElem c hτ lam u v * c.basis ⟨lam, v, s⟩ ∈ J :=
  ⟨fun h u v s ↦ h (dualCellElem_mul_basis_mem_dualCellProdIdeal c hτ lam u v s),
   fun h _ hx ↦ (Submodule.span_le (R := R) (M := A) (p := J.restrictScalars R)).mpr
     (fun _ hm ↦ by obtain ⟨u, v, s, rfl⟩ := hm; exact h u v s)
     ((mem_dualCellProdIdeal_iff c hτ lam _).mp hx)⟩

/-- Explicit `R`-linear expansion of elements of `I_D^λ` for any fixed `v ∈ M(λ)`. -/
theorem mem_dualCellProdIdeal_iff_exists_sum (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (v : M lam) (x : A) :
    x ∈ dualCellProdIdeal c hτ lam ↔
      ∃ r : M lam → M lam → R,
        x = ∑ u : M lam, ∑ s : M lam,
          r u s • (dualCellElem c hτ lam u v * c.basis ⟨lam, v, s⟩) := by
  rw [mem_dualCellProdIdeal_iff, show {y | ∃ u v' s : M lam, y = dualCellElem c hτ lam u v' *
      c.basis ⟨lam, v', s⟩} = Set.range (fun p : M lam × M lam ↦
      dualCellElem c hτ lam p.1 v * c.basis ⟨lam, v, p.2⟩) from Set.ext fun _ ↦
    ⟨fun ⟨u, v', s, hy⟩ ↦
        ⟨(u, s), (dualCellElem_mul_basis_indep c hτ lam u v v' s).trans hy.symm⟩,
     fun ⟨⟨u, s⟩, hy⟩ ↦ ⟨u, v, s, hy.symm⟩⟩, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨fun u s ↦ f (u, s), hf.symm.trans (Fintype.sum_prod_type _)⟩,
    fun ⟨r, hr⟩ ↦ ⟨fun p ↦ r p.1 p.2, (Fintype.sum_prod_type _).trans hr.symm⟩⟩

private theorem isTwoSided_iSup {ι : Sort*} (f : ι → Ideal A) [∀ i, (f i).IsTwoSided] :
    (⨆ i, f i).IsTwoSided where
  mul_mem_of_left {x} b hx := by
    let J : Ideal A :=
      { carrier := {y | y * b ∈ ⨆ i, f i}
        add_mem' := fun hy hz ↦ by dsimp at hy hz ⊢; rw [add_mul]; exact add_mem hy hz
        zero_mem' := by simp
        smul_mem' := fun a _ hy ↦ by
          dsimp at hy ⊢; rw [mul_assoc]; exact Ideal.mul_mem_left _ a hy }
    have hle : (⨆ i, f i) ≤ J :=
      iSup_le fun i y hy ↦ le_iSup f i (Ideal.mul_mem_right b (f i) hy)
    exact hle hx

/-- The sum `I^Λ = ∑_{λ : k_{λ, τ} = 0} I^λ` of cell product ideals with vanishing cell scalar. -/
noncomputable def zeroScalarIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Ideal A :=
  ⨆ (lam : Λ) (_ : cellScalar c hτ lam = 0), cellProdIdeal c hτ lam

theorem zeroScalarIdeal_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    zeroScalarIdeal c hτ = ⨆ (lam : Λ) (_ : cellScalar c hτ lam = 0), cellProdIdeal c hτ lam := by
  rfl

instance instIsTwoSidedZeroScalarIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : (zeroScalarIdeal c hτ).IsTwoSided := by
  rw [zeroScalarIdeal_def]
  have _ (lam : Λ) : (⨆ (_ : cellScalar c hτ lam = 0), cellProdIdeal c hτ lam).IsTwoSided :=
    isTwoSided_iSup _
  exact isTwoSided_iSup _

theorem cellProdIdeal_le_zeroScalarIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (h : cellScalar c hτ lam = 0) :
    cellProdIdeal c hτ lam ≤ zeroScalarIdeal c hτ := by
  rw [zeroScalarIdeal_def]
  exact le_iSup₂ (f := fun μ (_ : cellScalar c hτ μ = 0) ↦ cellProdIdeal c hτ μ) lam h

theorem zeroScalarIdeal_le_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (J : Ideal A) :
    zeroScalarIdeal c hτ ≤ J ↔
      ∀ lam : Λ, cellScalar c hτ lam = 0 → cellProdIdeal c hτ lam ≤ J :=
  ⟨fun h lam hlam ↦ (cellProdIdeal_le_zeroScalarIdeal c hτ hlam).trans h,
   fun h ↦ by rw [zeroScalarIdeal_def]; exact iSup₂_le h⟩

/-- The sum `I_D^Λ = ∑_{λ : k_{λ, τ} = 0} I_D^λ` of dual cell product ideals with `k_{λ, τ} = 0`.
-/
noncomputable def dualZeroScalarIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Ideal A :=
  ⨆ (lam : Λ) (_ : cellScalar c hτ lam = 0), dualCellProdIdeal c hτ lam

theorem dualZeroScalarIdeal_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    dualZeroScalarIdeal c hτ =
      ⨆ (lam : Λ) (_ : cellScalar c hτ lam = 0), dualCellProdIdeal c hτ lam := by
  rfl

instance instIsTwoSidedDualZeroScalarIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : (dualZeroScalarIdeal c hτ).IsTwoSided := by
  rw [dualZeroScalarIdeal_def]
  have _ (lam : Λ) : (⨆ (_ : cellScalar c hτ lam = 0), dualCellProdIdeal c hτ lam).IsTwoSided :=
    isTwoSided_iSup _
  exact isTwoSided_iSup _

theorem dualCellProdIdeal_le_dualZeroScalarIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (h : cellScalar c hτ lam = 0) :
    dualCellProdIdeal c hτ lam ≤ dualZeroScalarIdeal c hτ := by
  rw [dualZeroScalarIdeal_def]
  exact le_iSup₂ (f := fun μ (_ : cellScalar c hτ μ = 0) ↦ dualCellProdIdeal c hτ μ) lam h

theorem dualZeroScalarIdeal_le_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (J : Ideal A) :
    dualZeroScalarIdeal c hτ ≤ J ↔
      ∀ lam : Λ, cellScalar c hτ lam = 0 → dualCellProdIdeal c hτ lam ≤ J :=
  ⟨fun h lam hlam ↦ (dualCellProdIdeal_le_dualZeroScalarIdeal c hτ hlam).trans h,
   fun h ↦ by rw [dualZeroScalarIdeal_def]; exact iSup₂_le h⟩

/-- The combined two-sided ideal `I = I^Λ + I_D^Λ`. -/
noncomputable def radicalSubIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Ideal A :=
  zeroScalarIdeal c hτ ⊔ dualZeroScalarIdeal c hτ

theorem radicalSubIdeal_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    radicalSubIdeal c hτ = zeroScalarIdeal c hτ ⊔ dualZeroScalarIdeal c hτ := by
  rfl

instance instIsTwoSidedRadicalSubIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : (radicalSubIdeal c hτ).IsTwoSided where
  mul_mem_of_left b hx := by
    rw [radicalSubIdeal_def, Submodule.mem_sup] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨y * b, Ideal.mul_mem_right b _ hy, z * b, Ideal.mul_mem_right b _ hz,
      (add_mul y z b).symm⟩

omit [DecidableEq Λ] in
/-- Cell-index subset `Λ_0 = {λ ∈ Λ | Φ_λ ≠ 0}`. -/
noncomputable def lambdaZero (c : WeakCellularBasis R A M) : Finset Λ :=
  @Finset.filter Λ (fun lam ↦ c.cellForm lam ≠ 0) (Classical.decPred _) Finset.univ

omit [DecidableEq Λ] in
theorem lambdaZero_def (c : WeakCellularBasis R A M) :
    lambdaZero c =
      @Finset.filter Λ (fun lam ↦ c.cellForm lam ≠ 0) (Classical.decPred _) Finset.univ := by
  rfl

omit [DecidableEq Λ] in
@[simp, grind =]
theorem mem_lambdaZero (c : WeakCellularBasis R A M) (lam : Λ) :
    lam ∈ lambdaZero c ↔ c.cellForm lam ≠ 0 := by
  rw [lambdaZero_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

omit [DecidableEq Λ] in
/-- Cell-index subset `Λ_1 = {λ ∈ Λ | rad λ = 0}`. -/
noncomputable def lambdaOne (c : WeakCellularBasis R A M) : Finset Λ :=
  @Finset.filter Λ (fun lam ↦ c.cellRadical lam = ⊥) (Classical.decPred _) Finset.univ

omit [DecidableEq Λ] in
theorem lambdaOne_def (c : WeakCellularBasis R A M) :
    lambdaOne c =
      @Finset.filter Λ (fun lam ↦ c.cellRadical lam = ⊥) (Classical.decPred _) Finset.univ := by
  rfl

omit [DecidableEq Λ] in
@[simp, grind =]
theorem mem_lambdaOne (c : WeakCellularBasis R A M) (lam : Λ) :
    lam ∈ lambdaOne c ↔ c.cellRadical lam = ⊥ := by
  rw [lambdaOne_def, @Finset.mem_filter _ _ (Classical.decPred _)]; simp

/-- Cell-index subset `Λ_2 = Λ_0 \ Λ_1`. -/
noncomputable def lambdaTwo (c : WeakCellularBasis R A M) : Finset Λ :=
  lambdaZero c \ lambdaOne c

theorem lambdaTwo_def (c : WeakCellularBasis R A M) :
    lambdaTwo c = lambdaZero c \ lambdaOne c := by
  rfl

@[simp, grind =]
theorem mem_lambdaTwo (c : WeakCellularBasis R A M) (lam : Λ) :
    lam ∈ lambdaTwo c ↔ c.cellForm lam ≠ 0 ∧ c.cellRadical lam ≠ ⊥ := by
  rw [lambdaTwo_def]; simp

/-- Cell-index subset `Λ_3 = Λ \ Λ_0`. -/
noncomputable def lambdaThree (c : WeakCellularBasis R A M) : Finset Λ :=
  Finset.univ \ lambdaZero c

theorem lambdaThree_def (c : WeakCellularBasis R A M) :
    lambdaThree c = Finset.univ \ lambdaZero c := by
  rfl

@[simp, grind =]
theorem mem_lambdaThree (c : WeakCellularBasis R A M) (lam : Λ) :
    lam ∈ lambdaThree c ↔ c.cellForm lam = 0 := by
  rw [lambdaThree_def]; simp

/-- Cell-index subset `Λ_4 = {λ ∈ Λ_1 | k_{λ, τ} = 0}`. -/
noncomputable def lambdaFour (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Finset Λ :=
  @Finset.filter Λ (fun lam ↦ cellScalar c hτ lam = 0) (Classical.decPred _) (lambdaOne c)

theorem lambdaFour_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    lambdaFour c hτ =
      @Finset.filter Λ (fun lam ↦ cellScalar c hτ lam = 0)
        (Classical.decPred _) (lambdaOne c) := by
  rfl

@[simp, grind =]
theorem mem_lambdaFour (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    lam ∈ lambdaFour c hτ ↔ c.cellRadical lam = ⊥ ∧ cellScalar c hτ lam = 0 := by
  rw [lambdaFour_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_lambdaOne]

end RadicalIdeals

section NilpotencyAndJacobson

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Inclusion `I^λ ≤ A_D(≥ λ)` as `R`-submodules of `A`. -/
theorem cellProdIdeal_le_geDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    (cellProdIdeal c hτ lam).restrictScalars R ≤ geDualSpan c hτ lam := by
  intro x hx
  rw [Submodule.restrictScalars_mem, mem_cellProdIdeal_iff] at hx
  exact (Submodule.span_le.mpr fun _ hm ↦ by
    obtain ⟨s, v, u, rfl⟩ := hm
    exact mul_mem_geDualSpan c hτ (c.basis ⟨lam, s, v⟩)
      (dualCellElem_mem_geDualSpan c hτ le_rfl v u)) hx

/-- Inclusion `I_D^λ ≤ A_D(≥ λ)` as `R`-submodules of `A`. -/
theorem dualCellProdIdeal_le_geDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    (dualCellProdIdeal c hτ lam).restrictScalars R ≤ geDualSpan c hτ lam := by
  intro x hx
  rw [Submodule.restrictScalars_mem, mem_dualCellProdIdeal_iff] at hx
  exact (Submodule.span_le.mpr fun _ hm ↦ by
    obtain ⟨u, v, s, rfl⟩ := hm
    exact mem_geDualSpan_mul c hτ (c.basis ⟨lam, v, s⟩)
      (dualCellElem_mem_geDualSpan c hτ le_rfl u v)) hx

/-- Inclusion `A_D(≥ μ) ≤ A_D(> λ)` whenever `λ < μ`. -/
theorem geDualSpan_le_upperDualSpan_of_lt (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam μ : Λ} (h : lam < μ) :
    geDualSpan c hτ μ ≤ upperDualSpan c hτ lam := by
  rw [geDualSpan_def, upperDualSpan_def]
  exact span_mono <| Set.image_mono fun i (hi : μ ≤ OrderDual.ofDual i.1) ↦ lt_of_lt_of_le h hi

/-- Vanishing of generator products `(C_{s₁,t}^λ * D_{t,s₂}^λ) * (C_{u₁,v}^μ * D_{v,u₂}^μ)`
whenever `k_{λ, τ} = 0`. -/
theorem basis_mul_dualCellElem_mul_basis_mul_dualCellElem_eq_zero_of_cellScalar_eq_zero
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace)
    {lam μ : Λ} (s₁ t s₂ : M lam) (u₁ v u₂ : M μ) (hlam : cellScalar c hτ lam = 0) :
    (c.basis ⟨lam, s₁, t⟩ * dualCellElem c hτ lam t s₂) *
      (c.basis ⟨μ, u₁, v⟩ * dualCellElem c hτ μ v u₂) = 0 := by
  by_cases h1 : lam ≤ μ
  · by_cases h2 : μ ≤ lam
    · obtain rfl : lam = μ := le_antisymm h1 h2
      by_cases hs : s₂ = u₁
      · subst hs
        rw [← mul_assoc, basis_mul_dualCellElem_mul_basis_mul_dualCellElem,
          ← cellScalar_eq_sum c hτ v, hlam, zero_smul]
      · rw [mul_assoc (c.basis ⟨lam, s₁, t⟩), ← mul_assoc (dualCellElem c hτ lam t s₂),
          dualCellElem_mul_basis_eq_zero_of_ne c hτ hs, zero_mul, mul_zero]
    · have hmem1 : c.basis ⟨μ, u₁, v⟩ * dualCellElem c hτ μ v u₂ ∈ geDualSpan c hτ μ :=
        cellProdIdeal_le_geDualSpan c hτ μ
          (basis_mul_dualCellElem_mem_cellProdIdeal c hτ μ u₁ v u₂)
      have hmem2 : dualCellElem c hτ lam t s₂ *
          (c.basis ⟨μ, u₁, v⟩ * dualCellElem c hτ μ v u₂) ∈ upperDualSpan c hτ lam :=
        geDualSpan_le_upperDualSpan_of_lt c hτ (lt_of_le_not_ge h1 h2)
          (mul_mem_geDualSpan c hτ _ hmem1)
      rw [mul_assoc]
      exact basis_mul_eq_zero_of_mem_upperDualSpan c hτ s₁ t hmem2
  · rw [mul_assoc (c.basis ⟨lam, s₁, t⟩), ← mul_assoc (dualCellElem c hτ lam t s₂),
      dualCellElem_mul_basis_eq_zero_of_not_le c hτ t s₂ u₁ v h1, zero_mul, mul_zero]

/-- Product vanishing `I^λ * I^μ = ⊥` whenever `k_{λ, τ} = 0`. -/
theorem cellProdIdeal_mul_eq_bot_of_cellScalar_eq_zero (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hk : cellScalar c hτ lam = 0)
    (μ : Λ) :
    cellProdIdeal c hτ lam * cellProdIdeal c hτ μ = ⊥ := by
  refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
  rw [Ideal.mem_bot]
  rw [mem_cellProdIdeal_iff] at hx hy
  induction hx using Submodule.span_induction with
  | mem _ hx' =>
    obtain ⟨s₁, t, s₂, rfl⟩ := hx'
    induction hy using Submodule.span_induction with
    | mem _ hy' =>
      obtain ⟨u₁, v, u₂, rfl⟩ := hy'
      exact basis_mul_dualCellElem_mul_basis_mul_dualCellElem_eq_zero_of_cellScalar_eq_zero
        c hτ s₁ t s₂ u₁ v u₂ hk
    | zero => rw [mul_zero]
    | add _ _ _ _ h₁ h₂ => rw [mul_add, h₁, h₂, add_zero]
    | smul r _ _ h₁ => rw [mul_smul_comm, h₁, smul_zero]
  | zero => rw [zero_mul]
  | add _ _ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
  | smul r _ _ h₁ => rw [smul_mul_assoc, h₁, smul_zero]

/-- Square-zero nilpotency `(I^λ)^2 = ⊥` whenever `k_{λ, τ} = 0`. -/
theorem cellProdIdeal_sq_eq_bot (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hk : cellScalar c hτ lam = 0) :
    cellProdIdeal c hτ lam ^ 2 = ⊥ := by
  rw [Submodule.pow_succ, Submodule.pow_one]
  exact cellProdIdeal_mul_eq_bot_of_cellScalar_eq_zero c hτ hk lam

private theorem le_jacobson_of_sq_eq_bot {J : Ideal A} (hJ : J ^ 2 = ⊥) :
    J ≤ Ring.jacobson A := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  have hnil : IsNilpotent (y * x) := ⟨2, by
    have hmem : (y * x) ^ 2 ∈ J ^ 2 := Ideal.pow_mem_pow (J.mul_mem_left y hx) 2
    rwa [hJ, Ideal.mem_bot] at hmem⟩
  obtain ⟨u, hu⟩ := hnil.isUnit_add_one
  refine ⟨↑u⁻¹, ?_⟩
  have hmul : (↑u⁻¹ : A) * y * x + ↑u⁻¹ - 1 = ↑u⁻¹ * (y * x + 1) - 1 := by
    rw [mul_add, mul_one, mul_assoc]
  rw [hmul, ← hu, Units.inv_mul, sub_self]
  exact Submodule.zero_mem ⊥

/-- Inclusion `I^λ ≤ rad A` whenever `k_{λ, τ} = 0`. -/
theorem cellProdIdeal_le_jacobson_of_cellScalar_eq_zero (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hk : cellScalar c hτ lam = 0) :
    cellProdIdeal c hτ lam ≤ Ring.jacobson A :=
  le_jacobson_of_sq_eq_bot (cellProdIdeal_sq_eq_bot c hτ hk)

/-- Square-zero nilpotency `(I^Λ)^2 = ⊥` over any commutative ring `R`. -/
theorem zeroScalarIdeal_sq_eq_bot (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    zeroScalarIdeal c hτ ^ 2 = ⊥ := by
  rw [Submodule.pow_succ, Submodule.pow_one, zeroScalarIdeal_def, Ideal.iSup_mul]
  refine iSup_eq_bot.mpr fun lam ↦ ?_
  rw [Ideal.iSup_mul]
  refine iSup_eq_bot.mpr fun hlam ↦ ?_
  rw [Ideal.mul_iSup]
  refine iSup_eq_bot.mpr fun μ ↦ ?_
  rw [Ideal.mul_iSup]
  refine iSup_eq_bot.mpr fun _ ↦ ?_
  exact cellProdIdeal_mul_eq_bot_of_cellScalar_eq_zero c hτ hlam μ

/-- Inclusion `I^Λ ≤ rad A` over any commutative ring `R`. -/
theorem zeroScalarIdeal_le_jacobson (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    zeroScalarIdeal c hτ ≤ Ring.jacobson A :=
  le_jacobson_of_sq_eq_bot (zeroScalarIdeal_sq_eq_bot c hτ)

/-- Non-vanishing of `C_{s, t}^λ * D_{t, s}^λ` over any nontrivial commutative ring `R`. -/
theorem basis_mul_dualCellElem_ne_zero [Nontrivial R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (s t : M lam) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t s ≠ 0 := by
  intro h0
  have h1 := congr_arg τ h0
  rw [apply_basis_mul_dualCellElem_same, map_zero] at h1
  simp at h1

/-- Non-vanishing of `I^λ` when `M(λ)` is nonempty and `R` is nontrivial. -/
theorem cellProdIdeal_ne_bot_of_nonempty [Nontrivial R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hne : Nonempty (M lam)) :
    cellProdIdeal c hτ lam ≠ ⊥ := by
  obtain ⟨s⟩ := hne
  intro hbot
  have hmem := basis_mul_dualCellElem_mem_cellProdIdeal c hτ lam s s s
  rw [hbot, Ideal.mem_bot] at hmem
  exact basis_mul_dualCellElem_ne_zero c hτ s s hmem

end NilpotencyAndJacobson

end Papers.arxiv_0911_3524
