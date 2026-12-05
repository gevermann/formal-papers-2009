module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_3524.DualCellularRing
public import Papers.arxiv_0911_3524.RadicalIdeal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Main Radical Theorem and Corollaries for Symmetric Cellular Algebras

Formalizes Theorem 4.2 (items (1)–(4)) and Corollaries 4.3 and 4.4 of Section 4
of Yanbo Li, *Radicals of symmetric cellular algebras* (`arXiv:0911.3524v1`,
`main.tex:516-660`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Algebra.WeakCellularBasis`, `LinearMap.IsSymmetricPerfTrace`, `Ideal`,
`Ring.jacobson`).

## Main declarations

* `Papers.«arxiv-0911.3524».dualZeroScalarIdeal_sq_eq_bot`,
  `Papers.«arxiv-0911.3524».mul_mul_eq_zero_of_mem_radicalSubIdeal`,
  `Papers.«arxiv-0911.3524».radicalSubIdeal_cube_eq_bot`,
  `Papers.«arxiv-0911.3524».radicalSubIdeal_le_jacobson`: Theorem 4.2(1).
* `Papers.«arxiv-0911.3524».basis_mul_dualCellElem_eq_smul_of_isSymmetricPerfTrace`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_basis_eq_smul_of_isSymmetricPerfTrace`,
  `Papers.«arxiv-0911.3524».cellProdIdeal_eq_of_isSymmetricPerfTrace`,
  `Papers.«arxiv-0911.3524».dualCellProdIdeal_eq_of_isSymmetricPerfTrace`,
  `Papers.«arxiv-0911.3524».cellScalar_eq_zero_iff_of_isSymmetricPerfTrace`,
  `Papers.«arxiv-0911.3524».radicalSubIdeal_eq_of_isSymmetricPerfTrace`: Theorem 4.2(2).
* `Papers.«arxiv-0911.3524».finrank_radicalSubIdeal_ge`,
  `Papers.«arxiv-0911.3524».sum_sq_finrank_simpleQuotient_add_le`,
  `Papers.«arxiv-0911.3524».sum_sq_finrank_simpleQuotient_sub_le`: Theorem 4.2(3)–(4).
* `Papers.«arxiv-0911.3524».basis_mem_jacobson_of_isMin`,
  `Papers.«arxiv-0911.3524».cellLayerSpan_le_jacobson_of_isMin`,
  `Papers.«arxiv-0911.3524».cellLayerSpan_le_jacobson_of_isMin_of_symmetric`: Corollary 4.3.
* `Papers.«arxiv-0911.3524».cellScalar_eq_zero_of_mem_jacobson`: Corollary 4.4.

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 4, lines 516–660):
  * Theorem 4.2 (`main.tex:517-630`), Corollary 4.3 (`main.tex:634-644`),
    Corollary 4.4 (`main.tex:646-660`).
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule Algebra
open scoped Matrix

section NilpotencyCube

variable {R A Λ : Type*} [CommRing R] [IsReduced R] [Ring A] [Algebra R A] [PartialOrder Λ]
  [Fintype Λ] [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

omit [IsReduced R] in
private theorem span_triple_eq_zero {S₁ S₂ S₃ : Set A} {x y z : A}
    (hx : x ∈ span R S₁) (hy : y ∈ span R S₂) (hz : z ∈ span R S₃)
    (h : ∀ a ∈ S₁, ∀ b ∈ S₂, ∀ d ∈ S₃, a * b * d = 0) : x * y * z = 0 :=
  Submodule.span_induction (fun a ha ↦ Submodule.span_induction (fun b hb ↦
    Submodule.span_induction (h a ha b hb) (mul_zero _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
      (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hz)
    (by rw [mul_zero, zero_mul]) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [mul_smul_comm, smul_mul_assoc, h₁, smul_zero]) hy)
    (by rw [zero_mul, zero_mul]) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, add_mul, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [smul_mul_assoc, smul_mul_assoc, h₁, smul_zero]) hx

/-- Vanishing of generator products `(D_{s₁,t}^λ * C_{t,s₂}^λ) * (D_{u₁,v}^μ * C_{v,u₂}^μ)`
whenever `k_{λ, τ} = 0` over a reduced commutative ring `R`. -/
theorem dualCellElem_mul_basis_mul_dualCellElem_mul_basis_eq_zero_of_cellScalar_eq_zero
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace)
    {lam μ : Λ} (s₁ t s₂ : M lam) (u₁ v u₂ : M μ) (hlam : cellScalar c hτ lam = 0) :
    (dualCellElem c hτ lam s₁ t * c.basis ⟨lam, t, s₂⟩) *
      (dualCellElem c hτ μ u₁ v * c.basis ⟨μ, v, u₂⟩) = 0 := by
  by_cases h1 : μ ≤ lam
  · by_cases h2 : lam ≤ μ
    · obtain rfl : μ = lam := le_antisymm h1 h2
      by_cases hs : s₂ = u₁
      · subst hs; rw [← mul_assoc, dualCellElem_mul_basis_mul_dualCellElem_mul_basis,
          ← cellScalar_eq_sum c hτ s₂, hlam, zero_smul]
      · rw [mul_assoc (dualCellElem c hτ μ s₁ t), ← mul_assoc (c.basis ⟨μ, t, s₂⟩),
          basis_mul_dualCellElem_eq_zero_of_ne c hτ hs, zero_mul, mul_zero]
    · have hmem := geDualSpan_le_upperDualSpan_of_lt c hτ (lt_of_le_not_ge h1 h2)
        (mem_geDualSpan_mul c hτ (dualCellElem c hτ μ u₁ v) (dualCellProdIdeal_le_geDualSpan
          c hτ lam (dualCellElem_mul_basis_mem_dualCellProdIdeal c hτ lam s₁ t s₂)))
      rw [← mul_assoc]; exact mul_basis_eq_zero_of_mem_upperDualSpan c hτ v u₂ hmem
  · rw [mul_assoc (dualCellElem c hτ lam s₁ t), ← mul_assoc (c.basis ⟨lam, t, s₂⟩),
      basis_mul_dualCellElem_eq_zero_of_not_le c hτ t s₂ u₁ v h1, zero_mul, mul_zero]

/-- Product vanishing `I_D^λ * I_D^μ = ⊥` whenever `k_{λ, τ} = 0` over a reduced ring `R`. -/
theorem dualCellProdIdeal_mul_eq_bot_of_cellScalar_eq_zero (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hk : cellScalar c hτ lam = 0)
    (μ : Λ) : dualCellProdIdeal c hτ lam * dualCellProdIdeal c hτ μ = ⊥ := by
  refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun x hx y hy ↦ Ideal.mem_bot.mpr ?_)
  rw [mem_dualCellProdIdeal_iff] at hx hy
  refine Submodule.span_induction (fun _ ⟨s₁, t, s₂, h1⟩ ↦ Submodule.span_induction
    (fun _ ⟨u₁, v, u₂, h2⟩ ↦ h1 ▸ h2 ▸
      dualCellElem_mul_basis_mul_dualCellElem_mul_basis_eq_zero_of_cellScalar_eq_zero
        c hτ s₁ t s₂ u₁ v u₂ hk) (mul_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hy) (zero_mul y)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [smul_mul_assoc, h₁, smul_zero]) hx

/-- Square-zero nilpotency `(I_D^λ)^2 = ⊥` whenever `k_{λ, τ} = 0` over a reduced ring `R`. -/
theorem dualCellProdIdeal_sq_eq_bot (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hk : cellScalar c hτ lam = 0) :
    dualCellProdIdeal c hτ lam ^ 2 = ⊥ := by
  rw [Submodule.pow_succ, Submodule.pow_one]
  exact dualCellProdIdeal_mul_eq_bot_of_cellScalar_eq_zero c hτ hk lam

/-- Square-zero nilpotency `(I_D^Λ)^2 = ⊥` over any reduced commutative ring `R`. -/
theorem dualZeroScalarIdeal_sq_eq_bot (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : dualZeroScalarIdeal c hτ ^ 2 = ⊥ := by
  rw [Submodule.pow_succ, Submodule.pow_one, dualZeroScalarIdeal_def, Ideal.iSup_mul]
  refine iSup_eq_bot.mpr fun lam ↦ ?_; rw [Ideal.iSup_mul]; refine iSup_eq_bot.mpr fun hlam ↦ ?_
  rw [Ideal.mul_iSup]; refine iSup_eq_bot.mpr fun μ ↦ ?_; rw [Ideal.mul_iSup]
  exact iSup_eq_bot.mpr fun _ ↦ dualCellProdIdeal_mul_eq_bot_of_cellScalar_eq_zero c hτ hlam μ

private theorem le_jacobson_of_pow_eq_bot {J : Ideal A} {n : ℕ} (hJ : J ^ n = ⊥) :
    J ≤ Ring.jacobson A := by
  intro x hx; rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]; intro y
  obtain ⟨u, hu⟩ := IsNilpotent.isUnit_add_one
    ⟨n, Ideal.mem_bot.mp (hJ ▸ Ideal.pow_mem_pow (J.mul_mem_left y hx) n)⟩
  refine ⟨↑u⁻¹, ?_⟩
  rw [show (↑u⁻¹ : A) * y * x + ↑u⁻¹ - 1 = ↑u⁻¹ * (y * x + 1) - 1 by
    rw [mul_add, mul_one, mul_assoc], ← hu, Units.inv_mul, sub_self]; exact zero_mem _

/-- Inclusion `I_D^Λ ≤ rad A` over any reduced commutative ring `R`. -/
theorem dualZeroScalarIdeal_le_jacobson (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : dualZeroScalarIdeal c hτ ≤ Ring.jacobson A :=
  le_jacobson_of_pow_eq_bot (dualZeroScalarIdeal_sq_eq_bot c hτ)

omit [IsReduced R] in
private theorem geDualSpan_inf_geDualSpan_le_upperDualSpan (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam μ : Λ} (h : ¬ lam ≤ μ) :
    geDualSpan c hτ lam ⊓ geDualSpan c hτ μ ≤ upperDualSpan c hτ μ := by
  intro x ⟨hx1, hx2⟩; rw [mem_upperDualSpan_iff]; intro η u v hnotlt
  by_cases hμ : μ ≤ η
  · obtain rfl : μ = η := by by_contra hne; exact hnotlt (lt_of_le_of_ne hμ hne)
    exact (mem_geDualSpan_iff c hτ).mp hx1 μ u v h
  · exact (mem_geDualSpan_iff c hτ).mp hx2 η u v hμ

omit [IsReduced R] in
private theorem cellProd_gen_mul_dualCellProd_gen_eq_zero_of_ne (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam μ : Λ} (hne : lam ≠ μ)
    (s t m : M lam) (u v n : M μ) :
    (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t m) *
      (dualCellElem c hτ μ u v * c.basis ⟨μ, v, n⟩) = 0 := by
  have hmemL := mem_geDualSpan_mul c hτ (dualCellElem c hτ μ u v)
    (dualCellElem_mem_geDualSpan c hτ le_rfl t m)
  have hmemR := mul_mem_geDualSpan c hτ (dualCellElem c hτ lam t m)
    (dualCellElem_mem_geDualSpan c hτ le_rfl u v)
  by_cases h1 : lam ≤ μ
  · rw [mul_assoc (c.basis ⟨lam, s, t⟩), ← mul_assoc (dualCellElem c hτ lam t m),
      ← mul_assoc (c.basis ⟨lam, s, t⟩), basis_mul_eq_zero_of_mem_upperDualSpan c hτ s t
        (geDualSpan_inf_geDualSpan_le_upperDualSpan c hτ (fun hle ↦ hne (le_antisymm h1 hle))
          ⟨hmemR, hmemL⟩), zero_mul]
  · rw [mul_assoc (c.basis ⟨lam, s, t⟩), ← mul_assoc (dualCellElem c hτ lam t m),
      mul_basis_eq_zero_of_mem_upperDualSpan c hτ v n
        (geDualSpan_inf_geDualSpan_le_upperDualSpan c hτ h1 ⟨hmemL, hmemR⟩), mul_zero]

omit [IsReduced R] in
private theorem dualCellProd_gen_mul_cellProd_gen_eq_zero_of_ne (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam μ : Λ} (hne : lam ≠ μ)
    (s t m : M lam) (u v n : M μ) :
    (dualCellElem c hτ lam s t * c.basis ⟨lam, t, m⟩) *
      (c.basis ⟨μ, u, v⟩ * dualCellElem c hτ μ v n) = 0 := by
  by_cases h1 : μ ≤ lam
  · rw [mul_assoc (dualCellElem c hτ lam s t), ← mul_assoc (c.basis ⟨lam, t, m⟩),
      ← mul_assoc (dualCellElem c hτ lam s t), dualCellElem_mul_eq_zero_of_mem_upperSpan_of_not_le
        c hτ (fun hle ↦ hne (le_antisymm hle h1)) (c.mul_mem_upperSpan _
          (c.basis_mem_upperSpan_self μ u v)) s t, zero_mul]
  · rw [mul_assoc (dualCellElem c hτ lam s t), ← mul_assoc (c.basis ⟨lam, t, m⟩),
      mul_dualCellElem_eq_zero_of_mem_upperSpan_of_not_le c hτ h1
        (c.mem_upperSpan_mul _ (c.basis_mem_upperSpan_self lam t m)) v n, mul_zero]

omit [IsReduced R] in
private theorem cellProd_mul_dualCellProd_mul_cellProd_gen_eq_zero (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam μ η : Λ} (hk : cellScalar c hτ μ = 0)
    (s t m : M lam) (u v n : M μ) (p q w : M η) :
    (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t m) *
      (dualCellElem c hτ μ u v * c.basis ⟨μ, v, n⟩) *
      (c.basis ⟨η, p, q⟩ * dualCellElem c hτ η q w) = 0 := by
  by_cases h12 : lam = μ
  · subst h12; by_cases h23 : lam = η
    · subst h23
      have hL := basis_mul_eq_zero_of_mem_upperDualSpan c hτ s t
        (dualCellElem_mul_dualCellElem_sub_mem c hτ lam t m u v)
      have hR := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
        (c.basis_mul_basis_sub_mem lam v n p q) t v
      rw [mul_sub, sub_eq_zero, mul_smul_comm] at hL hR
      simp only [mul_assoc]
      rw [← mul_assoc (dualCellElem c hτ lam t m), ← mul_assoc (c.basis ⟨lam, s, t⟩), hL,
        smul_mul_assoc, mul_assoc (c.basis ⟨lam, s, t⟩), ← mul_assoc (c.basis ⟨lam, v, n⟩),
        ← mul_assoc (dualCellElem c hτ lam t v), hR, smul_mul_assoc, mul_smul_comm]
      simp only [← mul_assoc]
      rw [basis_mul_dualCellElem_mul_basis_mul_dualCellElem, ← cellScalar_eq_sum c hτ q, hk,
        zero_smul, smul_zero, smul_zero]
    · rw [mul_assoc, dualCellProd_gen_mul_cellProd_gen_eq_zero_of_ne c hτ h23 u v n p q w,
        mul_zero]
  · rw [cellProd_gen_mul_dualCellProd_gen_eq_zero_of_ne c hτ h12 s t m u v n, zero_mul]

private theorem dualCellProd_mul_cellProd_mul_dualCellProd_gen_eq_zero
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam μ η : Λ}
    (hk : cellScalar c hτ μ = 0) (s t m : M lam) (u v n : M μ) (p q w : M η) :
    (dualCellElem c hτ lam s t * c.basis ⟨lam, t, m⟩) *
      (c.basis ⟨μ, u, v⟩ * dualCellElem c hτ μ v n) *
      (dualCellElem c hτ η p q * c.basis ⟨η, q, w⟩) = 0 := by
  by_cases h12 : lam = μ
  · subst h12; by_cases h23 : lam = η
    · subst h23
      have hL := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
        (c.basis_mul_basis_sub_mem lam t m u v) s t
      have hR := mul_basis_eq_zero_of_mem_upperDualSpan c hτ q w
        (dualCellElem_mul_dualCellElem_sub_mem c hτ lam v n p q)
      rw [mul_sub, sub_eq_zero, mul_smul_comm] at hL
      rw [sub_mul, sub_eq_zero, smul_mul_assoc] at hR
      simp only [mul_assoc]
      rw [← mul_assoc (dualCellElem c hτ lam v n), hR, mul_smul_comm, mul_smul_comm, mul_smul_comm,
        ← mul_assoc (c.basis ⟨lam, t, m⟩), ← mul_assoc (dualCellElem c hτ lam s t), hL,
        smul_mul_assoc]
      simp only [← mul_assoc]
      rw [dualCellElem_mul_basis_mul_dualCellElem_mul_basis, ← cellScalar_eq_sum c hτ v, hk,
        zero_smul, smul_zero, smul_zero]
    · rw [mul_assoc, cellProd_gen_mul_dualCellProd_gen_eq_zero_of_ne c hτ h23 u v n p q w,
        mul_zero]
  · rw [dualCellProd_gen_mul_cellProd_gen_eq_zero_of_ne c hτ h12 s t m u v n, zero_mul]

omit [IsReduced R] in
private theorem triple_ideal_eq_bot_of_gen {I₁ I₂ I₃ : Ideal A}
    (hgen : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ d ∈ I₃, a * b * d = 0) : I₁ * I₂ * I₃ = ⊥ := by
  let L : Ideal A :=
    { carrier := {w | ∀ d ∈ I₃, w * d = 0}
      add_mem' := fun hw₁ hw₂ d hd ↦ by rw [add_mul, hw₁ d hd, hw₂ d hd, add_zero]
      zero_mem' := fun _ _ ↦ zero_mul _
      smul_mem' := fun r w hw d hd ↦ by change (r * w) * d = 0; rw [mul_assoc, hw d hd, mul_zero] }
  exact eq_bot_iff.mpr (Ideal.mul_le.mpr fun w hw d hd ↦
    (Ideal.mul_le.mpr fun a ha b hb d hd ↦ hgen a ha b hb d hd : I₁ * I₂ ≤ L) hw d hd)

omit [IsReduced R] in
private theorem zeroScalar_mul_dualZeroScalar_mul_zeroScalar (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) :
    zeroScalarIdeal c hτ * dualZeroScalarIdeal c hτ * zeroScalarIdeal c hτ = ⊥ := by
  rw [zeroScalarIdeal_def, dualZeroScalarIdeal_def]; simp only [Ideal.iSup_mul, Ideal.mul_iSup]
  refine iSup_eq_bot.mpr fun lam ↦ iSup_eq_bot.mpr fun _ ↦ iSup_eq_bot.mpr fun μ ↦
    iSup_eq_bot.mpr fun hμ ↦ iSup_eq_bot.mpr fun η ↦ iSup_eq_bot.mpr fun _ ↦
      triple_ideal_eq_bot_of_gen fun a ha b hb d hd ↦ ?_
  rw [mem_cellProdIdeal_iff] at ha hd; rw [mem_dualCellProdIdeal_iff] at hb
  exact span_triple_eq_zero ha hb hd fun _ ⟨s, t, m, h1⟩ _ ⟨u, v, n, h2⟩ _ ⟨p, q, w, h3⟩ ↦
    h1 ▸ h2 ▸ h3 ▸ cellProd_mul_dualCellProd_mul_cellProd_gen_eq_zero c hτ hμ s t m u v n p q w

private theorem dualZeroScalar_mul_zeroScalar_mul_dualZeroScalar (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) :
    dualZeroScalarIdeal c hτ * zeroScalarIdeal c hτ * dualZeroScalarIdeal c hτ = ⊥ := by
  rw [dualZeroScalarIdeal_def, zeroScalarIdeal_def]; simp only [Ideal.iSup_mul, Ideal.mul_iSup]
  refine iSup_eq_bot.mpr fun lam ↦ iSup_eq_bot.mpr fun _ ↦ iSup_eq_bot.mpr fun μ ↦
    iSup_eq_bot.mpr fun hμ ↦ iSup_eq_bot.mpr fun η ↦ iSup_eq_bot.mpr fun _ ↦
      triple_ideal_eq_bot_of_gen fun a ha b hb d hd ↦ ?_
  rw [mem_dualCellProdIdeal_iff] at ha hd; rw [mem_cellProdIdeal_iff] at hb
  exact span_triple_eq_zero ha hb hd fun _ ⟨s, t, m, h1⟩ _ ⟨u, v, n, h2⟩ _ ⟨p, q, w, h3⟩ ↦
    h1 ▸ h2 ▸ h3 ▸ dualCellProd_mul_cellProd_mul_dualCellProd_gen_eq_zero c hτ hμ s t m u v n p q w

/-- Triple product vanishing `x * y * z = 0` for all `x, y, z ∈ I = I^Λ + I_D^Λ` over any
reduced commutative ring `R`. -/
theorem mul_mul_eq_zero_of_mem_radicalSubIdeal (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {x y z : A} (hx : x ∈ radicalSubIdeal c hτ)
    (hy : y ∈ radicalSubIdeal c hτ) (hz : z ∈ radicalSubIdeal c hτ) : x * y * z = 0 := by
  rw [radicalSubIdeal_def, Submodule.mem_sup] at hx hy hz
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
  obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hz
  have hsq {J : Ideal A} (hJ : J ^ 2 = ⊥) {a b : A} (ha : a ∈ J) (hb : b ∈ J) : a * b = 0 :=
    Ideal.mem_bot.mp (hJ ▸ by
      rw [Submodule.pow_succ, Submodule.pow_one]; exact Ideal.mul_mem_mul ha hb)
  have hIDI : x₁ * y₂ * z₁ = 0 := Ideal.mem_bot.mp
    (zeroScalar_mul_dualZeroScalar_mul_zeroScalar c hτ ▸
      Ideal.mul_mem_mul (Ideal.mul_mem_mul hx₁ hy₂) hz₁)
  have hDID : x₂ * y₁ * z₂ = 0 := Ideal.mem_bot.mp
    (dualZeroScalar_mul_zeroScalar_mul_dualZeroScalar c hτ ▸
      Ideal.mul_mem_mul (Ideal.mul_mem_mul hx₂ hy₁) hz₂)
  calc (x₁ + x₂) * (y₁ + y₂) * (z₁ + z₂)
      = (x₁ * y₁ * z₁ + x₁ * y₁ * z₂) + (x₁ * (y₂ * z₂) + x₂ * (y₁ * z₁)) +
          ((x₂ * y₂) * z₁ + (x₂ * y₂) * z₂) + (x₁ * y₂ * z₁ + x₂ * y₁ * z₂) := by noncomm_ring
    _ = 0 := by rw [hsq (zeroScalarIdeal_sq_eq_bot c hτ) hx₁ hy₁, zero_mul, zero_mul, add_zero,
        hsq (dualZeroScalarIdeal_sq_eq_bot c hτ) hy₂ hz₂, mul_zero,
        hsq (zeroScalarIdeal_sq_eq_bot c hτ) hy₁ hz₁, mul_zero, add_zero, add_zero,
        hsq (dualZeroScalarIdeal_sq_eq_bot c hτ) hx₂ hy₂, zero_mul, zero_mul,
        add_zero, add_zero, hIDI, hDID, add_zero, add_zero]

/-- Nilpotency `I^3 = ⊥` of `I = I^Λ + I_D^Λ` over any reduced commutative ring `R`. -/
theorem radicalSubIdeal_cube_eq_bot (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : radicalSubIdeal c hτ ^ 3 = ⊥ := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_one]
  refine eq_bot_iff.mpr (Ideal.mul_le.mpr fun w hw z hz ↦ Ideal.mem_bot.mpr ?_)
  exact ((Ideal.mul_le.mpr fun x hx y hy ↦ mul_mul_eq_zero_of_mem_radicalSubIdeal c hτ hx hy hz :
    radicalSubIdeal c hτ * radicalSubIdeal c hτ ≤
      { carrier := {x | x * z = 0}
        add_mem' := fun ha hb ↦ by change (_ + _) * z = 0; rw [add_mul, ha, hb, add_zero]
        zero_mem' := zero_mul z
        smul_mem' := fun r a ha ↦ by change (r * a) * z = 0; rw [mul_assoc, ha, mul_zero] }) hw)

/-- Inclusion `I ≤ rad A` for `I = I^Λ + I_D^Λ` over any reduced commutative ring `R`. -/
theorem radicalSubIdeal_le_jacobson (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : radicalSubIdeal c hτ ≤ Ring.jacobson A :=
  le_jacobson_of_pow_eq_bot (radicalSubIdeal_cube_eq_bot c hτ)

end NilpotencyCube

section TraceIndependence

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

private theorem trace_basis_mul_dualCellElem_swap (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace)
    {lam : Λ} (v u : M lam) :
    τ (c.basis ⟨lam, u, v⟩ * dualCellElem c hτ' lam v u) =
      τ (c.basis ⟨lam, v, u⟩ * dualCellElem c hτ' lam u v) :=
  (hτ.apply_mul_comm _ _).trans <|
    (congr_arg τ (dualCellElem_mul_basis_indep c hτ' lam v u v v)).trans <|
    (hτ.apply_mul_comm _ _).trans (congr_arg τ (basis_mul_dualCellElem_indep c hτ' lam v v u v))

private theorem dualCellElem_eq_sum_dualCellElem (c : WeakCellularBasis R A M) {τ τ' : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) (lam : Λ) (u v : M lam) :
    dualCellElem c hτ' lam u v =
      ∑ eps : Λ, ∑ x : M eps, ∑ y : M eps,
        τ (c.basis ⟨eps, y, x⟩ * dualCellElem c hτ' lam u v) • dualCellElem c hτ eps x y := by
  conv_lhs => rw [dualCellElem_def, symmDualBasis_eq_sum_symmDualBasis c.basis hτ hτ']
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun eps _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [dualCellElem_def]

/-- Trace-change relation
`C_{S, U}^λ d_{U, V}^λ = τ(C_{V, U}^λ d_{U, V}^λ) • (C_{S, U}^λ D_{U, V}^λ)`. -/
theorem basis_mul_dualCellElem_eq_smul_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace)
    (lam : Λ) (s u v : M lam) :
    c.basis ⟨lam, s, u⟩ * dualCellElem c hτ' lam u v =
      τ (c.basis ⟨lam, v, u⟩ * dualCellElem c hτ' lam u v) •
        (c.basis ⟨lam, s, u⟩ * dualCellElem c hτ lam u v) := by
  conv_lhs => rw [dualCellElem_eq_sum_dualCellElem c hτ hτ' lam u v]
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem lam (Finset.mem_univ _)]
  · rw [Finset.mul_sum, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · rw [Finset.mul_sum, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
      · rw [mul_smul_comm]
      · intro y _ hyv; rw [mul_smul_comm, hτ.apply_mul_comm,
          dualCellElem_mul_basis_eq_zero_of_ne c hτ' hyv.symm, map_zero, zero_smul]
    · intro x _ hxu; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun y _ ↦ by
        rw [mul_smul_comm, basis_mul_dualCellElem_eq_zero_of_ne c hτ hxu.symm, smul_zero]
  · intro eps _ heps; simp_rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hle : eps ≤ lam
    · rw [basis_mul_dualCellElem_eq_zero_of_not_le c hτ' y x u v
        (fun hlam ↦ heps (le_antisymm hle hlam)), map_zero, zero_smul, mul_zero]
    · rw [mul_smul_comm, basis_mul_dualCellElem_eq_zero_of_not_le c hτ s u x y hle, smul_zero]

/-- Trace-change relation
`d_{V, U}^λ C_{U, S}^λ = τ(C_{V, U}^λ d_{U, V}^λ) • (D_{V, U}^λ C_{U, S}^λ)`. -/
theorem dualCellElem_mul_basis_eq_smul_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace)
    (lam : Λ) (v u s : M lam) :
    dualCellElem c hτ' lam v u * c.basis ⟨lam, u, s⟩ =
      τ (c.basis ⟨lam, v, u⟩ * dualCellElem c hτ' lam u v) •
        (dualCellElem c hτ lam v u * c.basis ⟨lam, u, s⟩) := by
  conv_lhs => rw [dualCellElem_eq_sum_dualCellElem c hτ hτ' lam v u]
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem lam (Finset.mem_univ _)]
  · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
      · rw [smul_mul_assoc, trace_basis_mul_dualCellElem_swap c hτ hτ' v u]
      · intro y _ hyu; rw [smul_mul_assoc, dualCellElem_mul_basis_eq_zero_of_ne c hτ hyu, smul_zero]
    · intro x _ hxv; rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun y _ ↦ by
        rw [basis_mul_dualCellElem_eq_zero_of_ne c hτ' hxv, map_zero, zero_smul, zero_mul]
  · intro eps _ heps; simp_rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hle : eps ≤ lam
    · rw [basis_mul_dualCellElem_eq_zero_of_not_le c hτ' y x v u
        (fun hlam ↦ heps (le_antisymm hle hlam)), map_zero, zero_smul, zero_mul]
    · rw [smul_mul_assoc, dualCellElem_mul_basis_eq_zero_of_not_le c hτ x y u s hle, smul_zero]

private theorem ideal_smul_mem (J : Ideal A) (r : R) {x : A} (hx : x ∈ J) : r • x ∈ J := by
  rw [Algebra.smul_def]; exact Ideal.mul_mem_left J (algebraMap R A r) hx

/-- Independence of `cellProdIdeal c hτ lam` (`I^λ`) from the symmetrizing trace `τ`. -/
theorem cellProdIdeal_eq_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) (lam : Λ) :
    cellProdIdeal c hτ' lam = cellProdIdeal c hτ lam := by
  refine le_antisymm ((cellProdIdeal_le_iff c hτ' lam _).mpr fun s u v ↦ ?_)
    ((cellProdIdeal_le_iff c hτ lam _).mpr fun s u v ↦ ?_)
  · rw [basis_mul_dualCellElem_eq_smul_of_isSymmetricPerfTrace c hτ hτ']
    exact ideal_smul_mem _ _ (basis_mul_dualCellElem_mem_cellProdIdeal c hτ lam s u v)
  · rw [basis_mul_dualCellElem_eq_smul_of_isSymmetricPerfTrace c hτ' hτ]
    exact ideal_smul_mem _ _ (basis_mul_dualCellElem_mem_cellProdIdeal c hτ' lam s u v)

/-- Independence of `dualCellProdIdeal c hτ lam` (`I_D^λ`) from the symmetrizing trace `τ`. -/
theorem dualCellProdIdeal_eq_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) (lam : Λ) :
    dualCellProdIdeal c hτ' lam = dualCellProdIdeal c hτ lam := by
  refine le_antisymm ((dualCellProdIdeal_le_iff c hτ' lam _).mpr fun v u s ↦ ?_)
    ((dualCellProdIdeal_le_iff c hτ lam _).mpr fun v u s ↦ ?_)
  · rw [dualCellElem_mul_basis_eq_smul_of_isSymmetricPerfTrace c hτ hτ']
    exact ideal_smul_mem _ _ (dualCellElem_mul_basis_mem_dualCellProdIdeal c hτ lam v u s)
  · rw [dualCellElem_mul_basis_eq_smul_of_isSymmetricPerfTrace c hτ' hτ]
    exact ideal_smul_mem _ _ (dualCellElem_mul_basis_mem_dualCellProdIdeal c hτ' lam v u s)

/-- Equivalence `k_{λ, τ} = 0 ↔ k_{λ, τ'} = 0` for any two symmetrizing traces `τ, τ'`. -/
theorem cellScalar_eq_zero_iff_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) (lam : Λ) :
    cellScalar c hτ lam = 0 ↔ cellScalar c hτ' lam = 0 := by
  by_cases hne : Nonempty (M lam)
  · obtain ⟨v⟩ := hne
    let e := c.basis ⟨lam, v, v⟩ * dualCellElem c hτ lam v v
    let e' := c.basis ⟨lam, v, v⟩ * dualCellElem c hτ' lam v v
    let α := τ e'; let β := τ' e
    have he' : e' = α • e :=
      basis_mul_dualCellElem_eq_smul_of_isSymmetricPerfTrace c hτ hτ' lam v v v
    have he : e = β • e' :=
      basis_mul_dualCellElem_eq_smul_of_isSymmetricPerfTrace c hτ' hτ lam v v v
    have hτe : τ e = 1 := by dsimp [e]; rw [apply_basis_mul_dualCellElem_same]; simp
    have hβα : β * α = 1 := by
      simpa [map_smul, smul_eq_mul, hτe] using
        (congr_arg τ (show e = (β * α) • e by conv_lhs => rw [he, he', smul_smul])).symm
    have hsq : e * e = cellScalar c hτ lam • e := by
      dsimp [e]; simp only [← mul_assoc]
      rw [basis_mul_dualCellElem_mul_basis_mul_dualCellElem, ← cellScalar_eq_sum c hτ v]
    have hsq' : e' * e' = cellScalar c hτ' lam • e' := by
      dsimp [e']; simp only [← mul_assoc]
      rw [basis_mul_dualCellElem_mul_basis_mul_dualCellElem, ← cellScalar_eq_sum c hτ' v]
    have hτrel : α * α * cellScalar c hτ lam = cellScalar c hτ' lam * α := by
      have hrel : (α * α * cellScalar c hτ lam) • e = (cellScalar c hτ' lam * α) • e := by
        rw [mul_smul (α * α), ← hsq, mul_smul α α, ← smul_mul_assoc, ← mul_smul_comm, ← he',
          hsq', he', smul_smul]
      simpa [map_smul, smul_eq_mul, hτe] using congr_arg τ hrel
    have hαk : α * cellScalar c hτ lam = cellScalar c hτ' lam := by
      calc α * cellScalar c hτ lam = β * (α * α * cellScalar c hτ lam) := by
            rw [← mul_assoc, ← mul_assoc, hβα, one_mul]
        _ = β * (cellScalar c hτ' lam * α) := congr_arg (β * ·) hτrel
        _ = cellScalar c hτ' lam := by
            rw [mul_comm (cellScalar c hτ' lam) α, ← mul_assoc, hβα, one_mul]
    have hβk : β * cellScalar c hτ' lam = cellScalar c hτ lam := by
      rw [← hαk, ← mul_assoc, hβα, one_mul]
    exact ⟨fun h ↦ by rw [← hαk, h, mul_zero], fun h ↦ by rw [← hβk, h, mul_zero]⟩
  · simp [show cellScalar c hτ lam = 0 by rw [cellScalar_def]; split_ifs; rfl,
      show cellScalar c hτ' lam = 0 by rw [cellScalar_def]; split_ifs; rfl]

/-- Independence of `zeroScalarIdeal c hτ` (`I^Λ`) from the symmetrizing trace `τ`. -/
theorem zeroScalarIdeal_eq_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) :
    zeroScalarIdeal c hτ = zeroScalarIdeal c hτ' := by
  rw [zeroScalarIdeal_def, zeroScalarIdeal_def]; refine iSup_congr fun lam ↦ ?_
  have heq := cellScalar_eq_zero_iff_of_isSymmetricPerfTrace c hτ hτ' lam
  refine le_antisymm (iSup_le fun h ↦ le_iSup_of_le (heq.mp h) ?_)
    (iSup_le fun h ↦ le_iSup_of_le (heq.mpr h) ?_) <;>
    rw [cellProdIdeal_eq_of_isSymmetricPerfTrace c hτ hτ' lam]

/-- Independence of `dualZeroScalarIdeal c hτ` (`I_D^Λ`) from the symmetrizing trace `τ`. -/
theorem dualZeroScalarIdeal_eq_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) :
    dualZeroScalarIdeal c hτ = dualZeroScalarIdeal c hτ' := by
  rw [dualZeroScalarIdeal_def, dualZeroScalarIdeal_def]; refine iSup_congr fun lam ↦ ?_
  have heq := cellScalar_eq_zero_iff_of_isSymmetricPerfTrace c hτ hτ' lam
  refine le_antisymm (iSup_le fun h ↦ le_iSup_of_le (heq.mp h) ?_)
    (iSup_le fun h ↦ le_iSup_of_le (heq.mpr h) ?_) <;>
    rw [dualCellProdIdeal_eq_of_isSymmetricPerfTrace c hτ hτ' lam]

/-- Independence of `radicalSubIdeal c hτ` (`I = I^Λ + I_D^Λ`) from the choice of symmetrizing
trace `τ`. -/
theorem radicalSubIdeal_eq_of_isSymmetricPerfTrace (c : WeakCellularBasis R A M)
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) :
    radicalSubIdeal c hτ = radicalSubIdeal c hτ' := by
  rw [radicalSubIdeal_def, radicalSubIdeal_def,
    zeroScalarIdeal_eq_of_isSymmetricPerfTrace c hτ hτ',
    dualZeroScalarIdeal_eq_of_isSymmetricPerfTrace c hτ hτ']

end TraceIndependence

section RadicalDimensionBound

variable {K A Λ : Type*} [Field K] [Ring A] [Algebra K A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

private noncomputable def dualCellProj (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) : A →ₗ[K] (M μ → M μ → K) where
  toFun x X Y := (dualCellBasis c hτ).repr x ⟨OrderDual.toDual μ, X, Y⟩
  map_add' x y := by ext X Y; simp
  map_smul' k x := by ext X Y; simp

private theorem geDualSpan_le_ker_dualCellProj (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) {ν μ : Λ} (h : ¬ ν ≤ μ) :
    geDualSpan c hτ ν ≤ LinearMap.ker (dualCellProj c hτ μ) := by
  intro x hx; rw [LinearMap.mem_ker]; ext X Y
  exact (mem_geDualSpan_iff c hτ).mp hx μ X Y h

private theorem sum_finrank_map_le_finrank_iSup [Module.Finite K A]
    (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K} (hτ : τ.IsSymmetricPerfTrace)
    (J : Λ → Submodule K A) (T : Finset Λ) (hJ : ∀ ν ∈ T, J ν ≤ geDualSpan c hτ ν) :
    ∑ μ ∈ T, Module.finrank K (Submodule.map (dualCellProj c hτ μ) (J μ)) ≤
      Module.finrank K ↥(⨆ μ ∈ T, J μ) := by
  classical
  induction T using Finset.strongInduction with
  | H S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨μ, hμS, hmin⟩ := Finset.exists_minimal hne
      have hS'sub : ∀ ν ∈ S.erase μ, J ν ≤ geDualSpan c hτ ν :=
        fun ν hν ↦ hJ ν (Finset.mem_of_mem_erase hν)
      have hIH := ih (S.erase μ) (Finset.erase_ssubset hμS) hS'sub
      let U : Submodule K A := ⨆ ν ∈ S.erase μ, J ν
      have hsup : (⨆ ν ∈ S, J ν) = J μ ⊔ U := le_antisymm
        (iSup₂_le fun ν hν ↦ if hEq : ν = μ then hEq ▸ le_sup_left else le_sup_of_le_right
          (le_iSup₂ (f := fun ν (_ : ν ∈ S.erase μ) ↦ J ν) ν (Finset.mem_erase.mpr ⟨hEq, hν⟩)))
        (sup_le (le_iSup₂ (f := fun ν (_ : ν ∈ S) ↦ J ν) μ hμS) (iSup₂_le fun ν hν ↦
          le_iSup₂ (f := fun ν (_ : ν ∈ S) ↦ J ν) ν (Finset.mem_of_mem_erase hν)))
      have hUker : U ≤ LinearMap.ker (dualCellProj c hτ μ) := iSup₂_le fun ν hν ↦
        (hS'sub ν hν).trans (geDualSpan_le_ker_dualCellProj c hτ fun hle ↦
          (Finset.mem_erase.mp hν).1 (le_antisymm hle (hmin (Finset.mem_of_mem_erase hν) hle)))
      have hmap : Submodule.map (dualCellProj c hτ μ) (J μ ⊔ U) =
          Submodule.map (dualCellProj c hτ μ) (J μ) := by
        rw [Submodule.map_sup, le_antisymm_iff]; refine ⟨sup_le le_rfl ?_, le_sup_left⟩
        rintro _ ⟨y, hy, rfl⟩; rw [LinearMap.mem_ker.mp (hUker hy)]; exact zero_mem _
      have hle_ker : Module.finrank K U ≤
          Module.finrank K (LinearMap.ker ((dualCellProj c hτ μ).domRestrict (J μ ⊔ U))) := by
        rw [← Submodule.finrank_map_subtype_eq]
        exact Submodule.finrank_mono fun x hx ↦
          ⟨⟨x, Submodule.mem_sup_right hx⟩, LinearMap.mem_ker.mp (hUker hx), rfl⟩
      have hrk := LinearMap.finrank_range_add_finrank_ker
        ((dualCellProj c hτ μ).domRestrict (J μ ⊔ U))
      rw [LinearMap.range_domRestrict, hmap, ← hsup] at hrk
      rw [← hsup] at hle_ker; dsimp only [U] at hle_ker
      rw [← Finset.add_sum_erase S (fun ν ↦ Module.finrank K
        (Submodule.map (dualCellProj c hτ ν) (J ν))) hμS]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Nat.zero_le _

private theorem dualCellProj_cellProd_gen (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (s t : M μ) :
    dualCellProj c hτ μ (c.basis ⟨μ, s, t⟩ * dualCellElem c hτ μ t t) =
      fun X Y ↦ if Y = t then c.gramMatrix μ X s else 0 := by
  ext X Y; change (dualCellBasis c hτ).repr _ ⟨OrderDual.toDual μ, X, Y⟩ = _
  rw [dualCellBasis_repr_apply, mul_assoc, hτ.apply_mul_comm (c.basis ⟨μ, s, t⟩), mul_assoc,
    hτ.apply_mul_comm (dualCellElem c hτ μ t t)]
  have hkill := mul_dualCellElem_eq_zero_of_mem_lowerSpan c hτ
    (c.basis_mul_basis_sub_mem μ Y X s t) t t
  rw [sub_mul, sub_eq_zero, smul_mul_assoc] at hkill
  rw [hkill, map_smul, smul_eq_mul, apply_basis_mul_dualCellElem_same]
  by_cases hYt : Y = t <;> simp [hYt]

private theorem dualCellProj_dualCellProd_gen (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (t s : M μ) :
    dualCellProj c hτ μ (dualCellElem c hτ μ t t * c.basis ⟨μ, t, s⟩) =
      fun X Y ↦ if X = t then c.gramMatrix μ Y s else 0 := by
  ext X Y; change (dualCellBasis c hτ).repr _ ⟨OrderDual.toDual μ, X, Y⟩ = _
  rw [dualCellBasis_repr_apply, mul_assoc]
  have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
    (c.basis_mul_basis_sub_mem μ t s Y X) t t
  rw [mul_sub, sub_eq_zero, mul_smul_comm] at hkill
  rw [hkill, map_smul, smul_eq_mul, apply_dualCellElem_mul_basis_same, c.gramMatrix_symm μ s Y]
  by_cases hXt : X = t <;> simp [hXt]

private theorem finrank_map_cellProd_sup_dualCellProd_ge (c : WeakCellularBasis K A M)
    {τ : A →ₗ[K] K} (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    (Fintype.card (M μ) + Module.finrank K ((c.cellRadical μ).restrictScalars K)) *
        Module.finrank K (c.SimpleQuotient μ) ≤
      Module.finrank K (Submodule.map (dualCellProj c hτ μ)
        ((cellProdIdeal c hτ μ ⊔ dualCellProdIdeal c hτ μ).restrictScalars K)) := by
  let ColSpace : Submodule K (M μ → K) := LinearMap.range (c.gramMatrix μ).mulVecLin
  let WL : Submodule K (M μ → M μ → K) :=
    { carrier := {f | ∀ Y : M μ, (fun X ↦ f X Y) ∈ ColSpace}
      add_mem' := fun hf hg Y ↦ ColSpace.add_mem (hf Y) (hg Y)
      zero_mem' := fun _ ↦ ColSpace.zero_mem
      smul_mem' := fun k f hf Y ↦ ColSpace.smul_mem k (hf Y) }
  let WR : Submodule K (M μ → M μ → K) :=
    { carrier := {f | ∀ X : M μ, (fun Y ↦ f X Y) ∈ ColSpace}
      add_mem' := fun hf hg X ↦ ColSpace.add_mem (hf X) (hg X)
      zero_mem' := fun _ ↦ ColSpace.zero_mem
      smul_mem' := fun k f hf X ↦ ColSpace.smul_mem k (hf X) }
  have hWL_le : WL ≤ Submodule.map (dualCellProj c hτ μ)
      ((cellProdIdeal c hτ μ ⊔ dualCellProdIdeal c hτ μ).restrictScalars K) := by
    intro f hf
    rw [show f = ∑ t : M μ, (fun X Y ↦ if Y = t then f X t else 0) by ext X Y; simp]
    refine Submodule.sum_mem _ fun t _ ↦ ?_; obtain ⟨v, hv⟩ := hf t
    refine ⟨∑ s : M μ, v s • (c.basis ⟨μ, s, t⟩ * dualCellElem c hτ μ t t),
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Ideal.mem_sup_left
        (basis_mul_dualCellElem_mem_cellProdIdeal c hτ μ s t t)), ?_⟩
    ext X Y; rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dualCellProj_cellProd_gen]
    by_cases hYt : Y = t
    · subst hYt; have hvX : (∑ s : M μ, c.gramMatrix μ X s * v s) = f X Y := congr_fun hv X
      simp [← hvX, mul_comm]
    · simp [hYt]
  have hWR_le : WR ≤ Submodule.map (dualCellProj c hτ μ)
      ((cellProdIdeal c hτ μ ⊔ dualCellProdIdeal c hτ μ).restrictScalars K) := by
    intro f hf
    rw [show f = ∑ t : M μ, (fun X Y ↦ if X = t then f t Y else 0) by ext X Y; simp]
    refine Submodule.sum_mem _ fun t _ ↦ ?_; obtain ⟨v, hv⟩ := hf t
    refine ⟨∑ s : M μ, v s • (dualCellElem c hτ μ t t * c.basis ⟨μ, t, s⟩),
      Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Ideal.mem_sup_right
        (dualCellElem_mul_basis_mem_dualCellProdIdeal c hτ μ t t s)), ?_⟩
    ext X Y; rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      dualCellProj_dualCellProd_gen]
    by_cases hXt : X = t
    · subst hXt; have hvY : (∑ s : M μ, c.gramMatrix μ Y s * v s) = f X Y := congr_fun hv Y
      simp [← hvY, mul_comm]
    · simp [hXt]
  let eL : WL ≃ₗ[K] (M μ → ColSpace) :=
    { toFun := fun f Y ↦ ⟨fun X ↦ f.1 X Y, f.2 Y⟩
      invFun := fun g ↦ ⟨fun X Y ↦ (g Y).1 X, fun Y ↦ (g Y).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eR : WR ≃ₗ[K] (M μ → ColSpace) :=
    { toFun := fun f X ↦ ⟨fun Y ↦ f.1 X Y, f.2 X⟩
      invFun := fun g ↦ ⟨fun X Y ↦ (g X).1 Y, fun X ↦ (g X).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdimWL : Module.finrank K WL = Fintype.card (M μ) * Module.finrank K ColSpace := by
    rw [eL.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdimWR : Module.finrank K WR = Fintype.card (M μ) * Module.finrank K ColSpace := by
    rw [eR.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl ColSpace; let B := Module.finBasis K ColSpace
  let ψ : Fin (Module.finrank K ColSpace) → (M μ → K) →ₗ[K] K :=
    fun i ↦ (B.coord i).comp (ColSpace.projectionOnto Q hQ)
  have hψ : ∀ i (v : M μ → K), ψ i v = ∑ X : M μ, v X * ψ i (Pi.single X 1) := fun i v ↦ by
    have hv : v = ∑ X : M μ, v X • Pi.single X (1 : K) := by
      ext Z; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    exact Finset.sum_congr rfl fun X _ ↦ by rw [map_smul, smul_eq_mul]
  let Φ : (↥(WL ⊓ WR)) →ₗ[K] (Fin (Module.finrank K ColSpace) → ColSpace) :=
    { toFun := fun f i ↦ ⟨fun Y ↦ ψ i (fun X ↦ f.1 X Y), by
        have hsum : (fun Y ↦ ψ i (fun X ↦ f.1 X Y)) =
            ∑ X : M μ, ψ i (Pi.single X 1) • (fun Y ↦ f.1 X Y) := by
          ext Y; rw [hψ i]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
        rw [hsum]; exact Submodule.sum_mem _ fun X _ ↦ ColSpace.smul_mem _ (f.2.2 X)⟩
      map_add' := fun f g ↦ by ext i Y; exact (ψ i).map_add _ _
      map_smul' := fun k f ↦ by ext i Y; exact (ψ i).map_smul k _ }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; ext X Y
    let u : ColSpace := ⟨fun X' ↦ f.1 X' Y, f.2.1 Y⟩
    have hu0 : u = 0 := by
      rw [← B.sum_repr u]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfi : ψ i u.1 = 0 := congr_arg (fun g ↦ (g i).1 Y) hf
      have hcoord : B.repr u i = 0 := by
        change (B.coord i) u = 0; rwa [← Submodule.projectionOnto_apply_left hQ u]
      rw [hcoord, zero_smul]
    exact congr_fun (congr_arg Subtype.val hu0) X
  have hdim_inf : Module.finrank K ↥(WL ⊓ WR) ≤
      Module.finrank K ColSpace * Module.finrank K ColSpace := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq WL WR
  have hr_eq : Module.finrank K ColSpace = Module.finrank K (c.SimpleQuotient μ) := by
    rw [c.finrank_simpleQuotient_eq_rank_gramMatrix μ]; rfl
  have hsum_nr := c.finrank_cellRadical_add_finrank_simpleQuotient μ
  have hsup_ge : (Fintype.card (M μ) + Module.finrank K ((c.cellRadical μ).restrictScalars K)) *
      Module.finrank K (c.SimpleQuotient μ) ≤ Module.finrank K ↥(WL ⊔ WR) := by
    rw [hdimWL, hdimWR, hr_eq] at hmod; rw [hr_eq] at hdim_inf; nlinarith
  exact hsup_ge.trans (Submodule.finrank_mono (sup_le hWL_le hWR_le))

/-- Lower bound on `dim_K I` in terms of `Λ_2` and `Λ_4` over a field `K`. -/
theorem finrank_radicalSubIdeal_ge (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) :
    (∑ lam ∈ lambdaTwo c,
        (Fintype.card (M lam) + Module.finrank K ((c.cellRadical lam).restrictScalars K)) *
          Module.finrank K (c.SimpleQuotient lam)) +
      ∑ lam ∈ lambdaFour c hτ, Fintype.card (M lam) ^ 2 ≤
      Module.finrank K ((radicalSubIdeal c hτ).restrictScalars K) := by
  let _ : Module.Finite K A := Module.Finite.of_basis c.basis
  let J : Λ → Submodule K A :=
    fun μ ↦ (cellProdIdeal c hτ μ ⊔ dualCellProdIdeal c hτ μ).restrictScalars K
  have hJ_ge : ∀ μ : Λ, J μ ≤ geDualSpan c hτ μ := fun μ ↦ by
    dsimp [J]; rw [Submodule.restrictScalars_sup]
    exact sup_le (cellProdIdeal_le_geDualSpan c hτ μ) (dualCellProdIdeal_le_geDualSpan c hτ μ)
  have hdisj : Disjoint (lambdaTwo c) (lambdaFour c hτ) := Finset.disjoint_left.mpr fun lam h2 h4 ↦
    (mem_lambdaTwo c lam).mp h2 |>.2 ((mem_lambdaFour c hτ lam).mp h4).1
  have hS_rad : (⨆ μ ∈ lambdaTwo c ∪ lambdaFour c hτ, J μ) ≤
      (radicalSubIdeal c hτ).restrictScalars K := by
    refine iSup₂_le fun μ hμ ↦ ?_
    have hk : cellScalar c hτ μ = 0 := by
      rcases Finset.mem_union.mp hμ with h2 | h4
      · exact cellScalar_eq_zero_of_cellRadical_ne_bot c hτ ((mem_lambdaTwo c μ).mp h2).2
      · exact ((mem_lambdaFour c hτ μ).mp h4).2
    dsimp [J]
    rw [Submodule.restrictScalars_sup, radicalSubIdeal_def, Submodule.restrictScalars_sup]
    exact sup_le (le_sup_of_le_left (Submodule.restrictScalars_mono K
      (cellProdIdeal_le_zeroScalarIdeal c hτ hk))) (le_sup_of_le_right
      (Submodule.restrictScalars_mono K (dualCellProdIdeal_le_dualZeroScalarIdeal c hτ hk)))
  calc _ ≤ (∑ lam ∈ lambdaTwo c, Module.finrank K (Submodule.map (dualCellProj c hτ lam) (J lam)))
        + ∑ lam ∈ lambdaFour c hτ,
          Module.finrank K (Submodule.map (dualCellProj c hτ lam) (J lam)) := by
        refine Nat.add_le_add (Finset.sum_le_sum fun lam _ ↦
          finrank_map_cellProd_sup_dualCellProd_ge c hτ lam) (Finset.sum_le_sum fun lam h4 ↦ ?_)
        have hfin0 : Module.finrank K ((c.cellRadical lam).restrictScalars K) = 0 := by
          rw [((mem_lambdaFour c hτ lam).mp h4).1, Submodule.restrictScalars_bot, finrank_bot]
        have hsq := c.finrank_cellRadical_add_finrank_simpleQuotient lam
        rw [hfin0, zero_add] at hsq
        have hge := finrank_map_cellProd_sup_dualCellProd_ge c hτ lam
        rwa [hfin0, add_zero, hsq, ← sq] at hge
    _ = ∑ lam ∈ lambdaTwo c ∪ lambdaFour c hτ,
          Module.finrank K (Submodule.map (dualCellProj c hτ lam) (J lam)) :=
        (Finset.sum_union hdisj).symm
    _ ≤ Module.finrank K ↥(⨆ μ ∈ lambdaTwo c ∪ lambdaFour c hτ, J μ) :=
        sum_finrank_map_le_finrank_iSup c hτ J (lambdaTwo c ∪ lambdaFour c hτ) fun ν _ ↦ hJ_ge ν
    _ ≤ Module.finrank K ((radicalSubIdeal c hτ).restrictScalars K) := Submodule.finrank_mono hS_rad

/-- Natural-number rearranged dimension inequality over a field `K`:
`∑_{λ ∈ Λ_2} (dim_K L_λ)^2 + ∑_{λ ∈ Λ_4} n_λ^2 ≤ ∑_{λ ∈ Λ_2} (dim_K rad λ)^2 + ∑_{λ ∈ Λ_3} n_λ^2`.
-/
theorem sum_sq_finrank_simpleQuotient_add_le (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) :
    (∑ lam ∈ lambdaTwo c, Module.finrank K (c.SimpleQuotient lam) ^ 2) +
        ∑ lam ∈ lambdaFour c hτ, Fintype.card (M lam) ^ 2 ≤
      (∑ lam ∈ lambdaTwo c, Module.finrank K ((c.cellRadical lam).restrictScalars K) ^ 2) +
        ∑ lam ∈ lambdaThree c, Fintype.card (M lam) ^ 2 := by
  classical
  let _ : Module.Finite K A := Module.Finite.of_basis c.basis
  have hrad_finrank : Module.finrank K ((radicalSubIdeal c hτ).restrictScalars K) ≤
      Module.finrank K (Ring.jacobson A) :=
    (Submodule.finrank_mono (Submodule.restrictScalars_mono K
      (radicalSubIdeal_le_jacobson c hτ))).trans_eq (LinearEquiv.finrank_eq
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })
  have h13 := (finrank_radicalSubIdeal_ge c hτ).trans hrad_finrank
  rw [c.finrank_jacobson_eq_finrank_sub_sum_sq] at h13
  have hA : Module.finrank K A = ∑ lam : Λ, Fintype.card (M lam) ^ 2 := by
    rw [Module.finrank_eq_card_basis c.basis, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun lam _ ↦ by rw [Fintype.card_prod, sq]
  have hpart03 : (∑ lam ∈ lambdaZero c, Fintype.card (M lam) ^ 2) +
      ∑ lam ∈ lambdaThree c, Fintype.card (M lam) ^ 2 = ∑ lam : Λ, Fintype.card (M lam) ^ 2 := by
    rw [lambdaThree_def, add_comm, Finset.sum_sdiff (Finset.subset_univ (lambdaZero c))]
  have hpart21 : (∑ lam ∈ lambdaTwo c, Fintype.card (M lam) ^ 2) +
      ∑ lam ∈ lambdaZero c ∩ lambdaOne c, Fintype.card (M lam) ^ 2 =
      ∑ lam ∈ lambdaZero c, Fintype.card (M lam) ^ 2 := by
    rw [lambdaTwo_def, ← Finset.sdiff_inter_self_right (lambdaZero c) (lambdaOne c),
      Finset.inter_comm (lambdaOne c) (lambdaZero c),
      Finset.sum_sdiff (Finset.inter_subset_left : lambdaZero c ∩ lambdaOne c ⊆ lambdaZero c)]
  have hL0 : ∑ μ : Λ with c.cellForm μ ≠ 0, Module.finrank K (c.SimpleQuotient μ) ^ 2 =
      (∑ lam ∈ lambdaTwo c, Module.finrank K (c.SimpleQuotient lam) ^ 2) +
        ∑ lam ∈ lambdaZero c ∩ lambdaOne c, Fintype.card (M lam) ^ 2 := by
    rw [show (Finset.univ.filter fun μ : Λ ↦ c.cellForm μ ≠ 0) = lambdaZero c by
        ext lam; simp [mem_lambdaZero],
      ← Finset.sum_sdiff (Finset.inter_subset_left : lambdaZero c ∩ lambdaOne c ⊆ lambdaZero c),
      Finset.inter_comm (lambdaZero c) (lambdaOne c), Finset.sdiff_inter_self_right,
      ← lambdaTwo_def, Finset.inter_comm]
    congr 1; refine Finset.sum_congr rfl fun lam hlam ↦ ?_
    have hsum := c.finrank_cellRadical_add_finrank_simpleQuotient lam
    have hrad0 : Module.finrank K ((c.cellRadical lam).restrictScalars K) = 0 := by
      rw [(mem_lambdaOne c lam).mp (Finset.mem_inter.mp hlam).2,
        Submodule.restrictScalars_bot, finrank_bot]
    rw [hrad0, zero_add] at hsum; rw [hsum]
  have hle_L2 : ∑ lam ∈ lambdaTwo c, Module.finrank K (c.SimpleQuotient lam) ^ 2 ≤
      ∑ lam ∈ lambdaTwo c, Fintype.card (M lam) ^ 2 := Finset.sum_le_sum fun lam _ ↦ by
    have hsum := c.finrank_cellRadical_add_finrank_simpleQuotient lam
    exact Nat.pow_le_pow_left (by omega) 2
  rw [hA, ← hpart03, ← hpart21, hL0] at h13
  have hsum_pt :
      (∑ lam ∈ lambdaTwo c, ((Fintype.card (M lam) +
          Module.finrank K ((c.cellRadical lam).restrictScalars K)) *
          Module.finrank K (c.SimpleQuotient lam) + Module.finrank K (c.SimpleQuotient lam) ^ 2)) +
        ∑ lam ∈ lambdaTwo c, Module.finrank K ((c.cellRadical lam).restrictScalars K) ^ 2 =
      (∑ lam ∈ lambdaTwo c, Fintype.card (M lam) ^ 2) +
        ∑ lam ∈ lambdaTwo c, Module.finrank K (c.SimpleQuotient lam) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun lam _ ↦ by
      have hsum := c.finrank_cellRadical_add_finrank_simpleQuotient lam; rw [← hsum]; ring
  rw [Finset.sum_add_distrib] at hsum_pt; omega

/-- Dimension inequality over a field `K`, stated in `ℤ` to prevent natural-number subtraction
truncation:
`∑_{λ ∈ Λ_2} (dim_K L_λ)^2 - ∑_{λ ∈ Λ_3} n_λ^2 ≤ ∑_{λ ∈ Λ_2} (dim_K rad λ)^2 - ∑_{λ ∈ Λ_4} n_λ^2`.
-/
theorem sum_sq_finrank_simpleQuotient_sub_le (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) :
    (∑ lam ∈ lambdaTwo c, (Module.finrank K (c.SimpleQuotient lam) : ℤ) ^ 2) -
        ∑ lam ∈ lambdaThree c, (Fintype.card (M lam) : ℤ) ^ 2 ≤
      (∑ lam ∈ lambdaTwo c,
          (Module.finrank K ((c.cellRadical lam).restrictScalars K) : ℤ) ^ 2) -
        ∑ lam ∈ lambdaFour c hτ, (Fintype.card (M lam) : ℤ) ^ 2 := by
  have hnat := Int.ofNat_le.mpr (sum_sq_finrank_simpleQuotient_add_le c hτ)
  push_cast at hnat; omega

end RadicalDimensionBound

section RadicalCorollaries

/-- Over an integral domain `R`, if `λ` is a minimal element of `Λ` with `rad λ ≠ 0`, then every
cellular basis element `C_{S, T}^λ` belongs to `Ring.jacobson A`. -/
theorem basis_mem_jacobson_of_isMin {R A Λ : Type*} [CommRing R] [IsDomain R] [Ring A]
    [Algebra R A] [PartialOrder Λ] [Finite Λ] {M : Λ → Type*}
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hmin : IsMin lam)
    (hrad : c.cellRadical lam ≠ ⊥) (s t : M lam) :
    c.basis ⟨lam, s, t⟩ ∈ Ring.jacobson A := by
  classical
  cases nonempty_fintype Λ
  have hk : cellScalar c hτ lam = 0 := cellScalar_eq_zero_of_cellRadical_ne_bot c hτ hrad
  have h1 : c.basis ⟨lam, s, t⟩ =
      ∑ i : Σ η : Λᵒᵈ, M (OrderDual.ofDual η) × M (OrderDual.ofDual η),
        ((dualCellBasis c hτ).repr 1 i) •
          (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ (OrderDual.ofDual i.1) i.2.1 i.2.2) := by
    conv_lhs => rw [← mul_one (c.basis ⟨lam, s, t⟩), ← (dualCellBasis c hτ).sum_repr 1,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun ⟨η, u, v⟩ _ ↦ by
      rw [Algebra.mul_smul_comm, dualCellBasis_apply_dual]
  rw [h1]
  refine Ideal.sum_mem _ fun ⟨η, u, v⟩ hmem ↦ ?_
  clear hmem; rw [Algebra.smul_def]; refine Ideal.mul_mem_left _ _ ?_
  change c.basis ⟨lam, s, t⟩ * dualCellElem c hτ (OrderDual.ofDual η) u v ∈ Ring.jacobson A
  by_cases hμ : OrderDual.ofDual η = lam
  · revert u v; rw [hμ]; intro u v
    by_cases htu : t = u
    · subst htu; exact cellProdIdeal_le_jacobson_of_cellScalar_eq_zero c hτ hk
        (basis_mul_dualCellElem_mem_cellProdIdeal c hτ lam s t v)
    · rw [basis_mul_dualCellElem_eq_zero_of_ne c hτ htu]; exact Ideal.zero_mem _
  · have hnotle : ¬ OrderDual.ofDual η ≤ lam := fun hle ↦ hμ (le_antisymm hle (hmin hle))
    rw [basis_mul_dualCellElem_eq_zero_of_not_le c hτ s t u v hnotle]; exact Ideal.zero_mem _

/-- Over an integral domain `R`, if `λ` is a minimal element of `Λ` with `rad λ ≠ 0`, then the
cell layer span `R-span{C_{S, T}^λ | S, T ∈ M(λ)}` is contained in `Ring.jacobson A`. -/
theorem cellLayerSpan_le_jacobson_of_isMin {R A Λ : Type*} [CommRing R] [IsDomain R] [Ring A]
    [Algebra R A] [PartialOrder Λ] [Finite Λ] {M : Λ → Type*}
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (hmin : IsMin lam)
    (hrad : c.cellRadical lam ≠ ⊥) :
    c.cellLayerSpan lam ≤ (Ring.jacobson A).restrictScalars R := by
  rw [c.cellLayerSpan_def, Submodule.span_le]
  rintro _ ⟨⟨s, t⟩, rfl⟩; exact basis_mem_jacobson_of_isMin c hτ hmin hrad s t

/-- Over an integral domain `R`, if `A` is a symmetric algebra on `c.basis` and `λ` is minimal in
`Λ` with `rad λ ≠ 0`, then `c.cellLayerSpan λ` is contained in `Ring.jacobson A`. -/
theorem cellLayerSpan_le_jacobson_of_isMin_of_symmetric {R A Λ : Type*} [CommRing R] [IsDomain R]
    [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ] [DecidableEq Λ] {M : Λ → Type*}
    [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M)
    (hsym : IsSymmetricAlgebraOnBasis c.basis) {lam : Λ} (hmin : IsMin lam)
    (hrad : c.cellRadical lam ≠ ⊥) :
    c.cellLayerSpan lam ≤ (Ring.jacobson A).restrictScalars R := by
  obtain ⟨τ, hτ⟩ := (isSymmetricAlgebraOnBasis_iff_exists_isSymmetricPerfTrace c.basis).mp hsym
  exact cellLayerSpan_le_jacobson_of_isMin c hτ hmin hrad

/-- Over a field `K`, if `r ∈ Ring.jacobson A` has a nonzero coefficient at `C_{S, T}^λ` and zero
coefficients at all `C_{U, V}^μ` with `μ > λ`, then `k_{λ, τ} = 0`. -/
theorem cellScalar_eq_zero_of_mem_jacobson {K A Λ : Type*} [Field K] [Ring A] [Algebra K A]
    [PartialOrder Λ] [Fintype Λ] [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]
    [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis K A M) {τ : A →ₗ[K] K}
    (hτ : τ.IsSymmetricPerfTrace) {r : A} (hr : r ∈ Ring.jacobson A) {lam : Λ} {s t : M lam}
    (hst : c.basis.repr r ⟨lam, s, t⟩ ≠ 0)
    (hupper : ∀ μ : Λ, lam < μ → ∀ u v : M μ, c.basis.repr r ⟨μ, u, v⟩ = 0) :
    cellScalar c hτ lam = 0 := by
  let _ : Module.Finite K A := Module.Finite.of_basis c.basis
  let _ : IsArtinianRing A := IsArtinianRing.of_finite K A
  let w : A := r * dualCellElem c hτ lam t s; let a : K := c.basis.repr r ⟨lam, s, t⟩
  have hw_eq : w = ∑ x : M lam,
      (c.basis.repr r ⟨lam, x, t⟩) • (c.basis ⟨lam, x, t⟩ * dualCellElem c hτ lam t s) := by
    dsimp [w]; conv_lhs => rw [← c.basis.sum_repr r, Finset.sum_mul, Fintype.sum_sigma]
    rw [Finset.sum_eq_single_of_mem lam (Finset.mem_univ _)]
    · rw [Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
      · exact Finset.sum_congr rfl fun x _ ↦ smul_mul_assoc _ _ _
      · intro y _ hyt; exact Finset.sum_eq_zero fun x _ ↦ by
          rw [smul_mul_assoc, basis_mul_dualCellElem_eq_zero_of_ne c hτ hyt, smul_zero]
    · intro eps _ heps; rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hle : lam ≤ eps
      · rw [hupper eps (lt_of_le_of_ne hle heps.symm) x y, zero_smul, zero_mul]
      · rw [smul_mul_assoc, basis_mul_dualCellElem_eq_zero_of_not_le c hτ x y t s hle, smul_zero]
  have hw_sq : w * w = (cellScalar c hτ lam * a) • w := by
    calc w * w
        = ∑ x : M lam, ∑ y : M lam,
            (c.basis.repr r ⟨lam, x, t⟩ * c.basis.repr r ⟨lam, y, t⟩) •
              ((c.basis ⟨lam, x, t⟩ * dualCellElem c hτ lam t s) *
                (c.basis ⟨lam, y, t⟩ * dualCellElem c hτ lam t s)) := by
          conv_lhs => rw [hw_eq]
          simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ x : M lam, (c.basis.repr r ⟨lam, x, t⟩ * a * cellScalar c hτ lam) •
            (c.basis ⟨lam, x, t⟩ * dualCellElem c hτ lam t s) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
          · simp only [← mul_assoc, basis_mul_dualCellElem_mul_basis_mul_dualCellElem,
              ← cellScalar_eq_sum c hτ t, smul_smul]; rfl
          · intro y _ hys; rw [mul_assoc (c.basis ⟨lam, x, t⟩),
              ← mul_assoc (dualCellElem c hτ lam t s),
              dualCellElem_mul_basis_eq_zero_of_ne c hτ hys.symm, zero_mul, mul_zero, smul_zero]
      _ = (cellScalar c hτ lam * a) • w := by
          rw [hw_eq, Finset.smul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul]; congr 1; ring
  have hw_pow : ∀ n : ℕ, w ^ (n + 1) = (cellScalar c hτ lam * a) ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, smul_mul_assoc, hw_sq, smul_smul, pow_succ]
  have hτw : τ w = a := by
    rw [hw_eq, map_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · rw [map_smul, smul_eq_mul, apply_basis_mul_dualCellElem_same]; simp [a]
    · intro x _ hxs; rw [map_smul, smul_eq_mul, apply_basis_mul_dualCellElem_same,
        ite_eq_right (fun h ↦ hxs h.1), mul_zero]
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson A
  have hpow0 : w ^ (n + 1) = 0 := by
    have hmem : w ^ (n + 1) ∈ Ring.jacobson A ^ (n + 1) :=
      Ideal.pow_mem_pow (Ideal.mul_mem_right _ _ hr) (n + 1)
    rwa [Submodule.pow_succ, hn, zero_mul, Ideal.zero_eq_bot, Ideal.mem_bot] at hmem
  have h0 : (cellScalar c hτ lam * a) ^ n * a = 0 := by
    simpa [hw_pow n, map_smul, smul_eq_mul, hτw] using congr_arg τ hpow0
  exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp h0).resolve_right hst))).resolve_right hst

end RadicalCorollaries

end Papers.arxiv_0911_3524
