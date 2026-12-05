module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_3524.DualCellular
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Reduced-Ring Dual Cellularity and Double-Dual Identities

Formalizes the remaining Section 3 results of Yanbo Li, *Radicals of symmetric
cellular algebras* (`arXiv:0911.3524v1`), proved under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Algebra.WeakCellularBasis`,
`LinearMap.IsSymmetricPerfTrace`, `TensorProduct`).

## Main declarations

* `Papers.«arxiv-0911.3524».trace_antiInvolution_dualCellElem_nilpotent_and_sq`: over any
  commutative ring `R`, the diagonal trace scalar `γ = τ(i(D_{S, T}^μ) * C_{S, T}^μ)` satisfies
  `γ ^ 2 = 1` and `IsNilpotent (γ - 1)`.
* `Papers.«arxiv-0911.3524».dualCellularBasis`,
  `Papers.«arxiv-0911.3524».dualCellularBasisOfIsUnitTwo`: dual cellular basis on `Λᵒᵈ`
  (Lemma 3.2) over any reduced commutative ring `R` or when `2 ∈ Rˣ`.
* `Papers.«arxiv-0911.3524».dualCellularBasis_gramMatrix`,
  `Papers.«arxiv-0911.3524».isSymm_dualGramMatrix`,
  `Papers.«arxiv-0911.3524».dualGramMatrix_symm`: identification and symmetry of the dual Gram
  matrix `G'(μ)` over any reduced commutative ring `R`.
* `Papers.«arxiv-0911.3524».dualCellElem_dualCellularBasis`,
  `Papers.«arxiv-0911.3524».dualGramMatrix_dualCellularBasis`: double-dual involution identities
  recovering `c.basis` and `c.gramMatrix`.
* `Papers.«arxiv-0911.3524».dualCellElem_mul_basis_mul_dualCellElem_mul_basis`: dual alternating
  four-fold product formula over any reduced commutative ring `R`.
* `Papers.«arxiv-0911.3524».dualCellLayer_tensorEquiv`,
  `Papers.«arxiv-0911.3524».coe_dualCellLayer_tensorEquiv_tmul`: natural `R`-module isomorphism
  `W_D(λ) ⊗_R i(W_D(λ)) ≃ₗ[R] span_R {D_{S, T}^λ}` (Lemma 3.8).

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 3, lines 332–471):
  * Lemma 3.2 Step 1 (`main.tex:332-343`) over reduced commutative rings and when
    $2 \in R^\times$
  * Dual Gram matrix symmetry and double-dual identities (`main.tex:370-374`)
  * Lemma 3.8 (`main.tex:464-471`)

## Formalization notes

* In Lemma 3.2 (`main.tex:332-343`), Step 1 leaves implicit why
  $\tau(i(D_{S, T}^\lambda) C_{S, T}^\lambda) = 1$ when $\tau \circ i \neq \tau$. Over a general
  commutative ring $R$, this scalar satisfies $\gamma^2 = 1$ and $\gamma - 1 \in \mathrm{nil}(R)$
  (`trace_antiInvolution_dualCellElem_nilpotent_and_sq`), so $\gamma = 1$ whenever $R$ is reduced
  (`dualCellularBasis`) or $2 \in R^\times$ (`dualCellularBasisOfIsUnitTwo`), while failing in
  general over non-reduced rings (`Papers.«arxiv-0911.3524».Counterexample`). Lemma 3.8
  (`dualCellLayer_tensorEquiv`) inherits `[IsReduced R]` from `dualCellularBasis`.
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule TensorProduct Algebra
open scoped Matrix

section NilpotentRootHelpers

private theorem mul_span_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {S : Set A} {z x : A} (hx : x ∈ span R S) (h : ∀ y ∈ S, z * y = 0) : z * x = 0 :=
  Submodule.span_induction h (mul_zero z) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hx

private theorem filter_le_card_lt {Λ : Type*} [PartialOrder Λ] [Fintype Λ] {ν η : Λ}
    (h : η < ν) :
    let _ := Classical.propDecidable
    (Finset.univ.filter (· ≤ η)).card < (Finset.univ.filter (· ≤ ν)).card := by
  classical
  exact Finset.card_lt_card
    ⟨fun ξ hξ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ ξ, (Finset.mem_filter.mp hξ).2.trans h.le⟩,
      fun hsub ↦ not_le_of_gt h
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, le_rfl⟩))).2⟩

private theorem pow_card_eq_zero_of_forall_cellRep_eq_zero {R A Λ : Type*} [CommRing R] [Ring A]
    [Algebra R A] [PartialOrder Λ] [Fintype Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)]
    [∀ μ, DecidableEq (M μ)] (c : WeakCellularBasis R A M) {w : A}
    (hw : ∀ ν : Λ, c.cellRep ν w = 0) : w ^ Fintype.card Λ = 0 := by
  classical
  have hrec : ∀ n ν, (Finset.univ.filter (· ≤ ν)).card ≤ n →
      ∀ s t : M ν, w ^ n * c.basis ⟨ν, s, t⟩ = 0 := fun n ↦ by
    induction n with
    | zero =>
      intro ν hle
      have : 0 < (Finset.univ.filter (· ≤ ν)).card :=
        Finset.card_pos.mpr ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ ν, le_rfl⟩⟩
      omega
    | succ n ih =>
      intro ν hle s t
      have hmem : w * c.basis ⟨ν, s, t⟩ ∈ c.lowerSpan ν := by
        simpa [hw ν] using c.mul_basis_sub_sum_mem w ν s t
      rw [c.lowerSpan_def] at hmem; rw [pow_succ, mul_assoc]
      exact mul_span_eq_zero hmem fun _ ⟨⟨η, a, b⟩, hη, hEq⟩ ↦ hEq ▸
        ih η (Nat.le_of_lt_succ ((filter_le_card_lt hη).trans_le hle)) a b
  rw [← mul_one (w ^ Fintype.card Λ), ← c.basis.sum_repr 1, Finset.mul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [mul_smul_comm, hrec (Fintype.card Λ) i.1 (Finset.card_filter_le _ _) i.2.1 i.2.2,
      smul_zero]

private theorem eq_one_of_sq_eq_one_of_isNilpotent {Z : Type*} [CommRing Z] (h2 : IsUnit (2 : Z))
    {q : Z} (hsq : q ^ 2 = 1) (hnil : IsNilpotent (q - 1)) : q = 1 :=
  sub_eq_zero.mp ((hnil.isUnit_add_left_of_commute h2 (Commute.all _ _)).mul_right_eq_zero.mp
    (by linear_combination hsq))

private theorem exists_sq_eq_one_add_of_isNilpotent {Z : Type*} [CommRing Z] (h2 : IsUnit (2 : Z))
    {n : Z} (hn : IsNilpotent n) : ∃ v : Z, v ^ 2 = 1 + n ∧ IsNilpotent (v - 1) := by
  obtain ⟨N, hN⟩ := hn
  let half : Z := (h2.unit⁻¹ : Zˣ).1
  have hhalf : 2 * half = 1 := h2.mul_val_inv
  have step : ∀ k : ℕ, ∃ v : Z, IsNilpotent (v - 1) ∧ n ^ (2 ^ k) ∣ v ^ 2 - (1 + n) := fun k ↦ by
    induction k with
    | zero => exact ⟨1, by simp, -1, by ring⟩
    | succ k ih =>
      obtain ⟨v, hv, c₀, hc₀⟩ := ih
      have hvu : IsUnit v := by simpa using hv.isUnit_add_one
      let iv : Z := (hvu.unit⁻¹ : Zˣ).1
      let δ := v ^ 2 - (1 + n)
      have hδ : IsNilpotent δ := by
        obtain ⟨q, hq⟩ := (dvd_pow_self n (by positivity : 2 ^ k ≠ 0)).trans ⟨c₀, hc₀⟩
        exact ⟨N, by dsimp [δ]; rw [hq, mul_pow, hN, zero_mul]⟩
      refine ⟨v - half * δ * iv, ?_, (half * iv) ^ 2 * c₀ ^ 2, ?_⟩
      · rw [show v - half * δ * iv - 1 = (v - 1) - δ * (half * iv) by ring]
        obtain ⟨M, hM⟩ := hδ
        exact (Commute.all _ _).isNilpotent_sub hv ⟨M, by rw [mul_pow, hM, zero_mul]⟩
      · have hsq : (v - half * δ * iv) ^ 2 - (1 + n) = (half * iv) ^ 2 * δ ^ 2 := by
          calc (v - half * δ * iv) ^ 2 - (1 + n)
              = δ - (2 * half) * (v * iv) * δ + (half * iv) ^ 2 * δ ^ 2 := by dsimp [δ]; ring
            _ = (half * iv) ^ 2 * δ ^ 2 := by rw [hhalf, hvu.mul_val_inv]; ring
        rw [hsq, show δ = n ^ (2 ^ k) * c₀ from hc₀,
          show (n ^ (2 ^ k) * c₀) ^ 2 = n ^ (2 ^ (k + 1)) * c₀ ^ 2 by
            rw [mul_pow, ← pow_mul, mul_comm (2 ^ k) 2, ← pow_succ']]
        ring
  obtain ⟨v, hv, c₀, hc₀⟩ := step N
  rw [pow_eq_zero_of_le (Nat.le_of_lt Nat.lt_two_pow_self) hN, zero_mul, sub_eq_zero] at hc₀
  exact ⟨v, hc₀, hv⟩

private theorem exists_idem_sqrt_of_sq_sub_one_nilpotent {Z : Type*} [CommRing Z]
    (h2 : IsUnit (2 : Z)) (σ : Z →+* Z) (hσ_inv : ∀ x, σ (σ x) = x) {z₀ : Z}
    (hzσ : z₀ * σ z₀ = 1) (hnz : IsNilpotent (z₀ ^ 2 - 1)) :
    ∃ s₀ e₀ v₀ : Z, IsNilpotent (s₀ - 1) ∧ (z₀ * σ s₀) * s₀ = z₀ ∧
      e₀ = (h2.unit⁻¹ : Zˣ).1 * (1 - z₀ * σ s₀) ∧
      e₀ ^ 2 = e₀ ∧ σ e₀ = e₀ ∧ v₀ * σ v₀ = 1 ∧ e₀ * v₀ ^ 2 = -e₀ * z₀ := by
  have hnorm : ∀ {u : Z}, IsNilpotent (u - 1) → IsNilpotent (u * σ u - 1) := fun {u} hnu ↦ by
    rw [show u * σ u - 1 = (u - 1) * σ u + σ (u - 1) by rw [map_sub, map_one]; ring]
    have ⟨m, hm⟩ := hnu
    exact (Commute.all _ _).isNilpotent_add ⟨m, by rw [mul_pow, hm, zero_mul]⟩
      (IsNilpotent.map hnu σ)
  obtain ⟨s₀, hs₀_sq, hs₀_nil⟩ := exists_sq_eq_one_add_of_isNilpotent h2 hnz
  rw [add_sub_cancel] at hs₀_sq
  have hsσ : s₀ * σ s₀ = 1 := eq_one_of_sq_eq_one_of_isNilpotent h2
    (by rw [mul_pow, ← map_pow, hs₀_sq, map_pow, ← mul_pow, hzσ, one_pow]) (hnorm hs₀_nil)
  let w₀ := z₀ * σ s₀
  have hws : w₀ * s₀ = z₀ := by dsimp [w₀]; rw [mul_assoc, mul_comm (σ s₀), hsσ, mul_one]
  have hw_sq : w₀ ^ 2 = 1 := by
    dsimp [w₀]; rw [mul_pow, ← map_pow, ← hs₀_sq, map_pow, ← mul_pow, hsσ, one_pow]
  have hσw : σ w₀ = w₀ := by
    have hwσ : w₀ * σ w₀ = 1 := by
      calc w₀ * σ w₀ = (z₀ * σ z₀) * (s₀ * σ s₀) := by dsimp [w₀]; rw [map_mul, hσ_inv]; ring
        _ = 1 := by rw [hzσ, hsσ, mul_one]
    calc σ w₀ = w₀ ^ 2 * σ w₀ := by rw [hw_sq, one_mul]
      _ = w₀ := by rw [sq, mul_assoc, hwσ, mul_one]
  let half : Z := (h2.unit⁻¹ : Zˣ).1
  have hhalf : 2 * half = 1 := h2.mul_val_inv
  have hσhalf : σ half = half := by
    have h2σ : 2 * σ half = 1 := by rw [← map_ofNat σ 2, ← map_mul, hhalf, map_one]
    calc σ half = (2 * half) * σ half := by rw [hhalf, one_mul]
      _ = half * (2 * σ half) := by ring
      _ = half := by rw [h2σ, mul_one]
  let e₀ := half * (1 - w₀)
  have he_idem : e₀ ^ 2 = e₀ := by
    calc e₀ ^ 2 = half ^ 2 * (1 - 2 * w₀ + w₀ ^ 2) := by dsimp [e₀]; ring
      _ = (2 * half) * e₀ := by rw [hw_sq]; dsimp [e₀]; ring
      _ = e₀ := by rw [hhalf, one_mul]
  have he_comp : e₀ * (1 - e₀) = 0 := by linear_combination -he_idem
  have hσe : σ e₀ = e₀ := by dsimp [e₀]; rw [map_mul, hσhalf, map_sub, map_one, hσw]
  have hew : e₀ * w₀ = -e₀ := by
    calc e₀ * w₀ = half * (w₀ - w₀ ^ 2) := by dsimp [e₀]; ring
      _ = -e₀ := by rw [hw_sq]; dsimp [e₀]; ring
  have hes_nil : IsNilpotent (e₀ * (s₀ - 1)) := by
    obtain ⟨m, hm⟩ := hs₀_nil; exact ⟨m, by rw [mul_pow, hm, mul_zero]⟩
  obtain ⟨v₀, hv₀_sq, hv₀_nil⟩ := exists_sq_eq_one_add_of_isNilpotent h2 hes_nil
  have hv_rhs : v₀ ^ 2 = -e₀ * z₀ + (1 - e₀) := by
    rw [hv₀_sq, ← hws, show -e₀ * (w₀ * s₀) = (-e₀ * w₀) * s₀ by ring, neg_mul, hew]; ring
  have hvσ : v₀ * σ v₀ = 1 := by
    refine eq_one_of_sq_eq_one_of_isNilpotent h2 ?_ (hnorm hv₀_nil)
    rw [mul_pow, ← map_pow, hv_rhs, map_add, map_mul, map_neg, hσe, map_sub, map_one, hσe]
    calc (-e₀ * z₀ + (1 - e₀)) * (-e₀ * σ z₀ + (1 - e₀))
        = e₀ ^ 2 * (z₀ * σ z₀) - e₀ * (1 - e₀) * (z₀ + σ z₀) + (1 - e₀ - e₀ * (1 - e₀)) := by
          ring
      _ = 1 := by rw [he_idem, hzσ, he_comp]; ring
  exact ⟨s₀, e₀, v₀, hs₀_nil, hws, rfl, he_idem, hσe, hvσ, by
    rw [hv_rhs]; calc e₀ * (-e₀ * z₀ + (1 - e₀)) = -(e₀ ^ 2) * z₀ + e₀ * (1 - e₀) := by ring
      _ = -e₀ * z₀ := by rw [he_idem, he_comp, add_zero]⟩

private theorem cellRep_centralUnit_eq_one_field {K B Λ : Type*} [Field K] [Ring B] [Algebra K B]
    [PartialOrder Λ] [Finite Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (d : WeakCellularBasis K B M) {τ : B →ₗ[K] K} (hτ : τ.IsSymmetricPerfTrace) {z : B}
    (hz_apply : ∀ b : B, τ (d.antiInvolution b).unop = τ (z * b))
    (hz_center : z ∈ Subalgebra.center K B) (hz_inv : z * (d.antiInvolution z).unop = 1)
    (μ : Λ) (t₀ : M μ) : d.cellRep μ z t₀ t₀ = 1 := by
  classical
  cases nonempty_fintype Λ
  let _ : Module.Finite K B := Module.Finite.of_basis d.basis
  have hiz_center : ∀ x ∈ Subalgebra.center K B,
      (d.antiInvolution x).unop ∈ Subalgebra.center K B := fun x hx ↦
    Subalgebra.mem_center_iff.mpr fun b ↦ by
      calc b * (d.antiInvolution x).unop
          = (d.antiInvolution (x * (d.antiInvolution b).unop)).unop := by simp
        _ = (d.antiInvolution ((d.antiInvolution b).unop * x)).unop := by
          rw [Subalgebra.mem_center_iff.mp hx]
        _ = (d.antiInvolution x).unop * b := by simp
  have hγ_sq : ∀ (ν : Λ) (t : M ν), (d.cellRep ν z t t) ^ 2 = 1 := fun ν t ↦ by
    have h1 : d.cellRep ν (z * (d.antiInvolution z).unop) t t = 1 := by simp [hz_inv]
    rw [cellRep_center_mul_diag d hz_center] at h1
    have hdiag := cellRep_center_apply d hz_center ν t t
    rw [ite_eq_left rfl] at hdiag; rwa [← hdiag, ← sq] at h1
  by_cases hchar : (2 : K) = 0
  · rcases sq_eq_one_iff.mp (hγ_sq μ t₀) with h1 | hm1
    · exact h1
    · exact hm1.trans (neg_eq_iff_add_eq_zero.mpr (by simpa [one_add_one_eq_two] using hchar))
  have h2 : IsUnit (2 : K) := Ne.isUnit hchar
  rcases sq_eq_one_iff.mp (hγ_sq μ t₀) with h1 | hm1
  · exact h1
  exfalso
  have hw_rep : ∀ ν : Λ, d.cellRep ν (z ^ 2 - 1) = 0 := fun ν ↦ by
    ext a b
    have hmul := congr_fun (congr_fun (map_mul (d.cellRep ν) z z) a) b
    rw [sq, map_sub, map_one, Matrix.sub_apply, hmul, Matrix.mul_apply, Matrix.zero_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a]
      · rw [← sq, hγ_sq ν a, Matrix.one_apply_eq, sub_self]
      · intro x _ hxa
        rw [cellRep_center_apply d hz_center ν a x, ite_eq_right hxa.symm, zero_mul]
      · exact fun ha ↦ absurd (Finset.mem_univ a) ha
    · rw [Matrix.one_apply_ne hab, sub_zero]
      exact Finset.sum_eq_zero fun x _ ↦ by
        by_cases hax : a = x
        · subst hax; rw [cellRep_center_apply d hz_center ν a b, ite_eq_right hab, mul_zero]
        · rw [cellRep_center_apply d hz_center ν a x, ite_eq_right hax, zero_mul]
  let z₀ : Subalgebra.center K B := ⟨z, hz_center⟩
  let σ : Subalgebra.center K B →+* Subalgebra.center K B :=
    { toFun := fun x ↦ ⟨(d.antiInvolution x.1).unop, hiz_center x.1 x.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext <| by
        simpa [map_mul] using Subalgebra.mem_center_iff.mp (hiz_center x.1 x.2) _
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  have h2Z : IsUnit (2 : Subalgebra.center K B) := by
    simpa [map_ofNat] using (algebraMap K (Subalgebra.center K B)).isUnit_map h2
  have hnz_nil : IsNilpotent (z₀ ^ 2 - 1) :=
    ⟨Fintype.card Λ, Subtype.ext (pow_card_eq_zero_of_forall_cellRep_eq_zero d hw_rep)⟩
  obtain ⟨s₀, e₀, v₀, hs₀_nil, hws, he₀_eq, he_idem, hσe, hvσ, hev_sq⟩ :=
    exists_idem_sqrt_of_sq_sub_one_nilpotent h2Z σ
      (fun x ↦ Subtype.ext (d.antiInvolution_involutive _)) (Subtype.ext hz_inv) hnz_nil
  let e : B := e₀.1; let v : B := v₀.1
  have he_center : e ∈ Subalgebra.center K B := e₀.2
  have hv_center : v ∈ Subalgebra.center K B := v₀.2
  have he_sq_B : e * e = e := by simpa [sq] using congr_arg Subtype.val he_idem
  have h1me_sq_B : (1 - e) * (1 - e) = 1 - e := by
    calc (1 - e) * (1 - e) = 1 - e - (e - e * e) := by noncomm_ring
      _ = 1 - e := by rw [he_sq_B, sub_self, sub_zero]
  have he_inv_B : (d.antiInvolution e).unop = e := congr_arg Subtype.val hσe
  have hv_inv_B : v * (d.antiInvolution v).unop = 1 := congr_arg Subtype.val hvσ
  have hinv_v_B : (d.antiInvolution v).unop * v = 1 :=
    (Subalgebra.mem_center_iff.mp hv_center _).trans hv_inv_B
  have hev_B : e * (v * v) = -(e * z) := by
    calc e * (v * v) = (e₀ * v₀ ^ 2 : Subalgebra.center K B).1 := by simp [sq, e, v]
      _ = (-e₀ * z₀ : Subalgebra.center K B).1 := congr_arg Subtype.val hev_sq
      _ = -(e * z) := by simp [e, z₀, neg_mul]
  let V : Submodule K B := LinearMap.range (LinearMap.mulLeft K e)
  let W : Submodule K B := LinearMap.range (LinearMap.mulLeft K (1 - e))
  have hmem_V : ∀ {x : B}, x ∈ V ↔ e * x = x := fun {x} ↦
    ⟨fun ⟨y, hy⟩ ↦ by rw [← hy]; change e * (e * y) = e * y; rw [← mul_assoc, he_sq_B],
      fun hx ↦ ⟨x, hx⟩⟩
  let ιV : V →ₗ[K] V :=
    { toFun := fun x ↦ ⟨(d.antiInvolution x.1).unop, hmem_V.mpr <| by
        rw [← he_inv_B, ← MulOpposite.unop_mul, ← map_mul,
          Subalgebra.mem_center_iff.mp he_center x.1, hmem_V.mp x.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hιV_inv : ∀ x : V, ιV (ιV x) = x := fun x ↦ Subtype.ext (d.antiInvolution_involutive x.1)
  let B₀ : LinearMap.BilinForm K V :=
    LinearMap.mk₂ K (fun x y ↦ τ (v * x.1 * y.1))
      (fun _ _ _ ↦ by simp [mul_add, add_mul])
      (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc])
      (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [Algebra.mul_smul_comm])
  have hB₀_symm : ∀ x y : V, B₀ x y = B₀ y x := fun x y ↦ by
    change τ (v * x.1 * y.1) = τ (v * y.1 * x.1)
    rw [hτ.apply_mul_comm (v * x.1) y.1, ← mul_assoc, Subalgebra.mem_center_iff.mp hv_center y.1]
  have hB₀_nondeg : ∀ x : V, (∀ y : V, B₀ x y = 0) → x = 0 := fun x hx0 ↦ by
    have hvx : v * x.1 = 0 := hτ.isPerfPair.bijective_left.injective (LinearMap.ext fun b ↦ by
      have hcalc : v * x.1 * b = v * x.1 * (e * b) := by
        calc v * x.1 * b = v * (e * x.1) * b := by rw [hmem_V.mp x.2]
          _ = v * (x.1 * e) * b := by rw [Subalgebra.mem_center_iff.mp he_center x.1]
          _ = v * x.1 * (e * b) := by simp only [mul_assoc]
      change τ (v * x.1 * b) = τ (0 * b)
      rw [hcalc, zero_mul, map_zero]; exact hx0 ⟨e * b, ⟨b, rfl⟩⟩)
    exact Subtype.ext (by rw [← one_mul x.1, ← hinv_v_B, mul_assoc, hvx, mul_zero]; rfl)
  have hB₀_anti : ∀ x y : V, B₀ (ιV x) (ιV y) = -B₀ x y := fun x y ↦ by
    rw [hB₀_symm x y]
    change τ (v * (d.antiInvolution x.1).unop * (d.antiInvolution y.1).unop) = -τ (v * y.1 * x.1)
    have hwV : e * (y.1 * x.1) = y.1 * x.1 := by rw [← mul_assoc, hmem_V.mp y.2]
    have hez : e * z = -(e * (v * v)) := by rw [hev_B, neg_neg]
    have hiv := Subalgebra.mem_center_iff.mp (hiz_center v hv_center)
    have hce := Subalgebra.mem_center_iff.mp he_center
    have hcv := Subalgebra.mem_center_iff.mp hv_center
    calc τ (v * (d.antiInvolution x.1).unop * (d.antiInvolution y.1).unop)
        = τ ((d.antiInvolution ((d.antiInvolution v).unop * (e * (y.1 * x.1)))).unop) := by
          rw [mul_assoc, hτ.apply_mul_comm v]; simp [hwV, mul_assoc]
      _ = τ ((e * z) * (d.antiInvolution v).unop * (y.1 * x.1)) := by
          rw [hz_apply]; congr 1
          rw [← mul_assoc (d.antiInvolution v).unop e, ← hiv e, mul_assoc e, ← mul_assoc z e,
            hce z, ← mul_assoc, ← mul_assoc]
      _ = -τ (v * y.1 * x.1) := by
          rw [hez, neg_mul, neg_mul, map_neg]; congr 2
          calc e * (v * v) * (d.antiInvolution v).unop * (y.1 * x.1)
              = e * v * (v * (d.antiInvolution v).unop) * (y.1 * x.1) := by simp only [mul_assoc]
            _ = (v * e) * (y.1 * x.1) := by rw [hv_inv_B, mul_one, hcv e]
            _ = v * y.1 * x.1 := by rw [mul_assoc, hwV, mul_assoc]
  let Vpos : Submodule K V := LinearMap.ker (ιV - LinearMap.id)
  let Vneg : Submodule K V := LinearMap.ker (ιV + LinearMap.id)
  have hVpos_iso : ∀ {x y : V}, x ∈ Vpos → y ∈ Vpos → B₀ x y = 0 := fun {x y} hx hy ↦ by
    have h := hB₀_anti x y; rw [sub_eq_zero.mp hx, sub_eq_zero.mp hy] at h
    exact (mul_eq_zero.mp (show (2 : K) * B₀ x y = 0 by linear_combination h)).resolve_left hchar
  let ψ : Vpos →ₗ[K] Module.Dual K (V ⧸ Vpos) :=
    { toFun := fun x ↦ Vpos.liftQ (B₀ x.1) fun _ hy ↦ hVpos_iso x.2 hy
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change B₀ (x₁.1 + x₂.1) y = B₀ x₁.1 y + B₀ x₂.1 y; simp
      map_smul' := fun k x ↦ LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change B₀ (k • x.1) y = k * B₀ x.1 y; simp }
  have hψ_inj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun x hx ↦ Subtype.ext <| hB₀_nondeg x.1 fun y ↦
      LinearMap.congr_fun hx (Submodule.Quotient.mk y)
  have hdim_iso : 2 * Module.finrank K Vpos ≤ Module.finrank K V := by
    have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
    rw [Subspace.dual_finrank_eq] at hle
    have := Submodule.finrank_quotient_add_finrank Vpos; omega
  let c' := d.toCellularBasis h2
  have hc'_rep : ∀ ν, c'.cellRep ν = d.cellRep ν := d.toCellularBasis_cellRep h2
  let χ : ∀ ν : Λ, M ν → (Subalgebra.center K B →+* K) := fun ν s ↦
    { toFun := fun x ↦ d.cellRep ν x.1 s s
      map_one' := by simp
      map_mul' := fun x y ↦ cellRep_center_mul_diag d x.2 ν s
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  have hχ_μ : χ μ t₀ e₀ = 1 := by
    have hs1 : χ μ t₀ s₀ = 1 := by
      have hn0 : χ μ t₀ (s₀ - 1) = 0 := (IsNilpotent.map hs₀_nil (χ μ t₀)).eq_zero
      rwa [map_sub, map_one, sub_eq_zero] at hn0
    have hw1 : χ μ t₀ (z₀ * σ s₀) = -1 := by
      have h := congr_arg (χ μ t₀) hws; rw [map_mul, hs1, mul_one] at h; exact h.trans hm1
    have h2half : 2 * χ μ t₀ (h2Z.unit⁻¹ : (Subalgebra.center K B)ˣ).1 = 1 := by
      rw [← map_ofNat (χ μ t₀) 2, ← map_mul, h2Z.mul_val_inv, map_one]
    have hχe : χ μ t₀ e₀ = χ μ t₀ (h2Z.unit⁻¹ : (Subalgebra.center K B)ˣ).1 * 2 := by
      rw [he₀_eq, map_mul, RingHom.map_sub, map_one, hw1, sub_neg_eq_add, one_add_one_eq_two]
    rw [hχe, mul_comm, h2half]
  let S : Finset (Σ ν, M ν × M ν) :=
    Finset.univ.filter fun i ↦ d.cellRep i.1 e i.2.1 i.2.1 ≠ 0
  have hspan_idem : ∀ u ∈ Subalgebra.center K B, u * u = u →
      ∀ T : Finset (Σ ν, M ν × M ν), (∀ i ∉ T, d.cellRep i.1 u i.2.1 i.2.1 = 0) →
      LinearMap.range (LinearMap.mulLeft K u) ≤
        span K ((T.image fun i ↦ u * c'.basis i) : Set B) := fun u hu hu_sq T hT ↦ by
    have hlow : ∀ i ∉ T, u * c'.basis i ∈ c'.lowerSpan i.1 := fun ⟨ν, a, b⟩ hi ↦ by
      have hsum0 : (∑ x : M ν, c'.cellRep ν u x a • c'.basis ⟨ν, x, b⟩) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hc'_rep ν, cellRep_center_apply d hu ν x a]
        by_cases hxa : x = a
        · subst hxa
          have hd := cellRep_center_apply d hu ν x x; rw [ite_eq_left rfl] at hd
          rw [ite_eq_left rfl, ← hd, hT ⟨ν, x, b⟩ hi, zero_smul]
        · rw [ite_eq_right hxa, zero_smul]
      simpa [hsum0] using c'.mul_basis_sub_sum_mem u ν a b
    have hrec : ∀ n : ℕ, ∀ i : Σ ν, M ν × M ν, (Finset.univ.filter (· ≤ i.1)).card ≤ n →
        u * c'.basis i ∈ span K ((T.image fun j ↦ u * c'.basis j) : Set B) := fun n ↦ by
      induction n with
      | zero =>
        intro i hle
        have : 0 < (Finset.univ.filter (· ≤ i.1)).card :=
          Finset.card_pos.mpr ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        omega
      | succ n ih =>
        intro i hle
        by_cases hi : i ∈ T
        · exact subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
        · have hmem := hlow i hi; rw [c'.lowerSpan_def] at hmem
          rw [show u * c'.basis i = u * (u * c'.basis i) by rw [← mul_assoc, hu_sq]]
          refine Submodule.span_induction (hx := hmem)
            (p := fun y _ ↦ u * y ∈ span K ((T.image fun j ↦ u * c'.basis j) : Set B))
            (fun _ hy ↦ by
              obtain ⟨j, hj, rfl⟩ := hy
              exact ih j (Nat.le_of_lt_succ ((filter_le_card_lt hj).trans_le hle)))
            (by rw [mul_zero]; exact zero_mem _)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
            (fun r _ _ h₁ ↦ by rw [Algebra.mul_smul_comm]; exact smul_mem _ r h₁)
    rintro _ ⟨b, rfl⟩; change u * b ∈ _
    rw [← c'.basis.sum_repr b, Finset.mul_sum]
    exact sum_mem fun i _ ↦ by
      rw [Algebra.mul_smul_comm]
      exact smul_mem _ _ (hrec (Fintype.card Λ) i (Finset.card_filter_le _ _))
  have hV_span : V ≤ span K ((S.image fun i ↦ e * c'.basis i) : Set B) :=
    hspan_idem e he_center he_sq_B S fun i hi ↦ by simpa [S] using hi
  have hW_span : W ≤ span K ((Sᶜ.image fun i ↦ (1 - e) * c'.basis i) : Set B) :=
    hspan_idem (1 - e) (Subalgebra.sub_mem _ (Subalgebra.one_mem _) he_center) h1me_sq_B Sᶜ
      fun i hi ↦ by
        have hnz : χ i.1 i.2.1 e₀ ≠ 0 := (Finset.mem_filter.mp (Finset.notMem_compl.mp hi)).2
        have hval1 : χ i.1 i.2.1 e₀ = 1 :=
          mul_left_cancel₀ hnz (by rw [← sq, ← map_pow, he_idem, mul_one])
        change d.cellRep i.1 (1 - e) i.2.1 i.2.1 = 0
        rw [map_sub, map_one, Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero]
        exact hval1.symm
  have hV_le : Module.finrank K V ≤ S.card :=
    (Submodule.finrank_mono hV_span).trans
      ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  have hW_le : Module.finrank K W ≤ Sᶜ.card :=
    (Submodule.finrank_mono hW_span).trans
      ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  have hVW_top : V ⊔ W = ⊤ := _root_.eq_top_iff.mpr fun b _ ↦ by
    rw [show b = e * b + (1 - e) * b by rw [← add_mul, add_sub_cancel, one_mul]]
    exact Submodule.add_mem_sup ⟨b, rfl⟩ ⟨b, rfl⟩
  have hB_card := Module.finrank_eq_card_basis c'.basis
  have hVW_mod := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hVW_top, finrank_top, hB_card] at hVW_mod
  have hS_compl := Finset.card_add_card_compl S
  have hdimV : Module.finrank K V = S.card := by omega
  let swapIdx : (Σ ν, M ν × M ν) → (Σ ν, M ν × M ν) := fun i ↦ ⟨i.1, i.2.2, i.2.1⟩
  have hswap_inv : ∀ i, swapIdx (swapIdx i) = i := fun ⟨_, _, _⟩ ↦ rfl
  have hswap_S : ∀ i ∈ S, swapIdx i ∈ S := fun ⟨ν, a, b⟩ hi ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, swapIdx] at hi ⊢
    rwa [cellRep_center_diag_eq d he_center ν b a]
  let v_fam : (Σ ν, M ν × M ν) → V := fun i ↦ ⟨e * c'.basis i, ⟨c'.basis i, rfl⟩⟩
  have hι_vfam : ∀ i, ιV (v_fam i) = v_fam (swapIdx i) := fun ⟨ν, a, b⟩ ↦ Subtype.ext <| by
    change (d.antiInvolution (e * c'.basis ⟨ν, a, b⟩)).unop = e * c'.basis ⟨ν, b, a⟩
    have hb : (d.antiInvolution (c'.basis ⟨ν, a, b⟩)).unop = c'.basis ⟨ν, b, a⟩ := by
      rw [← d.toCellularBasis_antiInvolution h2]; exact c'.unop_antiInvolution_basis ν a b
    rw [map_mul, MulOpposite.unop_mul, hb, he_inv_B, Subalgebra.mem_center_iff.mp he_center]
  let eIdx := Fintype.equivFin (Σ ν, M ν × M ν)
  let Upper := S.filter fun i ↦ eIdx i < eIdx (swapIdx i)
  have hdiag_mem : (⟨μ, t₀, t₀⟩ : Σ ν, M ν × M ν) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change χ μ t₀ e₀ ≠ 0; simp [hχ_μ]⟩
  have hUpper_sub : Upper ⊆ S.erase ⟨μ, t₀, t₀⟩ := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun hEq ↦ by
      have hlt := (Finset.mem_filter.mp hi).2; rw [hEq] at hlt; exact lt_irrefl _ hlt,
      (Finset.mem_filter.mp hi).1⟩
  have hSwap_sub : Upper.image swapIdx ⊆ S.erase ⟨μ, t₀, t₀⟩ := fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_erase.mpr ⟨fun hEq ↦ by
      have h1 : i = ⟨μ, t₀, t₀⟩ := by simpa [hswap_inv i] using congr_arg swapIdx hEq
      exact (Finset.mem_erase.mp (hUpper_sub hi)).1 h1, hswap_S i (Finset.mem_filter.mp hi).1⟩
  have hdisj : Disjoint Upper (Upper.image swapIdx) := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj₂
    have hlt₁ := (Finset.mem_filter.mp hj₁).2
    have hlt₂ := (Finset.mem_filter.mp hi).2
    rw [hswap_inv] at hlt₁; exact lt_asymm hlt₁ hlt₂
  have hUpper_card : 2 * Upper.card < S.card := by
    have hle := Finset.card_le_card (Finset.union_subset hUpper_sub hSwap_sub)
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective Upper fun x y h ↦ by
        simpa [hswap_inv] using congr_arg swapIdx h,
      Finset.card_erase_of_mem hdiag_mem] at hle
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, hdiag_mem⟩
    omega
  have hV_pm : Vpos ⊔ Vneg = ⊤ := _root_.eq_top_iff.mpr fun x _ ↦ by
    have hxpos : (2 : K)⁻¹ • (x + ιV x) ∈ Vpos := by
      change ιV ((2 : K)⁻¹ • (x + ιV x)) - (2 : K)⁻¹ • (x + ιV x) = 0
      rw [map_smul, map_add, hιV_inv]; module
    have hxneg : (2 : K)⁻¹ • (x - ιV x) ∈ Vneg := by
      change ιV ((2 : K)⁻¹ • (x - ιV x)) + (2 : K)⁻¹ • (x - ιV x) = 0
      rw [map_smul, map_sub, hιV_inv]; module
    rw [show x = (2 : K)⁻¹ • (x + ιV x) + (2 : K)⁻¹ • (x - ιV x) by
      rw [← smul_add, add_add_sub_cancel, ← two_smul K x, smul_smul, inv_mul_cancel₀ hchar,
        one_smul]]
    exact Submodule.add_mem_sup hxpos hxneg
  have hVpm_mod := Submodule.finrank_sup_add_finrank_inf_eq Vpos Vneg
  rw [hV_pm, finrank_top] at hVpm_mod
  let pneg : V →ₗ[K] V := LinearMap.id - ιV
  let projV : B →ₗ[K] V := (LinearMap.mulLeft K e).codRestrict V fun b ↦ ⟨b, rfl⟩
  have hVneg_le : Vneg ≤ span K ((Upper.image fun i ↦ pneg (v_fam i)) : Set V) := fun x hx ↦ by
    have hx_eq : (2 : K)⁻¹ • pneg (projV x.1) = x := by
      rw [show projV x.1 = x from Subtype.ext (hmem_V.mp x.2)]
      change (2 : K)⁻¹ • (x - ιV x) = x
      rw [show ιV x = -x from eq_neg_of_add_eq_zero_left hx, sub_neg_eq_add, ← two_smul K x,
        smul_smul, inv_mul_cancel₀ hchar, one_smul]
    rw [← hx_eq]
    refine smul_mem _ _ <| Submodule.span_induction (hx := hV_span x.2)
      (p := fun y _ ↦ pneg (projV y) ∈ span K ((Upper.image fun i ↦ pneg (v_fam i)) : Set V))
      (fun _ hy ↦ by
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rw [show projV (e * c'.basis i) = v_fam i from
          Subtype.ext (by
            change e * (e * c'.basis i) = e * c'.basis i; rw [← mul_assoc, he_sq_B])]
        rcases lt_trichotomy (eIdx i) (eIdx (swapIdx i)) with hlt | heq | hgt
        · exact subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiS, hlt⟩)))
        · rw [show pneg (v_fam i) = 0 by
            change v_fam i - ιV (v_fam i) = 0; rw [hι_vfam, eIdx.injective heq.symm, sub_self]]
          exact zero_mem _
        · rw [show pneg (v_fam i) = -pneg (v_fam (swapIdx i)) by
            change v_fam i - ιV (v_fam i) = -(v_fam (swapIdx i) - ιV (v_fam (swapIdx i)))
            rw [hι_vfam, hι_vfam, hswap_inv, neg_sub]]
          exact neg_mem (subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _
              (Finset.mem_filter.mpr ⟨hswap_S i hiS, by rwa [hswap_inv]⟩)))))
      (by rw [map_zero, map_zero]; exact zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, map_add]; exact add_mem h₁ h₂)
      (fun k _ _ h₁ ↦ by rw [map_smul, map_smul]; exact smul_mem _ k h₁)
  have hVneg_dim : Module.finrank K Vneg ≤ Upper.card :=
    (Submodule.finrank_mono hVneg_le).trans
      ((finrank_span_finset_le_card _).trans Finset.card_image_le)
  omega

private theorem algMap_cellRep_centralUnit_eq_one {R A Λ K : Type*} [CommRing R] [Ring A]
    [Algebra R A] [PartialOrder Λ] [Finite Λ]
    {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {z : A}
    (hz_apply : ∀ a : A, τ (c.antiInvolution a).unop = τ (z * a))
    (hz_center : z ∈ Subalgebra.center R A) (hz_inv : z * (c.antiInvolution z).unop = 1)
    [Field K] (φ : R →+* K) (μ : Λ) (t₀ : M μ) : φ (c.cellRep μ z t₀ t₀) = 1 := by
  classical
  cases nonempty_fintype Λ
  let _ : Algebra R K := φ.toAlgebra
  have halg : algebraMap R K = φ := rfl
  let b_K : Basis (Σ ν, M ν × M ν) K (K ⊗[R] A) := c.basis.baseChange K
  let a_to_op : A →ₐ[R] (K ⊗[R] A)ᵐᵒᵖ :=
    { toFun := fun a ↦ MulOpposite.op ((1 : K) ⊗ₜ[R] (c.antiInvolution a).unop)
      map_one' := by simp; rfl
      map_mul' := fun x y ↦ MulOpposite.unop_injective <| by
        change (1 : K) ⊗ₜ[R] _ = ((1 : K) ⊗ₜ[R] _) * ((1 : K) ⊗ₜ[R] _)
        rw [map_mul, MulOpposite.unop_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [tmul_add]
      commutes' := fun r ↦ MulOpposite.unop_injective <| by
        change (1 : K) ⊗ₜ[R] (c.antiInvolution (algebraMap R A r)).unop =
          MulOpposite.unop (algebraMap R (K ⊗[R] A)ᵐᵒᵖ r)
        rw [AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']; rfl }
  let i_hom : (K ⊗[R] A) →ₐ[K] (K ⊗[R] A)ᵐᵒᵖ := a_to_op.liftEquiv R K A (K ⊗[R] A)ᵐᵒᵖ
  have hi_tmul : ∀ (k : K) (a : A),
      (i_hom (k ⊗ₜ[R] a)).unop = k ⊗ₜ[R] (c.antiInvolution a).unop := fun k a ↦ by
    change k • ((1 : K) ⊗ₜ[R] (c.antiInvolution a).unop) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hi_inv : ∀ x : K ⊗[R] A, (i_hom (i_hom x).unop).unop = x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul k a => rw [hi_tmul, hi_tmul, c.antiInvolution_involutive]
    | add _ _ hx hy => simp only [map_add, MulOpposite.unop_add, hx, hy]
  let i_K : (K ⊗[R] A) ≃ₐ[K] (K ⊗[R] A)ᵐᵒᵖ :=
    AlgEquiv.ofAlgHom i_hom
      { toFun := fun q ↦ (i_hom q.unop).unop
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp
        commutes' := fun k ↦ by
          change (i_hom (algebraMap K (K ⊗[R] A) k)).unop = algebraMap K (K ⊗[R] A) k
          rw [AlgHom.commutes]; rfl }
      (AlgHom.ext fun q ↦ MulOpposite.unop_injective (hi_inv q.unop)) (AlgHom.ext hi_inv)
  let incR : A →ₗ[R] (K ⊗[R] A) := TensorProduct.mk R K A 1
  have hlow_map : ∀ {ν : Λ} {x : A}, x ∈ c.lowerSpan ν →
      incR x ∈ span K (b_K '' {i | i.1 < ν}) := fun {ν x} hx ↦ by
    rw [c.lowerSpan_def] at hx
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨j, hj, rfl⟩ := hy; exact subset_span ⟨j, hj, c.basis.baseChange_apply K j⟩
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
    | smul r y _ h₁ =>
      change (1 : K) ⊗ₜ[R] (r • y) ∈ _; rw [tmul_smul, ← IsScalarTower.algebraMap_smul K]
      exact smul_mem _ _ h₁
  let c_K : WeakCellularBasis K (K ⊗[R] A) M :=
    { basis := b_K
      antiInvolution := i_K
      antiInvolution_involutive := hi_inv
      unop_antiInvolution_basis_sub_mem := fun ν s t ↦ by
        change (i_hom (b_K ⟨ν, s, t⟩)).unop - b_K ⟨ν, t, s⟩ ∈ _
        rw [c.basis.baseChange_apply K, c.basis.baseChange_apply K, hi_tmul, ← tmul_sub]
        exact hlow_map (c.unop_antiInvolution_basis_sub_mem_lowerSpan ν s t)
      exists_mul_basis := fun x ν s ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul k a =>
          refine ⟨fun u ↦ k * algebraMap R K (c.cellRep ν a u s), fun t ↦ ?_⟩
          have hmem := Submodule.smul_mem (span K (b_K '' {i | i.1 < ν})) k
            (hlow_map (c.mul_basis_sub_sum_mem a ν s t))
          convert hmem using 1
          simp only [b_K, incR, map_sub, map_sum, smul_sub, Finset.smul_sum]
          congr 1
          · rw [c.basis.baseChange_apply K, TensorProduct.mk_apply,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.smul_tmul',
              smul_eq_mul, mul_one]
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [c.basis.baseChange_apply K, TensorProduct.mk_apply, tmul_smul,
              ← IsScalarTower.algebraMap_smul (R := R) K, ← mul_smul]
        | add _ _ ih₁ ih₂ =>
          rcases ih₁ with ⟨r₁, hr₁⟩; rcases ih₂ with ⟨r₂, hr₂⟩
          refine ⟨fun u ↦ r₁ u + r₂ u, fun t ↦ ?_⟩
          convert add_mem (hr₁ t) (hr₂ t) using 1
          simp only [add_mul, add_smul, Finset.sum_add_distrib]; abel }
  let τ_K : (K ⊗[R] A) →ₗ[K] K := ((Algebra.linearMap R K).comp τ).liftBaseChange K
  have hτK_tmul : ∀ (k : K) (a : A),
      τ_K (k ⊗ₜ[R] a) = k * algebraMap R K (τ a) := fun _ _ ↦ rfl
  have hτ_K : τ_K.IsSymmetricPerfTrace := by
    rw [LinearMap.isSymmetricPerfTrace_iff_isUnit_det τ_K b_K]
    refine ⟨?_, fun x y ↦ ?_⟩
    · have hmat :
          τ_K.mulGramMatrix b_K = (algebraMap R K).mapMatrix (τ.mulGramMatrix c.basis) := by
        ext i j
        rw [LinearMap.mulGramMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          LinearMap.mulGramMatrix_apply, c.basis.baseChange_apply K i,
          c.basis.baseChange_apply K j, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hτK_tmul,
          one_mul]
      rw [hmat, ← RingHom.map_det]
      exact (algebraMap R K).isUnit_map
        ((LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair τ c.basis).mpr hτ.isPerfPair)
    · induction x using TensorProduct.inductionOn with
      | tmul k₁ a₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul k₂ a₂ =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hτK_tmul,
            hτK_tmul, hτ.apply_mul_comm a₁ a₂, mul_comm k₁ k₂]
        | add _ _ hy₁ hy₂ => rw [mul_add, add_mul, map_add, map_add, hy₁, hy₂]
      | add _ _ hx₁ hx₂ => rw [add_mul, mul_add, map_add, map_add, hx₁, hx₂]
  let z_K : K ⊗[R] A := (1 : K) ⊗ₜ[R] z
  have hzK_apply : ∀ b : K ⊗[R] A, τ_K (c_K.antiInvolution b).unop = τ_K (z_K * b) := fun b ↦ by
    induction b using TensorProduct.inductionOn with
    | tmul k a =>
      change τ_K (i_hom (k ⊗ₜ[R] a)).unop = τ_K (((1 : K) ⊗ₜ[R] z) * (k ⊗ₜ[R] a))
      rw [hi_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hτK_tmul, hτK_tmul, hz_apply a]
    | add _ _ hb₁ hb₂ => simp only [map_add, MulOpposite.unop_add, mul_add, hb₁, hb₂]
  have hzK_center : z_K ∈ Subalgebra.center K (K ⊗[R] A) :=
    Subalgebra.mem_center_iff.mpr fun b ↦ by
      induction b using TensorProduct.inductionOn with
      | tmul k a =>
        change (k ⊗ₜ[R] a) * ((1 : K) ⊗ₜ[R] z) = ((1 : K) ⊗ₜ[R] z) * (k ⊗ₜ[R] a)
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, Subalgebra.mem_center_iff.mp hz_center a]
      | add _ _ hb₁ hb₂ => rw [add_mul, mul_add, hb₁, hb₂]
  have hzK_inv : z_K * (c_K.antiInvolution z_K).unop = 1 := by
    change ((1 : K) ⊗ₜ[R] z) * (i_hom ((1 : K) ⊗ₜ[R] z)).unop = 1
    rw [hi_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hz_inv]
    exact Algebra.TensorProduct.one_def.symm
  have h1 := cellRep_centralUnit_eq_one_field c_K hτ_K hzK_apply hzK_center hzK_inv μ t₀
  have hrep_eq : c_K.cellRep μ z_K t₀ t₀ = φ (c.cellRep μ z t₀ t₀) := by
    rw [WeakCellularBasis.cellRep_apply, WeakCellularBasis.cellRep_apply]
    change b_K.repr (((1 : K) ⊗ₜ[R] z) * b_K ⟨μ, t₀, t₀⟩) ⟨μ, t₀, t₀⟩ = _
    rw [c.basis.baseChange_apply K, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      c.basis.baseChange_repr_tmul K, Algebra.smul_def, mul_one, halg]
  rwa [hrep_eq] at h1

end NilpotentRootHelpers

section ReducedDualCellularity

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Over any commutative ring `R`, the diagonal trace scalar `γ = τ(i(D_{S, T}^μ) * C_{S, T}^μ)`
satisfies `γ ^ 2 = 1` and `IsNilpotent (γ - 1)`. -/
theorem trace_antiInvolution_dualCellElem_nilpotent_and_sq (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (s t : M μ) :
    let γ := τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩)
    γ ^ 2 = 1 ∧ IsNilpotent (γ - 1) := by
  obtain ⟨z, ⟨hz_apply, hz_center, _, hz_inv⟩, _⟩ :=
    LinearMap.existsUnique_centralUnit_apply_antiInvolution hτ c.antiInvolution
      c.antiInvolution_involutive
  have hγ_eq : τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩) =
      c.cellRep μ z t t := by
    rw [unop_antiInvolution_dualCellElem_mul_basis, hz_apply, ← mul_assoc]
    have hkill := mul_dualCellElem_eq_zero_of_mem_lowerSpan c hτ
      (c.mul_basis_sub_sum_mem z μ t s) s t
    rw [sub_mul, sub_eq_zero] at hkill; rw [hkill]; simp [Finset.sum_mul]
  dsimp only; rw [hγ_eq]
  refine ⟨?_, ?_⟩
  · have h1 : c.cellRep μ (z * (c.antiInvolution z).unop) t t = 1 := by simp [hz_inv]
    rw [cellRep_center_mul_diag c hz_center] at h1
    have hdiag := cellRep_center_apply c hz_center μ t t
    rw [ite_eq_left rfl] at hdiag; rwa [← hdiag, ← sq] at h1
  · rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P (hP : P.IsPrime)
    let K := FractionRing (R ⧸ P)
    let φ : R →+* K := (algebraMap (R ⧸ P) K).comp (Ideal.Quotient.mk P)
    have hφ0 : φ (c.cellRep μ z t t - 1) = 0 := by
      rw [map_sub, map_one,
        algMap_cellRep_centralUnit_eq_one c hτ hz_apply hz_center hz_inv φ μ t, sub_self]
    exact Ideal.Quotient.eq_zero_iff_mem.mp
      (IsFractionRing.injective (R ⧸ P) K (hφ0.trans (map_zero _).symm))

/-- Dual cellular basis over any reduced commutative ring `R`, indexed over `Λᵒᵈ`. -/
noncomputable def dualCellularBasis [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    WeakCellularBasis R A (fun μ : Λᵒᵈ ↦ M (OrderDual.ofDual μ)) :=
  dualCellularBasisOfScalarEqOne c hτ fun μ s t ↦
    sub_eq_zero.mp (trace_antiInvolution_dualCellElem_nilpotent_and_sq c hτ μ s t).2.eq_zero

@[simp]
theorem dualCellularBasis_basis [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : (dualCellularBasis c hτ).basis = dualCellBasis c hτ := by
  rw [dualCellularBasis, dualCellularBasisOfScalarEqOne_basis]

@[simp]
theorem dualCellularBasis_antiInvolution [IsReduced R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) :
    (dualCellularBasis c hτ).antiInvolution = c.antiInvolution := by
  rw [dualCellularBasis, dualCellularBasisOfScalarEqOne_antiInvolution]

@[simp]
theorem dualCellularBasis_lowerSpan [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    (dualCellularBasis c hτ).lowerSpan (OrderDual.toDual μ) = upperDualSpan c hτ μ := by
  rw [dualCellularBasis, dualCellularBasisOfScalarEqOne_lowerSpan]

/-- Dual cellular basis over any commutative ring `R` in which `2` is invertible. -/
noncomputable def dualCellularBasisOfIsUnitTwo (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (h2 : IsUnit (2 : R)) :
    WeakCellularBasis R A (fun μ : Λᵒᵈ ↦ M (OrderDual.ofDual μ)) :=
  dualCellularBasisOfScalarEqOne c hτ fun μ s t ↦ by
    obtain ⟨hsq, hnil⟩ := trace_antiInvolution_dualCellElem_nilpotent_and_sq c hτ μ s t
    exact eq_one_of_sq_eq_one_of_isNilpotent h2 hsq hnil

@[simp]
theorem dualCellularBasisOfIsUnitTwo_basis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (h2 : IsUnit (2 : R)) :
    (dualCellularBasisOfIsUnitTwo c hτ h2).basis = dualCellBasis c hτ := by
  rw [dualCellularBasisOfIsUnitTwo, dualCellularBasisOfScalarEqOne_basis]

@[simp]
theorem dualCellularBasisOfIsUnitTwo_antiInvolution (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (h2 : IsUnit (2 : R)) :
    (dualCellularBasisOfIsUnitTwo c hτ h2).antiInvolution = c.antiInvolution := by
  rw [dualCellularBasisOfIsUnitTwo, dualCellularBasisOfScalarEqOne_antiInvolution]

@[simp]
theorem dualCellularBasisOfIsUnitTwo_lowerSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (h2 : IsUnit (2 : R)) (μ : Λ) :
    (dualCellularBasisOfIsUnitTwo c hτ h2).lowerSpan (OrderDual.toDual μ) =
      upperDualSpan c hτ μ := by
  rw [dualCellularBasisOfIsUnitTwo, dualCellularBasisOfScalarEqOne_lowerSpan]

end ReducedDualCellularity

section DualBasisProperties

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Over a reduced commutative ring, `(dualCellularBasis c hτ).gramMatrix (toDual μ)` equals
`dualGramMatrix c hτ μ`. -/
@[simp]
theorem dualCellularBasis_gramMatrix [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    (dualCellularBasis c hτ).gramMatrix (OrderDual.toDual μ) = dualGramMatrix c hτ μ := by
  ext (t : M μ) (u : M μ)
  have h1 := WeakCellularBasis.gramMatrix_apply (dualCellularBasis c hτ) (OrderDual.toDual μ) t u
  have h2 := WeakCellularBasis.cellRep_apply (dualCellularBasis c hτ) (OrderDual.toDual μ)
    ((dualCellularBasis c hτ).basis ⟨OrderDual.toDual μ, t, t⟩) t u
  rw [h1, h2, dualCellularBasis_basis, dualGramMatrix_apply, dualCellBasis_apply,
    dualCellBasis_apply]

/-- Symmetry of `dualGramMatrix c hτ μ` over any reduced commutative ring. -/
theorem isSymm_dualGramMatrix [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) : (dualGramMatrix c hτ μ).IsSymm := by
  rw [← dualCellularBasis_gramMatrix]
  exact (dualCellularBasis c hτ).isSymm_gramMatrix (OrderDual.toDual μ)

/-- Entrywise symmetry `Ψ(T, U) = Ψ(U, T)` over any reduced commutative ring. -/
theorem dualGramMatrix_symm [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (t u : M μ) :
    dualGramMatrix c hτ μ t u = dualGramMatrix c hτ μ u t :=
  (isSymm_dualGramMatrix c hτ μ).apply u t

/-- Double-dual involution recovering `c.basis` from `dualCellularBasis c hτ`. -/
@[simp]
theorem dualCellElem_dualCellularBasis [IsReduced R] (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    dualCellElem (dualCellularBasis c hτ) hτ (OrderDual.toDual lam) s t =
      c.basis ⟨lam, s, t⟩ := by
  rw [dualCellElem_def (dualCellularBasis c hτ) hτ (OrderDual.toDual lam) s t]; symm
  refine eq_symmDualBasis_of_forall_apply_mul (dualCellularBasis c hτ).basis hτ
    (d := fun q ↦ c.basis ⟨OrderDual.ofDual q.1, q.2.2, q.2.1⟩) (fun ⟨ν, u, v⟩ ⟨η, x, y⟩ ↦ ?_)
    ⟨OrderDual.toDual lam, t, s⟩
  rw [dualCellularBasis_basis]
  change τ (c.basis ⟨OrderDual.ofDual η, y, x⟩ *
    dualCellBasis c hτ ⟨OrderDual.toDual (OrderDual.ofDual ν), u, v⟩) = _
  rw [dualCellBasis_apply, apply_basis_mul_dualCellElem]
  by_cases h : OrderDual.ofDual η = OrderDual.ofDual ν
  · have h' : η = ν := OrderDual.ofDual.injective h; subst h'; simp [and_comm, eq_comm]
  · have hne : (⟨ν, u, v⟩ : Σ θ : Λᵒᵈ, M (OrderDual.ofDual θ) × M (OrderDual.ofDual θ)) ≠
        ⟨η, x, y⟩ := fun heq ↦ h (congr_arg (fun p ↦ OrderDual.ofDual p.1) heq).symm
    simp [h, hne]

/-- Double-dual Gram matrix identity recovering `c.gramMatrix λ`. -/
@[simp]
theorem dualGramMatrix_dualCellularBasis [IsReduced R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    dualGramMatrix (dualCellularBasis c hτ) hτ (OrderDual.toDual lam) = c.gramMatrix lam := by
  ext (t : M lam) (u : M lam)
  rw [dualGramMatrix_apply (dualCellularBasis c hτ) hτ (OrderDual.toDual lam) t u,
    dualCellElem_dualCellularBasis c hτ lam t t, dualCellElem_dualCellularBasis c hτ lam u u,
    WeakCellularBasis.gramMatrix_apply, WeakCellularBasis.cellRep_apply,
    dualCellBasis_repr_apply (dualCellularBasis c hτ) hτ _ (OrderDual.toDual lam) t u,
    dualCellularBasis_basis, dualCellBasis_apply c hτ lam u t, hτ.apply_mul_comm,
    basis_repr_eq_apply_symmDualBasis_mul c.basis hτ, ← dualCellElem_def]

/-- Dual alternating four-fold product formula over any reduced commutative ring. -/
theorem dualCellElem_mul_basis_mul_dualCellElem_mul_basis [IsReduced R]
    (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ)
    (s t u v p : M lam) :
    dualCellElem c hτ lam s t * c.basis ⟨lam, t, u⟩ * dualCellElem c hτ lam u v *
        c.basis ⟨lam, v, p⟩ =
      (∑ y : M lam, c.gramMatrix lam y u * dualGramMatrix c hτ lam y u) •
        (dualCellElem c hτ lam s t * c.basis ⟨lam, t, p⟩) := by
  have h := basis_mul_dualCellElem_mul_basis_mul_dualCellElem (dualCellularBasis c hτ) hτ
    (OrderDual.toDual lam) s t u v p
  rw [dualCellularBasis_basis, dualCellBasis_apply c hτ lam s t, dualCellBasis_apply c hτ lam u v,
    dualCellElem_dualCellularBasis c hτ lam t u, dualCellElem_dualCellularBasis c hτ lam v p,
    dualCellElem_dualCellularBasis c hτ lam t p, dualCellularBasis_gramMatrix] at h
  change _ = (∑ y : M lam, dualGramMatrix c hτ lam y v *
      dualGramMatrix (dualCellularBasis c hτ) hτ (OrderDual.toDual lam) y v) • _ at h
  rw [dualGramMatrix_dualCellularBasis] at h
  rwa [(Finset.sum_congr rfl fun y _ ↦ mul_comm _ _).trans
    ((cellScalar_eq_sum c hτ v).symm.trans (cellScalar_eq_sum c hτ u))] at h

/-- Natural `R`-module isomorphism
`W_D(λ) ⊗_R i(W_D(λ)) ≃ₗ[R] R-span{D_{S, T}^λ | S, T ∈ M(λ)}`. -/
noncomputable def dualCellLayer_tensorEquiv [IsReduced R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    ((dualCellularBasis c hτ).CellModule (OrderDual.toDual lam) ⊗[R]
      (dualCellularBasis c hτ).OpCellModule (OrderDual.toDual lam)) ≃ₗ[R]
      (dualCellularBasis c hτ).cellLayerSpan (OrderDual.toDual lam) :=
  (dualCellularBasis c hτ).cellLayerEquivTensor (OrderDual.toDual lam)

/-- Evaluation of `dualCellLayer_tensorEquiv` on pure basis tensors `D_S ⊗ D_T`. -/
theorem coe_dualCellLayer_tensorEquiv_tmul [IsReduced R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t : M lam) :
    ((dualCellLayer_tensorEquiv c hτ lam
      ((dualCellularBasis c hτ).cellBasis (OrderDual.toDual lam) s ⊗ₜ[R]
        (dualCellularBasis c hτ).opCellBasis (OrderDual.toDual lam) t) :
        (dualCellularBasis c hτ).cellLayerSpan (OrderDual.toDual lam)) : A) =
      dualCellElem c hτ lam s t := by
  have hcoe := (dualCellularBasis c hτ).coe_cellLayerEquivTensor_tmul (OrderDual.toDual lam) s t
  rw [dualCellLayer_tensorEquiv, hcoe, dualCellularBasis_basis]
  exact dualCellBasis_apply c hτ lam s t

end DualBasisProperties

end Papers.arxiv_0911_3524
