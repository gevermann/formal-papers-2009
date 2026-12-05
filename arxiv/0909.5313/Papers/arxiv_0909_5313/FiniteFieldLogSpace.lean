module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0909_5313.FiniteFieldCode
public import Papers.arxiv_0909_5313.UniformNC

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Linear-Space Certificates for Finite-Field Arithmetic and Discrete Logarithms

This module certifies that all finite-field algorithms from `FiniteFieldCode` — addition,
subtraction, scalar multiplication, modular multiplication, polynomial division, irreducibility
testing, search for the least irreducible polynomial `leastIrredCode`, search for the least
primitive generator `leastPrimGenCode`, and discrete logarithm modulo `d` (`dlogModDCode`) —
belong to `ComputableInSpace` with workspace `O(log (p ^ k))` bits whenever `pk = p ^ k` is
available within the caller's space budget.

## Main definitions
* `kEff`: capped degree `min k (Nat.log 2 pk)` guaranteeing `kEff k (p ^ k) = k` for `2 ≤ p` and
  linear binary length of `p ^ kEff k pk` on arbitrary inputs.

## Main results
* `budget_iterate_ctx`: parameterized-step iteration combinator for `ComputableInSpace`.
* `budget_polySubCode_of_pow`, `budget_leastIrredCode_of_pow`,
  `budget_leastPrimGenCode_of_pow`, `budget_dlogModDCode_of_pow`: linear-space certificates for
  the finite-field operations used in the small-bias generator construction.
-/

public section

namespace Papers.arxiv_0909_5313

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-! ### Generic Space Combinators and Capped-Exponent Helpers -/

section Helpers

variable {α β γ : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
  {Bs : α → ℕ}

/-- Capped degree `min k (Nat.log 2 pk)`: equals `k` whenever `pk = p ^ k` (`2 ≤ p`), while
keeping `p ^ kEff k pk` within `O((encNat pk).length)` bits on arbitrary inputs. -/
def kEff (k pk : ℕ) : ℕ :=
  min k (Nat.log 2 pk)

/-- Unfolding equation for `kEff`. -/
theorem kEff_eq (k pk : ℕ) : kEff k pk = min k (Nat.log 2 pk) := by
  rfl

/-- For `2 ≤ p`, `kEff k (p ^ k) = k`. -/
theorem kEff_pow (p k : ℕ) (hp : 2 ≤ p) : kEff k (p ^ k) = k := by
  rw [kEff_eq]
  have hpow : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp k
  have hpos : 0 < p ^ k := Nat.pow_pos (by omega)
  have hle : k ≤ Nat.log 2 (p ^ k) := (Nat.le_log_iff_pow_le one_lt_two hpos.ne').mpr hpow
  exact Nat.min_eq_left hle

private theorem log2_le_length_encNat (m : ℕ) : Nat.log 2 m ≤ (encNat m).length := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact ((Nat.log_lt_iff_lt_pow one_lt_two hm.ne').mpr (Nat.lt_size_self m)).le

private theorem kEff_le_length_encNat (k pk : ℕ) : kEff k pk ≤ (encNat pk).length :=
  (Nat.min_le_right k (Nat.log 2 pk)).trans (log2_le_length_encNat pk)

private theorem length_encNat_pow_le (p t : ℕ) :
    (encNat (p ^ t)).length ≤ (Nat.log 2 p + 1) * t + 1 := by
  have hp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self one_lt_two p
  have hpow : p ^ t < 2 ^ ((Nat.log 2 p + 1) * t + 1) := by
    have h1 : p ^ t ≤ (2 ^ (Nat.log 2 p + 1)) ^ t := Nat.pow_le_pow_left hp.le t
    rw [← pow_mul] at h1
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  exact length_encNat_le_of_lt_two_pow hpow

private theorem length_encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length :=
  Turing.MultiTapeTM.length_encNat_mono h

private theorem length_encNat_le_self' (n : ℕ) : (encNat n).length ≤ n :=
  Turing.MultiTapeTM.length_encNat_le_self n

private theorem length_encBool_le (b : Bool) : (encBool b).length ≤ 2 := by
  cases b <;> decide

private theorem baseP_sum_lt (p t : ℕ) (f : ℕ → ℕ) (hf : ∀ i < t, f i < p) :
    ∑ i ∈ Finset.range t, f i * p ^ i < p ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih fun i hi ↦ hf i (by omega)
    have h2 : f t + 1 ≤ p := hf t (Nat.lt_succ_self t)
    have h3 : (f t + 1) * p ^ t ≤ p * p ^ t := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    omega

/-- Minimum of two naturals within a common space budget. -/
theorem budget_natMin {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x ↦ min (a x) (b x)) encIn encNat Bs := by
  refine (budget_ite (budget_natLe ha hb) ha hb).of_enc_eq fun x ↦ ?_
  congr 1
  by_cases h : a x ≤ b x
  · simp [h]
  · simp [h]; omega

/-- `kEff (kf x) (pkf x)` within a common space budget. -/
theorem budget_kEff {kf pkf : α → ℕ} (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ kEff (kf x) (pkf x)) encIn encNat Bs :=
  (budget_natMin hk (budget_log2 hpk)).of_enc_eq fun _ ↦ rfl

private theorem iterate_ctx_eq {γ β : Type} (step : γ → β → β) (c : γ) (b : β) (t : ℕ) :
    (fun p : γ × β ↦ (p.1, step p.1 p.2))^[t] (c, b) = (c, (step c)^[t] b) := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]

/-- Iterating a context-parameterized step `step (ctx x)` within a common space budget. -/
theorem budget_iterate_ctx [Inhabited γ] [Inhabited β]
    {iters : α → ℕ} {ctx : α → γ} {init : α → β} {step : γ → β → β} {B : α → ℕ}
    (hiters : ComputableInSpace iters encIn encNat Bs)
    (hctx : ComputableInSpace ctx encIn encC Bs)
    (hinit : ComputableInSpace init encIn encB Bs)
    (hstep : ComputableInSpace (fun p : γ × β ↦ step p.1 p.2) (encPair encC encB) encB
      fun p ↦ (encPair encC encB p).length)
    (hstate : ∀ x, ∀ t ≤ iters x, (encB ((step (ctx x))^[t] (init x))).length ≤ B x)
    (hB : B ≼ Bs) :
    ComputableInSpace (fun x ↦ (step (ctx x))^[iters x] (init x)) encIn encB Bs := by
  let step' : γ × β → γ × β := fun p ↦ (p.1, step p.1 p.2)
  have hstep' : ComputableInSpace step' (encPair encC encB) (encPair encC encB)
      fun p ↦ (encPair encC encB p).length :=
    budget_prod (ComputableInSpace.fst encC encB) hstep
  have hlen : ∀ x, ∀ t ≤ iters x,
      (encPair encC encB (step'^[t] (ctx x, init x))).length ≤
        2 * (encC (ctx x)).length + 1 + B x := by
    intro x t ht
    rw [iterate_ctx_eq, length_encPair]
    dsimp only
    have hs := hstate x t ht
    omega
  obtain ⟨c1, hc1⟩ := hctx.length_le
  obtain ⟨c2, hc2⟩ := hB
  have hB' : (fun x ↦ 2 * (encC (ctx x)).length + 1 + B x) ≼ Bs :=
    ⟨2 * c1 + c2 + 1, fun x ↦ by
      have h1 := hc1 x; have h2 := hc2 x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate hiters (budget_prod hctx hinit) hstep' hlen hB').snd').of_enc_eq
    fun x ↦ ?_
  rw [iterate_ctx_eq]

private theorem mul_p_iter (p t : ℕ) : (fun m : ℕ ↦ m * p)^[t] 1 = p ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, pow_succ]

/-- `p ^ min (tf x) (Nat.log 2 (pkf x))` within a common space budget for a fixed constant `p`. -/
theorem budget_pow_const_capped (p : ℕ) {tf pkf : α → ℕ}
    (ht : ComputableInSpace tf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ p ^ min (tf x) (Nat.log 2 (pkf x))) encIn encNat Bs := by
  have hiters := budget_natMin ht (budget_log2 hpk)
  have hstep : ComputableInSpace (fun m : ℕ ↦ m * p) encNat encNat fun m ↦ (encNat m).length :=
    budget_natMul (ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat)))
      (budget_const p)
  have hlen : ∀ x, ∀ t ≤ min (tf x) (Nat.log 2 (pkf x)),
      (encNat ((fun m : ℕ ↦ m * p)^[t] 1)).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
    intro x t ht_le
    rw [mul_p_iter]
    have ht_len : t ≤ (encNat (pkf x)).length :=
      ht_le.trans ((Nat.min_le_right _ _).trans (log2_le_length_encNat (pkf x)))
    exact (length_encNat_pow_le p t).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_len) 1)
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1) ≼ Bs :=
    ⟨(Nat.log 2 p + 2) * (cp + 1), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  refine (budget_iterate hiters (budget_const 1) hstep hlen hB).of_enc_eq fun x ↦ ?_
  rw [mul_p_iter]

end Helpers

/-! ### Base-`p` Polynomial Arithmetic in Linear Space -/

section ArithInSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- `polyAddCode p (kEff (kf x) (pkf x)) (af x) (bf x)` within a common space budget. -/
theorem budget_polyAddCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf af bf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (ha : ComputableInSpace af encIn encNat Bs)
    (hb : ComputableInSpace bf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ polyAddCode p (kEff (kf x) (pkf x)) (af x) (bf x))
      encIn encNat Bs := by
  let encS := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hs1 := ComputableInSpace.fst (encPair encNat encNat) (encPair encNat encNat)
  have hs2 := ComputableInSpace.snd (encPair encNat encNat) (encPair encNat encNat)
  have ha1 := hs1.fst'; have hb1 := hs1.snd'
  have hpw := hs2.fst'; have hacc := hs2.snd'
  have hstep : ComputableInSpace (addStep p) encS encS fun s ↦ (encS s).length := by
    refine (budget_prod
      (budget_prod (budget_natDiv ha1 (budget_const p)) (budget_natDiv hb1 (budget_const p)))
      (budget_prod (budget_natMul hpw (budget_const p))
        (budget_natAdd hacc (budget_natMul
          (budget_natMod (budget_natAdd (budget_natMod ha1 (budget_const p))
            (budget_natMod hb1 (budget_const p))) (budget_const p)) hpw)))).of_enc_eq fun s ↦ ?_
    rw [addStep_eq]
  have hinit : ComputableInSpace (fun x ↦ ((af x, bf x), (1, 0))) encIn encS Bs :=
    budget_prod (budget_prod ha hb) (budget_prod (budget_const 1) (budget_const 0))
  have hlen : ∀ x, ∀ t ≤ kEff (kf x) (pkf x),
      (encS ((addStep p)^[t] ((af x, bf x), (1, 0)))).length ≤
        8 * ((encNat (af x)).length + (encNat (bf x)).length +
          (Nat.log 2 p + 1) * (encNat (pkf x)).length + 4) := by
    intro x t ht
    rw [addStep_iter]
    have ht_len : t ≤ (encNat (pkf x)).length := ht.trans (kEff_le_length_encNat _ _)
    have h1 : (encNat (af x / p ^ t)).length ≤ (encNat (af x)).length :=
      length_encNat_le_of_le (Nat.div_le_self _ _)
    have h2 : (encNat (bf x / p ^ t)).length ≤ (encNat (bf x)).length :=
      length_encNat_le_of_le (Nat.div_le_self _ _)
    have h3 : (encNat (1 * p ^ t)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      rw [one_mul]
      exact (length_encNat_pow_le p t).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_len) 1)
    have hsum_lt : 0 + 1 * ∑ i ∈ Finset.range t,
        ((af x / p ^ i % p + bf x / p ^ i % p) % p) * p ^ i < p ^ t := by
      rw [zero_add, one_mul]
      exact baseP_sum_lt p t _ fun i _ ↦ Nat.mod_lt _ (by omega)
    have h4 : (encNat (0 + 1 * ∑ i ∈ Finset.range t,
        ((af x / p ^ i % p + bf x / p ^ i % p) % p) * p ^ i)).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le hsum_lt.le).trans (by
        exact (length_encNat_pow_le p t).trans
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_len) 1))
    dsimp only [encS]
    simp only [length_encPair]
    omega
  obtain ⟨ca, hca⟩ := ha.length_le
  obtain ⟨cb, hcb⟩ := hb.length_le
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 8 * ((encNat (af x)).length + (encNat (bf x)).length +
      (Nat.log 2 p + 1) * (encNat (pkf x)).length + 4)) ≼ Bs :=
    ⟨8 * (ca + cb + (Nat.log 2 p + 1) * cp + 4), fun x ↦ by
      have := hca x; have := hcb x; have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate (budget_kEff hk hpk) hinit hstep hlen hB).snd'.snd').of_enc_eq
    fun x ↦ by rw [polyAddCode_eq]

/-- `polySubCode p (kEff (kf x) (pkf x)) (af x) (bf x)` within a common space budget. -/
theorem budget_polySubCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf af bf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (ha : ComputableInSpace af encIn encNat Bs)
    (hb : ComputableInSpace bf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ polySubCode p (kEff (kf x) (pkf x)) (af x) (bf x))
      encIn encNat Bs := by
  let encS := encPair (encPair encNat encNat) (encPair encNat encNat)
  have hs1 := ComputableInSpace.fst (encPair encNat encNat) (encPair encNat encNat)
  have hs2 := ComputableInSpace.snd (encPair encNat encNat) (encPair encNat encNat)
  have ha1 := hs1.fst'; have hb1 := hs1.snd'
  have hpw := hs2.fst'; have hacc := hs2.snd'
  have hstep : ComputableInSpace (subStep p) encS encS fun s ↦ (encS s).length := by
    refine (budget_prod
      (budget_prod (budget_natDiv ha1 (budget_const p)) (budget_natDiv hb1 (budget_const p)))
      (budget_prod (budget_natMul hpw (budget_const p))
        (budget_natAdd hacc (budget_natMul
          (budget_natMod (budget_natAdd (budget_natMod ha1 (budget_const p))
            (budget_natSub (budget_const p) (budget_natMod hb1 (budget_const p))))
            (budget_const p)) hpw)))).of_enc_eq fun s ↦ ?_
    rw [subStep_eq]
  have hinit : ComputableInSpace (fun x ↦ ((af x, bf x), (1, 0))) encIn encS Bs :=
    budget_prod (budget_prod ha hb) (budget_prod (budget_const 1) (budget_const 0))
  have hlen : ∀ x, ∀ t ≤ kEff (kf x) (pkf x),
      (encS ((subStep p)^[t] ((af x, bf x), (1, 0)))).length ≤
        8 * ((encNat (af x)).length + (encNat (bf x)).length +
          (Nat.log 2 p + 1) * (encNat (pkf x)).length + 4) := by
    intro x t ht
    rw [subStep_iter]
    have ht_len : t ≤ (encNat (pkf x)).length := ht.trans (kEff_le_length_encNat _ _)
    have h1 := length_encNat_le_of_le (Nat.div_le_self (af x) (p ^ t))
    have h2 := length_encNat_le_of_le (Nat.div_le_self (bf x) (p ^ t))
    have hpow_len : (encNat (p ^ t)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_pow_le p t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_len) 1)
    have h3 : (encNat (1 * p ^ t)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      rwa [one_mul]
    have hsum_lt : 0 + 1 * ∑ i ∈ Finset.range t,
        ((af x / p ^ i % p + (p - bf x / p ^ i % p)) % p) * p ^ i < p ^ t := by
      rw [zero_add, one_mul]
      exact baseP_sum_lt p t _ fun i _ ↦ Nat.mod_lt _ (by omega)
    have h4 := (length_encNat_le_of_le hsum_lt.le).trans hpow_len
    dsimp only [encS]; simp only [length_encPair]; omega
  obtain ⟨ca, hca⟩ := ha.length_le
  obtain ⟨cb, hcb⟩ := hb.length_le
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 8 * ((encNat (af x)).length + (encNat (bf x)).length +
      (Nat.log 2 p + 1) * (encNat (pkf x)).length + 4)) ≼ Bs :=
    ⟨8 * (ca + cb + (Nat.log 2 p + 1) * cp + 4), fun x ↦ by
      have := hca x; have := hcb x; have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate (budget_kEff hk hpk) hinit hstep hlen hB).snd'.snd').of_enc_eq
    fun x ↦ by rw [polySubCode_eq]

/-- `polyScalarMulCode p (kEff (kf x) (pkf x)) (cf x) (af x)` within a common space budget. -/
theorem budget_polyScalarMulCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf cf af : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (hc : ComputableInSpace cf encIn encNat Bs)
    (ha : ComputableInSpace af encIn encNat Bs) :
    ComputableInSpace (fun x ↦ polyScalarMulCode p (kEff (kf x) (pkf x)) (cf x) (af x))
      encIn encNat Bs := by
  let encB := encPair encNat (encPair encNat encNat)
  have hctx_in := ComputableInSpace.fst encNat encB
  have hst := ComputableInSpace.snd encNat encB
  have ha1 := hst.fst'; have hpw := hst.snd'.fst'; have hacc := hst.snd'.snd'
  have hstep : ComputableInSpace (fun q : ℕ × (ℕ × (ℕ × ℕ)) ↦ smulStep p q.1 q.2)
      (encPair encNat encB) encB fun q ↦ (encPair encNat encB q).length := by
    refine (budget_prod (budget_natDiv ha1 (budget_const p))
      (budget_prod (budget_natMul hpw (budget_const p))
        (budget_natAdd hacc (budget_natMul
          (budget_natMod (budget_natMul (budget_natMod hctx_in (budget_const p))
            (budget_natMod ha1 (budget_const p))) (budget_const p)) hpw)))).of_enc_eq fun q ↦ ?_
    rw [smulStep_eq]
  have hinit : ComputableInSpace (fun x ↦ (af x, (1, 0))) encIn encB Bs :=
    budget_prod ha (budget_prod (budget_const 1) (budget_const 0))
  have hlen : ∀ x, ∀ t ≤ kEff (kf x) (pkf x),
      (encB ((smulStep p (cf x))^[t] (af x, (1, 0)))).length ≤
        8 * ((encNat (af x)).length + (Nat.log 2 p + 1) * (encNat (pkf x)).length + 4) := by
    intro x t ht
    rw [smulStep_iter]
    have ht_len : t ≤ (encNat (pkf x)).length := ht.trans (kEff_le_length_encNat _ _)
    have h1 := length_encNat_le_of_le (Nat.div_le_self (af x) (p ^ t))
    have hpow_len : (encNat (p ^ t)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_pow_le p t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ht_len) 1)
    have h3 : (encNat (1 * p ^ t)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      rwa [one_mul]
    have hsum_lt : 0 + 1 * ∑ i ∈ Finset.range t,
        ((cf x % p * (af x / p ^ i % p)) % p) * p ^ i < p ^ t := by
      rw [zero_add, one_mul]
      exact baseP_sum_lt p t _ fun i _ ↦ Nat.mod_lt _ (by omega)
    have h4 := (length_encNat_le_of_le hsum_lt.le).trans hpow_len
    dsimp only [encB]; simp only [length_encPair]; omega
  obtain ⟨ca, hca⟩ := ha.length_le
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 8 * ((encNat (af x)).length +
      (Nat.log 2 p + 1) * (encNat (pkf x)).length + 4)) ≼ Bs :=
    ⟨8 * (ca + (Nat.log 2 p + 1) * cp + 4), fun x ↦ by
      have := hca x; have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx (budget_kEff hk hpk) hc hinit hstep hlen hB).snd'.snd').of_enc_eq
    fun x ↦ by rw [polyScalarMulCode_eq]

/-- `polyMulXModCode p (kEff (kf x) (pkf x)) (tailf x) (af x)` within a common space budget. -/
theorem budget_polyMulXModCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf af : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (ha : ComputableInSpace af encIn encNat Bs) :
    ComputableInSpace (fun x ↦ polyMulXModCode p (kEff (kf x) (pkf x)) (tailf x) (af x))
      encIn encNat Bs := by
  have hke := budget_kEff hk hpk
  have hpow : ComputableInSpace (fun x ↦ p ^ (kEff (kf x) (pkf x) - 1)) encIn encNat Bs := by
    refine (budget_pow_const_capped p (budget_natPred hke) hpk).of_enc_eq fun x ↦ ?_
    congr 2
    have : kEff (kf x) (pkf x) - 1 ≤ Nat.log 2 (pkf x) :=
      (Nat.sub_le _ 1).trans (Nat.min_le_right _ _)
    exact (Nat.min_eq_left this).symm
  have htop := budget_natMod (budget_natDiv ha hpow) (budget_const p)
  have hshift := budget_natMul (budget_natMod ha hpow) (budget_const p)
  have hneg := budget_natMod (budget_natSub (budget_const p) htop) (budget_const p)
  have hsmul := budget_polyScalarMulCode_eff p hp hk hpk hneg htail
  refine (budget_polyAddCode_eff p hp hk hpk hshift hsmul).of_enc_eq fun x ↦ ?_
  rw [polyMulXModCode_eq]

private def mulModStepCapped (p : ℕ) (ctx : (ℕ × ℕ) × (ℕ × (ℕ × ℕ))) (s : ℕ × ℕ) : ℕ × ℕ :=
  let k := kEff ctx.1.1 ctx.1.2
  let i := s.1 - 1
  (i, polyAddCode p k (polyMulXModCode p k ctx.2.1 s.2)
    (polyScalarMulCode p k ((ctx.2.2.2 / p ^ min i (Nat.log 2 ctx.1.2)) % p) ctx.2.2.1))

private theorem mulModStepCapped_iter_eq (p k pk tail a b t : ℕ) (ht : t ≤ kEff k pk) :
    (mulModStepCapped p ((k, pk), (tail, (a, b))))^[t] (kEff k pk, 0) =
      (mulModStep p (kEff k pk) tail a b)^[t] (kEff k pk, 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    rw [mulModStepCapped, mulModStep_eq]
    have hfst : ((mulModStep p (kEff k pk) tail a b)^[t] (kEff k pk, 0)).1 = kEff k pk - t :=
      mulModStep_iter_fst p (kEff k pk) tail a b t (kEff k pk) 0 (by omega)
    have hle : ((mulModStep p (kEff k pk) tail a b)^[t] (kEff k pk, 0)).1 - 1 ≤ Nat.log 2 pk := by
      rw [hfst]; exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.min_le_right _ _))
    rw [Nat.min_eq_left hle]

/-- `polyMulModCode p (kEff (kf x) (pkf x)) (tailf x) (af x) (bf x)` within a common space
budget. -/
theorem budget_polyMulModCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf af bf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (ha : ComputableInSpace af encIn encNat Bs)
    (hb : ComputableInSpace bf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ polyMulModCode p (kEff (kf x) (pkf x)) (tailf x) (af x) (bf x))
      encIn encNat Bs := by
  have : NeZero p := ⟨by omega⟩
  let encC := encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat))
  let encB := encPair encNat encNat
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hk_c := hctx_in.fst'.fst'; have hpk_c := hctx_in.fst'.snd'
  have htail_c := hctx_in.snd'.fst'
  have ha_c := hctx_in.snd'.snd'.fst'; have hb_c := hctx_in.snd'.snd'.snd'
  have hi := budget_natPred hst.fst'
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × (ℕ × ℕ) ↦
      mulModStepCapped p q.1 q.2) (encPair encC encB) encB
      fun q ↦ (encPair encC encB q).length := by
    have hmulx := budget_polyMulXModCode_eff p hp hk_c hpk_c htail_c hst.snd'
    have hpow := budget_pow_const_capped p hi hpk_c
    have hdig := budget_natMod (budget_natDiv hb_c hpow) (budget_const p)
    have hsmul := budget_polyScalarMulCode_eff p hp hk_c hpk_c hdig ha_c
    exact budget_prod hi (budget_polyAddCode_eff p hp hk_c hpk_c hmulx hsmul)
  have hctx := budget_prod (budget_prod hk hpk) (budget_prod htail (budget_prod ha hb))
  have hke := budget_kEff hk hpk
  have hinit : ComputableInSpace (fun x ↦ (kEff (kf x) (pkf x), 0)) encIn encB Bs :=
    budget_prod hke (budget_const 0)
  have hlen : ∀ x, ∀ t ≤ kEff (kf x) (pkf x),
      (encB ((mulModStepCapped p ((kf x, pkf x), (tailf x, (af x, bf x))))^[t]
        (kEff (kf x) (pkf x), 0))).length ≤
        4 * ((Nat.log 2 p + 2) * (encNat (pkf x)).length + 2) := by
    intro x t ht
    rw [mulModStepCapped_iter_eq p _ _ _ _ _ t ht]
    have h1 : ((mulModStep p (kEff (kf x) (pkf x)) (tailf x) (af x) (bf x))^[t]
        (kEff (kf x) (pkf x), 0)).1 ≤ (encNat (pkf x)).length := by
      rw [mulModStep_iter_fst _ _ _ _ _ t _ 0 ht]
      exact (Nat.sub_le _ _).trans (kEff_le_length_encNat _ _)
    have h2 : ((mulModStep p (kEff (kf x) (pkf x)) (tailf x) (af x) (bf x))^[t]
        (kEff (kf x) (pkf x), 0)).2 < p ^ kEff (kf x) (pkf x) :=
      mulModStep_iter_snd_lt p _ _ _ _ t _ 0 (Nat.pow_pos (by omega))
    have hl1 := (length_encNat_le_self' _).trans h1
    have hl2 : (encNat ((mulModStep p (kEff (kf x) (pkf x)) (tailf x) (af x) (bf x))^[t]
        (kEff (kf x) (pkf x), 0)).2).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le h2.le).trans ((length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1))
    have hmul : (Nat.log 2 p + 2) * (encNat (pkf x)).length =
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + (encNat (pkf x)).length := by ring
    dsimp only [encB]; rw [length_encPair]; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 4 * ((Nat.log 2 p + 2) * (encNat (pkf x)).length + 2)) ≼ Bs :=
    ⟨4 * ((Nat.log 2 p + 2) * cp + 2), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx hke hctx hinit hstep hlen hB).snd').of_enc_eq fun x ↦ ?_
  rw [mulModStepCapped_iter_eq p _ _ _ _ _ _ le_rfl, polyMulModCode_eq]

private def modStepCapped (p : ℕ) (ctx : (ℕ × ℕ) × (ℕ × ℕ)) (s : ℕ × ℕ) : ℕ × ℕ :=
  let dQ := kEff ctx.1.1 ctx.1.2
  let i := s.1 - 1
  (i, polyAddCode p dQ (polyMulXModCode p dQ ctx.2.2 s.2)
    ((ctx.2.1 / p ^ min i (Nat.log 2 ctx.1.2)) % p))

private theorem modStepCapped_iter_eq (p k pk dQ tail qTail t : ℕ) (ht : t ≤ kEff k pk) :
    (modStepCapped p ((dQ, pk), (tail, qTail)))^[t] (kEff k pk, 1) =
      (modStep p (kEff dQ pk) tail qTail)^[t] (kEff k pk, 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    rw [modStepCapped, modStep_eq]
    have hfst : ((modStep p (kEff dQ pk) tail qTail)^[t] (kEff k pk, 1)).1 = kEff k pk - t :=
      modStep_iter_fst p _ tail qTail t (kEff k pk) 1 (by omega)
    have hle : ((modStep p (kEff dQ pk) tail qTail)^[t] (kEff k pk, 1)).1 - 1 ≤ Nat.log 2 pk := by
      rw [hfst]; exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.min_le_right _ _))
    rw [Nat.min_eq_left hle]

private theorem modStep_iter_snd_le (p dQ tail qTail t n rem : ℕ) [NeZero p]
    (hrem : rem ≤ max 1 (p ^ dQ)) :
    ((modStep p dQ tail qTail)^[t] (n, rem)).2 ≤ max 1 (p ^ dQ) := by
  induction t generalizing n rem with
  | zero => exact hrem
  | succ t ih =>
    rw [Function.iterate_succ_apply, modStep_eq]
    exact ih _ _ ((polyAddCode_lt p dQ _ _).le.trans (le_max_right 1 _))

/-- `polyModCode p (kEff (kf x) (pkf x)) (tailf x) (kEff (dQf x) (pkf x)) (qTailf x)` within a
common space budget. -/
theorem budget_polyModCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf dQf qTailf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (hdQ : ComputableInSpace dQf encIn encNat Bs)
    (hqTail : ComputableInSpace qTailf encIn encNat Bs) :
    ComputableInSpace
      (fun x ↦ polyModCode p (kEff (kf x) (pkf x)) (tailf x) (kEff (dQf x) (pkf x)) (qTailf x))
      encIn encNat Bs := by
  have : NeZero p := ⟨by omega⟩
  let encC := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encB := encPair encNat encNat
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hdQ_c := hctx_in.fst'.fst'; have hpk_c := hctx_in.fst'.snd'
  have htail_c := hctx_in.snd'.fst'; have hqTail_c := hctx_in.snd'.snd'
  have hi := budget_natPred hst.fst'
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
      modStepCapped p q.1 q.2) (encPair encC encB) encB
      fun q ↦ (encPair encC encB q).length := by
    have hmulx := budget_polyMulXModCode_eff p hp hdQ_c hpk_c hqTail_c hst.snd'
    have hpow := budget_pow_const_capped p hi hpk_c
    have hdig := budget_natMod (budget_natDiv htail_c hpow) (budget_const p)
    exact budget_prod hi (budget_polyAddCode_eff p hp hdQ_c hpk_c hmulx hdig)
  have hctx := budget_prod (budget_prod hdQ hpk) (budget_prod htail hqTail)
  have hke := budget_kEff hk hpk
  have hinit : ComputableInSpace (fun x ↦ (kEff (kf x) (pkf x), 1)) encIn encB Bs :=
    budget_prod hke (budget_const 1)
  have hlen : ∀ x, ∀ t ≤ kEff (kf x) (pkf x),
      (encB ((modStepCapped p ((dQf x, pkf x), (tailf x, qTailf x)))^[t]
        (kEff (kf x) (pkf x), 1))).length ≤
        4 * ((Nat.log 2 p + 2) * (encNat (pkf x)).length + 2) := by
    intro x t ht
    rw [modStepCapped_iter_eq p _ _ _ _ _ t ht]
    have h1 : ((modStep p (kEff (dQf x) (pkf x)) (tailf x) (qTailf x))^[t]
        (kEff (kf x) (pkf x), 1)).1 ≤ (encNat (pkf x)).length := by
      rw [modStep_iter_fst _ _ _ _ t _ 1 ht]
      exact (Nat.sub_le _ _).trans (kEff_le_length_encNat _ _)
    have hmax : max 1 (p ^ kEff (dQf x) (pkf x)) = p ^ kEff (dQf x) (pkf x) :=
      Nat.max_eq_right (Nat.one_le_pow _ _ (by omega))
    have h2 : ((modStep p (kEff (dQf x) (pkf x)) (tailf x) (qTailf x))^[t]
        (kEff (kf x) (pkf x), 1)).2 ≤ p ^ kEff (dQf x) (pkf x) := by
      rw [← hmax]; exact modStep_iter_snd_le p _ _ _ t _ 1 (le_max_left 1 _)
    have hl1 := (length_encNat_le_self' _).trans h1
    have hl2 : (encNat ((modStep p (kEff (dQf x) (pkf x)) (tailf x) (qTailf x))^[t]
        (kEff (kf x) (pkf x), 1)).2).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le h2).trans ((length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1))
    have hmul : (Nat.log 2 p + 2) * (encNat (pkf x)).length =
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + (encNat (pkf x)).length := by ring
    dsimp only [encB]; rw [length_encPair]; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 4 * ((Nat.log 2 p + 2) * (encNat (pkf x)).length + 2)) ≼ Bs :=
    ⟨4 * ((Nat.log 2 p + 2) * cp + 2), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx hke hctx hinit hstep hlen hB).snd').of_enc_eq fun x ↦ ?_
  rw [modStepCapped_iter_eq p _ _ _ _ _ _ le_rfl, polyModCode_eq]

end ArithInSpace

/-! ### Irreducible Search, Primitive Generator Search, and Discrete Log in Linear Space -/

section SearchInSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- `hasDivisorOfDeg p (kEff (kf x) (pkf x)) (tailf x) (kEff (dQf x) (pkf x))` in linear space. -/
theorem budget_hasDivisorOfDeg_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf dQf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (hdQ : ComputableInSpace dQf encIn encNat Bs) :
    ComputableInSpace
      (fun x ↦ hasDivisorOfDeg p (kEff (kf x) (pkf x)) (tailf x) (kEff (dQf x) (pkf x)))
      encIn encBool Bs := by
  let encC := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encB := encPair encNat encBool
  let step : ((ℕ × ℕ) × (ℕ × ℕ)) → (ℕ × Bool) → (ℕ × Bool) :=
    fun c s ↦ divDegStep p (kEff c.1.1 c.1.2) c.2.1 (kEff c.2.2 c.1.2) s
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Bool) ↦ step q.1 q.2)
      (encPair encC encB) encB fun q ↦ (encPair encC encB q).length := by
    have hmod := budget_polyModCode_eff p hp hctx_in.fst'.fst' hctx_in.fst'.snd'
      hctx_in.snd'.fst' hctx_in.snd'.snd' hst.fst'
    refine (budget_prod (budget_natSucc hst.fst')
      (budget_boolOr' hst.snd' (budget_natIsZero hmod))).of_enc_eq fun q ↦ ?_
    dsimp only [step]; rw [divDegStep_eq]
  have hiters : ComputableInSpace (fun x ↦ p ^ kEff (dQf x) (pkf x)) encIn encNat Bs :=
    budget_pow_const_capped p hdQ hpk
  have hctx := budget_prod (budget_prod hk hpk) (budget_prod htail hdQ)
  have hinit : ComputableInSpace (fun _ : α ↦ (0, false)) encIn encB Bs :=
    budget_prod (budget_const 0) (budget_const false)
  have hlen : ∀ x, ∀ t ≤ p ^ kEff (dQf x) (pkf x),
      (encB ((step ((kf x, pkf x), (tailf x, dQf x)))^[t] (0, false))).length ≤
        4 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 2) := by
    intro x t ht
    dsimp only [step]
    rw [divDegStep_iter, Nat.zero_add]
    have hl1 : (encNat t).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le ht).trans ((length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1))
    have hl2 := length_encBool_le (false || (List.range t).any fun i ↦
      decide (polyModCode p (kEff (kf x) (pkf x)) (tailf x) (kEff (dQf x) (pkf x)) (0 + i) = 0))
    dsimp only [encB]; rw [length_encPair]; dsimp only; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 4 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 2)) ≼ Bs :=
    ⟨4 * ((Nat.log 2 p + 1) * cp + 2), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx hiters hctx hinit hstep hlen hB).snd').of_enc_eq fun x ↦ ?_
  dsimp only [step]; rw [hasDivisorOfDeg_eq]

private def irredStepCapped (p : ℕ) (ctx : (ℕ × ℕ) × ℕ) (s : ℕ × Bool) : ℕ × Bool :=
  (s.1 + 1, s.2 && !hasDivisorOfDeg p (kEff ctx.1.1 ctx.1.2) ctx.2 (kEff s.1 ctx.1.2))

private theorem irredStepCapped_iter_eq (p k pk tail t : ℕ) (ht : t ≤ kEff k pk / 2) :
    (irredStepCapped p ((k, pk), tail))^[t] (1, true) =
      (irredStep p (kEff k pk) tail)^[t] (1, true) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    rw [irredStepCapped, irredStep_eq, irredStep_iter]
    have hle : 1 + t ≤ Nat.log 2 pk :=
      (show 1 + t ≤ kEff k pk by omega).trans (Nat.min_le_right _ _)
    have hk : kEff (1 + t) pk = 1 + t := Nat.min_eq_left hle
    rw [hk]

/-- `isIrredCode p (kEff (kf x) (pkf x)) (tailf x)` within a common space budget. -/
theorem budget_isIrredCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ isIrredCode p (kEff (kf x) (pkf x)) (tailf x))
      encIn encBool Bs := by
  let encC := encPair (encPair encNat encNat) encNat
  let encB := encPair encNat encBool
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × Bool) ↦
      irredStepCapped p q.1 q.2) (encPair encC encB) encB
      fun q ↦ (encPair encC encB q).length := by
    have hdiv := budget_hasDivisorOfDeg_eff p hp hctx_in.fst'.fst' hctx_in.fst'.snd'
      hctx_in.snd' hst.fst'
    exact budget_prod (budget_natSucc hst.fst') (budget_boolAnd' hst.snd' (budget_boolNot hdiv))
  have hiters := budget_natDiv (budget_kEff hk hpk) (budget_const 2)
  have hctx := budget_prod (budget_prod hk hpk) htail
  have hinit : ComputableInSpace (fun _ : α ↦ (1, true)) encIn encB Bs :=
    budget_prod (budget_const 1) (budget_const true)
  have hlen : ∀ x, ∀ t ≤ kEff (kf x) (pkf x) / 2,
      (encB ((irredStepCapped p ((kf x, pkf x), tailf x))^[t] (1, true))).length ≤
        4 * ((encNat (pkf x)).length + 2) := by
    intro x t ht
    rw [irredStepCapped_iter_eq p _ _ _ t ht, irredStep_iter]
    have h1 : 1 + t ≤ (encNat (pkf x)).length + 1 := by
      have := kEff_le_length_encNat (kf x) (pkf x); omega
    have hl1 := (length_encNat_le_self' (1 + t)).trans h1
    have hl2 := length_encBool_le (true && (List.range t).all fun i ↦
      !hasDivisorOfDeg p (kEff (kf x) (pkf x)) (tailf x) (1 + i))
    dsimp only [encB]; rw [length_encPair]; dsimp only; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 4 * ((encNat (pkf x)).length + 2)) ≼ Bs :=
    ⟨4 * (cp + 2), fun x ↦ by have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx hiters hctx hinit hstep hlen hB).snd').of_enc_eq fun x ↦ ?_
  rw [irredStepCapped_iter_eq p _ _ _ _ le_rfl, isIrredCode_eq]

private theorem leastSearch_iter_bounds (P : ℕ → Bool) (t : ℕ) :
    let step : ℕ × (Bool × ℕ) → ℕ × (Bool × ℕ) :=
      fun s ↦ (s.1 + 1, (s.2.1 || P s.1, if !s.2.1 && P s.1 then s.1 else s.2.2))
    (step^[t] (0, (false, 0))).1 = t ∧ (step^[t] (0, (false, 0))).2.2 ≤ t := by
  intro step
  obtain ⟨h1, -, h3⟩ := leastSearch_spec P t t le_rfl
  refine ⟨h1, ?_⟩
  cases hf : (step^[t] (0, (false, 0))).2.1
  · have hzero : ∀ m, (step^[m] (0, (false, 0))).2.1 = false →
        (step^[m] (0, (false, 0))).2.2 = 0 := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        rw [Function.iterate_succ_apply'] at hm ⊢
        change ((step^[m] (0, (false, 0))).2.1 || P (step^[m] (0, (false, 0))).1) = false at hm
        have hprev : (step^[m] (0, (false, 0))).2.1 = false := by
          cases h : (step^[m] (0, (false, 0))).2.1
          · rfl
          · simp [h] at hm
        have hPm : P (step^[m] (0, (false, 0))).1 = false := by
          cases h : P (step^[m] (0, (false, 0))).1
          · rfl
          · simp [hprev, h] at hm
        change (if !(step^[m] (0, (false, 0))).2.1 && P (step^[m] (0, (false, 0))).1
          then (step^[m] (0, (false, 0))).1 else (step^[m] (0, (false, 0))).2.2) = 0
        simp [hprev, hPm, ih hprev]
    rw [hzero t hf]; omega
  · exact (h3 hf).1.le

/-- `leastIrredCode p (kEff (kf x) (pkf x))` within a common space budget. -/
theorem budget_leastIrredCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ leastIrredCode p (kEff (kf x) (pkf x))) encIn encNat Bs := by
  let encC := encPair encNat encNat
  let encB := encPair encNat (encPair encBool encNat)
  let step : (ℕ × ℕ) → (ℕ × (Bool × ℕ)) → (ℕ × (Bool × ℕ)) :=
    fun c s ↦ leastIrredStep p (kEff c.1 c.2) s
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hstep : ComputableInSpace (fun q : (ℕ × ℕ) × (ℕ × (Bool × ℕ)) ↦ step q.1 q.2)
      (encPair encC encB) encB fun q ↦ (encPair encC encB q).length := by
    have hok := budget_isIrredCode_eff p hp hctx_in.fst' hctx_in.snd' hst.fst'
    have hpick := budget_boolAnd' (budget_boolNot hst.snd'.fst') hok
    refine (budget_prod (budget_natSucc hst.fst')
      (budget_prod (budget_boolOr' hst.snd'.fst' hok)
        (budget_ite hpick hst.fst' hst.snd'.snd'))).of_enc_eq fun q ↦ ?_
    dsimp only [step]; rw [leastIrredStep_eq]
  have hiters := budget_pow_const_capped p hk hpk
  have hinit : ComputableInSpace (fun _ : α ↦ (0, (false, 0))) encIn encB Bs :=
    budget_prod (budget_const 0) (budget_prod (budget_const false) (budget_const 0))
  have hlen : ∀ x, ∀ t ≤ p ^ kEff (kf x) (pkf x),
      (encB ((step (kf x, pkf x))^[t] (0, (false, 0)))).length ≤
        8 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 3) := by
    intro x t ht
    have hst_eq : step (kf x, pkf x) = fun s ↦
        (s.1 + 1, (s.2.1 || isIrredCode p (kEff (kf x) (pkf x)) s.1,
          if !s.2.1 && isIrredCode p (kEff (kf x) (pkf x)) s.1 then s.1 else s.2.2)) :=
      funext fun s ↦ leastIrredStep_eq p (kEff (kf x) (pkf x)) s
    rw [hst_eq]
    have hbd := leastSearch_iter_bounds (isIrredCode p (kEff (kf x) (pkf x))) t
    have hpow : (encNat (p ^ kEff (kf x) (pkf x))).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1)
    have h1 : (encNat (((fun s : ℕ × Bool × ℕ ↦
        (s.1 + 1, (s.2.1 || isIrredCode p (kEff (kf x) (pkf x)) s.1,
          if !s.2.1 && isIrredCode p (kEff (kf x) (pkf x)) s.1 then s.1 else s.2.2)))^[t]
        (0, (false, 0))).1)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      rw [hbd.1]; exact (length_encNat_le_of_le ht).trans hpow
    have h2 := length_encBool_le (((fun s : ℕ × Bool × ℕ ↦
        (s.1 + 1, (s.2.1 || isIrredCode p (kEff (kf x) (pkf x)) s.1,
          if !s.2.1 && isIrredCode p (kEff (kf x) (pkf x)) s.1 then s.1 else s.2.2)))^[t]
        (0, (false, 0))).2.1)
    have h3 : (encNat (((fun s : ℕ × Bool × ℕ ↦
        (s.1 + 1, (s.2.1 || isIrredCode p (kEff (kf x) (pkf x)) s.1,
          if !s.2.1 && isIrredCode p (kEff (kf x) (pkf x)) s.1 then s.1 else s.2.2)))^[t]
        (0, (false, 0))).2.2)).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le (hbd.2.trans ht)).trans hpow
    dsimp only [encB]; simp only [length_encPair]; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 8 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 3)) ≼ Bs :=
    ⟨8 * ((Nat.log 2 p + 1) * cp + 3), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx hiters (budget_prod hk hpk) hinit hstep hlen hB).snd'.snd').of_enc_eq
    fun x ↦ by dsimp only [step]; rw [leastIrredCode_eq, kEff_eq]

private theorem primGenStep_iter_fst_le (p k tail g t cur : ℕ) [NeZero p] (b : Bool)
    (hcur : cur ≤ max g (p ^ k)) :
    ((primGenStep p k tail g)^[t] (cur, b)).1 ≤ max g (p ^ k) := by
  induction t generalizing cur b with
  | zero => exact hcur
  | succ t ih =>
    rw [Function.iterate_succ_apply, primGenStep_eq]
    exact ih _ _ ((polyMulModCode_lt p k tail cur g).le.trans (le_max_right g _))

/-- `isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) (gf x)` within a common space budget. -/
theorem budget_isPrimGenCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf gf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (hg : ComputableInSpace gf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) (gf x))
      encIn encBool Bs := by
  have : NeZero p := ⟨by omega⟩
  let encC := encPair (encPair encNat encNat) (encPair encNat encNat)
  let encB := encPair encNat encBool
  let step : ((ℕ × ℕ) × (ℕ × ℕ)) → (ℕ × Bool) → (ℕ × Bool) :=
    fun c s ↦ primGenStep p (kEff c.1.1 c.1.2) c.2.1 c.2.2 s
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × Bool) ↦ step q.1 q.2)
      (encPair encC encB) encB fun q ↦ (encPair encC encB q).length := by
    have hmul := budget_polyMulModCode_eff p hp hctx_in.fst'.fst' hctx_in.fst'.snd'
      hctx_in.snd'.fst' hst.fst' hctx_in.snd'.snd'
    have hne1 := budget_boolNot (budget_natEq hst.fst' (budget_const 1))
    refine (budget_prod hmul (budget_boolAnd' hst.snd' hne1)).of_enc_eq fun q ↦ ?_
    dsimp only [step, encB]; rw [primGenStep_eq]
    congr 1
  have hpow := budget_pow_const_capped p hk hpk
  have hiters := budget_natSub hpow (budget_const 2)
  have hctx := budget_prod (budget_prod hk hpk) (budget_prod htail hg)
  have hinit : ComputableInSpace (fun x ↦ (gf x, true)) encIn encB Bs :=
    budget_prod hg (budget_const true)
  have hlen : ∀ x, ∀ t ≤ p ^ kEff (kf x) (pkf x) - 2,
      (encB ((step ((kf x, pkf x), (tailf x, gf x)))^[t] (gf x, true))).length ≤
        4 * ((encNat (gf x)).length + (Nat.log 2 p + 1) * (encNat (pkf x)).length + 3) := by
    intro x t _
    have hle := primGenStep_iter_fst_le p (kEff (kf x) (pkf x)) (tailf x) (gf x) t (gf x) true
      (le_max_left _ _)
    have hpow_len : (encNat (p ^ kEff (kf x) (pkf x))).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1)
    have hl1 : (encNat ((step ((kf x, pkf x), (tailf x, gf x)))^[t] (gf x, true)).1).length ≤
        (encNat (gf x)).length + (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      rcases le_total (gf x) (p ^ kEff (kf x) (pkf x)) with hgp | hpg
      · rw [Nat.max_eq_right hgp] at hle
        exact ((length_encNat_le_of_le hle).trans hpow_len).trans (by omega)
      · rw [Nat.max_eq_left hpg] at hle
        exact (length_encNat_le_of_le hle).trans (by omega)
    have hl2 := length_encBool_le ((step ((kf x, pkf x), (tailf x, gf x)))^[t] (gf x, true)).2
    have hmul : (Nat.log 2 p + 2) * (encNat (pkf x)).length =
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + (encNat (pkf x)).length := by ring
    dsimp only [encB]; rw [length_encPair]; omega
  obtain ⟨cg, hcg⟩ := hg.length_le
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 4 * ((encNat (gf x)).length +
      (Nat.log 2 p + 1) * (encNat (pkf x)).length + 3)) ≼ Bs :=
    ⟨4 * (cg + (Nat.log 2 p + 1) * cp + 3), fun x ↦ by
      have := hcg x; have := hcp x; dsimp only at *; nlinarith⟩
  have hloop := (budget_iterate_ctx hiters hctx hinit hstep hlen hB).snd'
  refine (budget_boolAnd' (budget_boolAnd' (budget_natLe (budget_const 1) hg)
    (budget_natLt hg hpow)) hloop).of_enc_eq fun x ↦ ?_
  dsimp only [step]; rw [isPrimGenCode_eq]; rfl

/-- `leastPrimGenCode p (kEff (kf x) (pkf x)) (tailf x)` within a common space budget. -/
theorem budget_leastPrimGenCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ leastPrimGenCode p (kEff (kf x) (pkf x)) (tailf x))
      encIn encNat Bs := by
  let encC := encPair (encPair encNat encNat) encNat
  let encB := encPair encNat (encPair encBool encNat)
  let step : ((ℕ × ℕ) × ℕ) → (ℕ × (Bool × ℕ)) → (ℕ × (Bool × ℕ)) :=
    fun c s ↦ leastPrimGenStep p (kEff c.1.1 c.1.2) c.2 s
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × ℕ) × (ℕ × (Bool × ℕ)) ↦ step q.1 q.2)
      (encPair encC encB) encB fun q ↦ (encPair encC encB q).length := by
    have hok := budget_isPrimGenCode_eff p hp hctx_in.fst'.fst' hctx_in.fst'.snd'
      hctx_in.snd' hst.fst'
    have hpick := budget_boolAnd' (budget_boolNot hst.snd'.fst') hok
    refine (budget_prod (budget_natSucc hst.fst')
      (budget_prod (budget_boolOr' hst.snd'.fst' hok)
        (budget_ite hpick hst.fst' hst.snd'.snd'))).of_enc_eq fun q ↦ ?_
    dsimp only [step]; rw [leastPrimGenStep_eq]
  have hiters := budget_pow_const_capped p hk hpk
  have hctx := budget_prod (budget_prod hk hpk) htail
  have hinit : ComputableInSpace (fun _ : α ↦ (0, (false, 0))) encIn encB Bs :=
    budget_prod (budget_const 0) (budget_prod (budget_const false) (budget_const 0))
  have hlen : ∀ x, ∀ t ≤ p ^ kEff (kf x) (pkf x),
      (encB ((step ((kf x, pkf x), tailf x))^[t] (0, (false, 0)))).length ≤
        8 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 3) := by
    intro x t ht
    have hst_eq : step ((kf x, pkf x), tailf x) = fun s ↦
        (s.1 + 1, (s.2.1 || isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1,
          if !s.2.1 && isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1
            then s.1 else s.2.2)) :=
      funext fun s ↦ leastPrimGenStep_eq p (kEff (kf x) (pkf x)) (tailf x) s
    rw [hst_eq]
    have hbd := leastSearch_iter_bounds (isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x)) t
    have hpow : (encNat (p ^ kEff (kf x) (pkf x))).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1)
    have h1 : (encNat (((fun s : ℕ × Bool × ℕ ↦
        (s.1 + 1, (s.2.1 || isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1,
          if !s.2.1 && isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1
            then s.1 else s.2.2)))^[t] (0, (false, 0))).1)).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      rw [hbd.1]; exact (length_encNat_le_of_le ht).trans hpow
    have h2 := length_encBool_le (((fun s : ℕ × Bool × ℕ ↦
        (s.1 + 1, (s.2.1 || isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1,
          if !s.2.1 && isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1
            then s.1 else s.2.2)))^[t] (0, (false, 0))).2.1)
    have h3 : (encNat (((fun s : ℕ × Bool × ℕ ↦
        (s.1 + 1, (s.2.1 || isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1,
          if !s.2.1 && isPrimGenCode p (kEff (kf x) (pkf x)) (tailf x) s.1
            then s.1 else s.2.2)))^[t] (0, (false, 0))).2.2)).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le (hbd.2.trans ht)).trans hpow
    dsimp only [encB]; simp only [length_encPair]; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 8 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 3)) ≼ Bs :=
    ⟨8 * ((Nat.log 2 p + 1) * cp + 3), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate_ctx hiters hctx hinit hstep hlen hB).snd'.snd').of_enc_eq fun x ↦ ?_
  dsimp only [step]; rw [leastPrimGenCode_eq, kEff_eq]

private theorem dlogStep_iter_bounds (p k tail g d u t : ℕ) [NeZero p] :
    let st := (dlogStep p k tail g d u)^[t] ((0, 1), (false, 0))
    st.1.1 = t ∧ st.1.2 ≤ max 1 (p ^ k) ∧ st.2.2 ≤ t := by
  induction t with
  | zero => exact ⟨rfl, le_max_left 1 _, Nat.zero_le 0⟩
  | succ t ih =>
    obtain ⟨h1, _, h3⟩ := ih
    rw [Function.iterate_succ_apply', dlogStep_eq]
    dsimp only
    refine ⟨by omega, (polyMulModCode_lt p k tail _ g).le.trans (le_max_right 1 _), ?_⟩
    split_ifs
    · rw [h1]; exact (Nat.mod_le t d).trans (Nat.le_succ t)
    · exact h3.trans (Nat.le_succ t)

/-- `dlogModDCode p (kEff (kf x) (pkf x)) (tailf x) (gf x) (df x) (uf x)` in linear space. -/
theorem budget_dlogModDCode_eff (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf gf df uf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (hg : ComputableInSpace gf encIn encNat Bs)
    (hd : ComputableInSpace df encIn encNat Bs)
    (hu : ComputableInSpace uf encIn encNat Bs) :
    ComputableInSpace
      (fun x ↦ dlogModDCode p (kEff (kf x) (pkf x)) (tailf x) (gf x) (df x) (uf x))
      encIn encNat Bs := by
  have : NeZero p := ⟨by omega⟩
  let encC := encPair (encPair encNat encNat)
    (encPair (encPair encNat encNat) (encPair encNat encNat))
  let encB := encPair (encPair encNat encNat) (encPair encBool encNat)
  let step : ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) → ((ℕ × ℕ) × (Bool × ℕ)) →
      ((ℕ × ℕ) × (Bool × ℕ)) :=
    fun c s ↦ dlogStep p (kEff c.1.1 c.1.2) c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2 s
  have hctx_in := ComputableInSpace.fst encC encB
  have hst := ComputableInSpace.snd encC encB
  have hstep : ComputableInSpace (fun q : ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))) ×
      ((ℕ × ℕ) × (Bool × ℕ)) ↦ step q.1 q.2)
      (encPair encC encB) encB fun q ↦ (encPair encC encB q).length := by
    have hmul := budget_polyMulModCode_eff p hp hctx_in.fst'.fst' hctx_in.fst'.snd'
      hctx_in.snd'.fst'.fst' hst.fst'.snd' hctx_in.snd'.fst'.snd'
    have hhit := budget_natEq hst.fst'.snd' hctx_in.snd'.snd'.snd'
    have hpick := budget_boolAnd' (budget_boolNot hst.snd'.fst') hhit
    have hmod := budget_natMod hst.fst'.fst' hctx_in.snd'.snd'.fst'
    refine (budget_prod (budget_prod (budget_natSucc hst.fst'.fst') hmul)
      (budget_prod (budget_boolOr' hst.snd'.fst' hhit)
        (budget_ite hpick hmod hst.snd'.snd'))).of_enc_eq fun q ↦ ?_
    dsimp only [step]; rw [dlogStep_eq]
  have hiters := budget_natPred (budget_pow_const_capped p hk hpk)
  have hctx := budget_prod (budget_prod hk hpk)
    (budget_prod (budget_prod htail hg) (budget_prod hd hu))
  have hinit : ComputableInSpace (fun _ : α ↦ ((0, 1), (false, 0))) encIn encB Bs :=
    budget_prod (budget_prod (budget_const 0) (budget_const 1))
      (budget_prod (budget_const false) (budget_const 0))
  have hlen : ∀ x, ∀ t ≤ p ^ kEff (kf x) (pkf x) - 1,
      (encB ((step ((kf x, pkf x), ((tailf x, gf x), (df x, uf x))))^[t]
        ((0, 1), (false, 0)))).length ≤
        16 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 3) := by
    intro x t ht
    obtain ⟨h1, h2, h3⟩ := dlogStep_iter_bounds p (kEff (kf x) (pkf x))
      (tailf x) (gf x) (df x) (uf x) t
    have ht_le : t ≤ p ^ kEff (kf x) (pkf x) := ht.trans (Nat.sub_le _ 1)
    have hpow : (encNat (p ^ kEff (kf x) (pkf x))).length ≤
        (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_pow_le p _).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (kEff_le_length_encNat _ _)) 1)
    have hmax : max 1 (p ^ kEff (kf x) (pkf x)) = p ^ kEff (kf x) (pkf x) :=
      Nat.max_eq_right (Nat.one_le_pow _ _ (by omega))
    rw [hmax] at h2
    have hl1 : (encNat ((step ((kf x, pkf x), ((tailf x, gf x), (df x, uf x))))^[t]
        ((0, 1), (false, 0))).1.1).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 := by
      dsimp only [step]; rw [h1]; exact (length_encNat_le_of_le ht_le).trans hpow
    have hl2 : (encNat ((step ((kf x, pkf x), ((tailf x, gf x), (df x, uf x))))^[t]
        ((0, 1), (false, 0))).1.2).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le h2).trans hpow
    have hl3 := length_encBool_le ((step ((kf x, pkf x), ((tailf x, gf x), (df x, uf x))))^[t]
      ((0, 1), (false, 0))).2.1
    have hl4 : (encNat ((step ((kf x, pkf x), ((tailf x, gf x), (df x, uf x))))^[t]
        ((0, 1), (false, 0))).2.2).length ≤ (Nat.log 2 p + 1) * (encNat (pkf x)).length + 1 :=
      (length_encNat_le_of_le (h3.trans ht_le)).trans hpow
    dsimp only [encB]; simp only [length_encPair]; omega
  obtain ⟨cp, hcp⟩ := hpk.length_le
  have hB : (fun x ↦ 16 * ((Nat.log 2 p + 1) * (encNat (pkf x)).length + 3)) ≼ Bs :=
    ⟨16 * ((Nat.log 2 p + 1) * cp + 3), fun x ↦ by
      have := hcp x; dsimp only at *; nlinarith⟩
  have hloop := (budget_iterate_ctx hiters hctx hinit hstep hlen hB).snd'.snd'
  refine (budget_ite (budget_natIsZero hu) (budget_const 0) hloop).of_enc_eq fun x ↦ ?_
  dsimp only [step]; rw [dlogModDCode_eq, kEff_eq]
  by_cases h0 : uf x = 0 <;> simp [h0]

/-! ### Specializations when `pkf x = p ^ kf x` -/

/-- `polySubCode p (kf x) (af x) (bf x)` in `Bs` when `pkf x = p ^ kf x`. -/
theorem budget_polySubCode_of_pow (p : ℕ) (hp : 2 ≤ p) {kf pkf af bf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (hpk_eq : ∀ x, pkf x = p ^ kf x)
    (ha : ComputableInSpace af encIn encNat Bs)
    (hb : ComputableInSpace bf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ polySubCode p (kf x) (af x) (bf x)) encIn encNat Bs :=
  (budget_polySubCode_eff p hp hk hpk ha hb).of_enc_eq fun x ↦ by
    rw [hpk_eq x, kEff_pow p (kf x) hp]

/-- `leastIrredCode p (kf x)` in `Bs` when `pkf x = p ^ kf x`. -/
theorem budget_leastIrredCode_of_pow (p : ℕ) (hp : 2 ≤ p) {kf pkf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (hpk_eq : ∀ x, pkf x = p ^ kf x) :
    ComputableInSpace (fun x ↦ leastIrredCode p (kf x)) encIn encNat Bs :=
  (budget_leastIrredCode_eff p hp hk hpk).of_enc_eq fun x ↦ by
    rw [hpk_eq x, kEff_pow p (kf x) hp]

/-- `leastPrimGenCode p (kf x) (tailf x)` in `Bs` when `pkf x = p ^ kf x`. -/
theorem budget_leastPrimGenCode_of_pow (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (hpk_eq : ∀ x, pkf x = p ^ kf x)
    (htail : ComputableInSpace tailf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ leastPrimGenCode p (kf x) (tailf x)) encIn encNat Bs :=
  (budget_leastPrimGenCode_eff p hp hk hpk htail).of_enc_eq fun x ↦ by
    rw [hpk_eq x, kEff_pow p (kf x) hp]

/-- `dlogModDCode p (kf x) (tailf x) (gf x) (df x) (uf x)` in `Bs` when `pkf x = p ^ kf x`. -/
theorem budget_dlogModDCode_of_pow (p : ℕ) (hp : 2 ≤ p) {kf pkf tailf gf df uf : α → ℕ}
    (hk : ComputableInSpace kf encIn encNat Bs)
    (hpk : ComputableInSpace pkf encIn encNat Bs)
    (hpk_eq : ∀ x, pkf x = p ^ kf x)
    (htail : ComputableInSpace tailf encIn encNat Bs)
    (hg : ComputableInSpace gf encIn encNat Bs)
    (hd : ComputableInSpace df encIn encNat Bs)
    (hu : ComputableInSpace uf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ dlogModDCode p (kf x) (tailf x) (gf x) (df x) (uf x))
      encIn encNat Bs :=
  (budget_dlogModDCode_eff p hp hk hpk htail hg hd hu).of_enc_eq fun x ↦ by
    rw [hpk_eq x, kEff_pow p (kf x) hp]

end SearchInSpace

end Papers.arxiv_0909_5313
