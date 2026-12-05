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

public import Papers.arxiv_0909_5313.AbelianPermAlgebra
public import Papers.arxiv_0909_5313.ZModGadgetsNC

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Extraction and Orbit-Closure `NC^2` Stages for McKenzie–Cook

This module constructs the first half of the logspace-uniform `NC^2` circuit for `b`-bounded
Abelian permutation-group membership (`thm_Luks_algo`, `Arvind.tex:362-365`):

* `mcExtractBit` and `exists_mcExtractStage`: logspace-uniform `NC^2` bit extraction producing the
  `(N + 1) × N × N` Boolean adjacency matrices of the padded generators `g_0, …, g_{N-1}` and
  target permutation `τ`.
* `mcOrbitStage`: `O(log N)`-depth computation of `stepMat g` followed by `Nat.clog 2 b` Boolean
  matrix squarings to compute exact orbit equivalence `inOrbit[u, v]`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

section McKenzieCookOrbit

private theorem mc_pair_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem mc_mul_add_div {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mc_mul_add_mod {a b M : ℕ} (hb : b < M) : (a * M + b) % M = b := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem budget_id_nat :
    ComputableInSpace (id : ℕ → ℕ) encNat encNat fun n ↦ (encNat n).length :=
  ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))

private theorem poly_id_nat : ∃ d, ∀ n, (id n : ℕ) ≤ (n + 2) ^ d :=
  ⟨1, fun n ↦ by simp⟩

/-! ### Stage 0: LogSpace Bit Extraction for Padded Generators and Target -/

/-- Total bit count `(N + 1) * (N * N)` of the extracted generator + target permutation matrices. -/
def mcPermBitsLen (N : ℕ) : ℕ :=
  (N + 1) * (N * N)

theorem mcPermBitsLen_eq (N : ℕ) : mcPermBitsLen N = (N + 1) * (N * N) := by rfl

theorem poly_mcPermBitsLen : ∃ d, ∀ N, mcPermBitsLen N ≤ (N + 2) ^ d :=
  poly_mul (poly_add poly_id_nat (poly_const 1)) (poly_mul poly_id_nat poly_id_nat)

theorem budget_mcPermBitsLen :
    ComputableInSpace mcPermBitsLen encNat encNat fun N ↦ (encNat N).length :=
  budget_natMul (budget_natAdd budget_id_nat (budget_const 1))
    (budget_natMul budget_id_nat budget_id_nat)

/-- Logspace bit-extraction function for `(m, (gens, target))` at index `k < (N + 1) * (N * N)`. -/
noncomputable def mcExtractBit (q : PermMembershipInput × ℕ) : Bool :=
  let inp := q.1
  let k := q.2
  let N := (encPermMembershipInput inp).length
  let m := inp.1
  let gens := inp.2.1
  let target := inp.2.2
  let j := k / (N * N)
  let rem := k % (N * N)
  let u := rem / N
  let v := rem % N
  if j < N then
    if j < gens.length ∧ u < m ∧ v < m then
      decide (((gens[j]?.getD [])[u]?.getD m) = v)
    else decide (u = v)
  else
    if u < m ∧ v < m then decide ((target[u]?.getD m) = v)
    else decide (u = v)

theorem computableInLogSpace_mcExtractBit :
    ComputableInLogSpace mcExtractBit (encPair encPermMembershipInput encUnary) encBool := by
  have hinp := ComputableInLogSpace.fst encPermMembershipInput encUnary
  have hk := ComputableInLogSpace.snd encPermMembershipInput encUnary
  have hN : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦
      (encPermMembershipInput q.1).length)
      (encPair encPermMembershipInput encUnary) encUnary :=
    ComputableInLogSpace.bitsLength.comp
      ((ComputableInLogSpace.of_eq (f := encPermMembershipInput)
        (encIn := encPermMembershipInput) (encMid := encBits) fun _ ↦ rfl).comp hinp)
  have hm : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦ q.1.1)
      (encPair encPermMembershipInput encUnary) encUnary :=
    (ComputableInLogSpace.fst encUnary _).comp hinp
  have hgt := (ComputableInLogSpace.snd encUnary _).comp hinp
  have hgens : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦ q.1.2.1)
      (encPair encPermMembershipInput encUnary) (encList (encList encUnary)) :=
    (ComputableInLogSpace.fst (encList (encList encUnary)) (encList encUnary)).comp hgt
  have htarget : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦ q.1.2.2)
      (encPair encPermMembershipInput encUnary) (encList encUnary) :=
    (ComputableInLogSpace.snd (encList (encList encUnary)) (encList encUnary)).comp hgt
  have hN2 := ComputableInLogSpace.unaryMul hN hN
  have hj := ComputableInLogSpace.unaryDiv hk hN2
  have hrem := ComputableInLogSpace.unaryMod hk hN2
  have hu := ComputableInLogSpace.unaryDiv hrem hN
  have hv := ComputableInLogSpace.unaryMod hrem hN
  have hrlen : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦ q.1.2.1.length)
      (encPair encPermMembershipInput encUnary) encUnary :=
    (ComputableInLogSpace.listLength (encOut := encList encUnary)).comp hgens
  have hrow : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦
      q.1.2.1[q.2 / ((encPermMembershipInput q.1).length *
        (encPermMembershipInput q.1).length)]?.getD [])
      (encPair encPermMembershipInput encUnary) (encList encUnary) :=
    (ComputableInLogSpace.optionGetD (encOut := encList encUnary) []).comp
      (ComputableInLogSpace.getElem?' hgens hj)
  have hgenVal : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦
      let N := (encPermMembershipInput q.1).length
      let j := q.2 / (N * N)
      let u := (q.2 % (N * N)) / N
      ((q.1.2.1[j]?.getD [])[u]?.getD q.1.1))
      (encPair encPermMembershipInput encUnary) encUnary := by
    have hopt := ComputableInLogSpace.getElem?' hrow hu
    have hdef := (ComputableInLogSpace.optionGetD (encOut := encUnary) 0).comp hopt
    -- Use `isSome` test on `Option` via `of_isEmpty` on `encOption` (none = [], some = true :: _).
    have hnone : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦
        let N := (encPermMembershipInput q.1).length
        let j := q.2 / (N * N)
        let u := (q.2 % (N * N)) / N
        ((q.1.2.1[j]?.getD [])[u]?).isNone)
        (encPair encPermMembershipInput encUnary) encBool :=
      ((ComputableInLogSpace.of_isEmpty (encIn := encOption encUnary)
        (f := fun o : Option ℕ ↦ o.isNone) fun o ↦ by cases o <;> rfl).comp hopt)
    have hopt_getD : ∀ (o : Option ℕ) (d : ℕ),
        (if o.isNone = true then d else o.getD 0) = o.getD d := fun o d ↦ by cases o <;> rfl
    exact (ComputableInLogSpace.ite hnone hm hdef).congr_fun fun q ↦ by
      exact (hopt_getD _ _).symm
  have htarVal : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦
      let N := (encPermMembershipInput q.1).length
      let u := (q.2 % (N * N)) / N
      q.1.2.2[u]?.getD q.1.1)
      (encPair encPermMembershipInput encUnary) encUnary := by
    have hopt := ComputableInLogSpace.getElem?' htarget hu
    have hdef := (ComputableInLogSpace.optionGetD (encOut := encUnary) 0).comp hopt
    have hnone : ComputableInLogSpace (fun q : PermMembershipInput × ℕ ↦
        let N := (encPermMembershipInput q.1).length
        let u := (q.2 % (N * N)) / N
        (q.1.2.2[u]?).isNone)
        (encPair encPermMembershipInput encUnary) encBool :=
      ((ComputableInLogSpace.of_isEmpty (encIn := encOption encUnary)
        (f := fun o : Option ℕ ↦ o.isNone) fun o ↦ by cases o <;> rfl).comp hopt)
    have hopt_getD : ∀ (o : Option ℕ) (d : ℕ),
        (if o.isNone = true then d else o.getD 0) = o.getD d := fun o d ↦ by cases o <;> rfl
    exact (ComputableInLogSpace.ite hnone hm hdef).congr_fun fun q ↦ by
      exact (hopt_getD _ _).symm
  have huv_eq := ComputableInLogSpace.unaryEq hu hv
  have hcond_uv := ComputableInLogSpace.bool_and
    (ComputableInLogSpace.unaryLt hu hm) (ComputableInLogSpace.unaryLt hv hm)
  have hcond_gen := ComputableInLogSpace.bool_and
    (ComputableInLogSpace.unaryLt hj hrlen) hcond_uv
  have hgen_br := ComputableInLogSpace.ite hcond_gen
    (ComputableInLogSpace.unaryEq hgenVal hv) huv_eq
  have htar_br := ComputableInLogSpace.ite hcond_uv
    (ComputableInLogSpace.unaryEq htarVal hv) huv_eq
  exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hj hN)
    hgen_br htar_br).congr_fun fun q ↦ by
      simp only [mcExtractBit, Bool.and_eq_true, decide_eq_true_eq]

theorem mcExtractBit_gen_eq {m : ℕ} {gens : List (List ℕ)} {target : List ℕ}
    (hgens : ∀ l ∈ gens, IsPermList m l)
    (j u v : Fin (encPermMembershipInput (m, (gens, target))).length) :
    let inp : PermMembershipInput := (m, (gens, target))
    let N := (encPermMembershipInput inp).length
    let hm : m ≤ N := length_encPermMembershipInput_ge_m inp
    mcExtractBit (inp, j.val * (N * N) + u.val * N + v.val) =
      decide (paddedGens hm gens j u = v) := by
  dsimp only
  generalize_proofs hm
  have hrem_lt : u.val * (encPermMembershipInput (m, (gens, target))).length + v.val <
      (encPermMembershipInput (m, (gens, target))).length *
        (encPermMembershipInput (m, (gens, target))).length := mc_pair_lt u.isLt v.isLt
  have hdiv1 :
      (j.val * ((encPermMembershipInput (m, (gens, target))).length *
        (encPermMembershipInput (m, (gens, target))).length) +
        u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) /
        ((encPermMembershipInput (m, (gens, target))).length *
          (encPermMembershipInput (m, (gens, target))).length) = j.val := by
    rw [Nat.add_assoc]; exact mc_mul_add_div hrem_lt
  have hmod1 :
      (j.val * ((encPermMembershipInput (m, (gens, target))).length *
        (encPermMembershipInput (m, (gens, target))).length) +
        u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) %
        ((encPermMembershipInput (m, (gens, target))).length *
          (encPermMembershipInput (m, (gens, target))).length) =
      u.val * (encPermMembershipInput (m, (gens, target))).length + v.val := by
    rw [Nat.add_assoc]; exact mc_mul_add_mod hrem_lt
  have hdiv2 :
      (u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) /
        (encPermMembershipInput (m, (gens, target))).length = u.val := mc_mul_add_div v.isLt
  have hmod2 :
      (u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) %
        (encPermMembershipInput (m, (gens, target))).length = v.val := mc_mul_add_mod v.isLt
  dsimp only [mcExtractBit]
  simp only [hdiv1, hmod1, hdiv2, hmod2, j.isLt, ↓reduceIte]
  by_cases hj : j.val < gens.length
  · rw [paddedGens_apply_lt hm gens j hj]
    have hpl : IsPermList m gens[j.val] := hgens _ (List.getElem_mem hj)
    by_cases hu : u.val < m
    · have hval : (extendPermHom hm (permOfList m gens[j.val]) u).val =
          gens[j.val].getD u.val 0 := by
        rw [extendPermHom_apply_lt hm _ u hu, permOfList_apply_val hpl]
      have hval_lt : (extendPermHom hm (permOfList m gens[j.val]) u).val < m := by
        rw [hval]; exact isPermList_getD_lt hpl hu
      by_cases hv : v.val < m
      · simp only [hj, hu, hv, and_self, ↓reduceIte, List.getElem?_eq_getElem hj, Option.getD_some,
          decide_eq_decide, Fin.ext_iff, hval]
        have hu_len : u.val < gens[j.val].length := by rw [isPermList_length hpl]; exact hu
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len]
      · simp only [hj, hu, hv, and_false, ↓reduceIte, decide_eq_decide, Fin.ext_iff]
        constructor <;> intro h <;> omega
    · simp only [hj, hu, false_and, and_false, ↓reduceIte,
        extendPermHom_apply_ge hm _ u (by omega), Fin.ext_iff]
  · rw [paddedGens_apply_ge hm gens j (by omega)]
    simp only [hj, false_and, ↓reduceIte, Equiv.Perm.one_apply, Fin.ext_iff]

theorem mcExtractBit_target_eq {m : ℕ} {gens : List (List ℕ)} {target : List ℕ}
    (htarget : IsPermList m target)
    (u v : Fin (encPermMembershipInput (m, (gens, target))).length) :
    let inp : PermMembershipInput := (m, (gens, target))
    let N := (encPermMembershipInput inp).length
    let hm : m ≤ N := length_encPermMembershipInput_ge_m inp
    mcExtractBit (inp, N * (N * N) + u.val * N + v.val) =
      decide (extendPermHom hm (permOfList m target) u = v) := by
  dsimp only
  generalize_proofs hm
  have hrem_lt : u.val * (encPermMembershipInput (m, (gens, target))).length + v.val <
      (encPermMembershipInput (m, (gens, target))).length *
        (encPermMembershipInput (m, (gens, target))).length := mc_pair_lt u.isLt v.isLt
  have hdiv1 :
      ((encPermMembershipInput (m, (gens, target))).length *
        ((encPermMembershipInput (m, (gens, target))).length *
          (encPermMembershipInput (m, (gens, target))).length) +
        u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) /
        ((encPermMembershipInput (m, (gens, target))).length *
          (encPermMembershipInput (m, (gens, target))).length) =
      (encPermMembershipInput (m, (gens, target))).length := by
    rw [Nat.add_assoc]; exact mc_mul_add_div hrem_lt
  have hmod1 :
      ((encPermMembershipInput (m, (gens, target))).length *
        ((encPermMembershipInput (m, (gens, target))).length *
          (encPermMembershipInput (m, (gens, target))).length) +
        u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) %
        ((encPermMembershipInput (m, (gens, target))).length *
          (encPermMembershipInput (m, (gens, target))).length) =
      u.val * (encPermMembershipInput (m, (gens, target))).length + v.val := by
    rw [Nat.add_assoc]; exact mc_mul_add_mod hrem_lt
  have hdiv2 :
      (u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) /
        (encPermMembershipInput (m, (gens, target))).length = u.val := mc_mul_add_div v.isLt
  have hmod2 :
      (u.val * (encPermMembershipInput (m, (gens, target))).length + v.val) %
        (encPermMembershipInput (m, (gens, target))).length = v.val := mc_mul_add_mod v.isLt
  dsimp only [mcExtractBit]
  simp only [hdiv1, hmod1, hdiv2, hmod2, lt_self_iff_false, ↓reduceIte]
  by_cases hu : u.val < m
  · have hval : (extendPermHom hm (permOfList m target) u).val = target.getD u.val 0 := by
      rw [extendPermHom_apply_lt hm _ u hu, permOfList_apply_val htarget]
    have hval_lt : (extendPermHom hm (permOfList m target) u).val < m := by
      rw [hval]; exact isPermList_getD_lt htarget hu
    by_cases hv : v.val < m
    · simp only [hu, hv, and_self, ↓reduceIte, decide_eq_decide, Fin.ext_iff, hval]
      have hu_len : u.val < target.length := by rw [isPermList_length htarget]; exact hu
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_len]
    · simp only [hu, hv, and_false, ↓reduceIte, decide_eq_decide, Fin.ext_iff]
      constructor <;> intro h <;> omega
  · simp only [hu, false_and, ↓reduceIte,
      extendPermHom_apply_ge hm _ u (by omega), Fin.ext_iff]

/-! ### Stage 1: Undirected Step Matrix and Repeated Boolean Matrix Squaring -/

/-- Wiring helper for `mcStepMatStage`: gathers `2 * N + 1` candidate adjacency bits per `(u, v)`.
-/
private def mcStepGatherStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have h2N1_poly := poly_add (poly_mul (poly_const 2) poly_id_nat) (poly_const 1)
  have h2N1_space := budget_natAdd (budget_natMul (budget_const 2) budget_id_nat) (budget_const 1)
  StageSpec.rewireConst mcPermBitsLen (fun N ↦ N * N * (2 * N + 1))
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 then mcPermBitsLen N
      else
        let uv := idx / (2 * N + 1)
        let r := idx % (2 * N + 1)
        let u := uv / N
        let v := uv % N
        if r = 0 then if u = v then mcPermBitsLen N + 1 else mcPermBitsLen N
        else
          let j := (r - 1) / 2
          if (r - 1) % 2 = 0 then j * (N * N) + u * N + v
          else j * (N * N) + v * N + u)
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hN0 h0 h1 h2
      · omega
      · omega
      · omega
      · have huv : idx / (2 * N + 1) < N * N :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hr : idx % (2 * N + 1) < 2 * N + 1 := Nat.mod_lt _ (by omega)
        have hu : idx / (2 * N + 1) / N < N := Nat.div_lt_of_lt_mul huv
        have hv : idx / (2 * N + 1) % N < N := Nat.mod_lt _ (by omega)
        have hj : (idx % (2 * N + 1) - 1) / 2 < N := by omega
        have h1' := mc_pair_lt (show (idx % (2 * N + 1) - 1) / 2 < N + 1 by omega)
          (mc_pair_lt hu hv)
        dsimp only [mcPermBitsLen]; omega
      · have huv : idx / (2 * N + 1) < N * N :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have hr : idx % (2 * N + 1) < 2 * N + 1 := Nat.mod_lt _ (by omega)
        have hu : idx / (2 * N + 1) / N < N := Nat.div_lt_of_lt_mul huv
        have hv : idx / (2 * N + 1) % N < N := Nat.mod_lt _ (by omega)
        have hj : (idx % (2 * N + 1) - 1) / 2 < N := by omega
        have h1' := mc_pair_lt (show (idx % (2 * N + 1) - 1) / 2 < N + 1 by omega)
          (mc_pair_lt hv hu)
        dsimp only [mcPermBitsLen]; omega)
    poly_mcPermBitsLen (poly_mul hN2_poly h2N1_poly)
    budget_mcPermBitsLen (budget_natMul hN2_space h2N1_space)
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hLen := budget_comp_linear budget_mcPermBitsLen hN
      have h2N1 := budget_natAdd (budget_natMul (budget_const 2) hN) (budget_const 1)
      have huv := budget_natDiv hidx h2N1
      have hr := budget_natMod hidx h2N1
      have hu := budget_natDiv huv hN
      have hv := budget_natMod huv hN
      have hr1 := budget_natSub hr (budget_const 1)
      have hj := budget_natDiv hr1 (budget_const 2)
      have hN2 := budget_natMul hN hN
      have hbase := budget_natMul hj hN2
      have hfwd := budget_natAdd (budget_natAdd hbase (budget_natMul hu hN)) hv
      have hbwd := budget_natAdd (budget_natAdd hbase (budget_natMul hv hN)) hu
      have hpar := budget_ite (budget_natEq (budget_natMod hr1 (budget_const 2)) (budget_const 0))
        hfwd hbwd
      have hdiag := budget_ite (budget_natEq hu hv) (budget_natAdd hLen (budget_const 1)) hLen
      have hnz := budget_ite (budget_natEq hr (budget_const 0)) hdiag hpar
      exact (budget_ite (budget_natEq hN (budget_const 0)) hLen hnz).of_enc_eq fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])

/-- `O(log N)`-depth stage computing `stepMat g` (`N × N` bits) from `(N + 1) * (N * N)` bits. -/
def mcStepMatStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have h2N1_poly := poly_add (poly_mul (poly_const 2) poly_id_nat) (poly_const 1)
  have h2N1_space := budget_natAdd (budget_natMul (budget_const 2) budget_id_nat) (budget_const 1)
  let ors := (boolTreeStage true (fun N ↦ 2 * N + 1) h2N1_poly h2N1_space).fanout
    (fun N ↦ N * N) hN2_poly hN2_space
  mcStepGatherStage.seq ors (by
    dsimp only [ors]; unfold mcStepGatherStage
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_rewireConst])

theorem inLen_mcStepMatStage : mcStepMatStage.inLen = mcPermBitsLen := by
  unfold mcStepMatStage; rw [StageSpec.inLen_seq]
  unfold mcStepGatherStage; rw [StageSpec.inLen_rewireConst]

theorem outLen_mcStepMatStage : mcStepMatStage.outLen = fun N ↦ N * N := by
  unfold mcStepMatStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext N; ring

theorem depth_mcStepMatStage_le :
    ∃ K : ℕ, ∀ N, mcStepMatStage.depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  refine ⟨1 + 1 + 1 + 4 * (Cor + 1), fun N ↦ ?_⟩
  unfold mcStepMatStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, depthBound_boolTreeStage]
  unfold mcStepGatherStage
  rw [StageSpec.depthBound_rewireConst]
  simp only [↓reduceIte, hCor N]
  have hclog : Nat.clog 2 (max 2 (2 * N + 1)) ≤ 4 * (Nat.log 2 N + 1) := by
    have hpow : max 2 (2 * N + 1) ≤ 2 ^ (4 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      have h2 : 2 * N + 1 ≤ 2 ^ (Nat.log 2 N + 2) := by
        rw [pow_succ', two_mul]; omega
      have h2' : 2 ^ (Nat.log 2 N + 2) ≤ 2 ^ (4 * (Nat.log 2 N + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2'' : 2 ≤ 2 ^ (4 * (Nat.log 2 N + 1)) :=
        le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      exact max_le h2'' (h2.trans h2')
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cor + 1) hclog
  have h1 : 1 ≤ Nat.log 2 N + 1 := by omega
  calc 1 + (1 + (1 + Nat.clog 2 (max 2 (2 * N + 1)) * (Cor + 1)))
      ≤ 3 + 4 * (Nat.log 2 N + 1) * (Cor + 1) := by omega
    _ ≤ (1 + 1 + 1 + 4 * (Cor + 1)) * (Nat.log 2 N + 1) := by
        have hstep : 4 * (Nat.log 2 N + 1) * (Cor + 1) =
            4 * (Cor + 1) * (Nat.log 2 N + 1) := by ring
        rw [hstep, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        omega

theorem eval_mcStepMatStage (N : ℕ) (x : ℕ → Bool) (g : Fin N → Equiv.Perm (Fin N))
    (hx : ∀ j u v : Fin N, x (j.val * (N * N) + u.val * N + v.val) = decide (g j u = v))
    (u v : Fin N) :
    mcStepMatStage.eval N x (u.val * N + v.val) = stepMat g u v := by
  have huv : u.val * N + v.val < N * N := mc_pair_lt u.isLt v.isLt
  have hNpos : 0 < N := by have := u.isLt; omega
  unfold mcStepMatStage
  rw [StageSpec.eval_seq _ _ _ N x (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
  have h2N1_poly : ∃ d, ∀ M, 2 * M + 1 ≤ (M + 2) ^ d :=
    poly_add (poly_mul (poly_const 2) poly_id_nat) (poly_const 1)
  have h2N1_space : ComputableInSpace (fun M ↦ 2 * M + 1) encNat encNat fun M ↦ (encNat M).length :=
    budget_natAdd (budget_natMul (budget_const 2) budget_id_nat) (budget_const 1)
  have hidx : u.val * N + v.val =
      (u.val * N + v.val) * (boolTreeStage true (fun M ↦ 2 * M + 1) h2N1_poly h2N1_space).outLen N
        + 0 := by
    rw [outLen_boolTreeStage]; dsimp only; ring
  rw [hidx, StageSpec.eval_fanout (fun M ↦ M * M) _ _ _ N _ huv
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one)]
  apply Bool.eq_iff_iff.mpr
  rw [eval_boolTreeStage_or, stepMat_eq_true_iff]
  have hwire (r : ℕ) (hr : r < 2 * N + 1) :
      mcStepGatherStage.eval N x ((u.val * N + v.val) * (2 * N + 1) + r) =
        if r = 0 then decide (u = v)
        else
          let j : Fin N := ⟨(r - 1) / 2, by omega⟩
          if (r - 1) % 2 = 0 then decide (g j u = v) else decide (g j v = u) := by
    have htot := mc_pair_lt huv hr
    unfold mcStepGatherStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N x htot]
    simp only [show N ≠ 0 by omega, ↓reduceIte, mc_mul_add_div hr, mc_mul_add_mod hr,
      mc_mul_add_div v.isLt, mc_mul_add_mod v.isLt]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      by_cases huv_eq : u = v
      · subst huv_eq
        simp only [↓reduceIte, decide_true,
          show ¬(mcPermBitsLen N + 1 < mcPermBitsLen N) by omega]
      · have hne : u.val ≠ v.val := fun h ↦ huv_eq (Fin.ext h)
        simp only [hne, ↓reduceIte, huv_eq, decide_false, lt_self_iff_false,
          show mcPermBitsLen N ≠ mcPermBitsLen N + 1 by omega]
    · simp only [hr0, ↓reduceIte]
      let j : Fin N := ⟨(r - 1) / 2, by omega⟩
      have hjlt : j.val < N + 1 := by omega
      by_cases hpar : (r - 1) % 2 = 0
      · have hlt_pb : (r - 1) / 2 * (N * N) + u.val * N + v.val < mcPermBitsLen N := by
          have := mc_pair_lt (show (r - 1) / 2 < N + 1 by omega) huv
          dsimp only [mcPermBitsLen]; omega
        simp only [hpar, ↓reduceIte, hlt_pb]
        exact hx j u v
      · have hlt_pb : (r - 1) / 2 * (N * N) + v.val * N + u.val < mcPermBitsLen N := by
          have := mc_pair_lt (show (r - 1) / 2 < N + 1 by omega) (mc_pair_lt v.isLt u.isLt)
          dsimp only [mcPermBitsLen]; omega
        simp only [hpar, ↓reduceIte, hlt_pb]
        exact hx j v u
  constructor
  · rintro ⟨r, hr, hval⟩
    rw [inLen_boolTreeStage] at hval
    rw [hwire r hr] at hval
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, decide_eq_true_eq] at hval; exact Or.inl hval
    · simp only [hr0, ↓reduceIte] at hval
      let j : Fin N := ⟨(r - 1) / 2, by omega⟩
      by_cases hpar : (r - 1) % 2 = 0
      · simp only [hpar, ↓reduceIte, decide_eq_true_eq] at hval
        exact Or.inr ⟨j, Or.inl hval⟩
      · simp only [hpar, ↓reduceIte, decide_eq_true_eq] at hval
        exact Or.inr ⟨j, Or.inr hval⟩
  · rintro (rfl | ⟨j, hgj | hgj⟩)
    · refine ⟨0, by omega, ?_⟩
      rw [inLen_boolTreeStage, hwire 0 (by omega)]; simp
    · refine ⟨1 + 2 * j.val, by omega, ?_⟩
      rw [inLen_boolTreeStage, hwire (1 + 2 * j.val) (by omega)]
      simp only [show 1 + 2 * j.val ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        Nat.mul_mod_right, show (2 * j.val) / 2 = j.val by omega, hgj, decide_true]
    · refine ⟨1 + 2 * j.val + 1, by omega, ?_⟩
      rw [inLen_boolTreeStage, hwire (1 + 2 * j.val + 1) (by omega)]
      have hsub : 1 + 2 * j.val + 1 - 1 = 2 * j.val + 1 := by omega
      have hmod : (2 * j.val + 1) % 2 = 1 := by omega
      have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
      simp only [show 1 + 2 * j.val + 1 ≠ 0 by omega, ↓reduceIte, hsub, hmod,
        Nat.one_ne_zero, hdiv, hgj, decide_true]

/-- Pair-and-AND pre-stage for `mcBoolMatSqStage`. -/
private def mcBoolMatSqPreStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  have hN3_poly := poly_mul hN2_poly poly_id_nat
  have hN3_space := budget_natMul hN2_space budget_id_nat
  let pairUp := StageSpec.rewireConst (fun N ↦ N * N) (fun N ↦ N * N * N * 2)
    (fun q ↦
      let N := q.1
      let idx := q.2
      if N = 0 then 0
      else
        let uvw := idx / 2
        let side := idx % 2
        let uv := uvw / N
        let w := uvw % N
        let u := uv / N
        let v := uv % N
        if side = 0 then u * N + w else w * N + v)
    (fun N idx hidx ↦ by
      dsimp only
      split_ifs with hN0 hside
      · omega
      · have huvw : idx / 2 < N * N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have huv : idx / 2 / N < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ huvw)
        have hu : idx / 2 / N / N < N := Nat.div_lt_of_lt_mul huv
        have hw : idx / 2 % N < N := Nat.mod_lt _ (by omega)
        have := mc_pair_lt hu hw; omega
      · have huvw : idx / 2 < N * N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ hidx)
        have huv : idx / 2 / N < N * N := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ huvw)
        have hv : idx / 2 / N % N < N := Nat.mod_lt _ (by omega)
        have hw : idx / 2 % N < N := Nat.mod_lt _ (by omega)
        have := mc_pair_lt hw hv; omega)
    hN2_poly (poly_mul hN3_poly (poly_const 2))
    hN2_space (budget_natMul hN3_space (budget_const 2))
    (by
      have hN := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have huvw := budget_natDiv hidx (budget_const 2)
      have hside := budget_natMod hidx (budget_const 2)
      have huv := budget_natDiv huvw hN
      have hw := budget_natMod huvw hN
      have hu := budget_natDiv huv hN
      have hv := budget_natMod huv hN
      have h0 := budget_natAdd (budget_natMul hu hN) hw
      have h1 := budget_natAdd (budget_natMul hw hN) hv
      have hnz := budget_ite (budget_natEq hside (budget_const 0)) h0 h1
      exact (budget_ite (budget_natEq hN (budget_const 0)) (budget_const 0) hnz).of_enc_eq
        fun q ↦ by
        congr 1; simp only [decide_eq_true_eq])
  let ands := boolAndStage.fanout (fun N ↦ N * N * N) hN3_poly hN3_space
  pairUp.seq ands (by
    dsimp only [pairUp, ands]
    rw [StageSpec.inLen_fanout, inLen_boolAndStage, StageSpec.outLen_rewireConst])

/-- Single Boolean matrix squaring `M ↦ boolMatMul M M` on `N × N` bits in depth `O(log N)`. -/
def mcBoolMatSqStage : StageSpec :=
  have hN2_poly := poly_mul poly_id_nat poly_id_nat
  have hN2_space := budget_natMul budget_id_nat budget_id_nat
  let ors := (boolTreeStage true id poly_id_nat budget_id_nat).fanout (fun N ↦ N * N)
    hN2_poly hN2_space
  mcBoolMatSqPreStage.seq ors (by
    dsimp only [ors]; unfold mcBoolMatSqPreStage
    rw [StageSpec.inLen_fanout, inLen_boolTreeStage, StageSpec.outLen_seq,
      StageSpec.outLen_fanout, outLen_boolAndStage]
    funext N; dsimp only [id]; ring)

theorem inLen_mcBoolMatSqStage : mcBoolMatSqStage.inLen = fun N ↦ N * N := by
  unfold mcBoolMatSqStage; rw [StageSpec.inLen_seq]
  unfold mcBoolMatSqPreStage; rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

theorem outLen_mcBoolMatSqStage : mcBoolMatSqStage.outLen = fun N ↦ N * N := by
  unfold mcBoolMatSqStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]
  funext N; ring

theorem depth_mcBoolMatSqStage_le :
    ∃ K : ℕ, ∀ N, mcBoolMatSqStage.depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
  obtain ⟨Cor, hCor⟩ := depthBound_boolOrStage
  refine ⟨1 + Cand + 2 + 2 * (Cor + 1), fun N ↦ ?_⟩
  unfold mcBoolMatSqStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_fanout, depthBound_boolTreeStage]
  unfold mcBoolMatSqPreStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_fanout,
    hCand N]
  simp only [↓reduceIte, hCor N, id]
  have hclog : Nat.clog 2 (max 2 N) ≤ 2 * (Nat.log 2 N + 1) := by
    have hpow : max 2 N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) := by
      have hlt := Nat.lt_pow_succ_log_self one_lt_two N
      have hNle : N ≤ 2 ^ (2 * (Nat.log 2 N + 1)) :=
        le_trans hlt.le (Nat.pow_le_pow_right (by omega) (by omega))
      have h2le : 2 ≤ 2 ^ (2 * (Nat.log 2 N + 1)) :=
        le_trans (by omega : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      exact max_le h2le hNle
    exact Nat.clog_le_of_le_pow hpow
  have hmul := Nat.mul_le_mul_right (Cor + 1) hclog
  have hstep : 2 * (Nat.log 2 N + 1) * (Cor + 1) = 2 * (Cor + 1) * (Nat.log 2 N + 1) := by ring
  have h1 : 1 ≤ Nat.log 2 N + 1 := by omega
  have hCand' : Cand ≤ Cand * (Nat.log 2 N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  calc 1 + Cand + (1 + (1 + Nat.clog 2 (max 2 N) * (Cor + 1)))
      ≤ 1 + Cand + 2 + 2 * (Cor + 1) * (Nat.log 2 N + 1) := by omega
    _ ≤ (1 + Cand + 2 + 2 * (Cor + 1)) * (Nat.log 2 N + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

theorem eval_mcBoolMatSqStage (N : ℕ) (x : ℕ → Bool) (M : Fin N → Fin N → Bool)
    (hM : ∀ u v : Fin N, x (u.val * N + v.val) = M u v) (u v : Fin N) :
    mcBoolMatSqStage.eval N x (u.val * N + v.val) = boolMatMul M M u v := by
  have huv : u.val * N + v.val < N * N := mc_pair_lt u.isLt v.isLt
  have hNpos : 0 < N := by have := u.isLt; omega
  unfold mcBoolMatSqStage
  rw [StageSpec.eval_seq _ _ _ N x (by
    rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
  have hidx : u.val * N + v.val =
      (u.val * N + v.val) * (boolTreeStage true id poly_id_nat budget_id_nat).outLen N + 0 := by
    rw [outLen_boolTreeStage]; dsimp only; ring
  rw [hidx, StageSpec.eval_fanout (fun m ↦ m * m) _ _ _ N _ huv
    (by rw [outLen_boolTreeStage]; exact Nat.zero_lt_one)]
  apply Bool.eq_iff_iff.mpr
  rw [eval_boolTreeStage_or, boolMatMul_eq_true_iff]
  simp only [id, inLen_boolTreeStage]
  have hbit (w : Fin N) :
      mcBoolMatSqPreStage.eval N x ((u.val * N + v.val) * N + w.val) = (M u w && M w v) := by
    have huvw : (u.val * N + v.val) * N + w.val < N * N * N := mc_pair_lt huv w.isLt
    unfold mcBoolMatSqPreStage
    rw [StageSpec.eval_seq _ _ _ N x (by
      rw [StageSpec.outLen_fanout, outLen_boolAndStage]; dsimp only; omega)]
    have hf : (u.val * N + v.val) * N + w.val =
        ((u.val * N + v.val) * N + w.val) * boolAndStage.outLen N + 0 := by
      rw [outLen_boolAndStage]; dsimp only; ring
    rw [hf, StageSpec.eval_fanout (fun m ↦ m * m * m) _ _ _ N _ huvw
      (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one), eval_boolAndStage]
    rw [inLen_boolAndStage]
    have h0 : ((u.val * N + v.val) * N + w.val) * 2 + 0 < N * N * N * 2 :=
      mc_pair_lt huvw (by omega : 0 < 2)
    have h1 : ((u.val * N + v.val) * N + w.val) * 2 + 1 < N * N * N * 2 :=
      mc_pair_lt huvw (by omega : 1 < 2)
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N x h0,
      StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N x h1]
    simp only [show N ≠ 0 by omega, ↓reduceIte, mc_mul_add_div (by omega : 0 < 2),
      mc_mul_add_mod (by omega : 0 < 2), mc_mul_add_div (by omega : 1 < 2),
      mc_mul_add_mod (by omega : 1 < 2), Nat.one_ne_zero,
      mc_mul_add_div w.isLt, mc_mul_add_mod w.isLt, mc_mul_add_div v.isLt, mc_mul_add_mod v.isLt,
      mc_pair_lt u.isLt w.isLt, mc_pair_lt w.isLt v.isLt, hM u w, hM w v]
  constructor
  · rintro ⟨w, hw, hval⟩
    rw [hbit ⟨w, hw⟩, Bool.and_eq_true] at hval
    exact ⟨⟨w, hw⟩, hval⟩
  · rintro ⟨w, hval⟩
    refine ⟨w.val, w.isLt, ?_⟩
    rw [hbit w, Bool.and_eq_true]; exact hval

/-- Structural core for `k`-fold composition of `mcBoolMatSqStage`. -/
private def mcBoolMatSqIterCore :
    ℕ → { S : StageSpec // S.inLen = (fun N ↦ N * N) ∧ S.outLen = (fun N ↦ N * N) }
  | 0 =>
    ⟨StageSpec.rewireConst (fun N ↦ N * N) (fun N ↦ N * N) (fun q ↦ q.2)
      (fun _ _ hj ↦ by omega)
      (poly_mul poly_id_nat poly_id_nat) (poly_mul poly_id_nat poly_id_nat)
      (budget_natMul budget_id_nat budget_id_nat) (budget_natMul budget_id_nat budget_id_nat)
      (ComputableInSpace.snd encNat encNat),
      StageSpec.inLen_rewireConst .., StageSpec.outLen_rewireConst ..⟩
  | k + 1 =>
    let sub := mcBoolMatSqIterCore k
    ⟨sub.1.seq mcBoolMatSqStage (by rw [inLen_mcBoolMatSqStage, sub.2.2]),
      by rw [StageSpec.inLen_seq, sub.2.1],
      by rw [StageSpec.outLen_seq, outLen_mcBoolMatSqStage]⟩

/-- `k`-fold composition of `mcBoolMatSqStage` (depth `k * O(log N)`). -/
def mcBoolMatSqIterStage (k : ℕ) : StageSpec :=
  (mcBoolMatSqIterCore k).1

theorem inLen_mcBoolMatSqIterStage (k : ℕ) : (mcBoolMatSqIterStage k).inLen = fun N ↦ N * N :=
  (mcBoolMatSqIterCore k).2.1

theorem outLen_mcBoolMatSqIterStage (k : ℕ) : (mcBoolMatSqIterStage k).outLen = fun N ↦ N * N :=
  (mcBoolMatSqIterCore k).2.2

theorem depth_mcBoolMatSqIterStage_le (k : ℕ) :
    ∃ K : ℕ, ∀ N, (mcBoolMatSqIterStage k).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  induction k with
  | zero =>
    refine ⟨1, fun N ↦ ?_⟩
    unfold mcBoolMatSqIterStage mcBoolMatSqIterCore
    rw [StageSpec.depthBound_rewireConst]; omega
  | succ k ih =>
    obtain ⟨K1, hK1⟩ := ih
    obtain ⟨K2, hK2⟩ := depth_mcBoolMatSqStage_le
    refine ⟨K1 + K2, fun N ↦ ?_⟩
    unfold mcBoolMatSqIterStage mcBoolMatSqIterCore
    rw [StageSpec.depthBound_seq, Nat.add_mul]
    exact Nat.add_le_add (hK1 N) (hK2 N)

theorem eval_mcBoolMatSqIterStage (k N : ℕ) (x : ℕ → Bool) (M : Fin N → Fin N → Bool)
    (hM : ∀ u v : Fin N, x (u.val * N + v.val) = M u v) (u v : Fin N) :
    (mcBoolMatSqIterStage k).eval N x (u.val * N + v.val) = boolMatSqIter k M u v := by
  induction k generalizing u v with
  | zero =>
    unfold mcBoolMatSqIterStage mcBoolMatSqIterCore
    dsimp only
    rw [StageSpec.eval_rewireConst (fun M ↦ M * M) (fun M ↦ M * M) _ _ _ _ _ _ _ N x
        (mc_pair_lt u.isLt v.isLt),
      boolMatSqIter_zero]
    simp only [mc_pair_lt u.isLt v.isLt, ↓reduceIte]
    exact hM u v
  | succ k ih =>
    unfold mcBoolMatSqIterStage mcBoolMatSqIterCore
    dsimp only
    rw [StageSpec.eval_seq _ _ _ N x
      (by rw [outLen_mcBoolMatSqStage]; exact mc_pair_lt u.isLt v.isLt), boolMatSqIter_succ]
    exact eval_mcBoolMatSqStage N _ (boolMatSqIter k M) ih u v

/-- Stage 1 output width: `(N + 1) * (N * N) + N * N` (original perms + `inOrbit`). -/
def mcOrbitOutLen (N : ℕ) : ℕ :=
  mcPermBitsLen N + N * N

theorem mcOrbitOutLen_eq (N : ℕ) : mcOrbitOutLen N = mcPermBitsLen N + N * N := by rfl

theorem poly_mcOrbitOutLen : ∃ d, ∀ N, mcOrbitOutLen N ≤ (N + 2) ^ d :=
  poly_add poly_mcPermBitsLen (poly_mul poly_id_nat poly_id_nat)

theorem budget_mcOrbitOutLen :
    ComputableInSpace mcOrbitOutLen encNat encNat fun N ↦ (encNat N).length :=
  budget_natAdd budget_mcPermBitsLen (budget_natMul budget_id_nat budget_id_nat)

/-- Stage 1: preserve `genBit` & `targetBit` and append `inOrbit[u, v]`. -/
def mcOrbitStage (b : ℕ) : StageSpec :=
  let idIn := StageSpec.rewireConst mcPermBitsLen mcPermBitsLen (fun q ↦ q.2)
    (fun _ _ hj ↦ by omega) poly_mcPermBitsLen poly_mcPermBitsLen
    budget_mcPermBitsLen budget_mcPermBitsLen (ComputableInSpace.snd encNat encNat)
  let orb := mcStepMatStage.seq (mcBoolMatSqIterStage (Nat.clog 2 b)) (by
    rw [inLen_mcBoolMatSqIterStage, outLen_mcStepMatStage])
  idIn.par orb (by
    dsimp only [idIn, orb]
    rw [StageSpec.inLen_rewireConst, StageSpec.inLen_seq, inLen_mcStepMatStage])

theorem inLen_mcOrbitStage (b : ℕ) : (mcOrbitStage b).inLen = mcPermBitsLen := by
  unfold mcOrbitStage; rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst]

theorem outLen_mcOrbitStage (b : ℕ) : (mcOrbitStage b).outLen = mcOrbitOutLen := by
  unfold mcOrbitStage
  rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
    outLen_mcBoolMatSqIterStage]
  rfl

theorem depth_mcOrbitStage_le (b : ℕ) :
    ∃ K : ℕ, ∀ N, (mcOrbitStage b).depthBound N ≤ K * (Nat.log 2 N + 1) := by
  obtain ⟨K1, hK1⟩ := depth_mcStepMatStage_le
  obtain ⟨K2, hK2⟩ := depth_mcBoolMatSqIterStage_le (Nat.clog 2 b)
  refine ⟨max 1 (K1 + K2), fun N ↦ ?_⟩
  unfold mcOrbitStage
  rw [StageSpec.depthBound_par, StageSpec.depthBound_rewireConst, StageSpec.depthBound_seq]
  have h1 : 1 ≤ max 1 (K1 + K2) * (Nat.log 2 N + 1) :=
    Nat.le_mul_of_pos_right _ (by omega) |>.trans' (le_max_left _ _)
  have h2 : mcStepMatStage.depthBound N + (mcBoolMatSqIterStage (Nat.clog 2 b)).depthBound N ≤
      max 1 (K1 + K2) * (Nat.log 2 N + 1) := by
    calc _ ≤ K1 * (Nat.log 2 N + 1) + K2 * (Nat.log 2 N + 1) := Nat.add_le_add (hK1 N) (hK2 N)
      _ = (K1 + K2) * (Nat.log 2 N + 1) := (Nat.add_mul _ _ _).symm
      _ ≤ max 1 (K1 + K2) * (Nat.log 2 N + 1) := Nat.mul_le_mul_right _ (le_max_right _ _)
  exact max_le h1 h2

theorem eval_mcOrbitStage {b N : ℕ} (x : ℕ → Bool) (g : Fin N → Equiv.Perm (Fin N))
    (hG : IsBoundedPermGroup b (Subgroup.closure (Set.range g)))
    (hx : ∀ j u v : Fin N, x (j.val * (N * N) + u.val * N + v.val) = decide (g j u = v)) :
    (∀ k < mcPermBitsLen N, (mcOrbitStage b).eval N x k = x k) ∧
    (∀ u v : Fin N,
      (mcOrbitStage b).eval N x (mcPermBitsLen N + (u.val * N + v.val)) = true ↔
        v ∈ permOrbit (Subgroup.closure (Set.range g)) u) := by
  constructor
  · intro k hk
    unfold mcOrbitStage
    rw [StageSpec.eval_par _ _ _ N x (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, hk, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ N x hk]
    simp [hk]
  · intro u v
    have huv := mc_pair_lt u.isLt v.isLt
    unfold mcOrbitStage
    rw [StageSpec.eval_par _ _ _ N x (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, outLen_mcBoolMatSqIterStage]
      dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬(mcPermBitsLen N + (u.val * N + v.val) < mcPermBitsLen N) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [StageSpec.eval_seq _ _ _ N x (by rw [outLen_mcBoolMatSqIterStage]; exact huv),
      eval_mcBoolMatSqIterStage (Nat.clog 2 b) N _ (stepMat g)
        (eval_mcStepMatStage N x g hx) u v]
    exact boolMatSqIter_stepMat_eq_orbit g hG u v

end McKenzieCookOrbit

end Papers.arxiv_0909_5313
