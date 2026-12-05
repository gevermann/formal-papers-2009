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

public import Papers.arxiv_0909_5313.FLToFNC2
public import Papers.arxiv_0909_5313.GroupEncodings

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import Mathlib.Tactic.Linarith

/-!
# Deterministic Logspace Covering-Subgroups Algorithm (`lemma_cover_subgroups`)

This module proves that `coverSubgroupsAlg` runs in deterministic logspace (`FL`) and hence
admits both a logspace-uniform `FNC^2` circuit family (via `FL_subset_LogSpaceUniformFNC2`) and a
deterministic polynomial-time algorithm, yielding the full statement of Lemma
`lemma_cover_subgroups` (`Arvind.tex:533-544`).

## Main results
* `computableInLogSpace_coverSubgroupsAlg`: `coverSubgroupsAlg` is computable in deterministic
  logspace.
* `lemma_cover_subgroups`: full algorithmic and combinatorial statement of Lemma
  `lemma_cover_subgroups` (`Arvind.tex:533-544`).
-/

public section

namespace Papers.arxiv_0909_5313

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

section CoverLogSpace

/-- Framing prefix `l.flatMap (fun b ↦ [true, b])` without the trailing `false`. -/
private def framePrefix (l : List Bool) : List Bool :=
  l.flatMap fun b ↦ [true, b]

private theorem framePrefix_cons (b : Bool) (l : List Bool) :
    framePrefix (b :: l) = true :: b :: framePrefix l := rfl

private theorem framePrefix_append (l₁ l₂ : List Bool) :
    framePrefix (l₁ ++ l₂) = framePrefix l₁ ++ framePrefix l₂ :=
  List.flatMap_append

private theorem framePrefix_flatMap {α : Type*} (l : List α) (f : α → List Bool) :
    framePrefix (l.flatMap f) = l.flatMap fun x ↦ framePrefix (f x) := by
  unfold framePrefix
  rw [List.flatMap_assoc]

private theorem frame_eq_framePrefix_append_false (l : List Bool) :
    MultiTapeTM.frame l = framePrefix l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    change true :: b :: MultiTapeTM.frame bs = true :: b :: (framePrefix bs ++ [false])
    rw [ih]

private theorem encList_append {α : Type*} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    encList enc (l₁ ++ l₂) = encList enc l₁ ++ encList enc l₂ := by
  change (l₁ ++ l₂).flatMap (MultiTapeTM.frame ∘ enc) = _
  rw [List.flatMap_append]; rfl

/-- Constant-size triply-framed chunk for a single element `g : G` inside `encSubgroupCollection`.
-/
private noncomputable def elemChunk (G : Type) [Fintype G] (g : G) : List Bool :=
  framePrefix (framePrefix (MultiTapeTM.frame (encGroup G g)))

private theorem div_two_iter (k m : ℕ) : (fun x : ℕ ↦ x / 2)^[k] m = m / 2 ^ k := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (m / 2), Nat.div_div_eq_div_mul, ← pow_succ']

private theorem budget_divPow2 {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {mf kf : α → ℕ} (hm : ComputableInSpace mf encIn encNat Bs)
    (hk : ComputableInSpace kf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ mf x / 2 ^ kf x) encIn encNat Bs := by
  have hstep : ComputableInSpace (fun m : ℕ ↦ m / 2) encNat encNat fun m ↦ (encNat m).length :=
    budget_natDiv (ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat)))
      (budget_const 2)
  have hlen : ∀ x, ∀ t ≤ kf x, (encNat ((fun m : ℕ ↦ m / 2)^[t] (mf x))).length ≤
      (encNat (mf x)).length := by
    intro x t _
    rw [div_two_iter]
    have hle : mf x / 2 ^ t ≤ mf x := Nat.div_le_self _ _
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    exact Nat.size_le_size hle
  have hB : (fun x ↦ (encNat (mf x)).length) ≼ Bs := hm.length_le
  exact (budget_iterate hk hm hstep hlen hB).of_enc_eq fun x ↦ by rw [div_two_iter]

private theorem popcountUpTo_succ (ℓ mask : ℕ) :
    popcountUpTo (ℓ + 1) mask = mask % 2 + popcountUpTo ℓ (mask / 2) := by
  rw [popcountUpTo_eq, popcountUpTo_eq, List.range_succ_eq_map, List.filter_cons]
  have hmap : ((List.range ℓ).map (· + 1)).filter (fun i ↦ decide ((mask / 2 ^ i) % 2 = 1)) =
      ((List.range ℓ).filter (fun i ↦ decide (((mask / 2) / 2 ^ i) % 2 = 1))).map (· + 1) := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun i _ ↦ ?_
    simp only [Function.comp_apply, pow_succ', ← Nat.div_div_eq_div_mul]
  rw [hmap]
  rcases Nat.mod_two_eq_zero_or_one mask with h0 | h1
  · simp [h0]
  · simp [h1, Nat.add_comm]

private theorem popcount_iter (ℓ m acc : ℕ) :
    ((fun p : ℕ × ℕ ↦ (p.1 / 2, p.2 + p.1 % 2))^[ℓ] (m, acc)).2 = acc + popcountUpTo ℓ m := by
  induction ℓ generalizing m acc with
  | zero => simp [popcountUpTo_eq]
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply, ih (m / 2) (acc + m % 2), popcountUpTo_succ]
    omega

private theorem popcount_iter_fst (ℓ m acc : ℕ) :
    ((fun p : ℕ × ℕ ↦ (p.1 / 2, p.2 + p.1 % 2))^[ℓ] (m, acc)).1 ≤ m := by
  induction ℓ generalizing m acc with
  | zero => exact le_rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (m / 2) (acc + m % 2)).trans (Nat.div_le_self _ _)

private theorem popcount_iter_snd (ℓ m acc : ℕ) :
    ((fun p : ℕ × ℕ ↦ (p.1 / 2, p.2 + p.1 % 2))^[ℓ] (m, acc)).2 ≤ acc + ℓ := by
  induction ℓ generalizing m acc with
  | zero => simp
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (m / 2) (acc + m % 2)
    have h2 : m % 2 ≤ 1 := by omega
    exact h1.trans (by omega)

private theorem budget_popcountUpTo {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {ℓf mf : α → ℕ} (hℓ : ComputableInSpace ℓf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ popcountUpTo (ℓf x) (mf x)) encIn encNat Bs := by
  let encP := encPair encNat encNat
  let step : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 / 2, p.2 + p.1 % 2)
  have h1 : ComputableInSpace (fun p : ℕ × ℕ ↦ p.1) encP encNat fun p ↦ (encP p).length :=
    ComputableInSpace.fst encNat encNat
  have h2 : ComputableInSpace (fun p : ℕ × ℕ ↦ p.2) encP encNat fun p ↦ (encP p).length :=
    ComputableInSpace.snd encNat encNat
  have hstep : ComputableInSpace step encP encP fun p ↦ (encP p).length :=
    budget_prod (budget_natDiv h1 (budget_const 2))
      (budget_natAdd h2 (budget_natMod h1 (budget_const 2)))
  have hinit : ComputableInSpace (fun x ↦ (mf x, 0)) encIn encP Bs :=
    budget_prod hm (budget_const 0)
  have hlen : ∀ x, ∀ t ≤ ℓf x,
      (encP (step^[t] (mf x, 0))).length ≤ 4 * ((encNat (mf x)).length + (encNat (ℓf x)).length + 1)
      := by
    intro x t ht
    have hf1 : (step^[t] (mf x, 0)).1 ≤ mf x := popcount_iter_fst t (mf x) 0
    have hf2 : (step^[t] (mf x, 0)).2 ≤ ℓf x :=
      (popcount_iter_snd t (mf x) 0).trans (by omega)
    have hl1 : (encNat (step^[t] (mf x, 0)).1).length ≤ (encNat (mf x)).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hf1
    have hl2 : (encNat (step^[t] (mf x, 0)).2).length ≤ (encNat (ℓf x)).length := by
      rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
      exact Nat.size_le_size hf2
    have hpair : (encP (step^[t] (mf x, 0))).length =
        2 * (encNat (step^[t] (mf x, 0)).1).length + 1 +
          (encNat (step^[t] (mf x, 0)).2).length := by
      change (MultiTapeTM.frame (encNat _) ++ encNat _).length = _
      simp only [List.length_append, length_frame]
    omega
  obtain ⟨cm, hcm⟩ := hm.length_le
  obtain ⟨cℓ, hcℓ⟩ := hℓ.length_le
  have hB : (fun x ↦ 4 * ((encNat (mf x)).length + (encNat (ℓf x)).length + 1)) ≼ Bs :=
    ⟨4 * (cm + cℓ + 1), fun x ↦ by
      have := hcm x; have := hcℓ x; dsimp only at *; nlinarith⟩
  refine ((budget_iterate hℓ hinit hstep hlen hB).snd').of_enc_eq fun x ↦ ?_
  rw [popcount_iter, Nat.zero_add]

private theorem two_pow_iter (k : ℕ) : (fun m : ℕ ↦ 2 * m)^[k] 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']

private theorem length_encNat_two_pow (k : ℕ) : (encNat (2 ^ k)).length ≤ k + 1 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k))

private theorem budget_twoPow_coverBlocks (a b : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {Bs : α → ℕ} {nf : α → ℕ} (hn : ComputableInSpace nf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ 2 ^ coverNumBlocks a b (nf x)) encIn encNat Bs := by
  have hℓ : ComputableInSpace (fun x ↦ coverNumBlocks a b (nf x)) encIn encNat Bs :=
    (budget_natDiv (budget_natMul (budget_const a) (budget_log2 hn)) (budget_const b)).of_enc_eq
      fun x ↦ by rw [coverNumBlocks_eq]
  have hstep : ComputableInSpace (fun m : ℕ ↦ 2 * m) encNat encNat fun m ↦ (encNat m).length :=
    budget_natMul (budget_const 2)
      (ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat)))
  have hlen : ∀ x, ∀ t ≤ coverNumBlocks a b (nf x),
      (encNat ((fun m : ℕ ↦ 2 * m)^[t] 1)).length ≤ a * (encNat (nf x)).length + 1 := by
    intro x t ht
    rw [two_pow_iter]
    have hlog_le : Nat.log 2 (nf x) ≤ (encNat (nf x)).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      rcases Nat.eq_zero_or_pos (nf x) with h0 | hpos
      · simp [h0]
      · have hlt : nf x < 2 ^ (nf x).size := Nat.lt_size_self (nf x)
        exact ((Nat.log_lt_iff_lt_pow one_lt_two hpos.ne').mpr hlt).le
    have hℓ_le : coverNumBlocks a b (nf x) ≤ a * (encNat (nf x)).length := by
      rw [coverNumBlocks_eq]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left a hlog_le)
    exact (length_encNat_two_pow t).trans (by omega)
  obtain ⟨cn, hcn⟩ := hn.length_le
  have hB : (fun x ↦ a * (encNat (nf x)).length + 1) ≼ Bs :=
    ⟨(a + 1) * (cn + 1), fun x ↦ by
      have := hcn x; dsimp only at *; nlinarith⟩
  refine (budget_iterate hℓ (budget_const 1) hstep hlen hB).of_enc_eq fun x ↦ ?_
  rw [two_pow_iter]

/-- Exact bit-stream decomposition of `framePrefix (encList (encList (encGroup G))
(coordGenLists G n ℓ mask))` into `n * (|G| * (n + 1))` constant-size chunks. -/
private theorem framePrefix_encCoordGenLists (G : Type) [One G] [Fintype G]
    (n ℓ mask : ℕ) (hℓ : 0 < ℓ) :
    let cardG := Fintype.card G
    framePrefix (encList (encList (encGroup G)) (coordGenLists G n ℓ mask)) =
      ((List.range (n * (cardG * (n + 1)))).map fun pos ↦
        let j := pos / (cardG * (n + 1))
        let rem := pos % (cardG * (n + 1))
        let gIdx := rem / (n + 1)
        let k := rem % (n + 1)
        if (mask / 2 ^ (j % ℓ)) % 2 = 1 then
          if k < n then
            if k = j then elemChunk G ((Fintype.equivFin G).symm ⟨gIdx % cardG,
              Nat.mod_lt _ Fintype.card_pos⟩)
            else elemChunk G 1
          else [true, false]
        else []).flatten := by
  intro cardG
  have hcard_pos : 0 < cardG := Fintype.card_pos
  have hcn_pos : 0 < cardG * (n + 1) := Nat.mul_pos hcard_pos (Nat.succ_pos n)
  have hrange_prod : ∀ (A B : ℕ) (hB : 0 < B) (F : ℕ → ℕ → List Bool),
      ((List.range (A * B)).map fun idx ↦ F (idx / B) (idx % B)).flatten =
        ((List.range A).map fun i ↦ ((List.range B).map fun r ↦ F i r).flatten).flatten := by
    intro A B hB F
    induction A with
    | zero => simp
    | succ A ih =>
      rw [Nat.succ_mul, List.range_add, List.map_append, List.flatten_append, ih,
        List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
      congr 1
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun r hr ↦ ?_
      have hrB : r < B := List.mem_range.mp hr
      have hdiv : (A * B + r) / B = A := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt hrB, Nat.add_zero]
      have hmod : (A * B + r) % B = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrB]
      simp only [Function.comp_apply, hdiv, hmod]
  have hlhs :
      framePrefix (encList (encList (encGroup G)) (coordGenLists G n ℓ mask)) =
        ((List.range n).map fun j ↦
          if (mask / 2 ^ (j % ℓ)) % 2 = 1 then
            ((List.range cardG).map fun gIdx ↦
              ((List.range (n + 1)).map fun k ↦
                if k < n then
                  if k = j then elemChunk G ((Fintype.equivFin G).symm ⟨gIdx % cardG,
                    Nat.mod_lt _ hcard_pos⟩)
                  else elemChunk G 1
                else [true, false]).flatten).flatten
          else []).flatten := by
    change framePrefix ((coordGenLists G n ℓ mask).flatMap
      (MultiTapeTM.frame ∘ encList (encGroup G))) = _
    rw [framePrefix_flatMap, coordGenLists_eq, List.flatMap_assoc]
    have hfilt : ∀ (l : List ℕ) (P : ℕ → Bool) (F : ℕ → List Bool),
        (l.filter P).flatMap F = (l.map fun x ↦ if P x then F x else []).flatten := by
      intro l P F
      induction l with
      | nil => simp
      | cons x xs ih =>
        by_cases h : P x = true
        · simp [h, ih]
        · simp [h, ih]
    rw [hfilt]
    congr 1
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [hℓ, true_and]
    by_cases hbit : (mask / 2 ^ (j % ℓ)) % 2 = 1
    · simp only [hbit, decide_true, ↓reduceIte]
      rw [List.flatMap_map, List.flatMap_def]
      have hallG : allGroupElems G =
          (List.range cardG).map fun gIdx ↦
            (Fintype.equivFin G).symm ⟨gIdx % cardG, Nat.mod_lt _ hcard_pos⟩ := by
        apply List.ext_getElem (by simp [allGroupElems_eq, cardG])
        intro i hi _
        have hi' : i < cardG := by simpa [allGroupElems_eq, cardG] using hi
        simp [allGroupElems_eq, Nat.mod_eq_of_lt hi']
      rw [hallG, List.map_map]
      congr 1
      refine List.map_congr_left fun gIdx _ ↦ ?_
      simp only [Function.comp_apply]
      rw [frame_eq_framePrefix_append_false, framePrefix_append]
      change framePrefix (framePrefix ((basisVecList G n j _).flatMap
        (MultiTapeTM.frame ∘ encGroup G))) ++ [true, false] = _
      rw [framePrefix_flatMap, framePrefix_flatMap, basisVecList_eq, List.flatMap_map,
        List.range_succ, List.map_append,
        List.flatten_append, List.map_singleton, List.flatten_singleton,
        show (if n < n then _ else [true, false]) = [true, false] by simp]
      congr 1
      rw [List.flatMap_def]
      congr 1
      refine List.map_congr_left fun k hk ↦ ?_
      have hkn : k < n := List.mem_range.mp hk
      simp only [Function.comp_apply, hkn, ↓reduceIte]
      split_ifs <;> rfl
    · simp [hbit]
  rw [hlhs]
  symm
  let Fouter (j rem : ℕ) : List Bool :=
    let gIdx := rem / (n + 1)
    let k := rem % (n + 1)
    if (mask / 2 ^ (j % ℓ)) % 2 = 1 then
      if k < n then
        if k = j then elemChunk G ((Fintype.equivFin G).symm ⟨gIdx % cardG,
          Nat.mod_lt _ hcard_pos⟩)
        else elemChunk G 1
      else [true, false]
    else []
  change ((List.range (n * (cardG * (n + 1)))).map
    fun pos ↦ Fouter (pos / (cardG * (n + 1))) (pos % (cardG * (n + 1)))).flatten = _
  rw [hrange_prod n (cardG * (n + 1)) hcn_pos Fouter]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  let Finner (gIdx k : ℕ) : List Bool :=
    if (mask / 2 ^ (j % ℓ)) % 2 = 1 then
      if k < n then
        if k = j then elemChunk G ((Fintype.equivFin G).symm ⟨gIdx % cardG,
          Nat.mod_lt _ hcard_pos⟩)
        else elemChunk G 1
      else [true, false]
    else []
  change ((List.range (cardG * (n + 1))).map
    fun rem ↦ Finner (rem / (n + 1)) (rem % (n + 1))).flatten = _
  rw [hrange_prod cardG (n + 1) (Nat.succ_pos n) Finner]
  by_cases hbit : (mask / 2 ^ (j % ℓ)) % 2 = 1
  · simp only [Finner, hbit, ↓reduceIte]
  · simp only [Finner, hbit, ↓reduceIte]
    have hnil1 : ∀ m : ℕ, ((List.range m).map fun _ ↦ ([] : List Bool)).flatten = [] := by
      intro m; rw [List.flatten_eq_nil_iff]; intro l hl
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; rfl
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    exact hnil1 _

/-- **`coverSubgroupsAlg` is computable in deterministic logspace (`FL`)** for any fixed
natural parameters `(a, b, p, q)` and fixed finite group `G`. -/
theorem computableInLogSpace_coverSubgroupsAlg (a b p q : ℕ) (G : Type) [One G] [Fintype G] :
    ComputableInLogSpace (coverSubgroupsAlg a b p q G)
      (encSubgroupInput G) (encSubgroupCollection G) := by
  let cardG := Fintype.card G
  have hcard_pos : 0 < cardG := Fintype.card_pos
  let chunkBound (n : ℕ) : ℕ := n * (cardG * (n + 1))
  let ℓOf (n : ℕ) : ℕ := coverNumBlocks a b n
  let sOf (n : ℕ) : ℕ := coverTargetSize p q n
  let σ := (Bool × (Bool × Bool)) × (ℕ × (ℕ × ℕ))
  let encS : σ ↪ List Bool :=
    encPair (encPair encBool (encPair encBool encBool))
      (encPair encNat (encPair encNat encNat))
  let elemOfIdx (gIdx : ℕ) : List Bool :=
    elemChunk G ((Fintype.equivFin G).symm ⟨gIdx % cardG, Nat.mod_lt _ hcard_pos⟩)
  let M : QueryMachine σ :=
    { init := ((false, false, false), (0, 0, 0))
      query := fun s ↦
        if !s.1.1 && !s.1.2.1 && !s.1.2.2 then 2 * s.2.1
        else if !s.1.1 && s.1.2.1 && !s.1.2.2 then s.2.2.2
        else 0
      next := fun pr ↦
        let ph := pr.1.1
        let n := pr.1.2.1
        let mask := pr.1.2.2.1
        let pos := pr.1.2.2.2
        if ph.1 then ((true, false, false), (n, mask, pos))
        else if !ph.2.1 then
          if !ph.2.2 then
            if pr.2.getD false then ((false, false, false), (n + 1, 0, 0))
            else ((false, false, true), (n, 0, 0))
          else
            let ℓ := ℓOf n
            if ℓ = 0 || decide (2 ^ ℓ ≤ mask) then ((true, false, false), (n, mask, 0))
            else if popcountUpTo ℓ mask = sOf n then ((false, true, false), (n, mask, 2 * n + 1))
            else ((false, false, true), (n, mask + 1, 0))
        else if !ph.2.2 then
          if pr.2.isSome then ((false, true, false), (n, mask, pos + 1))
          else ((false, true, true), (n, mask, 0))
        else
          if pos < chunkBound n then ((false, true, true), (n, mask, pos + 1))
          else ((false, false, true), (n, mask + 1, 0))
      emit := fun pr ↦
        let ph := pr.1.1
        let n := pr.1.2.1
        let mask := pr.1.2.2.1
        let pos := pr.1.2.2.2
        if !ph.1 && ph.2.1 then
          if !ph.2.2 then
            if pr.2.isSome then (if pr.2.getD false then [true, true] else [true, false]) else []
          else if pos < chunkBound n then
            let j := pos / (cardG * (n + 1))
            let rem := pos % (cardG * (n + 1))
            let gIdx := rem / (n + 1)
            let k := rem % (n + 1)
            if (mask / 2 ^ (j % ℓOf n)) % 2 = 1 then
              if k < n then
                if k = j then elemOfIdx gIdx else elemChunk G 1
              else [true, false]
            else []
          else [false]
        else []
      halted := fun s ↦ s.1.1
      finish := fun _ ↦ [] }
  -- Space certificates for the 5 components of `M`.
  have hS_ph : ComputableInSpace (fun s : σ ↦ s.1) encS
      (encPair encBool (encPair encBool encBool)) fun s ↦ (encS s).length :=
    ComputableInSpace.fst _ _
  have hS_p0 : ComputableInSpace (fun s : σ ↦ s.1.1) encS encBool fun s ↦ (encS s).length :=
    hS_ph.fst'
  have hS_p1 : ComputableInSpace (fun s : σ ↦ s.1.2.1) encS encBool fun s ↦ (encS s).length :=
    hS_ph.snd'.fst'
  have hS_p2 : ComputableInSpace (fun s : σ ↦ s.1.2.2) encS encBool fun s ↦ (encS s).length :=
    hS_ph.snd'.snd'
  have hS_cnt : ComputableInSpace (fun s : σ ↦ s.2) encS
      (encPair encNat (encPair encNat encNat)) fun s ↦ (encS s).length :=
    ComputableInSpace.snd _ _
  have hS_n : ComputableInSpace (fun s : σ ↦ s.2.1) encS encNat fun s ↦ (encS s).length :=
    hS_cnt.fst'
  have hS_pos : ComputableInSpace (fun s : σ ↦ s.2.2.2) encS encNat fun s ↦ (encS s).length :=
    hS_cnt.snd'.snd'
  have hquery : ComputableInSpace M.query encS encNat fun s ↦ (encS s).length :=
    budget_ite
      (budget_boolAnd' (budget_boolAnd' (budget_boolNot hS_p0) (budget_boolNot hS_p1))
        (budget_boolNot hS_p2))
      (budget_natMul (budget_const 2) hS_n)
      (budget_ite
        (budget_boolAnd' (budget_boolAnd' (budget_boolNot hS_p0) hS_p1) (budget_boolNot hS_p2))
        hS_pos (budget_const 0))
  have hhalted : ComputableInSpace M.halted encS encBool fun s ↦ (encS s).length := hS_p0
  have hfinish : ComputableInSpace M.finish encS encBits fun s ↦ (encS s).length :=
    budget_const []
  let encR := QueryMachine.encStateRead encS
  have hR_s : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1) encR encS
      fun pr ↦ (encR pr).length := ComputableInSpace.fst _ _
  have hR_b : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.2) encR (encOption encBool)
      fun pr ↦ (encR pr).length := ComputableInSpace.snd _ _
  have hR_p0 : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1.1.1) encR encBool
      fun pr ↦ (encR pr).length := hR_s.fst'.fst'
  have hR_p1 : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1.1.2.1) encR encBool
      fun pr ↦ (encR pr).length := hR_s.fst'.snd'.fst'
  have hR_p2 : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1.1.2.2) encR encBool
      fun pr ↦ (encR pr).length := hR_s.fst'.snd'.snd'
  have hR_n : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1.2.1) encR encNat
      fun pr ↦ (encR pr).length := hR_s.snd'.fst'
  have hR_mask : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1.2.2.1) encR encNat
      fun pr ↦ (encR pr).length := hR_s.snd'.snd'.fst'
  have hR_pos : ComputableInSpace (fun pr : σ × Option Bool ↦ pr.1.2.2.2) encR encNat
      fun pr ↦ (encR pr).length := hR_s.snd'.snd'.snd'
  have hR_ℓ : ComputableInSpace (fun pr : σ × Option Bool ↦ ℓOf pr.1.2.1) encR encNat
      fun pr ↦ (encR pr).length :=
    (budget_natDiv (budget_natMul (budget_const a) (budget_log2 hR_n)) (budget_const b)).of_enc_eq
      fun pr ↦ by dsimp only [ℓOf]; rw [coverNumBlocks_eq]
  have hR_sOf : ComputableInSpace (fun pr : σ × Option Bool ↦ sOf pr.1.2.1) encR encNat
      fun pr ↦ (encR pr).length :=
    (budget_natAdd
      (budget_natDiv (budget_natMul (budget_const p) (budget_natAdd (budget_log2 hR_n)
        (budget_const 1))) (budget_const q))
      (budget_const 1)).of_enc_eq fun pr ↦ by dsimp only [sOf]; rw [coverTargetSize_eq]
  have hR_pow2 : ComputableInSpace (fun pr : σ × Option Bool ↦ 2 ^ ℓOf pr.1.2.1) encR encNat
      fun pr ↦ (encR pr).length := budget_twoPow_coverBlocks a b hR_n
  have hR_pop : ComputableInSpace
      (fun pr : σ × Option Bool ↦ popcountUpTo (ℓOf pr.1.2.1) pr.1.2.2.1) encR encNat
      fun pr ↦ (encR pr).length := budget_popcountUpTo hR_ℓ hR_mask
  have hR_cb : ComputableInSpace (fun pr : σ × Option Bool ↦ chunkBound pr.1.2.1) encR encNat
      fun pr ↦ (encR pr).length :=
    budget_natMul hR_n (budget_natMul (budget_const cardG) (budget_natAdd hR_n (budget_const 1)))
  have hnext : ComputableInSpace M.next encR encS fun pr ↦ (encR pr).length := by
    let encPh : (Bool × Bool × Bool) ↪ List Bool := encPair encBool (encPair encBool encBool)
    have hstopCond := budget_boolOr' (budget_natIsZero hR_ℓ) (budget_natLe hR_pow2 hR_mask)
    have h2n1 := budget_natAdd (budget_natMul (budget_const 2) hR_n) (budget_const 1)
    have hbr_check : ComputableInSpace _ encR encS fun pr ↦ (encR pr).length :=
      budget_ite hstopCond
        (budget_prod (budget_const (encB := encPh) (true, false, false))
          (budget_prod hR_n (budget_prod hR_mask (budget_const 0))))
        (budget_ite (budget_natEq hR_pop hR_sOf)
          (budget_prod (budget_const (encB := encPh) (false, true, false))
            (budget_prod hR_n (budget_prod hR_mask h2n1)))
          (budget_prod (budget_const (encB := encPh) (false, false, true))
            (budget_prod hR_n (budget_prod (budget_natSucc hR_mask) (budget_const 0)))))
    have hbr_scan : ComputableInSpace _ encR encS fun pr ↦ (encR pr).length :=
      budget_ite (budget_optionGetD false hR_b)
        (budget_prod (budget_const (encB := encPh) (false, false, false))
          (budget_prod (budget_natSucc hR_n) (budget_prod (budget_const 0) (budget_const 0))))
        (budget_prod (budget_const (encB := encPh) (false, false, true))
          (budget_prod hR_n (budget_prod (budget_const 0) (budget_const 0))))
    have hbr_copy : ComputableInSpace _ encR encS fun pr ↦ (encR pr).length :=
      budget_ite (budget_optionIsSome hR_b)
        (budget_prod (budget_const (encB := encPh) (false, true, false))
          (budget_prod hR_n (budget_prod hR_mask (budget_natSucc hR_pos))))
        (budget_prod (budget_const (encB := encPh) (false, true, true))
          (budget_prod hR_n (budget_prod hR_mask (budget_const 0))))
    have hbr_emit : ComputableInSpace _ encR encS fun pr ↦ (encR pr).length :=
      budget_ite (budget_natLt hR_pos hR_cb)
        (budget_prod (budget_const (encB := encPh) (false, true, true))
          (budget_prod hR_n (budget_prod hR_mask (budget_natSucc hR_pos))))
        (budget_prod (budget_const (encB := encPh) (false, false, true))
          (budget_prod hR_n (budget_prod (budget_natSucc hR_mask) (budget_const 0))))
    refine (budget_ite hR_p0
      (budget_prod (budget_const (encB := encPh) (true, false, false))
        (budget_prod hR_n (budget_prod hR_mask hR_pos)))
      (budget_ite (budget_boolNot hR_p1)
        (budget_ite (budget_boolNot hR_p2) hbr_scan hbr_check)
        (budget_ite (budget_boolNot hR_p2) hbr_copy hbr_emit))).of_enc_eq fun pr ↦ by
      simp only [M, Bool.or_eq_true, decide_eq_true_eq]
      rfl
  have hemit : ComputableInSpace M.emit encR encBits fun pr ↦ (encR pr).length := by
    have hcn := budget_natMul (budget_const cardG) (budget_natAdd hR_n (budget_const 1))
    have hj := budget_natDiv hR_pos hcn
    have hrem := budget_natMod hR_pos hcn
    have hgIdx := budget_natDiv hrem (budget_natAdd hR_n (budget_const 1))
    have hk := budget_natMod hrem (budget_natAdd hR_n (budget_const 1))
    have hbit := budget_natEq
      (budget_natMod (budget_divPow2 hR_mask (budget_natMod hj hR_ℓ)) (budget_const 2))
      (budget_const 1)
    have hfinIdx : ComputableInSpace
        (fun pr : σ × Option Bool ↦
          (⟨(pr.1.2.2.2 % (cardG * (pr.1.2.1 + 1)) / (pr.1.2.1 + 1)) % cardG,
            Nat.mod_lt _ hcard_pos⟩ : Fin cardG))
        encR (Fin.valEmbedding.trans encNat) fun pr ↦ (encR pr).length :=
      budget_finMod hcard_pos hgIdx
    have helem : ComputableInSpace
        (fun pr : σ × Option Bool ↦
          elemOfIdx (pr.1.2.2.2 % (cardG * (pr.1.2.1 + 1)) / (pr.1.2.1 + 1)))
        encR encBits fun pr ↦ (encR pr).length :=
      budget_finite (fun i : Fin cardG ↦ elemChunk G ((Fintype.equivFin G).symm i)) hfinIdx
    have hcopyEmit : ComputableInSpace _ encR encBits fun pr ↦ (encR pr).length :=
      budget_ite (budget_optionIsSome hR_b)
        (budget_ite (budget_optionGetD false hR_b)
          (budget_const (encB := encBits) [true, true])
          (budget_const (encB := encBits) [true, false]))
        (budget_const (encB := encBits) [])
    have hextraEmit : ComputableInSpace _ encR encBits fun pr ↦ (encR pr).length :=
      budget_ite (budget_natLt hR_pos hR_cb)
        (budget_ite hbit
          (budget_ite (budget_natLt hk hR_n)
            (budget_ite (budget_natEq hk hj) helem
              (budget_const (encB := encBits) (elemChunk G 1)))
            (budget_const (encB := encBits) [true, false]))
          (budget_const (encB := encBits) []))
        (budget_const (encB := encBits) [false])
    refine (budget_ite (budget_boolAnd' (budget_boolNot hR_p0) hR_p1)
      (budget_ite (budget_boolNot hR_p2) hcopyEmit hextraEmit)
      (budget_const (encB := encBits) [])).of_enc_eq fun pr ↦ ?_
    simp only [M, decide_eq_true_eq]
  -- Exact trace analysis on `inp = encSubgroupInput G x`.
  have hframe_unary_even (n i : ℕ) :
      (MultiTapeTM.frame (List.replicate n true))[2 * i]? =
        if i < n then some true else if i = n then some false else none := by
    induction n generalizing i with
    | zero =>
      cases i with
      | zero => rfl
      | succ i => simp [MultiTapeTM.frame]
    | succ n ih =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.replicate_succ]
        change (true :: true :: MultiTapeTM.frame (List.replicate n true))[2 * (i + 1)]? = _
        rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_cons_succ, ih i]
        simp only [Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  have hinp_eq (x : ℕ × List (List G)) :
      encSubgroupInput G x =
        MultiTapeTM.frame (List.replicate x.1 true) ++ encList (encList (encGroup G)) x.2 := rfl
  let gensBits (x : ℕ × List (List G)) : List Bool := encList (encList (encGroup G)) x.2
  have hrun_scan (x : ℕ × List (List G)) :
      ∀ t ≤ x.1, M.run (encSubgroupInput G x) t = ((false, false, false), (t, 0, 0)) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [QueryMachine.run, Function.iterate_succ_apply']
      change M.step _ (M.run _ t) = _
      rw [ih (by omega)]
      have hread : (encSubgroupInput G x)[2 * t]? = some true := by
        rw [hinp_eq, List.getElem?_append_left (by rw [length_frame, List.length_replicate]; omega),
          hframe_unary_even]
        simp only [show t < x.1 by omega, ↓reduceIte]
      simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, Bool.and_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [hread]
      rfl
  have hrun_after_scan (x : ℕ × List (List G)) :
      M.run (encSubgroupInput G x) (x.1 + 1) = ((false, false, true), (x.1, 0, 0)) := by
    rw [QueryMachine.run, Function.iterate_succ_apply']
    change M.step _ (M.run _ x.1) = _
    rw [hrun_scan x x.1 le_rfl]
    have hread : (encSubgroupInput G x)[2 * x.1]? = some false := by
      rw [hinp_eq, List.getElem?_append_left (by rw [length_frame, List.length_replicate]; omega),
        hframe_unary_even]
      simp only [lt_irrefl, ↓reduceIte]
    simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [hread]
    rfl
  have hrun_add (w : List Bool) (t₁ t₂ : ℕ) :
      M.run w (t₁ + t₂) = (M.step w)^[t₂] (M.run w t₁) := by
    rw [QueryMachine.run, QueryMachine.run, Nat.add_comm, Function.iterate_add_apply]
  let maskSteps (x : ℕ × List (List G)) (mask : ℕ) : ℕ :=
    if popcountUpTo (ℓOf x.1) mask = sOf x.1 then
      (gensBits x).length + chunkBound x.1 + 3
    else 1
  let prefixSteps (x : ℕ × List (List G)) (m : ℕ) : ℕ :=
    ((List.range m).map (maskSteps x)).sum
  have hmask_block (x : ℕ × List (List G)) (hℓ : 0 < ℓOf x.1) (mask : ℕ)
      (hmask : mask < 2 ^ ℓOf x.1) :
      let w := encSubgroupInput G x
      let s0 : σ := ((false, false, true), (x.1, mask, 0))
      (M.step w)^[maskSteps x mask] s0 = ((false, false, true), (x.1, mask + 1, 0)) ∧
      (∀ t < maskSteps x mask, M.halted ((M.step w)^[t] s0) = false ∧
        ((M.step w)^[t] s0).2.1 = x.1 ∧
        ((M.step w)^[t] s0).2.2.1 = mask ∧
        ((M.step w)^[t] s0).2.2.2 ≤ max w.length (chunkBound x.1)) ∧
      ((List.range (maskSteps x mask)).map fun t ↦
        M.emit ((M.step w)^[t] s0, M.read w ((M.step w)^[t] s0))).flatten =
        if popcountUpTo (ℓOf x.1) mask = sOf x.1 then
          MultiTapeTM.frame (encList (encList (encGroup G))
            (x.2 ++ coordGenLists G x.1 (ℓOf x.1) mask))
        else [] := by
    intro w s0
    have hw_len : w.length = 2 * x.1 + 1 + (gensBits x).length := by
      rw [show w = encSubgroupInput G x from rfl, hinp_eq, List.length_append, length_frame,
        List.length_replicate]
    have hnotstop : ¬(ℓOf x.1 = 0) ∧ ¬(2 ^ ℓOf x.1 ≤ mask) := ⟨by omega, by omega⟩
    by_cases hpop : popcountUpTo (ℓOf x.1) mask = sOf x.1
    · have hms : maskSteps x mask = (gensBits x).length + chunkBound x.1 + 3 := by
        simp [maskSteps, hpop]
      have hstep1 : (M.step w)^[1] s0 = ((false, true, false), (x.1, mask, 2 * x.1 + 1)) := by
        simp [QueryMachine.step, M, s0, hnotstop.1, hnotstop.2, hpop]
      have hcopy : ∀ k ≤ (gensBits x).length,
          (M.step w)^[1 + k] s0 = ((false, true, false), (x.1, mask, 2 * x.1 + 1 + k)) := by
        intro k
        induction k with
        | zero => intro _; simpa using hstep1
        | succ k ih =>
          intro hk
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega, Function.iterate_succ_apply',
            ih (by omega)]
          have hread : w[2 * x.1 + 1 + k]? = some ((gensBits x)[k]'(by omega)) := by
            change (encSubgroupInput G x)[2 * x.1 + 1 + k]? = _
            have hge : (MultiTapeTM.frame (List.replicate x.1 true)).length ≤ 2 * x.1 + 1 + k := by
              rw [length_frame, List.length_replicate]; omega
            have hk_lt : k < (encList (encList (encGroup G)) x.2).length := by
              change k < (gensBits x).length; omega
            rw [hinp_eq, List.getElem?_append_right hge, length_frame, List.length_replicate,
              Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk_lt]
          simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, Bool.not_true,
            Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hread]
          simp only [Option.isSome_some, ↓reduceIte, Nat.add_assoc]
      have hafter_copy :
          (M.step w)^[(gensBits x).length + 2] s0 = ((false, true, true), (x.1, mask, 0)) := by
        rw [show (gensBits x).length + 2 = (1 + (gensBits x).length) + 1 by omega,
          Function.iterate_succ_apply', hcopy (gensBits x).length le_rfl]
        have hread : w[2 * x.1 + 1 + (gensBits x).length]? = none :=
          List.getElem?_eq_none (by omega)
        simp only [QueryMachine.step, QueryMachine.read, M, Bool.not_false, Bool.not_true,
          Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hread]
        rfl
      have hextra : ∀ k ≤ chunkBound x.1,
          (M.step w)^[(gensBits x).length + 2 + k] s0 = ((false, true, true), (x.1, mask, k)) := by
        intro k
        induction k with
        | zero => intro _; simpa using hafter_copy
        | succ k ih =>
          intro hk
          rw [show (gensBits x).length + 2 + (k + 1) = ((gensBits x).length + 2 + k) + 1 by omega,
            Function.iterate_succ_apply', ih (by omega)]
          simp [QueryMachine.step, M, show k < chunkBound x.1 by omega]
      refine ⟨?_, ?_, ?_⟩
      · rw [hms, show (gensBits x).length + chunkBound x.1 + 3 =
            ((gensBits x).length + 2 + chunkBound x.1) + 1 by omega,
          Function.iterate_succ_apply', hextra (chunkBound x.1) le_rfl]
        simp [QueryMachine.step, M]
      · intro t ht
        rw [hms] at ht
        rcases Nat.eq_zero_or_pos t with rfl | htpos
        · simp [M, s0]
        · rcases le_or_gt t (1 + (gensBits x).length) with hle1 | hgt1
          · have hteq : t = 1 + (t - 1) := by omega
            rw [hteq, hcopy (t - 1) (by omega)]
            dsimp only
            exact ⟨rfl, rfl, rfl, le_trans (by omega) (le_max_left _ _)⟩
          · have hk : t - ((gensBits x).length + 2) ≤ chunkBound x.1 := by omega
            have hteq : t = (gensBits x).length + 2 + (t - ((gensBits x).length + 2)) := by omega
            rw [hteq, hextra (t - ((gensBits x).length + 2)) hk]
            dsimp only
            exact ⟨rfl, rfl, rfl, le_trans hk (le_max_right _ _)⟩
      · simp only [hpop, ↓reduceIte, hms]
        let fEmit (t : ℕ) : List Bool := M.emit ((M.step w)^[t] s0, M.read w ((M.step w)^[t] s0))
        have hsplit1 :
            List.range ((gensBits x).length + chunkBound x.1 + 3) =
              [0] ++ ((List.range (gensBits x).length).map (fun k ↦ 1 + k)) ++
              [1 + (gensBits x).length] ++
              ((List.range (chunkBound x.1)).map (fun k ↦ (gensBits x).length + 2 + k)) ++
              [(gensBits x).length + 2 + chunkBound x.1] := by
          have hr1 : List.range ((gensBits x).length + chunkBound x.1 + 3) =
              List.range ((gensBits x).length + 2 + chunkBound x.1) ++
                [(gensBits x).length + 2 + chunkBound x.1] := by
            rw [show (gensBits x).length + chunkBound x.1 + 3 =
              ((gensBits x).length + 2 + chunkBound x.1) + 1 by omega, List.range_succ]
          have hr2 : List.range ((gensBits x).length + 2 + chunkBound x.1) =
              List.range ((gensBits x).length + 2) ++
                (List.range (chunkBound x.1)).map (fun k ↦ (gensBits x).length + 2 + k) :=
            List.range_add
          have hr3 : List.range ((gensBits x).length + 2) =
              List.range (1 + (gensBits x).length) ++ [1 + (gensBits x).length] := by
            rw [show (gensBits x).length + 2 = (1 + (gensBits x).length) + 1 by omega,
              List.range_succ]
          have hr4 : List.range (1 + (gensBits x).length) =
              [0] ++ (List.range (gensBits x).length).map (fun k ↦ 1 + k) := by
            rw [List.range_add]; simp
          rw [hr1, hr2, hr3, hr4]
        change ((List.range ((gensBits x).length + chunkBound x.1 + 3)).map fEmit).flatten = _
        rw [hsplit1, List.map_append, List.map_append, List.map_append, List.map_append,
          List.flatten_append, List.flatten_append, List.flatten_append, List.flatten_append]
        have he0 : ([0].map fEmit).flatten = [] := by simp [fEmit, M, s0]
        have heMid : ([1 + (gensBits x).length].map fEmit).flatten = [] := by
          simp only [List.map_singleton, List.flatten_singleton, fEmit,
            hcopy (gensBits x).length le_rfl]
          have hread : w[2 * x.1 + 1 + (gensBits x).length]? = none :=
            List.getElem?_eq_none (by omega)
          simp only [M, QueryMachine.read, Bool.not_false, Bool.not_true, Bool.and_true,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hread]
          rfl
        have heEnd : ([(gensBits x).length + 2 + chunkBound x.1].map fEmit).flatten = [false] := by
          simp only [List.map_singleton, List.flatten_singleton, fEmit,
            hextra (chunkBound x.1) le_rfl]
          simp [M]
        have heCopy :
            (((List.range (gensBits x).length).map (fun k ↦ 1 + k)).map fEmit).flatten =
              framePrefix (gensBits x) := by
          rw [List.map_map]
          have hcongr :
              (List.range (gensBits x).length).map (fEmit ∘ fun k ↦ 1 + k) =
                (List.range (gensBits x).length).map fun k ↦
                  [true, (gensBits x).getD k false] := by
            refine List.map_congr_left fun k hk ↦ ?_
            have hk_lt : k < (gensBits x).length := List.mem_range.mp hk
            simp only [Function.comp_apply, fEmit, hcopy k hk_lt.le]
            have hread : w[2 * x.1 + 1 + k]? = some ((gensBits x)[k]'hk_lt) := by
              change (encSubgroupInput G x)[2 * x.1 + 1 + k]? = _
              have hge : (MultiTapeTM.frame (List.replicate x.1 true)).length ≤
                  2 * x.1 + 1 + k := by
                rw [length_frame, List.length_replicate]; omega
              rw [hinp_eq, List.getElem?_append_right hge, length_frame, List.length_replicate,
                Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk_lt]
            simp only [M, QueryMachine.read, Bool.not_false, Bool.not_true, Bool.and_true,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hread]
            simp only [Option.isSome_some, Option.getD_some, ↓reduceIte,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
            cases (gensBits x)[k]'hk_lt <;> rfl
          rw [hcongr]
          have hfp : ∀ l : List Bool,
              ((List.range l.length).map fun k ↦ [true, l.getD k false]).flatten =
                framePrefix l := by
            intro l
            induction l with
            | nil => rfl
            | cons b bs ih =>
              rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.flatten_cons,
                List.map_map]
              change [true, b] ++
                  ((List.range bs.length).map fun k ↦ [true, bs.getD k false]).flatten =
                true :: b :: framePrefix bs
              rw [ih]; rfl
          exact hfp (gensBits x)
        have heExtra :
            (((List.range (chunkBound x.1)).map (fun k ↦ (gensBits x).length + 2 + k)).map
              fEmit).flatten =
              framePrefix (encList (encList (encGroup G))
                (coordGenLists G x.1 (ℓOf x.1) mask)) := by
          rw [List.map_map, framePrefix_encCoordGenLists G x.1 (ℓOf x.1) mask hℓ]
          congr 1
          refine List.map_congr_left fun pos hpos ↦ ?_
          have hpos_lt : pos < chunkBound x.1 := List.mem_range.mp hpos
          simp only [Function.comp_apply, fEmit, hextra pos hpos_lt.le]
          simp [M, hpos_lt, elemOfIdx, cardG]
        rw [he0, heCopy, heMid, heExtra, heEnd, List.nil_append, List.append_nil,
          encList_append, frame_eq_framePrefix_append_false, framePrefix_append]
    · have hms : maskSteps x mask = 1 := by simp [maskSteps, hpop]
      refine ⟨?_, ?_, ?_⟩
      · rw [hms]
        simp [QueryMachine.step, M, s0, hnotstop.1, hnotstop.2, hpop]
      · intro t ht
        rw [hms] at ht
        have ht0 : t = 0 := by omega
        subst ht0
        simp [M, s0]
      · simp [hms, hpop, M, s0]
  -- Prefix induction over `m ≤ 2 ^ ℓOf x.1`.
  have hprefix_ind (x : ℕ × List (List G)) (hℓ : 0 < ℓOf x.1) :
      ∀ m ≤ 2 ^ ℓOf x.1,
        M.run (encSubgroupInput G x) (x.1 + 1 + prefixSteps x m) =
          ((false, false, true), (x.1, m, 0)) ∧
        (∀ t < x.1 + 1 + prefixSteps x m,
          M.halted (M.run (encSubgroupInput G x) t) = false ∧
          (M.run (encSubgroupInput G x) t).2.1 ≤ x.1 ∧
          (M.run (encSubgroupInput G x) t).2.2.1 ≤ m ∧
          (M.run (encSubgroupInput G x) t).2.2.2 ≤
            max (encSubgroupInput G x).length (chunkBound x.1)) ∧
        ((List.range (x.1 + 1 + prefixSteps x m)).map fun t ↦
          M.emit (M.run (encSubgroupInput G x) t,
            M.read (encSubgroupInput G x) (M.run (encSubgroupInput G x) t))).flatten =
          (((List.range m).filter fun mask ↦ popcountUpTo (ℓOf x.1) mask = sOf x.1).map
            fun mask ↦ MultiTapeTM.frame (encList (encList (encGroup G))
              (x.2 ++ coordGenLists G x.1 (ℓOf x.1) mask))).flatten := by
    intro m
    induction m with
    | zero =>
      intro _
      have hp0 : prefixSteps x 0 = 0 := rfl
      rw [hp0, Nat.add_zero]
      refine ⟨hrun_after_scan x, ?_, ?_⟩
      · intro t ht
        rw [hrun_scan x t (by omega)]
        dsimp only
        exact ⟨rfl, by omega, le_rfl, Nat.zero_le _⟩
      · change _ = []
        rw [List.flatten_eq_nil_iff]
        intro l hl
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
        have ht_le : t ≤ x.1 := Nat.lt_succ_iff.mp (List.mem_range.mp ht)
        rw [hrun_scan x t ht_le]
        rfl
    | succ m ih =>
      intro hm
      obtain ⟨hrun_m, hpre_m, hout_m⟩ := ih (by omega)
      obtain ⟨hblk_run, hblk_pre, hblk_out⟩ := hmask_block x hℓ m (by omega)
      have hp_succ : prefixSteps x (m + 1) = prefixSteps x m + maskSteps x m := by
        dsimp only [prefixSteps]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      rw [hp_succ, ← Nat.add_assoc]
      refine ⟨?_, ?_, ?_⟩
      · rw [hrun_add, hrun_m]
        exact hblk_run
      · intro t ht
        rcases lt_or_ge t (x.1 + 1 + prefixSteps x m) with hlt | hge
        · obtain ⟨hh, h1, h2, h3⟩ := hpre_m t hlt
          exact ⟨hh, h1, h2.trans (Nat.le_succ m), h3⟩
        · have hteq : t = (x.1 + 1 + prefixSteps x m) + (t - (x.1 + 1 + prefixSteps x m)) := by
            omega
          rw [hteq, hrun_add, hrun_m]
          obtain ⟨hh, h1, h2, h3⟩ := hblk_pre (t - (x.1 + 1 + prefixSteps x m)) (by omega)
          exact ⟨hh, h1.le, by omega, h3⟩
      · rw [List.range_add, List.map_append, List.flatten_append, hout_m, List.map_map]
        have hseg :
            ((List.range (maskSteps x m)).map ((fun t ↦
              M.emit (M.run (encSubgroupInput G x) t,
                M.read (encSubgroupInput G x) (M.run (encSubgroupInput G x) t))) ∘
              fun k ↦ x.1 + 1 + prefixSteps x m + k)).flatten =
              if popcountUpTo (ℓOf x.1) m = sOf x.1 then
                MultiTapeTM.frame (encList (encList (encGroup G))
                  (x.2 ++ coordGenLists G x.1 (ℓOf x.1) m))
              else [] := by
          rw [← hblk_out]
          congr 1
          refine List.map_congr_left fun k _ ↦ ?_
          simp only [Function.comp_apply]
          rw [hrun_add, hrun_m]
        rw [hseg, List.range_succ, List.filter_append, List.map_append, List.flatten_append]
        congr 1
        by_cases hpop : popcountUpTo (ℓOf x.1) m = sOf x.1
        · simp [hpop]
        · simp [hpop]
  -- Total runtime `time x` and `QueryMachine.computableInLogSpace` certification.
  let time (x : ℕ × List (List G)) : ℕ :=
    if 0 < ℓOf x.1 then x.1 + 1 + prefixSteps x (2 ^ ℓOf x.1) + 1 else x.1 + 2
  have hhalt (x : ℕ × List (List G)) : M.halted (M.run (encSubgroupInput G x) (time x)) = true := by
    by_cases hℓ : 0 < ℓOf x.1
    · simp only [time, hℓ, ↓reduceIte]
      rw [hrun_add, (hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).1]
      simp [QueryMachine.step, M]
    · simp only [time, hℓ, ↓reduceIte]
      rw [show x.1 + 2 = (x.1 + 1) + 1 by omega, hrun_add, hrun_after_scan x]
      have hℓ0 : ℓOf x.1 = 0 := by omega
      simp [QueryMachine.step, M, hℓ0]
  have hpre (x : ℕ × List (List G)) :
      ∀ t < time x, M.halted (M.run (encSubgroupInput G x) t) = false := by
    intro t ht
    by_cases hℓ : 0 < ℓOf x.1
    · simp only [time, hℓ, ↓reduceIte] at ht
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hlt | rfl
      · exact ((hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).2.1 t hlt).1
      · rw [(hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).1]
    · simp only [time, hℓ, ↓reduceIte] at ht
      rcases lt_or_eq_of_le (show t ≤ x.1 + 1 by omega) with hlt | rfl
      · rw [hrun_scan x t (by omega)]
      · rw [hrun_after_scan x]
  have hout (x : ℕ × List (List G)) :
      encSubgroupCollection G (coverSubgroupsAlg a b p q G x) =
        M.output (encSubgroupInput G x) (time x) := by
    rw [M.output_eq_of_not_halted (encSubgroupInput G x) (hpre x)]
    have hfin : M.finish (M.run (encSubgroupInput G x) (time x)) = [] := rfl
    rw [hfin, List.append_nil]
    by_cases hℓ : 0 < ℓOf x.1
    · simp only [time, hℓ, ↓reduceIte, List.range_succ, List.map_append, List.flatten_append,
        List.map_singleton, List.flatten_singleton]
      rw [(hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).2.2,
        (hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).1]
      have hlast : M.emit (((false, false, true), x.1, 2 ^ ℓOf x.1, 0),
          M.read (encSubgroupInput G x) ((false, false, true), x.1, 2 ^ ℓOf x.1, 0)) = [] := rfl
      rw [hlast, List.append_nil, coverSubgroupsAlg_eq]
      simp only [show 0 < coverNumBlocks a b x.1 from hℓ, ↓reduceIte]
      change (((List.range (2 ^ ℓOf x.1)).filter fun mask ↦
        decide (popcountUpTo (ℓOf x.1) mask = sOf x.1)).map
          fun mask ↦ x.2 ++ coordGenLists G x.1 (ℓOf x.1) mask).flatMap
        (MultiTapeTM.frame ∘ encList (encList (encGroup G))) = _
      rw [List.flatMap_map, List.flatMap_def]
      rfl
    · simp only [time, hℓ, ↓reduceIte]
      have hnil : coverSubgroupsAlg a b p q G x = [] := by
        rw [coverSubgroupsAlg_eq]
        simp only [show ¬(0 < coverNumBlocks a b x.1) from hℓ, ↓reduceIte]
      rw [hnil]
      change [] = _
      symm
      rw [List.flatten_eq_nil_iff]
      intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      have ht_le : t ≤ x.1 + 1 := by have := List.mem_range.mp ht; omega
      rcases lt_or_eq_of_le ht_le with hlt | rfl
      · rw [hrun_scan x t (by omega)]; rfl
      · rw [hrun_after_scan x]; rfl
  have hsize : ∃ C, ∀ x, ∀ t ≤ time x,
      (encS (M.run (encSubgroupInput G x) t)).length ≤
        C * (Nat.log2 (encSubgroupInput G x).length + 1) := by
    refine ⟨16 * (a + cardG + 6), fun x t ht ↦ ?_⟩
    set w := encSubgroupInput G x
    have hn_le_w : x.1 ≤ w.length := by
      have : w.length = 2 * x.1 + 1 + (gensBits x).length := by
        dsimp only [w]
        rw [hinp_eq, List.length_append, length_frame, List.length_replicate]
      omega
    have hcnt :
        (M.run w t).2.1 ≤ x.1 ∧
        (M.run w t).2.2.1 ≤ 2 ^ ℓOf x.1 ∧
        (M.run w t).2.2.2 ≤ max w.length (chunkBound x.1) := by
      by_cases hℓ : 0 < ℓOf x.1
      · simp only [time, hℓ, ↓reduceIte] at ht
        rcases lt_or_eq_of_le ht with hlt | rfl
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt2 | rfl
          · obtain ⟨_, h1, h2, h3⟩ := (hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).2.1 t hlt2
            exact ⟨h1, h2, h3⟩
          · rw [(hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).1]
            exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
        · rw [hrun_add, Function.iterate_one, (hprefix_ind x hℓ (2 ^ ℓOf x.1) le_rfl).1]
          have hst : M.step w ((false, false, true), x.1, 2 ^ ℓOf x.1, 0) =
              ((true, false, false), x.1, 2 ^ ℓOf x.1, 0) := by
            simp [QueryMachine.step, M]
          rw [hst]
          exact ⟨le_rfl, le_rfl, Nat.zero_le _⟩
      · simp only [time, hℓ, ↓reduceIte] at ht
        have hℓ0 : ℓOf x.1 = 0 := by omega
        rcases lt_or_eq_of_le ht with hlt | rfl
        · rcases lt_or_eq_of_le (show t ≤ x.1 + 1 by omega) with hlt2 | rfl
          · rw [hrun_scan x t (by omega)]
            dsimp only
            exact ⟨by omega, Nat.zero_le _, Nat.zero_le _⟩
          · rw [hrun_after_scan x]
            exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
        · rw [show x.1 + 2 = (x.1 + 1) + 1 by omega, hrun_add, Function.iterate_one,
            hrun_after_scan x]
          have hst : M.step w ((false, false, true), x.1, 0, 0) =
              ((true, false, false), x.1, 0, 0) := by
            simp [QueryMachine.step, M, hℓ0]
          rw [hst]
          exact ⟨le_rfl, Nat.zero_le _, Nat.zero_le _⟩
    have hlen_nat : ∀ {m N : ℕ}, m ≤ N → (encNat m).length ≤ Nat.log2 N + 1 := by
      intro m N hm
      rw [encNat_apply, Nat.size_eq_bits_len]
      refine Nat.size_le.mpr ?_
      have hlt : N < 2 ^ (Nat.log2 N + 1) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · exact (Nat.log2_lt hN.ne').mp (Nat.lt_succ_self _)
      omega
    have hlog2_eq : Nat.log 2 x.1 ≤ Nat.log2 w.length := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_mono_right hn_le_w
    have hl1 : (encNat (M.run w t).2.1).length ≤ Nat.log2 w.length + 1 :=
      hlen_nat (hcnt.1.trans hn_le_w)
    have hl2 : (encNat (M.run w t).2.2.1).length ≤ a * Nat.log2 w.length + 1 := by
      have hℓ_le : ℓOf x.1 ≤ a * Nat.log2 w.length := by
        dsimp only [ℓOf]
        rw [coverNumBlocks_eq]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left a hlog2_eq)
      have hle : (M.run w t).2.2.1 ≤ 2 ^ (a * Nat.log2 w.length) :=
        hcnt.2.1.trans (Nat.pow_le_pow_right zero_lt_two hℓ_le)
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le_size hle).trans (by
        simpa [encNat_apply, Nat.size_eq_bits_len] using
          length_encNat_two_pow (a * Nat.log2 w.length))
    have hl3 : (encNat (M.run w t).2.2.2).length ≤ (cardG + 3) * (Nat.log2 w.length + 1) := by
      have hcb_le : max w.length (chunkBound x.1) <
          2 ^ ((cardG + 3) * (Nat.log2 w.length + 1)) := by
        have hw_lt : w.length + 1 ≤ 2 ^ (Nat.log2 w.length + 1) := by
          rcases Nat.eq_zero_or_pos w.length with h0 | hpos
          · simp [h0]
          · exact (Nat.log2_lt hpos.ne').mp (Nat.lt_succ_self _)
        have hcb : chunkBound x.1 < 2 ^ ((cardG + 3) * (Nat.log2 w.length + 1)) := by
          have h2 : x.1 + 1 ≤ 2 ^ (Nat.log2 w.length + 1) := by omega
          have h3 : cardG < 2 ^ cardG := Nat.lt_two_pow_self
          have h4 : 2 ^ cardG ≤ 2 ^ (cardG * (Nat.log2 w.length + 1)) :=
            Nat.pow_le_pow_right zero_lt_two (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
          have hmul : chunkBound x.1 <
              2 ^ (Nat.log2 w.length + 1) *
                (2 ^ (cardG * (Nat.log2 w.length + 1)) * 2 ^ (Nat.log2 w.length + 1)) := by
            unfold chunkBound
            calc x.1 * (cardG * (x.1 + 1))
                < (x.1 + 1) * (2 ^ (cardG * (Nat.log2 w.length + 1)) * (x.1 + 1)) := by
                  have hlt1 : cardG * (x.1 + 1) <
                      2 ^ (cardG * (Nat.log2 w.length + 1)) * (x.1 + 1) :=
                    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le h3 h4) (Nat.succ_pos _)
                  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _))
                    (Nat.mul_lt_mul_of_pos_left hlt1 (Nat.succ_pos _))
              _ ≤ 2 ^ (Nat.log2 w.length + 1) *
                    (2 ^ (cardG * (Nat.log2 w.length + 1)) * 2 ^ (Nat.log2 w.length + 1)) :=
                  Nat.mul_le_mul h2 (Nat.mul_le_mul_left _ h2)
          rw [← pow_add, ← pow_add] at hmul
          refine hmul.trans_le (Nat.pow_le_pow_right zero_lt_two ?_)
          have : Nat.log2 w.length + 1 + (cardG * (Nat.log2 w.length + 1) +
              (Nat.log2 w.length + 1)) = (cardG + 2) * (Nat.log2 w.length + 1) := by ring
          rw [this]
          exact Nat.mul_le_mul_right _ (by omega)
        have hw_lt2 : w.length < 2 ^ ((cardG + 3) * (Nat.log2 w.length + 1)) := by
          have : 2 ^ (Nat.log2 w.length + 1) ≤ 2 ^ ((cardG + 3) * (Nat.log2 w.length + 1)) :=
            Nat.pow_le_pow_right zero_lt_two (Nat.le_mul_of_pos_left _ (by omega))
          omega
        exact max_lt hw_lt2 hcb
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (lt_of_le_of_lt hcnt.2.2 hcb_le)
    have hpair : (encS (M.run w t)).length =
        2 * (2 * (encBool (M.run w t).1.1).length + 1 +
          (2 * (encBool (M.run w t).1.2.1).length + 1 + (encBool (M.run w t).1.2.2).length)) + 1 +
        (2 * (encNat (M.run w t).2.1).length + 1 +
          (2 * (encNat (M.run w t).2.2.1).length + 1 + (encNat (M.run w t).2.2.2).length)) := by
      change (MultiTapeTM.frame (MultiTapeTM.frame (encBool _) ++
        (MultiTapeTM.frame (encBool _) ++ encBool _)) ++
        (MultiTapeTM.frame (encNat _) ++
          (MultiTapeTM.frame (encNat _) ++ encNat _))).length = _
      simp only [List.length_append, length_frame]
    have hb1 : (encBool (M.run w t).1.1).length = 1 := rfl
    have hb2 : (encBool (M.run w t).1.2.1).length = 1 := rfl
    have hb3 : (encBool (M.run w t).1.2.2).length = 1 := rfl
    rw [hpair, hb1, hb2, hb3]
    have hlin : 17 + 2 * (Nat.log2 w.length + 1) + 2 * (a * Nat.log2 w.length + 1) +
        (cardG + 3) * (Nat.log2 w.length + 1) ≤
        16 * (a + cardG + 6) * (Nat.log2 w.length + 1) := by
      have h1 : 2 * (a * Nat.log2 w.length + 1) ≤ 2 * (a + 1) * (Nat.log2 w.length + 1) := by
        have hstep : a * Nat.log2 w.length + 1 ≤ (a + 1) * (Nat.log2 w.length + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
        calc 2 * (a * Nat.log2 w.length + 1)
            ≤ 2 * ((a + 1) * (Nat.log2 w.length + 1)) := Nat.mul_le_mul_left 2 hstep
          _ = 2 * (a + 1) * (Nat.log2 w.length + 1) := (Nat.mul_assoc _ _ _).symm
      have h2 : 17 ≤ 17 * (Nat.log2 w.length + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have h3 : (17 + 2 + 2 * (a + 1) + (cardG + 3)) * (Nat.log2 w.length + 1) ≤
          16 * (a + cardG + 6) * (Nat.log2 w.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      linarith
    omega
  exact M.computableInLogSpace hquery hnext hemit hhalted hfinish time hhalt hpre hout hsize

/-- **Lemma `lemma_cover_subgroups` (`Arvind.tex:533-544`)**:
For any fixed finite group `G` with `|G| ≥ 2` and any constant `c > 0`, there is a deterministic
logspace algorithm (and hence a logspace-uniform `FNC^2` circuit family and a deterministic
polynomial-time algorithm) which, given `n` (in unary) and a generator list `gens` for a subgroup
`H ≤ G ^ n` with `δ(H) ≤ n / 2` (for all sufficiently large `n`), outputs generator lists for
`m ≤ n ^ (10 c)` subgroups `H₁, …, H_m ≤ G ^ n` such that `B(H, c log₂ n) ⊆ ⋃ i, H_i` and
`δ(H_i) ≤ 2 n / 3` for each `i`. -/
theorem lemma_cover_subgroups (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) {c : ℝ} (hc : 0 < c) :
    ∃ (alg : ℕ × List (List G) → List (List (List G))),
      ComputableInLogSpace alg (encSubgroupInput G) (encSubgroupCollection G) ∧
      LogSpaceUniformFNC 2 alg (encSubgroupInput G) (encSubgroupCollection G) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ gens : List (List G),
        let H := subgroupOfGens G n gens
        subgroupDim H ≤ (n : ℝ) / 2 →
          let out := alg (n, gens)
          (out.length : ℝ) ≤ (n : ℝ) ^ (10 * c) ∧
          subsetBall (H : Set (Fin n → G)) (c * Real.logb 2 n) ⊆
            ⋃ i : Fin out.length, (subgroupOfGens G n out[i.val] : Set (Fin n → G)) ∧
          ∀ i : Fin out.length, subgroupDim (subgroupOfGens G n out[i.val]) ≤ 2 * (n : ℝ) / 3 := by
  let a := coverSlopeNum c
  let b := coverSlopeDen c
  let p := coverTargetNum c
  let q := coverTargetDen c
  let alg := coverSubgroupsAlg a b p q G
  have hlog : ComputableInLogSpace alg (encSubgroupInput G) (encSubgroupCollection G) :=
    computableInLogSpace_coverSubgroupsAlg a b p q G
  refine ⟨alg, hlog, FL_subset_LogSpaceUniformFNC2 hlog, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_threshold_cover_subgroups_alg hc
  refine ⟨N₀, fun n hn gens hH ↦ ?_⟩
  set H := subgroupOfGens G n gens
  obtain ⟨h2n, hℓ_pos, hs_le_ℓ, hs_ge_cL, hpow2_le, hdim_lt⟩ := hN₀ n hn
  set ℓ := coverNumBlocks a b n
  set s := coverTargetSize p q n
  set masks := (List.range (2 ^ ℓ)).filter fun mask ↦ decide (popcountUpTo ℓ mask = s)
  have hout_eq : alg (n, gens) = masks.map fun mask ↦ gens ++ coordGenLists G n ℓ mask := by
    dsimp only [alg]
    rw [coverSubgroupsAlg_eq]
    simp only [show 0 < ℓ from hℓ_pos, ↓reduceIte, masks, ℓ, s]
  refine ⟨?_, ?_, ?_⟩
  · have hlen_le : (alg (n, gens)).length ≤ 2 ^ ℓ := by
      rw [hout_eq, List.length_map]
      exact (List.length_filter_le _ _).trans (by rw [List.length_range])
    exact (Nat.cast_le.mpr hlen_le).trans hpow2_le
  · intro x hx
    obtain ⟨A, hAF, hxA⟩ := mem_coverSubgroup_of_mem_subsetBall H hℓ_pos hs_le_ℓ hs_ge_cL hx
    have hA_card : A.card = s := (Finset.mem_powersetCard.mp hAF).2
    obtain ⟨mask, hmask_lt, hmask_eq⟩ := exists_mask_eq_finset ℓ A
    have hpop : popcountUpTo ℓ mask = s := by
      rw [popcountUpTo_eq_card_maskSet, hmask_eq, hA_card]
    have hmask_mem : mask ∈ masks := by
      simp [masks, hmask_lt, hpop]
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmask_mem
    have hidx_out : idx < (alg (n, gens)).length := by
      rw [hout_eq, List.length_map]; exact hidx_lt
    refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_out⟩, ?_⟩
    have hout_idx : (alg (n, gens))[idx]'hidx_out = gens ++ coordGenLists G n ℓ mask := by
      simp [hout_eq, hidx_eq]
    rw [SetLike.mem_coe, hout_idx, subgroupOfGens_append,
      subgroupOfGens_coordGenLists G n ℓ mask hℓ_pos, hmask_eq]
    rw [coverSubgroup_eq] at hxA
    exact hxA
  · intro i
    have hlen_out : (alg (n, gens)).length = masks.length := by
      rw [hout_eq, List.length_map]
    have hi_masks : i.val < masks.length := hlen_out ▸ i.isLt
    set mask := masks[i.val]'hi_masks
    have hmask_mem : mask ∈ masks := List.getElem_mem hi_masks
    have hpop : popcountUpTo ℓ mask = s := by
      simpa [masks] using (List.mem_filter.mp hmask_mem).2
    have hA_card : (maskSet ℓ mask).card = s := by
      rw [← popcountUpTo_eq_card_maskSet, hpop]
    have hout_i : (alg (n, gens))[i.val] = gens ++ coordGenLists G n ℓ mask := by
      simp [hout_eq, mask]
    rw [hout_i, subgroupOfGens_append, subgroupOfGens_coordGenLists G n ℓ mask hℓ_pos]
    have : (coordSubgroup G (coverCoordSet n ℓ hℓ_pos (maskSet ℓ mask))).Normal :=
      coordSubgroup_normal _
    have hK_dim : subgroupDim (coordSubgroup G (coverCoordSet n ℓ hℓ_pos (maskSet ℓ mask))) <
        (n : ℝ) / 9 := by
      rw [subgroupDim_coordSubgroup hG]
      have hle : ((coverCoordSet n ℓ hℓ_pos (maskSet ℓ mask)).card : ℝ) ≤
          ((s * (n / ℓ + 1) : ℕ) : ℝ) := by
        have hnat := card_coverCoordSet_le n ℓ hℓ_pos (maskSet ℓ mask)
        rw [hA_card] at hnat
        exact_mod_cast hnat
      exact hle.trans_lt hdim_lt
    have hsup := subgroupDim_sup_normal_le hG H
      (coordSubgroup G (coverCoordSet n ℓ hℓ_pos (maskSet ℓ mask)))
    change subgroupDim (H ⊔ coordSubgroup G (coverCoordSet n ℓ hℓ_pos (maskSet ℓ mask))) ≤
      2 * (n : ℝ) / 3
    linarith

end CoverLogSpace

end Papers.arxiv_0909_5313
