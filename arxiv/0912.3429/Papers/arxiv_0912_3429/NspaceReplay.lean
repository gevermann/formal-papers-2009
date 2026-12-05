module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Montanari, G. Puppis, P. Sala, G.
   Sciavicco, "Decidability of the interval temporal logic ABBar over the natural numbers",
   arXiv:0912.3429, https://arxiv.org/abs/0912.3429. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0912_3429.NspaceSoundness

/-!
# Macro-Step Replay Lemmas for the Exponential-Space `ABB` Machine

This module provides compositional reachability and macro-step replay lemmas for `abbMachine`,
replaying atom bit-guessing, consistency checks, row transitions, terminal checks, `U`-tracker
draining, and loop equality verification.

## Main definitions

* `Papers.arxiv_0912_3429.Reachable`: multi-step nondeterministic reachability for `abbMachine`.

## Main results

* `Papers.arxiv_0912_3429.reach_rowStep`: replays a single `ShadingStep` across Phases 3–9.
* `Papers.arxiv_0912_3429.reach_drain11`: drains Phases 11 and 13 until either `clIdx = numCl`
  or `U` is nonempty.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing

/-- Multi-step nondeterministic reachability between states of `abbMachine`. -/
@[expose]
def Reachable (input : List Bool) (s s' : MState) : Prop :=
  ∃ choices : List Bool, abbMachine.replay input choices s = s'

theorem reachable_refl (input : List Bool) (s : MState) : Reachable input s s :=
  ⟨[], rfl⟩

theorem reachable_trans {input : List Bool} {s₁ s₂ s₃ : MState}
    (h₁ : Reachable input s₁ s₂) (h₂ : Reachable input s₂ s₃) : Reachable input s₁ s₃ := by
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  exact ⟨c₁ ++ c₂, by rw [NondeterministicQueryMachine.replay_append]⟩

theorem reachable_step (input : List Bool) (s : MState) (b : Bool) :
    Reachable input s (abbMachine.step input s b) :=
  ⟨[b], rfl⟩

theorem sizeInv_of_reachable (φ : Formula ℕ) {s s' : MState}
    (hs : SizeInv φ s) (hr : Reachable (encFormula φ) s s') : SizeInv φ s' := by
  obtain ⟨choices, rfl⟩ := hr
  induction choices generalizing s with
  | nil => exact hs
  | cons b bs ih =>
    rw [NondeterministicQueryMachine.replay_cons]
    exact ih (sizeInv_step φ (encFormula φ) hs b)

private theorem mod_two_pow_succ_eq (target k : ℕ) :
    target % 2 ^ k + (if target.testBit k then 2 ^ k else 0) = target % 2 ^ (k + 1) := by
  have htb : target.testBit k = decide ((target / 2 ^ k) % 2 = 1) := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (target / 2 ^ k) with h | h <;> simp [h]
  have hdiv1 := Nat.div_add_mod target (2 ^ k)
  have hdiv2 := Nat.div_add_mod (target / 2 ^ k) 2
  have hlt1 : target % 2 ^ k < 2 ^ k := Nat.mod_lt target (Nat.two_pow_pos k)
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
  have hbit : (if target.testBit k then 2 ^ k else 0) = 2 ^ k * ((target / 2 ^ k) % 2) := by
    rw [htb]
    rcases Nat.mod_two_eq_zero_or_one (target / 2 ^ k) with h | h <;> simp [h]
  rw [hbit]
  have hlt2 : target % 2 ^ k + 2 ^ k * ((target / 2 ^ k) % 2) < 2 ^ (k + 1) := by
    rcases Nat.mod_two_eq_zero_or_one (target / 2 ^ k) with h | h <;> rw [h, hpow] <;> omega
  have heq : target =
      (target % 2 ^ k + 2 ^ k * ((target / 2 ^ k) % 2)) + 2 ^ (k + 1) * (target / 2 ^ k / 2) := by
    calc target = 2 ^ k * (target / 2 ^ k) + target % 2 ^ k := hdiv1.symm
      _ = 2 ^ k * (2 * (target / 2 ^ k / 2) + (target / 2 ^ k) % 2) + target % 2 ^ k := by
          rw [hdiv2]
      _ = (target % 2 ^ k + 2 ^ k * ((target / 2 ^ k) % 2)) +
          2 ^ (k + 1) * (target / 2 ^ k / 2) := by
          rw [hpow]; ring
  conv_rhs => rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]

private theorem list_getD_le_one {l : List ℕ} (hb : ∀ x ∈ l, x ≤ 1) (i : ℕ) : l.getD i 0 ≤ 1 := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hb _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    omega

private theorem bv_getD_eq_of_bvToFinset_eq {φ : Formula ℕ} {l₁ l₂ : List ℕ}
    (hv₁ : bvValid φ l₁) (hv₂ : bvValid φ l₂)
    (hb₁ : ∀ x ∈ l₁, x ≤ 1) (hb₂ : ∀ x ∈ l₂, x ≤ 1)
    (heq : bvToFinset φ l₁ = bvToFinset φ l₂) :
    ∀ i < 2 ^ (compileClosure φ).m, l₁.getD i 0 = l₂.getD i 0 := by
  intro i hi
  have h1 := list_getD_le_one hb₁ i
  have h2 := list_getD_le_one hb₂ i
  have hiff : l₁.getD i 0 ≠ 0 ↔ l₂.getD i 0 ≠ 0 := by
    constructor
    · intro hne
      have hc := hv₁.2 i hi hne
      let F := decodeAtom φ i hc
      have hFenc : encodeAtom φ F = i := encodeAtom_decodeAtom φ i hc
      have hmem : F ∈ bvToFinset φ l₁ := (mem_bvToFinset_iff φ _ _).mpr (hFenc.symm ▸ hne)
      rw [heq, mem_bvToFinset_iff, hFenc] at hmem
      exact hmem
    · intro hne
      have hc := hv₂.2 i hi hne
      let F := decodeAtom φ i hc
      have hFenc : encodeAtom φ F = i := encodeAtom_decodeAtom φ i hc
      have hmem : F ∈ bvToFinset φ l₂ := (mem_bvToFinset_iff φ _ _).mpr (hFenc.symm ▸ hne)
      rw [← heq, mem_bvToFinset_iff, hFenc] at hmem
      exact hmem
  omega

/-! ### Macro-step replay lemmas for `abbMachine` -/

private theorem reach_guess_loop (φ : Formula ℕ) (s : MState) (target : ℕ)
    (mk : ℕ → ℕ → MState) (sEnd : MState)
    (h0 : mk (target % 2 ^ 0) 0 = s)
    (hstep : ∀ k < (compileClosure φ).m,
      abbMachine.step (encFormula φ) (mk (target % 2 ^ k) k) (target.testBit k) =
        mk (target % 2 ^ (k + 1)) (k + 1))
    (hend : abbMachine.step (encFormula φ)
      (mk (target % 2 ^ (compileClosure φ).m) (compileClosure φ).m) false = sEnd) :
    Reachable (encFormula φ) s sEnd := by
  have hloop : ∀ k ≤ (compileClosure φ).m, Reachable (encFormula φ) s (mk (target % 2 ^ k) k) := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; exact reachable_refl _ _
    | succ k ih =>
      intro hk
      refine reachable_trans (ih (by omega)) ?_
      have hst := reachable_step (encFormula φ) (mk (target % 2 ^ k) k) (target.testBit k)
      rwa [hstep k (by omega)] at hst
  refine reachable_trans (hloop _ le_rfl) ?_
  have hst := reachable_step (encFormula φ)
    (mk (target % 2 ^ (compileClosure φ).m) (compileClosure φ).m) false
  rwa [hend] at hst

private theorem reach_check_loop (φ : Formula ℕ) (s : MState) (ph : ℕ) (sEnd : MState)
    (hph : s.ctrl.phase = ph) (hidx : s.ctrl.idx = 0)
    (hstep : ∀ k < (compileClosure φ).m + (compileClosure φ).numCl,
      abbMachine.step (encFormula φ) { s with ctrl := { s.ctrl with phase := ph, idx := k } }
        false = { s with ctrl := { s.ctrl with phase := ph, idx := k + 1 } })
    (hend : abbMachine.step (encFormula φ)
      { s with ctrl := { s.ctrl with
          phase := ph, idx := (compileClosure φ).m + (compileClosure φ).numCl } } false = sEnd) :
    Reachable (encFormula φ) s sEnd := by
  have hloop : ∀ k ≤ (compileClosure φ).m + (compileClosure φ).numCl,
      Reachable (encFormula φ) s { s with ctrl := { s.ctrl with phase := ph, idx := k } } := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : { s with ctrl := { s.ctrl with phase := ph, idx := 0 } } = s := by
        cases s with | mk _ _ ctrl _ _ => cases ctrl; simp_all
      rw [heq]; exact reachable_refl _ _
    | succ k ih =>
      intro hk
      refine reachable_trans (ih (by omega)) ?_
      have hst := reachable_step (encFormula φ)
        { s with ctrl := { s.ctrl with phase := ph, idx := k } } false
      rwa [hstep k (by omega)] at hst
  refine reachable_trans (hloop _ le_rfl) ?_
  have hst := reachable_step (encFormula φ)
    { s with ctrl := { s.ctrl with
        phase := ph, idx := (compileClosure φ).m + (compileClosure φ).numCl } } false
  rwa [hend] at hst

theorem reach_phase1 (φ : Formula ℕ) (s : MState)
    (ht : s.table = compileClosure φ) (hph : s.ctrl.phase = 1)
    (hf : s.ctrl.fNew = 0) (hidx : s.ctrl.idx = 0) (target : ℕ)
    (htlt : target < 2 ^ (compileClosure φ).m) :
    Reachable (encFormula φ) s
      { s with ctrl := { s.ctrl with phase := 2, fNew := target, idx := 0 } } := by
  refine reach_guess_loop φ s target
    (fun acc k => { s with ctrl := { s.ctrl with phase := 1, fNew := acc, idx := k } }) _
    (by cases s with | mk _ _ c _ _ => cases c; simp only [Nat.pow_zero, Nat.mod_one]; simp_all)
    (fun k hk => ?_) ?_
  · have hlt : k < s.table.m := by rw [ht]; exact hk
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_1, stepPhase1_of_lt _ hlt]
    dsimp only; rw [ht, compileClosure_pow2_getD φ (by omega), mod_two_pow_succ_eq]
  · have hnot : ¬(compileClosure φ).m < s.table.m := by rw [ht]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_1, stepPhase1_of_ge _ hnot]
    simp only [Nat.mod_eq_of_lt htlt]

theorem reach_phase2 (φ : Formula ℕ) (s : MState) (F0 : Atom φ)
    (ht : s.table = compileClosure φ) (hph : s.ctrl.phase = 2)
    (hf : s.ctrl.fNew = encodeAtom φ F0) (hidx : s.ctrl.idx = 0)
    (hreqB : F0.req .B = ∅) :
    Reachable (encFormula φ) s
      { s with
        bufs := { s.bufs with S := s.bufs.S.set (encodeAtom φ F0) 1 }
        flags := { s.flags with seenPhi := decide (φ.normNeg ∈ F0.formulas) }
        ctrl := { s.ctrl with phase := 3, idx := 0 } } := by
  have hat : ∀ j < (compileClosure φ).m,
      checkAtomAt (compileClosure φ) (encodeAtom φ F0) j = true :=
    (checkAtomAt_iff φ (encodeAtom φ F0) (encodeAtom_lt φ F0)).mpr (encodeAtom_isAtomCode φ F0)
  have hnb : ∀ c < (compileClosure φ).numCl,
      checkNoReqBAt (compileClosure φ) (encodeAtom φ F0) c = true :=
    (checkNoReqBAt_iff φ F0).mpr hreqB
  refine reach_check_loop φ s 2 _ hph hidx (fun k hk => ?_) ?_
  · rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_2]
    by_cases h1 : k < s.table.m
    · rw [stepPhase2_of_lt_m h1]
      have hchk : checkAtomAt s.table s.ctrl.fNew k = true := by
        rw [ht, hf]; exact hat k (by rw [← ht]; exact h1)
      simp only [hchk, ↓reduceIte]
    · have h2 : k < s.table.m + s.table.numCl := by rw [ht]; exact hk
      rw [stepPhase2_of_lt_sum h1 h2]
      have hchk : checkNoReqBAt s.table s.ctrl.fNew (k - s.table.m) = true := by
        rw [ht, hf]; exact hnb (k - (compileClosure φ).m) (by rw [ht] at h1 h2; omega)
      simp only [hchk, ↓reduceIte]
  · have h1 : ¬(compileClosure φ).m + (compileClosure φ).numCl < s.table.m := by rw [ht]; omega
    have h2 : ¬(compileClosure φ).m + (compileClosure φ).numCl < s.table.m + s.table.numCl := by
      rw [ht]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_2, stepPhase2_of_ge h1 h2]
    simp only [ht, hf, evalSigned_phiSigned_encodeAtom]

private theorem reach_phase4 (φ : Formula ℕ) (s : MState)
    (ht : s.table = compileClosure φ) (hph : s.ctrl.phase = 4)
    (hf : s.ctrl.fNew = 0) (hidx : s.ctrl.idx = 0) (target : ℕ)
    (htlt : target < 2 ^ (compileClosure φ).m) :
    Reachable (encFormula φ) s
      { s with ctrl := { s.ctrl with phase := 5, fNew := target, idx := 0 } } := by
  refine reach_guess_loop φ s target
    (fun acc k => { s with ctrl := { s.ctrl with phase := 4, fNew := acc, idx := k } }) _
    (by cases s with | mk _ _ c _ _ => cases c; simp only [Nat.pow_zero, Nat.mod_one]; simp_all)
    (fun k hk => ?_) ?_
  · have hlt : k < s.table.m := by rw [ht]; exact hk
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_4, stepPhase4_of_lt _ hlt]
    dsimp only; rw [ht, compileClosure_pow2_getD φ (by omega), mod_two_pow_succ_eq]
  · have hnot : ¬(compileClosure φ).m < s.table.m := by rw [ht]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_4, stepPhase4_of_ge _ hnot]
    simp only [Nat.mod_eq_of_lt htlt]

private theorem reach_phase5 (φ : Formula ℕ) (s : MState) (fNewA : Atom φ)
    (ht : s.table = compileClosure φ) (hph : s.ctrl.phase = 5)
    (hf : s.ctrl.fNew = encodeAtom φ fNewA) (hidx : s.ctrl.idx = 0)
    (hreqB : fNewA.req .B = ∅) :
    Reachable (encFormula φ) s
      { s with ctrl := { s.ctrl with phase := 6, curAtom := 0, idx := 0 } } := by
  have hat : ∀ j < (compileClosure φ).m,
      checkAtomAt (compileClosure φ) (encodeAtom φ fNewA) j = true :=
    (checkAtomAt_iff φ (encodeAtom φ fNewA) (encodeAtom_lt φ fNewA)).mpr
      (encodeAtom_isAtomCode φ fNewA)
  have hnb : ∀ c < (compileClosure φ).numCl,
      checkNoReqBAt (compileClosure φ) (encodeAtom φ fNewA) c = true :=
    (checkNoReqBAt_iff φ fNewA).mpr hreqB
  refine reach_check_loop φ s 5 _ hph hidx (fun k hk => ?_) ?_
  · rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_5]
    by_cases h1 : k < s.table.m
    · rw [stepPhase5_of_lt_m h1]
      have hchk : checkAtomAt s.table s.ctrl.fNew k = true := by
        rw [ht, hf]; exact hat k (by rw [← ht]; exact h1)
      simp only [hchk, ↓reduceIte]
    · have h2 : k < s.table.m + s.table.numCl := by rw [ht]; exact hk
      rw [stepPhase5_of_lt_sum h1 h2]
      have hchk : checkNoReqBAt s.table s.ctrl.fNew (k - s.table.m) = true := by
        rw [ht, hf]; exact hnb (k - (compileClosure φ).m) (by rw [ht] at h1 h2; omega)
      simp only [hchk, ↓reduceIte]
  · have h1 : ¬(compileClosure φ).m + (compileClosure φ).numCl < s.table.m := by rw [ht]; omega
    have h2 : ¬(compileClosure φ).m + (compileClosure φ).numCl < s.table.m + s.table.numCl := by
      rw [ht]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_5, stepPhase5_of_ge h1 h2]

private theorem reach_phase6 (φ : Formula ℕ) (s : MState) (fNewA : Atom φ)
    (ht : s.table = compileClosure φ) (hna : s.numAtoms = 2 ^ (compileClosure φ).m)
    (hph : s.ctrl.phase = 6) (hcur : s.ctrl.curAtom = 0)
    (hf : s.ctrl.fNew = encodeAtom φ fNewA)
    (hSnl : s.bufs.Snext.length = s.numAtoms) (hUnl : s.bufs.Unext.length = s.numAtoms) :
    ∃ s', Reachable (encFormula φ) s s' ∧
      s'.table = s.table ∧ s'.numAtoms = s.numAtoms ∧
      s'.ctrl = { s.ctrl with phase := 7, curAtom := 0 } ∧
      s'.flags = { s.flags with
        seenPhi := s.flags.seenPhi || decide (φ.normNeg ∈ fNewA.formulas) } ∧
      s'.bufs.S = s.bufs.S ∧ s'.bufs.S0 = s.bufs.S0 ∧ s'.bufs.U = s.bufs.U ∧
      bvValid φ s'.bufs.Snext ∧ bvToFinset φ s'.bufs.Snext = {fNewA} ∧
      bvValid φ s'.bufs.Unext ∧ bvToFinset φ s'.bufs.Unext = ∅ := by
  have hloop : ∀ k ≤ s.numAtoms, ∃ s', Reachable (encFormula φ) s s' ∧
      s'.table = s.table ∧ s'.numAtoms = s.numAtoms ∧
      s'.ctrl = { s.ctrl with phase := 6, curAtom := k } ∧
      s'.flags = s.flags ∧
      s'.bufs.S = s.bufs.S ∧ s'.bufs.S0 = s.bufs.S0 ∧ s'.bufs.U = s.bufs.U ∧
      s'.bufs.Snext.length = s.numAtoms ∧ s'.bufs.Unext.length = s.numAtoms ∧
      (∀ i < k, s'.bufs.Snext.getD i 0 = 0 ∧ s'.bufs.Unext.getD i 0 = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s, reachable_refl _ _, rfl, rfl, ?_, rfl, rfl, rfl, rfl, hSnl, hUnl,
        fun _ h => by omega⟩
      cases s with | mk tab na ctrl fl bufs => cases ctrl; simp_all
    | succ k ih =>
      intro hk
      obtain ⟨s₁, hr₁, ht₁, hna₁, hctrl₁, hfl₁, hS₁, hS0₁, hU₁, hSnl₁, hUnl₁, hz₁⟩ :=
        ih (by omega)
      have hstep := reachable_step (encFormula φ) s₁ false
      have hph₁ : s₁.ctrl.phase = 6 := by rw [hctrl₁]
      have hcur₁ : s₁.ctrl.curAtom = k := by rw [hctrl₁]
      have hlt₁ : s₁.ctrl.curAtom < s₁.numAtoms := by omega
      have hstep_eq : abbMachine.step (encFormula φ) s₁ false = stepPhase6 s₁ := by
        rw [abbMachine_step_of_lt14 _ _ _ (by omega), hph₁, abbStepByPhase_6]
      rw [hstep_eq, stepPhase6_of_lt hlt₁] at hstep
      refine ⟨_, reachable_trans hr₁ hstep, ht₁, hna₁, by rw [hctrl₁], hfl₁, hS₁, hS0₁, hU₁,
        by rw [List.length_set]; exact hSnl₁, by rw [List.length_set]; exact hUnl₁, ?_⟩
      intro i hi
      by_cases hieq : i = k
      · subst hieq
        rw [hcur₁]
        exact ⟨list_getD_set_eq _ (by omega) 0 0, list_getD_set_eq _ (by omega) 0 0⟩
      · rw [hcur₁, list_getD_set_ne _ (Ne.symm hieq), list_getD_set_ne _ (Ne.symm hieq)]
        exact hz₁ i (by omega)
  obtain ⟨s₁, hr₁, ht₁, hna₁, hctrl₁, hfl₁, hS₁, hS0₁, hU₁, hSnl₁, hUnl₁, hz₁⟩ := hloop _ le_rfl
  have hph₁ : s₁.ctrl.phase = 6 := by rw [hctrl₁]
  have hcur₁ : s₁.ctrl.curAtom = s.numAtoms := by rw [hctrl₁]
  have hf₁ : s₁.ctrl.fNew = encodeAtom φ fNewA := by rw [hctrl₁]; exact hf
  have hnot : ¬s₁.ctrl.curAtom < s₁.numAtoms := by omega
  have hstep := reachable_step (encFormula φ) s₁ false
  have hstep_eq : abbMachine.step (encFormula φ) s₁ false = stepPhase6 s₁ := by
    rw [abbMachine_step_of_lt14 _ _ _ (by omega), hph₁, abbStepByPhase_6]
  rw [hstep_eq, stepPhase6_of_ge hnot] at hstep
  have hSn0 : ∀ i < 2 ^ (compileClosure φ).m, s₁.bufs.Snext.getD i 0 = 0 :=
    fun i hi => (hz₁ i (by omega)).1
  have hUn0 : ∀ i < 2 ^ (compileClosure φ).m, s₁.bufs.Unext.getD i 0 = 0 :=
    fun i hi => (hz₁ i (by omega)).2
  have hSnv0 : bvValid φ s₁.bufs.Snext := bvValid_of_all_zero φ (by omega) hSn0
  have hUnv : bvValid φ s₁.bufs.Unext := bvValid_of_all_zero φ (by omega) hUn0
  refine ⟨_, reachable_trans hr₁ hstep, ht₁, hna₁, by rw [hctrl₁],
    by simp only [hfl₁, ht₁, ht, hf₁, evalSigned_phiSigned_encodeAtom], hS₁, hS0₁, hU₁,
    by rw [hf₁]; exact bvValid_set_one φ hSnv0 fNewA, ?_, hUnv, bvToFinset_of_all_zero φ hUn0⟩
  rw [hf₁, bvToFinset_set_one φ (by omega), bvToFinset_of_all_zero φ hSn0]; rfl

private theorem reach_phase8 (φ : Formula ℕ) (s : MState)
    (ht : s.table = compileClosure φ) (hph : s.ctrl.phase = 8)
    (hf : s.ctrl.fNext = 0) (hidx : s.ctrl.idx = 0) (target : ℕ)
    (htlt : target < 2 ^ (compileClosure φ).m) :
    Reachable (encFormula φ) s
      { s with ctrl := { s.ctrl with phase := 9, fNext := target, idx := 0 } } := by
  refine reach_guess_loop φ s target
    (fun acc k => { s with ctrl := { s.ctrl with phase := 8, fNext := acc, idx := k } }) _
    (by cases s with | mk _ _ c _ _ => cases c; simp only [Nat.pow_zero, Nat.mod_one]; simp_all)
    (fun k hk => ?_) ?_
  · have hlt : k < s.table.m := by rw [ht]; exact hk
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_8, stepPhase8_of_lt _ hlt]
    dsimp only; rw [ht, compileClosure_pow2_getD φ (by omega), mod_two_pow_succ_eq]
  · have hnot : ¬(compileClosure φ).m < s.table.m := by rw [ht]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_8, stepPhase8_of_ge _ hnot]
    simp only [Nat.mod_eq_of_lt htlt]

private theorem reach_phase9 (φ : Formula ℕ) (s : MState) (F G N : Atom φ)
    (ht : s.table = compileClosure φ) (hph : s.ctrl.phase = 9)
    (hcur : s.ctrl.curAtom = encodeAtom φ F) (hfx : s.ctrl.fNext = encodeAtom φ G)
    (hfn : s.ctrl.fNew = encodeAtom φ N) (hidx : s.ctrl.idx = 0)
    (hpair : Atom.DepB G F ∧ Atom.DepA F N ∧
      G.req .B ⊆ F.obs ∪ F.req .B ∧ F.req .BBar ⊆ G.obs ∪ G.req .BBar) :
    Reachable (encFormula φ) s
      (let keepU :=
        s.flags.inLoop && decide (s.ctrl.clIdx < (compileClosure φ).numCl) &&
          decide (s.bufs.U.getD (encodeAtom φ F) 0 ≠ 0) &&
          !(compileClosure φ).evalSigned (encodeAtom φ G)
            ((compileClosure φ).obsSigned.getD s.ctrl.clIdx 0)
       { s with
         bufs :=
           { s.bufs with
             Snext := s.bufs.Snext.set (encodeAtom φ G) 1
             Unext := if keepU then s.bufs.Unext.set (encodeAtom φ G) 1 else s.bufs.Unext }
         flags := { s.flags with
           seenPhi := s.flags.seenPhi || decide (φ.normNeg ∈ G.formulas) }
         ctrl := { s.ctrl with phase := 7, curAtom := encodeAtom φ F + 1, idx := 0 } }) := by
  have hat : ∀ j < (compileClosure φ).m,
      checkAtomAt (compileClosure φ) (encodeAtom φ G) j = true :=
    (checkAtomAt_iff φ (encodeAtom φ G) (encodeAtom_lt φ G)).mpr (encodeAtom_isAtomCode φ G)
  have hpr : ∀ c < (compileClosure φ).numCl,
      checkPairAt (compileClosure φ) (encodeAtom φ F) (encodeAtom φ G) (encodeAtom φ N) c = true :=
    (checkPairAt_iff φ F G N).mpr hpair
  refine reach_check_loop φ s 9 _ hph hidx (fun k hk => ?_) ?_
  · rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_9]
    by_cases h1 : k < s.table.m
    · rw [stepPhase9_of_lt_m h1]
      have hchk : checkAtomAt s.table s.ctrl.fNext k = true := by
        rw [ht, hfx]; exact hat k (by rw [← ht]; exact h1)
      simp only [hchk, ↓reduceIte]
    · have h2 : k < s.table.m + s.table.numCl := by rw [ht]; exact hk
      rw [stepPhase9_of_lt_sum h1 h2]
      have hchk : checkPairAt s.table s.ctrl.curAtom s.ctrl.fNext s.ctrl.fNew (k - s.table.m) =
          true := by
        rw [ht, hcur, hfx, hfn]; exact hpr (k - (compileClosure φ).m) (by rw [ht] at h1 h2; omega)
      simp only [hchk, ↓reduceIte]
  · have h1 : ¬(compileClosure φ).m + (compileClosure φ).numCl < s.table.m := by rw [ht]; omega
    have h2 : ¬(compileClosure φ).m + (compileClosure φ).numCl < s.table.m + s.table.numCl := by
      rw [ht]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp; omega), abbStepByPhase_9, stepPhase9_of_ge h1 h2]
    simp only [ht, hcur, hfx, evalSigned_phiSigned_encodeAtom]

/-- Replay one full shading step from Phase 3 (choosing `false` to advance a row) through Phases
4, 5, 6, 7, 8, 9, landing in Phase 13 (if `inLoop ∧ clIdx < numCl`) or Phase 3. -/
theorem reach_rowStep (φ : Formula ℕ) (s : MState)
    (S S' : Finset (Atom φ)) (fNewA : Atom φ) (g : Atom φ → Atom φ)
    (hs : SizeInv φ s) (hph : s.ctrl.phase = 3)
    (hSv : bvValid φ s.bufs.S) (hSeq : bvToFinset φ s.bufs.S = S)
    (hstep : ShadingStep S S' fNewA g) :
    ∃ s', Reachable (encFormula φ) s s' ∧
      SizeInv φ s' ∧
      s'.ctrl.phase = (if s.flags.inLoop && decide (s.ctrl.clIdx < (compileClosure φ).numCl)
        then 13 else 3) ∧
      s'.ctrl.curAtom = 0 ∧
      s'.ctrl.clIdx = s.ctrl.clIdx ∧
      s'.flags.mode = s.flags.mode ∧
      s'.flags.inLoop = s.flags.inLoop ∧
      s'.flags.tookLoopStep = (s.flags.tookLoopStep || s.flags.inLoop) ∧
      (s.flags.seenPhi = true → s'.flags.seenPhi = true) ∧
      ((∃ H ∈ S', φ.normNeg ∈ H.formulas) → s'.flags.seenPhi = true) ∧
      s'.bufs.S0 = s.bufs.S0 ∧
      bvValid φ s'.bufs.S ∧ bvToFinset φ s'.bufs.S = S' ∧
      bvValid φ s'.bufs.U ∧
      (s.flags.inLoop = true → s.ctrl.clIdx < (compileClosure φ).numCl →
        ∀ H ∈ bvToFinset φ s'.bufs.U,
          ∃ F ∈ S, F ∈ bvToFinset φ s.bufs.U ∧ g F = H ∧
            clFormula φ s.ctrl.clIdx ∉ H.obs) := by
  have ht : s.table = compileClosure φ := hs.1
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hs.2.1, htm]
  rcases (shadingStep_iff.mp hstep) with ⟨hreqB, hS'eq, hloc⟩
  -- Phase 3 choosing `false` -> Phase 4
  set s4 : MState := { s with ctrl := { s.ctrl with phase := 4, fNew := 0, idx := 0 } }
  have hr34 : Reachable (encFormula φ) s s4 := by
    have hst := reachable_step (encFormula φ) s false
    have heq : abbMachine.step (encFormula φ) s false = s4 := by
      rw [abbMachine_step_of_lt14 _ _ _ (by omega), hph, abbStepByPhase_3, stepPhase3_false]
    rwa [heq] at hst
  -- Phase 4 -> Phase 5 -> Phase 6 -> Phase 7
  have hr45 := reach_phase4 φ s4 ht rfl rfl rfl (encodeAtom φ fNewA) (encodeAtom_lt φ fNewA)
  set s5 : MState :=
    { s4 with ctrl := { s4.ctrl with phase := 5, fNew := encodeAtom φ fNewA, idx := 0 } }
  have hr56 := reach_phase5 φ s5 fNewA ht rfl rfl rfl hreqB
  set s6 : MState := { s5 with ctrl := { s5.ctrl with phase := 6, curAtom := 0, idx := 0 } }
  have hs6 := sizeInv_of_reachable φ hs (reachable_trans hr34 (reachable_trans hr45 hr56))
  obtain ⟨s7, hr67, ht7, hna7, hctrl7, hfl7, hS7, hS07, hU7, hSnv7, hSnEq7, hUnv7, hUnEq7⟩ :=
    reach_phase6 φ s6 fNewA ht hna rfl rfl rfl hs6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      hs6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- Phase 7 scan loop over `k = 0 .. numAtoms`
  have hscan : ∀ k ≤ s.numAtoms, ∃ sk, Reachable (encFormula φ) s7 sk ∧
      sk.table = compileClosure φ ∧ sk.numAtoms = 2 ^ (compileClosure φ).m ∧
      sk.ctrl.phase = 7 ∧ sk.ctrl.curAtom = k ∧
      sk.ctrl.fNew = encodeAtom φ fNewA ∧ sk.ctrl.clIdx = s.ctrl.clIdx ∧
      sk.flags.mode = s.flags.mode ∧ sk.flags.inLoop = s.flags.inLoop ∧
      sk.flags.tookLoopStep = s.flags.tookLoopStep ∧
      (s.flags.seenPhi = true → sk.flags.seenPhi = true) ∧
      (φ.normNeg ∈ fNewA.formulas → sk.flags.seenPhi = true) ∧
      (∀ F ∈ S, encodeAtom φ F < k → φ.normNeg ∈ (g F).formulas → sk.flags.seenPhi = true) ∧
      sk.bufs.S = s.bufs.S ∧ sk.bufs.S0 = s.bufs.S0 ∧ sk.bufs.U = s.bufs.U ∧
      bvValid φ sk.bufs.Snext ∧
      bvToFinset φ sk.bufs.Snext = insert fNewA ((S.filter fun F => encodeAtom φ F < k).image g) ∧
      bvValid φ sk.bufs.Unext ∧
      (s.flags.inLoop = true → s.ctrl.clIdx < (compileClosure φ).numCl →
        ∀ H ∈ bvToFinset φ sk.bufs.Unext,
          ∃ F ∈ S, F ∈ bvToFinset φ s.bufs.U ∧ g F = H ∧
            clFormula φ s.ctrl.clIdx ∉ H.obs) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s7, reachable_refl _ _, ht7.trans ht, hna7.trans hna, by rw [hctrl7], by rw [hctrl7],
        by rw [hctrl7], by rw [hctrl7], by rw [hfl7], by rw [hfl7], by rw [hfl7],
        fun h => by rw [hfl7]; dsimp only; rw [h]; rfl,
        fun h => by rw [hfl7]; simp [h],
        fun _ _ h => by omega, hS7, hS07, hU7, hSnv7, ?_, hUnv7,
        fun _ _ H hH => by rw [hUnEq7] at hH; simp at hH⟩
      rw [hSnEq7]
      have hfilt : S.filter (fun F => encodeAtom φ F < 0) = ∅ := by ext F; simp
      rw [hfilt]; simp
    | succ k ih =>
      intro hk
      obtain ⟨sk, hrk, htk, hnak, hphk, hcurk, hfnk, hclk, hmk, hink, htkk,
        hseenk, hseenF, hseenG, hSk, hS0k, hUk, hSnvk, hSnEqk, hUnvk, hUnk⟩ := ih (by omega)
      by_cases hz : s.bufs.S.getD k 0 = 0
      · have hst := reachable_step (encFormula φ) sk false
        have hstep_eq : abbMachine.step (encFormula φ) sk false =
            { sk with ctrl := { sk.ctrl with curAtom := k + 1 } } := by
          rw [abbMachine_step_of_lt14 _ _ _ (by omega), hphk, abbStepByPhase_7]
          dsimp only
          rw [stepPhase7_of_lt_zero (by omega) (by rw [hcurk, hSk]; exact hz), hcurk]
        rw [hstep_eq] at hst
        have hfilt_eq : S.filter (fun F => encodeAtom φ F < k + 1) =
            S.filter (fun F => encodeAtom φ F < k) := by
          ext F; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hF, hlt⟩ => ⟨hF, ?_⟩, fun ⟨hF, hlt⟩ => ⟨hF, by omega⟩⟩
          have hne : encodeAtom φ F ≠ k := fun h =>
            ((mem_bvToFinset_iff φ _ _).mp (hSeq.symm ▸ hF)) (h.symm ▸ hz)
          omega
        refine ⟨_, reachable_trans hrk hst, htk, hnak, hphk, rfl, hfnk, hclk, hmk, hink, htkk,
          hseenk, hseenF, fun F hF hlt hphi => ?_, hSk, hS0k, hUk, hSnvk,
          by rw [hfilt_eq]; exact hSnEqk, hUnvk, hUnk⟩
        have hF' : F ∈ S.filter (fun F => encodeAtom φ F < k) := by
          rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hF, hlt⟩
        exact hseenG F hF (Finset.mem_filter.mp hF').2 hphi
      · -- `k ∈ S`: Phase 7 -> 8 -> 9 -> 7 (`k + 1`)
        have hcK : (compileClosure φ).isAtomCode k := hSv.2 k (by omega) hz
        let F := decodeAtom φ k hcK
        have hFenc : encodeAtom φ F = k := encodeAtom_decodeAtom φ k hcK
        have hFmem : F ∈ S := by rw [← hSeq, mem_bvToFinset_iff, hFenc]; exact hz
        have hstep78 := reachable_step (encFormula φ) sk false
        set sk8 : MState := { sk with ctrl := { sk.ctrl with phase := 8, fNext := 0, idx := 0 } }
        have heq78 : abbMachine.step (encFormula φ) sk false = sk8 := by
          rw [abbMachine_step_of_lt14 _ _ _ (by omega), hphk, abbStepByPhase_7]
          dsimp only
          rw [stepPhase7_of_lt_nonzero (by omega) (by rw [hcurk, hSk]; exact hz)]
        rw [heq78] at hstep78
        have hr89 := reach_phase8 φ sk8 htk rfl rfl rfl (encodeAtom φ (g F)) (encodeAtom_lt φ (g F))
        set sk9 : MState :=
          { sk8 with ctrl := { sk8.ctrl with phase := 9, fNext := encodeAtom φ (g F), idx := 0 } }
        have hr97 := reach_phase9 φ sk9 F (g F) fNewA htk rfl
          (by dsimp [sk9, sk8]; rw [hcurk, hFenc]) rfl (by dsimp [sk9, sk8]; exact hfnk) rfl
          (hloc F hFmem)
        refine ⟨_, reachable_trans hrk (reachable_trans hstep78 (reachable_trans hr89 hr97)),
          htk, hnak, rfl, by simp [hFenc], hfnk, hclk, hmk, hink, htkk,
          fun h => by dsimp only [sk9, sk8]; simp [hseenk h],
          fun h => by dsimp only [sk9, sk8]; simp [hseenF h],
          fun F' hF' hlt' hphi' => ?_, hSk, hS0k, hUk, ?_, ?_, ?_, ?_⟩
        · dsimp only [sk9, sk8]
          by_cases hEq : F' = F
          · subst hEq; simp [hphi']
          · have hlt'' : encodeAtom φ F' < k := by
              have hne : encodeAtom φ F' ≠ k :=
                fun h => hEq (encodeAtom_injective φ (h.trans hFenc.symm))
              omega
            simp [hseenG F' hF' hlt'' hphi']
        · exact bvValid_set_one φ hSnvk (g F)
        · dsimp only [sk9, sk8]
          rw [bvToFinset_set_one φ hSnvk.1, hSnEqk]
          ext X
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro (rfl | rfl | ⟨F', ⟨hF', hlt'⟩, rfl⟩)
            · exact Or.inr ⟨F, ⟨hFmem, by rw [hFenc]; omega⟩, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨F', ⟨hF', by omega⟩, rfl⟩
          · rintro (rfl | ⟨F', ⟨hF', hlt'⟩, rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · by_cases hEq : F' = F
              · subst hEq; exact Or.inl rfl
              · have hlt'' : encodeAtom φ F' < k := by
                  have hne : encodeAtom φ F' ≠ k :=
                    fun h => hEq (encodeAtom_injective φ (h.trans hFenc.symm))
                  omega
                exact Or.inr (Or.inr ⟨F', ⟨hF', hlt''⟩, rfl⟩)
        · dsimp only [sk9, sk8]
          split_ifs
          · exact bvValid_set_one φ hUnvk (g F)
          · exact hUnvk
        · intro hin hcl H hH
          dsimp only [sk9, sk8] at hH
          split_ifs at hH with hkeep
          · rw [bvToFinset_set_one φ hUnvk.1, Finset.mem_insert] at hH
            rcases hH with rfl | hH'
            · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hUk, hclk,
                evalSigned_obsSigned_encodeAtom φ (g F) hcl, decide_eq_false_iff_not] at hkeep
              exact ⟨F, hFmem, (mem_bvToFinset_iff φ _ _).mpr hkeep.1.2, rfl, hkeep.2⟩
            · exact hUnk hin hcl H hH'
          · exact hUnk hin hcl H hH
  -- Finish Phase 7 (`curAtom = numAtoms`)
  obtain ⟨sf, hrf, htf, hnaf, hphf, hcurf, hfnf, hclf, hmf, hinf, htkf,
    hseenf, hseenFf, hseenGf, hSf, hS0f, hUf, hSnvf, hSnEqf, hUnvf, hUnf⟩ := hscan _ le_rfl
  have hstepEnd := reachable_step (encFormula φ) sf false
  have hnot : ¬sf.ctrl.curAtom < sf.numAtoms := by omega
  have heqEnd : abbMachine.step (encFormula φ) sf false = stepPhase7 sf := by
    rw [abbMachine_step_of_lt14 _ _ _ (by omega), hphf, abbStepByPhase_7]
  rw [heqEnd, stepPhase7_of_ge hnot] at hstepEnd
  have hreach_all := reachable_trans hr34
    (reachable_trans hr45
      (reachable_trans hr56 (reachable_trans hr67 (reachable_trans hrf hstepEnd))))
  have hfilt_all : S.filter (fun F => encodeAtom φ F < s.numAtoms) = S :=
    Finset.filter_true_of_mem fun F _ => by have := encodeAtom_lt φ F; omega
  have hSn_eq_S' : bvToFinset φ sf.bufs.Snext = S' := by
    rw [hSnEqf, hfilt_all, hS'eq]
  refine ⟨_, hreach_all, sizeInv_of_reachable φ hs hreach_all,
    by simp [hinf, hclf, htf], rfl, hclf, hmf, hinf, by simp [htkf, hinf],
    hseenf, ?_, hS0f, hSnvf, hSn_eq_S', hUnvf, hUnf⟩
  rintro ⟨H, hH, hphi⟩
  rw [hS'eq, Finset.mem_insert, Finset.mem_image] at hH
  rcases hH with rfl | ⟨F, hF, rfl⟩
  · exact hseenFf hphi
  · exact hseenGf F hF (by have := encodeAtom_lt φ F; omega) hphi

theorem reach_phase10 (φ : Formula ℕ) (s : MState)
    (hs : SizeInv φ s) (hph : s.ctrl.phase = 10)
    (hcur : s.ctrl.curAtom = 0) (hidx : s.ctrl.idx = 0)
    (hSv : bvValid φ s.bufs.S)
    (hterm : ∀ F ∈ bvToFinset φ s.bufs.S, F.req .A = ∅ ∧ F.req .BBar = ∅) :
    ∃ s', Reachable (encFormula φ) s s' ∧ s'.ctrl.phase = 15 := by
  have ht : s.table = compileClosure φ := hs.1
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hs.2.1, htm]
  have hloop : ∀ k ≤ s.numAtoms,
      Reachable (encFormula φ) s
        { s with ctrl := { s.ctrl with phase := 10, curAtom := k, idx := 0 } } := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : { s with ctrl := { s.ctrl with phase := 10, curAtom := 0, idx := 0 } } = s := by
        cases s with | mk tab na ctrl fl bufs => cases ctrl; simp_all
      rw [heq]; exact reachable_refl _ _
    | succ k ih =>
      intro hk
      refine reachable_trans (ih (by omega)) ?_
      set sk : MState := { s with ctrl := { s.ctrl with phase := 10, curAtom := k, idx := 0 } }
      by_cases hz : s.bufs.S.getD k 0 = 0
      · have hst := reachable_step (encFormula φ) sk false
        have heq : abbMachine.step (encFormula φ) sk false =
            { s with ctrl := { s.ctrl with phase := 10, curAtom := k + 1, idx := 0 } } := by
          have hlt : sk.ctrl.curAtom < sk.numAtoms := by dsimp [sk]; omega
          rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sk]; omega),
            show sk.ctrl.phase = 10 from rfl, abbStepByPhase_10, stepPhase10_of_lt_zero hlt hz]
        rwa [heq] at hst
      · have hcK : (compileClosure φ).isAtomCode k := hSv.2 k (by omega) hz
        let F := decodeAtom φ k hcK
        have hFenc : encodeAtom φ F = k := encodeAtom_decodeAtom φ k hcK
        have hFmem : F ∈ bvToFinset φ s.bufs.S := (mem_bvToFinset_iff φ _ _).mpr (hFenc.symm ▸ hz)
        have hchkAll : ∀ c < (compileClosure φ).numCl,
            checkTerminalAt (compileClosure φ) k c = true := by
          rw [← hFenc]; exact (checkTerminalAt_iff φ F).mpr (hterm F hFmem)
        have hinner : ∀ c ≤ (compileClosure φ).numCl,
            Reachable (encFormula φ) sk
              { s with ctrl := { s.ctrl with phase := 10, curAtom := k, idx := c } } := by
          intro c
          induction c with
          | zero => intro _; exact reachable_refl _ _
          | succ c ihc =>
            intro hc
            refine reachable_trans (ihc (by omega)) ?_
            set sc : MState :=
              { s with ctrl := { s.ctrl with phase := 10, curAtom := k, idx := c } }
            have hst := reachable_step (encFormula φ) sc false
            have heq : abbMachine.step (encFormula φ) sc false =
                { s with ctrl := { s.ctrl with phase := 10, curAtom := k, idx := c + 1 } } := by
              have hlt1 : sc.ctrl.curAtom < sc.numAtoms := by dsimp [sc]; omega
              have hlt2 : sc.ctrl.idx < sc.table.numCl := by dsimp [sc]; rw [ht]; omega
              have hchk : checkTerminalAt sc.table sc.ctrl.curAtom sc.ctrl.idx = true := by
                dsimp [sc]; rw [ht]; exact hchkAll c (by omega)
              rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sc]; omega),
                show sc.ctrl.phase = 10 from rfl, abbStepByPhase_10,
                stepPhase10_of_lt_nonzero_lt hlt1 hz hlt2]
              simp only [hchk, ↓reduceIte, sc]
            rwa [heq] at hst
        refine reachable_trans (hinner _ le_rfl) ?_
        set send : MState :=
          { s with ctrl := { s.ctrl with
              phase := 10
              curAtom := k
              idx := (compileClosure φ).numCl } }
        have hst := reachable_step (encFormula φ) send false
        have heq : abbMachine.step (encFormula φ) send false =
            { s with ctrl := { s.ctrl with phase := 10, curAtom := k + 1, idx := 0 } } := by
          have hlt1 : send.ctrl.curAtom < send.numAtoms := by dsimp [send]; omega
          have hnot : ¬send.ctrl.idx < send.table.numCl := by dsimp [send]; rw [ht]; omega
          rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [send]; omega),
            show send.ctrl.phase = 10 from rfl, abbStepByPhase_10,
            stepPhase10_of_lt_nonzero_ge hlt1 hz hnot]
        rwa [heq] at hst
  set sf : MState :=
    { s with ctrl := { s.ctrl with phase := 10, curAtom := s.numAtoms, idx := 0 } }
  have hst := reachable_step (encFormula φ) sf false
  have heq : abbMachine.step (encFormula φ) sf false = acceptState sf := by
    have hnot : ¬sf.ctrl.curAtom < sf.numAtoms := by dsimp [sf]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sf]; omega),
      show sf.ctrl.phase = 10 from rfl, abbStepByPhase_10, stepPhase10_of_ge hnot]
  rw [heq] at hst
  exact ⟨acceptState sf, reachable_trans (hloop _ le_rfl) hst, acceptState_ctrl_phase sf⟩

theorem reach_phase12 (φ : Formula ℕ) (s : MState)
    (hs : SizeInv φ s) (hph : s.ctrl.phase = 12) (hcur : s.ctrl.curAtom = 0)
    (hSv : bvValid φ s.bufs.S) (hS0v : bvValid φ s.bufs.S0)
    (heqS : bvToFinset φ s.bufs.S = bvToFinset φ s.bufs.S0) :
    ∃ s', Reachable (encFormula φ) s s' ∧ s'.ctrl.phase = 15 := by
  have ht : s.table = compileClosure φ := hs.1
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hs.2.1, htm]
  have hgetEq := bv_getD_eq_of_bvToFinset_eq hSv hS0v
    hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 heqS
  have hloop : ∀ k ≤ s.numAtoms,
      Reachable (encFormula φ) s
        { s with ctrl := { s.ctrl with phase := 12, curAtom := k } } := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : { s with ctrl := { s.ctrl with phase := 12, curAtom := 0 } } = s := by
        cases s with | mk tab na ctrl fl bufs => cases ctrl; simp_all
      rw [heq]; exact reachable_refl _ _
    | succ k ih =>
      intro hk
      refine reachable_trans (ih (by omega)) ?_
      set sk : MState := { s with ctrl := { s.ctrl with phase := 12, curAtom := k } }
      have hst := reachable_step (encFormula φ) sk false
      have heq : abbMachine.step (encFormula φ) sk false =
          { s with ctrl := { s.ctrl with phase := 12, curAtom := k + 1 } } := by
        have hlt : sk.ctrl.curAtom < sk.numAtoms := by dsimp [sk]; omega
        have heqk : sk.bufs.S.getD sk.ctrl.curAtom 0 = sk.bufs.S0.getD sk.ctrl.curAtom 0 :=
          hgetEq k (by omega)
        rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sk]; omega),
          show sk.ctrl.phase = 12 from rfl, abbStepByPhase_12, stepPhase12_of_lt hlt]
        simp only [heqk, ↓reduceIte, sk]
      rwa [heq] at hst
  set sf : MState := { s with ctrl := { s.ctrl with phase := 12, curAtom := s.numAtoms } }
  have hst := reachable_step (encFormula φ) sf false
  have heq : abbMachine.step (encFormula φ) sf false = acceptState sf := by
    have hnot : ¬sf.ctrl.curAtom < sf.numAtoms := by dsimp [sf]; omega
    rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sf]; omega),
      show sf.ctrl.phase = 12 from rfl, abbStepByPhase_12, stepPhase12_of_ge hnot]
  rw [heq] at hst
  exact ⟨acceptState sf, reachable_trans (hloop _ le_rfl) hst, acceptState_ctrl_phase sf⟩

private theorem reach_phase11 (φ : Formula ℕ) (s : MState)
    (hs : SizeInv φ s) (hph : s.ctrl.phase = 11) (hcur : s.ctrl.curAtom = 0)
    (hcl : s.ctrl.clIdx < (compileClosure φ).numCl) (hSv : bvValid φ s.bufs.S) :
    ∃ s', Reachable (encFormula φ) s s' ∧
      SizeInv φ s' ∧ s'.ctrl.phase = 13 ∧ s'.ctrl.curAtom = 0 ∧
      s'.ctrl.clIdx = s.ctrl.clIdx ∧ s'.flags = s.flags ∧
      s'.bufs.S = s.bufs.S ∧ s'.bufs.S0 = s.bufs.S0 ∧
      bvValid φ s'.bufs.U ∧
      bvToFinset φ s'.bufs.U =
        (bvToFinset φ s.bufs.S).filter fun H => clFormula φ s.ctrl.clIdx ∈ H.req .BBar := by
  have ht : s.table = compileClosure φ := hs.1
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hs.2.1, htm]
  have hUl : s.bufs.U.length = s.numAtoms := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hloop : ∀ k ≤ s.numAtoms, ∃ sk, Reachable (encFormula φ) s sk ∧
      sk.table = s.table ∧ sk.numAtoms = s.numAtoms ∧
      sk.ctrl = { s.ctrl with phase := 11, curAtom := k } ∧ sk.flags = s.flags ∧
      sk.bufs.S = s.bufs.S ∧ sk.bufs.S0 = s.bufs.S0 ∧ sk.bufs.U.length = s.numAtoms ∧
      (∀ i < k, sk.bufs.U.getD i 0 ≠ 0 ↔
        s.bufs.S.getD i 0 ≠ 0 ∧
          (compileClosure φ).bitAt i ((compileClosure φ).reqBBar.getD s.ctrl.clIdx 0) = true) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨s, reachable_refl _ _, rfl, rfl, ?_, rfl, rfl, rfl, hUl, fun _ h => by omega⟩
      cases s with | mk tab na ctrl fl bufs => cases ctrl; simp_all
    | succ k ih =>
      intro hk
      obtain ⟨s₁, hr₁, ht₁, hna₁, hctrl₁, hfl₁, hS₁, hS0₁, hUl₁, hUpart⟩ := ih (by omega)
      have hph₁ : s₁.ctrl.phase = 11 := by rw [hctrl₁]
      have hcur₁ : s₁.ctrl.curAtom = k := by rw [hctrl₁]
      have hcl₁ : s₁.ctrl.clIdx < s₁.table.numCl := by rw [hctrl₁, ht₁, ht]; exact hcl
      have hlt₁ : s₁.ctrl.curAtom < s₁.numAtoms := by omega
      have hst := reachable_step (encFormula φ) s₁ false
      have heq : abbMachine.step (encFormula φ) s₁ false = stepPhase11 s₁ := by
        rw [abbMachine_step_of_lt14 _ _ _ (by omega), hph₁, abbStepByPhase_11]
      rw [heq, stepPhase11_of_lt_lt hcl₁ hlt₁] at hst
      refine ⟨_, reachable_trans hr₁ hst, ht₁, hna₁, by rw [hctrl₁], hfl₁, hS₁, hS0₁,
        by rw [List.length_set]; exact hUl₁, ?_⟩
      intro i hi
      by_cases hieq : i = k
      · subst i
        rw [hcur₁, list_getD_set_eq _ (by omega), hS₁, ht₁, ht, hctrl₁]
        by_cases hc : (decide (s.bufs.S.getD k 0 ≠ 0) &&
            (compileClosure φ).bitAt k ((compileClosure φ).reqBBar.getD s.ctrl.clIdx 0)) = true
        · simp only [hc, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc
        · have hc' := Bool.eq_false_iff.mpr hc
          simp only [hc', Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
          intro ⟨h1, h2⟩
          exact hc (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩)
      · rw [hcur₁, list_getD_set_ne _ (Ne.symm hieq)]
        exact hUpart i (by omega)
  obtain ⟨s₁, hr₁, ht₁, hna₁, hctrl₁, hfl₁, hS₁, hS0₁, hUl₁, hUall⟩ := hloop _ le_rfl
  have hph₁ : s₁.ctrl.phase = 11 := by rw [hctrl₁]
  have hcl₁ : s₁.ctrl.clIdx < s₁.table.numCl := by rw [hctrl₁, ht₁, ht]; exact hcl
  have hnot : ¬s₁.ctrl.curAtom < s₁.numAtoms := by
    have hcur₁ : s₁.ctrl.curAtom = s.numAtoms := by rw [hctrl₁]
    omega
  have hst := reachable_step (encFormula φ) s₁ false
  have heq : abbMachine.step (encFormula φ) s₁ false = stepPhase11 s₁ := by
    rw [abbMachine_step_of_lt14 _ _ _ (by omega), hph₁, abbStepByPhase_11]
  rw [heq, stepPhase11_of_lt_ge hcl₁ hnot] at hst
  have hrAll := reachable_trans hr₁ hst
  refine ⟨_, hrAll, sizeInv_of_reachable φ hs hrAll, rfl, rfl, by rw [hctrl₁], hfl₁, hS₁, hS0₁,
    ⟨by dsimp only; omega, fun i hi hne => hSv.2 i hi ((hUall i (by omega)).mp hne).1⟩, ?_⟩
  ext H
  simp only [Finset.mem_filter, mem_bvToFinset_iff]
  rw [hUall (encodeAtom φ H) (by have := encodeAtom_lt φ H; omega),
    bitAt_reqBBar_encodeAtom φ H hcl]
  simp

theorem reach_phase13_step (φ : Formula ℕ) (s : MState)
    (hs : SizeInv φ s) (hph : s.ctrl.phase = 13) (hcur : s.ctrl.curAtom = 0)
    (hcl : s.ctrl.clIdx < (compileClosure φ).numCl) (hUv : bvValid φ s.bufs.U) :
    (bvToFinset φ s.bufs.U ≠ ∅ →
      ∃ s', Reachable (encFormula φ) s s' ∧
        s' = { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } }) ∧
    (bvToFinset φ s.bufs.U = ∅ →
      ∃ s', Reachable (encFormula φ) s s' ∧
        s' = { s with ctrl := { s.ctrl with
          phase := if s.ctrl.clIdx + 1 < (compileClosure φ).numCl then 11 else 3
          clIdx := s.ctrl.clIdx + 1, curAtom := 0 } }) := by
  have ht : s.table = compileClosure φ := hs.1
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hs.2.1, htm]
  have hwalk : ∀ k ≤ s.numAtoms, (∀ i < k, s.bufs.U.getD i 0 = 0) →
      Reachable (encFormula φ) s { s with ctrl := { s.ctrl with phase := 13, curAtom := k } } := by
    intro k
    induction k with
    | zero =>
      intro _ _
      have heq : { s with ctrl := { s.ctrl with phase := 13, curAtom := 0 } } = s := by
        cases s with | mk tab na ctrl fl bufs => cases ctrl; simp_all
      rw [heq]; exact reachable_refl _ _
    | succ k ih =>
      intro hk hz
      refine reachable_trans (ih (by omega) fun i hi => hz i (by omega)) ?_
      set sk : MState := { s with ctrl := { s.ctrl with phase := 13, curAtom := k } }
      have hst := reachable_step (encFormula φ) sk false
      have heq : abbMachine.step (encFormula φ) sk false =
          { s with ctrl := { s.ctrl with phase := 13, curAtom := k + 1 } } := by
        have hlt : sk.ctrl.curAtom < sk.numAtoms := by dsimp [sk]; omega
        have hzk : sk.bufs.U.getD sk.ctrl.curAtom 0 = 0 := hz k (Nat.lt_succ_self k)
        rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sk]; omega),
          show sk.ctrl.phase = 13 from rfl, abbStepByPhase_13, stepPhase13_of_lt_zero hlt hzk]
      rwa [heq] at hst
  constructor
  · intro hne
    obtain ⟨H, hH⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hex : ∃ i, i < s.numAtoms ∧ s.bufs.U.getD i 0 ≠ 0 :=
      ⟨encodeAtom φ H, by have := encodeAtom_lt φ H; omega, (mem_bvToFinset_iff φ _ _).mp hH⟩
    classical
    let k := Nat.find hex
    have hk_spec : k < s.numAtoms ∧ s.bufs.U.getD k 0 ≠ 0 := Nat.find_spec hex
    have hzero : ∀ i < k, s.bufs.U.getD i 0 = 0 := by
      intro i hi; by_contra h; exact Nat.find_min hex hi ⟨by omega, h⟩
    have hrk := hwalk k (le_of_lt hk_spec.1) hzero
    set sk : MState := { s with ctrl := { s.ctrl with phase := 13, curAtom := k } }
    have hst := reachable_step (encFormula φ) sk false
    have heq : abbMachine.step (encFormula φ) sk false =
        { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } } := by
      rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sk]; omega),
        show sk.ctrl.phase = 13 from rfl, abbStepByPhase_13,
        stepPhase13_of_lt_nonzero hk_spec.1 hk_spec.2]
    rw [heq] at hst
    exact ⟨_, reachable_trans hrk hst, rfl⟩
  · intro hemp
    have hall0 : ∀ i < s.numAtoms, s.bufs.U.getD i 0 = 0 := by
      intro i hi
      by_contra hne
      have hc := hUv.2 i (by omega) hne
      let H := decodeAtom φ i hc
      have hH : H ∈ bvToFinset φ s.bufs.U :=
        (mem_bvToFinset_iff φ _ _).mpr (by rw [encodeAtom_decodeAtom φ i hc]; exact hne)
      rw [hemp] at hH; simp at hH
    have hrk := hwalk s.numAtoms le_rfl hall0
    set sf : MState := { s with ctrl := { s.ctrl with phase := 13, curAtom := s.numAtoms } }
    have hst := reachable_step (encFormula φ) sf false
    have heq : abbMachine.step (encFormula φ) sf false =
        { s with ctrl := { s.ctrl with
          phase := if s.ctrl.clIdx + 1 < (compileClosure φ).numCl then 11 else 3
          clIdx := s.ctrl.clIdx + 1, curAtom := 0 } } := by
      have hnot : ¬sf.ctrl.curAtom < sf.numAtoms := by dsimp [sf]; omega
      rw [abbMachine_step_of_lt14 _ _ _ (by dsimp [sf]; omega),
        show sf.ctrl.phase = 13 from rfl, abbStepByPhase_13, stepPhase13_of_ge hnot]
      simp only [sf, ht]
      split_ifs <;> rfl
    rw [heq] at hst
    exact ⟨_, reachable_trans hrk hst, rfl⟩

/-- Drain Phase 11 (initializing `U` and advancing through empty `clIdx`s via Phase 13) until
reaching Phase 3 with either `clIdx = numCl` or `clIdx < numCl` and `U = {H ∈ S | clIdx ∈ H.req B̄}`
nonempty. -/
theorem reach_drain11 (φ : Formula ℕ) (s : MState)
    (hs : SizeInv φ s) (hph : s.ctrl.phase = 11) (hcur : s.ctrl.curAtom = 0)
    (hSv : bvValid φ s.bufs.S) :
    ∃ s', Reachable (encFormula φ) s s' ∧
      SizeInv φ s' ∧ s'.ctrl.phase = 3 ∧ s'.ctrl.curAtom = 0 ∧
      s.ctrl.clIdx ≤ s'.ctrl.clIdx ∧ s'.ctrl.clIdx ≤ (compileClosure φ).numCl ∧
      s'.flags = s.flags ∧ s'.bufs.S = s.bufs.S ∧ s'.bufs.S0 = s.bufs.S0 ∧
      (s'.ctrl.clIdx < (compileClosure φ).numCl →
        bvValid φ s'.bufs.U ∧
        bvToFinset φ s'.bufs.U =
          (bvToFinset φ s.bufs.S).filter fun H => clFormula φ s'.ctrl.clIdx ∈ H.req .BBar) := by
  suffices ∀ rem (s : MState), SizeInv φ s → s.ctrl.phase = 11 → s.ctrl.curAtom = 0 →
      bvValid φ s.bufs.S → (compileClosure φ).numCl - s.ctrl.clIdx = rem →
      ∃ s', Reachable (encFormula φ) s s' ∧
        SizeInv φ s' ∧ s'.ctrl.phase = 3 ∧ s'.ctrl.curAtom = 0 ∧
        s.ctrl.clIdx ≤ s'.ctrl.clIdx ∧ s'.ctrl.clIdx ≤ (compileClosure φ).numCl ∧
        s'.flags = s.flags ∧ s'.bufs.S = s.bufs.S ∧ s'.bufs.S0 = s.bufs.S0 ∧
        (s'.ctrl.clIdx < (compileClosure φ).numCl →
          bvValid φ s'.bufs.U ∧
          bvToFinset φ s'.bufs.U =
            (bvToFinset φ s.bufs.S).filter fun H => clFormula φ s'.ctrl.clIdx ∈ H.req .BBar) from
    this ((compileClosure φ).numCl - s.ctrl.clIdx) s hs hph hcur hSv rfl
  intro rem
  induction rem with
  | zero =>
    intro s hs hph hcur hSv hrem
    have ht : s.table = compileClosure φ := hs.1
    have hcl_le : s.ctrl.clIdx ≤ (compileClosure φ).numCl := by
      have := hs.2.2.2.2.2.2.1; rw [ht] at this; exact this
    have hcl_eq : s.ctrl.clIdx = (compileClosure φ).numCl := by omega
    have hst := reachable_step (encFormula φ) s false
    have heq : abbMachine.step (encFormula φ) s false =
        { s with ctrl := { s.ctrl with phase := 3, curAtom := 0 } } := by
      have hnot : ¬s.ctrl.clIdx < s.table.numCl := by rw [ht]; omega
      rw [abbMachine_step_of_lt14 _ _ _ (by omega), hph, abbStepByPhase_11, stepPhase11_of_ge hnot]
    rw [heq] at hst
    exact ⟨_, hst, sizeInv_of_reachable φ hs hst, rfl, rfl, le_rfl, hcl_le, rfl, rfl, rfl,
      fun h => by dsimp only at h; omega⟩
  | succ rem ih =>
    intro s hs hph hcur hSv hrem
    have hcl_lt : s.ctrl.clIdx < (compileClosure φ).numCl := by omega
    obtain ⟨s13, hr13, hs13, hph13, hcur13, hcl13, hfl13, hS13, hS013, hUv13, hUeq13⟩ :=
      reach_phase11 φ s hs hph hcur hcl_lt hSv
    have hstep13 := reach_phase13_step φ s13 hs13 hph13 hcur13 (hcl13.symm ▸ hcl_lt) hUv13
    by_cases hemp : bvToFinset φ s13.bufs.U = ∅
    · obtain ⟨snext, hrnext, hsnext_eq⟩ := hstep13.2 hemp
      by_cases hmore : s13.ctrl.clIdx + 1 < (compileClosure φ).numCl
      · have hsnext := sizeInv_of_reachable φ hs13 hrnext
        have hphn : snext.ctrl.phase = 11 := by rw [hsnext_eq]; simp [hmore]
        have hcurn : snext.ctrl.curAtom = 0 := by rw [hsnext_eq]
        have hSn : snext.bufs.S = s.bufs.S := by rw [hsnext_eq]; exact hS13
        have hS0n : snext.bufs.S0 = s.bufs.S0 := by rw [hsnext_eq]; exact hS013
        have hfln : snext.flags = s.flags := by rw [hsnext_eq]; exact hfl13
        have hcln : snext.ctrl.clIdx = s.ctrl.clIdx + 1 := by rw [hsnext_eq]; simp [hcl13]
        obtain ⟨sf, hrf, hsf, hphf, hcurf, hclge, hclle, hflf, hSf, hS0f, hUf⟩ :=
          ih snext hsnext hphn hcurn (hSn.symm ▸ hSv) (by omega)
        exact ⟨sf, reachable_trans hr13 (reachable_trans hrnext hrf), hsf, hphf, hcurf,
          by omega, hclle, hflf.trans hfln, hSf.trans hSn, hS0f.trans hS0n,
          fun hlt => by rw [← hSn]; exact hUf hlt⟩
      · have hrAll := reachable_trans hr13 hrnext
        refine ⟨snext, hrAll, sizeInv_of_reachable φ hs hrAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsnext_eq]; simp [hmore]
        · rw [hsnext_eq]
        · rw [hsnext_eq]; simp [hcl13]
        · rw [hsnext_eq]; dsimp only; omega
        · rw [hsnext_eq]; exact hfl13
        · rw [hsnext_eq]; exact hS13
        · rw [hsnext_eq]; exact hS013
        · intro hlt; rw [hsnext_eq] at hlt; dsimp only at hlt; omega
    · obtain ⟨s3, hr3, hs3_eq⟩ := hstep13.1 hemp
      have hrAll := reachable_trans hr13 hr3
      refine ⟨s3, hrAll, sizeInv_of_reachable φ hs hrAll, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs3_eq]
      · rw [hs3_eq]
      · rw [hs3_eq]; simp [hcl13]
      · rw [hs3_eq]; dsimp only; omega
      · rw [hs3_eq]; exact hfl13
      · rw [hs3_eq]; exact hS13
      · rw [hs3_eq]; exact hS013
      · intro _; rw [hs3_eq]; exact ⟨hUv13, by simpa [hcl13] using hUeq13⟩

end Papers.arxiv_0912_3429
