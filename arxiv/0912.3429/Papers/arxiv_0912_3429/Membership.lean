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

public import Papers.arxiv_0912_3429.Hardness
public import Papers.arxiv_0912_3429.NspaceReplay
public import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Complexity.Classes.Space.Nondeterministic.Savitch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Compiler

/-!
# Exponential-Space Membership and `EXPSPACE`-Completeness of `ABB`

This module proves completeness of `abbMachine`, establishing Lemma `lemma:completeness`
(`ABBSat ∈ NSPACE(2^(9n))` and `ABBSat ∈ EXPSPACE`), combines it with `abbSat_expspaceHard` to
prove Theorem `th:complexity` (`EXPSPACE`-completeness of `ABB` satisfiability over prefixes of
`ℕ`), and provides concrete non-degenerate witnesses on the intended domain.

## Main results

* `Papers.arxiv_0912_3429.abbMachine_accepts_complete`: every satisfiable `ABB` formula is
  accepted by `abbMachine`.
* `Papers.arxiv_0912_3429.completeness_nspace`: **Lemma `lemma:completeness`** —
  `ABBSat ∈ Cslib.Complexity.NSPACE encFormula (fun n => 2 ^ (9 * n))`.
* `Papers.arxiv_0912_3429.abbSat_mem_expspace`: `ABBSat ∈ Cslib.Complexity.EXPSPACE encFormula`.
* `Papers.arxiv_0912_3429.abbSat_expspaceComplete`: **Theorem `th:complexity`** —
  `Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXPSPACE encFormula ABBSat`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing

/-! ### Completeness for finite runs and periodic lassos -/

private theorem abbMachine_accepts_of_finiteRun (φ : Formula ℕ) (R : FiniteShadingRun φ) :
    (abbMachine.withInit (startState φ)).Accepts (encFormula φ) := by
  have hs0 := sizeInv_startState φ
  have hna0 : (startState φ).numAtoms = 2 ^ (compileClosure φ).m := by
    rw [startState_numAtoms]; exact compileClosure_pow2_getD φ le_rfl
  -- Phase 0 (mode := false) -> Phase 1 -> Phase 2 -> Phase 3
  set s1 : MState := stepPhase0 (startState φ) false
  have hr01 : Reachable (encFormula φ) (startState φ) s1 := by
    have hst := reachable_step (encFormula φ) (startState φ) false
    rwa [abbMachine_step_of_lt14 _ _ _ (by rw [startState_ctrl]; decide),
      startState_ctrl, abbStepByPhase_0] at hst
  have hr12 := reach_phase1 φ s1 rfl rfl rfl rfl (encodeAtom φ R.initAtom) (encodeAtom_lt φ _)
  set s2 : MState :=
    { s1 with ctrl := { s1.ctrl with phase := 2, fNew := encodeAtom φ R.initAtom, idx := 0 } }
  have hr23 := reach_phase2 φ s2 R.initAtom rfl rfl rfl rfl R.initAtom_reqB
  set s3 : MState :=
    { s2 with
      bufs := { s2.bufs with S := s2.bufs.S.set (encodeAtom φ R.initAtom) 1 }
      flags := { s2.flags with seenPhi := decide (φ.normNeg ∈ R.initAtom.formulas) }
      ctrl := { s2.ctrl with phase := 3, idx := 0 } }
  have hr03 := reachable_trans hr01 (reachable_trans hr12 hr23)
  have hS2len : s2.bufs.S.length = 2 ^ (compileClosure φ).m := by
    dsimp only [s2, s1]
    rw [stepPhase0_eq, startState_bufs, List.length_replicate]
    exact compileClosure_pow2_getD φ le_rfl
  have hS20 : ∀ i < 2 ^ (compileClosure φ).m, s2.bufs.S.getD i 0 = 0 :=
    fun i _ => list_getD_replicate_zero _ i
  have hS0v : bvValid φ s2.bufs.S := bvValid_of_all_zero φ hS2len hS20
  have hS3v : bvValid φ s3.bufs.S := bvValid_set_one φ hS0v R.initAtom
  have hS3eq : bvToFinset φ s3.bufs.S = R.S 1 := by
    rw [R.S_one]
    dsimp only [s3]
    rw [bvToFinset_set_one φ hS2len, bvToFinset_of_all_zero φ hS20]
    rfl
  -- Replay `t = 0 .. R.steps` row steps
  have hsteps : ∀ t ≤ R.steps, ∃ st, Reachable (encFormula φ) s3 st ∧
      SizeInv φ st ∧ st.ctrl.phase = 3 ∧ st.flags.mode = false ∧ st.flags.inLoop = false ∧
      bvValid φ st.bufs.S ∧ bvToFinset φ st.bufs.S = R.S (t + 1) ∧
      ((∃ y, 1 ≤ y ∧ y ≤ t + 1 ∧ ∃ F ∈ R.S y, φ.normNeg ∈ F.formulas) →
        st.flags.seenPhi = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨s3, reachable_refl _ _, sizeInv_of_reachable φ hs0 hr03, rfl, rfl, rfl, hS3v, hS3eq,
        ?_⟩
      rintro ⟨y, hy1, hyle, F, hF, hphi⟩
      have hy : y = 1 := by omega
      subst hy; rw [R.S_one, Finset.mem_singleton] at hF; subst hF
      simp [s3, hphi]
    | succ t ih =>
      intro ht
      obtain ⟨st, hrt, hst, hpht, hmt, hint, hSvt, hSeqt, hseent⟩ := ih (by omega)
      obtain ⟨st', hrt', hst', hpht', _, _, hmt', hint', _, hkeepPhi, hnewPhi, _, hSvt', hSeqt',
        _, _⟩ := reach_rowStep φ st (R.S (t + 1)) (R.S (t + 2)) (R.fNew (t + 1)) (R.g (t + 1))
        hst hpht hSvt hSeqt (R.step (t + 1) (by omega) (by omega))
      have hpht'' : st'.ctrl.phase = 3 := by rw [hpht', hint]; rfl
      refine ⟨st', reachable_trans hrt hrt', hst', hpht'', hmt'.trans hmt, hint'.trans hint,
        hSvt', hSeqt', ?_⟩
      rintro ⟨y, hy1, hyle, F, hF, hphi⟩
      by_cases hlast : y = t + 2
      · subst hlast; exact hnewPhi ⟨F, hF, hphi⟩
      · exact hkeepPhi (hseent ⟨y, hy1, by omega, F, hF, hphi⟩)
  obtain ⟨sf, hrf, hsf, hphf, hmf, _, hSvf, hSeqf, hseenf⟩ := hsteps R.steps le_rfl
  have hseenT : sf.flags.seenPhi = true := hseenf R.features
  -- Phase 3 choosing `true` -> Phase 10 -> Phase 15
  set s10 : MState := { sf with ctrl := { sf.ctrl with phase := 10, curAtom := 0, idx := 0 } }
  have hr10 : Reachable (encFormula φ) sf s10 := by
    have hst := reachable_step (encFormula φ) sf true
    have heq : abbMachine.step (encFormula φ) sf true = s10 := by
      rw [abbMachine_step_of_lt14 _ _ _ (by omega), hphf, abbStepByPhase_3,
        stepPhase3_of_not_mode true hmf]
      simp [hseenT, s10]
    rwa [heq] at hst
  obtain ⟨sacc, hracc, hphacc⟩ := reach_phase10 φ s10 (sizeInv_of_reachable φ hsf hr10) rfl rfl rfl
    hSvf (by simpa [s10, hSeqf] using R.terminal)
  obtain ⟨choices, hrep⟩ := reachable_trans hr03 (reachable_trans hrf (reachable_trans hr10 hracc))
  refine ⟨choices, ?_, ?_⟩
  · rw [NondeterministicQueryMachine.run_withInit, hrep]
    exact (abbMachine_halted_iff sacc).mpr (Or.inr hphacc)
  · rw [NondeterministicQueryMachine.run_withInit, hrep]
    exact (abbMachine_accept_iff sacc).mpr hphacc

private theorem abbMachine_accepts_of_infiniteLasso (φ : Formula ℕ) (L : InfiniteShadingLasso φ) :
    (abbMachine.withInit (startState φ)).Accepts (encFormula φ) := by
  let y₀ := L.threshold
  let per := L.period
  have hy0_pos : 0 < y₀ := L.threshold_pos
  have hper_pos : 0 < per := L.period_pos
  -- Periodic extension of `L` for `y ≥ 1`
  let Sp : ℕ → Finset (Atom φ) := fun y =>
    if y < y₀ then L.S y else L.S (y₀ + (y - y₀) % per)
  let fp : ℕ → Atom φ := fun y =>
    if y < y₀ then L.fNew y else L.fNew (y₀ + (y - y₀) % per)
  let gp : ℕ → Atom φ → Atom φ := fun y =>
    if y < y₀ then L.g y else L.g (y₀ + (y - y₀) % per)
  have hSp_of_lt : ∀ {y}, y < y₀ → Sp y = L.S y := fun h => by simp [Sp, h]
  have hSp_of_ge : ∀ {y}, y₀ ≤ y → Sp y = L.S (y₀ + (y - y₀) % per) :=
    fun h => by simp [Sp, Nat.not_lt.mpr h]
  have hSp_base : ∀ r < per, Sp (y₀ + r) = L.S (y₀ + r) := fun r hr => by
    rw [hSp_of_ge (by omega), Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hr]
  have hSp_per : ∀ q, Sp (y₀ + q * per) = L.S y₀ := fun q => by
    rw [hSp_of_ge (by omega), Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.add_zero]
  have hSp_one : Sp 1 = {L.initAtom} := by
    by_cases h1 : 1 < y₀
    · rw [hSp_of_lt h1, L.S_one]
    · have hy1 : y₀ = 1 := by omega
      rw [hSp_of_ge (by omega), hy1, Nat.sub_self, Nat.zero_mod, Nat.add_zero, L.S_one]
  have hstep_p : ∀ y, 1 ≤ y → ShadingStep (Sp y) (Sp (y + 1)) (fp y) (gp y) := by
    intro y hy
    by_cases hlt : y < y₀
    · have h1 : Sp y = L.S y := hSp_of_lt hlt
      have h2 : fp y = L.fNew y := by simp [fp, hlt]
      have h3 : gp y = L.g y := by simp [gp, hlt]
      have h4 : Sp (y + 1) = L.S (y + 1) := by
        by_cases hlt' : y + 1 < y₀
        · exact hSp_of_lt hlt'
        · have hy1 : y + 1 = y₀ := by omega
          rw [hy1, hSp_of_ge le_rfl, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
      rw [h1, h2, h3, h4]
      exact L.step y hy (by omega)
    · have hge : y₀ ≤ y := Nat.le_of_not_lt hlt
      have h1 : Sp y = L.S (y₀ + (y - y₀) % per) := hSp_of_ge hge
      have h2 : fp y = L.fNew (y₀ + (y - y₀) % per) := by simp [fp, hlt]
      have h3 : gp y = L.g (y₀ + (y - y₀) % per) := by simp [gp, hlt]
      set r := (y - y₀) % per
      have hr : r < per := Nat.mod_lt _ hper_pos
      have h4 : Sp (y + 1) = L.S (y₀ + r + 1) := by
        rw [hSp_of_ge (by omega)]
        have hsub : y + 1 - y₀ = (y - y₀) + 1 := by omega
        rw [hsub]
        by_cases hwrap : r + 1 < per
        · have hmod : ((y - y₀) + 1) % per = r + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < per)]
            · exact Nat.mod_eq_of_lt hwrap
          rw [hmod, Nat.add_assoc]
        · have hreq : r + 1 = per := by omega
          have hmod : ((y - y₀) + 1) % per = 0 := by
            rw [Nat.add_mod, Nat.add_mod_mod]
            have : (r + 1) % per = 0 := by rw [hreq, Nat.mod_self]
            simpa [r, Nat.mod_add_mod] using this
          rw [hmod, Nat.add_zero, Nat.add_assoc, hreq, L.loop_eq]
      rw [h1, h2, h3, h4]
      exact L.step (y₀ + r) (by omega) (by omega)
  have horb_mem_p : ∀ {y}, 1 ≤ y → ∀ {F}, F ∈ Sp y → ∀ k, iterateAlign gp y k F ∈ Sp (y + k) := by
    intro y hy F hF k
    induction k with
    | zero => simpa using hF
    | succ k ih =>
      rw [← Nat.add_assoc, iterateAlign_succ, (shadingStep_iff.mp (hstep_p (y + k) (by omega))).2.1]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ih)
  have horb_req_or_obs : ∀ {y}, 1 ≤ y → ∀ {F}, F ∈ Sp y → ∀ {ψ}, ψ ∈ F.req .BBar →
      ∀ t, (∃ k, 1 ≤ k ∧ k ≤ t ∧ ψ ∈ (iterateAlign gp y k F).obs) ∨
        ψ ∈ (iterateAlign gp y t F).req .BBar := by
    intro y hy F hF ψ hψ t
    induction t with
    | zero => exact Or.inr hψ
    | succ t ih =>
      rcases ih with ⟨k, hk1, hkt, hobs⟩ | hreq
      · exact Or.inl ⟨k, hk1, by omega, hobs⟩
      · have hsub := ((shadingStep_iff.mp (hstep_p (y + t) (by omega))).2.2 _
          (horb_mem_p hy hF t)).2.2.2 hreq
        rcases Finset.mem_union.mp hsub with hobs | hreq'
        · exact Or.inl ⟨t + 1, by omega, le_rfl, hobs⟩
        · exact Or.inr hreq'
  have hgp_per : ∀ q k, k < per → gp (y₀ + q * per + k) = L.g (y₀ + k) := fun q k hk => by
    have hnot : ¬(y₀ + q * per + k < y₀) := by omega
    simp only [gp, hnot, ↓reduceIte]
    have hsub : y₀ + q * per + k - y₀ = k + q * per := by omega
    rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hiter_per : ∀ q F k, k ≤ per →
      iterateAlign gp (y₀ + q * per) k F = iterateAlign L.g y₀ k F := by
    intro q F k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [iterateAlign_succ, iterateAlign_succ, ih (by omega), hgp_per q k (by omega)]
  -- `2 * per` bound: no unfulfilled `B̄`-request survives `2 * per` steps in the periodic run
  have hno_survive : ∀ t₀ t c, c < (compileClosure φ).numCl → 2 * per ≤ t - t₀ →
      ∀ F ∈ Sp (y₀ + t₀), clFormula φ c ∈ F.req .BBar →
        ∃ j, 1 ≤ j ∧ j ≤ t - t₀ ∧ clFormula φ c ∈ (iterateAlign gp (y₀ + t₀) j F).obs := by
    intro t₀ t c _ hge F hF hreq
    let q := t₀ / per + 1
    have hq_gt : t₀ < q * per := by
      have hdiv := Nat.div_add_mod t₀ per
      rw [Nat.mul_comm per (t₀ / per)] at hdiv
      have hmod := Nat.mod_lt t₀ hper_pos
      dsimp only [q]; rw [Nat.add_mul, Nat.one_mul]; omega
    have hq_le : q * per ≤ t₀ + per := by
      have hdiv := Nat.div_add_mod t₀ per
      rw [Nat.mul_comm per (t₀ / per)] at hdiv
      dsimp only [q]; rw [Nat.add_mul, Nat.one_mul]; omega
    let d₁ := q * per - t₀
    have hd₁_pos : 1 ≤ d₁ := by omega
    have hd₁_le : d₁ + per ≤ t - t₀ := by omega
    rcases horb_req_or_obs (by omega) hF hreq d₁ with ⟨k, hk1, hkd₁, hobs⟩ | hreq₁
    · exact ⟨k, hk1, by omega, hobs⟩
    · let F₁ := iterateAlign gp (y₀ + t₀) d₁ F
      have hF₁_mem : F₁ ∈ L.S y₀ := by
        have hm := horb_mem_p (by omega) hF d₁
        have heq : y₀ + t₀ + d₁ = y₀ + q * per := by omega
        rw [heq, hSp_per q] at hm; exact hm
      obtain ⟨k, hk1, hkper, hobs⟩ := L.loop_fulfilling F₁ hF₁_mem (clFormula φ c) hreq₁
      refine ⟨d₁ + k, by omega, by omega, ?_⟩
      rw [iterateAlign_add]
      have heq : y₀ + t₀ + d₁ = y₀ + q * per := by omega
      rw [heq, hiter_per q F₁ k hkper]
      exact hobs
  -- Phase 0 (mode := true) -> Phase 1 -> Phase 2 -> Phase 3
  have hs0 := sizeInv_startState φ
  have hna0 : (startState φ).numAtoms = 2 ^ (compileClosure φ).m := by
    rw [startState_numAtoms]; exact compileClosure_pow2_getD φ le_rfl
  set s1 : MState := stepPhase0 (startState φ) true
  have hr01 : Reachable (encFormula φ) (startState φ) s1 := by
    have hst := reachable_step (encFormula φ) (startState φ) true
    rwa [abbMachine_step_of_lt14 _ _ _ (by rw [startState_ctrl]; decide),
      startState_ctrl, abbStepByPhase_0] at hst
  have hr12 := reach_phase1 φ s1 rfl rfl rfl rfl (encodeAtom φ L.initAtom) (encodeAtom_lt φ _)
  set s2 : MState :=
    { s1 with ctrl := { s1.ctrl with phase := 2, fNew := encodeAtom φ L.initAtom, idx := 0 } }
  have hr23 := reach_phase2 φ s2 L.initAtom rfl rfl rfl rfl L.initAtom_reqB
  set s3 : MState :=
    { s2 with
      bufs := { s2.bufs with S := s2.bufs.S.set (encodeAtom φ L.initAtom) 1 }
      flags := { s2.flags with seenPhi := decide (φ.normNeg ∈ L.initAtom.formulas) }
      ctrl := { s2.ctrl with phase := 3, idx := 0 } }
  have hr03 := reachable_trans hr01 (reachable_trans hr12 hr23)
  have hS2len : s2.bufs.S.length = 2 ^ (compileClosure φ).m := by
    dsimp only [s2, s1]
    rw [stepPhase0_eq, startState_bufs, List.length_replicate]
    exact compileClosure_pow2_getD φ le_rfl
  have hS20 : ∀ i < 2 ^ (compileClosure φ).m, s2.bufs.S.getD i 0 = 0 :=
    fun i _ => list_getD_replicate_zero _ i
  have hS0v : bvValid φ s2.bufs.S := bvValid_of_all_zero φ hS2len hS20
  have hS3v : bvValid φ s3.bufs.S := bvValid_set_one φ hS0v L.initAtom
  have hS3eq : bvToFinset φ s3.bufs.S = Sp 1 := by
    rw [hSp_one]; dsimp only [s3]
    rw [bvToFinset_set_one φ hS2len, bvToFinset_of_all_zero φ hS20]
    rfl
  -- Replay `y₀ - 1` prefix steps (`inLoop = false`) to reach row `y₀`
  have hpre : ∀ t, t ≤ y₀ - 1 → ∃ st, Reachable (encFormula φ) s3 st ∧
      SizeInv φ st ∧ st.ctrl.phase = 3 ∧ st.flags.mode = true ∧ st.flags.inLoop = false ∧
      bvValid φ st.bufs.S ∧ bvToFinset φ st.bufs.S = Sp (t + 1) ∧
      ((∃ y, 1 ≤ y ∧ y ≤ t + 1 ∧ ∃ F ∈ Sp y, φ.normNeg ∈ F.formulas) →
        st.flags.seenPhi = true) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨s3, reachable_refl _ _, sizeInv_of_reachable φ hs0 hr03, rfl, rfl, rfl, hS3v, hS3eq,
        ?_⟩
      rintro ⟨y, hy1, hyle, F, hF, hphi⟩
      have hy : y = 1 := by omega
      subst hy; rw [hSp_one, Finset.mem_singleton] at hF; subst hF
      simp [s3, hphi]
    | succ t ih =>
      intro ht
      obtain ⟨st, hrt, hst, hpht, hmt, hint, hSvt, hSeqt, hseent⟩ := ih (by omega)
      obtain ⟨st', hrt', hst', hpht', _, _, hmt', hint', _, hkeepPhi, hnewPhi, _, hSvt', hSeqt',
        _, _⟩ := reach_rowStep φ st (Sp (t + 1)) (Sp (t + 2)) (fp (t + 1)) (gp (t + 1))
        hst hpht hSvt hSeqt (hstep_p (t + 1) (by omega))
      have hpht'' : st'.ctrl.phase = 3 := by rw [hpht', hint]; rfl
      refine ⟨st', reachable_trans hrt hrt', hst', hpht'', hmt'.trans hmt, hint'.trans hint,
        hSvt', hSeqt', ?_⟩
      rintro ⟨y, hy1, hyle, F, hF, hphi⟩
      by_cases hlast : y = t + 2
      · subst hlast; exact hnewPhi ⟨F, hF, hphi⟩
      · exact hkeepPhi (hseent ⟨y, hy1, by omega, F, hF, hphi⟩)
  obtain ⟨sy0, hry0, hsy0, hphy0, hmy0, hiny0, hSvy0, hSeqy0, hseeny0⟩ := hpre (y₀ - 1) le_rfl
  have hy0_eq : y₀ - 1 + 1 = y₀ := by omega
  rw [hy0_eq] at hSeqy0 hseeny0
  -- Enter loop at row `y₀`: Phase 3 choosing `true` -> Phase 11 -> drain to Phase 3
  set s11 : MState :=
    { sy0 with
      flags := { sy0.flags with inLoop := true, tookLoopStep := false }
      bufs := { sy0.bufs with S0 := sy0.bufs.S }
      ctrl := { sy0.ctrl with phase := 11, clIdx := 0, curAtom := 0 } }
  have hr11 : Reachable (encFormula φ) sy0 s11 := by
    have hst := reachable_step (encFormula φ) sy0 true
    have heq : abbMachine.step (encFormula φ) sy0 true = s11 := by
      rw [abbMachine_step_of_lt14 _ _ _ (by omega), hphy0, abbStepByPhase_3,
        stepPhase3_of_mode_not_inLoop true hmy0 hiny0]
      rfl
    rwa [heq] at hst
  obtain ⟨sl0, hrl0, hsl0, hphl0, hcurl0, _, hclle0, hfl0, hSl0, hS0l0, hUl0⟩ :=
    reach_drain11 φ s11 (sizeInv_of_reachable φ hsy0 hr11) rfl rfl hSvy0
  -- Replay `t` periodic loop steps from `sl0` (tracking the `2 * per` progress invariant)
  have hloopSteps : ∀ t, ∃ st, Reachable (encFormula φ) sl0 st ∧
      SizeInv φ st ∧ st.ctrl.phase = 3 ∧ st.ctrl.curAtom = 0 ∧
      st.ctrl.clIdx ≤ (compileClosure φ).numCl ∧
      st.flags.mode = true ∧ st.flags.inLoop = true ∧
      (0 < t → st.flags.tookLoopStep = true) ∧
      ((∃ y, 1 ≤ y ∧ y ≤ y₀ + t ∧ ∃ F ∈ Sp y, φ.normNeg ∈ F.formulas) →
        st.flags.seenPhi = true) ∧
      bvValid φ st.bufs.S ∧ bvToFinset φ st.bufs.S = Sp (y₀ + t) ∧
      bvValid φ st.bufs.S0 ∧ bvToFinset φ st.bufs.S0 = L.S y₀ ∧
      (st.ctrl.clIdx < (compileClosure φ).numCl →
        bvValid φ st.bufs.U ∧
        ∃ t₀ ≤ t, t ≤ 2 * per * st.ctrl.clIdx + (t - t₀) ∧ t - t₀ < 2 * per ∧
          ∀ H ∈ bvToFinset φ st.bufs.U,
            ∃ F ∈ Sp (y₀ + t₀), clFormula φ st.ctrl.clIdx ∈ F.req .BBar ∧
              iterateAlign gp (y₀ + t₀) (t - t₀) F = H ∧
              ∀ j, 1 ≤ j → j ≤ t - t₀ →
                clFormula φ st.ctrl.clIdx ∉ (iterateAlign gp (y₀ + t₀) j F).obs) := by
    intro t
    induction t with
    | zero =>
      refine ⟨sl0, reachable_refl _ _, hsl0, hphl0, hcurl0, hclle0,
        by rw [hfl0]; exact hmy0, by rw [hfl0], fun h => by omega,
        fun h => by rw [hfl0]; exact hseeny0 (by simpa using h),
        by rw [hSl0]; exact hSvy0, by rw [hSl0, hSeqy0, Nat.add_zero],
        by rw [hS0l0]; exact hSvy0,
        by rw [hS0l0, hSeqy0]; simpa using hSp_per 0, fun hcl => ?_⟩
      obtain ⟨hUv, hUeq⟩ := hUl0 hcl
      refine ⟨hUv, 0, le_rfl, by omega, by omega, fun H hH => ?_⟩
      rw [hUeq, Finset.mem_filter] at hH
      exact ⟨H, by rw [Nat.add_zero, ← hSeqy0]; exact hH.1, hH.2, rfl, fun _ h1 h2 => by omega⟩
    | succ t ih =>
      obtain ⟨st, hrt, hst, hpht, _, hclle, hmt, hint, _, hseent,
        hSvt, hSeqt, hS0vt, hS0eqt, hUt⟩ := ih
      obtain ⟨sm, hrm, hsm, hphm, hcurm, hclm, hmm, hinm, htkm, hkeepPhi, hnewPhi, hS0m,
        hSvm, hSeqm, hUvm, hUm⟩ :=
        reach_rowStep φ st (Sp (y₀ + t)) (Sp (y₀ + t + 1)) (fp (y₀ + t)) (gp (y₀ + t))
          hst hpht hSvt hSeqt (hstep_p (y₀ + t) (by omega))
      have hseenm : (∃ y, 1 ≤ y ∧ y ≤ y₀ + (t + 1) ∧ ∃ F ∈ Sp y, φ.normNeg ∈ F.formulas) →
          sm.flags.seenPhi = true := by
        rintro ⟨y, hy1, hyle, F, hF, hphi⟩
        by_cases hlast : y = y₀ + t + 1
        · subst hlast; exact hnewPhi ⟨F, hF, hphi⟩
        · exact hkeepPhi (hseent ⟨y, hy1, by omega, F, hF, hphi⟩)
      have htookm : sm.flags.tookLoopStep = true := by rw [htkm, hint]; simp
      have hS0vm : bvValid φ sm.bufs.S0 := hS0m.symm ▸ hS0vt
      have hS0eqm : bvToFinset φ sm.bufs.S0 = L.S y₀ := hS0m.symm ▸ hS0eqt
      by_cases hcl_lt : st.ctrl.clIdx < (compileClosure φ).numCl
      · obtain ⟨_, t₀, ht0_le, hprog, hdiff_lt, hUupper⟩ := hUt hcl_lt
        have hph13 : sm.ctrl.phase = 13 := by rw [hphm, hint]; simp [hcl_lt]
        have hstep13 := reach_phase13_step φ sm hsm hph13 hcurm (hclm.symm ▸ hcl_lt) hUvm
        have hUupper_next : ∀ H ∈ bvToFinset φ sm.bufs.U,
            ∃ F ∈ Sp (y₀ + t₀), clFormula φ st.ctrl.clIdx ∈ F.req .BBar ∧
              iterateAlign gp (y₀ + t₀) (t + 1 - t₀) F = H ∧
              ∀ j, 1 ≤ j → j ≤ t + 1 - t₀ →
                clFormula φ st.ctrl.clIdx ∉ (iterateAlign gp (y₀ + t₀) j F).obs := by
          intro H hH
          obtain ⟨Hprev, _, hHprevU, rfl, hnotobs⟩ := hUm hint hcl_lt H hH
          obtain ⟨F, hF, hFreq, hiter, hnoobs⟩ := hUupper Hprev hHprevU
          have hsub : t + 1 - t₀ = (t - t₀) + 1 := by omega
          have hiter' : iterateAlign gp (y₀ + t₀) (t + 1 - t₀) F = gp (y₀ + t) Hprev := by
            rw [hsub, iterateAlign_succ, hiter]
            have : y₀ + t₀ + (t - t₀) = y₀ + t := by omega
            rw [this]
          refine ⟨F, hF, hFreq, hiter', fun j hj1 hjle => ?_⟩
          by_cases hjeq : j = t + 1 - t₀
          · subst hjeq; rw [hiter']; exact hnotobs
          · exact hnoobs j hj1 (by omega)
        by_cases hemp : bvToFinset φ sm.bufs.U = ∅
        · obtain ⟨sn, hrn, hsn_eq⟩ := hstep13.2 hemp
          by_cases hmore : st.ctrl.clIdx + 1 < (compileClosure φ).numCl
          · have hph11 : sn.ctrl.phase = 11 := by rw [hsn_eq]; simp [hclm, hmore]
            have hcurn : sn.ctrl.curAtom = 0 := by rw [hsn_eq]
            have hSn : sn.bufs.S = sm.bufs.S := by rw [hsn_eq]
            have hS0n : sn.bufs.S0 = sm.bufs.S0 := by rw [hsn_eq]
            have hfln : sn.flags = sm.flags := by rw [hsn_eq]
            have hcln : sn.ctrl.clIdx = st.ctrl.clIdx + 1 := by
              rw [hsn_eq]; exact congrArg (· + 1) hclm
            obtain ⟨sd, hrd, hsd, hphd, hcurd, hclge, hclle', hfld, hSd, hS0d, hUd⟩ :=
              reach_drain11 φ sn (sizeInv_of_reachable φ hsm hrn) hph11 hcurn (hSn.symm ▸ hSvm)
            refine ⟨sd, reachable_trans hrt (reachable_trans hrm (reachable_trans hrn hrd)),
              hsd, hphd, hcurd, hclle',
              by rw [hfld, hfln]; exact hmm.trans hmt,
              by rw [hfld, hfln]; exact hinm.trans hint,
              fun _ => by rw [hfld, hfln]; exact htookm,
              fun h => by rw [hfld, hfln]; exact hseenm h,
              by rw [hSd, hSn]; exact hSvm, by rw [hSd, hSn, hSeqm, Nat.add_assoc],
              by rw [hS0d, hS0n]; exact hS0vm, by rw [hS0d, hS0n]; exact hS0eqm, fun hcl' => ?_⟩
            obtain ⟨hUvd, hUeqd⟩ := hUd hcl'
            have hprog' : t + 1 ≤ 2 * per * sd.ctrl.clIdx + (t + 1 - (t + 1)) := by
              have h1 : 2 * per * (st.ctrl.clIdx + 1) ≤ 2 * per * sd.ctrl.clIdx :=
                Nat.mul_le_mul_left _ (by omega)
              rw [Nat.mul_add, Nat.mul_one] at h1; omega
            refine ⟨hUvd, t + 1, le_rfl, hprog', by omega, fun H hH => ?_⟩
            rw [hUeqd, hSn, hSeqm, Finset.mem_filter] at hH
            exact ⟨H, by rw [← Nat.add_assoc]; exact hH.1, hH.2, by simp, fun _ h1 h2 => by omega⟩
          · have hrAll := reachable_trans hrt (reachable_trans hrm hrn)
            refine ⟨sn, hrAll, sizeInv_of_reachable φ hsm hrn,
              by rw [hsn_eq]; simp [hclm, hmore], by rw [hsn_eq],
              by rw [hsn_eq]; dsimp only; omega,
              by rw [hsn_eq]; exact hmm.trans hmt,
              by rw [hsn_eq]; exact hinm.trans hint,
              fun _ => by rw [hsn_eq]; exact htookm,
              fun h => by rw [hsn_eq]; exact hseenm h,
              by rw [hsn_eq]; exact hSvm, by rw [hsn_eq, hSeqm, Nat.add_assoc],
              by rw [hsn_eq]; exact hS0vm, by rw [hsn_eq]; exact hS0eqm,
              fun hcl' => by rw [hsn_eq] at hcl'; dsimp only at hcl'; omega⟩
        · obtain ⟨s3', hr3', hs3'_eq⟩ := hstep13.1 hemp
          have hdiff_lt' : t + 1 - t₀ < 2 * per := by
            by_contra hge
            obtain ⟨H, hH⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            obtain ⟨F, hF, hFreq, _, hnoobs⟩ := hUupper_next H hH
            obtain ⟨j, hj1, hjle, hobs⟩ :=
              hno_survive t₀ (t + 1) st.ctrl.clIdx hcl_lt (by omega) F hF hFreq
            exact hnoobs j hj1 hjle hobs
          refine ⟨s3', reachable_trans hrt (reachable_trans hrm hr3'),
            sizeInv_of_reachable φ hsm hr3', by rw [hs3'_eq], by rw [hs3'_eq],
            by rw [hs3'_eq]; dsimp only; omega,
            by rw [hs3'_eq]; exact hmm.trans hmt,
            by rw [hs3'_eq]; exact hinm.trans hint,
            fun _ => by rw [hs3'_eq]; exact htookm,
            fun h => by rw [hs3'_eq]; exact hseenm h,
            by rw [hs3'_eq]; exact hSvm, by rw [hs3'_eq, hSeqm, Nat.add_assoc],
            by rw [hs3'_eq]; exact hS0vm, by rw [hs3'_eq]; exact hS0eqm, fun _ => ?_⟩
          rw [hs3'_eq]
          refine ⟨hUvm, t₀, by omega, ?_, hdiff_lt', by simpa [hclm] using hUupper_next⟩
          dsimp only; rw [hclm]; omega
      · have hcl_eq : st.ctrl.clIdx = (compileClosure φ).numCl := by omega
        have hph3 : sm.ctrl.phase = 3 := by rw [hphm, hint]; simp [hcl_lt]
        refine ⟨sm, reachable_trans hrt hrm, hsm, hph3, hcurm, by omega,
          hmm.trans hmt, hinm.trans hint, fun _ => htookm, hseenm, hSvm,
          by rw [hSeqm, Nat.add_assoc], hS0vm, hS0eqm, fun hlt => by omega⟩
  -- Run `Tsteps := (2 * numCl + 1) * per` steps in the periodic loop
  let Tsteps := (2 * (compileClosure φ).numCl + 1) * per
  obtain ⟨sf, hrf, hsf, hphf, _, hclle, hmf, hinf, htookf, hseenf, hSvf, hSeqf, hS0vf, hS0eqf,
    hUf⟩ := hloopSteps Tsteps
  have hclEq : sf.ctrl.clIdx = (compileClosure φ).numCl := by
    by_contra hne
    have hlt : sf.ctrl.clIdx < (compileClosure φ).numCl := by omega
    obtain ⟨_, t₀, _, hprog, hdiff, _⟩ := hUf hlt
    have hmul : 2 * per * (sf.ctrl.clIdx + 1) ≤ 2 * per * (compileClosure φ).numCl :=
      Nat.mul_le_mul_left _ hlt
    have hT : Tsteps = 2 * per * (compileClosure φ).numCl + per := by dsimp [Tsteps]; ring
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hTpos : 0 < Tsteps := by
    dsimp only [Tsteps]; exact Nat.mul_pos (by omega) hper_pos
  have htookT : sf.flags.tookLoopStep = true := htookf hTpos
  have hseenT : sf.flags.seenPhi = true := by
    apply hseenf
    obtain ⟨y, hy1, hyle, F, hF, hphi⟩ := L.features
    have hTge : per ≤ Tsteps := by
      dsimp only [Tsteps]; exact Nat.le_mul_of_pos_left per (by omega)
    refine ⟨y, hy1, by omega, F, ?_, hphi⟩
    by_cases hylt : y < y₀
    · rw [hSp_of_lt hylt]; exact hF
    · by_cases hyeq : y = y₀ + per
      · subst hyeq; rw [hSp_of_ge (by omega), Nat.add_sub_cancel_left, Nat.mod_self, Nat.add_zero,
          ← L.loop_eq]
        exact hF
      · have hyr : y - y₀ < per := by omega
        have heq : y = y₀ + (y - y₀) := by omega
        rw [heq, hSp_base (y - y₀) hyr, ← heq]; exact hF
  have hSeqS0 : bvToFinset φ sf.bufs.S = bvToFinset φ sf.bufs.S0 := by
    rw [hSeqf, hS0eqf, hSp_per (2 * (compileClosure φ).numCl + 1)]
  -- Phase 3 choosing `true` -> Phase 12 -> Phase 15
  set s12 : MState := { sf with ctrl := { sf.ctrl with phase := 12, curAtom := 0 } }
  have hr12' : Reachable (encFormula φ) sf s12 := by
    have hst := reachable_step (encFormula φ) sf true
    have heq : abbMachine.step (encFormula φ) sf true = s12 := by
      rw [abbMachine_step_of_lt14 _ _ _ (by omega), hphf, abbStepByPhase_3,
        stepPhase3_of_mode_inLoop true hmf hinf]
      simp [hseenT, htookT, hclEq, hsf.1, s12]
    rwa [heq] at hst
  obtain ⟨sacc, hracc, hphacc⟩ := reach_phase12 φ s12 (sizeInv_of_reachable φ hsf hr12') rfl rfl
    hSvf hS0vf hSeqS0
  obtain ⟨choices, hrep⟩ := reachable_trans hr03 (reachable_trans hry0
    (reachable_trans hr11
      (reachable_trans hrl0 (reachable_trans hrf (reachable_trans hr12' hracc)))))
  refine ⟨choices, ?_, ?_⟩
  · rw [NondeterministicQueryMachine.run_withInit, hrep]
    exact (abbMachine_halted_iff sacc).mpr (Or.inr hphacc)
  · rw [NondeterministicQueryMachine.run_withInit, hrep]
    exact (abbMachine_accept_iff sacc).mpr hphacc

/-- **Completeness of `abbMachine`**: every satisfiable `ABB` formula is accepted. -/
theorem abbMachine_accepts_complete (φ : Formula ℕ) (hsat : Satisfiable φ) :
    (abbMachine.withInit (startState φ)).Accepts (encFormula φ) := by
  rcases (satisfiable_iff_shadingRun_or_lasso φ).mp hsat with hR | hL
  · exact abbMachine_accepts_of_finiteRun φ (Classical.choice hR)
  · exact abbMachine_accepts_of_infiniteLasso φ (Classical.choice hL)

/-- Exact acceptance characterization of `ABBSat` by `abbMachine`. -/
theorem abbMachine_accepts_iff (φ : Formula ℕ) :
    φ ∈ ABBSat ↔ (abbMachine.withInit (startState φ)).Accepts (encFormula φ) := by
  rw [mem_abbSat_iff]
  exact ⟨abbMachine_accepts_complete φ, abbMachine_accepts_sound φ⟩

/-! ### Lemma `lemma:completeness` and Theorem `th:complexity` -/

private theorem log2_add_one_le_two_pow_nine (n : ℕ) : Nat.log2 n + 1 ≤ 2 ^ (9 * n) := by
  have h1 : Nat.log2 n ≤ n := Nat.log2_le_self n
  have h2 : ∀ k, k + 1 ≤ 2 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  exact (Nat.add_le_add_right h1 1).trans
    ((h2 n).trans (Nat.pow_le_pow_right (by omega) (by omega)))

/-- **Lemma `lemma:completeness`** (Section 4 of `arXiv:0912.3429`):
the satisfiability problem for `ABB` is decided by an `NSPACE(2 ^ (9 * n))` nondeterministic
procedure. -/
theorem completeness_nspace :
    ABBSat ∈ Cslib.Complexity.NSPACE encFormula (fun n => 2 ^ (9 * n)) := by
  obtain ⟨k, State, hfin, ntm, c, hrec⟩ :=
    abbMachine.exists_recognizesInSpace
      abbMachine_query_inSpace
      abbMachine_next_inSpace
      abbMachine_halted_inSpace
      abbMachine_accept_inSpace
      startState
      abbMachine_accepts_iff
      (fun φ => 2 ^ (9 * (encFormula φ).length))
      (fun φ => log2_add_one_le_two_pow_nine (encFormula φ).length)
      startState_inSpace
      abbMachine_size_bound
  have hrec' : ntm.RecognizesInSpace encFormula ABBSat
      (fun φ => c * (2 ^ (9 * (encFormula φ).length)) + 0) := by
    simpa only [Nat.add_zero] using hrec
  exact Cslib.Complexity.mem_NSPACE_of_recognizesInSpace
    (fun n => (Nat.le_succ _).trans (log2_add_one_le_two_pow_nine n)) hrec'

/-- `ABB` satisfiability over prefixes of `ℕ` belongs to `EXPSPACE` (via Savitch's theorem). -/
theorem abbSat_mem_expspace :
    ABBSat ∈ Cslib.Complexity.EXPSPACE encFormula := by
  have hdspace := Cslib.Complexity.NSPACE_subset_DSPACE_sq
    (fun n => (Nat.le_succ _).trans (log2_add_one_le_two_pow_nine n)) completeness_nspace
  have heq : (fun n => (2 ^ (9 * n)) ^ 2) = (fun n => 2 ^ (18 * n)) := by
    funext n; rw [← pow_mul]; congr 1; omega
  rw [heq] at hdspace
  have hpoly : Cslib.PolynomiallyBounded (fun n => 18 * n) :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨18, 1, fun n => by simp⟩
  exact Cslib.Complexity.DSPACE_two_pow_subset_EXPSPACE hpoly hdspace

/-- **Theorem `th:complexity`** (Section 4 of `arXiv:0912.3429`):
the satisfiability problem for `ABB` interpreted over prefixes of `ℕ` is `EXPSPACE`-complete. -/
theorem abbSat_expspaceComplete :
    Cslib.Complexity.PolyTimeComplete @Cslib.Complexity.EXPSPACE encFormula ABBSat :=
  ⟨abbSat_mem_expspace, abbSat_expspaceHard⟩

/-! ### Non-degenerate intended-domain witnesses -/

/-- Non-degenerate modal formula using all three modalities `⟨A⟩`, `⟨B⟩`, `⟨BBar⟩` that is both
finitely and infinitely satisfiable. -/
def modalSampleFormula : Formula ℕ :=
  Formula.and (Formula.atom 0)
    (Formula.and (Formula.diamond .A (Formula.atom 1))
      (Formula.diamond .BBar (Formula.diamond .B (Formula.atom 0))))

theorem modalSampleFormula_satisfiableFinite : SatisfiableFinite modalSampleFormula := by
  rw [satisfiableFinite_iff]
  let S : IntervalStructure ℕ ((3 : ℕ) : ℕ∞) :=
    { val := fun I => { p | if p = 0 then I.left = 0 ∧ I.right = 1 else I.left = 1 } }
  refine ⟨3, S, (IntervalStructure.satisfies_iff S _).mpr ?_⟩
  refine ⟨Interval.mkFin 0 1 (by omega) (by omega), ?_⟩
  simp only [modalSampleFormula, IntervalStructure.sat_and, IntervalStructure.sat_atom,
    IntervalStructure.sat_diamond]
  refine ⟨by simp [S], ?_, ?_⟩
  · exact ⟨Interval.mkFin 1 2 (by omega) (by omega), rfl, by simp [S]⟩
  · exact ⟨Interval.mkFin 0 2 (by omega) (by omega), ⟨rfl, by simp⟩,
      Interval.mkFin 0 1 (by omega) (by omega), ⟨rfl, by simp⟩,
      by simp [S]⟩

theorem modalSampleFormula_satisfiableInfinite : SatisfiableInfinite modalSampleFormula := by
  rw [satisfiableInfinite_iff]
  let S : IntervalStructure ℕ (⊤ : ℕ∞) :=
    { val := fun I => { p | if p = 0 then I.left = 0 ∧ I.right = 1 else I.left = 1 } }
  refine ⟨S, (IntervalStructure.satisfies_iff S _).mpr ?_⟩
  refine ⟨Interval.mkInf 0 1 (by omega), ?_⟩
  simp only [modalSampleFormula, IntervalStructure.sat_and, IntervalStructure.sat_atom,
    IntervalStructure.sat_diamond]
  refine ⟨by simp [S], ?_, ?_⟩
  · exact ⟨Interval.mkInf 1 2 (by omega), rfl, by simp [S]⟩
  · exact ⟨Interval.mkInf 0 2 (by omega), ⟨rfl, by simp⟩,
      Interval.mkInf 0 1 (by omega), ⟨rfl, by simp⟩,
      by simp [S]⟩

/-- Non-degenerate modal formula separating infinite satisfiability from finite satisfiability:
`⟨A⟩ p₀ ∧ [A] ⟨A⟩ p₀` is satisfied on `ℕ` but on no finite prefix `{0, …, N - 1}`. -/
def infinityWitnessFormula : Formula ℕ :=
  Formula.and (Formula.diamond .A (Formula.atom 0))
    (Formula.box .A (Formula.diamond .A (Formula.atom 0)))

theorem infinityWitnessFormula_infinite_not_finite :
    SatisfiableInfinite infinityWitnessFormula ∧ ¬SatisfiableFinite infinityWitnessFormula := by
  constructor
  · rw [satisfiableInfinite_iff]
    let S : IntervalStructure ℕ (⊤ : ℕ∞) := { val := fun _ => Set.univ }
    refine ⟨S, (IntervalStructure.satisfies_iff S _).mpr ?_⟩
    refine ⟨Interval.mkInf 0 1 (by omega), ?_⟩
    simp only [infinityWitnessFormula, IntervalStructure.sat_and, IntervalStructure.sat_diamond,
      IntervalStructure.sat_box, IntervalStructure.sat_atom]
    exact ⟨⟨Interval.mkInf 1 2 (by omega), rfl, trivial⟩,
      fun J _ => ⟨Interval.mkInf J.right (J.right + 1) (Nat.lt_succ_self _), rfl, trivial⟩⟩
  · rw [satisfiableFinite_iff]
    rintro ⟨N, S, hS⟩
    obtain ⟨I, hsat⟩ := (IntervalStructure.satisfies_iff S _).mp hS
    simp only [infinityWitnessFormula, IntervalStructure.sat_and, IntervalStructure.sat_diamond,
      IntervalStructure.sat_box, IntervalStructure.sat_atom] at hsat
    obtain ⟨J, hIJ, _⟩ := hsat.1
    have hJlt : J.right < N := WithTop.coe_lt_coe.mp J.right_lt
    have hIlt : I.right < N - 1 := by have := J.lt; rw [← hIJ] at this; omega
    let K : Interval (N : ℕ∞) := Interval.mkFin I.right (N - 1) hIlt (by omega)
    obtain ⟨L, hKL, _⟩ := hsat.2 K rfl
    have hLlt : L.right < N := WithTop.coe_lt_coe.mp L.right_lt
    have : L.left = N - 1 := hKL.symm
    have := L.lt
    omega

/-- Non-degenerate negative instance of `ABBSat`. -/
theorem not_mem_abbSat_witness :
    Formula.and (Formula.atom 0) (Formula.neg (Formula.atom 0)) ∉ ABBSat := by
  rw [mem_abbSat_iff, satisfiable_iff]
  rintro ⟨N, S, hS⟩
  obtain ⟨I, hsat⟩ := (IntervalStructure.satisfies_iff S _).mp hS
  simp only [IntervalStructure.sat_and, IntervalStructure.sat_neg] at hsat
  exact hsat.2 hsat.1

/-- Non-degenerate positive instance of `ExpCorridorTiling` (2-tile corridor of height `2`). -/
def sampleTilingInstance : TilingInstance :=
  { numTiles := 2
    heightExp := 1
    bottomTile := 0
    topTile := 1
    horiz := [(0, 0), (1, 1)]
    vert := [(0, 1)] }

theorem sampleTilingInstance_mem : sampleTilingInstance ∈ ExpCorridorTiling := by
  rw [mem_expCorridorTiling_iff, TilingInstance.hasTiling_iff]
  refine ⟨by decide, by decide, by decide, by decide,
    fun _ y => if y.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩,
    fun _ => rfl, fun _ => rfl, fun _ y => ?_, fun _ y hy => ?_⟩
  · fin_cases y <;> simp [sampleTilingInstance]
  · have hy0 : y = 0 := by simp [sampleTilingInstance] at hy; omega
    subst hy0; simp [sampleTilingInstance]

end Papers.arxiv_0912_3429
