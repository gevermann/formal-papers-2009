module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "Is Ramsey's theorem
   omega-automatic?", arXiv:0912.2625, https://arxiv.org/abs/0912.2625. Original paper copyright
   (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0912_2625.Defs
public import Papers.arxiv_0912_2625.OmegaSemigroup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# ω-Language Complexity Classes and Context-Free Closure Properties

This module establishes the `ω`-language hierarchy results from Section 1.2 of Kuske
(`arXiv:0912.2625`), together with closure properties of context-free and `ωerCF` languages:

- `isRegular_inLangStar`, `isEventuallyRegCF_inLangStar`, and `isOmegaCF_inLangStar`
  (`ωREG ⊆ ωerCF ⊆ ωCF ⊆ LANG*`; Staiger 1997 proved directly via the lower-envelope / valley
  decomposition of Büchi pushdown automaton runs).
- Closure of `Language.IsContextFree` under regular inclusion, singletons, string homomorphisms,
  and concatenation (`isRegular_isContextFree`, `isContextFree_singleton`, `isContextFree_homImage`,
  `isContextFree_mul`).
- `isRegular_isEventuallyRegCF` and `IsEventuallyRegCF.sup`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Filter Set

/-! ### Hierarchy inclusions into `LANG*` -/

/-- Every `ω`-regular language belongs to `LANG*`. -/
theorem isRegular_inLangStar {Γ : Type} {L : ωLanguage Γ} (hL : L.IsRegular) :
    InLangStar L := by
  rw [inLangStar_iff]
  by_cases hΓ : IsEmpty Γ
  · refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    rw [ωLanguage.eq_bot_ofIsEmpty L]
    simp
  · rw [not_isEmpty_iff] at hΓ
    have : Inhabited Γ := Classical.inhabited_of_nonempty hΓ
    obtain ⟨n, U, V, _, hEq⟩ := (ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow L).mp hL
    refine ⟨n, U, V, ?_⟩
    simpa only [omegaPow'_eq_omegaPow] using hEq

/-- Every eventually regular context-free `ω`-language belongs to `LANG*`. -/
theorem isEventuallyRegCF_inLangStar {Γ : Type*} {L : ωLanguage Γ}
    (hL : IsEventuallyRegCF L) : InLangStar L := by
  rw [isEventuallyRegCF_iff] at hL
  rw [inLangStar_iff]
  obtain ⟨n, U, V, _, hEq⟩ := hL
  exact ⟨n, U, V, hEq⟩

/-! ### Staiger's theorem: `ωCF ⊆ LANG*` via valley decomposition of Büchi PDA runs -/

/-- A finite run segment of a Büchi pushdown automaton `M` consuming word `w`, moving from
`(q₀, st₀)` to `(q₁, st₁)`, and optionally visiting an accepting state. -/
private def PDAFinExec {State Γ StackSym : Type*} (M : BuchiPDA State Γ StackSym)
    (w : List Γ) (q₀ : State) (st₀ : List StackSym) (q₁ : State) (st₁ : List StackSym)
    (needAcc : Bool) : Prop :=
  ∃ (N : ℕ) (qs : ℕ → State) (sts : ℕ → List StackSym) (ps : ℕ → ℕ),
    qs 0 = q₀ ∧ sts 0 = st₀ ∧ ps 0 = 0 ∧
    qs N = q₁ ∧ sts N = st₁ ∧ ps N = w.length ∧
    (∀ t < N, ∃ (top : StackSym) (rest push : List StackSym),
      sts t = top :: rest ∧ sts (t + 1) = push ++ rest ∧
      ((ps (t + 1) = ps t ∧ ⟨qs t, none, top, qs (t + 1), push⟩ ∈ M.rules) ∨
       (∃ h : ps t < w.length, ps (t + 1) = ps t + 1 ∧
          ⟨qs t, some w[ps t], top, qs (t + 1), push⟩ ∈ M.rules))) ∧
    (needAcc = true → ∃ t ≤ N, qs t ∈ M.accept)

/-- Helper: in a `BuchiPDA.Run`, `pos` is monotone and steps by at most `1`. -/
private theorem pdaRun_pos_mono {State Γ StackSym : Type*} {M : BuchiPDA State Γ StackSym}
    {x : ωSequence Γ} (r : M.Run x) : Monotone r.pos :=
  monotone_nat_of_le_succ fun t => by
    obtain ⟨_, _, _, _, _, hstep⟩ := r.step_valid t
    rcases hstep with ⟨hp, _⟩ | ⟨hp, _⟩ <;> omega

/-- Helper: every stack along a `BuchiPDA.Run` is nonempty. -/
private theorem pdaRun_stack_ne_nil {State Γ StackSym : Type*} {M : BuchiPDA State Γ StackSym}
    {x : ωSequence Γ} (r : M.Run x) (t : ℕ) : r.stack t ≠ [] := by
  obtain ⟨top, rest, _, hst, _, _⟩ := r.step_valid t
  rw [hst]
  exact List.cons_ne_nil _ _

/-- Helper: if `r.stack t` stays at least as tall as `r.stack t₀ = A :: bot` on `[t₀, t₀ + d]`,
then `r.stack (t₀ + d)` decomposes as `pre ++ bot` with `pre ≠ []`. -/
private theorem pdaRun_stack_suffix_preserved {State Γ StackSym : Type*}
    {M : BuchiPDA State Γ StackSym} {x : ωSequence Γ} (r : M.Run x)
    {t₀ : ℕ} {A : StackSym} {bot : List StackSym}
    (h0 : r.stack t₀ = A :: bot)
    (hmin : ∀ d, (A :: bot).length ≤ (r.stack (t₀ + d)).length) :
    ∃ pre : ℕ → List StackSym,
      pre 0 = [A] ∧
      (∀ d, pre d ≠ [] ∧ r.stack (t₀ + d) = pre d ++ bot) ∧
      (∀ d, ∃ (top : StackSym) (rest push : List StackSym),
        pre d = top :: rest ∧ pre (d + 1) = push ++ rest ∧
        ((r.pos (t₀ + d + 1) = r.pos (t₀ + d) ∧
            ⟨r.state (t₀ + d), none, top, r.state (t₀ + d + 1), push⟩ ∈ M.rules) ∨
         (r.pos (t₀ + d + 1) = r.pos (t₀ + d) + 1 ∧
            ⟨r.state (t₀ + d), some (x (r.pos (t₀ + d))), top, r.state (t₀ + d + 1), push⟩ ∈
              M.rules))) := by
  have hex : ∀ d, ∃ pre : List StackSym, pre ≠ [] ∧ r.stack (t₀ + d) = pre ++ bot := by
    intro d
    induction d with
    | zero => exact ⟨[A], List.cons_ne_nil _ _, by simpa using h0⟩
    | succ d ih =>
      obtain ⟨pre, hne, hst⟩ := ih
      cases hpre : pre with
      | nil => exact absurd hpre hne
      | cons top rest' =>
        rw [hpre] at hst
        obtain ⟨top', rest, push, hst', hnext, _⟩ := r.step_valid (t₀ + d)
        rw [hst] at hst'
        simp only [List.cons_append, List.cons.injEq] at hst'
        rcases hst' with ⟨rfl, rfl⟩
        have hlen := hmin (d + 1)
        have hnext' : r.stack (t₀ + (d + 1)) = (push ++ rest') ++ bot := by
          simpa [Nat.add_assoc, List.append_assoc] using hnext
        refine ⟨push ++ rest', ?_, hnext'⟩
        intro hemp
        rw [hemp, List.nil_append] at hnext'
        rw [hnext'] at hlen
        simp at hlen
  choose pre hpre_ne hpre_eq using hex
  refine ⟨pre, ?_, fun d => ⟨hpre_ne d, hpre_eq d⟩, fun d => ?_⟩
  · have h0' := hpre_eq 0
    rw [Nat.add_zero, h0] at h0'
    exact List.append_cancel_right (by simpa using h0'.symm)
  · cases hpd : pre d with
    | nil => exact absurd hpd (hpre_ne d)
    | cons top rest' =>
      obtain ⟨top', rest, push, hst', hnext, hrule⟩ := r.step_valid (t₀ + d)
      have heq := hpre_eq d
      rw [hpd] at heq
      rw [heq] at hst'
      simp only [List.cons_append, List.cons.injEq] at hst'
      rcases hst' with ⟨rfl, rfl⟩
      have hnext_eq := hpre_eq (d + 1)
      have hnext' : r.stack (t₀ + (d + 1)) = (push ++ rest') ++ bot := by
        simpa [Nat.add_assoc, List.append_assoc] using hnext
      rw [hnext'] at hnext_eq
      exact ⟨top, rest', push, rfl, List.append_cancel_right hnext_eq.symm, hrule⟩

/-- Helper: given any `t₀`, there exists a valley time `t ≥ t₀` minimizing `(r.stack t).length`
over all `t' ≥ t₀`. -/
private theorem exists_valley_after {State Γ StackSym : Type*}
    {M : BuchiPDA State Γ StackSym} {x : ωSequence Γ} (r : M.Run x) (a : ℕ) :
    ∃ t ≥ a, ∀ t' ≥ a, (r.stack t).length ≤ (r.stack t').length := by
  classical
  have hex : ∃ m : ℕ, ∃ t ≥ a, (r.stack t).length = m := ⟨(r.stack a).length, a, le_rfl, rfl⟩
  let m := Nat.find hex
  obtain ⟨t, ht, htm⟩ := Nat.find_spec hex
  refine ⟨t, ht, fun t' ht' => ?_⟩
  rw [htm]
  exact Nat.find_min' hex ⟨t', ht', rfl⟩

/-- Staiger's theorem (1997; cited in Section 1.2 of `arXiv:0912.2625`):
every `ω`-context-free language belongs to `LANG*`. -/
theorem isOmegaCF_inLangStar {Γ : Type*} {L : ωLanguage Γ} (hL : IsOmegaCF L) :
    InLangStar L := by
  rw [isOmegaCF_iff] at hL
  rw [inLangStar_iff]
  obtain ⟨State, StackSym, hfinS, hfinK, M, rfl⟩ := hL
  let U : State × StackSym → Language Γ := fun p =>
    { u | ∃ bot : List StackSym, PDAFinExec M u M.initState [M.initStack] p.1 (p.2 :: bot) false }
  let V : State × StackSym → Language Γ := fun p =>
    { v | v ≠ [] ∧ ∃ β : List StackSym, PDAFinExec M v p.1 [p.2] p.1 (p.2 :: β) true }
  have hEq : M.language = ⨆ p : State × StackSym, U p * omegaPow' (V p) := by
    apply ωLanguage.mem_ext
    intro x
    rw [BuchiPDA.mem_language_iff, BuchiPDA.accepts_iff, ωLanguage.mem_iSup]
    constructor
    · rintro ⟨r, hacc⟩
      -- Construct strictly monotone valley sequence
      let nextVal : ℕ → ℕ := fun a => (exists_valley_after r a).choose
      have hnext_ge : ∀ a, a ≤ nextVal a := fun a => (exists_valley_after r a).choose_spec.1
      have hnext_min : ∀ a t', a ≤ t' → (r.stack (nextVal a)).length ≤ (r.stack t').length :=
        fun a => (exists_valley_after r a).choose_spec.2
      let val : ℕ → ℕ := Nat.rec (nextVal 0) (fun _ prev => nextVal (prev + 1))
      have hval_mono : StrictMono val := strictMono_nat_of_lt_succ fun k => by
        change val k < nextVal (val k + 1)
        have := hnext_ge (val k + 1)
        omega
      have hval_min : ∀ k t, val k ≤ t → (r.stack (val k)).length ≤ (r.stack t).length := by
        intro k t ht
        cases k with
        | zero => exact hnext_min 0 t (Nat.zero_le t)
        | succ k =>
          exact hnext_min (val k + 1) t (le_trans (hnext_ge (val k + 1)) ht)
      let headAt : ℕ → StackSym := fun k => (r.stack (val k)).head (pdaRun_stack_ne_nil r (val k))
      let color : ℕ → State × StackSym := fun k => (r.state (val k), headAt k)
      obtain ⟨p, hinf_fiber⟩ := Finite.exists_infinite_fiber color
      have hinf_set : (color ⁻¹' {p}).Infinite := Set.infinite_coe_iff.mp hinf_fiber
      let idx : ℕ → ℕ := Nat.nth (· ∈ color ⁻¹' {p})
      have hidx_mono : StrictMono idx := Nat.nth_strictMono hinf_set
      have hidx_mem : ∀ j, color (idx j) = p := fun j => Nat.nth_mem_of_infinite hinf_set j
      -- Pass to a subsequence advancing both input position and visiting `M.accept`
      have hstep_sub : ∀ j : ℕ, ∃ j' > j,
          r.pos (val (idx j)) < r.pos (val (idx j')) ∧
          ∃ t, val (idx j) ≤ t ∧ t ≤ val (idx j') ∧ r.state t ∈ M.accept := by
        intro j
        rw [Filter.frequently_atTop] at hacc
        obtain ⟨tacc, htacc_ge, htacc_mem⟩ := hacc (val (idx j))
        have hreads := r.reads_all
        rw [Filter.tendsto_atTop_atTop] at hreads
        obtain ⟨Tpos, hTpos⟩ := hreads (r.pos (val (idx j)) + 1)
        let M_bound := max tacc Tpos + val (idx j) + 1
        refine ⟨j + M_bound + 1, by omega, ?_, tacc, htacc_ge, ?_, htacc_mem⟩
        · have hge : Tpos ≤ val (idx (j + M_bound + 1)) := by
            have h1 : j + M_bound + 1 ≤ idx (j + M_bound + 1) := hidx_mono.id_le _
            have h2 : idx (j + M_bound + 1) ≤ val (idx (j + M_bound + 1)) := hval_mono.id_le _
            omega
          have := hTpos _ hge
          omega
        · have h1 : j + M_bound + 1 ≤ idx (j + M_bound + 1) := hidx_mono.id_le _
          have h2 : idx (j + M_bound + 1) ≤ val (idx (j + M_bound + 1)) := hval_mono.id_le _
          omega
      let sub : ℕ → ℕ := Nat.rec 0 (fun _ prev => (hstep_sub prev).choose)
      have hsub_gt : ∀ m, sub m < sub (m + 1) := fun m => (hstep_sub (sub m)).choose_spec.1
      have hsub_pos : ∀ m, r.pos (val (idx (sub m))) < r.pos (val (idx (sub (m + 1)))) :=
        fun m => (hstep_sub (sub m)).choose_spec.2.1
      have hsub_acc : ∀ m, ∃ t, val (idx (sub m)) ≤ t ∧ t ≤ val (idx (sub (m + 1))) ∧
          r.state t ∈ M.accept := fun m => (hstep_sub (sub m)).choose_spec.2.2
      let τ : ℕ → ℕ := fun m => val (idx (sub m))
      have hτ_mono : StrictMono τ :=
        hval_mono.comp (hidx_mono.comp (strictMono_nat_of_lt_succ hsub_gt))
      have hτ_state : ∀ m, r.state (τ m) = p.1 := fun m => congrArg Prod.fst (hidx_mem (sub m))
      have hτ_stack : ∀ m, ∃ bot, r.stack (τ m) = p.2 :: bot := fun m => by
        have hhd : headAt (idx (sub m)) = p.2 := congrArg Prod.snd (hidx_mem (sub m))
        cases hst : r.stack (τ m) with
        | nil => exact absurd hst (pdaRun_stack_ne_nil r (τ m))
        | cons hd tl =>
          refine ⟨tl, ?_⟩
          have : hd = p.2 := by
            simpa [headAt, τ, hst] using hhd
          rw [this]
      -- Prefix `u = x.take (r.pos (τ 0)) ∈ U p`
      refine ⟨p, ?_⟩
      rw [ωLanguage.mem_hmul]
      refine ⟨x.take (r.pos (τ 0)), ?_, x.drop (r.pos (τ 0)), ?_, take_append_drop_eq x _⟩
      · obtain ⟨bot0, hbot0⟩ := hτ_stack 0
        refine ⟨bot0, τ 0, r.state, r.stack, r.pos, r.init_state, r.init_stack, r.init_pos,
          hτ_state 0, hbot0, by simp [ωSequence.length_take], fun t ht => ?_, fun h => by cases h⟩
        obtain ⟨top, rest, push, hst, hnext, hrule⟩ := r.step_valid t
        refine ⟨top, rest, push, hst, hnext, ?_⟩
        rcases hrule with ⟨hp, hr⟩ | ⟨hp, hr⟩
        · exact Or.inl ⟨hp, hr⟩
        · right
          have hlt : r.pos t < r.pos (τ 0) := by
            have : r.pos (t + 1) ≤ r.pos (τ 0) := pdaRun_pos_mono r (by omega)
            omega
          have hlen : r.pos t < (x.take (r.pos (τ 0))).length := by
            simpa [ωSequence.length_take] using hlt
          refine ⟨hlen, hp, ?_⟩
          have hget : (x.take (r.pos (τ 0)))[r.pos t]'hlen = x (r.pos t) := by
            have hle' : r.pos t < (x.extract 0 (r.pos (τ 0))).length := by
              simp [ωSequence.length_extract, hlt]
            change (x.extract 0 (r.pos (τ 0)))[r.pos t]'hle' = _
            rw [ωSequence.get_extract (by omega), Nat.zero_add]
          rwa [hget]
      · -- Suffix `x.drop (r.pos (τ 0)) ∈ omegaPow' (V p)`
        rw [mem_omegaPow']
        let f : ℕ → ℕ := fun m => r.pos (τ m) - r.pos (τ 0)
        have hf_mono : StrictMono f := strictMono_nat_of_lt_succ fun m => by
          change r.pos (τ m) - r.pos (τ 0) < r.pos (τ (m + 1)) - r.pos (τ 0)
          have h0 : r.pos (τ 0) ≤ r.pos (τ m) :=
            pdaRun_pos_mono r (hτ_mono.monotone (Nat.zero_le m))
          have h1 : r.pos (τ m) < r.pos (τ (m + 1)) := hsub_pos m
          omega
        refine ⟨f, hf_mono, by simp [f], fun m => ?_⟩
        have h0 : r.pos (τ 0) ≤ r.pos (τ m) :=
          pdaRun_pos_mono r (hτ_mono.monotone (Nat.zero_le m))
        have h1 : r.pos (τ m) < r.pos (τ (m + 1)) := hsub_pos m
        have hextr : (x.drop (r.pos (τ 0))).extract (f m) (f (m + 1)) =
            x.extract (r.pos (τ m)) (r.pos (τ (m + 1))) := by
          rw [ωSequence.extract_drop]
          simp only [f, Nat.add_sub_cancel' h0, Nat.add_sub_cancel' (le_trans h0 h1.le)]
        rw [hextr]
        have hv_ne : x.extract (r.pos (τ m)) (r.pos (τ (m + 1))) ≠ [] := by
          rw [← List.length_pos_iff, ωSequence.length_extract]
          omega
        obtain ⟨bot_m, hbot_m⟩ := hτ_stack m
        obtain ⟨bot_m1, hbot_m1⟩ := hτ_stack (m + 1)
        have hmin_m : ∀ d, (p.2 :: bot_m).length ≤ (r.stack (τ m + d)).length := fun d => by
          rw [← hbot_m]
          exact hval_min (idx (sub m)) (τ m + d) (Nat.le_add_right _ _)
        obtain ⟨pre, hpre0, hpre_prop, hpre_step⟩ := pdaRun_stack_suffix_preserved r hbot_m hmin_m
        set N := τ (m + 1) - τ m
        have hτ_add : τ m + N = τ (m + 1) := Nat.add_sub_cancel' (hτ_mono (Nat.lt_succ_self m)).le
        have hpreN_ne : pre N ≠ [] := (hpre_prop N).1
        have hpreN_eq : r.stack (τ (m + 1)) = pre N ++ bot_m := by
          simpa [hτ_add] using (hpre_prop N).2
        cases hpreN : pre N with
        | nil => exact absurd hpreN hpreN_ne
        | cons hd β =>
          have hhd : hd = p.2 := by
            rw [hbot_m1, hpreN, List.cons_append] at hpreN_eq
            exact (List.cons.inj hpreN_eq).1.symm
          subst hhd
          refine ⟨hv_ne, β, N, fun d => r.state (τ m + d), pre,
            fun d => r.pos (τ m + d) - r.pos (τ m),
            hτ_state m, hpre0, by simp, ?_, hpreN, ?_, fun d hd_lt => ?_, fun _ => ?_⟩
          · dsimp only; rw [hτ_add, hτ_state (m + 1)]
          · dsimp only; rw [hτ_add, ωSequence.length_extract]
          · obtain ⟨top, rest, push, hpd, hpd1, hrule⟩ := hpre_step d
            refine ⟨top, rest, push, hpd, hpd1, ?_⟩
            have hge_pos : r.pos (τ m) ≤ r.pos (τ m + d) :=
              pdaRun_pos_mono r (Nat.le_add_right _ _)
            rcases hrule with ⟨hp, hr⟩ | ⟨hp, hr⟩
            · left
              refine ⟨?_, ?_⟩
              · change r.pos (τ m + (d + 1)) - r.pos (τ m) = r.pos (τ m + d) - r.pos (τ m)
                rw [← Nat.add_assoc, hp]
              · simpa [Nat.add_assoc] using hr
            · right
              have hlt_pos : r.pos (τ m + d) < r.pos (τ (m + 1)) := by
                have hle : r.pos (τ m + d + 1) ≤ r.pos (τ (m + 1)) :=
                  pdaRun_pos_mono r (by omega)
                omega
              have hlen : r.pos (τ m + d) - r.pos (τ m) <
                  (x.extract (r.pos (τ m)) (r.pos (τ (m + 1)))).length := by
                rw [ωSequence.length_extract]; omega
              refine ⟨hlen, ?_, ?_⟩
              · change r.pos (τ m + (d + 1)) - r.pos (τ m) = r.pos (τ m + d) - r.pos (τ m) + 1
                rw [← Nat.add_assoc, hp]; omega
              · have hget : (x.extract (r.pos (τ m)) (r.pos (τ (m + 1))))[
                    r.pos (τ m + d) - r.pos (τ m)]'hlen = x (r.pos (τ m + d)) := by
                  rw [ωSequence.get_extract (by omega), Nat.add_sub_cancel' hge_pos]
                simpa [hget, Nat.add_assoc] using hr
          · obtain ⟨t, ht1, ht2, htacc⟩ := hsub_acc m
            change τ m ≤ t at ht1
            change t ≤ τ (m + 1) at ht2
            refine ⟨t - τ m, by omega, ?_⟩
            simpa [Nat.add_sub_cancel' ht1] using htacc
    · -- Soundness: `u ++ω y` with `u ∈ U p` and `y ∈ omegaPow' (V p)` is accepted by `M`
      rintro ⟨p, hx⟩
      rw [ωLanguage.mem_hmul] at hx
      obtain ⟨u, ⟨bot0, N0, q0, st0, p0, hq0_0, hst0_0, hp0_0, hq0_N, hst0_N, hp0_N, h0_step, _⟩,
        y, hy, rfl⟩ := hx
      rw [mem_omegaPow'] at hy
      obtain ⟨f, hf_mono, hf0, hf_mem⟩ := hy
      have hseg_ex : ∀ m, ∃ (β : List StackSym) (Nm : ℕ) (qm : ℕ → State)
          (stm : ℕ → List StackSym) (pm : ℕ → ℕ),
          0 < Nm ∧ qm 0 = p.1 ∧ stm 0 = [p.2] ∧ pm 0 = 0 ∧
          qm Nm = p.1 ∧ stm Nm = p.2 :: β ∧ pm Nm = (y.extract (f m) (f (m + 1))).length ∧
          (∀ t < Nm, ∃ (top : StackSym) (rest push : List StackSym),
            stm t = top :: rest ∧ stm (t + 1) = push ++ rest ∧
            ((pm (t + 1) = pm t ∧ ⟨qm t, none, top, qm (t + 1), push⟩ ∈ M.rules) ∨
             (∃ h : pm t < (y.extract (f m) (f (m + 1))).length, pm (t + 1) = pm t + 1 ∧
                ⟨qm t, some (y.extract (f m) (f (m + 1)))[pm t], top, qm (t + 1), push⟩ ∈
                  M.rules))) ∧
          (∃ t ≤ Nm, qm t ∈ M.accept) := by
        intro m
        obtain ⟨hne, β, Nm, qm, stm, pm, h1, h2, h3, h4, h5, h6, hstep, hacc⟩ := hf_mem m
        have hNm_pos : 0 < Nm := by
          by_contra h0
          have hNm0 : Nm = 0 := by omega
          rw [hNm0, h3] at h6
          exact hne (List.eq_nil_of_length_eq_zero h6.symm)
        exact ⟨β, Nm, qm, stm, pm, hNm_pos, h1, h2, h3, h4, h5, h6, hstep, hacc rfl⟩
      choose β Nm qm stm pm hNm_pos hqm0 hstm0 hpm0 hqmN hstmN hpmN hm_step hm_acc using hseg_ex
      -- Cumulative time boundaries `T 0 = N0`, `T (m + 1) = T m + Nm m`
      let T : ℕ → ℕ := Nat.rec N0 (fun m acc => acc + Nm m)
      have hT_mono : StrictMono T := strictMono_nat_of_lt_succ fun m => by
        change T m < T m + Nm m
        exact Nat.lt_add_of_pos_right (hNm_pos m)
      -- Cumulative bottom stacks `B 0 = bot0`, `B (m + 1) = β m ++ B m`
      let B : ℕ → List StackSym := Nat.rec bot0 (fun m acc => β m ++ acc)
      -- Segment locator for any `t ≥ N0`
      have hseg_loc : ∀ t, N0 ≤ t → ∃ m, t < T (m + 1) := fun t _ =>
        ⟨t, Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (hT_mono.id_le (t + 1))⟩
      let segOf : ∀ t, N0 ≤ t → ℕ := fun t ht => Nat.find (hseg_loc t ht)
      have hseg_lt : ∀ t (ht : N0 ≤ t), t < T (segOf t ht + 1) :=
        fun t ht => Nat.find_spec (hseg_loc t ht)
      have hseg_ge : ∀ t (ht : N0 ≤ t), T (segOf t ht) ≤ t := by
        intro t ht
        cases h : segOf t ht with
        | zero => exact ht
        | succ m =>
          have hmin := Nat.find_min (hseg_loc t ht) (show m < segOf t ht by omega)
          exact Nat.le_of_not_lt hmin
      have hseg_unique : ∀ t (ht : N0 ≤ t) m, T m ≤ t → t < T (m + 1) → segOf t ht = m := by
        intro t ht m h1 h2
        have hu := hseg_lt t ht
        have hl := hseg_ge t ht
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : T (segOf t ht + 1) ≤ T m := hT_mono.monotone hlt
          omega
        · have : T (m + 1) ≤ T (segOf t ht) := hT_mono.monotone hgt
          omega
      -- Stitch together global run
      let gState : ℕ → State := fun t =>
        if ht : t < N0 then q0 t
        else qm (segOf t (not_lt.mp ht)) (t - T (segOf t (not_lt.mp ht)))
      let gStack : ℕ → List StackSym := fun t =>
        if ht : t < N0 then st0 t
        else stm (segOf t (not_lt.mp ht)) (t - T (segOf t (not_lt.mp ht))) ++
          B (segOf t (not_lt.mp ht))
      let gPos : ℕ → ℕ := fun t =>
        if ht : t < N0 then p0 t
        else u.length + f (segOf t (not_lt.mp ht)) +
          pm (segOf t (not_lt.mp ht)) (t - T (segOf t (not_lt.mp ht)))
      have hg_at_T : ∀ m, gState (T m) = p.1 ∧ gStack (T m) = p.2 :: B m ∧
          gPos (T m) = u.length + f m := by
        intro m
        have hge : N0 ≤ T m := hT_mono.monotone (Nat.zero_le m)
        have hnotlt : ¬ T m < N0 := not_lt.mpr hge
        have hsm : segOf (T m) hge = m :=
          hseg_unique (T m) hge m le_rfl (hT_mono (Nat.lt_succ_self m))
        simp only [gState, gStack, gPos, hnotlt, ↓reduceDIte, hsm, Nat.sub_self,
          hqm0, hstm0, hpm0, List.singleton_append, Nat.add_zero, and_self]
      let hrun : M.Run (u ++ω y) :=
        { state := gState
          stack := gStack
          pos := gPos
          init_state := by
            by_cases h0 : 0 < N0
            · simp [gState, h0, hq0_0]
            · have hN0 : N0 = 0 := by omega
              have hT0 : T 0 = 0 := hN0
              have := (hg_at_T 0).1
              rw [hT0] at this
              rw [this, ← hq0_N, hN0, hq0_0]
          init_stack := by
            by_cases h0 : 0 < N0
            · simp [gStack, h0, hst0_0]
            · have hN0 : N0 = 0 := by omega
              have hT0 : T 0 = 0 := hN0
              have := (hg_at_T 0).2.1
              rw [hT0] at this
              rw [this]
              change p.2 :: bot0 = [M.initStack]
              rw [← hst0_N, hN0, hst0_0]
          init_pos := by
            by_cases h0 : 0 < N0
            · simp [gPos, h0, hp0_0]
            · have hN0 : N0 = 0 := by omega
              have hT0 : T 0 = 0 := hN0
              have := (hg_at_T 0).2.2
              rw [hT0, hf0] at this
              rw [this, Nat.add_zero, ← hp0_N, hN0, hp0_0]
          step_valid := fun t => by
            by_cases ht : t < N0
            · obtain ⟨top, rest, push, hst, hnext, hrule⟩ := h0_step t ht
              have ht1_vals : gState (t + 1) = q0 (t + 1) ∧ gStack (t + 1) = st0 (t + 1) ∧
                  gPos (t + 1) = p0 (t + 1) := by
                by_cases ht1 : t + 1 < N0
                · simp [gState, gStack, gPos, ht1]
                · have heq : t + 1 = N0 := by omega
                  have h0' := hg_at_T 0
                  change gState N0 = p.1 ∧ gStack N0 = p.2 :: bot0 ∧ gPos N0 = u.length + f 0 at h0'
                  rw [heq, h0'.1, h0'.2.1, h0'.2.2, hf0, Nat.add_zero, hq0_N, hst0_N, hp0_N]
                  exact ⟨rfl, rfl, rfl⟩
              refine ⟨top, rest, push, by simp [gStack, ht, hst],
                by rw [ht1_vals.2.1, hnext], ?_⟩
              simp only [gState, gPos, ht, ↓reduceDIte, ht1_vals.1, ht1_vals.2.2]
              rcases hrule with ⟨hp, hr⟩ | ⟨hlt, hp, hr⟩
              · exact Or.inl ⟨hp, hr⟩
              · right
                refine ⟨hp, ?_⟩
                rwa [ωSequence.get_append_left (p0 t) u y hlt]
            · have hge : N0 ≤ t := not_lt.mp ht
              set m := segOf t hge
              have hlt_T : t < T (m + 1) := hseg_lt t hge
              have hge_T : T m ≤ t := hseg_ge t hge
              set d := t - T m
              have hd_lt : d < Nm m := by
                change t - T m < Nm m
                have : T (m + 1) = T m + Nm m := rfl
                omega
              obtain ⟨top, rest, push, hst, hnext, hrule⟩ := hm_step m d hd_lt
              have ht1_vals : gState (t + 1) = qm m (d + 1) ∧
                  gStack (t + 1) = stm m (d + 1) ++ B m ∧
                  gPos (t + 1) = u.length + f m + pm m (d + 1) := by
                have hnotlt1 : ¬ t + 1 < N0 := by omega
                by_cases hlt1 : t + 1 < T (m + 1)
                · have hsm1 : segOf (t + 1) (not_lt.mp hnotlt1) = m :=
                    hseg_unique (t + 1) (not_lt.mp hnotlt1) m (by omega) hlt1
                  have hd1 : t + 1 - T m = d + 1 := by omega
                  simp only [gState, gStack, gPos, hnotlt1, ↓reduceDIte, hsm1, hd1, and_self]
                · have heq : t + 1 = T (m + 1) := by omega
                  have hd1 : d + 1 = Nm m := by
                    have : T (m + 1) = T m + Nm m := rfl
                    omega
                  have hm1 := hg_at_T (m + 1)
                  rw [heq, hm1.1, hm1.2.1, hm1.2.2, hd1, hqmN m, hstmN m, hpmN m,
                    ωSequence.length_extract]
                  have hf_lt : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
                  refine ⟨rfl, ?_, by omega⟩
                  change p.2 :: (β m ++ B m) = (p.2 :: β m) ++ B m
                  simp
              refine ⟨top, rest ++ B m, push, ?_, ?_, ?_⟩
              · simp only [gStack, ht, ↓reduceDIte]
                change stm m d ++ B m = top :: (rest ++ B m)
                rw [hst, List.cons_append]
              · rw [ht1_vals.2.1, hnext, List.append_assoc]
              · simp only [gState, gPos, ht, ↓reduceDIte, ht1_vals.1, ht1_vals.2.2]
                change (u.length + f m + pm m (d + 1) = u.length + f m + pm m d ∧
                    ⟨qm m d, none, top, qm m (d + 1), push⟩ ∈ M.rules) ∨
                  (u.length + f m + pm m (d + 1) = u.length + f m + pm m d + 1 ∧
                    ⟨qm m d, some ((u ++ω y) (u.length + f m + pm m d)), top,
                      qm m (d + 1), push⟩ ∈ M.rules)
                rcases hrule with ⟨hp, hr⟩ | ⟨hlt_p, hp, hr⟩
                · exact Or.inl ⟨by omega, hr⟩
                · right
                  refine ⟨by omega, ?_⟩
                  have hget : (u ++ω y) (u.length + f m + pm m d) =
                      (y.extract (f m) (f (m + 1)))[pm m d]'hlt_p := by
                    rw [Nat.add_assoc, ωSequence.get_append_right]
                    rw [ωSequence.length_extract] at hlt_p
                    rw [ωSequence.get_extract hlt_p]
                  rwa [hget]
          reads_all := by
            rw [Filter.tendsto_atTop_atTop]
            intro b
            refine ⟨T b, fun t ht => ?_⟩
            have hge : N0 ≤ t := le_trans (hT_mono.monotone (Nat.zero_le b)) ht
            have hnotlt : ¬ t < N0 := not_lt.mpr hge
            have hbm : b ≤ segOf t hge := by
              by_contra hlt'
              push Not at hlt'
              have h1 : T (segOf t hge + 1) ≤ T b := hT_mono.monotone hlt'
              have h2 := hseg_lt t hge
              omega
            have hfb : b ≤ f (segOf t hge) := le_trans hbm (hf_mono.id_le _)
            simp only [gPos, hnotlt, ↓reduceDIte]
            omega }
      refine ⟨hrun, ?_⟩
      rw [Filter.frequently_atTop]
      intro K
      obtain ⟨d, hd_le, hd_acc⟩ := hm_acc K
      refine ⟨T K + d, ?_, ?_⟩
      · have : K ≤ T K := hT_mono.id_le K
        omega
      · by_cases hlt : d < Nm K
        · have hge : N0 ≤ T K + d :=
            le_trans (hT_mono.monotone (Nat.zero_le K)) (Nat.le_add_right _ _)
          have hnotlt : ¬ T K + d < N0 := not_lt.mpr hge
          have hsm : segOf (T K + d) hge = K :=
            hseg_unique (T K + d) hge K (Nat.le_add_right _ _) (by
              change T K + d < T K + Nm K; omega)
          change gState (T K + d) ∈ M.accept
          simpa [gState, hnotlt, hsm] using hd_acc
        · have hd_eq : d = Nm K := by omega
          have hTK1 : T K + d = T (K + 1) := by rw [hd_eq]
          change gState (T K + d) ∈ M.accept
          rw [hTK1, (hg_at_T (K + 1)).1]
          rw [hd_eq, hqmN K] at hd_acc
          exact hd_acc
  -- Reindex finite `State × StackSym` into `Fin n`
  have : Finite (State × StackSym) := inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (State × StackSym)
  refine ⟨n, fun i => U (e.symm i), fun i => V (e.symm i), ?_⟩
  rw [hEq]
  apply ωLanguage.mem_ext
  intro x
  simp only [ωLanguage.mem_iSup]
  exact ⟨fun ⟨p, hp⟩ => ⟨e p, by simpa using hp⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩

/-! ### Closure properties of context-free and `ωerCF` languages -/

/-- String homomorphism image of a language `L ⊆ Γ*` under `h : Γ → List Δ`. -/
def homImage {Γ Δ : Type*} (h : Γ → List Δ) (L : Language Γ) : Language Δ :=
  { w | ∃ u ∈ L, u.flatMap h = w }

theorem mem_homImage {Γ Δ : Type*} {h : Γ → List Δ} {L : Language Γ} {w : List Δ} :
    w ∈ homImage h L ↔ ∃ u ∈ L, u.flatMap h = w :=
  Iff.rfl

/-- Every regular language over a finite alphabet is context-free. -/
theorem isRegular_isContextFree {Γ : Type} [Finite Γ] {L : Language Γ} (hL : L.IsRegular) :
    L.IsContextFree := by
  rw [Cslib.Language.IsRegular.iff_dfa] at hL
  obtain ⟨State, hfinS, dfa, rfl⟩ := hL
  have : Fintype State := Fintype.ofFinite State
  have : Fintype Γ := Fintype.ofFinite Γ
  classical
  let stepRules : Finset (ContextFreeRule Γ State) :=
    (Finset.univ (α := State) ×ˢ Finset.univ (α := Γ)).image fun p =>
      ⟨p.1, [Symbol.terminal p.2, Symbol.nonterminal (dfa.tr p.1 p.2)]⟩
  let accRules : Finset (ContextFreeRule Γ State) :=
    (Finset.univ (α := State)).filter (· ∈ dfa.accept) |>.image fun s => ⟨s, []⟩
  let g : ContextFreeGrammar Γ :=
    { NT := State
      initial := dfa.start
      rules := stepRules ∪ accRules }
  refine ⟨g, ?_⟩
  have hmem_step : ∀ (s : State) (a : Γ),
      (⟨s, [Symbol.terminal a, Symbol.nonterminal (dfa.tr s a)]⟩ : ContextFreeRule Γ State) ∈
        g.rules := fun s a => Finset.mem_union_left _ <|
    Finset.mem_image.mpr
      ⟨(s, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  have hmem_acc : ∀ {s : State}, s ∈ dfa.accept →
      (⟨s, []⟩ : ContextFreeRule Γ State) ∈ g.rules := fun {s} hs => Finset.mem_union_right _ <|
    Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩
  -- Sentential forms from `[.nonterminal s]` are `u ++ [.nonterminal (mtr s u)]` or accepting `u`
  have hder_fwd : ∀ (s : State) (sf : List (Symbol Γ State)),
      g.Derives [.nonterminal s] sf →
      (∃ u : List Γ, sf = u.map .terminal ++ [.nonterminal (dfa.mtr s u)]) ∨
      (∃ u : List Γ, sf = u.map .terminal ∧ dfa.mtr s u ∈ dfa.accept) := by
    intro s sf hder
    induction hder with
    | refl => exact Or.inl ⟨[], by simp [FLTS.mtr_nil_eq]⟩
    | tail _ hprod ih =>
      obtain ⟨r, hr_mem, hr_rw⟩ := hprod
      obtain ⟨p, q, hpq_u, hpq_v⟩ := hr_rw.exists_parts
      rcases ih with ⟨u, hu⟩ | ⟨u, hu, _⟩
      · -- Only nonterminal in `u.map .terminal ++ [.nonterminal (dfa.mtr s u)]` is at the end
        have hp_eq : p = u.map .terminal ∧ q = [] ∧ r.input = dfa.mtr s u := by
          have hnt_not_in : Symbol.nonterminal r.input ∉ u.map .terminal := by
            simp
          have hlen_u : p.length = u.length := by
            have h1 := congrArg List.length (hu.symm.trans hpq_u)
            simp only [List.length_append, List.length_map, List.length_singleton] at h1
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hget := congrArg (fun l => l[p.length]?) (hu.symm.trans hpq_u)
              rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
                List.getElem?_eq_getElem hlt] at hget
              rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
              simp at hget
            · omega
          have htake := congrArg (List.take u.length) (hu.symm.trans hpq_u)
          rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
          rw [List.append_assoc, List.take_append_of_le_length (by omega),
            ← hlen_u, List.take_of_length_le le_rfl] at htake
          have hdrop := congrArg (List.drop u.length) (hu.symm.trans hpq_u)
          rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
            List.nil_append] at hdrop
          rw [List.append_assoc, List.drop_append_of_le_length (by omega),
            ← hlen_u, List.drop_of_length_le le_rfl, List.nil_append] at hdrop
          simp only [List.cons_append, List.nil_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hdrop
          exact ⟨htake.symm, hdrop.2.symm, hdrop.1.symm⟩
        rcases hp_eq with ⟨rfl, rfl, hrin⟩
        simp only [g, Finset.mem_union, stepRules, accRules, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, Finset.mem_filter, true_and, Prod.exists] at hr_mem
        rcases hr_mem with ⟨s', a, rfl⟩ | ⟨s', hs', rfl⟩
        · left
          dsimp only at hrin
          subst hrin
          refine ⟨u ++ [a], ?_⟩
          rw [hpq_v, FLTS.mtr_concat_eq]
          simp [List.map_append]
        · right
          dsimp only at hrin
          subst hrin
          refine ⟨u, ?_, hs'⟩
          simpa using hpq_v
      · exfalso
        have hmem := hr_rw.nonterminal_input_mem
        rw [hu] at hmem
        simp at hmem
  -- Backward: `dfa.mtr s u ∈ dfa.accept → g.Derives [.nonterminal s] (u.map .terminal)`
  have hder_bwd : ∀ (u : List Γ) (s : State),
      g.Derives [.nonterminal s] (u.map .terminal ++ [.nonterminal (dfa.mtr s u)]) := by
    intro u
    induction u with
    | nil =>
      intro s
      simp only [List.map_nil, List.nil_append, FLTS.mtr_nil_eq]
      exact ContextFreeGrammar.Derives.refl _
    | cons a u ih =>
      intro s
      have h1 : g.Produces [.nonterminal s] [.terminal a, .nonterminal (dfa.tr s a)] :=
        ⟨_, hmem_step s a, ContextFreeRule.Rewrites.input_output⟩
      have h2 := (ih (dfa.tr s a)).append_left [.terminal a]
      have hmtr : dfa.mtr s (a :: u) = dfa.mtr (dfa.tr s a) u := by
        have h := FLTS.mtr_append_eq (flts := dfa.toFLTS) (s := s) (μs1 := [a]) (μs2 := u)
        have ha : dfa.mtr s [a] = dfa.tr s a := by
          simpa [FLTS.mtr_nil_eq] using
            FLTS.mtr_concat_eq (flts := dfa.toFLTS) (s := s) (μs := []) (μ := a)
        simpa [ha] using h
      rw [hmtr]
      simpa using h1.trans_derives h2
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change g.Derives [.nonterminal dfa.start] (w.map .terminal) ↔ dfa.mtr dfa.start w ∈ dfa.accept
  constructor
  · intro hder
    rcases hder_fwd dfa.start _ hder with ⟨u, hu⟩ | ⟨u, hu, hacc⟩
    · exfalso
      have hmem : Symbol.nonterminal (dfa.mtr dfa.start u) ∈ w.map .terminal := by
        rw [hu]; simp
      simp at hmem
    · have hwu : w = u := List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hu
      rwa [hwu]
  · intro hacc
    have h1 := hder_bwd w dfa.start
    have h2 : g.Produces (w.map .terminal ++ [.nonterminal (dfa.mtr dfa.start w)])
        (w.map .terminal ++ []) :=
      ⟨_, hmem_acc hacc, (ContextFreeRule.Rewrites.input_output).append_left _⟩
    simpa using h1.trans_produces h2

/-- Helper: a singleton language `{u}` is context-free. -/
theorem isContextFree_singleton {Γ : Type*} (u : List Γ) :
    ({u} : Language Γ).IsContextFree := by
  let r0 : ContextFreeRule Γ Unit := ⟨(), u.map .terminal⟩
  let g : ContextFreeGrammar Γ := ⟨Unit, (), {r0}⟩
  refine ⟨g, ?_⟩
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change g.Derives [.nonterminal ()] (w.map .terminal) ↔ w = u
  constructor
  · intro hder
    rcases hder.eq_or_head with heq | ⟨v, ⟨r, hr, hrw⟩, hder'⟩
    · have := congrArg (·.head?) heq
      cases w <;> simp at this
    · rw [Finset.mem_singleton] at hr
      subst hr
      obtain ⟨p, q, hpq_u, hpq_v⟩ := hrw.exists_parts
      have hp0 : p = [] ∧ q = [] := by
        cases p with
        | nil => simp only [List.nil_append, List.cons_append, List.cons.injEq] at hpq_u
                 exact ⟨rfl, hpq_u.2.symm⟩
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hpq_u
          have := congrArg List.length hpq_u.2
          simp at this
      rcases hp0 with ⟨rfl, rfl⟩
      simp only [List.nil_append, List.append_nil, r0] at hpq_v
      subst hpq_v
      rcases hder'.eq_or_head with heq | ⟨v', ⟨r', _, hrw'⟩, _⟩
      · exact (List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) heq).symm
      · exfalso
        have hmem := hrw'.nonterminal_input_mem
        simp at hmem
  · rintro rfl
    exact ContextFreeGrammar.Produces.single
      ⟨r0, Finset.mem_singleton_self _, ContextFreeRule.Rewrites.input_output⟩

/-- Lifting a symbol list along a string homomorphism `h : Γ → List Δ` on terminals. -/
private def liftHomSymbols {Γ Δ N : Type*} (h : Γ → List Δ) :
    List (Symbol Γ N) → List (Symbol Δ N) :=
  List.flatMap fun
    | .terminal a => (h a).map .terminal
    | .nonterminal A => [.nonterminal A]

private theorem liftHomSymbols_append {Γ Δ N : Type*} (h : Γ → List Δ)
    (s₁ s₂ : List (Symbol Γ N)) :
    liftHomSymbols h (s₁ ++ s₂) = liftHomSymbols h s₁ ++ liftHomSymbols h s₂ :=
  List.flatMap_append

private theorem liftHomSymbols_map_terminal {Γ Δ N : Type*} (h : Γ → List Δ) (u : List Γ) :
    liftHomSymbols h (u.map (.terminal : Γ → Symbol Γ N)) = (u.flatMap h).map .terminal := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons, List.flatMap_cons, List.map_append]
    change (h a).map .terminal ++ liftHomSymbols h (u.map .terminal) = _
    rw [ih]

/-- Splitting `liftHomSymbols h s = p' ++ [.nonterminal A] ++ q'` lifts back to `s`. -/
private theorem liftHomSymbols_split_nonterminal {Γ Δ N : Type*} (h : Γ → List Δ)
    {s : List (Symbol Γ N)} {p' q' : List (Symbol Δ N)} {A : N}
    (heq : liftHomSymbols h s = p' ++ [.nonterminal A] ++ q') :
    ∃ p q : List (Symbol Γ N),
      s = p ++ [.nonterminal A] ++ q ∧ liftHomSymbols h p = p' ∧ liftHomSymbols h q = q' := by
  induction s generalizing p' with
  | nil =>
    simp [liftHomSymbols] at heq
  | cons x xs ih =>
    cases x with
    | terminal a =>
      simp only [liftHomSymbols, List.flatMap_cons] at heq
      have hlen : (h a).length ≤ p'.length := by
        by_contra hlt
        push Not at hlt
        have hget := congrArg (fun l => l[p'.length]?) heq
        rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
          List.getElem?_eq_getElem hlt] at hget
        rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
        simp at hget
      have htake := congrArg (List.take (h a).length) heq
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake
      rw [List.append_assoc, List.take_append_of_le_length hlen] at htake
      have hdrop := congrArg (List.drop (h a).length) heq
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append] at hdrop
      rw [List.append_assoc, List.drop_append_of_le_length hlen] at hdrop
      obtain ⟨p, q, hxs, hp, hq⟩ := ih (by simpa [liftHomSymbols, List.append_assoc] using hdrop)
      refine ⟨.terminal a :: p, q, by simp [hxs], ?_, hq⟩
      change (h a).map .terminal ++ liftHomSymbols h p = p'
      rw [hp, htake, List.take_append_drop]
    | nonterminal B =>
      simp only [liftHomSymbols, List.flatMap_cons, List.singleton_append] at heq
      cases p' with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at heq
        rcases heq with ⟨rfl, hq⟩
        exact ⟨[], xs, rfl, rfl, hq⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, htail⟩
        obtain ⟨p, q, hxs, hp, hq⟩ := ih htail
        refine ⟨.nonterminal B :: p, q, by simp [hxs], ?_, hq⟩
        change Symbol.nonterminal B :: liftHomSymbols h p = _
        rw [hp]

/-- Context-free languages are closed under string homomorphisms. -/
theorem isContextFree_homImage {Γ Δ : Type*} (h : Γ → List Δ) {L : Language Γ}
    (hL : L.IsContextFree) : (homImage h L).IsContextFree := by
  obtain ⟨g, rfl⟩ := hL
  classical
  let mapRule : ContextFreeRule Γ g.NT → ContextFreeRule Δ g.NT :=
    fun r => ⟨r.input, liftHomSymbols h r.output⟩
  let g' : ContextFreeGrammar Δ :=
    { NT := g.NT
      initial := g.initial
      rules := g.rules.image mapRule }
  refine ⟨g', ?_⟩
  have hfwd : ∀ s t, g.Derives s t → g'.Derives (liftHomSymbols h s) (liftHomSymbols h t) := by
    intro s t hder
    induction hder with
    | refl => exact ContextFreeGrammar.Derives.refl _
    | tail _ hprod ih =>
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ih.trans_produces ⟨mapRule r, Finset.mem_image_of_mem _ hr, ?_⟩
      rw [liftHomSymbols_append, liftHomSymbols_append, liftHomSymbols_append,
        liftHomSymbols_append]
      exact ContextFreeRule.rewrites_of_exists_parts (mapRule r)
        (liftHomSymbols h p) (liftHomSymbols h q)
  have hbwd : ∀ s t', g'.Derives (liftHomSymbols h s) t' →
      ∃ t, g.Derives s t ∧ liftHomSymbols h t = t' := by
    intro s t' hder
    have : ∀ s' t', g'.Derives s' t' →
        ∀ s, liftHomSymbols h s = s' → ∃ t, g.Derives s t ∧ liftHomSymbols h t = t' := by
      intro s' t' hder'
      induction hder' with
      | refl => intro s hs; exact ⟨s, .refl _, hs⟩
      | tail _ hprod ih =>
        intro s hs
        obtain ⟨t₁, hst₁, ht₁⟩ := ih s hs
        obtain ⟨r', hr', hrw⟩ := hprod
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hr'
        obtain ⟨p', q', hpq_u, hpq_v⟩ := hrw.exists_parts
        rw [← ht₁] at hpq_u
        obtain ⟨p, q, ht₁_eq, rfl, rfl⟩ := liftHomSymbols_split_nonterminal h hpq_u
        refine ⟨p ++ r.output ++ q, ?_, ?_⟩
        · exact hst₁.trans_produces ⟨r, hr, by
            rw [ht₁_eq]
            exact ContextFreeRule.rewrites_of_exists_parts r p q⟩
        · rw [hpq_v, liftHomSymbols_append, liftHomSymbols_append]
    exact this _ _ hder s rfl
  ext w
  rw [ContextFreeGrammar.mem_language_iff, mem_homImage]
  constructor
  · intro hder
    have hder' : g'.Derives (liftHomSymbols h [.nonterminal g.initial]) (w.map .terminal) := hder
    obtain ⟨t, hgt, ht_eq⟩ := hbwd [.nonterminal g.initial] (w.map .terminal) hder'
    -- `t` has no nonterminals because `liftHomSymbols h t = w.map .terminal`
    have hno_nt : ∀ sym ∈ t, ∃ a : Γ, sym = .terminal a := by
      intro sym hsym
      cases sym with
      | terminal a => exact ⟨a, rfl⟩
      | nonterminal A =>
        exfalso
        have hmem : Symbol.nonterminal A ∈ liftHomSymbols h t := by
          rw [liftHomSymbols, List.mem_flatMap]
          exact ⟨.nonterminal A, hsym, by simp⟩
        rw [ht_eq] at hmem
        simp at hmem
    have hex_u : ∃ u : List Γ, t = u.map .terminal := by
      clear hgt ht_eq
      induction t with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        obtain ⟨a, rfl⟩ := hno_nt x (List.mem_cons_self ..)
        obtain ⟨u, rfl⟩ := ih (fun sym hsym => hno_nt sym (List.mem_cons_of_mem _ hsym))
        exact ⟨a :: u, rfl⟩
    obtain ⟨u, rfl⟩ := hex_u
    refine ⟨u, hgt, ?_⟩
    rw [liftHomSymbols_map_terminal] at ht_eq
    exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) ht_eq
  · rintro ⟨u, hu, rfl⟩
    have := hfwd [.nonterminal g.initial] (u.map .terminal) hu
    rwa [liftHomSymbols_map_terminal] at this

/-- Context-free languages are closed under concatenation. -/
theorem isContextFree_mul {Γ : Type*} {L₁ L₂ : Language Γ}
    (h₁ : L₁.IsContextFree) (h₂ : L₂.IsContextFree) : (L₁ * L₂).IsContextFree := by
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  classical
  let mapL : Symbol Γ g₁.NT → Symbol Γ (Option (g₁.NT ⊕ g₂.NT)) :=
    fun s => match s with
      | .terminal a => .terminal a
      | .nonterminal A => .nonterminal (some (Sum.inl A))
  let mapR : Symbol Γ g₂.NT → Symbol Γ (Option (g₁.NT ⊕ g₂.NT)) :=
    fun s => match s with
      | .terminal a => .terminal a
      | .nonterminal B => .nonterminal (some (Sum.inr B))
  let rInit : ContextFreeRule Γ (Option (g₁.NT ⊕ g₂.NT)) :=
    ⟨none, [.nonterminal (some (Sum.inl g₁.initial)), .nonterminal (some (Sum.inr g₂.initial))]⟩
  let rulesL : Finset (ContextFreeRule Γ (Option (g₁.NT ⊕ g₂.NT))) :=
    g₁.rules.image fun r => ⟨some (Sum.inl r.input), r.output.map mapL⟩
  let rulesR : Finset (ContextFreeRule Γ (Option (g₁.NT ⊕ g₂.NT))) :=
    g₂.rules.image fun r => ⟨some (Sum.inr r.input), r.output.map mapR⟩
  let g : ContextFreeGrammar Γ :=
    { NT := Option (g₁.NT ⊕ g₂.NT)
      initial := none
      rules := insert rInit (rulesL ∪ rulesR) }
  refine ⟨g, ?_⟩
  have hL_der : ∀ s t, g₁.Derives s t → g.Derives (s.map mapL) (t.map mapL) := by
    intro s t hder
    induction hder with
    | refl => exact .refl _
    | tail _ hprod ih =>
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ih.trans_produces ⟨⟨some (Sum.inl r.input), r.output.map mapL⟩,
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)), ?_⟩
      simpa [List.map_append, mapL] using
        ContextFreeRule.rewrites_of_exists_parts
          ⟨some (Sum.inl r.input), r.output.map mapL⟩ (p.map mapL) (q.map mapL)
  have hR_der : ∀ s t, g₂.Derives s t → g.Derives (s.map mapR) (t.map mapR) := by
    intro s t hder
    induction hder with
    | refl => exact .refl _
    | tail _ hprod ih =>
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      refine ih.trans_produces ⟨⟨some (Sum.inr r.input), r.output.map mapR⟩,
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)), ?_⟩
      simpa [List.map_append, mapR] using
        ContextFreeRule.rewrites_of_exists_parts
          ⟨some (Sum.inr r.input), r.output.map mapR⟩ (p.map mapR) (q.map mapR)
  have hsplit_der : ∀ sf,
      g.Derives [.nonterminal (some (Sum.inl g₁.initial)),
        .nonterminal (some (Sum.inr g₂.initial))] sf →
      ∃ s₁ s₂, g₁.Derives [.nonterminal g₁.initial] s₁ ∧
        g₂.Derives [.nonterminal g₂.initial] s₂ ∧
        sf = s₁.map mapL ++ s₂.map mapR := by
    intro sf hder
    induction hder with
    | refl => exact ⟨[.nonterminal g₁.initial], [.nonterminal g₂.initial], .refl _, .refl _, rfl⟩
    | tail _ hprod ih =>
      obtain ⟨s₁, s₂, hs₁, hs₂, hsf⟩ := ih
      obtain ⟨r, hr, hrw⟩ := hprod
      obtain ⟨p, q, hpq_u, hpq_v⟩ := hrw.exists_parts
      rw [hsf] at hpq_u
      simp only [g, Finset.mem_insert, Finset.mem_union, rulesL, rulesR, Finset.mem_image] at hr
      rcases hr with rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
      · exfalso
        have hmem : Symbol.nonterminal none ∈ s₁.map mapL ++ s₂.map mapR := by
          rw [hpq_u]; simp [rInit]
        rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · obtain ⟨x, _, hx⟩ := List.mem_map.mp h1
          cases x <;> simp [mapL] at hx
        · obtain ⟨x, _, hx⟩ := List.mem_map.mp h2
          cases x <;> simp [mapR] at hx
      · -- Rule in `rulesL` can only match inside `s₁.map mapL`
        have hlen : p.length < s₁.length := by
          by_contra hge
          push Not at hge
          have hget := congrArg (fun l => l[p.length]?) hpq_u
          rw [List.getElem?_append_right (by simp [hge]), List.length_map] at hget
          rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
          simp only [Nat.sub_self] at hget
          have hmem : Symbol.nonterminal (some (Sum.inl r₁.input)) ∈ s₂.map mapR :=
            List.mem_of_getElem? hget
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem
          cases x <;> simp [mapR] at hx
        have hsplit1 : ∃ p₁ q₁, s₁ = p₁ ++ [.nonterminal r₁.input] ++ q₁ ∧
            p = p₁.map mapL ∧ q = q₁.map mapL ++ s₂.map mapR := by
          refine ⟨s₁.take p.length, s₁.drop (p.length + 1), ?_, ?_, ?_⟩
          · have hget := congrArg (fun l => l[p.length]?) hpq_u
            rw [List.getElem?_append_left (by simp [hlen]), List.getElem?_map,
              List.getElem?_eq_getElem hlen] at hget
            rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
            simp only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
            have hx : s₁[p.length]'hlen = .nonterminal r₁.input := by
              cases h : s₁[p.length]'hlen with
              | terminal a => simp [h, mapL] at hget
              | nonterminal A => simp [h, mapL] at hget; simp [hget]
            have hrec : s₁ = s₁.take p.length ++ [s₁[p.length]'hlen] ++ s₁.drop (p.length + 1) := by
              simp [List.take_append_getElem]
            simpa [hx] using hrec
          · have htake := congrArg (List.take p.length) hpq_u
            rw [List.take_append_of_le_length (by simp [hlen.le]), ← List.map_take] at htake
            rw [List.append_assoc, List.take_append_of_le_length le_rfl,
              List.take_of_length_le le_rfl] at htake
            exact htake.symm
          · have hdrop := congrArg (List.drop (p.length + 1)) hpq_u
            rw [List.drop_append_of_le_length (by simp; omega), ← List.map_drop] at hdrop
            have hdrop_r : (p ++ [Symbol.nonterminal (some (Sum.inl r₁.input))] ++ q).drop
                (p.length + 1) = q := by
              rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
                List.nil_append]
            rw [hdrop_r] at hdrop
            exact hdrop.symm
        obtain ⟨p₁, q₁, hs₁_eq, hp_eq, hq_eq⟩ := hsplit1
        refine ⟨p₁ ++ r₁.output ++ q₁, s₂, hs₁.trans_produces ⟨r₁, hr₁, by
          rw [hs₁_eq]; exact ContextFreeRule.rewrites_of_exists_parts r₁ p₁ q₁⟩, hs₂, ?_⟩
        rw [hpq_v, hp_eq, hq_eq]
        simp [List.map_append, List.append_assoc]
      · -- Rule in `rulesR` can only match inside `s₂.map mapR`
        have hlen : s₁.length ≤ p.length := by
          by_contra hlt
          push Not at hlt
          have hget := congrArg (fun l => l[p.length]?) hpq_u
          rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
            List.getElem?_eq_getElem hlt] at hget
          rw [List.append_assoc, List.getElem?_append_right le_rfl] at hget
          simp only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero] at hget
          cases h : s₁[p.length]'hlt <;> simp [h, mapL] at hget
        set k := p.length - s₁.length
        have hdrop_s1 := congrArg (List.drop s₁.length) hpq_u
        rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
          List.nil_append] at hdrop_s1
        rw [List.append_assoc, List.drop_append_of_le_length (by omega)] at hdrop_s1
        have hk_lt : k < s₂.length := by
          have h1 := congrArg List.length hdrop_s1
          simp only [List.length_map, List.length_append, List.length_drop,
            List.length_cons, List.length_nil] at h1
          omega
        have hsplit2 : ∃ p₂ q₂, s₂ = p₂ ++ [.nonterminal r₂.input] ++ q₂ ∧
            p = s₁.map mapL ++ p₂.map mapR ∧ q = q₂.map mapR := by
          refine ⟨s₂.take k, s₂.drop (k + 1), ?_, ?_, ?_⟩
          · have hget := congrArg (fun l => l[k]?) hdrop_s1
            rw [List.getElem?_map, List.getElem?_eq_getElem hk_lt] at hget
            rw [List.getElem?_append_right (by simp [k])] at hget
            simp only [k, List.length_drop, Nat.sub_self, List.singleton_append,
              List.getElem?_cons_zero] at hget
            have hx : s₂[k]'hk_lt = .nonterminal r₂.input := by
              cases h : s₂[k]'hk_lt with
              | terminal a => simp [k, h, mapR] at hget
              | nonterminal B =>
                simp only [k, h, mapR, Option.map_some, Option.some.injEq,
                  Symbol.nonterminal.injEq, Sum.inr.injEq] at hget
                rw [hget]
            have hrec : s₂ = s₂.take k ++ [s₂[k]'hk_lt] ++ s₂.drop (k + 1) := by
              simp [List.take_append_getElem]
            simpa [hx] using hrec
          · have htake1 := congrArg (List.take s₁.length) hpq_u
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)] at htake1
            rw [List.append_assoc, List.take_append_of_le_length hlen] at htake1
            have htake2 := congrArg (List.take k) hdrop_s1
            rw [← List.map_take] at htake2
            rw [List.take_append_of_le_length (by simp [k]),
              List.take_of_length_le (l := p.drop s₁.length) (by simp [k])] at htake2
            rw [← List.take_append_drop s₁.length p, ← htake1, ← htake2]
          · have hdrop2 := congrArg (List.drop (k + 1)) hdrop_s1
            rw [← List.map_drop] at hdrop2
            rw [← List.append_assoc, List.drop_append_of_le_length (by simp [k]),
              List.drop_of_length_le (l := p.drop s₁.length ++ _) (by simp [k]),
              List.nil_append] at hdrop2
            exact hdrop2.symm
        obtain ⟨p₂, q₂, hs₂_eq, hp_eq, hq_eq⟩ := hsplit2
        refine ⟨s₁, p₂ ++ r₂.output ++ q₂, hs₁, hs₂.trans_produces ⟨r₂, hr₂, by
          rw [hs₂_eq]; exact ContextFreeRule.rewrites_of_exists_parts r₂ p₂ q₂⟩, ?_⟩
        rw [hpq_v, hp_eq, hq_eq]
        simp [List.map_append, List.append_assoc]
  have hmapL_term : ∀ l : List Γ, (l.map .terminal).map mapL = l.map .terminal := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [mapL, ih]
  have hmapR_term : ∀ l : List Γ, (l.map .terminal).map mapR = l.map .terminal := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [mapR, ih]
  ext w
  rw [ContextFreeGrammar.mem_language_iff, Language.mem_mul]
  constructor
  · intro hder
    rcases hder.eq_or_head with heq | ⟨v, ⟨r, hr, hrw⟩, hder'⟩
    · have := congrArg (·.head?) heq
      cases w <;> simp at this
    · obtain ⟨p, q, hpq_u, hpq_v⟩ := hrw.exists_parts
      have hp0 : p = [] ∧ q = [] ∧ r.input = none := by
        cases p with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq,
            Symbol.nonterminal.injEq] at hpq_u
          exact ⟨rfl, hpq_u.2.symm, hpq_u.1.symm⟩
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at hpq_u
          have := congrArg List.length hpq_u.2
          simp at this
      rcases hp0 with ⟨rfl, rfl, hrin⟩
      simp only [g, Finset.mem_insert, Finset.mem_union, rulesL, rulesR, Finset.mem_image] at hr
      rcases hr with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [List.nil_append, List.append_nil, rInit] at hpq_v
        subst hpq_v
        obtain ⟨s₁, s₂, hs₁, hs₂, hsf⟩ := hsplit_der _ hder'
        have hterm1 : ∃ u₁ : List Γ, s₁ = u₁.map .terminal := by
          have hall : ∀ sym ∈ s₁, ∃ a, sym = .terminal a := by
            intro sym hsym
            cases sym with
            | terminal a => exact ⟨a, rfl⟩
            | nonterminal A =>
              exfalso
              have hmem : (Symbol.nonterminal (some (Sum.inl A)) : Symbol Γ g.NT) ∈
                  w.map .terminal := by
                rw [hsf]; exact List.mem_append_left _ (List.mem_map_of_mem hsym)
              simp at hmem
          clear hs₁ hs₂ hsf
          induction s₁ with
          | nil => exact ⟨[], rfl⟩
          | cons x xs ih =>
            obtain ⟨a, rfl⟩ := hall x (List.mem_cons_self ..)
            obtain ⟨u₁, rfl⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
            exact ⟨a :: u₁, rfl⟩
        have hterm2 : ∃ u₂ : List Γ, s₂ = u₂.map .terminal := by
          have hall : ∀ sym ∈ s₂, ∃ a, sym = .terminal a := by
            intro sym hsym
            cases sym with
            | terminal a => exact ⟨a, rfl⟩
            | nonterminal B =>
              exfalso
              have hmem : (Symbol.nonterminal (some (Sum.inr B)) : Symbol Γ g.NT) ∈
                  w.map .terminal := by
                rw [hsf]; exact List.mem_append_right _ (List.mem_map_of_mem hsym)
              simp at hmem
          clear hs₁ hs₂ hsf
          induction s₂ with
          | nil => exact ⟨[], rfl⟩
          | cons x xs ih =>
            obtain ⟨a, rfl⟩ := hall x (List.mem_cons_self ..)
            obtain ⟨u₂, rfl⟩ := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
            exact ⟨a :: u₂, rfl⟩
        obtain ⟨u₁, rfl⟩ := hterm1
        obtain ⟨u₂, rfl⟩ := hterm2
        refine ⟨u₁, hs₁, u₂, hs₂, ?_⟩
        have hmap : (u₁ ++ u₂).map (.terminal : Γ → Symbol Γ (Option (g₁.NT ⊕ g₂.NT))) =
            w.map .terminal := by
          rw [hsf, hmapL_term, hmapR_term, List.map_append]
        exact List.map_injective_iff.mpr (fun _ _ h => Symbol.terminal.inj h) hmap
      · simp at hrin
      · simp at hrin
  · rintro ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have h0 : g.Produces [.nonterminal none]
        [.nonterminal (some (Sum.inl g₁.initial)), .nonterminal (some (Sum.inr g₂.initial))] :=
      ⟨rInit, Finset.mem_insert_self _ _, ContextFreeRule.Rewrites.input_output⟩
    have h1 := (hL_der _ _ hu₁).append_right [.nonterminal (some (Sum.inr g₂.initial))]
    have h2 := (hR_der _ _ hu₂).append_left ((u₁.map .terminal).map mapL)
    have hcomb := h0.trans_derives (h1.trans h2)
    rw [hmapL_term, hmapR_term, ← List.map_append] at hcomb
    exact hcomb

/-- Every `ω`-regular language over a finite alphabet is in `ωerCF`. -/
theorem isRegular_isEventuallyRegCF {Γ : Type} [Finite Γ] {L : ωLanguage Γ} (hL : L.IsRegular) :
    IsEventuallyRegCF L := by
  rw [isEventuallyRegCF_iff]
  by_cases hΓ : IsEmpty Γ
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, ?_⟩
    rw [ωLanguage.eq_bot_ofIsEmpty L]
    simp
  · rw [not_isEmpty_iff] at hΓ
    have : Inhabited Γ := Classical.inhabited_of_nonempty hΓ
    obtain ⟨n, U, V, hUV, hEq⟩ := (ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow L).mp hL
    refine ⟨n, U, V, fun i => ⟨isRegular_isContextFree (hUV i).1, (hUV i).2⟩, ?_⟩
    simpa only [omegaPow'_eq_omegaPow] using hEq

/-- `ωerCF` is closed under binary union. -/
theorem IsEventuallyRegCF.sup {Γ : Type*} {L₁ L₂ : ωLanguage Γ}
    (h₁ : IsEventuallyRegCF L₁) (h₂ : IsEventuallyRegCF L₂) :
    IsEventuallyRegCF (L₁ ⊔ L₂) := by
  rw [isEventuallyRegCF_iff] at h₁ h₂ ⊢
  obtain ⟨n₁, U₁, V₁, hUV₁, rfl⟩ := h₁
  obtain ⟨n₂, U₂, V₂, hUV₂, rfl⟩ := h₂
  let e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let U : Fin (n₁ + n₂) → Language Γ := fun i => Sum.elim U₁ U₂ (e.symm i)
  let V : Fin (n₁ + n₂) → Language Γ := fun i => Sum.elim V₁ V₂ (e.symm i)
  refine ⟨n₁ + n₂, U, V, fun i => by
    cases h : e.symm i with
    | inl j => simp [U, V, h, hUV₁ j]
    | inr j => simp [U, V, h, hUV₂ j], ?_⟩
  apply ωLanguage.mem_ext
  intro x
  rw [ωLanguage.mem_sup, ωLanguage.mem_iSup, ωLanguage.mem_iSup, ωLanguage.mem_iSup]
  constructor
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨e (Sum.inl j), by simpa [U, V] using hj⟩
    · exact ⟨e (Sum.inr j), by simpa [U, V] using hj⟩
  · rintro ⟨i, hi⟩
    cases h : e.symm i with
    | inl j => exact Or.inl ⟨j, by simpa [U, V, h] using hi⟩
    | inr j => exact Or.inr ⟨j, by simpa [U, V, h] using hi⟩


end Papers.arxiv_0912_2625
