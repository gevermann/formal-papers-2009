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

public import Papers.arxiv_0912_3429.InfiniteModel
public import Papers.arxiv_0912_3429.NspaceMachine

/-!
# Soundness of the Exponential-Space `ABB` Decision Procedure

This module proves the soundness direction of Lemma `lemma:completeness` (Section 4 of
`arXiv:0912.3429`): if `abbMachine` accepts `encFormula φ` from `startState φ`, then `φ` is
satisfiable over an initial prefix of `ℕ`.

## Main definitions

* `Papers.arxiv_0912_3429.bvValid`: validity predicate for atom bitvectors over `ClosureTable`.
* `Papers.arxiv_0912_3429.bvToFinset`: decoding a bitvector into a `Finset (Atom φ)`.

## Main results

* `Papers.arxiv_0912_3429.checkPairAt_iff`: exact bit-level equivalence between `checkPairAt`
  and the local `ShadingStep` consistency and one-step fulfillment conditions.
* `Papers.arxiv_0912_3429.abbMachine_accepts_sound`: acceptance by `abbMachine` implies
  `Satisfiable φ`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

open Turing

/-! ### List `getD` / `set` helpers -/

theorem list_getD_set_eq {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (v d : α) :
    (l.set i v).getD i d = v := by
  have hi' : i < (l.set i v).length := by rw [List.length_set]; exact hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
    List.getElem_set_self hi']

theorem list_getD_set_ne {α : Type*} (l : List α) {i j : ℕ} (hne : i ≠ j) (v d : α) :
    (l.set i v).getD j d = l.getD j d := by
  by_cases hj : j < l.length
  · have hj' : j < (l.set i v).length := by rw [List.length_set]; exact hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj,
      Option.getD_some, Option.getD_some, List.getElem_set_ne hne]
  · have hj' : ¬j < (l.set i v).length := by rw [List.length_set]; exact hj
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (Nat.le_of_not_lt hj'),
      List.getElem?_eq_none (Nat.le_of_not_lt hj)]

theorem list_getD_replicate_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  by_cases hi : i < n
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
      List.getElem_replicate]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]

/-! ### Bit-level predicate equivalences -/

theorem checkAtomAt_iff (φ : Formula ℕ) (code : ℕ) (hlt : code < 2 ^ (compileClosure φ).m) :
    (∀ j < (compileClosure φ).m, checkAtomAt (compileClosure φ) code j = true) ↔
      (compileClosure φ).isAtomCode code := by
  rw [ClosureTable.isAtomCode_iff]
  simp only [checkAtomAt_eq_true_iff, hlt, true_and]

theorem checkNoReqBAt_iff (φ : Formula ℕ) (F : Atom φ) :
    (∀ c < (compileClosure φ).numCl, checkNoReqBAt (compileClosure φ) (encodeAtom φ F) c = true) ↔
      F.req .B = ∅ := by
  constructor
  · intro h
    ext ψ
    simp only [Finset.notMem_empty, iff_false]
    intro hmem
    have hcl : ψ ∈ closure φ := ((Atom.mem_req (F := F) (R := .B) (ψ := ψ)).mp hmem).1
    obtain ⟨c, hc, rfl⟩ := exists_clFormula_eq φ hcl
    have h1 := (checkNoReqBAt_eq_true_iff _ _ _).mp (h c hc)
    rw [bitAt_reqB_encodeAtom φ F hc] at h1
    simp [hmem] at h1
  · intro h c hc
    rw [checkNoReqBAt_eq_true_iff, bitAt_reqB_encodeAtom φ F hc, h]
    simp

theorem checkTerminalAt_iff (φ : Formula ℕ) (F : Atom φ) :
    (∀ c < (compileClosure φ).numCl,
        checkTerminalAt (compileClosure φ) (encodeAtom φ F) c = true) ↔
      F.req .A = ∅ ∧ F.req .BBar = ∅ := by
  constructor
  · intro h
    constructor <;> (
      ext ψ
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hcl : ψ ∈ closure φ := ((Atom.mem_req (F := F) (ψ := ψ)).mp hmem).1
      obtain ⟨c, hc, rfl⟩ := exists_clFormula_eq φ hcl
      have h1 := (checkTerminalAt_eq_true_iff _ _ _).mp (h c hc)
      rw [bitAt_reqA_encodeAtom φ F hc, bitAt_reqBBar_encodeAtom φ F hc] at h1
      simp [hmem] at h1)
  · rintro ⟨hA, hBB⟩ c hc
    rw [checkTerminalAt_eq_true_iff, bitAt_reqA_encodeAtom φ F hc, bitAt_reqBBar_encodeAtom φ F hc,
      hA, hBB]
    simp

theorem checkPairAt_iff (φ : Formula ℕ) (F G N : Atom φ) :
    (∀ c < (compileClosure φ).numCl,
        checkPairAt (compileClosure φ) (encodeAtom φ F) (encodeAtom φ G)
          (encodeAtom φ N) c = true) ↔
      Atom.DepB G F ∧ Atom.DepA F N ∧
        G.req .B ⊆ F.obs ∪ F.req .B ∧ F.req .BBar ⊆ G.obs ∪ G.req .BBar := by
  have heq_iff :
      (∀ c < (compileClosure φ).numCl,
        checkPairAt (compileClosure φ) (encodeAtom φ F) (encodeAtom φ G)
          (encodeAtom φ N) c = true) ↔
      (F.req .BBar = G.obs ∪ G.req .BBar ∧
        G.req .B = F.obs ∪ F.req .B ∧
        F.req .A = N.obs ∪ N.req .B ∪ N.req .BBar) := by
    constructor
    · intro h
      have hpt : ∀ ψ ∈ closure φ,
          (ψ ∈ F.req .BBar ↔ ψ ∈ G.obs ∨ ψ ∈ G.req .BBar) ∧
          (ψ ∈ G.req .B ↔ ψ ∈ F.obs ∨ ψ ∈ F.req .B) ∧
          (ψ ∈ F.req .A ↔ ψ ∈ N.obs ∨ ψ ∈ N.req .B ∨ ψ ∈ N.req .BBar) := by
        intro ψ hψ
        obtain ⟨c, hc, rfl⟩ := exists_clFormula_eq φ hψ
        have h1 := (checkPairAt_eq_true_iff _ _ _ _ _).mp (h c hc)
        rw [evalSigned_obsSigned_encodeAtom φ G hc, evalSigned_obsSigned_encodeAtom φ F hc,
          evalSigned_obsSigned_encodeAtom φ N hc, bitAt_reqA_encodeAtom φ F hc,
          bitAt_reqB_encodeAtom φ F hc, bitAt_reqBBar_encodeAtom φ F hc,
          bitAt_reqB_encodeAtom φ G hc, bitAt_reqBBar_encodeAtom φ G hc,
          bitAt_reqB_encodeAtom φ N hc, bitAt_reqBBar_encodeAtom φ N hc] at h1
        refine ⟨?_, ?_, ?_⟩
        · have := congrArg (· = true) h1.1; simpa [Bool.or_eq_true] using this
        · have := congrArg (· = true) h1.2.1; simpa [Bool.or_eq_true] using this
        · have := congrArg (· = true) h1.2.2
          simpa [Bool.or_eq_true, or_assoc] using this
      refine ⟨?_, ?_, ?_⟩
      · ext ψ
        simp only [Finset.mem_union]
        by_cases hψ : ψ ∈ closure φ
        · exact (hpt ψ hψ).1
        · exact ⟨fun hm => False.elim (hψ ((Atom.mem_req (F := F) (ψ := ψ)).mp hm).1),
            fun hm => False.elim (hψ (hm.elim
              (fun h => ((Atom.mem_obs (F := G) (ψ := ψ)).mp h).1)
              (fun h => ((Atom.mem_req (F := G) (ψ := ψ)).mp h).1)))⟩
      · ext ψ
        simp only [Finset.mem_union]
        by_cases hψ : ψ ∈ closure φ
        · exact (hpt ψ hψ).2.1
        · exact ⟨fun hm => False.elim (hψ ((Atom.mem_req (F := G) (ψ := ψ)).mp hm).1),
            fun hm => False.elim (hψ (hm.elim
              (fun h => ((Atom.mem_obs (F := F) (ψ := ψ)).mp h).1)
              (fun h => ((Atom.mem_req (F := F) (ψ := ψ)).mp h).1)))⟩
      · ext ψ
        simp only [Finset.mem_union]
        by_cases hψ : ψ ∈ closure φ
        · simpa [or_assoc] using (hpt ψ hψ).2.2
        · refine ⟨fun hm => False.elim (hψ ((Atom.mem_req (F := F) (ψ := ψ)).mp hm).1),
            fun hm => ?_⟩
          rcases hm with (h | h) | h
          · exact False.elim (hψ ((Atom.mem_obs (F := N) (ψ := ψ)).mp h).1)
          · exact False.elim (hψ ((Atom.mem_req (F := N) (ψ := ψ)).mp h).1)
          · exact False.elim (hψ ((Atom.mem_req (F := N) (ψ := ψ)).mp h).1)
    · rintro ⟨hBB, hB, hA⟩ c hc
      rw [checkPairAt_eq_true_iff, evalSigned_obsSigned_encodeAtom φ G hc,
        evalSigned_obsSigned_encodeAtom φ F hc, evalSigned_obsSigned_encodeAtom φ N hc,
        bitAt_reqA_encodeAtom φ F hc, bitAt_reqB_encodeAtom φ F hc,
        bitAt_reqBBar_encodeAtom φ F hc, bitAt_reqB_encodeAtom φ G hc,
        bitAt_reqBBar_encodeAtom φ G hc, bitAt_reqB_encodeAtom φ N hc,
        bitAt_reqBBar_encodeAtom φ N hc]
      refine ⟨?_, ?_, ?_⟩
      · apply Bool.eq_iff_iff.mpr
        have := Finset.ext_iff.mp hBB (clFormula φ c)
        simpa [Finset.mem_union, Bool.or_eq_true] using this
      · apply Bool.eq_iff_iff.mpr
        have := Finset.ext_iff.mp hB (clFormula φ c)
        simpa [Finset.mem_union, Bool.or_eq_true] using this
      · apply Bool.eq_iff_iff.mpr
        have := Finset.ext_iff.mp hA (clFormula φ c)
        simpa [Finset.mem_union, Bool.or_eq_true, or_assoc] using this
  rw [heq_iff, Atom.depB_iff, Atom.depA_iff]
  constructor
  · rintro ⟨hBB, hB, hA⟩
    exact ⟨⟨hBB.symm.subset, hBB.subset.trans Finset.subset_union_left,
        hB.symm.subset, hB.subset.trans Finset.subset_union_left⟩,
      hA, hB.subset, hBB.subset⟩
  · rintro ⟨⟨h1, _, h3, _⟩, hA, hB2, hBB2⟩
    exact ⟨Finset.Subset.antisymm hBB2 h1, Finset.Subset.antisymm hB2 h3, hA⟩

/-! ### Bitvector representation of `Finset (Atom φ)` -/

/-- A bitvector of length `2 ^ m` whose nonzero indices are all valid atom codes. -/
@[expose]
def bvValid (φ : Formula ℕ) (l : List ℕ) : Prop :=
  l.length = 2 ^ (compileClosure φ).m ∧
  ∀ i < 2 ^ (compileClosure φ).m, l.getD i 0 ≠ 0 → (compileClosure φ).isAtomCode i

/-- Decode an atom bitvector into a `Finset (Atom φ)`. -/
noncomputable def bvToFinset (φ : Formula ℕ) (l : List ℕ) : Finset (Atom φ) :=
  Finset.univ.filter fun F => l.getD (encodeAtom φ F) 0 ≠ 0

theorem mem_bvToFinset_iff (φ : Formula ℕ) (l : List ℕ) (F : Atom φ) :
    F ∈ bvToFinset φ l ↔ l.getD (encodeAtom φ F) 0 ≠ 0 := by
  simp [bvToFinset]

theorem bvValid_of_all_zero (φ : Formula ℕ) {l : List ℕ}
    (hlen : l.length = 2 ^ (compileClosure φ).m)
    (h0 : ∀ i < 2 ^ (compileClosure φ).m, l.getD i 0 = 0) :
    bvValid φ l :=
  ⟨hlen, fun i hi hne => False.elim (hne (h0 i hi))⟩

theorem bvToFinset_of_all_zero (φ : Formula ℕ) {l : List ℕ}
    (h0 : ∀ i < 2 ^ (compileClosure φ).m, l.getD i 0 = 0) :
    bvToFinset φ l = ∅ := by
  ext F
  rw [mem_bvToFinset_iff, h0 (encodeAtom φ F) (encodeAtom_lt φ F)]
  simp

theorem bvValid_set_one (φ : Formula ℕ) {l : List ℕ} (hv : bvValid φ l) (F : Atom φ) :
    bvValid φ (l.set (encodeAtom φ F) 1) := by
  refine ⟨by rw [List.length_set]; exact hv.1, fun i hi hne => ?_⟩
  by_cases hEq : encodeAtom φ F = i
  · rw [← hEq]; exact encodeAtom_isAtomCode φ F
  · rw [list_getD_set_ne l hEq] at hne
    exact hv.2 i hi hne

theorem bvToFinset_set_one (φ : Formula ℕ) {l : List ℕ} (hl : l.length = 2 ^ (compileClosure φ).m)
    (F : Atom φ) :
    bvToFinset φ (l.set (encodeAtom φ F) 1) = insert F (bvToFinset φ l) := by
  ext G
  simp only [mem_bvToFinset_iff, Finset.mem_insert]
  by_cases hFG : G = F
  · subst hFG
    rw [list_getD_set_eq l (by rw [hl]; exact encodeAtom_lt φ G)]
    simp
  · have hne : encodeAtom φ F ≠ encodeAtom φ G :=
      fun h => hFG (encodeAtom_injective φ h.symm)
    rw [list_getD_set_ne l hne]
    simp [hFG]

theorem bvToFinset_eq_of_getD_eq (φ : Formula ℕ) {l₁ l₂ : List ℕ}
    (h : ∀ i < 2 ^ (compileClosure φ).m, l₁.getD i 0 = l₂.getD i 0) :
    bvToFinset φ l₁ = bvToFinset φ l₂ := by
  ext F
  rw [mem_bvToFinset_iff, mem_bvToFinset_iff, h (encodeAtom φ F) (encodeAtom_lt φ F)]

/-! ### Prefix run structure and orbit helpers -/

private structure RunPrefix (φ : Formula ℕ) where
  steps : ℕ
  initAtom : Atom φ
  initAtom_reqB : initAtom.req .B = ∅
  S : ℕ → Finset (Atom φ)
  S_one : S 1 = {initAtom}
  fNew : ℕ → Atom φ
  g : ℕ → Atom φ → Atom φ
  step : ∀ y, 1 ≤ y → y ≤ steps → ShadingStep (S y) (S (y + 1)) (fNew y) (g y)

private theorem runPrefix_orbit_mem {φ : Formula ℕ} (P : RunPrefix φ)
    {y : ℕ} (hy : 1 ≤ y) {F : Atom φ} (hF : F ∈ P.S y) :
    ∀ k, y + k ≤ P.steps + 1 → iterateAlign P.g y k F ∈ P.S (y + k) := by
  intro k
  induction k with
  | zero => intro _; simpa using hF
  | succ k ih =>
    intro hle
    have hmem := ih (by omega)
    have hst := (shadingStep_iff.mp (P.step (y + k) (by omega) (by omega))).2.1
    rw [← Nat.add_assoc, iterateAlign_succ, hst]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)

private theorem runPrefix_orbit_reqBBar_or_obs {φ : Formula ℕ} (P : RunPrefix φ)
    {y : ℕ} (hy : 1 ≤ y) {F : Atom φ} (hF : F ∈ P.S y) {ψ : Formula ℕ} (hψ : ψ ∈ F.req .BBar) :
    ∀ t, y + t ≤ P.steps + 1 →
      (∃ k, 1 ≤ k ∧ k ≤ t ∧ ψ ∈ (iterateAlign P.g y k F).obs) ∨
      ψ ∈ (iterateAlign P.g y t F).req .BBar := by
  intro t
  induction t with
  | zero => intro _; exact Or.inr hψ
  | succ t ih =>
    intro hle
    rcases ih (by omega) with ⟨k, hk1, hkt, hobs⟩ | hreq
    · exact Or.inl ⟨k, hk1, by omega, hobs⟩
    · have hmem := runPrefix_orbit_mem P hy hF t (by omega)
      have hsub := ((shadingStep_iff.mp (P.step (y + t) (by omega) (by omega))).2.2 _ hmem).2.2.2
      rcases Finset.mem_union.mp (hsub hreq) with hobs | hreq'
      · exact Or.inl ⟨t + 1, by omega, le_rfl, hobs⟩
      · exact Or.inr hreq'

private noncomputable def RunPrefix.extend {φ : Formula ℕ} (P : RunPrefix φ)
    (Snext : Finset (Atom φ)) (fNewA : Atom φ) (gStep : Atom φ → Atom φ)
    (hstep : ShadingStep (P.S (P.steps + 1)) Snext fNewA gStep) : RunPrefix φ where
  steps := P.steps + 1
  initAtom := P.initAtom
  initAtom_reqB := P.initAtom_reqB
  S := fun y => if y = P.steps + 2 then Snext else P.S y
  S_one := by
    simp [P.S_one]
  fNew := fun y => if y = P.steps + 1 then fNewA else P.fNew y
  g := fun y => if y = P.steps + 1 then gStep else P.g y
  step := fun y hy hyle => by
    by_cases hlast : y = P.steps + 1
    · subst hlast
      have hne : P.steps + 1 ≠ P.steps + 2 := by omega
      simpa [hne] using hstep
    · have h1 : y ≠ P.steps + 2 := by omega
      have h2 : y + 1 ≠ P.steps + 2 := by omega
      simpa [hlast, h1, h2] using P.step y hy (by omega)

private theorem runPrefix_extend_S_of_le {φ : Formula ℕ} (P : RunPrefix φ)
    (Snext : Finset (Atom φ)) (fNewA : Atom φ) (gStep : Atom φ → Atom φ)
    (hstep : ShadingStep (P.S (P.steps + 1)) Snext fNewA gStep)
    {y : ℕ} (hy : y ≤ P.steps + 1) :
    (P.extend Snext fNewA gStep hstep).S y = P.S y := by
  have hne : y ≠ P.steps + 2 := by omega
  simp [RunPrefix.extend, hne]

private theorem runPrefix_extend_iterateAlign_of_le {φ : Formula ℕ} (P : RunPrefix φ)
    (Snext : Finset (Atom φ)) (fNewA : Atom φ) (gStep : Atom φ → Atom φ)
    (hstep : ShadingStep (P.S (P.steps + 1)) Snext fNewA gStep)
    {y : ℕ} (F : Atom φ) :
    ∀ k, y + k ≤ P.steps + 1 →
      iterateAlign (P.extend Snext fNewA gStep hstep).g y k F = iterateAlign P.g y k F := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hne : y + k ≠ P.steps + 1 := by omega
    rw [iterateAlign_succ, iterateAlign_succ, ih (by omega)]
    simp only [RunPrefix.extend, hne, ↓reduceIte]

/-! ### Step-preserved soundness invariant -/

private def LoopInv (φ : Formula ℕ) (s : MState) (P : RunPrefix φ) : Prop :=
  s.flags.inLoop = true →
  ∃ y₀, 1 ≤ y₀ ∧ y₀ ≤ P.steps + 1 ∧
    bvValid φ s.bufs.S0 ∧ bvToFinset φ s.bufs.S0 = P.S y₀ ∧
    (s.flags.tookLoopStep = true → y₀ < P.steps + 1) ∧
    (∀ c < s.ctrl.clIdx, ∀ F ∈ P.S y₀, clFormula φ c ∈ F.req .BBar →
      ∃ k, 1 ≤ k ∧ y₀ + k ≤ P.steps + 1 ∧
        clFormula φ c ∈ (iterateAlign P.g y₀ k F).obs) ∧
    (s.ctrl.phase ≠ 11 → s.ctrl.clIdx < (compileClosure φ).numCl →
      bvValid φ s.bufs.U ∧
      ∀ F ∈ P.S y₀, clFormula φ s.ctrl.clIdx ∈ F.req .BBar →
        (∃ k, 1 ≤ k ∧ y₀ + k ≤ P.steps + 1 ∧
          clFormula φ s.ctrl.clIdx ∈ (iterateAlign P.g y₀ k F).obs) ∨
        iterateAlign P.g y₀ (P.steps + 1 - y₀) F ∈ bvToFinset φ s.bufs.U)

private def SettledPhi (φ : Formula ℕ) (s : MState) (P : RunPrefix φ) : Prop :=
  s.flags.seenPhi = true →
    ∃ y, 1 ≤ y ∧ y ≤ P.steps + 1 ∧ ∃ F ∈ P.S y, φ.normNeg ∈ F.formulas

private def MidRowInv (φ : Formula ℕ) (s : MState) (P : RunPrefix φ) : Prop :=
  (s.flags.seenPhi = true →
    (∃ y, 1 ≤ y ∧ y ≤ P.steps + 1 ∧ ∃ F ∈ P.S y, φ.normNeg ∈ F.formulas) ∨
    (∃ F ∈ bvToFinset φ s.bufs.Snext, φ.normNeg ∈ F.formulas)) ∧
  ∃ (hcF : (compileClosure φ).isAtomCode s.ctrl.fNew),
    (decodeAtom φ s.ctrl.fNew hcF).req .B = ∅ ∧
    bvValid φ s.bufs.Snext ∧ bvValid φ s.bufs.Unext ∧
    ∃ gPart : Atom φ → Atom φ,
      bvToFinset φ s.bufs.Snext =
        insert (decodeAtom φ s.ctrl.fNew hcF)
          (((P.S (P.steps + 1)).filter fun F => encodeAtom φ F < s.ctrl.curAtom).image gPart) ∧
      (∀ F ∈ P.S (P.steps + 1), encodeAtom φ F < s.ctrl.curAtom →
        Atom.DepB (gPart F) F ∧ Atom.DepA F (decodeAtom φ s.ctrl.fNew hcF) ∧
        (gPart F).req .B ⊆ F.obs ∪ F.req .B ∧
        F.req .BBar ⊆ (gPart F).obs ∪ (gPart F).req .BBar) ∧
      (s.flags.inLoop = true → s.ctrl.clIdx < (compileClosure φ).numCl →
        ∀ F ∈ P.S (P.steps + 1), encodeAtom φ F < s.ctrl.curAtom →
          F ∈ bvToFinset φ s.bufs.U →
          clFormula φ s.ctrl.clIdx ∉ (gPart F).obs →
          gPart F ∈ bvToFinset φ s.bufs.Unext)

private def PhaseInv (φ : Formula ℕ) (s : MState) : Prop :=
  match s.ctrl.phase with
  | 0 | 1 =>
    (∀ i < s.numAtoms, s.bufs.S.getD i 0 = 0) ∧
    s.flags.inLoop = false ∧ s.flags.seenPhi = false ∧ s.flags.tookLoopStep = false
  | 2 =>
    (∀ i < s.numAtoms, s.bufs.S.getD i 0 = 0) ∧
    s.flags.inLoop = false ∧ s.flags.seenPhi = false ∧ s.flags.tookLoopStep = false ∧
    (∀ j < min s.ctrl.idx (compileClosure φ).m,
      checkAtomAt (compileClosure φ) s.ctrl.fNew j = true) ∧
    (∀ c < s.ctrl.idx - (compileClosure φ).m,
      checkNoReqBAt (compileClosure φ) s.ctrl.fNew c = true)
  | 3 | 4 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      LoopInv φ s P ∧ SettledPhi φ s P
  | 5 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      LoopInv φ s P ∧ SettledPhi φ s P ∧
      (∀ j < min s.ctrl.idx (compileClosure φ).m,
        checkAtomAt (compileClosure φ) s.ctrl.fNew j = true) ∧
      (∀ c < s.ctrl.idx - (compileClosure φ).m,
        checkNoReqBAt (compileClosure φ) s.ctrl.fNew c = true)
  | 6 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      LoopInv φ s P ∧ SettledPhi φ s P ∧
      (∃ hcF : (compileClosure φ).isAtomCode s.ctrl.fNew,
        (decodeAtom φ s.ctrl.fNew hcF).req .B = ∅) ∧
      (∀ i < s.ctrl.curAtom, s.bufs.Snext.getD i 0 = 0 ∧ s.bufs.Unext.getD i 0 = 0)
  | 7 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      LoopInv φ s P ∧ MidRowInv φ s P
  | 8 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      LoopInv φ s P ∧ MidRowInv φ s P ∧
      s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0
  | 9 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      LoopInv φ s P ∧ MidRowInv φ s P ∧
      s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0 ∧
      (∀ j < min s.ctrl.idx (compileClosure φ).m,
        checkAtomAt (compileClosure φ) s.ctrl.fNext j = true) ∧
      (∀ c < s.ctrl.idx - (compileClosure φ).m,
        checkPairAt (compileClosure φ) s.ctrl.curAtom s.ctrl.fNext s.ctrl.fNew c = true)
  | 10 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      s.flags.seenPhi = true ∧ SettledPhi φ s P ∧
      (∀ F ∈ P.S (P.steps + 1), encodeAtom φ F < s.ctrl.curAtom →
        F.req .A = ∅ ∧ F.req .BBar = ∅) ∧
      (s.ctrl.curAtom < s.numAtoms → s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0 →
        ∀ c < s.ctrl.idx, checkTerminalAt (compileClosure φ) s.ctrl.curAtom c = true)
  | 11 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      s.flags.inLoop = true ∧ LoopInv φ s P ∧ SettledPhi φ s P ∧
      (s.ctrl.clIdx < (compileClosure φ).numCl →
        ∀ i < s.ctrl.curAtom,
          s.bufs.U.getD i 0 ≠ 0 ↔
            s.bufs.S.getD i 0 ≠ 0 ∧
              (compileClosure φ).bitAt i ((compileClosure φ).reqBBar.getD s.ctrl.clIdx 0) = true)
  | 12 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      s.flags.inLoop = true ∧ s.flags.seenPhi = true ∧ s.flags.tookLoopStep = true ∧
      s.ctrl.clIdx = (compileClosure φ).numCl ∧
      LoopInv φ s P ∧ SettledPhi φ s P ∧
      (∀ i < s.ctrl.curAtom, s.bufs.S.getD i 0 = s.bufs.S0.getD i 0)
  | 13 =>
    ∃ P : RunPrefix φ,
      bvValid φ s.bufs.S ∧ bvToFinset φ s.bufs.S = P.S (P.steps + 1) ∧
      s.flags.inLoop = true ∧ LoopInv φ s P ∧ SettledPhi φ s P ∧
      (∀ i < s.ctrl.curAtom, s.bufs.U.getD i 0 = 0)
  | 14 => True
  | _ => Nonempty (FiniteShadingRun φ) ∨ Nonempty (InfiniteShadingLasso φ)

private def SoundInv (φ : Formula ℕ) (s : MState) : Prop :=
  SizeInv φ s ∧ PhaseInv φ s

private theorem loopInv_congr {φ : Formula ℕ} {s s' : MState} {P : RunPrefix φ}
    (h : LoopInv φ s P)
    (hin : s'.flags.inLoop = s.flags.inLoop)
    (htook : s'.flags.tookLoopStep = s.flags.tookLoopStep)
    (hcl : s'.ctrl.clIdx = s.ctrl.clIdx)
    (hS0 : s'.bufs.S0 = s.bufs.S0)
    (hU : s'.ctrl.phase ≠ 11 → s.ctrl.phase ≠ 11 ∧ s'.bufs.U = s.bufs.U) :
    LoopInv φ s' P := by
  intro hin'
  obtain ⟨y₀, hy1, hyle, hS0v, hS0eq, ht, hcldone, hUinv⟩ := h (hin ▸ hin')
  refine ⟨y₀, hy1, hyle, hS0 ▸ hS0v, hS0 ▸ hS0eq, fun htk => ht (htook ▸ htk),
    hcl ▸ hcldone, fun hne11 hcllt => ?_⟩
  obtain ⟨hne11', hUeq⟩ := hU hne11
  rw [hUeq, hcl]
  exact hUinv hne11' (hcl ▸ hcllt)

private theorem soundInv_startState (φ : Formula ℕ) : SoundInv φ (startState φ) := by
  refine ⟨sizeInv_startState φ, ?_⟩
  rw [PhaseInv, startState_ctrl, startState_flags, startState_bufs]
  exact ⟨fun i _ => list_getD_replicate_zero _ i, rfl, rfl, rfl⟩

private theorem soundInv_step_phase2 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 2) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase2 s) := by
  rcases hs with ⟨ht, hna, _, _, hfNew, _, _, _, _, _, _, _, _, hSl, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have htnc : s.table.numCl = (compileClosure φ).numCl := congrArg ClosureTable.numCl ht
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨hS0, hin, hseen, htook, hat, hnb⟩
  by_cases h1 : s.ctrl.idx < s.table.m
  · rw [stepPhase2_of_lt_m h1]
    by_cases hchk : checkAtomAt s.table s.ctrl.fNew s.ctrl.idx = true
    · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
      refine ⟨hS0, hin, hseen, htook, fun j hj => ?_, fun c hc => by omega⟩
      by_cases hjeq : j = s.ctrl.idx
      · subst hjeq; exact ht ▸ hchk
      · exact hat j (by omega)
    · have hchk' := Bool.eq_false_iff.mpr hchk
      simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
  · by_cases h2 : s.ctrl.idx < s.table.m + s.table.numCl
    · rw [stepPhase2_of_lt_sum h1 h2]
      by_cases hchk : checkNoReqBAt s.table s.ctrl.fNew (s.ctrl.idx - s.table.m) = true
      · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
        refine ⟨hS0, hin, hseen, htook, fun j hj => hat j (by omega), fun c hc => ?_⟩
        by_cases hceq : c = s.ctrl.idx - (compileClosure φ).m
        · subst hceq; exact ht ▸ hchk
        · exact hnb c (by omega)
      · have hchk' := Bool.eq_false_iff.mpr hchk
        simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
    · rw [stepPhase2_of_ge h1 h2]
      dsimp only [PhaseInv]
      have hcode : (compileClosure φ).isAtomCode s.ctrl.fNew :=
        (checkAtomAt_iff φ s.ctrl.fNew (by rw [← htm, ← hna]; exact hfNew)).mp
          fun j hj => hat j (by omega)
      let F0 := decodeAtom φ s.ctrl.fNew hcode
      have hF0_enc : encodeAtom φ F0 = s.ctrl.fNew := encodeAtom_decodeAtom φ s.ctrl.fNew hcode
      have hF0_reqB : F0.req .B = ∅ :=
        (checkNoReqBAt_iff φ F0).mp fun c hc => by
          rw [hF0_enc]; exact hnb c (by omega)
      let P : RunPrefix φ :=
        { steps := 0, initAtom := F0, initAtom_reqB := hF0_reqB,
          S := fun _ => {F0}, S_one := rfl, fNew := fun _ => F0, g := fun _ x => x,
          step := fun y hy hyle => by omega }
      have hSv0 : bvValid φ s.bufs.S := bvValid_of_all_zero φ (by rw [hSl, hna, htm])
        fun i hi => hS0 i (by rw [hna, htm]; exact hi)
      have hSset_v : bvValid φ (s.bufs.S.set s.ctrl.fNew 1) := by
        rw [← hF0_enc]; exact bvValid_set_one φ hSv0 F0
      have hSset_eq : bvToFinset φ (s.bufs.S.set s.ctrl.fNew 1) = P.S (P.steps + 1) := by
        rw [← hF0_enc, bvToFinset_set_one φ (by rw [hSl, hna, htm]),
          bvToFinset_of_all_zero φ (fun i hi => hS0 i (by rw [hna, htm]; exact hi))]
        rfl
      refine ⟨P, hSset_v, hSset_eq, fun h => by simp [hin] at h, fun hphi => ?_⟩
      dsimp only at hphi
      rw [ht, ← hF0_enc, evalSigned_phiSigned_encodeAtom φ F0, decide_eq_true_eq] at hphi
      exact ⟨1, le_rfl, le_rfl, F0, Finset.mem_singleton_self F0, hphi⟩

private theorem soundInv_step_phase5 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 5) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase5 s) := by
  rcases hs with ⟨ht, hna, _, _, hfNew, _, _, _, _, _, _, _, _, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have htnc : s.table.numCl = (compileClosure φ).numCl := congrArg ClosureTable.numCl ht
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hloop, hphi, hat, hnb⟩
  by_cases h1 : s.ctrl.idx < s.table.m
  · rw [stepPhase5_of_lt_m h1]
    by_cases hchk : checkAtomAt s.table s.ctrl.fNew s.ctrl.idx = true
    · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
      refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi,
        fun j hj => ?_, fun c hc => by omega⟩
      by_cases hjeq : j = s.ctrl.idx
      · subst hjeq; exact ht ▸ hchk
      · exact hat j (by omega)
    · have hchk' := Bool.eq_false_iff.mpr hchk
      simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
  · by_cases h2 : s.ctrl.idx < s.table.m + s.table.numCl
    · rw [stepPhase5_of_lt_sum h1 h2]
      by_cases hchk : checkNoReqBAt s.table s.ctrl.fNew (s.ctrl.idx - s.table.m) = true
      · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
        refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi,
          fun j hj => hat j (by omega), fun c hc => ?_⟩
        by_cases hceq : c = s.ctrl.idx - (compileClosure φ).m
        · subst hceq; exact ht ▸ hchk
        · exact hnb c (by omega)
      · have hchk' := Bool.eq_false_iff.mpr hchk
        simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
    · rw [stepPhase5_of_ge h1 h2]
      dsimp only [PhaseInv]
      have hcode : (compileClosure φ).isAtomCode s.ctrl.fNew :=
        (checkAtomAt_iff φ s.ctrl.fNew (by rw [← htm, ← hna]; exact hfNew)).mp
          fun j hj => hat j (by omega)
      have hreqB : (decodeAtom φ s.ctrl.fNew hcode).req .B = ∅ :=
        (checkNoReqBAt_iff φ (decodeAtom φ s.ctrl.fNew hcode)).mp fun c hc => by
          rw [encodeAtom_decodeAtom φ s.ctrl.fNew hcode]; exact hnb c (by omega)
      exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi,
        ⟨hcode, hreqB⟩, fun i hi => by omega⟩

private theorem soundInv_step_phase6 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 6) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase6 s) := by
  rcases hs with ⟨ht, hna, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSnl, _, _, _, hUnl, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hloop, hphi, ⟨hcF, hreqB⟩, hzero⟩
  by_cases hlt : s.ctrl.curAtom < s.numAtoms
  · rw [stepPhase6_of_lt hlt]
    simp only [PhaseInv, hpc]
    refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi,
      ⟨hcF, hreqB⟩, fun i hi => ?_⟩
    by_cases hieq : i = s.ctrl.curAtom
    · subst hieq
      exact ⟨list_getD_set_eq _ (by omega) 0 0, list_getD_set_eq _ (by omega) 0 0⟩
    · rw [list_getD_set_ne _ (Ne.symm hieq), list_getD_set_ne _ (Ne.symm hieq)]
      exact hzero i (by omega)
  · rw [stepPhase6_of_ge hlt]
    dsimp only [PhaseInv]
    let fNewA := decodeAtom φ s.ctrl.fNew hcF
    have hfNew_enc : encodeAtom φ fNewA = s.ctrl.fNew := encodeAtom_decodeAtom φ s.ctrl.fNew hcF
    have hSn0 : ∀ i < 2 ^ (compileClosure φ).m, s.bufs.Snext.getD i 0 = 0 :=
      fun i hi => (hzero i (by omega)).1
    have hUn0 : ∀ i < 2 ^ (compileClosure φ).m, s.bufs.Unext.getD i 0 = 0 :=
      fun i hi => (hzero i (by omega)).2
    have hSnv0 : bvValid φ s.bufs.Snext := bvValid_of_all_zero φ (by rw [hSnl, hna']) hSn0
    have hUnv : bvValid φ s.bufs.Unext := bvValid_of_all_zero φ (by rw [hUnl, hna']) hUn0
    have hSnv : bvValid φ (s.bufs.Snext.set s.ctrl.fNew 1) := by
      rw [← hfNew_enc]; exact bvValid_set_one φ hSnv0 fNewA
    have hSneq : bvToFinset φ (s.bufs.Snext.set s.ctrl.fNew 1) = {fNewA} := by
      rw [← hfNew_enc, bvToFinset_set_one φ (by rw [hSnl, hna']),
        bvToFinset_of_all_zero φ hSn0]
      rfl
    refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), ?_⟩
    dsimp only [MidRowInv]
    refine ⟨?_, hcF, hreqB, hSnv, hUnv, fun x => x, ?_, fun _ _ h => by omega,
      fun _ _ _ _ h => by omega⟩
    · intro hseen
      simp only [Bool.or_eq_true] at hseen
      rcases hseen with h1 | h2
      · exact Or.inl (hphi h1)
      · rw [ht, ← hfNew_enc, evalSigned_phiSigned_encodeAtom φ fNewA, decide_eq_true_eq] at h2
        exact Or.inr ⟨fNewA, by rw [hSneq]; exact Finset.mem_singleton_self fNewA, h2⟩
    · rw [hSneq]
      have hfilt : (P.S (P.steps + 1)).filter (fun F => encodeAtom φ F < 0) = ∅ := by
        ext F; simp
      rw [hfilt]
      simp [fNewA]

private theorem soundInv_step_phase7 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 7) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase7 s) := by
  rcases hs with ⟨ht, hna, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hloop, hmid⟩
  by_cases hcur : s.ctrl.curAtom < s.numAtoms
  · by_cases hz : s.bufs.S.getD s.ctrl.curAtom 0 = 0
    · rw [stepPhase7_of_lt_zero hcur hz]
      simp only [PhaseInv, hpc]
      rcases hmid with ⟨hphi, hcF, hreqB, hSnv, hUnv, gPart, hSnEq, hStep, hUstep⟩
      have hfilt_eq :
          (P.S (P.steps + 1)).filter (fun F => encodeAtom φ F < s.ctrl.curAtom + 1) =
          (P.S (P.steps + 1)).filter (fun F => encodeAtom φ F < s.ctrl.curAtom) := by
        ext F
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hF, hlt⟩
          refine ⟨hF, ?_⟩
          have hne : encodeAtom φ F ≠ s.ctrl.curAtom := by
            intro hEq
            have hmem : F ∈ bvToFinset φ s.bufs.S := hSeq.symm ▸ hF
            rw [mem_bvToFinset_iff, hEq] at hmem
            exact hmem hz
          omega
        · rintro ⟨hF, hlt⟩; exact ⟨hF, by omega⟩
      refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
        hphi, hcF, hreqB, hSnv, hUnv, gPart, by rw [hfilt_eq]; exact hSnEq,
        fun F hF hlt => ?_, fun hin hcl F hF hlt => ?_⟩
      · have hF' : F ∈ (P.S (P.steps + 1)).filter (fun F => encodeAtom φ F < s.ctrl.curAtom) := by
          rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hF, hlt⟩
        exact hStep F hF (Finset.mem_filter.mp hF').2
      · have hF' : F ∈ (P.S (P.steps + 1)).filter (fun F => encodeAtom φ F < s.ctrl.curAtom) := by
          rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hF, hlt⟩
        exact hUstep hin hcl F hF (Finset.mem_filter.mp hF').2
    · rw [stepPhase7_of_lt_nonzero hcur hz]
      dsimp only [PhaseInv]
      exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
        hmid, hz⟩
  · rw [stepPhase7_of_ge hcur]
    rcases hmid with ⟨hphi, hcF, hreqB, hSnv, hUnv, gPart, hSnEq, hStep, hUstep⟩
    have hfilt_all :
        (P.S (P.steps + 1)).filter (fun F => encodeAtom φ F < s.ctrl.curAtom) = P.S (P.steps + 1) :=
      Finset.filter_true_of_mem fun F _ => by
        have := encodeAtom_lt φ F; omega
    have hshStep : ShadingStep (P.S (P.steps + 1)) (bvToFinset φ s.bufs.Snext)
        (decodeAtom φ s.ctrl.fNew hcF) gPart := by
      refine shadingStep_iff.mpr ⟨hreqB, by rw [hSnEq, hfilt_all], fun F hF => ?_⟩
      exact hStep F hF (by have := encodeAtom_lt φ F; omega)
    let P' := P.extend (bvToFinset φ s.bufs.Snext) (decodeAtom φ s.ctrl.fNew hcF) gPart hshStep
    have hS'_top : P'.S (P'.steps + 1) = bvToFinset φ s.bufs.Snext := by
      simp [P', RunPrefix.extend]
    have hphi' : SettledPhi φ
        { s with
          bufs := { s.bufs with S := s.bufs.Snext, U := s.bufs.Unext }
          flags := { s.flags with tookLoopStep := s.flags.tookLoopStep || s.flags.inLoop }
          ctrl := { s.ctrl with
            phase := if s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) then 13 else 3
            curAtom := 0 } } P' := by
      intro hseen
      rcases hphi hseen with ⟨y, hy1, hyle, F, hF, hmem⟩ | ⟨F, hF, hmem⟩
      · exact ⟨y, hy1, by dsimp [P', RunPrefix.extend]; omega, F,
          by rwa [runPrefix_extend_S_of_le P _ _ _ hshStep hyle], hmem⟩
      · exact ⟨P.steps + 2, by omega, by dsimp [P', RunPrefix.extend]; omega, F,
          by simpa [P', RunPrefix.extend] using hF, hmem⟩
    have hloop' : LoopInv φ
        { s with
          bufs := { s.bufs with S := s.bufs.Snext, U := s.bufs.Unext }
          flags := { s.flags with tookLoopStep := s.flags.tookLoopStep || s.flags.inLoop }
          ctrl := { s.ctrl with
            phase := if s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) then 13 else 3
            curAtom := 0 } } P' := by
      intro hin
      obtain ⟨y₀, hy1, hyle, hS0v, hS0eq, _, hcldone, hUinv⟩ := hloop hin
      have hSy0 : P'.S y₀ = P.S y₀ := runPrefix_extend_S_of_le P _ _ _ hshStep hyle
      refine ⟨y₀, hy1, by dsimp [P', RunPrefix.extend]; omega, hS0v, hSy0 ▸ hS0eq,
        fun _ => by dsimp [P', RunPrefix.extend]; omega, fun c hc F hF hreq => ?_,
        fun _ hcllt => ?_⟩
      · obtain ⟨k, hk1, hkle, hobs⟩ := hcldone c hc F (hSy0 ▸ hF) hreq
        exact ⟨k, hk1, by dsimp [P', RunPrefix.extend]; omega,
          by rwa [runPrefix_extend_iterateAlign_of_le P _ _ _ hshStep F k hkle]⟩
      · refine ⟨hUnv, fun F hF hreq => ?_⟩
        rcases (hUinv (by omega) hcllt).2 F (hSy0 ▸ hF) hreq with
          ⟨k, hk1, hkle, hobs⟩ | hUmem
        · exact Or.inl ⟨k, hk1, by dsimp [P', RunPrefix.extend]; omega,
            by rwa [runPrefix_extend_iterateAlign_of_le P _ _ _ hshStep F k hkle]⟩
        · have hsub_eq : P'.steps + 1 - y₀ = (P.steps + 1 - y₀) + 1 := by
            dsimp [P', RunPrefix.extend]; omega
          have hiter : iterateAlign P'.g y₀ (P'.steps + 1 - y₀) F =
              gPart (iterateAlign P.g y₀ (P.steps + 1 - y₀) F) := by
            rw [hsub_eq, iterateAlign_succ,
              runPrefix_extend_iterateAlign_of_le P _ _ _ hshStep F (P.steps + 1 - y₀) (by omega)]
            have hyadd : y₀ + (P.steps + 1 - y₀) = P.steps + 1 := by omega
            simp [P', RunPrefix.extend, hyadd]
          by_cases hobs : clFormula φ s.ctrl.clIdx ∈
              (gPart (iterateAlign P.g y₀ (P.steps + 1 - y₀) F)).obs
          · exact Or.inl ⟨P'.steps + 1 - y₀, by dsimp [P', RunPrefix.extend]; omega,
              by dsimp [P', RunPrefix.extend]; omega, hiter.symm ▸ hobs⟩
          · refine Or.inr ?_
            rw [hiter]
            have horb_mem : iterateAlign P.g y₀ (P.steps + 1 - y₀) F ∈ P.S (P.steps + 1) := by
              have := runPrefix_orbit_mem P hy1 (hSy0 ▸ hF) (P.steps + 1 - y₀) (by omega)
              have hyadd : y₀ + (P.steps + 1 - y₀) = P.steps + 1 := by omega
              rwa [hyadd] at this
            exact hUstep hin hcllt _ horb_mem
              (by have := encodeAtom_lt φ (iterateAlign P.g y₀ (P.steps + 1 - y₀) F); omega)
              hUmem hobs
    by_cases hcond : (s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl)) = true
    · have hin : s.flags.inLoop = true := (Bool.and_eq_true _ _ |>.mp hcond).1
      simp only [hcond, ↓reduceIte] at hloop' hphi' ⊢
      dsimp only [PhaseInv]
      exact ⟨P', hSnv, hS'_top.symm, hin, hloop', hphi', fun i hi => by omega⟩
    · have hcond' : (s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl)) = false :=
        Bool.eq_false_iff.mpr hcond
      simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hloop' hphi' ⊢
      dsimp only [PhaseInv]
      exact ⟨P', hSnv, hS'_top.symm, hloop', hphi'⟩

private theorem soundInv_step_phase9 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 9) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase9 s) := by
  rcases hs with ⟨ht, hna, _, _, _, hfNext, _, _, _, _, _, hp89, _, _, _, _, _,
    hSnl, _, _, _, hUnl, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have htnc : s.table.numCl = (compileClosure φ).numCl := congrArg ClosureTable.numCl ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  have hcur_lt : s.ctrl.curAtom < s.numAtoms := hp89 (Or.inr hpc)
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hloop, hmid, hScur, hat, hpr⟩
  by_cases h1 : s.ctrl.idx < s.table.m
  · rw [stepPhase9_of_lt_m h1]
    by_cases hchk : checkAtomAt s.table s.ctrl.fNext s.ctrl.idx = true
    · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
      refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
        hmid, hScur, fun j hj => ?_, fun c hc => by omega⟩
      by_cases hjeq : j = s.ctrl.idx
      · subst hjeq; exact ht ▸ hchk
      · exact hat j (by omega)
    · have hchk' := Bool.eq_false_iff.mpr hchk
      simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
  · by_cases h2 : s.ctrl.idx < s.table.m + s.table.numCl
    · rw [stepPhase9_of_lt_sum h1 h2]
      by_cases hchk :
          checkPairAt s.table s.ctrl.curAtom s.ctrl.fNext s.ctrl.fNew (s.ctrl.idx - s.table.m) =
            true
      · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
        refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
          hmid, hScur, fun j hj => hat j (by omega), fun c hc => ?_⟩
        by_cases hceq : c = s.ctrl.idx - (compileClosure φ).m
        · subst hceq; exact ht ▸ hchk
        · exact hpr c (by omega)
      · have hchk' := Bool.eq_false_iff.mpr hchk
        simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
    · rw [stepPhase9_of_ge h1 h2]
      dsimp only [PhaseInv]
      rcases hmid with ⟨hphi, hcF, hreqB, hSnv, hUnv, gPart, hSnEq, hStep, hUstep⟩
      have hcC : (compileClosure φ).isAtomCode s.ctrl.curAtom :=
        hSv.2 s.ctrl.curAtom (by omega) hScur
      have hcN : (compileClosure φ).isAtomCode s.ctrl.fNext :=
        (checkAtomAt_iff φ s.ctrl.fNext (by rw [← htm, ← hna]; exact hfNext)).mp
          fun j hj => hat j (by omega)
      let curA := decodeAtom φ s.ctrl.curAtom hcC
      let nextA := decodeAtom φ s.ctrl.fNext hcN
      let newA := decodeAtom φ s.ctrl.fNew hcF
      have hcur_enc : encodeAtom φ curA = s.ctrl.curAtom := encodeAtom_decodeAtom φ _ hcC
      have hnext_enc : encodeAtom φ nextA = s.ctrl.fNext := encodeAtom_decodeAtom φ _ hcN
      have hnew_enc : encodeAtom φ newA = s.ctrl.fNew := encodeAtom_decodeAtom φ _ hcF
      have hcur_mem : curA ∈ P.S (P.steps + 1) := by
        rw [← hSeq, mem_bvToFinset_iff, hcur_enc]; exact hScur
      have hpair := (checkPairAt_iff φ curA nextA newA).mp fun c hc => by
        rw [hcur_enc, hnext_enc, hnew_enc]; exact hpr c (by omega)
      let gPart' : Atom φ → Atom φ := Function.update gPart curA nextA
      have hSnv' : bvValid φ (s.bufs.Snext.set s.ctrl.fNext 1) := by
        rw [← hnext_enc]; exact bvValid_set_one φ hSnv nextA
      have hSnEq' : bvToFinset φ (s.bufs.Snext.set s.ctrl.fNext 1) =
          insert nextA (bvToFinset φ s.bufs.Snext) := by
        rw [← hnext_enc, bvToFinset_set_one φ (by rw [hSnl, hna'])]
      let keepU := s.flags.inLoop && decide (s.ctrl.clIdx < s.table.numCl) &&
        decide (s.bufs.U.getD s.ctrl.curAtom 0 ≠ 0) &&
        !s.table.evalSigned s.ctrl.fNext (s.table.obsSigned.getD s.ctrl.clIdx 0)
      have hUnv' : bvValid φ (if keepU then s.bufs.Unext.set s.ctrl.fNext 1 else s.bufs.Unext) := by
        by_cases hk : keepU = true
        · simp only [hk, ↓reduceIte]; rw [← hnext_enc]; exact bvValid_set_one φ hUnv nextA
        · have hk' := Bool.eq_false_iff.mpr hk
          simp only [hk', Bool.false_eq_true, ↓reduceIte]; exact hUnv
      have hUn_sub : bvToFinset φ s.bufs.Unext ⊆
          bvToFinset φ (if keepU then s.bufs.Unext.set s.ctrl.fNext 1 else s.bufs.Unext) := by
        by_cases hk : keepU = true
        · simp only [hk, ↓reduceIte]
          rw [← hnext_enc, bvToFinset_set_one φ (by rw [hUnl, hna'])]
          exact Finset.subset_insert _ _
        · have hk' := Bool.eq_false_iff.mpr hk
          simp only [hk', Bool.false_eq_true, ↓reduceIte]; exact Finset.Subset.refl _
      refine ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
        ?_, hcF, hreqB, hSnv', hUnv', gPart', ?_, ?_, ?_⟩
      · intro hseen
        simp only [Bool.or_eq_true] at hseen
        rcases hseen with h1 | h2
        · rcases hphi h1 with hleft | ⟨F, hF, hmem⟩
          · exact Or.inl hleft
          · exact Or.inr ⟨F, by rw [hSnEq']; exact Finset.mem_insert_of_mem hF, hmem⟩
        · rw [ht, ← hnext_enc, evalSigned_phiSigned_encodeAtom φ nextA, decide_eq_true_eq] at h2
          exact Or.inr ⟨nextA, by rw [hSnEq']; exact Finset.mem_insert_self _ _, h2⟩
      · dsimp only
        rw [hSnEq', hSnEq]
        ext X
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro (rfl | rfl | ⟨F, ⟨hF, hlt⟩, rfl⟩)
          · exact Or.inr ⟨curA, ⟨hcur_mem, by rw [hcur_enc]; omega⟩, by simp [gPart']⟩
          · exact Or.inl rfl
          · have hne : F ≠ curA := fun h => by rw [h, hcur_enc] at hlt; omega
            exact Or.inr ⟨F, ⟨hF, by omega⟩, by simp [gPart', hne]⟩
        · rintro (rfl | ⟨F, ⟨hF, hlt⟩, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · by_cases hEq : F = curA
            · subst hEq; exact Or.inl (by simp [gPart'])
            · have hlt' : encodeAtom φ F < s.ctrl.curAtom := by
                have hne : encodeAtom φ F ≠ s.ctrl.curAtom :=
                  fun h => hEq (encodeAtom_injective φ (h.trans hcur_enc.symm))
                omega
              exact Or.inr (Or.inr ⟨F, ⟨hF, hlt'⟩, by simp [gPart', hEq]⟩)
      · intro F hF hlt
        dsimp only at hlt
        by_cases hEq : F = curA
        · subst hEq; simpa [gPart'] using hpair
        · have hlt' : encodeAtom φ F < s.ctrl.curAtom := by
            have hne : encodeAtom φ F ≠ s.ctrl.curAtom :=
              fun h => hEq (encodeAtom_injective φ (h.trans hcur_enc.symm))
            omega
          simpa [gPart', hEq] using hStep F hF hlt'
      · intro hin hcl F hF hlt hUmem hnotobs
        dsimp only at hlt
        change gPart' F ∈
          bvToFinset φ (if keepU = true then s.bufs.Unext.set s.ctrl.fNext 1 else s.bufs.Unext)
        by_cases hEq : F = curA
        · subst hEq
          have hkeep : keepU = true := by
            have hUcur : s.bufs.U.getD s.ctrl.curAtom 0 ≠ 0 := by
              rw [← hcur_enc]; exact (mem_bvToFinset_iff φ _ _).mp hUmem
            have hobs_f : s.table.evalSigned s.ctrl.fNext
                (s.table.obsSigned.getD s.ctrl.clIdx 0) = false := by
              rw [ht, ← hnext_enc, evalSigned_obsSigned_encodeAtom φ nextA hcl]
              simp only [gPart', Function.update_self] at hnotobs
              simp [hnotobs]
            dsimp only [keepU]
            rw [hin, htnc, hobs_f]
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, and_true]
            exact ⟨⟨trivial, hcl⟩, hUcur⟩
          simp only [gPart', Function.update_self, hkeep, ↓reduceIte]
          rw [← hnext_enc, bvToFinset_set_one φ (by rw [hUnl, hna'])]
          exact Finset.mem_insert_self _ _
        · have hlt' : encodeAtom φ F < s.ctrl.curAtom := by
            have hne : encodeAtom φ F ≠ s.ctrl.curAtom :=
              fun h => hEq (encodeAtom_injective φ (h.trans hcur_enc.symm))
            omega
          have hnotobs' : clFormula φ s.ctrl.clIdx ∉ (gPart F).obs := by
            simpa [gPart', hEq] using hnotobs
          have hmem' := hUstep hin hcl F hF hlt' hUmem hnotobs'
          rw [show gPart' F = gPart F by simp [gPart', hEq]]
          exact hUn_sub hmem'

private theorem soundInv_step_phase10 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 10) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase10 s) := by
  rcases hs with ⟨ht, hna, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have htnc : s.table.numCl = (compileClosure φ).numCl := congrArg ClosureTable.numCl ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hseen, hphi, hdone, hcurChk⟩
  by_cases hcur : s.ctrl.curAtom < s.numAtoms
  · by_cases hz : s.bufs.S.getD s.ctrl.curAtom 0 = 0
    · rw [stepPhase10_of_lt_zero hcur hz]
      simp only [PhaseInv, hpc]
      refine ⟨P, hSv, hSeq, hseen, hphi, fun F hF hlt => ?_, fun _ _ c hc => by omega⟩
      have hne : encodeAtom φ F ≠ s.ctrl.curAtom := fun h => by
        have hmem := (mem_bvToFinset_iff φ _ _).mp (hSeq.symm ▸ hF)
        rw [h] at hmem; exact hmem hz
      exact hdone F hF (by omega)
    · by_cases hidx : s.ctrl.idx < s.table.numCl
      · rw [stepPhase10_of_lt_nonzero_lt hcur hz hidx]
        by_cases hchk : checkTerminalAt s.table s.ctrl.curAtom s.ctrl.idx = true
        · simp only [hchk, ↓reduceIte, PhaseInv, hpc]
          refine ⟨P, hSv, hSeq, hseen, hphi, hdone, fun _ _ c hc => ?_⟩
          by_cases hceq : c = s.ctrl.idx
          · subst hceq; exact ht ▸ hchk
          · exact hcurChk hcur hz c (by omega)
        · have hchk' := Bool.eq_false_iff.mpr hchk
          simp only [hchk', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
      · rw [stepPhase10_of_lt_nonzero_ge hcur hz hidx]
        simp only [PhaseInv, hpc]
        have hcC : (compileClosure φ).isAtomCode s.ctrl.curAtom :=
          hSv.2 s.ctrl.curAtom (by omega) hz
        let curA := decodeAtom φ s.ctrl.curAtom hcC
        have hcur_enc : encodeAtom φ curA = s.ctrl.curAtom := encodeAtom_decodeAtom φ _ hcC
        have hterm : curA.req .A = ∅ ∧ curA.req .BBar = ∅ :=
          (checkTerminalAt_iff φ curA).mp fun c hc => by
            rw [hcur_enc]; exact hcurChk hcur hz c (by omega)
        refine ⟨P, hSv, hSeq, hseen, hphi, fun F hF hlt => ?_, fun _ _ c hc => by omega⟩
        by_cases hEq : encodeAtom φ F = s.ctrl.curAtom
        · have : F = curA := encodeAtom_injective φ (hEq.trans hcur_enc.symm)
          subst this; exact hterm
        · exact hdone F hF (by omega)
  · rw [stepPhase10_of_ge hcur, PhaseInv, acceptState_ctrl_phase]
    refine Or.inl ⟨{
      steps := P.steps
      initAtom := P.initAtom
      initAtom_reqB := P.initAtom_reqB
      S := P.S
      S_one := P.S_one
      fNew := P.fNew
      g := P.g
      step := P.step
      terminal := fun F hF => hdone F hF (by have := encodeAtom_lt φ F; omega)
      features := hphi hseen }⟩

private theorem soundInv_step_phase11 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 11) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase11 s) := by
  rcases hs with ⟨ht, hna, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hUl, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have htnc : s.table.numCl = (compileClosure φ).numCl := congrArg ClosureTable.numCl ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hin, hloop, hphi, hUpart⟩
  by_cases hcl : s.ctrl.clIdx < s.table.numCl
  · by_cases hcur : s.ctrl.curAtom < s.numAtoms
    · rw [stepPhase11_of_lt_lt hcl hcur]
      simp only [PhaseInv, hpc]
      refine ⟨P, hSv, hSeq, hin, ?_, hphi, fun hcl' i hi => ?_⟩
      · intro hin'
        obtain ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, _⟩ := hloop hin'
        exact ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, fun hne => False.elim (hne rfl)⟩
      · by_cases hieq : i = s.ctrl.curAtom
        · subst hieq
          rw [list_getD_set_eq _ (by omega)]
          by_cases hc :
              (decide (s.bufs.S.getD s.ctrl.curAtom 0 ≠ 0) &&
                s.table.bitAt s.ctrl.curAtom (s.table.reqBBar.getD s.ctrl.clIdx 0)) = true
          · simp only [hc, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            exact ⟨hc.1, ht ▸ hc.2⟩
          · have hc' := Bool.eq_false_iff.mpr hc
            simp only [hc', Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
            intro ⟨h1, h2⟩
            exact hc (by rw [ht]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩)
        · rw [list_getD_set_ne _ (Ne.symm hieq)]
          exact hUpart hcl' i (by omega)
    · rw [stepPhase11_of_lt_ge hcl hcur]
      dsimp only [PhaseInv]
      have hUall : ∀ i < 2 ^ (compileClosure φ).m,
          s.bufs.U.getD i 0 ≠ 0 ↔
            s.bufs.S.getD i 0 ≠ 0 ∧
              (compileClosure φ).bitAt i ((compileClosure φ).reqBBar.getD s.ctrl.clIdx 0) = true :=
        fun i hi => hUpart (by omega) i (by omega)
      have hUv : bvValid φ s.bufs.U :=
        ⟨by rw [hUl, hna'], fun i hi hne => hSv.2 i hi ((hUall i hi).mp hne).1⟩
      refine ⟨P, hSv, hSeq, hin, ?_, hphi, fun i hi => by omega⟩
      intro hin'
      obtain ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, _⟩ := hloop hin'
      refine ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, fun _ hcllt => ⟨hUv, fun F hF hreq => ?_⟩⟩
      rcases runPrefix_orbit_reqBBar_or_obs P hy1 hF hreq (P.steps + 1 - y₀) (by omega) with
        ⟨k, hk1, hkle, hobs⟩ | hreqTop
      · exact Or.inl ⟨k, hk1, by omega, hobs⟩
      · refine Or.inr ?_
        let H := iterateAlign P.g y₀ (P.steps + 1 - y₀) F
        have hHmem : H ∈ P.S (P.steps + 1) := by
          have := runPrefix_orbit_mem P hy1 hF (P.steps + 1 - y₀) (by omega)
          have hyadd : y₀ + (P.steps + 1 - y₀) = P.steps + 1 := by omega
          rwa [hyadd] at this
        have hHS : s.bufs.S.getD (encodeAtom φ H) 0 ≠ 0 :=
          (mem_bvToFinset_iff φ _ _).mp (hSeq.symm ▸ hHmem)
        dsimp only at hreqTop
        have hHbit : (compileClosure φ).bitAt (encodeAtom φ H)
            ((compileClosure φ).reqBBar.getD s.ctrl.clIdx 0) = true := by
          rw [bitAt_reqBBar_encodeAtom φ H hcllt]; simp [H, hreqTop]
        exact (mem_bvToFinset_iff φ _ _).mpr ((hUall _ (encodeAtom_lt φ H)).mpr ⟨hHS, hHbit⟩)
  · rw [stepPhase11_of_ge hcl]
    dsimp only [PhaseInv]
    refine ⟨P, hSv, hSeq, ?_, hphi⟩
    intro hin'
    obtain ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, _⟩ := hloop hin'
    exact ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, fun _ hlt => by dsimp only at hlt; omega⟩

private theorem soundInv_step_phase12 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 12) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase12 s) := by
  rcases hs with ⟨ht, hna, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hin, hseen, htook, hclEq, hloop, hphi, heqPart⟩
  by_cases hcur : s.ctrl.curAtom < s.numAtoms
  · rw [stepPhase12_of_lt hcur]
    by_cases hEq : s.bufs.S.getD s.ctrl.curAtom 0 = s.bufs.S0.getD s.ctrl.curAtom 0
    · simp only [hEq, ↓reduceIte, PhaseInv, hpc]
      refine ⟨P, hSv, hSeq, hin, hseen, htook, hclEq,
        loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi, fun i hi => ?_⟩
      by_cases hieq : i = s.ctrl.curAtom
      · subst hieq; exact hEq
      · exact heqPart i (by omega)
    · simp only [hEq, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
  · rw [stepPhase12_of_ge hcur, PhaseInv, acceptState_ctrl_phase]
    obtain ⟨y₀, hy1, hyle, _, hS0eq, htk, hcldone, _⟩ := hloop hin
    have hy0_lt : y₀ < P.steps + 1 := htk htook
    have hSeqS0 : P.S (P.steps + 1) = P.S y₀ := by
      rw [← hSeq, ← hS0eq]
      exact bvToFinset_eq_of_getD_eq φ fun i hi => heqPart i (by omega)
    have hper_eq : y₀ + (P.steps + 1 - y₀) = P.steps + 1 := by omega
    refine Or.inr ⟨{
      threshold := y₀
      period := P.steps + 1 - y₀
      threshold_pos := hy1
      period_pos := by omega
      initAtom := P.initAtom
      initAtom_reqB := P.initAtom_reqB
      S := P.S
      S_one := P.S_one
      fNew := P.fNew
      g := P.g
      step := fun y hy hylt => P.step y hy (by omega)
      loop_eq := by rw [hper_eq]; exact hSeqS0
      loop_fulfilling := fun F hF ψ hψ => by
        have hcl : ψ ∈ closure φ := ((Atom.mem_req (F := F) (ψ := ψ)).mp hψ).1
        obtain ⟨c, hc, rfl⟩ := exists_clFormula_eq φ hcl
        obtain ⟨k, hk1, hkle, hobs⟩ := hcldone c (hclEq ▸ hc) F hF hψ
        exact ⟨k, hk1, by omega, hobs⟩
      features := by
        obtain ⟨y, hy1', hyle', F, hF, hmem⟩ := hphi hseen
        exact ⟨y, hy1', by omega, F, hF, hmem⟩ }⟩

private theorem soundInv_step_phase13 {φ : Formula ℕ} {s : MState}
    (hs : SizeInv φ s) (hpc : s.ctrl.phase = 13) (hpi : PhaseInv φ s) :
    PhaseInv φ (stepPhase13 s) := by
  rcases hs with ⟨ht, hna, _, _, _, _, _, _, _, _, _, _, hp13, _⟩
  have htm : s.table.m = (compileClosure φ).m := congrArg ClosureTable.m ht
  have htnc : s.table.numCl = (compileClosure φ).numCl := congrArg ClosureTable.numCl ht
  have hna' : s.numAtoms = 2 ^ (compileClosure φ).m := by rw [hna, htm]
  have hcl_lt : s.ctrl.clIdx < (compileClosure φ).numCl := by have := hp13 hpc; omega
  rw [PhaseInv, hpc] at hpi
  rcases hpi with ⟨P, hSv, hSeq, hin, hloop, hphi, hUzero⟩
  by_cases hcur : s.ctrl.curAtom < s.numAtoms
  · by_cases hz : s.bufs.U.getD s.ctrl.curAtom 0 = 0
    · rw [stepPhase13_of_lt_zero hcur hz]
      simp only [PhaseInv, hpc]
      refine ⟨P, hSv, hSeq, hin, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
        hphi, fun i hi => ?_⟩
      by_cases hieq : i = s.ctrl.curAtom
      · subst hieq; exact hz
      · exact hUzero i (by omega)
    · rw [stepPhase13_of_lt_nonzero hcur hz]
      dsimp only [PhaseInv]
      exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi⟩
  · rw [stepPhase13_of_ge hcur]
    have hUempty : bvToFinset φ s.bufs.U = ∅ :=
      bvToFinset_of_all_zero φ fun i hi => hUzero i (by omega)
    obtain ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone, hUinv⟩ := hloop hin
    have hcldone' : ∀ c < s.ctrl.clIdx + 1, ∀ F ∈ P.S y₀, clFormula φ c ∈ F.req .BBar →
        ∃ k, 1 ≤ k ∧ y₀ + k ≤ P.steps + 1 ∧
          clFormula φ c ∈ (iterateAlign P.g y₀ k F).obs := by
      intro c hc F hF hreq
      by_cases hceq : c = s.ctrl.clIdx
      · subst hceq
        rcases (hUinv (by omega) hcl_lt).2 F hF hreq with hok | hmem
        · exact hok
        · rw [hUempty] at hmem; simp at hmem
      · exact hcldone c (by omega) F hF hreq
    by_cases hnext : s.ctrl.clIdx + 1 < s.table.numCl
    · simp only [hnext, ↓reduceIte, PhaseInv]
      refine ⟨P, hSv, hSeq, hin, ?_, hphi, fun _ i hi => by omega⟩
      intro _
      exact ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone', fun hne => False.elim (hne rfl)⟩
    · simp only [hnext, ↓reduceIte, PhaseInv]
      refine ⟨P, hSv, hSeq, ?_, hphi⟩
      intro _
      exact ⟨y₀, hy1, hyle, hS0v, hS0eq, htk, hcldone', fun _ hlt => by dsimp only at hlt; omega⟩

private theorem soundInv_step (φ : Formula ℕ) (input : List Bool) {s : MState}
    (hs : SoundInv φ s) (choice : Bool) : SoundInv φ (abbMachine.step input s choice) := by
  refine ⟨sizeInv_step φ input hs.1 choice, ?_⟩
  by_cases hhalt : abbMachine.halted s = true
  · unfold NondeterministicQueryMachine.step; simp only [hhalt, ↓reduceIte]; exact hs.2
  · have hph : s.ctrl.phase ≤ 15 := hs.1.2.2.1
    have hph_lt : s.ctrl.phase < 14 := by
      rw [abbMachine_halted_iff] at hhalt; omega
    rw [abbMachine_step_of_lt14 input s choice hph_lt]
    match hpc : s.ctrl.phase with
    | 0 =>
      rw [abbStepByPhase_0, stepPhase0_eq]
      have hpi := hs.2; rw [PhaseInv, hpc] at hpi
      simpa [PhaseInv] using hpi
    | 1 =>
      rw [abbStepByPhase_1]
      have hpi := hs.2; rw [PhaseInv, hpc] at hpi
      by_cases hlt : s.ctrl.idx < s.table.m
      · rw [stepPhase1_of_lt choice hlt]; simp only [PhaseInv, hpc]; exact hpi
      · rw [stepPhase1_of_ge choice hlt]; dsimp only [PhaseInv]
        exact ⟨hpi.1, hpi.2.1, hpi.2.2.1, hpi.2.2.2, fun _ h => by omega, fun _ h => by omega⟩
    | 2 =>
      rw [abbStepByPhase_2]
      exact soundInv_step_phase2 hs.1 hpc hs.2
    | 3 =>
      rw [abbStepByPhase_3]
      have hpi := hs.2; rw [PhaseInv, hpc] at hpi
      rcases hpi with ⟨P, hSv, hSeq, hloop, hphi⟩
      cases hm : s.flags.mode
      · rw [stepPhase3_of_not_mode choice hm]
        cases choice
        · dsimp only [PhaseInv]
          exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi⟩
        · by_cases hsphi : s.flags.seenPhi = true
          · simp only [hsphi, ↓reduceIte, PhaseInv]
            exact ⟨P, hSv, hSeq, trivial, hphi, fun _ _ h => by omega, fun _ _ _ h => by omega⟩
          · have hsphi' := Bool.eq_false_iff.mpr hsphi
            simp only [hsphi', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
      · cases hin : s.flags.inLoop
        · rw [stepPhase3_of_mode_not_inLoop choice hm hin]
          cases choice
          · dsimp only [PhaseInv]
            exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
              hphi⟩
          · simp only [↓reduceIte, PhaseInv]
            refine ⟨P, hSv, hSeq, trivial, ?_, hphi, fun _ _ h => by omega⟩
            intro _
            exact ⟨P.steps + 1, by omega, le_rfl, hSv, hSeq, fun h => by simp at h,
              fun _ h => by dsimp only at h; omega, fun hne => False.elim (hne rfl)⟩
        · rw [stepPhase3_of_mode_inLoop choice hm hin]
          cases choice
          · dsimp only [PhaseInv]
            exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
              hphi⟩
          · by_cases hok : (s.flags.seenPhi && s.flags.tookLoopStep &&
                decide (s.ctrl.clIdx = s.table.numCl)) = true
            · simp only [hok, ↓reduceIte, PhaseInv]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              exact ⟨P, hSv, hSeq, hin, hok.1.1, hok.1.2, hs.1.1 ▸ hok.2,
                loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi,
                fun _ h => by omega⟩
            · have hok' := Bool.eq_false_iff.mpr hok
              simp only [hok', Bool.false_eq_true, ↓reduceIte, PhaseInv, rejectState_ctrl_phase]
    | 4 =>
      rw [abbStepByPhase_4]
      have hpi := hs.2; rw [PhaseInv, hpc] at hpi
      rcases hpi with ⟨P, hSv, hSeq, hloop, hphi⟩
      by_cases hlt : s.ctrl.idx < s.table.m
      · rw [stepPhase4_of_lt choice hlt]; simp only [PhaseInv, hpc]
        exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi⟩
      · rw [stepPhase4_of_ge choice hlt]; dsimp only [PhaseInv]
        exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩), hphi,
          fun _ h => by omega, fun _ h => by omega⟩
    | 5 => rw [abbStepByPhase_5]; exact soundInv_step_phase5 hs.1 hpc hs.2
    | 6 => rw [abbStepByPhase_6]; exact soundInv_step_phase6 hs.1 hpc hs.2
    | 7 => rw [abbStepByPhase_7]; exact soundInv_step_phase7 hs.1 hpc hs.2
    | 8 =>
      rw [abbStepByPhase_8]
      have hpi := hs.2; rw [PhaseInv, hpc] at hpi
      rcases hpi with ⟨P, hSv, hSeq, hloop, hmid, hScur⟩
      by_cases hlt : s.ctrl.idx < s.table.m
      · rw [stepPhase8_of_lt choice hlt]; simp only [PhaseInv, hpc]
        exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
          hmid, hScur⟩
      · rw [stepPhase8_of_ge choice hlt]; dsimp only [PhaseInv]
        exact ⟨P, hSv, hSeq, loopInv_congr hloop rfl rfl rfl rfl (fun _ => ⟨by omega, rfl⟩),
          hmid, hScur, fun _ h => by omega, fun _ h => by omega⟩
    | 9 => rw [abbStepByPhase_9]; exact soundInv_step_phase9 hs.1 hpc hs.2
    | 10 => rw [abbStepByPhase_10]; exact soundInv_step_phase10 hs.1 hpc hs.2
    | 11 => rw [abbStepByPhase_11]; exact soundInv_step_phase11 hs.1 hpc hs.2
    | 12 => rw [abbStepByPhase_12]; exact soundInv_step_phase12 hs.1 hpc hs.2
    | 13 => rw [abbStepByPhase_13]; exact soundInv_step_phase13 hs.1 hpc hs.2
    | _ + 14 => omega

private theorem soundInv_run (φ : Formula ℕ) (choices : List Bool) :
    SoundInv φ ((abbMachine.withInit (startState φ)).run (encFormula φ) choices) := by
  rw [NondeterministicQueryMachine.run_withInit]
  suffices ∀ s, SoundInv φ s → SoundInv φ (abbMachine.replay (encFormula φ) choices s) from
    this (startState φ) (soundInv_startState φ)
  induction choices with
  | nil => intro s hs; exact hs
  | cons b bs ih =>
    intro s hs
    rw [NondeterministicQueryMachine.replay_cons]
    exact ih _ (soundInv_step φ (encFormula φ) hs b)

/-- **Soundness of `abbMachine`**: if `abbMachine` accepts `encFormula φ`, then `φ` is
satisfiable. -/
theorem abbMachine_accepts_sound (φ : Formula ℕ)
    (hacc : (abbMachine.withInit (startState φ)).Accepts (encFormula φ)) :
    Satisfiable φ := by
  obtain ⟨choices, _, haccept⟩ := hacc
  have hinv := soundInv_run φ choices
  set s := (abbMachine.withInit (startState φ)).run (encFormula φ) choices
  have hph15 : s.ctrl.phase = 15 := (abbMachine_accept_iff s).mp haccept
  have hrun : Nonempty (FiniteShadingRun φ) ∨ Nonempty (InfiniteShadingLasso φ) := by
    have hpi := hinv.2
    rw [PhaseInv, hph15] at hpi
    exact hpi
  exact (satisfiable_iff_shadingRun_or_lasso φ).mpr hrun

end Papers.arxiv_0912_3429
