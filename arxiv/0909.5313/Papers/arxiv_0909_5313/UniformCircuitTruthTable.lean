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

public import Papers.arxiv_0909_5313.UniformCircuitCombinators

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constant-Width Truth-Table Circuits (`O(1)` Depth & Size)

This module compiles any fixed-width Boolean function `f : (Fin wIn → Bool) → (Fin wOut → Bool)`
into a constant-size, constant-depth logspace-uniform `StageSpec` (`StageSpec.ofTruthTable`),
providing `O(1)`-depth arithmetic gadgets over fixed finite rings (`ZMod p`, `ZMod (p ^ E)`) and
fixed finite groups.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-! ### Constant-Width Truth-Table Stage (`O(1)` Depth & Size) -/

section TruthTableStage

/-- Constant-width truth-table gate specification for `f : (Fin wIn → Bool) → (Fin wOut → Bool)`:
* Gate `0`: `const false` (wire `wIn`)
* Gate `1`: `const true` (wire `wIn + 1`)
* Gates `2 .. 2 + wIn - 1`: negated inputs `¬x_i` (wire `wIn + 2 + i`)
* Gates `2 + wIn + a * wIn + t` (`a < 2 ^ wIn, t < wIn`): minterm conjunction chains
* Gates `2 + wIn + 2 ^ wIn * wIn + j * 2 ^ wIn + a` (`j < wOut, a < 2 ^ wIn`): output OR chains.
-/
private def ttNumGates (wIn wOut : ℕ) : ℕ :=
  2 + wIn + 2 ^ wIn * wIn + wOut * 2 ^ wIn

private def ttMintermWire (wIn a : ℕ) : ℕ :=
  if wIn = 0 then wIn + 1 else wIn + (2 + wIn + a * wIn + (wIn - 1))

private def ttGateAt {wIn wOut : ℕ} (f : (Fin wIn → Bool) → (Fin wOut → Bool))
    (g : ℕ) : Boolean.Op × List ℕ :=
  let A := 2 ^ wIn
  let B := 2 + wIn
  let M := B + A * wIn
  if g = 0 then (.const false, [])
  else if g = 1 then (.const true, [])
  else if g < B then (.not, [g - 2])
  else if g < M then
    let idx := g - B
    let a := idx / wIn
    let t := idx % wIn
    let lit := if a.testBit t then t else wIn + 2 + t
    let prev := if t = 0 then wIn + 1 else wIn + B + a * wIn + (t - 1)
    (.and, [prev, lit])
  else if g < M + wOut * A then
    let idx := g - M
    let j := idx / A
    let a := idx % A
    let bit := if hj : j < wOut then f (fun i ↦ a.testBit i.val) ⟨j, hj⟩ else false
    let term := if bit then ttMintermWire wIn a else wIn
    let prev := if a = 0 then wIn else wIn + M + j * A + (a - 1)
    (.or, [prev, term])
  else (.const false, [])

private def ttOutputAt (wIn j : ℕ) : ℕ :=
  let A := 2 ^ wIn
  let M := 2 + wIn + A * wIn
  wIn + M + j * A + (A - 1)

private theorem ttGateAt_wf {wIn wOut : ℕ} (f : (Fin wIn → Bool) → (Fin wOut → Bool))
    {g : ℕ} (hg : g < ttNumGates wIn wOut) :
    (ttGateAt f g).2.length = Boolean.signature.Arity (ttGateAt f g).1 ∧
    ∀ w ∈ (ttGateAt f g).2, w < wIn + g := by
  unfold ttNumGates at hg
  unfold ttGateAt
  by_cases h0 : g = 0
  · simp only [h0, ↓reduceIte]; exact ⟨rfl, fun _ hw ↦ by cases hw⟩
  by_cases h1 : g = 1
  · simp only [h1, ↓reduceIte]; exact ⟨rfl, fun _ hw ↦ by cases hw⟩
  by_cases h2 : g < 2 + wIn
  · simp only [h0, h1, h2, ↓reduceIte]
    refine ⟨rfl, fun w hw ↦ ?_⟩; simp only [List.mem_singleton] at hw; subst hw; omega
  by_cases h3 : g < 2 + wIn + 2 ^ wIn * wIn
  · simp only [h0, h1, h2, h3, ↓reduceIte]
    have hwIn : 0 < wIn := by
      by_contra h; have : wIn = 0 := by omega
      simp [this] at h2 h3; omega
    set idx := g - (2 + wIn)
    set a := idx / wIn
    set t := idx % wIn
    have ht : t < wIn := Nat.mod_lt _ hwIn
    have hdecomp : a * wIn + t = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx wIn
    refine ⟨rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> split_ifs <;> omega
  · simp only [h0, h1, h2, h3, hg, ↓reduceIte]
    have hA : 0 < 2 ^ wIn := Nat.pow_pos (by omega)
    set idx := g - (2 + wIn + 2 ^ wIn * wIn)
    set j := idx / 2 ^ wIn
    set a := idx % 2 ^ wIn
    have ha : a < 2 ^ wIn := Nat.mod_lt _ hA
    have hdecomp : j * 2 ^ wIn + a = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx (2 ^ wIn)
    refine ⟨rfl, fun w hw ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · split_ifs <;> omega
    · by_cases hbit : (if hj : j < wOut then f (fun i ↦ a.testBit i.val) ⟨j, hj⟩ else false) = true
      · simp only [hbit, ↓reduceIte]
        unfold ttMintermWire
        by_cases hw0 : wIn = 0
        · simp only [hw0, ↓reduceIte]; omega
        · simp only [hw0, ↓reduceIte]
          have h1 : (a + 1) * wIn ≤ 2 ^ wIn * wIn := Nat.mul_le_mul_right _ ha
          rw [Nat.succ_mul] at h1; omega
      · have hbf : (if hj : j < wOut then f (fun i ↦ a.testBit i.val) ⟨j, hj⟩ else false) = false :=
          Bool.eq_false_iff.mpr hbit
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega

private theorem ttGateAt_of_ge {wIn wOut : ℕ} (f : (Fin wIn → Bool) → (Fin wOut → Bool))
    {g : ℕ} (hg : ttNumGates wIn wOut ≤ g) :
    ttGateAt f g = (.const false, []) := by
  unfold ttNumGates at hg
  unfold ttGateAt
  simp only [show g ≠ 0 by omega, show g ≠ 1 by omega, show ¬(g < 2 + wIn) by omega,
    show ¬(g < 2 + wIn + 2 ^ wIn * wIn) by omega,
    show ¬(g < 2 + wIn + 2 ^ wIn * wIn + wOut * 2 ^ wIn) by omega, ↓reduceIte]

/-- Compile ANY fixed-width Boolean function `f : (Fin wIn → Bool) → (Fin wOut → Bool)` into a
constant-size, constant-depth logspace-uniform `StageSpec`. -/
def StageSpec.ofTruthTable {wIn wOut : ℕ} (f : (Fin wIn → Bool) → (Fin wOut → Bool)) :
    StageSpec where
  inLen := fun _ ↦ wIn
  outLen := fun _ ↦ wOut
  numGates := fun _ ↦ ttNumGates wIn wOut
  gateAt := fun p ↦ ttGateAt f p.2
  outputAt := fun p ↦ ttOutputAt wIn p.2
  depthBound := fun _ ↦ ttNumGates wIn wOut
  gate_wf := fun _ _ hg ↦ ttGateAt_wf f hg
  output_wf := fun _ j hj ↦ by
    unfold ttOutputAt ttNumGates
    dsimp only
    have hA : 0 < 2 ^ wIn := Nat.pow_pos (by omega)
    have h1 : (j + 1) * 2 ^ wIn ≤ wOut * 2 ^ wIn := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul] at h1
    omega
  inLen_poly := poly_const wIn
  outLen_poly := poly_const wOut
  numGates_poly := poly_const (ttNumGates wIn wOut)
  inLen_space := budget_const wIn
  outLen_space := budget_const wOut
  numGates_space := budget_const (ttNumGates wIn wOut)
  gateAt_space := by
    let C := ttNumGates wIn wOut
    have hg := ComputableInSpace.snd encNat encNat
    have hcl : ComputableInSpace
        (fun p : ℕ × ℕ ↦ (⟨min p.2 C, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (C + 1)))
        (encPair encNat encNat) (Fin.valEmbedding.trans encNat)
        (fun p ↦ (encPair encNat encNat p).length) := by
      have hmin := budget_ite (budget_natLt hg (budget_const C)) hg (budget_const C)
      exact hmin.of_enc_eq fun p ↦ by
        change encNat (min p.2 C) = encNat (if decide (p.2 < C) = true then p.2 else C)
        congr 1; simp only [decide_eq_true_eq]; split_ifs <;> omega
    refine (budget_finite (encC := Boolean.encGate) (fun i : Fin (C + 1) ↦ ttGateAt f i.val)
      hcl).of_enc_eq fun p ↦ ?_
    congr 1
    by_cases hlt : p.2 < C
    · simp [Nat.min_eq_left hlt.le]
    · have hge : C ≤ p.2 := by omega
      dsimp only
      rw [Nat.min_eq_right hge, ttGateAt_of_ge f le_rfl, ttGateAt_of_ge f hge]
  outputAt_space := by
    have hj := ComputableInSpace.snd encNat encNat
    exact (budget_natAdd
      (budget_natAdd (budget_const (wIn + (2 + wIn + 2 ^ wIn * wIn)))
        (budget_natMul hj (budget_const (2 ^ wIn))))
      (budget_const (2 ^ wIn - 1))).of_enc_eq fun _ ↦ rfl
  depth_le := fun n g hg ↦ by
    have hle := StageSpec.stageWireDepth_le_of_layer (fun _ ↦ wIn) (fun _ ↦ ttNumGates wIn wOut)
      (fun p ↦ ttGateAt f p.2) (fun _ _ hg' ↦ ttGateAt_wf f hg') n
      (fun w ↦ if w < wIn then 0 else w - wIn + 1)
      (fun _ _ ↦ by simp)
      (fun g' hg' w hw ↦ by
        have hlt := (ttGateAt_wf f hg').2 w hw
        split_ifs <;> omega)
      (wIn + g) (by omega)
    simp only [show ¬(wIn + g < wIn) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at hle
    omega

/-- Input width of `StageSpec.ofTruthTable`. -/
theorem StageSpec.inLen_ofTruthTable {wIn wOut : ℕ}
    (f : (Fin wIn → Bool) → (Fin wOut → Bool)) :
    (StageSpec.ofTruthTable f).inLen = fun _ ↦ wIn := by rfl

/-- Output width of `StageSpec.ofTruthTable`. -/
theorem StageSpec.outLen_ofTruthTable {wIn wOut : ℕ}
    (f : (Fin wIn → Bool) → (Fin wOut → Bool)) :
    (StageSpec.ofTruthTable f).outLen = fun _ ↦ wOut := by rfl

/-- Constant depth bound of `StageSpec.ofTruthTable`. -/
theorem StageSpec.depthBound_ofTruthTable {wIn wOut : ℕ}
    (f : (Fin wIn → Bool) → (Fin wOut → Bool)) :
    ∃ C : ℕ, ∀ n, (StageSpec.ofTruthTable f).depthBound n = C :=
  ⟨ttNumGates wIn wOut, fun _ ↦ rfl⟩

theorem StageSpec.eval_ofTruthTable {wIn wOut : ℕ}
    (f : (Fin wIn → Bool) → (Fin wOut → Bool)) (n : ℕ) (x : ℕ → Bool) {j : ℕ} (hj : j < wOut) :
    (StageSpec.ofTruthTable f).eval n x j = f (fun i ↦ x i.val) ⟨j, hj⟩ := by
  let S := StageSpec.ofTruthTable f
  set A := 2 ^ wIn
  set B := 2 + wIn
  set M := B + A * wIn
  have hA_pos : 0 < A := Nat.pow_pos (by omega)
  have h0 : S.wireVal n x wIn = false := by
    have h := S.wireVal_gate n x (g :=
      0) (by change 0 < ttNumGates wIn wOut; unfold ttNumGates; omega)
    simpa [S, ofTruthTable, ttGateAt, UniformCircuitSpec.boolInterp_const] using h
  have h1 : S.wireVal n x (wIn + 1) = true := by
    have h := S.wireVal_gate n x (g :=
      1) (by change 1 < ttNumGates wIn wOut; unfold ttNumGates; omega)
    have hga : S.gateAt (n, 1) = (.const true, []) := by
      change ttGateAt f 1 = _; unfold ttGateAt; simp
    change S.wireVal n x (S.inLen n + 1) = true
    rw [h, hga]
    rfl
  have hneg (i : ℕ) (hi : i < wIn) : S.wireVal n x (wIn + 2 + i) = !x i := by
    have hg : 2 + i < S.numGates n := by
      change 2 + i < ttNumGates wIn wOut; unfold ttNumGates; omega
    have h := S.wireVal_gate n x hg
    rw [show wIn + 2 + i = wIn + (2 + i) by omega]
    change S.wireVal n x (S.inLen n + (2 + i)) = _
    rw [h]
    have hga : S.gateAt (n, 2 + i) = (.not, [i]) := by
      change ttGateAt f (2 + i) = _
      unfold ttGateAt
      simp [show 2 + i ≠ 1 by omega, show 2 + i < 2 + wIn by omega]
    rw [hga]
    change (!S.wireVal n x i) = !x i
    rw [S.wireVal_lt_inLen n x hi]
  have hminterm (a : ℕ) (ha : a < A) :
      S.wireVal n x (ttMintermWire wIn a) = true ↔ ∀ i < wIn, x i = a.testBit i := by
    by_cases hw0 : wIn = 0
    · subst hw0
      simp [ttMintermWire, h1]
    · have hw_pos : 0 < wIn := by omega
      have hchain : ∀ t < wIn,
          S.wireVal n x (wIn + B + a * wIn + t) = true ↔ ∀ i ≤ t, x i = a.testBit i := by
        intro t
        induction t with
        | zero =>
          intro ht
          set g := B + a * wIn
          have hg : g < S.numGates n := by
            change g < ttNumGates wIn wOut; unfold ttNumGates
            have hle : (a + 1) * wIn ≤ A * wIn := Nat.mul_le_mul_right _ ha
            rw [Nat.succ_mul] at hle; dsimp only [A, B, g] at hle ⊢; omega
          have h := S.wireVal_gate n x hg
          have hga : S.gateAt (n, g) = (.and, [wIn + 1, if a.testBit 0 then 0 else wIn + 2]) := by
            change ttGateAt f g = _
            unfold ttGateAt
            have hltM : g < 2 + wIn + 2 ^ wIn * wIn := by
              have hle : (a + 1) * wIn ≤ A * wIn := Nat.mul_le_mul_right _ ha
              rw [Nat.succ_mul] at hle; dsimp only [A, B, g] at hle ⊢; omega
            have hsub : g - (2 + wIn) = a * wIn := by dsimp only [g, B]; omega
            have hdiv : (a * wIn) / wIn = a := Nat.mul_div_cancel _ hw_pos
            have hmod : (a * wIn) % wIn = 0 := Nat.mul_mod_left a wIn
            simp only [show g ≠ 0 by dsimp only [g, B]; omega,
              show g ≠ 1 by dsimp only [g, B]; omega,
              show ¬(g < 2 + wIn) by dsimp only [g, B]; omega,
              hltM, ↓reduceIte, hsub, hdiv, hmod, Nat.add_zero]
          rw [show wIn + B + a * wIn + 0 = S.inLen n + g by change _ = wIn + g; omega, h, hga]
          change (S.wireVal n x (wIn + 1) && S.wireVal n x (if a.testBit 0 then 0 else wIn + 2)) =
            true ↔ _
          rw [h1, Bool.true_and]
          by_cases hb : a.testBit 0 = true
          · simp only [hb, ↓reduceIte, S.wireVal_lt_inLen n x hw_pos]
            constructor
            · intro hx i hi; rcases Nat.le_zero.mp hi with rfl; rw [hb]; exact hx
            · intro hall; rw [hall 0 le_rfl, hb]
          · have hbf : a.testBit 0 = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            rw [show wIn + 2 = wIn + 2 + 0 from rfl, hneg 0 hw_pos]
            constructor
            · intro hx i hi; rcases Nat.le_zero.mp hi with rfl
              rw [hbf]; cases hx0 : x 0 <;> simp_all
            · intro hall; rw [hall 0 le_rfl, hbf]; rfl
        | succ t ih =>
          intro ht
          set g := B + a * wIn + (t + 1)
          have hg : g < S.numGates n := by
            change g < ttNumGates wIn wOut; unfold ttNumGates
            have hle : (a + 1) * wIn ≤ A * wIn := Nat.mul_le_mul_right _ ha
            rw [Nat.succ_mul] at hle; dsimp only [A, B, g] at hle ⊢; omega
          have h := S.wireVal_gate n x hg
          have hga : S.gateAt (n, g) = (.and, [wIn + B + a * wIn + t,
              if a.testBit (t + 1) then t + 1 else wIn + 2 + (t + 1)]) := by
            change ttGateAt f g = _
            unfold ttGateAt
            have hltM : g < 2 + wIn + 2 ^ wIn * wIn := by
              have hle : (a + 1) * wIn ≤ A * wIn := Nat.mul_le_mul_right _ ha
              rw [Nat.succ_mul] at hle; dsimp only [A, B, g] at hle ⊢; omega
            have hsub : g - (2 + wIn) = a * wIn + (t + 1) := by dsimp only [g, B]; omega
            have hdiv : (a * wIn + (t + 1)) / wIn = a := by
              rw [show a * wIn + (t + 1) = (t + 1) + wIn * a by ring,
                Nat.add_mul_div_left _ _ hw_pos, Nat.div_eq_of_lt ht, Nat.zero_add]
            have hmod : (a * wIn + (t + 1)) % wIn = t + 1 := by
              rw [show a * wIn + (t + 1) = (t + 1) + wIn * a by ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
            simp only [show g ≠ 0 by dsimp only [g, B]; omega,
              show g ≠ 1 by dsimp only [g, B]; omega,
              show ¬(g < 2 + wIn) by dsimp only [g, B]; omega,
              hltM, ↓reduceIte, hsub, hdiv, hmod, Nat.succ_ne_zero, Nat.add_sub_cancel, B]
          rw [show wIn + B + a * wIn + (t + 1) = S.inLen n + g by change _ = wIn + g; omega, h, hga]
          change (S.wireVal n x (wIn + B + a * wIn + t) &&
            S.wireVal n x (if a.testBit (t + 1) then t + 1 else wIn + 2 + (t + 1))) = true ↔ _
          rw [Bool.and_eq_true, ih (by omega)]
          have hlit : S.wireVal n x (if a.testBit (t + 1) then t + 1 else wIn + 2 + (t + 1)) =
            true ↔
              x (t + 1) = a.testBit (t + 1) := by
            by_cases hb : a.testBit (t + 1) = true
            · simp only [hb, ↓reduceIte, S.wireVal_lt_inLen n x ht]
            · have hbf : a.testBit (t + 1) = false := Bool.eq_false_iff.mpr hb
              simp only [hbf, Bool.false_eq_true, ↓reduceIte, hneg (t + 1) ht]
              cases x (t + 1) <;> simp
          rw [hlit]
          constructor
          · rintro ⟨hprev, hnow⟩ i hi
            rcases eq_or_lt_of_le hi with rfl | hlt
            · exact hnow
            · exact hprev i (by omega)
          · intro hall; exact ⟨fun i hi ↦ hall i (by omega), hall (t + 1) le_rfl⟩
      unfold ttMintermWire
      simp only [hw0, ↓reduceIte, show wIn + (2 + wIn + a * wIn + (wIn - 1)) =
        wIn + B + a * wIn + (wIn - 1) by omega, hchain (wIn - 1) (by omega)]
      constructor
      · intro h i hi; exact h i (by omega)
      · intro h i hi; exact h i (by omega)
  -- Now prove the OR-chain invariant for output `j`.
  have hor : ∀ a < A,
      S.wireVal n x (wIn + M + j * A + a) = true ↔
        ∃ b ≤ a, f (fun i ↦ b.testBit i.val) ⟨j, hj⟩ = true ∧ ∀ i < wIn, x i = b.testBit i := by
    intro a
    induction a with
    | zero =>
      intro ha
      set g := M + j * A
      have hg : g < S.numGates n := by
        change g < ttNumGates wIn wOut; unfold ttNumGates
        have hle : (j + 1) * A ≤ wOut * A := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at hle; dsimp only [A, B, M, g] at hle ⊢; omega
      have h := S.wireVal_gate n x hg
      have hga : S.gateAt (n, g) = (.or, [wIn,
          if f (fun i ↦ (0 : ℕ).testBit i.val) ⟨j, hj⟩ then ttMintermWire wIn 0 else wIn]) := by
        change ttGateAt f g = _
        unfold ttGateAt
        have hltTot : g < 2 + wIn + 2 ^ wIn * wIn + wOut * 2 ^ wIn := hg
        have hsub : g - (2 + wIn + 2 ^ wIn * wIn) = j * 2 ^ wIn := by dsimp only [g, M, B, A]; omega
        have hdiv : (j * 2 ^ wIn) / 2 ^ wIn = j := Nat.mul_div_cancel _ hA_pos
        have hmod : (j * 2 ^ wIn) % 2 ^ wIn = 0 := Nat.mul_mod_left j (2 ^ wIn)
        simp only [show g ≠ 0 by dsimp only [g, M, B]; omega,
          show g ≠ 1 by dsimp only [g, M, B]; omega,
          show ¬(g < 2 + wIn) by dsimp only [g, M, B]; omega,
          show ¬(g < 2 + wIn + 2 ^ wIn * wIn) by dsimp only [g, M, B, A]; omega,
          hltTot, ↓reduceIte, hsub, hdiv, hmod, hj, ↓reduceDIte]
      rw [show wIn + M + j * A + 0 = S.inLen n + g by change _ = wIn + g; omega, h, hga]
      change (S.wireVal n x wIn || S.wireVal n x (if f (fun i ↦ (0 : ℕ).testBit i.val) ⟨j, hj⟩
        then ttMintermWire wIn 0 else wIn)) = true ↔ _
      rw [h0, Bool.false_or]
      by_cases hfj : f (fun i ↦ (0 : ℕ).testBit i.val) ⟨j, hj⟩ = true
      · simp only [hfj, ↓reduceIte, hminterm 0 hA_pos]
        constructor
        · intro hx; exact ⟨0, le_rfl, hfj, hx⟩
        · rintro ⟨b, hb0, -, hx⟩; rcases Nat.le_zero.mp hb0 with rfl; exact hx
      · have hfjf : f (fun i ↦ (0 : ℕ).testBit i.val) ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hfj
        simp only [hfjf, Bool.false_eq_true, ↓reduceIte, h0]
        constructor
        · intro h; cases h
        · rintro ⟨b, hb0, hfb, -⟩; rcases Nat.le_zero.mp hb0 with rfl; exact hfj hfb
    | succ a ih =>
      intro ha
      set g := M + j * A + (a + 1)
      have hg : g < S.numGates n := by
        change g < ttNumGates wIn wOut; unfold ttNumGates
        have hle : (j + 1) * A ≤ wOut * A := Nat.mul_le_mul_right _ hj
        rw [Nat.succ_mul] at hle; dsimp only [A, B, M, g] at hle ⊢; omega
      have h := S.wireVal_gate n x hg
      have hga : S.gateAt (n, g) = (.or, [wIn + M + j * A + a,
          if f (fun i ↦ (a + 1).testBit i.val) ⟨j, hj⟩ then ttMintermWire wIn (a +
            1) else wIn]) := by
        change ttGateAt f g = _
        unfold ttGateAt
        have hltTot : g < 2 + wIn + 2 ^ wIn * wIn + wOut * 2 ^ wIn := hg
        have hsub : g - (2 + wIn + 2 ^ wIn * wIn) = j * 2 ^ wIn + (a + 1) := by
          dsimp only [g, M, B, A]; omega
        have hdiv : (j * 2 ^ wIn + (a + 1)) / 2 ^ wIn = j := by
          rw [show j * 2 ^ wIn + (a + 1) = (a + 1) + 2 ^ wIn * j by ring,
            Nat.add_mul_div_left _ _ hA_pos, Nat.div_eq_of_lt ha, Nat.zero_add]
        have hmod : (j * 2 ^ wIn + (a + 1)) % 2 ^ wIn = a + 1 := by
          rw [show j * 2 ^ wIn + (a + 1) = (a + 1) + 2 ^ wIn * j by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        simp only [show g ≠ 0 by dsimp only [g, M, B]; omega,
          show g ≠ 1 by dsimp only [g, M, B]; omega,
          show ¬(g < 2 + wIn) by dsimp only [g, M, B]; omega,
          show ¬(g < 2 + wIn + 2 ^ wIn * wIn) by dsimp only [g, M, B, A]; omega,
          hltTot, ↓reduceIte, hsub, hdiv, hmod,
          hj, ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel, M, B, A]
      rw [show wIn + M + j * A + (a + 1) = S.inLen n + g by change _ = wIn + g; omega, h, hga]
      change (S.wireVal n x (wIn + M + j * A + a) || S.wireVal n x
        (if f (fun i ↦ (a + 1).testBit i.val) ⟨j, hj⟩ then ttMintermWire wIn (a + 1) else wIn)) =
        true ↔ _
      rw [Bool.or_eq_true, ih (by omega)]
      have hterm : S.wireVal n x (if f (fun i ↦ (a + 1).testBit i.val) ⟨j, hj⟩
          then ttMintermWire wIn (a + 1) else wIn) = true ↔
          f (fun i ↦ (a + 1).testBit i.val) ⟨j, hj⟩ = true ∧
            ∀ i < wIn, x i = (a + 1).testBit i := by
        by_cases hfj : f (fun i ↦ (a + 1).testBit i.val) ⟨j, hj⟩ = true
        · simp only [hfj, ↓reduceIte, hminterm (a + 1) ha, true_and]
        · have hfjf : f (fun i ↦ (a + 1).testBit i.val) ⟨j, hj⟩ = false := Bool.eq_false_iff.mpr hfj
          simp only [hfjf, Bool.false_eq_true, ↓reduceIte, h0, false_and]
      rw [hterm]
      constructor
      · rintro (⟨b, hb, hfb, hxb⟩ | ⟨hfa, hxa⟩)
        · exact ⟨b, by omega, hfb, hxb⟩
        · exact ⟨a + 1, le_rfl, hfa, hxa⟩
      · rintro ⟨b, hb, hfb, hxb⟩
        rcases eq_or_lt_of_le hb with rfl | hlt
        · exact Or.inr ⟨hfb, hxb⟩
        · exact Or.inl ⟨b, by omega, hfb, hxb⟩
  -- Construct the unique `a₀ < 2 ^ wIn` matching `x` on `< wIn`.
  have hsum_lt : ∀ k : ℕ, (∑ i ∈ Finset.range k, if x i then 2 ^ i else 0) < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ', two_mul]
      split_ifs <;> omega
  let a₀ : ℕ := ∑ i ∈ Finset.range wIn, if x i then 2 ^ i else 0
  have ha₀_lt : a₀ < A := hsum_lt wIn
  have ha₀_bit (i : ℕ) (hi : i < wIn) : a₀.testBit i = x i := by
    have hgen : ∀ (k : ℕ) (i : ℕ), i < k →
        ((∑ t ∈ Finset.range k, if x t then 2 ^ t else 0) / 2 ^ i) % 2 = if x i then 1 else 0 := by
      intro k
      induction k with
      | zero => intro i hi; omega
      | succ k ih =>
        intro i hi
        rw [Finset.sum_range_succ]
        have hlt_k : (∑ t ∈ Finset.range k, if x t then 2 ^ t else 0) < 2 ^ k := hsum_lt k
        by_cases hik : i = k
        · subst hik
          by_cases hxi : x i = true
          · simp only [hxi, ↓reduceIte]
            rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hlt_k]
          · have hxif : x i = false := Bool.eq_false_iff.mpr hxi
            simp only [hxif, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              Nat.div_eq_of_lt hlt_k, Nat.zero_mod]
        · have hi_lt : i < k := by omega
          by_cases hxk : x k = true
          · simp only [hxk, ↓reduceIte]
            have hpow : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
              rw [← mul_assoc, ← pow_succ, ← pow_add, show i + 1 + (k - i - 1) = k by omega]
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
              Nat.add_mul_mod_self_left, ih i hi_lt]
          · have hxkf : x k = false := Bool.eq_false_iff.mpr hxk
            simp only [hxkf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih i hi_lt]
    rw [Nat.testBit_eq_decide_div_mod_eq, hgen wIn i hi]
    cases x i <;> rfl
  have hiff : S.eval n x j = true ↔ f (fun i ↦ x i.val) ⟨j, hj⟩ = true := by
    have hout : S.outputAt (n, j) = wIn + M + j * A + (A - 1) := by
      dsimp only [S, ofTruthTable, ttOutputAt, M, B, A]
    rw [StageSpec.eval_eq, hout, hor (A - 1) (by omega)]
    constructor
    · rintro ⟨b, -, hfb, hxb⟩
      have hfn : (fun i : Fin wIn ↦ b.testBit i.val) = fun i ↦ x i.val :=
        funext fun i ↦ (hxb i.val i.isLt).symm
      rwa [hfn] at hfb
    · intro hfx
      refine ⟨a₀, by omega, ?_, fun i hi ↦ (ha₀_bit i hi).symm⟩
      have hfn : (fun i : Fin wIn ↦ a₀.testBit i.val) = fun i ↦ x i.val :=
        funext fun i ↦ ha₀_bit i.val i.isLt
      rwa [hfn]
  cases hL : S.eval n x j <;> cases hR : f (fun i ↦ x i.val) ⟨j, hj⟩ <;> simp_all

end TruthTableStage

end Papers.arxiv_0909_5313

