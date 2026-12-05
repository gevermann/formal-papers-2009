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

public import Papers.arxiv_0909_5313.LogSpaceToNC2
public import Papers.arxiv_0909_5313.UniformCircuitCombinators

import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Binary Tree Reductions and Logspace-Bit Stages for `StageSpec`

This module extends `StageSpec` with three high-level circuit builders:

* **`StageSpec.bufferOutputs`**: appends 1-depth identity buffers so every output wire is a gate
  wire (`≥ inLen n`).
* **`StageSpec.treeFold`**: balances any binary combiner `comb` (`2 * W n → W n`) into a
  `D n`-level binary reduction tree over `2 ^ (D n)` chunks of width `W n`, achieving depth
  `1 + D n * (comb.depthBound n + 1)`.
* **`exists_stageSpec_of_logSpaceBits`**: compiles any deterministic logspace bit-predicate
  `bit : α × ℕ → Bool` on `(encPair encIn encUnary)` over `j < K n` into an `O((log₂ n + 1)^2)`-
  depth `StageSpec` with `inLen = id` and `outLen = K`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Output-Buffering Stage (`bufferOutputs`) -/

section BufferOutputs

namespace StageSpec

/-- Append `S.outLen n` identity `.or` buffer gates so every output `j < S.outLen n` sits at
gate wire `S.inLen n + S.numGates n + j`, increasing depth by `+ 1`. -/
def bufferOutputs (S : StageSpec) : StageSpec where
  inLen := S.inLen
  outLen := S.outLen
  numGates := fun n ↦ S.numGates n + S.outLen n
  gateAt := fun p ↦
    if p.2 < S.numGates p.1 then S.gateAt p
    else
      let w := S.outputAt (p.1, p.2 - S.numGates p.1)
      (.or, [w, w])
  outputAt := fun p ↦ S.inLen p.1 + S.numGates p.1 + p.2
  depthBound := fun n ↦ S.depthBound n + 1
  gate_wf := fun n g hg ↦ by
    dsimp only
    split_ifs with h1
    · exact S.gate_wf n g h1
    · refine ⟨rfl, fun w hw ↦ ?_⟩
      have hj : g - S.numGates n < S.outLen n := by omega
      have hout := S.output_wf n (g - S.numGates n) hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> omega
  output_wf := fun n j hj ↦ by dsimp only; omega
  inLen_poly := S.inLen_poly
  outLen_poly := S.outLen_poly
  numGates_poly := poly_add S.numGates_poly S.outLen_poly
  inLen_space := S.inLen_space
  outLen_space := S.outLen_space
  numGates_space := budget_natAdd S.numGates_space S.outLen_space
  gateAt_space := by
    have hn := ComputableInSpace.fst encNat encNat
    have hg := ComputableInSpace.snd encNat encNat
    have hG := budget_comp_linear S.numGates_space hn
    have hw := budget_comp_linear S.outputAt_space (budget_prod hn (budget_natSub hg hG))
    exact (budget_ite (budget_natLt hg hG) S.gateAt_space (budget_gate2 .or hw hw)).of_enc_eq
      fun _ ↦ by simp only [decide_eq_true_eq]
  outputAt_space := by
    have hn := ComputableInSpace.fst encNat encNat
    have hj := ComputableInSpace.snd encNat encNat
    exact budget_natAdd (budget_natAdd (budget_comp_linear S.inLen_space hn)
      (budget_comp_linear S.numGates_space hn)) hj
  depth_le := fun n g hg ↦ by
    let gAtBuf : ℕ × ℕ → Boolean.Op × List ℕ := fun p ↦
      if p.2 < S.numGates p.1 then S.gateAt p
      else let w := S.outputAt (p.1, p.2 - S.numGates p.1); (.or, [w, w])
    have hwfBuf : ∀ m g', g' < S.numGates m + S.outLen m →
        (gAtBuf (m, g')).2.length = Boolean.signature.Arity (gAtBuf (m, g')).1 ∧
        ∀ w ∈ (gAtBuf (m, g')).2, w < S.inLen m + g' := fun m g' hg' ↦ by
      dsimp only [gAtBuf]; split_ifs with h1
      · exact S.gate_wf m g' h1
      · refine ⟨rfl, fun w hw ↦ ?_⟩
        have hout := S.output_wf m (g' - S.numGates m) (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> omega
    let layer (w : ℕ) : ℕ :=
      if w < S.inLen n + S.numGates n then S.wireDepth n w else S.depthBound n + 1
    have hle := stageWireDepth_le_of_layer S.inLen (fun m ↦ S.numGates m + S.outLen m) gAtBuf
      hwfBuf n layer
      (fun g' hg' ↦ by
        dsimp only [layer]
        split_ifs with h1
        · rw [S.wireDepth_gate n (by omega)]; omega
        · omega)
      (fun g' hg' w hw ↦ by
        dsimp only [gAtBuf] at hw
        split_ifs at hw with h1
        · have hw_lt := (S.gate_wf n g' h1).2 w hw
          have hgoal_eq : layer (S.inLen n + g') = S.wireDepth n (S.inLen n + g') := by
            dsimp only [layer]
            simp only [show S.inLen n + g' < S.inLen n + S.numGates n by omega, ↓reduceIte]
          have hw_eq : layer w = S.wireDepth n w := by
            dsimp only [layer]; simp only [show w < S.inLen n + S.numGates n by omega, ↓reduceIte]
          rw [hgoal_eq, hw_eq, S.wireDepth_gate n h1]
          obtain ⟨k, hk, hwk⟩ := List.getElem_of_mem hw
          let a : Fin (Boolean.signature.Arity (S.gateAt (n, g')).1) :=
            ⟨k, (S.gate_wf n g' h1).1 ▸ hk⟩
          have hle_sup := Finset.le_sup
            (f := fun b : Fin (Boolean.signature.Arity (S.gateAt (n, g')).1) ↦
              (S.gateAt (n, g')).2[b.val]?.elim 0 (S.wireDepth n ·)) (Finset.mem_univ a)
          simp only [a, List.getElem?_eq_getElem hk, Option.elim_some, hwk] at hle_sup
          exact Nat.lt_succ_of_le hle_sup
        · have hout := S.output_wf n (g' - S.numGates n) (by omega)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          have hw_lt : w < S.inLen n + S.numGates n := by rcases hw with rfl | rfl <;> exact hout
          have hgoal_eq : layer (S.inLen n + g') = S.depthBound n + 1 := by
            dsimp only [layer]
            simp only [show ¬(S.inLen n + g' < S.inLen n + S.numGates n) by omega, ↓reduceIte]
          have hw_eq : layer w = S.wireDepth n w := by
            dsimp only [layer]; simp only [hw_lt, ↓reduceIte]
          rw [hgoal_eq, hw_eq]
          exact Nat.lt_succ_of_le (S.wireDepth_le_depthBound n hw_lt))
      (S.inLen n + g) (by omega)
    refine hle.trans ?_
    dsimp only [layer]
    split_ifs with h1
    · exact (S.wireDepth_le_depthBound n h1).trans (Nat.le_succ _)
    · exact le_rfl

/-- Evaluation of `S.bufferOutputs` matches `S.eval`. -/
theorem eval_bufferOutputs (S : StageSpec) (n : ℕ) (x : ℕ → Bool) {j : ℕ} (hj : j < S.outLen n) :
    S.bufferOutputs.eval n x j = S.eval n x j := by
  let H := S.bufferOutputs
  have hpre : ∀ w < S.inLen n + S.numGates n, H.wireVal n x w = S.wireVal n x w := by
    intro w hw
    exact wireVal_subcircuit H S n 0 x x id (fun u hu ↦ H.wireVal_lt_inLen n x hu)
      (fun g _ ↦ by simp [H, bufferOutputs])
      (by change 0 + S.numGates n ≤ S.numGates n + S.outLen n; omega)
      (fun g hg ↦ by
        rw [Nat.zero_add]
        change (if g < S.numGates n then S.gateAt (n, g) else _) = _
        simp only [hg, ↓reduceIte, remapGateWires_eq_map _ _ (S.gate_len_le_two n g hg),
          List.map_id]) w hw
  have hg_lt : S.numGates n + j < H.numGates n := by
    change S.numGates n + j < S.numGates n + S.outLen n; omega
  have hout_eq : H.outputAt (n, j) = H.inLen n + (S.numGates n + j) := by
    change S.inLen n + S.numGates n + j = S.inLen n + (S.numGates n + j); omega
  rw [StageSpec.eval_eq, StageSpec.eval_eq, hout_eq, H.wireVal_gate n x hg_lt]
  have hgate : H.gateAt (n, S.numGates n + j) =
      (.or, [S.outputAt (n, j), S.outputAt (n, j)]) := by
    change (if S.numGates n + j < S.numGates n then _ else _) = _
    simp only [show ¬(S.numGates n + j < S.numGates n) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  rw [hgate]
  change (H.wireVal n x (S.outputAt (n, j)) || H.wireVal n x (S.outputAt (n, j))) =
    S.wireVal n x (S.outputAt (n, j))
  rw [Bool.or_self]
  exact hpre _ (S.output_wf n j hj)

/-- Output `j` of `S.bufferOutputs` is wire `S.inLen n + S.numGates n + j`. -/
theorem outputAt_bufferOutputs (S : StageSpec) (n j : ℕ) :
    S.bufferOutputs.outputAt (n, j) = S.inLen n + S.numGates n + j := by
  rfl

end StageSpec

end BufferOutputs

/-! ### Balanced Binary Tree Reduction (`StageSpec.treeFold`) -/

section TreeFold

/-- Semantic binary reduction tree of height `ℓ` at node index `k` over bit-blocks
`x : ℕ → ℕ → Bool` using binary block combiner `f`. -/
def treeReduce (f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool) (x : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, k => x k
  | ℓ + 1, k => f (treeReduce f x ℓ (2 * k)) (treeReduce f x ℓ (2 * k + 1))

/-- For any associative binary operation `op` with two-sided identity `e`, `treeReduce` of height
`ℓ` computes the `List.foldl op e` over the contiguous block `[k * 2 ^ ℓ, (k + 1) * 2 ^ ℓ)`. -/
theorem treeReduce_eq_foldl {α : Type*} (op : α → α → α) (e : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hidL : ∀ a, op e a = a) (hidR : ∀ a, op a e = a)
    (W D : ℕ) (enc : α → ℕ → Bool) (f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool)
    (hf : ∀ (x₁ x₂ : ℕ → Bool) (a b : α),
      (∀ i < W, x₁ i = enc a i) → (∀ i < W, x₂ i = enc b i) →
      ∀ i < W, f x₁ x₂ i = enc (op a b) i)
    (vals : ℕ → α) (x : ℕ → ℕ → Bool)
    (hx : ∀ k < 2 ^ D, ∀ i < W, x k i = enc (vals k) i) :
    ∀ ℓ ≤ D, ∀ k < 2 ^ (D - ℓ), ∀ i < W,
      treeReduce f x ℓ k i =
        enc (((List.range (2 ^ ℓ)).map fun t ↦ vals (k * 2 ^ ℓ + t)).foldl op e) i := by
  have hfold_shift : ∀ (l : List α) (a : α), l.foldl op a = op a (l.foldl op e) := by
    intro l
    induction l with
    | nil => intro a; simp [hidR]
    | cons b bs ih =>
      intro a
      simp only [List.foldl_cons, hidL]
      rw [ih (op a b), ih b, hassoc]
  have hfold_append : ∀ (l₁ l₂ : List α),
      (l₁ ++ l₂).foldl op e = op (l₁.foldl op e) (l₂.foldl op e) := by
    intro l₁ l₂
    rw [List.foldl_append, hfold_shift l₂]
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ k hk i hi
    simp only [treeReduce, pow_zero, Nat.mul_one, List.range_one, List.map_singleton, Nat.add_zero,
      List.foldl_cons, List.foldl_nil, hidL]
    exact hx k (by simpa using hk) i hi
  | succ ℓ ih =>
    intro hℓ k hk i hi
    have h2k_lt : 2 * k + 1 < 2 ^ (D - ℓ) := by
      have hpow : 2 ^ (D - ℓ) = 2 * 2 ^ (D - (ℓ + 1)) := by
        rw [← pow_succ']; congr 1; omega
      omega
    dsimp only [treeReduce]
    have hsplit :
        ((List.range (2 ^ (ℓ + 1))).map fun t ↦ vals (k * 2 ^ (ℓ + 1) + t)) =
        ((List.range (2 ^ ℓ)).map fun t ↦ vals ((2 * k) * 2 ^ ℓ + t)) ++
        ((List.range (2 ^ ℓ)).map fun t ↦ vals ((2 * k + 1) * 2 ^ ℓ + t)) := by
      have hr : List.range (2 ^ (ℓ + 1)) =
          List.range (2 ^ ℓ) ++ (List.range (2 ^ ℓ)).map (2 ^ ℓ + ·) := by
        rw [pow_succ, mul_two, List.range_add]
      rw [hr, List.map_append, List.map_map]
      congr 1
      · refine List.map_congr_left fun t _ ↦ ?_
        congr 1; ring
      · refine List.map_congr_left fun t _ ↦ ?_
        simp only [Function.comp_apply]
        congr 1; ring
    rw [hsplit, hfold_append]
    exact hf _ _ _ _ (ih (by omega) (2 * k) (by omega)) (ih (by omega) (2 * k + 1) h2k_lt) i hi

/-- Wire map for copy `(ℓ, k)` inside `StageSpec.treeFold`. -/
private def treeFoldWireMap (W P G combG ℓ k w : ℕ) : ℕ :=
  if w < 2 * W then
    if 2 * k + 1 < P then
      let child := if w < W then 2 * k else 2 * k + 1
      let b := if w < W then w else w - W
      if ℓ = 0 then child * W + b
      else P * W + 1 + ((ℓ - 1) * P + child) * G + (combG + b)
    else P * W
  else P * W + 1 + (ℓ * P + k) * G + (w - 2 * W)

private theorem treeFoldWireMap_lt {W P G combG ℓ k g w : ℕ}
    (hG : combG + W < G) (hw : w < 2 * W + g) (_hg : g < G) :
    treeFoldWireMap W P G combG ℓ k w < P * W + (1 + (ℓ * P + k) * G + g) := by
  unfold treeFoldWireMap
  by_cases h1 : w < 2 * W
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 2 * k + 1 < P
    · simp only [h2, ↓reduceIte]
      have hchild : (if w < W then 2 * k else 2 * k + 1) + 1 ≤ P := by split_ifs <;> omega
      have hb : (if w < W then w else w - W) < W := by split_ifs <;> omega
      by_cases h3 : ℓ = 0
      · simp only [h3, ↓reduceIte]
        have hmul : ((if w < W then 2 * k else 2 * k + 1) + 1) * W ≤ P * W :=
          Nat.mul_le_mul_right W hchild
        rw [Nat.succ_mul] at hmul
        omega
      · simp only [h3, ↓reduceIte]
        have hslot : (ℓ - 1) * P + (if w < W then 2 * k else 2 * k + 1) + 1 ≤ ℓ * P + k := by
          have hℓ : (ℓ - 1 + 1) * P = ℓ * P := by congr 1; omega
          rw [Nat.succ_mul] at hℓ
          omega
        have hmul : ((ℓ - 1) * P + (if w < W then 2 * k else 2 * k + 1) + 1) * G ≤
            (ℓ * P + k) * G := Nat.mul_le_mul_right G hslot
        rw [Nat.succ_mul] at hmul
        omega
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; omega

namespace StageSpec

/-- Balanced binary reduction tree of height `D n` over `2 ^ (D n)` input blocks of width `W n`
using binary combiner `comb` (`comb.inLen = 2 * W`, `comb.outLen = W`). Depth is
`1 + D n * (comb.depthBound n + 1)`. -/
def treeFold (W D : ℕ → ℕ) (comb : StageSpec)
    (hW_poly : ∃ d, ∀ n, W n ≤ (n + 2) ^ d)
    (hW_space : ComputableInSpace W encNat encNat fun n ↦ (encNat n).length)
    (hD_pos : ∀ n, 1 ≤ D n)
    (hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length)
    (hP_poly : ∃ d, ∀ n, 2 ^ D n ≤ (n + 2) ^ d)
    (hP_space : ComputableInSpace (fun n ↦ 2 ^ D n) encNat encNat fun n ↦ (encNat n).length)
    (h_in : comb.inLen = fun n ↦ 2 * W n) (h_out : comb.outLen = W) : StageSpec where
  inLen := fun n ↦ 2 ^ D n * W n
  outLen := W
  numGates := fun n ↦ 1 + D n * 2 ^ D n * (comb.numGates n + W n + 1)
  gateAt := fun p ↦
    let n := p.1
    let idx := p.2
    if idx = 0 then (.const false, [])
    else
      let C := comb.bufferOutputs
      let P := 2 ^ D n
      let G := comb.numGates n + W n + 1
      let slot := (idx - 1) / G
      let g := (idx - 1) % G
      let ℓ := slot / P
      let k := slot % P
      if g < comb.numGates n + W n then
        remapGateWires (treeFoldWireMap (W n) P G (comb.numGates n) ℓ k) (C.gateAt (n, g))
      else (.const false, [])
  outputAt := fun p ↦
    let n := p.1
    let b := p.2
    let P := 2 ^ D n
    let G := comb.numGates n + W n + 1
    P * W n + 1 + ((D n - 1) * P) * G + (comb.numGates n + b)
  depthBound := fun n ↦ 1 + D n * (comb.depthBound n + 1)
  gate_wf := fun n idx hidx ↦ by
    dsimp only
    split_ifs with h0 h1
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · set C := comb.bufferOutputs
      set P := 2 ^ D n
      set G := comb.numGates n + W n + 1
      set slot := (idx - 1) / G
      set g := (idx - 1) % G
      set ℓ := slot / P
      set k := slot % P
      have hC_in : C.inLen n = 2 * W n := congrFun h_in n
      have hC_num : C.numGates n = comb.numGates n + W n := by
        change comb.numGates n + comb.outLen n = comb.numGates n + W n
        rw [congrFun h_out n]
      have hgC : g < C.numGates n := hC_num.symm ▸ h1
      have hwf := C.gate_wf n g hgC
      rw [remapGateWires_eq_map _ _ (C.gate_len_le_two n g hgC)]
      refine ⟨by simpa using hwf.1, fun w hw ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      have hu_lt : u < 2 * W n + g := hC_in ▸ hwf.2 u hu
      have hP_pos : 0 < P := Nat.two_pow_pos (D n)
      have hG_pos : 0 < G := by dsimp only [G]; omega
      have hslot_eq : ℓ * P + k = slot := by
        dsimp only [ℓ, k]; rw [Nat.mul_comm]; exact Nat.div_add_mod slot P
      have hidx_eq : 1 + slot * G + g = idx := by
        have h1' : G * slot + g = idx - 1 := Nat.div_add_mod (idx - 1) G
        have hcomm : slot * G = G * slot := Nat.mul_comm _ _
        omega
      have hlt := treeFoldWireMap_lt (W := W n) (P := P) (G := G) (combG := comb.numGates n)
        (ℓ := ℓ) (k := k) (g := g) (w :=
          u) (by dsimp only [G]; omega) hu_lt (by dsimp only [G]; omega)
      rw [hslot_eq] at hlt
      omega
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
  output_wf := fun n b hb ↦ by
    dsimp only
    set P := 2 ^ D n
    set G := comb.numGates n + W n + 1
    have hD1 : 1 ≤ D n := hD_pos n
    have hP_pos : 0 < P := Nat.two_pow_pos (D n)
    have h1 : (D n - 1) * P + 1 ≤ D n * P := by
      have h2 : (D n - 1 + 1) * P = D n * P := by congr 1; omega
      rw [Nat.succ_mul] at h2
      omega
    have h3 : ((D n - 1) * P + 1) * G ≤ D n * P * G := Nat.mul_le_mul_right G h1
    rw [Nat.succ_mul] at h3
    dsimp only [G] at h3 ⊢
    omega
  inLen_poly := poly_mul hP_poly hW_poly
  outLen_poly := hW_poly
  numGates_poly := by
    have hD_poly : ∃ d, ∀ n, D n ≤ (n + 2) ^ d := by
      obtain ⟨d, hd⟩ := hP_poly
      exact ⟨d, fun n ↦ (Nat.lt_two_pow_self.le).trans (hd n)⟩
    have hG_poly : ∃ d, ∀ n, comb.numGates n + W n + 1 ≤ (n + 2) ^ d :=
      poly_add (poly_add comb.numGates_poly hW_poly) (poly_const 1)
    exact poly_add (poly_const 1) (poly_mul (poly_mul hD_poly hP_poly) hG_poly)
  inLen_space := budget_natMul hP_space hW_space
  outLen_space := hW_space
  numGates_space :=
    budget_natAdd (budget_const 1)
      (budget_natMul (budget_natMul hD_space hP_space)
        (budget_natAdd (budget_natAdd comb.numGates_space hW_space) (budget_const 1)))
  gateAt_space := by
    let C := comb.bufferOutputs
    have hn := ComputableInSpace.fst encNat encNat
    have hidx := ComputableInSpace.snd encNat encNat
    have hW := budget_comp_linear hW_space hn
    have hP := budget_comp_linear hP_space hn
    have hcombG := budget_comp_linear comb.numGates_space hn
    have hG0 := budget_natAdd hcombG hW
    have hG := budget_natAdd hG0 (budget_const 1)
    have hidx1 := budget_natSub hidx (budget_const 1)
    have hslot := budget_natDiv hidx1 hG
    have hg := budget_natMod hidx1 hG
    have hℓ := budget_natDiv hslot hP
    have hk := budget_natMod hslot hP
    have h2W := budget_natMul (budget_const 2) hW
    have hPW := budget_natMul hP hW
    have h2k := budget_natMul (budget_const 2) hk
    have h2k1 := budget_natAdd h2k (budget_const 1)
    have hCgate := budget_comp_linear C.gateAt_space (budget_prod hn hg)
    have hrem := budget_remapGateWires
      (φ := fun p w ↦ treeFoldWireMap (W p.1) (2 ^ D p.1) (comb.numGates p.1 + W p.1 + 1)
        (comb.numGates p.1) (((p.2 - 1) / (comb.numGates p.1 + W p.1 + 1)) / 2 ^ D p.1)
        (((p.2 - 1) / (comb.numGates p.1 + W p.1 + 1)) % 2 ^ D p.1) w)
      (fun {wf} hwf ↦
        have hchild := budget_ite (budget_natLt hwf hW) h2k h2k1
        have hb := budget_ite (budget_natLt hwf hW) hwf (budget_natSub hwf hW)
        have hprevSlot :=
          budget_natAdd (budget_natMul (budget_natSub hℓ (budget_const 1)) hP) hchild
        have hprevWire := budget_natAdd (budget_natAdd (budget_natAdd hPW (budget_const 1))
          (budget_natMul hprevSlot hG)) (budget_natAdd hcombG hb)
        have hcurWire := budget_natAdd (budget_natAdd (budget_natAdd hPW (budget_const 1))
          (budget_natMul (budget_natAdd (budget_natMul hℓ hP) hk) hG)) (budget_natSub hwf h2W)
        have hlt2W := budget_ite (budget_natLt h2k1 hP)
          (budget_ite (budget_natIsZero hℓ) (budget_natAdd (budget_natMul hchild hW) hb) hprevWire)
          hPW
        (budget_ite (budget_natLt hwf h2W) hlt2W hcurWire).of_enc_eq fun p ↦ by
          simp only [treeFoldWireMap, decide_eq_true_eq])
      hCgate
    have hbranch := budget_ite (budget_natLt hg hG0) hrem (budget_gate0 (.const false))
    exact (budget_ite (budget_natIsZero hidx) (budget_gate0 (.const false)) hbranch).of_enc_eq
      fun p ↦ by simp only [decide_eq_true_eq, C]
  outputAt_space := by
    have hn := ComputableInSpace.fst encNat encNat
    have hb := ComputableInSpace.snd encNat encNat
    have hW := budget_comp_linear hW_space hn
    have hD := budget_comp_linear hD_space hn
    have hP := budget_comp_linear hP_space hn
    have hcombG := budget_comp_linear comb.numGates_space hn
    have hG := budget_natAdd (budget_natAdd hcombG hW) (budget_const 1)
    exact budget_natAdd
      (budget_natAdd (budget_natAdd (budget_natMul hP hW) (budget_const 1))
        (budget_natMul (budget_natMul (budget_natSub hD (budget_const 1)) hP) hG))
      (budget_natAdd hcombG hb)
  depth_le := fun n idx hidx ↦ by
    let C := comb.bufferOutputs
    let P := 2 ^ D n
    let G := comb.numGates n + W n + 1
    let gAtTree : ℕ × ℕ → Boolean.Op × List ℕ := fun p ↦
      if p.2 = 0 then (.const false, [])
      else
        let Pm := 2 ^ D p.1
        let Gm := comb.numGates p.1 + W p.1 + 1
        let slot := (p.2 - 1) / Gm
        let g := (p.2 - 1) % Gm
        if g < comb.numGates p.1 + W p.1 then
          remapGateWires (treeFoldWireMap (W p.1) Pm Gm (comb.numGates p.1) (slot / Pm) (slot % Pm))
            (C.gateAt (p.1, g))
        else (.const false, [])
    have hwfTree : ∀ m idx', idx' < 1 + D m * 2 ^ D m * (comb.numGates m + W m + 1) →
        (gAtTree (m, idx')).2.length = Boolean.signature.Arity (gAtTree (m, idx')).1 ∧
        ∀ w ∈ (gAtTree (m, idx')).2, w < 2 ^ D m * W m + idx' := fun m idx' hidx' ↦ by
      dsimp only [gAtTree]
      split_ifs with h0 h1
      · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
      · set Pm := 2 ^ D m
        set Gm := comb.numGates m + W m + 1
        set slot := (idx' - 1) / Gm
        set g := (idx' - 1) % Gm
        have hC_in : C.inLen m = 2 * W m := congrFun h_in m
        have hC_num : C.numGates m = comb.numGates m + W m := by
          change comb.numGates m + comb.outLen m = comb.numGates m + W m
          rw [congrFun h_out m]
        have hgC : g < C.numGates m := hC_num.symm ▸ h1
        have hwf := C.gate_wf m g hgC
        rw [remapGateWires_eq_map _ _ (C.gate_len_le_two m g hgC)]
        refine ⟨by simpa using hwf.1, fun w hw ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
        have hu_lt : u < 2 * W m + g := hC_in ▸ hwf.2 u hu
        have hslot_eq : (slot / Pm) * Pm + (slot % Pm) = slot := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod slot Pm
        have hidx_eq : 1 + slot * Gm + g = idx' := by
          have h1' : Gm * slot + g = idx' - 1 := Nat.div_add_mod (idx' - 1) Gm
          have hcomm : slot * Gm = Gm * slot := Nat.mul_comm _ _
          omega
        have hlt := treeFoldWireMap_lt (W := W m) (P := Pm) (G := Gm) (combG := comb.numGates m)
          (ℓ := slot / Pm) (k := slot % Pm) (g := g) (w := u)
          (by dsimp only [Gm]; omega) hu_lt (by dsimp only [Gm]; omega)
        rw [hslot_eq] at hlt
        omega
      · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    have hC_in : C.inLen n = 2 * W n := congrFun h_in n
    have hC_num : C.numGates n = comb.numGates n + W n := by
      change comb.numGates n + comb.outLen n = comb.numGates n + W n
      rw [congrFun h_out n]
    have hC_dep : C.depthBound n = comb.depthBound n + 1 := rfl
    let layer (w : ℕ) : ℕ :=
      if w < P * W n then 0
      else if w = P * W n then 1
      else
        let rel := w - (P * W n + 1)
        let slot := rel / G
        let g := rel % G
        let ℓ := slot / P
        if g < comb.numGates n + W n then
          1 + ℓ * (comb.depthBound n + 1) + C.wireDepth n (2 * W n + g)
        else 1
    have hP_pos : 0 < P := Nat.two_pow_pos (D n)
    have hG_pos : 0 < G := by dsimp only [G]; omega
    have hle := stageWireDepth_le_of_layer (fun m ↦ 2 ^ D m * W m)
      (fun m ↦ 1 + D m * 2 ^ D m * (comb.numGates m + W m + 1)) gAtTree hwfTree n layer
      (fun idx' hidx' ↦ by
        dsimp only [layer, P]
        by_cases h0 : idx' = 0
        · subst h0; simp only [Nat.add_zero, lt_self_iff_false, ↓reduceIte]; omega
        · simp only [show ¬(2 ^ D n * W n + idx' < 2 ^ D n * W n) by omega,
            show 2 ^ D n * W n + idx' ≠ 2 ^ D n * W n by omega, ↓reduceIte]
          split_ifs <;> omega)
      (fun idx' hidx' w hw ↦ by
        dsimp only [gAtTree] at hw
        split_ifs at hw with h0 h1
        · cases hw
        · set slot := (idx' - 1) / G
          set g := (idx' - 1) % G
          set ℓ := slot / P
          set k := slot % P
          have hgC : g < C.numGates n := hC_num.symm ▸ h1
          rw [remapGateWires_eq_map _ _ (C.gate_len_le_two n g hgC)] at hw
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          have hu_lt : u < 2 * W n + g := hC_in ▸ (C.gate_wf n g hgC).2 u hu
          have hrel_goal : P * W n + idx' - (P * W n + 1) = idx' - 1 := by omega
          have hgoal_eq : layer (2 ^ D n * W n + idx') =
              1 + ℓ * (comb.depthBound n + 1) + C.wireDepth n (2 * W n + g) := by
            change layer (P * W n + idx') = _
            dsimp only [layer]
            simp only [show ¬(P * W n + idx' < P * W n) by omega,
              show P * W n + idx' ≠ P * W n by omega, ↓reduceIte, hrel_goal]
            change (if g < comb.numGates n + W n then _ else 1) = _
            simp only [h1, ↓reduceIte]
            rfl
          rw [hgoal_eq]
          by_cases hu2W : u < 2 * W n
          · have hwd_pos : 1 ≤ C.wireDepth n (2 * W n + g) := by
              rw [← hC_in, C.wireDepth_gate n hgC]; omega
            have hlay_u : layer (treeFoldWireMap (W n) P G (comb.numGates n) ℓ k u) ≤
                1 + ℓ * (comb.depthBound n + 1) := by
              unfold treeFoldWireMap
              simp only [hu2W, ↓reduceIte]
              by_cases h2k : 2 * k + 1 < P
              · simp only [h2k, ↓reduceIte]
                by_cases hℓ0 : ℓ = 0
                · simp only [hℓ0, ↓reduceIte]
                  have hchild : (if u < W n then 2 * k else 2 * k + 1) + 1 ≤ P := by
                    split_ifs <;> omega
                  have hb : (if u < W n then u else u - W n) < W n := by split_ifs <;> omega
                  have hmul : ((if u < W n then 2 * k else 2 * k + 1) + 1) * W n ≤ P * W n :=
                    Nat.mul_le_mul_right _ hchild
                  rw [Nat.succ_mul] at hmul
                  dsimp only [layer]
                  simp only [show (if u < W n then 2 * k else 2 * k + 1) * W n +
                      (if u < W n then u else u - W n) < P * W n by omega, ↓reduceIte]
                  omega
                · simp only [hℓ0, ↓reduceIte]
                  set child := if u < W n then 2 * k else 2 * k + 1
                  set b := if u < W n then u else u - W n
                  have hchild : child < P := by dsimp only [child]; split_ifs <;> omega
                  have hb : b < W n := by dsimp only [b]; split_ifs <;> omega
                  have hg_prev : comb.numGates n + b < G := by dsimp only [G]; omega
                  set wPrev := P * W n + 1 + ((ℓ - 1) * P + child) * G + (comb.numGates n + b)
                  have hrel : wPrev - (P * W n + 1) =
                      ((ℓ - 1) * P + child) * G + (comb.numGates n + b) := by
                    dsimp only [wPrev]; omega
                  have hdivG : (wPrev - (P * W n + 1)) / G = (ℓ - 1) * P + child := by
                    rw [hrel, show ((ℓ - 1) * P + child) * G + (comb.numGates n + b) =
                        (comb.numGates n + b) + G * ((ℓ - 1) * P + child) by ring,
                      Nat.add_mul_div_left _ _ hG_pos, Nat.div_eq_of_lt hg_prev, Nat.zero_add]
                  have hmodG : (wPrev - (P * W n + 1)) % G = comb.numGates n + b := by
                    rw [hrel, show ((ℓ - 1) * P + child) * G + (comb.numGates n + b) =
                        (comb.numGates n + b) + G * ((ℓ - 1) * P + child) by ring,
                      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg_prev]
                  have hdivP : ((ℓ - 1) * P + child) / P = ℓ - 1 := by
                    rw [show (ℓ - 1) * P + child = child + P * (ℓ - 1) by ring,
                      Nat.add_mul_div_left _ _ hP_pos, Nat.div_eq_of_lt hchild, Nat.zero_add]
                  have hlay_prev : layer wPrev =
                      1 + (ℓ - 1) * (comb.depthBound n + 1) +
                        C.wireDepth n (2 * W n + (comb.numGates n + b)) := by
                    dsimp only [layer]
                    simp only [show ¬(wPrev < P * W n) by dsimp only [wPrev]; omega,
                      show wPrev ≠ P * W n by dsimp only [wPrev]; omega, ↓reduceIte,
                      hdivG, hmodG, hdivP, show comb.numGates n + b < comb.numGates n +
                        W n by omega]
                  change layer wPrev ≤ _
                  rw [hlay_prev]
                  have hwd_le : C.wireDepth n (2 * W n + (comb.numGates n + b)) ≤
                      comb.depthBound n + 1 :=
                    hC_dep ▸ C.wireDepth_le_depthBound n (by rw [hC_in, hC_num]; omega)
                  have hℓ_mul : (ℓ - 1) * (comb.depthBound n + 1) + (comb.depthBound n + 1) =
                      ℓ * (comb.depthBound n + 1) := by
                    rw [← Nat.succ_mul]; congr 1; exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hℓ0)
                  calc 1 + (ℓ - 1) * (comb.depthBound n + 1) +
                        C.wireDepth n (2 * W n + (comb.numGates n + b))
                      ≤ 1 + (ℓ - 1) * (comb.depthBound n + 1) + (comb.depthBound n + 1) :=
                        Nat.add_le_add_left hwd_le _
                    _ = 1 + ℓ * (comb.depthBound n + 1) := by rw [Nat.add_assoc, hℓ_mul]
              · simp only [h2k, ↓reduceIte]
                dsimp only [layer]
                simp only [lt_self_iff_false, ↓reduceIte]
                omega
            exact Nat.lt_of_le_of_lt hlay_u (by omega)
          · -- Internal gate wire of the same copy `(ℓ, k)`.
            have hgu : u - 2 * W n < g := by omega
            have hgu_ltG : u - 2 * W n < G := by dsimp only [G]; omega
            set wCur := P * W n + 1 + (ℓ * P + k) * G + (u - 2 * W n)
            have hmap_eq : treeFoldWireMap (W n) P G (comb.numGates n) ℓ k u = wCur := by
              unfold treeFoldWireMap; simp only [hu2W, ↓reduceIte]; rfl
            have hrel : wCur - (P * W n + 1) = (ℓ * P + k) * G + (u - 2 * W n) := by
              dsimp only [wCur]; omega
            have hdivG : (wCur - (P * W n + 1)) / G = ℓ * P + k := by
              rw [hrel, show (ℓ * P + k) * G + (u - 2 * W n) =
                  (u - 2 * W n) + G * (ℓ * P + k) by ring,
                Nat.add_mul_div_left _ _ hG_pos, Nat.div_eq_of_lt hgu_ltG, Nat.zero_add]
            have hmodG : (wCur - (P * W n + 1)) % G = u - 2 * W n := by
              rw [hrel, show (ℓ * P + k) * G + (u - 2 * W n) =
                  (u - 2 * W n) + G * (ℓ * P + k) by ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgu_ltG]
            have hdivP : (ℓ * P + k) / P = ℓ := by
              have hk_lt : k < P := Nat.mod_lt _ hP_pos
              rw [show ℓ * P + k = k + P * ℓ by ring,
                Nat.add_mul_div_left _ _ hP_pos, Nat.div_eq_of_lt hk_lt, Nat.zero_add]
            have hlay_cur : layer wCur =
                1 + ℓ * (comb.depthBound n + 1) + C.wireDepth n u := by
              dsimp only [layer]
              simp only [show ¬(wCur < P * W n) by dsimp only [wCur]; omega,
                show wCur ≠ P * W n by dsimp only [wCur]; omega, ↓reduceIte,
                hdivG, hmodG, hdivP, show u - 2 * W n < comb.numGates n + W n by omega,
                show 2 * W n + (u - 2 * W n) = u by omega]
            rw [hmap_eq, hlay_cur]
            have hlt_wd : C.wireDepth n u < C.wireDepth n (2 * W n + g) := by
              rw [← hC_in, C.wireDepth_gate n hgC]
              obtain ⟨r, hr, hur⟩ := List.getElem_of_mem hu
              let a : Fin (Boolean.signature.Arity (C.gateAt (n, g)).1) :=
                ⟨r, (C.gate_wf n g hgC).1 ▸ hr⟩
              have hle_sup := Finset.le_sup
                (f := fun b : Fin (Boolean.signature.Arity (C.gateAt (n, g)).1) ↦
                  (C.gateAt (n, g)).2[b.val]?.elim 0 (C.wireDepth n ·)) (Finset.mem_univ a)
              simp only [a, List.getElem?_eq_getElem hr, Option.elim_some, hur] at hle_sup
              exact Nat.lt_succ_of_le hle_sup
            omega
        · cases hw)
      (2 ^ D n * W n + idx) (by omega)
    refine hle.trans ?_
    change layer (P * W n + idx) ≤ _
    dsimp only [layer]
    by_cases h0 : idx = 0
    · subst h0
      simp only [Nat.add_zero, lt_self_iff_false, ↓reduceIte]; omega
    · simp only [show ¬(P * W n + idx < P * W n) by omega,
        show P * W n + idx ≠ P * W n by omega, ↓reduceIte]
      split_ifs with h1
      · set rel := P * W n + idx - (P * W n + 1)
        set slot := rel / G
        set g := rel % G
        set ℓ := slot / P
        have hrel : rel = idx - 1 := by dsimp only [rel]; omega
        have hslot_lt : slot < D n * P := by
          have h1' : rel < D n * P * G := by dsimp only [P, G] at hrel ⊢; omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hℓ_lt : ℓ < D n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hwd_le : C.wireDepth n (2 * W n + g) ≤ comb.depthBound n + 1 :=
          hC_dep ▸ C.wireDepth_le_depthBound n (by rw [hC_in, hC_num]; omega)
        have hmul : (ℓ + 1) * (comb.depthBound n + 1) ≤ D n * (comb.depthBound n + 1) :=
          Nat.mul_le_mul_right _ hℓ_lt
        rw [Nat.succ_mul] at hmul
        omega
      · omega

/-- Input width of `StageSpec.treeFold`. -/
theorem inLen_treeFold (W D : ℕ → ℕ) (comb : StageSpec)
    (hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out) :
    (treeFold W D comb hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out).inLen =
      fun n ↦ 2 ^ D n * W n := by rfl

/-- Output width of `StageSpec.treeFold`. -/
theorem outLen_treeFold (W D : ℕ → ℕ) (comb : StageSpec)
    (hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out) :
    (treeFold W D comb hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out).outLen =
      W := by
  rfl

/-- Depth bound of `StageSpec.treeFold`. -/
theorem depthBound_treeFold (W D : ℕ → ℕ) (comb : StageSpec)
    (hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out) (n : ℕ) :
    (treeFold W D comb hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out).depthBound n =
      1 + D n * (comb.depthBound n + 1) := by rfl

/-- Evaluation of `StageSpec.treeFold`: matches `treeReduce` of height `D n` over the `2 ^ D n`
contiguous input blocks of width `W n`. -/
theorem eval_treeFold (W D : ℕ → ℕ) (comb : StageSpec)
    (hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out)
    (n : ℕ) (x : ℕ → Bool) (f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool)
    (hcomb : ∀ (y₁ y₂ : ℕ → Bool) (b : ℕ), b < W n →
      comb.eval n (fun j ↦ if j < W n then y₁ j else y₂ (j - W n)) b = f y₁ y₂ b)
    {b : ℕ} (hb : b < W n) :
    (treeFold W D comb hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out).eval n x b =
      treeReduce f (fun k i ↦ x (k * W n + i)) (D n) 0 b := by
  let H := treeFold W D comb hW_poly hW_space hD_pos hD_space hP_poly hP_space h_in h_out
  let C := comb.bufferOutputs
  let P := 2 ^ D n
  let G := comb.numGates n + W n + 1
  have hP_pos : 0 < P := Nat.two_pow_pos (D n)
  have hG_pos : 0 < G := by dsimp only [G]; omega
  have hC_in : C.inLen n = 2 * W n := congrFun h_in n
  have hC_out : C.outLen n = W n := congrFun h_out n
  have hC_num : C.numGates n = comb.numGates n + W n := by
    change comb.numGates n + comb.outLen n = comb.numGates n + W n
    rw [congrFun h_out n]
  let outWire (ℓ k i : ℕ) : ℕ :=
    if ℓ = 0 then k * W n + i
    else P * W n + 1 + ((ℓ - 1) * P + k) * G + (comb.numGates n + i)
  have hlevel : ∀ ℓ ≤ D n, ∀ k < 2 ^ (D n - ℓ), ∀ i < W n,
      H.wireVal n x (outWire ℓ k i) =
        treeReduce f (fun t j ↦ x (t * W n + j)) ℓ k i := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _ k hk i hi
      simp only [outWire, ↓reduceIte, treeReduce]
      have hkP : k < P := by simpa [P] using hk
      have hmul : (k + 1) * W n ≤ P * W n := Nat.mul_le_mul_right _ hkP
      rw [Nat.succ_mul] at hmul
      exact H.wireVal_lt_inLen n x (show k * W n + i < P * W n by omega)
    | succ ℓ ih =>
      intro hℓ k hk i hi
      have h2k_lt : 2 * k + 1 < 2 ^ (D n - ℓ) := by
        have hpow : 2 ^ (D n - ℓ) = 2 * 2 ^ (D n - (ℓ + 1)) := by
          rw [← pow_succ']; congr 1; omega
        omega
      have h2k_P : 2 * k + 1 < P := by
        calc 2 * k + 1 < 2 ^ (D n - ℓ) := h2k_lt
          _ ≤ 2 ^ D n := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
      have hk_P : k < P := by omega
      let φ := treeFoldWireMap (W n) P G (comb.numGates n) ℓ k
      let xSub : ℕ → Bool := fun j ↦
        if j < W n then treeReduce f (fun t r ↦ x (t * W n + r)) ℓ (2 * k) j
        else treeReduce f (fun t r ↦ x (t * W n + r)) ℓ (2 * k + 1) (j - W n)
      have hsim := wireVal_subcircuit H C n (1 + (ℓ * P + k) * G) x xSub φ
        (fun w hw ↦ by
          have hw2W : w < 2 * W n := hC_in ▸ hw
          dsimp only [φ, treeFoldWireMap, xSub]
          simp only [hw2W, h2k_P, ↓reduceIte]
          by_cases hwW : w < W n
          · simp only [hwW, ↓reduceIte]
            have h1 := ih (by omega) (2 * k) (by omega) w hwW
            simpa [outWire] using h1
          · simp only [hwW, ↓reduceIte]
            have h1 := ih (by omega) (2 * k + 1) h2k_lt (w - W n) (by omega)
            simpa [outWire] using h1)
        (fun g _ ↦ by
          dsimp only [φ, treeFoldWireMap]
          rw [hC_in]
          simp only [show ¬(2 * W n + g < 2 * W n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          change P * W n + 1 + (ℓ * P + k) * G + g = P * W n + (1 + (ℓ * P + k) * G) + g
          omega)
        (by
          have hslot : ℓ * P + k + 1 ≤ D n * P := by
            have h1 : (ℓ + 1) * P ≤ D n * P := Nat.mul_le_mul_right _ hℓ
            rw [Nat.succ_mul] at h1
            omega
          have hmul : (ℓ * P + k + 1) * G ≤ D n * P * G := Nat.mul_le_mul_right _ hslot
          rw [Nat.succ_mul] at hmul
          change 1 + (ℓ * P + k) * G + C.numGates n ≤ 1 + D n * P * G
          rw [hC_num]
          dsimp only [G] at hmul ⊢
          omega)
        (fun g hg ↦ by
          have hg0 : g < comb.numGates n + W n := hC_num ▸ hg
          have hgG : g < G := by dsimp only [G]; omega
          have hsub1 : 1 + (ℓ * P + k) * G + g - 1 = (ℓ * P + k) * G + g := by omega
          have hdivG : ((ℓ * P + k) * G + g) / G = ℓ * P + k := by
            rw [show (ℓ * P + k) * G + g = g + G * (ℓ * P + k) by ring,
              Nat.add_mul_div_left _ _ hG_pos, Nat.div_eq_of_lt hgG, Nat.zero_add]
          have hmodG : ((ℓ * P + k) * G + g) % G = g := by
            rw [show (ℓ * P + k) * G + g = g + G * (ℓ * P + k) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgG]
          have hdivP : (ℓ * P + k) / P = ℓ := by
            rw [show ℓ * P + k = k + P * ℓ by ring,
              Nat.add_mul_div_left _ _ hP_pos, Nat.div_eq_of_lt hk_P, Nat.zero_add]
          have hmodP : (ℓ * P + k) % P = k := by
            rw [show ℓ * P + k = k + P * ℓ by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk_P]
          change (if 1 + (ℓ * P + k) * G + g = 0 then (Boolean.Op.const false, []) else _) = _
          dsimp only [P, G] at hsub1 hdivG hmodG hdivP hmodP ⊢
          simp only [show 1 + (ℓ * 2 ^ D n + k) * (comb.numGates n + W n + 1) + g ≠ 0 by omega,
            ↓reduceIte, hsub1, hdivG, hmodG, hdivP, hmodP, hg0]
          rfl)
        (C.outputAt (n, i)) (C.output_wf n i (hC_out.symm ▸ hi))
      have hφ_out : φ (C.outputAt (n, i)) = outWire (ℓ + 1) k i := by
        rw [outputAt_bufferOutputs, congrFun h_in n]
        dsimp only [φ, treeFoldWireMap, outWire]
        simp only [show ¬(2 * W n + comb.numGates n + i < 2 * W n) by omega, ↓reduceIte,
          show 2 * W n + comb.numGates n + i - 2 * W n = comb.numGates n + i by omega,
          Nat.add_sub_cancel, show ℓ + 1 ≠ 0 by omega]
      rw [← hφ_out, hsim, ← StageSpec.eval_eq]
      rw [eval_bufferOutputs comb n xSub (hC_out.symm ▸ hi)]
      exact hcomb _ _ i hi
  have hD1 : 1 ≤ D n := hD_pos n
  have hout_eq : H.outputAt (n, b) = outWire (D n) 0 b := by
    dsimp only [H, treeFold, outWire, P, G]
    simp only [show D n ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
  rw [StageSpec.eval_eq, hout_eq]
  exact hlevel (D n) le_rfl 0 (by simp) b hb

end StageSpec

end TreeFold

/-! ### Logspace-Computable Bit Families as `O((log n)^2)`-Depth `StageSpec` -/

section LogSpaceBitsStage

/-- Remap a wire `w` of a subcircuit reading `frame (encIn a) ++ 1 ^ j` (length `2 * n + 1 + j`)
into a host `StageSpec` with `n` input wires, gate `0` = `const false` (wire `n`),
gate `1` = `const true` (wire `n + 1`), and subcircuit gates starting at `gateOff`. -/
private def lsFrameWire (n m gateOff w : ℕ) : ℕ :=
  if w < m then
    if w < 2 * n then
      if w % 2 = 0 then n + 1 else w / 2
    else if w = 2 * n then n
    else n + 1
  else n + gateOff + (w - m)

private theorem lsFrameWire_lt {n m gateOff g w : ℕ} (hgo : 2 ≤ gateOff) (hw : w < m + g) :
    lsFrameWire n m gateOff w < n + (gateOff + g) := by
  unfold lsFrameWire
  split_ifs <;> omega

private theorem budget_lsFrameWire {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf gof wf : α → ℕ}
    (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs)
    (hgo : ComputableInSpace gof encIn encNat Bs)
    (hw : ComputableInSpace wf encIn encNat Bs) :
    ComputableInSpace (fun x ↦ lsFrameWire (nf x) (mf x) (gof x) (wf x)) encIn encNat Bs := by
  have h2n := budget_natMul (budget_const 2) hn
  have hmod2 := budget_natMod hw (budget_const 2)
  exact (budget_ite (budget_natLt hw hm)
    (budget_ite (budget_natLt hw h2n)
      (budget_ite (budget_natIsZero hmod2) (budget_natAdd hn (budget_const 1))
        (budget_natDiv hw (budget_const 2)))
      (budget_ite (budget_natEq hw h2n) hn (budget_natAdd hn (budget_const 1))))
    (budget_natAdd (budget_natAdd hn hgo) (budget_natSub hw hm))).of_enc_eq fun x ↦ by
      simp [lsFrameWire]

private theorem budget_lsRemapGate {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf gof : α → ℕ} {gf : α → Boolean.Op × List ℕ}
    (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs)
    (hgo : ComputableInSpace gof encIn encNat Bs)
    (hg : ComputableInSpace gf encIn Boolean.encGate Bs) :
    ComputableInSpace (fun x ↦ remapGateWires (lsFrameWire (nf x) (mf x) (gof x)) (gf x))
      encIn Boolean.encGate Bs := by
  have hop : ComputableInSpace (fun x ↦ (gf x).1) encIn Boolean.encOp Bs := hg.fst'
  have hws : ComputableInSpace (fun x ↦ (gf x).2) encIn (encList encNat) Bs := hg.snd'
  have hlen := budget_length hws
  have hw0 := budget_lsFrameWire hn hm hgo (budget_getD hws (budget_const 0))
  have hw1 := budget_lsFrameWire hn hm hgo (budget_getD hws (budget_const 1))
  have hnewWs :=
    budget_ite (budget_natIsZero hlen) (budget_const ([] : List ℕ))
      (budget_ite (budget_natEq hlen (budget_const 1))
        (budget_cons hw0 (budget_const []))
        (budget_cons hw0 (budget_cons hw1 (budget_const []))))
  refine (budget_prod hop hnewWs).of_enc_eq fun x ↦ ?_
  congr 1
  rw [remapGateWires_eq]
  rcases (gf x).2 with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

private theorem lsFrame_cons (b : Bool) (bs : List Bool) :
    MultiTapeTM.frame (b :: bs) = true :: b :: MultiTapeTM.frame bs := rfl

private theorem eval_lsFrame_subcircuit (sub : UniformCircuitSpec) (n j gateOff : ℕ)
    (x : BitString n) (hostGates : List (Boolean.Op × List ℕ))
    (hhost_wf : Program.IsCodeFrom Boolean.signature n 0 hostGates)
    (hconst0 : hostGates[0]? = some (.const false, []))
    (hconst1 : hostGates[1]? = some (.const true, []))
    (hsub_gates : ∀ g < sub.numGates (2 * n + 1 + j),
      hostGates[gateOff + g]? =
        some (remapGateWires (lsFrameWire n (2 * n + 1 + j) gateOff)
          (sub.gateAt (2 * n + 1 + j, g)))) :
    let m := 2 * n + 1 + j
    let inp : List Bool := frame (List.ofFn x) ++ List.replicate j true
    let subTr := evalCode Boolean.interpretation false inp (sub.gatesList m)
    let hostTr := evalCode Boolean.interpretation false (List.ofFn x) hostGates
    ∀ w < m + sub.numGates m,
      hostTr.getD (lsFrameWire n m gateOff w) false = subTr.getD w false := by
  intro m inp subTr hostTr w
  have hinp_len : inp.length = m := by simp [inp, m, length_frame, List.length_ofFn]
  have hhost0 : hostTr.getD n false = false := by
    have h := getD_evalCode Boolean.interpretation false (List.ofFn x)
      (by simpa [List.length_ofFn] using hhost_wf) hconst0
    simpa [hostTr, List.length_ofFn, UniformCircuitSpec.boolInterp_const] using h
  have hhost1 : hostTr.getD (n + 1) false = true := by
    have h := getD_evalCode Boolean.interpretation false (List.ofFn x)
      (by simpa [List.length_ofFn] using hhost_wf) hconst1
    simpa [hostTr, List.length_ofFn, UniformCircuitSpec.boolInterp_const] using h
  have hframe_bit (k : ℕ) (hk : k < m) :
      hostTr.getD (lsFrameWire n m gateOff k) false = inp.getD k false := by
    unfold lsFrameWire
    simp only [hk, ↓reduceIte]
    have hfl : (frame (List.ofFn x)).length = 2 * n + 1 := by
      rw [length_frame, List.length_ofFn]
    by_cases h2n : k < 2 * n
    · simp only [h2n, ↓reduceIte]
      have hget_app : inp.getD k false = (MultiTapeTM.frame (List.ofFn x)).getD k false := by
        simp only [inp, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show k < (MultiTapeTM.frame (List.ofFn x)).length by omega)]
      rw [hget_app]
      have hframe_get : ∀ (l : List Bool) (p : ℕ), p < 2 * l.length →
          (MultiTapeTM.frame l).getD p false =
            if p % 2 = 0 then true else l.getD (p / 2) false := by
        intro l
        induction l with
        | nil => intro p hp; simp at hp
        | cons b bs ih =>
          intro p hp
          rcases p with _ | _ | p
          · simp
          · simp
          · rw [lsFrame_cons]
            have hp' : p < 2 * bs.length := by simp at hp; omega
            have hmod : (p + 2) % 2 = p % 2 := by omega
            have hdiv : (p + 2) / 2 = p / 2 + 1 := by omega
            simpa [hmod, hdiv] using ih p hp'
      rw [hframe_get (List.ofFn x) k (by rw [List.length_ofFn]; exact h2n)]
      by_cases hev : k % 2 = 0
      · simp only [hev, ↓reduceIte, hhost1]
      · simp only [hev, ↓reduceIte]
        have hk2 : k / 2 < n := by omega
        dsimp only [hostTr]
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [List.length_ofFn]; exact hk2)]
    · by_cases heq : k = 2 * n
      · subst heq
        simp only [h2n, ↓reduceIte, hhost0]
        have hget_app : inp.getD (2 * n) false =
            (MultiTapeTM.frame (List.ofFn x)).getD (2 * n) false := by
          simp only [inp, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (show 2 * n < (MultiTapeTM.frame (List.ofFn x)).length by
              omega)]
        rw [hget_app]
        have hlast : ∀ (l : List Bool), (MultiTapeTM.frame l).getD (2 * l.length) false =
          false := by
          intro l
          induction l with
          | nil => rfl
          | cons b bs ih =>
            rw [lsFrame_cons, List.length_cons, show 2 * (bs.length + 1) = 2 * bs.length + 2 by
              omega]
            exact ih
        simpa [List.length_ofFn] using (hlast (List.ofFn x)).symm
      · simp only [h2n, heq, ↓reduceIte, hhost1]
        have hge : (MultiTapeTM.frame (List.ofFn x)).length ≤ k := by omega
        have hksub : k - (MultiTapeTM.frame (List.ofFn x)).length < j := by omega
        simp only [inp, List.getD_eq_getElem?_getD, List.getElem?_append_right hge,
          List.getElem?_replicate, hksub, ↓reduceIte, Option.getD_some]
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases hwm : w < m
    · rw [hframe_bit w hwm]
      dsimp only [subTr]
      rw [getD_evalCode_of_lt _ _ _ _ (by omega)]
    · set g := w - m
      have hg : g < sub.numGates m := by omega
      have hwm_eq : w = m + g := by omega
      have hfw : lsFrameWire n m gateOff w = n + (gateOff + g) := by
        simp only [lsFrameWire, hwm, ↓reduceIte, g]; omega
      have hlen2 : (sub.gateAt (m, g)).2.length ≤ 2 := by
        rw [(sub.gate_wf m g hg).1]
        cases (sub.gateAt (m, g)).1 <;> simp
      have hsub_eval := getD_evalCode Boolean.interpretation false inp
        (by rw [hinp_len]; exact sub.isCodeFrom_gatesList m) (sub.getElem?_gatesList m hg)
      have hhost_eval := getD_evalCode Boolean.interpretation false (List.ofFn x)
        (by simpa [List.length_ofFn] using hhost_wf) (hsub_gates g hg)
      rw [hfw]
      dsimp only [hostTr, subTr]
      rw [show (List.ofFn x).length = n from List.length_ofFn] at hhost_eval
      rw [hinp_len] at hsub_eval
      rw [hhost_eval, hwm_eq, hsub_eval, remapGateWires_eq_map _ _ hlen2]
      exact interp_map_eq (sub.gate_wf m g hg).1 (lsFrameWire n m gateOff) _ _ fun u hu ↦
        ih u (by have := (sub.gate_wf m g hg).2 u hu; omega)
          (by have := (sub.gate_wf m g hg).2 u hu; omega)

private theorem lsNlCircuitSpec_eval_eq_bool {k : ℕ} {St : Type} [Fintype St]
    (ntm : MultiTapeNTM k Bool St) (c : ℕ) {γ : Type} {enc : γ ↪ List Bool}
    {b : γ → Bool}
    (hdec : ntm.DecidesInSpace enc {q | b q = true}
      fun a ↦ c * (Nat.log2 (enc a).length + 1))
    (q : γ) (m : ℕ) (hm : (enc q).length = m)
    (y : BitString m) (hy : List.ofFn y = enc q) :
    ((nlCircuitSpec ntm c).circuit m).eval Boolean.interpretation y
      ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩ = b q := by
  subst hm
  have hiff := nlCircuitSpec_eval_iff ntm c (enc q).length y
  rw [hy] at hiff
  have hruns : ntm.RunsInSpace (enc q) (c * (Nat.log2 (enc q).length + 1)) := (hdec.1 q).1
  have hacc : ntm.Accepts (enc q) ↔ b q = true := (hdec.1 q).2.symm
  have hgraph := accepts_iff_reachable_bad_of_runsInSpace (ntm := ntm) (w := enc q) c hruns
  have hfinal :
      ((nlCircuitSpec ntm c).circuit (enc q).length).eval Boolean.interpretation y
        ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩ = true ↔ b q = true := by
    rw [hiff, ← hacc, hgraph]
    constructor
    · rintro ⟨u, -, hreach, hbad⟩; exact ⟨u, hreach, hbad⟩
    · rintro ⟨u, hreach, hbad⟩
      refine ⟨u, ?_, hreach, hbad⟩
      rw [vertexBound_eq_pow]
      exact reachable_lt_pow_of_runsInSpace c hruns hreach
  exact Bool.eq_iff_iff.mpr hfinal

/-- Helper constructing the `O((log n)^2)`-depth `StageSpec` evaluating an `NL` circuit family
`nlCircuitSpec ntm c` in parallel across `j < K n` on framed input `frame (encIn a) ++ 1 ^ j`. -/
private noncomputable def lsBitsStage {kN : ℕ} {St : Type} [Fintype St]
    (ntm : MultiTapeNTM kN Bool St) (c : ℕ)
    (K : ℕ → ℕ) (dK : ℕ) (hdK : ∀ n, K n ≤ (n + 2) ^ dK)
    (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length)
    (CF : ℕ)
    (hCF : ∀ m i, i < m + (nlCircuitSpec ntm c).numGates m →
      (nlCircuitSpec ntm c).wireDepth m i ≤ CF * (Nat.log 2 m + 1) ^ 2) : StageSpec :=
  let F := nlCircuitSpec ntm c
  let M (n : ℕ) : ℕ := 2 * n + 1 + K n
  let Sblk (n : ℕ) : ℕ := F.numGates (M n)
  have hSblk_pos (n : ℕ) : 0 < Sblk n := nlCircuitSpec_numGates_pos ntm c (M n)
  have hM_le (n : ℕ) : M n + 2 ≤ (n + 2) ^ (dK + 3) := by
    have h1 : 2 * n + 3 ≤ (n + 2) ^ 2 := by nlinarith
    have h2 : K n ≤ (n + 2) ^ dK := hdK n
    have h3 : (n + 2) ^ 2 ≤ (n + 2) ^ (dK + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (n + 2) ^ dK ≤ (n + 2) ^ (dK + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (n + 2) ^ (dK + 2) + (n + 2) ^ (dK + 2) ≤ (n + 2) ^ (dK + 3) := by
      calc (n + 2) ^ (dK + 2) + (n + 2) ^ (dK + 2)
          = 2 * (n + 2) ^ (dK + 2) := (two_mul _).symm
        _ ≤ (n + 2) * (n + 2) ^ (dK + 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (n + 2) ^ (dK + 3) := (pow_succ' _ _).symm
    dsimp only [M]; omega
  have hSblk_poly : ∃ d, ∀ n, Sblk n ≤ (n + 2) ^ d := by
    obtain ⟨eF, heF⟩ := F.numGates_poly
    refine ⟨(dK + 3) * eF, fun n ↦ ?_⟩
    calc Sblk n ≤ (M n + 2) ^ eF := heF (M n)
      _ ≤ ((n + 2) ^ (dK + 3)) ^ eF := Nat.pow_le_pow_left (hM_le n) eF
      _ = (n + 2) ^ ((dK + 3) * eF) := (pow_mul _ _ _).symm
  have hM_space : ComputableInSpace M encNat encNat fun n ↦ (encNat n).length :=
    budget_natAdd (budget_natAdd (budget_natMul (budget_const 2)
      (ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat)))) (budget_const 1)) hK_space
  have hSblk_space : ComputableInSpace Sblk encNat encNat fun n ↦ (encNat n).length :=
    budget_comp_linear F.numGates_inSpace hM_space
  let gAt (p : ℕ × ℕ) : Boolean.Op × List ℕ :=
    let n := p.1
    let g := p.2
    if g = 0 then (.const false, [])
    else if g = 1 then (.const true, [])
    else
      let g' := g - 2
      let j := g' / Sblk n
      let off := g' % Sblk n
      let mj := 2 * n + 1 + j
      if off < F.numGates mj then
        remapGateWires (lsFrameWire n mj (2 + j * Sblk n)) (F.gateAt (mj, off))
      else (.const false, [])
  let outAt (p : ℕ × ℕ) : ℕ :=
    let n := p.1
    let j := p.2
    if j < K n then
      lsFrameWire n (2 * n + 1 + j) (2 + j * Sblk n) (F.outputAt (2 * n + 1 + j, 0))
    else n
  let Cdep := CF * (2 * (dK + 3) + 1) ^ 2 + 1
  have hwf : ∀ n g, g < 2 + K n * Sblk n →
      (gAt (n, g)).2.length = Boolean.signature.Arity (gAt (n, g)).1 ∧
      ∀ w ∈ (gAt (n, g)).2, w < n + g := fun n g hg ↦ by
    dsimp only [gAt]
    split_ifs with h0 h1 h2
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
    · set g' := g - 2
      set j := g' / Sblk n
      set off := g' % Sblk n
      set mj := 2 * n + 1 + j
      have hFwf := F.gate_wf mj off h2
      have hlen2 : (F.gateAt (mj, off)).2.length ≤ 2 := by
        rw [hFwf.1]; cases (F.gateAt (mj, off)).1 <;> simp
      rw [remapGateWires_eq_map _ _ hlen2]
      refine ⟨by simpa using hFwf.1, fun w hw ↦ ?_⟩
      obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
      have hlt := lsFrameWire_lt (n := n) (m := mj) (gateOff := 2 + j * Sblk n) (g := off)
        (by omega) (hFwf.2 w₀ hw₀)
      have hdecomp : 2 + j * Sblk n + off = g := by
        have hdm : Sblk n * j + off = g' := Nat.div_add_mod g' (Sblk n)
        have hcomm : j * Sblk n = Sblk n * j := Nat.mul_comm _ _
        omega
      omega
    · exact ⟨rfl, fun _ hw ↦ by cases hw⟩
  { inLen := id
    outLen := K
    numGates := fun n ↦ 2 + K n * Sblk n
    gateAt := gAt
    outputAt := outAt
    depthBound := fun n ↦ Cdep * (Nat.log 2 n + 1) ^ 2
    gate_wf := hwf
    output_wf := fun n j hj ↦ by
      dsimp only [outAt]
      simp only [hj, ↓reduceIte]
      set mj := 2 * n + 1 + j
      have hout := F.output_wf mj 0 (by rw [nlCircuitSpec_numOutputs]; omega)
      have hFle : F.numGates mj ≤ Sblk n :=
        nlCircuitSpec_numGates_mono ntm c (by dsimp only [mj, M]; omega)
      have hlt := lsFrameWire_lt (n := n) (m := mj) (gateOff := 2 + j * Sblk n)
        (g := F.numGates mj) (by omega) hout
      have hmul : (j + 1) * Sblk n ≤ K n * Sblk n := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at hmul
      change lsFrameWire n mj (2 + j * Sblk n) (F.outputAt (mj, 0)) < n + (2 + K n * Sblk n)
      omega
    inLen_poly := ⟨1, fun n ↦ by simp⟩
    outLen_poly := ⟨dK, hdK⟩
    numGates_poly := poly_add (poly_const 2) (poly_mul ⟨dK, hdK⟩ hSblk_poly)
    inLen_space := ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
    outLen_space := hK_space
    numGates_space := budget_natAdd (budget_const 2) (budget_natMul hK_space hSblk_space)
    gateAt_space := by
      have hn := ComputableInSpace.fst encNat encNat
      have hg := ComputableInSpace.snd encNat encNat
      have hSblk_p := budget_comp_linear hSblk_space hn
      have hg' := budget_natSub hg (budget_const 2)
      have hj := budget_natDiv hg' hSblk_p
      have hoff := budget_natMod hg' hSblk_p
      have hmj := budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn)
        (budget_const 1)) hj
      have hbase := budget_natAdd (budget_const 2) (budget_natMul hj hSblk_p)
      have hFnum := budget_comp_linear F.numGates_inSpace hmj
      have hFgate := budget_comp_linear F.gateAt_inSpace (budget_prod hmj hoff)
      have hrem := budget_lsRemapGate hn hmj hbase hFgate
      exact (budget_ite (budget_natIsZero hg) (budget_gate0 (.const false))
        (budget_ite (budget_natEq hg (budget_const 1)) (budget_gate0 (.const true))
          (budget_ite (budget_natLt hoff hFnum) hrem (budget_gate0 (.const false))))).of_enc_eq
        fun p ↦ by
          congr 1
          dsimp only [gAt]
          simp only [decide_eq_true_eq]
    outputAt_space := by
      have hn := ComputableInSpace.fst encNat encNat
      have hj := ComputableInSpace.snd encNat encNat
      have hKp := budget_comp_linear hK_space hn
      have hSblk_p := budget_comp_linear hSblk_space hn
      have hmj := budget_natAdd (budget_natAdd (budget_natMul (budget_const 2) hn)
        (budget_const 1)) hj
      have hbase := budget_natAdd (budget_const 2) (budget_natMul hj hSblk_p)
      have hout := budget_comp_linear F.outputAt_inSpace (budget_prod hmj (budget_const 0))
      exact (budget_ite (budget_natLt hj hKp)
        (budget_lsFrameWire hn hmj hbase hout) hn).of_enc_eq fun _ ↦ by
          congr 1; dsimp only [outAt]; simp only [decide_eq_true_eq]
    depth_le := fun n g hg ↦ by
      let layer (w : ℕ) : ℕ :=
        if w < n then 0
        else
          let g' := w - n
          if g' = 0 then 1
          else if g' = 1 then 1
          else
            let r := g' - 2
            let j := r / Sblk n
            let off := r % Sblk n
            let mj := 2 * n + 1 + j
            if off < F.numGates mj then 1 + F.wireDepth mj (mj + off) else 1
      have hlogM : Nat.log 2 (M n) + 1 ≤ (2 * (dK + 3) + 1) * (Nat.log 2 n + 1) := by
        have hn2 : n + 2 ≤ 2 ^ (Nat.log 2 n + 2) := by
          have hlt := Nat.lt_pow_succ_log_self one_lt_two n
          have h1 : 1 ≤ 2 ^ (Nat.log 2 n + 1) := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ']; omega
        have hM_lt : M n < 2 ^ ((dK + 3) * (Nat.log 2 n + 2)) := by
          calc M n < M n + 2 := by omega
            _ ≤ (n + 2) ^ (dK + 3) := hM_le n
            _ ≤ (2 ^ (Nat.log 2 n + 2)) ^ (dK + 3) := Nat.pow_le_pow_left hn2 _
            _ = 2 ^ ((dK + 3) * (Nat.log 2 n + 2)) := by rw [← pow_mul, mul_comm]
        have hlog_lt : Nat.log 2 (M n) < (dK + 3) * (Nat.log 2 n + 2) :=
          (Nat.log_lt_iff_lt_pow one_lt_two (by dsimp only [M]; omega)).mpr hM_lt
        calc Nat.log 2 (M n) + 1 ≤ (dK + 3) * (Nat.log 2 n + 2) := hlog_lt
          _ ≤ (dK + 3) * (2 * (Nat.log 2 n + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = (2 * (dK + 3)) * (Nat.log 2 n + 1) := by ring
          _ ≤ (2 * (dK + 3) + 1) * (Nat.log 2 n + 1) := Nat.mul_le_mul_right _ (by omega)
      have hle := StageSpec.stageWireDepth_le_of_layer (fun m ↦ m) (fun m ↦ 2 + K m * Sblk m)
        gAt hwf n layer
        (fun g' hg' ↦ by
          dsimp only [layer]
          simp only [show ¬(n + g' < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
          split_ifs <;> omega)
        (fun g' hg' w hw ↦ by
          dsimp only [gAt] at hw
          split_ifs at hw with h0 h1 h2
          · cases hw
          · cases hw
          · set r := g' - 2
            set j := r / Sblk n
            set off := r % Sblk n
            set mj := 2 * n + 1 + j
            have hlen2 : (F.gateAt (mj, off)).2.length ≤ 2 := by
              rw [(F.gate_wf mj off h2).1]; cases (F.gateAt (mj, off)).1 <;> simp
            rw [remapGateWires_eq_map _ _ hlen2] at hw
            obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw
            have hlay_g : layer (n + g') = 1 + F.wireDepth mj (mj + off) := by
              dsimp only [layer]
              simp only [show ¬(n + g' < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left, h0, h1]
              change (if off < F.numGates mj then 1 + F.wireDepth mj (mj + off) else 1) = _
              simp only [h2, ↓reduceIte]
            rw [hlay_g]
            by_cases hw₀m : w₀ < mj
            · have hfw_lt : lsFrameWire n mj (2 + j * Sblk n) w₀ < n + 2 := by
                unfold lsFrameWire; split_ifs <;> omega
              have hlay_le : layer (lsFrameWire n mj (2 + j * Sblk n) w₀) ≤ 1 := by
                dsimp only [layer]; split_ifs <;> omega
              have hpos := F.one_le_wireDepth_gate mj h2
              omega
            · have hw₀_lt := (F.gate_wf mj off h2).2 w₀ hw₀
              set g₀ := w₀ - mj
              have hg₀_lt : g₀ < off := by omega
              have hg₀_ltS : g₀ < Sblk n := lt_trans hg₀_lt (Nat.mod_lt _ (hSblk_pos n))
              have hfw : lsFrameWire n mj (2 + j * Sblk n) w₀ = n + (2 + j * Sblk n + g₀) := by
                simp only [lsFrameWire, hw₀m, ↓reduceIte, g₀]; omega
              rw [hfw]
              have hsub2 : 2 + j * Sblk n + g₀ - 2 = j * Sblk n + g₀ := by omega
              have hdiv : (j * Sblk n + g₀) / Sblk n = j := by
                rw [show j * Sblk n + g₀ = g₀ + Sblk n * j by ring,
                  Nat.add_mul_div_left _ _ (hSblk_pos n), Nat.div_eq_of_lt hg₀_ltS, Nat.zero_add]
              have hmod : (j * Sblk n + g₀) % Sblk n = g₀ := by
                rw [show j * Sblk n + g₀ = g₀ + Sblk n * j by ring,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg₀_ltS]
              have hlay_w : layer (n + (2 + j * Sblk n + g₀)) = 1 + F.wireDepth mj (mj + g₀) := by
                dsimp only [layer]
                simp only [show ¬(n + (2 + j * Sblk n + g₀) < n) by omega, ↓reduceIte,
                  Nat.add_sub_cancel_left, show 2 + j * Sblk n + g₀ ≠ 0 by omega,
                  show 2 + j * Sblk n + g₀ ≠ 1 by omega, hsub2, hdiv, hmod]
                change (if g₀ < F.numGates mj then 1 + F.wireDepth mj (mj + g₀) else 1) = _
                simp only [show g₀ < F.numGates mj by omega, ↓reduceIte]
              rw [hlay_w, show mj + g₀ = w₀ by omega]
              have hlt := F.wireDepth_lt_of_mem_gate mj h2 hw₀
              omega
          · cases hw)
        (n + g) (by omega)
      refine hle.trans ?_
      have h1_le : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have h1_bound : 1 ≤ Cdep * (Nat.log 2 n + 1) ^ 2 :=
        le_trans h1_le (Nat.le_mul_of_pos_left _ (by dsimp only [Cdep]; omega))
      dsimp only [layer]
      simp only [show ¬(n + g < n) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      split_ifs with h0 h1 h2
      · exact h1_bound
      · exact h1_bound
      · set r := g - 2
        set j := r / Sblk n
        set off := r % Sblk n
        set mj := 2 * n + 1 + j
        have hjK : j < K n := by
          have hr : r < K n * Sblk n := by omega
          exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hmj_le : mj ≤ M n := by dsimp only [mj, M]; omega
        have hlog_mj : Nat.log 2 mj + 1 ≤ (2 * (dK + 3) + 1) * (Nat.log 2 n + 1) :=
          le_trans (Nat.add_le_add_right (Nat.log_mono_right hmj_le) 1) hlogM
        have hwd := hCF mj (mj + off) (by change mj + off < mj + F.numGates mj; omega)
        have hle_cf : F.wireDepth mj (mj + off) ≤
            CF * (2 * (dK + 3) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
          calc F.wireDepth mj (mj + off)
              ≤ CF * (Nat.log 2 mj + 1) ^ 2 := hwd
            _ ≤ CF * ((2 * (dK + 3) + 1) * (Nat.log 2 n + 1)) ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog_mj 2)
            _ = CF * (2 * (dK + 3) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
                rw [Nat.mul_pow, Nat.mul_assoc]
        dsimp only [Cdep]
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        exact Nat.add_le_add hle_cf h1_le
      · exact h1_bound }

/-- Any deterministic logspace bit-extraction function `bit : α × ℕ → Bool` on
`(encPair encIn encUnary)` over `j < K n` compiles into an `O((log₂ n + 1)^2)`-depth `StageSpec`
with `inLen = id` and `outLen = K`. -/
theorem exists_stageSpec_of_logSpaceBits {α : Type} {encIn : α ↪ List Bool}
    (K : ℕ → ℕ) (hK_poly : ∃ d, ∀ n, K n ≤ (n + 2) ^ d)
    (hK_space : ComputableInSpace K encNat encNat fun n ↦ (encNat n).length)
    (bit : α × ℕ → Bool)
    (hbit : ComputableInLogSpace bit (encPair encIn encUnary) encBool) :
    ∃ S : StageSpec,
      S.inLen = id ∧ S.outLen = K ∧
      (∃ C, ∀ n, S.depthBound n ≤ C * (Nat.log 2 n + 1) ^ 2) ∧
      ∀ a j, j < K (encIn a).length →
        S.eval (encIn a).length (fun i ↦ (encIn a).getD i false) j = bit (a, j) := by
  obtain ⟨kN, St, hfin, ntm, c, hdec⟩ :=
    Cslib.Complexity.L_subset_NL (a := {q | bit q = true}) ⟨bit, hbit, fun _ ↦ Iff.rfl⟩
  have : Fintype St := Fintype.ofFinite St
  obtain ⟨dK, hdK⟩ := hK_poly
  obtain ⟨CF, hCF⟩ := nlCircuitSpec_wireDepth_le ntm c
  let S := lsBitsStage ntm c K dK hdK hK_space CF hCF
  let F := nlCircuitSpec ntm c
  let M (n : ℕ) : ℕ := 2 * n + 1 + K n
  let Sblk (n : ℕ) : ℕ := F.numGates (M n)
  have hSblk_pos (n : ℕ) : 0 < Sblk n := nlCircuitSpec_numGates_pos ntm c (M n)
  refine ⟨S, rfl, rfl, ⟨CF * (2 * (dK + 3) + 1) ^ 2 + 1, fun _ ↦ le_rfl⟩, fun a j hj ↦ ?_⟩
  set n := (encIn a).length
  set x : BitString n := fun i ↦ (encIn a)[i.val]
  have hofFn_x : List.ofFn x = encIn a := by
    apply List.ext_getElem (by rw [List.length_ofFn])
    intro i hi _; simp [x]
  have hx_eq : (List.ofFn fun i : Fin n ↦ (encIn a).getD i.val false) = List.ofFn x := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, x]
    have hi' : i < (encIn a).length := by simpa [n] using hi
    rw [List.getElem?_eq_getElem hi', Option.getD_some]
  have hconst0 : (S.gatesList n)[0]? = some (.const false, []) := by
    rw [S.getElem?_gatesList n (by change 0 < 2 + K n * Sblk n; omega)]
    rfl
  have hconst1 : (S.gatesList n)[1]? = some (.const true, []) := by
    rw [S.getElem?_gatesList n (by change 1 < 2 + K n * Sblk n; omega)]
    rfl
  have hsub_gates : ∀ g < F.numGates (2 * n + 1 + j),
      (S.gatesList n)[2 + j * Sblk n + g]? =
        some (remapGateWires (lsFrameWire n (2 * n + 1 + j) (2 + j * Sblk n))
          (F.gateAt (2 * n + 1 + j, g))) := by
    intro g hg
    have hFle : F.numGates (2 * n + 1 + j) ≤ Sblk n :=
      nlCircuitSpec_numGates_mono ntm c (by dsimp only [M]; omega)
    have hgS : g < Sblk n := lt_of_lt_of_le hg hFle
    have hidx_lt : 2 + j * Sblk n + g < S.numGates n := by
      have h1 : (j + 1) * Sblk n ≤ K n * Sblk n := Nat.mul_le_mul_right _ hj
      rw [Nat.succ_mul] at h1
      change 2 + j * Sblk n + g < 2 + K n * Sblk n
      omega
    have hsub2 : 2 + j * Sblk n + g - 2 = j * Sblk n + g := by omega
    have hdiv : (j * Sblk n + g) / Sblk n = j := by
      rw [show j * Sblk n + g = g + Sblk n * j by ring,
        Nat.add_mul_div_left _ _ (hSblk_pos n), Nat.div_eq_of_lt hgS, Nat.zero_add]
    have hmod : (j * Sblk n + g) % Sblk n = g := by
      rw [show j * Sblk n + g = g + Sblk n * j by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hgS]
    rw [S.getElem?_gatesList n hidx_lt]
    congr 1
    dsimp only [S, lsBitsStage]
    simp only [show 2 + j * Sblk n + g ≠ 0 by omega, show 2 + j * Sblk n + g ≠ 1 by omega,
      ↓reduceIte, hsub2]
    change (if (j * Sblk n + g) % Sblk n <
          F.numGates (2 * n + 1 + (j * Sblk n + g) / Sblk n) then
        remapGateWires
          (lsFrameWire n (2 * n + 1 + (j * Sblk n + g) / Sblk n)
            (2 + (j * Sblk n + g) / Sblk n * Sblk n))
          (F.gateAt (2 * n + 1 + (j * Sblk n + g) / Sblk n, (j * Sblk n + g) % Sblk n))
      else (Op.const false, [])) = _
    rw [hdiv, hmod]
    simp only [hg, ↓reduceIte]
  have hrem := eval_lsFrame_subcircuit F n j (2 + j * Sblk n) x (S.gatesList n)
    (S.isCodeFrom_gatesList n) hconst0 hconst1 hsub_gates
    (F.outputAt (2 * n + 1 + j, 0))
    (F.output_wf (2 * n + 1 + j) 0 (by rw [nlCircuitSpec_numOutputs]; omega))
  have hout_eq : S.outputAt (n, j) =
      lsFrameWire n (2 * n + 1 + j) (2 + j * Sblk n) (F.outputAt (2 * n + 1 + j, 0)) := by
    simp only [S, lsBitsStage, hj, ↓reduceIte]
    rfl
  rw [StageSpec.eval_eq, hout_eq, StageSpec.wireVal_eq]
  change (evalCode Boolean.interpretation false
      (List.ofFn fun i : Fin n ↦ (encIn a).getD i.val false) (S.gatesList n)).getD
    (lsFrameWire n (2 * n + 1 + j) (2 + j * Sblk n) (F.outputAt (2 * n + 1 + j, 0))) false = _
  rw [hx_eq, hrem]
  have henc_pair : encPair encIn encUnary (a, j) =
      MultiTapeTM.frame (List.ofFn x) ++ List.replicate j true := by
    rw [hofFn_x]; rfl
  have henc_len : (encPair encIn encUnary (a, j)).length = 2 * n + 1 + j := by
    rw [henc_pair, List.length_append, length_frame, List.length_ofFn, List.length_replicate]
  let y : BitString (2 * n + 1 + j) := fun i ↦
    (encPair encIn encUnary (a, j))[i.val]'(henc_len.symm ▸ i.isLt)
  have hofFn_y : List.ofFn y = MultiTapeTM.frame (List.ofFn x) ++ List.replicate j true := by
    rw [← henc_pair]
    apply List.ext_getElem (by rw [List.length_ofFn, henc_len])
    intro i hi _; simp [y]
  rw [← hofFn_y, ← F.eval_circuit_eq (2 * n + 1 + j) y
    ⟨0, by rw [nlCircuitSpec_numOutputs]; omega⟩]
  exact lsNlCircuitSpec_eval_eq_bool ntm c hdec (a, j) (2 * n + 1 + j) henc_len y
    (hofFn_y.trans henc_pair.symm)

end LogSpaceBitsStage

end Papers.arxiv_0909_5313
