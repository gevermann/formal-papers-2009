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

public import Papers.arxiv_0909_5313.CramerPivotCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^2` Greedy Pivot Extraction and Solvability Test over `ZMod p`

This module constructs `zmodPivotExtractStage`, a logspace-uniform `NC^2` `StageSpec` taking an
`R n × C n` matrix `A` and vector `b` over `ZMod p` (`p` prime) and outputting in parallel:

`(A, b) ‖ isSolv ‖ E_R ‖ E_C ‖ D_free ‖ colIsPivot`

via a single parallel fanout of `zmodRankGeStage` across all `R n + C n + 3` row/column prefix
matrices and `[A | b]`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix

section PivotExtractNC2

private theorem pe_pair_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem pe_mul_add_div {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem pe_mul_add_mod {a b M : ℕ} (hb : b < M) : (a * M + b) % M = b := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-! ### Factored Sub-Stages for Pivot Extraction -/

/-- Rewiring stage constructing the `R n + C n + 3` prefix/augmented matrices of shape
`R n × (C n + 1)` from `(A, b)`. -/
private def peAllMatsPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * B
  let C1 (n : ℕ) : ℕ := C n + 1
  let numM (n : ℕ) : ℕ := R n + C n + 3
  let matW (n : ℕ) : ℕ := R n * C1 n * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hIn_poly := poly_mul (poly_add hRC_poly hR_poly) (poly_const B)
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const B)
  have hnumM_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 3)
  have hnumM_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 3)
  have hMatW_poly := poly_mul (poly_mul hR_poly hC1_poly) (poly_const B)
  have hMatW_space := budget_natMul (budget_natMul hR_space hC1_space) (budget_const B)
  StageSpec.rewireConst inL (fun n ↦ numM n * matW n)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if matW n = 0 then inL n
      else
        let t := idx / matW n
        let loc := idx % matW n
        let ij := loc / B
        let b := loc % B
        let i := ij / C1 n
        let j := ij % C1 n
        if t ≤ R n then
          if i < t ∧ j < C n then (i * C n + j) * B + b else inL n
        else if t ≤ R n + C n + 1 then
          if j < t - (R n + 1) ∧ j < C n then (i * C n + j) * B + b else inL n
        else
          if j < C n then (i * C n + j) * B + b else (R n * C n + i) * B + b)
    (fun n idx _ ↦ by
      dsimp only
      by_cases h0 : matW n = 0
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]
        have hloc : idx % matW n < matW n := Nat.mod_lt _ (by omega)
        set ij := (idx % matW n) / B
        have hb : (idx % matW n) % B < B := Nat.mod_lt _ hB_pos
        have hij : ij < R n * C1 n := Nat.div_lt_of_lt_mul (by
          dsimp only [matW] at hloc; rwa [Nat.mul_comm])
        have hi : ij / C1 n < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        split_ifs with h1 h2 h3 h4 h5
        · have hlt := pe_pair_lt (show ij / C1 n * C n + ij % C1 n < R n * C n + R n from
            lt_of_lt_of_le (pe_pair_lt hi h2.2) (Nat.le_add_right _ _)) hb
          dsimp only [inL]; omega
        · omega
        · have hlt := pe_pair_lt (show ij / C1 n * C n + ij % C1 n < R n * C n + R n from
            lt_of_lt_of_le (pe_pair_lt hi h4.2) (Nat.le_add_right _ _)) hb
          dsimp only [inL]; omega
        · omega
        · have hlt := pe_pair_lt (show ij / C1 n * C n + ij % C1 n < R n * C n + R n from
            lt_of_lt_of_le (pe_pair_lt hi h5) (Nat.le_add_right _ _)) hb
          dsimp only [inL]; omega
        · have hlt := pe_pair_lt (show R n * C n + ij / C1 n < R n * C n + R n by omega) hb
          dsimp only [inL]; omega)
    hIn_poly (poly_mul hnumM_poly hMatW_poly) hIn_space (budget_natMul hnumM_space hMatW_space)
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hInp := budget_comp_linear hIn_space hn
      have hWp := budget_comp_linear hMatW_space hn
      have ht := budget_natDiv hidx hWp
      have hloc := budget_natMod hidx hWp
      have hij := budget_natDiv hloc (budget_const B)
      have hb := budget_natMod hloc (budget_const B)
      have hi := budget_natDiv hij hC1p
      have hj := budget_natMod hij hC1p
      have hA := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hi hCp) hj)
        (budget_const B)) hb
      have hb_pos := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hRp hCp) hi)
        (budget_const B)) hb
      have hR1 := budget_natAdd hRp (budget_const 1)
      have hRC1 := budget_natAdd (budget_natAdd hRp hCp) (budget_const 1)
      exact (budget_ite (budget_natIsZero hWp) hInp
        (budget_ite (budget_natLe ht hRp)
          (budget_ite (budget_boolAnd' (budget_natLt hi ht) (budget_natLt hj hCp)) hA hInp)
          (budget_ite (budget_natLe ht hRC1)
            (budget_ite (budget_boolAnd' (budget_natLt hj (budget_natSub ht hR1))
              (budget_natLt hj hCp)) hA hInp)
            (budget_ite (budget_natLt hj hCp) hA hb_pos)))).of_enc_eq fun _ ↦ by
        dsimp only [matW, inL, C1]; simp only [decide_eq_true_eq, Bool.and_eq_true])

private theorem inLen_peAllMatsPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (peAllMatsPrepStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p := by
  unfold peAllMatsPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_peAllMatsPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (peAllMatsPrepStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n + C n + 3) * (R n * (C n + 1) * zmodWidth p) := by
  unfold peAllMatsPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_peAllMatsPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (peAllMatsPrepStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold peAllMatsPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Parallel rank-comparison stage across all `R n + C n + 3` prefix/augmented matrices. -/
private def peRanksStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (peAllMatsPrepStage p R C hR_poly hR_space hC_poly hC_space).seq
    ((zmodRankGeStage p R (fun n ↦ C n + 1) hR_poly hR_space (poly_add hC_poly (poly_const 1))
      (budget_natAdd hC_space (budget_const 1))).fanout
      (fun n ↦ R n + C n + 3)
      (poly_add (poly_add hR_poly hC_poly) (poly_const 3))
      (budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 3)))
    (by
      rw [StageSpec.inLen_fanout, inLen_zmodRankGeStage, outLen_peAllMatsPrepStage])

private theorem inLen_peRanksStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (peRanksStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p := by
  unfold peRanksStage; rw [StageSpec.inLen_seq, inLen_peAllMatsPrepStage]

private theorem outLen_peRanksStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (peRanksStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peRanksStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodRankGeStage]
  funext n; dsimp only; ring

private theorem depthBound_peRanksStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (peRanksStage p R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + (zmodRankGeStage p R (fun m ↦ C m + 1) hR_poly hR_space
        (poly_add hC_poly (poly_const 1))
        (budget_natAdd hC_space (budget_const 1))).depthBound n := by
  unfold peRanksStage
  rw [StageSpec.depthBound_seq, depthBound_peAllMatsPrepStage, StageSpec.depthBound_fanout]

/-- Wiring stage pairing rank bits of `[A | b]` and `A` for `r ≤ R n`. -/
private def peSolvPrepStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let numM (n : ℕ) : ℕ := R n + C n + 3
  let rkW (n : ℕ) : ℕ := R n + C n + 2
  let rkBits (n : ℕ) : ℕ := numM n * rkW n
  have hR1_poly := poly_add hR_poly (poly_const 1)
  have hR1_space := budget_natAdd hR_space (budget_const 1)
  have hnumM_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 3)
  have hnumM_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 3)
  have hrkW_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 2)
  have hrkW_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 2)
  StageSpec.rewireConst rkBits (fun n ↦ (R n + 1) * 2)
    (fun q ↦
      let n := q.1
      let r := q.2 / 2
      if q.2 % 2 = 0 then (R n + C n + 2) * rkW n + r else R n * rkW n + r)
    (fun n idx hidx ↦ by
      dsimp only
      have hr : idx / 2 < R n + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      split_ifs
      · have hlt := pe_pair_lt (show R n + C n + 2 < numM n by dsimp only [numM]; omega)
          (show idx / 2 < rkW n by dsimp only [rkW]; omega)
        dsimp only [rkBits]; omega
      · have hlt := pe_pair_lt (show R n < numM n by dsimp only [numM]; omega)
          (show idx / 2 < rkW n by dsimp only [rkW]; omega)
        dsimp only [rkBits]; omega)
    (poly_mul hnumM_poly hrkW_poly) (poly_mul hR1_poly (poly_const 2))
    (budget_natMul hnumM_space hrkW_space) (budget_natMul hR1_space (budget_const 2))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hCp := budget_comp_linear hC_space hn
      have hrkWp := budget_comp_linear hrkW_space hn
      have hr := budget_natDiv hidx (budget_const 2)
      have hbit := budget_natMod hidx (budget_const 2)
      have h0 := budget_natAdd (budget_natMul (budget_natAdd (budget_natAdd hRp hCp)
        (budget_const 2)) hrkWp) hr
      have h1 := budget_natAdd (budget_natMul hRp hrkWp) hr
      exact (budget_ite (budget_natIsZero hbit) h0 h1).of_enc_eq fun _ ↦ by
        dsimp only [rkW]; simp only [decide_eq_true_eq])

private theorem inLen_peSolvPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peSolvPrepStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peSolvPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_peSolvPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peSolvPrepStage R C hR_poly hR_space hC_poly hC_space).outLen = fun n ↦ (R n + 1) * 2 := by
  unfold peSolvPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_peSolvPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) : (peSolvPrepStage R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold peSolvPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Solvability-test stage extracting `decide (rank [A | b] = rank A)` from rank bits. -/
private def peSolvStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let hR1_poly := poly_add hR_poly (poly_const 1)
  let hR1_space := budget_natAdd hR_space (budget_const 1)
  ((peSolvPrepStage R C hR_poly hR_space hC_poly hC_space).seq
    (boolEqStage.fanout (fun n ↦ R n + 1) hR1_poly hR1_space) (by
      rw [StageSpec.inLen_fanout, inLen_boolEqStage, outLen_peSolvPrepStage])).seq
    (boolTreeStage false (fun n ↦ R n + 1) hR1_poly hR1_space) (by
      rw [inLen_boolTreeStage, StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolEqStage]
      funext _; ring)

private theorem inLen_peSolvStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peSolvStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peSolvStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq, inLen_peSolvPrepStage]

private theorem outLen_peSolvStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peSolvStage R C hR_poly hR_space hC_poly hC_space).outLen = fun _ ↦ 1 := by
  unfold peSolvStage; rw [StageSpec.outLen_seq, outLen_boolTreeStage]

private theorem depthBound_peSolvStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) :
    (peSolvStage R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + boolEqStage.depthBound n +
        (boolTreeStage false (fun m ↦ R m + 1) (poly_add hR_poly (poly_const 1))
          (budget_natAdd hR_space (budget_const 1))).depthBound n := by
  unfold peSolvStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, depthBound_peSolvPrepStage,
    StageSpec.depthBound_fanout]

/-- Wiring stage selecting the 3 rank-jump bits for each `(a, i)` entry of `E_R`. -/
private def peErPrepStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let numM (n : ℕ) : ℕ := R n + C n + 3
  let rkW (n : ℕ) : ℕ := R n + C n + 2
  let rkBits (n : ℕ) : ℕ := numM n * rkW n
  have hRR_poly := poly_mul hR_poly hR_poly
  have hRR_space := budget_natMul hR_space hR_space
  have hnumM_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 3)
  have hnumM_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 3)
  have hrkW_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 2)
  have hrkW_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 2)
  have hrkBits_space := budget_natMul hnumM_space hrkW_space
  StageSpec.rewireConst rkBits (fun n ↦ R n * R n * 3)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if R n = 0 then rkBits n
      else
        let ai := idx / 3
        let off := idx % 3
        let a := ai / R n
        let i := ai % R n
        if off = 0 then i * rkW n + a
        else if off = 1 then i * rkW n + (a + 1)
        else (i + 1) * rkW n + (a + 1))
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hR0 : R n = 0
      · simp only [hR0, ↓reduceIte]; omega
      · simp only [hR0, ↓reduceIte]
        set ai := idx / 3
        have hai : ai < R n * R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have ha : ai / R n < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : ai % R n < R n := Nat.mod_lt _ (by omega)
        split_ifs
        · have hlt := pe_pair_lt (show ai % R n < numM n by dsimp only [numM]; omega)
            (show ai / R n < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega
        · have hlt := pe_pair_lt (show ai % R n < numM n by dsimp only [numM]; omega)
            (show ai / R n + 1 < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega
        · have hlt := pe_pair_lt (show ai % R n + 1 < numM n by dsimp only [numM]; omega)
            (show ai / R n + 1 < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega)
    (poly_mul hnumM_poly hrkW_poly) (poly_mul hRR_poly (poly_const 3))
    hrkBits_space (budget_natMul hRR_space (budget_const 3))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hrkWp := budget_comp_linear hrkW_space hn
      have hrkBp := budget_comp_linear hrkBits_space hn
      have hai := budget_natDiv hidx (budget_const 3)
      have hoff := budget_natMod hidx (budget_const 3)
      have ha := budget_natDiv hai hRp
      have hi := budget_natMod hai hRp
      have h0 := budget_natAdd (budget_natMul hi hrkWp) ha
      have h1 := budget_natAdd (budget_natMul hi hrkWp) (budget_natAdd ha (budget_const 1))
      have h2 := budget_natAdd (budget_natMul (budget_natAdd hi (budget_const 1)) hrkWp)
        (budget_natAdd ha (budget_const 1))
      exact (budget_ite (budget_natIsZero hRp) hrkBp
        (budget_ite (budget_natIsZero hoff) h0
          (budget_ite (budget_natEq hoff (budget_const 1)) h1 h2))).of_enc_eq fun _ ↦ by
        dsimp only [rkBits, numM, rkW]; simp only [decide_eq_true_eq])

private theorem inLen_peErPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peErPrepStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peErPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_peErPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peErPrepStage R C hR_poly hR_space hC_poly hC_space).outLen = fun n ↦ R n * R n * 3 := by
  unfold peErPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_peErPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) : (peErPrepStage R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold peErPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Stage computing `E_R` over `ZMod p` from rank bits. -/
private def peErStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let hRR_poly := poly_mul hR_poly hR_poly
  let hRR_space := budget_natMul hR_space hR_space
  ((peErPrepStage R C hR_poly hR_space hC_poly hC_space).seq
    (boolPivotAtStage.fanout (fun n ↦ R n * R n) hRR_poly hRR_space) (by
      rw [StageSpec.inLen_fanout, inLen_boolPivotAtStage, outLen_peErPrepStage])).seq
    ((boolToZModStage p).fanout (fun n ↦ R n * R n) hRR_poly hRR_space) (by
      rw [StageSpec.inLen_fanout, inLen_boolToZModStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_boolPivotAtStage])

private theorem inLen_peErStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peErStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peErStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq, inLen_peErPrepStage]

private theorem outLen_peErStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peErStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ R n * R n * zmodWidth p := by
  unfold peErStage; rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolToZModStage]

private theorem depthBound_peErStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) :
    (peErStage p R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + boolPivotAtStage.depthBound n + (boolToZModStage p).depthBound n := by
  unfold peErStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, depthBound_peErPrepStage,
    StageSpec.depthBound_fanout, StageSpec.depthBound_fanout]

/-- Wiring stage selecting the 3 rank-jump bits for each `(j, a)` entry of `E_C`. -/
private def peEcPrepStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let numM (n : ℕ) : ℕ := R n + C n + 3
  let rkW (n : ℕ) : ℕ := R n + C n + 2
  let rkBits (n : ℕ) : ℕ := numM n * rkW n
  have hnumM_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 3)
  have hnumM_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 3)
  have hrkW_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 2)
  have hrkW_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 2)
  have hrkBits_space := budget_natMul hnumM_space hrkW_space
  StageSpec.rewireConst rkBits (fun n ↦ C n * R n * 3)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if C n * R n = 0 then rkBits n
      else
        let ja := idx / 3
        let off := idx % 3
        let j := ja / R n
        let a := ja % R n
        let base := R n + 1 + j
        if off = 0 then base * rkW n + a
        else if off = 1 then base * rkW n + (a + 1)
        else (base + 1) * rkW n + (a + 1))
    (fun n idx hidx ↦ by
      dsimp only
      by_cases h0 : C n * R n = 0
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]
        have hR_pos : 0 < R n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        set ja := idx / 3
        have hja : ja < C n * R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : ja / R n < C n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have ha : ja % R n < R n := Nat.mod_lt _ hR_pos
        split_ifs
        · have hlt := pe_pair_lt (show R n + 1 + ja / R n < numM n by dsimp only [numM]; omega)
            (show ja % R n < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega
        · have hlt := pe_pair_lt (show R n + 1 + ja / R n < numM n by dsimp only [numM]; omega)
            (show ja % R n + 1 < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega
        · have hlt := pe_pair_lt
            (show R n + 1 + ja / R n + 1 < numM n by dsimp only [numM]; omega)
            (show ja % R n + 1 < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega)
    (poly_mul hnumM_poly hrkW_poly) (poly_mul (poly_mul hC_poly hR_poly) (poly_const 3))
    hrkBits_space (budget_natMul (budget_natMul hC_space hR_space) (budget_const 3))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hCp := budget_comp_linear hC_space hn
      have hrkWp := budget_comp_linear hrkW_space hn
      have hrkBp := budget_comp_linear hrkBits_space hn
      have hCR := budget_natMul hCp hRp
      have hja := budget_natDiv hidx (budget_const 3)
      have hoff := budget_natMod hidx (budget_const 3)
      have hj := budget_natDiv hja hRp
      have ha := budget_natMod hja hRp
      have hbase := budget_natAdd (budget_natAdd hRp (budget_const 1)) hj
      have h0 := budget_natAdd (budget_natMul hbase hrkWp) ha
      have h1 := budget_natAdd (budget_natMul hbase hrkWp) (budget_natAdd ha (budget_const 1))
      have h2 := budget_natAdd (budget_natMul (budget_natAdd hbase (budget_const 1)) hrkWp)
        (budget_natAdd ha (budget_const 1))
      exact (budget_ite (budget_natIsZero hCR) hrkBp
        (budget_ite (budget_natIsZero hoff) h0
          (budget_ite (budget_natEq hoff (budget_const 1)) h1 h2))).of_enc_eq fun _ ↦ by
        dsimp only [rkBits, numM, rkW]; simp only [decide_eq_true_eq])

private theorem inLen_peEcPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peEcPrepStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peEcPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_peEcPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peEcPrepStage R C hR_poly hR_space hC_poly hC_space).outLen = fun n ↦ C n * R n * 3 := by
  unfold peEcPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_peEcPrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) : (peEcPrepStage R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold peEcPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Boolean indicator stage for `(j, a)` column pivot membership. -/
private def peColPivBitsStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (peEcPrepStage R C hR_poly hR_space hC_poly hC_space).seq
    (boolPivotAtStage.fanout (fun n ↦ C n * R n) (poly_mul hC_poly hR_poly)
      (budget_natMul hC_space hR_space))
    (by rw [StageSpec.inLen_fanout, inLen_boolPivotAtStage, outLen_peEcPrepStage])

private theorem inLen_peColPivBitsStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peColPivBitsStage; rw [StageSpec.inLen_seq, inLen_peEcPrepStage]

private theorem outLen_peColPivBitsStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).outLen = fun n ↦ C n * R n * 1 := by
  unfold peColPivBitsStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolPivotAtStage]

private theorem depthBound_peColPivBitsStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) :
    (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + boolPivotAtStage.depthBound n := by
  unfold peColPivBitsStage
  rw [StageSpec.depthBound_seq, depthBound_peEcPrepStage, StageSpec.depthBound_fanout]

/-- Stage computing `E_C` over `ZMod p` from rank bits. -/
private def peEcStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).seq
    ((boolToZModStage p).fanout (fun n ↦ C n * R n) (poly_mul hC_poly hR_poly)
      (budget_natMul hC_space hR_space))
    (by rw [StageSpec.inLen_fanout, inLen_boolToZModStage, outLen_peColPivBitsStage])

private theorem inLen_peEcStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peEcStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peEcStage; rw [StageSpec.inLen_seq, inLen_peColPivBitsStage]

private theorem outLen_peEcStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peEcStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ C n * R n * zmodWidth p := by
  unfold peEcStage; rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolToZModStage]

private theorem depthBound_peEcStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) :
    (peEcStage p R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + boolPivotAtStage.depthBound n + (boolToZModStage p).depthBound n := by
  unfold peEcStage
  rw [StageSpec.depthBound_seq, depthBound_peColPivBitsStage, StageSpec.depthBound_fanout]

/-- Stage computing `colIsPivot` (`C n` bits) from rank bits. -/
private def peColIsPivStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).seq
    ((boolTreeStage true R hR_poly hR_space).fanout C hC_poly hC_space)
    (by
      rw [StageSpec.inLen_fanout, inLen_boolTreeStage, outLen_peColPivBitsStage]
      funext _; ring)

private theorem inLen_peColIsPivStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peColIsPivStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peColIsPivStage; rw [StageSpec.inLen_seq, inLen_peColPivBitsStage]

private theorem outLen_peColIsPivStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peColIsPivStage R C hR_poly hR_space hC_poly hC_space).outLen = fun n ↦ C n * 1 := by
  unfold peColIsPivStage; rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolTreeStage]

private theorem depthBound_peColIsPivStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) :
    (peColIsPivStage R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + boolPivotAtStage.depthBound n + (boolTreeStage true R hR_poly hR_space).depthBound n := by
  unfold peColIsPivStage
  rw [StageSpec.depthBound_seq, depthBound_peColPivBitsStage, StageSpec.depthBound_fanout]

/-- Wiring stage selecting the negated indicator bit for each `(a, b)` entry of `D_free`. -/
private def peDfreePrepStage (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let numM (n : ℕ) : ℕ := R n + C n + 3
  let rkW (n : ℕ) : ℕ := R n + C n + 2
  let rkBits (n : ℕ) : ℕ := numM n * rkW n
  have hRR_poly := poly_mul hR_poly hR_poly
  have hRR_space := budget_natMul hR_space hR_space
  have hnumM_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 3)
  have hnumM_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 3)
  have hrkW_poly := poly_add (poly_add hR_poly hC_poly) (poly_const 2)
  have hrkW_space := budget_natAdd (budget_natAdd hR_space hC_space) (budget_const 2)
  have hrkBits_space := budget_natMul hnumM_space hrkW_space
  StageSpec.rewireConst rkBits (fun n ↦ R n * R n)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if R n = 0 then rkBits n + 1
      else
        let a := idx / R n
        let b := idx % R n
        if a = b then R n * rkW n + (a + 1) else rkBits n + 1)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hR0 : R n = 0
      · simp only [hR0, ↓reduceIte]; omega
      · simp only [hR0, ↓reduceIte]
        have ha : idx / R n < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        split_ifs
        · have hlt := pe_pair_lt (show R n < numM n by dsimp only [numM]; omega)
            (show idx / R n + 1 < rkW n by dsimp only [rkW]; omega)
          dsimp only [rkBits]; omega
        · omega)
    (poly_mul hnumM_poly hrkW_poly) hRR_poly hrkBits_space hRR_space
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hrkWp := budget_comp_linear hrkW_space hn
      have hrkBp := budget_comp_linear hrkBits_space hn
      have hrkB1 := budget_natAdd hrkBp (budget_const 1)
      have ha := budget_natDiv hidx hRp
      have hb := budget_natMod hidx hRp
      have hval := budget_natAdd (budget_natMul hRp hrkWp) (budget_natAdd ha (budget_const 1))
      exact (budget_ite (budget_natIsZero hRp) hrkB1
        (budget_ite (budget_natEq ha hb) hval hrkB1)).of_enc_eq fun _ ↦ by
        dsimp only [rkBits, numM, rkW]; simp only [decide_eq_true_eq])

private theorem inLen_peDfreePrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peDfreePrepStage R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peDfreePrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_peDfreePrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peDfreePrepStage R C hR_poly hR_space hC_poly hC_space).outLen = fun n ↦ R n * R n := by
  unfold peDfreePrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_peDfreePrepStage (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) : (peDfreePrepStage R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold peDfreePrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Stage computing `D_free` over `ZMod p` from rank bits. -/
private def peDfreeStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let hRR_poly := poly_mul hR_poly hR_poly
  let hRR_space := budget_natMul hR_space hR_space
  ((peDfreePrepStage R C hR_poly hR_space hC_poly hC_space).seq
    (boolNotStage.fanout (fun n ↦ R n * R n) hRR_poly hRR_space) (by
      rw [StageSpec.inLen_fanout, inLen_boolNotStage, outLen_peDfreePrepStage]
      funext _; ring)).seq
    ((boolToZModStage p).fanout (fun n ↦ R n * R n) hRR_poly hRR_space) (by
      rw [StageSpec.inLen_fanout, inLen_boolToZModStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_boolNotStage])

private theorem inLen_peDfreeStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peDfreeStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold peDfreeStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq, inLen_peDfreePrepStage]

private theorem outLen_peDfreeStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peDfreeStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ R n * R n * zmodWidth p := by
  unfold peDfreeStage; rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_boolToZModStage]

private theorem depthBound_peDfreeStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) :
    (peDfreeStage p R C hR_poly hR_space hC_poly hC_space).depthBound n =
      1 + boolNotStage.depthBound n + (boolToZModStage p).depthBound n := by
  unfold peDfreeStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_seq, depthBound_peDfreePrepStage,
    StageSpec.depthBound_fanout, StageSpec.depthBound_fanout]

/-- Pass-through stage copying the input `(A, b)` bits unchanged. -/
private def peIdInStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * B
  have hIn_poly := poly_mul (poly_add (poly_mul hR_poly hC_poly) hR_poly) (poly_const B)
  have hIn_space := budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
    (budget_const B)
  StageSpec.rewireConst inL inL (fun q ↦ q.2) (fun _ _ hj ↦ by omega)
    hIn_poly hIn_poly hIn_space hIn_space (ComputableInSpace.snd encNat encNat)

private theorem inLen_peIdInStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peIdInStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p := by
  unfold peIdInStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_peIdInStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (peIdInStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p := by
  unfold peIdInStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_peIdInStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) : (peIdInStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold peIdInStage; simp only [StageSpec.depthBound_rewireConst]

/-- Parallel post-processing stage turning rank bits into
`isSolv ‖ E_R ‖ E_C ‖ D_free ‖ colIsPivot`. -/
private def pePostStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let s1 := (peSolvStage R C hR_poly hR_space hC_poly hC_space).par
    (peErStage p R C hR_poly hR_space hC_poly hC_space) (by
      rw [inLen_peSolvStage, inLen_peErStage])
  let s2 := s1.par (peEcStage p R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [s1]; rw [StageSpec.inLen_par, inLen_peSolvStage, inLen_peEcStage])
  let s3 := s2.par (peDfreeStage p R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [s2, s1]
    rw [StageSpec.inLen_par, StageSpec.inLen_par, inLen_peSolvStage, inLen_peDfreeStage])
  s3.par (peColIsPivStage R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [s3, s2, s1]
    rw [StageSpec.inLen_par, StageSpec.inLen_par, StageSpec.inLen_par, inLen_peSolvStage,
      inLen_peColIsPivStage])

private theorem inLen_pePostStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (pePostStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n + C n + 3) * (R n + C n + 2) := by
  unfold pePostStage
  simp only [StageSpec.inLen_par, inLen_peSolvStage]

private theorem outLen_pePostStage (p : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space) :
    (pePostStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p +
        R n * R n * zmodWidth p + C n * 1 := by
  unfold pePostStage
  simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
    outLen_peDfreeStage, outLen_peColIsPivStage]

/-- `NC^2` pivot-extraction stage over `ZMod p` (`p` prime): takes `(A, b)`
(`(R n * C n + R n) * B_p` bits) and outputs
`(A, b) ‖ isSolv ‖ E_R ‖ E_C ‖ D_free ‖ colIsPivot`. -/
def zmodPivotExtractStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (peIdInStage p R C hR_poly hR_space hC_poly hC_space).par
    ((peRanksStage p R C hR_poly hR_space hC_poly hC_space).seq
      (pePostStage p R C hR_poly hR_space hC_poly hC_space) (by
        rw [inLen_pePostStage, outLen_peRanksStage]))
    (by rw [inLen_peIdInStage, StageSpec.inLen_seq, inLen_peRanksStage])

/-- Input width of `zmodPivotExtractStage`. -/
theorem inLen_zmodPivotExtractStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p := by
  unfold zmodPivotExtractStage
  rw [StageSpec.inLen_par, inLen_peIdInStage]

/-- Output width of `zmodPivotExtractStage`. -/
theorem outLen_zmodPivotExtractStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
        C n * R n * zmodWidth p + R n * R n * zmodWidth p + C n := by
  unfold zmodPivotExtractStage
  rw [StageSpec.outLen_par, outLen_peIdInStage, StageSpec.outLen_seq, outLen_pePostStage]
  funext n; dsimp only; omega

/-- `NC^2` depth bound for `zmodPivotExtractStage`. -/
theorem depth_zmodPivotExtractStage_le (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ D0 : ℕ, ∀ n,
      (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
        D0 * (Nat.log 2 n + 1) ^ 2 := by
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hR1_poly := poly_add hR_poly (poly_const 1)
  have hR1_space := budget_natAdd hR_space (budget_const 1)
  obtain ⟨Crk, hCrk⟩ := depth_zmodRankGeStage_le p R (fun n ↦ C n + 1)
    hR_poly hR_space hC1_poly hC1_space
  obtain ⟨Ceq, hCeq⟩ := depthBound_boolEqStage
  obtain ⟨Cpa, hCpa⟩ := depthBound_boolPivotAtStage
  obtain ⟨Cbz, hCbz⟩ := depthBound_boolToZModStage p
  obtain ⟨Cnot, hCnot⟩ := depthBound_boolNotStage
  obtain ⟨Ct1, hCt1⟩ := depth_boolTreeStage_le false (fun n ↦ R n + 1) hR1_poly hR1_space
  obtain ⟨Ct2, hCt2⟩ := depth_boolTreeStage_le true R hR_poly hR_space
  refine ⟨Crk + Ceq + Cpa + Cbz + Cnot + Ct1 + Ct2 + 6, fun n ↦ ?_⟩
  unfold zmodPivotExtractStage
  rw [StageSpec.depthBound_par, depthBound_peIdInStage, StageSpec.depthBound_seq,
    depthBound_peRanksStage]
  unfold pePostStage
  simp only [StageSpec.depthBound_par, depthBound_peSolvStage, depthBound_peErStage,
    depthBound_peEcStage, depthBound_peDfreeStage, depthBound_peColIsPivStage]
  have h1 := hCrk n
  have h7 := hCt1 n
  have h8 := hCt2 n
  rw [hCeq n, hCpa n, hCbz n, hCnot n]
  have hpos : 1 ≤ Nat.log 2 n + 1 := by omega
  have hle_sq : Nat.log 2 n + 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := by nlinarith
  have hmaxR : max (max (max (max (1 + Ceq + (boolTreeStage false (fun m ↦ R m + 1) hR1_poly
        hR1_space).depthBound n) (1 + Cpa + Cbz)) (1 + Cpa + Cbz)) (1 + Cnot + Cbz))
      (1 + Cpa + (boolTreeStage true R hR_poly hR_space).depthBound n) ≤
      (Ceq + Cpa + Cbz + Cnot + Ct1 + Ct2 + 2) * (Nat.log 2 n + 1) ^ 2 := by
    repeat (apply max_le)
    all_goals nlinarith
  apply max_le <;> nlinarith

/-! ### Factored Evaluation Lemmas -/

private theorem eval_peRanksStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p)) (b : Fin (R n) → ZMod p)
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth p →
      x ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (A i j) t)
    (hb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth p →
      x ((R n * C n + i.val) * zmodWidth p + t) = zmodToBits p (b i) t)
    (t r : ℕ) (ht : t < R n + C n + 3) (hr : r < R n + C n + 2) :
    let Ab : Matrix (Fin (R n)) (Fin (C n + 1)) (ZMod p) :=
      Matrix.of fun i j ↦ if h : j.val < C n then A i ⟨j.val, h⟩ else b i
    let M_of (s : ℕ) : Matrix (Fin (R n)) (Fin (C n + 1)) (ZMod p) :=
      if s ≤ R n then padColZero (maskRows A s)
      else if s ≤ R n + C n + 1 then padColZero (maskCols A (s - (R n + 1)))
      else Ab
    (peRanksStage p R C hR_poly hR_space hC_poly hC_space).eval n x
        (t * (R n + C n + 2) + r) = decide (r ≤ (M_of t).rank) := by
  intro Ab M_of
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hB_pos : 0 < zmodWidth p := zmodWidth_pos p
  have hout_lt : t * (R n + C n + 2) + r < (R n + C n + 3) * (R n + C n + 2) := pe_pair_lt ht hr
  unfold peRanksStage
  rw [StageSpec.eval_seq _ _ _ n x (by
    rw [StageSpec.outLen_fanout, outLen_zmodRankGeStage]
    dsimp only
    rw [show R n + (C n + 1) + 1 = R n + C n + 2 by omega]
    exact hout_lt)]
  have hfan : t * (R n + C n + 2) + r =
      t * (zmodRankGeStage p R (fun m ↦ C m + 1) hR_poly hR_space
        (poly_add hC_poly (poly_const 1))
        (budget_natAdd hC_space (budget_const 1))).outLen n + r := by
    rw [outLen_zmodRankGeStage]; ring
  rw [hfan, StageSpec.eval_fanout (fun m ↦ R m + C m + 3) _ _ _ n _ ht
    (by rw [outLen_zmodRankGeStage]; dsimp only; omega)]
  refine eval_zmodRankGeStage R (fun m ↦ C m + 1) hR_poly hR_space
    (poly_add hC_poly (poly_const 1)) (budget_natAdd hC_space (budget_const 1))
    n _ (M_of t) (fun i j u hu ↦ ?_) (r := r) (by omega)
  rw [inLen_zmodRankGeStage]
  have hR_pos : 0 < R n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hmatW_pos : 0 < R n * (C n + 1) * zmodWidth p :=
    Nat.mul_pos (Nat.mul_pos hR_pos (Nat.succ_pos _)) hB_pos
  have hij_lt : i.val * (C n + 1) + j.val < R n * (C n + 1) := pe_pair_lt i.isLt j.isLt
  have hloc_lt : (i.val * (C n + 1) + j.val) * zmodWidth p + u < R n * (C n + 1) * zmodWidth p :=
    pe_pair_lt hij_lt hu
  have hp_lt : t * (R n * (C n + 1) * zmodWidth p) +
      ((i.val * (C n + 1) + j.val) * zmodWidth p + u) <
      (R n + C n + 3) * (R n * (C n + 1) * zmodWidth p) :=
    pe_pair_lt ht hloc_lt
  unfold peAllMatsPrepStage
  rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hp_lt]
  simp only [show R n * (C n + 1) * zmodWidth p ≠ 0 by omega, ↓reduceIte,
    pe_mul_add_div hloc_lt, pe_mul_add_mod hloc_lt,
    pe_mul_add_div hu, pe_mul_add_mod hu, pe_mul_add_div j.isLt, pe_mul_add_mod j.isLt, M_of]
  have hA_lt : ∀ (hjC : j.val < C n),
      (i.val * C n + j.val) * zmodWidth p + u < (R n * C n + R n) * zmodWidth p := fun hjC ↦
    pe_pair_lt (show i.val * C n + j.val < R n * C n + R n from
      lt_of_lt_of_le (pe_pair_lt i.isLt hjC) (Nat.le_add_right _ _)) hu
  have hb_lt : (R n * C n + i.val) * zmodWidth p + u < (R n * C n + R n) * zmodWidth p :=
    pe_pair_lt (show R n * C n + i.val < R n * C n + R n by omega) hu
  by_cases ht1 : t ≤ R n
  · simp only [ht1, ↓reduceIte, padColZero_apply, maskRows_apply]
    by_cases hcond : i.val < t ∧ j.val < C n
    · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, ↓reduceDIte, hA_lt hcond.2]
      exact hA i ⟨j.val, hcond.2⟩ u hu
    · simp only [hcond, ↓reduceIte, lt_self_iff_false,
        show ¬((R n * C n + R n) * zmodWidth p = (R n * C n + R n) * zmodWidth p + 1) by omega,
        decide_false]
      by_cases hjC : j.val < C n
      · have hni : ¬(i.val < t) := fun hi ↦ hcond ⟨hi, hjC⟩
        simp [hjC, hni, zmodToBits_zero]
      · simp [hjC, zmodToBits_zero]
  · simp only [ht1, ↓reduceIte]
    by_cases ht2 : t ≤ R n + C n + 1
    · simp only [ht2, ↓reduceIte, padColZero_apply, maskCols_apply]
      by_cases hcond : j.val < t - (R n + 1) ∧ j.val < C n
      · simp only [hcond.1, hcond.2, and_self, ↓reduceIte, ↓reduceDIte, hA_lt hcond.2]
        exact hA i ⟨j.val, hcond.2⟩ u hu
      · simp only [hcond, ↓reduceIte, lt_self_iff_false,
          show ¬((R n * C n + R n) * zmodWidth p = (R n * C n + R n) * zmodWidth p + 1) by omega,
          decide_false]
        by_cases hjC : j.val < C n
        · have hnj : ¬(j.val < t - (R n + 1)) := fun h ↦ hcond ⟨h, hjC⟩
          simp [hjC, hnj, zmodToBits_zero]
        · simp [hjC, zmodToBits_zero]
    · simp only [ht2, ↓reduceIte, Ab, Matrix.of_apply]
      by_cases hjC : j.val < C n
      · simp only [hjC, ↓reduceIte, ↓reduceDIte, hA_lt hjC]
        exact hA i ⟨j.val, hjC⟩ u hu
      · simp only [hjC, ↓reduceIte, ↓reduceDIte, hb_lt]
        exact hb i u hu

private theorem eval_peColPivBitsStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) (rk : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p))
    (hrk : ∀ (j : ℕ) (r : ℕ), j ≤ C n → r < R n + C n + 2 →
      rk ((R n + 1 + j) * (R n + C n + 2) + r) = decide (r ≤ (maskCols A j).rank))
    (j : Fin (C n)) (a : Fin (R n)) :
    let hcardC : (greedyColBasis A).card = A.rank := by
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h
    let eC : Fin A.rank ≃ greedyColBasis A := ((greedyColBasis A).orderIsoOfFin hcardC).toEquiv
    (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).eval n rk (j.val * R n + a.val) =
      true ↔ ∃ ha : a.val < A.rank, (eC ⟨a.val, ha⟩).val = j := by
  intro hcardC eC
  set rkW := R n + C n + 2
  set numM := R n + C n + 3
  have hja : j.val * R n + a.val < C n * R n := pe_pair_lt j.isLt a.isLt
  unfold peColPivBitsStage
  rw [StageSpec.eval_seq _ _ _ n rk
    (by rw [StageSpec.outLen_fanout, outLen_boolPivotAtStage]; dsimp only; omega)]
  have hfanP : j.val * R n + a.val = (j.val * R n + a.val) * boolPivotAtStage.outLen n + 0 := by
    rw [outLen_boolPivotAtStage]; ring
  conv_lhs => arg 1; rw [hfanP]
  rw [StageSpec.eval_fanout (fun m ↦ C m * R m) _ _ _ n _ hja
    (by rw [outLen_boolPivotAtStage]; dsimp only; omega), eval_boolPivotAtStage]
  simp only [inLen_boolPivotAtStage]
  unfold peEcPrepStage
  rw [StageSpec.eval_rewireConst _ (fun m ↦ C m * R m * 3) _ _ _ _ _ _ _ n rk
      (pe_pair_lt hja (by omega : 0 < 3)),
    StageSpec.eval_rewireConst _ (fun m ↦ C m * R m * 3) _ _ _ _ _ _ _ n rk
      (pe_pair_lt hja (by omega : 1 < 3)),
    StageSpec.eval_rewireConst _ (fun m ↦ C m * R m * 3) _ _ _ _ _ _ _ n rk
      (pe_pair_lt hja (by omega : 2 < 3))]
  have hltA0 : (R n + 1 + j.val) * (R n + C n + 2) + a.val <
      (R n + C n + 3) * (R n + C n + 2) :=
    pe_pair_lt (by omega) (by omega)
  have hltA1 : (R n + 1 + j.val) * (R n + C n + 2) + (a.val + 1) <
      (R n + C n + 3) * (R n + C n + 2) :=
    pe_pair_lt (by omega) (by omega)
  have hltA2 : (R n + 1 + j.val + 1) * (R n + C n + 2) + (a.val + 1) <
      (R n + C n + 3) * (R n + C n + 2) :=
    pe_pair_lt (by omega) (by omega)
  simp only [show C n * R n ≠ 0 by omega, ↓reduceIte,
    pe_mul_add_div (by omega : 0 < 3), pe_mul_add_mod (by omega : 0 < 3),
    pe_mul_add_div (by omega : 1 < 3), pe_mul_add_mod (by omega : 1 < 3),
    pe_mul_add_div (by omega : 2 < 3), pe_mul_add_mod (by omega : 2 < 3),
    pe_mul_add_div a.isLt, pe_mul_add_mod a.isLt,
    show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    hltA0, hltA1, hltA2]
  rw [show R n + 1 + j.val + 1 = R n + 1 + (j.val + 1) by omega]
  have hcp := colPivotAt_iff A j a
  dsimp only at hcp
  rw [hrk j.val a.val (by omega) (by omega),
    hrk j.val (a.val + 1) (by omega) (by omega),
    hrk (j.val + 1) (a.val + 1) (by omega) (by omega), ← hcp]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Full semantic specification of `zmodPivotExtractStage`: verifies all 6 output blocks
`(A, b) ‖ isSolv ‖ E_R ‖ E_C ‖ D_free ‖ colIsPivot`. -/
theorem eval_zmodPivotExtractStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p)) (b : Fin (R n) → ZMod p)
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth p →
      x ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (A i j) t)
    (hb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth p →
      x ((R n * C n + i.val) * zmodWidth p + t) = zmodToBits p (b i) t) :
    let B := zmodWidth p
    let inL := (R n * C n + R n) * B
    let offER := inL + 1
    let offEC := offER + R n * R n * B
    let offDf := offEC + C n * R n * B
    let offCP := offDf + R n * R n * B
    let y2 := (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).eval n x
    let hcardC : (greedyColBasis A).card = A.rank := by
      rw [greedyColBasis_eq_greedyRowBasis_transpose]
      have h := (greedyRowBasis_props Aᵀ).2.2.1
      rwa [Matrix.rank_transpose] at h
    let eR : Fin A.rank ≃ greedyRowBasis A :=
      ((greedyRowBasis A).orderIsoOfFin (greedyRowBasis_props A).2.2.1).toEquiv
    let eC : Fin A.rank ≃ greedyColBasis A := ((greedyColBasis A).orderIsoOfFin hcardC).toEquiv
    let ER : Matrix (Fin (R n)) (Fin (R n)) (ZMod p) := fun a i ↦
      if ha : a.val < A.rank then if (eR ⟨a.val, ha⟩).val = i then 1 else 0 else 0
    let EC : Matrix (Fin (C n)) (Fin (R n)) (ZMod p) := fun j a ↦
      if ha : a.val < A.rank then if (eC ⟨a.val, ha⟩).val = j then 1 else 0 else 0
    let Dfree : Matrix (Fin (R n)) (Fin (R n)) (ZMod p) := fun a c ↦
      if a = c ∧ A.rank ≤ a.val then 1 else 0
    (∀ k < inL, y2 k = x k) ∧
    (y2 inL = true ↔ ∃ v : Fin (C n) → ZMod p, A *ᵥ v = b) ∧
    (∀ (a i : Fin (R n)) (t : ℕ), t < B →
      y2 (offER + (a.val * R n + i.val) * B + t) = zmodToBits p (ER a i) t) ∧
    (∀ (j : Fin (C n)) (a : Fin (R n)) (t : ℕ), t < B →
      y2 (offEC + (j.val * R n + a.val) * B + t) = zmodToBits p (EC j a) t) ∧
    (∀ (a c : Fin (R n)) (t : ℕ), t < B →
      y2 (offDf + (a.val * R n + c.val) * B + t) = zmodToBits p (Dfree a c) t) ∧
    (∀ j : Fin (C n), y2 (offCP + j.val) = true ↔ j ∈ greedyColBasis A) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro B inL offER offEC offDf offCP y2 hcardC eR eC ER EC Dfree
  set numM := R n + C n + 3
  set rkW := R n + C n + 2
  let Ab : Matrix (Fin (R n)) (Fin (C n + 1)) (ZMod p) :=
    Matrix.of fun i j ↦ if h : j.val < C n then A i ⟨j.val, h⟩ else b i
  set rk := (peRanksStage p R C hR_poly hR_space hC_poly hC_space).eval n x
  have hrk_row (i r : ℕ) (hi : i ≤ R n) (hr : r < rkW) :
      rk (i * rkW + r) = decide (r ≤ (maskRows A i).rank) := by
    have h := eval_peRanksStage R C hR_poly hR_space hC_poly hC_space n x A b hA hb i r
      (by omega) hr
    simpa only [hi, ↓reduceIte, rank_padColZero] using h
  have hrk_A (r : ℕ) (hr : r < rkW) : rk (R n * rkW + r) = decide (r ≤ A.rank) := by
    rw [hrk_row (R n) r le_rfl hr]
    have hAeq : maskRows A (R n) = A := by ext i j; simp [maskRows_apply, i.isLt]
    rw [hAeq]
  have hrk_col (j r : ℕ) (hj : j ≤ C n) (hr : r < rkW) :
      rk ((R n + 1 + j) * rkW + r) = decide (r ≤ (maskCols A j).rank) := by
    have h := eval_peRanksStage R C hR_poly hR_space hC_poly hC_space n x A b hA hb
      (R n + 1 + j) r (by omega) hr
    simpa only [show ¬(R n + 1 + j ≤ R n) by omega, show R n + 1 + j ≤ R n + C n + 1 by omega,
      ↓reduceIte, rank_padColZero, show R n + 1 + j - (R n + 1) = j by omega] using h
  have hrk_Ab (r : ℕ) (hr : r < rkW) :
      rk ((R n + C n + 2) * rkW + r) = decide (r ≤ Ab.rank) := by
    have h := eval_peRanksStage R C hR_poly hR_space hC_poly hC_space n x A b hA hb
      (R n + C n + 2) r (by omega) hr
    simpa only [show ¬(R n + C n + 2 ≤ R n) by omega,
      show ¬(R n + C n + 2 ≤ R n + C n + 1) by omega, ↓reduceIte] using h
  have hcolPiv_bit (j : Fin (C n)) (a : Fin (R n)) :
      (peColPivBitsStage R C hR_poly hR_space hC_poly hC_space).eval n rk (j.val * R n + a.val) =
        true ↔ ∃ ha : a.val < A.rank, (eC ⟨a.val, ha⟩).val = j :=
    eval_peColPivBitsStage R C hR_poly hR_space hC_poly hC_space n rk A hrk_col j a
  have hy2_post (k : ℕ) (hk : k < 1 + R n * R n * B + C n * R n * B + R n * R n * B + C n) :
      y2 (inL + k) = (pePostStage p R C hR_poly hR_space hC_poly hC_space).eval n rk k := by
    dsimp only [y2]; unfold zmodPivotExtractStage
    rw [StageSpec.eval_par _ _ _ n x (by
      rw [outLen_peIdInStage, StageSpec.outLen_seq, outLen_pePostStage]
      dsimp only [inL, B] at hk ⊢; omega)]
    simp only [outLen_peIdInStage, inL, B, show ¬((R n * C n + R n) * zmodWidth p + k <
      (R n * C n + R n) * zmodWidth p) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact StageSpec.eval_seq _ _ _ n x (by rw [outLen_pePostStage]; dsimp only [B] at hk ⊢; omega)
  have hpost_solv : (pePostStage p R C hR_poly hR_space hC_poly hC_space).eval n rk 0 =
      (peSolvStage R C hR_poly hR_space hC_poly hC_space).eval n rk 0 := by
    unfold pePostStage
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage, outLen_peColIsPivStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      outLen_peDfreeStage, show 0 < 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p +
        R n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      show 0 < 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage]
      omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage,
      show 0 < 1 + R n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk
      (by rw [outLen_peSolvStage, outLen_peErStage]; dsimp only; omega)]
    simp only [outLen_peSolvStage, Nat.zero_lt_one, ↓reduceIte]
  have hpost_er (k : ℕ) (hk : k < R n * R n * B) :
      (pePostStage p R C hR_poly hR_space hC_poly hC_space).eval n rk (1 + k) =
        (peErStage p R C hR_poly hR_space hC_poly hC_space).eval n rk k := by
    have hk' : k < R n * R n * zmodWidth p := hk
    unfold pePostStage
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage, outLen_peColIsPivStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      outLen_peDfreeStage, show 1 + k < 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p +
        R n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      show 1 + k < 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage]
      omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage,
      show 1 + k < 1 + R n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk
      (by rw [outLen_peSolvStage, outLen_peErStage]; dsimp only; omega)]
    simp only [outLen_peSolvStage, show ¬(1 + k < 1) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hpost_ec (k : ℕ) (hk : k < C n * R n * B) :
      (pePostStage p R C hR_poly hR_space hC_poly hC_space).eval n rk (1 + R n * R n * B + k) =
        (peEcStage p R C hR_poly hR_space hC_poly hC_space).eval n rk k := by
    have hk' : k < C n * R n * zmodWidth p := hk
    dsimp only [B]; unfold pePostStage
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage, outLen_peColIsPivStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      outLen_peDfreeStage, show 1 + R n * R n * zmodWidth p + k <
        1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p + R n * R n * zmodWidth p by omega,
      ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      show 1 + R n * R n * zmodWidth p + k <
        1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage]
      omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage,
      show ¬(1 + R n * R n * zmodWidth p + k < 1 + R n * R n * zmodWidth p) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have hpost_df (k : ℕ) (hk : k < R n * R n * B) :
      (pePostStage p R C hR_poly hR_space hC_poly hC_space).eval n rk
          (1 + R n * R n * B + C n * R n * B + k) =
        (peDfreeStage p R C hR_poly hR_space hC_poly hC_space).eval n rk k := by
    have hk' : k < R n * R n * zmodWidth p := hk
    dsimp only [B]; unfold pePostStage
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage, outLen_peColIsPivStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      outLen_peDfreeStage, show 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p + k <
        1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p + R n * R n * zmodWidth p by omega,
      ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      show ¬(1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p + k <
        1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have hpost_cp (k : ℕ) (hk : k < C n) :
      (pePostStage p R C hR_poly hR_space hC_poly hC_space).eval n rk
          (1 + R n * R n * B + C n * R n * B + R n * R n * B + k) =
        (peColIsPivStage R C hR_poly hR_space hC_poly hC_space).eval n rk k := by
    dsimp only [B]; unfold pePostStage
    rw [StageSpec.eval_par _ _ _ n rk (by
      simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
        outLen_peDfreeStage, outLen_peColIsPivStage]; omega)]
    simp only [StageSpec.outLen_par, outLen_peSolvStage, outLen_peErStage, outLen_peEcStage,
      outLen_peDfreeStage, show ¬(1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p +
        R n * R n * zmodWidth p + k < 1 + R n * R n * zmodWidth p + C n * R n * zmodWidth p +
        R n * R n * zmodWidth p) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Block 1: pass-through `(A, b)`.
    intro k hk
    have hk' : k < (R n * C n + R n) * zmodWidth p := hk
    dsimp only [y2]; unfold zmodPivotExtractStage
    rw [StageSpec.eval_par _ _ _ n x (by rw [outLen_peIdInStage]; dsimp only; omega)]
    simp only [outLen_peIdInStage, hk', ↓reduceIte]
    unfold peIdInStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hk']
    simp only [hk', ↓reduceIte]
  · -- Block 2: `isSolv`.
    rw [(cramerParticularSol_spec A b).1]
    change _ ↔ Ab.rank = A.rank
    have h0 := hy2_post 0 (by omega)
    rw [Nat.add_zero] at h0
    rw [h0, hpost_solv]
    unfold peSolvStage
    rw [StageSpec.eval_seq _ _ _ n rk (by rw [outLen_boolTreeStage]; dsimp only; omega),
      eval_boolTreeStage_and]
    have hbit (r : ℕ) (hr : r < R n + 1) :
        ((peSolvPrepStage R C hR_poly hR_space hC_poly hC_space).seq
          (boolEqStage.fanout (fun m ↦ R m + 1) (poly_add hR_poly (poly_const 1))
            (budget_natAdd hR_space (budget_const 1)))
          (by rw [StageSpec.inLen_fanout, inLen_boolEqStage, outLen_peSolvPrepStage])).eval
          n rk r = true ↔ (r ≤ Ab.rank ↔ r ≤ A.rank) := by
      rw [StageSpec.eval_seq _ _ _ n rk
        (by rw [StageSpec.outLen_fanout, outLen_boolEqStage]; dsimp only; omega)]
      have hfan : r = r * boolEqStage.outLen n + 0 := by rw [outLen_boolEqStage]; ring
      conv_lhs => arg 1; rw [hfan]
      rw [StageSpec.eval_fanout (fun m ↦ R m + 1) _ _ _ n _ hr
        (by rw [outLen_boolEqStage]; dsimp only; omega), eval_boolEqStage, beq_iff_eq]
      simp only [inLen_boolEqStage]
      unfold peSolvPrepStage
      rw [StageSpec.eval_rewireConst _ (fun m ↦ (R m + 1) * 2) _ _ _ _ _ _ _ n rk
          (by omega : r * 2 + 0 < (R n + 1) * 2),
        StageSpec.eval_rewireConst _ (fun m ↦ (R m + 1) * 2) _ _ _ _ _ _ _ n rk
          (by omega : r * 2 + 1 < (R n + 1) * 2)]
      have hlt0 : (R n + C n + 2) * (R n + C n + 2) + r < (R n + C n + 3) * (R n + C n + 2) :=
        pe_pair_lt (by omega) (by omega)
      have hlt1 : R n * (R n + C n + 2) + r < (R n + C n + 3) * (R n + C n + 2) :=
        pe_pair_lt (by omega) (by omega)
      simp only [pe_mul_add_div (by omega : 0 < 2), pe_mul_add_mod (by omega : 0 < 2),
        pe_mul_add_div (by omega : 1 < 2), pe_mul_add_mod (by omega : 1 < 2), ↓reduceIte,
        show (1 : ℕ) ≠ 0 by omega, hlt0, hlt1]
      rw [hrk_Ab r (by omega), hrk_A r (by omega)]
      simp [decide_eq_decide]
    have hAb_le : Ab.rank ≤ R n := Matrix.rank_le_height Ab
    have hA_le : A.rank ≤ R n := Matrix.rank_le_height A
    constructor
    · intro hall
      have h1 : Ab.rank ≤ A.rank :=
        ((hbit Ab.rank (by omega)).mp (hall Ab.rank (by omega))).mp le_rfl
      have h2 : A.rank ≤ Ab.rank :=
        ((hbit A.rank (by omega)).mp (hall A.rank (by omega))).mpr le_rfl
      omega
    · intro heq r hr
      exact (hbit r hr).mpr (by rw [heq])
  · -- Block 3: `ER`.
    intro a i t ht
    have hai : a.val * R n + i.val < R n * R n := pe_pair_lt a.isLt i.isLt
    have hloc : (a.val * R n + i.val) * B + t < R n * R n * B := pe_pair_lt hai ht
    rw [show offER + (a.val * R n + i.val) * B + t = inL + (1 + ((a.val * R n + i.val) * B + t)) by
      dsimp only [offER]; omega, hy2_post _ (by omega), hpost_er _ hloc]
    unfold peErStage
    rw [StageSpec.eval_seq _ _ _ n rk
      (by rw [StageSpec.outLen_fanout, outLen_boolToZModStage]; exact hloc)]
    have hfanB : (a.val * R n + i.val) * B + t =
        (a.val * R n + i.val) * (boolToZModStage p).outLen n + t := by rw [outLen_boolToZModStage]
    rw [hfanB, StageSpec.eval_fanout (fun m ↦ R m * R m) _ _ _ n _ hai
      (by rw [outLen_boolToZModStage]; exact ht), eval_boolToZModStage p n _ ht,
      inLen_boolToZModStage, Nat.mul_one, Nat.add_zero]
    rw [StageSpec.eval_seq _ _ _ n rk
      (by rw [StageSpec.outLen_fanout, outLen_boolPivotAtStage]; dsimp only; omega)]
    have hfanP : a.val * R n + i.val = (a.val * R n + i.val) * boolPivotAtStage.outLen n + 0 := by
      rw [outLen_boolPivotAtStage]; ring
    rw [hfanP, StageSpec.eval_fanout (fun m ↦ R m * R m) _ _ _ n _ hai
      (by rw [outLen_boolPivotAtStage]; dsimp only; omega), eval_boolPivotAtStage]
    simp only [inLen_boolPivotAtStage]
    unfold peErPrepStage
    rw [StageSpec.eval_rewireConst _ (fun m ↦ R m * R m * 3) _ _ _ _ _ _ _ n rk
        (pe_pair_lt hai (by omega : 0 < 3)),
      StageSpec.eval_rewireConst _ (fun m ↦ R m * R m * 3) _ _ _ _ _ _ _ n rk
        (pe_pair_lt hai (by omega : 1 < 3)),
      StageSpec.eval_rewireConst _ (fun m ↦ R m * R m * 3) _ _ _ _ _ _ _ n rk
        (pe_pair_lt hai (by omega : 2 < 3))]
    have hltA0 : i.val * (R n + C n + 2) + a.val < (R n + C n + 3) * (R n + C n + 2) :=
      pe_pair_lt (by omega) (by omega)
    have hltA1 : i.val * (R n + C n + 2) + (a.val + 1) < (R n + C n + 3) * (R n + C n + 2) :=
      pe_pair_lt (by omega) (by omega)
    have hltA2 : (i.val + 1) * (R n + C n + 2) + (a.val + 1) <
        (R n + C n + 3) * (R n + C n + 2) := pe_pair_lt (by omega) (by omega)
    simp only [show R n ≠ 0 by omega, ↓reduceIte,
      pe_mul_add_div (by omega : 0 < 3), pe_mul_add_mod (by omega : 0 < 3),
      pe_mul_add_div (by omega : 1 < 3), pe_mul_add_mod (by omega : 1 < 3),
      pe_mul_add_div (by omega : 2 < 3), pe_mul_add_mod (by omega : 2 < 3),
      pe_mul_add_div i.isLt, pe_mul_add_mod i.isLt,
      show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
      hltA0, hltA1, hltA2]
    rw [hrk_row i.val a.val (by omega) (by omega),
      hrk_row i.val (a.val + 1) (by omega) (by omega),
      hrk_row (i.val + 1) (a.val + 1) (by omega) (by omega)]
    have hbool_iff :
        (decide (a.val ≤ (maskRows A i.val).rank) &&
          !decide (a.val + 1 ≤ (maskRows A i.val).rank) &&
          decide (a.val + 1 ≤ (maskRows A (i.val + 1)).rank)) = true ↔
        ∃ ha : a.val < A.rank, (eR ⟨a.val, ha⟩).val = i := by
      have hrp := rowPivotAt_iff A i a
      dsimp only at hrp
      rw [← hrp]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      omega
    congr 1
    by_cases hcond : ∃ ha : a.val < A.rank, (eR ⟨a.val, ha⟩).val = i
    · rcases hcond with ⟨ha, he⟩
      rw [hbool_iff.mpr ⟨ha, he⟩]; simp [ER, ha, he]
    · rw [Bool.eq_false_iff.mpr fun h ↦ hcond (hbool_iff.mp h)]
      simp only [Bool.false_eq_true, ↓reduceIte, ER]
      split_ifs with ha he
      · exact absurd ⟨ha, he⟩ hcond
      · rfl
      · rfl
  · -- Block 4: `EC`.
    intro j a t ht
    have hja : j.val * R n + a.val < C n * R n := pe_pair_lt j.isLt a.isLt
    have hloc : (j.val * R n + a.val) * B + t < C n * R n * B := pe_pair_lt hja ht
    rw [show offEC + (j.val * R n + a.val) * B + t =
      inL + (1 + R n * R n * B + ((j.val * R n + a.val) * B + t)) by
        dsimp only [offEC, offER]; omega, hy2_post _ (by omega), hpost_ec _ hloc]
    unfold peEcStage
    rw [StageSpec.eval_seq _ _ _ n rk
      (by rw [StageSpec.outLen_fanout, outLen_boolToZModStage]; exact hloc)]
    have hfanB : (j.val * R n + a.val) * B + t =
        (j.val * R n + a.val) * (boolToZModStage p).outLen n + t := by rw [outLen_boolToZModStage]
    rw [hfanB, StageSpec.eval_fanout (fun m ↦ C m * R m) _ _ _ n _ hja
      (by rw [outLen_boolToZModStage]; exact ht), eval_boolToZModStage p n _ ht,
      inLen_boolToZModStage, Nat.mul_one, Nat.add_zero]
    congr 1
    by_cases hcond : ∃ ha : a.val < A.rank, (eC ⟨a.val, ha⟩).val = j
    · rcases hcond with ⟨ha, he⟩
      rw [(hcolPiv_bit j a).mpr ⟨ha, he⟩]; simp [EC, ha, he]
    · rw [Bool.eq_false_iff.mpr fun h ↦ hcond ((hcolPiv_bit j a).mp h)]
      simp only [Bool.false_eq_true, ↓reduceIte, EC]
      split_ifs with ha he
      · exact absurd ⟨ha, he⟩ hcond
      · rfl
      · rfl
  · -- Block 5: `Dfree`.
    intro a c t ht
    have hac : a.val * R n + c.val < R n * R n := pe_pair_lt a.isLt c.isLt
    have hloc : (a.val * R n + c.val) * B + t < R n * R n * B := pe_pair_lt hac ht
    rw [show offDf + (a.val * R n + c.val) * B + t =
      inL + (1 + R n * R n * B + C n * R n * B + ((a.val * R n + c.val) * B + t)) by
        dsimp only [offDf, offEC, offER]; omega, hy2_post _ (by omega), hpost_df _ hloc]
    unfold peDfreeStage
    rw [StageSpec.eval_seq _ _ _ n rk
      (by rw [StageSpec.outLen_fanout, outLen_boolToZModStage]; exact hloc)]
    have hfanB : (a.val * R n + c.val) * B + t =
        (a.val * R n + c.val) * (boolToZModStage p).outLen n + t := by rw [outLen_boolToZModStage]
    rw [hfanB, StageSpec.eval_fanout (fun m ↦ R m * R m) _ _ _ n _ hac
      (by rw [outLen_boolToZModStage]; exact ht), eval_boolToZModStage p n _ ht,
      inLen_boolToZModStage, Nat.mul_one, Nat.add_zero]
    rw [StageSpec.eval_seq _ _ _ n rk
      (by rw [StageSpec.outLen_fanout, outLen_boolNotStage]; dsimp only; omega)]
    have hfanN : a.val * R n + c.val = (a.val * R n + c.val) * boolNotStage.outLen n + 0 := by
      rw [outLen_boolNotStage]; ring
    rw [hfanN, StageSpec.eval_fanout (fun m ↦ R m * R m) _ _ _ n _ hac
      (by rw [outLen_boolNotStage]; dsimp only; omega), eval_boolNotStage, inLen_boolNotStage,
      Nat.mul_one, Nat.add_zero]
    unfold peDfreePrepStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n rk hac]
    simp only [show R n ≠ 0 by omega, ↓reduceIte, pe_mul_add_div c.isLt, pe_mul_add_mod c.isLt]
    congr 1
    by_cases heq : a = c
    · subst heq
      have hlt_rk : R n * (R n + C n + 2) + (a.val + 1) < (R n + C n + 3) * (R n + C n + 2) :=
        pe_pair_lt (by omega) (by omega)
      simp only [↓reduceIte, hlt_rk]
      rw [hrk_A (a.val + 1) (by omega)]
      dsimp only [Dfree]
      by_cases hle : A.rank ≤ a.val
      · simp [hle, show ¬(a.val + 1 ≤ A.rank) by omega]
      · simp [hle, show a.val + 1 ≤ A.rank by omega]
    · have hne : a.val ≠ c.val := fun h ↦ heq (Fin.ext h)
      simp only [hne, ↓reduceIte, show ¬((R n + C n + 3) * (R n + C n + 2) + 1 <
        (R n + C n + 3) * (R n + C n + 2)) by omega, decide_true, Bool.not_true]
      simp [Dfree, heq]
  · -- Block 6: `colIsPivot`.
    intro j
    rw [show offCP + j.val =
      inL + (1 + R n * R n * B + C n * R n * B + R n * R n * B + j.val) by
        dsimp only [offCP, offDf, offEC, offER]; omega, hy2_post _ (by omega), hpost_cp _ j.isLt]
    unfold peColIsPivStage
    rw [StageSpec.eval_seq _ _ _ n rk
      (by rw [StageSpec.outLen_fanout, outLen_boolTreeStage]; dsimp only; omega)]
    have hfanO : j.val = j.val * (boolTreeStage true R hR_poly hR_space).outLen n + 0 := by
      rw [outLen_boolTreeStage]; ring
    conv_lhs => arg 1; rw [hfanO]
    rw [StageSpec.eval_fanout C _ _ _ n _ j.isLt (by rw [outLen_boolTreeStage]; dsimp only; omega),
      eval_boolTreeStage_or, inLen_boolTreeStage]
    constructor
    · rintro ⟨a, ha, hbit⟩
      obtain ⟨hA', he⟩ := (hcolPiv_bit j ⟨a, ha⟩).mp hbit
      exact he ▸ (eC ⟨a, hA'⟩).2
    · intro hj
      set k := eC.symm ⟨j, hj⟩
      have hkR : k.val < R n := by have := Matrix.rank_le_height A; omega
      refine ⟨k.val, hkR, (hcolPiv_bit j ⟨k.val, hkR⟩).mpr ⟨k.isLt, ?_⟩⟩
      exact congrArg Subtype.val (eC.apply_symm_apply ⟨j, hj⟩)

end PivotExtractNC2

end Papers.arxiv_0909_5313
