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
public import Papers.arxiv_0909_5313.ZModPowLinearNC2

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous Prime-Power Linear Solvability and Abelian `G ^ n` Membership in `NC^2`

This module combines `zmodPowSolvableStage` across all primes `p ≤ b` into a single `NC^2`
`StageSpec` (`primePowAllSolvableStage`) and proves Lemma `corollary_gp_membership`
(`Arvind.tex:380-384`), together with the algebraic linear-system equivalence
`mem_subgroupOfGens_iff_primePow_linear` reused by `AbelianRPP`.

## Main definitions
* `zmodPowSolvableStagePos`, `primePowSysWidth`, `primePowListSolvableStage`,
  `primePowAllSolvableStage`: simultaneous `NC^2` solvability over `ZMod (p ^ Nat.log p b)` for
  all primes `p ≤ b`.
* `abelianGroupEmbed`: canonical prime-power linear coordinates for any fixed finite Abelian
  group `G`.

## Main results
* `eval_primePowAllSolvableStage`, `depth_primePowAllSolvableStage_le`: exact semantics and
  `O((log₂ n + 1)^2)` depth bound for `primePowAllSolvableStage`.
* `computableInLogSpace_of_fintype`: any function on a fixed finite type is `ComputableInLogSpace`.
* `mem_subgroupOfGens_iff_primePow_linear`: membership in `subgroupOfGens G n gens` is equivalent
  to simultaneous solvability of the embedded linear systems over `ZMod (p ^ Nat.log p |G|)`.
* `corollary_gp_membership`: Lemma `corollary_gp_membership` (`Arvind.tex:380-384`).
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix

/-! ### Simultaneous Prime-Power Linear-System Solvability Stage -/

section PrimePowAllSolvable

/-- Positive-exponent wrapper around `zmodPowSolvableStage` for `ZMod (p ^ E)` (`1 ≤ E`). -/
def zmodPowSolvableStagePos (p E : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  zmodPowSolvableStage p (E - 1) R C hR_poly hR_space hC_poly hC_space

theorem inLen_zmodPowSolvableStagePos (p E : ℕ) (hE : 1 ≤ E) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPowSolvableStagePos p E R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth (p ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E ≠ 0)
  exact inLen_zmodPowSolvableStage p e R C hR_poly hR_space hC_poly hC_space

theorem outLen_zmodPowSolvableStagePos (p E : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPowSolvableStagePos p E R C hR_poly hR_space hC_poly hC_space).outLen = fun _ ↦ 1 :=
  outLen_zmodPowSolvableStage p (E - 1) R C hR_poly hR_space hC_poly hC_space

theorem depth_zmodPowSolvableStagePos_le (p E : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ K : ℕ, ∀ n,
      (zmodPowSolvableStagePos p E R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
        K * (Nat.log 2 n + 1) ^ 2 :=
  depth_zmodPowSolvableStage_le p (E - 1) R C hR_poly hR_space hC_poly hC_space

theorem eval_zmodPowSolvableStagePos {p E : ℕ} [Fact p.Prime] (hE : 1 ≤ E) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ E))) (b : Fin (R n) → ZMod (p ^ E))
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth (p ^ E) →
      x ((i.val * C n + j.val) * zmodWidth (p ^ E) + t) = zmodToBits (p ^ E) (A i j) t)
    (hb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth (p ^ E) →
      x ((R n * C n + i.val) * zmodWidth (p ^ E) + t) = zmodToBits (p ^ E) (b i) t) :
    (zmodPowSolvableStagePos p E R C hR_poly hR_space hC_poly hC_space).eval n x 0 = true ↔
      ∃ v : Fin (C n) → ZMod (p ^ E), A *ᵥ v = b := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : E ≠ 0)
  exact eval_zmodPowSolvableStage e R C hR_poly hR_space hC_poly hC_space n x A b hA hb

/-- Sum of `zmodWidth (p ^ Nat.log p b)` over a list of primes `L`. -/
def primePowWidthSum (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: tl => zmodWidth (p ^ Nat.log p b) + primePowWidthSum b tl

/-- Total input bit-width for concatenated `(A_p, b_p)` systems across primes `p ∈ L`. -/
def primePowSysWidth (b : ℕ) (R C : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: tl, n => (R n * C n + R n) * zmodWidth (p ^ Nat.log p b) + primePowSysWidth b R C tl n

theorem primePowSysWidth_eq_mul (b : ℕ) (R C : ℕ → ℕ) (L : List ℕ) (n : ℕ) :
    primePowSysWidth b R C L n = (R n * C n + R n) * primePowWidthSum b L := by
  induction L with
  | nil => simp [primePowSysWidth, primePowWidthSum]
  | cons p tl ih =>
    simp only [primePowSysWidth, primePowWidthSum, ih, mul_add]

theorem poly_primePowSysWidth (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d) (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (L : List ℕ) : ∃ d, ∀ n, primePowSysWidth b R C L n ≤ (n + 2) ^ d := by
  have h := poly_mul (poly_add (poly_mul hR_poly hC_poly) hR_poly)
    (poly_const (primePowWidthSum b L))
  simpa only [← primePowSysWidth_eq_mul] using h

theorem budget_primePowSysWidth (b : ℕ) (R C : ℕ → ℕ)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length)
    (L : List ℕ) :
    ComputableInSpace (primePowSysWidth b R C L) encNat encNat fun n ↦ (encNat n).length := by
  have h := budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
    (budget_const (primePowWidthSum b L))
  exact h.of_enc_eq fun n ↦ congrArg encNat (primePowSysWidth_eq_mul b R C L n)

/-- Predicate asserting that `x` encodes the concatenated linear systems `(A p, rhs p)` for every
prime `p ∈ L` starting at offset `off`. -/
def EncodesPrimePowList (b : ℕ) {R C : ℕ}
    (A : ∀ p : ℕ, Matrix (Fin R) (Fin C) (ZMod (p ^ Nat.log p b)))
    (rhs : ∀ p : ℕ, Fin R → ZMod (p ^ Nat.log p b))
    (x : ℕ → Bool) : List ℕ → ℕ → Prop
  | [], _ => True
  | p :: tl, off =>
    (∀ (i : Fin R) (j : Fin C) (t : ℕ), t < zmodWidth (p ^ Nat.log p b) →
      x (off + ((i.val * C + j.val) * zmodWidth (p ^ Nat.log p b) + t)) =
        zmodToBits (p ^ Nat.log p b) (A p i j) t) ∧
    (∀ (i : Fin R) (t : ℕ), t < zmodWidth (p ^ Nat.log p b) →
      x (off + ((R * C + i.val) * zmodWidth (p ^ Nat.log p b) + t)) =
        zmodToBits (p ^ Nat.log p b) (rhs p i) t) ∧
    EncodesPrimePowList b A rhs x tl (off + (R * C + R) * zmodWidth (p ^ Nat.log p b))

/-- Recursive `StageSpec` deciding simultaneous solvability across a list `L` of primes `p ≤ b`. -/
private def primePowListCore (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) :
    ∀ (L : List ℕ), (∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b) →
      { S : StageSpec // S.inLen = primePowSysWidth b R C L ∧ S.outLen = fun _ ↦ 1 }
  | [], _ =>
    ⟨StageSpec.constBits (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ true)
      (poly_const 0) (poly_const 1) (budget_const 0) (budget_const 1)
      (ComputableInSpace.const (encIn := encPair encNat encNat) true),
      StageSpec.inLen_constBits .., StageSpec.outLen_constBits ..⟩
  | p :: tl, hL =>
    let hE : 1 ≤ Nat.log p b := (hL p List.mem_cons_self).2
    let sub := primePowListCore b R C hR_poly hR_space hC_poly hC_space tl
      (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    let headW : ℕ → ℕ := fun n ↦ (R n * C n + R n) * zmodWidth (p ^ Nat.log p b)
    let tailW : ℕ → ℕ := primePowSysWidth b R C tl
    let totW : ℕ → ℕ := primePowSysWidth b R C (p :: tl)
    have hHead_poly : ∃ d, ∀ n, headW n ≤ (n + 2) ^ d :=
      poly_mul (poly_add (poly_mul hR_poly hC_poly) hR_poly)
        (poly_const (zmodWidth (p ^ Nat.log p b)))
    have hHead_space : ComputableInSpace headW encNat encNat fun n ↦ (encNat n).length :=
      budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
        (budget_const (zmodWidth (p ^ Nat.log p b)))
    have hTail_poly := poly_primePowSysWidth b R C hR_poly hC_poly tl
    have hTail_space := budget_primePowSysWidth b R C hR_space hC_space tl
    have hTot_poly := poly_primePowSysWidth b R C hR_poly hC_poly (p :: tl)
    have hTot_space := budget_primePowSysWidth b R C hR_space hC_space (p :: tl)
    let sliceHead := StageSpec.rewireConst totW headW (fun q ↦ q.2)
      (fun n j hj ↦ by dsimp only [totW, primePowSysWidth, headW] at hj ⊢; omega)
      hTot_poly hHead_poly hTot_space hHead_space (ComputableInSpace.snd encNat encNat)
    let sliceTail := StageSpec.rewireConst totW tailW (fun q ↦ headW q.1 + q.2)
      (fun n j hj ↦ by dsimp only [totW, primePowSysWidth, headW, tailW] at hj ⊢; omega)
      hTot_poly hTail_poly hTot_space hTail_space
      (budget_natAdd (budget_comp_linear hHead_space (ComputableInSpace.fst encNat encNat))
        (ComputableInSpace.snd encNat encNat))
    let headSolve := sliceHead.seq
      (zmodPowSolvableStagePos p (Nat.log p b) R C hR_poly hR_space hC_poly hC_space) (by
        rw [inLen_zmodPowSolvableStagePos p (Nat.log p b) hE, StageSpec.outLen_rewireConst])
    let tailSolve := sliceTail.seq sub.1 (by
      rw [sub.2.1, StageSpec.outLen_rewireConst])
    let both := headSolve.par tailSolve (by
      dsimp only [headSolve, tailSolve, sliceHead, sliceTail]
      rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_rewireConst,
        StageSpec.inLen_rewireConst])
    ⟨both.seq boolAndStage (by
      dsimp only [both, headSolve, tailSolve]
      rw [inLen_boolAndStage, StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_seq,
        outLen_zmodPowSolvableStagePos, sub.2.2]
      rfl),
      by
        rw [StageSpec.inLen_seq]
        dsimp only [both, headSolve, sliceHead]
        rw [StageSpec.inLen_par, StageSpec.inLen_seq, StageSpec.inLen_rewireConst],
      by rw [StageSpec.outLen_seq, outLen_boolAndStage]⟩

/-- Simultaneous `NC^2` `StageSpec` deciding solvability across all primes `p ∈ L`. -/
def primePowListSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length)
    (L : List ℕ) (hL : ∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b) : StageSpec :=
  (primePowListCore b R C hR_poly hR_space hC_poly hC_space L hL).1

theorem inLen_primePowListSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (L : List ℕ) (hL) :
    (primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space L hL).inLen =
      primePowSysWidth b R C L :=
  (primePowListCore b R C hR_poly hR_space hC_poly hC_space L hL).2.1

theorem outLen_primePowListSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (L : List ℕ) (hL) :
    (primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space L hL).outLen = fun _ ↦ 1 :=
  (primePowListCore b R C hR_poly hR_space hC_poly hC_space L hL).2.2

theorem depth_primePowListSolvableStage_le (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∀ (L : List ℕ) (hL : ∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b),
      ∃ K : ℕ, ∀ n,
        (primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space L hL).depthBound n ≤
          K * (Nat.log 2 n + 1) ^ 2
  | [], _ =>
    ⟨1, fun n ↦ by
      unfold primePowListSolvableStage primePowListCore
      rw [StageSpec.depthBound_constBits, Nat.one_mul]
      exact Nat.one_le_pow _ _ (by omega)⟩
  | p :: tl, hL => by
    obtain ⟨K1, hK1⟩ := depth_zmodPowSolvableStagePos_le p (Nat.log p b) R C
      hR_poly hR_space hC_poly hC_space
    obtain ⟨K2, hK2⟩ := depth_primePowListSolvableStage_le b R C hR_poly hR_space hC_poly hC_space
      tl (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))
    obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
    refine ⟨max (1 + K1) (1 + K2) + Cand, fun n ↦ ?_⟩
    unfold primePowListSolvableStage primePowListCore
    dsimp only
    rw [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_seq,
      StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_rewireConst,
      hCand n]
    have h1 := hK1 n
    have h2 : (primePowListCore b R C hR_poly hR_space hC_poly hC_space tl _).1.depthBound n ≤
        K2 * (Nat.log 2 n + 1) ^ 2 := hK2 n
    have hsq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hle1 : 1 + (zmodPowSolvableStagePos p (Nat.log p b) R C
        hR_poly hR_space hC_poly hC_space).depthBound n ≤
        max (1 + K1) (1 + K2) * (Nat.log 2 n + 1) ^ 2 := by
      have hm : 1 + K1 ≤ max (1 + K1) (1 + K2) := le_max_left _ _
      calc 1 + (zmodPowSolvableStagePos p (Nat.log p b) R C
              hR_poly hR_space hC_poly hC_space).depthBound n
          ≤ 1 * (Nat.log 2 n + 1) ^ 2 + K1 * (Nat.log 2 n + 1) ^ 2 := by omega
        _ = (1 + K1) * (Nat.log 2 n + 1) ^ 2 := (Nat.add_mul _ _ _).symm
        _ ≤ max (1 + K1) (1 + K2) * (Nat.log 2 n + 1) ^ 2 := Nat.mul_le_mul_right _ hm
    have hle2 : 1 + (primePowListCore b R C hR_poly hR_space hC_poly hC_space tl
        (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))).1.depthBound n ≤
        max (1 + K1) (1 + K2) * (Nat.log 2 n + 1) ^ 2 := by
      have hm : 1 + K2 ≤ max (1 + K1) (1 + K2) := le_max_right _ _
      calc 1 + (primePowListCore b R C hR_poly hR_space hC_poly hC_space tl
              (fun q hq ↦ hL q (List.mem_cons_of_mem p hq))).1.depthBound n
          ≤ 1 * (Nat.log 2 n + 1) ^ 2 + K2 * (Nat.log 2 n + 1) ^ 2 := by omega
        _ = (1 + K2) * (Nat.log 2 n + 1) ^ 2 := (Nat.add_mul _ _ _).symm
        _ ≤ max (1 + K1) (1 + K2) * (Nat.log 2 n + 1) ^ 2 := Nat.mul_le_mul_right _ hm
    have hmax := max_le hle1 hle2
    have hCand' : Cand ≤ Cand * (Nat.log 2 n + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_mul]
    exact Nat.add_le_add hmax hCand'

theorem eval_primePowListSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ)
    (A : ∀ p : ℕ, Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ Nat.log p b)))
    (rhs : ∀ p : ℕ, Fin (R n) → ZMod (p ^ Nat.log p b)) :
    ∀ (L : List ℕ) (hL : ∀ p ∈ L, p.Prime ∧ 1 ≤ Nat.log p b) (x : ℕ → Bool),
      EncodesPrimePowList b A rhs x L 0 →
      ((primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space L hL).eval n x 0 = true ↔
        ∀ p ∈ L, ∃ v : Fin (C n) → ZMod (p ^ Nat.log p b), A p *ᵥ v = rhs p)
  | [], _, x, _ => by
    unfold primePowListSolvableStage primePowListCore
    rw [StageSpec.eval_constBits _ _ _ _ _ _ _ _ n x (by omega)]
    simp
  | p :: tl, hL, x, ⟨hAp, hbp, htl⟩ => by
    have : Fact p.Prime := ⟨(hL p List.mem_cons_self).1⟩
    have hE : 1 ≤ Nat.log p b := (hL p List.mem_cons_self).2
    unfold primePowListSolvableStage primePowListCore
    dsimp only
    rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one),
      eval_boolAndStage, Bool.and_eq_true]
    rw [StageSpec.eval_par _ _ _ n x (by
        rw [StageSpec.outLen_seq, outLen_zmodPowSolvableStagePos]; dsimp only; omega),
      StageSpec.eval_par _ _ _ n x (by
        rw [StageSpec.outLen_seq, StageSpec.outLen_seq, outLen_zmodPowSolvableStagePos,
          (primePowListCore b R C hR_poly hR_space hC_poly hC_space tl _).2.2]; dsimp only; omega)]
    simp only [StageSpec.outLen_seq, outLen_zmodPowSolvableStagePos, Nat.zero_lt_one,
      lt_self_iff_false, ↓reduceIte, Nat.sub_self]
    refine (and_congr (c := ∃ v : Fin (C n) → ZMod (p ^ Nat.log p b), A p *ᵥ v = rhs p)
      (d := ∀ q ∈ tl, ∃ v : Fin (C n) → ZMod (q ^ Nat.log q b), A q *ᵥ v = rhs q) ?_ ?_).trans
      (by simp)
    · rw [StageSpec.eval_seq _ _ _ n x
        (by rw [outLen_zmodPowSolvableStagePos]; exact Nat.zero_lt_one)]
      refine eval_zmodPowSolvableStagePos hE R C hR_poly hR_space hC_poly hC_space n _ (A p)
        (rhs p) (fun i j t ht ↦ ?_) (fun i t ht ↦ ?_)
      · have hlt : (i.val * C n + j.val) * zmodWidth (p ^ Nat.log p b) + t <
            (R n * C n + R n) * zmodWidth (p ^ Nat.log p b) := by
          have hij : i.val * C n + j.val < R n * C n := by
            have h1 : (i.val + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ i.isLt
            rw [Nat.succ_mul] at h1; omega
          have h2 : (i.val * C n + j.val + 1) * zmodWidth (p ^ Nat.log p b) ≤
              (R n * C n + R n) * zmodWidth (p ^ Nat.log p b) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2; omega
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hlt]
        have hltTot : (i.val * C n + j.val) * zmodWidth (p ^ Nat.log p b) + t <
            primePowSysWidth b R C (p :: tl) n := by
          dsimp only [primePowSysWidth]; omega
        simp only [hltTot, ↓reduceIte]
        simpa using hAp i j t ht
      · have hlt : (R n * C n + i.val) * zmodWidth (p ^ Nat.log p b) + t <
            (R n * C n + R n) * zmodWidth (p ^ Nat.log p b) := by
          have h2 : (R n * C n + i.val + 1) * zmodWidth (p ^ Nat.log p b) ≤
              (R n * C n + R n) * zmodWidth (p ^ Nat.log p b) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h2; omega
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hlt]
        have hltTot : (R n * C n + i.val) * zmodWidth (p ^ Nat.log p b) + t <
            primePowSysWidth b R C (p :: tl) n := by
          dsimp only [primePowSysWidth]; omega
        simp only [hltTot, ↓reduceIte]
        simpa using hbp i t ht
    · rw [StageSpec.eval_seq _ _ _ n x (by
        rw [(primePowListCore b R C hR_poly hR_space hC_poly hC_space tl _).2.2]
        exact Nat.zero_lt_one)]
      refine eval_primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space n A rhs tl
        (fun q hq ↦ hL q (List.mem_cons_of_mem p hq)) _ ?_
      have hshift :
          ∀ (L' : List ℕ) (off : ℕ),
            EncodesPrimePowList b A rhs x L' off →
            EncodesPrimePowList b A rhs (fun k ↦ x (off + k)) L' 0 := by
        intro L'
        induction L' with
        | nil => intro _ _; trivial
        | cons q rest ih =>
          intro off ⟨hAq, hbq, hrest⟩
          refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
          · simpa [Nat.zero_add] using hAq i j t ht
          · simpa [Nat.zero_add] using hbq i t ht
          · have hsub := ih (off + (R n * C n + R n) * zmodWidth (q ^ Nat.log q b)) hrest
            have hshift2 : ∀ (M : List ℕ) (o₁ o₂ : ℕ) (y : ℕ → Bool),
                EncodesPrimePowList b A rhs (fun k ↦ y (o₁ + k)) M o₂ →
                EncodesPrimePowList b A rhs y M (o₁ + o₂) := by
              intro M
              induction M with
              | nil => intro _ _ _ _; trivial
              | cons r ms ihm =>
                intro o₁ o₂ y ⟨h1, h2, h3⟩
                refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
                · simpa [Nat.add_assoc] using h1 i j t ht
                · simpa [Nat.add_assoc] using h2 i t ht
                · simpa [Nat.add_assoc] using ihm o₁ _ y h3
            simpa [Nat.zero_add] using hshift2 rest _ 0 (fun k ↦ x (off + k)) (by
              have : (fun k ↦ x (off + ((R n * C n + R n) * zmodWidth (q ^ Nat.log q b) + k))) =
                  (fun k ↦ x (off + (R n * C n + R n) * zmodWidth (q ^ Nat.log q b) + k)) := by
                funext k; congr 1; omega
              rw [this]; exact hsub)
      have hsub := hshift tl (0 + (R n * C n + R n) * zmodWidth (p ^ Nat.log p b)) htl
      have hcongr : ∀ (M : List ℕ) (o : ℕ) (y₁ y₂ : ℕ → Bool),
          (∀ k < primePowSysWidth b R C M n, y₁ (o + k) = y₂ (o + k)) →
          EncodesPrimePowList b A rhs y₁ M o →
          EncodesPrimePowList b A rhs y₂ M o := by
        intro M
        induction M with
        | nil => intro _ _ _ _ _; trivial
        | cons r ms ihm =>
          intro o y₁ y₂ heq ⟨h1, h2, h3⟩
          refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
          · have hk : (i.val * C n + j.val) * zmodWidth (r ^ Nat.log r b) + t <
                primePowSysWidth b R C (r :: ms) n := by
              have hij : i.val * C n + j.val < R n * C n := by
                have hle : (i.val + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ i.isLt
                rw [Nat.succ_mul] at hle; omega
              have hle2 : (i.val * C n + j.val + 1) * zmodWidth (r ^ Nat.log r b) ≤
                  (R n * C n + R n) * zmodWidth (r ^ Nat.log r b) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at hle2
              dsimp only [primePowSysWidth]; omega
            rw [← heq _ hk]; exact h1 i j t ht
          · have hk : (R n * C n + i.val) * zmodWidth (r ^ Nat.log r b) + t <
                primePowSysWidth b R C (r :: ms) n := by
              have hle2 : (R n * C n + i.val + 1) * zmodWidth (r ^ Nat.log r b) ≤
                  (R n * C n + R n) * zmodWidth (r ^ Nat.log r b) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.succ_mul] at hle2
              dsimp only [primePowSysWidth]; omega
            rw [← heq _ hk]; exact h2 i t ht
          · refine ihm (o + (R n * C n + R n) * zmodWidth (r ^ Nat.log r b)) y₁ y₂ ?_ h3
            intro k hk
            have hk' : (R n * C n + R n) * zmodWidth (r ^ Nat.log r b) + k <
                primePowSysWidth b R C (r :: ms) n := by
              dsimp only [primePowSysWidth]; omega
            simpa [Nat.add_assoc] using heq _ hk'
      refine hcongr tl 0 _ _ (fun k hk ↦ ?_) hsub
      simp only [Nat.zero_add]
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hk]
      have hltTot : (R n * C n + R n) * zmodWidth (p ^ Nat.log p b) + k <
          primePowSysWidth b R C (p :: tl) n := by
        dsimp only [primePowSysWidth]; omega
      simp only [hltTot, ↓reduceIte]

/-- Simultaneous `NC^2` `StageSpec` deciding solvability across all primes `p ∈ primesLe b`. -/
def primePowAllSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space (primesLe b)
    fun _ hp ↦ ⟨(mem_primesLe_iff.mp hp).2, log_pos_of_mem_primesLe hp⟩

theorem inLen_primePowAllSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space).inLen =
      primePowSysWidth b R C (primesLe b) :=
  inLen_primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space (primesLe b) _

theorem outLen_primePowAllSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space).outLen = fun _ ↦ 1 :=
  outLen_primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space (primesLe b) _

theorem depth_primePowAllSolvableStage_le (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ K : ℕ, ∀ n,
      (primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
        K * (Nat.log 2 n + 1) ^ 2 :=
  depth_primePowListSolvableStage_le b R C hR_poly hR_space hC_poly hC_space (primesLe b) _

theorem eval_primePowAllSolvableStage (b : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ)
    (A : ∀ p : ℕ, Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ Nat.log p b)))
    (rhs : ∀ p : ℕ, Fin (R n) → ZMod (p ^ Nat.log p b))
    (x : ℕ → Bool) (hx : EncodesPrimePowList b A rhs x (primesLe b) 0) :
    (primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space).eval n x 0 = true ↔
      ∀ p ∈ primesLe b, ∃ v : Fin (C n) → ZMod (p ^ Nat.log p b), A p *ᵥ v = rhs p :=
  eval_primePowListSolvableStage b R C hR_poly hR_space hC_poly hC_space n A rhs (primesLe b) _ x hx

end PrimePowAllSolvable

/-! ### LogSpace Finite-Domain Lookup and Abelian `G ^ n` Membership -/

section AbelianGroupMem

/-- Testing equality of a bit word against a fixed constant bit word in logarithmic space. -/
theorem computableInLogSpace_eq_const_word :
    ∀ w : List Bool,
      ComputableInLogSpace (fun u : List Bool ↦ decide (u = w)) encBits encBool
  | [] =>
    (ComputableInLogSpace.of_isEmpty (encIn := encBits) (f := fun u : List Bool ↦ decide (u = []))
      fun u ↦ by cases u <;> rfl)
  | b :: tl => by
    have hne : ComputableInLogSpace (fun u : List Bool ↦ !u.isEmpty) encBits encBool :=
      ComputableInLogSpace.bool_not
        (ComputableInLogSpace.of_isEmpty (encIn := encBits) (f := List.isEmpty) fun _ ↦ rfl)
    have hhd : ComputableInLogSpace (fun u : List Bool ↦ decide (u.headD false = b))
        encBits encBool := by
      cases b
      · exact (ComputableInLogSpace.bool_not (ComputableInLogSpace.bitsHeadD false)).congr_fun
          fun u ↦ by cases u.headD false <;> rfl
      · exact (ComputableInLogSpace.bitsHeadD false).congr_fun
          fun u ↦ by cases u.headD false <;> rfl
    have htl : ComputableInLogSpace (fun u : List Bool ↦ decide (u.tail = tl)) encBits encBool :=
      (computableInLogSpace_eq_const_word tl).comp
        (ComputableInLogSpace.of_tail (encIn := encBits) (encOut := encBits) (f := List.tail)
          fun _ ↦ rfl)
    exact (ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and hne hhd) htl).congr_fun
      fun u ↦ by
        cases u with
        | nil => simp
        | cons c rest =>
          simp only [List.isEmpty_cons, Bool.not_false, List.headD_cons, Bool.true_and,
            List.tail_cons, List.cons.injEq]
          by_cases h : rest = tl <;> cases c <;> cases b <;> simp [h]

/-- Every function out of a fixed finite type `α` into a nonempty type `β` is
`ComputableInLogSpace` under any encodings. -/
theorem computableInLogSpace_of_fintype {α β : Type} [Finite α] [Nonempty β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (f : α → β) :
    ComputableInLogSpace f encA encB := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have haux : ∀ (l : List α) (d : β),
      ComputableInLogSpace (fun a : α ↦ if a ∈ l then f a else d) encA encB := by
    intro l d
    induction l with
    | nil =>
      simpa using (ComputableInLogSpace.const d : ComputableInLogSpace (fun _ : α ↦ d) encA encB)
    | cons x tl ih =>
      have heq : ComputableInLogSpace (fun a : α ↦ decide (a = x)) encA encBool :=
        ((computableInLogSpace_eq_const_word (encA x)).comp
          (ComputableInLogSpace.of_eq (f := encA) (encIn := encA) (encMid := encBits)
            fun _ ↦ rfl)).congr_fun fun a ↦ by simp [encA.injective.eq_iff]
      refine (ComputableInLogSpace.ite heq
        (ComputableInLogSpace.const (f x)) ih).congr_fun fun a ↦ ?_
      by_cases hax : a = x
      · subst hax; simp
      · simp [hax]
  exact (haux (Finset.univ : Finset α).toList (Classical.arbitrary β)).congr_fun fun a ↦ by
    simp [Finset.mem_toList]

/-- Canonical prime-power embedding of a fixed finite Abelian group `G` into
`∀ p, Fin |G| → Multiplicative (ZMod (p ^ Nat.log p |G|))`. -/
noncomputable def abelianGroupEmbedHom (G : Type) [CommGroup G] [Fintype G] :
    ∀ p : ℕ, G →* (Fin (Fintype.card G) → Multiplicative (ZMod (p ^ Nat.log p (Fintype.card G)))) :=
  Classical.choose (exists_primePower_embed (Fintype.card G) G (by rw [Nat.card_eq_fintype_card]))

theorem abelianGroupEmbedHom_inj (G : Type) [CommGroup G] [Fintype G] (g₁ g₂ : G)
    (hEq : ∀ p ∈ primesLe (Fintype.card G),
      abelianGroupEmbedHom G p g₁ = abelianGroupEmbedHom G p g₂) : g₁ = g₂ :=
  Classical.choose_spec
    (exists_primePower_embed (Fintype.card G) G (by rw [Nat.card_eq_fintype_card])) g₁ g₂ hEq

/-- Additive prime-power coordinates of `g : G` in `ZMod (p ^ Nat.log p |G|)`. -/
noncomputable def abelianGroupCoord (G : Type) [CommGroup G] [Fintype G] (p : ℕ) (g : G)
    (t : Fin (Fintype.card G)) : ZMod (p ^ Nat.log p (Fintype.card G)) :=
  Multiplicative.toAdd (abelianGroupEmbedHom G p g t)

theorem abelianGroupCoord_one (G : Type) [CommGroup G] [Fintype G] (p : ℕ)
    (t : Fin (Fintype.card G)) : abelianGroupCoord G p 1 t = 0 := by
  simp [abelianGroupCoord]

theorem abelianGroupCoord_mul (G : Type) [CommGroup G] [Fintype G] (p : ℕ) (g₁ g₂ : G)
    (t : Fin (Fintype.card G)) :
    abelianGroupCoord G p (g₁ * g₂) t =
      abelianGroupCoord G p g₁ t + abelianGroupCoord G p g₂ t := by
  simp [abelianGroupCoord]

theorem abelianGroupCoord_pow (G : Type) [CommGroup G] [Fintype G] (p : ℕ) (g : G) (e : ℕ)
    (t : Fin (Fintype.card G)) :
    abelianGroupCoord G p (g ^ e) t =
      (e : ZMod (p ^ Nat.log p (Fintype.card G))) * abelianGroupCoord G p g t := by
  induction e with
  | zero => simp [abelianGroupCoord_one]
  | succ e ih =>
    rw [pow_succ, abelianGroupCoord_mul, ih, Nat.cast_succ, add_mul, one_mul]

/-- Exact linear-system equivalence for membership `vecOfList G n x ∈ subgroupOfGens G n gens`
for a fixed finite Abelian group `G` and any padded dimensions `N_r ≥ n`, `N_c ≥ gens.length`. -/
theorem mem_subgroupOfGens_iff_primePow_linear (G : Type) [CommGroup G] [Fintype G]
    (n N_r N_c : ℕ) (hn : n ≤ N_r) (gens : List (List G)) (hg : gens.length ≤ N_c)
    (x : List G) :
    vecOfList G n x ∈ subgroupOfGens G n gens ↔
      ∀ p ∈ primesLe (Fintype.card G),
        ∃ v : Fin N_c → ZMod (p ^ Nat.log p (Fintype.card G)),
          (fun (it : Fin (N_r * Fintype.card G)) (j : Fin N_c) ↦
            if it.val / Fintype.card G < n then
              abelianGroupCoord G p ((gens.getD j.val []).getD (it.val / Fintype.card G) 1)
                ⟨it.val % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩
            else 0) *ᵥ v =
          fun it : Fin (N_r * Fintype.card G) ↦
            if it.val / Fintype.card G < n then
              abelianGroupCoord G p (x.getD (it.val / Fintype.card G) 1)
                ⟨it.val % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩
            else 0 := by
  classical
  let b := Fintype.card G
  have hb_pos : 0 < b := Fintype.card_pos
  let gvec : Fin N_c → (Fin n → G) := fun j ↦ vecOfList G n (gens.getD j.val [])
  have hH_eq : subgroupOfGens G n gens = Subgroup.closure (Set.range gvec) := by
    rw [subgroupOfGens_eq]
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      refine Subgroup.subset_closure ⟨⟨j, by omega⟩, ?_⟩
      simp [gvec, List.getD_eq_getElem?_getD, hj]
    · rw [Subgroup.closure_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j.val < gens.length
      · exact Subgroup.subset_closure ⟨gens[j.val], List.getElem_mem hj, by
          simp [gvec, List.getD_eq_getElem?_getD, hj]⟩
      · have h1 : gvec j = 1 := by
          funext i
          simp [gvec, vecOfList_apply, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : gens.length ≤ j.val)]
        rw [h1]; exact Subgroup.one_mem _
  rw [hH_eq]
  constructor
  · intro hx
    -- Every element of a finite Abelian closure is a nonnegative power product of generators.
    have hex_e : ∃ e : Fin N_c → ℕ, vecOfList G n x = ∏ j : Fin N_c, gvec j ^ e j := by
      let K : Subgroup (Fin n → G) :=
        { carrier := { y | ∃ e : Fin N_c → ℕ, y = ∏ j : Fin N_c, gvec j ^ e j }
          one_mem' := ⟨fun _ ↦ 0, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨e₁, rfl⟩ ⟨e₂, rfl⟩
            exact ⟨fun j ↦ e₁ j + e₂ j, by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ (pow_add _ _ _).symm⟩
          inv_mem' := by
            rintro _ ⟨e, rfl⟩
            refine ⟨fun j ↦ e j * (orderOf (gvec j) - 1), ?_⟩
            symm
            apply eq_inv_of_mul_eq_one_left
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun j _ ↦ ?_
            have hord : 1 ≤ orderOf (gvec j) := orderOf_pos (gvec j)
            rw [← pow_add, show e j * (orderOf (gvec j) - 1) + e j = orderOf (gvec j) * e j by
              cases h : orderOf (gvec j) with
              | zero => omega
              | succ d => simp only [Nat.add_sub_cancel]; ring,
              pow_mul, pow_orderOf_eq_one, one_pow] }
      have hle : Subgroup.closure (Set.range gvec) ≤ K := by
        rw [Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨fun i ↦ if i = j then 1 else 0, ?_⟩
        rw [Finset.prod_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      exact hle hx
    obtain ⟨e, he⟩ := hex_e
    intro p _
    refine ⟨fun j ↦ (e j : ZMod (p ^ Nat.log p b)), ?_⟩
    funext it
    simp only [Matrix.mulVec, dotProduct]
    by_cases hi : it.val / Fintype.card G < n
    · simp only [hi, ↓reduceIte]
      have hcoord : x.getD (it.val / Fintype.card G) 1 =
          ∏ j : Fin N_c, ((gens.getD j.val []).getD (it.val / Fintype.card G) 1) ^ e j := by
        have h := congrFun he ⟨it.val / Fintype.card G, hi⟩
        simpa [vecOfList_apply, gvec, Finset.prod_apply] using h
      rw [hcoord]
      have hprod_coord : ∀ (I : Finset (Fin N_c)) (f : Fin N_c → G) (t : Fin b),
          abelianGroupCoord G p (∏ j ∈ I, f j) t = ∑ j ∈ I, abelianGroupCoord G p (f j) t := by
        intro I f t
        induction I using Finset.induction_on with
        | empty => simp [abelianGroupCoord_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, abelianGroupCoord_mul, ih, Finset.sum_insert ha]
      rw [hprod_coord]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abelianGroupCoord_pow, mul_comm]
    · simp [hi]
  · intro hlin
    have hsol (p : ℕ) : ∃ v : Fin N_c → ZMod (p ^ Nat.log p b),
        p ∈ primesLe b →
          (fun (it : Fin (N_r * b)) (j : Fin N_c) ↦
            if it.val / b < n then
              abelianGroupCoord G p ((gens.getD j.val []).getD (it.val / b) 1)
                ⟨it.val % b, Nat.mod_lt _ hb_pos⟩
            else 0) *ᵥ v =
          fun it : Fin (N_r * b) ↦
            if it.val / b < n then
              abelianGroupCoord G p (x.getD (it.val / b) 1) ⟨it.val % b, Nat.mod_lt _ hb_pos⟩
            else 0 := by
      by_cases hp : p ∈ primesLe b
      · obtain ⟨v, hv⟩ := hlin p hp; exact ⟨v, fun _ ↦ hv⟩
      · exact ⟨0, fun h ↦ absurd h hp⟩
    choose v hv using hsol
    have he_ex : ∀ j : Fin N_c, ∃ e : ℕ, ∀ p ∈ primesLe b, (e : ZMod (p ^ Nat.log p b)) = v p j :=
      fun j ↦ exists_nat_of_zmod_primesLe b (fun p ↦ v p j)
    choose e he using he_ex
    let y : Fin n → G := ∏ j : Fin N_c, gvec j ^ e j
    have hy_mem : y ∈ Subgroup.closure (Set.range gvec) :=
      Subgroup.prod_mem _ fun j _ ↦
        Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _
    have hy_eq : y = vecOfList G n x := by
      funext i
      refine abelianGroupEmbedHom_inj G (y i) (vecOfList G n x i) fun p hp ↦ ?_
      funext t
      apply Multiplicative.toAdd.injective
      rw [vecOfList_apply]
      change abelianGroupCoord G p (y i) t = abelianGroupCoord G p (x.getD i.val 1) t
      have hit_lt : i.val * b + t.val < N_r * b := by
        have h1 : (i.val + 1) * b ≤ N_r * b := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h1; omega
      let it : Fin (N_r * b) := ⟨i.val * b + t.val, hit_lt⟩
      have hdiv : it.val / b = i.val := by
        dsimp only [it]
        rw [show i.val * b + t.val = t.val + b * i.val by ring,
          Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
      have hmod : it.val % b = t.val := by
        dsimp only [it]
        rw [show i.val * b + t.val = t.val + b * i.val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
      have hrow := congrFun (hv p hp) it
      simp only [Matrix.mulVec, dotProduct, hdiv, i.isLt, ↓reduceIte, hmod] at hrow
      rw [← hrow]
      have hy_i : y i = ∏ j : Fin N_c, ((gens.getD j.val []).getD i.val 1) ^ e j := by
        simp [y, gvec, vecOfList_apply, Finset.prod_apply]
      rw [hy_i]
      have hprod_coord : ∀ (I : Finset (Fin N_c)) (f : Fin N_c → G),
          abelianGroupCoord G p (∏ j ∈ I, f j) t = ∑ j ∈ I, abelianGroupCoord G p (f j) t := by
        intro I f
        induction I using Finset.induction_on with
        | empty => simp [abelianGroupCoord_one]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, abelianGroupCoord_mul, ih, Finset.sum_insert ha]
      rw [hprod_coord]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abelianGroupCoord_pow, he j p hp, mul_comm]
    exact hy_eq ▸ hy_mem

/-- Bit lookup inside a concatenated `primePowSysWidth` stream over `L : List ℕ` for a single
group-element extractor `elem : α × ℕ × ℕ → G` (row `i < R`, col `j < C` or `j = C` for RHS). -/
noncomputable def primePowListBit (G : Type) [CommGroup G] [Fintype G]
    (R C : ℕ → ℕ) (coordOf : ℕ → ℕ → ℕ → Bool → G) :
    List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: tl, N, k =>
    let b := Fintype.card G
    let Wp := zmodWidth (p ^ Nat.log p b)
    let blk := (R N * C N + R N) * Wp
    if k < blk then
      let entry := k / Wp
      let bit := k % Wp
      if entry < R N * C N then
        let it := entry / C N
        let j := entry % C N
        let g := coordOf (it / b) j (it % b) false
        zmodToBits (p ^ Nat.log p b)
          (abelianGroupCoord G p g ⟨it % b, Nat.mod_lt _ Fintype.card_pos⟩) bit
      else
        let it := entry - R N * C N
        let g := coordOf (it / b) 0 (it % b) true
        zmodToBits (p ^ Nat.log p b)
          (abelianGroupCoord G p g ⟨it % b, Nat.mod_lt _ Fintype.card_pos⟩) bit
    else
      primePowListBit G R C coordOf tl N (k - blk)

/-- Logspace computability of `primePowListBit` given logspace matrix and RHS element extractors. -/
theorem computableInLogSpace_primePowListBit (G : Type) [CommGroup G] [Fintype G]
    {α : Type} {encIn : α ↪ List Bool}
    (Nfn Rfn Cfn : α → ℕ)
    (hN : ComputableInLogSpace Nfn encIn encUnary)
    (hR : ComputableInLogSpace Rfn encIn encUnary)
    (hC : ComputableInLogSpace Cfn encIn encUnary)
    (getA : α × (ℕ × ℕ) → G) (getB : α × ℕ → G)
    (hgetA : ComputableInLogSpace getA (encPair encIn (encPair encUnary encUnary)) (encGroup G))
    (hgetB : ComputableInLogSpace getB (encPair encIn encUnary) (encGroup G)) :
    ∀ (L : List ℕ) (R C : ℕ → ℕ),
      (∀ a, R (Nfn a) = Rfn a) → (∀ a, C (Nfn a) = Cfn a) →
      ComputableInLogSpace
        (fun ak : α × ℕ ↦
          primePowListBit G R C
            (fun i j _ isRhs ↦ if isRhs then getB (ak.1, i) else getA (ak.1, (i, j)))
            L (Nfn ak.1) ak.2)
        (encPair encIn encUnary) encBool
  | [], _, _, _, _ => ComputableInLogSpace.const false
  | p :: tl, R, C, hReq, hCeq => by
    let b := Fintype.card G
    let Wp := zmodWidth (p ^ Nat.log p b)
    have hfst : ComputableInLogSpace (fun ak : α × ℕ ↦ ak.1) (encPair encIn encUnary) encIn :=
      ComputableInLogSpace.fst encIn encUnary
    have hsnd : ComputableInLogSpace (fun ak : α × ℕ ↦ ak.2) (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.snd encIn encUnary
    have hRa : ComputableInLogSpace (fun ak : α × ℕ ↦ R (Nfn ak.1))
        (encPair encIn encUnary) encUnary :=
      (hR.comp hfst).congr_fun fun ak ↦ hReq ak.1
    have hCa : ComputableInLogSpace (fun ak : α × ℕ ↦ C (Nfn ak.1))
        (encPair encIn encUnary) encUnary :=
      (hC.comp hfst).congr_fun fun ak ↦ hCeq ak.1
    have hRC : ComputableInLogSpace (fun ak : α × ℕ ↦ R (Nfn ak.1) * C (Nfn ak.1))
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unaryMul hRa hCa
    have hBlk : ComputableInLogSpace
        (fun ak : α × ℕ ↦ (R (Nfn ak.1) * C (Nfn ak.1) + R (Nfn ak.1)) * Wp)
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unaryMul (ComputableInLogSpace.unaryAdd hRC hRa)
        (ComputableInLogSpace.const Wp)
    have hEntry : ComputableInLogSpace (fun ak : α × ℕ ↦ ak.2 / Wp)
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unaryDiv hsnd (ComputableInLogSpace.const Wp)
    have hBit : ComputableInLogSpace (fun ak : α × ℕ ↦ ak.2 % Wp)
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unaryMod hsnd (ComputableInLogSpace.const Wp)
    have hItA : ComputableInLogSpace (fun ak : α × ℕ ↦ (ak.2 / Wp) / C (Nfn ak.1))
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unaryDiv hEntry hCa
    have hJA : ComputableInLogSpace (fun ak : α × ℕ ↦ (ak.2 / Wp) % C (Nfn ak.1))
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unaryMod hEntry hCa
    have hItB : ComputableInLogSpace
        (fun ak : α × ℕ ↦ ak.2 / Wp - R (Nfn ak.1) * C (Nfn ak.1))
        (encPair encIn encUnary) encUnary :=
      ComputableInLogSpace.unarySub hEntry hRC
    let evalBit : (G × (Fin b × Fin Wp)) → Bool := fun q ↦
      zmodToBits (p ^ Nat.log p b) (abelianGroupCoord G p q.1 q.2.1) q.2.2.val
    let encFinB : Fin b ↪ List Bool := Fin.valEmbedding.trans encUnary
    let encFinW : Fin Wp ↪ List Bool := Fin.valEmbedding.trans encUnary
    have hevalBit : ComputableInLogSpace evalBit
        (encPair (encGroup G) (encPair encFinB encFinW)) encBool :=
      computableInLogSpace_of_fintype evalBit
    have hModFin {u : α × ℕ → ℕ} (hu : ComputableInLogSpace u (encPair encIn encUnary) encUnary)
        (M : ℕ) (hM : 0 < M) :
        ComputableInLogSpace (fun ak ↦ (⟨u ak % M, Nat.mod_lt _ hM⟩ : Fin M))
          (encPair encIn encUnary) (Fin.valEmbedding.trans encUnary) :=
      (ComputableInLogSpace.unaryMod hu (ComputableInLogSpace.const M)).congr fun _ ↦ rfl
    have hWpos : 0 < Wp := zmodWidth_pos _
    have hBranchA :
        ComputableInLogSpace
          (fun ak : α × ℕ ↦
            zmodToBits (p ^ Nat.log p b)
              (abelianGroupCoord G p (getA (ak.1, ((ak.2 / Wp) / C (Nfn ak.1) / b,
                (ak.2 / Wp) % C (Nfn ak.1))))
                ⟨(ak.2 / Wp) / C (Nfn ak.1) % b, Nat.mod_lt _ Fintype.card_pos⟩)
              (ak.2 % Wp))
          (encPair encIn encUnary) encBool := by
      have hgA := hgetA.comp (ComputableInLogSpace.pair hfst
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.unaryDiv hItA (ComputableInLogSpace.const b)) hJA))
      have htA := hModFin hItA b Fintype.card_pos
      have hbitF := hModFin hsnd Wp hWpos
      exact (hevalBit.comp (ComputableInLogSpace.pair hgA
        (ComputableInLogSpace.pair htA hbitF))).congr_fun fun ak ↦ rfl
    have hBranchB :
        ComputableInLogSpace
          (fun ak : α × ℕ ↦
            zmodToBits (p ^ Nat.log p b)
              (abelianGroupCoord G p (getB (ak.1,
                (ak.2 / Wp - R (Nfn ak.1) * C (Nfn ak.1)) / b))
                ⟨(ak.2 / Wp - R (Nfn ak.1) * C (Nfn ak.1)) % b, Nat.mod_lt _ Fintype.card_pos⟩)
              (ak.2 % Wp))
          (encPair encIn encUnary) encBool := by
      have hgB := hgetB.comp (ComputableInLogSpace.pair hfst
        (ComputableInLogSpace.unaryDiv hItB (ComputableInLogSpace.const b)))
      have htB := hModFin hItB b Fintype.card_pos
      have hbitF := hModFin hsnd Wp hWpos
      exact (hevalBit.comp (ComputableInLogSpace.pair hgB
        (ComputableInLogSpace.pair htB hbitF))).congr_fun fun ak ↦ rfl
    have hHead := ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hEntry hRC)
      hBranchA hBranchB
    have hRec := (computableInLogSpace_primePowListBit G Nfn Rfn Cfn hN hR hC getA getB
      hgetA hgetB tl R C hReq hCeq).comp
      (ComputableInLogSpace.pair hfst (ComputableInLogSpace.unarySub hsnd hBlk))
    exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hsnd hBlk)
      hHead hRec).congr_fun fun ak ↦ by
        simp only [primePowListBit, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Function.comp_apply, b, Wp]

/-- `primePowListBit` encodes the exact `EncodesPrimePowList` bit layout. -/
theorem encodesPrimePowList_of_primePowListBit (G : Type) [CommGroup G] [Fintype G]
    (R C : ℕ → ℕ) (n : ℕ) (getA : ℕ → ℕ → G) (getB : ℕ → G) :
    ∀ (L : List ℕ),
      EncodesPrimePowList (Fintype.card G)
        (R := R n) (C := C n)
        (fun p it j ↦
          abelianGroupCoord G p (getA (it.val / Fintype.card G) j.val)
            ⟨it.val % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩)
        (fun p it ↦
          abelianGroupCoord G p (getB (it.val / Fintype.card G))
            ⟨it.val % Fintype.card G, Nat.mod_lt _ Fintype.card_pos⟩)
        (fun k ↦ primePowListBit G R C (fun i j _ isRhs ↦ if isRhs then getB i else getA i j)
          L n k) L 0
  | [] => trivial
  | p :: tl => by
    let b := Fintype.card G
    let Wp := zmodWidth (p ^ Nat.log p b)
    have hWp_pos : 0 < Wp := zmodWidth_pos _
    refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
    · have ht' : t < Wp := ht
      have hij : i.val * C n + j.val < R n * C n := by
        have h1 : (i.val + 1) * C n ≤ R n * C n := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.succ_mul] at h1; omega
      have hblk : (i.val * C n + j.val) * Wp + t < (R n * C n + R n) * Wp := by
        have h2 : (i.val * C n + j.val + 1) * Wp ≤ (R n * C n + R n) * Wp :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2; omega
      have hdivW : ((i.val * C n + j.val) * Wp + t) / Wp = i.val * C n + j.val := by
        rw [show (i.val * C n + j.val) * Wp + t = t + Wp * (i.val * C n + j.val) by ring,
          Nat.add_mul_div_left _ _ hWp_pos, Nat.div_eq_of_lt ht', Nat.zero_add]
      have hmodW : ((i.val * C n + j.val) * Wp + t) % Wp = t := by
        rw [show (i.val * C n + j.val) * Wp + t = t + Wp * (i.val * C n + j.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
      have hCpos : 0 < C n := by have := j.isLt; omega
      have hdivC : (i.val * C n + j.val) / C n = i.val := by
        rw [show i.val * C n + j.val = j.val + C n * i.val by ring,
          Nat.add_mul_div_left _ _ hCpos, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
      have hmodC : (i.val * C n + j.val) % C n = j.val := by
        rw [show i.val * C n + j.val = j.val + C n * i.val by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      simp only [Nat.zero_add, primePowListBit, hblk, ↓reduceIte, hdivW, hmodW, hij, hdivC, hmodC,
        Bool.false_eq_true, b, Wp]
    · have ht' : t < Wp := ht
      have hblk : (R n * C n + i.val) * Wp + t < (R n * C n + R n) * Wp := by
        have h2 : (R n * C n + i.val + 1) * Wp ≤ (R n * C n + R n) * Wp :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at h2; omega
      have hdivW : ((R n * C n + i.val) * Wp + t) / Wp = R n * C n + i.val := by
        rw [show (R n * C n + i.val) * Wp + t = t + Wp * (R n * C n + i.val) by ring,
          Nat.add_mul_div_left _ _ hWp_pos, Nat.div_eq_of_lt ht', Nat.zero_add]
      have hmodW : ((R n * C n + i.val) * Wp + t) % Wp = t := by
        rw [show (R n * C n + i.val) * Wp + t = t + Wp * (R n * C n + i.val) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht']
      have hnot : ¬(R n * C n + i.val < R n * C n) := by omega
      simp only [Nat.zero_add, primePowListBit, hblk, ↓reduceIte, hdivW, hmodW, hnot,
        Nat.add_sub_cancel_left, b, Wp]
    · have hsub := encodesPrimePowList_of_primePowListBit G R C n getA getB tl
      have hshift : ∀ (M : List ℕ) (off : ℕ) (f : ℕ → Bool),
          EncodesPrimePowList b (R := R n) (C := C n)
            (fun q it j ↦ abelianGroupCoord G q (getA (it.val / b) j.val)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            (fun q it ↦ abelianGroupCoord G q (getB (it.val / b))
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            f M 0 →
          EncodesPrimePowList b (R := R n) (C := C n)
            (fun q it j ↦ abelianGroupCoord G q (getA (it.val / b) j.val)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            (fun q it ↦ abelianGroupCoord G q (getB (it.val / b))
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            (fun k ↦ if k < off then false else f (k - off)) M off := by
        intro M
        induction M with
        | nil => intro _ _ _; trivial
        | cons r ms ihm =>
          intro off f ⟨h1, h2, h3⟩
          refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
          · simp only [show ¬(off + ((i.val * C n + j.val) * zmodWidth (r ^ Nat.log r b) + t) <
              off) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            simpa using h1 i j t ht
          · simp only [show ¬(off + ((R n * C n + i.val) * zmodWidth (r ^ Nat.log r b) + t) <
              off) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
            simpa using h2 i t ht
          · have haux : ∀ (M' : List ℕ) (o₁ o₂ : ℕ) (g₁ g₂ : ℕ → Bool),
                (∀ k, g₁ (o₁ + o₂ + k) = g₂ (o₂ + k)) →
                EncodesPrimePowList b (R := R n) (C := C n)
                  (fun q it j ↦ abelianGroupCoord G q (getA (it.val / b) j.val)
                    ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
                  (fun q it ↦ abelianGroupCoord G q (getB (it.val / b))
                    ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
                  g₂ M' o₂ →
                EncodesPrimePowList b (R := R n) (C := C n)
                  (fun q it j ↦ abelianGroupCoord G q (getA (it.val / b) j.val)
                    ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
                  (fun q it ↦ abelianGroupCoord G q (getB (it.val / b))
                    ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
                  g₁ M' (o₁ + o₂) := by
              intro M'
              induction M' with
              | nil => intro _ _ _ _ _ _; trivial
              | cons u us ihu =>
                intro o₁ o₂ g₁ g₂ hEq ⟨ha, hb, hc⟩
                refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
                · rw [hEq]; exact ha i j t ht
                · rw [hEq]; exact hb i t ht
                · rw [Nat.add_assoc]
                  exact ihu o₁ (o₂ + (R n * C n + R n) * zmodWidth (u ^ Nat.log u b)) g₁ g₂
                    (fun k ↦ by
                      simpa [Nat.add_assoc] using
                        (hEq ((R n * C n + R n) * zmodWidth (u ^ Nat.log u b) + k))) hc
            exact haux ms off ((R n * C n + R n) * zmodWidth (r ^ Nat.log r b)) _ f
              (fun k ↦ by
                simp only [show ¬(off + (R n * C n + R n) * zmodWidth (r ^ Nat.log r b) + k < off)
                  by omega, ↓reduceIte]
                congr 1; omega) (by simpa only [Nat.zero_add] using h3)
      have hgoal := hshift tl ((R n * C n + R n) * Wp)
        (fun k ↦ primePowListBit G R C (fun i j _ isRhs ↦ if isRhs then getB i else getA i j)
          tl n k) hsub
      have hcongr : ∀ (M' : List ℕ) (o : ℕ) (g₁ g₂ : ℕ → Bool),
          (∀ k, g₁ (o + k) = g₂ (o + k)) →
          EncodesPrimePowList b (R := R n) (C := C n)
            (fun q it j ↦ abelianGroupCoord G q (getA (it.val / b) j.val)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            (fun q it ↦ abelianGroupCoord G q (getB (it.val / b))
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            g₁ M' o →
          EncodesPrimePowList b (R := R n) (C := C n)
            (fun q it j ↦ abelianGroupCoord G q (getA (it.val / b) j.val)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            (fun q it ↦ abelianGroupCoord G q (getB (it.val / b))
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩)
            g₂ M' o := by
        intro M'
        induction M' with
        | nil => intro _ _ _ _ _; trivial
        | cons u us ihu =>
          intro o g₁ g₂ hEq ⟨ha, hb, hc⟩
          refine ⟨fun i j t ht ↦ ?_, fun i t ht ↦ ?_, ?_⟩
          · rw [← hEq]; exact ha i j t ht
          · rw [← hEq]; exact hb i t ht
          · exact ihu _ g₁ g₂ (fun k ↦ by
              simpa [Nat.add_assoc] using
                (hEq ((R n * C n + R n) * zmodWidth (u ^ Nat.log u b) + k))) hc
      simpa only [Nat.zero_add] using hcongr tl ((R n * C n + R n) * Wp) _ _ (fun k ↦ by
        simp only [primePowListBit, show ¬((R n * C n + R n) * Wp + k < (R n * C n + R n) * Wp)
          by omega, ↓reduceIte, b, Wp]) hgoal

/-- Canonical encoding of the `G ^ n` subgroup-membership input `(n, (gens, x))`. -/
noncomputable abbrev encGroupMemInput (G : Type) [Fintype G] :
    (ℕ × (List (List G) × List G)) ↪ List Bool :=
  encPair encUnary (encPair (encList (encList (encGroup G))) (encList (encGroup G)))

/-- **Lemma `corollary_gp_membership` (`Arvind.tex:380-384`)**:
For any fixed finite Abelian group `G`, there is a logspace-uniform `NC^2` algorithm that takes as
input a generator set `gens` for a subgroup `H ≤ G ^ n` (with `n` in unary) and a point `x ∈ G ^ n`,
and accepts if and only if `x ∈ H`. -/
theorem corollary_gp_membership (G : Type) [CommGroup G] [Fintype G] :
    ∃ alg : (ℕ × (List (List G) × List G)) → Bool,
      LogSpaceUniformNC 2 alg (encGroupMemInput G) ∧
      ∀ (n : ℕ) (gens : List (List G)) (x : List G),
        alg (n, (gens, x)) = true ↔ vecOfList G n x ∈ subgroupOfGens G n gens := by
  classical
  let b := Fintype.card G
  let encIn := encGroupMemInput G
  let R : ℕ → ℕ := fun N ↦ N * b
  let C : ℕ → ℕ := id
  let Nfn : (ℕ × (List (List G) × List G)) → ℕ := fun inp ↦ (encIn inp).length
  let getA : (ℕ × (List (List G) × List G)) × (ℕ × ℕ) → G := fun p ↦
    if p.2.1 < p.1.1 then ((p.1.2.1[p.2.2]?.getD [])[p.2.1]?.getD 1) else 1
  let getB : (ℕ × (List (List G) × List G)) × ℕ → G := fun p ↦
    if p.2 < p.1.1 then (p.1.2.2[p.2]?.getD 1) else 1
  let bitFn : (ℕ × (List (List G) × List G)) × ℕ → Bool := fun ak ↦
    primePowListBit G R C (fun i j _ isRhs ↦ if isRhs then getB (ak.1, i) else getA (ak.1, (i, j)))
      (primesLe b) (Nfn ak.1) ak.2
  have hN : ComputableInLogSpace Nfn encIn encUnary :=
    ComputableInLogSpace.bitsLength.comp
      (ComputableInLogSpace.of_eq (f := encIn) (encIn := encIn) (encMid := encBits) fun _ ↦ rfl)
  have hR_ls : ComputableInLogSpace (fun inp ↦ Nfn inp * b) encIn encUnary :=
    ComputableInLogSpace.unaryMul hN (ComputableInLogSpace.const b)
  have hgetA :
      ComputableInLogSpace getA (encPair encIn (encPair encUnary encUnary)) (encGroup G) := by
    have h1 := ComputableInLogSpace.fst encIn (encPair encUnary encUnary)
    have h2 := ComputableInLogSpace.snd encIn (encPair encUnary encUnary)
    have hn := (ComputableInLogSpace.fst encUnary _).comp h1
    have hgens := (ComputableInLogSpace.fst (encList (encList (encGroup G))) _).comp
      ((ComputableInLogSpace.snd encUnary _).comp h1)
    have hi := (ComputableInLogSpace.fst encUnary encUnary).comp h2
    have hj := (ComputableInLogSpace.snd encUnary encUnary).comp h2
    have hrow : ComputableInLogSpace (fun p : (ℕ × (List (List G) × List G)) × (ℕ × ℕ) ↦
        p.1.2.1[p.2.2]?.getD []) (encPair encIn (encPair encUnary encUnary))
        (encList (encGroup G)) :=
      (ComputableInLogSpace.optionGetD (encOut := encList (encGroup G)) []).comp
        (ComputableInLogSpace.getElem?' hgens hj)
    have hentry : ComputableInLogSpace (fun p : (ℕ × (List (List G) × List G)) × (ℕ × ℕ) ↦
        (p.1.2.1[p.2.2]?.getD [])[p.2.1]?.getD 1)
        (encPair encIn (encPair encUnary encUnary)) (encGroup G) :=
      (ComputableInLogSpace.optionGetD (encOut := encGroup G) (1 : G)).comp
        (ComputableInLogSpace.getElem?' hrow hi)
    exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hi hn)
      hentry (ComputableInLogSpace.const (1 : G))).congr_fun fun p ↦ by
        simp [getA, decide_eq_true_eq]
  have hgetB : ComputableInLogSpace getB (encPair encIn encUnary) (encGroup G) := by
    have h1 := ComputableInLogSpace.fst encIn encUnary
    have hi := ComputableInLogSpace.snd encIn encUnary
    have hn := (ComputableInLogSpace.fst encUnary _).comp h1
    have hx := (ComputableInLogSpace.snd (encList (encList (encGroup G))) _).comp
      ((ComputableInLogSpace.snd encUnary _).comp h1)
    have hentry : ComputableInLogSpace (fun p : (ℕ × (List (List G) × List G)) × ℕ ↦
        p.1.2.2[p.2]?.getD 1) (encPair encIn encUnary) (encGroup G) :=
      (ComputableInLogSpace.optionGetD (encOut := encGroup G) (1 : G)).comp
        (ComputableInLogSpace.getElem?' hx hi)
    exact (ComputableInLogSpace.ite (ComputableInLogSpace.unaryLt hi hn)
      hentry (ComputableInLogSpace.const (1 : G))).congr_fun fun p ↦ by
        simp [getB, decide_eq_true_eq]
  have hbit : ComputableInLogSpace bitFn (encPair encIn encUnary) encBool :=
    computableInLogSpace_primePowListBit G Nfn (fun inp ↦ Nfn inp * b) Nfn
      hN hR_ls hN getA getB hgetA hgetB (primesLe b) R C (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hId_space : ComputableInSpace id encNat encNat fun N ↦ (encNat N).length :=
    ComputableInSpace.of_inO (ComputableInO.id' (encMid := encNat))
  have hR_poly : ∃ d, ∀ N, R N ≤ (N + 2) ^ d :=
    poly_mul ⟨1, fun N ↦ by simp⟩ (poly_const b)
  have hR_space : ComputableInSpace R encNat encNat fun N ↦ (encNat N).length :=
    budget_natMul hId_space (budget_const b)
  have hC_poly : ∃ d, ∀ N, C N ≤ (N + 2) ^ d := ⟨1, fun N ↦ by simp [C]⟩
  have hC_space : ComputableInSpace C encNat encNat fun N ↦ (encNat N).length :=
    hId_space
  obtain ⟨S_ext, hExt_in, hExt_out, ⟨K_ext, hExt_dep⟩, hExt_eval⟩ :=
    exists_stageSpec_of_logSpaceBits (primePowSysWidth b R C (primesLe b))
      (poly_primePowSysWidth b R C hR_poly hC_poly (primesLe b))
      (budget_primePowSysWidth b R C hR_space hC_space (primesLe b))
      bitFn hbit
  let S_solv := primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space
  let S := S_ext.seq S_solv (by rw [inLen_primePowAllSolvableStage, hExt_out])
  obtain ⟨K_solv, hSolv_dep⟩ :=
    depth_primePowAllSolvableStage_le b R C hR_poly hR_space hC_poly hC_space
  let alg : (ℕ × (List (List G) × List G)) → Bool := fun inp ↦
    decide (vecOfList G inp.1 inp.2.2 ∈ subgroupOfGens G inp.1 inp.2.1)
  refine ⟨alg, S.toLogSpaceUniformNC (by rw [StageSpec.inLen_seq, hExt_in])
    (fun N ↦ by rw [StageSpec.outLen_seq, outLen_primePowAllSolvableStage]) (K_ext + K_solv)
    (fun N ↦ by
      rw [StageSpec.depthBound_seq, Nat.add_mul]
      exact Nat.add_le_add (hExt_dep N) (hSolv_dep N)) fun inp ↦ ?_,
    fun n gens x ↦ by simp [alg]⟩
  rcases inp with ⟨n, gens, x⟩
  set N := (encIn (n, (gens, x))).length
  have hn_le : n ≤ N := by
    change n ≤ (MultiTapeTM.frame (List.replicate n true) ++ _).length
    rw [List.length_append, MultiTapeTM.length_frame, List.length_replicate]; omega
  have hgens_le : gens.length ≤ N := by
    have hlen_list : ∀ l : List (List G), l.length ≤ (encList (encList (encGroup G)) l).length := by
      intro l
      induction l with
      | nil => simp
      | cons a tl ih =>
        have hc : encList (encList (encGroup G)) (a :: tl) =
            MultiTapeTM.frame (encList (encGroup G) a) ++ encList (encList (encGroup G)) tl := rfl
        rw [hc, List.length_append, MultiTapeTM.length_frame, List.length_cons]; omega
    have h1 := hlen_list gens
    change gens.length ≤ (MultiTapeTM.frame (List.replicate n true) ++
      (MultiTapeTM.frame (encList (encList (encGroup G)) gens) ++
        encList (encGroup G) x)).length
    simp only [List.length_append, MultiTapeTM.length_frame, List.length_replicate]; omega
  have heval_iff :
      S.eval N (fun i ↦ (encIn (n, (gens, x))).getD i false) 0 = true ↔
        vecOfList G n x ∈ subgroupOfGens G n gens := by
    rw [StageSpec.eval_seq _ _ _ N _
      (by rw [outLen_primePowAllSolvableStage]; exact Nat.zero_lt_one)]
    have hcongr :
        S_solv.eval N (S_ext.eval N fun i ↦ (encIn (n, (gens, x))).getD i false) 0 =
        S_solv.eval N (fun k ↦ bitFn ((n, (gens, x)), k)) 0 := by
      refine StageSpec.eval_congr S_solv N (fun j hj ↦ ?_) 0
      rw [inLen_primePowAllSolvableStage] at hj
      exact hExt_eval (n, (gens, x)) j (hExt_out ▸ hj)
    rw [hcongr]
    have henc := encodesPrimePowList_of_primePowListBit G R C N
      (fun i j ↦ getA ((n, (gens, x)), (i, j))) (fun i ↦ getB ((n, (gens, x)), i)) (primesLe b)
    rw [eval_primePowAllSolvableStage b R C hR_poly hR_space hC_poly hC_space N _ _ _ henc,
      mem_subgroupOfGens_iff_primePow_linear G n N N hn_le gens hgens_le x]
    refine forall_congr' fun p ↦ imp_congr_right fun _ ↦ exists_congr fun v ↦ ?_
    have hmat_eq :
        (fun (it : Fin (R N)) (j : Fin (C N)) ↦
          abelianGroupCoord G p (getA ((n, (gens, x)), (it.val / b, j.val)))
            ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) =
        fun (it : Fin (N * b)) (j : Fin N) ↦
          if it.val / b < n then
            abelianGroupCoord G p ((gens.getD j.val []).getD (it.val / b) 1)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
          else 0 := by
      ext it j
      dsimp only [getA]
      by_cases hi : it.val / b < n
      · simp [hi, List.getD_eq_getElem?_getD]
      · simp [hi, abelianGroupCoord_one]
    have hrhs_eq :
        (fun it : Fin (R N) ↦
          abelianGroupCoord G p (getB ((n, (gens, x)), it.val / b))
            ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩) =
        fun it : Fin (N * b) ↦
          if it.val / b < n then
            abelianGroupCoord G p (x.getD (it.val / b) 1)
              ⟨it.val % b, Nat.mod_lt _ Fintype.card_pos⟩
          else 0 := by
      ext it
      dsimp only [getB]
      by_cases hi : it.val / b < n
      · simp [hi, List.getD_eq_getElem?_getD]
      · simp [hi, abelianGroupCoord_one]
    rw [hmat_eq, hrhs_eq]
  cases hL : S.eval N (fun i ↦ (encIn (n, (gens, x))).getD i false) 0 <;>
    simp_all [alg]

end AbelianGroupMem

end Papers.arxiv_0909_5313
