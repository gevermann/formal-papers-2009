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

public import Papers.arxiv_0909_5313.CramerKernelNC2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^2` Linear-System Solvability over `ZMod (p ^ E)`

This module implements `zmodPowSolvableStage`, a logspace-uniform `NC^2` `StageSpec` deciding
solvability of an `R n × C n` linear system `A *ᵥ x = b` over `ZMod (p ^ (e + 1))` for any fixed
prime `p` and constant exponent `e : ℕ` (by induction on `e`, lifting mod-`p` Cramer solutions and
kernel bases via `zmodPow_solvable_iff_lift`).
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix

section ZModPowLinearNC2

private theorem zp_pair_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem zp_mul_add_div {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem zp_mul_add_mod {a b M : ℕ} (hb : b < M) : (a * M + b) % M = b := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Ring homomorphism `ZMod (p ^ (e + 1)) →+* ZMod p` reducing modulo `p`. -/
private def redModP (p e : ℕ) : ZMod (p ^ (e + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)

/-- Equivalence between `A *ᵥ x = b` over `ZMod (p ^ 1)` and its image over `ZMod p`. -/
private theorem solvable_pow_one_iff {p R C : ℕ} [Fact p.Prime]
    (A : Matrix (Fin R) (Fin C) (ZMod (p ^ 1))) (b : Fin R → ZMod (p ^ 1)) :
    (∃ v : Fin C → ZMod (p ^ 1), A *ᵥ v = b) ↔
      (∃ v : Fin C → ZMod p, A.map (redModP p 0) *ᵥ v = fun i ↦ redModP p 0 (b i)) := by
  let bwd : ZMod p →+* ZMod (p ^ 1) := ZMod.castHom (by simp : p ^ 1 ∣ p) (ZMod (p ^ 1))
  have hbf : ∀ z : ZMod (p ^ 1), bwd (redModP p 0 z) = z := fun z ↦
    RingHom.congr_fun (Subsingleton.elim (bwd.comp (redModP p 0)) (RingHom.id (ZMod (p ^ 1)))) z
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨fun j ↦ redModP p 0 (v j), ?_⟩
    funext i; rw [← hv]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
  · rintro ⟨v, hv⟩
    refine ⟨fun j ↦ bwd (v j), ?_⟩
    funext i
    have hi := congrArg bwd (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hbf] at hi
    exact hi

/-- Horizontal concatenation `[M₁ | M₂]` of two `R × C` matrices into an `R × (2 * C)` matrix. -/
private def hcatMat {R C : ℕ} {α : Type*} (M₁ M₂ : Matrix (Fin R) (Fin C) α) :
    Matrix (Fin R) (Fin (2 * C)) α :=
  fun i j ↦ if h : j.val < C then M₁ i ⟨j.val, h⟩ else M₂ i ⟨j.val - C, by omega⟩

/-- Solvability of `A₁ *ᵥ u + A₂ *ᵥ w = b₁` is equivalent to solvability of
`[A₁ | A₂] *ᵥ z = b₁`. -/
private theorem solvable_hcat_iff {R C : ℕ} {α : Type*} [CommRing α]
    (A₁ A₂ : Matrix (Fin R) (Fin C) α) (b₁ : Fin R → α) :
    (∃ (u w : Fin C → α), A₁ *ᵥ u + A₂ *ᵥ w = b₁) ↔
      (∃ z : Fin (2 * C) → α, hcatMat A₁ A₂ *ᵥ z = b₁) := by
  have hsplit : ∀ (z : Fin (2 * C) → α) (i : Fin R),
      (hcatMat A₁ A₂ *ᵥ z) i =
        (A₁ *ᵥ fun j ↦ z ⟨j.val, by omega⟩) i + (A₂ *ᵥ fun j ↦ z ⟨C + j.val, by omega⟩) i := by
    intro z i
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * C) ↦ j.val < C)]
    congr 1
    · refine Finset.sum_bij (fun (j : Fin (2 * C)) hj ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ :
          Fin C)) (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (congrArg (Fin.val (n := C)) h))
        (fun j _ ↦ ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
        fun j hj ↦ by simp [hcatMat, (Finset.mem_filter.mp hj).2]
    · refine Finset.sum_bij (fun (j : Fin (2 * C)) hj ↦
          (⟨j.val - C, by have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin C))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 : ¬j₁.val < C := (Finset.mem_filter.mp hj₁).2
          have h2 : ¬j₂.val < C := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.val - C = j₂.val - C := congrArg (Fin.val (n := C)) h
          exact Fin.ext (by omega))
        (fun j _ ↦ ⟨⟨C + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        fun j hj ↦ by
          have hge : ¬j.val < C := (Finset.mem_filter.mp hj).2
          have hfin : (⟨C + (j.val - C), by omega⟩ : Fin (2 * C)) = j :=
            Fin.ext (by dsimp only; omega)
          simp [hcatMat, hge, hfin]
  constructor
  · rintro ⟨u, w, huw⟩
    refine ⟨fun j ↦ if h : j.val < C then u ⟨j.val, h⟩ else w ⟨j.val - C, by omega⟩, ?_⟩
    funext i
    rw [hsplit, ← huw, Pi.add_apply]
    congr 1
    · congr 1; funext j; simp [j.isLt]
    · congr 1; funext j
      have hnot : ¬(C + j.val < C) := by omega
      simp [hnot]
  · rintro ⟨z, hz⟩
    refine ⟨fun j ↦ z ⟨j.val, by omega⟩, fun j ↦ z ⟨C + j.val, by omega⟩, ?_⟩
    funext i; rw [Pi.add_apply, ← hsplit, hz]

/-! ### Factored Base Case (`e = 0`) and Single Lifting Step (`e + 1`) -/

private def zpPick0Stage (p : ℕ) (C : ℕ → ℕ)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bp := zmodWidth p
  StageSpec.rewireConst (fun n ↦ 1 + C n * Bp + C n * C n * Bp) (fun _ ↦ 1) (fun _ ↦ 0)
    (fun _ _ _ ↦ by omega)
    (poly_add (poly_add (poly_const 1) (poly_mul hC_poly (poly_const Bp)))
      (poly_mul (poly_mul hC_poly hC_poly) (poly_const Bp)))
    (poly_const 1)
    (budget_natAdd (budget_natAdd (budget_const 1) (budget_natMul hC_space (budget_const Bp)))
      (budget_natMul (budget_natMul hC_space hC_space) (budget_const Bp)))
    (budget_const 1) (budget_const 0)

private def zpBaseStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let redAll := (zmodUnOpStage (p ^ 1) p (redModP p 0)).fanout (fun n ↦ R n * C n + R n)
    (poly_add (poly_mul hR_poly hC_poly) hR_poly)
    (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
  (redAll.seq (zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [redAll]
    rw [inLen_zmodPivotsCramerKernelStage, StageSpec.outLen_fanout, outLen_zmodUnOpStage])).seq
    (zpPick0Stage p C hC_poly hC_space) (by
      unfold zpPick0Stage
      rw [StageSpec.inLen_rewireConst, StageSpec.outLen_seq, outLen_zmodPivotsCramerKernelStage])

private theorem inLen_zpBaseStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpBaseStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth (p ^ 1) := by
  unfold zpBaseStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_fanout,
    inLen_zmodUnOpStage]

private theorem outLen_zpBaseStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpBaseStage p R C hR_poly hR_space hC_poly hC_space).outLen = fun _ ↦ 1 := by
  unfold zpBaseStage
  rw [StageSpec.outLen_seq]
  unfold zpPick0Stage
  rw [StageSpec.outLen_rewireConst]

private theorem eval_zpBaseStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ 1))) (b : Fin (R n) → ZMod (p ^ 1))
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth (p ^ 1) →
      x ((i.val * C n + j.val) * zmodWidth (p ^ 1) + t) = zmodToBits (p ^ 1) (A i j) t)
    (hb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth (p ^ 1) →
      x ((R n * C n + i.val) * zmodWidth (p ^ 1) + t) = zmodToBits (p ^ 1) (b i) t) :
    (zpBaseStage p R C hR_poly hR_space hC_poly hC_space).eval n x 0 = true ↔
      ∃ v : Fin (C n) → ZMod (p ^ 1), A *ᵥ v = b := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos 1).ne'⟩
  rw [solvable_pow_one_iff]
  unfold zpBaseStage
  rw [StageSpec.eval_seq _ _ _ n x
    (by unfold zpPick0Stage; rw [StageSpec.outLen_rewireConst]; omega)]
  unfold zpPick0Stage
  rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ (by omega)]
  simp only [show 0 < 1 + C n * zmodWidth p + C n * C n * zmodWidth p by omega, ↓reduceIte]
  rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
  refine (eval_zmodPivotsCramerKernelStage R C hR_poly hR_space hC_poly hC_space n _
    (A.map (redModP p 0)) (fun i ↦ redModP p 0 (b i)) (fun i j t ht ↦ ?_)
    (fun i t ht ↦ ?_)).1
  · have hij : i.val * C n + j.val < R n * C n + R n :=
      lt_of_lt_of_le (zp_pair_lt i.isLt j.isLt) (Nat.le_add_right _ _)
    have hfan : (i.val * C n + j.val) * zmodWidth p + t =
        (i.val * C n + j.val) * (zmodUnOpStage (p ^ 1) p (redModP p 0)).outLen n + t := by
      rw [outLen_zmodUnOpStage]
    rw [hfan, StageSpec.eval_fanout (fun m ↦ R m * C m + R m) _ _ _ n x hij
      (by rw [outLen_zmodUnOpStage]; exact ht)]
    refine eval_zmodUnOpStage (redModP p 0) n _ (A i j) (fun u hu ↦ ?_) ht
    rw [inLen_zmodUnOpStage]; exact hA i j u hu
  · have hi : R n * C n + i.val < R n * C n + R n := by omega
    have hfan : (R n * C n + i.val) * zmodWidth p + t =
        (R n * C n + i.val) * (zmodUnOpStage (p ^ 1) p (redModP p 0)).outLen n + t := by
      rw [outLen_zmodUnOpStage]
    rw [hfan, StageSpec.eval_fanout (fun m ↦ R m * C m + R m) _ _ _ n x hi
      (by rw [outLen_zmodUnOpStage]; exact ht)]
    refine eval_zmodUnOpStage (redModP p 0) n _ (b i) (fun u hu ↦ ?_) ht
    rw [inLen_zmodUnOpStage]; exact hb i u hu

/-- Step 1 of lifting: keep `(A, b)` while running mod-`p` Cramer + kernel solver. -/
private def zpStep1Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * Bbig
  have hCnt_poly := poly_add (poly_mul hR_poly hC_poly) hR_poly
  have hCnt_space := budget_natAdd (budget_natMul hR_space hC_space) hR_space
  have hIn_poly := poly_mul hCnt_poly (poly_const Bbig)
  have hIn_space := budget_natMul hCnt_space (budget_const Bbig)
  let idIn := StageSpec.rewireConst inL inL (fun q ↦ q.2) (fun _ _ hj ↦ by omega)
    hIn_poly hIn_poly hIn_space hIn_space (ComputableInSpace.snd encNat encNat)
  let redPAll := (zmodUnOpStage (p ^ (e + 2)) p (redModP p (e + 1))).fanout
    (fun n ↦ R n * C n + R n) hCnt_poly hCnt_space
  idIn.par (redPAll.seq (zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [redPAll]
    rw [inLen_zmodPivotsCramerKernelStage, StageSpec.outLen_fanout, outLen_zmodUnOpStage]))
    (by
      dsimp only [idIn, redPAll]
      rw [StageSpec.inLen_seq, StageSpec.inLen_fanout, inLen_zmodUnOpStage,
        StageSpec.inLen_rewireConst])

private def zpS1Out (p e : ℕ) (R C : ℕ → ℕ) (n : ℕ) : ℕ :=
  (R n * C n + R n) * zmodWidth (p ^ (e + 2)) +
    (1 + C n * zmodWidth p + C n * C n * zmodWidth p)

private theorem inLen_zpStep1Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth (p ^ (e + 2)) := by
  unfold zpStep1Stage; rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst]

private theorem outLen_zpStep1Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).outLen = zpS1Out p e R C := by
  unfold zpStep1Stage
  rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
    outLen_zmodPivotsCramerKernelStage]
  rfl

/-- Step 2 of lifting: keep `(A, b) ‖ isSolv_p` and lift `(x₀, K)` to `ZMod (p ^ (e + 2))`. -/
private def zpStep2Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  let Bp := zmodWidth p
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * Bbig
  have hCC_poly := poly_mul hC_poly hC_poly
  have hCC_space := budget_natMul hC_space hC_space
  have hIn_poly := poly_mul (poly_add (poly_mul hR_poly hC_poly) hR_poly) (poly_const Bbig)
  have hIn_space := budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
    (budget_const Bbig)
  have hs1Out_poly : ∃ d, ∀ n, zpS1Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs1Out_space :
      ComputableInSpace (zpS1Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  let keepAbSolv := StageSpec.rewireConst (zpS1Out p e R C) (fun n ↦ inL n + 1) (fun q ↦ q.2)
    (fun n j hj ↦ by dsimp only [zpS1Out, inL, Bbig] at hj ⊢; omega)
    hs1Out_poly (poly_add hIn_poly (poly_const 1))
    hs1Out_space (budget_natAdd hIn_space (budget_const 1)) (ComputableInSpace.snd encNat encNat)
  let sliceXK := StageSpec.rewireConst (zpS1Out p e R C) (fun n ↦ (C n + C n * C n) * Bp)
    (fun q ↦ inL q.1 + 1 + q.2)
    (fun n j hj ↦ by dsimp only [zpS1Out, inL, Bbig, Bp] at hj ⊢; rw [Nat.add_mul] at hj; omega)
    hs1Out_poly (poly_mul (poly_add hC_poly hCC_poly) (poly_const Bp))
    hs1Out_space (budget_natMul (budget_natAdd hC_space hCC_space) (budget_const Bp))
    (budget_natAdd (budget_natAdd (budget_comp_linear hIn_space
      (ComputableInSpace.fst encNat encNat)) (budget_const 1))
      (ComputableInSpace.snd encNat encNat))
  let liftXK := sliceXK.seq ((zmodLiftStage p (e + 2)).fanout (fun n ↦ C n + C n * C n)
    (poly_add hC_poly hCC_poly) (budget_natAdd hC_space hCC_space)) (by
      dsimp only [sliceXK]
      rw [StageSpec.inLen_fanout, inLen_zmodLiftStage, StageSpec.outLen_rewireConst])
  keepAbSolv.par liftXK (by
    dsimp only [keepAbSolv, liftXK, sliceXK]
    rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst, StageSpec.inLen_rewireConst])

private def zpS2Out (p e : ℕ) (R C : ℕ → ℕ) (n : ℕ) : ℕ :=
  (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + (C n + C n * C n) * zmodWidth (p ^ (e + 2))

private theorem inLen_zpStep2Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).inLen = zpS1Out p e R C := by
  unfold zpStep2Stage; rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst]

private theorem outLen_zpStep2Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).outLen = zpS2Out p e R C := by
  unfold zpStep2Stage
  rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
    StageSpec.outLen_fanout, outLen_zmodLiftStage]; rfl

/-- Wiring stage assembling `A ‖ [KL | x0L]` from `zpStep2Stage` output. -/
private def zpMulPrepStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * Bbig
  have hBbig_pos : 0 < Bbig := zmodWidth_pos (p ^ (e + 2))
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const Bbig)
  have hs2Out_poly : ∃ d, ∀ n, zpS2Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs2Out_space :
      ComputableInSpace (zpS2Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  StageSpec.rewireConst (zpS2Out p e R C) (fun n ↦ (R n * C n + C n * (C n + 1)) * Bbig)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if idx < R n * C n * Bbig then idx
      else
        let loc := idx - R n * C n * Bbig
        let ij := loc / Bbig
        let b := loc % Bbig
        let i := ij / (C n + 1)
        let j := ij % (C n + 1)
        if j < C n then inL n + 1 + C n * Bbig + (i * C n + j) * Bbig + b
        else inL n + 1 + i * Bbig + b)
    (fun n idx hidx ↦ by
      dsimp only
      split_ifs with h1 h2
      · dsimp only [zpS2Out, Bbig] at h1 ⊢; rw [Nat.add_mul]; omega
      · rw [Nat.add_mul] at hidx
        have hloc : idx - R n * C n * Bbig < C n * (C n + 1) * Bbig := by omega
        have hij : (idx - R n * C n * Bbig) / Bbig < C n * (C n + 1) :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (C n * (C n + 1)) Bbig ▸ hloc)
        have hi : ((idx - R n * C n * Bbig) / Bbig) / (C n + 1) < C n :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (C n) (C n + 1) ▸ hij)
        have hb : (idx - R n * C n * Bbig) % Bbig < Bbig := Nat.mod_lt _ hBbig_pos
        have hlt := zp_pair_lt (zp_pair_lt hi h2) hb
        dsimp only [zpS2Out, inL, Bbig] at hlt ⊢; rw [Nat.add_mul (C n)]; omega
      · rw [Nat.add_mul] at hidx
        have hloc : idx - R n * C n * Bbig < C n * (C n + 1) * Bbig := by omega
        have hij : (idx - R n * C n * Bbig) / Bbig < C n * (C n + 1) :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (C n * (C n + 1)) Bbig ▸ hloc)
        have hi : ((idx - R n * C n * Bbig) / Bbig) / (C n + 1) < C n :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (C n) (C n + 1) ▸ hij)
        have hb : (idx - R n * C n * Bbig) % Bbig < Bbig := Nat.mod_lt _ hBbig_pos
        have hlt := zp_pair_lt hi hb
        dsimp only [zpS2Out, inL, Bbig] at hlt ⊢; rw [Nat.add_mul (C n)]; omega)
    hs2Out_poly (poly_mul (poly_add hRC_poly (poly_mul hC_poly hC1_poly)) (poly_const Bbig))
    hs2Out_space (budget_natMul (budget_natAdd hRC_space (budget_natMul hC_space hC1_space))
      (budget_const Bbig))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hRCB := budget_natMul (budget_comp_linear hRC_space hn) (budget_const Bbig)
      have hInp := budget_comp_linear hIn_space hn
      have hloc := budget_natSub hidx hRCB
      have hij := budget_natDiv hloc (budget_const Bbig)
      have hb := budget_natMod hloc (budget_const Bbig)
      have hi := budget_natDiv hij hC1p
      have hj := budget_natMod hij hC1p
      have hK := budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd hInp
        (budget_const 1)) (budget_natMul hCp (budget_const Bbig)))
        (budget_natMul (budget_natAdd (budget_natMul hi hCp) hj) (budget_const Bbig))) hb
      have hX0 := budget_natAdd (budget_natAdd (budget_natAdd hInp (budget_const 1))
        (budget_natMul hi (budget_const Bbig))) hb
      exact (budget_ite (budget_natLt hidx hRCB) hidx
        (budget_ite (budget_natLt hj hCp) hK hX0)).of_enc_eq fun _ ↦ by
        dsimp only [inL]; simp only [decide_eq_true_eq])

/-- Step 3 of lifting: keep `(A, b) ‖ isSolv_p` and compute `M = A * [KL | x0L]` over
`ZMod (p ^ (e + 2))`. -/
private def zpStep3Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * Bbig
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hIn_poly := poly_mul (poly_add (poly_mul hR_poly hC_poly) hR_poly) (poly_const Bbig)
  have hIn_space := budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
    (budget_const Bbig)
  have hs2Out_poly : ∃ d, ∀ n, zpS2Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs2Out_space :
      ComputableInSpace (zpS2Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  let keepAbSolv2 := StageSpec.rewireConst (zpS2Out p e R C) (fun n ↦ inL n + 1) (fun q ↦ q.2)
    (fun n j hj ↦ by dsimp only [zpS2Out, inL, Bbig] at hj ⊢; omega)
    hs2Out_poly (poly_add hIn_poly (poly_const 1))
    hs2Out_space (budget_natAdd hIn_space (budget_const 1)) (ComputableInSpace.snd encNat encNat)
  let mulStage := (zpMulPrepStage p e R C hR_poly hR_space hC_poly hC_space).seq
    (zmodMatMulStage (p ^ (e + 2)) R C (fun n ↦ C n + 1)
      hR_poly hR_space hC_poly hC_space hC1_poly hC1_space) (by
        unfold zpMulPrepStage; rw [inLen_zmodMatMulStage, StageSpec.outLen_rewireConst])
  keepAbSolv2.par mulStage (by
    dsimp only [keepAbSolv2, mulStage]; unfold zpMulPrepStage
    rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst, StageSpec.inLen_rewireConst])

private def zpS3Out (p e : ℕ) (R C : ℕ → ℕ) (n : ℕ) : ℕ :=
  (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + R n * (C n + 1) * zmodWidth (p ^ (e + 2))

private theorem inLen_zpStep3Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).inLen = zpS2Out p e R C := by
  unfold zpStep3Stage; rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst]

private theorem outLen_zpStep3Stage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen = zpS3Out p e R C := by
  unfold zpStep3Stage
  rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
    outLen_zmodMatMulStage]; rfl

/-- Slice `A * KL` from `zpStep3Stage` output. -/
private def zpSliceAKStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * Bbig
  have hBbig_pos : 0 < Bbig := zmodWidth_pos (p ^ (e + 2))
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const Bbig)
  have hs3Out_poly : ∃ d, ∀ n, zpS3Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs3Out_space :
      ComputableInSpace (zpS3Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  StageSpec.rewireConst (zpS3Out p e R C) (fun n ↦ R n * C n * Bbig)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if R n * C n = 0 then zpS3Out p e R C n
      else
        let ij := idx / Bbig
        let b := idx % Bbig
        let i := ij / C n
        let j := ij % C n
        inL n + 1 + (i * (C n + 1) + j) * Bbig + b)
    (fun n idx hidx ↦ by
      dsimp only
      by_cases h0 : R n * C n = 0
      · simp only [h0, ↓reduceIte]; omega
      · simp only [h0, ↓reduceIte]
        have hC_pos : 0 < C n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h0
        have hij : idx / Bbig < R n * C n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : (idx / Bbig) / C n < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : (idx / Bbig) % C n < C n := Nat.mod_lt _ hC_pos
        have hb : idx % Bbig < Bbig := Nat.mod_lt _ hBbig_pos
        have hlt := zp_pair_lt (zp_pair_lt hi (show (idx / Bbig) % C n < C n + 1 by omega)) hb
        dsimp only [zpS3Out, inL, Bbig] at hlt ⊢; omega)
    hs3Out_poly (poly_mul hRC_poly (poly_const Bbig))
    hs3Out_space (budget_natMul hRC_space (budget_const Bbig))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hRCp := budget_comp_linear hRC_space hn
      have hInp := budget_comp_linear hIn_space hn
      have hs3p := budget_comp_linear hs3Out_space hn
      have hij := budget_natDiv hidx (budget_const Bbig)
      have hb := budget_natMod hidx (budget_const Bbig)
      have hi := budget_natDiv hij hCp
      have hj := budget_natMod hij hCp
      have hval := budget_natAdd (budget_natAdd (budget_natAdd hInp (budget_const 1))
        (budget_natMul (budget_natAdd (budget_natMul hi hC1p) hj) (budget_const Bbig))) hb
      exact (budget_ite (budget_natIsZero hRCp) hs3p hval).of_enc_eq fun _ ↦ by
        dsimp only [inL]; simp only [decide_eq_true_eq])

/-- Interleave `b` and `A *ᵥ x0L` from `zpStep3Stage` output for `zmodSubStage`. -/
private def zpBDiffPrepStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * Bbig
  have hBbig_pos : 0 < Bbig := zmodWidth_pos (p ^ (e + 2))
  have hRC_space := budget_natMul hR_space hC_space
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const Bbig)
  have hs3Out_poly : ∃ d, ∀ n, zpS3Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs3Out_space :
      ComputableInSpace (zpS3Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  StageSpec.rewireConst (zpS3Out p e R C) (fun n ↦ R n * (2 * Bbig))
    (fun q ↦
      let n := q.1
      let idx := q.2
      let i := idx / (2 * Bbig)
      let off := idx % (2 * Bbig)
      if off < Bbig then (R n * C n + i) * Bbig + off
      else inL n + 1 + (i * (C n + 1) + C n) * Bbig + (off - Bbig))
    (fun n idx hidx ↦ by
      dsimp only
      have hi : idx / (2 * Bbig) < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hoff : idx % (2 * Bbig) < 2 * Bbig := Nat.mod_lt _ (by omega)
      split_ifs with h1
      · have hlt := zp_pair_lt (show R n * C n + idx / (2 * Bbig) < R n * C n + R n by omega) h1
        dsimp only [zpS3Out, Bbig] at hlt ⊢; omega
      · have hlt := zp_pair_lt (zp_pair_lt hi (show C n < C n + 1 by omega))
          (show idx % (2 * Bbig) - Bbig < Bbig by omega)
        dsimp only [zpS3Out, inL, Bbig] at hlt ⊢; omega)
    hs3Out_poly (poly_mul hR_poly (poly_const (2 * Bbig)))
    hs3Out_space (budget_natMul hR_space (budget_const (2 * Bbig)))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hRCp := budget_comp_linear hRC_space hn
      have hInp := budget_comp_linear hIn_space hn
      have hi := budget_natDiv hidx (budget_const (2 * Bbig))
      have hoff := budget_natMod hidx (budget_const (2 * Bbig))
      have hA := budget_natAdd (budget_natMul (budget_natAdd hRCp hi) (budget_const Bbig)) hoff
      have hB := budget_natAdd (budget_natAdd (budget_natAdd hInp (budget_const 1))
        (budget_natMul (budget_natAdd (budget_natMul hi hC1p) hCp) (budget_const Bbig)))
        (budget_natSub hoff (budget_const Bbig))
      exact (budget_ite (budget_natLt hoff (budget_const Bbig)) hA hB).of_enc_eq fun _ ↦ by
        dsimp only [inL]; simp only [decide_eq_true_eq])

/-- Repack `A1 ‖ Ared ‖ b1` into `[A1 | Ared] ‖ b1` over `ZMod (p ^ (e + 1))`. -/
private def zpHcatPrepStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bnext := zmodWidth (p ^ (e + 1))
  let rawLen (n : ℕ) : ℕ := R n * C n * Bnext + R n * C n * Bnext + R n * Bnext
  have hBnext_pos : 0 < Bnext := zmodWidth_pos (p ^ (e + 1))
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have h2C_poly := poly_mul (poly_const 2) hC_poly
  have h2C_space := budget_natMul (budget_const 2) hC_space
  StageSpec.rewireConst rawLen (fun n ↦ (R n * (2 * C n) + R n) * Bnext)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if idx < R n * (2 * C n) * Bnext then
        if C n = 0 then rawLen n
        else
          let ij := idx / Bnext
          let b := idx % Bnext
          let i := ij / (2 * C n)
          let j := ij % (2 * C n)
          if j < C n then (i * C n + j) * Bnext + b
          else R n * C n * Bnext + (i * C n + (j - C n)) * Bnext + b
      else
        R n * C n * Bnext + R n * C n * Bnext + (idx - R n * (2 * C n) * Bnext))
    (fun n idx hidx ↦ by
      dsimp only
      split_ifs with h1 h2 h3
      · omega
      · have hij : idx / Bnext < R n * (2 * C n) := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : (idx / Bnext) / (2 * C n) < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hb : idx % Bnext < Bnext := Nat.mod_lt _ hBnext_pos
        have hlt := zp_pair_lt (zp_pair_lt hi h3) hb
        dsimp only [rawLen]; omega
      · have hij : idx / Bnext < R n * (2 * C n) := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : (idx / Bnext) / (2 * C n) < R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : (idx / Bnext) % (2 * C n) < 2 * C n := Nat.mod_lt _ (by omega)
        have hb : idx % Bnext < Bnext := Nat.mod_lt _ hBnext_pos
        have hlt := zp_pair_lt (zp_pair_lt hi (show (idx / Bnext) % (2 * C n) - C n < C n by omega))
          hb
        dsimp only [rawLen]; omega
      · rw [Nat.add_mul] at hidx; dsimp only [rawLen]; omega)
    (poly_add (poly_add (poly_mul hRC_poly (poly_const Bnext))
      (poly_mul hRC_poly (poly_const Bnext))) (poly_mul hR_poly (poly_const Bnext)))
    (poly_mul (poly_add (poly_mul hR_poly h2C_poly) hR_poly) (poly_const Bnext))
    (budget_natAdd (budget_natAdd (budget_natMul hRC_space (budget_const Bnext))
      (budget_natMul hRC_space (budget_const Bnext))) (budget_natMul hR_space (budget_const Bnext)))
    (budget_natMul (budget_natAdd (budget_natMul hR_space h2C_space) hR_space)
      (budget_const Bnext))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hCp := budget_comp_linear hC_space hn
      have h2Cp := budget_natMul (budget_const 2) hCp
      have hRCB := budget_natMul (budget_natMul hRp hCp) (budget_const Bnext)
      have hR2CB := budget_natMul (budget_natMul hRp h2Cp) (budget_const Bnext)
      have hRaw := budget_natAdd (budget_natAdd hRCB hRCB)
        (budget_natMul hRp (budget_const Bnext))
      have hij := budget_natDiv hidx (budget_const Bnext)
      have hb := budget_natMod hidx (budget_const Bnext)
      have hi := budget_natDiv hij h2Cp
      have hj := budget_natMod hij h2Cp
      have hL := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hi hCp) hj)
        (budget_const Bnext)) hb
      have hR' := budget_natAdd (budget_natAdd hRCB (budget_natMul
        (budget_natAdd (budget_natMul hi hCp) (budget_natSub hj hCp)) (budget_const Bnext))) hb
      have hB := budget_natAdd (budget_natAdd hRCB hRCB) (budget_natSub hidx hR2CB)
      exact (budget_ite (budget_natLt hidx hR2CB)
        (budget_ite (budget_natIsZero hCp) hRaw
          (budget_ite (budget_natLt hj hCp) hL hR')) hB).of_enc_eq fun _ ↦ by
        dsimp only [rawLen]; simp only [decide_eq_true_eq])

/-- Step 4 of lifting: produce `[A1 | Ared] ‖ b1` from `zpStep3Stage` output. -/
private def zpNextSysStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hs3Out_poly : ∃ d, ∀ n, zpS3Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs3Out_space :
      ComputableInSpace (zpS3Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  let a1Stage := (zpSliceAKStage p e R C hR_poly hR_space hC_poly hC_space).seq
    ((zmodDivPStage p (e + 1)).fanout (fun n ↦ R n * C n) hRC_poly hRC_space) (by
      unfold zpSliceAKStage
      rw [StageSpec.inLen_fanout, inLen_zmodDivPStage, StageSpec.outLen_rewireConst])
  let sliceA := StageSpec.rewireConst (zpS3Out p e R C) (fun n ↦ R n * C n * Bbig) (fun q ↦ q.2)
    (fun n j hj ↦ by dsimp only [zpS3Out, Bbig] at hj ⊢; rw [Nat.add_mul]; omega)
    hs3Out_poly (poly_mul hRC_poly (poly_const Bbig))
    hs3Out_space (budget_natMul hRC_space (budget_const Bbig)) (ComputableInSpace.snd encNat encNat)
  let aRedStage := sliceA.seq
    ((zmodRedStage p (e + 2) (e + 1) (Nat.le_succ _)).fanout (fun n ↦ R n * C n)
      hRC_poly hRC_space) (by
        dsimp only [sliceA]
        rw [StageSpec.inLen_fanout, inLen_zmodRedStage, StageSpec.outLen_rewireConst])
  let b1Stage := ((zpBDiffPrepStage p e R C hR_poly hR_space hC_poly hC_space).seq
    ((zmodSubStage (p ^ (e + 2))).fanout R hR_poly hR_space) (by
      unfold zpBDiffPrepStage
      rw [StageSpec.inLen_fanout, inLen_zmodSubStage, StageSpec.outLen_rewireConst])).seq
    ((zmodDivPStage p (e + 1)).fanout R hR_poly hR_space) (by
      rw [StageSpec.inLen_fanout, inLen_zmodDivPStage, StageSpec.outLen_seq,
        StageSpec.outLen_fanout, outLen_zmodSubStage])
  let nextRaw := (a1Stage.par aRedStage (by
    dsimp only [a1Stage, aRedStage, sliceA]; unfold zpSliceAKStage
    simp only [StageSpec.inLen_seq, StageSpec.inLen_rewireConst])).par b1Stage (by
      dsimp only [a1Stage, b1Stage]; unfold zpSliceAKStage zpBDiffPrepStage
      simp only [StageSpec.inLen_par, StageSpec.inLen_seq, StageSpec.inLen_rewireConst])
  nextRaw.seq (zpHcatPrepStage p e R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [nextRaw, a1Stage, aRedStage, b1Stage]; unfold zpHcatPrepStage
    simp only [StageSpec.inLen_rewireConst, StageSpec.outLen_par, StageSpec.outLen_seq,
      StageSpec.outLen_fanout, outLen_zmodDivPStage, outLen_zmodRedStage])

private theorem inLen_zpNextSysStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).inLen = zpS3Out p e R C := by
  unfold zpNextSysStage zpSliceAKStage
  simp only [StageSpec.inLen_seq, StageSpec.inLen_par, StageSpec.inLen_rewireConst]

private theorem outLen_zpNextSysStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n * (2 * C n) + R n) * zmodWidth (p ^ (e + 1)) := by
  unfold zpNextSysStage
  rw [StageSpec.outLen_seq]
  unfold zpHcatPrepStage
  rw [StageSpec.outLen_rewireConst]

/-- Single inductive lifting wrapper combining `zpStep1Stage..zpNextSysStage` with any recursive
solver `recSolve` over `ZMod (p ^ (e + 1))`. -/
private def zpIndStepStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length)
    (recSolve : StageSpec)
    (hrecIn : recSolve.inLen = fun n ↦ (R n * (2 * C n) + R n) * zmodWidth (p ^ (e + 1)))
    (hrecOut : recSolve.outLen = fun _ ↦ 1) : StageSpec :=
  let Bbig := zmodWidth (p ^ (e + 2))
  have hIn_space := budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
    (budget_const Bbig)
  have hs3Out_poly : ∃ d, ∀ n, zpS3Out p e R C n ≤ (n + 2) ^ d := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_poly
  have hs3Out_space :
      ComputableInSpace (zpS3Out p e R C) encNat encNat fun n ↦ (encNat n).length := by
    rw [← outLen_zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space]
    exact (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).outLen_space
  let keepSolv := StageSpec.rewireConst (zpS3Out p e R C) (fun _ ↦ 1)
    (fun q ↦ (R q.1 * C q.1 + R q.1) * Bbig)
    (fun n _ _ ↦ by dsimp only [zpS3Out, Bbig]; omega)
    hs3Out_poly (poly_const 1) hs3Out_space (budget_const 1)
    (budget_comp_linear hIn_space (ComputableInSpace.fst encNat encNat))
  let nextSolve := (zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).seq recSolve (by
    rw [hrecIn, outLen_zpNextSysStage])
  let bothBits := keepSolv.par nextSolve (by
    dsimp only [keepSolv, nextSolve]
    rw [StageSpec.inLen_rewireConst, StageSpec.inLen_seq, inLen_zpNextSysStage])
  ((((zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).seq
    (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space) (by
      rw [inLen_zpStep2Stage, outLen_zpStep1Stage])).seq
    (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space) (by
      rw [inLen_zpStep3Stage, StageSpec.outLen_seq, outLen_zpStep2Stage])).seq
    bothBits (by
      dsimp only [bothBits, keepSolv]
      rw [StageSpec.inLen_par, StageSpec.inLen_rewireConst, StageSpec.outLen_seq,
        outLen_zpStep3Stage])).seq
    boolAndStage (by
      dsimp only [bothBits, keepSolv, nextSolve]
      rw [inLen_boolAndStage, StageSpec.outLen_seq, StageSpec.outLen_par,
        StageSpec.outLen_rewireConst, StageSpec.outLen_seq, hrecOut]
      rfl)

private theorem inLen_zpIndStepStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (recSolve hrecIn hrecOut) :
    (zpIndStepStage p e R C hR_poly hR_space hC_poly hC_space recSolve hrecIn hrecOut).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth (p ^ (e + 2)) := by
  unfold zpIndStepStage
  simp only [StageSpec.inLen_seq, inLen_zpStep1Stage]

private theorem outLen_zpIndStepStage (p e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (recSolve hrecIn hrecOut) :
    (zpIndStepStage p e R C hR_poly hR_space hC_poly hC_space recSolve hrecIn hrecOut).outLen =
      fun _ ↦ 1 := by
  unfold zpIndStepStage; rw [StageSpec.outLen_seq, outLen_boolAndStage]

/-- Recursive builder returning `zmodPowSolvableStage` bundled with its input/output widths. -/
private def zmodPowSolvableCore (p : ℕ) :
    ∀ (e : ℕ) (R C : ℕ → ℕ),
      (∃ d, ∀ n, R n ≤ (n + 2) ^ d) →
      ComputableInSpace R encNat encNat (fun n ↦ (encNat n).length) →
      (∃ d, ∀ n, C n ≤ (n + 2) ^ d) →
      ComputableInSpace C encNat encNat (fun n ↦ (encNat n).length) →
      { S : StageSpec //
          S.inLen = (fun n ↦ (R n * C n + R n) * zmodWidth (p ^ (e + 1))) ∧
          S.outLen = fun _ ↦ 1 }
  | 0, R, C, hR_poly, hR_space, hC_poly, hC_space =>
    ⟨zpBaseStage p R C hR_poly hR_space hC_poly hC_space,
      inLen_zpBaseStage p R C hR_poly hR_space hC_poly hC_space,
      outLen_zpBaseStage p R C hR_poly hR_space hC_poly hC_space⟩
  | e + 1, R, C, hR_poly, hR_space, hC_poly, hC_space =>
    let sub := zmodPowSolvableCore p e R (fun n ↦ 2 * C n) hR_poly hR_space
      (poly_mul (poly_const 2) hC_poly) (budget_natMul (budget_const 2) hC_space)
    ⟨zpIndStepStage p e R C hR_poly hR_space hC_poly hC_space sub.val sub.2.1 sub.2.2,
      inLen_zpIndStepStage p e R C hR_poly hR_space hC_poly hC_space sub.val sub.2.1 sub.2.2,
      outLen_zpIndStepStage p e R C hR_poly hR_space hC_poly hC_space sub.val sub.2.1 sub.2.2⟩

/-- `NC^2` linear-system solvability stage over `ZMod (p ^ (e + 1))` (`p` prime, constant `e : ℕ`):
takes `(A, b)` (`(R n * C n + R n) * zmodWidth (p ^ (e + 1))` bits) and outputs `1` bit equal to
`decide (∃ v : Fin (C n) → ZMod (p ^ (e + 1)), A *ᵥ v = b)`. -/
def zmodPowSolvableStage (p : ℕ) (e : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (zmodPowSolvableCore p e R C hR_poly hR_space hC_poly hC_space).val

/-- Input width of `zmodPowSolvableStage`. -/
theorem inLen_zmodPowSolvableStage (p : ℕ) (e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPowSolvableStage p e R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth (p ^ (e + 1)) :=
  (zmodPowSolvableCore p e R C hR_poly hR_space hC_poly hC_space).2.1

/-- Output width of `zmodPowSolvableStage`. -/
theorem outLen_zmodPowSolvableStage (p : ℕ) (e : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPowSolvableStage p e R C hR_poly hR_space hC_poly hC_space).outLen = fun _ ↦ 1 :=
  (zmodPowSolvableCore p e R C hR_poly hR_space hC_poly hC_space).2.2

/-- `NC^2` depth bound for `zmodPowSolvableStage` for every fixed prime power `p ^ (e + 1)`. -/
theorem depth_zmodPowSolvableStage_le (p : ℕ) :
    ∀ (e : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space),
      ∃ D0 : ℕ, ∀ n,
        (zmodPowSolvableStage p e R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
          D0 * (Nat.log 2 n + 1) ^ 2
  | 0, R, C, hR_poly, hR_space, hC_poly, hC_space => by
    obtain ⟨Cr, hCr⟩ := depthBound_zmodUnOpStage (p ^ 1) p (redModP p 0)
    obtain ⟨Cs, hCs⟩ := depth_zmodPivotsCramerKernelStage_le p R C hR_poly hR_space hC_poly hC_space
    refine ⟨Cr + Cs + 1, fun n ↦ ?_⟩
    unfold zmodPowSolvableStage zmodPowSolvableCore zpBaseStage
    simp only [StageSpec.depthBound_seq, StageSpec.depthBound_fanout]
    unfold zpPick0Stage
    simp only [StageSpec.depthBound_rewireConst]
    have h2 := hCs n
    have hpos : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    rw [hCr n]; nlinarith
  | e + 1, R, C, hR_poly, hR_space, hC_poly, hC_space => by
    have hC1_poly := poly_add hC_poly (poly_const 1)
    have hC1_space := budget_natAdd hC_space (budget_const 1)
    have h2C_poly := poly_mul (poly_const 2) hC_poly
    have h2C_space := budget_natMul (budget_const 2) hC_space
    obtain ⟨Crp, hCrp⟩ := depthBound_zmodUnOpStage (p ^ (e + 2)) p (redModP p (e + 1))
    obtain ⟨Csp, hCsp⟩ :=
      depth_zmodPivotsCramerKernelStage_le p R C hR_poly hR_space hC_poly hC_space
    obtain ⟨Clift, hClift⟩ := depthBound_zmodLiftStage p (e + 2)
    obtain ⟨Cmul, hCmul⟩ := depth_zmodMatMulStage_le (p ^ (e + 2)) R C (fun n ↦ C n + 1)
      hR_poly hR_space hC_poly hC_space hC1_poly hC1_space
    obtain ⟨Cdiv, hCdiv⟩ := depthBound_zmodDivPStage p (e + 1)
    obtain ⟨Cred, hCred⟩ := depthBound_zmodRedStage p (e + 2) (e + 1) (Nat.le_succ _)
    obtain ⟨Csub, hCsub⟩ := depthBound_zmodSubStage (p ^ (e + 2))
    obtain ⟨Cand, hCand⟩ := depthBound_boolAndStage
    obtain ⟨Crec, hCrec⟩ := depth_zmodPowSolvableStage_le p e R (fun n ↦ 2 * C n)
      hR_poly hR_space h2C_poly h2C_space
    refine ⟨Crp + Csp + Clift + Cmul + Cdiv + Cred + Csub + Cand + Crec + 12, fun n ↦ ?_⟩
    unfold zmodPowSolvableStage zmodPowSolvableCore
    dsimp only
    unfold zpIndStepStage
    simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_rewireConst]
    unfold zpStep1Stage zpStep2Stage zpStep3Stage zpNextSysStage
    simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_fanout,
      StageSpec.depthBound_rewireConst]
    unfold zpMulPrepStage zpSliceAKStage zpBDiffPrepStage zpHcatPrepStage
    simp only [StageSpec.depthBound_rewireConst]
    have h2 := hCsp n; have h4 := hCmul n
    have h9 : (zmodPowSolvableCore p e R (fun m ↦ 2 * C m) hR_poly hR_space
        h2C_poly h2C_space).val.depthBound n ≤ Crec * (Nat.log 2 n + 1) ^ 2 := hCrec n
    rw [hCrp n, hClift n, hCdiv n, hCred n, hCsub n, hCand n]
    have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hm1 : max 1 (Crp + (zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly
        hC_space).depthBound n) ≤ (Crp + Csp + 1) * (Nat.log 2 n + 1) ^ 2 := by
      apply max_le <;> nlinarith
    have hm2 : max 1 (1 + Clift) ≤ (Clift + 1) * (Nat.log 2 n + 1) ^ 2 := by
      apply max_le <;> nlinarith
    have hm3 : max 1 (1 + (zmodMatMulStage (p ^ (e + 2)) R C (fun m ↦ C m + 1)
        hR_poly hR_space hC_poly hC_space hC1_poly hC1_space).depthBound n) ≤
        (Cmul + 1) * (Nat.log 2 n + 1) ^ 2 := by
      apply max_le <;> nlinarith
    have hm4a : max (max (1 + Cdiv) (1 + Cred)) (1 + Csub + Cdiv) ≤
        (Cdiv + Cred + Csub + 1) * (Nat.log 2 n + 1) ^ 2 := by
      repeat (apply max_le)
      all_goals nlinarith
    have hm4 : max 1 (max (max (1 + Cdiv) (1 + Cred)) (1 + Csub + Cdiv) + 1 +
        (zmodPowSolvableCore p e R (fun m ↦ 2 * C m) hR_poly hR_space h2C_poly
          h2C_space).val.depthBound n) ≤
        (Cdiv + Cred + Csub + Crec + 3) * (Nat.log 2 n + 1) ^ 2 := by
      apply max_le <;> nlinarith
    nlinarith

/-! ### Factored Evaluation of One Lifting Step -/

private theorem eval_zpIndStepStage {p e : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (recSolve : StageSpec) (hrecIn hrecOut)
    (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ (e + 2))))
    (b : Fin (R n) → ZMod (p ^ (e + 2)))
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth (p ^ (e + 2)) →
      x ((i.val * C n + j.val) * zmodWidth (p ^ (e + 2)) + t) =
        zmodToBits (p ^ (e + 2)) (A i j) t)
    (hb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth (p ^ (e + 2)) →
      x ((R n * C n + i.val) * zmodWidth (p ^ (e + 2)) + t) =
        zmodToBits (p ^ (e + 2)) (b i) t)
    (hrecEval : ∀ (y : ℕ → Bool)
      (A' : Matrix (Fin (R n)) (Fin (2 * C n)) (ZMod (p ^ (e + 1))))
      (b' : Fin (R n) → ZMod (p ^ (e + 1))),
      (∀ (i : Fin (R n)) (j : Fin (2 * C n)) (t : ℕ), t < zmodWidth (p ^ (e + 1)) →
        y ((i.val * (2 * C n) + j.val) * zmodWidth (p ^ (e + 1)) + t) =
          zmodToBits (p ^ (e + 1)) (A' i j) t) →
      (∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth (p ^ (e + 1)) →
        y ((R n * (2 * C n) + i.val) * zmodWidth (p ^ (e + 1)) + t) =
          zmodToBits (p ^ (e + 1)) (b' i) t) →
      (recSolve.eval n y 0 = true ↔ ∃ v : Fin (2 * C n) → ZMod (p ^ (e + 1)), A' *ᵥ v = b')) :
    (zpIndStepStage p e R C hR_poly hR_space hC_poly hC_space recSolve hrecIn hrecOut).eval n x 0 =
      true ↔ ∃ v : Fin (C n) → ZMod (p ^ (e + 2)), A *ᵥ v = b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ (e + 2)) := ⟨(pow_pos hp.pos (e + 2)).ne'⟩
  have : NeZero (p ^ (e + 1)) := ⟨(pow_pos hp.pos (e + 1)).ne'⟩
  let Ap : Matrix (Fin (R n)) (Fin (C n)) (ZMod p) := A.map (redModP p (e + 1))
  let bp : Fin (R n) → ZMod p := fun i ↦ redModP p (e + 1) (b i)
  let x0 : Fin (C n) → ZMod p := cramerParticularSol Ap bp
  let Kmat : Matrix (Fin (C n)) (Fin (C n)) (ZMod p) := kernelBasisMatrix Ap
  let lift (z : ZMod p) : ZMod (p ^ (e + 2)) := (z.val : ZMod (p ^ (e + 2)))
  let x0L : Fin (C n) → ZMod (p ^ (e + 2)) := fun j ↦ lift (x0 j)
  let KL : Matrix (Fin (C n)) (Fin (C n)) (ZMod (p ^ (e + 2))) := Kmat.map lift
  let redE : ZMod (p ^ (e + 2)) →+* ZMod (p ^ (e + 1)) :=
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ (e + 1))) (ZMod (p ^ (e + 1)))
  let divP (z : ZMod (p ^ (e + 2))) : ZMod (p ^ (e + 1)) :=
    ((z.val / p : ℕ) : ZMod (p ^ (e + 1)))
  let A1 : Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ (e + 1))) := (A * KL).map divP
  let Ared : Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ (e + 1))) := A.map redE
  let b1 : Fin (R n) → ZMod (p ^ (e + 1)) := fun i ↦ divP ((b - A *ᵥ x0L) i)
  let KLx0 : Matrix (Fin (C n)) (Fin (C n + 1)) (ZMod (p ^ (e + 2))) :=
    fun i j ↦ if h : j.val < C n then KL i ⟨j.val, h⟩ else x0L i
  let Mprod : Matrix (Fin (R n)) (Fin (C n + 1)) (ZMod (p ^ (e + 2))) := A * KLx0
  have hMprod_col (i : Fin (R n)) (j : Fin (C n)) :
      Mprod i ⟨j.val, by omega⟩ = (A * KL) i j := by
    change ∑ k : Fin (C n), A i k * KLx0 k ⟨j.val, by omega⟩ = ∑ k : Fin (C n), A i k * KL k j
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [KLx0, j.isLt]
  have hMprod_last (i : Fin (R n)) :
      Mprod i ⟨C n, Nat.lt_succ_self (C n)⟩ = (A *ᵥ x0L) i := by
    change ∑ k : Fin (C n), A i k * KLx0 k ⟨C n, Nat.lt_succ_self (C n)⟩ =
      ∑ k : Fin (C n), A i k * x0L k
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [KLx0]
  -- Evaluate `y1 = zpStep1Stage.eval n x`.
  set y1 := (zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).eval n x
  have hredP_eval :
      (∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth p →
        ((zmodUnOpStage (p ^ (e + 2)) p (redModP p (e + 1))).fanout (fun m ↦ R m * C m + R m)
          (poly_add (poly_mul hR_poly hC_poly) hR_poly)
          (budget_natAdd (budget_natMul hR_space hC_space) hR_space)).eval n x
          ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (Ap i j) t) ∧
      (∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth p →
        ((zmodUnOpStage (p ^ (e + 2)) p (redModP p (e + 1))).fanout (fun m ↦ R m * C m + R m)
          (poly_add (poly_mul hR_poly hC_poly) hR_poly)
          (budget_natAdd (budget_natMul hR_space hC_space) hR_space)).eval n x
          ((R n * C n + i.val) * zmodWidth p + t) = zmodToBits p (bp i) t) := by
    constructor
    · intro i j t ht
      have hij : i.val * C n + j.val < R n * C n + R n :=
        lt_of_lt_of_le (zp_pair_lt i.isLt j.isLt) (Nat.le_add_right _ _)
      have hfan : (i.val * C n + j.val) * zmodWidth p + t =
          (i.val * C n + j.val) * (zmodUnOpStage (p ^ (e + 2)) p (redModP p (e + 1))).outLen n +
            t := by rw [outLen_zmodUnOpStage]
      rw [hfan, StageSpec.eval_fanout (fun m ↦ R m * C m + R m) _ _ _ n x hij
        (by rw [outLen_zmodUnOpStage]; exact ht)]
      refine eval_zmodUnOpStage (redModP p (e + 1)) n _ (A i j) (fun u hu ↦ ?_) ht
      rw [inLen_zmodUnOpStage]; exact hA i j u hu
    · intro i t ht
      have hi : R n * C n + i.val < R n * C n + R n := by omega
      have hfan : (R n * C n + i.val) * zmodWidth p + t =
          (R n * C n + i.val) * (zmodUnOpStage (p ^ (e + 2)) p (redModP p (e + 1))).outLen n +
            t := by rw [outLen_zmodUnOpStage]
      rw [hfan, StageSpec.eval_fanout (fun m ↦ R m * C m + R m) _ _ _ n x hi
        (by rw [outLen_zmodUnOpStage]; exact ht)]
      refine eval_zmodUnOpStage (redModP p (e + 1)) n _ (b i) (fun u hu ↦ ?_) ht
      rw [inLen_zmodUnOpStage]; exact hb i u hu
  obtain ⟨hP_solv, hP_x0, hP_K⟩ :=
    eval_zmodPivotsCramerKernelStage R C hR_poly hR_space hC_poly hC_space n _ Ap bp
      hredP_eval.1 hredP_eval.2
  have hy1_in (k : ℕ) (hk : k < (R n * C n + R n) * zmodWidth (p ^ (e + 2))) : y1 k = x k := by
    dsimp only [y1]; unfold zpStep1Stage
    rw [StageSpec.eval_par _ _ _ n x (by rw [StageSpec.outLen_rewireConst]; omega)]
    simp only [StageSpec.outLen_rewireConst, hk, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hk]
    simp only [hk, ↓reduceIte]
  have hy1_solv :
      y1 ((R n * C n + R n) * zmodWidth (p ^ (e + 2))) = true ↔
        ∃ v : Fin (C n) → ZMod p, Ap *ᵥ v = bp := by
    dsimp only [y1]; unfold zpStep1Stage
    rw [StageSpec.eval_par _ _ _ n x (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
        outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst, lt_self_iff_false, ↓reduceIte, Nat.sub_self]
    rw [StageSpec.eval_seq _ _ _ n x
      (by rw [outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
    exact hP_solv
  have hy1_x0 (j : Fin (C n)) (t : ℕ) (ht : t < zmodWidth p) :
      y1 ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + j.val * zmodWidth p + t) =
        zmodToBits p (x0 j) t := by
    have hlt : j.val * zmodWidth p + t < C n * zmodWidth p := zp_pair_lt j.isLt ht
    dsimp only [y1]; unfold zpStep1Stage
    rw [StageSpec.eval_par _ _ _ n x (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
        outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + j.val * zmodWidth p + t <
        (R n * C n + R n) * zmodWidth (p ^ (e + 2))) by omega, ↓reduceIte,
      show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + j.val * zmodWidth p + t -
        (R n * C n + R n) * zmodWidth (p ^ (e + 2)) = 1 + j.val * zmodWidth p + t by omega]
    rw [StageSpec.eval_seq _ _ _ n x
      (by rw [outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
    exact hP_x0 j t ht
  have hy1_K (i j : Fin (C n)) (t : ℕ) (ht : t < zmodWidth p) :
      y1 ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth p +
        (i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (Kmat i j) t := by
    have hlt : (i.val * C n + j.val) * zmodWidth p + t < C n * C n * zmodWidth p :=
      zp_pair_lt (zp_pair_lt i.isLt j.isLt) ht
    dsimp only [y1]; unfold zpStep1Stage
    rw [StageSpec.eval_par _ _ _ n x (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq,
        outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth p +
        (i.val * C n + j.val) * zmodWidth p + t <
          (R n * C n + R n) * zmodWidth (p ^ (e + 2))) by omega, ↓reduceIte,
      show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth p +
        (i.val * C n + j.val) * zmodWidth p + t -
          (R n * C n + R n) * zmodWidth (p ^ (e + 2)) =
        1 + C n * zmodWidth p + (i.val * C n + j.val) * zmodWidth p + t by omega]
    rw [StageSpec.eval_seq _ _ _ n x
      (by rw [outLen_zmodPivotsCramerKernelStage]; dsimp only; omega)]
    exact hP_K i j t ht
  -- Evaluate `y2 = zpStep2Stage.eval n y1`.
  set y2 := (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space).eval n y1
  have hy2_ab (k : ℕ) (hk : k < (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) :
      y2 k = y1 k := by
    dsimp only [y2]; unfold zpStep2Stage
    rw [StageSpec.eval_par _ _ _ n y1 (by rw [StageSpec.outLen_rewireConst]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst, hk, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y1 hk]
    simp only [show k < zpS1Out p e R C n by dsimp only [zpS1Out]; omega, ↓reduceIte]
  have hy2_x0L (j : Fin (C n)) (t : ℕ) (ht : t < zmodWidth (p ^ (e + 2))) :
      y2 ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + j.val * zmodWidth (p ^ (e + 2)) + t) =
        zmodToBits (p ^ (e + 2)) (x0L j) t := by
    have hloc : j.val * zmodWidth (p ^ (e + 2)) + t <
        (C n + C n * C n) * zmodWidth (p ^ (e + 2)) :=
      zp_pair_lt (show j.val < C n + C n * C n by omega) ht
    dsimp only [y2]; unfold zpStep2Stage
    rw [StageSpec.eval_par _ _ _ n y1 (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodLiftStage]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
        j.val * zmodWidth (p ^ (e + 2)) + t <
          (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) by omega, ↓reduceIte,
      show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
        j.val * zmodWidth (p ^ (e + 2)) + t -
          ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) =
        j.val * zmodWidth (p ^ (e + 2)) + t by omega]
    rw [StageSpec.eval_seq _ _ _ n y1
      (by rw [StageSpec.outLen_fanout, outLen_zmodLiftStage]; exact hloc)]
    have hfan : j.val * zmodWidth (p ^ (e + 2)) + t =
        j.val * (zmodLiftStage p (e + 2)).outLen n + t := by
      rw [outLen_zmodLiftStage]
    rw [hfan, StageSpec.eval_fanout (fun m ↦ C m + C m * C m) _ _ _ n _ (by omega)
      (by rw [outLen_zmodLiftStage]; exact ht)]
    refine eval_zmodLiftStage (e + 2) n _ (x0 j) (fun u hu ↦ ?_) ht
    rw [inLen_zmodLiftStage]
    have hlocp : j.val * zmodWidth p + u < (C n + C n * C n) * zmodWidth p :=
      zp_pair_lt (show j.val < C n + C n * C n by omega) hu
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y1 hlocp]
    simp only [← Nat.add_assoc, show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
      j.val * zmodWidth p + u < zpS1Out p e R C n by
        dsimp only [zpS1Out]; rw [Nat.add_mul (C n)] at hlocp; omega, ↓reduceIte]
    exact hy1_x0 j u hu
  have hy2_KL (i j : Fin (C n)) (t : ℕ) (ht : t < zmodWidth (p ^ (e + 2))) :
      y2 ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth (p ^ (e + 2)) +
        (i.val * C n + j.val) * zmodWidth (p ^ (e + 2)) + t) =
        zmodToBits (p ^ (e + 2)) (KL i j) t := by
    have hij : i.val * C n + j.val < C n * C n := zp_pair_lt i.isLt j.isLt
    have hloc : (C n + (i.val * C n + j.val)) * zmodWidth (p ^ (e + 2)) + t <
        (C n + C n * C n) * zmodWidth (p ^ (e + 2)) :=
      zp_pair_lt (by omega) ht
    dsimp only [y2]; unfold zpStep2Stage
    rw [StageSpec.eval_par _ _ _ n y1 (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodLiftStage]
      dsimp only
      rw [Nat.add_mul (C n)] at hloc; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth (p ^ (e + 2)) +
        (i.val * C n + j.val) * zmodWidth (p ^ (e + 2)) + t <
          (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) by omega, ↓reduceIte,
      show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth (p ^ (e + 2)) +
        (i.val * C n + j.val) * zmodWidth (p ^ (e + 2)) + t -
          ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) =
        (C n + (i.val * C n + j.val)) * zmodWidth (p ^ (e + 2)) + t by
          rw [Nat.add_mul (C n)]; omega]
    rw [StageSpec.eval_seq _ _ _ n y1
      (by rw [StageSpec.outLen_fanout, outLen_zmodLiftStage]; exact hloc)]
    have hfan : (C n + (i.val * C n + j.val)) * zmodWidth (p ^ (e + 2)) + t =
        (C n + (i.val * C n + j.val)) * (zmodLiftStage p (e + 2)).outLen n + t := by
      rw [outLen_zmodLiftStage]
    rw [hfan, StageSpec.eval_fanout (fun m ↦ C m + C m * C m) _ _ _ n _ (by omega)
      (by rw [outLen_zmodLiftStage]; exact ht)]
    refine eval_zmodLiftStage (e + 2) n _ (Kmat i j) (fun u hu ↦ ?_) ht
    rw [inLen_zmodLiftStage]
    have hlocp : (C n + (i.val * C n + j.val)) * zmodWidth p + u <
        (C n + C n * C n) * zmodWidth p :=
      zp_pair_lt (by omega) hu
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y1 hlocp]
    rw [show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
      ((C n + (i.val * C n + j.val)) * zmodWidth p + u) =
      (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth p +
        (i.val * C n + j.val) * zmodWidth p + u by rw [Nat.add_mul (C n)]; omega]
    have hlt1 : (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 + C n * zmodWidth p +
        (i.val * C n + j.val) * zmodWidth p + u < zpS1Out p e R C n := by
      have hK : (i.val * C n + j.val) * zmodWidth p + u < C n * C n * zmodWidth p :=
        zp_pair_lt (zp_pair_lt i.isLt j.isLt) hu
      dsimp only [zpS1Out]; omega
    simp only [hlt1, ↓reduceIte]
    exact hy1_K i j u hu
  -- Evaluate `y3 = zpStep3Stage.eval n y2`.
  set y3 := (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).eval n y2
  have hy3_ab (k : ℕ) (hk : k < (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) :
      y3 k = y1 k := by
    dsimp only [y3]; unfold zpStep3Stage
    rw [StageSpec.eval_par _ _ _ n y2 (by rw [StageSpec.outLen_rewireConst]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst, hk, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2 hk]
    simp only [show k < zpS2Out p e R C n by dsimp only [zpS2Out]; omega, ↓reduceIte]
    exact hy2_ab k hk
  have hy3_M (i : Fin (R n)) (j : Fin (C n + 1)) (t : ℕ) (ht : t < zmodWidth (p ^ (e + 2))) :
      y3 ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
        (i.val * (C n + 1) + j.val) * zmodWidth (p ^ (e + 2)) + t) =
        zmodToBits (p ^ (e + 2)) (Mprod i j) t := by
    have hloc : (i.val * (C n + 1) + j.val) * zmodWidth (p ^ (e + 2)) + t <
        R n * (C n + 1) * zmodWidth (p ^ (e + 2)) :=
      zp_pair_lt (zp_pair_lt i.isLt j.isLt) ht
    dsimp only [y3]; unfold zpStep3Stage
    rw [StageSpec.eval_par _ _ _ n y2 (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, outLen_zmodMatMulStage]
      dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst,
      show ¬((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
        (i.val * (C n + 1) + j.val) * zmodWidth (p ^ (e + 2)) + t <
          (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) by omega, ↓reduceIte,
      show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
        (i.val * (C n + 1) + j.val) * zmodWidth (p ^ (e + 2)) + t -
          ((R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1) =
        (i.val * (C n + 1) + j.val) * zmodWidth (p ^ (e + 2)) + t by omega]
    rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatMulStage]; exact hloc)]
    refine eval_zmodMatMulStage R C (fun m ↦ C m + 1) hR_poly hR_space hC_poly hC_space
      (poly_add hC_poly (poly_const 1)) (budget_natAdd hC_space (budget_const 1)) n _ A KLx0
      (fun a c u hu ↦ ?_) (fun a c u hu ↦ ?_) i j ht
    · have hl : (a.val * C n + c.val) * zmodWidth (p ^ (e + 2)) + u <
          R n * C n * zmodWidth (p ^ (e + 2)) :=
        zp_pair_lt (zp_pair_lt a.isLt c.isLt) hu
      unfold zpMulPrepStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2
        (by rw [Nat.add_mul (R n * C n)]; omega)]
      simp only [hl, ↓reduceIte,
        show (a.val * C n + c.val) * zmodWidth (p ^ (e + 2)) + u < zpS2Out p e R C n by
          dsimp only [zpS2Out]; rw [Nat.add_mul (R n * C n)]; omega]
      rw [hy2_ab _ (by rw [Nat.add_mul (R n * C n)]; omega),
        hy1_in _ (by rw [Nat.add_mul (R n * C n)]; omega)]
      exact hA a c u hu
    · have hl : (a.val * (C n + 1) + c.val) * zmodWidth (p ^ (e + 2)) + u <
          C n * (C n + 1) * zmodWidth (p ^ (e + 2)) :=
        zp_pair_lt (zp_pair_lt a.isLt c.isLt) hu
      have htot : (R n * C n + a.val * (C n + 1) + c.val) * zmodWidth (p ^ (e + 2)) + u =
          R n * C n * zmodWidth (p ^ (e + 2)) +
            ((a.val * (C n + 1) + c.val) * zmodWidth (p ^ (e + 2)) + u) := by ring
      rw [htot]
      unfold zpMulPrepStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2
        (by rw [Nat.add_mul (R n * C n)]; omega)]
      simp only [show ¬(R n * C n * zmodWidth (p ^ (e + 2)) +
          ((a.val * (C n + 1) + c.val) * zmodWidth (p ^ (e + 2)) + u) <
            R n * C n * zmodWidth (p ^ (e + 2))) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        zp_mul_add_div hu, zp_mul_add_mod hu, zp_mul_add_div c.isLt, zp_mul_add_mod c.isLt, KLx0]
      by_cases hc : c.val < C n
      · have hlK : (a.val * C n + c.val) * zmodWidth (p ^ (e + 2)) + u <
            C n * C n * zmodWidth (p ^ (e + 2)) :=
          zp_pair_lt (zp_pair_lt a.isLt hc) hu
        simp only [hc, ↓reduceIte, ↓reduceDIte,
          show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
            C n * zmodWidth (p ^ (e + 2)) + (a.val * C n + c.val) * zmodWidth (p ^ (e + 2)) + u <
              zpS2Out p e R C n by dsimp only [zpS2Out]; rw [Nat.add_mul (C n)]; omega]
        exact hy2_KL a ⟨c.val, hc⟩ u hu
      · have hlX : a.val * zmodWidth (p ^ (e + 2)) + u < C n * zmodWidth (p ^ (e + 2)) :=
          zp_pair_lt a.isLt hu
        simp only [hc, ↓reduceIte, ↓reduceDIte,
          show (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
            a.val * zmodWidth (p ^ (e + 2)) + u < zpS2Out p e R C n by
              dsimp only [zpS2Out]; rw [Nat.add_mul (C n)]; omega]
        exact hy2_x0L a u hu
  -- Evaluate `zpNextSysStage` on `y3` to `[A1 | Ared] ‖ b1`.
  have hnext_A (i : Fin (R n)) (j : Fin (2 * C n)) (t : ℕ) (ht : t < zmodWidth (p ^ (e + 1))) :
      (zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).eval n y3
        ((i.val * (2 * C n) + j.val) * zmodWidth (p ^ (e + 1)) + t) =
        zmodToBits (p ^ (e + 1)) (hcatMat A1 Ared i j) t := by
    have hC_pos : 0 < C n := by have := j.isLt; omega
    have hl : (i.val * (2 * C n) + j.val) * zmodWidth (p ^ (e + 1)) + t <
        R n * (2 * C n) * zmodWidth (p ^ (e + 1)) :=
      zp_pair_lt (zp_pair_lt i.isLt j.isLt) ht
    have hpos : (i.val * (2 * C n) + j.val) * zmodWidth (p ^ (e + 1)) + t <
        (R n * (2 * C n) + R n) * zmodWidth (p ^ (e + 1)) := by
      rw [Nat.add_mul (R n * (2 * C n))]; omega
    unfold zpNextSysStage
    rw [StageSpec.eval_seq _ _ _ n y3
      (by unfold zpHcatPrepStage; rw [StageSpec.outLen_rewireConst]; exact hpos)]
    unfold zpHcatPrepStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hpos]
    simp only [hl, show C n ≠ 0 by omega, ↓reduceIte, zp_mul_add_div ht, zp_mul_add_mod ht,
      zp_mul_add_div j.isLt, zp_mul_add_mod j.isLt, hcatMat]
    by_cases hj : j.val < C n
    · have hijC : i.val * C n + j.val < R n * C n := zp_pair_lt i.isLt hj
      have hlC : (i.val * C n + j.val) * zmodWidth (p ^ (e + 1)) + t <
          R n * C n * zmodWidth (p ^ (e + 1)) := zp_pair_lt hijC ht
      simp only [hj, ↓reduceIte, ↓reduceDIte,
        show (i.val * C n + j.val) * zmodWidth (p ^ (e + 1)) + t <
          R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) +
            R n * zmodWidth (p ^ (e + 1)) by omega]
      rw [StageSpec.eval_par _ _ _ n y3 (by
        simp only [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_fanout,
          outLen_zmodDivPStage, outLen_zmodRedStage]; omega)]
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodDivPStage, outLen_zmodRedStage,
        show (i.val * C n + j.val) * zmodWidth (p ^ (e + 1)) + t <
          R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) by omega,
        ↓reduceIte]
      rw [StageSpec.eval_par _ _ _ n y3 (by
        simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodDivPStage,
          outLen_zmodRedStage]; omega)]
      simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodDivPStage, hlC,
        ↓reduceIte]
      rw [StageSpec.eval_seq _ _ _ n y3
        (by rw [StageSpec.outLen_fanout, outLen_zmodDivPStage]; exact hlC)]
      have hfan : (i.val * C n + j.val) * zmodWidth (p ^ (e + 1)) + t =
          (i.val * C n + j.val) * (zmodDivPStage p (e + 1)).outLen n + t := by
        rw [outLen_zmodDivPStage]
      rw [hfan, StageSpec.eval_fanout (fun m ↦ R m * C m) _ _ _ n _ hijC
        (by rw [outLen_zmodDivPStage]; exact ht)]
      refine eval_zmodDivPStage (e + 1) n _ ((A * KL) i ⟨j.val, hj⟩) (fun u hu ↦ ?_) ht
      rw [inLen_zmodDivPStage]
      have hlBig : (i.val * C n + j.val) * zmodWidth (p ^ (e + 2)) + u <
          R n * C n * zmodWidth (p ^ (e + 2)) := zp_pair_lt hijC hu
      unfold zpSliceAKStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y3 hlBig]
      have hlt3 : (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
          (i.val * (C n + 1) + j.val) * zmodWidth (p ^ (e + 2)) + u < zpS3Out p e R C n := by
        have hu' : u < zmodWidth (p ^ (e + 2)) := hu
        have hltM := zp_pair_lt (zp_pair_lt i.isLt (show j.val < C n + 1 by omega)) hu'
        dsimp only [zpS3Out]; omega
      simp only [show R n * C n ≠ 0 by have := i.isLt; exact Nat.mul_ne_zero (by omega) (by omega),
        ↓reduceIte, zp_mul_add_div hu, zp_mul_add_mod hu, zp_mul_add_div hj, zp_mul_add_mod hj,
        hlt3]
      rw [← hMprod_col i ⟨j.val, hj⟩]
      exact hy3_M i ⟨j.val, by omega⟩ u hu
    · have hjC : j.val - C n < C n := by omega
      have hijC : i.val * C n + (j.val - C n) < R n * C n := zp_pair_lt i.isLt hjC
      have hlC : (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t <
          R n * C n * zmodWidth (p ^ (e + 1)) := zp_pair_lt hijC ht
      simp only [hj, ↓reduceIte, ↓reduceDIte,
        show R n * C n * zmodWidth (p ^ (e + 1)) +
          (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t <
          R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) +
            R n * zmodWidth (p ^ (e + 1)) by omega]
      rw [StageSpec.eval_par _ _ _ n y3 (by
        simp only [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_fanout,
          outLen_zmodDivPStage, outLen_zmodRedStage]; omega)]
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodDivPStage, outLen_zmodRedStage,
        show R n * C n * zmodWidth (p ^ (e + 1)) +
          (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t <
          R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) by omega,
        ↓reduceIte]
      rw [StageSpec.eval_par _ _ _ n y3 (by
        simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodDivPStage,
          outLen_zmodRedStage]; omega)]
      simp only [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodDivPStage,
        show ¬(R n * C n * zmodWidth (p ^ (e + 1)) +
          (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t <
            R n * C n * zmodWidth (p ^ (e + 1))) by omega, ↓reduceIte,
        show R n * C n * zmodWidth (p ^ (e + 1)) +
          (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t -
            R n * C n * zmodWidth (p ^ (e + 1)) =
          (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t by omega]
      rw [StageSpec.eval_seq _ _ _ n y3
        (by rw [StageSpec.outLen_fanout, outLen_zmodRedStage]; exact hlC)]
      have hfan : (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 1)) + t =
          (i.val * C n + (j.val - C n)) *
            (zmodRedStage p (e + 2) (e + 1) (Nat.le_succ _)).outLen n + t := by
        rw [outLen_zmodRedStage]
      rw [hfan, StageSpec.eval_fanout (fun m ↦ R m * C m) _ _ _ n _ hijC
        (by rw [outLen_zmodRedStage]; exact ht)]
      refine eval_zmodRedStage (e + 2) (e + 1) (Nat.le_succ _) n _ (A i ⟨j.val - C n, hjC⟩)
        (fun u hu ↦ ?_) ht
      rw [inLen_zmodRedStage]
      have hlBig : (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 2)) + u <
          R n * C n * zmodWidth (p ^ (e + 2)) := zp_pair_lt hijC hu
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y3 hlBig]
      simp only [show (i.val * C n + (j.val - C n)) * zmodWidth (p ^ (e + 2)) + u <
        zpS3Out p e R C n by dsimp only [zpS3Out]; rw [Nat.add_mul (R n * C n)]; omega, ↓reduceIte]
      rw [hy3_ab _ (by rw [Nat.add_mul (R n * C n)]; omega),
        hy1_in _ (by rw [Nat.add_mul (R n * C n)]; omega)]
      exact hA i ⟨j.val - C n, hjC⟩ u hu
  have hnext_b (i : Fin (R n)) (t : ℕ) (ht : t < zmodWidth (p ^ (e + 1))) :
      (zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).eval n y3
        ((R n * (2 * C n) + i.val) * zmodWidth (p ^ (e + 1)) + t) =
        zmodToBits (p ^ (e + 1)) (b1 i) t := by
    have hiB : i.val * zmodWidth (p ^ (e + 1)) + t < R n * zmodWidth (p ^ (e + 1)) :=
      zp_pair_lt i.isLt ht
    have htot : (R n * (2 * C n) + i.val) * zmodWidth (p ^ (e + 1)) + t =
        R n * (2 * C n) * zmodWidth (p ^ (e + 1)) +
          (i.val * zmodWidth (p ^ (e + 1)) + t) := by ring
    have hpos : R n * (2 * C n) * zmodWidth (p ^ (e + 1)) +
        (i.val * zmodWidth (p ^ (e + 1)) + t) <
        (R n * (2 * C n) + R n) * zmodWidth (p ^ (e + 1)) := by
      rw [Nat.add_mul (R n * (2 * C n))]; omega
    unfold zpNextSysStage
    rw [htot, StageSpec.eval_seq _ _ _ n y3
      (by unfold zpHcatPrepStage; rw [StageSpec.outLen_rewireConst]; exact hpos)]
    unfold zpHcatPrepStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hpos]
    simp only [show ¬(R n * (2 * C n) * zmodWidth (p ^ (e + 1)) +
        (i.val * zmodWidth (p ^ (e + 1)) + t) < R n * (2 * C n) * zmodWidth (p ^ (e + 1))) by
          omega, ↓reduceIte, Nat.add_sub_cancel_left,
      show R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) +
        (i.val * zmodWidth (p ^ (e + 1)) + t) <
        R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) +
          R n * zmodWidth (p ^ (e + 1)) by omega]
    rw [StageSpec.eval_par _ _ _ n y3 (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodDivPStage, outLen_zmodRedStage]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_seq, StageSpec.outLen_fanout,
      outLen_zmodDivPStage, outLen_zmodRedStage,
      show ¬(R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1)) +
        (i.val * zmodWidth (p ^ (e + 1)) + t) <
        R n * C n * zmodWidth (p ^ (e + 1)) + R n * C n * zmodWidth (p ^ (e + 1))) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [StageSpec.eval_seq _ _ _ n y3
      (by rw [StageSpec.outLen_fanout, outLen_zmodDivPStage]; exact hiB)]
    have hfanD : i.val * zmodWidth (p ^ (e + 1)) + t =
        i.val * (zmodDivPStage p (e + 1)).outLen n + t := by
      rw [outLen_zmodDivPStage]
    rw [hfanD, StageSpec.eval_fanout R _ _ _ n _ i.isLt
      (by rw [outLen_zmodDivPStage]; exact ht)]
    refine eval_zmodDivPStage (e + 1) n _ ((b - A *ᵥ x0L) i) (fun u hu ↦ ?_) ht
    rw [inLen_zmodDivPStage]
    have hiBig : i.val * zmodWidth (p ^ (e + 2)) + u < R n * zmodWidth (p ^ (e + 2)) :=
      zp_pair_lt i.isLt hu
    rw [StageSpec.eval_seq _ _ _ n y3
      (by rw [StageSpec.outLen_fanout, outLen_zmodSubStage]; exact hiBig)]
    have hfanS : i.val * zmodWidth (p ^ (e + 2)) + u =
        i.val * (zmodSubStage (p ^ (e + 2))).outLen n + u := by
      rw [outLen_zmodSubStage]
    rw [hfanS, StageSpec.eval_fanout R _ _ _ n _ i.isLt
      (by rw [outLen_zmodSubStage]; exact hu)]
    refine eval_zmodSubStage n _ (b i) ((A *ᵥ x0L) i) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hu
    · rw [inLen_zmodSubStage]
      have hp : i.val * (2 * zmodWidth (p ^ (e + 2))) + s <
          R n * (2 * zmodWidth (p ^ (e + 2))) := zp_pair_lt i.isLt (by omega)
      unfold zpBDiffPrepStage
      rw [StageSpec.eval_rewireConst _ (fun m ↦ R m * (2 * zmodWidth (p ^ (e + 2))))
        _ _ _ _ _ _ _ n y3 hp]
      have hlt_in : (R n * C n + i.val) * zmodWidth (p ^ (e + 2)) + s <
          (R n * C n + R n) * zmodWidth (p ^ (e + 2)) :=
        zp_pair_lt (show R n * C n + i.val < R n * C n + R n by omega) hs
      simp only [zp_mul_add_div (by omega : s < 2 * zmodWidth (p ^ (e + 2))),
        zp_mul_add_mod (by omega : s < 2 * zmodWidth (p ^ (e + 2))), hs, ↓reduceIte,
        show (R n * C n + i.val) * zmodWidth (p ^ (e + 2)) + s < zpS3Out p e R C n by
          dsimp only [zpS3Out]; omega]
      rw [hy3_ab _ (by omega), hy1_in _ hlt_in]
      exact hb i s hs
    · rw [inLen_zmodSubStage]
      have hp : i.val * (2 * zmodWidth (p ^ (e + 2))) + (zmodWidth (p ^ (e + 2)) + s) <
          R n * (2 * zmodWidth (p ^ (e + 2))) := zp_pair_lt i.isLt (by omega)
      unfold zpBDiffPrepStage
      rw [StageSpec.eval_rewireConst _ (fun m ↦ R m * (2 * zmodWidth (p ^ (e + 2))))
        _ _ _ _ _ _ _ n y3 hp]
      have hlt3 : (R n * C n + R n) * zmodWidth (p ^ (e + 2)) + 1 +
          (i.val * (C n + 1) + C n) * zmodWidth (p ^ (e + 2)) + s < zpS3Out p e R C n := by
        have hltM := zp_pair_lt (zp_pair_lt i.isLt (show C n < C n + 1 by omega)) hs
        dsimp only [zpS3Out]; omega
      simp only [zp_mul_add_div (by omega : zmodWidth (p ^ (e + 2)) + s <
          2 * zmodWidth (p ^ (e + 2))),
        zp_mul_add_mod (by omega : zmodWidth (p ^ (e + 2)) + s < 2 * zmodWidth (p ^ (e + 2))),
        show ¬(zmodWidth (p ^ (e + 2)) + s < zmodWidth (p ^ (e + 2))) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left, hlt3]
      rw [← hMprod_last i]
      exact hy3_M i ⟨C n, Nat.lt_succ_self (C n)⟩ s hs
  -- Assemble the final `boolAndStage`.
  unfold zpIndStepStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_boolAndStage]; exact Nat.zero_lt_one),
    eval_boolAndStage, Bool.and_eq_true]
  refine (and_congr
    (c := ∃ v : Fin (C n) → ZMod p, Ap *ᵥ v = bp)
    (d := ∃ v : Fin (2 * C n) → ZMod (p ^ (e + 1)), hcatMat A1 Ared *ᵥ v = b1) ?_ ?_).trans ?_
  · rw [StageSpec.eval_seq _ _ _ n x (by
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq, hrecOut]
      dsimp only; omega)]
    rw [StageSpec.eval_par _ _ _ n _ (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, hrecOut]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst, Nat.zero_lt_one, ↓reduceIte]
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ (by omega)]
    have hin3 : (R n * C n + R n) * zmodWidth (p ^ (e + 2)) < zpS3Out p e R C n := by
      dsimp only [zpS3Out]; omega
    simp only [hin3, ↓reduceIte]
    rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_zpStep3Stage]; exact hin3)]
    have hstep3_eq : (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space).eval n
        (((zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).seq
          (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space) (by
            rw [inLen_zpStep2Stage, outLen_zpStep1Stage])).eval n x)
          ((R n * C n + R n) * zmodWidth (p ^ (e + 2))) =
        y3 ((R n * C n + R n) * zmodWidth (p ^ (e + 2))) := by
      refine StageSpec.eval_congr _ n (fun j hj ↦ ?_) _
      rw [inLen_zpStep3Stage] at hj
      exact StageSpec.eval_seq _ _ _ n x (by rw [outLen_zpStep2Stage]; exact hj)
    rw [hstep3_eq, hy3_ab _ (by omega)]
    exact hy1_solv
  · rw [StageSpec.eval_seq _ _ _ n x (by
      rw [StageSpec.outLen_par, StageSpec.outLen_rewireConst, StageSpec.outLen_seq, hrecOut]
      dsimp only; omega)]
    rw [StageSpec.eval_par _ _ _ n _ (by
      rw [StageSpec.outLen_rewireConst, StageSpec.outLen_seq, hrecOut]; dsimp only; omega)]
    simp only [StageSpec.outLen_rewireConst, lt_self_iff_false, ↓reduceIte, Nat.sub_self]
    have h3_congr :
        ∀ k < zpS3Out p e R C n,
          (((zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).seq
            (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space) (by
              rw [inLen_zpStep2Stage, outLen_zpStep1Stage])).seq
            (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space) (by
              rw [inLen_zpStep3Stage, StageSpec.outLen_seq, outLen_zpStep2Stage])).eval n x k =
            y3 k := by
      intro k hk
      rw [StageSpec.eval_seq _ _ _ n x (by rw [outLen_zpStep3Stage]; exact hk)]
      refine StageSpec.eval_congr _ n (fun j hj ↦ ?_) k
      rw [inLen_zpStep3Stage] at hj
      exact StageSpec.eval_seq _ _ _ n x (by rw [outLen_zpStep2Stage]; exact hj)
    have hseq_eq :
        ((zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).seq recSolve (by
            rw [hrecIn, outLen_zpNextSysStage])).eval n
          ((((zpStep1Stage p e R C hR_poly hR_space hC_poly hC_space).seq
            (zpStep2Stage p e R C hR_poly hR_space hC_poly hC_space) (by
              rw [inLen_zpStep2Stage, outLen_zpStep1Stage])).seq
            (zpStep3Stage p e R C hR_poly hR_space hC_poly hC_space) (by
              rw [inLen_zpStep3Stage, StageSpec.outLen_seq, outLen_zpStep2Stage])).eval n x) 0 =
        ((zpNextSysStage p e R C hR_poly hR_space hC_poly hC_space).seq
          recSolve (by rw [hrecIn, outLen_zpNextSysStage])).eval n y3 0 := by
      refine StageSpec.eval_congr _ n (fun j hj ↦ ?_) 0
      rw [StageSpec.inLen_seq, inLen_zpNextSysStage] at hj
      exact h3_congr j hj
    rw [hseq_eq, StageSpec.eval_seq _ _ _ n y3 (by rw [hrecOut]; exact Nat.zero_lt_one)]
    exact hrecEval _ (hcatMat A1 Ared) b1 hnext_A hnext_b
  · rw [← solvable_hcat_iff]
    constructor
    · rintro ⟨hsolvP, huw⟩
      have hx0 : Ap *ᵥ x0 = bp := (cramerParticularSol_spec Ap bp).2 hsolvP
      have hK := kernelBasisMatrix_spec Ap
      exact (zmodPow_solvable_iff_lift (by omega : 1 ≤ e + 1) A b x0 Kmat hx0 hK.1 hK.2).mpr huw
    · rintro ⟨v, hv⟩
      have hsolvP : ∃ u : Fin (C n) → ZMod p, Ap *ᵥ u = bp := by
        refine ⟨fun j ↦ redModP p (e + 1) (v j), ?_⟩
        funext i
        dsimp only [Ap, bp]
        rw [← hv]
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
      have hx0 : Ap *ᵥ x0 = bp := (cramerParticularSol_spec Ap bp).2 hsolvP
      have hK := kernelBasisMatrix_spec Ap
      exact ⟨hsolvP,
        (zmodPow_solvable_iff_lift (by omega : 1 ≤ e + 1) A b x0 Kmat hx0 hK.1 hK.2).mp ⟨v, hv⟩⟩

/-- Full semantic specification of `zmodPowSolvableStage`: decides exact solvability of
`A *ᵥ v = b` over `ZMod (p ^ (e + 1))`. -/
theorem eval_zmodPowSolvableStage {p : ℕ} [Fact p.Prime] :
    ∀ (e : ℕ) (R C : ℕ → ℕ) (hR_poly hR_space hC_poly hC_space)
      (n : ℕ) (x : ℕ → Bool)
      (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod (p ^ (e + 1))))
      (b : Fin (R n) → ZMod (p ^ (e + 1))),
      (∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth (p ^ (e + 1)) →
        x ((i.val * C n + j.val) * zmodWidth (p ^ (e + 1)) + t) =
          zmodToBits (p ^ (e + 1)) (A i j) t) →
      (∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth (p ^ (e + 1)) →
        x ((R n * C n + i.val) * zmodWidth (p ^ (e + 1)) + t) =
          zmodToBits (p ^ (e + 1)) (b i) t) →
      ((zmodPowSolvableStage p e R C hR_poly hR_space hC_poly hC_space).eval n x 0 = true ↔
        ∃ v : Fin (C n) → ZMod (p ^ (e + 1)), A *ᵥ v = b)
  | 0, R, C, hR_poly, hR_space, hC_poly, hC_space, n, x, A, b, hA, hb =>
    eval_zpBaseStage R C hR_poly hR_space hC_poly hC_space n x A b hA hb
  | e + 1, R, C, hR_poly, hR_space, hC_poly, hC_space, n, x, A, b, hA, hb =>
    eval_zpIndStepStage R C hR_poly hR_space hC_poly hC_space
      (zmodPowSolvableStage p e R (fun m ↦ 2 * C m) hR_poly hR_space
        (poly_mul (poly_const 2) hC_poly) (budget_natMul (budget_const 2) hC_space))
      (inLen_zmodPowSolvableStage p e R (fun m ↦ 2 * C m) hR_poly hR_space
        (poly_mul (poly_const 2) hC_poly) (budget_natMul (budget_const 2) hC_space))
      (outLen_zmodPowSolvableStage p e R (fun m ↦ 2 * C m) hR_poly hR_space
        (poly_mul (poly_const 2) hC_poly) (budget_natMul (budget_const 2) hC_space))
      n x A b hA hb
      (fun y A' b' hA' hb' ↦
        eval_zmodPowSolvableStage e R (fun m ↦ 2 * C m) hR_poly hR_space
          (poly_mul (poly_const 2) hC_poly) (budget_natMul (budget_const 2) hC_space)
          n y A' b' hA' hb')

end ZModPowLinearNC2

end Papers.arxiv_0909_5313
