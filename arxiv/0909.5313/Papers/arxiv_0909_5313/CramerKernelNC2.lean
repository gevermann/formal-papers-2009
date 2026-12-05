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

public import Papers.arxiv_0909_5313.CramerPivotExtractNC2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^2` Cramer Solver and Kernel Basis over `ZMod p`

This module constructs `zmodPivotsCramerKernelStage`, a logspace-uniform `NC^2` `StageSpec` taking
an `R n × C n` matrix `A` and vector `b` over `ZMod p` (`p` prime) and outputting in parallel:

1. the solvability bit `decide (∃ x, A *ᵥ x = b)`,
2. the Cramer particular solution `cramerParticularSol A b`, and
3. the kernel-spanning matrix `kernelBasisMatrix A`.

It composes `zmodPivotExtractStage` (from `CramerPivotExtractNC2`) with block-diagonal inversion
`P̃ = E_R * A * E_C + D_free` (`zmodMatInvStage`) and `X = E_C * (P̃⁻¹ * (E_R * [A | b]))`.
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix

section PivotsCramerKernelNC2

private theorem ck_pair_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at h1; omega

private theorem ck_mul_add_div {a b M : ℕ} (hb : b < M) : (a * M + b) / M = a := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem ck_mul_add_mod {a b M : ℕ} (hb : b < M) : (a * M + b) % M = b := by
  rw [show a * M + b = b + M * a by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Output width of `zmodPivotExtractStage` written explicitly. -/
private def ckS2Out (p : ℕ) (R C : ℕ → ℕ) (n : ℕ) : ℕ :=
  (R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
    C n * R n * zmodWidth p + R n * R n * zmodWidth p + C n

private theorem ckS2Out_poly (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) :
    ∃ d, ∀ n, ckS2Out p R C n ≤ (n + 2) ^ d := by
  have heq : (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      ckS2Out p R C := outLen_zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space
  rw [← heq]
  exact (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).outLen_poly

private theorem ckS2Out_space (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) :
    ComputableInSpace (ckS2Out p R C) encNat encNat fun n ↦ (encNat n).length := by
  have heq : (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      ckS2Out p R C := outLen_zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space
  rw [← heq]
  exact (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).outLen_space

/-! ### Factored Sub-Stages for `P̃⁻¹`, `E_R * [A | b]`, `X`, `x₀`, and `K` -/

/-- Rewire `E_R ‖ A` from `zmodPivotExtractStage` output. -/
private def ckEraPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * B
  have hRC_poly := poly_mul hR_poly hC_poly
  have hRC_space := budget_natMul hR_space hC_space
  have hRR_poly := poly_mul hR_poly hR_poly
  have hRR_space := budget_natMul hR_space hR_space
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const B)
  StageSpec.rewireConst (ckS2Out p R C) (fun n ↦ (R n * R n + R n * C n) * B)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if idx < R n * R n * B then inL n + 1 + idx else idx - R n * R n * B)
    (fun n idx hidx ↦ by
      dsimp only
      split_ifs with h1
      · dsimp only [ckS2Out, inL, B] at h1 ⊢; omega
      · rw [Nat.add_mul] at hidx
        dsimp only [ckS2Out, inL, B] at h1 hidx ⊢; rw [Nat.add_mul]; omega)
    (ckS2Out_poly p R C hR_poly hR_space hC_poly hC_space)
    (poly_mul (poly_add hRR_poly hRC_poly) (poly_const B))
    (ckS2Out_space p R C hR_poly hR_space hC_poly hC_space)
    (budget_natMul (budget_natAdd hRR_space hRC_space) (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRRB := budget_natMul (budget_comp_linear hRR_space hn) (budget_const B)
      have hoff := budget_natAdd (budget_comp_linear hIn_space hn) (budget_const 1)
      exact (budget_ite (budget_natLt hidx hRRB) (budget_natAdd hoff hidx)
        (budget_natSub hidx hRRB)).of_enc_eq fun _ ↦ by
        dsimp only [inL]; simp only [decide_eq_true_eq])

private theorem inLen_ckEraPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckEraPrepStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckEraPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckEraPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckEraPrepStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n * R n + R n * C n) * zmodWidth p := by
  unfold ckEraPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckEraPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (ckEraPrepStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold ckEraPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Slice `E_C` from `zmodPivotExtractStage` output. -/
private def ckPassECStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let offEC (n : ℕ) : ℕ := (R n * C n + R n) * B + 1 + R n * R n * B
  have hRC_space := budget_natMul hR_space hC_space
  have hRR_space := budget_natMul hR_space hR_space
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const B)
  StageSpec.rewireConst (ckS2Out p R C) (fun n ↦ C n * R n * B)
    (fun q ↦ offEC q.1 + q.2)
    (fun n j hj ↦ by dsimp only [ckS2Out, offEC, B] at hj ⊢; omega)
    (ckS2Out_poly p R C hR_poly hR_space hC_poly hC_space)
    (poly_mul (poly_mul hC_poly hR_poly) (poly_const B))
    (ckS2Out_space p R C hR_poly hR_space hC_poly hC_space)
    (budget_natMul (budget_natMul hC_space hR_space) (budget_const B))
    (budget_natAdd (budget_natAdd (budget_natAdd (budget_comp_linear hIn_space
      (ComputableInSpace.fst encNat encNat)) (budget_const 1))
      (budget_natMul (budget_comp_linear hRR_space (ComputableInSpace.fst encNat encNat))
        (budget_const B))) (ComputableInSpace.snd encNat encNat))

private theorem inLen_ckPassECStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassECStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckPassECStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckPassECStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassECStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ C n * R n * zmodWidth p := by
  unfold ckPassECStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckPassECStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (ckPassECStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold ckPassECStage; simp only [StageSpec.depthBound_rewireConst]

/-- Slice `D_free` from `zmodPivotExtractStage` output. -/
private def ckPassDfStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let offDf (n : ℕ) : ℕ := (R n * C n + R n) * B + 1 + R n * R n * B + C n * R n * B
  have hRC_space := budget_natMul hR_space hC_space
  have hRR_space := budget_natMul hR_space hR_space
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const B)
  StageSpec.rewireConst (ckS2Out p R C) (fun n ↦ R n * R n * B)
    (fun q ↦ offDf q.1 + q.2)
    (fun n j hj ↦ by dsimp only [ckS2Out, offDf, B] at hj ⊢; omega)
    (ckS2Out_poly p R C hR_poly hR_space hC_poly hC_space)
    (poly_mul (poly_mul hR_poly hR_poly) (poly_const B))
    (ckS2Out_space p R C hR_poly hR_space hC_poly hC_space)
    (budget_natMul hRR_space (budget_const B))
    (budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd (budget_comp_linear hIn_space
      (ComputableInSpace.fst encNat encNat)) (budget_const 1))
      (budget_natMul (budget_comp_linear hRR_space (ComputableInSpace.fst encNat encNat))
        (budget_const B)))
      (budget_natMul (budget_natMul (budget_comp_linear hC_space
        (ComputableInSpace.fst encNat encNat)) (budget_comp_linear hR_space
          (ComputableInSpace.fst encNat encNat))) (budget_const B)))
      (ComputableInSpace.snd encNat encNat))

private theorem inLen_ckPassDfStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassDfStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckPassDfStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckPassDfStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassDfStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ R n * R n * zmodWidth p := by
  unfold ckPassDfStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckPassDfStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (ckPassDfStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold ckPassDfStage; simp only [StageSpec.depthBound_rewireConst]

/-- Interleave two `R n × R n` matrices for elementwise `zmodAddStage p`. -/
private def ckAddPrepStage (p : ℕ) (R : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  have hB_pos : 0 < B := zmodWidth_pos p
  have hRR_poly := poly_mul hR_poly hR_poly
  have hRR_space := budget_natMul hR_space hR_space
  StageSpec.rewireConst (fun n ↦ R n * R n * B + R n * R n * B) (fun n ↦ R n * R n * (2 * B))
    (fun q ↦
      let n := q.1
      let idx := q.2
      let ab := idx / (2 * B)
      let off := idx % (2 * B)
      if off < B then ab * B + off else R n * R n * B + ab * B + (off - B))
    (fun n idx hidx ↦ by
      dsimp only
      have hoff : idx % (2 * B) < 2 * B := Nat.mod_lt _ (by omega)
      have hab : idx / (2 * B) < R n * R n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      split_ifs with h1
      · exact lt_trans (ck_pair_lt hab h1) (by omega)
      · have hlt := ck_pair_lt hab (show idx % (2 * B) - B < B by omega)
        omega)
    (poly_add (poly_mul hRR_poly (poly_const B)) (poly_mul hRR_poly (poly_const B)))
    (poly_mul hRR_poly (poly_const (2 * B)))
    (budget_natAdd (budget_natMul hRR_space (budget_const B))
      (budget_natMul hRR_space (budget_const B)))
    (budget_natMul hRR_space (budget_const (2 * B)))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRRB := budget_natMul (budget_comp_linear hRR_space hn) (budget_const B)
      have hab := budget_natDiv hidx (budget_const (2 * B))
      have hoff := budget_natMod hidx (budget_const (2 * B))
      have hA := budget_natAdd (budget_natMul hab (budget_const B)) hoff
      have hB := budget_natAdd (budget_natAdd hRRB (budget_natMul hab (budget_const B)))
        (budget_natSub hoff (budget_const B))
      exact (budget_ite (budget_natLt hoff (budget_const B)) hA hB).of_enc_eq fun _ ↦ by
        simp only [decide_eq_true_eq])

private theorem inLen_ckAddPrepStage (p : ℕ) (R : ℕ → ℕ) (hR_poly hR_space) :
    (ckAddPrepStage p R hR_poly hR_space).inLen =
      fun n ↦ R n * R n * zmodWidth p + R n * R n * zmodWidth p := by
  unfold ckAddPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckAddPrepStage (p : ℕ) (R : ℕ → ℕ) (hR_poly hR_space) :
    (ckAddPrepStage p R hR_poly hR_space).outLen = fun n ↦ R n * R n * (2 * zmodWidth p) := by
  unfold ckAddPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckAddPrepStage (p : ℕ) (R : ℕ → ℕ) (hR_poly hR_space) (n : ℕ) :
    (ckAddPrepStage p R hR_poly hR_space).depthBound n = 1 := by
  unfold ckAddPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Stage computing `E_R * A * E_C` from `zmodPivotExtractStage` output. -/
private def ckEraecStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let eraStage := (ckEraPrepStage p R C hR_poly hR_space hC_poly hC_space).seq
    (zmodMatMulStage p R R C hR_poly hR_space hR_poly hR_space hC_poly hC_space)
    (by rw [inLen_zmodMatMulStage, outLen_ckEraPrepStage])
  (eraStage.par (ckPassECStage p R C hR_poly hR_space hC_poly hC_space) (by
    dsimp only [eraStage]; rw [StageSpec.inLen_seq, inLen_ckEraPrepStage, inLen_ckPassECStage])).seq
    (zmodMatMulStage p R C R hR_poly hR_space hC_poly hC_space hR_poly hR_space) (by
      dsimp only [eraStage]
      rw [inLen_zmodMatMulStage, StageSpec.outLen_par, StageSpec.outLen_seq,
        outLen_zmodMatMulStage, outLen_ckPassECStage]
      funext _; ring)

private theorem inLen_ckEraecStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckEraecStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckEraecStage
  simp only [StageSpec.inLen_seq, StageSpec.inLen_par, inLen_ckEraPrepStage]

private theorem outLen_ckEraecStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckEraecStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ R n * R n * zmodWidth p := by
  unfold ckEraecStage; rw [StageSpec.outLen_seq, outLen_zmodMatMulStage]

/-- Stage computing `P̃⁻¹ = (E_R * A * E_C + D_free)⁻¹` from `zmodPivotExtractStage` output. -/
private def ckPInvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  ((((ckEraecStage p R C hR_poly hR_space hC_poly hC_space).par
    (ckPassDfStage p R C hR_poly hR_space hC_poly hC_space) (by
      rw [inLen_ckEraecStage, inLen_ckPassDfStage])).seq
    (ckAddPrepStage p R hR_poly hR_space) (by
      rw [inLen_ckAddPrepStage, StageSpec.outLen_par, outLen_ckEraecStage,
        outLen_ckPassDfStage])).seq
    ((zmodAddStage p).fanout (fun n ↦ R n * R n) (poly_mul hR_poly hR_poly)
      (budget_natMul hR_space hR_space)) (by
        rw [StageSpec.inLen_fanout, inLen_zmodAddStage, StageSpec.outLen_seq,
          outLen_ckAddPrepStage])).seq
    (zmodMatInvStage p R hR_poly hR_space) (by
      rw [inLen_zmodMatInvStage, StageSpec.outLen_seq, StageSpec.outLen_fanout,
        outLen_zmodAddStage])

private theorem inLen_ckPInvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPInvStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckPInvStage
  simp only [StageSpec.inLen_seq, StageSpec.inLen_par, inLen_ckEraecStage]

private theorem outLen_ckPInvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPInvStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ R n * R n * zmodWidth p := by
  unfold ckPInvStage; rw [StageSpec.outLen_seq, outLen_zmodMatInvStage]

private theorem depth_ckPInvStage_le (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ D : ℕ, ∀ n, (ckPInvStage p R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
      D * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨Cm1, hCm1⟩ := depth_zmodMatMulStage_le p R R C hR_poly hR_space hR_poly hR_space
    hC_poly hC_space
  obtain ⟨Cm2, hCm2⟩ := depth_zmodMatMulStage_le p R C R hR_poly hR_space hC_poly hC_space
    hR_poly hR_space
  obtain ⟨Cadd, hCadd⟩ := depthBound_zmodAddStage p
  obtain ⟨Cinv, hCinv⟩ := depth_zmodMatInvStage_le p R hR_poly hR_space
  refine ⟨Cm1 + Cm2 + Cadd + Cinv + 4, fun n ↦ ?_⟩
  unfold ckPInvStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_fanout,
    depthBound_ckPassDfStage, depthBound_ckAddPrepStage]
  unfold ckEraecStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, depthBound_ckEraPrepStage,
    depthBound_ckPassECStage]
  have h1 := hCm1 n; have h2 := hCm2 n; have h3 := hCinv n
  rw [hCadd n]
  have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hm1 : max (1 + (zmodMatMulStage p R R C hR_poly hR_space hR_poly hR_space
      hC_poly hC_space).depthBound n) 1 ≤ (Cm1 + 1) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  have hm2 : max (max (1 + (zmodMatMulStage p R R C hR_poly hR_space hR_poly hR_space
      hC_poly hC_space).depthBound n) 1 +
      (zmodMatMulStage p R C R hR_poly hR_space hC_poly hC_space hR_poly hR_space).depthBound n)
      1 ≤ (Cm1 + Cm2 + 1) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  nlinarith

/-- Rewire `E_R ‖ [A | b]` from `zmodPivotExtractStage` output. -/
private def ckErAbPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let inL (n : ℕ) : ℕ := (R n * C n + R n) * B
  let C1 (n : ℕ) : ℕ := C n + 1
  have hB_pos : 0 < B := zmodWidth_pos p
  have hRC_space := budget_natMul hR_space hC_space
  have hRR_poly := poly_mul hR_poly hR_poly
  have hRR_space := budget_natMul hR_space hR_space
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const B)
  StageSpec.rewireConst (ckS2Out p R C) (fun n ↦ (R n * R n + R n * C1 n) * B)
    (fun q ↦
      let n := q.1
      let idx := q.2
      if idx < R n * R n * B then inL n + 1 + idx
      else
        let loc := idx - R n * R n * B
        let ij := loc / B
        let b := loc % B
        let i := ij / C1 n
        let j := ij % C1 n
        if j < C n then (i * C n + j) * B + b else (R n * C n + i) * B + b)
    (fun n idx hidx ↦ by
      dsimp only
      split_ifs with h1 h2
      · dsimp only [ckS2Out, inL, B] at h1 ⊢; omega
      · rw [Nat.add_mul] at hidx
        have hloc : idx - R n * R n * B < R n * C1 n * B := by omega
        have hij : (idx - R n * R n * B) / B < R n * C1 n :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (R n * C1 n) B ▸ hloc)
        have hi : ((idx - R n * R n * B) / B) / C1 n < R n :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (R n) (C1 n) ▸ hij)
        have hb : (idx - R n * R n * B) % B < B := Nat.mod_lt _ hB_pos
        have hlt := ck_pair_lt (show ((idx - R n * R n * B) / B) / C1 n * C n +
            ((idx - R n * R n * B) / B) % C1 n < R n * C n + R n from
          lt_of_lt_of_le (ck_pair_lt hi h2) (Nat.le_add_right _ _)) hb
        dsimp only [ckS2Out, B] at hlt ⊢; omega
      · rw [Nat.add_mul] at hidx
        have hloc : idx - R n * R n * B < R n * C1 n * B := by omega
        have hij : (idx - R n * R n * B) / B < R n * C1 n :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (R n * C1 n) B ▸ hloc)
        have hi : ((idx - R n * R n * B) / B) / C1 n < R n :=
          Nat.div_lt_of_lt_mul (Nat.mul_comm (R n) (C1 n) ▸ hij)
        have hb : (idx - R n * R n * B) % B < B := Nat.mod_lt _ hB_pos
        have hlt := ck_pair_lt (show R n * C n + ((idx - R n * R n * B) / B) / C1 n <
          R n * C n + R n by omega) hb
        dsimp only [ckS2Out, B] at hlt ⊢; omega)
    (ckS2Out_poly p R C hR_poly hR_space hC_poly hC_space)
    (poly_mul (poly_add hRR_poly (poly_mul hR_poly hC1_poly)) (poly_const B))
    (ckS2Out_space p R C hR_poly hR_space hC_poly hC_space)
    (budget_natMul (budget_natAdd hRR_space (budget_natMul hR_space hC1_space)) (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hRp := budget_comp_linear hR_space hn
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hRRB := budget_natMul (budget_comp_linear hRR_space hn) (budget_const B)
      have hoff := budget_natAdd (budget_comp_linear hIn_space hn) (budget_const 1)
      have hloc := budget_natSub hidx hRRB
      have hij := budget_natDiv hloc (budget_const B)
      have hb := budget_natMod hloc (budget_const B)
      have hi := budget_natDiv hij hC1p
      have hj := budget_natMod hij hC1p
      have hA := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hi hCp) hj)
        (budget_const B)) hb
      have hB := budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hRp hCp) hi)
        (budget_const B)) hb
      exact (budget_ite (budget_natLt hidx hRRB) (budget_natAdd hoff hidx)
        (budget_ite (budget_natLt hj hCp) hA hB)).of_enc_eq fun _ ↦ by
        dsimp only [inL, C1]; simp only [decide_eq_true_eq])

private theorem inLen_ckErAbPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckErAbPrepStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckErAbPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckErAbPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckErAbPrepStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ (R n * R n + R n * (C n + 1)) * zmodWidth p := by
  unfold ckErAbPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckErAbPrepStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (ckErAbPrepStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold ckErAbPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Stage computing `X = E_C * (P̃⁻¹ * (E_R * [A | b]))` from `zmodPivotExtractStage` output. -/
private def ckXMatStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let hC1_poly := poly_add hC_poly (poly_const 1)
  let hC1_space := budget_natAdd hC_space (budget_const 1)
  let erAbStage := (ckErAbPrepStage p R C hR_poly hR_space hC_poly hC_space).seq
    (zmodMatMulStage p R R (fun n ↦ C n + 1) hR_poly hR_space hR_poly hR_space hC1_poly hC1_space)
    (by rw [inLen_zmodMatMulStage, outLen_ckErAbPrepStage])
  let qerAbStage := ((ckPInvStage p R C hR_poly hR_space hC_poly hC_space).par erAbStage (by
    dsimp only [erAbStage]
    rw [inLen_ckPInvStage, StageSpec.inLen_seq, inLen_ckErAbPrepStage])).seq
    (zmodMatMulStage p R R (fun n ↦ C n + 1) hR_poly hR_space hR_poly hR_space hC1_poly hC1_space)
    (by
      dsimp only [erAbStage]
      rw [StageSpec.outLen_par, outLen_ckPInvStage, StageSpec.outLen_seq,
        outLen_zmodMatMulStage, inLen_zmodMatMulStage]
      funext _; ring)
  ((ckPassECStage p R C hR_poly hR_space hC_poly hC_space).par qerAbStage (by
    dsimp only [qerAbStage]
    rw [inLen_ckPassECStage, StageSpec.inLen_seq, StageSpec.inLen_par, inLen_ckPInvStage])).seq
    (zmodMatMulStage p C R (fun n ↦ C n + 1) hC_poly hC_space hR_poly hR_space hC1_poly hC1_space)
    (by
      dsimp only [qerAbStage]
      rw [inLen_zmodMatMulStage, StageSpec.outLen_par, outLen_ckPassECStage, StageSpec.outLen_seq,
        outLen_zmodMatMulStage]
      funext _; ring)

private theorem inLen_ckXMatStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckXMatStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckXMatStage; rw [StageSpec.inLen_seq, StageSpec.inLen_par, inLen_ckPassECStage]

private theorem outLen_ckXMatStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckXMatStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ C n * (C n + 1) * zmodWidth p := by
  unfold ckXMatStage; rw [StageSpec.outLen_seq, outLen_zmodMatMulStage]

private theorem depth_ckXMatStage_le (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ D : ℕ, ∀ n, (ckXMatStage p R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
      D * (Nat.log 2 n + 1) ^ 2 := by
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  obtain ⟨Cp, hCp⟩ := depth_ckPInvStage_le p R C hR_poly hR_space hC_poly hC_space
  obtain ⟨Cm3, hCm3⟩ := depth_zmodMatMulStage_le p R R (fun n ↦ C n + 1) hR_poly hR_space
    hR_poly hR_space hC1_poly hC1_space
  obtain ⟨Cm4, hCm4⟩ := depth_zmodMatMulStage_le p C R (fun n ↦ C n + 1) hC_poly hC_space
    hR_poly hR_space hC1_poly hC1_space
  refine ⟨Cp + 2 * Cm3 + Cm4 + 2, fun n ↦ ?_⟩
  unfold ckXMatStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, depthBound_ckPassECStage,
    depthBound_ckErAbPrepStage]
  have h1 := hCp n; have h2 := hCm3 n; have h3 := hCm4 n
  have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hm1 : max ((ckPInvStage p R C hR_poly hR_space hC_poly hC_space).depthBound n)
      (1 + (zmodMatMulStage p R R (fun m ↦ C m + 1) hR_poly hR_space hR_poly hR_space
        hC1_poly hC1_space).depthBound n) ≤ (Cp + Cm3 + 1) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  have hm2 : max 1 (max ((ckPInvStage p R C hR_poly hR_space hC_poly hC_space).depthBound n)
      (1 + (zmodMatMulStage p R R (fun m ↦ C m + 1) hR_poly hR_space hR_poly hR_space
        hC1_poly hC1_space).depthBound n) +
      (zmodMatMulStage p R R (fun m ↦ C m + 1) hR_poly hR_space hR_poly hR_space
        hC1_poly hC1_space).depthBound n) ≤ (Cp + 2 * Cm3 + 1) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  nlinarith

/-- Slice the solvability bit from `zmodPivotExtractStage` output. -/
private def ckPassSolvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  have hIn_space := budget_natMul (budget_natAdd (budget_natMul hR_space hC_space) hR_space)
    (budget_const B)
  StageSpec.rewireConst (ckS2Out p R C) (fun _ ↦ 1) (fun q ↦ (R q.1 * C q.1 + R q.1) * B)
    (fun n _ _ ↦ by dsimp only [ckS2Out, B]; omega)
    (ckS2Out_poly p R C hR_poly hR_space hC_poly hC_space) (poly_const 1)
    (ckS2Out_space p R C hR_poly hR_space hC_poly hC_space) (budget_const 1)
    (budget_comp_linear hIn_space (ComputableInSpace.fst encNat encNat))

private theorem inLen_ckPassSolvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassSolvStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckPassSolvStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckPassSolvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassSolvStage p R C hR_poly hR_space hC_poly hC_space).outLen = fun _ ↦ 1 := by
  unfold ckPassSolvStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckPassSolvStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (ckPassSolvStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold ckPassSolvStage; simp only [StageSpec.depthBound_rewireConst]

/-- Slice `colIsPivot` from `zmodPivotExtractStage` output. -/
private def ckPassCPStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let offCP (n : ℕ) : ℕ :=
    (R n * C n + R n) * B + 1 + R n * R n * B + C n * R n * B + R n * R n * B
  have hRC_space := budget_natMul hR_space hC_space
  have hRR_space := budget_natMul hR_space hR_space
  have hIn_space := budget_natMul (budget_natAdd hRC_space hR_space) (budget_const B)
  StageSpec.rewireConst (ckS2Out p R C) C (fun q ↦ offCP q.1 + q.2)
    (fun n j hj ↦ by dsimp only [ckS2Out, offCP, B] at hj ⊢; omega)
    (ckS2Out_poly p R C hR_poly hR_space hC_poly hC_space) hC_poly
    (ckS2Out_space p R C hR_poly hR_space hC_poly hC_space) hC_space
    (budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd (budget_natAdd
      (budget_comp_linear hIn_space (ComputableInSpace.fst encNat encNat)) (budget_const 1))
      (budget_natMul (budget_comp_linear hRR_space (ComputableInSpace.fst encNat encNat))
        (budget_const B)))
      (budget_natMul (budget_natMul (budget_comp_linear hC_space
        (ComputableInSpace.fst encNat encNat)) (budget_comp_linear hR_space
          (ComputableInSpace.fst encNat encNat))) (budget_const B)))
      (budget_natMul (budget_comp_linear hRR_space (ComputableInSpace.fst encNat encNat))
        (budget_const B)))
      (ComputableInSpace.snd encNat encNat))

private theorem inLen_ckPassCPStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassCPStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckPassCPStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckPassCPStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckPassCPStage p R C hR_poly hR_space hC_poly hC_space).outLen = C := by
  unfold ckPassCPStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckPassCPStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) :
    (ckPassCPStage p R C hR_poly hR_space hC_poly hC_space).depthBound n = 1 := by
  unfold ckPassCPStage; simp only [StageSpec.depthBound_rewireConst]

/-- Extract the last column `x₀` of the `C n × (C n + 1)` matrix `X`. -/
private def ckX0ExtractStage (p : ℕ) (C : ℕ → ℕ)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let C1 (n : ℕ) : ℕ := C n + 1
  have hB_pos : 0 < B := zmodWidth_pos p
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  StageSpec.rewireConst (fun n ↦ C n * C1 n * B) (fun n ↦ C n * B)
    (fun q ↦
      let n := q.1
      let j := q.2 / B
      let b := q.2 % B
      (j * C1 n + C n) * B + b)
    (fun n idx hidx ↦ by
      dsimp only
      have hj : idx / B < C n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hb : idx % B < B := Nat.mod_lt _ hB_pos
      have hlt := ck_pair_lt (ck_pair_lt hj (show C n < C1 n by dsimp only [C1]; omega)) hb
      omega)
    (poly_mul (poly_mul hC_poly hC1_poly) (poly_const B)) (poly_mul hC_poly (poly_const B))
    (budget_natMul (budget_natMul hC_space hC1_space) (budget_const B))
    (budget_natMul hC_space (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hj := budget_natDiv hidx (budget_const B)
      have hb := budget_natMod hidx (budget_const B)
      exact budget_natAdd (budget_natMul (budget_natAdd (budget_natMul hj hC1p) hCp)
        (budget_const B)) hb)

private theorem inLen_ckX0ExtractStage (p : ℕ) (C : ℕ → ℕ) (hC_poly hC_space) :
    (ckX0ExtractStage p C hC_poly hC_space).inLen = fun n ↦ C n * (C n + 1) * zmodWidth p := by
  unfold ckX0ExtractStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckX0ExtractStage (p : ℕ) (C : ℕ → ℕ) (hC_poly hC_space) :
    (ckX0ExtractStage p C hC_poly hC_space).outLen = fun n ↦ C n * zmodWidth p := by
  unfold ckX0ExtractStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckX0ExtractStage (p : ℕ) (C : ℕ → ℕ) (hC_poly hC_space) (n : ℕ) :
    (ckX0ExtractStage p C hC_poly hC_space).depthBound n = 1 := by
  unfold ckX0ExtractStage; simp only [StageSpec.depthBound_rewireConst]

/-- Rewire `colIsPivot ‖ X` into inputs for `zmodKernEntryStage p`. -/
private def ckKernPrepStage (p : ℕ) (C : ℕ → ℕ)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth p
  let C1 (n : ℕ) : ℕ := C n + 1
  let kIn (n : ℕ) : ℕ := C n + C n * C1 n * B
  have hB_pos : 0 < B := zmodWidth_pos p
  have hCC_poly := poly_mul hC_poly hC_poly
  have hCC_space := budget_natMul hC_space hC_space
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hkIn_poly := poly_add hC_poly (poly_mul (poly_mul hC_poly hC1_poly) (poly_const B))
  have hkIn_space := budget_natAdd hC_space
    (budget_natMul (budget_natMul hC_space hC1_space) (budget_const B))
  StageSpec.rewireConst kIn (fun n ↦ C n * C n * (2 + B))
    (fun q ↦
      let n := q.1
      let idx := q.2
      if C n = 0 then kIn n
      else
        let ij := idx / (2 + B)
        let off := idx % (2 + B)
        let i := ij / C n
        let j := ij % C n
        if off = 0 then j
        else if off = 1 then (if i = j then kIn n + 1 else kIn n)
        else C n + (i * C1 n + j) * B + (off - 2))
    (fun n idx hidx ↦ by
      dsimp only
      by_cases hC0 : C n = 0
      · simp only [hC0, ↓reduceIte]; omega
      · simp only [hC0, ↓reduceIte]
        set ij := idx / (2 + B)
        have hoff : idx % (2 + B) < 2 + B := Nat.mod_lt _ (by omega)
        have hij : ij < C n * C n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : ij / C n < C n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hj : ij % C n < C n := Nat.mod_lt _ (by omega)
        split_ifs with h1 h2 h3
        · dsimp only [kIn]; omega
        · omega
        · omega
        · have hlt := ck_pair_lt (ck_pair_lt hi (show ij % C n < C1 n by dsimp only [C1]; omega))
            (show idx % (2 + B) - 2 < B by omega)
          dsimp only [kIn]; omega)
    hkIn_poly (poly_mul hCC_poly (poly_const (2 + B)))
    hkIn_space (budget_natMul hCC_space (budget_const (2 + B)))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hidx := ComputableInSpace.snd encNat encNat
      have hCp := budget_comp_linear hC_space hn
      have hC1p := budget_natAdd hCp (budget_const 1)
      have hkInp := budget_comp_linear hkIn_space hn
      have hkIn1 := budget_natAdd hkInp (budget_const 1)
      have hij := budget_natDiv hidx (budget_const (2 + B))
      have hoff := budget_natMod hidx (budget_const (2 + B))
      have hi := budget_natDiv hij hCp
      have hj := budget_natMod hij hCp
      have hX := budget_natAdd (budget_natAdd hCp (budget_natMul
        (budget_natAdd (budget_natMul hi hC1p) hj) (budget_const B)))
        (budget_natSub hoff (budget_const 2))
      exact (budget_ite (budget_natIsZero hCp) hkInp
        (budget_ite (budget_natIsZero hoff) hj
          (budget_ite (budget_natEq hoff (budget_const 1))
            (budget_ite (budget_natEq hi hj) hkIn1 hkInp) hX))).of_enc_eq fun _ ↦ by
        dsimp only [kIn, C1]; simp only [decide_eq_true_eq])

private theorem inLen_ckKernPrepStage (p : ℕ) (C : ℕ → ℕ) (hC_poly hC_space) :
    (ckKernPrepStage p C hC_poly hC_space).inLen =
      fun n ↦ C n + C n * (C n + 1) * zmodWidth p := by
  unfold ckKernPrepStage; rw [StageSpec.inLen_rewireConst]

private theorem outLen_ckKernPrepStage (p : ℕ) (C : ℕ → ℕ) (hC_poly hC_space) :
    (ckKernPrepStage p C hC_poly hC_space).outLen = fun n ↦ C n * C n * (2 + zmodWidth p) := by
  unfold ckKernPrepStage; rw [StageSpec.outLen_rewireConst]

private theorem depthBound_ckKernPrepStage (p : ℕ) (C : ℕ → ℕ) (hC_poly hC_space) (n : ℕ) :
    (ckKernPrepStage p C hC_poly hC_space).depthBound n = 1 := by
  unfold ckKernPrepStage; simp only [StageSpec.depthBound_rewireConst]

/-- Stage computing `kernelBasisMatrix A` from `zmodPivotExtractStage` output. -/
private def ckKernStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  (((ckPassCPStage p R C hR_poly hR_space hC_poly hC_space).par
    (ckXMatStage p R C hR_poly hR_space hC_poly hC_space) (by
      rw [inLen_ckPassCPStage, inLen_ckXMatStage])).seq
    (ckKernPrepStage p C hC_poly hC_space) (by
      rw [inLen_ckKernPrepStage, StageSpec.outLen_par, outLen_ckPassCPStage,
        outLen_ckXMatStage])).seq
    ((zmodKernEntryStage p).fanout (fun n ↦ C n * C n) (poly_mul hC_poly hC_poly)
      (budget_natMul hC_space hC_space)) (by
        rw [StageSpec.inLen_fanout, inLen_zmodKernEntryStage, StageSpec.outLen_seq,
          outLen_ckKernPrepStage])

private theorem inLen_ckKernStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckKernStage p R C hR_poly hR_space hC_poly hC_space).inLen = ckS2Out p R C := by
  unfold ckKernStage; rw [StageSpec.inLen_seq, StageSpec.inLen_seq, StageSpec.inLen_par,
    inLen_ckPassCPStage]

private theorem outLen_ckKernStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (ckKernStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ C n * C n * zmodWidth p := by
  unfold ckKernStage; rw [StageSpec.outLen_seq, StageSpec.outLen_fanout, outLen_zmodKernEntryStage]

/-- `NC^2` linear-system solver and kernel-basis stage over `ZMod p` (`p` prime):
takes `(A, b)` (`(R n * C n + R n) * B_p` bits) and outputs `1 + C n * B_p + C n * C n * B_p` bits
consisting of:
* bit `0`: `decide (∃ x, A *ᵥ x = b)`,
* bits `1 + j * B_p + b`: `cramerParticularSol A b j`,
* bits `1 + C n * B_p + (i * C n + j) * B_p + b`: `kernelBasisMatrix A i j`. -/
def zmodPivotsCramerKernelStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly : ∃ d, ∀ n, R n ≤ (n + 2) ^ d)
    (hR_space : ComputableInSpace R encNat encNat fun n ↦ (encNat n).length)
    (hC_poly : ∃ d, ∀ n, C n ≤ (n + 2) ^ d)
    (hC_space : ComputableInSpace C encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let x0Stage := (ckXMatStage p R C hR_poly hR_space hC_poly hC_space).seq
    (ckX0ExtractStage p C hC_poly hC_space) (by rw [inLen_ckX0ExtractStage, outLen_ckXMatStage])
  let finalStage := ((ckPassSolvStage p R C hR_poly hR_space hC_poly hC_space).par x0Stage (by
    dsimp only [x0Stage]; rw [inLen_ckPassSolvStage, StageSpec.inLen_seq, inLen_ckXMatStage])).par
    (ckKernStage p R C hR_poly hR_space hC_poly hC_space) (by
      rw [StageSpec.inLen_par, inLen_ckPassSolvStage, inLen_ckKernStage])
  (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).seq finalStage (by
    dsimp only [finalStage]
    rw [StageSpec.inLen_par, StageSpec.inLen_par, inLen_ckPassSolvStage,
      outLen_zmodPivotExtractStage]; rfl)

/-- Input width of `zmodPivotsCramerKernelStage`. -/
theorem inLen_zmodPivotsCramerKernelStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly hC_space).inLen =
      fun n ↦ (R n * C n + R n) * zmodWidth p := by
  unfold zmodPivotsCramerKernelStage
  rw [StageSpec.inLen_seq, inLen_zmodPivotExtractStage]

/-- Output width of `zmodPivotsCramerKernelStage`. -/
theorem outLen_zmodPivotsCramerKernelStage (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    (zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly hC_space).outLen =
      fun n ↦ 1 + C n * zmodWidth p + C n * C n * zmodWidth p := by
  unfold zmodPivotsCramerKernelStage
  simp only [StageSpec.outLen_seq, StageSpec.outLen_par, outLen_ckPassSolvStage,
    outLen_ckX0ExtractStage, outLen_ckKernStage]

/-- `NC^2` depth bound for `zmodPivotsCramerKernelStage`. -/
theorem depth_zmodPivotsCramerKernelStage_le (p : ℕ) (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) :
    ∃ D0 : ℕ, ∀ n,
      (zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly hC_space).depthBound n ≤
        D0 * (Nat.log 2 n + 1) ^ 2 := by
  obtain ⟨Cpiv, hCpiv⟩ := depth_zmodPivotExtractStage_le p R C hR_poly hR_space hC_poly hC_space
  obtain ⟨Cx, hCx⟩ := depth_ckXMatStage_le p R C hR_poly hR_space hC_poly hC_space
  obtain ⟨Ckern, hCkern⟩ := depthBound_zmodKernEntryStage p
  refine ⟨Cpiv + Cx + Ckern + 3, fun n ↦ ?_⟩
  unfold zmodPivotsCramerKernelStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, depthBound_ckPassSolvStage,
    depthBound_ckX0ExtractStage]
  unfold ckKernStage
  simp only [StageSpec.depthBound_seq, StageSpec.depthBound_par, StageSpec.depthBound_fanout,
    depthBound_ckPassCPStage, depthBound_ckKernPrepStage]
  have h1 := hCpiv n; have h2 := hCx n
  rw [hCkern n]
  have hpos_sq : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  have hm1 : max 1 ((ckXMatStage p R C hR_poly hR_space hC_poly hC_space).depthBound n + 1) ≤
      (Cx + 1) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  have hm2 : max 1 ((ckXMatStage p R C hR_poly hR_space hC_poly hC_space).depthBound n) + 1 +
      Ckern ≤ (Cx + Ckern + 2) * (Nat.log 2 n + 1) ^ 2 := by
    have : max 1 ((ckXMatStage p R C hR_poly hR_space hC_poly hC_space).depthBound n) ≤
        (Cx + 1) * (Nat.log 2 n + 1) ^ 2 := by apply max_le <;> nlinarith
    nlinarith
  have hm3 : max (max 1 ((ckXMatStage p R C hR_poly hR_space hC_poly hC_space).depthBound n + 1))
      (max 1 ((ckXMatStage p R C hR_poly hR_space hC_poly hC_space).depthBound n) + 1 + Ckern) ≤
      (Cx + Ckern + 2) * (Nat.log 2 n + 1) ^ 2 := by
    apply max_le <;> nlinarith
  nlinarith

/-! ### Factored Evaluation Lemmas -/

private theorem eval_ckPInvStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) (y2 : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p))
    (ER : Matrix (Fin (R n)) (Fin (R n)) (ZMod p))
    (EC : Matrix (Fin (C n)) (Fin (R n)) (ZMod p))
    (Dfree : Matrix (Fin (R n)) (Fin (R n)) (ZMod p))
    (hdet : (ER * A * EC + Dfree).det ≠ 0)
    (hyA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth p →
      y2 ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (A i j) t)
    (hyER : ∀ (a i : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + R n) * zmodWidth p + 1 + (a.val * R n + i.val) * zmodWidth p + t) =
        zmodToBits p (ER a i) t)
    (hyEC : ∀ (j : Fin (C n)) (a : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
        (j.val * R n + a.val) * zmodWidth p + t) = zmodToBits p (EC j a) t)
    (hyDf : ∀ (a c : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
        C n * R n * zmodWidth p + (a.val * R n + c.val) * zmodWidth p + t) =
        zmodToBits p (Dfree a c) t)
    (i1 i2 : Fin (R n)) {s : ℕ} (hs : s < zmodWidth p) :
    (ckPInvStage p R C hR_poly hR_space hC_poly hC_space).eval n y2
        ((i1.val * R n + i2.val) * zmodWidth p + s) =
      zmodToBits p (((ER * A * EC + Dfree).det⁻¹ • (ER * A * EC + Dfree).adjugate) i1 i2) s := by
  have hB_pos : 0 < zmodWidth p := zmodWidth_pos p
  have hl1 : (i1.val * R n + i2.val) * zmodWidth p + s < R n * R n * zmodWidth p :=
    ck_pair_lt (ck_pair_lt i1.isLt i2.isLt) hs
  unfold ckPInvStage
  rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatInvStage]; exact hl1)]
  refine eval_zmodMatInvStage R hR_poly hR_space n _ (ER * A * EC + Dfree) hdet
    (fun r1 r2 v hv ↦ ?_) i1 i2 hs
  have hr12 : r1.val * R n + r2.val < R n * R n := ck_pair_lt r1.isLt r2.isLt
  have hlr : (r1.val * R n + r2.val) * zmodWidth p + v < R n * R n * zmodWidth p :=
    ck_pair_lt hr12 hv
  rw [StageSpec.eval_seq _ _ _ n y2
    (by rw [StageSpec.outLen_fanout, outLen_zmodAddStage]; exact hlr)]
  have hfanA : (r1.val * R n + r2.val) * zmodWidth p + v =
      (r1.val * R n + r2.val) * (zmodAddStage p).outLen n + v := by rw [outLen_zmodAddStage]
  rw [hfanA, StageSpec.eval_fanout (fun m ↦ R m * R m) _ _ _ n _ hr12
    (by rw [outLen_zmodAddStage]; exact hv)]
  refine eval_zmodAddStage n _ ((ER * A * EC) r1 r2) (Dfree r1 r2)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) hv
  · rw [inLen_zmodAddStage]
    have hpos : (r1.val * R n + r2.val) * (2 * zmodWidth p) + w <
        R n * R n * (2 * zmodWidth p) :=
      ck_pair_lt hr12 (by omega)
    rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_ckAddPrepStage]; exact hpos)]
    unfold ckAddPrepStage
    rw [StageSpec.eval_rewireConst _ (fun m ↦ R m * R m * (2 * zmodWidth p)) _ _ _ _ _ _ _ n _ hpos]
    have hlw : (r1.val * R n + r2.val) * zmodWidth p + w < R n * R n * zmodWidth p :=
      ck_pair_lt hr12 hw
    simp only [ck_mul_add_div (by omega : w < 2 * zmodWidth p),
      ck_mul_add_mod (by omega : w < 2 * zmodWidth p), hw, ↓reduceIte,
      show (r1.val * R n + r2.val) * zmodWidth p + w <
        R n * R n * zmodWidth p + R n * R n * zmodWidth p by omega]
    rw [StageSpec.eval_par _ _ _ n y2
      (by rw [outLen_ckEraecStage, outLen_ckPassDfStage]; dsimp only; omega)]
    simp only [outLen_ckEraecStage, hlw, ↓reduceIte]
    unfold ckEraecStage
    rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatMulStage]; exact hlw)]
    refine eval_zmodMatMulStage R C R hR_poly hR_space hC_poly hC_space hR_poly hR_space n _
      (ER * A) EC (fun a1 c1 z hz ↦ ?_) (fun c1 a2 z hz ↦ ?_) r1 r2 hw
    · have hlc : (a1.val * C n + c1.val) * zmodWidth p + z < R n * C n * zmodWidth p :=
        ck_pair_lt (ck_pair_lt a1.isLt c1.isLt) hz
      rw [StageSpec.eval_par _ _ _ n y2
        (by rw [StageSpec.outLen_seq, outLen_zmodMatMulStage, outLen_ckPassECStage]
            dsimp only; omega)]
      simp only [StageSpec.outLen_seq, outLen_zmodMatMulStage, hlc, ↓reduceIte]
      rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatMulStage]; exact hlc)]
      refine eval_zmodMatMulStage R R C hR_poly hR_space hR_poly hR_space hC_poly hC_space n _
        ER A (fun x1 x2 q' hq' ↦ ?_) (fun x1 c' q' hq' ↦ ?_) a1 c1 hz
      · have hlt : (x1.val * R n + x2.val) * zmodWidth p + q' < R n * R n * zmodWidth p :=
          ck_pair_lt (ck_pair_lt x1.isLt x2.isLt) hq'
        unfold ckEraPrepStage
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2
          (by rw [Nat.add_mul (R n * R n)]; omega)]
        simp only [hlt, ↓reduceIte, ← Nat.add_assoc,
          show (R n * C n + R n) * zmodWidth p + 1 + (x1.val * R n + x2.val) * zmodWidth p + q' <
            ckS2Out p R C n by dsimp only [ckS2Out]; omega]
        exact hyER x1 x2 q' hq'
      · have hlt : (x1.val * C n + c'.val) * zmodWidth p + q' < R n * C n * zmodWidth p :=
          ck_pair_lt (ck_pair_lt x1.isLt c'.isLt) hq'
        have htot' : (R n * R n + x1.val * C n + c'.val) * zmodWidth p + q' =
            R n * R n * zmodWidth p + ((x1.val * C n + c'.val) * zmodWidth p + q') := by ring
        rw [htot']
        unfold ckEraPrepStage
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2
          (by rw [Nat.add_mul (R n * R n)]; omega)]
        simp only [show ¬(R n * R n * zmodWidth p +
            ((x1.val * C n + c'.val) * zmodWidth p + q') < R n * R n * zmodWidth p) by omega,
          ↓reduceIte, Nat.add_sub_cancel_left,
          show (x1.val * C n + c'.val) * zmodWidth p + q' < ckS2Out p R C n by
            dsimp only [ckS2Out]; rw [Nat.add_mul (R n * C n)]; omega]
        exact hyA x1 c' q' hq'
    · have hlc : (c1.val * R n + a2.val) * zmodWidth p + z < C n * R n * zmodWidth p :=
        ck_pair_lt (ck_pair_lt c1.isLt a2.isLt) hz
      have htot' : (R n * C n + c1.val * R n + a2.val) * zmodWidth p + z =
          R n * C n * zmodWidth p + ((c1.val * R n + a2.val) * zmodWidth p + z) := by ring
      rw [htot', StageSpec.eval_par _ _ _ n y2
        (by rw [StageSpec.outLen_seq, outLen_zmodMatMulStage, outLen_ckPassECStage]
            dsimp only; omega)]
      simp only [StageSpec.outLen_seq, outLen_zmodMatMulStage,
        show ¬(R n * C n * zmodWidth p + ((c1.val * R n + a2.val) * zmodWidth p + z) <
          R n * C n * zmodWidth p) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      unfold ckPassECStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2 hlc]
      simp only [← Nat.add_assoc, show (R n * C n + R n) * zmodWidth p + 1 +
        R n * R n * zmodWidth p + (c1.val * R n + a2.val) * zmodWidth p + z <
          ckS2Out p R C n by dsimp only [ckS2Out]; omega, ↓reduceIte]
      exact hyEC c1 a2 z hz
  · rw [inLen_zmodAddStage]
    have hpos : (r1.val * R n + r2.val) * (2 * zmodWidth p) + (zmodWidth p + w) <
        R n * R n * (2 * zmodWidth p) :=
      ck_pair_lt hr12 (by omega)
    rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_ckAddPrepStage]; exact hpos)]
    unfold ckAddPrepStage
    rw [StageSpec.eval_rewireConst _ (fun m ↦ R m * R m * (2 * zmodWidth p)) _ _ _ _ _ _ _ n _ hpos]
    have hlw : (r1.val * R n + r2.val) * zmodWidth p + w < R n * R n * zmodWidth p :=
      ck_pair_lt hr12 hw
    simp only [ck_mul_add_div (by omega : zmodWidth p + w < 2 * zmodWidth p),
      ck_mul_add_mod (by omega : zmodWidth p + w < 2 * zmodWidth p),
      show ¬(zmodWidth p + w < zmodWidth p) by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      show R n * R n * zmodWidth p + (r1.val * R n + r2.val) * zmodWidth p + w <
        R n * R n * zmodWidth p + R n * R n * zmodWidth p by omega]
    rw [StageSpec.eval_par _ _ _ n y2
      (by rw [outLen_ckEraecStage, outLen_ckPassDfStage]; dsimp only; omega)]
    simp only [outLen_ckEraecStage,
      show ¬(R n * R n * zmodWidth p + (r1.val * R n + r2.val) * zmodWidth p + w <
        R n * R n * zmodWidth p) by omega, ↓reduceIte,
      show R n * R n * zmodWidth p + (r1.val * R n + r2.val) * zmodWidth p + w -
        R n * R n * zmodWidth p = (r1.val * R n + r2.val) * zmodWidth p + w by omega]
    unfold ckPassDfStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2 hlw]
    simp only [← Nat.add_assoc, show (R n * C n + R n) * zmodWidth p + 1 +
      R n * R n * zmodWidth p + C n * R n * zmodWidth p +
      (r1.val * R n + r2.val) * zmodWidth p + w < ckS2Out p R C n by
        dsimp only [ckS2Out]; omega, ↓reduceIte]
    exact hyDf r1 r2 w hw

private theorem eval_ckXMatStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space) (n : ℕ) (y2 : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p)) (b : Fin (R n) → ZMod p)
    (ER : Matrix (Fin (R n)) (Fin (R n)) (ZMod p))
    (EC : Matrix (Fin (C n)) (Fin (R n)) (ZMod p))
    (Dfree : Matrix (Fin (R n)) (Fin (R n)) (ZMod p))
    (hdet : (ER * A * EC + Dfree).det ≠ 0)
    (hyA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth p →
      y2 ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (A i j) t)
    (hyb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + i.val) * zmodWidth p + t) = zmodToBits p (b i) t)
    (hyER : ∀ (a i : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + R n) * zmodWidth p + 1 + (a.val * R n + i.val) * zmodWidth p + t) =
        zmodToBits p (ER a i) t)
    (hyEC : ∀ (j : Fin (C n)) (a : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
        (j.val * R n + a.val) * zmodWidth p + t) = zmodToBits p (EC j a) t)
    (hyDf : ∀ (a c : Fin (R n)) (t : ℕ), t < zmodWidth p →
      y2 ((R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
        C n * R n * zmodWidth p + (a.val * R n + c.val) * zmodWidth p + t) =
        zmodToBits p (Dfree a c) t)
    (j : Fin (C n)) (k : Fin (C n + 1)) {t : ℕ} (ht : t < zmodWidth p) :
    let Ab : Matrix (Fin (R n)) (Fin (C n + 1)) (ZMod p) :=
      Matrix.of fun i c ↦ if h : c.val < C n then A i ⟨c.val, h⟩ else b i
    let Ptilde := ER * A * EC + Dfree
    (ckXMatStage p R C hR_poly hR_space hC_poly hC_space).eval n y2
        ((j.val * (C n + 1) + k.val) * zmodWidth p + t) =
      zmodToBits p ((EC * ((Ptilde.det⁻¹ • Ptilde.adjugate) * (ER * Ab))) j k) t := by
  intro Ab Ptilde
  have hC1_poly := poly_add hC_poly (poly_const 1)
  have hC1_space := budget_natAdd hC_space (budget_const 1)
  have hloc : (j.val * (C n + 1) + k.val) * zmodWidth p + t < C n * (C n + 1) * zmodWidth p :=
    ck_pair_lt (ck_pair_lt j.isLt k.isLt) ht
  unfold ckXMatStage
  rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatMulStage]; exact hloc)]
  refine eval_zmodMatMulStage C R (fun m ↦ C m + 1) hC_poly hC_space hR_poly hR_space
    hC1_poly hC1_space n _ EC ((Ptilde.det⁻¹ • Ptilde.adjugate) * (ER * Ab))
    (fun j' a' u hu ↦ ?_) (fun a' k' u hu ↦ ?_) j k ht
  · have hl : (j'.val * R n + a'.val) * zmodWidth p + u < C n * R n * zmodWidth p :=
      ck_pair_lt (ck_pair_lt j'.isLt a'.isLt) hu
    rw [StageSpec.eval_par _ _ _ n y2
      (by rw [outLen_ckPassECStage, StageSpec.outLen_seq, outLen_zmodMatMulStage]
          dsimp only; omega)]
    simp only [outLen_ckPassECStage, hl, ↓reduceIte]
    unfold ckPassECStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2 hl]
    simp only [← Nat.add_assoc, show (R n * C n + R n) * zmodWidth p + 1 +
      R n * R n * zmodWidth p + (j'.val * R n + a'.val) * zmodWidth p + u < ckS2Out p R C n by
        dsimp only [ckS2Out]; omega, ↓reduceIte]
    exact hyEC j' a' u hu
  · have hl : (a'.val * (C n + 1) + k'.val) * zmodWidth p + u < R n * (C n + 1) * zmodWidth p :=
      ck_pair_lt (ck_pair_lt a'.isLt k'.isLt) hu
    have htot : (C n * R n + a'.val * (C n + 1) + k'.val) * zmodWidth p + u =
        C n * R n * zmodWidth p + ((a'.val * (C n + 1) + k'.val) * zmodWidth p + u) := by ring
    rw [htot, StageSpec.eval_par _ _ _ n y2
      (by rw [outLen_ckPassECStage, StageSpec.outLen_seq, outLen_zmodMatMulStage]
          dsimp only; omega)]
    simp only [outLen_ckPassECStage,
      show ¬(C n * R n * zmodWidth p + ((a'.val * (C n + 1) + k'.val) * zmodWidth p + u) <
        C n * R n * zmodWidth p) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
    rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatMulStage]; exact hl)]
    refine eval_zmodMatMulStage R R (fun m ↦ C m + 1) hR_poly hR_space hR_poly hR_space
      hC1_poly hC1_space n _ (Ptilde.det⁻¹ • Ptilde.adjugate) (ER * Ab)
      (fun i1 i2 s hs ↦ ?_) (fun i1 k1 s hs ↦ ?_) a' k' hu
    · have hl1 : (i1.val * R n + i2.val) * zmodWidth p + s < R n * R n * zmodWidth p :=
        ck_pair_lt (ck_pair_lt i1.isLt i2.isLt) hs
      rw [StageSpec.eval_par _ _ _ n y2
        (by rw [outLen_ckPInvStage, StageSpec.outLen_seq, outLen_zmodMatMulStage]
            dsimp only; omega)]
      simp only [outLen_ckPInvStage, hl1, ↓reduceIte]
      exact eval_ckPInvStage R C hR_poly hR_space hC_poly hC_space n y2 A ER EC Dfree hdet
        hyA hyER hyEC hyDf i1 i2 hs
    · have hl2 : (i1.val * (C n + 1) + k1.val) * zmodWidth p + s <
          R n * (C n + 1) * zmodWidth p :=
        ck_pair_lt (ck_pair_lt i1.isLt k1.isLt) hs
      have htot2 : (R n * R n + i1.val * (C n + 1) + k1.val) * zmodWidth p + s =
          R n * R n * zmodWidth p + ((i1.val * (C n + 1) + k1.val) * zmodWidth p + s) := by ring
      rw [htot2, StageSpec.eval_par _ _ _ n y2
        (by rw [outLen_ckPInvStage, StageSpec.outLen_seq, outLen_zmodMatMulStage]
            dsimp only; omega)]
      simp only [outLen_ckPInvStage,
        show ¬(R n * R n * zmodWidth p + ((i1.val * (C n + 1) + k1.val) * zmodWidth p + s) <
          R n * R n * zmodWidth p) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left]
      rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_zmodMatMulStage]; exact hl2)]
      refine eval_zmodMatMulStage R R (fun m ↦ C m + 1) hR_poly hR_space hR_poly hR_space
        hC1_poly hC1_space n _ ER Ab (fun x1 x2 v hv ↦ ?_) (fun x1 c1 v hv ↦ ?_) i1 k1 hs
      · have hlt : (x1.val * R n + x2.val) * zmodWidth p + v < R n * R n * zmodWidth p :=
          ck_pair_lt (ck_pair_lt x1.isLt x2.isLt) hv
        unfold ckErAbPrepStage
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2
          (by dsimp only; rw [Nat.add_mul (R n * R n)]; omega)]
        simp only [hlt, ↓reduceIte, ← Nat.add_assoc,
          show (R n * C n + R n) * zmodWidth p + 1 +
            (x1.val * R n + x2.val) * zmodWidth p + v < ckS2Out p R C n by
            dsimp only [ckS2Out]; omega]
        exact hyER x1 x2 v hv
      · have hlt : (x1.val * (C n + 1) + c1.val) * zmodWidth p + v <
            R n * (C n + 1) * zmodWidth p :=
          ck_pair_lt (ck_pair_lt x1.isLt c1.isLt) hv
        have htot3 : (R n * R n + x1.val * (C n + 1) + c1.val) * zmodWidth p + v =
            R n * R n * zmodWidth p + ((x1.val * (C n + 1) + c1.val) * zmodWidth p + v) := by ring
        rw [htot3]
        unfold ckErAbPrepStage
        rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2
          (by dsimp only; rw [Nat.add_mul (R n * R n)]; omega)]
        simp only [show ¬(R n * R n * zmodWidth p +
            ((x1.val * (C n + 1) + c1.val) * zmodWidth p + v) < R n * R n * zmodWidth p) by
            omega, ↓reduceIte, Nat.add_sub_cancel_left,
          ck_mul_add_div hv, ck_mul_add_mod hv, ck_mul_add_div c1.isLt, ck_mul_add_mod c1.isLt,
          Ab, Matrix.of_apply]
        by_cases hcC : c1.val < C n
        · have hlt_in : (x1.val * C n + c1.val) * zmodWidth p + v <
              (R n * C n + R n) * zmodWidth p :=
            ck_pair_lt (show x1.val * C n + c1.val < R n * C n + R n from
              lt_of_lt_of_le (ck_pair_lt x1.isLt hcC) (Nat.le_add_right _ _)) hv
          simp only [hcC, ↓reduceIte, ↓reduceDIte, show (x1.val * C n + c1.val) * zmodWidth p + v <
            ckS2Out p R C n by dsimp only [ckS2Out]; omega]
          exact hyA x1 ⟨c1.val, hcC⟩ v hv
        · have hlt_in : (R n * C n + x1.val) * zmodWidth p + v <
              (R n * C n + R n) * zmodWidth p :=
            ck_pair_lt (show R n * C n + x1.val < R n * C n + R n by omega) hv
          simp only [hcC, ↓reduceIte, ↓reduceDIte, show (R n * C n + x1.val) * zmodWidth p + v <
            ckS2Out p R C n by dsimp only [ckS2Out]; omega]
          exact hyb x1 v hv

/-- Full semantic specification of `zmodPivotsCramerKernelStage`: simultaneously computes
solvability, `cramerParticularSol A b`, and `kernelBasisMatrix A`. -/
theorem eval_zmodPivotsCramerKernelStage {p : ℕ} [Fact p.Prime] (R C : ℕ → ℕ)
    (hR_poly hR_space hC_poly hC_space)
    (n : ℕ) (x : ℕ → Bool)
    (A : Matrix (Fin (R n)) (Fin (C n)) (ZMod p)) (b : Fin (R n) → ZMod p)
    (hA : ∀ (i : Fin (R n)) (j : Fin (C n)) (t : ℕ), t < zmodWidth p →
      x ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (A i j) t)
    (hb : ∀ (i : Fin (R n)) (t : ℕ), t < zmodWidth p →
      x ((R n * C n + i.val) * zmodWidth p + t) = zmodToBits p (b i) t) :
    let S := zmodPivotsCramerKernelStage p R C hR_poly hR_space hC_poly hC_space
    let B := zmodWidth p
    (S.eval n x 0 = true ↔ ∃ v : Fin (C n) → ZMod p, A *ᵥ v = b) ∧
    (∀ (j : Fin (C n)) (t : ℕ), t < B →
      S.eval n x (1 + j.val * B + t) = zmodToBits p (cramerParticularSol A b j) t) ∧
    (∀ (i j : Fin (C n)) (t : ℕ), t < B →
      S.eval n x (1 + C n * B + (i.val * C n + j.val) * B + t) =
        zmodToBits p (kernelBasisMatrix A i j) t) := by
  classical
  intro S B
  dsimp only [B]
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let Ab : Matrix (Fin (R n)) (Fin (C n + 1)) (ZMod p) :=
    Matrix.of fun i j ↦ if h : j.val < C n then A i ⟨j.val, h⟩ else b i
  have hcardC : (greedyColBasis A).card = A.rank := by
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
  let Ptilde : Matrix (Fin (R n)) (Fin (R n)) (ZMod p) := ER * A * EC + Dfree
  obtain ⟨hPtilde_det, hPtilde_spec⟩ := pivotedCramerMatrix_spec A Ab
  let Xmat : Matrix (Fin (C n)) (Fin (C n + 1)) (ZMod p) :=
    EC * (((Ptilde.det)⁻¹ • Ptilde.adjugate) * (ER * Ab))
  have hXmat_spec (j : Fin (C n)) (k : Fin (C n + 1)) :
      Xmat j k = cramerParticularSol A (Ab.col k) j :=
    hPtilde_spec j k
  obtain ⟨hy2_in, hy2_solv, hy2_ER, hy2_EC, hy2_Df, hy2_CP⟩ :=
    eval_zmodPivotExtractStage R C hR_poly hR_space hC_poly hC_space n x A b hA hb
  set y2 := (zmodPivotExtractStage p R C hR_poly hR_space hC_poly hC_space).eval n x
  have hy2_A (i : Fin (R n)) (j : Fin (C n)) (t : ℕ) (ht : t < zmodWidth p) :
      y2 ((i.val * C n + j.val) * zmodWidth p + t) = zmodToBits p (A i j) t := by
    rw [hy2_in _ (ck_pair_lt (show i.val * C n + j.val < R n * C n + R n from
      lt_of_lt_of_le (ck_pair_lt i.isLt j.isLt) (Nat.le_add_right _ _)) ht)]
    exact hA i j t ht
  have hy2_b (i : Fin (R n)) (t : ℕ) (ht : t < zmodWidth p) :
      y2 ((R n * C n + i.val) * zmodWidth p + t) = zmodToBits p (b i) t := by
    rw [hy2_in _ (ck_pair_lt (show R n * C n + i.val < R n * C n + R n by omega) ht)]
    exact hb i t ht
  have hXmat_eval (j : Fin (C n)) (k : Fin (C n + 1)) (t : ℕ) (ht : t < zmodWidth p) :
      (ckXMatStage p R C hR_poly hR_space hC_poly hC_space).eval n y2
        ((j.val * (C n + 1) + k.val) * zmodWidth p + t) = zmodToBits p (Xmat j k) t :=
    eval_ckXMatStage R C hR_poly hR_space hC_poly hC_space n y2 A b ER EC Dfree hPtilde_det
      hy2_A hy2_b hy2_ER hy2_EC hy2_Df j k ht
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: solvability bit at index `0`.
    dsimp only [S]; unfold zmodPivotsCramerKernelStage
    rw [StageSpec.eval_seq _ _ _ n x (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
        outLen_ckX0ExtractStage, outLen_ckKernStage]; omega)]
    rw [StageSpec.eval_par _ _ _ n y2 (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
        outLen_ckX0ExtractStage, outLen_ckKernStage]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
      outLen_ckX0ExtractStage, show 0 < 1 + C n * zmodWidth p by omega, ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n y2 (by
      simp only [StageSpec.outLen_seq, outLen_ckPassSolvStage, outLen_ckX0ExtractStage]; omega)]
    simp only [outLen_ckPassSolvStage, Nat.zero_lt_one, ↓reduceIte]
    unfold ckPassSolvStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2 (by omega)]
    simp only [show (R n * C n + R n) * zmodWidth p < ckS2Out p R C n by
      dsimp only [ckS2Out]; omega, ↓reduceIte]
    exact hy2_solv
  · -- Part 2: `cramerParticularSol A b` at `1 + j * B + t`.
    intro j t ht
    have hlt_x0 : j.val * zmodWidth p + t < C n * zmodWidth p := ck_pair_lt j.isLt ht
    dsimp only [S]; unfold zmodPivotsCramerKernelStage
    rw [StageSpec.eval_seq _ _ _ n x (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
        outLen_ckX0ExtractStage, outLen_ckKernStage]; omega)]
    rw [StageSpec.eval_par _ _ _ n y2 (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
        outLen_ckX0ExtractStage, outLen_ckKernStage]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
      outLen_ckX0ExtractStage, show 1 + j.val * zmodWidth p + t < 1 + C n * zmodWidth p by omega,
      ↓reduceIte]
    rw [StageSpec.eval_par _ _ _ n y2 (by
      simp only [StageSpec.outLen_seq, outLen_ckPassSolvStage, outLen_ckX0ExtractStage]; omega)]
    simp only [outLen_ckPassSolvStage, show ¬(1 + j.val * zmodWidth p + t < 1) by omega,
      ↓reduceIte, show 1 + j.val * zmodWidth p + t - 1 = j.val * zmodWidth p + t by omega]
    rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_ckX0ExtractStage]; exact hlt_x0)]
    unfold ckX0ExtractStage
    rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n _ hlt_x0]
    have hlt_X : (j.val * (C n + 1) + C n) * zmodWidth p + t < C n * (C n + 1) * zmodWidth p :=
      ck_pair_lt (ck_pair_lt j.isLt (Nat.lt_succ_self (C n))) ht
    simp only [ck_mul_add_div ht, ck_mul_add_mod ht, hlt_X, ↓reduceIte]
    have hcol_b : Ab.col ⟨C n, Nat.lt_succ_self (C n)⟩ = b := by funext i; simp [Ab]
    rw [hXmat_eval j ⟨C n, Nat.lt_succ_self (C n)⟩ t ht, hXmat_spec j ⟨C n, Nat.lt_succ_self _⟩,
      hcol_b]
  · -- Part 3: `kernelBasisMatrix A i j` at `1 + C * B + (i * C + j) * B + t`.
    intro i j t ht
    have hij : i.val * C n + j.val < C n * C n := ck_pair_lt i.isLt j.isLt
    have hlt_k : (i.val * C n + j.val) * zmodWidth p + t < C n * C n * zmodWidth p :=
      ck_pair_lt hij ht
    dsimp only [S]; unfold zmodPivotsCramerKernelStage
    rw [StageSpec.eval_seq _ _ _ n x (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
        outLen_ckX0ExtractStage, outLen_ckKernStage]; omega)]
    rw [StageSpec.eval_par _ _ _ n y2 (by
      simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
        outLen_ckX0ExtractStage, outLen_ckKernStage]; omega)]
    simp only [StageSpec.outLen_par, StageSpec.outLen_seq, outLen_ckPassSolvStage,
      outLen_ckX0ExtractStage,
      show ¬(1 + C n * zmodWidth p + (i.val * C n + j.val) * zmodWidth p + t <
        1 + C n * zmodWidth p) by omega, ↓reduceIte,
      show 1 + C n * zmodWidth p + (i.val * C n + j.val) * zmodWidth p + t -
        (1 + C n * zmodWidth p) = (i.val * C n + j.val) * zmodWidth p + t by omega]
    unfold ckKernStage
    rw [StageSpec.eval_seq _ _ _ n y2
      (by rw [StageSpec.outLen_fanout, outLen_zmodKernEntryStage]; exact hlt_k)]
    have hfanK : (i.val * C n + j.val) * zmodWidth p + t =
        (i.val * C n + j.val) * (zmodKernEntryStage p).outLen n + t := by
      rw [outLen_zmodKernEntryStage]
    rw [hfanK, StageSpec.eval_fanout (fun m ↦ C m * C m) _ _ _ n _ hij
      (by rw [outLen_zmodKernEntryStage]; exact ht)]
    have hcol_j : Ab.col ⟨j.val, by omega⟩ = A.col j := by funext r; simp [Ab, j.isLt]
    rw [kernelBasisMatrix_apply]
    have hXij : Xmat i ⟨j.val, by omega⟩ = cramerParticularSol A (A.col j) i := by
      rw [hXmat_spec i ⟨j.val, by omega⟩, hcol_j]
    have hkern_eq : (if j ∈ greedyColBasis A then (0 : ZMod p)
        else (if i = j then 1 else 0) - cramerParticularSol A (A.col j) i) =
        (if decide (j ∈ greedyColBasis A) then (0 : ZMod p)
        else (if decide (i = j) then 1 else 0) - Xmat i ⟨j.val, by omega⟩) := by
      rw [hXij]; simp
    rw [hkern_eq]
    refine eval_zmodKernEntryStage n _ (decide (j ∈ greedyColBasis A)) (decide (i = j))
      (Xmat i ⟨j.val, by omega⟩) ?_ ?_ (fun u hu ↦ ?_) ht
    all_goals rw [inLen_zmodKernEntryStage]
    · have hp_lt := ck_pair_lt hij (by omega : 0 < 2 + zmodWidth p)
      rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_ckKernPrepStage]; exact hp_lt)]
      unfold ckKernPrepStage
      rw [StageSpec.eval_rewireConst _ (fun m ↦ C m * C m * (2 + zmodWidth p)) _ _ _ _ _ _ _ n _
        hp_lt]
      simp only [show C n ≠ 0 by omega, ↓reduceIte,
        ck_mul_add_div (by omega : 0 < 2 + zmodWidth p),
        ck_mul_add_mod (by omega : 0 < 2 + zmodWidth p),
        ck_mul_add_mod j.isLt, show j.val < C n + C n * (C n + 1) * zmodWidth p by omega]
      rw [StageSpec.eval_par _ _ _ n y2
        (by rw [outLen_ckPassCPStage, outLen_ckXMatStage]; dsimp only; omega)]
      simp only [outLen_ckPassCPStage, j.isLt, ↓reduceIte]
      unfold ckPassCPStage
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n y2 j.isLt]
      simp only [show (R n * C n + R n) * zmodWidth p + 1 + R n * R n * zmodWidth p +
        C n * R n * zmodWidth p + R n * R n * zmodWidth p + j.val < ckS2Out p R C n by
          dsimp only [ckS2Out]; omega, ↓reduceIte]
      by_cases hj : j ∈ greedyColBasis A
      · simp [hj, (hy2_CP j).mpr hj]
      · simp [hj, Bool.eq_false_iff.mpr fun h ↦ hj ((hy2_CP j).mp h)]
    · have hp_lt := ck_pair_lt hij (by omega : 1 < 2 + zmodWidth p)
      rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_ckKernPrepStage]; exact hp_lt)]
      unfold ckKernPrepStage
      rw [StageSpec.eval_rewireConst _ (fun m ↦ C m * C m * (2 + zmodWidth p)) _ _ _ _ _ _ _ n _
        hp_lt]
      simp only [show C n ≠ 0 by omega, ↓reduceIte,
        ck_mul_add_div (by omega : 1 < 2 + zmodWidth p),
        ck_mul_add_mod (by omega : 1 < 2 + zmodWidth p),
        show (1 : ℕ) ≠ 0 by omega, ck_mul_add_div j.isLt, ck_mul_add_mod j.isLt]
      by_cases heq : i = j
      · subst heq
        simp [show ¬(C n + C n * (C n + 1) * zmodWidth p + 1 <
          C n + C n * (C n + 1) * zmodWidth p) by omega]
      · have hne : i.val ≠ j.val := fun h ↦ heq (Fin.ext h)
        simp [heq, hne]
    · have hp_lt := ck_pair_lt hij (by omega : 2 + u < 2 + zmodWidth p)
      rw [StageSpec.eval_seq _ _ _ n y2 (by rw [outLen_ckKernPrepStage]; exact hp_lt)]
      unfold ckKernPrepStage
      rw [StageSpec.eval_rewireConst _ (fun m ↦ C m * C m * (2 + zmodWidth p)) _ _ _ _ _ _ _ n _
        hp_lt]
      have hlt_x : (i.val * (C n + 1) + j.val) * zmodWidth p + u < C n * (C n + 1) * zmodWidth p :=
        ck_pair_lt (ck_pair_lt i.isLt (by omega)) hu
      simp only [show C n ≠ 0 by omega, ↓reduceIte,
        ck_mul_add_div (by omega : 2 + u < 2 + zmodWidth p),
        ck_mul_add_mod (by omega : 2 + u < 2 + zmodWidth p),
        show 2 + u ≠ 0 by omega, show 2 + u ≠ 1 by omega,
        ck_mul_add_div j.isLt, ck_mul_add_mod j.isLt, Nat.add_sub_cancel_left,
        show C n + (i.val * (C n + 1) + j.val) * zmodWidth p + u <
          C n + C n * (C n + 1) * zmodWidth p by omega]
      rw [StageSpec.eval_par _ _ _ n y2
        (by rw [outLen_ckPassCPStage, outLen_ckXMatStage]; dsimp only; omega)]
      simp only [outLen_ckPassCPStage,
        show ¬(C n + (i.val * (C n + 1) + j.val) * zmodWidth p + u < C n) by omega, ↓reduceIte,
        show C n + (i.val * (C n + 1) + j.val) * zmodWidth p + u - C n =
          (i.val * (C n + 1) + j.val) * zmodWidth p + u by omega]
      exact hXmat_eval i ⟨j.val, by omega⟩ u hu

end PivotsCramerKernelNC2

end Papers.arxiv_0909_5313
