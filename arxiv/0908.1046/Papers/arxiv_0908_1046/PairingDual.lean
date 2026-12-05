module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Examples
public import Mathlib.GroupTheory.Perm.Fin
public import Papers.arxiv_0908_1046.Pairing
public import TauCeti.Algebra.HopfAlgebra.Cancellation
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Galois-Operator Adjointness, Pairing Redundancy, and Canonical Dual Pairing

Galois-operator adjointness and non-degenerate axiom redundancy for pairings of complex Hopf
$*$-algebras, together with the canonical evaluation pairing between a finite-dimensional complex
Hopf $*$-algebra `H` and its convolution dual `TauCeti.ConvolutionDual ℂ H`, from Ming Liu,
Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum Double of Finite Hopf C*-Algebras*
(`arXiv:0908.1046v1`).

## Main declarations
- `Papers.arxiv_0908_1046.tensorPairing_galoisMapT2_eq_galoisMapT1`,
  `Papers.arxiv_0908_1046.tensorPairing_leftMulComulEquiv_eq_comulMulRightEquiv`,
  `Papers.arxiv_0908_1046.tensorPairing_leftMulComulEquiv_symm_eq_comulMulRightEquiv_symm`,
  `Papers.arxiv_0908_1046.pair_antipode_leftActBA_rightActAB`: adjointness of the Hopf-Galois
  operators $T_2^A(a \otimes a') = (a \otimes 1_A)\Delta_A(a')$ and
  $T_1^B(b \otimes b') = \Delta_B(b)(1_B \otimes b')$ and their inverses, plus antipode symmetry
  on mutual actions.
- `Papers.arxiv_0908_1046.rightActBA_one_of_separatingLeft`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_one_right_of_separatingLeft`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_one_left_of_separatingRight`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_antipode_of_nondegenerate`,
  `Papers.arxiv_0908_1046.IsStarPairing.of_nondegenerate`,
  `Papers.arxiv_0908_1046.IsNondegenerateStarPairing.of_nondegenerate`: redundancy of the two
  unit-counit axioms and antipode symmetry for non-degenerate pairings, with sharpness witness
  `Papers.arxiv_0908_1046.not_isStarPairing_zero_complex`.
- `Papers.arxiv_0908_1046.canonicalDualPairing`,
  `Papers.arxiv_0908_1046.canonicalDualPairing_nondegenerate`,
  `Papers.arxiv_0908_1046.canonicalDualPairing_starModule`,
  `Papers.arxiv_0908_1046.canonicalDualPairing_starCoalgebra`,
  `Papers.arxiv_0908_1046.convolutionDualStarRing`,
  `Papers.arxiv_0908_1046.isStarPairing_canonicalDualPairing`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_canonicalDualPairing`,
  `Papers.arxiv_0908_1046.exists_isNondegenerateStarPairing_canonicalDualPairing`,
  `Papers.arxiv_0908_1046.exists_isNondegenerateStarPairing_monoidAlgebra_permFin3`: canonical
  evaluation pairing between `H` and `TauCeti.ConvolutionDual ℂ H`, dual Hopf $*$-algebra laws,
  and non-commutative benchmark on $\mathbb{C}[S_3]$.

## Source correspondence
`main.tex` (`arXiv:0908.1046v1`):
- Section 2, Remark 2.6 (2) (lines 223–236):
  `Papers.arxiv_0908_1046.tensorPairing_galoisMapT2_eq_galoisMapT1`,
  `Papers.arxiv_0908_1046.tensorPairing_leftMulComulEquiv_eq_comulMulRightEquiv`,
  `Papers.arxiv_0908_1046.tensorPairing_leftMulComulEquiv_symm_eq_comulMulRightEquiv_symm`,
  `Papers.arxiv_0908_1046.rightActBA_one_of_separatingLeft`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_one_right_of_separatingLeft`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_one_left_of_separatingRight`,
  `Papers.arxiv_0908_1046.pair_antipode_leftActBA_rightActAB`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_antipode_of_nondegenerate`,
  `Papers.arxiv_0908_1046.IsStarPairing.of_nondegenerate`,
  `Papers.arxiv_0908_1046.IsNondegenerateStarPairing.of_nondegenerate`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_iff_of_nondegenerate`.
- Section 3, Example 3.10 dual pairing prerequisite (lines 484–491):
  `Papers.arxiv_0908_1046.canonicalDualPairing`,
  `Papers.arxiv_0908_1046.convolutionDualStarRing`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_canonicalDualPairing`,
  `Papers.arxiv_0908_1046.exists_isNondegenerateStarPairing_canonicalDualPairing`,
  `Papers.arxiv_0908_1046.exists_isNondegenerateStarPairing_monoidAlgebra_permFin3`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_0908_1046
open scoped TensorProduct Coalgebra
private lemma tensorPairing_flip {A B C D : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] [AddCommMonoid C] [Module ℂ C] [AddCommMonoid D] [Module ℂ D]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : C →ₗ[ℂ] D →ₗ[ℂ] ℂ) (t : A ⊗[ℂ] C) (u : B ⊗[ℂ] D) :
    Bialgebra.tensorPairing P.flip Q.flip u t = Bialgebra.tensorPairing P Q t u :=
  TensorProduct.inductionOn t
    (fun a c ↦ TensorProduct.inductionOn u (fun b d ↦ by simp [Bialgebra.tensorPairing_tmul])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
/-! ### 1. Galois-Operator Adjointness and Redundancy under Non-Degeneracy -/
section NondegenerateRedundancy
section BialgebraGaloisAdjointness
variable {A B : Type*} [Semiring A] [Bialgebra ℂ A] [Semiring B] [Bialgebra ℂ B]
private lemma pair_leftActBA_of_comul_left {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (b : B) (a : A) (b' : B) : P (leftActBA P b a) b' = P a (b' * b) := by
  let r := ℛ ℂ a
  rw [leftActBA_apply_sum P b r, map_sum, LinearMap.sum_apply, ← hcomulL a b' b,
    ← r.eq, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Bialgebra.tensorPairing_tmul, mul_comm]
private lemma pair_rightActAB_of_comul_right {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (a : A) (b : B) (a' : A) : P a (rightActAB P b a') = P (a' * a) b := by
  let r := ℛ ℂ b
  rw [rightActAB_apply_sum P r a', map_sum, ← hcomulR a' a b, ← r.eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, Bialgebra.tensorPairing_tmul]
/-- Adjointness of the Galois maps $T_2^A(a \otimes a') = (a \otimes 1_A)\Delta_A(a')$ and
$T_1^B(b \otimes b') = \Delta_B(b)(1_B \otimes b')$ under left and right comultiplication-duality
of `P`: both sides equal $P(b' \triangleright a', b \triangleleft a)$. -/
theorem tensorPairing_galoisMapT2_eq_galoisMapT1 {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (a a' : A) (b b' : B) :
    Bialgebra.tensorPairing P P ((a ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul a') (b ⊗ₜ[ℂ] b') =
      Bialgebra.tensorPairing P P (a ⊗ₜ[ℂ] a') (Coalgebra.comul b * ((1 : B) ⊗ₜ[ℂ] b')) := by
  let ra := ℛ ℂ a'; let rb := ℛ ℂ b
  have hL : Bialgebra.tensorPairing P P ((a ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul a') (b ⊗ₜ[ℂ] b') =
      P (leftActBA P b' a') (rightActAB P b a) := by
    rw [← ra.eq, Finset.mul_sum, map_sum, LinearMap.sum_apply, leftActBA_apply_sum P b' ra,
      map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Bialgebra.tensorPairing_tmul,
      map_smul, LinearMap.smul_apply, smul_eq_mul,
      pair_rightActAB_of_comul_right hcomulR (ra.left i) b a, mul_comm]
  have hR : Bialgebra.tensorPairing P P (a ⊗ₜ[ℂ] a') (Coalgebra.comul b * ((1 : B) ⊗ₜ[ℂ] b')) =
      P (leftActBA P b' a') (rightActAB P b a) := by
    rw [← rb.eq, Finset.sum_mul, map_sum, rightActAB_apply_sum P rb a, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Bialgebra.tensorPairing_tmul,
      map_smul, smul_eq_mul, pair_leftActBA_of_comul_left hcomulL b' a' (rb.right j)]
  exact hL.trans hR.symm
end BialgebraGaloisAdjointness
section HopfGaloisAndRedundancy
variable {A B : Type*} [Ring A] [HopfAlgebra ℂ A] [Ring B] [HopfAlgebra ℂ B]
/-- Full-tensor Galois-operator adjointness between `TauCeti.HopfAlgebra.leftMulComulEquiv`
($T_2^A$) and `TauCeti.HopfAlgebra.comulMulRightEquiv` ($T_1^B$) under comultiplication duality. -/
theorem tensorPairing_leftMulComulEquiv_eq_comulMulRightEquiv {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (t : A ⊗[ℂ] A) (u : B ⊗[ℂ] B) :
    Bialgebra.tensorPairing P P (TauCeti.HopfAlgebra.leftMulComulEquiv (R := ℂ) t) u =
      Bialgebra.tensorPairing P P t (TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ) u) :=
  TensorProduct.inductionOn t
    (fun a a' ↦ TensorProduct.inductionOn u
      (fun b b' ↦ by
        rw [TauCeti.HopfAlgebra.leftMulComulEquiv_tmul,
          TauCeti.HopfAlgebra.comulMulRightEquiv_tmul]
        exact tensorPairing_galoisMapT2_eq_galoisMapT1 hcomulL hcomulR a a' b b')
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
/-- Adjointness for the inverse Hopf-Galois equivalences $(T_2^A)^{-1}$ and $(T_1^B)^{-1}$ under
comultiplication duality. -/
theorem tensorPairing_leftMulComulEquiv_symm_eq_comulMulRightEquiv_symm {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (t : A ⊗[ℂ] A) (u : B ⊗[ℂ] B) :
    Bialgebra.tensorPairing P P ((TauCeti.HopfAlgebra.leftMulComulEquiv (R := ℂ)).symm t) u =
      Bialgebra.tensorPairing P P t ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).symm u) := by
  have h := tensorPairing_leftMulComulEquiv_eq_comulMulRightEquiv hcomulL hcomulR
    ((TauCeti.HopfAlgebra.leftMulComulEquiv (R := ℂ)).symm t)
    ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).symm u)
  simpa only [LinearEquiv.apply_symm_apply] using h.symm
/-- Antipode symmetry on mutual-action elements: under left and right comultiplication duality
alone, $P(S_A(b' \triangleright a'), b \triangleleft a) =
P(b' \triangleright a', S_B(b \triangleleft a))$ for all `a a' : A` and `b b' : B`. -/
theorem pair_antipode_leftActBA_rightActAB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (a a' : A) (b b' : B) :
    P (HopfAlgebra.antipode ℂ (leftActBA P b' a')) (rightActAB P b a) =
      P (leftActBA P b' a') (HopfAlgebra.antipode ℂ (rightActAB P b a)) := by
  let ra := ℛ ℂ a'; let rb := ℛ ℂ b
  have hsymm := tensorPairing_leftMulComulEquiv_symm_eq_comulMulRightEquiv_symm hcomulL hcomulR
    (a ⊗ₜ[ℂ] a') (b ⊗ₜ[ℂ] b')
  have hL : Bialgebra.tensorPairing P P
      ((TauCeti.HopfAlgebra.leftMulComulEquiv (R := ℂ)).symm (a ⊗ₜ[ℂ] a')) (b ⊗ₜ[ℂ] b') =
      P (HopfAlgebra.antipode ℂ (leftActBA P b' a')) (rightActAB P b a) := by
    rw [TauCeti.HopfAlgebra.leftMulComulEquiv_symm_tmul, ← ra.eq, map_sum, Finset.mul_sum,
      map_sum, LinearMap.sum_apply, leftActBA_apply_sum P b' ra, map_sum, map_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Bialgebra.tensorPairing_tmul, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      pair_rightActAB_of_comul_right hcomulR _ b a, mul_comm]
  have hR : Bialgebra.tensorPairing P P (a ⊗ₜ[ℂ] a')
      ((TauCeti.HopfAlgebra.comulMulRightEquiv (R := ℂ)).symm (b ⊗ₜ[ℂ] b')) =
      P (leftActBA P b' a') (HopfAlgebra.antipode ℂ (rightActAB P b a)) := by
    rw [TauCeti.HopfAlgebra.comulMulRightEquiv_symm_tmul, ← rb.eq, map_sum, Finset.sum_mul,
      map_sum, rightActAB_apply_sum P rb a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Bialgebra.tensorPairing_tmul, map_smul, map_smul, smul_eq_mul,
      pair_leftActBA_of_comul_left hcomulL b' a' _]
  exact hL.symm.trans (hsymm.trans hR)
/-- Under left-separation and left comultiplication duality, acting on `a : A` on the right by
`1 : B` fixes `a` ($\sum_{(a)} P(a_{(1)}, 1_B) a_{(2)} = a$). -/
theorem rightActBA_one_of_separatingLeft {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hsep : P.SeparatingLeft)
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (a : A) : rightActBA P a 1 = a := by
  have hpair (b : B) : P (rightActBA P a 1) b = P a b := by
    let r := ℛ ℂ a
    rw [rightActBA_apply_sum P r 1, map_sum, LinearMap.sum_apply, ← one_mul b, ← hcomulL a 1 b,
      ← r.eq, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Bialgebra.tensorPairing_tmul, one_mul]
  exact sub_eq_zero.mp <| hsep (rightActBA P a 1 - a) fun b ↦ by simp [hpair b]
/-- Under left-separation and left comultiplication duality, `P a 1 = Coalgebra.counit a` holds
automatically by applying `Coalgebra.counit` to `rightActBA P a 1 = a`. -/
theorem IsStarPairing.pair_one_right_of_separatingLeft {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hsep : P.SeparatingLeft)
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (a : A) : P a 1 = Coalgebra.counit a := by
  let r := ℛ ℂ a
  have hcou : ∑ i ∈ r.index, P (r.left i) 1 * Coalgebra.counit (R := ℂ) (r.right i) =
      Coalgebra.counit (R := ℂ) a := by
    have h0 := congrArg (Coalgebra.counit (R := ℂ) (A := A))
      (rightActBA_one_of_separatingLeft hsep hcomulL a)
    rw [rightActBA_apply_sum P r 1, map_sum] at h0; simpa only [map_smul, smul_eq_mul] using h0
  have ha1 : ∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.right i) • r.left i = a := by
    have hlt := congrArg (TensorProduct.rid ℂ A) (Coalgebra.sum_tmul_counit_eq r)
    simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using hlt
  calc
    P a 1 = P (∑ i ∈ r.index, Coalgebra.counit (R := ℂ) (r.right i) • r.left i) 1 := by rw [ha1]
    _ = ∑ i ∈ r.index, P (r.left i) 1 * Coalgebra.counit (R := ℂ) (r.right i) := by
          rw [map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]
    _ = Coalgebra.counit a := hcou
/-- Under right-separation and right comultiplication duality, `P 1 b = Coalgebra.counit b` holds
automatically. -/
theorem IsStarPairing.pair_one_left_of_separatingRight {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hsep : P.SeparatingRight)
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (b : B) : P 1 b = Coalgebra.counit b :=
  IsStarPairing.pair_one_right_of_separatingLeft (P := P.flip)
    (LinearMap.flip_separatingLeft.mpr hsep)
    (fun b' a₁ a₂ ↦ by rw [tensorPairing_flip, hcomulR]; rfl) b
/-- Under non-degeneracy and the two comultiplication-duality axioms, antipode symmetry
`P (HopfAlgebra.antipode ℂ a) b = P a (HopfAlgebra.antipode ℂ b)` holds automatically by
specializing `pair_antipode_leftActBA_rightActAB` at `1_A` and `1_B`. -/
theorem IsStarPairing.pair_antipode_of_nondegenerate {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hnd : P.Nondegenerate)
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (a : A) (b : B) : P (HopfAlgebra.antipode ℂ a) b = P a (HopfAlgebra.antipode ℂ b) := by
  have honeR : P.flip 1 = Coalgebra.counit :=
    LinearMap.ext (IsStarPairing.pair_one_right_of_separatingLeft hnd.1 hcomulL)
  have honeL : P 1 = Coalgebra.counit :=
    LinearMap.ext (IsStarPairing.pair_one_left_of_separatingRight hnd.2 hcomulR)
  have ha : leftActBA P 1 a = a := by
    rw [leftActBA_apply, honeR, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  have hb : rightActAB P b 1 = b := by
    rw [rightActAB_apply, honeL, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  simpa only [ha, hb] using pair_antipode_leftActBA_rightActAB hcomulL hcomulR 1 a b 1
end HopfGaloisAndRedundancy
section StarPairingRedundancy
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B]
/-- Galois-operator adjointness specialized to any `IsStarPairing`. -/
theorem IsStarPairing.tensorPairing_galoisMapT2_eq_galoisMapT1 {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) (a a' : A) (b b' : B) :
    Bialgebra.tensorPairing P P ((a ⊗ₜ[ℂ] (1 : A)) * Coalgebra.comul a') (b ⊗ₜ[ℂ] b') =
      Bialgebra.tensorPairing P P (a ⊗ₜ[ℂ] a') (Coalgebra.comul b * ((1 : B) ⊗ₜ[ℂ] b')) :=
  Papers.arxiv_0908_1046.tensorPairing_galoisMapT2_eq_galoisMapT1
    hP.pair_comul_left hP.pair_comul_right a a' b b'
/-- A non-degenerate bilinear form satisfying the two comultiplication-duality equations and left
star-antipode adjointness automatically satisfies unit-counit duality and antipode symmetry, hence
forms an `IsStarPairing`. -/
theorem IsStarPairing.of_nondegenerate {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hnd : P.Nondegenerate)
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (hstarL : ∀ (a : A) (b : B), P (star a) b = star (P a (star (HopfAlgebra.antipode ℂ b)))) :
    IsStarPairing P where
  pair_comul_left := hcomulL; pair_comul_right := hcomulR; pair_star_left := hstarL
  pair_one_right := IsStarPairing.pair_one_right_of_separatingLeft hnd.1 hcomulL
  pair_one_left := IsStarPairing.pair_one_left_of_separatingRight hnd.2 hcomulR
  pair_antipode := IsStarPairing.pair_antipode_of_nondegenerate hnd hcomulL hcomulR
/-- Constructor for `IsNondegenerateStarPairing` requiring only non-degeneracy, comultiplication
duality, and left star-antipode adjointness. -/
theorem IsNondegenerateStarPairing.of_nondegenerate {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hnd : P.Nondegenerate)
    (hcomulL : ∀ (a : A) (b₁ b₂ : B),
      Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂))
    (hcomulR : ∀ (a₁ a₂ : A) (b : B),
      Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b)
    (hstarL : ∀ (a : A) (b : B), P (star a) b = star (P a (star (HopfAlgebra.antipode ℂ b)))) :
    IsNondegenerateStarPairing P :=
  { toIsStarPairing := IsStarPairing.of_nondegenerate hnd hcomulL hcomulR hstarL
    nondegenerate := hnd }
/-- Equivalence characterizing `IsNondegenerateStarPairing P` for any non-degenerate `P` solely
by the first three pairing equations. -/
theorem isNondegenerateStarPairing_iff_of_nondegenerate {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hnd : P.Nondegenerate) :
    IsNondegenerateStarPairing P ↔
      (∀ (a : A) (b₁ b₂ : B),
        Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂)) ∧
      (∀ (a₁ a₂ : A) (b : B),
        Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b) ∧
      (∀ (a : A) (b : B), P (star a) b = star (P a (star (HopfAlgebra.antipode ℂ b)))) :=
  ⟨fun hP ↦ ⟨hP.pair_comul_left, hP.pair_comul_right, hP.pair_star_left⟩,
   fun ⟨h1, h2, h3⟩ ↦ IsNondegenerateStarPairing.of_nondegenerate hnd h1 h2 h3⟩
/-- Sharpness of non-degeneracy in `IsStarPairing.of_nondegenerate`: the zero bilinear form on `ℂ`
satisfies both comultiplication-duality equations and star-antipode adjointness, yet is not an
`IsStarPairing` because unit-counit duality fails at `1`. -/
theorem not_isStarPairing_zero_complex :
    let z : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ := 0
    (∀ a b₁ b₂ : ℂ, Bialgebra.tensorPairing z z (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = z a (b₁ * b₂)) ∧
      (∀ a₁ a₂ b : ℂ,
        Bialgebra.tensorPairing z z (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = z (a₁ * a₂) b) ∧
      (∀ a b : ℂ, z (star a) b = star (z a (star (HopfAlgebra.antipode ℂ b)))) ∧
      ¬ IsStarPairing z := by
  refine ⟨fun a b₁ b₂ ↦ by simp [CommSemiring.comul_apply, Bialgebra.tensorPairing_tmul],
    fun a₁ a₂ b ↦ by simp [CommSemiring.comul_apply, Bialgebra.tensorPairing_tmul],
    fun a b ↦ by simp, fun h ↦ ?_⟩
  have h1 := h.pair_one_right 1; simp at h1
end StarPairingRedundancy
end NondegenerateRedundancy
/-! ### 2. Canonical Evaluation Pairing on `TauCeti.ConvolutionDual ℂ H` -/
section CanonicalDualPairing
/-- Canonical evaluation pairing between a complex vector space `H` and its convolution dual
`TauCeti.ConvolutionDual ℂ H`, sending `(a, μ)` to `μ.ofConv a`. -/
noncomputable def canonicalDualPairing (H : Type*) [AddCommMonoid H] [Module ℂ H] :
    H →ₗ[ℂ] TauCeti.ConvolutionDual ℂ H →ₗ[ℂ] ℂ :=
  (Module.Dual.eval ℂ H).compl₂ (WithConv.linearEquiv ℂ (Module.Dual ℂ H)).toLinearMap
/-- Definitional unfolding of `canonicalDualPairing`. -/
theorem canonicalDualPairing_def (H : Type*) [AddCommMonoid H] [Module ℂ H] :
    canonicalDualPairing H =
      (Module.Dual.eval ℂ H).compl₂ (WithConv.linearEquiv ℂ (Module.Dual ℂ H)).toLinearMap := by
  rfl
/-- Evaluating `canonicalDualPairing H` on `a : H` and `μ : TauCeti.ConvolutionDual ℂ H` yields
`μ.ofConv a`. -/
@[simp, grind =] theorem canonicalDualPairing_apply {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (a : H) (μ : TauCeti.ConvolutionDual ℂ H) : canonicalDualPairing H a μ = μ.ofConv a := by rfl
/-- The canonical evaluation pairing `canonicalDualPairing H` is non-degenerate on any complex
vector space `H`. -/
theorem canonicalDualPairing_nondegenerate (H : Type*) [AddCommGroup H] [Module ℂ H] :
    (canonicalDualPairing H).Nondegenerate := by
  refine ⟨fun a ha ↦ ?_, fun μ hμ ↦ ?_⟩
  · exact (Module.forall_dual_apply_eq_zero_iff ℂ a).mp fun φ ↦ ha (WithConv.toConv φ)
  · apply WithConv.ofConv_injective; ext a; exact hμ a
section HopfPairingLawsBasic
variable {H : Type*} [Ring H] [HopfAlgebra ℂ H]
/-- Left comultiplication-multiplication duality for `canonicalDualPairing H`. -/
theorem canonicalDualPairing_pair_comul_left (a : H) (μ ν : TauCeti.ConvolutionDual ℂ H) :
    Bialgebra.tensorPairing (canonicalDualPairing H) (canonicalDualPairing H)
        (Coalgebra.comul a) (μ ⊗ₜ[ℂ] ν) = canonicalDualPairing H a (μ * ν) := by
  let r := ℛ ℂ a
  rw [← r.eq, map_sum, LinearMap.sum_apply, canonicalDualPairing_apply, r.convMul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Bialgebra.tensorPairing_tmul, canonicalDualPairing_apply, canonicalDualPairing_apply]
/-- Right unit-counit duality for `canonicalDualPairing H`. -/
theorem canonicalDualPairing_pair_one_right (a : H) :
    canonicalDualPairing H a (1 : TauCeti.ConvolutionDual ℂ H) = Coalgebra.counit a := by
  rw [canonicalDualPairing_apply, LinearMap.ofConv_one_eq_counit]
end HopfPairingLawsBasic
section HopfPairingLawsFinite
variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
private lemma tensorPairing_canonicalDualPairing_eq_dualDistribEquiv
    (a₁ a₂ : H) (z : TauCeti.ConvolutionDual ℂ H ⊗[ℂ] TauCeti.ConvolutionDual ℂ H) :
    Bialgebra.tensorPairing (canonicalDualPairing H) (canonicalDualPairing H) (a₁ ⊗ₜ[ℂ] a₂) z =
      TauCeti.ConvolutionDual.dualDistribEquiv ℂ H z (a₁ ⊗ₜ[ℂ] a₂) := by
  induction z using TensorProduct.inductionOn with
  | tmul μ ν =>
      rw [Bialgebra.tensorPairing_tmul, TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply]; rfl
  | add z₁ z₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
/-- Right comultiplication-multiplication duality for `canonicalDualPairing H`. -/
theorem canonicalDualPairing_pair_comul_right (a₁ a₂ : H) (μ : TauCeti.ConvolutionDual ℂ H) :
    Bialgebra.tensorPairing (canonicalDualPairing H) (canonicalDualPairing H)
        (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul μ) = canonicalDualPairing H (a₁ * a₂) μ := by
  rw [tensorPairing_canonicalDualPairing_eq_dualDistribEquiv,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply]; rfl
/-- Left unit-counit duality for `canonicalDualPairing H`. -/
theorem canonicalDualPairing_pair_one_left (μ : TauCeti.ConvolutionDual ℂ H) :
    canonicalDualPairing H 1 μ = Coalgebra.counit μ := by
  rw [canonicalDualPairing_apply, TauCeti.ConvolutionDual.counit_apply]
/-- Antipode symmetry for `canonicalDualPairing H`. -/
theorem canonicalDualPairing_pair_antipode (a : H) (μ : TauCeti.ConvolutionDual ℂ H) :
    canonicalDualPairing H (HopfAlgebra.antipode ℂ a) μ =
      canonicalDualPairing H a (HopfAlgebra.antipode ℂ μ) := by
  rw [canonicalDualPairing_apply, canonicalDualPairing_apply,
    TauCeti.ConvolutionDual.antipode_apply]
end HopfPairingLawsFinite
section StarModuleConstruction
variable (H : Type*) [Ring H] [StarRing H] [HopfAlgebra ℂ H]
/-- Whenever `TauCeti.ConvolutionDual ℂ H` carries a `StarRing` whose involution satisfies
`(star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))`, it automatically
satisfies `StarModule ℂ`. -/
theorem canonicalDualPairing_starModule [instStar : StarRing (TauCeti.ConvolutionDual ℂ H)]
    (hstar : ∀ (μ : TauCeti.ConvolutionDual ℂ H) (a : H),
      (@Star.star _ instStar.toStar μ).ofConv a =
        star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))) :
    @StarModule ℂ (TauCeti.ConvolutionDual ℂ H) _ instStar.toStar _ := by
  refine @StarModule.mk ℂ (TauCeti.ConvolutionDual ℂ H) _ instStar.toStar _ fun c μ ↦ ?_
  apply WithConv.ofConv_injective; ext a
  rw [hstar, WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, star_mul]
  change star (μ.ofConv (star (HopfAlgebra.antipode ℂ a))) * star c =
    (star c • @Star.star _ instStar.toStar μ).ofConv a
  rw [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, hstar]
end StarModuleConstruction
section StarModuleFinite
variable (H : Type*) [Ring H] [StarRing H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
private lemma dualDistribEquiv_star_apply_tmul [instStar : StarRing (TauCeti.ConvolutionDual ℂ H)]
    (instSM : @StarModule ℂ (TauCeti.ConvolutionDual ℂ H) _ instStar.toStar _)
    (hstar : ∀ (μ : TauCeti.ConvolutionDual ℂ H) (a : H),
      (@Star.star _ instStar.toStar μ).ofConv a =
        star (μ.ofConv (star (HopfAlgebra.antipode ℂ a))))
    (w : TauCeti.ConvolutionDual ℂ H ⊗[ℂ] TauCeti.ConvolutionDual ℂ H) (x y : H) :
    TauCeti.ConvolutionDual.dualDistribEquiv ℂ H
        (@Star.star _ (@TensorProduct.instStar ℂ _ _ _ _ _
          instStar.toStarAddMonoid _ instSM _ instStar.toStarAddMonoid _ instSM) w) (x ⊗ₜ[ℂ] y) =
      star (TauCeti.ConvolutionDual.dualDistribEquiv ℂ H w
        (star (HopfAlgebra.antipode ℂ x) ⊗ₜ[ℂ] star (HopfAlgebra.antipode ℂ y))) := by
  let _ := instStar.toStarAddMonoid; let _ := instSM
  induction w using TensorProduct.inductionOn with
  | tmul φ ψ =>
      change TauCeti.ConvolutionDual.dualDistribEquiv ℂ H
          ((@Star.star _ instStar.toStar φ) ⊗ₜ[ℂ] (@Star.star _ instStar.toStar ψ)) (x ⊗ₜ[ℂ] y) =
        star (TauCeti.ConvolutionDual.dualDistribEquiv ℂ H (φ ⊗ₜ[ℂ] ψ)
          (star (HopfAlgebra.antipode ℂ x) ⊗ₜ[ℂ] star (HopfAlgebra.antipode ℂ y)))
      rw [TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply,
        TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply, hstar, hstar, star_mul, mul_comm]
  | add w₁ w₂ h₁ h₂ =>
      have hadd := @star_add _ _ (@TensorProduct.instStarAddMonoid ℂ _ _ _ _ _
        instStar.toStarAddMonoid _ instSM _ instStar.toStarAddMonoid _ instSM) w₁ w₂
      rw [hadd, map_add, LinearMap.add_apply, h₁, h₂, map_add, LinearMap.add_apply, star_add]
/-- Whenever `TauCeti.ConvolutionDual ℂ H` carries a `StarRing` whose involution satisfies
`(star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))`, it automatically
satisfies `TauCeti.StarCoalgebra ℂ`. -/
theorem canonicalDualPairing_starCoalgebra [instStar : StarRing (TauCeti.ConvolutionDual ℂ H)]
    (hstar : ∀ (μ : TauCeti.ConvolutionDual ℂ H) (a : H),
      (@Star.star _ instStar.toStar μ).ofConv a =
        star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))) :
    @TauCeti.StarCoalgebra ℂ (TauCeti.ConvolutionDual ℂ H) _ _ _ instStar.toStarAddMonoid _
      (canonicalDualPairing_starModule H hstar) _ := by
  refine @TauCeti.StarCoalgebra.mk ℂ (TauCeti.ConvolutionDual ℂ H) _ _ _
    instStar.toStarAddMonoid _ (canonicalDualPairing_starModule H hstar) _ fun μ ↦ ?_
  apply (TauCeti.ConvolutionDual.dualDistribEquiv ℂ H).injective
  apply TensorProduct.ext'; intro x y
  rw [TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply,
    dualDistribEquiv_star_apply_tmul H (canonicalDualPairing_starModule H hstar) hstar
      (Coalgebra.comul μ) x y,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, hstar,
    HopfAlgebra.antipode_mul_antidistrib, star_mul]
end StarModuleFinite
section StarConvolutionDualConstruction
variable (H : Type*) [Ring H] [StarRing H] [HopfAlgebra ℂ H] [StarModule ℂ H]
  [TauCeti.StarCoalgebra ℂ H]
/-- Canonical `StarRing` structure on `TauCeti.ConvolutionDual ℂ H` for any complex Hopf
$*$-algebra `H`, defined by `(star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))`.
-/
@[instance_reducible] noncomputable def convolutionDualStarRing :
    StarRing (TauCeti.ConvolutionDual ℂ H) where
  star μ := WithConv.toConv
    { toFun := fun a ↦ star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))
      map_add' := fun a b ↦ by simp [star_add]
      map_smul' := fun c a ↦ by simp [star_smul, mul_comm] }
  star_involutive μ := by
    apply WithConv.ofConv_injective; ext a; simp [TauCeti.HopfAlgebra.star_antipode_star_antipode]
  star_add μ ν := by apply WithConv.ofConv_injective; ext a; simp [star_add]
  star_mul μ ν := by
    apply WithConv.ofConv_injective; ext a; let r := ℛ ℂ a
    have hcom : Coalgebra.comul (R := ℂ) (star (HopfAlgebra.antipode ℂ a)) =
        ∑ i ∈ r.index, star (HopfAlgebra.antipode ℂ (r.right i)) ⊗ₜ[ℂ]
          star (HopfAlgebra.antipode ℂ (r.left i)) := by
      rw [TauCeti.StarCoalgebra.comul_star,
        TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← r.eq, map_sum, map_sum, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [TensorProduct.comm_tmul, TensorProduct.map_tmul]
    let rS : Coalgebra.Repr ℂ (star (HopfAlgebra.antipode ℂ a)) _ :=
      ⟨r.index, fun i ↦ star (HopfAlgebra.antipode ℂ (r.right i)),
        fun i ↦ star (HopfAlgebra.antipode ℂ (r.left i)), hcom.symm⟩
    change star ((μ * ν).ofConv (star (HopfAlgebra.antipode ℂ a))) = _
    rw [rS.convMul_apply, r.convMul_apply, star_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star (μ.ofConv (star (HopfAlgebra.antipode ℂ (r.right i))) *
        ν.ofConv (star (HopfAlgebra.antipode ℂ (r.left i)))) =
      star (ν.ofConv (star (HopfAlgebra.antipode ℂ (r.left i)))) *
        star (μ.ofConv (star (HopfAlgebra.antipode ℂ (r.right i))))
    rw [star_mul, mul_comm]
/-- Pointwise evaluation formula for `convolutionDualStarRing`. -/
@[grind =] theorem convolutionDualStarRing_star_apply (μ : TauCeti.ConvolutionDual ℂ H)
    (a : H) : (@Star.star _ (convolutionDualStarRing H).toStar μ).ofConv a =
      star (μ.ofConv (star (HopfAlgebra.antipode ℂ a))) := by rfl
end StarConvolutionDualConstruction
section StarConvolutionDual
variable (H : Type*) [Ring H] [StarRing H] [HopfAlgebra ℂ H] [StarModule ℂ H]
  [TauCeti.StarCoalgebra ℂ H] [FiniteDimensional ℂ H]
/-- Any `StarRing` structure on `TauCeti.ConvolutionDual ℂ H` satisfying
`(star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))` makes
`canonicalDualPairing H` an `IsStarPairing`. -/
theorem isStarPairing_canonicalDualPairing [instStar : StarRing (TauCeti.ConvolutionDual ℂ H)]
    (hstar : ∀ (μ : TauCeti.ConvolutionDual ℂ H) (a : H),
      (@Star.star _ instStar.toStar μ).ofConv a =
        star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))) :
    IsStarPairing (canonicalDualPairing H) where
  pair_comul_left := canonicalDualPairing_pair_comul_left
  pair_comul_right := canonicalDualPairing_pair_comul_right
  pair_star_left a μ := by
    have hSa : HopfAlgebra.antipode ℂ (star (HopfAlgebra.antipode ℂ a)) = star a := by
      have h0 := congrArg star (TauCeti.HopfAlgebra.star_antipode_star_antipode (R := ℂ) a)
      rwa [star_star] at h0
    change μ.ofConv (star a) =
      star ((@Star.star _ instStar.toStar (HopfAlgebra.antipode ℂ μ)).ofConv a)
    rw [hstar, TauCeti.ConvolutionDual.antipode_apply, star_star, hSa]
  pair_one_right := canonicalDualPairing_pair_one_right
  pair_one_left := canonicalDualPairing_pair_one_left
  pair_antipode := canonicalDualPairing_pair_antipode
/-- Any `StarRing` structure on `TauCeti.ConvolutionDual ℂ H` satisfying
`(star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))` makes
`canonicalDualPairing H` a non-degenerate pairing of complex Hopf $*$-algebras. -/
theorem isNondegenerateStarPairing_canonicalDualPairing
    [instStar : StarRing (TauCeti.ConvolutionDual ℂ H)]
    (hstar : ∀ (μ : TauCeti.ConvolutionDual ℂ H) (a : H),
      (@Star.star _ instStar.toStar μ).ofConv a =
        star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))) :
    IsNondegenerateStarPairing (canonicalDualPairing H) :=
  { toIsStarPairing := isStarPairing_canonicalDualPairing H hstar
    nondegenerate := canonicalDualPairing_nondegenerate H }
/-- Every finite-dimensional complex Hopf $*$-algebra `H` admits a `StarRing` structure on
`TauCeti.ConvolutionDual ℂ H` (`convolutionDualStarRing H`) making `canonicalDualPairing H` a
non-degenerate pairing of complex Hopf $*$-algebras. -/
theorem exists_isNondegenerateStarPairing_canonicalDualPairing :
    ∃ (inst : StarRing (TauCeti.ConvolutionDual ℂ H)),
      @IsNondegenerateStarPairing H (TauCeti.ConvolutionDual ℂ H) _ _ _ _ inst _
        (canonicalDualPairing H) := by
  let _ := convolutionDualStarRing H
  exact ⟨convolutionDualStarRing H,
    isNondegenerateStarPairing_canonicalDualPairing H (fun μ a ↦ rfl)⟩
end StarConvolutionDual
section NonCommutativeBenchmark
open scoped MonoidAlgebra
/-- Concrete non-abelian intended-domain witness on the symmetric group algebra
`MonoidAlgebra ℂ (Equiv.Perm (Fin 3))`: it is non-commutative, its convolution dual is
non-cocommutative, and `canonicalDualPairing` equips them with a non-degenerate pairing of complex
Hopf $*$-algebras. -/
theorem exists_isNondegenerateStarPairing_monoidAlgebra_permFin3 :
    Nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
      (∃ x y : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)), x * y ≠ y * x) ∧
      ¬ Coalgebra.IsCocomm ℂ
          (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
      ∃ (inst : StarRing (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))),
        @IsNondegenerateStarPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
          (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) _ _ _ _ inst _
          (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) := by
  let _ : FiniteDimensional ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    Module.Finite.of_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℂ)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hne_perm : σ * τ ≠ τ * σ := by decide
  have hnc : MonoidAlgebra.single σ (1 : ℂ) * MonoidAlgebra.single τ 1 ≠
      MonoidAlgebra.single τ 1 * MonoidAlgebra.single σ 1 := by
    intro h; have hc := congrArg (fun z : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ z.coeff (σ * τ)) h
    simp [MonoidAlgebra.single_mul_single, hne_perm] at hc
  refine ⟨inferInstance, ⟨_, _, hnc⟩, ?_, exists_isNondegenerateStarPairing_canonicalDualPairing _⟩
  intro hcoc
  let μ : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    WithConv.toConv
      { toFun := fun z ↦ z.coeff (σ * τ)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
  have hcomm := @Coalgebra.comm_comul ℂ
    (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) _ _ _ _ hcoc μ
  have heval := congrFun (congrArg DFunLike.coe
    (congrArg (TauCeti.ConvolutionDual.dualDistribEquiv ℂ
      (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) hcomm))
    (MonoidAlgebra.single τ 1 ⊗ₜ[ℂ] MonoidAlgebra.single σ 1)
  have hswap : ∀ z : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ⊗[ℂ]
        TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
      TauCeti.ConvolutionDual.dualDistribEquiv ℂ _ (TensorProduct.comm ℂ _ _ z)
          (MonoidAlgebra.single τ 1 ⊗ₜ[ℂ] MonoidAlgebra.single σ 1) =
        TauCeti.ConvolutionDual.dualDistribEquiv ℂ _ z
          (MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] MonoidAlgebra.single τ 1) := fun z ↦
    TensorProduct.inductionOn z
      (fun φ ψ ↦ by simp [TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply, mul_comm])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
  rw [hswap, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply] at heval
  change (MonoidAlgebra.single σ (1 : ℂ) * MonoidAlgebra.single τ 1).coeff (σ * τ) =
    (MonoidAlgebra.single τ (1 : ℂ) * MonoidAlgebra.single σ 1).coeff (σ * τ) at heval
  simp [MonoidAlgebra.single_mul_single, hne_perm] at heval
end NonCommutativeBenchmark
end CanonicalDualPairing
end Papers.arxiv_0908_1046
