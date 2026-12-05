module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.CStarAlgebra.FiniteHopfHaar
public import Papers.arxiv_0908_1046.HopfStarAlgebra
public import Papers.arxiv_0908_1046.QuantumDouble

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Finite Hopf $C^*$-Algebra Structure and Isometric Embeddings of the Quantum Double

Formalization of the product integral functional, GNS $C^*$-algebra structure, Van Daele Haar
state, and isometric factor embeddings on the quantum double $D(A, B)$ from Section 3 (Part 2:
Lemma 3.7, Theorem 3.8, and Remark 3.9) of Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
*Pairing and Quantum Double of Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`).

## Main declarations

* `Papers.arxiv_0908_1046.quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.isLeftInvariantIntegral_quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.isRightInvariantIntegral_quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.isTwoSidedInvariantIntegral_quantumDoubleFunctional`: product linear
  functional $\theta = \varphi_A \otimes \varphi_B$ on `QuantumDouble P` and slice invariance.
* `Papers.arxiv_0908_1046.quantumDoubleFunctional_mkD_mul_star_mkD`,
  `Papers.arxiv_0908_1046.quantumDoubleFunctional_mul_star_eq_tensor`,
  `Papers.arxiv_0908_1046.quantumDoublePositiveFunctional`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoublePositiveFunctional`,
  `Papers.arxiv_0908_1046.quantumDoublePositiveFunctional_mkD_mul_star_self_eq_zero_iff`,
  `Papers.arxiv_0908_1046.quantumDoubleHaarFunctional`,
  `Papers.arxiv_0908_1046.isHaarState_quantumDoubleHaarFunctional`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoubleHaarFunctional`: algebraic positivity,
  faithfulness, and Haar-state packaging of $\theta = \varphi_A \otimes \varphi_B$.
* `Papers.arxiv_0908_1046.quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.isHaarState_quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.quantumDoubleGNSRep`,
  `Papers.arxiv_0908_1046.quantumDoubleGNSRep_injective`,
  `Papers.arxiv_0908_1046.QuantumDouble.instCStarAlgebra`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_eq_gnsRep`,
  `Papers.arxiv_0908_1046.QuantumDouble.finiteHaarState_eq`,
  `Papers.arxiv_0908_1046.quantumDouble_finiteHopfCStarAlgebra`: GNS $C^*$-algebra structure and
  finite Hopf $C^*$-algebra properties of $D(A, B)$.
* `Papers.arxiv_0908_1046.QuantumDouble.isometry_inl`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_mkD_one`,
  `Papers.arxiv_0908_1046.QuantumDouble.isometry_inr`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_one_mkD`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_mkD_le`,
  `Papers.arxiv_0908_1046.quantumDoubleHaarState_star_mkD_mul_self`,
  `Papers.arxiv_0908_1046.norm_hilbertClassMap_quantumDoubleHaarState_mkD`: isometric embeddings
  $i_A, i_B$, sharp $C^*$-norm submultiplicativity, and $L^2(\theta)$-norm multiplicativity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0908.1046v1`), Section 3
(lines 424–482):

* Lemma 3.7 (lines 426–455): `Papers.arxiv_0908_1046.quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.quantumDoubleFunctional_mkD_mul_mkD_one`,
  `Papers.arxiv_0908_1046.quantumDoubleFunctional_mkD_mul_star_mkD`,
  `Papers.arxiv_0908_1046.quantumDoubleFunctional_mkD_mul_star_self`,
  `Papers.arxiv_0908_1046.quantumDoubleFunctional_mul_star_eq_tensor`,
  `Papers.arxiv_0908_1046.quantumDoublePositiveFunctional`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoublePositiveFunctional`,
  `Papers.arxiv_0908_1046.quantumDoublePositiveFunctional_mkD_mul_star_self_eq_zero_iff`,
  `Papers.arxiv_0908_1046.map_invAntipode_of_isLeftInvariantIntegral`,
  `Papers.arxiv_0908_1046.map_invAntipode_of_isHaarState`,
  `Papers.arxiv_0908_1046.quantumDoubleInvariantFunctional`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoubleInvariantFunctional`,
  `Papers.arxiv_0908_1046.quantumDoubleHaarFunctional`,
  `Papers.arxiv_0908_1046.isHaarState_quantumDoubleHaarFunctional`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoubleHaarFunctional`.
* Theorem 3.8 (lines 457–474): `Papers.arxiv_0908_1046.quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.isHaarState_quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.nullSubmodule_quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.inner_classMap_quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.inner_hilbertClassMap_quantumDoubleHaarState`,
  `Papers.arxiv_0908_1046.classMap_quantumDoubleHaarState_bijective`,
  `Papers.arxiv_0908_1046.quantumDoubleGNSRep`,
  `Papers.arxiv_0908_1046.quantumDoubleGNSRep_hilbertClassMap`,
  `Papers.arxiv_0908_1046.quantumDoubleGNSRep_injective`,
  `Papers.arxiv_0908_1046.QuantumDouble.instCStarAlgebra`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_eq_gnsRep`,
  `Papers.arxiv_0908_1046.QuantumDouble.isometry_gnsRep`,
  `Papers.arxiv_0908_1046.QuantumDouble.finiteHaarState_eq`,
  `Papers.arxiv_0908_1046.IsStarPairing.quantumDouble_finiteHopfCStarAlgebra`,
  `Papers.arxiv_0908_1046.quantumDouble_finiteHopfCStarAlgebra`.
* Remark 3.9 (lines 476–482):
  `Papers.arxiv_0908_1046.isLeftInvariantIntegral_quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.isRightInvariantIntegral_quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.isTwoSidedInvariantIntegral_quantumDoubleFunctional`,
  `Papers.arxiv_0908_1046.QuantumDouble.isometry_inl`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_inl`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_mkD_one`,
  `Papers.arxiv_0908_1046.QuantumDouble.isometry_inr`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_inr`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_one_mkD`,
  `Papers.arxiv_0908_1046.QuantumDouble.norm_mkD_le`,
  `Papers.arxiv_0908_1046.quantumDoubleHaarState_star_mkD_mul_self`,
  `Papers.arxiv_0908_1046.norm_hilbertClassMap_quantumDoubleHaarState_mkD`.

## Formalization Notes

Theorem 3.8 proof (`main.tex` lines 473–474) and Remark 3.9 (`main.tex` lines 479–480): the GNS
$C^*$-norm induced by the faithful left-regular representation $\pi : D(A, B) \to B(K)$ is the
operator norm $\|\pi(d)\|$ (`QuantumDouble.norm_eq_gnsRep`), whereas $(\theta(d d^*))^{1/2}$ is the
$L^2(\theta)$ GNS vector norm (which factors multiplicatively on pure generators via
`quantumDoubleHaarState_star_mkD_mul_self` and
`norm_hilbertClassMap_quantumDoubleHaarState_mkD`). For the $C^*$-norm, pure generators satisfy
sharp submultiplicativity $\|(a, b)\| \le \|a\| \|b\|$ (`QuantumDouble.norm_mkD_le`), while
$\|(a, 1_B)\| = \|a\|$, $\|(1_A, b)\| = \|b\|$, and the isometry of $i_A$ and $i_B$
(`QuantumDouble.isometry_inl`, `QuantumDouble.isometry_inr`) hold unconditionally. See
`Papers/arxiv_0908_1046/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0908_1046

open scoped ComplexOrder InnerProductSpace TensorProduct Coalgebra

/-! ### 1. Product Linear Functional and Two-Sided Integral Invariance -/

section ProductFunctional

section LinearSpace

variable {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]

/-- Product `ℂ`-linear functional `θ = φA ⊗ φB : QuantumDouble P →ₗ[ℂ] ℂ` sending each pure
generator `mkD P a b` to `φA a * φB b`. -/
noncomputable def quantumDoubleFunctional (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (φA : A →ₗ[ℂ] ℂ)
    (φB : B →ₗ[ℂ] ℂ) : QuantumDouble P →ₗ[ℂ] ℂ :=
  (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB) ∘ₗ
    (QuantumDouble.toTensorLinearEquiv P).toLinearMap

/-- Definitional unfolding of `quantumDoubleFunctional`. -/
theorem quantumDoubleFunctional_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (φA : A →ₗ[ℂ] ℂ)
    (φB : B →ₗ[ℂ] ℂ) :
    quantumDoubleFunctional P φA φB =
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB) ∘ₗ
        (QuantumDouble.toTensorLinearEquiv P).toLinearMap := by
  rfl

/-- Evaluation of `quantumDoubleFunctional P φA φB` via `QuantumDouble.toTensor`. -/
theorem quantumDoubleFunctional_apply (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (φA : A →ₗ[ℂ] ℂ)
    (φB : B →ₗ[ℂ] ℂ) (x : QuantumDouble P) :
    quantumDoubleFunctional P φA φB x =
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB) x.toTensor := by
  rw [quantumDoubleFunctional_def]
  simp

/-- Evaluation of `quantumDoubleFunctional P φA φB` on a pure generator `mkD P a b`. -/
@[simp, grind =]
theorem quantumDoubleFunctional_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (φA : A →ₗ[ℂ] ℂ)
    (φB : B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    quantumDoubleFunctional P φA φB (mkD P a b) = φA a * φB b := by
  rw [quantumDoubleFunctional_apply]
  simp

end LinearSpace

section IntegralInvariance

variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
  (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]

/-- Evaluation of `quantumDoubleFunctional P φA φB` on the unit `1 : QuantumDouble P`. -/
@[simp, grind =]
theorem quantumDoubleFunctional_one (φA : A →ₗ[ℂ] ℂ) (φB : B →ₗ[ℂ] ℂ) :
    quantumDoubleFunctional P φA φB 1 = φA 1 * φB 1 := by
  rw [QuantumDouble.one_def, quantumDoubleFunctional_mkD]

/-- If `φA` is a left-invariant integral on `A` and `φB` is a right-invariant integral on `B`, then
`quantumDoubleFunctional P φA φB` is a left-invariant integral on `QuantumDouble P`. -/
theorem isLeftInvariantIntegral_quantumDoubleFunctional {φA : A →ₗ[ℂ] ℂ} {φB : B →ₗ[ℂ] ℂ}
    (hφA : φA.IsLeftInvariantIntegral) (hφB : φB.IsRightInvariantIntegral) :
    (quantumDoubleFunctional P φA φB).IsLeftInvariantIntegral := by
  rw [LinearMap.isLeftInvariantIntegral_iff]
  intro x
  induction x using QuantumDouble.induction_on with
  | tmul a b =>
    let ra := ℛ ℂ a
    let rb := ℛ ℂ b
    rw [comul_mkD_eq_sum P ra rb]
    simp only [map_sum, LinearMap.lTensor_tmul, quantumDoubleFunctional_mkD,
      TensorProduct.rid_tmul]
    calc ∑ i ∈ ra.index, ∑ j ∈ rb.index,
          (φA (ra.right i) * φB (rb.left j)) • mkD P (ra.left i) (rb.right j)
        = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
            mkD P (φA (ra.right i) • ra.left i) (φB (rb.left j) • rb.right j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mkD_smul_left, mkD_smul_right, smul_smul]
      _ = mkD P (∑ i ∈ ra.index, φA (ra.right i) • ra.left i)
            (∑ j ∈ rb.index, φB (rb.left j) • rb.right j) := by
              rw [mkD_sum_left]
              exact Finset.sum_congr rfl fun i _ ↦ (mkD_sum_right P _ _ _).symm
      _ = mkD P (φA a • (1 : A)) (φB b • (1 : B)) := by
              rw [hφA.sum_smul ra, hφB.sum_smul rb]
      _ = (φA a * φB b) • (1 : QuantumDouble P) := by
              rw [mkD_smul_left, mkD_smul_right, smul_smul, QuantumDouble.one_def]
  | add u v hu hv => simp only [map_add, hu, hv, add_smul]

/-- If `φA` is a right-invariant integral on `A` and `φB` is a left-invariant integral on `B`, then
`quantumDoubleFunctional P φA φB` is a right-invariant integral on `QuantumDouble P`. -/
theorem isRightInvariantIntegral_quantumDoubleFunctional {φA : A →ₗ[ℂ] ℂ} {φB : B →ₗ[ℂ] ℂ}
    (hφA : φA.IsRightInvariantIntegral) (hφB : φB.IsLeftInvariantIntegral) :
    (quantumDoubleFunctional P φA φB).IsRightInvariantIntegral := by
  rw [LinearMap.isRightInvariantIntegral_iff]
  intro x
  induction x using QuantumDouble.induction_on with
  | tmul a b =>
    let ra := ℛ ℂ a
    let rb := ℛ ℂ b
    rw [comul_mkD_eq_sum P ra rb]
    simp only [map_sum, LinearMap.rTensor_tmul, quantumDoubleFunctional_mkD,
      TensorProduct.lid_tmul]
    calc ∑ i ∈ ra.index, ∑ j ∈ rb.index,
          (φA (ra.left i) * φB (rb.right j)) • mkD P (ra.right i) (rb.left j)
        = ∑ i ∈ ra.index, ∑ j ∈ rb.index,
            mkD P (φA (ra.left i) • ra.right i) (φB (rb.right j) • rb.left j) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mkD_smul_left, mkD_smul_right, smul_smul]
      _ = mkD P (∑ i ∈ ra.index, φA (ra.left i) • ra.right i)
            (∑ j ∈ rb.index, φB (rb.right j) • rb.left j) := by
              rw [mkD_sum_left]
              exact Finset.sum_congr rfl fun i _ ↦ (mkD_sum_right P _ _ _).symm
      _ = mkD P (φA a • (1 : A)) (φB b • (1 : B)) := by
              rw [hφA.sum_smul ra, hφB.sum_smul rb]
      _ = (φA a * φB b) • (1 : QuantumDouble P) := by
              rw [mkD_smul_left, mkD_smul_right, smul_smul, QuantumDouble.one_def]
  | add u v hu hv => simp only [map_add, hu, hv, add_smul]

/-- If `φA` and `φB` are two-sided invariant integrals on `A` and `B`, then
`quantumDoubleFunctional P φA φB` is a two-sided invariant integral on `QuantumDouble P`. -/
theorem isTwoSidedInvariantIntegral_quantumDoubleFunctional {φA : A →ₗ[ℂ] ℂ} {φB : B →ₗ[ℂ] ℂ}
    (hφA : φA.IsTwoSidedInvariantIntegral) (hφB : φB.IsTwoSidedInvariantIntegral) :
    (quantumDoubleFunctional P φA φB).IsTwoSidedInvariantIntegral :=
  ⟨isLeftInvariantIntegral_quantumDoubleFunctional P
      hφA.isLeftInvariantIntegral hφB.isRightInvariantIntegral,
    isRightInvariantIntegral_quantumDoubleFunctional P
      hφA.isRightInvariantIntegral hφB.isLeftInvariantIntegral⟩

end IntegralInvariance

end ProductFunctional

/-! ### 2. Positivity and Faithfulness of the Product Integral Functional -/

section PositivityAndFaithfulness

private lemma sum_counit_right_smul_aux {C : Type*} [AddCommMonoid C] [Module ℂ C] [Coalgebra ℂ C]
    {x : C} {ι : Type*} (rx : Coalgebra.Repr ℂ x ι) :
    ∑ i ∈ rx.index, Coalgebra.counit (R := ℂ) (rx.right i) • rx.left i = x := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid ℂ C) (Coalgebra.sum_tmul_counit_eq (R := ℂ) rx)

private lemma sum_apply_smul_invAntipode {B : Type*} [Ring B] [StarRing B] [HopfAlgebra ℂ B]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] {φB : B →ₗ[ℂ] ℂ}
    (hφB_L : φB.IsLeftInvariantIntegral) (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    {c : B} {μ : Type*} (rc : Coalgebra.Repr ℂ c μ) :
    ∑ k ∈ rc.index, φB (rc.left k) • invAntipode B (rc.right k) = φB c • (1 : B) := by
  let rcS : Coalgebra.Repr ℂ (invAntipode B c) μ :=
    ⟨rc.index, fun k ↦ invAntipode B (rc.right k), fun k ↦ invAntipode B (rc.left k),
      by rw [comul_invAntipode, ← rc.eq, map_sum, map_sum]; rfl⟩
  have h := hφB_L.sum_smul rcS
  simpa only [rcS, hφB_S] using h

section AlgebraicIdentity

variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
  (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [hP : IsStarPairing P]

/-- Product-functional cancellation identity: when `φB` is a left-invariant integral on `B`
invariant under `invAntipode B`, evaluating `quantumDoubleFunctional P φA φB` on
`mkD P a c * mkD P x 1` yields `φA (a * x) * φB c`. -/
theorem quantumDoubleFunctional_mkD_mul_mkD_one (φA : A →ₗ[ℂ] ℂ) {φB : B →ₗ[ℂ] ℂ}
    (hφB_L : φB.IsLeftInvariantIntegral) (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (a x : A) (c : B) :
    quantumDoubleFunctional P φA φB (mkD P a c * mkD P x 1) = φA (a * x) * φB c := by
  let rx := ℛ ℂ x
  let rx₂ := fun i ↦ ℛ ℂ (rx.right i)
  let rc := ℛ ℂ c
  let rc₁ := fun k ↦ ℛ ℂ (rc.left k)
  rw [mkD_mul_mkD_eq_sum' P a 1 rx rx₂ rc rc₁]
  simp only [mul_one, map_sum, map_smul, quantumDoubleFunctional_mkD, smul_eq_mul]
  have hstep1 (k : _) (i : _) (j : _) :
      ∑ l ∈ (rc₁ k).index,
          (P (rx.left i) (invAntipode B (rc.right k)) * P ((rx₂ i).right j) ((rc₁ k).left l)) *
            (φA (a * (rx₂ i).left j) * φB ((rc₁ k).right l)) =
        P (rx.left i) (invAntipode B (rc.right k)) * φB (rc.left k) *
          (Coalgebra.counit (R := ℂ) ((rx₂ i).right j) * φA (a * (rx₂ i).left j)) := by
    calc ∑ l ∈ (rc₁ k).index,
          (P (rx.left i) (invAntipode B (rc.right k)) * P ((rx₂ i).right j) ((rc₁ k).left l)) *
            (φA (a * (rx₂ i).left j) * φB ((rc₁ k).right l))
        = (P (rx.left i) (invAntipode B (rc.right k)) * φA (a * (rx₂ i).left j)) *
            ∑ l ∈ (rc₁ k).index, φB ((rc₁ k).right l) * P ((rx₂ i).right j) ((rc₁ k).left l) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (P (rx.left i) (invAntipode B (rc.right k)) * φA (a * (rx₂ i).left j)) *
            P ((rx₂ i).right j) (∑ l ∈ (rc₁ k).index, φB ((rc₁ k).right l) • (rc₁ k).left l) := by
              simp only [map_sum, map_smul, smul_eq_mul]
      _ = P (rx.left i) (invAntipode B (rc.right k)) * φB (rc.left k) *
            (Coalgebra.counit (R := ℂ) ((rx₂ i).right j) * φA (a * (rx₂ i).left j)) := by
              rw [hφB_L.sum_smul (rc₁ k), map_smul, hP.pair_one_right, smul_eq_mul]
              ring
  have hstep2 (i : _) :
      ∑ j ∈ (rx₂ i).index, Coalgebra.counit (R := ℂ) ((rx₂ i).right j) * φA (a * (rx₂ i).left j) =
        φA (a * rx.right i) := by
    conv_rhs => rw [← sum_counit_right_smul_aux (rx₂ i)]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  have hstep3 (i : _) :
      ∑ k ∈ rc.index, P (rx.left i) (invAntipode B (rc.right k)) * φB (rc.left k) =
        Coalgebra.counit (R := ℂ) (rx.left i) * φB c := by
    calc ∑ k ∈ rc.index, P (rx.left i) (invAntipode B (rc.right k)) * φB (rc.left k)
        = P (rx.left i) (∑ k ∈ rc.index, φB (rc.left k) • invAntipode B (rc.right k)) := by
            simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = Coalgebra.counit (R := ℂ) (rx.left i) * φB c := by
            rw [sum_apply_smul_invAntipode hφB_L hφB_S rc, map_smul, hP.pair_one_right,
              smul_eq_mul, mul_comm]
  have hstep4 :
      ∑ i ∈ rx.index, Coalgebra.counit (R := ℂ) (rx.left i) * φA (a * rx.right i) =
        φA (a * x) := by
    conv_rhs => rw [← Coalgebra.sum_counit_smul rx]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
  calc ∑ k ∈ rc.index, ∑ l ∈ (rc₁ k).index, ∑ i ∈ rx.index, ∑ j ∈ (rx₂ i).index,
        (P (rx.left i) (invAntipode B (rc.right k)) * P ((rx₂ i).right j) ((rc₁ k).left l)) *
          (φA (a * (rx₂ i).left j) * φB ((rc₁ k).right l))
      = ∑ k ∈ rc.index, ∑ i ∈ rx.index, ∑ j ∈ (rx₂ i).index,
          P (rx.left i) (invAntipode B (rc.right k)) * φB (rc.left k) *
            (Coalgebra.counit (R := ℂ) ((rx₂ i).right j) * φA (a * (rx₂ i).left j)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ hstep1 k i j
    _ = ∑ k ∈ rc.index, ∑ i ∈ rx.index,
          (P (rx.left i) (invAntipode B (rc.right k)) * φB (rc.left k)) * φA (a * rx.right i) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum, hstep2 i]
    _ = ∑ i ∈ rx.index,
          (Coalgebra.counit (R := ℂ) (rx.left i) * φB c) * φA (a * rx.right i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_mul, hstep3 i]
    _ = (∑ i ∈ rx.index, Coalgebra.counit (R := ℂ) (rx.left i) * φA (a * rx.right i)) * φB c := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = φA (a * x) * φB c := by rw [hstep4]

/-- Product-functional sesquilinear factorization on pure generators: when `φB` is a left-invariant
integral on `B` invariant under `invAntipode B`,
`quantumDoubleFunctional P φA φB (mkD P a b * star (mkD P a' b')) =
φA (a * star a') * φB (b * star b')`. -/
theorem quantumDoubleFunctional_mkD_mul_star_mkD [StarModule ℂ A]
    (φA : A →ₗ[ℂ] ℂ) {φB : B →ₗ[ℂ] ℂ}
    (hφB_L : φB.IsLeftInvariantIntegral) (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (a : A) (b : B) (a' : A) (b' : B) :
    quantumDoubleFunctional P φA φB (mkD P a b * star (mkD P a' b')) =
      φA (a * star a') * φB (b * star b') := by
  rw [star_mkD, ← mul_assoc, mkD_mul_one_mkD,
    quantumDoubleFunctional_mkD_mul_mkD_one P φA hφB_L hφB_S]

/-- Pure-generator square factorization:
`quantumDoubleFunctional P φA φB (mkD P a b * star (mkD P a b)) =
φA (a * star a) * φB (b * star b)`. -/
theorem quantumDoubleFunctional_mkD_mul_star_self [StarModule ℂ A]
    (φA : A →ₗ[ℂ] ℂ) {φB : B →ₗ[ℂ] ℂ}
    (hφB_L : φB.IsLeftInvariantIntegral) (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (a : A) (b : B) :
    quantumDoubleFunctional P φA φB (mkD P a b * star (mkD P a b)) =
      φA (a * star a) * φB (b * star b) :=
  quantumDoubleFunctional_mkD_mul_star_mkD P φA hφB_L hφB_S a b a b

end AlgebraicIdentity

section PositiveFunctional

variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A] [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B]
  [TauCeti.StarCoalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]

/-- For arbitrary `x, y : QuantumDouble P`, evaluating `quantumDoubleFunctional P φA φB` on the
quantum-double product `x * star y` coincides with evaluating `φA ⊗ φB` on the untwisted tensor
product `x.toTensor * star y.toTensor` in `A ⊗[ℂ] B`. -/
theorem quantumDoubleFunctional_mul_star_eq_tensor (φA : A →ₗ[ℂ] ℂ) {φB : B →ₗ[ℂ] ℂ}
    (hφB_L : φB.IsLeftInvariantIntegral) (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (x y : QuantumDouble P) :
    quantumDoubleFunctional P φA φB (x * star y) =
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB) (x.toTensor * star y.toTensor) := by
  induction x using QuantumDouble.induction_on with
  | tmul a b =>
    induction y using QuantumDouble.induction_on with
    | tmul a' b' =>
      rw [quantumDoubleFunctional_mkD_mul_star_mkD P φA hφB_L hφB_S]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    | add _ _ hu' hv' => simp only [star_add, mul_add, map_add, QuantumDouble.toTensor_add, hu',
      hv']
  | add _ _ hu hv => simp only [add_mul, map_add, QuantumDouble.toTensor_add, hu, hv]

/-- Reduction of `quantumDoubleFunctional P φA φB (star z * z)` to an untwisted tensor square
`star u * u` in `A ⊗[ℂ] B` with `u = star (star z).toTensor`. -/
theorem quantumDoubleFunctional_star_mul_self_eq_tensor (φA : A →ₗ[ℂ] ℂ) {φB : B →ₗ[ℂ] ℂ}
    (hφB_L : φB.IsLeftInvariantIntegral) (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (z : QuantumDouble P) :
    quantumDoubleFunctional P φA φB (star z * z) =
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB)
        (star (star (star z).toTensor) * star (star z).toTensor) := by
  calc quantumDoubleFunctional P φA φB (star z * z)
      = quantumDoubleFunctional P φA φB (star z * star (star z)) := by rw [star_star]
    _ = (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB)
          ((star z).toTensor * star (star z).toTensor) :=
          quantumDoubleFunctional_mul_star_eq_tensor P φA hφB_L hφB_S (star z) (star z)
    _ = (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map φA φB)
          (star (star (star z).toTensor) * star (star z).toTensor) := by rw [star_star]

/-- Product positive $*$-functional `θ = φA ⊗ φB : StarPositiveFunctional (QuantumDouble P)`
constructed from algebraically positive functionals `φA` and `φB` when `φB` is a left-invariant
integral invariant under `invAntipode B`. -/
noncomputable def quantumDoublePositiveFunctional
    (φA : TauCeti.StarPositiveFunctional A) (φB : TauCeti.StarPositiveFunctional B)
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b) :
    TauCeti.StarPositiveFunctional (QuantumDouble P) where
  toLinearMap := quantumDoubleFunctional P φA.toLinearMap φB.toLinearMap
  square_nonneg z := by
    rw [quantumDoubleFunctional_star_mul_self_eq_tensor P φA.toLinearMap hφB_L hφB_S z,
      ← TauCeti.StarPositiveFunctional.tensorProduct_def]
    exact (φA.tensorProduct φB).square_nonneg (star (star z).toTensor)

/-- Underlying linear map of `quantumDoublePositiveFunctional`. -/
theorem quantumDoublePositiveFunctional_toLinearMap
    (φA : TauCeti.StarPositiveFunctional A) (φB : TauCeti.StarPositiveFunctional B)
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b) :
    (quantumDoublePositiveFunctional P φA φB hφB_L hφB_S).toLinearMap =
      quantumDoubleFunctional P φA.toLinearMap φB.toLinearMap := by
  rfl

/-- Evaluation of `quantumDoublePositiveFunctional` on a pure generator `mkD P a b`. -/
@[simp, grind =]
theorem quantumDoublePositiveFunctional_mkD
    (φA : TauCeti.StarPositiveFunctional A) (φB : TauCeti.StarPositiveFunctional B)
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b) (a : A) (b : B) :
    quantumDoublePositiveFunctional P φA φB hφB_L hφB_S (mkD P a b) = φA a * φB b :=
  quantumDoubleFunctional_mkD P φA.toLinearMap φB.toLinearMap a b

/-- Evaluation of `quantumDoublePositiveFunctional` on `1 : QuantumDouble P`. -/
@[simp, grind =]
theorem quantumDoublePositiveFunctional_one
    (φA : TauCeti.StarPositiveFunctional A) (φB : TauCeti.StarPositiveFunctional B)
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b) :
    quantumDoublePositiveFunctional P φA φB hφB_L hφB_S 1 = φA 1 * φB 1 :=
  quantumDoubleFunctional_one P φA.toLinearMap φB.toLinearMap

/-- Pure-generator square identity for `quantumDoublePositiveFunctional`:
`θ (mkD P a b * star (mkD P a b)) = φA (a * star a) * φB (b * star b)`. -/
theorem quantumDoublePositiveFunctional_mkD_mul_star_self
    (φA : TauCeti.StarPositiveFunctional A) (φB : TauCeti.StarPositiveFunctional B)
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b) (a : A) (b : B) :
    quantumDoublePositiveFunctional P φA φB hφB_L hφB_S (mkD P a b * star (mkD P a b)) =
      φA (a * star a) * φB (b * star b) :=
  quantumDoubleFunctional_mkD_mul_star_self P φA.toLinearMap hφB_L hφB_S a b

/-- Faithfulness of `quantumDoublePositiveFunctional`: if `φA` and `φB` have trivial GNS null
submodules, then `quantumDoublePositiveFunctional P φA φB hφB_L hφB_S` also has trivial GNS null
submodule. -/
theorem nullSubmodule_quantumDoublePositiveFunctional
    {φA : TauCeti.StarPositiveFunctional A} {φB : TauCeti.StarPositiveFunctional B}
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (hA : φA.nullSubmodule = ⊥) (hB : φB.nullSubmodule = ⊥) :
    (quantumDoublePositiveFunctional P φA φB hφB_L hφB_S).nullSubmodule = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  rw [Submodule.mem_bot]
  rw [TauCeti.StarPositiveFunctional.mem_nullSubmodule_iff_apply_star_mul_self_eq_zero] at hz
  change quantumDoubleFunctional P φA.toLinearMap φB.toLinearMap (star z * z) = 0 at hz
  rw [quantumDoubleFunctional_star_mul_self_eq_tensor P φA.toLinearMap hφB_L hφB_S z,
    ← TauCeti.StarPositiveFunctional.tensorProduct_def,
    TauCeti.StarPositiveFunctional.toLinearMap_apply,
    φA.tensorProduct_star_mul_self_eq_zero_iff hA hB, star_eq_zero,
    ← QuantumDouble.toTensor_zero P, QuantumDouble.toTensor_inj, star_eq_zero] at hz
  exact hz

/-- Pure-generator vanishing criterion: for faithful `φA` and `φB`,
`θ (mkD P a b * star (mkD P a b)) = 0` if and only if `a = 0` or `b = 0`. -/
theorem quantumDoublePositiveFunctional_mkD_mul_star_self_eq_zero_iff
    {φA : TauCeti.StarPositiveFunctional A} {φB : TauCeti.StarPositiveFunctional B}
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (hA : φA.nullSubmodule = ⊥) (hB : φB.nullSubmodule = ⊥) (a : A) (b : B) :
    quantumDoublePositiveFunctional P φA φB hφB_L hφB_S (mkD P a b * star (mkD P a b)) = 0 ↔
      a = 0 ∨ b = 0 := by
  have ha : φA (a * star a) = 0 ↔ a = 0 := by
    calc φA (a * star a) = 0 ↔ φA (star (star a) * star a) = 0 := by rw [star_star]
      _ ↔ star a = 0 := φA.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hA (star a)
      _ ↔ a = 0 := star_eq_zero
  have hb : φB (b * star b) = 0 ↔ b = 0 := by
    calc φB (b * star b) = 0 ↔ φB (star (star b) * star b) = 0 := by rw [star_star]
      _ ↔ star b = 0 := φB.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot hB (star b)
      _ ↔ b = 0 := star_eq_zero
  rw [quantumDoublePositiveFunctional_mkD_mul_star_self, mul_eq_zero, ha, hb]

/-- Pure-generator vanishing in `QuantumDouble P`: for faithful `φA` and `φB`,
`θ (mkD P a b * star (mkD P a b)) = 0` if and only if `mkD P a b = 0`. -/
theorem quantumDoublePositiveFunctional_mkD_mul_star_self_eq_zero_iff_mkD_eq_zero
    {φA : TauCeti.StarPositiveFunctional A} {φB : TauCeti.StarPositiveFunctional B}
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral)
    (hφB_S : ∀ b : B, φB (invAntipode B b) = φB b)
    (hA : φA.nullSubmodule = ⊥) (hB : φB.nullSubmodule = ⊥) (a : A) (b : B) :
    quantumDoublePositiveFunctional P φA φB hφB_L hφB_S (mkD P a b * star (mkD P a b)) = 0 ↔
      mkD P a b = 0 := by
  rw [quantumDoublePositiveFunctional_mkD_mul_star_self_eq_zero_iff P hφB_L hφB_S hA hB,
    QuantumDouble.mkD_eq_zero_iff]

end PositiveFunctional

section HaarFunctional

/-- Every algebraically positive left-invariant integral on a complex Hopf $*$-algebra `B` is
automatically invariant under `invAntipode B`. -/
theorem map_invAntipode_of_isLeftInvariantIntegral {B : Type*} [Ring B] [StarRing B]
    [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {φ : TauCeti.StarPositiveFunctional B} (hL : φ.toLinearMap.IsLeftInvariantIntegral)
    (b : B) : φ (invAntipode B b) = φ b := by
  by_cases h0 : φ.toLinearMap = 0
  · change φ.toLinearMap (invAntipode B b) = φ.toLinearMap b
    simp [h0]
  · have hnull : φ.nullSubmodule = ⊥ := φ.nullSubmodule_eq_bot_of_isLeftInvariantIntegral hL h0
    have h1_ne : (1 : B) ≠ 0 := fun h10 ↦ h0 <| LinearMap.ext fun x ↦ by
      rw [show x = x * 1 from (mul_one x).symm, h10, mul_zero, map_zero, LinearMap.zero_apply]
    have hφ1_pos : 0 < φ 1 := by
      simpa using φ.apply_star_mul_self_pos_of_nullSubmodule_eq_bot hnull h1_ne
    have hφ1_ne : φ 1 ≠ 0 := hφ1_pos.ne'
    let ψ : B →ₗ[ℂ] ℂ := (φ 1)⁻¹ • φ.toLinearMap
    have hψ_L : ψ.IsLeftInvariantIntegral := by
      rw [LinearMap.isLeftInvariantIntegral_iff]
      intro x
      have hx := LinearMap.isLeftInvariantIntegral_iff.mp hL x
      have hsm := congrArg ((φ 1)⁻¹ • ·) hx
      simpa [ψ, LinearMap.lTensor_smul, smul_smul] using hsm
    have hψ1 : ψ 1 = 1 := by simp [ψ, inv_mul_cancel₀ hφ1_ne]
    have hS := hψ_L.map_antipode hψ1 (invAntipode B b)
    rw [antipode_invAntipode] at hS
    have hmul := congrArg (φ 1 * ·) hS
    exact (by simpa [ψ, ← mul_assoc, mul_inv_cancel₀ hφ1_ne] using hmul :
      φ b = φ (invAntipode B b)).symm

/-- Every Woronowicz Haar state on a complex Hopf $*$-algebra `B` is invariant under
`invAntipode B`. -/
theorem map_invAntipode_of_isHaarState {B : Type*} [Ring B] [StarRing B]
    [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {φ : TauCeti.StarPositiveFunctional B} (hφ : φ.IsHaarState) (b : B) :
    φ (invAntipode B b) = φ b := by
  have h := hφ.map_antipode (invAntipode B b)
  rw [antipode_invAntipode] at h
  exact h.symm

variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A] [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B]
  [TauCeti.StarCoalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]

/-- Product positive $*$-functional `θ = φA ⊗ φB` on `QuantumDouble P` associated to an
algebraically positive functional `φA` on `A` and a positive left-invariant integral `φB` on `B`. -/
noncomputable def quantumDoubleInvariantFunctional
    (φA : TauCeti.StarPositiveFunctional A) {φB : TauCeti.StarPositiveFunctional B}
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral) :
    TauCeti.StarPositiveFunctional (QuantumDouble P) :=
  quantumDoublePositiveFunctional P φA φB hφB_L (map_invAntipode_of_isLeftInvariantIntegral hφB_L)

/-- Faithfulness of `quantumDoubleInvariantFunctional` for nonzero positive left-invariant
integrals `φA` and `φB`. -/
theorem nullSubmodule_quantumDoubleInvariantFunctional
    {φA : TauCeti.StarPositiveFunctional A} {φB : TauCeti.StarPositiveFunctional B}
    (hφA_L : φA.toLinearMap.IsLeftInvariantIntegral) (hφA0 : φA.toLinearMap ≠ 0)
    (hφB_L : φB.toLinearMap.IsLeftInvariantIntegral) (hφB0 : φB.toLinearMap ≠ 0) :
    (quantumDoubleInvariantFunctional P φA hφB_L).nullSubmodule = ⊥ :=
  nullSubmodule_quantumDoublePositiveFunctional P hφB_L
    (map_invAntipode_of_isLeftInvariantIntegral hφB_L)
    (φA.nullSubmodule_eq_bot_of_isLeftInvariantIntegral hφA_L hφA0)
    (φB.nullSubmodule_eq_bot_of_isLeftInvariantIntegral hφB_L hφB0)

/-- Product positive $*$-functional `φA ⊗ φB` on `QuantumDouble P` constructed from positive
functionals `φA` on `A` and `φB` on `B` when `φB` is a Woronowicz Haar state. -/
noncomputable def quantumDoubleHaarFunctional
    (φA : TauCeti.StarPositiveFunctional A) {φB : TauCeti.StarPositiveFunctional B}
    (hφB : φB.IsHaarState) :
    TauCeti.StarPositiveFunctional (QuantumDouble P) :=
  quantumDoublePositiveFunctional P φA φB hφB.isLeftInvariantIntegral
    (map_invAntipode_of_isHaarState hφB)

/-- Underlying linear map of `quantumDoubleHaarFunctional`. -/
theorem quantumDoubleHaarFunctional_toLinearMap
    (φA : TauCeti.StarPositiveFunctional A) {φB : TauCeti.StarPositiveFunctional B}
    (hφB : φB.IsHaarState) :
    (quantumDoubleHaarFunctional P φA hφB).toLinearMap =
      quantumDoubleFunctional P φA.toLinearMap φB.toLinearMap := by
  rfl

/-- Evaluation of `quantumDoubleHaarFunctional` on `mkD P a b`. -/
@[simp, grind =]
theorem quantumDoubleHaarFunctional_mkD
    (φA : TauCeti.StarPositiveFunctional A) {φB : TauCeti.StarPositiveFunctional B}
    (hφB : φB.IsHaarState) (a : A) (b : B) :
    quantumDoubleHaarFunctional P φA hφB (mkD P a b) = φA a * φB b :=
  quantumDoubleFunctional_mkD P φA.toLinearMap φB.toLinearMap a b

/-- Evaluation of `quantumDoubleHaarFunctional` on `1 : QuantumDouble P`. -/
@[simp, grind =]
theorem quantumDoubleHaarFunctional_one
    (φA : TauCeti.StarPositiveFunctional A) {φB : TauCeti.StarPositiveFunctional B}
    (hφB : φB.IsHaarState) :
    quantumDoubleHaarFunctional P φA hφB 1 = φA 1 := by
  change quantumDoubleFunctional P φA.toLinearMap φB.toLinearMap 1 = φA 1
  rw [quantumDoubleFunctional_one]
  simp [hφB.map_one]

/-- If both `φA` and `φB` are Woronowicz Haar states, then `quantumDoubleHaarFunctional P φA hφB`
is a Woronowicz Haar state on `QuantumDouble P`. -/
theorem isHaarState_quantumDoubleHaarFunctional
    {φA : TauCeti.StarPositiveFunctional A} {φB : TauCeti.StarPositiveFunctional B}
    (hφA : φA.IsHaarState) (hφB : φB.IsHaarState) :
    (quantumDoubleHaarFunctional P φA hφB).IsHaarState :=
  ⟨by rw [quantumDoubleHaarFunctional_one, hφA.map_one],
    isTwoSidedInvariantIntegral_quantumDoubleFunctional P
      hφA.isTwoSidedInvariantIntegral hφB.isTwoSidedInvariantIntegral⟩

/-- If both `φA` and `φB` are Woronowicz Haar states, then `quantumDoubleHaarFunctional P φA hφB`
is faithful (`nullSubmodule = ⊥`). -/
theorem nullSubmodule_quantumDoubleHaarFunctional
    {φA : TauCeti.StarPositiveFunctional A} {φB : TauCeti.StarPositiveFunctional B}
    (hφA : φA.IsHaarState) (hφB : φB.IsHaarState) :
    (quantumDoubleHaarFunctional P φA hφB).nullSubmodule = ⊥ :=
  nullSubmodule_quantumDoublePositiveFunctional P hφB.isLeftInvariantIntegral
    (map_invAntipode_of_isHaarState hφB)
    (φA.nullSubmodule_eq_bot_of_isRightInvariantIntegral
      hφA.isRightInvariantIntegral hφA.toLinearMap_ne_zero)
    (φB.nullSubmodule_eq_bot_of_isRightInvariantIntegral
      hφB.isRightInvariantIntegral hφB.toLinearMap_ne_zero)

end HaarFunctional

end PositivityAndFaithfulness

/-! ### 3. Finite Hopf $C^*$-Algebra Structure and Isometric Embeddings -/

section FiniteHopfCStarAndIsometry

@[instance_reducible]
private noncomputable def toCStarAlgebraOfHopf {C : Type*} [NormedRing C] [StarRing C]
    [CompleteSpace C] [CStarRing C] [HopfAlgebra ℂ C] [StarModule ℂ C] [IsBoundedSMul ℂ C] :
    CStarAlgebra C where
  toNormedAlgebra :=
    { __ := (inferInstance : Algebra ℂ C)
      norm_smul_le := norm_smul_le }
  star_smul := star_smul

variable {A B : Type*}
  [NormedRing A] [StarRing A] [CompleteSpace A] [CStarRing A]
  [HopfAlgebra ℂ A] [StarModule ℂ A] [IsBoundedSMul ℂ A] [TauCeti.StarCoalgebra ℂ A]
  [FiniteDimensional ℂ A]
  [NormedRing B] [StarRing B] [CompleteSpace B] [CStarRing B]
  [HopfAlgebra ℂ B] [StarModule ℂ B] [IsBoundedSMul ℂ B] [TauCeti.StarCoalgebra ℂ B]
  [FiniteDimensional ℂ B]

section StarPairing

variable (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]

/-- Product Haar state `θ = φA ⊗ φB` on `QuantumDouble P` constructed from Van Daele's Haar states
`HopfAlgebra.finiteHaarState A` and `HopfAlgebra.finiteHaarState B`. -/
noncomputable def quantumDoubleHaarState :
    TauCeti.StarPositiveFunctional (QuantumDouble P) :=
  quantumDoubleHaarFunctional P (HopfAlgebra.finiteHaarState A)
    (HopfAlgebra.finiteHaarState_isHaarState B)

/-- Definitional unfolding of `quantumDoubleHaarState`. -/
theorem quantumDoubleHaarState_def :
    quantumDoubleHaarState P =
      quantumDoubleHaarFunctional P (HopfAlgebra.finiteHaarState A)
        (HopfAlgebra.finiteHaarState_isHaarState B) := by
  rfl

/-- Underlying linear map of `quantumDoubleHaarState`. -/
theorem quantumDoubleHaarState_toLinearMap :
    (quantumDoubleHaarState P).toLinearMap =
      quantumDoubleFunctional P (HopfAlgebra.finiteHaarState A).toLinearMap
        (HopfAlgebra.finiteHaarState B).toLinearMap := by
  rfl

/-- Evaluation of `quantumDoubleHaarState P` on a pure generator `mkD P a b`. -/
@[simp, grind =]
theorem quantumDoubleHaarState_mkD (a : A) (b : B) :
    quantumDoubleHaarState P (mkD P a b) =
      HopfAlgebra.finiteHaarState A a * HopfAlgebra.finiteHaarState B b :=
  quantumDoubleFunctional_mkD P (HopfAlgebra.finiteHaarState A).toLinearMap
    (HopfAlgebra.finiteHaarState B).toLinearMap a b

/-- Normalization `quantumDoubleHaarState P 1 = 1`. -/
@[simp, grind =]
theorem quantumDoubleHaarState_one : quantumDoubleHaarState P 1 = 1 := by
  rw [quantumDoubleHaarState_def, quantumDoubleHaarFunctional_one,
    HopfAlgebra.finiteHaarState_one]

/-- `quantumDoubleHaarState P` is a Woronowicz Haar state on `QuantumDouble P`. -/
theorem isHaarState_quantumDoubleHaarState : (quantumDoubleHaarState P).IsHaarState :=
  isHaarState_quantumDoubleHaarFunctional P
    (HopfAlgebra.finiteHaarState_isHaarState A) (HopfAlgebra.finiteHaarState_isHaarState B)

/-- Faithfulness of `quantumDoubleHaarState P`: its GNS null submodule is `⊥`. -/
theorem nullSubmodule_quantumDoubleHaarState : (quantumDoubleHaarState P).nullSubmodule = ⊥ :=
  nullSubmodule_quantumDoubleHaarFunctional P
    (HopfAlgebra.finiteHaarState_isHaarState A) (HopfAlgebra.finiteHaarState_isHaarState B)

/-- Pure-generator square factorization for `quantumDoubleHaarState P`:
`θ (mkD P a b * star (mkD P a b)) = φA (a * star a) * φB (b * star b)`. -/
theorem quantumDoubleHaarState_mkD_mul_star_self (a : A) (b : B) :
    quantumDoubleHaarState P (mkD P a b * star (mkD P a b)) =
      HopfAlgebra.finiteHaarState A (a * star a) *
        HopfAlgebra.finiteHaarState B (b * star b) :=
  quantumDoublePositiveFunctional_mkD_mul_star_self P (HopfAlgebra.finiteHaarState A)
    (HopfAlgebra.finiteHaarState B)
    (HopfAlgebra.finiteHaarState_isHaarState B).isLeftInvariantIntegral
    (map_invAntipode_of_isHaarState (HopfAlgebra.finiteHaarState_isHaarState B)) a b

/-- Pure-generator square vanishing for `quantumDoubleHaarState P`. -/
theorem quantumDoubleHaarState_mkD_mul_star_self_eq_zero_iff (a : A) (b : B) :
    quantumDoubleHaarState P (mkD P a b * star (mkD P a b)) = 0 ↔ a = 0 ∨ b = 0 :=
  quantumDoublePositiveFunctional_mkD_mul_star_self_eq_zero_iff P
    (HopfAlgebra.finiteHaarState_isHaarState B).isLeftInvariantIntegral
    (map_invAntipode_of_isHaarState (HopfAlgebra.finiteHaarState_isHaarState B))
    HopfAlgebra.nullSubmodule_finiteHaarState HopfAlgebra.nullSubmodule_finiteHaarState a b

/-- GNS inner-product formula on `(quantumDoubleHaarState P).GNS`:
`⟪classMap y, classMap x⟫ = θ (star y * x)`. -/
theorem inner_classMap_quantumDoubleHaarState (x y : QuantumDouble P) :
    ⟪(quantumDoubleHaarState P).classMap y, (quantumDoubleHaarState P).classMap x⟫_ℂ =
      quantumDoubleHaarState P (star y * x) :=
  (quantumDoubleHaarState P).inner_classMap y x

/-- GNS inner-product formula on `(quantumDoubleHaarState P).HilbertGNS`:
`⟪hilbertClassMap y, hilbertClassMap x⟫ = θ (star y * x)`. -/
theorem inner_hilbertClassMap_quantumDoubleHaarState (x y : QuantumDouble P) :
    ⟪(quantumDoubleHaarState P).hilbertClassMap y,
        (quantumDoubleHaarState P).hilbertClassMap x⟫_ℂ =
      quantumDoubleHaarState P (star y * x) :=
  (quantumDoubleHaarState P).inner_hilbertClassMap y x

/-- Because `quantumDoubleHaarState P` is faithful, the quotient map
`(quantumDoubleHaarState P).classMap : QuantumDouble P →ₗ[ℂ] (quantumDoubleHaarState P).GNS` is a
linear bijection. -/
theorem classMap_quantumDoubleHaarState_bijective :
    Function.Bijective (quantumDoubleHaarState P).classMap :=
  ⟨(quantumDoubleHaarState P).classMap_injective_iff.mpr (nullSubmodule_quantumDoubleHaarState P),
    (quantumDoubleHaarState P).classMap_surjective⟩

/-- Faithful bounded GNS left-multiplication $*$-representation
`π : QuantumDouble P →⋆ₐ[ℂ] (K →L[ℂ] K)` on `K = (quantumDoubleHaarState P).HilbertGNS`. -/
noncomputable def quantumDoubleGNSRep :
    QuantumDouble P →⋆ₐ[ℂ]
      ((quantumDoubleHaarState P).HilbertGNS →L[ℂ] (quantumDoubleHaarState P).HilbertGNS) :=
  (quantumDoubleHaarState P).boundedRepresentation fun d ↦
    ((quantumDoubleHaarState P).leftMul d).continuous_of_finiteDimensional

/-- Definitional unfolding of `quantumDoubleGNSRep`. -/
theorem quantumDoubleGNSRep_def :
    quantumDoubleGNSRep P =
      (quantumDoubleHaarState P).boundedRepresentation fun d ↦
        ((quantumDoubleHaarState P).leftMul d).continuous_of_finiteDimensional := by
  rfl

/-- Left-regular action of `quantumDoubleGNSRep P d` on GNS vectors `hilbertClassMap x`. -/
@[simp, grind =]
theorem quantumDoubleGNSRep_hilbertClassMap (d x : QuantumDouble P) :
    quantumDoubleGNSRep P d ((quantumDoubleHaarState P).hilbertClassMap x) =
      (quantumDoubleHaarState P).hilbertClassMap (d * x) :=
  (quantumDoubleHaarState P).boundedRepresentation_hilbertClassMap _ d x

/-- Faithfulness (injectivity) of the GNS $*$-representation `quantumDoubleGNSRep P`. -/
theorem quantumDoubleGNSRep_injective : Function.Injective (quantumDoubleGNSRep P) :=
  (quantumDoubleHaarState P).boundedRepresentation_injective_of_nullSubmodule_eq_bot _
    (nullSubmodule_quantumDoubleHaarState P)

/-- Canonical GNS `CStarAlgebra` instance on `QuantumDouble P` induced by the faithful Haar state
`quantumDoubleHaarState P`. -/
@[instance_reducible]
noncomputable instance QuantumDouble.instCStarAlgebra : CStarAlgebra (QuantumDouble P) :=
  gnsCStarAlgebra (quantumDoubleHaarState P) (nullSubmodule_quantumDoubleHaarState P)

/-- The $C^*$-norm on `QuantumDouble P` equals the operator norm of `quantumDoubleGNSRep P d`. -/
theorem QuantumDouble.norm_eq_gnsRep (d : QuantumDouble P) :
    ‖d‖ = ‖quantumDoubleGNSRep P d‖ :=
  norm_gnsCStarAlgebra (quantumDoubleHaarState P) (nullSubmodule_quantumDoubleHaarState P) d

/-- The GNS $*$-representation `quantumDoubleGNSRep P` embeds `QuantumDouble P` isometrically into
bounded operators on `(quantumDoubleHaarState P).HilbertGNS`. -/
theorem QuantumDouble.isometry_gnsRep : Isometry (quantumDoubleGNSRep P) :=
  AddMonoidHomClass.isometry_of_norm (quantumDoubleGNSRep P)
    fun d ↦ (QuantumDouble.norm_eq_gnsRep P d).symm

/-- Van Daele's canonical Haar state `HopfAlgebra.finiteHaarState (QuantumDouble P)` coincides with
the product Haar state `quantumDoubleHaarState P`. -/
theorem QuantumDouble.finiteHaarState_eq :
    HopfAlgebra.finiteHaarState (QuantumDouble P) = quantumDoubleHaarState P :=
  (HopfAlgebra.finiteHaarState_isHaarState (QuantumDouble P)).eq
    (isHaarState_quantumDoubleHaarState P)

/-- For any pairing `P` of finite Hopf $C^*$-algebras `A` and `B`, `QuantumDouble P` is a finite
Hopf $C^*$-algebra: it is finite-dimensional, satisfies the $C^*$-identity via its faithful
isometric GNS $*$-representation `quantumDoubleGNSRep P`, has an involutive Kac-type antipode, and
admits the unique faithful Haar state `quantumDoubleHaarState P`. -/
theorem IsStarPairing.quantumDouble_finiteHopfCStarAlgebra :
    FiniteDimensional ℂ (QuantumDouble P) ∧
      HopfAlgebra.IsKacAntipode ℂ (QuantumDouble P) ∧
      HopfAlgebra.HasHaarState (QuantumDouble P) ∧
      HopfAlgebra.finiteHaarState (QuantumDouble P) = quantumDoubleHaarState P ∧
      Function.Injective (quantumDoubleGNSRep P) ∧
      Isometry (quantumDoubleGNSRep P) ∧
      ∀ d : QuantumDouble P, ‖d‖ = ‖quantumDoubleGNSRep P d‖ :=
  ⟨inferInstance,
    HopfAlgebra.isKacAntipode_of_finiteHopfCStar (QuantumDouble P),
    HopfAlgebra.hasHaarState_of_finiteHopfCStar (QuantumDouble P),
    QuantumDouble.finiteHaarState_eq P,
    quantumDoubleGNSRep_injective P,
    QuantumDouble.isometry_gnsRep P,
    QuantumDouble.norm_eq_gnsRep P⟩

/-- Norm preservation of the left canonical embedding `QuantumDouble.inl P : A →⋆ₐ[ℂ]
QuantumDouble P`. -/
@[grind =]
theorem QuantumDouble.norm_inl (a : A) : ‖QuantumDouble.inl P a‖ = ‖a‖ := by
  let _ : CStarAlgebra A := toCStarAlgebraOfHopf
  exact NonUnitalStarAlgHom.norm_map (QuantumDouble.inl P) (QuantumDouble.inl_injective P) a

/-- The left canonical $*$-algebra embedding `QuantumDouble.inl P : A →⋆ₐ[ℂ] QuantumDouble P` is
isometric. -/
theorem QuantumDouble.isometry_inl : Isometry (QuantumDouble.inl P) := by
  let _ : CStarAlgebra A := toCStarAlgebraOfHopf
  exact NonUnitalStarAlgHom.isometry (QuantumDouble.inl P) (QuantumDouble.inl_injective P)

/-- Boundary $C^*$-norm identity `‖mkD P a 1‖ = ‖a‖` on `QuantumDouble P`. -/
@[simp, grind =]
theorem QuantumDouble.norm_mkD_one (a : A) : ‖mkD P a 1‖ = ‖a‖ := by
  simpa only [QuantumDouble.inl_apply] using QuantumDouble.norm_inl P a

/-- Norm preservation of the right canonical embedding `QuantumDouble.inr P : B →⋆ₐ[ℂ]
QuantumDouble P`. -/
@[grind =]
theorem QuantumDouble.norm_inr (b : B) : ‖QuantumDouble.inr P b‖ = ‖b‖ := by
  let _ : CStarAlgebra B := toCStarAlgebraOfHopf
  exact NonUnitalStarAlgHom.norm_map (QuantumDouble.inr P) (QuantumDouble.inr_injective P) b

/-- The right canonical $*$-algebra embedding `QuantumDouble.inr P : B →⋆ₐ[ℂ] QuantumDouble P` is
isometric. -/
theorem QuantumDouble.isometry_inr : Isometry (QuantumDouble.inr P) := by
  let _ : CStarAlgebra B := toCStarAlgebraOfHopf
  exact NonUnitalStarAlgHom.isometry (QuantumDouble.inr P) (QuantumDouble.inr_injective P)

/-- Boundary $C^*$-norm identity `‖mkD P 1 b‖ = ‖b‖` on `QuantumDouble P`. -/
@[simp, grind =]
theorem QuantumDouble.norm_one_mkD (b : B) : ‖mkD P 1 b‖ = ‖b‖ := by
  simpa only [QuantumDouble.inr_apply] using QuantumDouble.norm_inr P b

/-- Sharp $C^*$-norm submultiplicativity on pure generators: `‖mkD P a b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem QuantumDouble.norm_mkD_le (a : A) (b : B) : ‖mkD P a b‖ ≤ ‖a‖ * ‖b‖ := by
  calc ‖mkD P a b‖
      = ‖mkD P a 1 * mkD P 1 b‖ := by rw [mkD_one_mul_one_mkD]
    _ ≤ ‖mkD P a 1‖ * ‖mkD P 1 b‖ := norm_mul_le _ _
    _ = ‖a‖ * ‖b‖ := by rw [QuantumDouble.norm_mkD_one, QuantumDouble.norm_one_mkD]

/-- GNS $L^2(\theta)$-square multiplicativity on pure generators: by traciality of Van Daele's Haar
states on `QuantumDouble P`, `A`, and `B`,
`θ (star (mkD P a b) * mkD P a b) = φA (star a * a) * φB (star b * b)`. -/
theorem quantumDoubleHaarState_star_mkD_mul_self (a : A) (b : B) :
    quantumDoubleHaarState P (star (mkD P a b) * mkD P a b) =
      HopfAlgebra.finiteHaarState A (star a * a) *
        HopfAlgebra.finiteHaarState B (star b * b) := by
  calc quantumDoubleHaarState P (star (mkD P a b) * mkD P a b)
      = HopfAlgebra.finiteHaarState (QuantumDouble P) (star (mkD P a b) * mkD P a b) := by
          rw [QuantumDouble.finiteHaarState_eq]
    _ = HopfAlgebra.finiteHaarState (QuantumDouble P) (mkD P a b * star (mkD P a b)) :=
          HopfAlgebra.finiteHaarState_mul_comm _ _
    _ = quantumDoubleHaarState P (mkD P a b * star (mkD P a b)) := by
          rw [QuantumDouble.finiteHaarState_eq]
    _ = HopfAlgebra.finiteHaarState A (a * star a) *
          HopfAlgebra.finiteHaarState B (b * star b) :=
          quantumDoubleHaarState_mkD_mul_star_self P a b
    _ = HopfAlgebra.finiteHaarState A (star a * a) *
          HopfAlgebra.finiteHaarState B (star b * b) := by
          rw [HopfAlgebra.finiteHaarState_mul_comm a (star a),
            HopfAlgebra.finiteHaarState_mul_comm b (star b)]

/-- Exact multiplicativity of the GNS $L^2(\theta)$-vector norm on pure generators `mkD P a b`:
`‖hilbertClassMap (mkD P a b)‖ = ‖hilbertClassMap a‖ * ‖hilbertClassMap b‖`. -/
theorem norm_hilbertClassMap_quantumDoubleHaarState_mkD (a : A) (b : B) :
    ‖(quantumDoubleHaarState P).hilbertClassMap (mkD P a b)‖ =
      ‖(HopfAlgebra.finiteHaarState A).hilbertClassMap a‖ *
        ‖(HopfAlgebra.finiteHaarState B).hilbertClassMap b‖ := by
  have hsq : ‖(quantumDoubleHaarState P).hilbertClassMap (mkD P a b)‖ ^ 2 =
      (‖(HopfAlgebra.finiteHaarState A).hilbertClassMap a‖ *
        ‖(HopfAlgebra.finiteHaarState B).hilbertClassMap b‖) ^ 2 := by
    have hA_im : ((HopfAlgebra.finiteHaarState A) (star a * a)).im = 0 :=
      (Complex.nonneg_iff.mp ((HopfAlgebra.finiteHaarState A).square_nonneg a)).2.symm
    have hB_im : ((HopfAlgebra.finiteHaarState B) (star b * b)).im = 0 :=
      (Complex.nonneg_iff.mp ((HopfAlgebra.finiteHaarState B).square_nonneg b)).2.symm
    rw [mul_pow, (quantumDoubleHaarState P).norm_hilbertClassMap_sq,
      (HopfAlgebra.finiteHaarState A).norm_hilbertClassMap_sq,
      (HopfAlgebra.finiteHaarState B).norm_hilbertClassMap_sq,
      quantumDoubleHaarState_star_mkD_mul_self, Complex.mul_re, hA_im, hB_im, mul_zero, sub_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

end StarPairing

/-- For any non-degenerate pairing `P` of finite Hopf $C^*$-algebras `A` and `B`, the quantum
double `QuantumDouble P` is a finite Hopf $C^*$-algebra: it is finite-dimensional, has an
involutive Kac-type antipode, admits the unique faithful Haar state `quantumDoubleHaarState P`,
and carries the $C^*$-norm induced by its faithful isometric GNS $*$-representation
`quantumDoubleGNSRep P`. -/
theorem quantumDouble_finiteHopfCStarAlgebra (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsNondegenerateStarPairing P] :
    FiniteDimensional ℂ (QuantumDouble P) ∧
      HopfAlgebra.IsKacAntipode ℂ (QuantumDouble P) ∧
      HopfAlgebra.HasHaarState (QuantumDouble P) ∧
      HopfAlgebra.finiteHaarState (QuantumDouble P) = quantumDoubleHaarState P ∧
      Function.Injective (quantumDoubleGNSRep P) ∧
      Isometry (quantumDoubleGNSRep P) ∧
      ∀ d : QuantumDouble P, ‖d‖ = ‖quantumDoubleGNSRep P d‖ :=
  IsStarPairing.quantumDouble_finiteHopfCStarAlgebra P

end FiniteHopfCStarAndIsometry

end Papers.arxiv_0908_1046

end
