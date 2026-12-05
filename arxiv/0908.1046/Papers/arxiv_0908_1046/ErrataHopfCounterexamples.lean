module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_0908_1046.DrinfeldDouble

/-!
# Counterexamples for Section 3 Algebra and Antipode Discrepancies

Genuine-carrier counterexamples under all standing finite Hopf $C^*$-algebra and non-degenerate
pairing assumptions of Ming Liu, Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum Double of
Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`), Section 3 (Definition 3.1 and printed antipode in
Theorem 3.6). Also defines `unflippedComul` used in `ErrataCounterexamples` for the unflipped
coproduct discrepancy.

## Main declarations

* `Papers.arxiv_0908_1046.swappedMul`,
  `Papers.arxiv_0908_1046.swappedMul_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.errata_def3_1_swappedAction_discrepancy`: Definition 3.1
  discrepancy (`main.tex` line 258 vs lines 259–260) on $(\mathbb{C}[S_3], (\mathbb{C}[S_3])^*)$.
* `Papers.arxiv_0908_1046.unflippedComul`,
  `Papers.arxiv_0908_1046.unflippedComul_mkD_eq_sum`: unflipped tensor coproduct from
  `main.tex` line 380.
* `Papers.arxiv_0908_1046.printedAntipode`,
  `Papers.arxiv_0908_1046.printedAntipode_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.errata_thm3_6_printedAntipode_discrepancy`: Theorem 3.6 printed
  antipode discrepancy (`main.tex` lines 382–385) on $(\mathbb{C}[S_3], (\mathbb{C}[S_3])^*)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0908.1046v1`), Section 3:

* Definition 3.1 (`main.tex` lines 256–261):
  `Papers.arxiv_0908_1046.swappedMul`, `Papers.arxiv_0908_1046.swappedMul_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.errata_def3_1_swappedAction_discrepancy`.
* Pre-Theorem 3.6 (`main.tex` lines 380–385):
  `Papers.arxiv_0908_1046.unflippedComul`, `Papers.arxiv_0908_1046.unflippedComul_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.printedAntipode`, `Papers.arxiv_0908_1046.printedAntipode_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.errata_thm3_6_printedAntipode_discrepancy`.

## Formalization Notes

See `Papers/arxiv_0908_1046/README.md` (`## Formalization Notes`) for full documentation of all
discrepancies and their verified repairs.
-/

public section

namespace Papers.arxiv_0908_1046

open scoped Papers.arxiv_0908_1046 ComplexOrder TensorProduct Coalgebra MonoidAlgebra

section DiscrepancyDefinitions

private lemma tmul_three_ext {X M : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid M] [Module ℂ M] {f g : X ⊗[ℂ] (X ⊗[ℂ] X) →ₗ[ℂ] M}
    (h : ∀ x₁ x₂ x₃ : X, f (x₁ ⊗ₜ[ℂ] (x₂ ⊗ₜ[ℂ] x₃)) = g (x₁ ⊗ₜ[ℂ] (x₂ ⊗ₜ[ℂ] x₃))) :
    f = g :=
  TensorProduct.ext' fun x₁ w ↦ TensorProduct.inductionOn w (fun x₂ x₃ ↦ h x₁ x₂ x₃)
    (fun _ _ hu hv ↦ by simp only [TensorProduct.tmul_add, map_add, hu, hv])

private lemma convolutionDual_monoidAlgebra_ext {G : Type*}
    {μ ν : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G)}
    (h : ∀ x : G, μ.ofConv (MonoidAlgebra.single x 1) = ν.ofConv (MonoidAlgebra.single x 1)) :
    μ = ν :=
  WithConv.ofConv_injective <| (MonoidAlgebra.basis G ℂ).ext fun x ↦ by
    simpa only [MonoidAlgebra.basis_apply] using h x

private noncomputable def reprSingle {G : Type*} (g : G) :
    Coalgebra.Repr ℂ (MonoidAlgebra.single g (1 : ℂ)) Unit :=
  ⟨{()}, fun _ ↦ MonoidAlgebra.single g 1, fun _ ↦ MonoidAlgebra.single g 1, by simp⟩

section SwappedMulDef

variable {A B : Type*} [Ring A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]

private noncomputable def swappedMulTerm (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b₁ b₂ b₃ : B) (a : A) :
    A →ₗ[ℂ] B →ₗ[ℂ] QuantumDouble P :=
  LinearMap.mk₂ ℂ
    (fun a' b' ↦ mkD P (a * rightActBA P (leftActBA P b₃ a') (invAntipode B b₁)) (b₂ * b'))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add, mkD_add_left])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, mkD_smul_left])
    (fun _ _ _ ↦ by simp only [mul_add, mkD_add_right])
    (fun _ _ _ ↦ by simp only [mul_smul_comm, mkD_smul_right])

private noncomputable def swappedMulPair (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b₁ b₂ b₃ : B) :
    A →ₗ[ℂ] (A ⊗[ℂ] B) →ₗ[ℂ] QuantumDouble P where
  toFun a := TensorProduct.lift (swappedMulTerm P b₁ b₂ b₃ a)
  map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by
    simp only [LinearMap.add_apply, TensorProduct.lift.tmul, swappedMulTerm, LinearMap.mk₂_apply,
      add_mul, mkD_add_left]
  map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, TensorProduct.lift.tmul, swappedMulTerm,
      LinearMap.mk₂_apply, smul_mul_assoc, mkD_smul_left]

private noncomputable def swappedMulB₂₃ (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b₁ : B) :
    (B ⊗[ℂ] B) →ₗ[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] B) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (swappedMulPair P b₁)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, swappedMulPair, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, swappedMulTerm, LinearMap.mk₂_apply, add_mul, mkD_add_right])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, swappedMulPair, LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.lift.tmul, swappedMulTerm, LinearMap.mk₂_apply,
        smul_mul_assoc, mkD_smul_right])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.add_apply, swappedMulPair, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, swappedMulTerm, LinearMap.mk₂_apply, map_add, mul_add,
        mkD_add_left])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ TensorProduct.ext' fun _ _ ↦ by
      simp only [LinearMap.smul_apply, swappedMulPair, LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.lift.tmul, swappedMulTerm, LinearMap.mk₂_apply, map_smul,
        mul_smul_comm, mkD_smul_left])

private noncomputable def swappedMulInner (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    (B ⊗[ℂ] (B ⊗[ℂ] B)) →ₗ[ℂ] A →ₗ[ℂ] (A ⊗[ℂ] B) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift
    { toFun := swappedMulB₂₃ P
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ LinearMap.ext fun _ ↦
        TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.add_apply, swappedMulB₂₃, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply, swappedMulPair, LinearMap.coe_mk, AddHom.coe_mk, swappedMulTerm,
            map_add, mul_add, mkD_add_left]
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ LinearMap.ext fun _ ↦
        TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.smul_apply, RingHom.id_apply, swappedMulB₂₃, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply, swappedMulPair, LinearMap.coe_mk, AddHom.coe_mk, swappedMulTerm,
            map_smul, mul_smul_comm, mkD_smul_left] }

private lemma swappedMulInner_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    (b₁ b₂ b₃ : B) (a a' : A) (b' : B) :
    swappedMulInner P (b₁ ⊗ₜ[ℂ] (b₂ ⊗ₜ[ℂ] b₃)) a (a' ⊗ₜ[ℂ] b') =
      mkD P (a * rightActBA P (leftActBA P b₃ a') (invAntipode B b₁)) (b₂ * b') := by
  rfl

private noncomputable def swappedMulLeft (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    (A ⊗[ℂ] B) →ₗ[ℂ] (A ⊗[ℂ] B) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b ↦ swappedMulInner P
      ((Coalgebra.comul (R := ℂ)).lTensor B (Coalgebra.comul (R := ℂ) b)) a)
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])

/-- Bilinear product map on `QuantumDouble P` encoding the swapped mutual-action expression
$(a, b)(a', b') \mapsto \sum_{(b)} (a(b_{(3)} \triangleright a' \triangleleft S_B^{-1} b_{(1)}),
b_{(2)} b')$. -/
noncomputable def swappedMul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    QuantumDouble P →ₗ[ℂ] QuantumDouble P →ₗ[ℂ] QuantumDouble P where
  toFun x := swappedMulLeft P x.toTensor ∘ₗ (QuantumDouble.toTensorLinearEquiv P).toLinearMap
  map_add' _ _ := by ext; simp [QuantumDouble.toTensor_add]
  map_smul' _ _ := by ext; simp [QuantumDouble.toTensor_smul]

private lemma swappedMul_mkD_eq_inner (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a a' : A) (b b' : B) :
    swappedMul P (mkD P a b) (mkD P a' b') =
      swappedMulInner P ((Coalgebra.comul (R := ℂ)).lTensor B (Coalgebra.comul (R := ℂ) b)) a
        (a' ⊗ₜ[ℂ] b') := by
  dsimp only [swappedMul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, QuantumDouble.toTensorLinearEquiv_apply,
    QuantumDouble.toTensor_mkD, QuantumDouble.toTensor_mkD]
  dsimp only [swappedMulLeft]
  rw [TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Sum evaluation of `swappedMul P` on pure generators `(mkD P a b)` and `(mkD P a' b')`. -/
theorem swappedMul_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) {b : B} (a' : A) (b' : B)
    {μ : Type*} {ν : μ → Type*} (rb : Coalgebra.Repr ℂ b μ)
    (rb₂ : ∀ k, Coalgebra.Repr ℂ (rb.right k) (ν k)) :
    swappedMul P (mkD P a b) (mkD P a' b') =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₂ k).index,
        mkD P (a * rightActBA P (leftActBA P ((rb₂ k).right l) a') (invAntipode B (rb.left k)))
          ((rb₂ k).left l * b') := by
  rw [swappedMul_mkD_eq_inner, ← rb.eq, map_sum, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (rb₂ k).eq, TensorProduct.tmul_sum, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact swappedMulInner_tmul P _ _ _ a a' b'

end SwappedMulDef

section UnflippedComulDef

variable {A B : Type*} [AddCommMonoid A] [Module ℂ A] [Coalgebra ℂ A]
  [AddCommMonoid B] [Module ℂ B] [Coalgebra ℂ B]

/-- Unflipped tensor coproduct on `QuantumDouble P`, sending `(a, b)` to
$\sum_{(a)(b)} (a_{(1)}, b_{(1)}) \otimes (a_{(2)}, b_{(2)})$. -/
noncomputable def unflippedComul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    QuantumDouble P →ₗ[ℂ] QuantumDouble P ⊗[ℂ] QuantumDouble P :=
  TensorProduct.map (QuantumDouble.toTensorLinearEquiv P).symm.toLinearMap
      (QuantumDouble.toTensorLinearEquiv P).symm.toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm ℂ A A B B).toLinearMap ∘ₗ
    TensorProduct.map (Coalgebra.comul (R := ℂ)) (Coalgebra.comul (R := ℂ)) ∘ₗ
    (QuantumDouble.toTensorLinearEquiv P).toLinearMap

/-- Sum evaluation of `unflippedComul P` on a pure generator `mkD P a b`. -/
theorem unflippedComul_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) {a : A} {b : B} {ι κ : Type*}
    (ra : Coalgebra.Repr ℂ a ι) (rb : Coalgebra.Repr ℂ b κ) :
    unflippedComul P (mkD P a b) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        mkD P (ra.left i) (rb.left j) ⊗ₜ[ℂ] mkD P (ra.right i) (rb.right j) := by
  dsimp only [unflippedComul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, QuantumDouble.toTensorLinearEquiv_apply,
    QuantumDouble.toTensor_mkD, TensorProduct.map_tmul, ← ra.eq, ← rb.eq,
    TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [TensorProduct.tensorTensorTensorComm_tmul]

end UnflippedComulDef

section PrintedAntipodeDef

variable {A B : Type*} [Ring A] [HopfAlgebra ℂ A] [Ring B] [HopfAlgebra ℂ B]

private noncomputable def printedAntipodeTerm (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    (a₁ a₂ a₃ : A) (b₁ : B) : (B ⊗[ℂ] B) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun b₂ b₃ ↦ (P a₁ (HopfAlgebra.antipode ℂ b₃) * P a₃ b₁) •
      mkD P (HopfAlgebra.antipode ℂ a₂) (HopfAlgebra.antipode ℂ b₂))
    (fun _ _ _ ↦ by simp only [map_add, mkD_add_right, smul_add])
    (fun _ _ _ ↦ by rw [map_smul, mkD_smul_right, smul_comm])
    (fun _ _ _ ↦ by simp only [map_add, add_mul, add_smul])
    (fun _ _ _ ↦ by simp only [map_smul, smul_eq_mul, mul_assoc]; rw [mul_smul])

private noncomputable def printedAntipodeB (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a₁ a₂ a₃ : A) :
    (B ⊗[ℂ] (B ⊗[ℂ] B)) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift
    { toFun := printedAntipodeTerm P a₁ a₂ a₃
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.add_apply, printedAntipodeTerm, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, map_add, mul_add, add_smul]
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by
        simp only [LinearMap.smul_apply, RingHom.id_apply, printedAntipodeTerm,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_smul, smul_eq_mul, mul_left_comm]
        rw [mul_smul] }

private noncomputable def printedAntipodeA₂₃ (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a₁ : A) :
    (A ⊗[ℂ] A) →ₗ[ℂ] (B ⊗[ℂ] (B ⊗[ℂ] B)) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ (printedAntipodeB P a₁)
    (fun _ _ _ ↦ tmul_three_ext fun _ _ _ ↦ by
      simp only [LinearMap.add_apply, printedAntipodeB, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, printedAntipodeTerm, LinearMap.mk₂_apply, map_add, mkD_add_left,
        smul_add])
    (fun _ _ _ ↦ tmul_three_ext fun _ _ _ ↦ by
      simp only [LinearMap.smul_apply, printedAntipodeB, LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.lift.tmul, printedAntipodeTerm, LinearMap.mk₂_apply, map_smul,
        mkD_smul_left]
      rw [smul_comm])
    (fun _ _ _ ↦ tmul_three_ext fun _ _ _ ↦ by
      simp only [LinearMap.add_apply, printedAntipodeB, LinearMap.coe_mk, AddHom.coe_mk,
        TensorProduct.lift.tmul, printedAntipodeTerm, LinearMap.mk₂_apply, map_add, mul_add,
        add_smul])
    (fun _ _ _ ↦ tmul_three_ext fun _ _ _ ↦ by
      simp only [LinearMap.smul_apply, printedAntipodeB, LinearMap.coe_mk,
        AddHom.coe_mk, TensorProduct.lift.tmul, printedAntipodeTerm, LinearMap.mk₂_apply, map_smul,
        smul_eq_mul, mul_left_comm]
      rw [mul_smul])

private noncomputable def printedAntipodeInner (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    (A ⊗[ℂ] (A ⊗[ℂ] A)) →ₗ[ℂ] (B ⊗[ℂ] (B ⊗[ℂ] B)) →ₗ[ℂ] QuantumDouble P :=
  TensorProduct.lift
    { toFun := printedAntipodeA₂₃ P
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ tmul_three_ext fun _ _ _ ↦ by
        simp only [LinearMap.add_apply, printedAntipodeA₂₃, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply, printedAntipodeB, LinearMap.coe_mk, AddHom.coe_mk,
          printedAntipodeTerm, map_add, add_mul, add_smul]
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ tmul_three_ext fun _ _ _ ↦ by
        simp only [LinearMap.smul_apply, RingHom.id_apply, printedAntipodeA₂₃,
          TensorProduct.lift.tmul, LinearMap.mk₂_apply, printedAntipodeB, LinearMap.coe_mk,
          AddHom.coe_mk, printedAntipodeTerm, map_smul, smul_eq_mul, mul_assoc]
        rw [mul_smul] }

private lemma printedAntipodeInner_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    (a₁ a₂ a₃ : A) (b₁ b₂ b₃ : B) :
    printedAntipodeInner P (a₁ ⊗ₜ[ℂ] (a₂ ⊗ₜ[ℂ] a₃)) (b₁ ⊗ₜ[ℂ] (b₂ ⊗ₜ[ℂ] b₃)) =
      (P a₁ (HopfAlgebra.antipode ℂ b₃) * P a₃ b₁) •
        mkD P (HopfAlgebra.antipode ℂ a₂) (HopfAlgebra.antipode ℂ b₂) := by
  rfl

/-- Printed antipode formula on `QuantumDouble P`, sending `(a, b)` to
$\sum_{(a)(b)} (S_A a_{(2)}, S_B b_{(2)}) \langle a_{(1)}, S_B b_{(3)} \rangle
\langle a_{(3)}, b_{(1)} \rangle$. -/
noncomputable def printedAntipode (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    QuantumDouble P →ₗ[ℂ] QuantumDouble P :=
  (TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b ↦ printedAntipodeInner P
      ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) a))
      ((Coalgebra.comul (R := ℂ)).lTensor B (Coalgebra.comul (R := ℂ) b)))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])) ∘ₗ
  (QuantumDouble.toTensorLinearEquiv P).toLinearMap

private lemma printedAntipode_mkD_eq_inner (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    printedAntipode P (mkD P a b) =
      printedAntipodeInner P
        ((Coalgebra.comul (R := ℂ)).lTensor A (Coalgebra.comul (R := ℂ) a))
        ((Coalgebra.comul (R := ℂ)).lTensor B (Coalgebra.comul (R := ℂ) b)) := by
  dsimp only [printedAntipode]
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, QuantumDouble.toTensorLinearEquiv_apply,
    QuantumDouble.toTensor_mkD, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Sum evaluation of `printedAntipode P` on a pure generator `mkD P a b`. -/
theorem printedAntipode_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    {a : A} {b : B} {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra : Coalgebra.Repr ℂ a ι) (ra₂ : ∀ i, Coalgebra.Repr ℂ (ra.right i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₂ : ∀ k, Coalgebra.Repr ℂ (rb.right k) (ν k)) :
    printedAntipode P (mkD P a b) =
      ∑ i ∈ ra.index, ∑ j ∈ (ra₂ i).index, ∑ k ∈ rb.index, ∑ l ∈ (rb₂ k).index,
        (P (ra.left i) (HopfAlgebra.antipode ℂ ((rb₂ k).right l)) *
            P ((ra₂ i).right j) (rb.left k)) •
          mkD P (HopfAlgebra.antipode ℂ ((ra₂ i).left j))
            (HopfAlgebra.antipode ℂ ((rb₂ k).left l)) := by
  rw [printedAntipode_mkD_eq_inner, ← ra.eq, ← rb.eq, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (ra₂ i).eq, TensorProduct.tmul_sum, map_sum, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.lTensor_tmul, ← (rb₂ k).eq, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact printedAntipodeInner_tmul P _ _ _ _ _ _

end PrintedAntipodeDef

end DiscrepancyDefinitions

section DiscrepancyOne

private lemma swappedMul_mkD_single_dualBasisElem_mul_single {G : Type*} [Group G] [Finite G]
    (a₀ h g : G) :
    let P := canonicalDualPairing (MonoidAlgebra ℂ G)
    swappedMul P (mkD P (MonoidAlgebra.single a₀ 1) (dualBasisElem G h))
        (mkD P (MonoidAlgebra.single g 1) 1) =
      mkD P (MonoidAlgebra.single (a₀ * g) 1) (dualBasisElem G (g * h * g⁻¹)) := by
  intro P
  let B := TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G)
  let hP : IsStarPairing P := inferInstance
  let b := dualBasisElem G h
  let rb := ℛ ℂ b
  let rb₂ := fun k ↦ ℛ ℂ (rb.right k)
  rw [swappedMul_mkD_eq_sum P (MonoidAlgebra.single a₀ 1) (MonoidAlgebra.single g 1) 1 rb rb₂]
  simp only [mul_one]
  have hact (u v : B) :
      MonoidAlgebra.single a₀ 1 *
          rightActBA P (leftActBA P v (MonoidAlgebra.single g 1)) (invAntipode B u) =
        (P (MonoidAlgebra.single g 1) v * P (MonoidAlgebra.single g⁻¹ 1) u) •
          MonoidAlgebra.single (a₀ * g) 1 := by
    rw [leftActBA_apply_sum P v (reprSingle g)]
    dsimp only [reprSingle]
    rw [Finset.sum_singleton, map_smul, LinearMap.smul_apply,
      rightActBA_apply_sum P (reprSingle g) (invAntipode B u)]
    dsimp only [reprSingle]
    rw [Finset.sum_singleton, smul_smul, mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    rw [invAntipode_eq_antipode_of_isKacAntipode
      (HopfAlgebra.isKacAntipode_of_finiteHopfCStar B),
      ← hP.pair_antipode, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, mul_comm]
  have hrhs : ∑ k ∈ rb.index, ∑ l ∈ (rb₂ k).index,
      mkD P (MonoidAlgebra.single a₀ 1 *
        rightActBA P (leftActBA P ((rb₂ k).right l) (MonoidAlgebra.single g 1))
          (invAntipode B (rb.left k))) ((rb₂ k).left l) =
      mkD P (MonoidAlgebra.single (a₀ * g) 1)
        (∑ k ∈ rb.index, ∑ l ∈ (rb₂ k).index,
          (P (MonoidAlgebra.single g 1) ((rb₂ k).right l) *
            P (MonoidAlgebra.single g⁻¹ 1) (rb.left k)) • (rb₂ k).left l) := by
    rw [mkD_sum_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mkD_sum_right]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hact, mkD_smul_left, mkD_smul_right]
  rw [hrhs]
  congr 1
  apply convolutionDual_monoidAlgebra_ext
  intro x
  classical
  have hP_eval (μ : B) (y : G) : μ.ofConv (MonoidAlgebra.single y 1) =
      P (MonoidAlgebra.single y 1) μ := (canonicalDualPairing_apply _ _).symm
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  have hinner (k : _) :
      (∑ l ∈ (rb₂ k).index,
        ((P (MonoidAlgebra.single g 1) ((rb₂ k).right l) *
            P (MonoidAlgebra.single g⁻¹ 1) (rb.left k)) • (rb₂ k).left l).ofConv
          (MonoidAlgebra.single x 1)) =
        P (MonoidAlgebra.single g⁻¹ 1) (rb.left k) *
          P (MonoidAlgebra.single (x * g) 1) (rb.right k) := by
    have hmul (l : _) : ((P (MonoidAlgebra.single g 1) ((rb₂ k).right l) *
            P (MonoidAlgebra.single g⁻¹ 1) (rb.left k)) • (rb₂ k).left l).ofConv
          (MonoidAlgebra.single x 1) =
        P (MonoidAlgebra.single g⁻¹ 1) (rb.left k) *
          (P (MonoidAlgebra.single x 1) ((rb₂ k).left l) *
            P (MonoidAlgebra.single g 1) ((rb₂ k).right l)) := by
      rw [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, hP_eval]
      ring
    calc ∑ l ∈ (rb₂ k).index,
          ((P (MonoidAlgebra.single g 1) ((rb₂ k).right l) *
              P (MonoidAlgebra.single g⁻¹ 1) (rb.left k)) • (rb₂ k).left l).ofConv
            (MonoidAlgebra.single x 1)
        = P (MonoidAlgebra.single g⁻¹ 1) (rb.left k) *
            ∑ l ∈ (rb₂ k).index, P (MonoidAlgebra.single x 1) ((rb₂ k).left l) *
              P (MonoidAlgebra.single g 1) ((rb₂ k).right l) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ ↦ hmul l
      _ = P (MonoidAlgebra.single g⁻¹ 1) (rb.left k) *
            P (MonoidAlgebra.single (x * g) 1) (rb.right k) := by
            rw [← hP.pair_mul_left_eq_sum (MonoidAlgebra.single x 1) (MonoidAlgebra.single g 1)
              (rb₂ k), MonoidAlgebra.single_mul_single, one_mul]
  have hsum : (∑ k ∈ rb.index, ∑ l ∈ (rb₂ k).index,
        ((P (MonoidAlgebra.single g 1) ((rb₂ k).right l) *
            P (MonoidAlgebra.single g⁻¹ 1) (rb.left k)) • (rb₂ k).left l).ofConv
          (MonoidAlgebra.single x 1)) =
      P (MonoidAlgebra.single (g⁻¹ * x * g) 1) b := by
    calc _ = ∑ k ∈ rb.index, P (MonoidAlgebra.single g⁻¹ 1) (rb.left k) *
              P (MonoidAlgebra.single (x * g) 1) (rb.right k) :=
            Finset.sum_congr rfl fun k _ ↦ hinner k
      _ = P (MonoidAlgebra.single (g⁻¹ * x * g) 1) b := by
            rw [← hP.pair_mul_left_eq_sum (MonoidAlgebra.single g⁻¹ 1)
              (MonoidAlgebra.single (x * g) 1) rb, MonoidAlgebra.single_mul_single, one_mul,
              mul_assoc]
  have hstep : (∑ k ∈ rb.index,
      (∑ l ∈ (rb₂ k).index,
        (P (MonoidAlgebra.single g 1) ((rb₂ k).right l) *
            P (MonoidAlgebra.single g⁻¹ 1) (rb.left k)) • (rb₂ k).left l).ofConv
        (MonoidAlgebra.single x 1)) = P (MonoidAlgebra.single (g⁻¹ * x * g) 1) b := by
    simpa only [WithConv.ofConv_sum, LinearMap.sum_apply] using hsum
  rw [hstep, canonicalDualPairing_apply, dualBasisElem_ofConv_apply, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  have hconj : (g⁻¹ * x * g = h) ↔ (x = g * h * g⁻¹) :=
    ⟨fun h1 ↦ by rw [← h1]; simp [mul_assoc], fun h2 ↦ by rw [h2]; simp [mul_assoc]⟩
  by_cases h1 : g⁻¹ * x * g = h
  · rw [ite_eq_left h1, ite_eq_left (hconj.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hconj.mpr h1)]

private lemma swappedMul_mkD_one_dualBasisElem_mul_single {G : Type*} [Group G] [Finite G]
    (h g : G) :
    let P := canonicalDualPairing (MonoidAlgebra ℂ G)
    swappedMul P (mkD P 1 (dualBasisElem G h)) (mkD P (MonoidAlgebra.single g 1) 1) =
      mkD P (MonoidAlgebra.single g 1) (dualBasisElem G (g * h * g⁻¹)) := by
  intro P
  rw [MonoidAlgebra.one_def]
  have h0 := swappedMul_mkD_single_dualBasisElem_mul_single (1 : G) h g
  dsimp only at h0
  rwa [one_mul] at h0

/-- Discrepancy 1 counterexample (`main.tex` line 258 vs lines 259–260): on the genuine
non-degenerate finite Hopf $C^*$-algebra pairing `(MonoidAlgebra ℂ (Equiv.Perm (Fin 3)),
TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))), canonicalDualPairing _)`, the
swapped mutual-action formula `swappedMul P` disagrees with the true quantum double product from
lines 259–260 and fails associativity. -/
theorem errata_def3_1_swappedAction_discrepancy :
    let A := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))
    let P := canonicalDualPairing A
    ∃ x y z : QuantumDouble P,
      swappedMul P x y ≠ x * y ∧
      swappedMul P (swappedMul P x y) z ≠ swappedMul P x (swappedMul P y z) := by
  intro A P
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let g : Equiv.Perm (Fin 3) := σ * τ
  let x : QuantumDouble P := mkD P 1 (dualBasisElem (Equiv.Perm (Fin 3)) σ)
  let y : QuantumDouble P := mkD P (MonoidAlgebra.single g 1) 1
  let z : QuantumDouble P := mkD P (MonoidAlgebra.single τ 1) 1
  have h1 : swappedMul P x y ≠ x * y := by
    rw [swappedMul_mkD_one_dualBasisElem_mul_single, mkD_one_dualBasisElem_mul_mkD_single_one]
    intro h
    have hconj : g * σ * g⁻¹ ≠ g⁻¹ * σ * g := by decide
    have hdual : dualBasisElem (Equiv.Perm (Fin 3)) (g * σ * g⁻¹) =
        dualBasisElem (Equiv.Perm (Fin 3)) (g⁻¹ * σ * g) := by
      have hev := congrArg (fun w : QuantumDouble P ↦
        TensorProduct.lid ℂ (TauCeti.ConvolutionDual ℂ A)
          ((Coalgebra.counit (R := ℂ)).rTensor _ w.toTensor)) h
      rw [QuantumDouble.toTensor_mkD, QuantumDouble.toTensor_mkD, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul, one_smul] at hev
      exact hev
    exact hconj (dualBasisElem_eq_iff.mp hdual)
  have h2 : swappedMul P (swappedMul P x y) z ≠ swappedMul P x (swappedMul P y z) := by
    let hP : IsStarPairing P := inferInstance
    have hL : swappedMul P (swappedMul P x y) z =
        mkD P (MonoidAlgebra.single (g * τ) 1)
          (dualBasisElem (Equiv.Perm (Fin 3)) (τ * (g * σ * g⁻¹) * τ⁻¹)) := by
      rw [swappedMul_mkD_one_dualBasisElem_mul_single,
        swappedMul_mkD_single_dualBasisElem_mul_single]
    let r1 : Coalgebra.Repr ℂ (1 : TauCeti.ConvolutionDual ℂ A) Unit :=
      ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
    have hyz : swappedMul P y z = mkD P (MonoidAlgebra.single (g * τ) 1) 1 := by
      rw [swappedMul_mkD_eq_sum P (MonoidAlgebra.single g 1) (MonoidAlgebra.single τ 1) 1
        r1 (fun _ ↦ r1)]
      simp only [r1, Finset.sum_singleton, invAntipode_one, hP.leftActBA_one, hP.rightActBA_one,
        mul_one]
      rw [MonoidAlgebra.single_mul_single, one_mul]
    have hR : swappedMul P x (swappedMul P y z) =
        mkD P (MonoidAlgebra.single (g * τ) 1)
          (dualBasisElem (Equiv.Perm (Fin 3)) ((g * τ) * σ * (g * τ)⁻¹)) := by
      rw [hyz, swappedMul_mkD_one_dualBasisElem_mul_single]
    rw [hL, hR]
    intro h
    have hconj : τ * (g * σ * g⁻¹) * τ⁻¹ ≠ (g * τ) * σ * (g * τ)⁻¹ := by decide
    have hdual : dualBasisElem (Equiv.Perm (Fin 3)) (τ * (g * σ * g⁻¹) * τ⁻¹) =
        dualBasisElem (Equiv.Perm (Fin 3)) ((g * τ) * σ * (g * τ)⁻¹) := by
      have hev := congrArg (fun w : QuantumDouble P ↦
        TensorProduct.lid ℂ (TauCeti.ConvolutionDual ℂ A)
          ((Coalgebra.counit (R := ℂ)).rTensor _ w.toTensor)) h
      rw [QuantumDouble.toTensor_mkD, QuantumDouble.toTensor_mkD, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
        MonoidAlgebra.counit_single, Bialgebra.counit_one, one_smul, one_smul] at hev
      exact hev
    exact hconj (dualBasisElem_eq_iff.mp hdual)
  exact ⟨x, y, z, h1, h2⟩

end DiscrepancyOne

section DiscrepancyTwoB

private lemma errata_s3_counit_single {G : Type*} (z : G) :
    Coalgebra.counit (R := ℂ) (MonoidAlgebra.single z (1 : ℂ)) = 1 := by
  rw [MonoidAlgebra.counit_single, Bialgebra.counit_one]

private lemma errata_s3_pair_single {G : Type*} [DecidableEq G] (u v : G) :
    canonicalDualPairing (MonoidAlgebra ℂ G) (MonoidAlgebra.single u 1) (dualBasisElem G v) =
      if u = v then 1 else 0 := by
  rw [canonicalDualPairing_apply, dualBasisElem_ofConv_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

private lemma errata_s3_printed_g (u : Equiv.Perm (Fin 3)) :
    let A := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))
    let P := canonicalDualPairing A
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    printedAntipode P (mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) u)) =
      mkD P (MonoidAlgebra.single g⁻¹ 1)
        (dualBasisElem (Equiv.Perm (Fin 3)) (g⁻¹ * u⁻¹ * g)) := by
  intro A P g
  let ru : Coalgebra.Repr ℂ (dualBasisElem (Equiv.Perm (Fin 3)) u) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun w ↦ dualBasisElem _ w, fun w ↦ dualBasisElem _ (w⁻¹ * u),
      (comul_dualBasisElem u).symm⟩
  let ru2 (w : Equiv.Perm (Fin 3)) :
      Coalgebra.Repr ℂ (ru.right w) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun v ↦ dualBasisElem _ v, fun v ↦ dualBasisElem _ (v⁻¹ * (w⁻¹ * u)),
      by simpa only [ru] using (comul_dualBasisElem (w⁻¹ * u)).symm⟩
  have hS_g : HopfAlgebra.antipode ℂ (MonoidAlgebra.single g (1 : ℂ)) =
      MonoidAlgebra.single g⁻¹ 1 := by
    rw [MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
  have hS_dual (v : Equiv.Perm (Fin 3)) :
      HopfAlgebra.antipode ℂ (dualBasisElem (Equiv.Perm (Fin 3)) v) =
        dualBasisElem (Equiv.Perm (Fin 3)) v⁻¹ :=
    antipode_dualBasisElem v
  rw [printedAntipode_mkD_eq_sum P (reprSingle g) (fun _ ↦ reprSingle g) ru ru2]
  dsimp only [reprSingle, ru, ru2, P, A]
  simp only [Finset.sum_singleton, hS_g, hS_dual, errata_s3_pair_single]
  rw [Finset.sum_eq_single g]
  · rw [Finset.sum_eq_single (g⁻¹ * u * g)]
    · have h1' : g = ((g⁻¹ * u * g)⁻¹ * (g⁻¹ * u))⁻¹ := by group
      have h2' : (g⁻¹ * u * g)⁻¹ = g⁻¹ * u⁻¹ * g := by group
      rw [ite_eq_left h1', ite_eq_left rfl, mul_one, one_smul, h2']
    · intro v _ hv
      have hne : g ≠ (v⁻¹ * (g⁻¹ * u))⁻¹ := fun heq ↦ hv <| by
        have heq1 : v⁻¹ * (g⁻¹ * u) = g⁻¹ := inv_injective heq.symm
        have hv_eq : v⁻¹ = g⁻¹ * (g⁻¹ * u)⁻¹ := eq_mul_inv_of_mul_eq heq1
        calc v = (v⁻¹)⁻¹ := (inv_inv v).symm
          _ = (g⁻¹ * (g⁻¹ * u)⁻¹)⁻¹ := by rw [hv_eq]
          _ = g⁻¹ * u * g := by group
      rw [ite_eq_right hne, zero_mul, zero_smul]
    · intro h; exact absurd (Finset.mem_univ (g⁻¹ * u * g)) h
  · intro w _ hw
    rw [Finset.sum_eq_zero]
    intro v _
    rw [ite_eq_right (Ne.symm hw), mul_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ g) h

private lemma errata_s3_true_g (u : Equiv.Perm (Fin 3)) :
    let A := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))
    let P := canonicalDualPairing A
    let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    HopfAlgebra.antipode ℂ
        (mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) u)) =
      mkD P (MonoidAlgebra.single g⁻¹ 1)
        (dualBasisElem (Equiv.Perm (Fin 3)) (g * u⁻¹ * g⁻¹)) := by
  intro A P g
  rw [antipode_mkD_of_isKacAntipode P permFin3_dual_finiteHopfCStar_benchmark.2.2.1,
    MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, antipode_dualBasisElem,
    mkD_one_dualBasisElem_mul_mkD_single_one, inv_inv]

private noncomputable def errataPrintedWitness :
    QuantumDouble (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
  let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) 1) +
    mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))

private lemma errataPrintedWitness_counit :
    Coalgebra.counit (R := ℂ) errataPrintedWitness = 1 := by
  have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
  dsimp only [errataPrintedWitness]
  rw [map_add, counit_mkD, counit_mkD, errata_s3_counit_single, one_mul, one_mul,
    counit_dualBasisElem, counit_dualBasisElem, ite_eq_left rfl, ite_eq_right hne, add_zero]

private lemma errata_s3_printed_ne :
    printedAntipode (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
        errataPrintedWitness ≠
      HopfAlgebra.antipode ℂ errataPrintedWitness := by
  let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Equiv.Perm (Fin 3) := σ * Equiv.swap 1 2
  intro heq
  let Φ : QuantumDouble P →ₗ[ℂ] ℂ :=
    quantumDoubleFunctional P (Coalgebra.counit (R := ℂ))
      (P (MonoidAlgebra.single (g⁻¹ * σ⁻¹ * g) 1))
  have hΦ := congrArg Φ heq
  have hL_val : Φ (printedAntipode P errataPrintedWitness) = 1 := by
    have hp1 := errata_s3_printed_g 1
    have hp2 := errata_s3_printed_g σ
    have hne1 : g⁻¹ * σ⁻¹ * g ≠
        (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ * (1 : Equiv.Perm (Fin 3))⁻¹ *
          (Equiv.swap 0 1 * Equiv.swap 1 2) := by decide
    have heq2 : g⁻¹ * σ⁻¹ * g =
        (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ * σ⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) := rfl
    dsimp only [errataPrintedWitness, Φ]
    rw [map_add, map_add, hp1, hp2, quantumDoubleFunctional_mkD, quantumDoubleFunctional_mkD,
      errata_s3_counit_single, one_mul, one_mul]
    dsimp only [P]
    rw [errata_s3_pair_single, errata_s3_pair_single,
      ite_eq_right hne1, ite_eq_left heq2, zero_add]
  have hR_val : Φ (HopfAlgebra.antipode ℂ errataPrintedWitness) = 0 := by
    have ht1 := errata_s3_true_g 1
    have ht2 := errata_s3_true_g σ
    have hne1 : g⁻¹ * σ⁻¹ * g ≠
        (Equiv.swap 0 1 * Equiv.swap 1 2) * (1 : Equiv.Perm (Fin 3))⁻¹ *
          (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by decide
    have hne2 : g⁻¹ * σ⁻¹ * g ≠
        (Equiv.swap 0 1 * Equiv.swap 1 2) * σ⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by decide
    dsimp only [errataPrintedWitness, Φ]
    rw [map_add, map_add, ht1, ht2, quantumDoubleFunctional_mkD, quantumDoubleFunctional_mkD,
      errata_s3_counit_single, one_mul, one_mul]
    dsimp only [P]
    rw [errata_s3_pair_single, errata_s3_pair_single,
      ite_eq_right hne1, ite_eq_right hne2, add_zero]
  rw [hL_val, hR_val] at hΦ
  exact one_ne_zero hΦ

private lemma errata_s3_printed_conv_comul :
    let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    LinearMap.mul' ℂ (QuantumDouble P)
        ((printedAntipode P).rTensor (QuantumDouble P)
          (Coalgebra.comul (R := ℂ) errataPrintedWitness)) ≠
      Coalgebra.counit (R := ℂ) errataPrintedWitness • (1 : QuantumDouble P) := by
  intro P heq
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Equiv.Perm (Fin 3) := σ * Equiv.swap 1 2
  let Φσ : QuantumDouble P →ₗ[ℂ] ℂ :=
    quantumDoubleFunctional P (Coalgebra.counit (R := ℂ)) (P (MonoidAlgebra.single σ 1))
  let x₁ : QuantumDouble P :=
    mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) 1)
  let x₂ : QuantumDouble P :=
    mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) σ)
  let r_b1 : Coalgebra.Repr ℂ (dualBasisElem (Equiv.Perm (Fin 3)) 1) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun u ↦ dualBasisElem _ u, fun u ↦ dualBasisElem _ (u⁻¹ * 1),
      (comul_dualBasisElem 1).symm⟩
  let r_bσ : Coalgebra.Repr ℂ (dualBasisElem (Equiv.Perm (Fin 3)) σ) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun u ↦ dualBasisElem _ u, fun u ↦ dualBasisElem _ (u⁻¹ * σ),
      (comul_dualBasisElem σ).symm⟩
  have hev := congrArg Φσ heq
  have hx1 : Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P) (Coalgebra.comul (R := ℂ) x₁))) = 0 := by
    rw [show x₁ = mkD P (MonoidAlgebra.single g 1) (dualBasisElem _ 1) from rfl,
      comul_mkD_eq_sum P (reprSingle g) r_b1]
    simp only [reprSingle, r_b1, Finset.sum_singleton, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply]
    rw [Finset.sum_eq_zero]
    intro i _
    rw [errata_s3_printed_g, mkD_single_dualBasisElem_mul]
    split_ifs with hcond
    · have hne : σ ≠ i := fun hi ↦ by
        have hf : g⁻¹ * (g⁻¹ * (i⁻¹ * 1)⁻¹ * g) * g ≠ i := by subst hi; decide
        exact hf hcond
      dsimp only [Φσ]
      rw [quantumDoubleFunctional_mkD, inv_mul_cancel, errata_s3_counit_single, one_mul]
      dsimp only [P]
      rw [errata_s3_pair_single, ite_eq_right hne]
    · exact map_zero Φσ
  have hx2 : Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P) (Coalgebra.comul (R := ℂ) x₂))) = 0 := by
    rw [show x₂ = mkD P (MonoidAlgebra.single g 1) (dualBasisElem _ σ) from rfl,
      comul_mkD_eq_sum P (reprSingle g) r_bσ]
    simp only [reprSingle, r_bσ, Finset.sum_singleton, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply]
    rw [Finset.sum_eq_zero]
    intro i _
    rw [errata_s3_printed_g, mkD_single_dualBasisElem_mul]
    have hne : g⁻¹ * (g⁻¹ * (i⁻¹ * σ)⁻¹ * g) * g ≠ i := by revert i; decide
    rw [ite_eq_right hne, map_zero]
  have hL : Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P)
        (Coalgebra.comul (R := ℂ) errataPrintedWitness))) = 0 := by
    change Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P) (Coalgebra.comul (R := ℂ) (x₁ + x₂)))) = 0
    rw [map_add (Coalgebra.comul (R := ℂ)), LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, hx1, hx2, add_zero]
  have hR : Φσ (Coalgebra.counit (R := ℂ) errataPrintedWitness • (1 : QuantumDouble P)) = 1 := by
    rw [errataPrintedWitness_counit, one_smul, QuantumDouble.one_def]
    dsimp only [Φσ]
    rw [quantumDoubleFunctional_mkD, Bialgebra.counit_one, one_mul,
      (inferInstance : IsStarPairing P).pair_one_right, errata_s3_counit_single]
  rw [hL, hR] at hev
  exact zero_ne_one hev

private lemma errata_s3_printed_conv_unflip :
    let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    LinearMap.mul' ℂ (QuantumDouble P)
        ((printedAntipode P).rTensor (QuantumDouble P) (unflippedComul P errataPrintedWitness)) ≠
      Coalgebra.counit (R := ℂ) errataPrintedWitness • (1 : QuantumDouble P) := by
  intro P heq
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Equiv.Perm (Fin 3) := σ * Equiv.swap 1 2
  let Φσ : QuantumDouble P →ₗ[ℂ] ℂ :=
    quantumDoubleFunctional P (Coalgebra.counit (R := ℂ)) (P (MonoidAlgebra.single σ 1))
  let x₁ : QuantumDouble P :=
    mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) 1)
  let x₂ : QuantumDouble P :=
    mkD P (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) σ)
  let r_b1 : Coalgebra.Repr ℂ (dualBasisElem (Equiv.Perm (Fin 3)) 1) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun u ↦ dualBasisElem _ u, fun u ↦ dualBasisElem _ (u⁻¹ * 1),
      (comul_dualBasisElem 1).symm⟩
  let r_bσ : Coalgebra.Repr ℂ (dualBasisElem (Equiv.Perm (Fin 3)) σ) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun u ↦ dualBasisElem _ u, fun u ↦ dualBasisElem _ (u⁻¹ * σ),
      (comul_dualBasisElem σ).symm⟩
  have hev := congrArg Φσ heq
  have hx1 : Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P) (unflippedComul P x₁))) = 0 := by
    rw [show x₁ = mkD P (MonoidAlgebra.single g 1) (dualBasisElem _ 1) from rfl,
      unflippedComul_mkD_eq_sum P (reprSingle g) r_b1]
    simp only [reprSingle, r_b1, Finset.sum_singleton, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply]
    rw [Finset.sum_eq_zero]
    intro i _
    rw [errata_s3_printed_g, mkD_single_dualBasisElem_mul]
    split_ifs with hcond
    · have hne : σ ≠ i⁻¹ * 1 := fun hi ↦ by
        have hi' : i = σ := by
          have hi1 : i⁻¹ = σ := by simpa only [mul_one] using hi.symm
          rw [← inv_inv i, hi1]; decide
        have hf : g⁻¹ * (g⁻¹ * i⁻¹ * g) * g ≠ i⁻¹ * 1 := by subst hi'; decide
        exact hf hcond
      dsimp only [Φσ]
      rw [quantumDoubleFunctional_mkD, inv_mul_cancel, errata_s3_counit_single, one_mul]
      dsimp only [P]
      rw [errata_s3_pair_single, ite_eq_right hne]
    · exact map_zero Φσ
  have hx2 : Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P) (unflippedComul P x₂))) = 0 := by
    rw [show x₂ = mkD P (MonoidAlgebra.single g 1) (dualBasisElem _ σ) from rfl,
      unflippedComul_mkD_eq_sum P (reprSingle g) r_bσ]
    simp only [reprSingle, r_bσ, Finset.sum_singleton, map_sum, LinearMap.rTensor_tmul,
      LinearMap.mul'_apply]
    rw [Finset.sum_eq_zero]
    intro i _
    rw [errata_s3_printed_g, mkD_single_dualBasisElem_mul]
    have hne : g⁻¹ * (g⁻¹ * i⁻¹ * g) * g ≠ i⁻¹ * σ := by revert i; decide
    rw [ite_eq_right hne, map_zero]
  have hL : Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P)
        (unflippedComul P errataPrintedWitness))) = 0 := by
    change Φσ (LinearMap.mul' ℂ (QuantumDouble P)
      ((printedAntipode P).rTensor (QuantumDouble P) (unflippedComul P (x₁ + x₂)))) = 0
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, hx1, hx2,
      add_zero]
  have hR : Φσ (Coalgebra.counit (R := ℂ) errataPrintedWitness • (1 : QuantumDouble P)) = 1 := by
    rw [errataPrintedWitness_counit, one_smul, QuantumDouble.one_def]
    dsimp only [Φσ]
    rw [quantumDoubleFunctional_mkD, Bialgebra.counit_one, one_mul,
      (inferInstance : IsStarPairing P).pair_one_right, errata_s3_counit_single]
  rw [hL, hR] at hev
  exact zero_ne_one hev

/-- Discrepancy 2(b) counterexample (`main.tex` lines 382–385, Theorem 3.6): on the genuine
non-degenerate finite Hopf $C^*$-algebra pairing `(MonoidAlgebra ℂ (Equiv.Perm (Fin 3)),
TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))), canonicalDualPairing _)`, the
printed antipode formula `printedAntipode P` disagrees with the true antipode `HopfAlgebra.antipode
ℂ` (`(1, S_B b)(S_A a, 1)`) and fails the antipode convolution axiom under both `Coalgebra.comul`
and `unflippedComul P`. -/
theorem errata_thm3_6_printedAntipode_discrepancy :
    let A := MonoidAlgebra ℂ (Equiv.Perm (Fin 3))
    let P := canonicalDualPairing A
    ∃ x : QuantumDouble P,
      printedAntipode P x ≠ HopfAlgebra.antipode ℂ x ∧
      LinearMap.mul' ℂ (QuantumDouble P)
          ((printedAntipode P).rTensor (QuantumDouble P) (Coalgebra.comul (R := ℂ) x)) ≠
        Coalgebra.counit (R := ℂ) x • (1 : QuantumDouble P) ∧
      LinearMap.mul' ℂ (QuantumDouble P)
          ((printedAntipode P).rTensor (QuantumDouble P) (unflippedComul P x)) ≠
        Coalgebra.counit (R := ℂ) x • (1 : QuantumDouble P) := by
  intro A P
  exact ⟨errataPrintedWitness, errata_s3_printed_ne, errata_s3_printed_conv_comul,
    errata_s3_printed_conv_unflip⟩

end DiscrepancyTwoB

end Papers.arxiv_0908_1046

end
