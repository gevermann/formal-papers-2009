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

import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# Complex Hopf $*$-Algebras, Finite Hopf $C^*$-Algebras, and Convolution-Dual $C^*$-Structure

Formalization of Section 1 and the convolution-dual finite Hopf $C^*$-algebra construction for
Example 3.10 of Ming Liu, Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum Double of
Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`), establishing:

1. Unital $*$-algebra homomorphism packaging of comultiplication and counit
   (`Papers.arxiv_0908_1046.comulStarAlgHom`, `Papers.arxiv_0908_1046.counitStarAlgHom`) and
   the bidirectional characterization of complex Hopf $*$-algebras
   (`Papers.arxiv_0908_1046.hopfStarAlgebra_axioms`, `Papers.arxiv_0908_1046.ofStarAxioms`,
   `Papers.arxiv_0908_1046.exists_hopfAlgebra_starCoalgebra_iff`).
2. Involutive antipode ($S^2 = \mathrm{id}$,
   `Papers.arxiv_0908_1046.antipode_comp_antipode_eq_id`,
   `Papers.arxiv_0908_1046.antipode_sq_apply`) and existence and uniqueness of Van Daele's
   faithful invariant Haar state (`Papers.arxiv_0908_1046.existsUnique_haarState_and_invariance`,
   `Papers.arxiv_0908_1046.eq_finiteHaarState_of_invariance`) on any finite Hopf $C^*$-algebra.
3. Transparent finite-dimensional GNS $C^*$-algebra construction
   (`Papers.arxiv_0908_1046.gnsCStarAlgebra`, `Papers.arxiv_0908_1046.norm_gnsCStarAlgebra`),
   scoped Hopf $*$-algebra and $C^*$-algebra structures on `TauCeti.ConvolutionDual ℂ H` and
   `MonoidAlgebra ℂ G`, and concrete non-commutative / non-cocommutative benchmarks on
   `Equiv.Perm (Fin 3)`.

## Main declarations

* `Papers.arxiv_0908_1046.comulStarAlgHom`, `Papers.arxiv_0908_1046.counitStarAlgHom`,
  `Papers.arxiv_0908_1046.hopfStarAlgebra_axioms`, `Papers.arxiv_0908_1046.ofStarAxioms`,
  `Papers.arxiv_0908_1046.exists_hopfAlgebra_starCoalgebra_iff`.
* `Papers.arxiv_0908_1046.antipode_comp_antipode_eq_id`,
  `Papers.arxiv_0908_1046.antipode_sq_apply`, `Papers.arxiv_0908_1046.antipode_star_eq`,
  `Papers.arxiv_0908_1046.finiteHaarState_comp_antipode`,
  `Papers.arxiv_0908_1046.existsUnique_haarState_and_invariance`,
  `Papers.arxiv_0908_1046.eq_finiteHaarState_of_invariance`.
* `Papers.arxiv_0908_1046.gnsCStarAlgebra`, `Papers.arxiv_0908_1046.norm_gnsCStarAlgebra`,
  `Papers.arxiv_0908_1046.instStarRingConvolutionDual`,
  `Papers.arxiv_0908_1046.instStarCoalgebraConvolutionDual`,
  `Papers.arxiv_0908_1046.dualHaarState`,
  `Papers.arxiv_0908_1046.instCStarAlgebraConvolutionDual`,
  `Papers.arxiv_0908_1046.instCStarAlgebraMonoidAlgebra`,
  `Papers.arxiv_0908_1046.permFin3_finiteHopfCStar_benchmark`,
  `Papers.arxiv_0908_1046.permFin3_dual_finiteHopfCStar_benchmark`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0908.1046v1`):

* Section 1, Definition 1.1 (lines 85–99): `Papers.arxiv_0908_1046.comulStarAlgHom`,
  `Papers.arxiv_0908_1046.comulStarAlgHom_toAlgHom`,
  `Papers.arxiv_0908_1046.comulStarAlgHom_apply`,
  `Papers.arxiv_0908_1046.counitStarAlgHom`,
  `Papers.arxiv_0908_1046.counitStarAlgHom_toAlgHom`,
  `Papers.arxiv_0908_1046.counitStarAlgHom_apply`,
  `Papers.arxiv_0908_1046.hopfStarAlgebra_axioms`,
  `Papers.arxiv_0908_1046.ofStarAxioms`,
  `Papers.arxiv_0908_1046.exists_hopfAlgebra_starCoalgebra_iff`.
* Section 1, Finite Hopf $C^*$-Algebras (lines 101–107):
  `Papers.arxiv_0908_1046.antipode_comp_antipode_eq_id`,
  `Papers.arxiv_0908_1046.antipode_sq_apply`,
  `Papers.arxiv_0908_1046.antipode_star_eq`,
  `Papers.arxiv_0908_1046.finiteHaarState_comp_antipode`,
  `Papers.arxiv_0908_1046.existsUnique_haarState_and_invariance`,
  `Papers.arxiv_0908_1046.eq_finiteHaarState_of_invariance`.
* Section 3, Example 3.10 (lines 484–491):
  `Papers.arxiv_0908_1046.gnsCStarAlgebra`, `Papers.arxiv_0908_1046.norm_gnsCStarAlgebra`,
  `Papers.arxiv_0908_1046.instStarConvolutionDual`,
  `Papers.arxiv_0908_1046.instStarRingConvolutionDual`,
  `Papers.arxiv_0908_1046.instStarCoalgebraConvolutionDual`,
  `Papers.arxiv_0908_1046.dualHaarState`,
  `Papers.arxiv_0908_1046.dualHaarState_isHaarState`,
  `Papers.arxiv_0908_1046.instCStarAlgebraConvolutionDual`,
  `Papers.arxiv_0908_1046.instCStarAlgebraMonoidAlgebra`,
  `Papers.arxiv_0908_1046.permFin3_finiteHopfCStar_benchmark`,
  `Papers.arxiv_0908_1046.permFin3_dual_finiteHopfCStar_benchmark`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_0908_1046

open scoped ComplexOrder TensorProduct Coalgebra MonoidAlgebra

/-! ### 1. Complex Hopf $*$-Algebras -/

section HopfStarAlgebraAxioms

variable (A : Type*) [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [TauCeti.StarCoalgebra ℂ A]

/-- Comultiplication of a complex Hopf $*$-algebra packaged as a unital $*$-algebra homomorphism
`A →⋆ₐ[ℂ] A ⊗[ℂ] A`. -/
def comulStarAlgHom : A →⋆ₐ[ℂ] A ⊗[ℂ] A where
  __ := Bialgebra.comulAlgHom ℂ A
  map_star' := TauCeti.StarCoalgebra.comul_star

/-- Underlying algebra homomorphism of `comulStarAlgHom A` agrees with
`Bialgebra.comulAlgHom ℂ A`. -/
theorem comulStarAlgHom_toAlgHom :
    (comulStarAlgHom A).toAlgHom = Bialgebra.comulAlgHom ℂ A := by
  rfl

/-- Pointwise evaluation of `comulStarAlgHom A` agrees with `Coalgebra.comul`. -/
@[simp, grind =]
theorem comulStarAlgHom_apply (a : A) :
    comulStarAlgHom A a = Coalgebra.comul (R := ℂ) a := by
  rfl

/-- Counit of a complex Hopf $*$-algebra packaged as a unital $*$-algebra homomorphism
`A →⋆ₐ[ℂ] ℂ`. -/
def counitStarAlgHom : A →⋆ₐ[ℂ] ℂ where
  __ := Bialgebra.counitAlgHom ℂ A
  map_star' := TauCeti.StarCoalgebra.counit_star

/-- Underlying algebra homomorphism of `counitStarAlgHom A` agrees with
`Bialgebra.counitAlgHom ℂ A`. -/
theorem counitStarAlgHom_toAlgHom :
    (counitStarAlgHom A).toAlgHom = Bialgebra.counitAlgHom ℂ A := by
  rfl

/-- Pointwise evaluation of `counitStarAlgHom A` agrees with `Coalgebra.counit`. -/
@[simp, grind =]
theorem counitStarAlgHom_apply (a : A) :
    counitStarAlgHom A a = Coalgebra.counit (R := ℂ) a := by
  rfl

/-- Every complex Hopf $*$-algebra satisfies all defining Hopf $*$-algebra identities:
unital $*$-homomorphism comultiplication and counit, coassociativity, left and right counit laws,
anti-multiplicativity of the antipode, the star-antipode law `star (S (star (S a))) = a`, and the
left and right antipode convolution identities. -/
theorem hopfStarAlgebra_axioms :
    (Coalgebra.comul (R := ℂ) (A := A) 1 = 1 ∧
      (∀ a b : A, Coalgebra.comul (R := ℂ) (a * b) =
        Coalgebra.comul (R := ℂ) a * Coalgebra.comul (R := ℂ) b) ∧
      (∀ a : A, Coalgebra.comul (R := ℂ) (star a) = star (Coalgebra.comul (R := ℂ) a))) ∧
    ((TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ
        (Coalgebra.comul (R := ℂ) (A := A)).rTensor A ∘ₗ Coalgebra.comul (R := ℂ) (A := A) =
      (Coalgebra.comul (R := ℂ) (A := A)).lTensor A ∘ₗ Coalgebra.comul (R := ℂ) (A := A)) ∧
    (Coalgebra.counit (R := ℂ) (A := A) 1 = 1 ∧
      (∀ a b : A, Coalgebra.counit (R := ℂ) (a * b) =
        Coalgebra.counit (R := ℂ) a * Coalgebra.counit (R := ℂ) b) ∧
      (∀ a : A, Coalgebra.counit (R := ℂ) (star a) = star (Coalgebra.counit (R := ℂ) a))) ∧
    ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) (A := A)).rTensor A ∘ₗ Coalgebra.comul (R := ℂ) (A := A) =
      LinearMap.id ∧
     (TensorProduct.rid ℂ A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := ℂ) (A := A)).lTensor A ∘ₗ Coalgebra.comul (R := ℂ) (A := A) =
      LinearMap.id) ∧
    (∀ a b : A, HopfAlgebra.antipode ℂ (a * b) =
      HopfAlgebra.antipode ℂ b * HopfAlgebra.antipode ℂ a) ∧
    (∀ a : A, star (HopfAlgebra.antipode ℂ (star (HopfAlgebra.antipode ℂ a))) = a) ∧
    ((∀ a : A, LinearMap.mul' ℂ A ((HopfAlgebra.antipode ℂ).rTensor A
        (Coalgebra.comul (R := ℂ) a)) = Coalgebra.counit (R := ℂ) a • (1 : A)) ∧
     (∀ a : A, LinearMap.mul' ℂ A ((HopfAlgebra.antipode ℂ).lTensor A
        (Coalgebra.comul (R := ℂ) a)) = Coalgebra.counit (R := ℂ) a • (1 : A))) := by
  refine ⟨⟨map_one (comulStarAlgHom A), fun a b ↦ map_mul (comulStarAlgHom A) a b,
      fun a ↦ map_star (comulStarAlgHom A) a⟩,
    Coalgebra.coassoc,
    ⟨map_one (counitStarAlgHom A), fun a b ↦ map_mul (counitStarAlgHom A) a b,
      fun a ↦ map_star (counitStarAlgHom A) a⟩,
    ⟨LinearMap.ext fun a ↦ by simp, LinearMap.ext fun a ↦ by simp⟩,
    fun a b ↦ HopfAlgebra.antipode_mul_antidistrib a b,
    fun a ↦ TauCeti.HopfAlgebra.star_antipode_star_antipode a,
    ⟨fun a ↦ by simp [Algebra.algebraMap_eq_smul_one],
      fun a ↦ by simp [Algebra.algebraMap_eq_smul_one]⟩⟩

end HopfStarAlgebraAxioms

section StarAxiomsEquiv

/-- Construct a `HopfAlgebra ℂ A` structure on a complex unital $*$-algebra `A` from unital
$*$-algebra homomorphisms `Δ : A →⋆ₐ[ℂ] A ⊗[ℂ] A` and `ε : A →⋆ₐ[ℂ] ℂ` together with a linear
antipode `S : A →ₗ[ℂ] A` satisfying coassociativity, left and right counit laws, and left and
right antipode convolution laws. -/
@[expose, instance_reducible]
noncomputable def ofStarAxioms
    {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (Δ : A →⋆ₐ[ℂ] A ⊗[ℂ] A) (ε : A →⋆ₐ[ℂ] ℂ) (S : A →ₗ[ℂ] A)
    (hcoassoc : (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ Δ.toLinearMap.rTensor A ∘ₗ
        Δ.toLinearMap = Δ.toLinearMap.lTensor A ∘ₗ Δ.toLinearMap)
    (hlcounit : (TensorProduct.lid ℂ A).toLinearMap ∘ₗ ε.toLinearMap.rTensor A ∘ₗ
        Δ.toLinearMap = LinearMap.id)
    (hrcounit : (TensorProduct.rid ℂ A).toLinearMap ∘ₗ ε.toLinearMap.lTensor A ∘ₗ
        Δ.toLinearMap = LinearMap.id)
    (hmulS : ∀ a : A, LinearMap.mul' ℂ A (S.rTensor A (Δ a)) = ε a • (1 : A))
    (hSmul : ∀ a : A, LinearMap.mul' ℂ A (S.lTensor A (Δ a)) = ε a • (1 : A)) :
    HopfAlgebra ℂ A :=
  let instC : Coalgebra ℂ A :=
    { comul := Δ.toLinearMap
      counit := ε.toLinearMap
      coassoc := hcoassoc
      rTensor_counit_comp_comul := by
        ext a
        have h := congrArg (TensorProduct.lid ℂ A).symm (LinearMap.congr_fun hlcounit a)
        simpa using h
      lTensor_counit_comp_comul := by
        ext a
        have h := congrArg (TensorProduct.rid ℂ A).symm (LinearMap.congr_fun hrcounit a)
        simpa using h }
  let instB : Bialgebra ℂ A :=
    @Bialgebra.mk' ℂ A _ _ _ instC (map_one ε) (fun {a b} ↦ map_mul ε a b)
      (map_one Δ) (fun {a b} ↦ map_mul Δ a b)
  @HopfAlgebra.ofConvInverse ℂ A _ _ instB S
    (WithConv.ext <| LinearMap.ext fun a ↦ by
      change LinearMap.mul' ℂ A
        (TensorProduct.map S LinearMap.id (Δ a)) = algebraMap ℂ A (ε a)
      rw [← LinearMap.rTensor_def, hmulS a, Algebra.algebraMap_eq_smul_one])
    (WithConv.ext <| LinearMap.ext fun a ↦ by
      change LinearMap.mul' ℂ A
        (TensorProduct.map LinearMap.id S (Δ a)) = algebraMap ℂ A (ε a)
      rw [← LinearMap.lTensor_def, hSmul a, Algebra.algebraMap_eq_smul_one])

/-- On a unital complex $*$-algebra `A`, linear maps `(Δ, ε, S)` endow `A` with a
`HopfAlgebra ℂ A` and `TauCeti.StarCoalgebra ℂ A` structure extending the ambient `Algebra ℂ A`
instance if and only if they satisfy the complex Hopf $*$-algebra axioms. -/
theorem exists_hopfAlgebra_starCoalgebra_iff
    {A : Type*} [Ring A] [instA : Algebra ℂ A] [StarRing A] [instSM : StarModule ℂ A]
    (Δ : A →ₗ[ℂ] A ⊗[ℂ] A) (ε : A →ₗ[ℂ] ℂ) (S : A →ₗ[ℂ] A) :
    (∃ (hH : HopfAlgebra ℂ A) (hAlg : hH.toAlgebra = instA),
        @TauCeti.StarCoalgebra ℂ A _ _ _ _ hH.toAlgebra.toModule
          (cast (congrArg (fun (alg : Algebra ℂ A) ↦
            @StarModule ℂ A _ _ alg.toSMul) hAlg.symm) instSM) hH.toCoalgebraStruct ∧
        HEq (⇑(@Coalgebra.comul ℂ A _ _ _ hH.toCoalgebraStruct)) (⇑Δ) ∧
        (∀ a : A, @Coalgebra.counit ℂ A _ _ _ hH.toCoalgebraStruct a = ε a) ∧
        (∀ a : A, @HopfAlgebra.antipode ℂ A _ _ hH.toHopfAlgebraStruct a = S a)) ↔
      ((Δ 1 = 1 ∧ (∀ a b : A, Δ (a * b) = Δ a * Δ b) ∧ (∀ a : A, Δ (star a) = star (Δ a))) ∧
       ((TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ Δ.rTensor A ∘ₗ Δ = Δ.lTensor A ∘ₗ Δ) ∧
       (ε 1 = 1 ∧ (∀ a b : A, ε (a * b) = ε a * ε b) ∧ (∀ a : A, ε (star a) = star (ε a))) ∧
       ((TensorProduct.lid ℂ A).toLinearMap ∘ₗ ε.rTensor A ∘ₗ Δ = LinearMap.id ∧
        (TensorProduct.rid ℂ A).toLinearMap ∘ₗ ε.lTensor A ∘ₗ Δ = LinearMap.id) ∧
       (∀ a b : A, S (a * b) = S b * S a) ∧
       (∀ a : A, star (S (star (S a))) = a) ∧
       ((∀ a : A, LinearMap.mul' ℂ A (S.rTensor A (Δ a)) = ε a • (1 : A)) ∧
        (∀ a : A, LinearMap.mul' ℂ A (S.lTensor A (Δ a)) = ε a • (1 : A)))) := by
  constructor
  · rintro ⟨hH, hAlg, hStar, hΔ, hε, hS⟩
    subst instA
    have hΔ' : @Coalgebra.comul ℂ A _ _ _ hH.toCoalgebraStruct = Δ :=
      DFunLike.coe_injective (eq_of_heq hΔ)
    have hε' : @Coalgebra.counit ℂ A _ _ _ hH.toCoalgebraStruct = ε := LinearMap.ext hε
    have hS' : @HopfAlgebra.antipode ℂ A _ _ hH.toHopfAlgebraStruct = S := LinearMap.ext hS
    rw [← hΔ', ← hε', ← hS']
    exact @hopfStarAlgebra_axioms A _ _ hH _ hStar
  · rintro ⟨⟨hΔ1, hΔmul, hΔstar⟩, hcoassoc, ⟨hε1, hεmul, hεstar⟩, ⟨hlcounit, hrcounit⟩,
      -, -, ⟨hmulS, hSmul⟩⟩
    let Δs : A →⋆ₐ[ℂ] A ⊗[ℂ] A :=
      { AlgHom.ofLinearMap Δ hΔ1 hΔmul with map_star' := hΔstar }
    let εs : A →⋆ₐ[ℂ] ℂ :=
      { AlgHom.ofLinearMap ε hε1 hεmul with map_star' := hεstar }
    let hH : HopfAlgebra ℂ A :=
      ofStarAxioms Δs εs S hcoassoc hlcounit hrcounit hmulS hSmul
    exact ⟨hH, rfl, @TauCeti.StarCoalgebra.mk ℂ A _ _ _ _ _ _ hH.toCoalgebraStruct hΔstar,
      HEq.rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

end StarAxiomsEquiv

/-! ### 2. Finite Hopf $C^*$-Algebras: Involutive Antipode and Van Daele's Haar State -/

section FiniteHopfCStarProperties

variable (A : Type*) [NormedRing A] [StarRing A] [CompleteSpace A] [CStarRing A]
  [HopfAlgebra ℂ A] [StarModule ℂ A] [IsBoundedSMul ℂ A] [TauCeti.StarCoalgebra ℂ A]
  [FiniteDimensional ℂ A]

/-- In any finite Hopf $C^*$-algebra `A`, the square of the antipode is the identity linear map
(`S ∘ₗ S = id`). -/
theorem antipode_comp_antipode_eq_id :
    (HopfAlgebra.antipode ℂ : A →ₗ[ℂ] A) ∘ₗ HopfAlgebra.antipode ℂ = LinearMap.id := by
  ext a
  exact HopfAlgebra.antipode_antipode_of_finiteHopfCStar a

variable {A}

/-- Pointwise involutivity `S (S a) = a` of the antipode in any finite Hopf $C^*$-algebra `A`. -/
theorem antipode_sq_apply (a : A) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ a) = a :=
  HopfAlgebra.antipode_antipode_of_finiteHopfCStar a

/-- In any finite Hopf $C^*$-algebra `A`, the antipode commutes with the $*$-involution:
`S (star a) = star (S a)`. -/
theorem antipode_star_eq (a : A) :
    HopfAlgebra.antipode ℂ (star a) = star (HopfAlgebra.antipode ℂ a) :=
  HopfAlgebra.antipode_star_of_finiteHopfCStar a

variable (A)

/-- Linear-map form of antipode invariance `φ ∘ₗ S = φ` for Van Daele's Haar state
`HopfAlgebra.finiteHaarState A` on a finite Hopf $C^*$-algebra `A`. -/
theorem finiteHaarState_comp_antipode :
    (HopfAlgebra.finiteHaarState A).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ =
      (HopfAlgebra.finiteHaarState A).toLinearMap := by
  ext a
  exact HopfAlgebra.finiteHaarState_antipode a

variable {A}

/-- Any positive $*$-functional `φ` on a finite Hopf $C^*$-algebra `A` normalized by `φ 1 = 1`
and satisfying right slice invariance coincides with `HopfAlgebra.finiteHaarState A`. -/
theorem eq_finiteHaarState_of_invariance
    (φ : TauCeti.StarPositiveFunctional A) (h1 : φ 1 = 1)
    (hinv : ∀ a : A,
      TensorProduct.lid ℂ A (φ.toLinearMap.rTensor A (Coalgebra.comul (R := ℂ) a)) =
        φ a • (1 : A)) :
    φ = HopfAlgebra.finiteHaarState A := by
  have hhaar : φ.IsHaarState :=
    TauCeti.StarPositiveFunctional.isHaarState_of_isRightInvariantIntegral h1
      (LinearMap.isRightInvariantIntegral_iff.mpr hinv)
  exact hhaar.eq (HopfAlgebra.finiteHaarState_isHaarState A)

variable (A)

/-- Existence and uniqueness of Van Daele's Haar state `φ` on any finite Hopf $C^*$-algebra `A`:
there is a unique `φ : TauCeti.StarPositiveFunctional A` (`φ = HopfAlgebra.finiteHaarState A`)
satisfying normalization `φ 1 = 1`, GNS faithfulness `φ.nullSubmodule = ⊥`, antipode invariance
`∀ a, φ (S a) = φ a`, and two-sided slice invariance
`(φ ⊗ id) (Δ a) = (id ⊗ φ) (Δ a) = φ a • 1`. -/
theorem existsUnique_haarState_and_invariance :
    ∃! φ : TauCeti.StarPositiveFunctional A,
      φ 1 = 1 ∧
      φ.nullSubmodule = ⊥ ∧
      (∀ a : A, φ (HopfAlgebra.antipode ℂ a) = φ a) ∧
      ∀ a : A,
        TensorProduct.lid ℂ A (φ.toLinearMap.rTensor A (Coalgebra.comul (R := ℂ) a)) =
          φ a • (1 : A) ∧
        TensorProduct.rid ℂ A (φ.toLinearMap.lTensor A (Coalgebra.comul (R := ℂ) a)) =
          φ a • (1 : A) := by
  refine ⟨HopfAlgebra.finiteHaarState A,
    ⟨HopfAlgebra.finiteHaarState_one,
     HopfAlgebra.nullSubmodule_finiteHaarState,
     fun a ↦ HopfAlgebra.finiteHaarState_antipode a,
     fun a ↦ ⟨HopfAlgebra.finiteHaarState_rTensor_comul a,
       HopfAlgebra.finiteHaarState_lTensor_comul a⟩⟩, ?_⟩
  rintro φ ⟨h1, -, -, hinv⟩
  exact eq_finiteHaarState_of_invariance φ h1 fun a ↦ (hinv a).1

end FiniteHopfCStarProperties

/-! ### 3. Finite-Dimensional GNS $C^*$-Algebra and Scoped `ConvolutionDual` $C^*$-Structure -/

section GNSCStarAlgebra

/-- Transparent finite-dimensional GNS $C^*$-algebra constructor on a complex $*$-algebra `A`
equipped with a faithful positive functional `φ`, preserving the ambient `Ring`, `Algebra ℂ`,
`StarRing`, and `StarModule ℂ` instances definitionally. -/
@[expose, instance_reducible]
noncomputable def gnsCStarAlgebra {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [FiniteDimensional ℂ A] (φ : TauCeti.StarPositiveFunctional A)
    (hφ : φ.nullSubmodule = ⊥) : CStarAlgebra A :=
  let π := φ.boundedRepresentation fun a ↦ (φ.leftMul a).continuous_of_finiteDimensional
  let _ := NormedRing.induced A (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) π
    (φ.boundedRepresentation_injective_of_nullSubmodule_eq_bot _ hφ)
  let _ := NormedAlgebra.induced ℂ A (φ.HilbertGNS →L[ℂ] φ.HilbertGNS) π
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  have hnorm (a : A) : ‖π a‖ * ‖π a‖ ≤ ‖π (star a * a)‖ := by
    rw [map_mul, StarHomClass.map_star]
    exact @CStarRing.norm_mul_self_le (φ.HilbertGNS →L[ℂ] φ.HilbertGNS)
      inferInstance inferInstance inferInstance (π a)
  { norm_mul_self_le := hnorm }

/-- Under `gnsCStarAlgebra φ hφ`, the $C^*$-norm of `a : A` equals the operator norm of the
bounded GNS left-multiplication operator `φ.boundedRepresentation _ a`. -/
theorem norm_gnsCStarAlgebra {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [FiniteDimensional ℂ A] (φ : TauCeti.StarPositiveFunctional A)
    (hφ : φ.nullSubmodule = ⊥) (a : A) :
    let _ := gnsCStarAlgebra φ hφ
    ‖a‖ = ‖φ.boundedRepresentation
      (fun b ↦ (φ.leftMul b).continuous_of_finiteDimensional) a‖ := by
  rfl

/-- Quadratic-form bound characterization of the $C^*$-norm induced by `gnsCStarAlgebra φ hφ` on
a finite-dimensional complex $*$-algebra `A`. -/
theorem norm_gnsCStarAlgebra_le_iff {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    [StarModule ℂ A] [FiniteDimensional ℂ A] (φ : TauCeti.StarPositiveFunctional A)
    (hφ : φ.nullSubmodule = ⊥) (a : A) {R : ℝ} (hR : 0 ≤ R) :
    let _ := gnsCStarAlgebra φ hφ
    ‖a‖ ≤ R ↔ ∀ b : A, φ (star b * star a * a * b) ≤ (R : ℂ) ^ 2 * φ (star b * b) := by
  change ‖φ.boundedRepresentation
      (fun b ↦ (φ.leftMul b).continuous_of_finiteDimensional) a‖ ≤ R ↔ _
  rw [φ.boundedRepresentation_apply, φ.norm_hilbertLeftMul]
  exact φ.norm_leftMulCLM_le_iff (φ.leftMul a).continuous_of_finiteDimensional hR

end GNSCStarAlgebra

section ConvolutionDualStarStructure

variable {H : Type*} [Ring H] [StarRing H] [HopfAlgebra ℂ H] [StarModule ℂ H]

/-- Scoped Hopf $*$-algebra involution on `TauCeti.ConvolutionDual ℂ H`, defined by
`(star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))`. -/
@[expose, instance_reducible]
noncomputable def instStarConvolutionDual : Star (TauCeti.ConvolutionDual ℂ H) where
  star μ := WithConv.toConv
    { toFun a := star (μ.ofConv (star (HopfAlgebra.antipode ℂ a)))
      map_add' a b := by simp
      map_smul' c a := by simp }

attribute [scoped instance] instStarConvolutionDual

/-- Pointwise evaluation of the scoped Hopf $*$-involution on `TauCeti.ConvolutionDual ℂ H`. -/
@[simp, grind =]
theorem star_convolutionDual_ofConv_apply (μ : TauCeti.ConvolutionDual ℂ H) (a : H) :
    (star μ).ofConv a = star (μ.ofConv (star (HopfAlgebra.antipode ℂ a))) := by
  rfl

/-- Scoped `StarModule ℂ` structure on `TauCeti.ConvolutionDual ℂ H` for the Hopf $*$-algebra
dual involution. -/
scoped instance instStarModuleConvolutionDual : StarModule ℂ (TauCeti.ConvolutionDual ℂ H) where
  star_smul c μ := by
    apply WithConv.ofConv_injective
    ext a
    simp

variable [TauCeti.StarCoalgebra ℂ H]

/-- Scoped `InvolutiveStar` structure on `TauCeti.ConvolutionDual ℂ H` when `H` is a complex Hopf
$*$-algebra. -/
@[expose, instance_reducible]
noncomputable def instInvolutiveStarConvolutionDual :
    InvolutiveStar (TauCeti.ConvolutionDual ℂ H) where
  star_involutive μ := by
    apply WithConv.ofConv_injective
    ext a
    simp [TauCeti.HopfAlgebra.star_antipode_star_antipode]

attribute [scoped instance] instInvolutiveStarConvolutionDual

/-- Scoped `StarAddMonoid` structure on `TauCeti.ConvolutionDual ℂ H` when `H` is a complex Hopf
$*$-algebra. -/
@[expose, instance_reducible]
noncomputable def instStarAddMonoidConvolutionDual :
    StarAddMonoid (TauCeti.ConvolutionDual ℂ H) where
  star_add μ ν := by
    apply WithConv.ofConv_injective
    ext a
    simp

attribute [scoped instance] instStarAddMonoidConvolutionDual

/-- Scoped `StarRing` structure on `TauCeti.ConvolutionDual ℂ H` when `H` is a complex Hopf
$*$-algebra. -/
@[expose, instance_reducible]
noncomputable def instStarRingConvolutionDual :
    StarRing (TauCeti.ConvolutionDual ℂ H) where
  star_add μ ν := by
    apply WithConv.ofConv_injective
    ext a
    simp
  star_mul μ ν := by
    classical
    apply WithConv.ofConv_injective
    ext a
    let r := ℛ ℂ a
    have hrS : Coalgebra.comul (R := ℂ) (star (HopfAlgebra.antipode ℂ a)) =
        ∑ i ∈ r.index, star (HopfAlgebra.antipode ℂ (r.right i)) ⊗ₜ[ℂ]
          star (HopfAlgebra.antipode ℂ (r.left i)) := by
      rw [TauCeti.StarCoalgebra.comul_star,
        TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← r.eq, map_sum, map_sum, star_sum]
      simp
    let r' : Coalgebra.Repr ℂ (star (HopfAlgebra.antipode ℂ a)) _ :=
      ⟨r.index, fun i ↦ star (HopfAlgebra.antipode ℂ (r.right i)),
        fun i ↦ star (HopfAlgebra.antipode ℂ (r.left i)), hrS.symm⟩
    rw [star_convolutionDual_ofConv_apply, r'.convMul_apply, star_sum, r.convMul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [r', mul_comm]

attribute [scoped instance] instStarRingConvolutionDual

/-- Scoped `TauCeti.StarCoalgebra ℂ` structure on `TauCeti.ConvolutionDual ℂ H` for a
finite-dimensional complex Hopf $*$-algebra `H`. -/
scoped instance instStarCoalgebraConvolutionDual [FiniteDimensional ℂ H] :
    TauCeti.StarCoalgebra ℂ (TauCeti.ConvolutionDual ℂ H) where
  comul_star μ := by
    apply (TauCeti.ConvolutionDual.dualDistribEquiv ℂ H).injective
    apply TensorProduct.ext'
    intro x y
    rw [TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, star_convolutionDual_ofConv_apply,
      HopfAlgebra.antipode_mul_antidistrib, star_mul,
      ← TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply]
    generalize Coalgebra.comul (R := ℂ) μ = w
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => simp [map_add, hu, hv]
    | tmul φ ψ => simp

end ConvolutionDualStarStructure

section ConvolutionDualCStar

variable (H : Type*) [NormedRing H] [StarRing H] [CompleteSpace H] [CStarRing H]
  [HopfAlgebra ℂ H] [StarModule ℂ H] [IsBoundedSMul ℂ H] [TauCeti.StarCoalgebra ℂ H]
  [FiniteDimensional ℂ H]

/-- Canonical Haar state on the convolution dual `TauCeti.ConvolutionDual ℂ H` of a finite Hopf
$C^*$-algebra `H`, defined by evaluating functionals at the normalized two-sided integral
projection `HopfAlgebra.cstarIntegralProj H`. -/
noncomputable def dualHaarState :
    TauCeti.StarPositiveFunctional (TauCeti.ConvolutionDual ℂ H) where
  toLinearMap := LinearMap.applyₗ (HopfAlgebra.cstarIntegralProj H) ∘ₗ
    (WithConv.linearEquiv ℂ (Module.Dual ℂ H)).toLinearMap
  square_nonneg μ := by
    classical
    let φ := HopfAlgebra.finiteHaarState H
    let e₀ := HopfAlgebra.cstarIntegralProj H
    let Φ : H →ₗ[ℂ] Module.Dual ℂ H :=
      { toFun := fun a ↦ φ.toLinearMap.comp (LinearMap.mulRight ℂ a)
        map_add' := fun a b ↦ by ext x; simp [mul_add]
        map_smul' := fun c a ↦ by ext x; simp }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have h0 := LinearMap.congr_fun ha (star a)
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
        LinearMap.mulRight_apply, TauCeti.StarPositiveFunctional.toLinearMap_apply,
        LinearMap.zero_apply] at h0
      exact (φ.apply_star_mul_self_eq_zero_iff_of_nullSubmodule_eq_bot
        (HopfAlgebra.nullSubmodule_finiteHaarState (A := H)) a).mp h0
    have hΦ_surj : Function.Surjective Φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hΦ_inj
    obtain ⟨a, ha⟩ := hΦ_surj μ.ofConv
    have hμ_eq (x : H) : μ.ofConv x = φ (x * a) := by
      have hx := LinearMap.congr_fun ha x
      simpa [Φ] using hx.symm
    have hstar_μ_eq (x : H) : (star μ).ofConv x = φ (star a * HopfAlgebra.antipode ℂ x) := by
      rw [star_convolutionDual_ofConv_apply, hμ_eq, ← φ.map_star, star_mul, star_star]
    let r := ℛ ℂ e₀
    let ra := ℛ ℂ a
    have hstrong :=
      (HopfAlgebra.finiteHaarState_isHaarState H).isLeftInvariantIntegral.strong_invariance ra r
    have hLHS : ∑ i ∈ ra.index, φ (e₀ * ra.right i) • ra.left i = φ e₀ • a := by
      have hc0 := congrArg (TensorProduct.rid ℂ H) (Coalgebra.sum_tmul_counit_eq ra)
      rw [map_sum] at hc0
      have hc : ∑ i ∈ ra.index, Coalgebra.counit (R := ℂ) (ra.right i) • ra.left i = a := by
        simpa using hc0
      calc ∑ i ∈ ra.index, φ (e₀ * ra.right i) • ra.left i
          = ∑ i ∈ ra.index, (φ e₀ * Coalgebra.counit (R := ℂ) (ra.right i)) • ra.left i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [HopfAlgebra.cstarIntegralProj_mul, map_smul, smul_eq_mul, mul_comm]
        _ = φ e₀ • ∑ i ∈ ra.index, Coalgebra.counit (R := ℂ) (ra.right i) • ra.left i := by
              simp_rw [← smul_smul, Finset.smul_sum]
        _ = φ e₀ • a := by rw [hc]
    have hsum_eq : ∑ j ∈ r.index, φ (r.right j * a) • HopfAlgebra.antipode ℂ (r.left j) =
        φ e₀ • a := by
      simpa [φ, hLHS] using hstrong.symm
    have hval : (star μ * μ).ofConv e₀ = φ e₀ * φ (star a * a) := by
      calc (star μ * μ).ofConv e₀
          = ∑ j ∈ r.index, φ (star a * HopfAlgebra.antipode ℂ (r.left j)) * φ (r.right j * a) := by
              rw [r.convMul_apply]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hstar_μ_eq, hμ_eq]
        _ = φ (star a * ∑ j ∈ r.index, φ (r.right j * a) • HopfAlgebra.antipode ℂ (r.left j)) := by
              simp_rw [Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
        _ = φ e₀ * φ (star a * a) := by
              rw [hsum_eq, mul_smul_comm, map_smul, smul_eq_mul]
    change 0 ≤ (star μ * μ).ofConv e₀
    rw [hval]
    have he₀_pos : 0 ≤ φ e₀ := by
      have hsq : φ (star e₀ * e₀) = φ e₀ := by simp [e₀]
      rw [← hsq]
      exact φ.square_nonneg e₀
    exact mul_nonneg he₀_pos (φ.square_nonneg a)

variable {H}

/-- Underlying linear map of `dualHaarState H`. -/
theorem dualHaarState_def :
    (dualHaarState H).toLinearMap =
      LinearMap.applyₗ (HopfAlgebra.cstarIntegralProj H) ∘ₗ
        (WithConv.linearEquiv ℂ (Module.Dual ℂ H)).toLinearMap := by
  rfl

/-- Pointwise evaluation of `dualHaarState H` at `μ : TauCeti.ConvolutionDual ℂ H`. -/
@[simp, grind =]
theorem dualHaarState_apply (μ : TauCeti.ConvolutionDual ℂ H) :
    dualHaarState H μ = μ.ofConv (HopfAlgebra.cstarIntegralProj H) := by
  rfl

variable (H)

/-- `dualHaarState H` is a Woronowicz Haar state on `TauCeti.ConvolutionDual ℂ H`. -/
theorem dualHaarState_isHaarState : (dualHaarState H).IsHaarState := by
  refine TauCeti.StarPositiveFunctional.isHaarState_of_isRightInvariantIntegral ?_ ?_
  · rw [dualHaarState_apply, LinearMap.ofConv_one_eq_counit, HopfAlgebra.counit_cstarIntegralProj]
  · rw [LinearMap.isRightInvariantIntegral_iff]
    intro μ
    apply WithConv.ofConv_injective
    ext x
    have hw (w : TauCeti.ConvolutionDual ℂ H ⊗[ℂ] TauCeti.ConvolutionDual ℂ H) :
        (TensorProduct.lid ℂ (TauCeti.ConvolutionDual ℂ H)
            ((dualHaarState H).toLinearMap.rTensor (TauCeti.ConvolutionDual ℂ H) w)).ofConv x =
          TauCeti.ConvolutionDual.dualDistribEquiv ℂ H w
            (HopfAlgebra.cstarIntegralProj H ⊗ₜ[ℂ] x) := by
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => simp [map_add, hu, hv]
      | tmul φ ψ => simp
    rw [hw, TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, HopfAlgebra.cstarIntegralProj_mul,
      map_smul, smul_eq_mul, WithConv.ofConv_smul, LinearMap.smul_apply,
      LinearMap.ofConv_one_eq_counit, TauCeti.StarPositiveFunctional.toLinearMap_apply,
      dualHaarState_apply, smul_eq_mul, mul_comm]

/-- Faithfulness of `dualHaarState H`: its GNS null submodule is `⊥`. -/
theorem nullSubmodule_dualHaarState : (dualHaarState H).nullSubmodule = ⊥ :=
  (dualHaarState H).nullSubmodule_eq_bot_of_isRightInvariantIntegral
    (dualHaarState_isHaarState H).isRightInvariantIntegral
    (dualHaarState_isHaarState H).toLinearMap_ne_zero

/-- Scoped finite-dimensional GNS $C^*$-algebra structure on `TauCeti.ConvolutionDual ℂ H`
induced by `dualHaarState H`. -/
@[expose, instance_reducible]
noncomputable def instCStarAlgebraConvolutionDual :
    CStarAlgebra (TauCeti.ConvolutionDual ℂ H) :=
  gnsCStarAlgebra (dualHaarState H) (nullSubmodule_dualHaarState H)

attribute [scoped instance] instCStarAlgebraConvolutionDual

end ConvolutionDualCStar

/-! ### 4. Finite Group Hopf $C^*$-Algebras and Non-Commutative / Non-Cocommutative Benchmarks -/

section MonoidAlgebraAndBenchmarks

/-- Scoped `FiniteDimensional ℂ` instance on `MonoidAlgebra ℂ G` for any finite type `G`. -/
scoped instance instFiniteDimensionalMonoidAlgebra (G : Type*) [Finite G] :
    FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
  Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)

/-- Scoped finite-dimensional GNS $C^*$-algebra structure on the complex group Hopf $*$-algebra
`MonoidAlgebra ℂ G` of a finite group `G`, induced by `MonoidAlgebra.haarState G`. -/
@[expose, instance_reducible]
noncomputable def instCStarAlgebraMonoidAlgebra (G : Type*) [Group G] [Finite G] :
    CStarAlgebra (MonoidAlgebra ℂ G) :=
  gnsCStarAlgebra (MonoidAlgebra.haarState G) <|
    (MonoidAlgebra.haarState G).nullSubmodule_eq_bot_of_isRightInvariantIntegral
      (MonoidAlgebra.isHaarState_haarState G).isRightInvariantIntegral
      (MonoidAlgebra.isHaarState_haarState G).toLinearMap_ne_zero

attribute [scoped instance] instCStarAlgebraMonoidAlgebra

/-- Concrete non-commutative finite Hopf $C^*$-algebra witness on
`MonoidAlgebra ℂ (Equiv.Perm (Fin 3))`: it is nontrivial, finite-dimensional, of Kac type
(`S² = id`), non-commutative, and its Van Daele Haar state coincides with
`MonoidAlgebra.haarState (Equiv.Perm (Fin 3))`. -/
theorem permFin3_finiteHopfCStar_benchmark :
    Nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
    FiniteDimensional ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
    HopfAlgebra.IsKacAntipode ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ∧
    (∃ a b : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)), a * b ≠ b * a) ∧
    HopfAlgebra.finiteHaarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) =
      MonoidAlgebra.haarState (Equiv.Perm (Fin 3)) := by
  refine ⟨inferInstance, inferInstance, HopfAlgebra.isKacAntipode_of_finiteHopfCStar _, ?_, ?_⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    refine ⟨MonoidAlgebra.single σ 1, MonoidAlgebra.single τ 1, fun h ↦ ?_⟩
    have hcoeff := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ x.coeff (σ * τ)) h
    have hne : σ * τ ≠ τ * σ := by decide
    simp [MonoidAlgebra.single_mul_single, hne] at hcoeff
  · exact (HopfAlgebra.finiteHaarState_isHaarState _).eq
      (MonoidAlgebra.isHaarState_haarState (Equiv.Perm (Fin 3)))

/-- Concrete non-cocommutative finite Hopf $C^*$-algebra witness on
`TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))`: it is nontrivial,
finite-dimensional, of Kac type (`S² = id`), non-cocommutative, and its Van Daele Haar state
coincides with `dualHaarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))`. -/
theorem permFin3_dual_finiteHopfCStar_benchmark :
    Nontrivial (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    FiniteDimensional ℂ (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    HopfAlgebra.IsKacAntipode ℂ
      (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
    (∃ μ : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))),
      Coalgebra.comul (R := ℂ) μ ≠
        TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ) μ)) ∧
    HopfAlgebra.finiteHaarState
        (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) =
      dualHaarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := by
  refine ⟨inferInstance, inferInstance, HopfAlgebra.isKacAntipode_of_finiteHopfCStar _, ?_, ?_⟩
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let e := MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℂ
    let μ : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
      WithConv.toConv (e.coord (σ * τ))
    refine ⟨μ, fun h ↦ ?_⟩
    have hev := congrArg (fun w ↦
      TauCeti.ConvolutionDual.dualDistribEquiv ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) w
        (MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] MonoidAlgebra.single τ 1)) h
    rw [TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply] at hev
    have h1 : ∀ z, TauCeti.ConvolutionDual.dualDistribEquiv ℂ
        (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) (TensorProduct.comm ℂ _ _ z)
        (MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] MonoidAlgebra.single τ 1) =
        TauCeti.ConvolutionDual.dualDistribEquiv ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) z
          (MonoidAlgebra.single τ 1 ⊗ₜ[ℂ] MonoidAlgebra.single σ 1) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => simp [map_add, hu, hv]
      | tmul φ ψ => simp [mul_comm]
    have hcomm : TauCeti.ConvolutionDual.dualDistribEquiv ℂ
        (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
        (TensorProduct.comm ℂ _ _ (Coalgebra.comul (R := ℂ) μ))
        (MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] MonoidAlgebra.single τ 1) =
        μ.ofConv (MonoidAlgebra.single τ 1 * MonoidAlgebra.single σ 1) := by
      rw [h1]
      exact TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply ℂ
        (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) μ
        (MonoidAlgebra.single τ 1) (MonoidAlgebra.single σ 1)
    have hne : σ * τ ≠ τ * σ := by decide
    rw [hcomm, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul] at hev
    change (e.coord (σ * τ)) (MonoidAlgebra.single (σ * τ) 1) =
      (e.coord (σ * τ)) (MonoidAlgebra.single (τ * σ) 1) at hev
    rw [← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply, e.coord_apply, e.coord_apply,
      e.repr_self, e.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hev
    exact one_ne_zero hev
  · exact (HopfAlgebra.finiteHaarState_isHaarState
        (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).eq
      (dualHaarState_isHaarState (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))

end MonoidAlgebraAndBenchmarks

end Papers.arxiv_0908_1046

end
