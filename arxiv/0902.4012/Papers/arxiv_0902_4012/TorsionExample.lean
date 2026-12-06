module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Chirvasitu, "When is the diagonal functor Frobenius?", arXiv:0902.4012 (v2),
https://arxiv.org/abs/0902.4012v2. Original paper copyright (c) 2009 Alexandru Chirvasitu, licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.CategoryTheory.Adjunction.FrobeniusShapes

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Nakayama

/-!
# Torsion Modules over Discrete Valuation Rings

This module formalizes the full subcategory `Papers.arxiv_0902_4012.TorsionModuleCat R` of
torsion `R`-modules inside `ModuleCat.{u} R` over an integral domain `R`, and its specialization to
a discrete valuation ring `R` from Section 3 of Alexandru Chirvasitu, *When is the diagonal functor
Frobenius?* (`arXiv:0902.4012v2`).

Over any integral domain `R`, the full subcategory `TorsionModuleCat R` is coreflective in
`ModuleCat.{u} R`, with right adjoint `TorsionModuleCat.torsionSubmoduleFunctor R` taking each
`R`-module `M` to its torsion submodule `Submodule.torsion R M`. Consequently, `TorsionModuleCat R`
is complete, cocomplete, and abelian: colimits (in particular direct sums) of torsion modules are
preserved and created by the inclusion `TorsionModuleCat.incl R`, while limits (in particular
products) are computed by applying `torsionSubmoduleFunctor R` to limits in `ModuleCat.{u} R`.
Moreover, every finitely generated torsion `R`-module is `u`-coproduct-small in
`TorsionModuleCat R`, and every `u`-coproduct-small projective object of `TorsionModuleCat R` is
finitely generated over `R`.

When `R` is a discrete valuation ring, the quotient `R ⧸ Ideal.span {ϖ}` by an irreducible
uniformizer `ϖ` furnishes a non-zero `u`-coproduct-small object of `TorsionModuleCat R`, so a
discrete category `Discrete J` (`J : Type u`) is Frobenius in `TorsionModuleCat R` if and only if
`J` is finite. On the other hand, every `u`-coproduct-small projective object of
`TorsionModuleCat R` is zero, which rules out any categorical equivalence
`TorsionModuleCat R ≌ ModuleCat.{u} S` with a module category over a ring `S`. Concrete non-vacuity
specializations are provided for `PowerSeries ℚ`.

## Main declarations

* `Papers.arxiv_0902_4012.torsionModuleProperty`, `Papers.arxiv_0902_4012.TorsionModuleCat`:
  object property and full subcategory of torsion `R`-modules in `ModuleCat.{u} R`.
* `Papers.arxiv_0902_4012.TorsionModuleCat.incl`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.torsionSubmoduleFunctor`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.inclAdj`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.unitIso`: coreflective inclusion of torsion modules and
  its right adjoint taking torsion submodules.
* `Papers.arxiv_0902_4012.TorsionModuleCat.instHasColimits`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instPreservesColimitsOfSizeIncl`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.limitCone`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.isLimitLimitCone`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instHasLimits`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.limitIsoTorsionSubmoduleLimit`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.piIsoTorsionSubmodulePi`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instAbelian`: cocompleteness, colimit preservation of
  `incl R`, completeness with explicit torsion-submodule limit/product formulas, and abelian
  structure on `TorsionModuleCat R`.
* `Papers.arxiv_0902_4012.TorsionModuleCat.instIsCoproductSmallOfFinite`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.finite_of_projective_of_isCoproductSmall`:
  `u`-coproduct smallness of finitely generated torsion modules and finite generation of
  `u`-coproduct-small projective torsion modules.
* `Papers.arxiv_0902_4012.TorsionModuleCat.exists_not_isZero_and_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.isFrobeniusCategory_discrete_iff_finite`: existence of
  non-zero `u`-coproduct-small torsion modules over a DVR and characterization of discrete Frobenius
  shapes.
* `Papers.arxiv_0902_4012.TorsionModuleCat.isZero_of_projective_of_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.not_exists_projective_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.isEmpty_equivalence_moduleCat`: vanishing of
  `u`-coproduct-small projectives in `TorsionModuleCat R` over a DVR and non-equivalence to any
  `ModuleCat.{u} S`.
* `TorsionModuleCat.exists_not_isZero_and_isCoproductSmall_powerSeries_rat`,
  `TorsionModuleCat.not_isFrobeniusCategory_powerSeries_rat_discrete_nat`,
  `TorsionModuleCat.isEmpty_equivalence_powerSeries_rat_moduleCat` (in `Papers.arxiv_0902_4012`):
  concrete DVR non-vacuity benchmarks on `PowerSeries ℚ`.

## Source correspondence

* Remark 3.4 (TeX label `re:smobj`, `main.tex:939-944`) —
  `Papers.arxiv_0902_4012.TorsionModuleCat.isFrobeniusCategory_discrete_iff_finite`.
* Example 3.5 (TeX label `ex:1`, `main.tex:947-950`) —
  `Papers.arxiv_0902_4012.torsionModuleProperty`,
  `Papers.arxiv_0902_4012.TorsionModuleCat`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.incl`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.torsionSubmoduleFunctor`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.inclAdj`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instHasColimits`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instPreservesColimitsOfSizeIncl`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instHasLimits`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.piIsoTorsionSubmodulePi`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instAbelian`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.instIsCoproductSmallOfFinite`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.exists_not_isZero_and_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.finite_of_projective_of_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.isZero_of_projective_of_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.not_exists_projective_isCoproductSmall`,
  `Papers.arxiv_0902_4012.TorsionModuleCat.isEmpty_equivalence_moduleCat`.
* Remark 3.6 (TeX label `re:genex`, `main.tex:954-957`) — prose-only remark in the source paper
  noting without proof that the torsion-module counterexample extends to Noetherian local integral
  domains that are not fields.
-/

public section

namespace Papers.arxiv_0902_4012

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits ZeroObject
open scoped nonZeroDivisors

universe w w' u

/-! ### 1. The Coreflective Abelian Category of Torsion Modules -/

/-- Object property on `ModuleCat.{u} R` selecting torsion `R`-modules over a commutative ring
`R`. -/
@[expose] def torsionModuleProperty (R : Type u) [CommRing R] :
    ObjectProperty (ModuleCat.{u} R) := fun M ↦ Module.IsTorsion R M

/-- Definitional equation for `Papers.arxiv_0902_4012.torsionModuleProperty`. -/
theorem torsionModuleProperty_def (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    torsionModuleProperty R M = Module.IsTorsion R M := rfl

@[simp, grind =]
theorem torsionModuleProperty_iff (R : Type u) [CommRing R] (M : ModuleCat.{u} R) :
    torsionModuleProperty R M ↔ Module.IsTorsion R M := Iff.rfl

/-- Example 3.5 (TeX label `ex:1`, `main.tex:947-950`): the full subcategory of `ModuleCat.{u} R`
consisting of torsion `R`-modules over a commutative ring `R`. -/
abbrev TorsionModuleCat (R : Type u) [CommRing R] : Type (u + 1) :=
  (torsionModuleProperty R).FullSubcategory

namespace TorsionModuleCat

section CommRing

variable (R : Type u) [CommRing R]

/-- The full and faithful inclusion functor from `TorsionModuleCat R` into `ModuleCat.{u} R`. -/
@[expose, implicit_reducible]
def incl : TorsionModuleCat R ⥤ ModuleCat.{u} R := (torsionModuleProperty R).ι

/-- Definitional equation for `Papers.arxiv_0902_4012.TorsionModuleCat.incl`. -/
theorem incl_def : incl R = (torsionModuleProperty R).ι := rfl

@[simp, grind =]
theorem incl_obj (X : TorsionModuleCat R) : (incl R).obj X = X.obj := rfl

@[simp, grind =]
theorem incl_map {X Y : TorsionModuleCat R} (f : X ⟶ Y) : (incl R).map f = f.hom := rfl

/-- `TorsionModuleCat.incl R` is a full functor. -/
instance instFullIncl : (incl R).Full := (torsionModuleProperty R).full_ι

/-- `TorsionModuleCat.incl R` is a faithful functor. -/
instance instFaithfulIncl : (incl R).Faithful := (torsionModuleProperty R).faithful_ι

/-- `TorsionModuleCat.incl R` is an additive functor. -/
instance instAdditiveIncl : (incl R).Additive where

/-- Functor sending every `R`-module `M : ModuleCat.{u} R` to its torsion submodule
`ModuleCat.of R ↥(Submodule.torsion R M)` in `TorsionModuleCat R`. -/
@[expose] def torsionSubmoduleFunctor : ModuleCat.{u} R ⥤ TorsionModuleCat R where
  obj M := ⟨ModuleCat.of R ↥(Submodule.torsion R M), Submodule.torsion_isTorsion⟩
  map {M N} f := ObjectProperty.homMk <| ModuleCat.ofHom <|
    LinearMap.codRestrict (Submodule.torsion R N) (f.hom.comp (Submodule.torsion R M).subtype)
      fun x ↦ by
        obtain ⟨a, ha⟩ := x.2
        refine ⟨a, ?_⟩
        rw [LinearMap.comp_apply, Submodule.coe_subtype, Submonoid.smul_def, ← map_smul,
          ← Submonoid.smul_def, ha, map_zero]
  map_id _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
  map_comp _ _ := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

@[simp, grind =]
theorem torsionSubmoduleFunctor_obj_obj (M : ModuleCat.{u} R) :
    ((torsionSubmoduleFunctor R).obj M).obj = ModuleCat.of R ↥(Submodule.torsion R M) :=
  rfl

/-- Action of `TorsionModuleCat.torsionSubmoduleFunctor R` on underlying elements. -/
theorem torsionSubmoduleFunctor_map_coe {M N : ModuleCat.{u} R} (f : M ⟶ N)
    (x : Submodule.torsion R M) :
    (((torsionSubmoduleFunctor R).map f).hom.hom x).1 = f.hom x.1 :=
  rfl

/-- Coreflective adjunction `incl R ⊣ torsionSubmoduleFunctor R` between torsion `R`-modules and all
`R`-modules. -/
@[expose] def inclAdj : incl R ⊣ torsionSubmoduleFunctor R :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ ObjectProperty.homMk <| ModuleCat.ofHom <|
            LinearMap.codRestrict (Submodule.torsion R X.obj) LinearMap.id fun x ↦ @X.property x
          naturality := fun _ _ _ ↦
            ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)) }
      counit :=
        { app := fun M ↦ ModuleCat.ofHom (Submodule.torsion R M).subtype
          naturality := fun _ _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }
      left_triangle := NatTrans.ext <| funext fun _ ↦
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
      right_triangle := NatTrans.ext <| funext fun _ ↦ ObjectProperty.hom_ext _ <|
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) }

/-- Evaluation of the unit of `TorsionModuleCat.inclAdj R` on underlying elements. -/
theorem inclAdj_unit_app_coe (X : TorsionModuleCat R) (x : X.obj) :
    (((inclAdj R).unit.app X).hom.hom x).1 = x :=
  rfl

/-- Evaluation of the counit of `TorsionModuleCat.inclAdj R` on underlying elements. -/
theorem inclAdj_counit_app_apply (M : ModuleCat.{u} R) (x : Submodule.torsion R M) :
    ((inclAdj R).counit.app M).hom x = x.1 :=
  rfl

/-- The unit of `inclAdj R` is a natural isomorphism `𝟭 (TorsionModuleCat R) ≅ incl R ⋙
torsionSubmoduleFunctor R`, witnessing that `TorsionModuleCat R` is coreflective in
`ModuleCat.{u} R`. -/
@[expose] def unitIso : 𝟭 (TorsionModuleCat R) ≅ incl R ⋙ torsionSubmoduleFunctor R :=
  NatIso.ofComponents
    (fun X ↦
      { hom := (inclAdj R).unit.app X
        inv := ObjectProperty.homMk (ModuleCat.ofHom (Submodule.torsion R X.obj).subtype)
        hom_inv_id := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
        inv_hom_id := ObjectProperty.hom_ext _ <|
          ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl) })
    fun f ↦ (inclAdj R).unit.naturality f

@[simp, grind =]
theorem unitIso_hom : (unitIso R).hom = (inclAdj R).unit :=
  rfl

/-- The zero `R`-module is a torsion `R`-module. -/
instance instContainsZeroTorsionModuleProperty : (torsionModuleProperty R).ContainsZero where
  exists_zero :=
    ⟨ModuleCat.of R PUnit.{u + 1},
      ModuleCat.isZero_of_subsingleton (ModuleCat.of R PUnit.{u + 1}),
      fun x ↦ ⟨1, Subsingleton.elim ((1 : R⁰) • x) 0⟩⟩

/-- Subobjects of torsion `R`-modules in `ModuleCat.{u} R` are torsion `R`-modules. -/
instance instIsClosedUnderSubobjectsTorsionModuleProperty :
    (torsionModuleProperty R).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY x := by
    have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp inferInstance
    obtain ⟨a, ha⟩ := @hY (f.hom x)
    refine ⟨a, hf ?_⟩
    rw [Submonoid.smul_def, map_smul, ← Submonoid.smul_def, ha, map_zero]

/-- Quotients of torsion `R`-modules in `ModuleCat.{u} R` are torsion `R`-modules. -/
instance instIsClosedUnderQuotientsTorsionModuleProperty :
    (torsionModuleProperty R).IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ hX y := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance y
    obtain ⟨a, ha⟩ := @hX x
    refine ⟨a, ?_⟩
    rw [Submonoid.smul_def, ← map_smul, ← Submonoid.smul_def, ha, map_zero]

/-- Binary products of torsion `R`-modules in `ModuleCat.{u} R` are torsion `R`-modules. -/
instance instIsClosedUnderBinaryProductsTorsionModuleProperty :
    (torsionModuleProperty R).IsClosedUnderBinaryProducts :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' fun _ ⟨F, hF⟩ ↦ by
    intro z
    have hL : Module.IsTorsion R (F.obj ⟨WalkingPair.left⟩) := hF ⟨WalkingPair.left⟩
    have hR : Module.IsTorsion R (F.obj ⟨WalkingPair.right⟩) := hF ⟨WalkingPair.right⟩
    obtain ⟨a, ha⟩ := @hL ((limit.π F ⟨WalkingPair.left⟩).hom z)
    obtain ⟨b, hb⟩ := @hR ((limit.π F ⟨WalkingPair.right⟩).hom z)
    refine ⟨a * b, ?_⟩
    let g : ModuleCat.of R R ⟶ limit F :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R ↥(limit F) ((a * b) • z))
    have hg : g = 0 := by
      apply limit.hom_ext
      rintro ⟨_ | _⟩
      · apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp only [g, zero_comp, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply]
        rw [mul_comm, mul_smul, Submonoid.smul_def, map_smul, ← Submonoid.smul_def,
          Submonoid.smul_def a, map_smul, ← Submonoid.smul_def, ha, smul_zero]
      · apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        simp only [g, zero_comp, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
          ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply]
        rw [mul_smul, Submonoid.smul_def, map_smul, ← Submonoid.smul_def,
          Submonoid.smul_def b, map_smul, ← Submonoid.smul_def, hb, smul_zero]
    have hg1 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hg) (1 : R)
    simpa only [g, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul,
      ModuleCat.hom_zero, LinearMap.zero_apply] using hg1

/-- Finite products of torsion `R`-modules in `ModuleCat.{u} R` are torsion `R`-modules. -/
instance instIsClosedUnderFiniteProductsTorsionModuleProperty :
    (torsionModuleProperty R).IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The full subcategory `TorsionModuleCat R` of torsion `R`-modules is an abelian category. -/
noncomputable instance instAbelian : Abelian (TorsionModuleCat R) :=
  inferInstanceAs (Abelian (torsionModuleProperty R).FullSubcategory)

/-- The inclusion `TorsionModuleCat.incl R` preserves colimits of all sizes, since it is left
adjoint to `torsionSubmoduleFunctor R`. -/
noncomputable instance instPreservesColimitsOfSizeIncl :
    PreservesColimitsOfSize.{w', w} (incl R) :=
  (inclAdj R).leftAdjoint_preservesColimits

/-- Limit cone for a diagram `F : J ⥤ TorsionModuleCat R` obtained by applying
`torsionSubmoduleFunctor R` to `limit.cone (F ⋙ incl R)`. -/
@[implicit_reducible]
noncomputable def limitCone {J : Type w} [Category.{w'} J]
    (F : J ⥤ TorsionModuleCat R) [HasLimit (F ⋙ incl R)] : Cone F :=
  (Cone.postcompose
    (Functor.associator F (incl R) (torsionSubmoduleFunctor R) ≪≫
      Functor.isoWhiskerLeft F (unitIso R).symm ≪≫ F.rightUnitor).hom).obj
    ((torsionSubmoduleFunctor R).mapCone (limit.cone (F ⋙ incl R)))

/-- `TorsionModuleCat.limitCone R F` is a limit cone for `F` in `TorsionModuleCat R`. -/
noncomputable def isLimitLimitCone {J : Type w} [Category.{w'} J]
    (F : J ⥤ TorsionModuleCat R) [HasLimit (F ⋙ incl R)] :
    IsLimit (limitCone R F) := by
  have : PreservesLimitsOfSize.{w', w} (torsionSubmoduleFunctor R) :=
    (inclAdj R).rightAdjoint_preservesLimits
  exact (IsLimit.postcomposeHomEquiv _ _).symm
    (isLimitOfPreserves (torsionSubmoduleFunctor R) (limit.isLimit (F ⋙ incl R)))

/-- `TorsionModuleCat R` has limits of every shape `J` for which `ModuleCat.{u} R` has limits of
shape `J`. -/
instance instHasLimitsOfShape {J : Type w} [Category.{w'} J]
    [HasLimitsOfShape J (ModuleCat.{u} R)] :
    HasLimitsOfShape J (TorsionModuleCat R) where
  has_limit F := HasLimit.mk ⟨limitCone R F, isLimitLimitCone R F⟩

/-- `TorsionModuleCat R` is complete (`HasLimits (TorsionModuleCat R)`). -/
instance instHasLimits : HasLimits (TorsionModuleCat R) where
  has_limits_of_shape _ _ := inferInstance

/-- Canonical isomorphism identifying `limit F` in `TorsionModuleCat R` with the torsion submodule
of `limit (F ⋙ incl R)` in `ModuleCat.{u} R`. -/
noncomputable def limitIsoTorsionSubmoduleLimit {J : Type u} [SmallCategory J]
    (F : J ⥤ TorsionModuleCat R) :
    limit F ≅ (torsionSubmoduleFunctor R).obj (limit (F ⋙ incl R)) :=
  (limit.isLimit F).conePointUniqueUpToIso (isLimitLimitCone R F)

/-- Canonical isomorphism identifying the product `∏ᶜ X` in `TorsionModuleCat R` with the torsion
submodule of the product `∏ᶜ fun j ↦ (X j).obj` in `ModuleCat.{u} R`. -/
noncomputable def piIsoTorsionSubmodulePi {J : Type u} (X : J → TorsionModuleCat R) :
    ∏ᶜ X ≅ (torsionSubmoduleFunctor R).obj (∏ᶜ fun j ↦ (X j).obj) :=
  limitIsoTorsionSubmoduleLimit R (Discrete.functor X) ≪≫
    (torsionSubmoduleFunctor R).mapIso
      (HasLimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _))

variable {R}

@[simp, grind =]
theorem epi_iff_surjective {X Y : TorsionModuleCat R} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective f.hom := by
  rw [← ModuleCat.epi_iff_surjective]
  exact ⟨fun _ ↦ (incl R).map_epi f, fun _ ↦ (incl R).epi_of_epi_map ‹_›⟩

@[simp, grind =]
theorem mono_iff_injective {X Y : TorsionModuleCat R} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f.hom := by
  have : (incl R).PreservesMonomorphisms :=
    (torsionModuleProperty R).preservesMonomorphisms_ι_of_isNormalEpiCategory
  rw [← ModuleCat.mono_iff_injective]
  exact ⟨fun _ ↦ (incl R).map_mono f, fun _ ↦ (incl R).mono_of_mono_map ‹_›⟩

@[simp, grind =]
theorem isZero_iff_subsingleton (X : TorsionModuleCat R) :
    IsZero X ↔ Subsingleton X.obj := by
  rw [← ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h ↦ (incl R).map_isZero h, fun h ↦ IsZero.of_full_of_faithful_of_isZero (incl R) X h⟩

end CommRing

section Domain

variable (R : Type u) [CommRing R] [IsDomain R]

/-- Colimits of any diagram shape `J` of torsion `R`-modules in `ModuleCat.{u} R` are torsion
`R`-modules. -/
instance instIsClosedUnderColimitsOfShapeTorsionModuleProperty {J : Type w} [Category.{w'} J] :
    (torsionModuleProperty R).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le M := by
    rintro ⟨p⟩
    let Q := M ⧸ Submodule.torsion R M
    let q : M ⟶ ModuleCat.of R Q := ModuleCat.ofHom (Submodule.torsion R M).mkQ
    have hq0 : q = 0 := by
      refine p.isColimit.hom_ext fun j ↦ ?_
      rw [comp_zero]
      ext x
      have hj : Module.IsTorsion R (p.diag.obj j) := p.prop_diag_obj j
      obtain ⟨a, ha⟩ := @hj x
      have hsmul : (a : R) • (p.ι.app j ≫ q).hom x = 0 := by
        rw [← map_smul, ← Submonoid.smul_def, ha, map_zero]
      exact (smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)).mp hsmul
    intro m
    have hm : (Submodule.torsion R M).mkQ m = 0 :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hq0) m
    exact (Submodule.Quotient.mk_eq_zero (Submodule.torsion R M)).mp hm

/-- `TorsionModuleCat R` is cocomplete (`HasColimits (TorsionModuleCat R)`). -/
instance instHasColimits : HasColimits (TorsionModuleCat R) where
  has_colimits_of_shape _ _ := inferInstance

variable {R}

/-! ### 2. Coproduct-Smallness and Projectives over Integral Domains -/

/-- Over an integral domain `R`, every finitely generated torsion `R`-module is `u`-coproduct-small
in `TorsionModuleCat R`. -/
instance instIsCoproductSmallOfFinite (X : TorsionModuleCat R) [Module.Finite R X.obj] :
    IsCoproductSmall.{u} X where
  exists_finset_factorization {J} Y _ _ f := by
    classical
    let eCoprod : (incl R).obj (∐ Y) ≅ ∐ fun j : J ↦ (incl R).obj (Y j) :=
      PreservesCoproduct.iso (incl R) Y
    let eDS : (∐ fun j : J ↦ (incl R).obj (Y j)) ≅
        ModuleCat.of R (DirectSum J fun j ↦ (incl R).obj (Y j)) :=
      ModuleCat.coprodIsoDirectSum fun j ↦ (incl R).obj (Y j)
    let e : (incl R).obj (∐ Y) ≅ ModuleCat.of R (DirectSum J fun j ↦ (incl R).obj (Y j)) :=
      eCoprod ≪≫ eDS
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := X.obj)
    let F : Finset J := S.biUnion fun s ↦ DFinsupp.support (((incl R).map f ≫ e.hom).hom s)
    let pF : (∐ Y) ⟶ ∐ fun j : F ↦ Y j.1 :=
      Limits.Sigma.desc fun j ↦
        if hj : j ∈ F then Limits.Sigma.ι (fun k : F ↦ Y k.1) ⟨j, hj⟩ else 0
    refine ⟨F, f ≫ pF, ?_⟩
    let eF : (∐ Y) ⟶ ∐ Y := pF ≫ Limits.Sigma.desc fun k : F ↦ Limits.Sigma.ι Y k.1
    change f = f ≫ eF
    have hι (j : J) (hj : j ∈ F) : Limits.Sigma.ι Y j ≫ eF = Limits.Sigma.ι Y j := by
      dsimp [eF, pF]
      rw [Limits.Sigma.ι_comp_desc_assoc, dite_eq_left hj, Limits.Sigma.ι_comp_desc]
    have hlof (j : J) (y : (incl R).obj (Y j)) :
        (e.inv.hom (DirectSum.of (fun i ↦ (incl R).obj (Y i)) j y) : (incl R).obj (∐ Y)) =
          ((incl R).map (Limits.Sigma.ι Y j)).hom y := by
      have h1 : (incl R).map (Limits.Sigma.ι Y j) ≫ eCoprod.hom =
          Limits.Sigma.ι (fun i ↦ (incl R).obj (Y i)) j := by
        rw [← cancel_mono eCoprod.inv, assoc, eCoprod.hom_inv_id, comp_id]
        exact (ι_comp_sigmaComparison (incl R) Y j).symm
      have h2 : (incl R).map (Limits.Sigma.ι Y j) ≫ e.hom =
          ModuleCat.ofHom (DirectSum.lof R J (fun i ↦ (incl R).obj (Y i)) j) := by
        change ((incl R).map (Limits.Sigma.ι Y j) ≫ eCoprod.hom) ≫ eDS.hom = _
        rw [h1, ModuleCat.ι_coprodIsoDirectSum_hom]
      have h3 : ModuleCat.ofHom (DirectSum.lof R J (fun i ↦ (incl R).obj (Y i)) j) ≫ e.inv =
          (incl R).map (Limits.Sigma.ι Y j) := by
        have h2' := congrArg (· ≫ e.inv) h2.symm
        simpa only [assoc, e.hom_inv_id, comp_id] using h2'
      exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp h3) y
    have hOnS {s : X.obj} (hs : s ∈ S) :
        ((incl R).map (f ≫ eF)).hom s = ((incl R).map f).hom s := by
      let z : DirectSum J (fun j ↦ (incl R).obj (Y j)) := ((incl R).map f ≫ e.hom).hom s
      have hz : (e.inv.hom z : (incl R).obj (∐ Y)) = ((incl R).map f).hom s := by
        have hcomp : ((incl R).map f ≫ e.hom) ≫ e.inv = (incl R).map f := by
          rw [assoc, e.hom_inv_id, comp_id]
        exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) s
      have hds := (DirectSum.sum_support_of z).symm
      have hsum : ((incl R).map f).hom s =
          ∑ j ∈ DFinsupp.support z, ((incl R).map (Limits.Sigma.ι Y j)).hom (z j) := by
        have hmap : (e.inv.hom z : (incl R).obj (∐ Y)) =
            ∑ j ∈ DFinsupp.support z, ((incl R).map (Limits.Sigma.ι Y j)).hom (z j) :=
          (congrArg e.inv.hom hds).trans <| (map_sum e.inv.hom _ _).trans <|
            Finset.sum_congr rfl fun j _ ↦ hlof j (z j)
        exact hz.symm.trans hmap
      rw [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply, hsum, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjF : j ∈ F := Finset.mem_biUnion.mpr ⟨s, hs, hj⟩
      have hcomp := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp ((Functor.map_comp (incl R) (Limits.Sigma.ι Y j) eF).symm.trans
          (congrArg (incl R).map (hι j hjF)))) (z j)
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using hcomp
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    have heq : ∀ x ∈ Submodule.span R (S : Set X.obj),
        ((incl R).map (f ≫ eF)).hom x = ((incl R).map f).hom x := by
      intro x hx
      refine Submodule.span_induction (fun y hy ↦ hOnS hy) ?_ ?_ ?_ hx
      · simp
      · intro a b _ _ ha hb
        rw [map_add, map_add, ha, hb]
      · intro r a _ ha
        rw [map_smul, map_smul, ha]
    ext x
    exact (heq x (hS.symm ▸ Submodule.mem_top)).symm

/-- Every `u`-coproduct-small projective object `P` of `TorsionModuleCat R` is finitely generated as
an `R`-module. -/
theorem finite_of_projective_of_isCoproductSmall (P : TorsionModuleCat R) [Projective P]
    [IsCoproductSmall.{u} P] : Module.Finite R P.obj := by
  let Y : P.obj → TorsionModuleCat R := fun x ↦
    ⟨ModuleCat.of R ↥(Submodule.span R ({x} : Set P.obj)),
      fun y ↦ let ⟨a, ha⟩ := @P.property y.1; ⟨a, Subtype.ext ha⟩⟩
  let ιx : ∀ x : P.obj, Y x ⟶ P := fun x ↦
    ObjectProperty.homMk (ModuleCat.ofHom (Submodule.span R ({x} : Set P.obj)).subtype)
  let p : (∐ Y) ⟶ P := Limits.Sigma.desc ιx
  have hpEpi : Epi p := by
    rw [epi_iff_surjective]
    intro x
    refine ⟨(Limits.Sigma.ι Y x).hom ⟨x, Submodule.mem_span_singleton_self x⟩, ?_⟩
    change (Limits.Sigma.ι Y x ≫ p).hom ⟨x, Submodule.mem_span_singleton_self x⟩ = x
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  let s : P ⟶ ∐ Y := Projective.factorThru (𝟙 P) p
  have hs : s ≫ p = 𝟙 P := Projective.factorThru_comp (𝟙 P) p
  obtain ⟨F, g, hg⟩ := IsCoproductSmall.exists_finset_factorization Y s
  let N : Submodule R P.obj := Submodule.span R (F : Set P.obj)
  let Q : TorsionModuleCat R :=
    ⟨ModuleCat.of R (P.obj ⧸ N),
      (torsionModuleProperty R).prop_of_epi (ModuleCat.ofHom N.mkQ) P.property⟩
  let q : P ⟶ Q := ObjectProperty.homMk (ModuleCat.ofHom N.mkQ)
  have hdescq : (Limits.Sigma.desc fun j : F ↦ Limits.Sigma.ι Y j.1) ≫ p ≫ q = 0 := by
    apply Limits.Sigma.hom_ext
    intro j
    rw [Limits.Sigma.ι_comp_desc_assoc, comp_zero]
    change (Limits.Sigma.ι Y j.1 ≫ p) ≫ q = 0
    rw [Limits.Sigma.ι_comp_desc]
    ext ⟨y, hy⟩
    change N.mkQ y = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr j.2) hy
  have hq0 : q = 0 := by
    rw [← id_comp q, ← hs, hg, assoc, assoc, hdescq, comp_zero]
  refine Module.Finite.of_fg_top ⟨F, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hx0 : N.mkQ x = 0 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (congrArg (·.hom) hq0)) x
  exact (Submodule.Quotient.mk_eq_zero N).mp hx0

end Domain

/-! ### 3. Specialization to Discrete Valuation Rings -/

section DiscreteValuationRing

/-- Over a discrete valuation ring `R`, `TorsionModuleCat R` admits a non-zero `u`-coproduct-small
object (namely `R ⧸ Ideal.span {ϖ}` for an irreducible uniformizer `ϖ`). -/
theorem exists_not_isZero_and_isCoproductSmall
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ∃ X : TorsionModuleCat R, ¬ Limits.IsZero X ∧ IsCoproductSmall.{u} X := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hTors : Module.IsTorsion R (R ⧸ Ideal.span {ϖ}) := by
    intro q
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero⟩, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {ϖ}) (ϖ * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_right ϖ r
  let X : TorsionModuleCat R := ⟨ModuleCat.of R (R ⧸ Ideal.span {ϖ}), hTors⟩
  have hFin : Module.Finite R X.obj :=
    inferInstanceAs (Module.Finite R (R ⧸ Ideal.span {ϖ}))
  refine ⟨X, ?_, inferInstance⟩
  rw [isZero_iff_subsingleton]
  intro hSub
  have h10 : (1 : R ⧸ Ideal.span {ϖ}) = 0 := Subsingleton.elim 1 0
  have hmem : (1 : R) ∈ Ideal.span {ϖ} :=
    (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {ϖ})).mp h10
  exact hϖ.not_isUnit (isUnit_of_dvd_one (Ideal.mem_span_singleton.mp hmem))

/-- Over a discrete valuation ring `R`, a discrete category `Discrete J` (`J : Type u`) is Frobenius
in `TorsionModuleCat R` if and only if `J` is finite. -/
theorem isFrobeniusCategory_discrete_iff_finite
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {J : Type u} :
    IsFrobeniusCategory (TorsionModuleCat R) (Discrete J) ↔ Finite J :=
  CategoryTheory.isFrobeniusCategory_discrete_iff_finite (exists_not_isZero_and_isCoproductSmall R)

/-- Over a discrete valuation ring `R`, every `u`-coproduct-small projective object `P` of
`TorsionModuleCat R` is a zero object. -/
theorem isZero_of_projective_of_isCoproductSmall
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (P : TorsionModuleCat R) [Projective P] [IsCoproductSmall.{u} P] :
    Limits.IsZero P := by
  classical
  have : Module.Finite R P.obj := finite_of_projective_of_isCoproductSmall P
  rw [isZero_iff_subsingleton]
  by_contra hNotSub
  have : Nontrivial P.obj := not_subsingleton_iff_nontrivial.mp hNotSub
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨r, hrAnn, hrNZD⟩ := Submodule.annihilator_top_inter_nonZeroDivisors P.property
  have hr0 : r ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hrNZD
  obtain ⟨N, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
  have hAnn : ∀ x : P.obj, (ϖ ^ N) • x = 0 := fun x ↦ by
    have hrx : ((u : R) * ϖ ^ N) • x = 0 :=
      Submodule.mem_annihilator.mp hrAnn x Submodule.mem_top
    calc
      (ϖ ^ N) • x = ((↑u⁻¹ : R) * ((u : R) * ϖ ^ N)) • x := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : R) • (((u : R) * ϖ ^ N) • x) := mul_smul _ _ _
      _ = 0 := by rw [hrx, smul_zero]
  let I : Ideal R := Ideal.span {ϖ ^ (N + 1)}
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := P.obj)
  have hFreeTors : Module.IsTorsion R (S → R ⧸ I) := fun f ↦ by
    refine ⟨⟨ϖ ^ (N + 1), mem_nonZeroDivisors_of_ne_zero (pow_ne_zero (N + 1) hϖ.ne_zero)⟩, ?_⟩
    ext s
    change Ideal.Quotient.mk I (ϖ ^ (N + 1)) * f s = 0
    have hmk0 : Ideal.Quotient.mk I (ϖ ^ (N + 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hmk0, zero_mul]
  let E : TorsionModuleCat R := ⟨ModuleCat.of R (S → R ⧸ I), hFreeTors⟩
  let πs : ∀ s : S, (R ⧸ I) →ₗ[R] P.obj := fun s ↦
    Submodule.liftQ I (LinearMap.toSpanSingleton R P.obj s.1) fun a ha ↦ by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change (ϖ ^ (N + 1) * c) • s.1 = 0
      rw [mul_comm, mul_smul, pow_succ', mul_smul, hAnn s.1, smul_zero, smul_zero]
  let π : (S → R ⧸ I) →ₗ[R] P.obj := ∑ s : S, (πs s).comp (LinearMap.proj s)
  let p : E ⟶ P := ObjectProperty.homMk (ModuleCat.ofHom π)
  have hpEpi : Epi p := by
    rw [epi_iff_surjective, ← LinearMap.range_eq_top, eq_top_iff, ← hS, Submodule.span_le]
    intro x hx
    refine ⟨Pi.single (M := fun _ : S ↦ R ⧸ I) ⟨x, hx⟩ 1, ?_⟩
    change π (Pi.single (M := fun _ : S ↦ R ⧸ I) ⟨x, hx⟩ 1) = x
    simp only [π, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single (⟨x, hx⟩ : S)]
    · rw [Pi.single_eq_same]; exact one_smul R x
    · intro b _ hb; rw [Pi.single_eq_of_ne hb, map_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let σ : P ⟶ E := Projective.factorThru (𝟙 P) p
  have hσ : σ ≫ p = 𝟙 P := Projective.factorThru_comp (𝟙 P) p
  have hDiv : ∀ x : P.obj, ∃ y : P.obj, ϖ • y = x := fun x ↦ by
    have hσAnn : (ϖ ^ N) • σ.hom.hom x = 0 := by rw [← map_smul, hAnn x, map_zero]
    have hex : ∀ s : S, ∃ q : R ⧸ I, ϖ • q = σ.hom.hom x s := fun s ↦ by
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (σ.hom.hom x s)
      have h0 : Ideal.Quotient.mk I (ϖ ^ N * a) = 0 := by
        calc
          Ideal.Quotient.mk I (ϖ ^ N * a) = (ϖ ^ N) • Ideal.Quotient.mk I a := rfl
          _ = (ϖ ^ N) • (σ.hom.hom x s) := by rw [ha]
          _ = 0 := congrFun hσAnn s
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      have ha_eq : a = ϖ * c :=
        mul_left_cancel₀ (pow_ne_zero N hϖ.ne_zero) (by rw [hc, pow_succ, mul_assoc])
      exact ⟨Ideal.Quotient.mk I c, by rw [← ha, ha_eq]; rfl⟩
    choose w hw using hex
    refine ⟨π w, ?_⟩
    calc
      ϖ • π w = π (ϖ • w) := (π.map_smul ϖ w).symm
      _ = π (σ.hom.hom x) := congrArg π (funext hw)
      _ = (σ ≫ p).hom.hom x := rfl
      _ = x := by rw [hσ]; rfl
  have hle : (⊤ : Submodule R P.obj) ≤ Ideal.span {ϖ} • (⊤ : Submodule R P.obj) := fun x _ ↦ by
    obtain ⟨y, rfl⟩ := hDiv x
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) Submodule.mem_top
  have hjac : Ideal.span {ϖ} ≤ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, hϖ.maximalIdeal_eq]
  exact top_ne_bot
    (Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {ϖ}) ⊤ Module.Finite.fg_top hle hjac)

/-- Over a discrete valuation ring `R`, `TorsionModuleCat R` has no non-zero `u`-coproduct-small
projective objects. -/
theorem not_exists_projective_isCoproductSmall
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    ¬ ∃ P : TorsionModuleCat R, ¬ Limits.IsZero P ∧ Projective P ∧ IsCoproductSmall.{u} P := by
  rintro ⟨P, hP_nz, _, _⟩
  exact hP_nz (isZero_of_projective_of_isCoproductSmall P)

/-- Over a discrete valuation ring `R`, the category `TorsionModuleCat R` of torsion `R`-modules is
not equivalent to `ModuleCat.{u} S` for any ring `S : Type u`. -/
theorem isEmpty_equivalence_moduleCat
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (S : Type u) [Ring S] :
    IsEmpty (TorsionModuleCat R ≌ ModuleCat.{u} S) := by
  refine ⟨fun e ↦ ?_⟩
  rcases subsingleton_or_nontrivial S with hSub | hNontriv
  · obtain ⟨X, hX_nz, _⟩ := exists_not_isZero_and_isCoproductSmall R
    have hSubObj : Subsingleton (e.functor.obj X) := Module.subsingleton S _
    have hZeroObj : Limits.IsZero (e.functor.obj X) :=
      ModuleCat.isZero_iff_subsingleton.mpr hSubObj
    exact hX_nz (IsZero.of_full_of_faithful_of_isZero e.functor X hZeroObj)
  · let M : ModuleCat.{u} S := ModuleCat.of S S
    let P : TorsionModuleCat R := e.inverse.obj M
    have hM_nz : ¬ Limits.IsZero M := by
      rw [ModuleCat.isZero_of_iff_subsingleton]
      exact not_subsingleton S
    have hP_nz : ¬ Limits.IsZero P := fun hP0 ↦
      hM_nz (IsZero.of_full_of_faithful_of_isZero e.inverse M hP0)
    have hP_proj : Projective P := (e.symm.map_projective_iff M).mpr inferInstance
    have hP_small : IsCoproductSmall.{u} P := (e.symm.isCoproductSmall_iff M).mpr inferInstance
    exact not_exists_projective_isCoproductSmall R ⟨P, hP_nz, hP_proj, hP_small⟩

end DiscreteValuationRing

/-! ### 4. Concrete DVR Non-Vacuity Benchmarks (`PowerSeries ℚ`) -/

section ConcreteBenchmarks

/-- Concrete DVR witness: `TorsionModuleCat (PowerSeries ℚ)` contains a non-zero `0`-coproduct-small
torsion `PowerSeries ℚ`-module. -/
theorem exists_not_isZero_and_isCoproductSmall_powerSeries_rat :
    ∃ X : TorsionModuleCat (PowerSeries ℚ), ¬ Limits.IsZero X ∧ IsCoproductSmall.{0} X :=
  exists_not_isZero_and_isCoproductSmall (PowerSeries ℚ)

/-- Concrete DVR benchmark: `Discrete ℕ` is not a Frobenius diagram shape in
`TorsionModuleCat (PowerSeries ℚ)`. -/
theorem not_isFrobeniusCategory_powerSeries_rat_discrete_nat :
    ¬ IsFrobeniusCategory (TorsionModuleCat (PowerSeries ℚ)) (Discrete ℕ) := by
  rw [isFrobeniusCategory_discrete_iff_finite (PowerSeries ℚ)]
  exact Infinite.not_finite

/-- Concrete DVR benchmark: `TorsionModuleCat (PowerSeries ℚ)` is not equivalent to
`ModuleCat.{0} S` for any ring `S : Type`. -/
theorem isEmpty_equivalence_powerSeries_rat_moduleCat (S : Type) [Ring S] :
    IsEmpty (TorsionModuleCat (PowerSeries ℚ) ≌ ModuleCat.{0} S) :=
  isEmpty_equivalence_moduleCat (PowerSeries ℚ) S

end ConcreteBenchmarks

end TorsionModuleCat

end Papers.arxiv_0902_4012
