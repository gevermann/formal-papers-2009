module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Chirvasitu, "When is the diagonal functor Frobenius?", arXiv:0902.4012 (v2),
https://arxiv.org/abs/0902.4012v2. Original paper copyright (c) 2009 Alexandru Chirvasitu, licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Admissible Categories and Invariant Systems

This module formalizes the foundational definitions and basic properties from Section 2 of
Alexandru Chirvasitu, *When is the diagonal functor Frobenius?* (`arXiv:0902.4012v2`).

Given a functor `U : C ⥤ Type v` with left adjoint `T : Type v ⥤ C`, a category `C` is
*admissible* if `C` is complete and cocomplete, `U` is faithful, `U.obj c` has at least two
elements for some `c : C`, and every element `t : U.obj (T.obj X)` lies in the image of
`U.map (T.map (Subtype.val : Y → X))` for a smallest finite subset `Y ⊆ X`. We establish the unit
injectivity, non-initiality of nonempty free objects, and monomorphism preservation properties of
such free-forgetful adjunctions, and instantiate admissibility for `Type u` and `ModuleCat.{u} R`
over any nontrivial ring `R`.

We also formalize *left invariant systems*, *right invariant systems*, and *invariant systems* of
finite nonempty morphism subsets `S i j ⊆ (i ⟶ j)` on a category `I`, together with their basic
closure, connectivity, and uniform cardinality API. Note that in the source paper, composition
`g f` denotes functional composition (`f ≫ g` in diagrammatic order), so left composition in the
paper corresponds to diagrammatic post-composition `(· ≫ f)` and right composition corresponds to
diagrammatic pre-composition `(f ≫ ·)`.

## Main declarations

* `Papers.arxiv_0902_4012.MemFreeSubset`: membership of `t : U.obj (T.obj X)` in the image of the
  free object on a subset `Y : Set X`.
* `Papers.arxiv_0902_4012.MemFreeSubset.image`: pushforward of `MemFreeSubset` along a map
  `f : X → X'`.
* `Papers.arxiv_0902_4012.IsAdmissibleCategory`: complete and cocomplete concrete categories
  admitting a faithful right adjoint `U : C ⥤ Type v` with nontrivial carrier witness and smallest
  finite supporting subsets in free objects.
* `Papers.arxiv_0902_4012.Adjunction.injective_unit_app_of_exists_nontrivial`,
  `Papers.arxiv_0902_4012.Adjunction.not_isInitial_leftAdjoint_of_nonempty`,
  `Papers.arxiv_0902_4012.Adjunction.isEmpty_iso_leftAdjoint_of_isEmpty_of_nonempty`: unit
  injectivity and non-initiality of nonempty free objects when `U` takes a nontrivial value.
* `Papers.arxiv_0902_4012.Adjunction.injective_rightAdjoint_leftAdjoint_map_of_injective`,
  `Papers.arxiv_0902_4012.Adjunction.mono_leftAdjoint_map_of_injective`: preservation of
  injections and monomorphisms by `T` and `U ∘ T` when `U` is faithful.
* `Papers.arxiv_0902_4012.instIsAdmissibleCategoryType`,
  `Papers.arxiv_0902_4012.instIsAdmissibleCategoryModuleCat`: admissibility instances for `Type u`
  and `ModuleCat.{u} R` (with `[Nontrivial R]`).
* `Papers.arxiv_0902_4012.IsLeftInvariantSystem`,
  `Papers.arxiv_0902_4012.IsRightInvariantSystem`, `Papers.arxiv_0902_4012.IsInvariantSystem`,
  `Papers.arxiv_0902_4012.InvariantSystem`: left, right, and two-sided invariant systems of finite
  nonempty hom-subsets on a category `I`, together with connectivity and uniform finite cardinality
  `Papers.arxiv_0902_4012.InvariantSystem.card`.

## Source correspondence

* Definition 1.1 (`main.tex:180-184`, unlabeled) — `CategoryTheory.IsFrobeniusCategory` (used via
  `PaperLib.CategoryTheory.Adjunction.Frobenius`).
* Definition 2.1 (TeX label `de:adm`, `main.tex:276-291`) —
  `Papers.arxiv_0902_4012.MemFreeSubset`, `Papers.arxiv_0902_4012.IsAdmissibleCategory`.
* Remark 2.2 (TeX label `re:defrem1`, `main.tex:299-303`) —
  `Papers.arxiv_0902_4012.Adjunction.injective_unit_app_of_exists_nontrivial`,
  `Papers.arxiv_0902_4012.Adjunction.not_isInitial_leftAdjoint_of_nonempty`,
  `Papers.arxiv_0902_4012.Adjunction.isEmpty_iso_leftAdjoint_of_isEmpty_of_nonempty`,
  `Papers.arxiv_0902_4012.IsAdmissibleCategory.exists_not_isInitial`.
* Remark 2.3 (TeX label `re:defrem2`, `main.tex:306-310`) —
  `Papers.arxiv_0902_4012.Adjunction.injective_rightAdjoint_leftAdjoint_map_of_injective`,
  `Papers.arxiv_0902_4012.Adjunction.mono_leftAdjoint_map_of_injective`.
* Section 2, admissibility of `Set` and `_R M` (`main.tex:332`) —
  `Papers.arxiv_0902_4012.instIsAdmissibleCategoryType`,
  `Papers.arxiv_0902_4012.instIsAdmissibleCategoryModuleCat`.
* Definition 2.6 (TeX label `de:inv`, `main.tex:430-438`) —
  `Papers.arxiv_0902_4012.IsLeftInvariantSystem`,
  `Papers.arxiv_0902_4012.IsRightInvariantSystem`, `Papers.arxiv_0902_4012.IsInvariantSystem`,
  `Papers.arxiv_0902_4012.InvariantSystem`.
-/

public section

namespace Papers.arxiv_0902_4012

open CategoryTheory

universe v u v₁ u₁

/-! ### Free-Subset Membership and Admissible Categories -/

section MemFreeSubset

variable {C : Type u} [Category.{v} C]

/-- Given functors `U : C ⥤ Type v` and `T : Type v ⥤ C`, a subset `Y : Set X`, and an element
`t : U.obj (T.obj X)`, `MemFreeSubset U T Y t` states that `t` lies in the range of the induced map
`U.map (T.map (TypeCat.ofHom (Subtype.val : Y → X)))`. -/
@[expose] def MemFreeSubset (U : C ⥤ Type v) (T : Type v ⥤ C) {X : Type v} (Y : Set X)
    (t : U.obj (T.obj X)) : Prop :=
  t ∈ Set.range (U.map (T.map (TypeCat.ofHom (Subtype.val : Y → X))))

/-- Unfolding equation for `MemFreeSubset`. -/
theorem memFreeSubset_def (U : C ⥤ Type v) (T : Type v ⥤ C) {X : Type v} (Y : Set X)
    (t : U.obj (T.obj X)) :
    MemFreeSubset U T Y t =
      (t ∈ Set.range (U.map (T.map (TypeCat.ofHom (Subtype.val : Y → X))))) :=
  rfl

@[simp, grind =]
theorem memFreeSubset_iff (U : C ⥤ Type v) (T : Type v ⥤ C) {X : Type v} (Y : Set X)
    (t : U.obj (T.obj X)) :
    MemFreeSubset U T Y t ↔
      ∃ s : U.obj (T.obj Y), U.map (T.map (TypeCat.ofHom (Subtype.val : Y → X))) s = t :=
  Iff.rfl

/-- Every element of `U.obj (T.obj X)` belongs to the free subset over `Set.univ : Set X`. -/
theorem memFreeSubset_univ (U : C ⥤ Type v) (T : Type v ⥤ C) {X : Type v}
    (t : U.obj (T.obj X)) :
    MemFreeSubset U T (Set.univ : Set X) t := by
  rw [memFreeSubset_iff]
  let e : ↥(Set.univ : Set X) ≅ X := Equiv.toIso (Equiv.Set.univ X)
  have he : TypeCat.ofHom (Subtype.val : ↥(Set.univ : Set X) → X) = e.hom := rfl
  refine ⟨U.map (T.map e.inv) t, ?_⟩
  rw [he, ← Functor.map_comp_apply, ← T.map_comp, e.inv_hom_id, T.map_id, Functor.map_id_apply]

/-- Pushforward of `MemFreeSubset` along a function `f : X → X'`: if `t` belongs to the free
object on `Y ⊆ X`, then `(U.map (T.map (TypeCat.ofHom f))) t` belongs to the free object on the
image `f '' Y ⊆ X'`. -/
theorem MemFreeSubset.image {U : C ⥤ Type v} {T : Type v ⥤ C} {X X' : Type v} {Y : Set X}
    {t : U.obj (T.obj X)} (ht : MemFreeSubset U T Y t) (f : X → X') :
    MemFreeSubset U T (f '' Y) (U.map (T.map (TypeCat.ofHom f)) t) := by
  rw [memFreeSubset_iff] at ht ⊢
  rcases ht with ⟨s, rfl⟩
  let fY : ↥Y → ↥(f '' Y) := Set.codRestrict (f ∘ Subtype.val) (f '' Y) fun y ↦ ⟨y.1, y.2, rfl⟩
  refine ⟨U.map (T.map (TypeCat.ofHom fY)) s, ?_⟩
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← T.map_comp, ← T.map_comp]
  rfl

end MemFreeSubset

section Admissible

/-- Definition 2.1 (TeX label `de:adm`, `main.tex:276-291`): a category `C` is *admissible* if it is
complete and cocomplete and admits a faithful functor `U : C ⥤ Type v` with a left adjoint
`T : Type v ⥤ C` such that `U.obj c` is nontrivial for some `c : C` and every element
`t : U.obj (T.obj X)` lies in the free subset on a smallest finite subset `Y ⊆ X`. -/
class IsAdmissibleCategory (C : Type u) [Category.{v} C] : Prop
    extends Limits.HasLimits C, Limits.HasColimits C where
  /-- Existence of a faithful functor `U : C ⥤ Type v` with left adjoint `T`, a nontrivial carrier
  object, and smallest finite supporting subsets for elements of free objects. -/
  exists_admissible_adjunction :
    ∃ (U : C ⥤ Type v) (T : Type v ⥤ C) (_ : U.Faithful) (_ : T ⊣ U),
      (∃ c : C, Nontrivial (U.obj c)) ∧
      ∀ (X : Type v) (t : U.obj (T.obj X)),
        ∃ Y : Set X, Y.Finite ∧ MemFreeSubset U T Y t ∧
          ∀ Z : Set X, Z.Finite → MemFreeSubset U T Z t → Y ⊆ Z

@[simp, grind =]
theorem isAdmissibleCategory_iff (C : Type u) [Category.{v} C] :
    IsAdmissibleCategory C ↔
      Limits.HasLimits C ∧ Limits.HasColimits C ∧
        ∃ (U : C ⥤ Type v) (T : Type v ⥤ C) (_ : U.Faithful) (_ : T ⊣ U),
          (∃ c : C, Nontrivial (U.obj c)) ∧
          ∀ (X : Type v) (t : U.obj (T.obj X)),
            ∃ Y : Set X, Y.Finite ∧ MemFreeSubset U T Y t ∧
              ∀ Z : Set X, Z.Finite → MemFreeSubset U T Z t → Y ⊆ Z :=
  ⟨fun h ↦ ⟨h.toHasLimitsOfSize, h.toHasColimitsOfSize, h.exists_admissible_adjunction⟩,
    fun ⟨hL, hC, hA⟩ ↦ @IsAdmissibleCategory.mk C _ hL hC hA⟩

end Admissible

/-! ### Free-Object Remarks on Adjunctions to Types -/

section Remarks

variable {C : Type u} [Category.{v} C] {U : C ⥤ Type v} {T : Type v ⥤ C}

/-- If `T ⊣ U` for `U : C ⥤ Type v` and `U.obj c` is nontrivial for some `c : C`, then every
component `adj.unit.app X : X ⟶ U.obj (T.obj X)` of the adjunction unit is injective. -/
theorem Adjunction.injective_unit_app_of_exists_nontrivial (adj : T ⊣ U)
    (hc : ∃ c : C, Nontrivial (U.obj c)) (X : Type v) :
    Function.Injective (adj.unit.app X) := by
  classical
  obtain ⟨c, ⟨u₀, u₁, hu⟩⟩ := hc
  intro x₁ x₂ hx
  by_contra hne
  let g : X ⟶ U.obj c := TypeCat.ofHom fun x ↦ if x = x₁ then u₀ else u₁
  have hcomm : adj.unit.app X ≫ U.map ((adj.homEquiv X c).symm g) = g :=
    (adj.homEquiv_unit X c _).symm.trans (Equiv.apply_symm_apply _ g)
  have h₁ := ConcreteCategory.congr_hom hcomm x₁
  have h₂ := ConcreteCategory.congr_hom hcomm x₂
  simp only [types_comp_apply, g, TypeCat.ofHom_apply, ↓reduceIte, ite_eq_right (Ne.symm hne)]
    at h₁ h₂
  rw [hx] at h₁
  exact hu (h₁.symm.trans h₂)

/-- If `T ⊣ U` for `U : C ⥤ Type v`, `U.obj c` is nontrivial for some `c : C`, and `X : Type v` is
nonempty, then `T.obj X` is not an initial object of `C`. -/
theorem Adjunction.not_isInitial_leftAdjoint_of_nonempty (adj : T ⊣ U)
    (hc : ∃ c : C, Nontrivial (U.obj c)) (X : Type v) [Nonempty X] :
    ¬ Nonempty (Limits.IsInitial (T.obj X)) := by
  rintro ⟨hInit⟩
  obtain ⟨c, ⟨u₀, u₁, hu⟩⟩ := hc
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let f₀ : T.obj X ⟶ c := (adj.homEquiv X c).symm (TypeCat.ofHom fun _ ↦ u₀)
  let f₁ : T.obj X ⟶ c := (adj.homEquiv X c).symm (TypeCat.ofHom fun _ ↦ u₁)
  have hff : f₀ = f₁ := hInit.hom_ext f₀ f₁
  have hg : adj.homEquiv X c f₀ = adj.homEquiv X c f₁ := congrArg (adj.homEquiv X c) hff
  simp only [f₀, f₁, Equiv.apply_symm_apply] at hg
  exact hu (ConcreteCategory.congr_hom hg x₀)

/-- If `T ⊣ U` for `U : C ⥤ Type v` and `U.obj c` is nontrivial for some `c : C`, then the free
object `T.obj E` on an empty type `E` cannot be isomorphic to `T.obj X` for any nonempty `X`. -/
theorem Adjunction.isEmpty_iso_leftAdjoint_of_isEmpty_of_nonempty (adj : T ⊣ U)
    (hc : ∃ c : C, Nontrivial (U.obj c)) (E X : Type v) [IsEmpty E] [Nonempty X] :
    IsEmpty (T.obj E ≅ T.obj X) := by
  refine ⟨fun e ↦ Adjunction.not_isInitial_leftAdjoint_of_nonempty adj hc X ?_⟩
  obtain ⟨hE⟩ := (Limits.Types.initial_iff_empty E).mpr inferInstance
  have := adj.isLeftAdjoint
  exact ⟨(hE.isInitialObj T).ofIso e⟩

/-- Every admissible category admits an object that is not initial. -/
theorem IsAdmissibleCategory.exists_not_isInitial (C : Type u) [Category.{v} C]
    [IsAdmissibleCategory C] :
    ∃ c : C, ¬ Nonempty (Limits.IsInitial c) := by
  obtain ⟨U, T, _, adj, hc, _⟩ := IsAdmissibleCategory.exists_admissible_adjunction (C := C)
  exact ⟨T.obj PUnit, Adjunction.not_isInitial_leftAdjoint_of_nonempty adj hc PUnit⟩

/-- If `T ⊣ U` for `U : C ⥤ Type v` and `f : X ⟶ Y` is injective, then `U.map (T.map f)` is
injective. -/
theorem Adjunction.injective_rightAdjoint_leftAdjoint_map_of_injective
    (adj : T ⊣ U) {X Y : Type v} (f : X ⟶ Y) (hf : Function.Injective f) :
    Function.Injective (U.map (T.map f)) := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    let g : Y ⟶ X := TypeCat.ofHom fun y ↦
      if h : ∃ x : X, f x = y then Classical.choose h else x₀
    have hfg : f ≫ g = 𝟙 X := by
      ext x
      have hex : ∃ x' : X, f x' = f x := ⟨x, rfl⟩
      have hgx : g (f x) = Classical.choose hex := dite_eq_left hex
      change g (f x) = x
      rw [hgx]
      exact hf (Classical.choose_spec hex)
    intro a b hab
    have hcomp := congrArg (U.map (T.map g)) hab
    rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← T.map_comp, hfg, T.map_id,
      Functor.map_id_apply, Functor.map_id_apply] at hcomp
  · rw [not_nonempty_iff] at hX
    by_cases hTX : Nonempty (U.obj (T.obj X))
    · obtain ⟨z₀⟩ := hTX
      obtain ⟨hInitX⟩ := (Limits.Types.initial_iff_empty X).mpr hX
      have := adj.isLeftAdjoint
      let hInitTX : Limits.IsInitial (T.obj X) := hInitX.isInitialObj T
      let r : T.obj Y ⟶ T.obj X :=
        (adj.homEquiv Y (T.obj X)).symm (TypeCat.ofHom fun _ ↦ z₀)
      have hfr : T.map f ≫ r = 𝟙 (T.obj X) := hInitTX.hom_ext _ _
      intro a b hab
      have hcomp := congrArg (U.map r) hab
      rwa [← Functor.map_comp_apply, ← Functor.map_comp_apply, hfr,
        Functor.map_id_apply, Functor.map_id_apply] at hcomp
    · rw [not_nonempty_iff] at hTX
      exact fun a ↦ hTX.elim a

/-- If `T ⊣ U` with `U : C ⥤ Type v` faithful and `f : X ⟶ Y` is injective, then `T.map f` is a
monomorphism in `C`. -/
theorem Adjunction.mono_leftAdjoint_map_of_injective [U.Faithful] (adj : T ⊣ U)
    {X Y : Type v} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono (T.map f) := by
  have hmono : Mono (U.map (T.map f)) :=
    (mono_iff_injective _).mpr
      (Adjunction.injective_rightAdjoint_leftAdjoint_map_of_injective adj f hf)
  exact U.mono_of_mono_map hmono

end Remarks

/-! ### Admissibility of `Type u` and `ModuleCat.{u} R` -/

section ConcreteInstances

/-- The category `Type u` of sets in universe `u` is admissible, witnessed by the identity
adjunction `𝟭 (Type u) ⊣ 𝟭 (Type u)`, carrier `ULift.{u} Bool`, and singleton support `{t}`. -/
instance instIsAdmissibleCategoryType : IsAdmissibleCategory (Type u) where
  exists_admissible_adjunction := by
    refine ⟨𝟭 (Type u), 𝟭 (Type u), inferInstance, CategoryTheory.Adjunction.id,
      ⟨ULift.{u} Bool, inferInstanceAs (Nontrivial (ULift.{u} Bool))⟩,
      fun X t ↦ ⟨{t}, Set.finite_singleton t, ?_, ?_⟩⟩
    · rw [memFreeSubset_iff]
      exact ⟨⟨t, Set.mem_singleton t⟩, rfl⟩
    · intro Z _ hZ
      rw [memFreeSubset_iff] at hZ
      rcases hZ with ⟨⟨z, hz⟩, rfl⟩
      exact Set.singleton_subset_iff.mpr hz

/-- The category `ModuleCat.{u} R` of left `R`-modules over a nontrivial ring `R` is admissible,
witnessed by the free-forgetful adjunction `ModuleCat.adj R : ModuleCat.free R ⊣ forget _`,
regular module `ModuleCat.of R R`, and finite support `(t.support : Set X)` of `t : X →₀ R`. -/
instance instIsAdmissibleCategoryModuleCat (R : Type u) [Ring R] [Nontrivial R] :
    IsAdmissibleCategory (ModuleCat.{u} R) where
  exists_admissible_adjunction := by
    refine ⟨forget (ModuleCat.{u} R), ModuleCat.free R, inferInstance, ModuleCat.adj R,
      ⟨ModuleCat.of R R, inferInstanceAs (Nontrivial R)⟩, fun X t ↦ ?_⟩
    let t₀ : X →₀ R := t
    refine ⟨(t₀.support : Set X), t₀.support.finite_toSet, ?_, ?_⟩
    · rw [memFreeSubset_iff]
      refine ⟨t₀.subtypeDomain (· ∈ (t₀.support : Set X)), ?_⟩
      change Finsupp.mapDomain (Subtype.val : ↥(t₀.support : Set X) → X)
        (t₀.subtypeDomain (· ∈ (t₀.support : Set X))) = t₀
      ext x
      by_cases hx : x ∈ (t₀.support : Set X)
      · exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective
          (t₀.subtypeDomain (· ∈ (t₀.support : Set X))) ⟨x, hx⟩
      · have hnot : x ∉ Subtype.val ''
            ((t₀.subtypeDomain (· ∈ (t₀.support : Set X))).support :
              Set ↥(t₀.support : Set X)) := by
          rintro ⟨⟨y, hy⟩, -, rfl⟩
          exact hx hy
        have hzero :
            Finsupp.mapDomain (Subtype.val : ↥(t₀.support : Set X) → X)
              (t₀.subtypeDomain (· ∈ (t₀.support : Set X))) x = 0 :=
          Finsupp.mapDomain_of_notMem_image_support hnot
        have htx : t₀ x = 0 := by
          simpa [Finsupp.mem_support_iff] using hx
        exact hzero.trans htx.symm
    · intro Z _ hZ x hx
      rw [memFreeSubset_iff] at hZ
      rcases hZ with ⟨s, hs⟩
      let s₀ : ↥Z →₀ R := s
      have hs' : Finsupp.mapDomain (Subtype.val : ↥Z → X) s₀ = t₀ := hs
      have hne : t₀ x ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hsx : Finsupp.mapDomain (Subtype.val : ↥Z → X) s₀ x ≠ 0 := by
        rwa [hs']
      obtain ⟨⟨z, hz⟩, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero hsx
      exact hz

end ConcreteInstances

/-! ### Left, Right, and Two-Sided Invariant Systems -/

section InvariantSystems

variable {I : Type u₁} [Category.{v₁} I]

/-- Definition 2.6 (TeX label `de:inv`, `main.tex:430-438`): a *left invariant system* on a category
`I` is a family of finite, nonempty subsets `S i j ⊆ (i ⟶ j)` such that diagrammatic
post-composition `(· ≫ f)` with any morphism `f : j ⟶ k` maps `S i j` bijectively onto `S i k`
(corresponding to left composition in functional order). -/
structure IsLeftInvariantSystem (S : ∀ i j : I, Set (i ⟶ j)) : Prop where
  /-- Every subset `S i j` is finite. -/
  finite : ∀ i j : I, (S i j).Finite
  /-- Every subset `S i j` is nonempty. -/
  nonempty : ∀ i j : I, (S i j).Nonempty
  /-- Post-composition `(· ≫ f)` with `f : j ⟶ k` sends `S i j` bijectively onto `S i k`. -/
  bijOn_comp_right : ∀ {i j k : I} (f : j ⟶ k), Set.BijOn (· ≫ f) (S i j) (S i k)

@[simp, grind =]
theorem isLeftInvariantSystem_iff (S : ∀ i j : I, Set (i ⟶ j)) :
    IsLeftInvariantSystem S ↔
      (∀ i j : I, (S i j).Finite) ∧
      (∀ i j : I, (S i j).Nonempty) ∧
      (∀ {i j k : I} (f : j ⟶ k), Set.BijOn (· ≫ f) (S i j) (S i k)) :=
  ⟨fun h ↦ ⟨h.finite, h.nonempty, h.bijOn_comp_right⟩,
    fun ⟨hf, hn, hb⟩ ↦ ⟨hf, hn, hb⟩⟩

/-- Definition 2.6 (TeX label `de:inv`, `main.tex:430-438`): a *right invariant system* on a
category `I` is a family of finite, nonempty subsets `S i j ⊆ (i ⟶ j)` such that diagrammatic
pre-composition `(f ≫ ·)` with any morphism `f : k ⟶ i` maps `S i j` bijectively onto `S k j`
(corresponding to right composition in functional order). -/
structure IsRightInvariantSystem (S : ∀ i j : I, Set (i ⟶ j)) : Prop where
  /-- Every subset `S i j` is finite. -/
  finite : ∀ i j : I, (S i j).Finite
  /-- Every subset `S i j` is nonempty. -/
  nonempty : ∀ i j : I, (S i j).Nonempty
  /-- Pre-composition `(f ≫ ·)` with `f : k ⟶ i` sends `S i j` bijectively onto `S k j`. -/
  bijOn_comp_left : ∀ {i j k : I} (f : k ⟶ i), Set.BijOn (f ≫ ·) (S i j) (S k j)

@[simp, grind =]
theorem isRightInvariantSystem_iff (S : ∀ i j : I, Set (i ⟶ j)) :
    IsRightInvariantSystem S ↔
      (∀ i j : I, (S i j).Finite) ∧
      (∀ i j : I, (S i j).Nonempty) ∧
      (∀ {i j k : I} (f : k ⟶ i), Set.BijOn (f ≫ ·) (S i j) (S k j)) :=
  ⟨fun h ↦ ⟨h.finite, h.nonempty, h.bijOn_comp_left⟩,
    fun ⟨hf, hn, hb⟩ ↦ ⟨hf, hn, hb⟩⟩

/-- Definition 2.6 (TeX label `de:inv`, `main.tex:430-438`): an *invariant system* on a category `I`
is a family `S : ∀ i j : I, Set (i ⟶ j)` that is both a left invariant system and a right
invariant system. -/
structure IsInvariantSystem (S : ∀ i j : I, Set (i ⟶ j)) : Prop
    extends IsLeftInvariantSystem S, IsRightInvariantSystem S

@[simp, grind =]
theorem isInvariantSystem_iff (S : ∀ i j : I, Set (i ⟶ j)) :
    IsInvariantSystem S ↔ IsLeftInvariantSystem S ∧ IsRightInvariantSystem S :=
  ⟨fun h ↦ ⟨h.toIsLeftInvariantSystem, h.toIsRightInvariantSystem⟩,
    fun ⟨hl, hr⟩ ↦ { toIsLeftInvariantSystem := hl, bijOn_comp_left := hr.bijOn_comp_left }⟩

/-- Bundled *invariant system* (Definition 2.6, TeX label `de:inv`, `main.tex:430-438`) on a
category `I`, consisting of finite nonempty hom-subsets `homSet i j ⊆ (i ⟶ j)` stable bijectively
under both pre-composition and post-composition with arbitrary morphisms of `I`. -/
@[ext]
structure InvariantSystem (I : Type u₁) [Category.{v₁} I] where
  /-- The distinguished subset of morphisms `i ⟶ j` for each pair of objects `i, j : I`. -/
  homSet : ∀ i j : I, Set (i ⟶ j)
  /-- Two-sided invariance, finiteness, and nonemptiness of `homSet`. -/
  isInvariantSystem : IsInvariantSystem homSet

/-- A category `I` admits a bundled `InvariantSystem` if and only if there exists a family
`S : ∀ i j : I, Set (i ⟶ j)` satisfying `IsInvariantSystem S`. -/
theorem nonempty_invariantSystem_iff (I : Type u₁) [Category.{v₁} I] :
    Nonempty (InvariantSystem I) ↔ ∃ S : ∀ i j : I, Set (i ⟶ j), IsInvariantSystem S :=
  ⟨fun ⟨S⟩ ↦ ⟨S.homSet, S.isInvariantSystem⟩, fun ⟨S, hS⟩ ↦ ⟨⟨S, hS⟩⟩⟩

end InvariantSystems

section InvariantSystemBasic

variable {I : Type u₁} [Category.{v₁} I]

/-- Each hom-subset `S.homSet i j` of an invariant system is finite as a subtype. -/
instance InvariantSystem.instFiniteHomSet (S : InvariantSystem I) (i j : I) :
    Finite ↥(S.homSet i j) :=
  (S.isInvariantSystem.finite i j).to_subtype

/-- Each hom-subset `S.homSet i j` of an invariant system is nonempty as a subtype. -/
instance InvariantSystem.instNonemptyHomSet (S : InvariantSystem I) (i j : I) :
    Nonempty ↥(S.homSet i j) :=
  (S.isInvariantSystem.nonempty i j).to_subtype

/-- Every hom-type `i ⟶ j` of a category equipped with an invariant system is nonempty. -/
theorem InvariantSystem.nonempty_hom (S : InvariantSystem I) (i j : I) : Nonempty (i ⟶ j) :=
  ⟨(S.isInvariantSystem.nonempty i j).some⟩

/-- Any nonempty category admitting an invariant system is connected. -/
theorem InvariantSystem.isConnected (S : InvariantSystem I) [Nonempty I] : IsConnected I :=
  IsConnected.of_constant_of_preserves_morphisms fun _ h i j ↦ h (S.nonempty_hom i j).some

/-- Post-composition `(· ≫ f)` with `f : j ⟶ k` maps `S.homSet i j` bijectively onto
`S.homSet i k`. -/
theorem InvariantSystem.bijOn_comp_right (S : InvariantSystem I) {i j k : I} (f : j ⟶ k) :
    Set.BijOn (· ≫ f) (S.homSet i j) (S.homSet i k) :=
  S.isInvariantSystem.bijOn_comp_right f

/-- Pre-composition `(f ≫ ·)` with `f : k ⟶ i` maps `S.homSet i j` bijectively onto
`S.homSet k j`. -/
theorem InvariantSystem.bijOn_comp_left (S : InvariantSystem I) {i j k : I} (f : k ⟶ i) :
    Set.BijOn (f ≫ ·) (S.homSet i j) (S.homSet k j) :=
  S.isInvariantSystem.bijOn_comp_left f

/-- An invariant system is closed under composition of morphisms: if `f ∈ S.homSet i j` and
`g ∈ S.homSet j k`, then `f ≫ g ∈ S.homSet i k`. -/
theorem InvariantSystem.comp_mem (S : InvariantSystem I) {i j k : I} {f : i ⟶ j} {g : j ⟶ k}
    (hf : f ∈ S.homSet i j) (hg : g ∈ S.homSet j k) :
    f ≫ g ∈ S.homSet i k := by
  obtain ⟨g', hg', hgg'⟩ := (S.bijOn_comp_left f).surjOn ((S.bijOn_comp_right g).mapsTo hf)
  have hge : g' = g := (S.bijOn_comp_left f).injOn hg' hg hgg'
  exact hgg' ▸ (S.bijOn_comp_left f).mapsTo (hge ▸ hg')

/-- All hom-subsets `S.homSet i j` of an invariant system have the same `Nat.card`. -/
theorem InvariantSystem.natCard_homSet_eq (S : InvariantSystem I) (i j i' j' : I) :
    Nat.card ↥(S.homSet i j) = Nat.card ↥(S.homSet i' j') := by
  obtain ⟨f⟩ := S.nonempty_hom j j'
  obtain ⟨g⟩ := S.nonempty_hom i' i
  have h₁ : Nat.card ↥(S.homSet i j) = Nat.card ↥(S.homSet i j') :=
    Nat.card_congr ((S.bijOn_comp_right f).equiv)
  have h₂ : Nat.card ↥(S.homSet i j') = Nat.card ↥(S.homSet i' j') :=
    Nat.card_congr ((S.bijOn_comp_left g).equiv)
  exact h₁.trans h₂

end InvariantSystemBasic

section InvariantSystemCard

variable {I : Type u₁} [Category.{v₁} I] [Nonempty I] (S : InvariantSystem I)

/-- The common finite cardinality of the hom-subsets `S.homSet i j` of an invariant system on a
nonempty category `I`. -/
@[expose] noncomputable def InvariantSystem.card : ℕ :=
  Nat.card ↥(S.homSet (Classical.arbitrary I) (Classical.arbitrary I))

/-- Unfolding equation for `InvariantSystem.card`. -/
theorem InvariantSystem.card_def :
    S.card = Nat.card ↥(S.homSet (Classical.arbitrary I) (Classical.arbitrary I)) :=
  rfl

/-- Every hom-subset `S.homSet i j` of an invariant system on a nonempty category `I` has
cardinality `S.card`. -/
@[grind =]
theorem InvariantSystem.natCard_homSet (i j : I) :
    Nat.card ↥(S.homSet i j) = S.card :=
  S.natCard_homSet_eq i j (Classical.arbitrary I) (Classical.arbitrary I)

/-- The cardinality `S.card` of an invariant system on a nonempty category is strictly positive. -/
theorem InvariantSystem.card_pos : 0 < S.card := by
  rw [S.card_def]
  exact Nat.card_pos

/-- On a nonempty category `I`, an invariant system `S` has `S.card = 1` if and only if every
hom-subset `S.homSet i j` is a subsingleton. -/
theorem InvariantSystem.card_eq_one_iff :
    S.card = 1 ↔ ∀ i j : I, (S.homSet i j).Subsingleton := by
  constructor
  · intro h i j
    have hcard : Nat.card ↥(S.homSet i j) = 1 := (S.natCard_homSet i j).trans h
    have hsub : Subsingleton ↥(S.homSet i j) := (Nat.card_eq_one_iff_unique.mp hcard).1
    intro f hf g hg
    exact congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨f, hf⟩ ⟨g, hg⟩)
  · intro h
    let i₀ : I := Classical.arbitrary I
    have : Subsingleton ↥(S.homSet i₀ i₀) :=
      ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ Subtype.ext (h i₀ i₀ hf hg)⟩
    rw [← S.natCard_homSet i₀ i₀]
    exact Nat.card_unique

end InvariantSystemCard

end Papers.arxiv_0902_4012
