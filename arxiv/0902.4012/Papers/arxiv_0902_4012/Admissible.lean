module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Chirvasitu, "When is the diagonal functor Frobenius?", arXiv:0902.4012 (v2),
https://arxiv.org/abs/0902.4012v2. Original paper copyright (c) 2009 Alexandru Chirvasitu, licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.CategoryTheory.Adjunction.FrobeniusShapes
public import Papers.arxiv_0902_4012.Defs

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.Set.Card

/-!
# Invariant Systems on Admissible Frobenius Diagram Shapes

This module formalizes the existence of two-sided invariant systems on connected Frobenius diagram
shapes in admissible categories from Section 2 of Alexandru Chirvasitu, *When is the diagonal
functor Frobenius?* (`arXiv:0902.4012v2`).

We first prove that when `(U : C ⥤ Type v)` and `(T : Type v ⥤ C)` satisfy the finite-support
minimality axiom of an admissible category, any smallest finite supporting subset `Y ⊆ X` of an
element `t : U.obj (T.obj X)` is contained in *every* (not necessarily finite) subset `W ⊆ X`
supporting `t`. Next, we establish strong connectivity (`Nonempty (i ⟶ j)` for all `i, j : I`) of
any small connected `C`-Frobenius diagram shape `I` in an admissible category `C`, and apply
corepresentable free diagrams `coyoneda.obj (Opposite.op i) ⋙ T` to construct a bundled two-sided
`InvariantSystem I` on `I`.

## Main declarations

* `Papers.arxiv_0902_4012.MemFreeSubset.subset_of_minimal_finite`: arbitrary-subset minimality of
  smallest finite supporting subsets in admissible free-forgetful adjunctions.
* `Papers.arxiv_0902_4012.IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory`: every small
  connected Frobenius diagram shape in an admissible category is strongly connected.
* `Papers.arxiv_0902_4012.IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory`,
  `Papers.arxiv_0902_4012.IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory`:
  every small connected Frobenius diagram shape in an admissible category admits an invariant
  system.

## Source correspondence

* Definition 2.1 (TeX label `de:adm`, `main.tex:276-291`), arbitrary-subset minimality of finite
  supports — `Papers.arxiv_0902_4012.MemFreeSubset.subset_of_minimal_finite`.
* Lemma 2.4 (TeX label `le:strcon`, `main.tex:367-371`) and Remark 2.5 (TeX label `re:noninit`,
  `main.tex:401-405`) —
  `Papers.arxiv_0902_4012.IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory`
  (deduced via `CategoryTheory.nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial` and
  `Papers.arxiv_0902_4012.IsAdmissibleCategory.exists_not_isInitial`).
* Theorem 2.7 (TeX label `th:Frob>inv`, `main.tex:470-474`) —
  `Papers.arxiv_0902_4012.IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory`,
  `Papers.arxiv_0902_4012.IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory`.
-/

public section

namespace Papers.arxiv_0902_4012

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Opposite

universe v u

/-! ### Arbitrary-Subset Minimality of Finite Supports -/

section MinimalSupport

variable {C : Type u} [Category.{v} C]

/-- If `(U : C ⥤ Type v)` and `(T : Type v ⥤ C)` admit smallest finite supporting subsets for all
elements of free objects, then any finite subset `Y ⊆ X` that is minimal among *finite* subsets
supporting `t : U.obj (T.obj X)` is contained in *every* subset `W ⊆ X` supporting `t`. -/
theorem MemFreeSubset.subset_of_minimal_finite {U : C ⥤ Type v} {T : Type v ⥤ C}
    (hSupp : ∀ (X : Type v) (t : U.obj (T.obj X)),
      ∃ Y : Set X, Y.Finite ∧ MemFreeSubset U T Y t ∧
        ∀ Z : Set X, Z.Finite → MemFreeSubset U T Z t → Y ⊆ Z)
    {X : Type v} {t : U.obj (T.obj X)} {Y : Set X}
    (hMin : ∀ Z : Set X, Z.Finite → MemFreeSubset U T Z t → Y ⊆ Z)
    {W : Set X} (hW : MemFreeSubset U T W t) :
    Y ⊆ W := by
  obtain ⟨s, rfl⟩ := (memFreeSubset_iff U T W t).mp hW
  obtain ⟨YW, hYWFin, hYWMem, -⟩ := hSupp ↥W s
  have hImgFin : ((Subtype.val : ↥W → X) '' YW).Finite := hYWFin.image Subtype.val
  have hImgMem :
      MemFreeSubset U T ((Subtype.val : ↥W → X) '' YW)
        (U.map (T.map (TypeCat.ofHom (Subtype.val : ↥W → X))) s) :=
    hYWMem.image (Subtype.val : ↥W → X)
  exact (hMin _ hImgFin hImgMem).trans (Subtype.coe_image_subset W YW)

end MinimalSupport

/-! ### Strong Connectivity and Existence of Invariant Systems -/

section AdmissibleFrobenius

/-- Lemma 2.4 (TeX label `le:strcon`, `main.tex:367-371`): in an admissible category `C`, every
small connected `C`-Frobenius category `I` is strongly connected, i.e., `Nonempty (i ⟶ j)` holds
for every pair of objects `i, j : I`. -/
theorem IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory
    {C : Type u} [Category.{v} C] [IsAdmissibleCategory C]
    {I : Type v} [SmallCategory I] [IsConnected I] [IsFrobeniusCategory C I]
    (i j : I) : Nonempty (i ⟶ j) :=
  nonempty_hom_of_isFrobeniusCategory_of_exists_not_isInitial
    (IsAdmissibleCategory.exists_not_isInitial C) i j

private lemma bijOn_of_image_supseteq_of_ncard_eq {α β : Type v} {s : Set α} {t : Set β}
    {f : α → β} (hs : s.Finite) (hsub : t ⊆ f '' s) (hcard : t.ncard = s.ncard) :
    Set.BijOn f s t := by
  have himg : f '' s = t :=
    (Set.eq_of_subset_of_ncard_le hsub (hcard ▸ Set.ncard_image_le hs) (hs.image f)).symm
  have hinj : Set.InjOn f s :=
    (Set.ncard_image_iff hs).mp ((congrArg Set.ncard himg).trans hcard)
  exact ⟨Set.mapsTo_iff_image_subset.mpr himg.subset, hinj, himg.symm.subset⟩

private lemma punit_hom_eq_of_unit_apply {D : Type u} [Category.{v} D]
    {U : D ⥤ Type v} {T : Type v ⥤ D} (adj : T ⊣ U) {c : D}
    {f g : T.obj PUnit.{v + 1} ⟶ c}
    (h : U.map f (adj.unit.app PUnit.{v + 1} PUnit.unit) =
      U.map g (adj.unit.app PUnit.{v + 1} PUnit.unit)) :
    f = g := by
  apply (adj.homEquiv PUnit.{v + 1} c).injective
  ext ⟨⟩
  change (adj.unit.app PUnit.{v + 1} ≫ U.map f) PUnit.unit =
    (adj.unit.app PUnit.{v + 1} ≫ U.map g) PUnit.unit
  simpa only [types_comp_apply] using h

@[simps]
private def coyonedaPUnitCocone {I : Type v} [SmallCategory I] (i : I) :
    Cocone (coyoneda.obj (op i)) where
  pt := PUnit.{v + 1}
  ι := { app := fun j ↦ TypeCat.ofHom fun (_ : i ⟶ j) ↦ PUnit.unit }

private def isColimitCoyonedaPUnitCocone {I : Type v} [SmallCategory I] (i : I) :
    IsColimit (coyonedaPUnitCocone i) where
  desc s := TypeCat.ofHom fun _ ↦ s.ι.app i (𝟙 i)
  fac s j := by
    ext f
    change s.ι.app i (𝟙 i) = s.ι.app j f
    simpa only [types_comp_apply, TypeCat.ofHom_apply, Functor.flip_obj_map, yoneda_map_app,
      id_comp] using ConcreteCategory.congr_hom (s.w f).symm (𝟙 i)
  uniq s m hm := by
    ext ⟨⟩
    change (TypeCat.ofHom (fun (_ : i ⟶ i) ↦ PUnit.unit) ≫ m) (𝟙 i) = s.ι.app i (𝟙 i)
    exact ConcreteCategory.congr_hom (hm i) (𝟙 i)

private noncomputable def freeCoyonedaColimitIso {C : Type u} [Category.{v} C]
    (T : Type v ⥤ C) [T.IsLeftAdjoint] {I : Type v} [SmallCategory I] (i : I) :
    T.obj PUnit.{v + 1} ≅ colimit (coyoneda.obj (op i) ⋙ T) :=
  (isColimitOfPreserves T (isColimitCoyonedaPUnitCocone i)).coconePointUniqueUpToIso
    (colimit.isColimit (coyoneda.obj (op i) ⋙ T))

private lemma map_comp_freeCoyonedaColimitIso_hom {C : Type u} [Category.{v} C]
    (T : Type v ⥤ C) [T.IsLeftAdjoint] {I : Type v} [SmallCategory I] (i k : I) :
    T.map (TypeCat.ofHom fun (_ : i ⟶ k) ↦ PUnit.unit) ≫ (freeCoyonedaColimitIso T i).hom =
      colimit.ι (coyoneda.obj (op i) ⋙ T) k :=
  (isColimitOfPreserves T (isColimitCoyonedaPUnitCocone i)).comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (coyoneda.obj (op i) ⋙ T)) k

private lemma freeCoyonedaColimitIso_hom_colimMap {C : Type u} [Category.{v} C]
    (T : Type v ⥤ C) [T.IsLeftAdjoint] {I : Type v} [SmallCategory I] {i j : I} (f : i ⟶ j) :
    (freeCoyonedaColimitIso T j).hom ≫
        colimMap (Functor.whiskerRight (coyoneda.map f.op) T) =
      (freeCoyonedaColimitIso T i).hom := by
  refine (isColimitOfPreserves T (isColimitCoyonedaPUnitCocone j)).hom_ext fun k ↦ ?_
  change T.map (TypeCat.ofHom fun (_ : j ⟶ k) ↦ PUnit.unit) ≫
      ((freeCoyonedaColimitIso T j).hom ≫
        colimMap (Functor.whiskerRight (coyoneda.map f.op) T)) =
    T.map (TypeCat.ofHom fun (_ : j ⟶ k) ↦ PUnit.unit) ≫ (freeCoyonedaColimitIso T i).hom
  rw [← assoc, map_comp_freeCoyonedaColimitIso_hom T j k, ι_colimMap]
  have hfun :
      TypeCat.ofHom (fun (g : j ⟶ k) ↦ f ≫ g) ≫
          TypeCat.ofHom (fun (_ : i ⟶ k) ↦ PUnit.unit) =
        TypeCat.ofHom (fun (_ : j ⟶ k) ↦ PUnit.unit) := rfl
  change T.map (TypeCat.ofHom fun (g : j ⟶ k) ↦ f ≫ g) ≫ colimit.ι (coyoneda.obj (op i) ⋙ T) k =
    T.map (TypeCat.ofHom fun (_ : j ⟶ k) ↦ PUnit.unit) ≫ (freeCoyonedaColimitIso T i).hom
  rw [← hfun, T.map_comp, assoc, map_comp_freeCoyonedaColimitIso_hom T i k]

private lemma nonempty_empty_punit_iso_of_mem_empty_free {C : Type u} [Category.{v} C]
    [HasLimits C] {U : C ⥤ Type v} {T : Type v ⥤ C} [U.Faithful] (adj : T ⊣ U)
    {I : Type v} [SmallCategory I] [IsConnected I] (i₀ : I)
    (eLim : T.obj PUnit.{v + 1} ≅ limit (coyoneda.obj (op i₀) ⋙ T))
    (hEmpty : ∀ j : I,
      MemFreeSubset U T (∅ : Set (i₀ ⟶ j))
        (U.map (eLim.hom ≫ limit.π (coyoneda.obj (op i₀) ⋙ T) j)
          (adj.unit.app PUnit.{v + 1} PUnit.unit))) :
    Nonempty (T.obj PEmpty.{v + 1} ≅ T.obj PUnit.{v + 1}) := by
  have := adj.isLeftAdjoint
  obtain ⟨hInitE⟩ := (Limits.Types.initial_iff_empty PEmpty.{v + 1}).mpr inferInstance
  let hInitTE : IsInitial (T.obj PEmpty.{v + 1}) := hInitE.isInitialObj T
  let F₀ : I ⥤ C := coyoneda.obj (op i₀) ⋙ T
  let ι (j : I) : T.obj PEmpty.{v + 1} ⟶ F₀.obj j :=
    T.map (TypeCat.ofHom (PEmpty.elim : PEmpty.{v + 1} → (i₀ ⟶ j)))
  have hMono (j : I) : Mono (ι j) :=
    Adjunction.mono_leftAdjoint_map_of_injective adj _ (fun x ↦ PEmpty.elim x)
  have hFactor : ∀ j : I, ∃ qj : T.obj PUnit.{v + 1} ⟶ T.obj PEmpty.{v + 1},
      qj ≫ ι j = eLim.hom ≫ limit.π F₀ j := by
    intro j
    obtain ⟨sSub, hsSub⟩ := (memFreeSubset_iff U T (∅ : Set (i₀ ⟶ j)) _).mp (hEmpty j)
    let eEmpty : PEmpty.{v + 1} ≅ ↥(∅ : Set (i₀ ⟶ j)) :=
      Equiv.toIso (Equiv.equivOfIsEmpty PEmpty.{v + 1} ↥(∅ : Set (i₀ ⟶ j)))
    let sj : U.obj (T.obj PEmpty.{v + 1}) := U.map (T.map eEmpty.inv) sSub
    have hsj : U.map (ι j) sj =
        U.map (eLim.hom ≫ limit.π F₀ j) (adj.unit.app PUnit.{v + 1} PUnit.unit) := by
      have hcomp : eEmpty.inv ≫ TypeCat.ofHom (PEmpty.elim : PEmpty.{v + 1} → (i₀ ⟶ j)) =
          TypeCat.ofHom (Subtype.val : ↥(∅ : Set (i₀ ⟶ j)) → (i₀ ⟶ j)) := by
        ext ⟨_, h⟩
        exact False.elim h
      dsimp [sj, ι]
      rw [← Functor.map_comp_apply, ← T.map_comp, hcomp, hsSub]
    let qj : T.obj PUnit.{v + 1} ⟶ T.obj PEmpty.{v + 1} :=
      (adj.homEquiv PUnit.{v + 1} (T.obj PEmpty.{v + 1})).symm (TypeCat.ofHom fun _ ↦ sj)
    refine ⟨qj, punit_hom_eq_of_unit_apply adj ?_⟩
    have hunit : U.map qj (adj.unit.app PUnit.{v + 1} PUnit.unit) = sj := by
      have h1 : adj.homEquiv PUnit.{v + 1} (T.obj PEmpty.{v + 1}) qj =
          TypeCat.ofHom fun _ ↦ sj := Equiv.apply_symm_apply _ _
      simpa only [CategoryTheory.Adjunction.homEquiv_unit, types_comp_apply,
        TypeCat.ofHom_apply] using ConcreteCategory.congr_hom h1 PUnit.unit
    rw [Functor.map_comp_apply, hunit, hsj]
  choose qf hqf using hFactor
  have hqConst : ∀ j : I, qf j = qf i₀ := fun j ↦
    constant_of_preserves_morphisms qf
      (fun j k g ↦ by
        have hιg : ι j ≫ F₀.map g = ι k := hInitTE.hom_ext _ _
        apply (cancel_mono (ι k)).mp
        rw [← hιg, ← assoc, hqf j, assoc, limit.w F₀ g, hιg, hqf k])
      j i₀
  let cEmpty : Cone F₀ :=
    { pt := T.obj PEmpty.{v + 1}
      π := { app := ι
             naturality := fun _ _ _ ↦ hInitTE.hom_ext _ _ } }
  refine ⟨{ hom := limit.lift F₀ cEmpty ≫ eLim.inv
            inv := qf i₀
            hom_inv_id := hInitTE.hom_ext _ _
            inv_hom_id := ?_ }⟩
  rw [← cancel_mono eLim.hom]
  apply limit.hom_ext
  intro j
  simp only [assoc, Iso.inv_hom_id_assoc, id_comp]
  rw [limit.lift_π cEmpty j]
  dsimp [cEmpty]
  rw [← hqConst j, hqf j]

/-- Theorem 2.7 (TeX label `th:Frob>inv`, `main.tex:470-474`): every small connected `C`-Frobenius
category `I` in an admissible category `C` admits a two-sided invariant system
`S : ∀ i j : I, Set (i ⟶ j)` of finite nonempty hom-subsets. -/
theorem IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory
    {C : Type u} [Category.{v} C] [IsAdmissibleCategory C]
    {I : Type v} [SmallCategory I] [IsConnected I] [IsFrobeniusCategory C I] :
    ∃ S : ∀ i j : I, Set (i ⟶ j), IsInvariantSystem S := by
  obtain ⟨U, T, hFaith, adj, hc, hSupp⟩ :=
    IsAdmissibleCategory.exists_admissible_adjunction (C := C)
  have := adj.isLeftAdjoint
  obtain ⟨eFrob⟩ :=
    (isFrobeniusCategory_iff_nonempty_colim_iso_lim (C := C) (I := I)).mp inferInstance
  let α (i : I) : T.obj PUnit.{v + 1} ≅ colimit (coyoneda.obj (op i) ⋙ T) :=
    freeCoyonedaColimitIso T i
  let eLim (i : I) : T.obj PUnit.{v + 1} ≅ limit (coyoneda.obj (op i) ⋙ T) :=
    α i ≪≫ eFrob.app (coyoneda.obj (op i) ⋙ T)
  let ψ (i j : I) : T.obj PUnit.{v + 1} ⟶ T.obj (i ⟶ j) :=
    (eLim i).hom ≫ limit.π (coyoneda.obj (op i) ⋙ T) j
  let one : U.obj (T.obj PUnit.{v + 1}) := adj.unit.app PUnit.{v + 1} PUnit.unit
  let x (i j : I) : U.obj (T.obj (i ⟶ j)) := U.map (ψ i j) one
  let S (i j : I) : Set (i ⟶ j) := Classical.choose (hSupp (i ⟶ j) (x i j))
  have hS_spec (i j : I) :
      (S i j).Finite ∧ MemFreeSubset U T (S i j) (x i j) ∧
        ∀ Z : Set (i ⟶ j), Z.Finite → MemFreeSubset U T Z (x i j) → S i j ⊆ Z :=
    Classical.choose_spec (hSupp (i ⟶ j) (x i j))
  have hS_fin (i j : I) : (S i j).Finite := (hS_spec i j).1
  have hS_mem (i j : I) : MemFreeSubset U T (S i j) (x i j) := (hS_spec i j).2.1
  have hS_min (i j : I) :
      ∀ Z : Set (i ⟶ j), Z.Finite → MemFreeSubset U T Z (x i j) → S i j ⊆ Z :=
    (hS_spec i j).2.2
  have hψ_right {i j k : I} (g : j ⟶ k) :
      ψ i j ≫ T.map (TypeCat.ofHom (· ≫ g)) = ψ i k := by
    dsimp [ψ]
    rw [assoc]
    exact congrArg ((eLim i).hom ≫ ·) (limit.w (coyoneda.obj (op i) ⋙ T) g)
  have hψ_left {i j k : I} (f : i ⟶ j) :
      ψ j k ≫ T.map (TypeCat.ofHom (f ≫ ·)) = ψ i k := by
    have hnat :
        colimMap (Functor.whiskerRight (coyoneda.map f.op) T) ≫
            eFrob.hom.app (coyoneda.obj (op i) ⋙ T) =
          eFrob.hom.app (coyoneda.obj (op j) ⋙ T) ≫
            limMap (Functor.whiskerRight (coyoneda.map f.op) T) :=
      eFrob.hom.naturality (Functor.whiskerRight (coyoneda.map f.op) T)
    have hfStar : T.map (TypeCat.ofHom (f ≫ ·)) =
        (Functor.whiskerRight (coyoneda.map f.op) T).app k := rfl
    dsimp [ψ, eLim, α]
    rw [hfStar, assoc, ← limMap_π (Functor.whiskerRight (coyoneda.map f.op) T) k,
      assoc (freeCoyonedaColimitIso T j).hom, ← assoc (eFrob.hom.app _), ← hnat]
    simp only [← assoc, freeCoyonedaColimitIso_hom_colimMap T f]
  have hSub_right {i j k : I} (g : j ⟶ k) : S i k ⊆ (· ≫ g) '' S i j := by
    have hx : U.map (T.map (TypeCat.ofHom (· ≫ g))) (x i j) = x i k := by
      dsimp [x]
      rw [← Functor.map_comp_apply, hψ_right g]
    have hmem : MemFreeSubset U T ((· ≫ g) '' S i j) (x i k) :=
      hx ▸ (hS_mem i j).image (· ≫ g)
    exact hS_min i k _ ((hS_fin i j).image (· ≫ g)) hmem
  have hSub_left {i j k : I} (f : i ⟶ j) : S i k ⊆ (f ≫ ·) '' S j k := by
    have hx : U.map (T.map (TypeCat.ofHom (f ≫ ·))) (x j k) = x i k := by
      dsimp [x]
      rw [← Functor.map_comp_apply, hψ_left f]
    have hmem : MemFreeSubset U T ((f ≫ ·) '' S j k) (x i k) :=
      hx ▸ (hS_mem j k).image (f ≫ ·)
    exact hS_min i k _ ((hS_fin j k).image (f ≫ ·)) hmem
  have hCard_le_right (i j k : I) : (S i k).ncard ≤ (S i j).ncard := by
    obtain ⟨g⟩ := IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory (C := C) j k
    exact (Set.ncard_le_ncard (hSub_right g) ((hS_fin i j).image (· ≫ g))).trans
      (Set.ncard_image_le (hS_fin i j))
  have hCard_le_left (i j k : I) : (S i k).ncard ≤ (S j k).ncard := by
    obtain ⟨f⟩ := IsAdmissibleCategory.nonempty_hom_of_isFrobeniusCategory (C := C) i j
    exact (Set.ncard_le_ncard (hSub_left f) ((hS_fin j k).image (f ≫ ·))).trans
      (Set.ncard_image_le (hS_fin j k))
  have hCard_right_eq (i j k : I) : (S i k).ncard = (S i j).ncard :=
    le_antisymm (hCard_le_right i j k) (hCard_le_right i k j)
  have hCard_left_eq (i j k : I) : (S i k).ncard = (S j k).ncard :=
    le_antisymm (hCard_le_left i j k) (hCard_le_left j i k)
  have hCard_eq (i j i' j' : I) : (S i j).ncard = (S i' j').ncard :=
    (hCard_right_eq i j' j).trans (hCard_left_eq i i' j')
  have hBij_right {i j k : I} (g : j ⟶ k) : Set.BijOn (· ≫ g) (S i j) (S i k) :=
    bijOn_of_image_supseteq_of_ncard_eq (hS_fin i j) (hSub_right g) (hCard_right_eq i j k)
  have hBij_left {i j k : I} (f : k ⟶ i) : Set.BijOn (f ≫ ·) (S i j) (S k j) :=
    bijOn_of_image_supseteq_of_ncard_eq (hS_fin i j) (hSub_left f) (hCard_left_eq k i j)
  have hNonempty : ∀ i j : I, (S i j).Nonempty := by
    intro i j
    rw [Set.nonempty_iff_ne_empty]
    intro hijEmpty
    have hAllEmpty : ∀ k : I, S i k = ∅ := fun k ↦ by
      have hncard : (S i k).ncard = 0 := by
        rw [hCard_eq i k i j, hijEmpty, Set.ncard_empty]
      exact (Set.ncard_eq_zero (hS_fin i k)).mp hncard
    have hMemEmpty : ∀ k : I, MemFreeSubset U T (∅ : Set (i ⟶ k)) (x i k) := fun k ↦
      hAllEmpty k ▸ hS_mem i k
    obtain ⟨eIso⟩ := nonempty_empty_punit_iso_of_mem_empty_free adj i (eLim i) hMemEmpty
    exact (Adjunction.isEmpty_iso_leftAdjoint_of_isEmpty_of_nonempty adj hc
      PEmpty.{v + 1} PUnit.{v + 1}).false eIso
  refine ⟨S, ?_⟩
  rw [isInvariantSystem_iff, isLeftInvariantSystem_iff, isRightInvariantSystem_iff]
  exact ⟨⟨hS_fin, hNonempty, fun f ↦ hBij_right f⟩, ⟨hS_fin, hNonempty, fun f ↦ hBij_left f⟩⟩

/-- Bundled form of Theorem 2.7 (TeX label `th:Frob>inv`, `main.tex:470-474`): every small
connected `C`-Frobenius category `I` in an admissible category `C` admits a bundled two-sided
`InvariantSystem I`. -/
theorem IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory
    {C : Type u} [Category.{v} C] [IsAdmissibleCategory C]
    {I : Type v} [SmallCategory I] [IsConnected I] [IsFrobeniusCategory C I] :
    Nonempty (InvariantSystem I) :=
  (nonempty_invariantSystem_iff I).mpr
    (IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory (C := C) (I := I))

end AdmissibleFrobenius

end Papers.arxiv_0902_4012
