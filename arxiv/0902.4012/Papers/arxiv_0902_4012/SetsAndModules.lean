module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Chirvasitu, "When is the diagonal functor Frobenius?", arXiv:0902.4012 (v2),
https://arxiv.org/abs/0902.4012v2. Original paper copyright (c) 2009 Alexandru Chirvasitu, licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.CategoryTheory.Adjunction.FrobeniusShapes
public import Mathlib.CategoryTheory.Sums.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_0902_4012.Defs

import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Papers.arxiv_0902_4012.Admissible
import Papers.arxiv_0902_4012.EnvelopingGroupoid

/-!
# Frobenius Categories and Monoids in Sets and Module Categories

This module formalizes the complete characterizations of ${\bf Set}$-Frobenius and
${}_R\mathcal M$-Frobenius small categories, discrete categories, groups, and monoids from the
Introduction and Section 3 of Alexandru Chirvasitu, *When is the diagonal functor Frobenius?*
(`arXiv:0902.4012v2`), over an arbitrary (not necessarily commutative) ring `R`.

1. **Sets (`Type u`)**: `Discrete J` is Frobenius in `Type u` iff `Nonempty (Unique J)`;
   `SingleObj G` is Frobenius in `Type u` iff `Subsingleton G`; a small category `I` is Frobenius
   in `Type u` iff `I` is connected and admits a two-sided `InvariantSystem` of singletons; and a
   monoid `M` is Frobenius in `Type u` iff it contains a two-sided absorbing element `a`.
2. **Left `R`-modules (`ModuleCat.{u} R` for any `[Ring R]`)**: over `[Subsingleton R]`, every
   small category is Frobenius in `ModuleCat.{u} R`; over `[Nontrivial R]`, `SingleObj G` is
   Frobenius iff `G` is finite and `IsUnit (Nat.card G : R)`, a small category `I` is Frobenius iff
   `ConnectedComponents I` is finite and each component `j.Component` admits an `InvariantSystem`
   whose hom-set cardinalities are units in `R`, and a monoid `M` is Frobenius iff it contains a
   finite nonempty bijectively invariant subset `S` with `IsUnit (Nat.card ↥S : R)`.
3. **Concrete non-vacuity and separation benchmarks**: canonical invariant system
   `InvariantSystem.withOneGroup G` on `SingleObj (WithOne G)` for finite groups `G`, separation of
   `WithOne (Multiplicative (ZMod 2))` across the non-commutative ring
   `Matrix (Fin 2) (Fin 2) (ZMod 3)`, `ZMod 2`, and `Type 0`, and positive/negative benchmarks on
   the disconnected 2-component category
   `SingleObj (Multiplicative (ZMod 2)) ⊕ SingleObj (WithOne PUnit.{1})`.

## Main declarations

* `Papers.arxiv_0902_4012.isFrobeniusCategory_type_discrete_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_singleObj_group_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_exists_singleton`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_natCard_eq_one`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_card_eq_one`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_singleObj_monoid_iff`: `Type u`
  characterizations.
* `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_of_subsingleton`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_discrete_iff_or_subsingleton`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_group_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_group_iff_or_subsingleton`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_of_isConnected_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff_card`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff_or_subsingleton`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_monoid_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_monoid_iff_or_subsingleton`:
  `ModuleCat.{u} R` characterizations over arbitrary (possibly non-commutative) rings `R`.
* `Papers.arxiv_0902_4012.InvariantSystem.withOneGroup`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_singleObj_withOne_iff_singleObj_group`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_sum_of_isConnected_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_matrix_zmod3_withOne_zmod2`,
  `Papers.arxiv_0902_4012.not_isFrobeniusCategory_moduleCat_zmod2_withOne_zmod2`,
  `Papers.arxiv_0902_4012.not_isFrobeniusCategory_type_withOne_zmod2`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_zmod3_sum_example`,
  `Papers.arxiv_0902_4012.not_isFrobeniusCategory_moduleCat_zmod2_sum_example`: `WithOne G`
  reduction, connected-sum decomposition, and concrete separation benchmarks.

## Source correspondence

* Lemma 1.4 (TeX label `le:discr_conn`, `main.tex:212-231`) —
  `CategoryTheory.isFrobeniusCategory_iff_connectedComponents` (from
  `PaperLib.CategoryTheory.Adjunction.Frobenius`, used in `isFrobeniusCategory_type_iff` and
  `isFrobeniusCategory_moduleCat_iff_card`).
* Introduction, ${\bf Set}$-Frobenius monoids (`main.tex:139`) —
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_singleObj_monoid_iff`.
* Introduction, ${}_R\mathcal M$-Frobenius monoids (`main.tex:139`) —
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_monoid_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_monoid_iff_or_subsingleton`.
* Theorem 3.1 (TeX label `th:Set`, `main.tex:820-824`) —
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_discrete_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_singleObj_group_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_exists_singleton`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_natCard_eq_one`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_type_iff_card_eq_one`.
* Theorem 3.2 (TeX label `th:R-Mod`, `main.tex:878-882`) —
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_of_isConnected_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff_card`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_iff_or_subsingleton`.
* Proposition 3.3 (TeX label `pr:Iov1`, `main.tex:907-911`) —
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_discrete_iff_or_subsingleton`
  (complementing `CategoryTheory.isFrobeniusCategory_moduleCat_discrete_iff_finite` in
  `PaperLib.CategoryTheory.Adjunction.FrobeniusShapes`).
* Proposition 3.7 (TeX label `pr:Frobgr`, `main.tex:975-979`) —
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_group_iff`,
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_singleObj_group_iff_or_subsingleton`.

## Implementation notes

* In Remark 3.4 (TeX label `re:smobj`, `main.tex:941`), the source explicitly treats the regular
  module `R` as a non-zero small object of `${}_R\mathcal M$`. Because `Ring R` in Mathlib also
  admits the zero ring (`Subsingleton R`, over which every left `R`-module is a zero object and
  every small category is Frobenius via
  `Papers.arxiv_0902_4012.isFrobeniusCategory_moduleCat_of_subsingleton`), we formalize both the
  `[Nontrivial R]` characterizations and unconditional `[Ring R]` companions
  (`Subsingleton R ∨ ...`).
* Although Section 1 restricts globally to nonempty index categories `I`, both
  `isFrobeniusCategory_type_iff` and `isFrobeniusCategory_moduleCat_iff` hold without `[Nonempty I]`
  for possibly empty small categories `I`.
-/

public section

namespace Papers.arxiv_0902_4012

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u

attribute [local instance] uliftCategory

/-! ### 1. `Type u`-Frobenius Categories, Groups, and Monoids -/

section TypeFrobenius

private lemma isConnected_of_unique_connectedComponents {I : Type u} [SmallCategory I]
    [Unique (ConnectedComponents I)] : IsConnected I := by
  let j₀ : ConnectedComponents I := default
  have : Nonempty (Decomposed I) := ⟨⟨j₀, Classical.arbitrary j₀.Component⟩⟩
  have : IsConnected (Decomposed I) :=
    IsConnected.of_any_functor_const_on_obj fun F ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ ↦ by
      obtain rfl := Subsingleton.elim j₁ j₀; obtain rfl := Subsingleton.elim j₂ j₀
      exact any_functor_const_on_obj (Sigma.incl j₀ ⋙ F) x₁ x₂
  exact isConnected_of_equivalent (decomposedEquiv (J := I))

private instance instIsConnectedSingleObj (M : Type u) [Monoid M] :
    IsConnected (SingleObj M) :=
  IsConnected.of_constant_of_preserves_morphisms fun _ _ x y ↦ congrArg _ (Subsingleton.elim x y)

/-- A discrete category `Discrete J` (`J : Type u`) is a Frobenius diagram shape in `Type u` if and
only if `J` has a unique element. -/
theorem isFrobeniusCategory_type_discrete_iff {J : Type u} :
    IsFrobeniusCategory (Type u) (Discrete J) ↔ Nonempty (Unique J) := by
  refine ⟨fun hFrob ↦ ?_, fun ⟨_⟩ ↦ isFrobeniusCategory_discrete_of_unique J⟩
  classical
  have hNonempty : Nonempty J := by
    by_contra hEmpty
    have : IsEmpty J := not_nonempty_iff.mp hEmpty
    have : IsEmpty (Discrete J) := ⟨fun ⟨j⟩ ↦ IsEmpty.false j⟩
    have := IsFrobeniusCategory.hasLimitsOfShape (C := Type u) (I := Discrete J)
    have := IsFrobeniusCategory.hasColimitsOfShape (C := Type u) (I := Discrete J)
    have hZ : HasZeroObject (Type u) :=
      (isFrobeniusCategory_of_isEmpty_iff_hasZeroObject (C := Type u) (I := Discrete J)).mp hFrob
    let hZero : IsZero hZ.zero.choose := hZ.zero.choose_spec
    exact PEmpty.elim ((hZero.from_ PUnit.{u + 1} ≫ hZero.to_ PEmpty.{u + 1}) PUnit.unit)
  obtain ⟨j₀⟩ := hNonempty
  have hSub : Subsingleton J := ⟨fun j₁ j₂ ↦ by
    by_contra hne
    obtain ⟨e⟩ :=
      (isFrobeniusCategory_iff_nonempty_lim_iso_colim (C := Type u) (I := Discrete J)).mp hFrob
    let F : Discrete J ⥤ Type u :=
      Discrete.functor fun j ↦ if j = j₁ then PEmpty.{u + 1} else PUnit.{u + 1}
    have hj₁ : F.obj ⟨j₁⟩ = PEmpty.{u + 1} := ite_eq_left rfl
    have hj₂ : F.obj ⟨j₂⟩ = PUnit.{u + 1} := ite_eq_right (Ne.symm hne)
    let q : PUnit.{u + 1} ⟶ PEmpty.{u + 1} :=
      eqToHom hj₂.symm ≫ colimit.ι F ⟨j₂⟩ ≫ (e.app F).inv ≫ limit.π F ⟨j₁⟩ ≫ eqToHom hj₁
    exact PEmpty.elim (q PUnit.unit)⟩
  exact ⟨uniqueOfSubsingleton j₀⟩

/-- For a group `G : Type u`, the single-object category `SingleObj G` is a Frobenius diagram shape
in `Type u` if and only if `G` is a subsingleton (trivial group). -/
theorem isFrobeniusCategory_type_singleObj_group_iff {G : Type u} [Group G] :
    IsFrobeniusCategory (Type u) (SingleObj G) ↔ Subsingleton G := by
  refine ⟨fun hFrob ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨e⟩ :=
      (isFrobeniusCategory_iff_nonempty_lim_iso_colim (C := Type u) (I := SingleObj G)).mp hFrob
    let s₀ := SingleObj.star G
    let F : SingleObj G ⥤ Type u :=
      { obj := fun _ ↦ G
        map := fun g ↦ TypeCat.ofHom fun x : G ↦ x * (g : G)⁻¹
        map_id := fun _ ↦ by ext x; change x * (1 : G)⁻¹ = x; simp
        map_comp := fun {a b c} g h ↦ by
          obtain rfl := Subsingleton.elim a s₀; obtain rfl := Subsingleton.elim b s₀
          obtain rfl := Subsingleton.elim c s₀; ext x
          change x * ((h : G) * (g : G))⁻¹ = (x * (g : G)⁻¹) * (h : G)⁻¹
          rw [mul_inv_rev, mul_assoc] }
    let q : F.obj s₀ ⟶ F.obj s₀ := colimit.ι F s₀ ≫ (e.app F).inv ≫ limit.π F s₀
    let x₀ : G := q (1 : G)
    have htriv (g : G) : g = 1 := by
      let gInv : s₀ ⟶ s₀ := g⁻¹
      have hw : q ≫ F.map gInv = q := by dsimp [q]; rw [assoc, assoc, limit.w F gInv]
      have hx := ConcreteCategory.congr_hom hw (1 : G)
      change x₀ * (g⁻¹)⁻¹ = x₀ at hx
      rw [inv_inv] at hx
      exact mul_left_cancel (hx.trans (mul_one x₀).symm)
    exact ⟨fun a b ↦ (htriv a).trans (htriv b).symm⟩
  · let _ : Unique G := uniqueOfSubsingleton 1
    exact isFrobeniusCategory_singleObj_of_unique G

/-- Theorem 3.1 (TeX label `th:Set`, `main.tex:820-824`): a small category `I` is a Frobenius
diagram shape in `Type u` if and only if `I` is connected and admits an invariant system `S` all
of whose hom-subsets `S.homSet i j` are subsingletons. -/
theorem isFrobeniusCategory_type_iff {I : Type u} [SmallCategory I] :
    IsFrobeniusCategory (Type u) I ↔
      IsConnected I ∧ ∃ S : InvariantSystem I, ∀ i j : I, (S.homSet i j).Subsingleton := by
  refine ⟨fun hFrob ↦ ?_, fun ⟨hConn, S, hSub⟩ ↦ ?_⟩
  · have hDisc : IsFrobeniusCategory (Type u) (Discrete (ConnectedComponents I)) :=
      IsFrobeniusCategory.discrete_connectedComponents
    obtain ⟨_⟩ := isFrobeniusCategory_type_discrete_iff.mp hDisc
    have hConn : IsConnected I := isConnected_of_unique_connectedComponents
    obtain ⟨S⟩ :=
      IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory (C := Type u) (I := I)
    have hVG : IsFrobeniusCategory (Type u) (SingleObj S.VertexGroup) :=
      S.isFrobeniusCategory_iff_singleObj_vertexGroup.mp hFrob
    have hSubVG : Subsingleton S.VertexGroup := isFrobeniusCategory_type_singleObj_group_iff.mp hVG
    exact ⟨hConn, S, S.card_eq_one_iff.mp (S.subsingleton_vertexGroup_iff_card_eq_one.mp hSubVG)⟩
  · let i₀ : I := Classical.arbitrary I
    have hSubEnd : Subsingleton (S.EndGroup i₀) := (S.subsingleton_endGroup_iff i₀).mpr (hSub i₀ i₀)
    have : IsFrobeniusCategory (Type u) (SingleObj (S.EndGroup i₀)) :=
      isFrobeniusCategory_type_singleObj_group_iff.mpr hSubEnd
    exact (S.isFrobeniusCategory_iff_singleObj_endGroup i₀).mpr inferInstance

/-- Singleton-set formulation of Theorem 3.1 (TeX label `th:Set`, `main.tex:820-824`): a small
category `I` is Frobenius in `Type u` if and only if `I` is connected and admits an invariant system
`S` such that every `S.homSet i j` is a singleton `{f}`. -/
theorem isFrobeniusCategory_type_iff_exists_singleton {I : Type u} [SmallCategory I] :
    IsFrobeniusCategory (Type u) I ↔
      IsConnected I ∧ ∃ S : InvariantSystem I, ∀ i j : I, ∃ f : i ⟶ j, S.homSet i j = {f} := by
  rw [isFrobeniusCategory_type_iff]
  refine and_congr_right fun _ ↦ exists_congr fun S ↦ forall₂_congr fun i j ↦ ?_
  refine ⟨fun hSub ↦ ?_, fun ⟨f, hf⟩ ↦ hf ▸ Set.subsingleton_singleton⟩
  obtain ⟨f, hf⟩ := S.isInvariantSystem.nonempty i j
  exact ⟨f, Set.eq_singleton_iff_unique_mem.mpr ⟨hf, fun g hg ↦ hSub hg hf⟩⟩

/-- Cardinality-one formulation of the `Type u`-Frobenius characterization for arbitrary small
categories `I`: `I` is Frobenius in `Type u` if and only if `I` is connected and admits an
invariant system `S` with `Nat.card ↥(S.homSet i j) = 1` for all `i, j : I`. -/
theorem isFrobeniusCategory_type_iff_natCard_eq_one {I : Type u} [SmallCategory I] :
    IsFrobeniusCategory (Type u) I ↔
      IsConnected I ∧ ∃ S : InvariantSystem I, ∀ i j : I, Nat.card ↥(S.homSet i j) = 1 := by
  rw [isFrobeniusCategory_type_iff]
  refine and_congr_right fun _ ↦ exists_congr fun S ↦ ?_
  rw [← S.card_eq_one_iff]
  refine ⟨fun h i j ↦ (S.natCard_homSet i j).trans h, fun h ↦ ?_⟩
  let i₀ : I := Classical.arbitrary I
  exact (S.natCard_homSet i₀ i₀).symm.trans (h i₀ i₀)

/-- On a nonempty small category `I`, `I` is Frobenius in `Type u` if and only if `I` is connected
and admits an invariant system `S` of uniform cardinality `S.card = 1`. -/
theorem isFrobeniusCategory_type_iff_card_eq_one {I : Type u} [SmallCategory I] [Nonempty I] :
    IsFrobeniusCategory (Type u) I ↔
      IsConnected I ∧ ∃ S : InvariantSystem I, S.card = 1 := by
  rw [isFrobeniusCategory_type_iff]
  exact and_congr_right fun _ ↦ exists_congr fun S ↦ S.card_eq_one_iff.symm

/-- For a monoid `M : Type u`, `SingleObj M` is Frobenius in `Type u` if and only if `M` contains a
two-sided absorbing element `a` satisfying `x * a = a` and `a * x = a` for all `x : M`. -/
theorem isFrobeniusCategory_type_singleObj_monoid_iff {M : Type u} [Monoid M] :
    IsFrobeniusCategory (Type u) (SingleObj M) ↔
      ∃ a : M, ∀ x : M, x * a = a ∧ a * x = a := by
  have hEqv : SingleObj M ≌ ULift.{u} (SingleObj M) := ULift.equivalence
  have : IsConnected (ULift.{u} (SingleObj M)) := isConnected_of_equivalent hEqv
  let s₀ : ULift.{u} (SingleObj M) := ULift.up (SingleObj.star M)
  rw [hEqv.isFrobeniusCategory_congr_right, isFrobeniusCategory_type_iff_exists_singleton]
  refine ⟨fun ⟨_, S, hSing⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ⟨inferInstance, ?_⟩⟩
  · obtain ⟨a, ha⟩ := hSing s₀ s₀
    have haMem : a ∈ S.homSet s₀ s₀ := ha ▸ Set.mem_singleton a
    refine ⟨a, fun x ↦ ⟨?_, ?_⟩⟩
    · exact Set.mem_singleton_iff.mp (ha ▸ (S.bijOn_comp_right (x : s₀ ⟶ s₀)).mapsTo haMem)
    · exact Set.mem_singleton_iff.mp (ha ▸ (S.bijOn_comp_left (x : s₀ ⟶ s₀)).mapsTo haMem)
  · let aHom : s₀ ⟶ s₀ := a
    let S : InvariantSystem (ULift.{u} (SingleObj M)) :=
      { homSet := fun x y ↦
          {eqToHom (Subsingleton.elim x s₀) ≫ aHom ≫ eqToHom (Subsingleton.elim s₀ y)}
        isInvariantSystem := by
          rw [isInvariantSystem_iff, isLeftInvariantSystem_iff, isRightInvariantSystem_iff]
          refine ⟨⟨fun _ _ ↦ Set.finite_singleton _, fun _ _ ↦ Set.singleton_nonempty _, ?_⟩,
            ⟨fun _ _ ↦ Set.finite_singleton _, fun _ _ ↦ Set.singleton_nonempty _, ?_⟩⟩
          · intro i j k f
            obtain rfl := Subsingleton.elim i s₀; obtain rfl := Subsingleton.elim j s₀
            obtain rfl := Subsingleton.elim k s₀; simp only [eqToHom_refl, id_comp, comp_id]
            exact Set.bijOn_singleton.mpr (ha f).1
          · intro i j k f
            obtain rfl := Subsingleton.elim i s₀; obtain rfl := Subsingleton.elim j s₀
            obtain rfl := Subsingleton.elim k s₀; simp only [eqToHom_refl, id_comp, comp_id]
            exact Set.bijOn_singleton.mpr (ha f).2 }
    exact ⟨S, fun _ _ ↦ ⟨_, rfl⟩⟩

end TypeFrobenius

/-! ### 2. `ModuleCat.{u} R`-Frobenius Discrete Shapes, Groups, Categories, and Monoids -/

section ModuleCatZeroRing

/-- Over a subsingleton (zero) ring `R`, every small category `I` is a Frobenius diagram shape in
`ModuleCat.{u} R`, since all objects of `ModuleCat.{u} R` are zero objects. -/
theorem isFrobeniusCategory_moduleCat_of_subsingleton (R : Type u) [Ring R] [Subsingleton R]
    (I : Type u) [SmallCategory I] :
    IsFrobeniusCategory (ModuleCat.{u} R) I := by
  have hSubObj (M : ModuleCat.{u} R) : Subsingleton M :=
    ⟨fun x y ↦ by
      have hz (m : M) : m = 0 := by
        calc
          m = (1 : R) • m := (one_smul R m).symm
          _ = (0 : R) • m := by rw [Subsingleton.elim (1 : R) 0]
          _ = 0 := zero_smul R m
      exact (hz x).trans (hz y).symm⟩
  have hSubHom (M N : ModuleCat.{u} R) : Subsingleton (M ⟶ N) :=
    ⟨fun f g ↦ by ext m; exact @Subsingleton.elim N (hSubObj N) _ _⟩
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  exact ⟨NatIso.ofComponents
    (fun _ ↦
      { hom := 0, inv := 0
        hom_inv_id := @Subsingleton.elim _ (hSubHom _ _) _ _
        inv_hom_id := @Subsingleton.elim _ (hSubHom _ _) _ _ })
    (fun _ ↦ @Subsingleton.elim _ (hSubHom _ _) _ _)⟩

/-- Unconditional form of Proposition 3.3 (TeX label `pr:Iov1`, `main.tex:907-911`) over any ring
`R`: `Discrete J` (`J : Type u`) is Frobenius in `ModuleCat.{u} R` if and only if `R` is a
subsingleton or `J` is finite. -/
theorem isFrobeniusCategory_moduleCat_discrete_iff_or_subsingleton
    (R : Type u) [Ring R] {J : Type u} :
    IsFrobeniusCategory (ModuleCat.{u} R) (Discrete J) ↔ Subsingleton R ∨ Finite J := by
  by_cases hR : Subsingleton R
  · exact ⟨fun _ ↦ Or.inl hR, fun _ ↦ isFrobeniusCategory_moduleCat_of_subsingleton R (Discrete J)⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    rw [isFrobeniusCategory_moduleCat_discrete_iff_finite R]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hs ↦ False.elim (hR hs)) id⟩

end ModuleCatZeroRing

section ModuleCatGroups

private def centralSmul {R : Type u} [Ring R] (c : R) (hc : ∀ r : R, c * r = r * c)
    (M : ModuleCat.{u} R) : M ⟶ M :=
  ModuleCat.ofHom
    { toFun := fun m ↦ c • m
      map_add' := fun x y ↦ smul_add c x y
      map_smul' := fun r x ↦ by dsimp; rw [smul_smul, smul_smul, hc r] }

private lemma comp_centralSmul {R : Type u} [Ring R] (c : R) (hc : ∀ r : R, c * r = r * c)
    {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    f ≫ centralSmul c hc N = centralSmul c hc M ≫ f := by
  ext m
  exact (f.hom.map_smul c m).symm

private lemma sum_id_comp_centralSmul {R : Type u} [Ring R] {G : Type u} [Fintype G]
    (c : R) (hc : ∀ r : R, c * r = r * c) (hcard : c * (Fintype.card G : R) = 1)
    (M : ModuleCat.{u} R) :
    (∑ _g : G, 𝟙 M) ≫ centralSmul c hc M = 𝟙 M := by
  ext m
  change c • ((∑ _g : G, (𝟙 M : M ⟶ M)).hom m) = m
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change c • (∑ _g : G, m) = m
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R (Fintype.card G) m,
    smul_smul, hcard, one_smul]

private lemma isFrobeniusCategory_moduleCat_singleObj_group_of_isUnit
    (R : Type u) [Ring R] {G : Type u} [Group G] (hFin : Finite G)
    (hUnit : IsUnit (Nat.card G : R)) :
    IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj G) := by
  have := hasLimitsOfSizeShrink.{u, 0, 0, u} (ModuleCat.{u} R)
  have := hasColimitsOfSizeShrink.{u, 0, 0, u} (ModuleCat.{u} R)
  cases nonempty_fintype G
  obtain ⟨u, hu⟩ := hUnit
  have huCard : (u : R) = (Fintype.card G : R) :=
    hu.trans (congrArg Nat.cast Nat.card_eq_fintype_card)
  let c : R := ↑u⁻¹
  have hcComm (r : R) : c * r = r * c := by
    calc
      c * r = c * r * ((u : R) * c) := by rw [u.mul_inv, mul_one]
      _ = c * (r * (u : R)) * c := by simp only [mul_assoc]
      _ = c * ((u : R) * r) * c := by rw [huCard, (Nat.cast_commute (Fintype.card G) r).eq]
      _ = (c * (u : R)) * r * c := by simp only [mul_assoc]
      _ = r * c := by rw [u.inv_mul, one_mul]
  have hcCard : c * (Fintype.card G : R) = 1 := huCard ▸ u.inv_mul
  let s₀ := SingleObj.star G
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  refine ⟨NatIso.ofComponents
    (fun F ↦
      let avg : F.obj s₀ ⟶ F.obj s₀ :=
        (∑ g : G, F.map (g : s₀ ⟶ s₀)) ≫ centralSmul c hcComm (F.obj s₀)
      have hAvgRight (h : s₀ ⟶ s₀) : avg ≫ F.map h = avg := by
        dsimp [avg]
        rw [assoc, ← comp_centralSmul c hcComm (F.map h), ← assoc, Preadditive.sum_comp]
        congr 1
        exact (Finset.sum_congr rfl fun g _ ↦ (F.map_comp (g : s₀ ⟶ s₀) h).symm).trans
          (Equiv.sum_comp (Equiv.mulLeft (h : G)) fun x : G ↦ F.map (x : s₀ ⟶ s₀))
      have hAvgLeft (h : s₀ ⟶ s₀) : F.map h ≫ avg = avg := by
        dsimp [avg]
        rw [← assoc, Preadditive.comp_sum]
        congr 1
        exact (Finset.sum_congr rfl fun g _ ↦ (F.map_comp h (g : s₀ ⟶ s₀)).symm).trans
          (Equiv.sum_comp (Equiv.mulRight (h : G)) fun x : G ↦ F.map (x : s₀ ⟶ s₀))
      let cAvg : Cone F :=
        { pt := F.obj s₀
          π := { app := fun _ ↦ avg
                 naturality := fun {x y} h ↦ by
                   obtain rfl := Subsingleton.elim x s₀; obtain rfl := Subsingleton.elim y s₀
                   dsimp; rw [id_comp, hAvgRight h] } }
      let toLim : F.obj s₀ ⟶ limit F := limit.lift F cAvg
      let ccAvg : Cocone F :=
        { pt := limit F
          ι := { app := fun _ ↦ toLim
                 naturality := fun {x y} h ↦ by
                   obtain rfl := Subsingleton.elim x s₀; obtain rfl := Subsingleton.elim y s₀
                   dsimp; rw [comp_id]; apply limit.hom_ext; intro z
                   obtain rfl := Subsingleton.elim z s₀
                   rw [assoc, limit.lift_π cAvg s₀]; exact hAvgLeft h } }
      { hom := limit.π F s₀ ≫ colimit.ι F s₀
        inv := colimit.desc F ccAvg
        hom_inv_id := by
          apply limit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀
          dsimp; rw [id_comp, assoc, assoc, colimit.ι_desc_assoc ccAvg s₀]
          dsimp [ccAvg, toLim]; rw [limit.lift_π cAvg s₀]; dsimp [cAvg, avg]
          rw [← assoc, Preadditive.comp_sum]
          have hπ : (∑ g : G, limit.π F s₀ ≫ F.map (g : s₀ ⟶ s₀)) =
              ∑ _g : G, limit.π F s₀ ≫ 𝟙 (F.obj s₀) :=
            Finset.sum_congr rfl fun g _ ↦ by rw [limit.w F (g : s₀ ⟶ s₀), comp_id]
          rw [hπ, ← Preadditive.comp_sum, assoc, sum_id_comp_centralSmul c hcComm hcCard, comp_id]
        inv_hom_id := by
          apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀
          dsimp; rw [comp_id, colimit.ι_desc_assoc ccAvg s₀]
          dsimp [ccAvg, toLim]; rw [limit.lift_π_assoc cAvg s₀]; dsimp [cAvg, avg]
          rw [assoc, ← comp_centralSmul c hcComm (colimit.ι F s₀), ← assoc, Preadditive.sum_comp]
          have hι : (∑ g : G, F.map (g : s₀ ⟶ s₀) ≫ colimit.ι F s₀) =
              ∑ _g : G, 𝟙 (F.obj s₀) ≫ colimit.ι F s₀ :=
            Finset.sum_congr rfl fun g _ ↦ by rw [colimit.w F (g : s₀ ⟶ s₀), id_comp]
          rw [hι, ← Preadditive.sum_comp, assoc, comp_centralSmul c hcComm (colimit.ι F s₀),
            ← assoc, sum_id_comp_centralSmul c hcComm hcCard, id_comp] })
    (fun α ↦ by
      change limMap α ≫ limit.π _ _ ≫ colimit.ι _ _ = (limit.π _ _ ≫ colimit.ι _ _) ≫ colimMap α
      rw [limMap_π_assoc, assoc, ι_colimMap])⟩

/-- Proposition 3.7 (TeX label `pr:Frobgr`, `main.tex:975-979`): over a nontrivial ring
`R : Type u`, the single-object group category `SingleObj G` (`G : Type u`) is a Frobenius diagram
shape in `ModuleCat.{u} R` if and only if `G` is finite and `(Nat.card G : R)` is invertible in
`R`. -/
theorem isFrobeniusCategory_moduleCat_singleObj_group_iff
    (R : Type u) [Ring R] [Nontrivial R] {G : Type u} [Group G] :
    IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj G) ↔
      Finite G ∧ IsUnit (Nat.card G : R) := by
  have := hasLimitsOfSizeShrink.{u, 0, 0, u} (ModuleCat.{u} R)
  have := hasColimitsOfSizeShrink.{u, 0, 0, u} (ModuleCat.{u} R)
  refine ⟨fun hFrob ↦ ?_,
    fun ⟨hFin, hUnit⟩ ↦ isFrobeniusCategory_moduleCat_singleObj_group_of_isUnit R hFin hUnit⟩
  obtain ⟨e⟩ :=
    (isFrobeniusCategory_iff_nonempty_colim_iso_lim
      (C := ModuleCat.{u} R) (I := SingleObj G)).mp hFrob
  let s₀ := SingleObj.star G
  let FTriv : SingleObj G ⥤ ModuleCat.{u} R :=
    (Functor.const (SingleObj G)).obj (ModuleCat.of R R)
  let limTrivIso : ModuleCat.of R R ≅ limit FTriv :=
    { hom := limit.lift FTriv ⟨ModuleCat.of R R, ⟨fun _ ↦ 𝟙 _, fun _ _ _ ↦ by simp [FTriv]⟩⟩
      inv := limit.π FTriv s₀
      hom_inv_id := limit.lift_π _ s₀
      inv_hom_id := by
        apply limit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀; simp [FTriv] }
  let colimTrivIso : colimit FTriv ≅ ModuleCat.of R R :=
    { hom := colimit.desc FTriv ⟨ModuleCat.of R R, ⟨fun _ ↦ 𝟙 _, fun _ _ _ ↦ by simp [FTriv]⟩⟩
      inv := colimit.ι FTriv s₀
      hom_inv_id := by
        apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀; simp [FTriv]
      inv_hom_id := colimit.ι_desc _ s₀ }
  let FReg : SingleObj G ⥤ ModuleCat.{u} R :=
    { obj := fun _ ↦ ModuleCat.of R (G →₀ R)
      map := fun g ↦ ModuleCat.ofHom (Finsupp.lmapDomain R R (· * (g : G)⁻¹))
      map_id := fun x ↦ by
        obtain rfl := Subsingleton.elim x s₀
        apply ModuleCat.hom_ext; dsimp
        have hid : (fun y : G ↦ y * (1 : G)⁻¹) = _root_.id := funext fun y ↦ by simp
        change (Finsupp.lmapDomain R R fun y : G ↦ y * (1 : G)⁻¹) = LinearMap.id
        rw [hid, Finsupp.lmapDomain_id]
      map_comp := fun {a b c} g h ↦ by
        obtain rfl := Subsingleton.elim a s₀; obtain rfl := Subsingleton.elim b s₀
        obtain rfl := Subsingleton.elim c s₀
        apply ModuleCat.hom_ext; dsimp
        rw [← Finsupp.lmapDomain_comp]
        congr 1; ext y; simp [SingleObj.comp_as_mul, mul_assoc] }
  let ε : (G →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun _ : G ↦ (1 : R)
  let εNat : FReg ⟶ FTriv :=
    { app := fun _ ↦ ModuleCat.ofHom ε
      naturality := fun {x y} g ↦ by
        obtain rfl := Subsingleton.elim x s₀; obtain rfl := Subsingleton.elim y s₀
        dsimp [FReg, FTriv]; rw [comp_id, ← ModuleCat.ofHom_comp]
        congr 1; exact Finsupp.linearCombination_comp_lmapDomain R (· * (g : G)⁻¹) }
  let ι₁ : ModuleCat.of R R ⟶ FReg.obj s₀ := ModuleCat.ofHom (Finsupp.lsingle (1 : G))
  have hεSingle (g : G) (r : R) : ε (Finsupp.single g r) = r := by
    dsimp [ε]; rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have hι₁ε : ι₁ ≫ εNat.app s₀ = 𝟙 (ModuleCat.of R R) := by ext; exact hεSingle 1 1
  have hRegColim : (εNat.app s₀ ≫ ι₁) ≫ colimit.ι FReg s₀ = colimit.ι FReg s₀ := by
    apply ModuleCat.hom_ext; apply Finsupp.lhom_ext; intro g r
    have hmap : (FReg.map (g⁻¹ : s₀ ⟶ s₀)).hom (Finsupp.single 1 r) = Finsupp.single g r := by
      change Finsupp.mapDomain (· * (g⁻¹ : G)⁻¹) (Finsupp.single 1 r) = Finsupp.single g r
      rw [inv_inv, Finsupp.mapDomain_single, one_mul]
    have hw := ConcreteCategory.congr_hom (colimit.w FReg (g⁻¹ : s₀ ⟶ s₀)) (Finsupp.single 1 r)
    change (colimit.ι FReg s₀).hom ((FReg.map (g⁻¹ : s₀ ⟶ s₀)).hom (Finsupp.single 1 r)) =
      (colimit.ι FReg s₀).hom (Finsupp.single 1 r) at hw
    rw [hmap] at hw
    change (colimit.ι FReg s₀).hom (Finsupp.single 1 (ε (Finsupp.single g r))) =
      (colimit.ι FReg s₀).hom (Finsupp.single g r)
    rw [hεSingle g r, hw]
  have hIsoColim : IsIso (colimMap εNat) :=
    ⟨colimTrivIso.hom ≫ ι₁ ≫ colimit.ι FReg s₀, by
      constructor
      · apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀
        rw [comp_id, ι_colimMap_assoc, ← assoc (colimit.ι FTriv s₀),
          show colimit.ι FTriv s₀ ≫ colimTrivIso.hom = 𝟙 _ from colimTrivIso.inv_hom_id,
          id_comp, ← assoc (εNat.app s₀), hRegColim]
      · apply colimit.hom_ext; intro x; obtain rfl := Subsingleton.elim x s₀
        rw [comp_id]; simp only [assoc]
        rw [ι_colimMap, ← assoc ι₁, hι₁ε, id_comp, ← assoc,
          show colimit.ι FTriv s₀ ≫ colimTrivIso.hom = 𝟙 _ from colimTrivIso.inv_hom_id, id_comp]⟩
  have hLimEq : limMap εNat = e.inv.app FReg ≫ colimMap εNat ≫ e.hom.app FTriv := by
    have hnat : colimMap εNat ≫ e.hom.app FTriv = e.hom.app FReg ≫ limMap εNat :=
      e.hom.naturality εNat
    rw [hnat, ← assoc, e.inv_hom_id_app, id_comp]
  have hIsoLim : IsIso (limMap εNat) := hLimEq ▸ inferInstance
  let η : ModuleCat.of R R ⟶ limit FReg := limTrivIso.hom ≫ inv (limMap εNat)
  let v : G →₀ R := (η ≫ limit.π FReg s₀).hom (1 : R)
  have hεv : ε v = 1 := by
    have hcomp : η ≫ limit.π FReg s₀ ≫ εNat.app s₀ = 𝟙 (ModuleCat.of R R) := by
      dsimp [η]; rw [assoc, ← limMap_π εNat s₀, IsIso.inv_hom_id_assoc, limTrivIso.hom_inv_id]
    exact ConcreteCategory.congr_hom hcomp (1 : R)
  have hvConst (g : G) : v g = v 1 := by
    have hw : (η ≫ limit.π FReg s₀) ≫ FReg.map (g⁻¹ : s₀ ⟶ s₀) = η ≫ limit.π FReg s₀ := by
      rw [assoc, limit.w FReg (g⁻¹ : s₀ ⟶ s₀)]
    have hvMap : Finsupp.mapDomain (· * g) v = v := by
      have h1 := ConcreteCategory.congr_hom hw (1 : R)
      change Finsupp.mapDomain (· * (g⁻¹ : G)⁻¹) v = v at h1
      rwa [inv_inv] at h1
    have hInj : Function.Injective (· * g) := fun _ _ hab ↦ mul_right_cancel hab
    have happ := Finsupp.mapDomain_apply_of_injective hInj v (1 : G)
    rwa [one_mul, hvMap] at happ
  have hv1_ne : v 1 ≠ 0 := fun hv0 ↦ by
    have hvZero : v = 0 := by ext g; rw [hvConst g, hv0, Finsupp.coe_zero, Pi.zero_apply]
    rw [hvZero, map_zero] at hεv; exact zero_ne_one hεv
  let _ : Fintype G :=
    ⟨v.support, fun g ↦ Finsupp.mem_support_iff.mpr (by rw [hvConst g]; exact hv1_ne)⟩
  have hSuppUniv : v.support = Finset.univ := by
    ext g; simp [Finsupp.mem_support_iff, hvConst g, hv1_ne]
  have hMulOne : (Nat.card G : R) * v 1 = 1 := by
    have hsum : ε v = (Fintype.card G : R) * v 1 := by
      change (∑ g ∈ v.support, v g • (1 : R)) = (Fintype.card G : R) * v 1
      rw [hSuppUniv]
      have hcongr : (∑ g : G, v g • (1 : R)) = ∑ _g : G, v 1 :=
        Finset.sum_congr rfl fun g _ ↦ by rw [hvConst g, smul_eq_mul, mul_one]
      rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Nat.card_eq_fintype_card, ← hsum, hεv]
  have hOneMul : v 1 * (Nat.card G : R) = 1 :=
    (Nat.cast_commute (Nat.card G) (v 1)).symm.eq.trans hMulOne
  exact ⟨Finite.of_fintype G, ⟨⟨(Nat.card G : R), v 1, hMulOne, hOneMul⟩, rfl⟩⟩

/-- Unconditional characterization of `ModuleCat.{u} R`-Frobenius groups over any ring `R`:
`SingleObj G` (`G : Type u`) is Frobenius in `ModuleCat.{u} R` if and only if `R` is a subsingleton
or `G` is finite with `(Nat.card G : R)` invertible in `R`. -/
theorem isFrobeniusCategory_moduleCat_singleObj_group_iff_or_subsingleton
    (R : Type u) [Ring R] {G : Type u} [Group G] :
    IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj G) ↔
      Subsingleton R ∨ (Finite G ∧ IsUnit (Nat.card G : R)) := by
  by_cases hR : Subsingleton R
  · exact ⟨fun _ ↦ Or.inl hR, fun _ ↦
      (ULift.equivalence (C := SingleObj G)).isFrobeniusCategory_congr_right.mpr
        (isFrobeniusCategory_moduleCat_of_subsingleton R (ULift.{u} (SingleObj G)))⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    rw [isFrobeniusCategory_moduleCat_singleObj_group_iff R]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hs ↦ False.elim (hR hs)) id⟩

end ModuleCatGroups

section ModuleCatCategoriesAndMonoids

/-- Over a nontrivial ring `R : Type u`, a connected small category `I : Type u` is a Frobenius
diagram shape in `ModuleCat.{u} R` if and only if `I` admits an invariant system `S` whose uniform
cardinality `(S.card : R)` is invertible in `R`. -/
theorem isFrobeniusCategory_moduleCat_of_isConnected_iff
    (R : Type u) [Ring R] [Nontrivial R] {I : Type u} [SmallCategory I] [IsConnected I] :
    IsFrobeniusCategory (ModuleCat.{u} R) I ↔
      ∃ S : InvariantSystem I, IsUnit (S.card : R) := by
  refine ⟨fun hFrob ↦ ?_, fun ⟨S, hUnit⟩ ↦ ?_⟩
  · obtain ⟨S⟩ :=
      IsAdmissibleCategory.nonempty_invariantSystem_of_isFrobeniusCategory
        (C := ModuleCat.{u} R) (I := I)
    have hVG : IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj S.VertexGroup) :=
      S.isFrobeniusCategory_iff_singleObj_vertexGroup.mp hFrob
    obtain ⟨_, hUnit⟩ := (isFrobeniusCategory_moduleCat_singleObj_group_iff R).mp hVG
    rw [S.natCard_vertexGroup] at hUnit
    exact ⟨S, hUnit⟩
  · have hUnitVG : IsUnit (Nat.card S.VertexGroup : R) := S.natCard_vertexGroup.symm ▸ hUnit
    have hVG : IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj S.VertexGroup) :=
      (isFrobeniusCategory_moduleCat_singleObj_group_iff R).mpr ⟨inferInstance, hUnitVG⟩
    exact S.isFrobeniusCategory_iff_singleObj_vertexGroup.mpr hVG

/-- Over a nontrivial ring `R : Type u`, a small category `I : Type u` is a Frobenius diagram shape
in `ModuleCat.{u} R` if and only if `ConnectedComponents I` is finite and every connected component
`j.Component` admits an invariant system `S` with `IsUnit (S.card : R)`. -/
theorem isFrobeniusCategory_moduleCat_iff_card
    (R : Type u) [Ring R] [Nontrivial R] {I : Type u} [SmallCategory I] :
    IsFrobeniusCategory (ModuleCat.{u} R) I ↔
      Finite (ConnectedComponents I) ∧
        ∀ j : ConnectedComponents I,
          ∃ S : InvariantSystem j.Component, IsUnit (S.card : R) := by
  rw [isFrobeniusCategory_iff_connectedComponents,
    isFrobeniusCategory_moduleCat_discrete_iff_finite R]
  exact and_congr_right fun _ ↦
    forall_congr' fun _ ↦ isFrobeniusCategory_moduleCat_of_isConnected_iff R

/-- Theorem 3.2 (TeX label `th:R-Mod`, `main.tex:878-882`): over a nontrivial ring `R : Type u`, a
small category `I : Type u` is a Frobenius diagram shape in `ModuleCat.{u} R` if and only if
`ConnectedComponents I` is finite and every connected component `j.Component` admits an invariant
system `S` such that `(Nat.card ↥(S.homSet x y) : R)` is a unit in `R` for all
`x, y : j.Component`. -/
theorem isFrobeniusCategory_moduleCat_iff
    (R : Type u) [Ring R] [Nontrivial R] {I : Type u} [SmallCategory I] :
    IsFrobeniusCategory (ModuleCat.{u} R) I ↔
      Finite (ConnectedComponents I) ∧
        ∀ j : ConnectedComponents I,
          ∃ S : InvariantSystem j.Component,
            ∀ x y : j.Component, IsUnit (Nat.card ↥(S.homSet x y) : R) := by
  rw [isFrobeniusCategory_moduleCat_iff_card R]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ exists_congr fun S ↦ ?_
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · rwa [S.natCard_homSet x y]
  · let x₀ : j.Component := Classical.arbitrary j.Component
    have hx₀ := h x₀ x₀
    rwa [S.natCard_homSet x₀ x₀] at hx₀

/-- Unconditional form of Theorem 3.2 (TeX label `th:R-Mod`, `main.tex:878-882`) over any ring
`R`: `I` is Frobenius in `ModuleCat.{u} R` if and only if `R` is a subsingleton or `I` has finitely
many connected components each admitting an invariant system whose hom-set cardinalities are units
in `R`. -/
theorem isFrobeniusCategory_moduleCat_iff_or_subsingleton
    (R : Type u) [Ring R] {I : Type u} [SmallCategory I] :
    IsFrobeniusCategory (ModuleCat.{u} R) I ↔
      Subsingleton R ∨
        (Finite (ConnectedComponents I) ∧
          ∀ j : ConnectedComponents I,
            ∃ S : InvariantSystem j.Component,
              ∀ x y : j.Component, IsUnit (Nat.card ↥(S.homSet x y) : R)) := by
  by_cases hR : Subsingleton R
  · exact ⟨fun _ ↦ Or.inl hR, fun _ ↦ isFrobeniusCategory_moduleCat_of_subsingleton R I⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    rw [isFrobeniusCategory_moduleCat_iff R]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hs ↦ False.elim (hR hs)) id⟩

/-- Over a nontrivial ring `R : Type u`, the single-object monoid category `SingleObj M`
(`M : Type u`) is Frobenius in `ModuleCat.{u} R` if and only if `M` contains a finite nonempty
subset `S` on which all left and right multiplications act bijectively and `(Nat.card ↥S : R)` is
invertible in `R`. -/
theorem isFrobeniusCategory_moduleCat_singleObj_monoid_iff
    (R : Type u) [Ring R] [Nontrivial R] {M : Type u} [Monoid M] :
    IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj M) ↔
      ∃ S : Set M, S.Finite ∧ S.Nonempty ∧
        (∀ x : M, Set.BijOn (x * ·) S S) ∧
        (∀ x : M, Set.BijOn (· * x) S S) ∧
        IsUnit (Nat.card ↥S : R) := by
  have hEqv : SingleObj M ≌ ULift.{u} (SingleObj M) := ULift.equivalence
  have : IsConnected (ULift.{u} (SingleObj M)) := isConnected_of_equivalent hEqv
  let s₀ : ULift.{u} (SingleObj M) := ULift.up (SingleObj.star M)
  rw [hEqv.isFrobeniusCategory_congr_right, isFrobeniusCategory_moduleCat_of_isConnected_iff R]
  refine ⟨fun ⟨S, hUnit⟩ ↦ ?_, fun ⟨S, hFin, hNe, hLeft, hRight, hUnit⟩ ↦ ?_⟩
  · refine ⟨S.homSet s₀ s₀, S.isInvariantSystem.finite s₀ s₀,
      S.isInvariantSystem.nonempty s₀ s₀, fun x ↦ S.bijOn_comp_right (x : s₀ ⟶ s₀),
      fun x ↦ S.bijOn_comp_left (x : s₀ ⟶ s₀), ?_⟩
    change IsUnit (Nat.card ↥(S.homSet s₀ s₀) : R)
    rwa [S.natCard_homSet s₀ s₀]
  · let sys : InvariantSystem (ULift.{u} (SingleObj M)) :=
      { homSet := fun x y ↦
          (fun m : M ↦ eqToHom (Subsingleton.elim x s₀) ≫ (m : s₀ ⟶ s₀) ≫
            eqToHom (Subsingleton.elim s₀ y)) '' S
        isInvariantSystem := by
          rw [isInvariantSystem_iff, isLeftInvariantSystem_iff, isRightInvariantSystem_iff]
          refine ⟨⟨fun _ _ ↦ hFin.image _, fun _ _ ↦ hNe.image _, ?_⟩,
            ⟨fun _ _ ↦ hFin.image _, fun _ _ ↦ hNe.image _, ?_⟩⟩
          · intro i j k f
            obtain rfl := Subsingleton.elim i s₀; obtain rfl := Subsingleton.elim j s₀
            obtain rfl := Subsingleton.elim k s₀
            simp only [eqToHom_refl, id_comp, comp_id, Set.image_id']
            exact hLeft f
          · intro i j k f
            obtain rfl := Subsingleton.elim i s₀; obtain rfl := Subsingleton.elim j s₀
            obtain rfl := Subsingleton.elim k s₀
            simp only [eqToHom_refl, id_comp, comp_id, Set.image_id']
            exact hRight f }
    have hHomSet : sys.homSet s₀ s₀ = S := by
      dsimp [sys]; simp only [id_comp, comp_id, Set.image_id']
    refine ⟨sys, ?_⟩
    rw [← sys.natCard_homSet s₀ s₀, hHomSet]
    exact hUnit

/-- Unconditional characterization of `ModuleCat.{u} R`-Frobenius monoids over any ring `R`. -/
theorem isFrobeniusCategory_moduleCat_singleObj_monoid_iff_or_subsingleton
    (R : Type u) [Ring R] {M : Type u} [Monoid M] :
    IsFrobeniusCategory (ModuleCat.{u} R) (SingleObj M) ↔
      Subsingleton R ∨
        ∃ S : Set M, S.Finite ∧ S.Nonempty ∧
          (∀ x : M, Set.BijOn (x * ·) S S) ∧
          (∀ x : M, Set.BijOn (· * x) S S) ∧
          IsUnit (Nat.card ↥S : R) := by
  by_cases hR : Subsingleton R
  · exact ⟨fun _ ↦ Or.inl hR, fun _ ↦
      (ULift.equivalence (C := SingleObj M)).isFrobeniusCategory_congr_right.mpr
        (isFrobeniusCategory_moduleCat_of_subsingleton R (ULift.{u} (SingleObj M)))⟩
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    rw [isFrobeniusCategory_moduleCat_singleObj_monoid_iff R]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hs ↦ False.elim (hR hs)) id⟩

end ModuleCatCategoriesAndMonoids

/-! ### 3. `WithOne G` Invariant System, Connected Sums, and Concrete Benchmarks -/

section WithOneGroupInvariantSystem

/-- Canonical two-sided `InvariantSystem` on `SingleObj (WithOne G)` for any finite group `G`,
whose distinguished subset at the unique object is the image `Set.range WithOne.coe` of `G`. -/
@[expose] def InvariantSystem.withOneGroup (G : Type u) [Group G] [Finite G] :
    InvariantSystem (SingleObj (WithOne G)) where
  homSet x y :=
    Set.range fun g : G ↦
      eqToHom (Subsingleton.elim x (SingleObj.star (WithOne G))) ≫
        ((g : WithOne G) : SingleObj.star (WithOne G) ⟶ SingleObj.star (WithOne G)) ≫
        eqToHom (Subsingleton.elim (SingleObj.star (WithOne G)) y)
  isInvariantSystem := by
    let s₀ := SingleObj.star (WithOne G)
    let R := Set.range (WithOne.coe : G → WithOne G)
    have hBijLeft (m : WithOne G) : Set.BijOn (m * ·) R R := by
      induction m using WithOne.recOneCoe with
      | one =>
        have hid : (fun x : WithOne G ↦ (1 : WithOne G) * x) = id := funext one_mul
        exact hid ▸ Set.bijOn_id R
      | coe g =>
        refine ⟨fun _ ⟨x, h⟩ ↦ ⟨g * x, h ▸ (WithOne.coe_mul g x).symm⟩, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy; dsimp only at hxy
          rw [← WithOne.coe_mul, ← WithOne.coe_mul] at hxy
          exact congrArg WithOne.coe (mul_left_cancel (WithOne.coe_injective hxy))
        · rintro _ ⟨x, rfl⟩; exact ⟨(g⁻¹ * x : G), ⟨g⁻¹ * x, rfl⟩, by
            dsimp only; rw [← WithOne.coe_mul, mul_inv_cancel_left]⟩
    have hBijRight (m : WithOne G) : Set.BijOn (· * m) R R := by
      induction m using WithOne.recOneCoe with
      | one =>
        have hid : (fun x : WithOne G ↦ x * (1 : WithOne G)) = id := funext mul_one
        exact hid ▸ Set.bijOn_id R
      | coe g =>
        refine ⟨fun _ ⟨x, h⟩ ↦ ⟨x * g, h ▸ (WithOne.coe_mul x g).symm⟩, ?_, ?_⟩
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy; dsimp only at hxy
          rw [← WithOne.coe_mul, ← WithOne.coe_mul] at hxy
          exact congrArg WithOne.coe (mul_right_cancel (WithOne.coe_injective hxy))
        · rintro _ ⟨x, rfl⟩; exact ⟨(x * g⁻¹ : G), ⟨x * g⁻¹, rfl⟩, by
            dsimp only; rw [← WithOne.coe_mul, inv_mul_cancel_right]⟩
    rw [isInvariantSystem_iff, isLeftInvariantSystem_iff, isRightInvariantSystem_iff]
    refine ⟨⟨fun _ _ ↦ Set.finite_range _, fun _ _ ↦ ⟨_, 1, rfl⟩, ?_⟩,
      ⟨fun _ _ ↦ Set.finite_range _, fun _ _ ↦ ⟨_, 1, rfl⟩, ?_⟩⟩
    · intro i j k f
      obtain rfl := Subsingleton.elim i s₀; obtain rfl := Subsingleton.elim j s₀
      obtain rfl := Subsingleton.elim k s₀
      simp only [eqToHom_refl, id_comp, comp_id]; exact hBijLeft f
    · intro i j k f
      obtain rfl := Subsingleton.elim i s₀; obtain rfl := Subsingleton.elim j s₀
      obtain rfl := Subsingleton.elim k s₀
      simp only [eqToHom_refl, id_comp, comp_id]; exact hBijRight f

/-- Unfolding equation for `(InvariantSystem.withOneGroup G).homSet x y`. -/
theorem InvariantSystem.withOneGroup_def (G : Type u) [Group G] [Finite G]
    (x y : SingleObj (WithOne G)) :
    (InvariantSystem.withOneGroup G).homSet x y =
      Set.range fun g : G ↦
        eqToHom (Subsingleton.elim x (SingleObj.star (WithOne G))) ≫
          ((g : WithOne G) : SingleObj.star (WithOne G) ⟶ SingleObj.star (WithOne G)) ≫
          eqToHom (Subsingleton.elim (SingleObj.star (WithOne G)) y) :=
  rfl

/-- At `SingleObj.star (WithOne G)`, `(InvariantSystem.withOneGroup G).homSet` is the embedded
copy `Set.range WithOne.coe` of `G`. -/
@[simp, grind =]
theorem InvariantSystem.withOneGroup_homSet_star (G : Type u) [Group G] [Finite G] :
    (InvariantSystem.withOneGroup G).homSet
        (SingleObj.star (WithOne G)) (SingleObj.star (WithOne G)) =
      Set.range (WithOne.coe : G → WithOne G) := by
  ext m; simp [InvariantSystem.withOneGroup_def]

/-- The uniform cardinality of `InvariantSystem.withOneGroup G` equals `Nat.card G`. -/
@[simp, grind =]
theorem InvariantSystem.card_withOneGroup (G : Type u) [Group G] [Finite G] :
    (InvariantSystem.withOneGroup G).card = Nat.card G := by
  rw [← (InvariantSystem.withOneGroup G).natCard_homSet (SingleObj.star _) (SingleObj.star _),
    withOneGroup_homSet_star]
  exact (Nat.card_congr (Equiv.ofInjective WithOne.coe WithOne.coe_injective)).symm

/-- For any complete and cocomplete category `C` and finite group `G`, `SingleObj (WithOne G)` is a
Frobenius diagram shape in `C` if and only if `SingleObj G` is a Frobenius diagram shape in `C`. -/
theorem isFrobeniusCategory_singleObj_withOne_iff_singleObj_group
    {C : Type u} [Category.{v} C] [HasLimits C] [HasColimits C]
    (G : Type v) [Group G] [Finite G] :
    IsFrobeniusCategory C (SingleObj (WithOne G)) ↔ IsFrobeniusCategory C (SingleObj G) := by
  refine ⟨fun hW ↦ ?_, fun _ ↦ isFrobeniusCategory_singleObj_withOne_of_group⟩
  have hEqv : SingleObj (WithOne G) ≌ ULift.{v} (SingleObj (WithOne G)) := ULift.equivalence
  have hWU : IsFrobeniusCategory C (ULift.{v} (SingleObj (WithOne G))) :=
    hEqv.isFrobeniusCategory_congr_right.mp hW
  let S₀ := InvariantSystem.withOneGroup G
  let s₀ := SingleObj.star (WithOne G)
  let SU : InvariantSystem (ULift.{v} (SingleObj (WithOne G))) :=
    { homSet := fun x y ↦ S₀.homSet x.down y.down
      isInvariantSystem := by
        rw [isInvariantSystem_iff, isLeftInvariantSystem_iff, isRightInvariantSystem_iff]
        exact ⟨⟨fun x y ↦ S₀.isInvariantSystem.finite x.down y.down,
            fun x y ↦ S₀.isInvariantSystem.nonempty x.down y.down,
            fun f ↦ S₀.bijOn_comp_right f⟩,
          ⟨fun x y ↦ S₀.isInvariantSystem.finite x.down y.down,
            fun x y ↦ S₀.isInvariantSystem.nonempty x.down y.down,
            fun f ↦ S₀.bijOn_comp_left f⟩⟩ }
  have hEnd : IsFrobeniusCategory C (SingleObj (SU.EndGroup (ULift.up s₀))) :=
    (SU.isFrobeniusCategory_iff_singleObj_endGroup (ULift.up s₀)).mp hWU
  have hMem (a : SU.EndGroup (ULift.up s₀)) :
      (a.hom : WithOne G) ∈ Set.range (WithOne.coe : G → WithOne G) := by
    rw [← InvariantSystem.withOneGroup_homSet_star]
    exact a.mem
  let mulEq : G ≃* SU.EndGroup (ULift.up s₀) :=
    { toFun := fun g ↦ ⟨(g : WithOne G), by
        change (g : WithOne G) ∈ S₀.homSet s₀ s₀
        rw [InvariantSystem.withOneGroup_homSet_star]; exact ⟨g, rfl⟩⟩
      invFun := fun a ↦ Classical.choose (hMem a)
      left_inv := fun g ↦ WithOne.coe_injective
        (Classical.choose_spec (p := fun x : G ↦ (x : WithOne G) = (g : WithOne G)) ⟨g, rfl⟩)
      right_inv := fun a ↦ by ext; exact Classical.choose_spec (hMem a)
      map_mul' := fun g₁ g₂ ↦ by ext; exact WithOne.coe_mul g₁ g₂ }
  exact mulEq.toSingleObjEquiv.isFrobeniusCategory_congr_right.mpr hEnd

end WithOneGroupInvariantSystem

section ConnectedSum

private lemma connectedComponents_mk_inl_eq {A B : Type v} [SmallCategory A] [SmallCategory B]
    [IsConnected A] (a₁ a₂ : A) :
    ConnectedComponents.mk (Sum.inl a₁ : A ⊕ B) = ConnectedComponents.mk (Sum.inl a₂ : A ⊕ B) :=
  congrArg Discrete.as <| any_functor_const_on_obj
    (Sum.inl_ A B ⋙ ConnectedComponents.functorToDiscrete _ id) a₁ a₂

private lemma connectedComponents_mk_inr_eq {A B : Type v} [SmallCategory A] [SmallCategory B]
    [IsConnected B] (b₁ b₂ : B) :
    ConnectedComponents.mk (Sum.inr b₁ : A ⊕ B) = ConnectedComponents.mk (Sum.inr b₂ : A ⊕ B) :=
  congrArg Discrete.as <| any_functor_const_on_obj
    (Sum.inr_ A B ⋙ ConnectedComponents.functorToDiscrete _ id) b₁ b₂

private lemma connectedComponents_mk_inl_ne_inr {A B : Type v} [SmallCategory A] [SmallCategory B]
    (a : A) (b : B) :
    ConnectedComponents.mk (Sum.inl a : A ⊕ B) ≠ ConnectedComponents.mk (Sum.inr b : A ⊕ B) :=
  fun h ↦ Bool.noConfusion <| congrArg (ConnectedComponents.liftFunctor (A ⊕ B)
    (((Functor.const A).obj ⟨true⟩).sum' ((Functor.const B).obj ⟨false⟩))) h

private noncomputable def connectedComponentsSumEquivBool (A B : Type v)
    [SmallCategory A] [SmallCategory B] [IsConnected A] [IsConnected B] :
    ConnectedComponents (A ⊕ B) ≃ Bool where
  toFun := ConnectedComponents.liftFunctor (A ⊕ B)
    (((Functor.const A).obj ⟨true⟩).sum' ((Functor.const B).obj ⟨false⟩))
  invFun b := cond b (ConnectedComponents.mk (Sum.inl (Classical.arbitrary A) : A ⊕ B))
    (ConnectedComponents.mk (Sum.inr (Classical.arbitrary B) : A ⊕ B))
  left_inv j := Quotient.inductionOn' j fun
    | .inl a => connectedComponents_mk_inl_eq _ a
    | .inr b => connectedComponents_mk_inr_eq _ b
  right_inv b := by cases b <;> rfl

private noncomputable def inlComponentEquivalence {A B : Type v}
    [SmallCategory A] [SmallCategory B] [IsConnected A] (a₀ : A) :
    A ≌ (ConnectedComponents.mk (Sum.inl a₀ : A ⊕ B)).Component :=
  let F : A ⥤ (ConnectedComponents.mk (Sum.inl a₀ : A ⊕ B)).Component :=
    { obj := fun a ↦ ⟨Sum.inl a, connectedComponents_mk_inl_eq a a₀⟩
      map := fun f ↦ ObjectProperty.homMk ((Sum.inl_ A B).map f) }
  have hFF : F.FullyFaithful := { preimage := fun g ↦ g.hom.down }
  have : F.Full := hFF.full; have : F.Faithful := hFF.faithful
  have : F.EssSurj := ⟨fun
    | ⟨.inl a, _⟩ => ⟨a, ⟨Iso.refl _⟩⟩
    | ⟨.inr b, hz⟩ => False.elim (connectedComponents_mk_inl_ne_inr a₀ b hz.symm)⟩
  have : F.IsEquivalence := {}
  F.asEquivalence

private noncomputable def inrComponentEquivalence {A B : Type v}
    [SmallCategory A] [SmallCategory B] [IsConnected B] (b₀ : B) :
    B ≌ (ConnectedComponents.mk (Sum.inr b₀ : A ⊕ B)).Component :=
  let F : B ⥤ (ConnectedComponents.mk (Sum.inr b₀ : A ⊕ B)).Component :=
    { obj := fun b ↦ ⟨Sum.inr b, connectedComponents_mk_inr_eq b b₀⟩
      map := fun f ↦ ObjectProperty.homMk ((Sum.inr_ A B).map f) }
  have hFF : F.FullyFaithful := { preimage := fun g ↦ g.hom.down }
  have : F.Full := hFF.full; have : F.Faithful := hFF.faithful
  have : F.EssSurj := ⟨fun
    | ⟨.inl a, hz⟩ => False.elim (connectedComponents_mk_inl_ne_inr a b₀ hz)
    | ⟨.inr b, _⟩ => ⟨b, ⟨Iso.refl _⟩⟩⟩
  have : F.IsEquivalence := {}
  F.asEquivalence

/-- In a complete and cocomplete preadditive category `C`, the binary disjoint union `A ⊕ B` of two
connected small categories `A, B : Type v` is a Frobenius diagram shape in `C` if and only if both
`A` and `B` are Frobenius diagram shapes in `C`. -/
theorem isFrobeniusCategory_sum_of_isConnected_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [HasLimits C] [HasColimits C] {A B : Type v} [SmallCategory A] [SmallCategory B]
    [IsConnected A] [IsConnected B] :
    IsFrobeniusCategory C (A ⊕ B) ↔ IsFrobeniusCategory C A ∧ IsFrobeniusCategory C B := by
  have : HasZeroObject C :=
    ⟨⟨⊤_ C, (Limits.IsZero.iff_id_eq_zero (⊤_ C)).mpr (terminal.hom_ext _ _)⟩⟩
  have : Finite (ConnectedComponents (A ⊕ B)) :=
    Finite.of_equiv Bool (connectedComponentsSumEquivBool A B).symm
  let a₀ : A := Classical.arbitrary A
  let b₀ : B := Classical.arbitrary B
  let jL := ConnectedComponents.mk (Sum.inl a₀ : A ⊕ B)
  let jR := ConnectedComponents.mk (Sum.inr b₀ : A ⊕ B)
  rw [isFrobeniusCategory_iff_connectedComponents]
  refine ⟨fun ⟨_, hComp⟩ ↦
    ⟨(inlComponentEquivalence (B := B) a₀).isFrobeniusCategory_congr_right.mpr (hComp jL),
     (inrComponentEquivalence (A := A) b₀).isFrobeniusCategory_congr_right.mpr (hComp jR)⟩,
    fun ⟨hA, hB⟩ ↦ ⟨inferInstance, fun j ↦ ?_⟩⟩
  have hj := (connectedComponentsSumEquivBool A B).left_inv j
  change cond (connectedComponentsSumEquivBool A B j) jL jR = j at hj
  cases hBool : connectedComponentsSumEquivBool A B j <;> rw [hBool] at hj <;> subst hj
  · exact (inrComponentEquivalence (A := A) b₀).isFrobeniusCategory_congr_right.mp hB
  · exact (inlComponentEquivalence (B := B) a₀).isFrobeniusCategory_congr_right.mp hA

end ConnectedSum

section ConcreteSeparationBenchmarks

private lemma finite_multiplicative_zmod2 : Finite (Multiplicative (ZMod 2)) :=
  Finite.of_equiv (ZMod 2) Multiplicative.ofAdd

private lemma natCard_multiplicative_zmod2 : Nat.card (Multiplicative (ZMod 2)) = 2 :=
  (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)

private lemma isUnit_two_zmod3 : IsUnit ((2 : ℕ) : ZMod 3) :=
  ⟨⟨2, 2, by decide, by decide⟩, rfl⟩

/-- Positive non-commutative non-group benchmark: the 3-element non-group monoid
`WithOne (Multiplicative (ZMod 2))` is a Frobenius diagram shape in the category of left modules
over the non-commutative ring `Matrix (Fin 2) (Fin 2) (ZMod 3)`. -/
theorem isFrobeniusCategory_moduleCat_matrix_zmod3_withOne_zmod2 :
    IsFrobeniusCategory (ModuleCat.{0} (Matrix (Fin 2) (Fin 2) (ZMod 3)))
      (SingleObj (WithOne (Multiplicative (ZMod 2)))) := by
  have : Finite (Multiplicative (ZMod 2)) := finite_multiplicative_zmod2
  rw [isFrobeniusCategory_singleObj_withOne_iff_singleObj_group,
    isFrobeniusCategory_moduleCat_singleObj_group_iff (Matrix (Fin 2) (Fin 2) (ZMod 3)),
    natCard_multiplicative_zmod2]
  let φ : ZMod 3 →+* Matrix (Fin 2) (Fin 2) (ZMod 3) := Matrix.scalar (Fin 2)
  rw [← map_natCast φ 2]
  exact ⟨this, isUnit_two_zmod3.map φ⟩

/-- Negative modular-characteristic benchmark: `SingleObj (WithOne (Multiplicative (ZMod 2)))` is
not a Frobenius diagram shape in `ModuleCat.{0} (ZMod 2)`, because its unique invariant system has
cardinality `2 = 0` in `ZMod 2`. -/
theorem not_isFrobeniusCategory_moduleCat_zmod2_withOne_zmod2 :
    ¬ IsFrobeniusCategory (ModuleCat.{0} (ZMod 2))
      (SingleObj (WithOne (Multiplicative (ZMod 2)))) := by
  have : Finite (Multiplicative (ZMod 2)) := finite_multiplicative_zmod2
  rw [isFrobeniusCategory_singleObj_withOne_iff_singleObj_group,
    isFrobeniusCategory_moduleCat_singleObj_group_iff (ZMod 2)]
  rintro ⟨_, hUnit⟩
  rw [natCard_multiplicative_zmod2, ZMod.natCast_self 2] at hUnit
  exact not_isUnit_zero hUnit

/-- Negative set-category benchmark: `SingleObj (WithOne (Multiplicative (ZMod 2)))` is not a
Frobenius diagram shape in `Type 0`, because it has no two-sided absorbing element (its invariant
system has cardinality `2 ≠ 1`). -/
theorem not_isFrobeniusCategory_type_withOne_zmod2 :
    ¬ IsFrobeniusCategory (Type 0) (SingleObj (WithOne (Multiplicative (ZMod 2)))) := by
  have : Finite (Multiplicative (ZMod 2)) := finite_multiplicative_zmod2
  rw [isFrobeniusCategory_singleObj_withOne_iff_singleObj_group,
    isFrobeniusCategory_type_singleObj_group_iff]
  intro hSub
  let _ : Unique (Multiplicative (ZMod 2)) := uniqueOfSubsingleton 1
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 1 := Nat.card_unique
  rw [natCard_multiplicative_zmod2] at hcard
  omega

/-- Positive multi-component heterogeneous benchmark: the disconnected 2-component category
`SingleObj (Multiplicative (ZMod 2)) ⊕ SingleObj (WithOne PUnit.{1})`, whose connected components
carry non-isomorphic invariant systems of cardinalities `2` and `1`, is a Frobenius diagram shape
in `ModuleCat.{0} (ZMod 3)`. -/
theorem isFrobeniusCategory_moduleCat_zmod3_sum_example :
    IsFrobeniusCategory (ModuleCat.{0} (ZMod 3))
      (SingleObj (Multiplicative (ZMod 2)) ⊕ SingleObj (WithOne PUnit.{1})) := by
  rw [isFrobeniusCategory_sum_of_isConnected_iff]
  refine ⟨?_, inferInstance⟩
  rw [isFrobeniusCategory_moduleCat_singleObj_group_iff (ZMod 3), natCard_multiplicative_zmod2]
  exact ⟨finite_multiplicative_zmod2, isUnit_two_zmod3⟩

/-- Negative multi-component benchmark: the same disconnected 2-component category
`SingleObj (Multiplicative (ZMod 2)) ⊕ SingleObj (WithOne PUnit.{1})` is not Frobenius in
`ModuleCat.{0} (ZMod 2)` because its first component has invariant-system cardinality `2`. -/
theorem not_isFrobeniusCategory_moduleCat_zmod2_sum_example :
    ¬ IsFrobeniusCategory (ModuleCat.{0} (ZMod 2))
      (SingleObj (Multiplicative (ZMod 2)) ⊕ SingleObj (WithOne PUnit.{1})) := by
  rw [isFrobeniusCategory_sum_of_isConnected_iff]
  rintro ⟨hLeft, _⟩
  rw [isFrobeniusCategory_moduleCat_singleObj_group_iff (ZMod 2),
    natCard_multiplicative_zmod2, ZMod.natCast_self 2] at hLeft
  exact not_isUnit_zero hLeft.2

/-- Non-vacuity witness for Theorem 2.7 (TeX label `th:Frob>inv`, `main.tex:470-474`):
`ModuleCat.{0} (Matrix (Fin 2) (Fin 2) (ZMod 3))` is admissible
(`instIsAdmissibleCategoryModuleCat`) and `SingleObj (WithOne (Multiplicative (ZMod 2)))` is
connected and Frobenius in it, so Theorem 2.7 yields a two-sided invariant system
unconditionally. -/
example :
    ∃ S : ∀ i j : SingleObj (WithOne (Multiplicative (ZMod 2))), Set (i ⟶ j),
      IsInvariantSystem S :=
  have := isFrobeniusCategory_moduleCat_matrix_zmod3_withOne_zmod2
  IsAdmissibleCategory.exists_isInvariantSystem_of_isFrobeniusCategory
    (C := ModuleCat.{0} (Matrix (Fin 2) (Fin 2) (ZMod 3)))
    (I := SingleObj (WithOne (Multiplicative (ZMod 2))))

end ConcreteSeparationBenchmarks

end Papers.arxiv_0902_4012
