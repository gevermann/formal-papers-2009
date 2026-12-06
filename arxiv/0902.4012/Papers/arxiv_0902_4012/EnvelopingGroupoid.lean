module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Chirvasitu, "When is the diagonal functor Frobenius?", arXiv:0902.4012 (v2),
https://arxiv.org/abs/0902.4012v2. Original paper copyright (c) 2009 Alexandru Chirvasitu, licensed
under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.CategoryTheory.Adjunction.Frobenius
public import Mathlib.CategoryTheory.SingleObj
public import Papers.arxiv_0902_4012.Defs

import PaperLib.CategoryTheory.Adjunction.FrobeniusShapes

/-!
# Enveloping Groupoids of Invariant Systems and Reduction to Finite Groups

This module formalizes the enveloping groupoid construction and reduction from connected diagram
shapes with an invariant system to single-object finite group categories from Section 2 of
Alexandru Chirvasitu, *When is the diagonal functor Frobenius?* (`arXiv:0902.4012v2`).

Given an invariant system `S` on a category `I`:
1. At every object `i : I`, functional composition `(a * b).hom = b.hom ≫ a.hom` equips the finite
   nonempty subset `S.homSet i i` (`Papers.arxiv_0902_4012.InvariantSystem.EndGroup`) with a group
   structure whose identity `S.idem i : i ⟶ i` is the unique idempotent in `S.homSet i i` and acts
   as a two-sided identity on all subsets `S.homSet i j` and `S.homSet j i`.
2. Taking the same objects as `I` and morphisms `x ⟶ y` in `S.homSet x.as y.as` defines a connected
   groupoid `S.EnvelopingGroupoid` ($\mathcal G_I$), together with a canonical retraction functor
   `S.toEnvelopingGroupoid : I ⥤ S.EnvelopingGroupoid` ($\tau$) sending `f : i ⟶ j` to
   `S.idem i ≫ f ≫ S.idem j`, equivalences
   `S.singleObjEquivalence i : SingleObj (S.EndGroup i) ≌ S.EnvelopingGroupoid`, vertex-group
   isomorphisms `S.endGroupMulEquiv i j : S.EndGroup i ≃* S.EndGroup j`, and on nonempty `I` a
   canonical finite vertex group `S.VertexGroup` ($G_I$).
3. For any complete and cocomplete category `C` and small category `I` equipped with an invariant
   system `S`, `I` is a Frobenius diagram shape in `C` if and only if `SingleObj (S.EndGroup i₀)`
   (equivalently `S.EnvelopingGroupoid` or `SingleObj S.VertexGroup` when `I` is nonempty) is a
   Frobenius diagram shape in `C`.

## Main declarations

* `Papers.arxiv_0902_4012.InvariantSystem.EndGroup`: finite group structure on `S.homSet i i`
  under functional composition `(a * b).hom = b.hom ≫ a.hom`.
* `Papers.arxiv_0902_4012.InvariantSystem.idem`: the distinguished idempotent `S.idem i : i ⟶ i`
  acting as identity on `S.homSet i j` on the left and `S.homSet j i` on the right, and commuting
  with all morphisms of `I` (`S.idem i ≫ f = f ≫ S.idem j`).
* `Papers.arxiv_0902_4012.InvariantSystem.EnvelopingGroupoid`: the enveloping groupoid
  $\mathcal G_I$ on the objects of `I` with hom-sets `↥(S.homSet x.as y.as)`.
* `Papers.arxiv_0902_4012.InvariantSystem.toEnvelopingGroupoid`: the retraction functor
  $\tau : I \to \mathcal G_I$ sending `f : i ⟶ j` to `S.idem i ≫ f ≫ S.idem j`.
* `Papers.arxiv_0902_4012.InvariantSystem.singleObjEquivalence`,
  `Papers.arxiv_0902_4012.InvariantSystem.endGroupMulEquiv`: equivalence
  `SingleObj (S.EndGroup i) ≌ S.EnvelopingGroupoid` and isomorphism
  `S.EndGroup i ≃* S.EndGroup j`.
* `Papers.arxiv_0902_4012.InvariantSystem.VertexGroup`,
  `Papers.arxiv_0902_4012.InvariantSystem.vertexGroupEquivalence`: canonical finite vertex group
  $G_I$ on nonempty `I` and equivalence `SingleObj S.VertexGroup ≌ S.EnvelopingGroupoid`.
* `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_singleObj_endGroup`,
  `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_envelopingGroupoid`,
  `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_singleObj_vertexGroup`:
  equivalence of the `C`-Frobenius property between `I`, `S.EnvelopingGroupoid`, and
  `SingleObj S.VertexGroup`.

## Source correspondence

* Section 2, group structure on $S_i^i$ and idempotent identities $e_i^i$ (`main.tex:522-523`) —
  `Papers.arxiv_0902_4012.InvariantSystem.EndGroup`,
  `Papers.arxiv_0902_4012.InvariantSystem.idem`,
  `Papers.arxiv_0902_4012.InvariantSystem.idem_comp_of_mem`,
  `Papers.arxiv_0902_4012.InvariantSystem.comp_idem_of_mem`,
  `Papers.arxiv_0902_4012.InvariantSystem.idem_comp_eq_comp_idem`.
* Section 2, enveloping groupoid $\mathcal G_I$, vertex group $G_I$, and retraction functor
  $\tau : I \to \mathcal G_I$ (`main.tex:524-536`) —
  `Papers.arxiv_0902_4012.InvariantSystem.EnvelopingGroupoid`,
  `Papers.arxiv_0902_4012.InvariantSystem.toEnvelopingGroupoid`,
  `Papers.arxiv_0902_4012.InvariantSystem.singleObjEquivalence`,
  `Papers.arxiv_0902_4012.InvariantSystem.endGroupMulEquiv`,
  `Papers.arxiv_0902_4012.InvariantSystem.VertexGroup`,
  `Papers.arxiv_0902_4012.InvariantSystem.vertexGroupEquivalence`.
* Lemma 2.9 (TeX label `le:mon2`, `main.tex:581-585`) —
  `CategoryTheory.isFrobeniusCategory_singleObj_withOne_punit` (from
  `PaperLib.CategoryTheory.Adjunction.FrobeniusShapes`).
* Lemma 2.10 (TeX label `le:G>G+`, `main.tex:648-652`) —
  `CategoryTheory.isFrobeniusCategory_singleObj_withOne_of_group` (from
  `PaperLib.CategoryTheory.Adjunction.FrobeniusShapes`).
* Proposition 2.8 (TeX label `pr:cat<>grp`, `main.tex:550-554`, proof `main.tex:730-765`) —
  `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_singleObj_endGroup`,
  `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_envelopingGroupoid`,
  `Papers.arxiv_0902_4012.InvariantSystem.isFrobeniusCategory_iff_singleObj_vertexGroup`.
-/

public section

namespace Papers.arxiv_0902_4012

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

universe v u v₁ u₁

/-! ### 1. Finite Group Structure on `S.homSet i i` and Distinguished Idempotents -/

section EndGroup

variable {I : Type u₁} [Category.{v₁} I]

/-- The finite group of endomorphisms in `S.homSet i i` at an object `i : I` of a category equipped
with an invariant system `S`, with multiplication given by functional composition
`(a * b).hom = b.hom ≫ a.hom`. -/
@[ext]
structure InvariantSystem.EndGroup (S : InvariantSystem I) (i : I) where
  /-- The underlying endomorphism `i ⟶ i` in `I`. -/
  hom : i ⟶ i
  /-- Membership of `hom` in the distinguished subset `S.homSet i i`. -/
  mem : hom ∈ S.homSet i i

/-- Canonical bijection between `S.EndGroup i` and the subtype `↥(S.homSet i i)`. -/
@[expose, simps]
def InvariantSystem.EndGroup.equivSubtype {S : InvariantSystem I} {i : I} :
    S.EndGroup i ≃ ↥(S.homSet i i) where
  toFun a := ⟨a.hom, a.mem⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `S.EndGroup i` is finite for every object `i : I`. -/
instance InvariantSystem.EndGroup.instFinite (S : InvariantSystem I) (i : I) :
    Finite (S.EndGroup i) :=
  Finite.of_equiv ↥(S.homSet i i) EndGroup.equivSubtype.symm

/-- `S.EndGroup i` is nonempty for every object `i : I`. -/
instance InvariantSystem.EndGroup.instNonempty (S : InvariantSystem I) (i : I) :
    Nonempty (S.EndGroup i) :=
  ⟨EndGroup.equivSubtype.symm (Classical.arbitrary ↥(S.homSet i i))⟩

/-- The cardinality of `S.EndGroup i` equals `Nat.card ↥(S.homSet i i)`. -/
theorem InvariantSystem.natCard_endGroup_eq_natCard (S : InvariantSystem I) (i : I) :
    Nat.card (S.EndGroup i) = Nat.card ↥(S.homSet i i) :=
  Nat.card_congr (EndGroup.equivSubtype (S := S) (i := i))

/-- Semigroup structure on `S.EndGroup i` under functional composition
`(a * b).hom = b.hom ≫ a.hom`. -/
instance InvariantSystem.EndGroup.instSemigroup (S : InvariantSystem I) (i : I) :
    Semigroup (S.EndGroup i) where
  mul a b := ⟨b.hom ≫ a.hom, S.comp_mem b.mem a.mem⟩
  mul_assoc a b c := EndGroup.ext (Category.assoc c.hom b.hom a.hom).symm

@[simp, grind =]
theorem InvariantSystem.EndGroup.mul_hom {S : InvariantSystem I} {i : I}
    (a b : S.EndGroup i) :
    (a * b).hom = b.hom ≫ a.hom :=
  rfl

/-- Left multiplication by `a : S.EndGroup i` is injective. -/
theorem InvariantSystem.EndGroup.mul_left_injective {S : InvariantSystem I} {i : I}
    (a : S.EndGroup i) :
    Function.Injective (a * ·) := fun b c hbc ↦
  EndGroup.ext <| (S.bijOn_comp_right a.hom).injOn b.mem c.mem (congrArg EndGroup.hom hbc)

/-- Right multiplication by `a : S.EndGroup i` is injective. -/
theorem InvariantSystem.EndGroup.mul_right_injective {S : InvariantSystem I} {i : I}
    (a : S.EndGroup i) :
    Function.Injective (· * a) := fun b c hbc ↦
  EndGroup.ext <| (S.bijOn_comp_left a.hom).injOn b.mem c.mem (congrArg EndGroup.hom hbc)

/-- Right multiplication by `a : S.EndGroup i` is surjective. -/
theorem InvariantSystem.EndGroup.mul_right_surjective {S : InvariantSystem I} {i : I}
    (a : S.EndGroup i) :
    Function.Surjective (· * a) := fun c ↦ by
  obtain ⟨b, hb, hba⟩ := (S.bijOn_comp_left a.hom).surjOn c.mem
  exact ⟨⟨b, hb⟩, EndGroup.ext hba⟩

/-- `S.EndGroup i` contains a two-sided identity element under functional composition. -/
theorem InvariantSystem.EndGroup.exists_idempotent (S : InvariantSystem I) (i : I) :
    ∃ e : S.EndGroup i, (∀ x : S.EndGroup i, e * x = x) ∧ (∀ x : S.EndGroup i, x * e = x) := by
  let a : S.EndGroup i := Classical.arbitrary (S.EndGroup i)
  obtain ⟨e, he⟩ := EndGroup.mul_right_surjective a a
  have hea : e * a = a := he
  have hee : e * e = e := by
    apply EndGroup.mul_right_injective a
    change (e * e) * a = e * a
    rw [mul_assoc, hea, hea]
  refine ⟨e, fun x ↦ ?_, fun x ↦ ?_⟩
  · apply EndGroup.mul_left_injective e
    change e * (e * x) = e * x
    rw [← mul_assoc, hee]
  · apply EndGroup.mul_right_injective e
    change (x * e) * e = x * e
    rw [mul_assoc, hee]

/-- Distinguished identity element of `S.EndGroup i` under functional composition. -/
noncomputable instance InvariantSystem.EndGroup.instOne (S : InvariantSystem I) (i : I) :
    One (S.EndGroup i) where
  one := Classical.choose (EndGroup.exists_idempotent S i)

/-- Inversion in `S.EndGroup i` with respect to functional composition. -/
noncomputable instance InvariantSystem.EndGroup.instInv (S : InvariantSystem I) (i : I) :
    Inv (S.EndGroup i) where
  inv x := Classical.choose (EndGroup.mul_right_surjective x (1 : S.EndGroup i))

/-- Group structure on `S.EndGroup i` under functional composition `(a * b).hom = b.hom ≫ a.hom`. -/
noncomputable instance InvariantSystem.EndGroup.instGroup (S : InvariantSystem I) (i : I) :
    Group (S.EndGroup i) where
  toSemigroup := EndGroup.instSemigroup S i
  toOne := EndGroup.instOne S i
  one_mul x := (Classical.choose_spec (EndGroup.exists_idempotent S i)).1 x
  mul_one x := (Classical.choose_spec (EndGroup.exists_idempotent S i)).2 x
  toInv := EndGroup.instInv S i
  inv_mul_cancel x := Classical.choose_spec (EndGroup.mul_right_surjective x (1 : S.EndGroup i))

/-- The distinguished idempotent endomorphism `e_i^i : i ⟶ i` in `S.homSet i i`, defined as the
identity element of `S.EndGroup i`. -/
@[expose] noncomputable def InvariantSystem.idem (S : InvariantSystem I) (i : I) : i ⟶ i :=
  (1 : S.EndGroup i).hom

/-- Unfolding equation for `InvariantSystem.idem`. -/
theorem InvariantSystem.idem_def (S : InvariantSystem I) (i : I) :
    S.idem i = (1 : S.EndGroup i).hom :=
  rfl

@[simp, grind =]
theorem InvariantSystem.EndGroup.one_hom (S : InvariantSystem I) (i : I) :
    (1 : S.EndGroup i).hom = S.idem i :=
  rfl

/-- The distinguished endomorphism `S.idem i` belongs to `S.homSet i i`. -/
theorem InvariantSystem.idem_mem (S : InvariantSystem I) (i : I) :
    S.idem i ∈ S.homSet i i :=
  (1 : S.EndGroup i).mem

@[simp, grind =]
theorem InvariantSystem.idem_comp_idem (S : InvariantSystem I) (i : I) :
    S.idem i ≫ S.idem i = S.idem i :=
  congrArg EndGroup.hom (mul_one (1 : S.EndGroup i))

@[simp, grind =]
theorem InvariantSystem.EndGroup.hom_comp_inv_hom {S : InvariantSystem I} {i : I}
    (a : S.EndGroup i) :
    a.hom ≫ a⁻¹.hom = S.idem i :=
  congrArg EndGroup.hom (inv_mul_cancel a)

@[simp, grind =]
theorem InvariantSystem.EndGroup.inv_hom_comp_hom {S : InvariantSystem I} {i : I}
    (a : S.EndGroup i) :
    a⁻¹.hom ≫ a.hom = S.idem i :=
  congrArg EndGroup.hom (mul_inv_cancel a)

/-- `S.idem i` is the unique idempotent morphism in `S.homSet i i`. -/
theorem InvariantSystem.eq_idem_of_mem_of_idem (S : InvariantSystem I) {i : I} {e : i ⟶ i}
    (he : e ∈ S.homSet i i) (hidem : e ≫ e = e) :
    e = S.idem i := by
  let a : S.EndGroup i := ⟨e, he⟩
  have ha : a * a = a * 1 := (EndGroup.ext hidem).trans (mul_one a).symm
  exact congrArg EndGroup.hom (mul_left_cancel ha)

/-- Pre-composing any morphism `f : i ⟶ j` with `S.idem i` produces a morphism in `S.homSet i j`. -/
theorem InvariantSystem.idem_comp_mem (S : InvariantSystem I) {i j : I} (f : i ⟶ j) :
    S.idem i ≫ f ∈ S.homSet i j :=
  (S.bijOn_comp_right f).mapsTo (S.idem_mem i)

/-- Post-composing any morphism `f : i ⟶ j` with `S.idem j` produces a morphism in
`S.homSet i j`. -/
theorem InvariantSystem.comp_idem_mem (S : InvariantSystem I) {i j : I} (f : i ⟶ j) :
    f ≫ S.idem j ∈ S.homSet i j :=
  (S.bijOn_comp_left f).mapsTo (S.idem_mem j)

/-- `S.idem i` acts as a left identity under diagrammatic composition on `S.homSet i j`. -/
theorem InvariantSystem.idem_comp_of_mem (S : InvariantSystem I) {i j : I} {f : i ⟶ j}
    (hf : f ∈ S.homSet i j) :
    S.idem i ≫ f = f := by
  refine (S.bijOn_comp_left (S.idem i)).injOn ((S.bijOn_comp_left (S.idem i)).mapsTo hf) hf ?_
  show S.idem i ≫ (S.idem i ≫ f) = S.idem i ≫ f
  rw [← Category.assoc, S.idem_comp_idem]

/-- `S.idem j` acts as a right identity under diagrammatic composition on `S.homSet i j`. -/
theorem InvariantSystem.comp_idem_of_mem (S : InvariantSystem I) {i j : I} {f : i ⟶ j}
    (hf : f ∈ S.homSet i j) :
    f ≫ S.idem j = f := by
  refine (S.bijOn_comp_right (S.idem j)).injOn ((S.bijOn_comp_right (S.idem j)).mapsTo hf) hf ?_
  show (f ≫ S.idem j) ≫ S.idem j = f ≫ S.idem j
  rw [Category.assoc, S.idem_comp_idem]

/-- The distinguished idempotents commute with every morphism `f : i ⟶ j` in `I`. -/
theorem InvariantSystem.idem_comp_eq_comp_idem (S : InvariantSystem I) {i j : I} (f : i ⟶ j) :
    S.idem i ≫ f = f ≫ S.idem j := by
  have h₁ : (S.idem i ≫ f) ≫ S.idem j = S.idem i ≫ f :=
    S.comp_idem_of_mem (S.idem_comp_mem f)
  have h₂ : S.idem i ≫ (f ≫ S.idem j) = f ≫ S.idem j :=
    S.idem_comp_of_mem (S.comp_idem_mem f)
  exact h₁.symm.trans ((Category.assoc _ _ _).trans h₂)

/-- `S.EndGroup i` is a subsingleton if and only if `S.homSet i i` is a subsingleton. -/
theorem InvariantSystem.subsingleton_endGroup_iff (S : InvariantSystem I) (i : I) :
    Subsingleton (S.EndGroup i) ↔ (S.homSet i i).Subsingleton :=
  EndGroup.equivSubtype.subsingleton_congr.trans (Set.subsingleton_coe (S.homSet i i))

end EndGroup

section EndGroupCard

variable {I : Type u₁} [Category.{v₁} I] [Nonempty I]

@[simp, grind =]
theorem InvariantSystem.natCard_endGroup (S : InvariantSystem I) (i : I) :
    Nat.card (S.EndGroup i) = S.card :=
  (S.natCard_endGroup_eq_natCard i).trans (S.natCard_homSet i i)

/-- On a nonempty category `I`, `S.EndGroup i` is trivial if and only if `S.card = 1`. -/
theorem InvariantSystem.subsingleton_endGroup_iff_card_eq_one (S : InvariantSystem I) (i : I) :
    Subsingleton (S.EndGroup i) ↔ S.card = 1 := by
  rw [← S.natCard_endGroup i, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

end EndGroupCard

/-! ### 2. Enveloping Groupoid `𝒢_I`, Retraction Functor `τ`, and Canonical Vertex Group `G_I` -/

section EnvelopingGroupoid

variable {I : Type u₁} [Category.{v₁} I]

/-- The enveloping groupoid `𝒢_I` associated to an invariant system `S` on `I`, whose objects are
those of `I` and whose morphisms `x ⟶ y` are the elements of `S.homSet x.as y.as`. -/
@[ext]
structure InvariantSystem.EnvelopingGroupoid (S : InvariantSystem I) where
  /-- The underlying object of `I`. -/
  as : I

/-- Object bijection between `I` and `S.EnvelopingGroupoid`. -/
@[expose, simps]
def InvariantSystem.envelopingGroupoidObjEquiv (S : InvariantSystem I) :
    I ≃ S.EnvelopingGroupoid where
  toFun i := ⟨i⟩
  invFun x := x.as
  left_inv _ := rfl
  right_inv _ := rfl

/-- `S.EnvelopingGroupoid` is nonempty whenever `I` is nonempty. -/
instance InvariantSystem.EnvelopingGroupoid.instNonempty [Nonempty I] (S : InvariantSystem I) :
    Nonempty S.EnvelopingGroupoid :=
  ⟨S.envelopingGroupoidObjEquiv (Classical.arbitrary I)⟩

/-- Every morphism `f ∈ S.homSet i j` admits a two-sided inverse in `S.homSet j i` relative to
`S.idem i` and `S.idem j`. -/
theorem InvariantSystem.exists_inv_mem_homSet (S : InvariantSystem I) {i j : I} {f : i ⟶ j}
    (hf : f ∈ S.homSet i j) :
    ∃ g : ↥(S.homSet j i), f ≫ g.1 = S.idem i ∧ g.1 ≫ f = S.idem j := by
  obtain ⟨g, hg, hfg⟩ := (S.bijOn_comp_left f).surjOn (S.idem_mem i)
  have hfg' : f ≫ g = S.idem i := hfg
  refine ⟨⟨g, hg⟩, hfg', S.eq_idem_of_mem_of_idem (S.comp_mem hg hf) ?_⟩
  change (g ≫ f) ≫ (g ≫ f) = g ≫ f
  rw [Category.assoc, ← Category.assoc f g f, hfg', S.idem_comp_of_mem hf]

/-- Groupoid structure on `S.EnvelopingGroupoid` with hom-sets `↥(S.homSet x.as y.as)`, identities
`S.idem x.as`, and diagrammatic composition inherited from `I`. -/
noncomputable instance InvariantSystem.EnvelopingGroupoid.instGroupoid (S : InvariantSystem I) :
    Groupoid.{v₁} S.EnvelopingGroupoid where
  Hom x y := ↥(S.homSet x.as y.as)
  id x := ⟨S.idem x.as, S.idem_mem x.as⟩
  comp f g := ⟨f.1 ≫ g.1, S.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (S.idem_comp_of_mem f.2)
  comp_id f := Subtype.ext (S.comp_idem_of_mem f.2)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)
  inv f := Classical.choose (S.exists_inv_mem_homSet f.2)
  inv_comp f := Subtype.ext (Classical.choose_spec (S.exists_inv_mem_homSet f.2)).2
  comp_inv f := Subtype.ext (Classical.choose_spec (S.exists_inv_mem_homSet f.2)).1

/-- Underlying morphism in `I` of a morphism in `S.EnvelopingGroupoid`. -/
@[expose] def InvariantSystem.EnvelopingGroupoid.homVal {S : InvariantSystem I}
    {x y : S.EnvelopingGroupoid} (s : x ⟶ y) : x.as ⟶ y.as :=
  Subtype.val (p := (· ∈ S.homSet x.as y.as)) s

/-- Every morphism in `S.EnvelopingGroupoid` belongs to `S.homSet x.as y.as`. -/
theorem InvariantSystem.EnvelopingGroupoid.homVal_mem {S : InvariantSystem I}
    {x y : S.EnvelopingGroupoid} (s : x ⟶ y) :
    EnvelopingGroupoid.homVal s ∈ S.homSet x.as y.as :=
  Subtype.property (p := (· ∈ S.homSet x.as y.as)) s

/-- Construct a morphism in `S.EnvelopingGroupoid` from `f : x.as ⟶ y.as` and
`hf : f ∈ S.homSet x.as y.as`. -/
@[expose] def InvariantSystem.EnvelopingGroupoid.homMk {S : InvariantSystem I}
    {x y : S.EnvelopingGroupoid} (f : x.as ⟶ y.as) (hf : f ∈ S.homSet x.as y.as) : x ⟶ y :=
  (⟨f, hf⟩ : ↥(S.homSet x.as y.as))

@[ext]
theorem InvariantSystem.EnvelopingGroupoid.hom_ext {S : InvariantSystem I}
    {x y : S.EnvelopingGroupoid} {f g : x ⟶ y}
    (h : EnvelopingGroupoid.homVal f = EnvelopingGroupoid.homVal g) :
    f = g :=
  Subtype.ext h

@[simp, grind =]
theorem InvariantSystem.EnvelopingGroupoid.homVal_homMk {S : InvariantSystem I}
    {x y : S.EnvelopingGroupoid} (f : x.as ⟶ y.as) (hf : f ∈ S.homSet x.as y.as) :
    EnvelopingGroupoid.homVal (EnvelopingGroupoid.homMk f hf) = f :=
  rfl

@[simp, grind =]
theorem InvariantSystem.EnvelopingGroupoid.homMk_homVal {S : InvariantSystem I}
    {x y : S.EnvelopingGroupoid} (s : x ⟶ y) :
    EnvelopingGroupoid.homMk (EnvelopingGroupoid.homVal s)
      (EnvelopingGroupoid.homVal_mem s) = s :=
  rfl

@[simp, grind =]
theorem InvariantSystem.EnvelopingGroupoid.id_homVal (S : InvariantSystem I)
    (x : S.EnvelopingGroupoid) :
    EnvelopingGroupoid.homVal (𝟙 x) = S.idem x.as :=
  rfl

@[simp, grind =]
theorem InvariantSystem.EnvelopingGroupoid.comp_homVal {S : InvariantSystem I}
    {x y z : S.EnvelopingGroupoid} (f : x ⟶ y) (g : y ⟶ z) :
    EnvelopingGroupoid.homVal (f ≫ g) =
      EnvelopingGroupoid.homVal f ≫ EnvelopingGroupoid.homVal g :=
  rfl

/-- Every hom-type `x ⟶ y` of `S.EnvelopingGroupoid` is finite. -/
instance InvariantSystem.EnvelopingGroupoid.instFiniteHom (S : InvariantSystem I)
    (x y : S.EnvelopingGroupoid) :
    Finite (x ⟶ y) :=
  S.instFiniteHomSet x.as y.as

/-- Every hom-type `x ⟶ y` of `S.EnvelopingGroupoid` is nonempty. -/
instance InvariantSystem.EnvelopingGroupoid.instNonemptyHom (S : InvariantSystem I)
    (x y : S.EnvelopingGroupoid) :
    Nonempty (x ⟶ y) :=
  S.instNonemptyHomSet x.as y.as

/-- For a nonempty category `I`, the enveloping groupoid `S.EnvelopingGroupoid` is connected. -/
instance InvariantSystem.EnvelopingGroupoid.instIsConnected [Nonempty I] (S : InvariantSystem I) :
    IsConnected S.EnvelopingGroupoid :=
  IsConnected.of_constant_of_preserves_morphisms fun _ h x y ↦ h (Classical.arbitrary (x ⟶ y))

/-- The canonical retraction functor `τ : I ⥤ S.EnvelopingGroupoid` sending each object `i` to `⟨i⟩`
and each morphism `f : i ⟶ j` to `⟨S.idem i ≫ f ≫ S.idem j, _⟩`. -/
@[expose, implicit_reducible]
noncomputable def InvariantSystem.toEnvelopingGroupoid (S : InvariantSystem I) :
    I ⥤ S.EnvelopingGroupoid where
  obj i := ⟨i⟩
  map {i j} f := EnvelopingGroupoid.homMk (S.idem i ≫ f ≫ S.idem j)
    (S.idem_comp_mem (f ≫ S.idem j))
  map_id i := by
    ext
    simp [S.idem_comp_idem]
  map_comp {i j k} f g := by
    ext
    simp only [EnvelopingGroupoid.homVal_homMk, EnvelopingGroupoid.comp_homVal]
    calc
      S.idem i ≫ (f ≫ g) ≫ S.idem k
        = (S.idem i ≫ S.idem i) ≫ (f ≫ g) ≫ S.idem k := by rw [S.idem_comp_idem]
      _ = S.idem i ≫ (S.idem i ≫ f) ≫ g ≫ S.idem k := by simp only [Category.assoc]
      _ = S.idem i ≫ (f ≫ S.idem j) ≫ g ≫ S.idem k := by rw [S.idem_comp_eq_comp_idem f]
      _ = S.idem i ≫ f ≫ (S.idem j ≫ S.idem j) ≫ g ≫ S.idem k := by
          rw [S.idem_comp_idem]; simp only [Category.assoc]
      _ = (S.idem i ≫ f ≫ S.idem j) ≫ (S.idem j ≫ g ≫ S.idem k) := by
          simp only [Category.assoc]

/-- Unfolding equation for `InvariantSystem.toEnvelopingGroupoid` on morphisms. -/
theorem InvariantSystem.toEnvelopingGroupoid_def (S : InvariantSystem I) {i j : I} (f : i ⟶ j) :
    S.toEnvelopingGroupoid.map f =
      EnvelopingGroupoid.homMk (x := ⟨i⟩) (y := ⟨j⟩) (S.idem i ≫ f ≫ S.idem j)
        (S.idem_comp_mem (f ≫ S.idem j)) :=
  rfl

@[simp, grind =]
theorem InvariantSystem.toEnvelopingGroupoid_obj (S : InvariantSystem I) (i : I) :
    S.toEnvelopingGroupoid.obj i = ⟨i⟩ :=
  rfl

@[simp, grind =]
theorem InvariantSystem.toEnvelopingGroupoid_map_homVal (S : InvariantSystem I) {i j : I}
    (f : i ⟶ j) :
    EnvelopingGroupoid.homVal (S.toEnvelopingGroupoid.map f) = S.idem i ≫ f ≫ S.idem j :=
  rfl

/-- On morphisms belonging to `S.homSet i j`, `S.toEnvelopingGroupoid` acts as the identity. -/
theorem InvariantSystem.toEnvelopingGroupoid_map_of_mem (S : InvariantSystem I) {i j : I}
    {f : i ⟶ j} (hf : f ∈ S.homSet i j) :
    S.toEnvelopingGroupoid.map f = EnvelopingGroupoid.homMk (x := ⟨i⟩) (y := ⟨j⟩) f hf := by
  ext
  rw [toEnvelopingGroupoid_map_homVal, EnvelopingGroupoid.homVal_homMk,
    S.comp_idem_of_mem hf, S.idem_comp_of_mem hf]

@[simp, grind =]
theorem InvariantSystem.toEnvelopingGroupoid_map_homVal_eq (S : InvariantSystem I)
    {x y : S.EnvelopingGroupoid} (s : x ⟶ y) :
    S.toEnvelopingGroupoid.map (EnvelopingGroupoid.homVal s) = s :=
  S.toEnvelopingGroupoid_map_of_mem (EnvelopingGroupoid.homVal_mem s)

/-- The retraction functor `S.toEnvelopingGroupoid` is surjective on every hom-set. -/
theorem InvariantSystem.surjective_toEnvelopingGroupoid_map (S : InvariantSystem I) (i j : I) :
    Function.Surjective (@S.toEnvelopingGroupoid.map i j) :=
  fun s ↦ ⟨EnvelopingGroupoid.homVal s,
    S.toEnvelopingGroupoid_map_of_mem (EnvelopingGroupoid.homVal_mem s)⟩

/-- The retraction functor `S.toEnvelopingGroupoid` is full. -/
instance InvariantSystem.instFullToEnvelopingGroupoid (S : InvariantSystem I) :
    S.toEnvelopingGroupoid.Full where
  map_surjective := S.surjective_toEnvelopingGroupoid_map _ _

/-- Fully faithful inclusion functor `SingleObj (S.EndGroup i) ⥤ S.EnvelopingGroupoid` sending the
unique object to `⟨i⟩` and each `a : S.EndGroup i` to `⟨a.hom, a.mem⟩`. -/
@[expose, implicit_reducible]
noncomputable def InvariantSystem.singleObjFunctor (S : InvariantSystem I) (i : I) :
    SingleObj (S.EndGroup i) ⥤ S.EnvelopingGroupoid where
  obj _ := ⟨i⟩
  map a := EnvelopingGroupoid.homMk a.hom a.mem
  map_id _ := by
    ext
    exact EndGroup.one_hom S i
  map_comp _ _ := rfl

@[simp, grind =]
theorem InvariantSystem.singleObjFunctor_obj (S : InvariantSystem I) (i : I)
    (x : SingleObj (S.EndGroup i)) :
    (S.singleObjFunctor i).obj x = ⟨i⟩ :=
  rfl

@[simp, grind =]
theorem InvariantSystem.singleObjFunctor_map (S : InvariantSystem I) (i : I)
    (a : S.EndGroup i) :
    (S.singleObjFunctor i).map (X := SingleObj.star _) (Y := SingleObj.star _) a =
      EnvelopingGroupoid.homMk (x := ⟨i⟩) (y := ⟨i⟩) a.hom a.mem :=
  rfl

private def fullyFaithfulSingleObjFunctor (S : InvariantSystem I) (i : I) :
    (S.singleObjFunctor i).FullyFaithful where
  preimage f :=
    ⟨InvariantSystem.EnvelopingGroupoid.homVal f,
     InvariantSystem.EnvelopingGroupoid.homVal_mem f⟩

private lemma essSurj_singleObjFunctor (S : InvariantSystem I) (i : I) :
    (S.singleObjFunctor i).EssSurj where
  mem_essImage x :=
    ⟨SingleObj.star (S.EndGroup i),
      ⟨asIso (Classical.arbitrary ((⟨i⟩ : S.EnvelopingGroupoid) ⟶ x))⟩⟩

/-- `(S.singleObjFunctor i)` is an equivalence of categories. -/
instance InvariantSystem.instIsEquivalenceSingleObjFunctor (S : InvariantSystem I) (i : I) :
    (S.singleObjFunctor i).IsEquivalence := by
  have : (S.singleObjFunctor i).Full := (fullyFaithfulSingleObjFunctor S i).full
  have : (S.singleObjFunctor i).Faithful := (fullyFaithfulSingleObjFunctor S i).faithful
  have : (S.singleObjFunctor i).EssSurj := essSurj_singleObjFunctor S i
  exact {}

/-- Categorical equivalence `SingleObj (S.EndGroup i) ≌ S.EnvelopingGroupoid` identifying the
enveloping groupoid with the single-object category of the vertex group at `i`. -/
@[expose] noncomputable def InvariantSystem.singleObjEquivalence (S : InvariantSystem I) (i : I) :
    SingleObj (S.EndGroup i) ≌ S.EnvelopingGroupoid :=
  (S.singleObjFunctor i).asEquivalence

@[simp, grind =]
theorem InvariantSystem.singleObjEquivalence_functor (S : InvariantSystem I) (i : I) :
    (S.singleObjEquivalence i).functor = S.singleObjFunctor i :=
  rfl

/-- Group isomorphism `S.EndGroup i ≃* S.EndGroup j` induced by conjugation with a morphism
`φ : ⟨i⟩ ⟶ ⟨j⟩` in `S.EnvelopingGroupoid`. -/
@[expose, simps!]
noncomputable def InvariantSystem.endGroupMulEquivOfHom {S : InvariantSystem I} {i j : I}
    (φ : (⟨i⟩ : S.EnvelopingGroupoid) ⟶ ⟨j⟩) :
    S.EndGroup i ≃* S.EndGroup j where
  toFun a :=
    ⟨EnvelopingGroupoid.homVal
      (inv φ ≫ EnvelopingGroupoid.homMk (x := ⟨i⟩) (y := ⟨i⟩) a.hom a.mem ≫ φ),
     EnvelopingGroupoid.homVal_mem
      (inv φ ≫ EnvelopingGroupoid.homMk (x := ⟨i⟩) (y := ⟨i⟩) a.hom a.mem ≫ φ)⟩
  invFun b :=
    ⟨EnvelopingGroupoid.homVal
      (φ ≫ EnvelopingGroupoid.homMk (x := ⟨j⟩) (y := ⟨j⟩) b.hom b.mem ≫ inv φ),
     EnvelopingGroupoid.homVal_mem
      (φ ≫ EnvelopingGroupoid.homMk (x := ⟨j⟩) (y := ⟨j⟩) b.hom b.mem ≫ inv φ)⟩
  left_inv a := by
    let aHom : (⟨i⟩ : S.EnvelopingGroupoid) ⟶ ⟨i⟩ :=
      EnvelopingGroupoid.homMk a.hom a.mem
    have h : φ ≫ (inv φ ≫ aHom ≫ φ) ≫ inv φ = aHom := by simp
    exact EndGroup.ext (congrArg EnvelopingGroupoid.homVal h)
  right_inv b := by
    let bHom : (⟨j⟩ : S.EnvelopingGroupoid) ⟶ ⟨j⟩ :=
      EnvelopingGroupoid.homMk b.hom b.mem
    have h : inv φ ≫ (φ ≫ bHom ≫ inv φ) ≫ φ = bHom := by simp
    exact EndGroup.ext (congrArg EnvelopingGroupoid.homVal h)
  map_mul' a₁ a₂ := by
    let a₁Hom : (⟨i⟩ : S.EnvelopingGroupoid) ⟶ ⟨i⟩ :=
      EnvelopingGroupoid.homMk a₁.hom a₁.mem
    let a₂Hom : (⟨i⟩ : S.EnvelopingGroupoid) ⟶ ⟨i⟩ :=
      EnvelopingGroupoid.homMk a₂.hom a₂.mem
    have h : inv φ ≫ (a₂Hom ≫ a₁Hom) ≫ φ = (inv φ ≫ a₂Hom ≫ φ) ≫ (inv φ ≫ a₁Hom ≫ φ) := by
      simp
    exact EndGroup.ext (congrArg EnvelopingGroupoid.homVal h)

/-- Isomorphism between vertex groups `S.EndGroup i ≃* S.EndGroup j` for any `i, j : I`. -/
@[expose] noncomputable def InvariantSystem.endGroupMulEquiv (S : InvariantSystem I) (i j : I) :
    S.EndGroup i ≃* S.EndGroup j :=
  S.endGroupMulEquivOfHom (Classical.arbitrary ((⟨i⟩ : S.EnvelopingGroupoid) ⟶ ⟨j⟩))

/-- Unfolding equation for `InvariantSystem.endGroupMulEquiv`. -/
theorem InvariantSystem.endGroupMulEquiv_def (S : InvariantSystem I) (i j : I) :
    S.endGroupMulEquiv i j =
      S.endGroupMulEquivOfHom (Classical.arbitrary ((⟨i⟩ : S.EnvelopingGroupoid) ⟶ ⟨j⟩)) :=
  rfl

end EnvelopingGroupoid

section VertexGroup

variable {I : Type u₁} [Category.{v₁} I] [Nonempty I]

/-- The canonical finite vertex group `G_I` associated to an invariant system `S` on a nonempty
category `I`, realized as the endomorphism group `S.EndGroup` at an arbitrary object of `I`. -/
@[expose, reducible]
def InvariantSystem.VertexGroup (S : InvariantSystem I) : Type v₁ :=
  S.EndGroup (Classical.arbitrary I)

/-- Unfolding equation for `InvariantSystem.VertexGroup`. -/
theorem InvariantSystem.vertexGroup_def (S : InvariantSystem I) :
    S.VertexGroup = S.EndGroup (Classical.arbitrary I) :=
  rfl

/-- Group structure on `S.VertexGroup`. -/
noncomputable instance InvariantSystem.instGroupVertexGroup (S : InvariantSystem I) :
    Group S.VertexGroup :=
  EndGroup.instGroup S (Classical.arbitrary I)

/-- Finiteness of `S.VertexGroup`. -/
instance InvariantSystem.instFiniteVertexGroup (S : InvariantSystem I) :
    Finite S.VertexGroup :=
  EndGroup.instFinite S (Classical.arbitrary I)

/-- `S.VertexGroup` has cardinality `S.card`. -/
theorem InvariantSystem.natCard_vertexGroup (S : InvariantSystem I) :
    Nat.card S.VertexGroup = S.card :=
  S.natCard_endGroup (Classical.arbitrary I)

/-- `S.VertexGroup` is trivial if and only if `S.card = 1`. -/
theorem InvariantSystem.subsingleton_vertexGroup_iff_card_eq_one (S : InvariantSystem I) :
    Subsingleton S.VertexGroup ↔ S.card = 1 :=
  S.subsingleton_endGroup_iff_card_eq_one (Classical.arbitrary I)

/-- Group isomorphism `S.VertexGroup ≃* S.EndGroup i` for any object `i : I`. -/
noncomputable def InvariantSystem.vertexGroupMulEquiv (S : InvariantSystem I) (i : I) :
    S.VertexGroup ≃* S.EndGroup i :=
  S.endGroupMulEquiv (Classical.arbitrary I) i

/-- Categorical equivalence `SingleObj S.VertexGroup ≌ S.EnvelopingGroupoid`. -/
noncomputable def InvariantSystem.vertexGroupEquivalence (S : InvariantSystem I) :
    SingleObj S.VertexGroup ≌ S.EnvelopingGroupoid :=
  S.singleObjEquivalence (Classical.arbitrary I)

end VertexGroup

/-! ### 3. Reduction of Frobenius Diagram Shapes to the Vertex Group -/

section WithOneEndGroupHelpers

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I]

@[implicit_reducible]
private def withOneEndGroupFunctor (S : InvariantSystem I) (i₀ : I) :
    SingleObj (WithOne (S.EndGroup i₀)) ⥤ I where
  obj _ := i₀
  map m := WithOne.recOneCoe (𝟙 i₀) InvariantSystem.EndGroup.hom m
  map_id _ := rfl
  map_comp {x y z} m₁ m₂ := by
    obtain rfl := Subsingleton.elim x (SingleObj.star (WithOne (S.EndGroup i₀)))
    obtain rfl := Subsingleton.elim y (SingleObj.star (WithOne (S.EndGroup i₀)))
    obtain rfl := Subsingleton.elim z (SingleObj.star (WithOne (S.EndGroup i₀)))
    rw [SingleObj.comp_as_mul]
    let a₁ : WithOne (S.EndGroup i₀) := m₁
    let a₂ : WithOne (S.EndGroup i₀) := m₂
    change WithOne.recOneCoe (𝟙 i₀) InvariantSystem.EndGroup.hom (a₂ * a₁) =
      WithOne.recOneCoe (𝟙 i₀) InvariantSystem.EndGroup.hom a₁ ≫
        WithOne.recOneCoe (𝟙 i₀) InvariantSystem.EndGroup.hom a₂
    induction a₁ using WithOne.recOneCoe with
    | one => simp
    | coe g₁ =>
      induction a₂ using WithOne.recOneCoe with
      | one => simp
      | coe g₂ => rw [← WithOne.coe_mul]; rfl

private lemma limit_π_withOneEndGroupFunctor_map_of_mem (S : InvariantSystem I) (i₀ : I)
    [HasLimitsOfShape (SingleObj (WithOne (S.EndGroup i₀))) C] (F : I ⥤ C)
    {s : i₀ ⟶ i₀} (hs : s ∈ S.homSet i₀ i₀) :
    let J := withOneEndGroupFunctor S i₀
    let sW := SingleObj.star (WithOne (S.EndGroup i₀))
    limit.π (J ⋙ F) sW ≫ F.map s = limit.π (J ⋙ F) sW := by
  intro J sW
  let g : S.EndGroup i₀ := ⟨s, hs⟩
  let m : sW ⟶ sW := (g : WithOne (S.EndGroup i₀))
  exact limit.w (J ⋙ F) m

private lemma limit_π_withOneEndGroupFunctor_map_eq (S : InvariantSystem I) (i₀ : I)
    [HasLimitsOfShape (SingleObj (WithOne (S.EndGroup i₀))) C] (F : I ⥤ C)
    {j : I} (f₁ f₂ : i₀ ⟶ j) :
    let J := withOneEndGroupFunctor S i₀
    let sW := SingleObj.star (WithOne (S.EndGroup i₀))
    limit.π (J ⋙ F) sW ≫ F.map f₁ = limit.π (J ⋙ F) sW ≫ F.map f₂ := by
  intro J sW
  have aux (f : i₀ ⟶ j) :
      limit.π (J ⋙ F) sW ≫ F.map (S.isInvariantSystem.nonempty i₀ j).some =
        limit.π (J ⋙ F) sW ≫ F.map f := by
    obtain ⟨s, hs, hsf⟩ :=
      (S.bijOn_comp_right f).surjOn (S.isInvariantSystem.nonempty i₀ j).some_mem
    have hsf' : s ≫ f = (S.isInvariantSystem.nonempty i₀ j).some := hsf
    rw [← hsf', F.map_comp, ← Category.assoc,
      limit_π_withOneEndGroupFunctor_map_of_mem S i₀ F hs]
  exact (aux f₁).symm.trans (aux f₂)

@[simps, implicit_reducible]
private noncomputable def coneFromWithOneEndGroup (S : InvariantSystem I) (i₀ : I)
    [HasLimitsOfShape (SingleObj (WithOne (S.EndGroup i₀))) C] (F : I ⥤ C) :
    Cone F where
  pt := limit (withOneEndGroupFunctor S i₀ ⋙ F)
  π :=
    { app := fun j ↦
        limit.π (withOneEndGroupFunctor S i₀ ⋙ F) (SingleObj.star _) ≫
          F.map (S.isInvariantSystem.nonempty i₀ j).some
      naturality := fun {j k} u ↦ by
        dsimp
        rw [Category.id_comp, Category.assoc, ← F.map_comp]
        exact limit_π_withOneEndGroupFunctor_map_eq S i₀ F _ _ }

private noncomputable def withOneEndGroupLimIso (S : InvariantSystem I) (i₀ : I)
    [HasLimitsOfSize.{v, 0} C] [HasLimits C] :
    ((Functor.whiskeringLeft (SingleObj (WithOne (S.EndGroup i₀))) I C).obj
      (withOneEndGroupFunctor S i₀)) ⋙ lim ≅ (lim : (I ⥤ C) ⥤ C) :=
  let J := withOneEndGroupFunctor S i₀
  let sW := SingleObj.star (WithOne (S.EndGroup i₀))
  NatIso.ofComponents
    (fun F ↦
      { hom := limit.lift F (coneFromWithOneEndGroup S i₀ F)
        inv := limit.lift (J ⋙ F) ((limit.cone F).whisker J)
        hom_inv_id := by
          apply limit.hom_ext
          intro x
          obtain rfl := Subsingleton.elim x sW
          dsimp [J]
          rw [Category.id_comp, Category.assoc, limit.lift_π]
          dsimp [J]
          rw [limit.lift_π]
          dsimp [coneFromWithOneEndGroup, J]
          exact limit_π_withOneEndGroupFunctor_map_of_mem S i₀ F
            (S.isInvariantSystem.nonempty i₀ i₀).some_mem
        inv_hom_id := by
          apply limit.hom_ext
          intro j
          dsimp [J]
          rw [Category.id_comp, Category.assoc, limit.lift_π]
          dsimp [coneFromWithOneEndGroup, J]
          rw [← Category.assoc, limit.lift_π]
          exact limit.w F (S.isInvariantSystem.nonempty i₀ j).some })
    (fun {F₁ F₂} α ↦ by
      apply limit.hom_ext
      intro j
      dsimp [J]
      rw [Category.assoc, limit.lift_π, Category.assoc, limMap_π, limit.lift_π_assoc]
      dsimp [coneFromWithOneEndGroup, J]
      rw [limMap_π_assoc, Category.assoc, α.naturality]
      rfl)

private lemma map_colimit_ι_withOneEndGroupFunctor_of_mem (S : InvariantSystem I) (i₀ : I)
    [HasColimitsOfShape (SingleObj (WithOne (S.EndGroup i₀))) C] (F : I ⥤ C)
    {s : i₀ ⟶ i₀} (hs : s ∈ S.homSet i₀ i₀) :
    let J := withOneEndGroupFunctor S i₀
    let sW := SingleObj.star (WithOne (S.EndGroup i₀))
    F.map s ≫ colimit.ι (J ⋙ F) sW = colimit.ι (J ⋙ F) sW := by
  intro J sW
  let g : S.EndGroup i₀ := ⟨s, hs⟩
  let m : sW ⟶ sW := (g : WithOne (S.EndGroup i₀))
  exact colimit.w (J ⋙ F) m

private lemma map_colimit_ι_withOneEndGroupFunctor_eq (S : InvariantSystem I) (i₀ : I)
    [HasColimitsOfShape (SingleObj (WithOne (S.EndGroup i₀))) C] (F : I ⥤ C)
    {j : I} (f₁ f₂ : j ⟶ i₀) :
    let J := withOneEndGroupFunctor S i₀
    let sW := SingleObj.star (WithOne (S.EndGroup i₀))
    F.map f₁ ≫ colimit.ι (J ⋙ F) sW = F.map f₂ ≫ colimit.ι (J ⋙ F) sW := by
  intro J sW
  have aux (f : j ⟶ i₀) :
      F.map (S.isInvariantSystem.nonempty j i₀).some ≫ colimit.ι (J ⋙ F) sW =
        F.map f ≫ colimit.ι (J ⋙ F) sW := by
    obtain ⟨s, hs, hfs⟩ :=
      (S.bijOn_comp_left f).surjOn (S.isInvariantSystem.nonempty j i₀).some_mem
    have hfs' : f ≫ s = (S.isInvariantSystem.nonempty j i₀).some := hfs
    rw [← hfs', F.map_comp, Category.assoc,
      map_colimit_ι_withOneEndGroupFunctor_of_mem S i₀ F hs]
  exact (aux f₁).symm.trans (aux f₂)

@[simps, implicit_reducible]
private noncomputable def coconeFromWithOneEndGroup (S : InvariantSystem I) (i₀ : I)
    [HasColimitsOfShape (SingleObj (WithOne (S.EndGroup i₀))) C] (F : I ⥤ C) :
    Cocone F where
  pt := colimit (withOneEndGroupFunctor S i₀ ⋙ F)
  ι :=
    { app := fun j ↦
        F.map (S.isInvariantSystem.nonempty j i₀).some ≫
          colimit.ι (withOneEndGroupFunctor S i₀ ⋙ F) (SingleObj.star _)
      naturality := fun {j k} u ↦ by
        dsimp
        rw [Category.comp_id, ← Category.assoc, ← F.map_comp]
        exact map_colimit_ι_withOneEndGroupFunctor_eq S i₀ F _ _ }

private noncomputable def withOneEndGroupColimIso (S : InvariantSystem I) (i₀ : I)
    [HasColimitsOfSize.{v, 0} C] [HasColimits C] :
    ((Functor.whiskeringLeft (SingleObj (WithOne (S.EndGroup i₀))) I C).obj
      (withOneEndGroupFunctor S i₀)) ⋙ colim ≅ (colim : (I ⥤ C) ⥤ C) :=
  let J := withOneEndGroupFunctor S i₀
  let sW := SingleObj.star (WithOne (S.EndGroup i₀))
  NatIso.ofComponents
    (fun F ↦
      { hom := colimit.desc (J ⋙ F) ((colimit.cocone F).whisker J)
        inv := colimit.desc F (coconeFromWithOneEndGroup S i₀ F)
        hom_inv_id := by
          apply colimit.hom_ext
          intro x
          obtain rfl := Subsingleton.elim x sW
          dsimp [J]
          rw [Category.comp_id, colimit.ι_desc_assoc]
          dsimp [J]
          rw [colimit.ι_desc]
          dsimp [coconeFromWithOneEndGroup, J]
          exact map_colimit_ι_withOneEndGroupFunctor_of_mem S i₀ F
            (S.isInvariantSystem.nonempty i₀ i₀).some_mem
        inv_hom_id := by
          apply colimit.hom_ext
          intro j
          dsimp [J]
          rw [Category.comp_id, colimit.ι_desc_assoc]
          dsimp [coconeFromWithOneEndGroup, J]
          rw [Category.assoc, colimit.ι_desc]
          exact colimit.w F (S.isInvariantSystem.nonempty j i₀).some })
    (fun {F₁ F₂} α ↦ by
      apply colimit.hom_ext
      intro x
      obtain rfl := Subsingleton.elim x sW
      dsimp [J]
      rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
      dsimp [J]
      rw [ι_colimMap])

end WithOneEndGroupHelpers

section RetractHelpers

variable {C : Type u} [Category.{v} C] {I : Type v} [SmallCategory I]

@[simps, implicit_reducible]
private noncomputable def retractLimCone [HasLimits C] (S : InvariantSystem I)
    (F : S.EnvelopingGroupoid ⥤ C) :
    Cone F where
  pt := limit (S.toEnvelopingGroupoid ⋙ F)
  π :=
    { app := fun x ↦ limit.π (S.toEnvelopingGroupoid ⋙ F) x.as
      naturality := fun {x y} s ↦ by
        dsimp
        rw [Category.id_comp,
          ← limit.w (S.toEnvelopingGroupoid ⋙ F) (InvariantSystem.EnvelopingGroupoid.homVal s)]
        dsimp
        rw [S.toEnvelopingGroupoid_map_homVal_eq] }

private noncomputable def retractLimIso [HasLimits C] (S : InvariantSystem I) :
    ((Functor.whiskeringLeft I S.EnvelopingGroupoid C).obj S.toEnvelopingGroupoid) ⋙ lim ≅
      (lim : (S.EnvelopingGroupoid ⥤ C) ⥤ C) :=
  NatIso.ofComponents
    (fun F ↦
      { hom := limit.lift F (retractLimCone S F)
        inv := limit.lift (S.toEnvelopingGroupoid ⋙ F)
          ((limit.cone F).whisker S.toEnvelopingGroupoid)
        hom_inv_id := by
          apply limit.hom_ext
          intro i
          dsimp
          rw [Category.id_comp, Category.assoc, limit.lift_π]
          dsimp
          rw [limit.lift_π]
          rfl
        inv_hom_id := by
          apply limit.hom_ext
          intro x
          dsimp
          rw [Category.id_comp, Category.assoc, limit.lift_π]
          dsimp
          rw [limit.lift_π]
          rfl })
    (fun {F₁ F₂} α ↦ by
      apply limit.hom_ext
      intro x
      dsimp [retractLimCone]
      rw [Category.assoc, limit.lift_π, limMap_π, Category.assoc, limMap_π,
        limit.lift_π_assoc]
      rfl)

@[simps, implicit_reducible]
private noncomputable def retractColimCocone [HasColimits C] (S : InvariantSystem I)
    (F : S.EnvelopingGroupoid ⥤ C) :
    Cocone F where
  pt := colimit (S.toEnvelopingGroupoid ⋙ F)
  ι :=
    { app := fun x ↦ colimit.ι (S.toEnvelopingGroupoid ⋙ F) x.as
      naturality := fun {x y} s ↦ by
        dsimp
        rw [Category.comp_id,
          ← colimit.w (S.toEnvelopingGroupoid ⋙ F) (InvariantSystem.EnvelopingGroupoid.homVal s)]
        dsimp
        rw [S.toEnvelopingGroupoid_map_homVal_eq] }

private noncomputable def retractColimIso [HasColimits C] (S : InvariantSystem I) :
    ((Functor.whiskeringLeft I S.EnvelopingGroupoid C).obj S.toEnvelopingGroupoid) ⋙ colim ≅
      (colim : (S.EnvelopingGroupoid ⥤ C) ⥤ C) :=
  NatIso.ofComponents
    (fun F ↦
      { hom := colimit.desc (S.toEnvelopingGroupoid ⋙ F)
          ((colimit.cocone F).whisker S.toEnvelopingGroupoid)
        inv := colimit.desc F (retractColimCocone S F)
        hom_inv_id := by
          apply colimit.hom_ext
          intro i
          dsimp
          rw [Category.comp_id, colimit.ι_desc_assoc]
          dsimp
          rw [colimit.ι_desc]
          rfl
        inv_hom_id := by
          apply colimit.hom_ext
          intro x
          dsimp
          rw [Category.comp_id, colimit.ι_desc_assoc]
          dsimp
          rw [colimit.ι_desc]
          rfl })
    (fun {F₁ F₂} α ↦ by
      apply colimit.hom_ext
      intro i
      dsimp
      rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
      dsimp
      rw [ι_colimMap])

end RetractHelpers

section FrobeniusReduction

variable {C : Type u} [Category.{v} C] [HasLimits C] [HasColimits C]
  {I : Type v} [SmallCategory I]

/-- Proposition 2.8 (TeX label `pr:cat<>grp`, `main.tex:550-554`): for a complete and cocomplete
category `C` and a small category `I` equipped with an invariant system `S`, `I` is a Frobenius
diagram shape in `C` if and only if the single-object category of the vertex group `S.EndGroup i₀`
at `i₀ : I` is a Frobenius diagram shape in `C`. -/
theorem InvariantSystem.isFrobeniusCategory_iff_singleObj_endGroup (S : InvariantSystem I)
    (i₀ : I) :
    IsFrobeniusCategory C I ↔ IsFrobeniusCategory C (SingleObj (S.EndGroup i₀)) := by
  refine ⟨fun hI ↦ ?_, fun hG ↦ ?_⟩
  · rw [(S.singleObjEquivalence i₀).isFrobeniusCategory_congr_right]
    obtain ⟨eI⟩ := (isFrobeniusCategory_iff_nonempty_lim_iso_colim (C := C) (I := I)).mp hI
    rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
    exact ⟨(retractLimIso (C := C) S).symm ≪≫
      Functor.isoWhiskerLeft
        ((Functor.whiskeringLeft I S.EnvelopingGroupoid C).obj S.toEnvelopingGroupoid) eI ≪≫
      retractColimIso (C := C) S⟩
  · have hW : IsFrobeniusCategory C (SingleObj (WithOne (S.EndGroup i₀))) :=
      isFrobeniusCategory_singleObj_withOne_of_group (C := C) (G := S.EndGroup i₀)
    have := hasLimitsOfSizeShrink.{v, 0, 0, v} C
    have := hasColimitsOfSizeShrink.{v, 0, 0, v} C
    obtain ⟨eW⟩ :=
      (isFrobeniusCategory_iff_nonempty_lim_iso_colim
        (C := C) (I := SingleObj (WithOne (S.EndGroup i₀)))).mp hW
    rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
    exact ⟨(withOneEndGroupLimIso (C := C) S i₀).symm ≪≫
      Functor.isoWhiskerLeft
        ((Functor.whiskeringLeft (SingleObj (WithOne (S.EndGroup i₀))) I C).obj
          (withOneEndGroupFunctor S i₀)) eW ≪≫
      withOneEndGroupColimIso (C := C) S i₀⟩

/-- Enveloping-groupoid form of Proposition 2.8 (TeX label `pr:cat<>grp`, `main.tex:550-554`): for
a complete and cocomplete category `C` and a nonempty small category `I` equipped with an invariant
system `S`, `I` is a Frobenius diagram shape in `C` if and only if the enveloping groupoid
`S.EnvelopingGroupoid` is a Frobenius diagram shape in `C`. -/
theorem InvariantSystem.isFrobeniusCategory_iff_envelopingGroupoid [Nonempty I]
    (S : InvariantSystem I) :
    IsFrobeniusCategory C I ↔ IsFrobeniusCategory C S.EnvelopingGroupoid :=
  (S.isFrobeniusCategory_iff_singleObj_endGroup (Classical.arbitrary I)).trans
    (S.singleObjEquivalence (Classical.arbitrary I)).isFrobeniusCategory_congr_right

/-- Proposition 2.8 (TeX label `pr:cat<>grp`, `main.tex:550-554`): for a complete and cocomplete
category `C` and a nonempty small category `I` equipped with an invariant system `S`, `I` is a
Frobenius diagram shape in `C` if and only if the single-object category `SingleObj S.VertexGroup`
of the canonical vertex group is a Frobenius diagram shape in `C`. -/
theorem InvariantSystem.isFrobeniusCategory_iff_singleObj_vertexGroup [Nonempty I]
    (S : InvariantSystem I) :
    IsFrobeniusCategory C I ↔ IsFrobeniusCategory C (SingleObj S.VertexGroup) :=
  S.isFrobeniusCategory_iff_envelopingGroupoid.trans
    S.vertexGroupEquivalence.symm.isFrobeniusCategory_congr_right

end FrobeniusReduction

end Papers.arxiv_0902_4012
