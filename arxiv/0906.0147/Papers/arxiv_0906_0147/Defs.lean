module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Tanaka, "Hahn Decomposition Theorem of
   Signed Lattice Measure", arXiv:0906.0147, https://arxiv.org/abs/0906.0147. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Preliminaries and Definitions for Signed Lattice Measures

This module formalizes the lattice-theoretic preliminaries, complementation axioms, complete
Heyting algebras, lattice $\sigma$-algebras, lattice measures, signed lattice measures, and
positive and negative lattice elements from Sections 2 and 3 of Jun Tanaka,
*Hahn Decomposition Theorem of Signed Lattice Measure* (`arXiv:0906.0147v1`).

## Main declarations

* `Papers.arxiv_0906_0147.orderIsoOfBijectiveLatticeHom`: a bijective lattice homomorphism is an
  order isomorphism.
* `Papers.arxiv_0906_0147.IsDistributiveLaw`: the standard distributive law `(L4)` on a lattice,
  together with `IsPrintedL4` and `not_isPrintedL4_of_nontrivial` analyzing the printed formula.
* `Papers.arxiv_0906_0147.IsLatticeComplement`: a unary operator satisfying excluded middle
  `(L5)`, non-contradiction `(L6)`, antitonicity `(L7)`, and double negation `(L8)`.
* `Papers.arxiv_0906_0147.inf_compl_eq_bot_of_excludedMiddle_antitone_involutive`: in any bounded
  lattice, `(L5)`, `(L7)`, and `(L8)` automatically entail `(L6)` ($x \sqcap c(x) = \bot$).
* `Papers.arxiv_0906_0147.completeBooleanAlgebraOfStandingAxioms`: every complete distributive
  lattice equipped with an operator obeying `(L5)`, `(L7)`, and `(L8)` is a complete Boolean
  algebra.
* `Papers.arxiv_0906_0147.IsCompleteHeytingAlgebra`: complete Heyting algebra (frame) condition
  $\bigsqcup_i (x_i \sqcap y) = (\bigsqcup_i x_i) \sqcap y$ and equivalence with `Order.Frame`.
* `Papers.arxiv_0906_0147.LatticeSigmaAlgebra` and `generateSigmaAlgebra`: lattice
  $\sigma$-algebras and the generated lattice $\sigma$-algebra $\sigma(\mathcal{L})$.
* `Papers.arxiv_0906_0147.IsLatticeMeasure`, `IsSignedLatticeMeasure`, and
  `IsModularSignedLatticeMeasure`: nonnegative lattice measures, monotone signed lattice measures,
  and general modular countably continuous signed lattice measures.
* `Papers.arxiv_0906_0147.IsPositiveLattice` and `IsNegativeLattice`: positive and negative
  measurable lattice elements.

## Source correspondence

* Lattice axioms `(L1)`--`(L3)` (`main.tex:61-73`): `Lattice`.
* Lattice homomorphism and isomorphism (`main.tex:76-83`): `LatticeHom` and
  `orderIsoOfBijectiveLatticeHom`.
* Distributive law `(L4)` (`main.tex:85-92`): `IsDistributiveLaw` (and `IsPrintedL4`).
* Complete lattice, Boolean lattice, and lattice complement `(L5)`--`(L8)` (`main.tex:94-111, 127`):
  `CompleteLattice`, `BooleanAlgebra`, `IsLatticeComplement`, `compl_unique_of_isDistributiveLaw`,
  `map_top_eq_bot_of_antitone_involutive`, `map_bot_eq_top_of_antitone_involutive`,
  `deMorgan_inf_of_antitone_involutive`, `deMorgan_sup_of_antitone_involutive`, and
  `powerSet_isLatticeComplement`.
* Definition 1, complete Heyting algebra (`main.tex:112-122`): `IsCompleteHeytingAlgebra`,
  `isCompleteHeytingAlgebra_iff_exists_frame`, and `isCompleteHeytingAlgebra_of_standingAxioms`.
* Standing lattice hypothesis (`main.tex:133`):
  `inf_compl_eq_bot_of_excludedMiddle_antitone_involutive` and
  `completeBooleanAlgebraOfStandingAxioms`.
* Definition 2, lattice $\sigma$-algebra and $\sigma(\mathcal{L})$ (`main.tex:138-149`):
  `LatticeSigmaAlgebra` and `generateSigmaAlgebra`.
* Definition 3 (`main.tex:151-164`): `IsLatticeMeasure`.
* Signed difference $m_1 - m_2$ (`main.tex:178`) and Definition 4 (`main.tex:182-199`):
  `IsSignedLatticeMeasure`, `IsModularSignedLatticeMeasure`,
  `IsLatticeMeasure.sub_isModularSignedLatticeMeasure`, and
  `exists_isLatticeMeasure_sub_not_isSignedLatticeMeasure`.
* Remark 1 (`main.tex:201-204`): `isSignedLatticeMeasure_and_nonneg_iff_isLatticeMeasure`.
* Definition 5 (`main.tex:206-210`): `IsPositiveLattice` and `IsNegativeLattice`.

See `README.md` (`## Formalization Notes`) for detailed discussion of source conventions,
counterexamples, and repairs.
-/

public section

namespace Papers.arxiv_0906_0147

open Filter Topology

universe u

/-! ### Lattice Isomorphisms and Distributivity -/

/-- A bijective lattice homomorphism between two lattices induces an order isomorphism. -/
noncomputable def orderIsoOfBijectiveLatticeHom {L L' : Type*} [Lattice L] [Lattice L']
    (h : LatticeHom L L') (hbij : Function.Bijective h) : L ≃o L' :=
  { Equiv.ofBijective h hbij with
    map_rel_iff' := fun {a b} ↦ by
      simp only [Equiv.ofBijective_apply]
      rw [← inf_eq_left, ← inf_eq_left (a := a), ← InfHomClass.map_inf h a b]
      exact hbij.injective.eq_iff }

@[simp]
theorem orderIsoOfBijectiveLatticeHom_apply {L L' : Type*} [Lattice L] [Lattice L']
    (h : LatticeHom L L') (hbij : Function.Bijective h) (x : L) :
    orderIsoOfBijectiveLatticeHom h hbij x = h x := by
  change Equiv.ofBijective h hbij x = h x
  exact Equiv.ofBijective_apply h hbij x

/-- Standard distributive law on a lattice: binary joins distribute over binary meets and binary
meets distribute over binary joins. -/
def IsDistributiveLaw (L : Type*) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) ∧ x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)

@[simp]
theorem isDistributiveLaw_iff {L : Type*} [Lattice L] :
    IsDistributiveLaw L ↔
      ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) ∧ x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  Iff.rfl

theorem isDistributiveLaw_def (L : Type*) [Lattice L] :
    IsDistributiveLaw L =
      ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) ∧ x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  propext isDistributiveLaw_iff

/-- Every `DistribLattice` satisfies `IsDistributiveLaw`. -/
theorem IsDistributiveLaw.of_distribLattice (L : Type*) [DistribLattice L] :
    IsDistributiveLaw L :=
  fun x y z ↦ ⟨sup_inf_left x y z, inf_sup_left x y z⟩

/-- Reconstruct a `DistribLattice` structure from `IsDistributiveLaw`. -/
@[implicit_reducible]
def IsDistributiveLaw.toDistribLattice {L : Type*} [Lattice L] (h : IsDistributiveLaw L) :
    DistribLattice L where
  le_sup_inf x y z := ((h x y z).1).ge

/-- The verbatim printed equations $x \sqcup (y \sqcap z) = (x \sqcup y) \sqcap (y \sqcup z)$ and
$x \sqcap (y \sqcup z) = (x \sqcap y) \sqcup (y \sqcap z)$ with repeated middle variable $y$. -/
def IsPrintedL4 (L : Type*) [Lattice L] : Prop :=
  ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (y ⊔ z) ∧ x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (y ⊓ z)

@[simp]
theorem isPrintedL4_iff {L : Type*} [Lattice L] :
    IsPrintedL4 L ↔
      ∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (y ⊔ z) ∧ x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (y ⊓ z) :=
  Iff.rfl

/-- The verbatim printed equation `IsPrintedL4` holds if and only if the lattice is a
subsingleton. -/
theorem isPrintedL4_iff_subsingleton {L : Type*} [Lattice L] :
    IsPrintedL4 L ↔ Subsingleton L := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    have h1 := (h x y y).1
    rw [inf_idem, sup_idem, inf_eq_right.mpr le_sup_right] at h1
    have h2 := (h x y y).2
    rw [sup_idem, inf_idem, sup_eq_right.mpr inf_le_right] at h2
    exact le_antisymm (sup_eq_right.mp h1) (inf_eq_right.mp h2)
  · intro _
    exact fun x y z ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- No nontrivial lattice satisfies `IsPrintedL4`. -/
theorem not_isPrintedL4_of_nontrivial (L : Type*) [Lattice L] [Nontrivial L] :
    ¬ IsPrintedL4 L := by
  rw [isPrintedL4_iff_subsingleton]
  exact not_subsingleton L

/-! ### Complementation Laws `(L5)`--`(L8)` and Complete Boolean Algebras -/

/-- Complements in a bounded distributive lattice are unique: if both $y$ and $z$ satisfy
excluded middle and non-contradiction against $x$, then $y = z$. -/
theorem compl_unique_of_isDistributiveLaw {L : Type*} [Lattice L] [BoundedOrder L]
    (hL4 : IsDistributiveLaw L) {x y z : L}
    (hy : x ⊔ y = ⊤ ∧ x ⊓ y = ⊥) (hz : x ⊔ z = ⊤ ∧ x ⊓ z = ⊥) : y = z := by
  calc
    y = y ⊓ (x ⊔ z) := by rw [hz.1, inf_top_eq]
    _ = (y ⊓ x) ⊔ (y ⊓ z) := (hL4 y x z).2
    _ = (x ⊓ z) ⊔ (y ⊓ z) := by rw [inf_comm y x, hy.2, hz.2]
    _ = (x ⊔ y) ⊓ z := by rw [inf_comm x z, inf_comm y z, ← (hL4 z x y).2, inf_comm]
    _ = z := by rw [hy.1, top_inf_eq]

/-- A unary operator $c : L \to L$ on a bounded lattice is a lattice complement if it satisfies
excluded middle, non-contradiction, antitonicity, and involutivity. -/
def IsLatticeComplement {L : Type*} [Lattice L] [BoundedOrder L] (c : L → L) : Prop :=
  (∀ x : L, c x ⊔ x = ⊤ ∧ c x ⊓ x = ⊥) ∧ Antitone c ∧ Function.Involutive c

@[simp]
theorem isLatticeComplement_iff {L : Type*} [Lattice L] [BoundedOrder L] {c : L → L} :
    IsLatticeComplement c ↔
      (∀ x : L, c x ⊔ x = ⊤ ∧ c x ⊓ x = ⊥) ∧ Antitone c ∧ Function.Involutive c :=
  Iff.rfl

theorem isLatticeComplement_def {L : Type*} [Lattice L] [BoundedOrder L] (c : L → L) :
    IsLatticeComplement c =
      ((∀ x : L, c x ⊔ x = ⊤ ∧ c x ⊓ x = ⊥) ∧ Antitone c ∧ Function.Involutive c) :=
  propext isLatticeComplement_iff

/-- An antitone involution on a bounded partial order maps $\top$ to $\bot$. -/
theorem map_top_eq_bot_of_antitone_involutive {L : Type*} [PartialOrder L] [BoundedOrder L]
    {c : L → L} (hc_anti : Antitone c) (hc_inv : Function.Involutive c) : c ⊤ = ⊥ := by
  apply le_bot_iff.mp
  simpa [hc_inv ⊥] using hc_anti (le_top (a := c ⊥))

/-- An antitone involution on a bounded partial order maps $\bot$ to $\top$. -/
theorem map_bot_eq_top_of_antitone_involutive {L : Type*} [PartialOrder L] [BoundedOrder L]
    {c : L → L} (hc_anti : Antitone c) (hc_inv : Function.Involutive c) : c ⊥ = ⊤ := by
  rw [← map_top_eq_bot_of_antitone_involutive hc_anti hc_inv, hc_inv ⊤]

/-- De Morgan law for binary meets under an antitone involution on a lattice. -/
theorem deMorgan_inf_of_antitone_involutive {L : Type*} [Lattice L]
    {c : L → L} (hc_anti : Antitone c) (hc_inv : Function.Involutive c) (x y : L) :
    c (x ⊓ y) = c x ⊔ c y := by
  apply le_antisymm
  · have hx : c (c x ⊔ c y) ≤ x := by
      simpa [hc_inv x] using hc_anti (le_sup_left (a := c x) (b := c y))
    have hy : c (c x ⊔ c y) ≤ y := by
      simpa [hc_inv y] using hc_anti (le_sup_right (a := c x) (b := c y))
    simpa [hc_inv (c x ⊔ c y)] using hc_anti (le_inf hx hy)
  · exact sup_le (hc_anti inf_le_left) (hc_anti inf_le_right)

/-- De Morgan law for binary joins under an antitone involution on a lattice. -/
theorem deMorgan_sup_of_antitone_involutive {L : Type*} [Lattice L]
    {c : L → L} (hc_anti : Antitone c) (hc_inv : Function.Involutive c) (x y : L) :
    c (x ⊔ y) = c x ⊓ c y := by
  calc
    c (x ⊔ y) = c (c (c x) ⊔ c (c y)) := by rw [hc_inv x, hc_inv y]
    _ = c (c (c x ⊓ c y)) := by
      rw [deMorgan_inf_of_antitone_involutive hc_anti hc_inv (c x) (c y)]
    _ = c x ⊓ c y := hc_inv (c x ⊓ c y)

/-- In any bounded lattice, excluded middle ($x \sqcup c(x) = \top$), antitonicity, and double
negation ($c(c(x)) = x$) automatically entail the law of non-contradiction
($x \sqcap c(x) = \bot$). -/
theorem inf_compl_eq_bot_of_excludedMiddle_antitone_involutive {L : Type*}
    [Lattice L] [BoundedOrder L] {c : L → L}
    (hc_em : ∀ x : L, x ⊔ c x = ⊤) (hc_anti : Antitone c) (hc_inv : Function.Involutive c)
    (x : L) : x ⊓ c x = ⊥ := by
  have htop : c (x ⊓ c x) = ⊤ := by
    rw [deMorgan_inf_of_antitone_involutive hc_anti hc_inv, hc_inv, sup_comm, hc_em]
  calc
    x ⊓ c x = c (c (x ⊓ c x)) := (hc_inv _).symm
    _ = c ⊤ := by rw [htop]
    _ = ⊥ := map_top_eq_bot_of_antitone_involutive hc_anti hc_inv

/-- Any operator on a bounded lattice satisfying excluded middle, antitonicity, and involutivity
is a full `IsLatticeComplement`. -/
theorem isLatticeComplement_of_excludedMiddle_antitone_involutive {L : Type*}
    [Lattice L] [BoundedOrder L] {c : L → L}
    (hc_em : ∀ x : L, x ⊔ c x = ⊤) (hc_anti : Antitone c) (hc_inv : Function.Involutive c) :
    IsLatticeComplement c := by
  refine ⟨fun x ↦ ⟨?_, ?_⟩, hc_anti, hc_inv⟩
  · rw [sup_comm, hc_em]
  · rw [inf_comm, inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hc_em hc_anti hc_inv]

/-- Every complete lattice satisfying standard distributivity together with excluded middle,
antitonicity, and involutivity of $c : L \to L$ forms a complete Boolean algebra with complement
$c$. -/
@[implicit_reducible]
def completeBooleanAlgebraOfStandingAxioms {L : Type*} [CompleteLattice L] (c : L → L)
    (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c) : CompleteBooleanAlgebra L :=
  let hL6 : ∀ x : L, x ⊓ c x = ⊥ :=
    inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8
  let hb : BooleanAlgebra L :=
    { hL4.toDistribLattice, (inferInstance : BoundedOrder L) with
      compl := c
      sdiff := fun x y ↦ x ⊓ c y
      himp := fun x y ↦ y ⊔ c x
      inf_compl_le_bot := fun x ↦ (hL6 x).le
      top_le_sup_compl := fun x ↦ (hL5 x).ge
      himp_eq := fun _ _ ↦ rfl
      sdiff_eq := fun _ _ ↦ rfl }
  { (inferInstance : CompleteLattice L), hb with }

/-- In any `BooleanAlgebra`, Boolean complementation satisfies `IsLatticeComplement`. -/
theorem BooleanAlgebra.isLatticeComplement (B : Type*) [BooleanAlgebra B] :
    IsLatticeComplement (Compl.compl : B → B) :=
  ⟨fun _ ↦ ⟨compl_sup_eq_top, compl_inf_eq_bot⟩, compl_anti, compl_involutive⟩

/-- Set-theoretic complementation on the power set `Set X` satisfies `IsLatticeComplement`. -/
theorem powerSet_isLatticeComplement (X : Type*) :
    IsLatticeComplement (Compl.compl : Set X → Set X) :=
  BooleanAlgebra.isLatticeComplement (Set X)

/-! ### Complete Heyting Algebras (Frames) -/

/-- A complete lattice $L$ is a complete Heyting algebra if binary meets distribute over arbitrary
indexed suprema: $\bigsqcup_i (x_i \sqcap y) = (\bigsqcup_i x_i) \sqcap y$. -/
def IsCompleteHeytingAlgebra (L : Type u) [CompleteLattice L] : Prop :=
  ∀ {ι : Type u} (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y

@[simp]
theorem isCompleteHeytingAlgebra_iff {L : Type u} [CompleteLattice L] :
    IsCompleteHeytingAlgebra L ↔
      ∀ {ι : Type u} (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y :=
  Iff.rfl

theorem isCompleteHeytingAlgebra_def (L : Type u) [CompleteLattice L] :
    IsCompleteHeytingAlgebra L =
      ∀ {ι : Type u} (x : ι → L) (y : L), (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y :=
  propext isCompleteHeytingAlgebra_iff

/-- Reconstruct a Mathlib `Order.Frame` structure from `IsCompleteHeytingAlgebra`. -/
@[implicit_reducible]
def IsCompleteHeytingAlgebra.toFrame {L : Type u} [CompleteLattice L]
    (h : IsCompleteHeytingAlgebra L) : Order.Frame L :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a s ↦ by
        have hs := isCompleteHeytingAlgebra_iff.mp h (fun x : s ↦ (x : L)) a
        rw [sSup_eq_iSup]
        have hEq : a ⊓ (⨆ x ∈ s, x) = ⨆ x ∈ s, a ⊓ x := by
          calc
            a ⊓ (⨆ x ∈ s, x) = (⨆ x : s, (x : L)) ⊓ a := by rw [iSup_subtype, inf_comm]
            _ = ⨆ x : s, (x : L) ⊓ a := hs.symm
            _ = ⨆ x ∈ s, a ⊓ x := by
              rw [iSup_subtype]
              simp_rw [inf_comm]
        exact hEq.le }

/-- Arbitrary-universe indexed join-meet distributivity holds in any `IsCompleteHeytingAlgebra`. -/
theorem IsCompleteHeytingAlgebra.iSup_inf_eq {L : Type u} [CompleteLattice L]
    (h : IsCompleteHeytingAlgebra L) {ι : Sort*} (x : ι → L) (y : L) :
    (⨆ i, x i ⊓ y) = (⨆ i, x i) ⊓ y := by
  let _ : Order.Frame L := h.toFrame
  simp_rw [inf_comm _ y, ← inf_iSup_eq]

/-- Every `Order.Frame` satisfies `IsCompleteHeytingAlgebra`. -/
theorem IsCompleteHeytingAlgebra.of_frame (L : Type u) [Order.Frame L] :
    IsCompleteHeytingAlgebra L := by
  rw [isCompleteHeytingAlgebra_iff]
  intro ι x y
  simp_rw [inf_comm _ y, ← inf_iSup_eq]

/-- A complete lattice satisfies `IsCompleteHeytingAlgebra` if and only if its underlying order
admits an `Order.Frame` structure with the same lattice operations. -/
theorem isCompleteHeytingAlgebra_iff_exists_frame {L : Type u} [CompleteLattice L] :
    IsCompleteHeytingAlgebra L ↔
      ∃ F : Order.Frame L, F.toCompleteLattice = ‹CompleteLattice L› := by
  constructor
  · intro h
    exact ⟨h.toFrame, rfl⟩
  · rintro ⟨F, hF⟩
    let _ : Order.Frame L := F
    cases hF
    rw [isCompleteHeytingAlgebra_iff]
    intro ι x y
    simp_rw [inf_comm _ y, ← inf_iSup_eq]

/-- Every complete lattice obeying the standing axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)` is
automatically a complete Heyting algebra (`IsCompleteHeytingAlgebra`). -/
theorem isCompleteHeytingAlgebra_of_standingAxioms {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c) :
    IsCompleteHeytingAlgebra L := by
  intro ι x y
  apply le_antisymm
  · exact iSup_le fun i ↦ inf_le_inf_right y (le_iSup x i)
  · let u : L := ⨆ i, x i ⊓ y
    have hle : ∀ i, x i ≤ u ⊔ c y := fun i ↦ by
      calc
        x i = x i ⊓ (y ⊔ c y) := by rw [hL5 y, inf_top_eq]
        _ = (x i ⊓ y) ⊔ (x i ⊓ c y) := (hL4 (x i) y (c y)).2
        _ ≤ u ⊔ c y := sup_le_sup (le_iSup (fun j ↦ x j ⊓ y) i) inf_le_right
    have hiSup : (⨆ i, x i) ≤ u ⊔ c y := iSup_le hle
    have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8 y
    calc
      (⨆ i, x i) ⊓ y ≤ (u ⊔ c y) ⊓ y := inf_le_inf_right y hiSup
      _ = (y ⊓ u) ⊔ (y ⊓ c y) := by rw [inf_comm, (hL4 y u (c y)).2]
      _ = (y ⊓ u) ⊔ ⊥ := by rw [hL6]
      _ ≤ u := by simp

/-! ### Lattice $\sigma$-Algebras and Generated $\sigma(\mathcal{L})$ -/

/-- A lattice $\sigma$-algebra in a complete lattice $L$ with unary operator $c : L \to L$ is a
bounded sublattice containing $\bot$ and $\top$ that is closed under $c$, binary meets, and
countable suprema. -/
@[ext]
structure LatticeSigmaAlgebra (L : Type*) [CompleteLattice L] (c : L → L) where
  /-- Underlying set of measurable lattice elements. -/
  carrier : Set L
  /-- The bottom element belongs to the lattice $\sigma$-algebra. -/
  bot_mem' : ⊥ ∈ carrier
  /-- The top element belongs to the lattice $\sigma$-algebra. -/
  top_mem' : ⊤ ∈ carrier
  /-- Closure under binary meets. -/
  inf_mem' : ∀ {x y : L}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier
  /-- Closure under the complement operator $c$. -/
  compl_mem' : ∀ {x : L}, x ∈ carrier → c x ∈ carrier
  /-- Closure under countable suprema in $L$. -/
  iSup_mem' : ∀ (f : ℕ → L), (∀ n, f n ∈ carrier) → (⨆ n, f n) ∈ carrier

namespace LatticeSigmaAlgebra

section General

variable {L : Type*} [CompleteLattice L] {c : L → L}

instance instSetLike : SetLike (LatticeSigmaAlgebra L c) L where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

instance instPartialOrder : PartialOrder (LatticeSigmaAlgebra L c) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

@[simp]
theorem mem_carrier {S : LatticeSigmaAlgebra L c} {x : L} : x ∈ S.carrier ↔ x ∈ S :=
  Iff.rfl

@[simp]
theorem bot_mem (S : LatticeSigmaAlgebra L c) : (⊥ : L) ∈ S :=
  S.bot_mem'

@[simp]
theorem top_mem (S : LatticeSigmaAlgebra L c) : (⊤ : L) ∈ S :=
  S.top_mem'

theorem inf_mem (S : LatticeSigmaAlgebra L c) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊓ y ∈ S :=
  S.inf_mem' hx hy

theorem compl_mem (S : LatticeSigmaAlgebra L c) {x : L} (hx : x ∈ S) : c x ∈ S :=
  S.compl_mem' hx

theorem iSup_mem (S : LatticeSigmaAlgebra L c) (f : ℕ → L) (hf : ∀ n, f n ∈ S) :
    (⨆ n, f n) ∈ S :=
  S.iSup_mem' f hf

/-- Closure under binary joins follows from closure under countable suprema. -/
theorem sup_mem (S : LatticeSigmaAlgebra L c) {x y : L} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊔ y ∈ S := by
  let f : ℕ → L := fun n ↦ if n = 0 then x else y
  have hf : ∀ n, f n ∈ S := fun n ↦ by
    dsimp [f]
    split_ifs <;> assumption
  have hEq : (⨆ n, f n) = x ⊔ y := by
    apply le_antisymm
    · refine iSup_le fun n ↦ ?_
      dsimp [f]
      split_ifs
      · exact le_sup_left
      · exact le_sup_right
    · exact sup_le (le_iSup f 0) (le_iSup f 1)
  rw [← hEq]
  exact S.iSup_mem f hf

/-- Under excluded middle, antitonicity, and involutivity of $c$, any subset containing $\bot$
and closed under $c$ and countable suprema automatically contains $\top$ and binary meets, forming
a `LatticeSigmaAlgebra`. -/
def ofBotComplISup (s : Set L) (hc_em : ∀ x : L, x ⊔ c x = ⊤)
    (hc_anti : Antitone c) (hc_inv : Function.Involutive c)
    (hbot : (⊥ : L) ∈ s) (hcompl : ∀ {x : L}, x ∈ s → c x ∈ s)
    (hiSup : ∀ (f : ℕ → L), (∀ n, f n ∈ s) → (⨆ n, f n) ∈ s) :
    LatticeSigmaAlgebra L c :=
  have hsup : ∀ {x y : L}, x ∈ s → y ∈ s → x ⊔ y ∈ s := fun {x y} hx hy ↦ by
    let f : ℕ → L := fun n ↦ if n = 0 then x else y
    have hf : ∀ n, f n ∈ s := fun n ↦ by
      dsimp [f]
      split_ifs <;> assumption
    have hEq : (⨆ n, f n) = x ⊔ y :=
      le_antisymm
        (iSup_le fun n ↦ by dsimp [f]; split_ifs; exacts [le_sup_left, le_sup_right])
        (sup_le (le_iSup f 0) (le_iSup f 1))
    exact hEq ▸ hiSup f hf
  { carrier := s
    bot_mem' := hbot
    top_mem' := by
      have h := hsup hbot (hcompl hbot)
      rwa [hc_em ⊥] at h
    inf_mem' := fun {x y} hx hy ↦ by
      have h := hcompl (hsup (hcompl hx) (hcompl hy))
      rwa [← deMorgan_inf_of_antitone_involutive hc_anti hc_inv x y, hc_inv] at h
    compl_mem' := hcompl
    iSup_mem' := hiSup }

@[simp]
theorem mem_ofBotComplISup {s : Set L} (hc_em : ∀ x : L, x ⊔ c x = ⊤)
    (hc_anti : Antitone c) (hc_inv : Function.Involutive c)
    (hbot : (⊥ : L) ∈ s) (hcompl : ∀ {x : L}, x ∈ s → c x ∈ s)
    (hiSup : ∀ (f : ℕ → L), (∀ n, f n ∈ s) → (⨆ n, f n) ∈ s) {x : L} :
    x ∈ ofBotComplISup s hc_em hc_anti hc_inv hbot hcompl hiSup ↔ x ∈ s := by
  change x ∈ s ↔ x ∈ s
  rfl

instance instTop : Top (LatticeSigmaAlgebra L c) where
  top :=
    { carrier := Set.univ
      bot_mem' := trivial
      top_mem' := trivial
      inf_mem' := fun _ _ ↦ trivial
      compl_mem' := fun _ ↦ trivial
      iSup_mem' := fun _ _ ↦ trivial }

@[simp]
theorem mem_top (x : L) : x ∈ (⊤ : LatticeSigmaAlgebra L c) :=
  trivial

instance instInfSet : InfSet (LatticeSigmaAlgebra L c) where
  sInf 𝒜 :=
    { carrier := ⋂ S ∈ 𝒜, (S : Set L)
      bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem
      top_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.top_mem
      inf_mem' := fun hx hy ↦
        Set.mem_iInter₂.mpr fun S hS ↦
          S.inf_mem (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      compl_mem' := fun hx ↦
        Set.mem_iInter₂.mpr fun S hS ↦ S.compl_mem (Set.mem_iInter₂.mp hx S hS)
      iSup_mem' := fun f hf ↦
        Set.mem_iInter₂.mpr fun S hS ↦ S.iSup_mem f fun n ↦ Set.mem_iInter₂.mp (hf n) S hS }

@[simp]
theorem mem_sInf {𝒜 : Set (LatticeSigmaAlgebra L c)} {x : L} :
    x ∈ sInf 𝒜 ↔ ∀ S ∈ 𝒜, x ∈ S :=
  Set.mem_iInter₂

instance instCompleteLattice : CompleteLattice (LatticeSigmaAlgebra L c) :=
  completeLatticeOfInf (LatticeSigmaAlgebra L c) fun _ ↦
    ⟨fun S hS _ hx ↦ mem_sInf.mp hx S hS,
     fun _ hT _ hx ↦ mem_sInf.mpr fun _ hS ↦ hT hS hx⟩

end General

end LatticeSigmaAlgebra

/-- The lattice $\sigma$-algebra $\sigma(\mathcal{L})$ generated by a subset $s \subseteq L$. -/
def generateSigmaAlgebra {L : Type*} [CompleteLattice L] (c : L → L) (s : Set L) :
    LatticeSigmaAlgebra L c :=
  sInf { S : LatticeSigmaAlgebra L c | s ⊆ S }

theorem subset_generateSigmaAlgebra {L : Type*} [CompleteLattice L] (c : L → L) (s : Set L) :
    s ⊆ (generateSigmaAlgebra c s : Set L) :=
  fun _ hx ↦ LatticeSigmaAlgebra.mem_sInf.mpr fun _ hS ↦ hS hx

theorem generateSigmaAlgebra_le {L : Type*} [CompleteLattice L] {c : L → L} {s : Set L}
    {S : LatticeSigmaAlgebra L c} (h : s ⊆ S) : generateSigmaAlgebra c s ≤ S := by
  rw [show generateSigmaAlgebra c s = sInf { T : LatticeSigmaAlgebra L c | s ⊆ T } from rfl]
  exact sInf_le h

@[simp]
theorem generateSigmaAlgebra_coe {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) : generateSigmaAlgebra c (S : Set L) = S :=
  le_antisymm (generateSigmaAlgebra_le Set.Subset.rfl) (subset_generateSigmaAlgebra c S)

/-! ### Lattice Measures and Signed Lattice Measures -/

/-- A lattice measure on a lattice $\sigma$-algebra $S$ is a nonnegative extended-real-valued
function $m$ on $S$ (omitting $-\infty$) satisfying $m(\bot) = 0$, monotonicity, binary modularity,
and order-continuity along monotone sequences in $S$. -/
def IsLatticeMeasure {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (m : L → EReal) : Prop :=
  (∀ ⦃x : L⦄, x ∈ S → 0 ≤ m x) ∧
    m ⊥ = 0 ∧
    (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → 0 ≤ m h → 0 ≤ m g → h ≤ g → m h ≤ m g) ∧
    (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → m (h ⊔ g) + m (h ⊓ g) = m h + m g) ∧
    (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
      Tendsto (fun n ↦ m (h n)) atTop (𝓝 (m (⨆ n, h n))))

@[simp]
theorem isLatticeMeasure_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {m : L → EReal} :
    IsLatticeMeasure S m ↔
      (∀ ⦃x : L⦄, x ∈ S → 0 ≤ m x) ∧
        m ⊥ = 0 ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → 0 ≤ m h → 0 ≤ m g → h ≤ g → m h ≤ m g) ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → m (h ⊔ g) + m (h ⊓ g) = m h + m g) ∧
        (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
          Tendsto (fun n ↦ m (h n)) atTop (𝓝 (m (⨆ n, h n)))) :=
  Iff.rfl

theorem isLatticeMeasure_def {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (m : L → EReal) :
    IsLatticeMeasure S m =
      ((∀ ⦃x : L⦄, x ∈ S → 0 ≤ m x) ∧
        m ⊥ = 0 ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → 0 ≤ m h → 0 ≤ m g → h ≤ g → m h ≤ m g) ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → m (h ⊔ g) + m (h ⊓ g) = m h + m g) ∧
        (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
          Tendsto (fun n ↦ m (h n)) atTop (𝓝 (m (⨆ n, h n))))) :=
  propext isLatticeMeasure_iff

/-- A signed lattice measure on $S$ takes values either in $\mathbb{R} \cup \{+\infty\}$ or in
$\mathbb{R} \cup \{-\infty\}$ on $S$ and satisfies $\nu(\bot) = 0$, conditional monotonicity on
nonnegative values and antitonicity on nonpositive values, binary modularity, and continuity along
monotone sequences in $S$. -/
def IsSignedLatticeMeasure {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) : Prop :=
  ((∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)) ∧
    ν ⊥ = 0 ∧
    (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → 0 ≤ ν h → 0 ≤ ν g → h ≤ g → ν h ≤ ν g) ∧
    (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν h ≤ 0 → ν g ≤ 0 → h ≤ g → ν g ≤ ν h) ∧
    (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν (h ⊔ g) + ν (h ⊓ g) = ν h + ν g) ∧
    (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
      Tendsto (fun n ↦ ν (h n)) atTop (𝓝 (ν (⨆ n, h n))))

@[simp]
theorem isSignedLatticeMeasure_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} :
    IsSignedLatticeMeasure S ν ↔
      ((∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)) ∧
        ν ⊥ = 0 ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → 0 ≤ ν h → 0 ≤ ν g → h ≤ g → ν h ≤ ν g) ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν h ≤ 0 → ν g ≤ 0 → h ≤ g → ν g ≤ ν h) ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν (h ⊔ g) + ν (h ⊓ g) = ν h + ν g) ∧
        (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
          Tendsto (fun n ↦ ν (h n)) atTop (𝓝 (ν (⨆ n, h n)))) :=
  Iff.rfl

theorem isSignedLatticeMeasure_def {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) :
    IsSignedLatticeMeasure S ν =
      (((∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)) ∧
        ν ⊥ = 0 ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → 0 ≤ ν h → 0 ≤ ν g → h ≤ g → ν h ≤ ν g) ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν h ≤ 0 → ν g ≤ 0 → h ≤ g → ν g ≤ ν h) ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν (h ⊔ g) + ν (h ⊓ g) = ν h + ν g) ∧
        (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
          Tendsto (fun n ↦ ν (h n)) atTop (𝓝 (ν (⨆ n, h n))))) :=
  propext isSignedLatticeMeasure_iff

/-- A modular signed lattice measure on $S$ satisfies the codomain bound (omitting $-\infty$ or
omitting $+\infty$), $\nu(\bot) = 0$, binary modularity, and continuity along monotone sequences,
without requiring conditional monotonicity. -/
def IsModularSignedLatticeMeasure {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) : Prop :=
  ((∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)) ∧
    ν ⊥ = 0 ∧
    (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν (h ⊔ g) + ν (h ⊓ g) = ν h + ν g) ∧
    (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
      Tendsto (fun n ↦ ν (h n)) atTop (𝓝 (ν (⨆ n, h n))))

@[simp]
theorem isModularSignedLatticeMeasure_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} :
    IsModularSignedLatticeMeasure S ν ↔
      ((∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)) ∧
        ν ⊥ = 0 ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν (h ⊔ g) + ν (h ⊓ g) = ν h + ν g) ∧
        (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
          Tendsto (fun n ↦ ν (h n)) atTop (𝓝 (ν (⨆ n, h n)))) :=
  Iff.rfl

theorem isModularSignedLatticeMeasure_def {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) :
    IsModularSignedLatticeMeasure S ν =
      (((∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)) ∧
        ν ⊥ = 0 ∧
        (∀ ⦃h g : L⦄, h ∈ S → g ∈ S → ν (h ⊔ g) + ν (h ⊓ g) = ν h + ν g) ∧
        (∀ (h : ℕ → L), (∀ n, h n ∈ S) → Monotone h →
          Tendsto (fun n ↦ ν (h n)) atTop (𝓝 (ν (⨆ n, h n))))) :=
  propext isModularSignedLatticeMeasure_iff

/-- Every `IsSignedLatticeMeasure` is an `IsModularSignedLatticeMeasure`. -/
theorem IsSignedLatticeMeasure.toIsModularSignedLatticeMeasure {L : Type*} [CompleteLattice L]
    {c : L → L} {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) : IsModularSignedLatticeMeasure S ν := by
  rcases hν with ⟨hcod, hbot, _, _, hmod, htend⟩
  exact ⟨hcod, hbot, hmod, htend⟩

/-- A signed lattice measure taking only nonnegative values on $S$ is a lattice measure, and
conversely every lattice measure is a nonnegative signed lattice measure. -/
theorem isSignedLatticeMeasure_and_nonneg_iff_isLatticeMeasure {L : Type*} [CompleteLattice L]
    {c : L → L} {S : LatticeSigmaAlgebra L c} {ν : L → EReal} :
    (IsSignedLatticeMeasure S ν ∧ ∀ ⦃x : L⦄, x ∈ S → 0 ≤ ν x) ↔ IsLatticeMeasure S ν := by
  constructor
  · rintro ⟨⟨_, hbot, hmono, _, hmod, htend⟩, hnn⟩
    exact ⟨hnn, hbot, hmono, hmod, htend⟩
  · rintro ⟨hnn, hbot, hmono, hmod, htend⟩
    refine ⟨⟨Or.inl fun x hx ↦ ?_, hbot, hmono, ?_, hmod, htend⟩, hnn⟩
    · exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hnn hx))
    · intro h g hh hg hle0 gle0 _
      have hh0 : ν h = 0 := le_antisymm hle0 (hnn hh)
      have hg0 : ν g = 0 := le_antisymm gle0 (hnn hg)
      simp [hh0, hg0]

/-- Every lattice measure is a signed lattice measure. -/
theorem IsLatticeMeasure.toIsSignedLatticeMeasure {L : Type*} [CompleteLattice L]
    {c : L → L} {S : LatticeSigmaAlgebra L c} {m : L → EReal} (hm : IsLatticeMeasure S m) :
    IsSignedLatticeMeasure S m :=
  (isSignedLatticeMeasure_and_nonneg_iff_isLatticeMeasure.mpr hm).1

private lemma ereal_sub_add_sub_of_finite_second {a₁ b₁ a₂ b₂ : EReal}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (ha₂t : a₂ ≠ ⊤)
    (hb₂ : 0 ≤ b₂) (hb₂t : b₂ ≠ ⊤) :
    (a₁ - a₂) + (b₁ - b₂) = (a₁ + b₁) - (a₂ + b₂) := by
  lift a₂ to ℝ using ⟨ha₂t, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ha₂)⟩
  lift b₂ to ℝ using ⟨hb₂t, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hb₂)⟩
  rcases eq_top_or_lt_top a₁ with rfl | ha₁t
  · have hbt : b₁ ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hb₁)
    rw [EReal.top_sub_coe, EReal.top_add_of_ne_bot hbt,
      ← EReal.coe_add, EReal.top_sub_coe]
    have hne : b₁ - (b₂ : EReal) ≠ ⊥ := by
      rcases eq_top_or_lt_top b₁ with rfl | hb₁t
      · simp
      · lift b₁ to ℝ using ⟨hb₁t.ne, hbt⟩
        rw [← EReal.coe_sub]
        exact EReal.coe_ne_bot _
    exact EReal.top_add_of_ne_bot hne
  · lift a₁ to ℝ using ⟨ha₁t.ne, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ha₁)⟩
    rcases eq_top_or_lt_top b₁ with rfl | hb₁t
    · rw [EReal.top_sub_coe, EReal.coe_add_top, ← EReal.coe_add, EReal.top_sub_coe,
        ← EReal.coe_sub, EReal.coe_add_top]
    · lift b₁ to ℝ using ⟨hb₁t.ne, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hb₁)⟩
      norm_cast
      ring

private lemma ereal_neg_add_of_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    -(a + b) = -a + -b := by
  rcases eq_top_or_lt_top a with rfl | hat
  · rcases eq_top_or_lt_top b with rfl | hbt
    · simp
    · lift b to ℝ using ⟨hbt.ne, hb⟩
      simp
  · lift a to ℝ using ⟨hat.ne, ha⟩
    rcases eq_top_or_lt_top b with rfl | hbt
    · simp
    · lift b to ℝ using ⟨hbt.ne, hb⟩
      norm_cast
      ring

private lemma ereal_sub_ne_bot_of_finite_second {u v : EReal}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvt : v ≠ ⊤) : u - v ≠ ⊥ := by
  lift v to ℝ using ⟨hvt, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hv)⟩
  rcases eq_top_or_lt_top u with rfl | hut
  · simp
  · lift u to ℝ using ⟨hut.ne, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hu)⟩
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_bot _

private lemma ereal_sub_ne_top_of_finite_first {u v : EReal}
    (hu : 0 ≤ u) (hut : u ≠ ⊤) (hv : 0 ≤ v) : u - v ≠ ⊤ := by
  lift u to ℝ using ⟨hut, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hu)⟩
  rcases eq_top_or_lt_top v with rfl | hvt
  · simp
  · lift v to ℝ using ⟨hvt.ne, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hv)⟩
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_top _

private lemma ereal_neg_sub_of_finite_first {u v : EReal}
    (hu : 0 ≤ u) (hut : u ≠ ⊤) (hv : 0 ≤ v) : -(v - u) = u - v := by
  lift u to ℝ using ⟨hut, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hu)⟩
  rcases eq_top_or_lt_top v with rfl | hvt
  · simp
  · lift v to ℝ using ⟨hvt.ne, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hv)⟩
    norm_cast
    ring

/-- If $m_1$ and $m_2$ are lattice measures on $S$ and at least one of them is finite on $S$,
then their difference $E \mapsto m_1(E) - m_2(E)$ is a modular signed lattice measure on $S$. -/
theorem IsLatticeMeasure.sub_isModularSignedLatticeMeasure {L : Type*} [CompleteLattice L]
    {c : L → L} {S : LatticeSigmaAlgebra L c} {m₁ m₂ : L → EReal}
    (hm₁ : IsLatticeMeasure S m₁) (hm₂ : IsLatticeMeasure S m₂)
    (hfin : (∀ ⦃x : L⦄, x ∈ S → m₁ x ≠ ⊤) ∨ (∀ ⦃x : L⦄, x ∈ S → m₂ x ≠ ⊤)) :
    IsModularSignedLatticeMeasure S (fun x ↦ m₁ x - m₂ x) := by
  rcases hm₁ with ⟨hnn₁, hbot₁, _, hmod₁, htend₁⟩
  rcases hm₂ with ⟨hnn₂, hbot₂, _, hmod₂, htend₂⟩
  rcases hfin with hfin₁ | hfin₂
  · refine ⟨Or.inr fun x hx ↦ ereal_sub_ne_top_of_finite_first (hnn₁ hx) (hfin₁ hx) (hnn₂ hx),
      by simp [hbot₁, hbot₂], fun h g hh hg ↦ ?_, fun h hh hmono ↦ ?_⟩
    · have hsup := S.sup_mem hh hg
      have hinf := S.inf_mem hh hg
      have hEq : (m₂ (h ⊔ g) - m₁ (h ⊔ g)) + (m₂ (h ⊓ g) - m₁ (h ⊓ g)) =
          (m₂ h - m₁ h) + (m₂ g - m₁ g) := by
        rw [ereal_sub_add_sub_of_finite_second (hnn₂ hsup) (hnn₂ hinf)
          (hnn₁ hsup) (hfin₁ hsup) (hnn₁ hinf) (hfin₁ hinf),
          ereal_sub_add_sub_of_finite_second (hnn₂ hh) (hnn₂ hg)
          (hnn₁ hh) (hfin₁ hh) (hnn₁ hg) (hfin₁ hg),
          hmod₁ hh hg, hmod₂ hh hg]
      have hNeg := congrArg Neg.neg hEq
      rw [ereal_neg_add_of_ne_bot
          (ereal_sub_ne_bot_of_finite_second (hnn₂ hsup) (hnn₁ hsup) (hfin₁ hsup))
          (ereal_sub_ne_bot_of_finite_second (hnn₂ hinf) (hnn₁ hinf) (hfin₁ hinf)),
        ereal_neg_add_of_ne_bot
          (ereal_sub_ne_bot_of_finite_second (hnn₂ hh) (hnn₁ hh) (hfin₁ hh))
          (ereal_sub_ne_bot_of_finite_second (hnn₂ hg) (hnn₁ hg) (hfin₁ hg)),
        ereal_neg_sub_of_finite_first (hnn₁ hsup) (hfin₁ hsup) (hnn₂ hsup),
        ereal_neg_sub_of_finite_first (hnn₁ hinf) (hfin₁ hinf) (hnn₂ hinf),
        ereal_neg_sub_of_finite_first (hnn₁ hh) (hfin₁ hh) (hnn₂ hh),
        ereal_neg_sub_of_finite_first (hnn₁ hg) (hfin₁ hg) (hnn₂ hg)] at hNeg
      exact hNeg
    · have hSup_mem : (⨆ n, h n) ∈ S := S.iSup_mem h hh
      have h1t : m₁ (⨆ n, h n) ≠ ⊤ := hfin₁ hSup_mem
      have h1b : m₁ (⨆ n, h n) ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hnn₁ hSup_mem))
      have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
          (m₁ (⨆ n, h n), -m₂ (⨆ n, h n)) :=
        EReal.continuousAt_add (Or.inl h1t) (Or.inl h1b)
      exact hcont.tendsto.comp ((htend₁ h hh hmono).prodMk_nhds (htend₂ h hh hmono).neg)
  · refine ⟨Or.inl fun x hx ↦ ereal_sub_ne_bot_of_finite_second (hnn₁ hx) (hnn₂ hx) (hfin₂ hx),
      by simp [hbot₁, hbot₂], fun h g hh hg ↦ ?_, fun h hh hmono ↦ ?_⟩
    · have hsup := S.sup_mem hh hg
      have hinf := S.inf_mem hh hg
      rw [ereal_sub_add_sub_of_finite_second (hnn₁ hsup) (hnn₁ hinf)
        (hnn₂ hsup) (hfin₂ hsup) (hnn₂ hinf) (hfin₂ hinf),
        ereal_sub_add_sub_of_finite_second (hnn₁ hh) (hnn₁ hg)
        (hnn₂ hh) (hfin₂ hh) (hnn₂ hg) (hfin₂ hg), hmod₁ hh hg, hmod₂ hh hg]
    · have hSup_mem : (⨆ n, h n) ∈ S := S.iSup_mem h hh
      have h2t : -m₂ (⨆ n, h n) ≠ ⊤ := by
        rw [Ne, EReal.neg_eq_top_iff]
        exact ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (hnn₂ hSup_mem))
      have h2b : -m₂ (⨆ n, h n) ≠ ⊥ := by
        rw [Ne, EReal.neg_eq_bot_iff]
        exact hfin₂ hSup_mem
      have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
          (m₁ (⨆ n, h n), -m₂ (⨆ n, h n)) :=
        EReal.continuousAt_add (Or.inr h2b) (Or.inr h2t)
      exact hcont.tendsto.comp ((htend₁ h hh hmono).prodMk_nhds (htend₂ h hh hmono).neg)

private lemma monotone_set_fin2_eventually_const (h : ℕ → Set (Fin 2)) (hmono : Monotone h) :
    ∃ N, ∀ n ≥ N, h n = ⨆ k, h k := by
  by_cases h0 : ∃ n, (0 : Fin 2) ∈ h n
  · obtain ⟨n0, hn0⟩ := h0
    by_cases h1 : ∃ n, (1 : Fin 2) ∈ h n
    · obtain ⟨n1, hn1⟩ := h1
      refine ⟨max n0 n1, fun n hn ↦ le_antisymm (le_iSup h n) fun x _ ↦ ?_⟩
      rcases x with ⟨_ | _ | k, hk⟩
      · exact hmono ((le_max_left n0 n1).trans hn) hn0
      · exact hmono ((le_max_right n0 n1).trans hn) hn1
      · omega
    · refine ⟨n0, fun n hn ↦ le_antisymm (le_iSup h n) fun x hx ↦ ?_⟩
      rcases x with ⟨_ | _ | k, hk⟩
      · exact hmono hn hn0
      · simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
        exact (h1 hx).elim
      · omega
  · by_cases h1 : ∃ n, (1 : Fin 2) ∈ h n
    · obtain ⟨n1, hn1⟩ := h1
      refine ⟨n1, fun n hn ↦ le_antisymm (le_iSup h n) fun x hx ↦ ?_⟩
      rcases x with ⟨_ | _ | k, hk⟩
      · simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
        exact (h0 hx).elim
      · exact hmono hn hn1
      · omega
    · refine ⟨0, fun n _ ↦ le_antisymm (le_iSup h n) fun x hx ↦ ?_⟩
      rcases x with ⟨_ | _ | k, hk⟩
      · simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
        exact (h0 hx).elim
      · simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at hx
        exact (h1 hx).elim
      · omega

/-- Every function on `Set (Fin 2)` is continuous along monotone sequences of subsets. -/
theorem tendsto_set_fin2_of_monotone (f : Set (Fin 2) → EReal) {h : ℕ → Set (Fin 2)}
    (hmono : Monotone h) : Tendsto (fun n ↦ f (h n)) atTop (𝓝 (f (⨆ n, h n))) := by
  obtain ⟨N, hN⟩ := monotone_set_fin2_eventually_const h hmono
  exact tendsto_atTop_of_eventually_const fun n hn ↦ congrArg f (hN n hn)

/-- On $\mathcal{P}(\mathrm{Fin}\ 2)$, there exist two finite lattice measures $m_1, m_2$ whose
difference $m_1 - m_2$ violates the conditional monotonicity axiom of `IsSignedLatticeMeasure`. -/
theorem exists_isLatticeMeasure_sub_not_isSignedLatticeMeasure :
    ∃ (m₁ m₂ : Set (Fin 2) → EReal),
      IsLatticeMeasure (⊤ : LatticeSigmaAlgebra (Set (Fin 2)) Compl.compl) m₁ ∧
      IsLatticeMeasure (⊤ : LatticeSigmaAlgebra (Set (Fin 2)) Compl.compl) m₂ ∧
      (∀ E : Set (Fin 2), m₁ E ≠ ⊤ ∧ m₂ E ≠ ⊤) ∧
      ¬ IsSignedLatticeMeasure (⊤ : LatticeSigmaAlgebra (Set (Fin 2)) Compl.compl)
          (fun E ↦ m₁ E - m₂ E) := by
  classical
  let m₁ : Set (Fin 2) → EReal := fun E ↦ if (0 : Fin 2) ∈ E then ((2 : ℝ) : EReal) else 0
  let m₂ : Set (Fin 2) → EReal := fun E ↦ if (1 : Fin 2) ∈ E then ((1 : ℝ) : EReal) else 0
  refine ⟨m₁, m₂, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun E _ ↦ ?_, by simp [m₁], fun h g _ _ _ _ hle ↦ ?_, fun h g _ _ ↦ ?_,
      fun h _ hmono ↦ tendsto_set_fin2_of_monotone m₁ hmono⟩
    · dsimp [m₁]; split_ifs <;> norm_num
    · dsimp [m₁]
      split_ifs with hh hg hg
      · rfl
      · exact (hg (hle hh)).elim
      · norm_num
      · rfl
    · dsimp [m₁]
      by_cases hh : (0 : Fin 2) ∈ h <;> by_cases hg : (0 : Fin 2) ∈ g
      · have hsup : (0 : Fin 2) ∈ h ⊔ g := Or.inl hh
        have hinf : (0 : Fin 2) ∈ h ⊓ g := ⟨hh, hg⟩
        simp [hh, hg, hsup, hinf]
      · have hsup : (0 : Fin 2) ∈ h ⊔ g := Or.inl hh
        have hinf : (0 : Fin 2) ∉ h ⊓ g := fun hx ↦ hg hx.2
        simp [hh, hg, hsup, hinf]
      · have hsup : (0 : Fin 2) ∈ h ⊔ g := Or.inr hg
        have hinf : (0 : Fin 2) ∉ h ⊓ g := fun hx ↦ hh hx.1
        simp [hh, hg, hsup, hinf]
      · have hsup : (0 : Fin 2) ∉ h ⊔ g := fun hx ↦ hx.elim hh hg
        have hinf : (0 : Fin 2) ∉ h ⊓ g := fun hx ↦ hh hx.1
        simp [hh, hg, hsup, hinf]
  · refine ⟨fun E _ ↦ ?_, by simp [m₂], fun h g _ _ _ _ hle ↦ ?_, fun h g _ _ ↦ ?_,
      fun h _ hmono ↦ tendsto_set_fin2_of_monotone m₂ hmono⟩
    · dsimp [m₂]; split_ifs <;> norm_num
    · dsimp [m₂]
      split_ifs with hh hg hg
      · rfl
      · exact (hg (hle hh)).elim
      · norm_num
      · rfl
    · dsimp [m₂]
      by_cases hh : (1 : Fin 2) ∈ h <;> by_cases hg : (1 : Fin 2) ∈ g
      · have hsup : (1 : Fin 2) ∈ h ⊔ g := Or.inl hh
        have hinf : (1 : Fin 2) ∈ h ⊓ g := ⟨hh, hg⟩
        simp [hh, hg, hsup, hinf]
      · have hsup : (1 : Fin 2) ∈ h ⊔ g := Or.inl hh
        have hinf : (1 : Fin 2) ∉ h ⊓ g := fun hx ↦ hg hx.2
        simp [hh, hg, hsup, hinf]
      · have hsup : (1 : Fin 2) ∈ h ⊔ g := Or.inr hg
        have hinf : (1 : Fin 2) ∉ h ⊓ g := fun hx ↦ hh hx.1
        simp [hh, hg, hsup, hinf]
      · have hsup : (1 : Fin 2) ∉ h ⊔ g := fun hx ↦ hx.elim hh hg
        have hinf : (1 : Fin 2) ∉ h ⊓ g := fun hx ↦ hh hx.1
        simp [hh, hg, hsup, hinf]
  · intro E
    constructor
    · dsimp [m₁]; split_ifs <;> exact EReal.coe_ne_top _
    · dsimp [m₂]; split_ifs <;> exact EReal.coe_ne_top _
  · intro hSigned
    have hmono := hSigned.2.2.1 (h := ({0} : Set (Fin 2))) (g := Set.univ) trivial trivial
    dsimp only at hmono
    have hv0 : m₁ {0} - m₂ {0} = ((2 : ℝ) : EReal) := by
      have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
      simp [m₁, m₂, h10]
    have hvU : m₁ Set.univ - m₂ Set.univ = ((1 : ℝ) : EReal) := by
      have h21 : ((2 : ℝ) : EReal) - ((1 : ℝ) : EReal) = ((1 : ℝ) : EReal) := by
        rw [← EReal.coe_sub]
        norm_num
      simpa [m₁, m₂] using h21
    rw [hv0, hvU] at hmono
    have hbad := hmono (by norm_num) (by norm_num) (Set.subset_univ _)
    norm_cast at hbad

/-- Under excluded middle `(L5)`, antitonicity `(L7)`, and involutivity `(L8)` of $c$, any
finite-valued `IsSignedLatticeMeasure` on $S$ has constant sign across all of $S$: either every
element of $S$ has nonnegative measure or every element of $S$ has nonpositive measure. -/
theorem isSignedLatticeMeasure_const_sign_of_ne_bot_ne_top {L : Type*} [CompleteLattice L]
    (c : L → L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν)
    (hfin : ∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊥ ∧ ν x ≠ ⊤) :
    (∀ ⦃x : L⦄, x ∈ S → 0 ≤ ν x) ∨ (∀ ⦃x : L⦄, x ∈ S → ν x ≤ 0) := by
  have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8
  rcases hν with ⟨_, hbot, hmono_pos, hmono_neg, hmod, _⟩
  lift ν ⊤ to ℝ using ⟨(hfin S.top_mem).2, (hfin S.top_mem).1⟩ with t ht
  by_cases ht0 : 0 ≤ t
  · left
    intro x hx
    have hcx : c x ∈ S := S.compl_mem hx
    lift ν x to ℝ using ⟨(hfin hx).2, (hfin hx).1⟩ with a ha
    lift ν (c x) to ℝ using ⟨(hfin hcx).2, (hfin hcx).1⟩ with b hb
    have hsum : a + b = t := by
      have hm := hmod hx hcx
      rw [hL5 x, hL6 x, hbot, add_zero, ← ht, ← ha, ← hb] at hm
      exact_mod_cast hm.symm
    by_contra hlt
    push Not at hlt
    have ha_neg : a < 0 := by exact_mod_cast hlt
    have hb_pos : 0 ≤ b := by linarith
    have hle := hmono_pos hcx S.top_mem (by rw [← hb]; exact_mod_cast hb_pos)
      (by rw [← ht]; exact_mod_cast ht0) le_top
    rw [← hb, ← ht] at hle
    have hbt : b ≤ t := by exact_mod_cast hle
    linarith
  · right
    push Not at ht0
    intro x hx
    have hcx : c x ∈ S := S.compl_mem hx
    lift ν x to ℝ using ⟨(hfin hx).2, (hfin hx).1⟩ with a ha
    lift ν (c x) to ℝ using ⟨(hfin hcx).2, (hfin hcx).1⟩ with b hb
    have hsum : a + b = t := by
      have hm := hmod hx hcx
      rw [hL5 x, hL6 x, hbot, add_zero, ← ht, ← ha, ← hb] at hm
      exact_mod_cast hm.symm
    by_contra hgt
    push Not at hgt
    have ha_pos : 0 < a := by exact_mod_cast hgt
    have hb_neg : b ≤ 0 := by linarith
    have hle := hmono_neg hcx S.top_mem (by rw [← hb]; exact_mod_cast hb_neg)
      (by rw [← ht]; exact_mod_cast ht0.le) le_top
    rw [← hb, ← ht] at hle
    have htb : t ≤ b := by exact_mod_cast hle
    linarith

/-! ### Positive and Negative Lattice Elements -/

/-- An element $A \in S$ is a positive lattice element with respect to $\nu$ if $0 \le \nu(E)$ for
every measurable element $E \in S$ satisfying $E \le A$. -/
def IsPositiveLattice {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (A : L) : Prop :=
  A ∈ S ∧ ∀ ⦃E : L⦄, E ∈ S → E ≤ A → 0 ≤ ν E

@[simp]
theorem isPositiveLattice_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {A : L} :
    IsPositiveLattice S ν A ↔ A ∈ S ∧ ∀ ⦃E : L⦄, E ∈ S → E ≤ A → 0 ≤ ν E :=
  Iff.rfl

theorem isPositiveLattice_def {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (A : L) :
    IsPositiveLattice S ν A = (A ∈ S ∧ ∀ ⦃E : L⦄, E ∈ S → E ≤ A → 0 ≤ ν E) :=
  propext isPositiveLattice_iff

/-- An element $B \in S$ is a negative lattice element with respect to $\nu$ if $\nu(E) \le 0$ for
every measurable element $E \in S$ satisfying $E \le B$. -/
def IsNegativeLattice {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (B : L) : Prop :=
  B ∈ S ∧ ∀ ⦃E : L⦄, E ∈ S → E ≤ B → ν E ≤ 0

@[simp]
theorem isNegativeLattice_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {B : L} :
    IsNegativeLattice S ν B ↔ B ∈ S ∧ ∀ ⦃E : L⦄, E ∈ S → E ≤ B → ν E ≤ 0 :=
  Iff.rfl

theorem isNegativeLattice_def {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (B : L) :
    IsNegativeLattice S ν B = (B ∈ S ∧ ∀ ⦃E : L⦄, E ∈ S → E ≤ B → ν E ≤ 0) :=
  propext isNegativeLattice_iff

/-- Positivity with respect to $-\nu$ is equivalent to negativity with respect to $\nu$. -/
theorem isPositiveLattice_neg_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {A : L} :
    IsPositiveLattice S (fun x ↦ -ν x) A ↔ IsNegativeLattice S ν A := by
  simp

/-- Negativity with respect to $-\nu$ is equivalent to positivity with respect to $\nu$. -/
theorem isNegativeLattice_neg_iff {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {B : L} :
    IsNegativeLattice S (fun x ↦ -ν x) B ↔ IsPositiveLattice S ν B := by
  simp

/-- The bottom element $\bot$ is positive whenever $\nu(\bot) = 0$. -/
theorem isPositiveLattice_bot {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} (hbot : ν ⊥ = 0) :
    IsPositiveLattice S ν ⊥ := by
  refine ⟨S.bot_mem, fun E _ hE ↦ ?_⟩
  rw [le_bot_iff.mp hE, hbot]

/-- The bottom element $\bot$ is negative whenever $\nu(\bot) = 0$. -/
theorem isNegativeLattice_bot {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} (hbot : ν ⊥ = 0) :
    IsNegativeLattice S ν ⊥ := by
  refine ⟨S.bot_mem, fun E _ hE ↦ ?_⟩
  rw [le_bot_iff.mp hE, hbot]

end Papers.arxiv_0906_0147
