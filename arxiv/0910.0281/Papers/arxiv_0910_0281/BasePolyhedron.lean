module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Jochen Koenemann,
   David Pritchard, "Hypergraphic LP Relaxations for Steiner Trees", arXiv:0910.0281,
   https://arxiv.org/abs/0910.0281. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0910_0281.Defs
public import TauCeti.Data.Finset.Laminar
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fujishige's Base Polyhedron Theorem for Crossing-Supermodular Functions

This module proves that for any crossing-supermodular set function $g : 2^R \to \mathbb{Z}$ with
$g(\varnothing) = 0$ and $g(R) = M$ satisfying the partition bound
$\sum_{P \in \pi} g(P) \le M$ and the co-partition bound
$\sum_{P \in \pi} g(R \setminus P) \le (r(\pi) - 1) M$ for every partition $\pi$ of $R$,
the integral base polyhedron
$\{m \in \mathbb{Z}^R : m(R) = M,\ \forall U \subseteq R,\ m(U) \ge g(U)\}$ is nonempty.

The proof combines Farkas's lemma, cross-free uncrossing via quadratic potential maximization,
laminar tree peeling, and total unimodularity of laminar incidence matrices
(`TotalUnimodularity.laminar_incidence_with_allOnes_isTotallyUnimodular`).

## Main definitions

* `Papers.«arxiv-0910.0281».parts`: the finite set of equivalence classes of a partition `π`.
* `Papers.«arxiv-0910.0281».IsCrossing`: two subsets `U, W ⊆ R` crossing in all four regions.
* `Papers.«arxiv-0910.0281».IsCrossingSupermodular`: crossing supermodularity of `p : Finset R → ℤ`.

## Main results

* `Papers.«arxiv-0910.0281».exists_real_basePolyhedron_of_crossingSupermodular`: existence of an
  integral vector in the base polyhedron of a crossing-supermodular function satisfying (A) and (B).
-/

public section

namespace Papers.arxiv_0910_0281

open Finset Matrix

section Definitions

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The finite set of equivalence classes (parts) of a partition `π : Setoid R`. -/
noncomputable def parts (π : Setoid R) : Finset (Finset R) := by
  classical
  exact Finset.univ.image fun x : R => part π (Quotient.mk π x)

theorem mem_parts_iff {π : Setoid R} {P : Finset R} :
    P ∈ parts π ↔ ∃ c : Quotient π, part π c = P := by
  classical
  simp only [parts, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨Quotient.mk π x, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨x, rfl⟩

theorem card_parts (π : Setoid R) : (parts π).card = rank π := by
  classical
  let _ : Fintype (Quotient π) := Fintype.ofFinite _
  have himg : parts π = Finset.univ.image (part π) := by
    ext P
    simp only [mem_parts_iff, Finset.mem_image, Finset.mem_univ, true_and]
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_univ, rank_eq_blocks]
    exact (Nat.card_eq_fintype_card).symm
  · intro c₁ c₂ h
    obtain ⟨x, hx⟩ := part_nonempty π c₁
    have hx₂ : x ∈ part π c₂ := h ▸ hx
    exact ((mem_part π c₁ x).mp hx).symm.trans ((mem_part π c₂ x).mp hx₂)

theorem parts_top [Nonempty R] : parts (⊤ : Setoid R) = {Finset.univ} := by
  classical
  obtain ⟨r₀⟩ := ‹Nonempty R›
  ext P
  simp only [mem_parts_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    ext x
    simp only [mem_part, Finset.mem_univ, iff_true]
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    exact Quotient.sound trivial
  · rintro rfl
    refine ⟨Quotient.mk ⊤ r₀, ?_⟩
    ext x
    simp only [mem_part, Finset.mem_univ, iff_true]
    exact Quotient.sound trivial

/-- Two subsets `U, W ⊆ R` are *crossing* if all four regions $U \setminus W$, $W \setminus U$,
$U \cap W$, and $R \setminus (U \cup W)$ are nonempty (`main.tex:2426-2428`). -/
def IsCrossing (U W : Finset R) : Prop :=
  (U \ W).Nonempty ∧ (W \ U).Nonempty ∧ (U ∩ W).Nonempty ∧ (Finset.univ \ (U ∪ W)).Nonempty

theorem isCrossing_iff {U W : Finset R} :
    IsCrossing U W ↔
      (U \ W).Nonempty ∧ (W \ U).Nonempty ∧ (U ∩ W).Nonempty ∧
        (Finset.univ \ (U ∪ W)).Nonempty :=
  Iff.rfl

/-- A set function $p : 2^R \to \mathbb{Z}$ is *crossing supermodular* if
$p(U) + p(W) \le p(U \cap W) + p(U \cup W)$ for all crossing pairs $U, W$ (`main.tex:2428-2430`). -/
def IsCrossingSupermodular (p : Finset R → ℤ) : Prop :=
  ∀ U W : Finset R, IsCrossing U W → p U + p W ≤ p (U ∩ W) + p (U ∪ W)

theorem isCrossingSupermodular_iff {p : Finset R → ℤ} :
    IsCrossingSupermodular p ↔
      ∀ U W : Finset R, IsCrossing U W → p U + p W ≤ p (U ∩ W) + p (U ∪ W) :=
  Iff.rfl

end Definitions

section Fujishige

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Helper: constructing a partition `Setoid R` from a pairwise-disjoint nonempty cover `ℳ`. -/
private theorem exists_partition_of_disjoint_cover (ℳ : Finset (Finset R))
    (hne : ∀ P ∈ ℳ, P.Nonempty)
    (hdisj : ∀ P₁ ∈ ℳ, ∀ P₂ ∈ ℳ, P₁ ≠ P₂ → Disjoint P₁ P₂)
    (hcov : ∀ x : R, ∃ P ∈ ℳ, x ∈ P) :
    ∃ π : Setoid R, parts π = ℳ := by
  classical
  have huniq : ∀ x : R, ∀ P₁ ∈ ℳ, ∀ P₂ ∈ ℳ, x ∈ P₁ → x ∈ P₂ → P₁ = P₂ := by
    intro x P₁ h₁ P₂ h₂ hx₁ hx₂
    by_contra hneP
    exact Finset.disjoint_left.mp (hdisj P₁ h₁ P₂ h₂ hneP) hx₁ hx₂
  let π : Setoid R :=
    { r := fun x y => ∃ P ∈ ℳ, x ∈ P ∧ y ∈ P
      iseqv :=
        { refl := fun x => let ⟨P, hP, hx⟩ := hcov x; ⟨P, hP, hx, hx⟩
          symm := fun ⟨P, hP, hx, hy⟩ => ⟨P, hP, hy, hx⟩
          trans := fun ⟨P₁, h₁, hx, hy₁⟩ ⟨P₂, h₂, hy₂, hz⟩ => by
            have heq := huniq _ P₁ h₁ P₂ h₂ hy₁ hy₂
            exact ⟨P₁, h₁, hx, heq ▸ hz⟩ } }
  refine ⟨π, ?_⟩
  ext P
  rw [mem_parts_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨Q, hQ, hxQ⟩ := hcov x
    have hpeq : part π (Quotient.mk π x) = Q := by
      ext y
      rw [mem_part]
      constructor
      · intro h
        obtain ⟨P', hP', hyP', hxP'⟩ := Quotient.exact h
        exact huniq x P' hP' Q hQ hxP' hxQ ▸ hyP'
      · intro hyQ
        exact Quotient.sound ⟨Q, hQ, hyQ, hxQ⟩
    rw [hpeq]
    exact hQ
  · intro hP
    obtain ⟨x, hxP⟩ := hne P hP
    refine ⟨Quotient.mk π x, ?_⟩
    ext y
    rw [mem_part]
    constructor
    · intro h
      obtain ⟨P', hP', hyP', hxP'⟩ := Quotient.exact h
      exact huniq x P' hP' P hP hxP' hxP ▸ hyP'
    · intro hyP
      exact Quotient.sound ⟨P, hP, hyP, hxP⟩

/-- From a laminar family `ℱ` of nonempty strict subsets of `X` covering `X`, extract the
pairwise-disjoint subfamily `ℳ ⊆ ℱ` of inclusion-maximal elements and the induced partition
`π` with `parts π = insert (univ \ X) ℳ`. -/
private theorem exists_laminar_partition_of_cover {X : Finset R} {r : R} (hrX : r ∉ X)
    (ℱ : Finset (Finset R))
    (hℱ_ne : ∀ Y ∈ ℱ, Y.Nonempty) (hℱ_sub : ∀ Y ∈ ℱ, Y ⊂ X)
    (hℱ_lam : ∀ Y₁ ∈ ℱ, ∀ Y₂ ∈ ℱ, Finset.NestedOrDisjoint Y₁ Y₂)
    (hcov : ∀ v ∈ X, ∃ Y ∈ ℱ, v ∈ Y) :
    ∃ (ℳ : Finset (Finset R)) (π : Setoid R),
      ℳ ⊆ ℱ ∧ Finset.univ \ X ∉ ℳ ∧ parts π = insert (Finset.univ \ X) ℳ ∧
      (∀ P₁ ∈ insert (Finset.univ \ X) ℳ, ∀ P₂ ∈ insert (Finset.univ \ X) ℳ,
        P₁ ≠ P₂ → Disjoint P₁ P₂) ∧
      (∀ v : R, ∃ P ∈ insert (Finset.univ \ X) ℳ, v ∈ P) := by
  classical
  let ℳ : Finset (Finset R) := ℱ.filter fun Y => ∀ Y' ∈ ℱ, Y ⊆ Y' → Y = Y'
  have hℳ_sub : ℳ ⊆ ℱ := Finset.filter_subset _ _
  have hℳ_cov : ∀ v ∈ X, ∃ Y ∈ ℳ, v ∈ Y := by
    intro v hvX
    obtain ⟨Y₀, hY₀, hvY₀⟩ := hcov v hvX
    let ℱv := ℱ.filter fun Y => Y₀ ⊆ Y
    have hℱv_ne : ℱv.Nonempty := ⟨Y₀, Finset.mem_filter.mpr ⟨hY₀, Finset.Subset.refl _⟩⟩
    obtain ⟨Y, hY, hYmax⟩ := Finset.exists_max_image ℱv Finset.card hℱv_ne
    obtain ⟨hYℱ, hY₀Y⟩ := Finset.mem_filter.mp hY
    refine ⟨Y, Finset.mem_filter.mpr ⟨hYℱ, fun Y' hY' hYY' => ?_⟩, hY₀Y hvY₀⟩
    have hY'mem : Y' ∈ ℱv := Finset.mem_filter.mpr ⟨hY', hY₀Y.trans hYY'⟩
    exact Finset.eq_of_subset_of_card_le hYY' (hYmax Y' hY'mem)
  have hℳ_disj : ∀ Y₁ ∈ ℳ, ∀ Y₂ ∈ ℳ, Y₁ ≠ Y₂ → Disjoint Y₁ Y₂ := by
    intro Y₁ h₁ Y₂ h₂ hne
    obtain ⟨h₁ℱ, h₁max⟩ := Finset.mem_filter.mp h₁
    obtain ⟨h₂ℱ, h₂max⟩ := Finset.mem_filter.mp h₂
    rcases Finset.nestedOrDisjoint_def.mp (hℱ_lam Y₁ h₁ℱ Y₂ h₂ℱ) with hsub | hsup | hdisj
    · exact absurd (h₁max Y₂ h₂ℱ hsub) hne
    · exact absurd (h₂max Y₁ h₁ℱ hsup).symm hne
    · exact hdisj
  have hXc_notℳ : Finset.univ \ X ∉ ℳ := fun h =>
    hrX ((hℱ_sub _ (hℳ_sub h)).1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrX⟩))
  have hall_disj : ∀ P₁ ∈ insert (Finset.univ \ X) ℳ, ∀ P₂ ∈ insert (Finset.univ \ X) ℳ,
      P₁ ≠ P₂ → Disjoint P₁ P₂ := by
    intro P₁ h₁ P₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁M <;>
    rcases Finset.mem_insert.mp h₂ with rfl | h₂M
    · exact absurd rfl hne
    · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
        (Finset.mem_sdiff.mp hx₁).2 ((hℱ_sub P₂ (hℳ_sub h₂M)).1 hx₂)
    · exact Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
        (Finset.mem_sdiff.mp hx₂).2 ((hℱ_sub P₁ (hℳ_sub h₁M)).1 hx₁)
    · exact hℳ_disj P₁ h₁M P₂ h₂M hne
  have hall_cov : ∀ v : R, ∃ P ∈ insert (Finset.univ \ X) ℳ, v ∈ P := fun v => by
    by_cases hv : v ∈ X
    · obtain ⟨Y, hYM, hvY⟩ := hℳ_cov v hv
      exact ⟨Y, Finset.mem_insert_of_mem hYM, hvY⟩
    · exact ⟨Finset.univ \ X, Finset.mem_insert_self _ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
  obtain ⟨π, hπ⟩ := exists_partition_of_disjoint_cover (insert (Finset.univ \ X) ℳ)
    (by intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hPM
        · exact ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrX⟩⟩
        · exact hℱ_ne P (hℳ_sub hPM))
    hall_disj hall_cov
  exact ⟨ℳ, π, hℳ_sub, hXc_notℳ, hπ, hall_disj, hall_cov⟩

/-- Crossing-free set-theoretic reduction: if `U, W` cross and `Z` does not cross `W`, then
`IsCrossing (U ∩ W) Z → IsCrossing U Z`. -/
theorem isCrossing_of_inter_crossing {U W Z : Finset R}
    (hUW : IsCrossing U W) (hWZ : ¬IsCrossing W Z) (hI : IsCrossing (U ∩ W) Z) :
    IsCrossing U Z := by
  obtain ⟨_, _, _, ⟨dUW, hdUW⟩⟩ := isCrossing_iff.mp hUW
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := isCrossing_iff.mp hI
  rw [Finset.mem_sdiff, Finset.mem_inter] at ha hb
  rw [Finset.mem_inter, Finset.mem_inter] at hc
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hd
  rw [Finset.mem_sdiff, Finset.mem_union] at hdUW
  have h1 : (U \ Z).Nonempty := ⟨a, Finset.mem_sdiff.mpr ⟨ha.1.1, ha.2⟩⟩
  have h3 : (U ∩ Z).Nonempty := ⟨c, Finset.mem_inter.mpr ⟨hc.1.1, hc.2⟩⟩
  have hW_sub_or_union : (Z \ W = ∅) ∨ (Finset.univ \ (W ∪ Z) = ∅) := by
    by_contra h
    push Not at h
    apply hWZ
    rw [isCrossing_iff]
    exact ⟨⟨a, Finset.mem_sdiff.mpr ⟨ha.1.2, ha.2⟩⟩, h.1,
      ⟨c, Finset.mem_inter.mpr ⟨hc.1.2, hc.2⟩⟩, h.2⟩
  rcases hW_sub_or_union with hZW | hWZ_u
  · have hZsubW : Z ⊆ W := Finset.sdiff_eq_empty_iff_subset.mp hZW
    refine ⟨h1, ⟨b, Finset.mem_sdiff.mpr ⟨hb.1, fun hbU => hb.2 ⟨hbU, hZsubW hb.1⟩⟩⟩, h3,
      ⟨dUW, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩⟩⟩
    rcases Finset.mem_union.mp h with hU | hZ
    · exact hdUW.2 (Or.inl hU)
    · exact hdUW.2 (Or.inr (hZsubW hZ))
  · have hWZ_cov : ∀ x : R, x ∈ W ∨ x ∈ Z := fun x => by
      by_contra h
      push Not at h
      have hx : x ∈ Finset.univ \ (W ∪ Z) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [h.1, h.2]⟩
      rw [hWZ_u] at hx
      exact Finset.notMem_empty x hx
    have hd_W : d ∈ W := (hWZ_cov d).resolve_right (fun hdZ => hd.2 (Or.inr hdZ))
    have hd_notU : d ∉ U := fun hdU => hd.2 (Or.inl ⟨hdU, hd_W⟩)
    have hdUW_Z : dUW ∈ Z := (hWZ_cov dUW).resolve_left (fun h => hdUW.2 (Or.inr h))
    have hdUW_notU : dUW ∉ U := fun h => hdUW.2 (Or.inl h)
    exact ⟨h1, ⟨dUW, Finset.mem_sdiff.mpr ⟨hdUW_Z, hdUW_notU⟩⟩, h3,
      ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
        (Finset.mem_union.mp h).elim hd_notU (fun hdZ => hd.2 (Or.inr hdZ))⟩⟩⟩

/-- Crossing-free set-theoretic reduction: if `U, W` cross and `Z` does not cross `W`, then
`IsCrossing (U ∪ W) Z → IsCrossing U Z`. -/
theorem isCrossing_of_union_crossing {U W Z : Finset R}
    (hUW : IsCrossing U W) (hWZ : ¬IsCrossing W Z) (hJ : IsCrossing (U ∪ W) Z) :
    IsCrossing U Z := by
  obtain ⟨_, _, ⟨cUW, hcUW⟩, _⟩ := isCrossing_iff.mp hUW
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := isCrossing_iff.mp hJ
  rw [Finset.mem_sdiff, Finset.mem_union] at ha hb
  rw [Finset.mem_inter, Finset.mem_union] at hc
  rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union] at hd
  rw [Finset.mem_inter] at hcUW
  have h2 : (Z \ U).Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨hb.1, fun hbU => hb.2 (Or.inl hbU)⟩⟩
  have h4 : (Finset.univ \ (U ∪ Z)).Nonempty :=
    ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h =>
      (Finset.mem_union.mp h).elim (fun hdU => hd.2 (Or.inl (Or.inl hdU)))
        (fun hdZ => hd.2 (Or.inr hdZ))⟩⟩
  have hW_sub_or_disj : (W \ Z = ∅) ∨ (W ∩ Z = ∅) := by
    by_contra h
    push Not at h
    apply hWZ
    rw [isCrossing_iff]
    exact ⟨h.1, ⟨b, Finset.mem_sdiff.mpr ⟨hb.1, fun hbW => hb.2 (Or.inr hbW)⟩⟩, h.2,
      ⟨d, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h' =>
        (Finset.mem_union.mp h').elim (fun hdW => hd.2 (Or.inl (Or.inr hdW)))
          (fun hdZ => hd.2 (Or.inr hdZ))⟩⟩⟩
  rcases hW_sub_or_disj with hWsubZ | hWdisjZ
  · have hWZ_sub : W ⊆ Z := Finset.sdiff_eq_empty_iff_subset.mp hWsubZ
    have haU : a ∈ U := ha.1.resolve_right (fun haW => ha.2 (hWZ_sub haW))
    exact ⟨⟨a, Finset.mem_sdiff.mpr ⟨haU, ha.2⟩⟩, h2,
      ⟨cUW, Finset.mem_inter.mpr ⟨hcUW.1, hWZ_sub hcUW.2⟩⟩, h4⟩
  · have hWnotZ : ∀ x ∈ W, x ∉ Z := fun x hxW hxZ => by
      have hx : x ∈ W ∩ Z := Finset.mem_inter.mpr ⟨hxW, hxZ⟩
      rw [hWdisjZ] at hx
      exact Finset.notMem_empty x hx
    have hcU : c ∈ U := hc.1.resolve_right (fun hcW => hWnotZ c hcW hc.2)
    exact ⟨⟨cUW, Finset.mem_sdiff.mpr ⟨hcUW.1, hWnotZ cUW hcUW.2⟩⟩, h2,
      ⟨c, Finset.mem_inter.mpr ⟨hcU, hc.2⟩⟩, h4⟩

/-- Replacing sets containing a fixed root `r` by their complements turns a cross-free pair into
a nested-or-disjoint pair on `R \ {r}`. -/
theorem sideAvoid_laminar (r : R) (U W : Finset R) (hnc : ¬IsCrossing U W) :
    Finset.NestedOrDisjoint
      (if r ∈ U then Finset.univ \ U else U)
      (if r ∈ W then Finset.univ \ W else W) := by
  have hfour : (U \ W = ∅) ∨ (W \ U = ∅) ∨ (U ∩ W = ∅) ∨ (Finset.univ \ (U ∪ W) = ∅) := by
    by_contra h
    push Not at h
    apply hnc
    rw [isCrossing_iff]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  by_cases hrU : r ∈ U <;> by_cases hrW : r ∈ W <;> simp only [hrU, hrW, ↓reduceIte]
  · rcases hfour with h1 | h2 | h3 | h4
    · exact Finset.NestedOrDisjoint.of_superset
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.sdiff_eq_empty_iff_subset.mp h1))
    · exact Finset.NestedOrDisjoint.of_subset
        (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.sdiff_eq_empty_iff_subset.mp h2))
    · exfalso
      have hr : r ∈ U ∩ W := Finset.mem_inter.mpr ⟨hrU, hrW⟩
      rw [h3] at hr; exact Finset.notMem_empty r hr
    · refine Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_)
      rw [Finset.mem_sdiff] at hx₁ hx₂
      have hx : x ∈ Finset.univ \ (U ∪ W) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx₁.2, hx₂.2]⟩
      rw [h4] at hx; exact Finset.notMem_empty x hx
  · rcases hfour with h1 | h2 | h3 | h4
    · exfalso
      have hr : r ∈ U \ W := Finset.mem_sdiff.mpr ⟨hrU, hrW⟩
      rw [h1] at hr; exact Finset.notMem_empty r hr
    · refine Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_)
      exact (Finset.mem_sdiff.mp hx₁).2 (Finset.sdiff_eq_empty_iff_subset.mp h2 hx₂)
    · refine Finset.NestedOrDisjoint.of_superset fun x hxW =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxU => ?_⟩
      have hx : x ∈ U ∩ W := Finset.mem_inter.mpr ⟨hxU, hxW⟩
      rw [h3] at hx; exact Finset.notMem_empty x hx
    · refine Finset.NestedOrDisjoint.of_subset fun x hx => ?_
      have hx_notU := (Finset.mem_sdiff.mp hx).2
      by_contra hx_notW
      have hx' : x ∈ Finset.univ \ (U ∪ W) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx_notU, hx_notW]⟩
      rw [h4] at hx'; exact Finset.notMem_empty x hx'
  · rcases hfour with h1 | h2 | h3 | h4
    · refine Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_)
      exact (Finset.mem_sdiff.mp hx₂).2 (Finset.sdiff_eq_empty_iff_subset.mp h1 hx₁)
    · exfalso
      have hr : r ∈ W \ U := Finset.mem_sdiff.mpr ⟨hrW, hrU⟩
      rw [h2] at hr; exact Finset.notMem_empty r hr
    · refine Finset.NestedOrDisjoint.of_subset fun x hxU =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxW => ?_⟩
      have hx : x ∈ U ∩ W := Finset.mem_inter.mpr ⟨hxU, hxW⟩
      rw [h3] at hx; exact Finset.notMem_empty x hx
    · refine Finset.NestedOrDisjoint.of_superset fun x hx => ?_
      have hx_notW := (Finset.mem_sdiff.mp hx).2
      by_contra hx_notU
      have hx' : x ∈ Finset.univ \ (U ∪ W) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hx_notU, hx_notW]⟩
      rw [h4] at hx'; exact Finset.notMem_empty x hx'
  · rcases hfour with h1 | h2 | h3 | h4
    · exact Finset.NestedOrDisjoint.of_subset (Finset.sdiff_eq_empty_iff_subset.mp h1)
    · exact Finset.NestedOrDisjoint.of_superset (Finset.sdiff_eq_empty_iff_subset.mp h2)
    · exact Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr h3)
    · exfalso
      have hr : r ∈ Finset.univ \ (U ∪ W) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, by simp [hrU, hrW]⟩
      rw [h4] at hr; exact Finset.notMem_empty r hr

/-- Flux balance on the side-avoiding laminar family `ℒ = {avoid U | U ∈ supp y}` for a
constant-degree weight vector `y` on proper nonempty subsets of `R`. -/
private theorem sideAvoid_flux_zero (r : R)
    (y : {U : Finset R // U.Nonempty ∧ U ≠ Finset.univ} → ℝ) (c : ℝ)
    (hy_nn : ∀ U, 0 ≤ y U)
    (hdeg : ∀ v : R, (∑ U ∈ Finset.univ.filter (fun U => v ∈ U.1), y U) = c)
    (v : R) :
    let yF : Finset R → ℝ := fun U =>
      if h : U.Nonempty ∧ U ≠ Finset.univ then y ⟨U, h⟩ else 0
    let ℒ : Finset (Finset R) :=
      (Finset.univ.filter fun U => 0 < y U).image fun U =>
        if r ∈ U.1 then Finset.univ \ U.1 else U.1
    (∑ X ∈ ℒ.filter (fun X => v ∈ X), (yF X - yF (Finset.univ \ X))) = 0 := by
  classical
  intro yF ℒ
  let ProperSub := {U : Finset R // U.Nonempty ∧ U ≠ Finset.univ}
  let S : Finset ProperSub := Finset.univ.filter fun U => 0 < y U
  let avoid : Finset R → Finset R := fun U => if r ∈ U then Finset.univ \ U else U
  have hyF_nn : ∀ U, 0 ≤ yF U := fun U => by
    dsimp only [yF]; split_ifs with h
    · exact hy_nn ⟨U, h⟩
    · exact le_rfl
  have hyF_prop : ∀ U, 0 < yF U → U.Nonempty ∧ U ≠ Finset.univ := fun U hpos => by
    dsimp only [yF] at hpos; split_ifs at hpos with h
    · exact h
    · exact absurd hpos (lt_irrefl 0)
  have hyF_deg : ∀ w : R,
      (∑ U ∈ Finset.univ.filter (fun U : Finset R => w ∈ U), yF U) = c := by
    intro w
    rw [← hdeg w, Finset.sum_filter, Finset.sum_filter]
    have h1 : ∑ U : ProperSub, (if w ∈ U.1 then y U else 0) =
        ∑ U ∈ (Finset.univ : Finset ProperSub).image Subtype.val, if w ∈ U then yF U else 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      refine Finset.sum_congr rfl fun U _ => by simp [yF, U.2]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun U _ hnot => ?_
    split_ifs with hw
    · dsimp only [yF]
      split_ifs with h
      · exact absurd (Finset.mem_image.mpr ⟨(⟨U, h⟩ : ProperSub), Finset.mem_univ _, rfl⟩) hnot
      · rfl
    · rfl
  have hℒ_not_r : ∀ X ∈ ℒ, r ∉ X := by
    intro X hX
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hX
    by_cases hr : r ∈ U.1
    · simp only [hr, ↓reduceIte]; exact fun h => (Finset.mem_sdiff.mp h).2 hr
    · simp only [hr, ↓reduceIte]; exact not_false
  have hcomp_inj : ∀ A : Finset (Finset R),
      ∑ X ∈ A, yF (Finset.univ \ X) = ∑ U ∈ A.image (fun X => Finset.univ \ X), yF U := by
    intro A
    symm
    refine Finset.sum_image fun X₁ _ X₂ _ heq => ?_
    ext x; have hx := Finset.ext_iff.mp heq x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx; tauto
  have hsum_r : ∑ X ∈ ℒ, yF (Finset.univ \ X) = c := by
    rw [← hyF_deg r, hcomp_inj ℒ]
    refine Finset.sum_subset ?_ ?_
    · intro U hU
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hℒ_not_r X hX⟩⟩
    · intro U hU hnot
      by_contra hne
      have hpos : 0 < yF U := lt_of_le_of_ne (hyF_nn U) (Ne.symm hne)
      have hpU := hyF_prop U hpos
      have hmemS : (⟨U, hpU⟩ : ProperSub) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [yF, hpU] using hpos⟩
      have hrU : r ∈ U := (Finset.mem_filter.mp hU).2
      have hmemL : Finset.univ \ U ∈ ℒ :=
        Finset.mem_image.mpr ⟨⟨U, hpU⟩, hmemS, by simp [hrU]⟩
      exact hnot (Finset.mem_image.mpr ⟨Finset.univ \ U, hmemL, by ext x; simp⟩)
  have hsum_v : (∑ X ∈ ℒ.filter (fun X => v ∈ X), yF X) +
      (∑ X ∈ ℒ.filter (fun X => v ∉ X), yF (Finset.univ \ X)) = c := by
    rw [← hyF_deg v]
    let A0 := Finset.univ.filter fun U : Finset R => v ∈ U ∧ r ∉ U
    let A1 := Finset.univ.filter fun U : Finset R => v ∈ U ∧ r ∈ U
    have hdisjA : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro U h0 h1
      exact (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h1).2.2
    have hunionA : A0 ∪ A1 = Finset.univ.filter (fun U : Finset R => v ∈ U) := by
      ext U; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hunionA, Finset.sum_union hdisjA]
    congr 1
    · refine Finset.sum_subset ?_ ?_
      · intro X hX
        obtain ⟨hXL, hvX⟩ := Finset.mem_filter.mp hX
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvX, hℒ_not_r X hXL⟩
      · intro U hU hnot
        by_contra hne
        have hpos : 0 < yF U := lt_of_le_of_ne (hyF_nn U) (Ne.symm hne)
        have hpU := hyF_prop U hpos
        obtain ⟨hvU, hrU⟩ := (Finset.mem_filter.mp hU).2
        have hmemS : (⟨U, hpU⟩ : ProperSub) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [yF, hpU] using hpos⟩
        have hmemL : U ∈ ℒ := Finset.mem_image.mpr ⟨⟨U, hpU⟩, hmemS, by simp [hrU]⟩
        exact hnot (Finset.mem_filter.mpr ⟨hmemL, hvU⟩)
    · rw [hcomp_inj (ℒ.filter fun X => v ∉ X)]
      refine Finset.sum_subset ?_ ?_
      · intro U hU
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hU
        obtain ⟨hXL, hvX⟩ := Finset.mem_filter.mp hX
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvX⟩,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hℒ_not_r X hXL⟩⟩
      · intro U hU hnot
        by_contra hne
        have hpos : 0 < yF U := lt_of_le_of_ne (hyF_nn U) (Ne.symm hne)
        have hpU := hyF_prop U hpos
        obtain ⟨hvU, hrU⟩ := (Finset.mem_filter.mp hU).2
        have hmemS : (⟨U, hpU⟩ : ProperSub) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [yF, hpU] using hpos⟩
        have hmemL : Finset.univ \ U ∈ ℒ :=
          Finset.mem_image.mpr ⟨⟨U, hpU⟩, hmemS, by simp [hrU]⟩
        exact hnot (Finset.mem_image.mpr ⟨Finset.univ \ U,
          Finset.mem_filter.mpr ⟨hmemL, fun h => (Finset.mem_sdiff.mp h).2 hvU⟩,
          by ext x; simp⟩)
  have hpartL := Finset.sum_filter_add_sum_filter_not ℒ (fun X => v ∈ X)
    (fun X => yF (Finset.univ \ X))
  rw [Finset.sum_sub_distrib]
  linarith

/-- Cross-free peeling lemma: if `y ≥ 0` on proper nonempty subsets of `R` has cross-free support
and constant vertex coverage `∀ v, ∑_{U ∋ v} y U = c`, and `g : Finset R → ℤ` satisfies (A) and
(B) with `M`, then `∑_U y U * g U ≤ c * M`. -/
private theorem crossFree_peeling_bound [Nonempty R] {g : Finset R → ℤ} {M : ℤ}
    (hA : ∀ π : Setoid R, (∑ P ∈ parts π, g P) ≤ M)
    (hB : ∀ π : Setoid R, (∑ P ∈ parts π, g (Finset.univ \ P)) ≤ ((rank π : ℤ) - 1) * M)
    (y : {U : Finset R // U.Nonempty ∧ U ≠ Finset.univ} → ℝ) (c : ℝ)
    (hy_nn : ∀ U, 0 ≤ y U)
    (hcf : ∀ U W, 0 < y U → 0 < y W → ¬IsCrossing U.1 W.1)
    (hdeg : ∀ v : R, (∑ U ∈ Finset.univ.filter (fun U => v ∈ U.1), y U) = c) :
    (∑ U, y U * (g U.1 : ℝ)) ≤ c * (M : ℝ) := by
  classical
  let ProperSub := {U : Finset R // U.Nonempty ∧ U ≠ Finset.univ}
  suffices hmain : ∀ (n : ℕ) (y : ProperSub → ℝ) (c : ℝ),
      (Finset.univ.filter fun U : ProperSub => 0 < y U).card = n →
      (∀ U, 0 ≤ y U) →
      (∀ U W, 0 < y U → 0 < y W → ¬IsCrossing U.1 W.1) →
      (∀ v : R, (∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y U) = c) →
      (∑ U : ProperSub, y U * (g U.1 : ℝ)) ≤ c * (M : ℝ) from
    hmain _ y c rfl hy_nn hcf hdeg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y c hcard hy_nn hcf hdeg
    let S : Finset ProperSub := Finset.univ.filter fun U => 0 < y U
    by_cases hS_empty : S = ∅
    · have hy0 : ∀ U : ProperSub, y U = 0 := fun U => by
        by_contra hne
        have hpos : 0 < y U := lt_of_le_of_ne (hy_nn U) (Ne.symm hne)
        have hmem : U ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hS_empty] at hmem; exact Finset.notMem_empty U hmem
      obtain ⟨r₀⟩ := ‹Nonempty R›
      have hc0 : c = 0 := by rw [← hdeg r₀]; simp [hy0]
      simp [hy0, hc0]
    · obtain ⟨r⟩ := ‹Nonempty R›
      let yF : Finset R → ℝ := fun U =>
        if h : U.Nonempty ∧ U ≠ Finset.univ then y ⟨U, h⟩ else 0
      have hyF_nn : ∀ U, 0 ≤ yF U := fun U => by
        dsimp only [yF]; split_ifs with h
        · exact hy_nn ⟨U, h⟩
        · exact le_rfl
      let avoid : Finset R → Finset R := fun U => if r ∈ U then Finset.univ \ U else U
      let ℒ : Finset (Finset R) := S.image fun U : ProperSub => avoid U.1
      have hℒ_ne : ℒ.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hS_empty).image _
      have hℒ_prop : ∀ X ∈ ℒ, X.Nonempty ∧ r ∉ X := by
        intro X hX
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hX
        dsimp only [avoid]
        by_cases hr : r ∈ U.1
        · simp only [hr, ↓reduceIte]
          refine ⟨?_, fun h => (Finset.mem_sdiff.mp h).2 hr⟩
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact U.2.2 (Finset.Subset.antisymm (Finset.subset_univ _) hempty)
        · exact ⟨by simpa [hr] using U.2.1, by simp [hr]⟩
      have hℒ_lam : ∀ X₁ ∈ ℒ, ∀ X₂ ∈ ℒ, Finset.NestedOrDisjoint X₁ X₂ := by
        intro X₁ h₁ X₂ h₂
        obtain ⟨U₁, hU₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨U₂, hU₂, rfl⟩ := Finset.mem_image.mp h₂
        exact sideAvoid_laminar r U₁.1 U₂.1
          (hcf U₁ U₂ (Finset.mem_filter.mp hU₁).2 (Finset.mem_filter.mp hU₂).2)
      have hℒ_pos : ∀ X ∈ ℒ, 0 < yF X ∨ 0 < yF (Finset.univ \ X) := by
        intro X hX
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hX
        have hpos : 0 < y U := (Finset.mem_filter.mp hU).2
        dsimp only [avoid]
        by_cases hr : r ∈ U.1
        · right; simp only [hr, ↓reduceIte]
          have hcc : Finset.univ \ (Finset.univ \ U.1) = U.1 := by ext x; simp
          rw [hcc]; simpa [yF, U.2] using hpos
        · left; simp only [hr, ↓reduceIte]; simpa [yF, U.2] using hpos
      have hflux : ∀ v : R,
          (∑ X ∈ ℒ.filter (fun X => v ∈ X), (yF X - yF (Finset.univ \ X))) = 0 := fun v =>
        sideAvoid_flux_zero r y c hy_nn hdeg v
      obtain ⟨X, hXL, hXmax_card⟩ := Finset.exists_max_image ℒ Finset.card hℒ_ne
      have hXmax : ∀ Y ∈ ℒ, X ⊆ Y → Y = X := fun Y hYL hsub =>
        (Finset.eq_of_subset_of_card_le hsub (hXmax_card Y hYL)).symm
      have hX_prop : X.Nonempty ∧ X ≠ Finset.univ :=
        ⟨(hℒ_prop X hXL).1, fun h => (hℒ_prop X hXL).2 (h ▸ Finset.mem_univ r)⟩
      have hXc_prop : (Finset.univ \ X).Nonempty ∧ Finset.univ \ X ≠ Finset.univ := by
        refine ⟨⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hℒ_prop X hXL).2⟩⟩, fun h => ?_⟩
        obtain ⟨x, hx⟩ := hX_prop.1
        exact (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ x)).2 hx
      have hpeel : ∀ (𝒯 : Finset ProperSub) (k : ℕ), 𝒯.Nonempty → 𝒯 ⊆ S →
          (∀ v : R, (𝒯.filter fun U => v ∈ U.1).card = k) →
          (∑ U ∈ 𝒯, (g U.1 : ℝ)) ≤ (k : ℝ) * (M : ℝ) →
          (∑ U : ProperSub, y U * (g U.1 : ℝ)) ≤ c * (M : ℝ) := by
        intro 𝒯 k h𝒯ne h𝒯S h𝒯deg h𝒯g
        obtain ⟨Umin, hUmin, hUmin_le⟩ := Finset.exists_min_image 𝒯 y h𝒯ne
        let ε : ℝ := y Umin
        have hε_pos : 0 < ε := (Finset.mem_filter.mp (h𝒯S hUmin)).2
        let y' : ProperSub → ℝ := fun U => if U ∈ 𝒯 then y U - ε else y U
        have hy'_nn : ∀ U : ProperSub, 0 ≤ y' U := fun U => by
          dsimp only [y']; split_ifs with h
          · linarith [hUmin_le U h]
          · exact hy_nn U
        have hS'_ss : (Finset.univ.filter fun U : ProperSub => 0 < y' U) ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun U hU => ?_, fun heq => ?_⟩
          · have hpos := (Finset.mem_filter.mp hU).2
            dsimp only [y'] at hpos; split_ifs at hpos with h
            · exact h𝒯S h
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
          · have hpos := (Finset.mem_filter.mp (heq.symm ▸ h𝒯S hUmin)).2
            simp [y', hUmin, ε] at hpos
        have hcard_lt : (Finset.univ.filter fun U : ProperSub => 0 < y' U).card < n := by
          rw [← hcard]; exact Finset.card_lt_card hS'_ss
        have hcf' : ∀ U W : ProperSub, 0 < y' U → 0 < y' W → ¬IsCrossing U.1 W.1 :=
          fun U W hU hW => hcf U W
            (Finset.mem_filter.mp (hS'_ss.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩))).2
            (Finset.mem_filter.mp (hS'_ss.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩))).2
        have hdeg' : ∀ v : R,
            (∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y' U) = c - (k : ℝ) * ε := by
          intro v
          rw [← hdeg v]
          have hdiff : (∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y U) -
              (∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y' U) = (k : ℝ) * ε := by
            rw [← Finset.sum_sub_distrib]
            calc ∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), (y U - y' U)
                = ∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1),
                    if U ∈ 𝒯 then ε else 0 :=
                  Finset.sum_congr rfl fun U _ => by dsimp only [y']; split_ifs <;> ring
              _ = ∑ _U ∈ 𝒯.filter (fun U : ProperSub => v ∈ U.1), ε := by
                  rw [← Finset.sum_filter]; congr 1; ext U; simp [and_comm]
              _ = (k : ℝ) * ε := by rw [Finset.sum_const, nsmul_eq_mul, h𝒯deg v]
          linarith
        have hih := ih _ hcard_lt y' (c - (k : ℝ) * ε) rfl hy'_nn hcf' hdeg'
        have hobj : (∑ U : ProperSub, y U * (g U.1 : ℝ)) -
            (∑ U : ProperSub, y' U * (g U.1 : ℝ)) = ε * (∑ U ∈ 𝒯, (g U.1 : ℝ)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          calc ∑ U : ProperSub, (y U * (g U.1 : ℝ) - y' U * (g U.1 : ℝ))
              = ∑ U : ProperSub, if U ∈ 𝒯 then ε * (g U.1 : ℝ) else 0 :=
                Finset.sum_congr rfl fun U _ => by dsimp only [y']; split_ifs <;> ring
            _ = ∑ U ∈ 𝒯, ε * (g U.1 : ℝ) := by
                rw [← Finset.sum_filter]; congr 1; ext U; simp
        have hmul := mul_le_mul_of_nonneg_left h𝒯g (le_of_lt hε_pos)
        linarith
      by_cases haX : 0 < yF X
      · by_cases hbX : 0 < yF (Finset.univ \ X)
        · -- Subcase 0: 2-part partition `{X, univ \ X}`.
          let UX : ProperSub := ⟨X, hX_prop⟩
          let UXc : ProperSub := ⟨Finset.univ \ X, hXc_prop⟩
          have hne_pair : UX ≠ UXc := fun h => by
            have h1 := congrArg Subtype.val h
            dsimp only [UX, UXc] at h1
            exact (hℒ_prop X hXL).2 (h1.symm ▸
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hℒ_prop X hXL).2⟩)
          obtain ⟨π, hπ⟩ := exists_partition_of_disjoint_cover
            ({X, Finset.univ \ X} : Finset (Finset R))
            (by intro P hP; rcases Finset.mem_insert.mp hP with rfl | hP'
                · exact hX_prop.1
                · rw [Finset.mem_singleton.mp hP']; exact hXc_prop.1)
            (by intro P₁ h₁ P₂ h₂ hne
                rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
                rcases Finset.mem_insert.mp h₂ with rfl | h₂'
                · exact absurd rfl hne
                · rw [Finset.mem_singleton.mp h₂']; exact disjoint_sdiff_self_right
                · rw [Finset.mem_singleton.mp h₁']; exact disjoint_sdiff_self_left
                · exact absurd ((Finset.mem_singleton.mp h₁').trans
                    (Finset.mem_singleton.mp h₂').symm) hne)
            (fun x => by
              by_cases hx : x ∈ X
              · exact ⟨X, Finset.mem_insert_self _ _, hx⟩
              · exact ⟨Finset.univ \ X, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
          refine hpeel {UX, UXc} 1 (Finset.insert_nonempty _ _) ?_ ?_ ?_
          · intro U hU
            rcases Finset.mem_insert.mp hU with rfl | hU'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [yF, hX_prop] using haX⟩
            · rw [Finset.mem_singleton.mp hU']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [yF, hXc_prop] using hbX⟩
          · intro v
            by_cases hv : v ∈ X
            · have hf : ({UX, UXc} : Finset ProperSub).filter (fun U => v ∈ U.1) = {UX} := by
                ext U; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hvU⟩
                  · rfl
                  · exact absurd hv (Finset.mem_sdiff.mp hvU).2
                · rintro rfl; exact ⟨Or.inl rfl, hv⟩
              rw [hf, Finset.card_singleton]
            · have hf : ({UX, UXc} : Finset ProperSub).filter (fun U => v ∈ U.1) = {UXc} := by
                ext U; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨rfl | rfl, hvU⟩
                  · exact absurd hvU hv
                  · rfl
                · rintro rfl
                  exact ⟨Or.inr rfl, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩
              rw [hf, Finset.card_singleton]
          · have hsum_g : (∑ U ∈ ({UX, UXc} : Finset ProperSub), (g U.1 : ℝ)) =
                ((∑ P ∈ parts π, g P : ℤ) : ℝ) := by
              rw [hπ, Finset.sum_pair hne_pair,
                Finset.sum_pair (fun h => hne_pair (Subtype.ext h))]
              push_cast; rfl
            rw [hsum_g, Nat.cast_one, one_mul]
            exact_mod_cast hA π
        · -- Subcase 1: `yF X > 0`, `yF (univ \ X) = 0`; peel co-partition of `{univ \ X} ∪ ℳ`.
          have hbX0 : yF (Finset.univ \ X) = 0 := le_antisymm (not_lt.mp hbX) (hyF_nn _)
          let ℱ : Finset (Finset R) := ℒ.filter fun Y => Y ⊂ X ∧ 0 < yF (Finset.univ \ Y)
          have hcov_X : ∀ v ∈ X, ∃ Y ∈ ℱ, v ∈ Y := by
            intro v hvX
            have hfl := hflux v
            have hX_mem : X ∈ ℒ.filter (fun Y => v ∈ Y) := Finset.mem_filter.mpr ⟨hXL, hvX⟩
            rw [← Finset.add_sum_erase _ _ hX_mem, hbX0, sub_zero] at hfl
            by_contra hno; push Not at hno
            have hnn : 0 ≤ ∑ Y ∈ (ℒ.filter fun Y => v ∈ Y).erase X,
                (yF Y - yF (Finset.univ \ Y)) := Finset.sum_nonneg fun Y hY => by
              obtain ⟨hneY, hY'⟩ := Finset.mem_erase.mp hY
              obtain ⟨hYL, hvY⟩ := Finset.mem_filter.mp hY'
              have hYsub : Y ⊂ X := by
                rcases Finset.nestedOrDisjoint_def.mp (hℒ_lam Y hYL X hXL) with h | h | hd
                · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, hneY⟩
                · exact absurd (hXmax Y hYL h) hneY
                · exact absurd hvX (Finset.disjoint_left.mp hd hvY)
              have hbY0 : yF (Finset.univ \ Y) = 0 := le_antisymm (not_lt.mp fun hp =>
                hno Y (Finset.mem_filter.mpr ⟨hYL, hYsub, hp⟩) hvY) (hyF_nn _)
              linarith [hyF_nn Y]
            linarith
          obtain ⟨ℳ, π, hℳ_sub, hXc_notℳ, hπ, hall_disj, hall_cov⟩ :=
            exists_laminar_partition_of_cover (hℒ_prop X hXL).2 ℱ
              (fun Y hY => (hℒ_prop Y (Finset.mem_filter.mp hY).1).1)
              (fun Y hY => (Finset.mem_filter.mp hY).2.1)
              (fun Y₁ h₁ Y₂ h₂ => hℒ_lam Y₁ (Finset.mem_filter.mp h₁).1 Y₂
                (Finset.mem_filter.mp h₂).1) hcov_X
          let ℳ_part := insert (Finset.univ \ X) ℳ
          have hrank_π : rank π = ℳ.card + 1 := by
            rw [← card_parts, hπ, Finset.card_insert_of_notMem hXc_notℳ]
          have hcomp_prop : ∀ P ∈ ℳ_part,
              (Finset.univ \ P).Nonempty ∧ Finset.univ \ P ≠ Finset.univ := by
            intro P hP
            rcases Finset.mem_insert.mp hP with rfl | hPM
            · have hcc : Finset.univ \ (Finset.univ \ X) = X := by ext x; simp
              rw [hcc]; exact hX_prop
            · have hYL := (Finset.mem_filter.mp (hℳ_sub hPM)).1
              refine ⟨⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hℒ_prop P hYL).2⟩⟩, fun h => ?_⟩
              obtain ⟨x, hx⟩ := (hℒ_prop P hYL).1
              exact (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ x)).2 hx
          let 𝒯 : Finset ProperSub := Finset.univ.filter fun U => Finset.univ \ U.1 ∈ ℳ_part
          have h𝒯_card : 𝒯.card = ℳ.card + 1 := by
            have hbij : 𝒯.card = ℳ_part.card := by
              refine Finset.card_bij (fun U _ => Finset.univ \ U.1)
                (fun U hU => (Finset.mem_filter.mp hU).2) ?_ ?_
              · intro U₁ _ U₂ _ heq
                apply Subtype.ext; ext x; have hx := Finset.ext_iff.mp heq x
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx; tauto
              · intro P hP
                exact ⟨⟨Finset.univ \ P, hcomp_prop P hP⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)]; exact hP⟩,
                  Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)⟩
            rw [hbij, Finset.card_insert_of_notMem hXc_notℳ]
          refine hpeel 𝒯 ℳ.card (Finset.card_pos.mp (by omega)) ?_ ?_ ?_
          · intro U hU
            have hPM : Finset.univ \ U.1 ∈ ℳ_part := (Finset.mem_filter.mp hU).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hPM with hEq | hM
            · have hUX : U.1 = X := by
                rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ U.1), hEq,
                  Finset.sdiff_sdiff_eq_self (Finset.subset_univ X)]
              simpa [yF, U.2] using (hUX ▸ haX : 0 < yF U.1)
            · have hpos := (Finset.mem_filter.mp (hℳ_sub hM)).2.2
              rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ U.1)] at hpos
              simpa [yF, U.2] using hpos
          · intro v
            obtain ⟨P₀, hP₀, hvP₀⟩ := hall_cov v
            let U₀ : ProperSub := ⟨Finset.univ \ P₀, hcomp_prop P₀ hP₀⟩
            have hU₀_𝒯 : U₀ ∈ 𝒯 := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by
                dsimp only [U₀]; rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ P₀)]; exact hP₀⟩
            have hfilt : 𝒯.filter (fun U => v ∈ U.1) = 𝒯.erase U₀ := by
              ext U; simp only [Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨hU, hvU⟩
                refine ⟨fun hEq => ?_, hU⟩
                subst hEq; exact (Finset.mem_sdiff.mp hvU).2 hvP₀
              · rintro ⟨hneU, hU⟩
                refine ⟨hU, ?_⟩
                have hPU := (Finset.mem_filter.mp hU).2
                have hPne : Finset.univ \ U.1 ≠ P₀ := fun hEq => hneU (Subtype.ext (by
                  dsimp only [U₀]
                  rw [← Finset.sdiff_sdiff_eq_self (Finset.subset_univ U.1), hEq]))
                by_contra hvU
                exact Finset.disjoint_left.mp (hall_disj _ hPU _ hP₀ hPne)
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩) hvP₀
            rw [hfilt, Finset.card_erase_of_mem hU₀_𝒯, h𝒯_card]; omega
          · have hsum_g : (∑ U ∈ 𝒯, (g U.1 : ℝ)) =
                ((∑ P ∈ parts π, g (Finset.univ \ P) : ℤ) : ℝ) := by
              rw [hπ, Int.cast_sum]
              refine Finset.sum_bij (fun U _ => Finset.univ \ U.1)
                (fun U hU => (Finset.mem_filter.mp hU).2) ?_ ?_ ?_
              · intro U₁ _ U₂ _ heq
                apply Subtype.ext; ext x; have hx := Finset.ext_iff.mp heq x
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx; tauto
              · intro P hP
                exact ⟨⟨Finset.univ \ P, hcomp_prop P hP⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)]; exact hP⟩,
                  Finset.sdiff_sdiff_eq_self (Finset.subset_univ P)⟩
              · intro U _; rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ U.1)]
            rw [hsum_g]
            have hBπ := hB π; rw [hrank_π] at hBπ
            have hsub : (((ℳ.card + 1 : ℕ) : ℤ) - 1) = (ℳ.card : ℤ) := by omega
            rw [hsub] at hBπ
            exact_mod_cast hBπ
      · -- Subcase 2: `yF X = 0`, `yF (univ \ X) > 0`; peel partition `{univ \ X} ∪ ℳ`.
        have haX0 : yF X = 0 := le_antisymm (not_lt.mp haX) (hyF_nn _)
        have hbX : 0 < yF (Finset.univ \ X) := (hℒ_pos X hXL).resolve_left haX
        let ℱ : Finset (Finset R) := ℒ.filter fun Y => Y ⊂ X ∧ 0 < yF Y
        have hcov_X : ∀ v ∈ X, ∃ Y ∈ ℱ, v ∈ Y := by
          intro v hvX
          have hfl := hflux v
          have hX_mem : X ∈ ℒ.filter (fun Y => v ∈ Y) := Finset.mem_filter.mpr ⟨hXL, hvX⟩
          rw [← Finset.add_sum_erase _ _ hX_mem, haX0, zero_sub] at hfl
          by_contra hno; push Not at hno
          have hnp : ∑ Y ∈ (ℒ.filter fun Y => v ∈ Y).erase X,
              (yF Y - yF (Finset.univ \ Y)) ≤ 0 := Finset.sum_nonpos fun Y hY => by
            obtain ⟨hneY, hY'⟩ := Finset.mem_erase.mp hY
            obtain ⟨hYL, hvY⟩ := Finset.mem_filter.mp hY'
            have hYsub : Y ⊂ X := by
              rcases Finset.nestedOrDisjoint_def.mp (hℒ_lam Y hYL X hXL) with h | h | hd
              · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, hneY⟩
              · exact absurd (hXmax Y hYL h) hneY
              · exact absurd hvX (Finset.disjoint_left.mp hd hvY)
            have haY0 : yF Y = 0 := le_antisymm (not_lt.mp fun hp =>
              hno Y (Finset.mem_filter.mpr ⟨hYL, hYsub, hp⟩) hvY) (hyF_nn _)
            linarith [hyF_nn (Finset.univ \ Y)]
          linarith
        obtain ⟨ℳ, π, hℳ_sub, _, hπ, hall_disj, hall_cov⟩ :=
          exists_laminar_partition_of_cover (hℒ_prop X hXL).2 ℱ
            (fun Y hY => (hℒ_prop Y (Finset.mem_filter.mp hY).1).1)
            (fun Y hY => (Finset.mem_filter.mp hY).2.1)
            (fun Y₁ h₁ Y₂ h₂ => hℒ_lam Y₁ (Finset.mem_filter.mp h₁).1 Y₂
              (Finset.mem_filter.mp h₂).1) hcov_X
        let ℳ_part := insert (Finset.univ \ X) ℳ
        have hM_prop : ∀ P ∈ ℳ_part, P.Nonempty ∧ P ≠ Finset.univ := by
          intro P hP
          rcases Finset.mem_insert.mp hP with rfl | hM
          · exact hXc_prop
          · have hYL := (Finset.mem_filter.mp (hℳ_sub hM)).1
            exact ⟨(hℒ_prop P hYL).1, fun h => (hℒ_prop P hYL).2 (h ▸ Finset.mem_univ r)⟩
        let 𝒯 : Finset ProperSub := Finset.univ.filter fun U => U.1 ∈ ℳ_part
        refine hpeel 𝒯 1
          ⟨⟨Finset.univ \ X, hXc_prop⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩ ?_ ?_ ?_
        · intro U hU
          have hPM : U.1 ∈ ℳ_part := (Finset.mem_filter.mp hU).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases Finset.mem_insert.mp hPM with hEq | hM
          · simpa [yF, U.2] using (hEq.symm ▸ hbX : 0 < yF U.1)
          · simpa [yF, U.2] using (Finset.mem_filter.mp (hℳ_sub hM)).2.2
        · intro v
          obtain ⟨P₀, hP₀, hvP₀⟩ := hall_cov v
          let U₀ : ProperSub := ⟨P₀, hM_prop P₀ hP₀⟩
          have hfilt : 𝒯.filter (fun U => v ∈ U.1) = {U₀} := by
            ext U; simp only [Finset.mem_filter, Finset.mem_singleton, 𝒯, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hUM, hvU⟩
              apply Subtype.ext; by_contra hne
              exact Finset.disjoint_left.mp (hall_disj U.1 hUM P₀ hP₀ hne) hvU hvP₀
            · rintro rfl; exact ⟨hP₀, hvP₀⟩
          rw [hfilt, Finset.card_singleton]
        · have hsum_g : (∑ U ∈ 𝒯, (g U.1 : ℝ)) = ((∑ P ∈ parts π, g P : ℤ) : ℝ) := by
            rw [hπ, Int.cast_sum]
            refine Finset.sum_bij (fun U _ => U.1)
              (fun U hU => (Finset.mem_filter.mp hU).2)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun P hP => ⟨⟨P, hM_prop P hP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [hsum_g, Nat.cast_one, one_mul]
          exact_mod_cast hA π

/-- Fujishige base-polyhedron real feasibility: if `g : Finset R → ℤ` is crossing supermodular
with `g ∅ = 0`, `g univ = M`, and satisfies (A) and (B), then there exists `m : R → ℝ` with
`∑_v m v = M` and `∀ U, (g U : ℝ) ≤ ∑_{v ∈ U} m v`. -/
theorem exists_real_basePolyhedron_of_crossingSupermodular [Nonempty R] {g : Finset R → ℤ} {M : ℤ}
    (hg_cs : IsCrossingSupermodular g) (hg0 : g ∅ = 0) (hgU : g Finset.univ = M)
    (hA : ∀ π : Setoid R, (∑ P ∈ parts π, g P) ≤ M)
    (hB : ∀ π : Setoid R, (∑ P ∈ parts π, g (Finset.univ \ P)) ≤ ((rank π : ℤ) - 1) * M) :
    ∃ m : R → ℝ, (∑ v : R, m v = (M : ℝ)) ∧ ∀ U : Finset R, (g U : ℝ) ≤ ∑ v ∈ U, m v := by
  classical
  let ProperSub := {U : Finset R // U.Nonempty ∧ U ≠ Finset.univ}
  let A : Matrix (ProperSub ⊕ Bool) R ℝ := Matrix.of fun row v =>
    match row with
    | .inl U => if v ∈ U.1 then (-1 : ℝ) else 0
    | .inr true => 1
    | .inr false => -1
  let b : ProperSub ⊕ Bool → ℝ := fun row =>
    match row with
    | .inl U => -(g U.1 : ℝ)
    | .inr true => (M : ℝ)
    | .inr false => -(M : ℝ)
  have hfeas_iff : ∀ m : R → ℝ,
      A *ᵥ m ≤ b ↔ (∑ v : R, m v = (M : ℝ)) ∧ ∀ U : Finset R, (g U : ℝ) ≤ ∑ v ∈ U, m v := by
    intro m
    constructor
    · intro h
      have h1 : ∑ v : R, m v ≤ (M : ℝ) := by
        simpa [A, b, mulVec, dotProduct] using h (.inr true)
      have h2 : -(∑ v : R, m v) ≤ -(M : ℝ) := by
        simpa [A, b, mulVec, dotProduct] using h (.inr false)
      have hsum : ∑ v : R, m v = (M : ℝ) := by linarith
      refine ⟨hsum, fun U => ?_⟩
      by_cases hE : U = ∅
      · rw [hE, hg0]; simp
      · by_cases hU : U = Finset.univ
        · rw [hU, hgU, hsum]
        · have hrow := h (.inl ⟨U, Finset.nonempty_iff_ne_empty.mpr hE, hU⟩)
          simp only [A, b, mulVec, dotProduct, Matrix.of_apply] at hrow
          have hlhs : (∑ v : R, (if v ∈ U then (-1 : ℝ) else 0) * m v) = -(∑ v ∈ U, m v) := by
            rw [← Finset.sum_neg_distrib]
            calc ∑ v : R, (if v ∈ U then (-1 : ℝ) else 0) * m v
                = ∑ v : R, if v ∈ U then -m v else 0 :=
                  Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
              _ = ∑ v ∈ Finset.univ.filter (fun v : R => v ∈ U), -m v :=
                (Finset.sum_filter _ _).symm
              _ = ∑ v ∈ U, -m v := by congr 1; ext v; simp
          linarith
    · rintro ⟨hsum, hU⟩ row
      cases row with
      | inl U =>
        simp only [A, b, mulVec, dotProduct, Matrix.of_apply]
        have hlhs : (∑ v : R, (if v ∈ U.1 then (-1 : ℝ) else 0) * m v) = -(∑ v ∈ U.1, m v) := by
          rw [← Finset.sum_neg_distrib]
          calc ∑ v : R, (if v ∈ U.1 then (-1 : ℝ) else 0) * m v
              = ∑ v : R, if v ∈ U.1 then -m v else 0 :=
                Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            _ = ∑ v ∈ Finset.univ.filter (fun v : R => v ∈ U.1), -m v :=
              (Finset.sum_filter _ _).symm
            _ = ∑ v ∈ U.1, -m v := by congr 1; ext v; simp
        linarith [hU U.1]
      | inr flag =>
        cases flag <;> simp [A, b, mulVec, dotProduct, hsum]
  by_contra hno
  have hno' : ¬∃ m : R → ℝ, A *ᵥ m ≤ b := fun ⟨m, hm⟩ => hno ⟨m, (hfeas_iff m).mp hm⟩
  obtain ⟨w, hw0, hwA, hwb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp hno'
  let y₀ : ProperSub → ℝ := fun U => w (.inl U)
  let c₀ : ℝ := w (.inr true) - w (.inr false)
  have hy₀_nn : ∀ U : ProperSub, 0 ≤ y₀ U := fun U => hw0 (.inl U)
  have hy₀_deg : ∀ v : R,
      (∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y₀ U) = c₀ := by
    intro v
    have hv := congrFun hwA v
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, A, Matrix.of_apply,
      Pi.zero_apply] at hv
    have hlhs : (∑ U : ProperSub, y₀ U * if v ∈ U.1 then (-1 : ℝ) else 0) =
        -(∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y₀ U) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => by split_ifs <;> ring
    dsimp only [y₀, c₀] at hlhs ⊢
    linarith
  have hy₀_gt : c₀ * (M : ℝ) < ∑ U : ProperSub, y₀ U * (g U.1 : ℝ) := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, b] at hwb
    have hlhs : ∑ U : ProperSub, w (.inl U) * -(g U.1 : ℝ) =
        -(∑ U : ProperSub, y₀ U * (g U.1 : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U _ => by dsimp only [y₀]; ring
    dsimp only [c₀]
    linarith
  have hc₀_pos : 0 < c₀ := by
    obtain ⟨r₀⟩ := ‹Nonempty R›
    have hc_nn : 0 ≤ c₀ := by
      rw [← hy₀_deg r₀]; exact Finset.sum_nonneg fun U _ => hy₀_nn U
    rcases lt_or_eq_of_le hc_nn with hlt | heq
    · exact hlt
    · exfalso
      have hy0 : ∀ U : ProperSub, y₀ U = 0 := fun U => by
        obtain ⟨v, hv⟩ := U.2.1
        have hsum0 : (∑ W ∈ Finset.univ.filter (fun W : ProperSub => v ∈ W.1), y₀ W) = 0 :=
          (hy₀_deg v).trans heq.symm
        have hle : y₀ U ≤ 0 := by
          calc y₀ U ≤ ∑ W ∈ Finset.univ.filter (fun W : ProperSub => v ∈ W.1), y₀ W :=
                Finset.single_le_sum (fun W _ => hy₀_nn W)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
            _ = 0 := hsum0
        linarith [hy₀_nn U]
      simp [hy0, ← heq] at hy₀_gt
  let C : Matrix R ProperSub ℝ := Matrix.of fun v U => if v ∈ U.1 then 1 else 0
  have hCy : ∀ y : ProperSub → ℝ, C *ᵥ y = (fun _ => (1 : ℝ)) ↔
      ∀ v : R, (∑ U ∈ Finset.univ.filter (fun U : ProperSub => v ∈ U.1), y U) = 1 := by
    intro y
    constructor
    · intro h v; simpa [C, mulVec, dotProduct, Finset.sum_filter] using congrFun h v
    · intro h; funext v; simpa [C, mulVec, dotProduct, Finset.sum_filter] using h v
  let y₁ : ProperSub → ℝ := fun U => y₀ U / c₀
  have hy₁_nn : 0 ≤ y₁ := fun U => div_nonneg (hy₀_nn U) (le_of_lt hc₀_pos)
  have hy₁_C : C *ᵥ y₁ = fun _ => (1 : ℝ) := (hCy y₁).mpr fun v => by
    rw [← Finset.sum_div, hy₀_deg v, div_self (ne_of_gt hc₀_pos)]
  have hy₁_gt : (M : ℝ) < ∑ U : ProperSub, y₁ U * (g U.1 : ℝ) := by
    have hsum : ∑ U : ProperSub, y₁ U * (g U.1 : ℝ) =
        (∑ U : ProperSub, y₀ U * (g U.1 : ℝ)) / c₀ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun U _ => by dsimp only [y₁]; ring
    rw [hsum, lt_div_iff₀ hc₀_pos]
    linarith
  have hy_le_one : ∀ y : ProperSub → ℝ, 0 ≤ y → C *ᵥ y = (fun _ => (1 : ℝ)) →
      ∀ U : ProperSub, y U ≤ 1 := by
    intro y hy0 hyC U
    obtain ⟨v, hv⟩ := U.2.1
    calc y U ≤ ∑ W ∈ Finset.univ.filter (fun W : ProperSub => v ∈ W.1), y W :=
          Finset.single_le_sum (fun W _ => hy0 W) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      _ = 1 := (hCy y).mp hyC v
  let gVec : ProperSub → ℝ := fun U => (g U.1 : ℝ)
  have hΦ_ex : ∃ y, 0 ≤ y ∧ y ᵥ* Cᵀ = (fun _ => (1 : ℝ)) :=
    ⟨y₁, hy₁_nn, by rw [vecMul_transpose]; exact hy₁_C⟩
  have hΦ_bdd : BddBelow ((· ⬝ᵥ (-gVec)) '' {y | 0 ≤ y ∧ y ᵥ* Cᵀ = fun _ => (1 : ℝ)}) := by
    refine ⟨-(∑ U : ProperSub, |gVec U|), ?_⟩
    rintro _ ⟨y, ⟨hy0, hyC⟩, rfl⟩
    rw [vecMul_transpose] at hyC
    have hub : y ⬝ᵥ gVec ≤ ∑ U : ProperSub, |gVec U| := Finset.sum_le_sum fun U _ =>
      calc y U * gVec U ≤ y U * |gVec U| := mul_le_mul_of_nonneg_left (le_abs_self _) (hy0 U)
        _ ≤ 1 * |gVec U| := mul_le_mul_of_nonneg_right (hy_le_one y hy0 hyC U) (abs_nonneg _)
        _ = |gVec U| := one_mul _
    change -(∑ U : ProperSub, |gVec U|) ≤ y ⬝ᵥ (-gVec)
    rw [dotProduct_neg]
    linarith
  obtain ⟨negVopt, ⟨yΦ, ⟨hyΦ0, hyΦC⟩, hyΦV⟩, hΦ_min⟩ :=
    Matrix.exists_isLeast_of_bddBelow Cᵀ (-gVec) (fun _ => (1 : ℝ)) hΦ_ex hΦ_bdd
  rw [vecMul_transpose] at hyΦC
  dsimp only at hyΦV
  let Vopt : ℝ := -negVopt
  have hyΦV' : yΦ ⬝ᵥ gVec = Vopt := by
    dsimp only [Vopt]; rw [← hyΦV, dotProduct_neg, neg_neg]
  have hΦ_max : ∀ y : ProperSub → ℝ, 0 ≤ y → C *ᵥ y = (fun _ => (1 : ℝ)) → y ⬝ᵥ gVec ≤ Vopt := by
    intro y hy0 hyC
    have hle : negVopt ≤ y ⬝ᵥ (-gVec) :=
      hΦ_min ⟨y, ⟨hy0, by rw [vecMul_transpose]; exact hyC⟩, rfl⟩
    rw [dotProduct_neg] at hle
    dsimp only [Vopt]; linarith
  let C₂ : Matrix (R ⊕ Unit) ProperSub ℝ := Matrix.of fun row U =>
    match row with
    | .inl v => C v U
    | .inr () => gVec U
  let rhs₂ : R ⊕ Unit → ℝ := Sum.elim (fun _ => (1 : ℝ)) (fun _ => Vopt)
  have hC₂_iff : ∀ y : ProperSub → ℝ,
      C₂ *ᵥ y = rhs₂ ↔ C *ᵥ y = (fun _ => (1 : ℝ)) ∧ y ⬝ᵥ gVec = Vopt := by
    intro y
    constructor
    · intro h
      refine ⟨funext fun v => by simpa [C₂, rhs₂, mulVec, dotProduct] using congrFun h (.inl v),
        ?_⟩
      simpa [C₂, rhs₂, mulVec, dotProduct, mul_comm] using congrFun h (.inr ())
    · rintro ⟨h1, h2⟩
      funext row
      rcases row with v | ⟨⟩
      · simpa [C₂, rhs₂, mulVec, dotProduct] using congrFun h1 v
      · simpa [C₂, rhs₂, mulVec, dotProduct, mul_comm] using h2
  let wVec : ProperSub → ℝ := fun U => ((U.1.card : ℝ) ^ 2)
  have hΨ_ex : ∃ y, 0 ≤ y ∧ y ᵥ* C₂ᵀ = rhs₂ :=
    ⟨yΦ, hyΦ0, by rw [vecMul_transpose]; exact (hC₂_iff yΦ).mpr ⟨hyΦC, hyΦV'⟩⟩
  have hΨ_bdd : BddBelow ((· ⬝ᵥ (-wVec)) '' {y | 0 ≤ y ∧ y ᵥ* C₂ᵀ = rhs₂}) := by
    refine ⟨-(∑ U : ProperSub, wVec U), ?_⟩
    rintro _ ⟨y, ⟨hy0, hyC₂⟩, rfl⟩
    rw [vecMul_transpose] at hyC₂
    have hyC := ((hC₂_iff y).mp hyC₂).1
    have hub : y ⬝ᵥ wVec ≤ ∑ U : ProperSub, wVec U := Finset.sum_le_sum fun U _ =>
      calc y U * wVec U ≤ 1 * wVec U :=
            mul_le_mul_of_nonneg_right (hy_le_one y hy0 hyC U) (sq_nonneg _)
        _ = wVec U := one_mul _
    change -(∑ U : ProperSub, wVec U) ≤ y ⬝ᵥ (-wVec)
    rw [dotProduct_neg]
    linarith
  obtain ⟨negWopt, ⟨yStar, ⟨hyS0, hySC₂⟩, hySW⟩, hΨ_min⟩ :=
    Matrix.exists_isLeast_of_bddBelow C₂ᵀ (-wVec) rhs₂ hΨ_ex hΨ_bdd
  rw [vecMul_transpose] at hySC₂
  dsimp only at hySW
  obtain ⟨hySC, hySV⟩ := (hC₂_iff yStar).mp hySC₂
  have hΨ_max : ∀ y : ProperSub → ℝ, 0 ≤ y → C₂ *ᵥ y = rhs₂ → y ⬝ᵥ wVec ≤ yStar ⬝ᵥ wVec := by
    intro y hy0 hyC₂
    have hle : negWopt ≤ y ⬝ᵥ (-wVec) :=
      hΨ_min ⟨y, ⟨hy0, by rw [vecMul_transpose]; exact hyC₂⟩, rfl⟩
    rw [← hySW, dotProduct_neg, dotProduct_neg] at hle
    linarith
  have hcf : ∀ U W : ProperSub, 0 < yStar U → 0 < yStar W → ¬IsCrossing U.1 W.1 := by
    intro U W hUpos hWpos hcr
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := isCrossing_iff.mp hcr
    have hI_prop : (U.1 ∩ W.1).Nonempty ∧ U.1 ∩ W.1 ≠ Finset.univ :=
      ⟨⟨c, hc⟩, fun h => by
        have hdI : d ∈ U.1 ∩ W.1 := h.symm ▸ Finset.mem_univ d
        exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left W.1 (Finset.mem_inter.mp hdI).1)⟩
    have hJ_prop : (U.1 ∪ W.1).Nonempty ∧ U.1 ∪ W.1 ≠ Finset.univ :=
      ⟨⟨c, Finset.mem_union_left W.1 (Finset.mem_inter.mp hc).1⟩,
        fun h => (Finset.mem_sdiff.mp hd).2 (h.symm ▸ Finset.mem_univ d)⟩
    let UI : ProperSub := ⟨U.1 ∩ W.1, hI_prop⟩
    let UJ : ProperSub := ⟨U.1 ∪ W.1, hJ_prop⟩
    have hUneW : U ≠ W := fun h => by
      subst h; exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp ha).1
    have hUneI : U ≠ UI := fun h =>
      (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp ((congrArg Subtype.val h) ▸
        (Finset.mem_sdiff.mp ha).1)).2
    have hWneI : W ≠ UI := fun h =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ((congrArg Subtype.val h) ▸
        (Finset.mem_sdiff.mp hb).1)).1
    have hUneJ : U ≠ UJ := fun h =>
      (Finset.mem_sdiff.mp hb).2 ((congrArg Subtype.val h).symm ▸
        Finset.mem_union_right U.1 (Finset.mem_sdiff.mp hb).1)
    have hWneJ : W ≠ UJ := fun h =>
      (Finset.mem_sdiff.mp ha).2 ((congrArg Subtype.val h).symm ▸
        Finset.mem_union_left W.1 (Finset.mem_sdiff.mp ha).1)
    let ε : ℝ := min (yStar U) (yStar W)
    have hε_pos : 0 < ε := lt_min hUpos hWpos
    let δ : ProperSub → ℝ := fun X =>
      (if X = UI then ε else 0) + (if X = UJ then ε else 0) -
      (if X = U then ε else 0) - (if X = W then ε else 0)
    let y' : ProperSub → ℝ := fun X => yStar X + δ X
    have hy'_nn : 0 ≤ y' := fun X => by
      change 0 ≤ y' X
      dsimp only [y', δ]
      by_cases h1 : X = U
      · rw [h1]
        simp only [hUneI, hUneJ, hUneW, ↓reduceIte]
        linarith [min_le_left (yStar U) (yStar W)]
      · by_cases h2 : X = W
        · rw [h2]
          simp only [hWneI, hWneJ, hUneW.symm, ↓reduceIte]
          linarith [min_le_right (yStar U) (yStar W)]
        · simp only [h1, h2, ↓reduceIte]
          have : 0 ≤ (if X = UI then ε else 0) := by split_ifs <;> linarith
          have : 0 ≤ (if X = UJ then ε else 0) := by split_ifs <;> linarith
          have hSX : 0 ≤ yStar X := hyS0 X
          linarith
    have hdot_δ : ∀ f : ProperSub → ℝ, y' ⬝ᵥ f = yStar ⬝ᵥ f + ε * (f UI + f UJ - f U - f W) := by
      intro f
      have hsub : y' ⬝ᵥ f - yStar ⬝ᵥ f = ∑ X : ProperSub, δ X * f X := by
        simp only [dotProduct, y', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun X _ => by ring
      have hδ : ∑ X : ProperSub, δ X * f X = ε * (f UI + f UJ - f U - f W) := by
        simp only [δ, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      linarith
    have hy'C : C *ᵥ y' = fun _ => (1 : ℝ) := (hCy y').mpr fun v => by
      have h1 : (∑ X ∈ Finset.univ.filter (fun X : ProperSub => v ∈ X.1), y' X) =
          y' ⬝ᵥ (fun X => if v ∈ X.1 then 1 else 0) := by
        simp [dotProduct, Finset.sum_filter]
      have h2 : (∑ X ∈ Finset.univ.filter (fun X : ProperSub => v ∈ X.1), yStar X) =
          yStar ⬝ᵥ (fun X => if v ∈ X.1 then 1 else 0) := by
        simp [dotProduct, Finset.sum_filter]
      rw [h1, hdot_δ, ← h2, (hCy yStar).mp hySC v]
      have hchar : (if v ∈ UI.1 then (1 : ℝ) else 0) + (if v ∈ UJ.1 then 1 else 0) -
          (if v ∈ U.1 then 1 else 0) - (if v ∈ W.1 then 1 else 0) = 0 := by
        dsimp only [UI, UJ]
        by_cases hU : v ∈ U.1 <;> by_cases hW : v ∈ W.1 <;> simp [hU, hW]
      rw [hchar, mul_zero, add_zero]
    have hy'Φ_ge : Vopt ≤ y' ⬝ᵥ gVec := by
      rw [hdot_δ, hySV]
      have hcs : (0 : ℝ) ≤ (g UI.1 : ℝ) + (g UJ.1 : ℝ) - (g U.1 : ℝ) - (g W.1 : ℝ) := by
        have := (isCrossingSupermodular_iff.mp hg_cs) U.1 W.1 hcr
        have hcast : (g U.1 : ℝ) + (g W.1 : ℝ) ≤ (g (U.1 ∩ W.1) : ℝ) + (g (U.1 ∪ W.1) : ℝ) := by
          exact_mod_cast this
        linarith
      nlinarith
    have hy'Φ_le : y' ⬝ᵥ gVec ≤ Vopt := hΦ_max y' hy'_nn hy'C
    have hy'Φ_eq : y' ⬝ᵥ gVec = Vopt := le_antisymm hy'Φ_le hy'Φ_ge
    have hy'Ψ_le : y' ⬝ᵥ wVec ≤ yStar ⬝ᵥ wVec :=
      hΨ_max y' hy'_nn ((hC₂_iff y').mpr ⟨hy'C, hy'Φ_eq⟩)
    have hw_strict : (0 : ℝ) < wVec UI + wVec UJ - wVec U - wVec W := by
      dsimp only [wVec, UI, UJ]
      have hleU : (U.1 ∩ W.1).card ≤ U.1.card := Finset.card_le_card Finset.inter_subset_left
      have hleW : (U.1 ∩ W.1).card ≤ W.1.card := Finset.card_le_card Finset.inter_subset_right
      have hU_eq : U.1.card = (U.1 ∩ W.1).card + (U.1 \ W.1).card := by
        rw [Finset.card_sdiff, Finset.inter_comm W.1 U.1]; omega
      have hW_eq : W.1.card = (U.1 ∩ W.1).card + (W.1 \ U.1).card := by
        rw [Finset.card_sdiff]; omega
      have hJ_eq := Finset.card_union_add_card_inter U.1 W.1
      have hca : (1 : ℝ) ≤ ((U.1 \ W.1).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr ⟨a, ha⟩
      have hcb : (1 : ℝ) ≤ ((W.1 \ U.1).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr ⟨b, hb⟩
      have hU_r : (U.1.card : ℝ) = ((U.1 ∩ W.1).card : ℝ) + ((U.1 \ W.1).card : ℝ) := by
        exact_mod_cast hU_eq
      have hW_r : (W.1.card : ℝ) = ((U.1 ∩ W.1).card : ℝ) + ((W.1 \ U.1).card : ℝ) := by
        exact_mod_cast hW_eq
      have hJ_r : ((U.1 ∪ W.1).card : ℝ) =
          ((U.1 ∩ W.1).card : ℝ) + ((U.1 \ W.1).card : ℝ) + ((W.1 \ U.1).card : ℝ) := by
        have hJ_nat : (U.1 ∪ W.1).card =
            (U.1 ∩ W.1).card + (U.1 \ W.1).card + (W.1 \ U.1).card := by omega
        exact_mod_cast hJ_nat
      rw [hU_r, hW_r, hJ_r]
      nlinarith
    rw [hdot_δ] at hy'Ψ_le
    nlinarith
  have hpeel := crossFree_peeling_bound hA hB yStar 1 hyS0 hcf ((hCy yStar).mp hySC)
  have hy1_le_V : y₁ ⬝ᵥ gVec ≤ Vopt := hΦ_max y₁ hy₁_nn hy₁_C
  have hS_eq : (∑ U : ProperSub, yStar U * (g U.1 : ℝ)) = Vopt := hySV
  have hy1_eq : y₁ ⬝ᵥ gVec = ∑ U : ProperSub, y₁ U * (g U.1 : ℝ) := rfl
  linarith


end Fujishige

end Papers.arxiv_0910_0281
