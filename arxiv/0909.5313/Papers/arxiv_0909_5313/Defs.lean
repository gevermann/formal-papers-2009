module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for the Remote Point Problem, Small-Bias Spaces, and Expanding Generators

This module defines the combinatorial, group-theoretic, spectral, and probabilistic objects
from Sections 2–4 of V. Arvind and S. Srinivasan, *"The Remote Point Problem, Small Bias Spaces,
and Expanding Generator Sets"* (`arXiv:0909.5313`):

* Hamming weight `wt`, left-invariance (`hammingDist_mul_left`), Hamming balls `B(r)` and `B(S, r)`,
  `r`-closeness and `r`-farness, and logarithmic subgroup dimension `δ(H) = log_{|G|} |H|` on
  `Fin n → G`.
* Pointwise stabilizers `G_{Δ}` and `b`-bounded permutation groups on a finite set `Ω`.
* Symmetric multisets in a group `H`, their Cayley multigraphs as `Cslib.RotationMap H ι`, and
  `(N, D, α)`-expander graphs matching `Cslib.RotationMap.spectralExpansion`.
* Characters `H →* Circle`, `ε`-biased distributions, and `ε`-biased spaces over finite Abelian
  groups.
-/

public section

namespace Papers.arxiv_0909_5313

open Finset
open scoped BigOperators Pointwise

/-! ### Hamming Weight and Balls in `G ^ n` -/

section Hamming

variable {G : Type*} [Group G] [DecidableEq G]

/-- The Hamming weight `wt(x) = |{i | x i ≠ 1}|` of a tuple `x : Fin n → G`. -/
def hammingWeight {n : ℕ} (x : Fin n → G) : ℕ :=
  hammingDist x (1 : Fin n → G)

/-- Hamming weight equals the number of coordinates different from `1`. -/
theorem hammingWeight_eq_card_filter {n : ℕ} (x : Fin n → G) :
    hammingWeight x = (Finset.univ.filter fun i : Fin n ↦ x i ≠ 1).card := by
  rfl

/-- Hamming weight of the identity tuple is `0`. -/
@[simp]
theorem hammingWeight_one {n : ℕ} : hammingWeight (1 : Fin n → G) = 0 := by
  exact hammingDist_self 1

/-- Hamming distance is invariant under left multiplication by a tuple. -/
theorem hammingDist_mul_left {n : ℕ} (a x y : Fin n → G) :
    hammingDist (a * x) (a * y) = hammingDist x y := by
  simp only [hammingDist, Pi.mul_apply, ne_eq, mul_right_inj]

/-- Hamming distance `Δ(x, y)` equals `wt(y⁻¹ * x)`. -/
theorem hammingDist_eq_hammingWeight_inv_mul {n : ℕ} (x y : Fin n → G) :
    hammingDist x y = hammingWeight (y⁻¹ * x) := by
  rw [hammingWeight, ← hammingDist_mul_left y (y⁻¹ * x) 1, mul_inv_cancel_left, mul_one]

/-- Hamming weight is invariant under inversion. -/
theorem hammingWeight_inv {n : ℕ} (x : Fin n → G) :
    hammingWeight x⁻¹ = hammingWeight x := by
  simp only [hammingWeight, hammingDist, Pi.inv_apply, Pi.one_apply, ne_eq, inv_eq_one]

end Hamming

/-- The Hamming ball `B(r) = {x ∈ G ^ n | wt(x) ≤ r}` of real radius `r`. -/
def hammingBall (G : Type*) [Group G] [DecidableEq G] (n : ℕ) (r : ℝ) : Set (Fin n → G) :=
  {x | (hammingWeight x : ℝ) ≤ r}

section HammingBalls

variable {G : Type*} [Group G] [DecidableEq G]

/-- Membership in `hammingBall G n r`. -/
theorem mem_hammingBall_iff {n : ℕ} {r : ℝ} {x : Fin n → G} :
    x ∈ hammingBall G n r ↔ (hammingWeight x : ℝ) ≤ r := by
  rfl

/-- The `r`-neighborhood `B(S, r) = S · B(r)` of a subset `S ⊆ G ^ n`. -/
def subsetBall {n : ℕ} (S : Set (Fin n → G)) (r : ℝ) : Set (Fin n → G) :=
  S * hammingBall G n r

/-- `x ∈ B(S, r)` if and only if some `s ∈ S` lies at Hamming distance at most `r` from `x`. -/
theorem mem_subsetBall_iff {n : ℕ} {S : Set (Fin n → G)} {r : ℝ} {x : Fin n → G} :
    x ∈ subsetBall S r ↔ ∃ s ∈ S, (hammingDist x s : ℝ) ≤ r := by
  constructor
  · rintro ⟨s, hs, y, hy, rfl⟩
    refine ⟨s, hs, ?_⟩
    rw [hammingDist_eq_hammingWeight_inv_mul, inv_mul_cancel_left]
    exact hy
  · rintro ⟨s, hs, hdist⟩
    refine ⟨s, hs, s⁻¹ * x, ?_, mul_inv_cancel_left s x⟩
    rw [mem_hammingBall_iff, ← hammingDist_eq_hammingWeight_inv_mul]
    exact hdist

/-- `x` is `r`-close to `S` if `x ∈ B(S, r)`. -/
def IsRClose {n : ℕ} (x : Fin n → G) (S : Set (Fin n → G)) (r : ℝ) : Prop :=
  x ∈ subsetBall S r

/-- `x` is `r`-far from `S` if `x ∉ B(S, r)`. -/
def IsRFar {n : ℕ} (x : Fin n → G) (S : Set (Fin n → G)) (r : ℝ) : Prop :=
  x ∉ subsetBall S r

/-- `x` is `r`-far from `S` if and only if `x ∉ subsetBall S r`. -/
theorem isRFar_iff_notMem_subsetBall {n : ℕ} {x : Fin n → G} {S : Set (Fin n → G)} {r : ℝ} :
    IsRFar x S r ↔ x ∉ subsetBall S r := by
  rfl

/-- `x` is `r`-far from `S` if and only if every `s ∈ S` has `Δ(x, s) > r`. -/
theorem isRFar_iff {n : ℕ} {x : Fin n → G} {S : Set (Fin n → G)} {r : ℝ} :
    IsRFar x S r ↔ ∀ s ∈ S, r < (hammingDist x s : ℝ) := by
  simp only [IsRFar, mem_subsetBall_iff, not_exists, not_and, not_le]

/-- Monotonicity of `subsetBall` in the subset `S`. -/
theorem subsetBall_mono_left {n : ℕ} {S T : Set (Fin n → G)} (hST : S ⊆ T) (r : ℝ) :
    subsetBall S r ⊆ subsetBall T r := fun _ hx ↦ by
  obtain ⟨s, hs, hdist⟩ := mem_subsetBall_iff.mp hx
  exact mem_subsetBall_iff.mpr ⟨s, hST hs, hdist⟩

/-- Monotonicity of `subsetBall` in the radius `r`. -/
theorem subsetBall_mono_right {n : ℕ} (S : Set (Fin n → G)) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    subsetBall S r₁ ⊆ subsetBall S r₂ := fun _ hx ↦ by
  obtain ⟨s, hs, hdist⟩ := mem_subsetBall_iff.mp hx
  exact mem_subsetBall_iff.mpr ⟨s, hs, hdist.trans hr⟩

end HammingBalls

/-! ### Subgroup Dimension and Coordinate Subgroups in `G ^ n` -/

section Dimension

variable {G : Type*} [Group G]

/-- The logarithmic dimension `δ(H) = log_{|G|} |H|` of a subgroup `H ≤ G ^ n`. -/
noncomputable def subgroupDim {n : ℕ} [Fintype G] (H : Subgroup (Fin n → G)) : ℝ :=
  Real.logb (Fintype.card G : ℝ) (Nat.card H : ℝ)

/-- Explicit formula for `subgroupDim H`. -/
theorem subgroupDim_eq {n : ℕ} [Fintype G] (H : Subgroup (Fin n → G)) :
    subgroupDim H = Real.logb (Fintype.card G : ℝ) (Nat.card H : ℝ) := by
  rfl

/-- `δ(H) ≤ k` is equivalent to `|H| ≤ |G| ^ k` when `|G| ≥ 2`. -/
theorem subgroupDim_le_iff_card_le_rpow {n : ℕ} [Fintype G] (hG : 2 ≤ Fintype.card G)
    (H : Subgroup (Fin n → G)) (k : ℝ) :
    subgroupDim H ≤ k ↔ (Nat.card H : ℝ) ≤ (Fintype.card G : ℝ) ^ k := by
  have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hHpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
  rw [subgroupDim, Real.logb_le_iff_le_rpow hG1 hHpos]

/-- Nonnegativity of `subgroupDim H` when `|G| ≥ 2`. -/
theorem subgroupDim_nonneg {n : ℕ} [Fintype G] (hG : 2 ≤ Fintype.card G)
    (H : Subgroup (Fin n → G)) : 0 ≤ subgroupDim H := by
  have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hH1 : (1 : ℝ) ≤ Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
  exact Real.logb_nonneg hG1 hH1

/-- Monotonicity of `subgroupDim` with respect to subgroup inclusion. -/
theorem subgroupDim_mono {n : ℕ} [Fintype G] (hG : 2 ≤ Fintype.card G)
    {H₁ H₂ : Subgroup (Fin n → G)} (h : H₁ ≤ H₂) :
    subgroupDim H₁ ≤ subgroupDim H₂ := by
  have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hH1 : (0 : ℝ) < Nat.card H₁ := by exact_mod_cast Nat.card_pos (α := H₁)
  have hle : Nat.card H₁ ≤ Nat.card H₂ :=
    Nat.card_le_card_of_injective (Subgroup.inclusion h) (Subgroup.inclusion_injective h)
  exact Real.logb_le_logb_of_le hG1 hH1 (by exact_mod_cast hle)

/-- `subgroupDim H ≤ n` for every subgroup `H ≤ G ^ n` when `|G| ≥ 2`. -/
theorem subgroupDim_le_length {n : ℕ} [Fintype G] (hG : 2 ≤ Fintype.card G)
    (H : Subgroup (Fin n → G)) : subgroupDim H ≤ n := by
  rw [subgroupDim_le_iff_card_le_rpow hG, Real.rpow_natCast]
  have hle : Nat.card H ≤ Fintype.card G ^ n := by
    calc Nat.card H ≤ Nat.card (Fin n → G) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = Fintype.card G ^ n := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  exact_mod_cast hle

end Dimension

/-- Coordinate-support subgroup `G ^ n(S) = {x | ∀ i ∉ S, x i = 1}` for `S : Finset (Fin n)`. -/
def coordSubgroup (G : Type*) [Group G] {n : ℕ} (S : Finset (Fin n)) :
    Subgroup (Fin n → G) where
  carrier := {x | ∀ i, i ∉ S → x i = 1}
  mul_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  one_mem' _ _ := rfl
  inv_mem' hx i hi := by simp [hx i hi]

section CoordSubgroup

variable {G : Type*} [Group G]

/-- Membership in `coordSubgroup G S`. -/
theorem mem_coordSubgroup_iff {n : ℕ} {S : Finset (Fin n)} {x : Fin n → G} :
    x ∈ coordSubgroup G S ↔ ∀ i, i ∉ S → x i = 1 := by
  rfl

/-- Every coordinate-support subgroup `G ^ n(S)` is normal in `G ^ n`. -/
theorem coordSubgroup_normal {n : ℕ} (S : Finset (Fin n)) :
    (coordSubgroup G S).Normal := by
  refine ⟨fun x hx g i hi ↦ ?_⟩
  simp [mem_coordSubgroup_iff.mp hx i hi]

/-- Cardinality of `coordSubgroup G S` equals `|G| ^ |S|`. -/
theorem card_coordSubgroup {n : ℕ} [Fintype G] (S : Finset (Fin n)) :
    Nat.card (coordSubgroup G S) = Fintype.card G ^ S.card := by
  classical
  let e : coordSubgroup G S ≃ (S → G) :=
    { toFun := fun x i ↦ x.1 i.1
      invFun := fun f ↦ ⟨fun i ↦ if h : i ∈ S then f ⟨i, h⟩ else 1,
        mem_coordSubgroup_iff.mpr fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hi⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i ∈ S
        · simp [h]
        · simp [h, mem_coordSubgroup_iff.mp hx i h]
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]

/-- Logarithmic dimension of `coordSubgroup G S` equals `|S|` when `|G| ≥ 2`. -/
theorem subgroupDim_coordSubgroup {n : ℕ} [Fintype G] (hG : 2 ≤ Fintype.card G)
    (S : Finset (Fin n)) : subgroupDim (coordSubgroup G S) = S.card := by
  have hG1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hG0 : (0 : ℝ) < Fintype.card G := by linarith
  rw [subgroupDim, card_coordSubgroup, Nat.cast_pow, ← Real.rpow_natCast,
    Real.logb_rpow hG0 hG1.ne']

end CoordSubgroup

/-! ### Permutation Groups, Pointwise Stabilizers, and `b`-Bounded Orbits -/

section PermGroups

variable {Ω : Type*}

/-- The pointwise stabilizer `G_{Δ}` of a subset `Δ ⊆ Ω` in a permutation group
`G ≤ Equiv.Perm Ω`. -/
def pointwiseStabilizer (G : Subgroup (Equiv.Perm Ω)) (Δ : Set Ω) :
    Subgroup (Equiv.Perm Ω) where
  carrier := {σ | σ ∈ G ∧ ∀ x ∈ Δ, σ x = x}
  mul_mem' hσ hτ := ⟨G.mul_mem hσ.1 hτ.1, fun x hx ↦ by simp [hτ.2 x hx, hσ.2 x hx]⟩
  one_mem' := ⟨G.one_mem, fun _ _ ↦ rfl⟩
  inv_mem' := fun {σ} hσ ↦ ⟨G.inv_mem hσ.1, fun x hx ↦ by
    have := congrArg (fun y ↦ σ⁻¹ y) (hσ.2 x hx)
    simpa using this.symm⟩

/-- Membership in `pointwiseStabilizer G Δ`. -/
theorem mem_pointwiseStabilizer_iff {G : Subgroup (Equiv.Perm Ω)} {Δ : Set Ω}
    {σ : Equiv.Perm Ω} :
    σ ∈ pointwiseStabilizer G Δ ↔ σ ∈ G ∧ ∀ x ∈ Δ, σ x = x := by
  rfl

/-- The pointwise stabilizer of `Δ` is a subgroup of `G`. -/
theorem pointwiseStabilizer_le (G : Subgroup (Equiv.Perm Ω)) (Δ : Set Ω) :
    pointwiseStabilizer G Δ ≤ G :=
  fun _ h ↦ (mem_pointwiseStabilizer_iff.mp h).1

/-- The `G`-orbit of `ω ∈ Ω` under a permutation group `G ≤ Equiv.Perm Ω`. -/
def permOrbit (G : Subgroup (Equiv.Perm Ω)) (ω : Ω) : Set Ω :=
  {y | ∃ σ ∈ G, σ ω = y}

/-- Membership characterization of `permOrbit`. -/
theorem mem_permOrbit_iff {G : Subgroup (Equiv.Perm Ω)} {ω y : Ω} :
    y ∈ permOrbit G ω ↔ ∃ σ ∈ G, σ ω = y := by
  rfl

/-- A permutation group `G ≤ Equiv.Perm Ω` is `b`-bounded if every `G`-orbit has cardinality at
most `b`. -/
def IsBoundedPermGroup (b : ℕ) (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ ω : Ω, Nat.card (permOrbit G ω) ≤ b

/-- Unfolding characterization of `IsBoundedPermGroup`. -/
theorem isBoundedPermGroup_iff {b : ℕ} {G : Subgroup (Equiv.Perm Ω)} :
    IsBoundedPermGroup b G ↔ ∀ ω : Ω, Nat.card (permOrbit G ω) ≤ b := by
  rfl

/-- Regular left-multiplication embedding of `G ^ n` into `Equiv.Perm (G × Fin n)`. -/
def regularPermHom (G : Type*) [Group G] (n : ℕ) :
    (Fin n → G) →* Equiv.Perm (G × Fin n) where
  toFun x :=
    { toFun := fun p ↦ (x p.2 * p.1, p.2)
      invFun := fun p ↦ ((x p.2)⁻¹ * p.1, p.2)
      left_inv := fun ⟨g, i⟩ ↦ by simp
      right_inv := fun ⟨g, i⟩ ↦ by simp }
  map_one' := by ext ⟨g, i⟩ <;> simp
  map_mul' x y := by ext ⟨g, i⟩ <;> simp [mul_assoc]

/-- The regular permutation action `regularPermHom G n` is injective. -/
theorem regularPermHom_injective (G : Type*) [Group G] (n : ℕ) :
    Function.Injective (regularPermHom G n) := by
  intro x y hxy
  funext i
  have := Equiv.Perm.congr_fun hxy (1, i)
  simpa [regularPermHom] using congrArg Prod.fst this

/-- Any subgroup of `G ^ n` embeds as a `|G|`-bounded permutation group on `G × Fin n`. -/
theorem isBoundedPermGroup_map_regularPermHom {G : Type*} [Group G] [Fintype G] (n : ℕ)
    (H : Subgroup (Fin n → G)) :
    IsBoundedPermGroup (Fintype.card G) (H.map (regularPermHom G n)) := by
  intro ⟨g, i⟩
  let f : G → Set.range (fun a : G ↦ (a, i)) := fun a ↦ ⟨(a, i), ⟨a, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨_, a, rfl⟩
    exact ⟨a, rfl⟩
  have hsub : permOrbit (H.map (regularPermHom G n)) (g, i) ⊆ Set.range (fun a : G ↦ (a, i)) := by
    rintro y ⟨_, ⟨h, -, rfl⟩, rfl⟩
    exact ⟨h i * g, rfl⟩
  calc Nat.card (permOrbit (H.map (regularPermHom G n)) (g, i))
      ≤ Nat.card (Set.range (fun a : G ↦ (a, i))) :=
        Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Nat.card G := Nat.card_le_card_of_surjective f hsurj
    _ = Fintype.card G := Nat.card_eq_fintype_card

end PermGroups

/-! ### Symmetric Multisets, Cayley Multigraphs, and Expander Graphs -/

section CayleyAndExpanders

/-- A symmetric multiset of elements of a group `H`, represented by a finite index type `Index`,
an element map `val : Index → H`, and an involution `inv : Index → Index` pairing each element
with its inverse (Arvind–Srinivasan, Section 3). -/
structure SymmetricMultiset (H : Type*) [Group H] where
  /-- Index type counting elements with multiplicity. -/
  Index : Type
  /-- Finiteness of the index type. -/
  [fintypeIndex : Fintype Index]
  /-- Decidable equality on indices. -/
  [decEqIndex : DecidableEq Index]
  /-- Element of `H` at each index. -/
  val : Index → H
  /-- Pairing involution on indices. -/
  inv : Index → Index
  /-- `inv` is an involution. -/
  inv_involutive : Function.Involutive inv
  /-- Paired indices carry inverse group elements. -/
  val_inv : ∀ i, val (inv i) = (val i)⁻¹

namespace SymmetricMultiset

variable {H : Type*} [Group H]

/-- Canonical `Fintype` instance on the index type of a symmetric multiset. -/
instance instFintypeIndex (S : SymmetricMultiset H) : Fintype S.Index := S.fintypeIndex

/-- Canonical `DecidableEq` instance on the index type of a symmetric multiset. -/
instance instDecidableEqIndex (S : SymmetricMultiset H) : DecidableEq S.Index := S.decEqIndex

/-- Cardinality `|S|` of a symmetric multiset, counted with multiplicity. -/
def card (S : SymmetricMultiset H) : ℕ :=
  Fintype.card S.Index

/-- `S.card` equals `Fintype.card S.Index`. -/
theorem card_eq (S : SymmetricMultiset H) : S.card = Fintype.card S.Index := by
  rfl

/-- Number of elements of `S` (counted with multiplicity) lying in a subset `A ⊆ H`. -/
noncomputable def countIn (S : SymmetricMultiset H) (A : Set H) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : S.Index ↦ S.val i ∈ A).card

/-- `S.countIn A` equals the filtered cardinality of indices landing in `A`. -/
theorem countIn_eq (S : SymmetricMultiset H) (A : Set H) [DecidablePred (· ∈ A)] :
    S.countIn A = (Finset.univ.filter fun i : S.Index ↦ S.val i ∈ A).card := by
  unfold countIn
  congr 1
  ext i
  simp

/-- The Cayley multigraph `C(H, S)` represented as a `Cslib.RotationMap H S.Index`,
identifying directed edges `(x, x · s_i)` and `(x · s_i, (x · s_i) · s_{inv i})`. -/
def cayleyGraph (S : SymmetricMultiset H) : Cslib.RotationMap H S.Index where
  rot p := (p.1 * S.val p.2, S.inv p.2)
  rot_involutive p := by
    ext1
    · change (p.1 * S.val p.2) * S.val (S.inv p.2) = p.1
      rw [S.val_inv, mul_inv_cancel_right]
    · exact S.inv_involutive p.2

/-- Neighbor along edge `i` in `C(H, S)` is right multiplication by `S.val i`. -/
@[simp]
theorem cayleyGraph_neighbor (S : SymmetricMultiset H) (x : H) (i : S.Index) :
    S.cayleyGraph.neighbor x i = x * S.val i := by
  rfl

/-- Symmetry of a multiset over an involutive group (`∀ x, x * x = 1`, e.g. `ZMod 2 ^ n`)
using the identity involution. -/
def ofSelfInverse {ι : Type} [Fintype ι] [DecidableEq ι] (val : ι → H)
    (hinv : ∀ i, (val i)⁻¹ = val i) : SymmetricMultiset H where
  Index := ι
  val := val
  inv := id
  inv_involutive := fun _ ↦ rfl
  val_inv := fun i ↦ (hinv i).symm

/-- Symmetrize any indexed family `f : ι → H` by taking the disjoint union `f ⊔ f⁻¹`. -/
def symmetrize {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → H) : SymmetricMultiset H where
  Index := ι ⊕ ι
  val := Sum.elim f (fun i ↦ (f i)⁻¹)
  inv := Sum.swap
  inv_involutive := Sum.swap_swap
  val_inv := fun i ↦ by cases i <;> simp

/-- Cardinality of `symmetrize f` is `2 * |ι|`. -/
@[simp]
theorem card_symmetrize {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → H) :
    (symmetrize f).card = 2 * Fintype.card ι := by
  change Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι
  rw [Fintype.card_sum, two_mul]

/-- Canonical index equivalence `(symmetrize f).Index ≃ ι ⊕ ι`. -/
noncomputable def symmetrizeIndexEquiv {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → H) :
    (symmetrize f).Index ≃ ι ⊕ ι :=
  Equiv.refl _

/-- Value of `symmetrize f` under `symmetrizeIndexEquiv`. -/
theorem symmetrize_val_apply {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → H)
    (i : (symmetrize f).Index) :
    (symmetrize f).val i = Sum.elim f (fun j ↦ (f j)⁻¹) (symmetrizeIndexEquiv f i) := by
  rfl

/-- Push forward a symmetric multiset along a group homomorphism. -/
def map {H' : Type*} [Group H'] (φ : H →* H') (S : SymmetricMultiset H) :
    SymmetricMultiset H' where
  Index := S.Index
  val := fun i ↦ φ (S.val i)
  inv := S.inv
  inv_involutive := S.inv_involutive
  val_inv := fun i ↦ by rw [S.val_inv, map_inv]

/-- Mapping preserves cardinality. -/
@[simp]
theorem card_map {H' : Type*} [Group H'] (φ : H →* H') (S : SymmetricMultiset H) :
    (S.map φ).card = S.card := by
  rfl

/-- Canonical index equivalence `(S.map φ).Index ≃ S.Index`. -/
noncomputable def mapIndexEquiv {H' : Type*} [Group H'] (φ : H →* H') (S : SymmetricMultiset H) :
    (S.map φ).Index ≃ S.Index :=
  Equiv.refl _

/-- Value of `S.map φ` under `mapIndexEquiv`. -/
theorem map_val_apply {H' : Type*} [Group H'] (φ : H →* H') (S : SymmetricMultiset H)
    (i : (S.map φ).Index) :
    (S.map φ).val i = φ (S.val (mapIndexEquiv φ S i)) := by
  rfl

end SymmetricMultiset

/-- A `D`-regular multigraph `G : Cslib.RotationMap V D` is an `(N, d, α)`-graph if
`|V| = N`, `|D| = d`, `0 < d`, and its normalized spectral expansion `λ(G) ≤ α`
(equivalently, the second largest absolute adjacency eigenvalue is at most `α * d`). -/
def IsExpanderGraph {V D : Type*} [Fintype V] [Fintype D]
    (G : Cslib.RotationMap V D) (N d : ℕ) (α : ℝ) : Prop :=
  Fintype.card V = N ∧ Fintype.card D = d ∧ 0 < d ∧ G.spectralExpansion ≤ α

/-- Unfolding characterization of `IsExpanderGraph`. -/
theorem isExpanderGraph_iff {V D : Type*} [Fintype V] [Fintype D]
    {G : Cslib.RotationMap V D} {N d : ℕ} {α : ℝ} :
    IsExpanderGraph G N d α ↔
      Fintype.card V = N ∧ Fintype.card D = d ∧ 0 < d ∧ G.spectralExpansion ≤ α := by
  rfl

end CayleyAndExpanders

/-! ### Characters and `ε`-Biased Spaces over Finite Abelian Groups -/

section SmallBiasAbelian

/-- A distribution `μ : PMF A` over a finite Abelian group `A` is `ε`-biased if for every
non-trivial character `χ : A →* Circle`, `‖∑ x, (μ x).toReal * (χ x : ℂ)‖ ≤ ε`. -/
def IsEpsBiasedDist {A : Type*} [CommGroup A] [Fintype A] (ε : ℝ) (μ : PMF A) : Prop :=
  ∀ χ : A →* Circle, χ ≠ 1 → ‖∑ x : A, ((μ x).toReal : ℂ) * (χ x : ℂ)‖ ≤ ε

/-- Unfolding characterization of `IsEpsBiasedDist`. -/
theorem isEpsBiasedDist_iff {A : Type*} [CommGroup A] [Fintype A] {ε : ℝ} {μ : PMF A} :
    IsEpsBiasedDist ε μ ↔
      ∀ χ : A →* Circle, χ ≠ 1 → ‖∑ x : A, ((μ x).toReal : ℂ) * (χ x : ℂ)‖ ≤ ε := by
  rfl

/-- The character bias `𝔼_{i ∈ S} χ(S.val i)` of a symmetric multiset `S` at `χ : A →* Circle`. -/
noncomputable def charExpect {A : Type*} [CommGroup A] (S : SymmetricMultiset A)
    (χ : A →* Circle) : ℂ :=
  (∑ i : S.Index, (χ (S.val i) : ℂ)) / (S.card : ℂ)

/-- Explicit formula for `charExpect S χ`. -/
theorem charExpect_eq {A : Type*} [CommGroup A] (S : SymmetricMultiset A)
    (χ : A →* Circle) :
    charExpect S χ = (∑ i : S.Index, (χ (S.val i) : ℂ)) / (S.card : ℂ) := by
  rfl

/-- A nonempty symmetric multiset `S` in an Abelian group `A` is an `ε`-biased space if
for every non-trivial character `χ : A →* Circle`, `‖𝔼_{s ∈ S} χ(s)‖ ≤ ε`. -/
def IsEpsBiasedSpace {A : Type*} [CommGroup A] (ε : ℝ) (S : SymmetricMultiset A) : Prop :=
  0 < S.card ∧ ∀ χ : A →* Circle, χ ≠ 1 → ‖charExpect S χ‖ ≤ ε

/-- Unfolding characterization of `IsEpsBiasedSpace`. -/
theorem isEpsBiasedSpace_iff {A : Type*} [CommGroup A] {ε : ℝ} {S : SymmetricMultiset A} :
    IsEpsBiasedSpace ε S ↔
      0 < S.card ∧ ∀ χ : A →* Circle, χ ≠ 1 → ‖charExpect S χ‖ ≤ ε := by
  rfl

/-- Equivalence between `IsEpsBiasedSpace` and `IsEpsBiasedDist` of the uniform distribution
over `S.Index` pushed forward along `S.val`. -/
theorem isEpsBiasedSpace_iff_dist {A : Type*} [CommGroup A] [Fintype A]
    (ε : ℝ) (S : SymmetricMultiset A) [Nonempty S.Index] :
    IsEpsBiasedSpace ε S ↔
      IsEpsBiasedDist ε ((Cslib.Probability.PMF.uniformOfFintype S.Index).map S.val) := by
  classical
  have hcard : 0 < S.card := Fintype.card_pos
  have hsum (χ : A →* Circle) :
      ∑ x : A, (((Cslib.Probability.PMF.uniformOfFintype S.Index).map S.val x).toReal : ℂ) *
          (χ x : ℂ) = charExpect S χ := by
    have hpt (x : A) :
        ((Cslib.Probability.PMF.uniformOfFintype S.Index).map S.val x).toReal =
          ((Finset.univ.filter fun i : S.Index ↦ S.val i = x).card : ℝ) / (S.card : ℝ) := by
      rw [PMF.map_apply]
      have htsum : ∑' i : S.Index,
            (if x = S.val i then Cslib.Probability.PMF.uniformOfFintype S.Index i else 0) =
          ∑ i : S.Index, (if S.val i = x then (S.card : ENNReal)⁻¹ else 0) := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : S.val i = x
        · simp [h, SymmetricMultiset.card, Cslib.Probability.PMF.uniformOfFintype_apply]
        · simp [h, Ne.symm h]
      rw [htsum, ENNReal.toReal_sum (fun i _ ↦ by split_ifs <;> simp [hcard.ne'])]
      simp only [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    simp_rw [hpt, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [charExpect, div_eq_mul_inv]
    calc ∑ x : A, ((Finset.univ.filter fun i : S.Index ↦ S.val i = x).card : ℂ) /
            (S.card : ℂ) * (χ x : ℂ)
        = (∑ x : A, ∑ i ∈ Finset.univ.filter (fun i : S.Index ↦ S.val i = x), (χ (S.val i) : ℂ)) *
            (S.card : ℂ)⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hfx : ∑ i ∈ Finset.univ.filter (fun i : S.Index ↦ S.val i = x), (χ (S.val i) : ℂ) =
              ((Finset.univ.filter fun i : S.Index ↦ S.val i = x).card : ℂ) * (χ x : ℂ) := by
            trans ∑ _i ∈ Finset.univ.filter (fun i : S.Index ↦ S.val i = x), (χ x : ℂ)
            · refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [(Finset.mem_filter.mp hi).2]
            · simp
          rw [hfx, div_eq_mul_inv]
          ring
      _ = (∑ i : S.Index, (χ (S.val i) : ℂ)) * (S.card : ℂ)⁻¹ := by
          congr 1
          exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := S.val) (f := fun i : S.Index ↦ (χ (S.val i) : ℂ))
            (fun _ _ ↦ Finset.mem_univ _)
  constructor
  · rintro ⟨-, h⟩ χ hχ
    rw [hsum]
    exact h χ hχ
  · intro h
    refine ⟨hcard, fun χ hχ ↦ ?_⟩
    rw [← hsum]
    exact h χ hχ

/-- Pushing forward an `ε`-biased space along a surjective homomorphism preserves `ε`-bias. -/
theorem IsEpsBiasedSpace.map_of_surjective {A B : Type*} [CommGroup A] [CommGroup B]
    {ε : ℝ} {S : SymmetricMultiset A} (hS : IsEpsBiasedSpace ε S)
    {φ : A →* B} (hφ : Function.Surjective φ) :
    IsEpsBiasedSpace ε (S.map φ) := by
  refine ⟨hS.1, fun χ hχ ↦ ?_⟩
  have hcomp_ne : χ.comp φ ≠ 1 := by
    intro h1
    apply hχ
    refine DFunLike.ext _ _ fun b ↦ ?_
    obtain ⟨a, rfl⟩ := hφ b
    exact DFunLike.congr_fun h1 a
  have heq : charExpect (S.map φ) χ = charExpect S (χ.comp φ) := rfl
  rw [heq]
  exact hS.2 (χ.comp φ) hcomp_ne

/-- Symmetrizing a family `f : ι → A` preserves `ε`-bias: the character expectation becomes the
real part of the original expectation. -/
theorem isEpsBiasedSpace_symmetrize {A : Type*} [CommGroup A]
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ε : ℝ} (f : ι → A)
    (hf : ∀ χ : A →* Circle, χ ≠ 1 → ‖(∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ)‖ ≤ ε) :
    IsEpsBiasedSpace ε (SymmetricMultiset.symmetrize f) := by
  refine ⟨by simp [Fintype.card_pos], fun χ hχ ↦ ?_⟩
  have hsum : charExpect (SymmetricMultiset.symmetrize f) χ =
      (((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ)) +
        starRingEnd ℂ ((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ))) / 2 := by
    rw [charExpect, SymmetricMultiset.card_symmetrize]
    change (∑ i : ι ⊕ ι, (χ (Sum.elim f (fun j ↦ (f j)⁻¹) i) : ℂ)) /
        ((2 * Fintype.card ι : ℕ) : ℂ) = _
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, map_inv, Circle.coe_inv_eq_conj, map_div₀, map_sum,
      Complex.conj_natCast, Nat.cast_mul, Nat.cast_ofNat]
    have hcardC : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hcardC]
  rw [hsum]
  calc ‖((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ) +
          starRingEnd ℂ ((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ))) / 2‖
      = ‖((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ)) +
          starRingEnd ℂ ((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ))‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖(∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ)‖ +
          ‖starRingEnd ℂ ((∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ))‖) / 2 := by
        gcongr
        exact norm_add_le _ _
    _ = ‖(∑ i : ι, (χ (f i) : ℂ)) / (Fintype.card ι : ℂ)‖ := by
        rw [Complex.norm_conj]
        ring
    _ ≤ ε := hf χ hχ

end SmallBiasAbelian

end Papers.arxiv_0909_5313
