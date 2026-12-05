module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.RepresentationTheory.Quiver.Zigzag.Center
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Linear-Quiver Zigzag Algebra: Generators, Relations, and Anti-Involution

Foundational setup for Section 3, Example 1 of Yanbo Li, *Centers of symmetric cellular algebras*
(`arXiv:0911.4576v1`, `main.tex` lines 494–510):

* Non-isolation of the path graph `SimpleGraph.pathGraph n` for $n \ge 2$ (`pathGraph_noIsolated`).
* Forward and backward darts (`pathFwdDart`, `pathBwdDart`), vertex idempotents
  (`pathIdempotent`), arrows (`pathFwdArrow`, `pathBwdArrow`), and volume classes (`pathVolume`) in
  `TauCeti.nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n)`.
* Quiver relations (1)–(3): vanishing of paths of length $\ge 3$ (`path_length_three_eq_zero`),
  $\alpha_i' \alpha_i = \alpha_{i+1} \alpha_{i+1}'$ (`pathBwdArrow_mul_pathFwdArrow_eq_next`), and
  $\alpha_i \alpha_j = \alpha_j' \alpha_i' = 0$ (`pathFwdArrow_mul_pathFwdArrow`,
  `pathBwdArrow_mul_pathBwdArrow`).
* Canonical anti-involution (`zigzagAntiInvolution`) reversing arrows and fixing vertex
  idempotents and volume classes.

## Main declarations

* `Papers.«arxiv-0911.4576».pathGraph_noIsolated`: every vertex of `SimpleGraph.pathGraph n` has
  a neighbor when $2 \le n$.
* `Papers.«arxiv-0911.4576».pathFwdDart`, `Papers.«arxiv-0911.4576».pathBwdDart`: forward and
  backward darts of `SimpleGraph.pathGraph n`.
* `Papers.«arxiv-0911.4576».pathIdempotent`, `Papers.«arxiv-0911.4576».pathFwdArrow`,
  `Papers.«arxiv-0911.4576».pathBwdArrow`, `Papers.«arxiv-0911.4576».pathVolume`: generators of
  the linear-quiver zigzag algebra.
* `Papers.«arxiv-0911.4576».zigzagAntiInvolution`,
  `Papers.«arxiv-0911.4576».unop_zigzagAntiInvolution_zigzagBasis`: canonical $K$-algebra
  anti-involution on `nonisolatedZigzagQuotient K G`.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 3, Example 1 quiver and relations (1)–(3) (lines 494–510): `pathFwdDart`,
    `pathBwdDart`, `pathIdempotent`, `pathFwdArrow`, `pathBwdArrow`, `pathVolume`,
    `pathFwdArrow_mul_pathBwdArrow`, `pathBwdArrow_mul_pathFwdArrow_eq_next`,
    `pathFwdArrow_mul_pathFwdArrow`, `pathBwdArrow_mul_pathBwdArrow`, `path_length_three_eq_zero`.
-/

public section

namespace Papers.arxiv_0911_4576

open TauCeti

/-! ### 1. Linear-Quiver Darts, Generators, and Relations (1)–(3) -/

/-- Every vertex of `SimpleGraph.pathGraph n` has an adjacent vertex when $2 \le n$. -/
theorem pathGraph_noIsolated {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∃ j : Fin n, (SimpleGraph.pathGraph n).Adj i j := by
  by_cases hi : i.1 + 1 < n
  · refine ⟨⟨i.1 + 1, hi⟩, ?_⟩
    rw [SimpleGraph.pathGraph_adj]
    left; rfl
  · refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    rw [SimpleGraph.pathGraph_adj]
    right; dsimp; omega

/-- Forward dart of `SimpleGraph.pathGraph n` corresponding to $\alpha_i : i \to i+1$ in the
paper's left-to-right convention (hence tail $i+1$, head $i$ in Tau Ceti's later-factor-first
multiplication). -/
def pathFwdDart (n : ℕ) (i : Fin (n - 1)) : (SimpleGraph.pathGraph n).Dart where
  toProd := (⟨i.1 + 1, by have := i.isLt; omega⟩, ⟨i.1, by have := i.isLt; omega⟩)
  adj := by
    rw [SimpleGraph.pathGraph_adj]
    right; rfl

/-- Backward dart of `SimpleGraph.pathGraph n` corresponding to $\alpha_i' : i+1 \to i$ in the
paper's convention. -/
def pathBwdDart (n : ℕ) (i : Fin (n - 1)) : (SimpleGraph.pathGraph n).Dart :=
  (pathFwdDart n i).symm

@[simp]
theorem pathFwdDart_fst {n : ℕ} (i : Fin (n - 1)) :
    (pathFwdDart n i).fst = ⟨i.1 + 1, by have := i.isLt; omega⟩ := (rfl)

@[simp]
theorem pathFwdDart_snd {n : ℕ} (i : Fin (n - 1)) :
    (pathFwdDart n i).snd = ⟨i.1, by have := i.isLt; omega⟩ := (rfl)

@[simp]
theorem pathBwdDart_fst {n : ℕ} (i : Fin (n - 1)) :
    (pathBwdDart n i).fst = ⟨i.1, by have := i.isLt; omega⟩ := (rfl)

@[simp]
theorem pathBwdDart_snd {n : ℕ} (i : Fin (n - 1)) :
    (pathBwdDart n i).snd = ⟨i.1 + 1, by have := i.isLt; omega⟩ := (rfl)

@[simp]
theorem pathFwdDart_symm {n : ℕ} (i : Fin (n - 1)) :
    (pathFwdDart n i).symm = pathBwdDart n i := (rfl)

@[simp]
theorem pathBwdDart_symm {n : ℕ} (i : Fin (n - 1)) :
    (pathBwdDart n i).symm = pathFwdDart n i := (rfl)

private lemma pathFwdDart_symm_ne_fwd {n : ℕ} (i j : Fin (n - 1)) :
    (pathFwdDart n i).symm ≠ pathFwdDart n j := by
  intro h
  have h1 := congrArg (fun d : (SimpleGraph.pathGraph n).Dart ↦ d.fst.1 < d.snd.1) h
  rw [pathFwdDart_symm, pathBwdDart_fst, pathBwdDart_snd, pathFwdDart_fst, pathFwdDart_snd,
    eq_iff_iff] at h1
  dsimp at h1
  omega

private lemma pathBwdDart_symm_ne_bwd {n : ℕ} (i j : Fin (n - 1)) :
    (pathBwdDart n i).symm ≠ pathBwdDart n j := by
  intro h
  have h1 := congrArg (fun d : (SimpleGraph.pathGraph n).Dart ↦ d.fst.1 < d.snd.1) h
  rw [pathBwdDart_symm, pathFwdDart_fst, pathFwdDart_snd, pathBwdDart_fst, pathBwdDart_snd,
    eq_iff_iff] at h1
  dsimp at h1
  omega

/-- Vertex idempotent $e_k$ in the zigzag algebra of `SimpleGraph.pathGraph n`. -/
noncomputable def pathIdempotent (K : Type*) [CommRing K] (n : ℕ) (k : Fin n) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  zigzagMk K (SimpleGraph.pathGraph n)
    (PathAlgebra.vertexIdempotent K (DoubledQuiver.vertex (SimpleGraph.pathGraph n) k))

theorem pathIdempotent_def (K : Type*) [CommRing K] (n : ℕ) (k : Fin n) :
    pathIdempotent K n k =
      zigzagMk K (SimpleGraph.pathGraph n)
        (PathAlgebra.vertexIdempotent K
          (DoubledQuiver.vertex (SimpleGraph.pathGraph n) k)) := (rfl)

/-- Forward arrow $\alpha_i$ in the linear-quiver zigzag algebra. -/
noncomputable def pathFwdArrow (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  zigzagMk K (SimpleGraph.pathGraph n)
    (PathAlgebra.ofArrow
      (DoubledQuiver.arrow (SimpleGraph.pathGraph n) (pathFwdDart n i).adj))

theorem pathFwdArrow_def (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) :
    pathFwdArrow K i = zigzagMk K (SimpleGraph.pathGraph n)
      (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n)
        (pathFwdDart n i).adj)) := (rfl)

/-- Backward arrow $\alpha_i'$ in the linear-quiver zigzag algebra. -/
noncomputable def pathBwdArrow (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  zigzagMk K (SimpleGraph.pathGraph n)
    (PathAlgebra.ofArrow
      (DoubledQuiver.arrow (SimpleGraph.pathGraph n) (pathBwdDart n i).adj))

theorem pathBwdArrow_def (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) :
    pathBwdArrow K i = zigzagMk K (SimpleGraph.pathGraph n)
      (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n)
        (pathBwdDart n i).adj)) := (rfl)

/-- Volume class at vertex $k \in \mathrm{Fin}\, n$ in the zigzag algebra of
`SimpleGraph.pathGraph n`. -/
noncomputable def pathVolume (K : Type*) [CommRing K] (n : ℕ) (k : Fin n) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  zigzagVolume K (SimpleGraph.pathGraph n) k

theorem pathVolume_def (K : Type*) [CommRing K] (n : ℕ) (k : Fin n) :
    pathVolume K n k = zigzagVolume K (SimpleGraph.pathGraph n) k := (rfl)

@[simp]
theorem pathFwdArrow_mul_pathBwdArrow (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) :
    pathFwdArrow K i * pathBwdArrow K i =
      pathVolume K n ⟨i.1, by have := i.isLt; omega⟩ := by
  rw [pathFwdArrow_def, pathBwdArrow_def, pathVolume_def]
  exact zigzagMk_ofArrow_mul_ofArrow_symm K (SimpleGraph.pathGraph n) (pathFwdDart n i)

@[simp]
theorem pathBwdArrow_mul_pathFwdArrow (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) :
    pathBwdArrow K i * pathFwdArrow K i =
      pathVolume K n ⟨i.1 + 1, by have := i.isLt; omega⟩ := by
  rw [pathBwdArrow_def, pathFwdArrow_def, pathVolume_def]
  exact zigzagMk_ofArrow_mul_ofArrow_symm K (SimpleGraph.pathGraph n) (pathBwdDart n i)

/-- Relation (2) of Example 1: $\alpha_i' \alpha_i = \alpha_{i+1} \alpha_{i+1}'$. -/
theorem pathBwdArrow_mul_pathFwdArrow_eq_next (K : Type*) [CommRing K] {n : ℕ} {i : ℕ}
    (hi : i + 1 < n - 1) :
    pathBwdArrow K (⟨i, by omega⟩ : Fin (n - 1)) * pathFwdArrow K ⟨i, by omega⟩ =
      pathFwdArrow K (⟨i + 1, hi⟩ : Fin (n - 1)) * pathBwdArrow K ⟨i + 1, hi⟩ := by
  rw [pathBwdArrow_mul_pathFwdArrow, pathFwdArrow_mul_pathBwdArrow]

/-- Relation (3a) of Example 1: $\alpha_i \alpha_j = 0$ for all $i, j$. -/
@[simp]
theorem pathFwdArrow_mul_pathFwdArrow (K : Type*) [CommRing K] {n : ℕ} (i j : Fin (n - 1)) :
    pathFwdArrow K i * pathFwdArrow K j = 0 := by
  rw [pathFwdArrow_def, pathFwdArrow_def]
  exact zigzagMk_ofArrow_mul_ofArrow_of_ne K (SimpleGraph.pathGraph n)
    (pathFwdDart_symm_ne_fwd i j).symm

/-- Relation (3b) of Example 1: $\alpha_j' \alpha_i' = 0$ for all $i, j$. -/
@[simp]
theorem pathBwdArrow_mul_pathBwdArrow (K : Type*) [CommRing K] {n : ℕ} (i j : Fin (n - 1)) :
    pathBwdArrow K i * pathBwdArrow K j = 0 := by
  rw [pathBwdArrow_def, pathBwdArrow_def]
  exact zigzagMk_ofArrow_mul_ofArrow_of_ne K (SimpleGraph.pathGraph n)
    (pathBwdDart_symm_ne_bwd i j).symm

/-- Relation (1) of Example 1: all paths of length $\ge 3$ vanish in the zigzag quotient. -/
theorem path_length_three_eq_zero (K : Type*) [CommRing K] (n : ℕ)
    (x y : Quiver.TotalPath (DoubledQuiver (SimpleGraph.pathGraph n)))
    (h : 3 ≤ x.2.2.length + y.2.2.length) :
    zigzagMk K (SimpleGraph.pathGraph n)
      (PathAlgebra.ofPath x * PathAlgebra.ofPath y) = 0 :=
  zigzagMk_ofPath_mul_ofPath_eq_zero_of_three_le K (SimpleGraph.pathGraph n) x y h

/-! ### 2. Canonical Anti-Involution on Nonisolated Zigzag Algebras -/

private def zigzagAntiIndex {V : Type*} (G : SimpleGraph V) :
    ZigzagBasisIndex G → ZigzagBasisIndex G
  | .inl i => .inl i
  | .inr (.inl d) => .inr (.inl d.symm)
  | .inr (.inr i) => .inr (.inr i)

@[simp]
private lemma zigzagAntiIndex_inl {V : Type*} (G : SimpleGraph V) (i : V) :
    zigzagAntiIndex G (.inl i) = .inl i := rfl

@[simp]
private lemma zigzagAntiIndex_inr_inl {V : Type*} (G : SimpleGraph V) (d : G.Dart) :
    zigzagAntiIndex G (.inr (.inl d)) = .inr (.inl d.symm) := rfl

@[simp]
private lemma zigzagAntiIndex_inr_inr {V : Type*} (G : SimpleGraph V) (i : V) :
    zigzagAntiIndex G (.inr (.inr i)) = .inr (.inr i) := rfl

@[simp]
private lemma zigzagAntiIndex_involutive {V : Type*} (G : SimpleGraph V)
    (b : ZigzagBasisIndex G) : zigzagAntiIndex G (zigzagAntiIndex G b) = b := by
  rcases b with i | d | i
  · rfl
  · simp [zigzagAntiIndex_inr_inl]
  · rfl

private lemma zigzagAntiIndex_mul {V : Type*} (G : SimpleGraph V)
    (b c : ZigzagBasisIndex G) :
    (zigzagBasisMul G b c).map (zigzagAntiIndex G) =
      zigzagBasisMul G (zigzagAntiIndex G c) (zigzagAntiIndex G b) := by
  classical
  rcases b with i | d | i <;> rcases c with j | e | j <;>
    simp only [zigzagAntiIndex_inl, zigzagAntiIndex_inr_inl, zigzagAntiIndex_inr_inr,
      zigzagBasisMul_vertex_vertex, zigzagBasisMul_vertex_dart, zigzagBasisMul_vertex_volume,
      zigzagBasisMul_dart_vertex, zigzagBasisMul_dart_dart, zigzagBasisMul_dart_volume,
      zigzagBasisMul_volume_vertex, zigzagBasisMul_volume_dart, zigzagBasisMul_volume_volume]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp [SimpleGraph.Dart.symm]; rfl
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp [SimpleGraph.Dart.symm]; rfl
  · by_cases hed : e = d.symm
    · subst hed; simp
    · have hde : d.symm ≠ e := fun h ↦ hed h.symm
      simp [hed, hde]
  · rfl
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · rfl
  · rfl

private noncomputable def zigzagAntiLin (K : Type*) [CommRing K] {V : Type*} (G : SimpleGraph V)
    [Finite V] (hns : ∀ i : V, ∃ j, G.Adj i j) :
    nonisolatedZigzagQuotient K G →ₗ[K] nonisolatedZigzagQuotient K G :=
  (zigzagBasis K G hns).constr K fun b ↦ zigzagBasis K G hns (zigzagAntiIndex G b)

private lemma zigzagAntiLin_basis (K : Type*) [CommRing K] {V : Type*} (G : SimpleGraph V)
    [Finite V] (hns : ∀ i : V, ∃ j, G.Adj i j) (b : ZigzagBasisIndex G) :
    zigzagAntiLin K G hns (zigzagBasis K G hns b) =
      zigzagBasis K G hns (zigzagAntiIndex G b) :=
  (zigzagBasis K G hns).constr_basis K _ b

private lemma zigzagAntiLin_comp_self (K : Type*) [CommRing K] {V : Type*} (G : SimpleGraph V)
    [Finite V] (hns : ∀ i : V, ∃ j, G.Adj i j) (x : nonisolatedZigzagQuotient K G) :
    zigzagAntiLin K G hns (zigzagAntiLin K G hns x) = x := by
  let f := zigzagAntiLin K G hns
  have hcomp : f.comp f = LinearMap.id :=
    (zigzagBasis K G hns).ext fun b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, f]
      rw [zigzagAntiLin_basis, zigzagAntiLin_basis, zigzagAntiIndex_involutive]
  exact LinearMap.congr_fun hcomp x

private lemma zigzagAntiLin_one (K : Type*) [CommRing K] {V : Type*} (G : SimpleGraph V)
    [Finite V] (hns : ∀ i : V, ∃ j, G.Adj i j) :
    zigzagAntiLin K G hns 1 = 1 := by
  have := Fintype.ofFinite V
  have hone : (1 : nonisolatedZigzagQuotient K G) =
      ∑ i : V, zigzagBasis K G hns (.inl i) := by
    rw [← map_one (zigzagMk K G), PathAlgebra.one_def, map_sum]
    refine (Fintype.sum_equiv (DoubledQuiver.vertexEquiv G)
      (fun i : V ↦ zigzagBasis K G hns (.inl i))
      (fun v ↦ zigzagMk K G (PathAlgebra.vertexIdempotent K v)) fun i ↦ ?_).symm
    rw [zigzagBasis_apply, zigzagBasisFun_inl, DoubledQuiver.vertexEquiv_apply]
  rw [hone, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [zigzagAntiLin_basis, zigzagAntiIndex_inl]

private lemma zigzagAntiLin_mul (K : Type*) [CommRing K] {V : Type*} (G : SimpleGraph V)
    [Finite V] (hns : ∀ i : V, ∃ j, G.Adj i j) (x y : nonisolatedZigzagQuotient K G) :
    zigzagAntiLin K G hns (x * y) = zigzagAntiLin K G hns y * zigzagAntiLin K G hns x := by
  let f := zigzagAntiLin K G hns
  have h1 : ∀ b : ZigzagBasisIndex G, ∀ z : nonisolatedZigzagQuotient K G,
      f (zigzagBasis K G hns b * z) = f z * f (zigzagBasis K G hns b) := by
    intro b
    let L1 : nonisolatedZigzagQuotient K G →ₗ[K] nonisolatedZigzagQuotient K G :=
      f.comp (LinearMap.mul K (nonisolatedZigzagQuotient K G) (zigzagBasis K G hns b))
    let L2 : nonisolatedZigzagQuotient K G →ₗ[K] nonisolatedZigzagQuotient K G :=
      ((LinearMap.mul K (nonisolatedZigzagQuotient K G)).flip
        (f (zigzagBasis K G hns b))).comp f
    have hL : L1 = L2 := (zigzagBasis K G hns).ext fun c ↦ by
      simp only [L1, L2, LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.flip_apply]
      dsimp only [f]
      rw [zigzagBasis_mul, zigzagAntiLin_basis, zigzagAntiLin_basis, zigzagBasis_mul]
      have hcb := zigzagAntiIndex_mul G b c
      cases hbc : zigzagBasisMul G b c with
      | none =>
        rw [hbc] at hcb
        simp [← hcb]
      | some d =>
        rw [hbc] at hcb
        simp only [← hcb, Option.map_some, Option.elim]
        exact zigzagAntiLin_basis K G hns d
    exact fun z ↦ LinearMap.congr_fun hL z
  let R1 : nonisolatedZigzagQuotient K G →ₗ[K] nonisolatedZigzagQuotient K G :=
    f.comp ((LinearMap.mul K (nonisolatedZigzagQuotient K G)).flip y)
  let R2 : nonisolatedZigzagQuotient K G →ₗ[K] nonisolatedZigzagQuotient K G :=
    (LinearMap.mul K (nonisolatedZigzagQuotient K G) (f y)).comp f
  have hR : R1 = R2 := (zigzagBasis K G hns).ext fun b ↦ by
    simp only [R1, R2, LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply']
    exact h1 b y
  exact LinearMap.congr_fun hR x

/-- Canonical $K$-algebra anti-involution on `nonisolatedZigzagQuotient K G` reversing every
dart and fixing vertex idempotents and volume classes. -/
noncomputable def zigzagAntiInvolution (K : Type*) [CommRing K] {V : Type*}
    (G : SimpleGraph V) [Fintype V] (hns : ∀ i : V, ∃ j, G.Adj i j) :
    nonisolatedZigzagQuotient K G ≃ₐ[K] (nonisolatedZigzagQuotient K G)ᵐᵒᵖ where
  toFun x := MulOpposite.op (zigzagAntiLin K G hns x)
  invFun y := zigzagAntiLin K G hns y.unop
  left_inv x := zigzagAntiLin_comp_self K G hns x
  right_inv y := by
    change MulOpposite.op (zigzagAntiLin K G hns (zigzagAntiLin K G hns y.unop)) = y
    rw [zigzagAntiLin_comp_self, MulOpposite.op_unop]
  map_mul' x y := by
    simp only [zigzagAntiLin_mul, MulOpposite.op_mul]
  map_add' x y := by
    simp only [map_add, MulOpposite.op_add]
  commutes' r := by
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, zigzagAntiLin_one,
      MulOpposite.op_smul, MulOpposite.op_one]

/-- Action of `zigzagAntiInvolution` on the zigzag basis elements. -/
theorem unop_zigzagAntiInvolution_zigzagBasis (K : Type*) [CommRing K] {V : Type*}
    (G : SimpleGraph V) [Fintype V] (hns : ∀ i : V, ∃ j, G.Adj i j)
    (b : ZigzagBasisIndex G) :
    (zigzagAntiInvolution K G hns (zigzagBasis K G hns b)).unop =
      zigzagBasis K G hns
        (Sum.elim .inl (Sum.elim (fun d ↦ .inr (.inl d.symm)) (fun i ↦ .inr (.inr i))) b) := by
  change zigzagAntiLin K G hns (zigzagBasis K G hns b) = _
  rw [zigzagAntiLin_basis]
  rcases b with i | d | i <;> rfl

end Papers.arxiv_0911_4576
