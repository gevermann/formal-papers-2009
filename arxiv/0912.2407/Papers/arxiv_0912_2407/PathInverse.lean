module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhafer Malouche, Bala Rajaratnam, "Gaussian
   Covariance faithful Markov Trees", arXiv:0912.2407v1, https://arxiv.org/abs/0912.2407. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Path Expansion of Matrix Inverses and Connected Components of Covariance/Concentration Graphs

Matrix support graphs, path weights, principal submatrices omitting a vertex set, the Jones–West
path-sum expansion of the adjugate and inverse of a symmetric matrix (Theorem 4),
connected-component equivalence and tree-to-complete duality between covariance and concentration
graphs (Lemma 5), and the even-cycle completeness criterion (first unnumbered Remark, Section 4).

## Main declarations

- `Papers.arxiv_0912_2407.supportGraph`, `Papers.arxiv_0912_2407.pathWeight`,
  `Papers.arxiv_0912_2407.omitSubmatrix`, `Papers.arxiv_0912_2407.pathFinset`
- `Papers.arxiv_0912_2407.adjugate_apply_eq_sum_path`,
  `Papers.arxiv_0912_2407.inv_apply_eq_sum_path`
- `Papers.arxiv_0912_2407.inv_apply_eq_zero_of_blockDiag`,
  `Papers.arxiv_0912_2407.reachable_supportGraph_inv_iff`,
  `Papers.arxiv_0912_2407.adj_supportGraph_inv_of_isTree_connectedComponent`,
  `Papers.arxiv_0912_2407.adj_supportGraph_of_isTree_connectedComponent`
- `Papers.arxiv_0912_2407.even_cycle_supportGraph_inv_eq_top`

## Source correspondence

`main.tex` (`arXiv:0912.2407v1`, 2009-12-14), Section 4:
- Theorem 4 (`main.tex:313-335`): `adjugate_apply_eq_sum_path`, `inv_apply_eq_sum_path` (with
  corrected sign exponent `(-1) ^ p.1.length` in place of the source's `(-1)^{|p|+1}`; see
  `Papers/arxiv_0912_2407/README.md` `## Formalization Notes`).
- Lemma 5 (`main.tex:342-383`): `reachable_supportGraph_inv_iff`,
  `adj_supportGraph_inv_of_isTree_connectedComponent`,
  `adj_supportGraph_of_isTree_connectedComponent`.
- First unnumbered Remark (`main.tex:385-389`): `even_cycle_supportGraph_inv_eq_top`.

## Formalization notes

In Theorem 4 (`main.tex:319, 321`) and Eq. (11) (`main.tex:373`), the sign exponent is written
`(-1)^{|p|+1}` where `|p|` is the edge length of `p`; the exact cofactor sign is `(-1)^{|p|}`
(`(-1) ^ p.1.length`). See `Papers/arxiv_0912_2407/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_0912_2407

open SimpleGraph Matrix Equiv Equiv.Perm
open scoped BigOperators

section Definitions

variable {V R : Type*}

/-- The undirected support graph of a matrix `M : Matrix V V R`, having an edge between distinct
vertices `u` and `v` whenever both `M u v ≠ 0` and `M v u ≠ 0` (which for symmetric `M` reduces to
`u ≠ v ∧ M u v ≠ 0`). -/
def supportGraph [Zero R] (M : Matrix V V R) : SimpleGraph V where
  Adj u v := u ≠ v ∧ M u v ≠ 0 ∧ M v u ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional equality for `supportGraph`. -/
lemma supportGraph_def [Zero R] (M : Matrix V V R) :
    supportGraph M =
      { Adj := fun u v ↦ u ≠ v ∧ M u v ≠ 0 ∧ M v u ≠ 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization of `supportGraph M`. -/
@[simp, grind =]
lemma supportGraph_adj [Zero R] {M : Matrix V V R} {u v : V} :
    (supportGraph M).Adj u v ↔ u ≠ v ∧ M u v ≠ 0 ∧ M v u ≠ 0 := Iff.rfl

/-- Adjacency characterization of `supportGraph M` for a symmetric matrix `M`. -/
lemma supportGraph_adj_of_isSymm [Zero R] {M : Matrix V V R} (hM : M.IsSymm) {u v : V} :
    (supportGraph M).Adj u v ↔ u ≠ v ∧ M u v ≠ 0 := by
  simp only [supportGraph_adj, hM.apply v u, and_self]

/-- The product of matrix entries `∏_{i=0}^{n-1} M u_i u_{i+1}` along a walk `p = (u_0, ..., u_n)`
(equal to `1` for the empty walk `nil`). -/
def pathWeight [Zero R] [Mul R] [One R] (M : Matrix V V R) {u v : V} :
    (supportGraph M).Walk u v → R
  | .nil => 1
  | .cons (u := a) (v := b) _ q => M a b * pathWeight M q

/-- `pathWeight` on the trivial walk `nil` equals `1`. -/
@[simp, grind =]
lemma pathWeight_nil [Zero R] [Mul R] [One R] (M : Matrix V V R) (u : V) :
    pathWeight M (.nil : (supportGraph M).Walk u u) = 1 := rfl

/-- `pathWeight` on `Walk.cons`. -/
@[simp, grind =]
lemma pathWeight_cons [Zero R] [Mul R] [One R] (M : Matrix V V R) {a b c : V}
    (hadj : (supportGraph M).Adj a b) (q : (supportGraph M).Walk b c) :
    pathWeight M (.cons hadj q) = M a b * pathWeight M q := rfl

/-- Along any walk in `supportGraph M` over a domain, `pathWeight M p ≠ 0`. -/
theorem pathWeight_ne_zero [Ring R] [NoZeroDivisors R] [Nontrivial R] (M : Matrix V V R)
    {u v : V} (p : (supportGraph M).Walk u v) : pathWeight M p ≠ 0 := by
  induction p with
  | nil => exact one_ne_zero
  | cons hadj q ih => exact mul_ne_zero hadj.2.1 ih

/-- Strict positivity of `pathWeight M p` when all off-diagonal edge entries of `M` are strictly
positive. -/
theorem pathWeight_pos [Ring R] [PartialOrder R] [IsStrictOrderedRing R] (M : Matrix V V R)
    (hpos : ∀ ⦃a b : V⦄, (supportGraph M).Adj a b → 0 < M a b)
    {u v : V} (p : (supportGraph M).Walk u v) : 0 < pathWeight M p := by
  induction p with
  | nil => exact zero_lt_one
  | cons hadj q ih => exact mul_pos (hpos hadj) ih

/-- The principal submatrix `M \ S` obtained by restricting `M : Matrix V V R` to the complement
`{x : V // x ∉ S}` of a finset `S : Finset V`. -/
def omitSubmatrix (M : Matrix V V R) (S : Finset V) :
    Matrix {x : V // x ∉ S} {x : V // x ∉ S} R :=
  M.submatrix Subtype.val Subtype.val

/-- Definitional equality for `omitSubmatrix`. -/
lemma omitSubmatrix_def (M : Matrix V V R) (S : Finset V) :
    omitSubmatrix M S = M.submatrix Subtype.val Subtype.val := rfl

/-- Entry evaluation of `omitSubmatrix M S`. -/
@[simp, grind =]
lemma omitSubmatrix_apply (M : Matrix V V R) (S : Finset V)
    (i j : {x : V // x ∉ S}) :
    omitSubmatrix M S i j = M i.1 j.1 := rfl

/-- The finite set of all simple paths between `u` and `v` in a simple graph `G` on a finite
vertex type `V`. -/
noncomputable def pathFinset [Fintype V] (G : SimpleGraph V) (u v : V) : Finset (G.Path u v) := by
  classical
  exact Finset.univ

/-- Every simple path `p : G.Path u v` belongs to `pathFinset G u v`. -/
@[simp]
lemma mem_pathFinset [Fintype V] (G : SimpleGraph V) (u v : V) (p : G.Path u v) :
    p ∈ pathFinset G u v := by
  classical
  exact Finset.mem_univ p

end Definitions

section PathExpansion

variable {V R : Type*} [DecidableEq V] [CommRing R]

private lemma sign_formPerm_support [Fintype V] {G : SimpleGraph V} {u v : V} (p : G.Path u v) :
    (Equiv.Perm.sign p.1.support.formPerm : R) = (-1 : R) ^ p.1.length := by
  by_cases huv : u = v
  · subst huv
    have hnil : p.1 = .nil := by
      rcases p with ⟨w, hw⟩
      cases w with
      | nil => rfl
      | cons _ q =>
        exfalso
        have hnodup := hw.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 q.end_mem_support
    simp [hnil]
  · have hlen : 2 ≤ p.1.support.length := by
      rw [Walk.length_support]
      have : 0 < p.1.length := by
        rcases p with ⟨w, _⟩
        cases w with
        | nil => exact (huv rfl).elim
        | cons _ _ => simp
      omega
    have hcyc : p.1.support.formPerm.IsCycle :=
      List.isCycle_formPerm p.2.support_nodup hlen
    have hsupp : p.1.support.formPerm.support = p.1.support.toFinset := by
      rw [List.support_formPerm_of_nodup _ p.2.support_nodup]
      intro x hx
      rw [hx] at hlen
      simp at hlen
    rw [Equiv.Perm.IsCycle.sign hcyc, hsupp, List.toFinset_card_of_nodup p.2.support_nodup,
      Walk.length_support]
    have hpow : (-1 : ℤˣ) ^ (p.1.length + 1) = -((-1 : ℤˣ) ^ p.1.length) := by
      rw [pow_succ, mul_neg_one]
    rw [hpow, neg_neg]
    simp

private lemma formPerm_cons_support_eq {G : SimpleGraph V} {a b c : V}
    (_hadj : G.Adj a b) (q : G.Walk b c) :
    (a :: q.support).formPerm = Equiv.swap a b * q.support.formPerm := by
  have hq_cons : q.support = b :: q.support.tail := by cases q <;> rfl
  conv_lhs => rw [hq_cons]
  rw [List.formPerm_cons_cons, ← hq_cons]

private lemma formPerm_walk_properties (M : Matrix V V R) {u v : V}
    (w : (supportGraph M).Walk u v) (hw : w.IsPath) :
    w.support.formPerm v = u ∧
      (∀ x ∉ w.support, w.support.formPerm x = x) ∧
      (∏ x ∈ w.support.toFinset.erase v, M x (w.support.formPerm x)) = pathWeight M w := by
  induction w with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hq : q.IsPath := hw.of_cons
    have ha_notMem : a ∉ q.support := (List.nodup_cons.mp hw.support_nodup).1
    obtain ⟨hq_last, hq_out, hq_prod⟩ := ih hq
    have hperm_eq := formPerm_cons_support_eq hadj q
    have hca : c ≠ a := fun hca ↦ ha_notMem (hca ▸ q.end_mem_support)
    have hba : b ≠ a := hadj.1.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.support_cons, hperm_eq, Perm.mul_apply, hq_last, Equiv.swap_apply_right]
    · intro x hx
      rw [Walk.support_cons] at hx ⊢
      have hxa : x ≠ a := fun hxa ↦ hx (hxa ▸ List.mem_cons_self)
      have hxq : x ∉ q.support := fun hxq ↦ hx (List.mem_cons_of_mem a hxq)
      have hxb : x ≠ b := fun hxb ↦ hxq (hxb ▸ q.start_mem_support)
      rw [hperm_eq, Perm.mul_apply, hq_out x hxq, Equiv.swap_apply_of_ne_of_ne hxa hxb]
    · have herase : (Walk.cons hadj q).support.toFinset.erase c =
          insert a (q.support.toFinset.erase c) := by
        ext x
        simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxc, rfl | hxq⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxc, hxq⟩
        · rintro (rfl | ⟨hxc, hxq⟩)
          · exact ⟨hca.symm, Or.inl rfl⟩
          · exact ⟨hxc, Or.inr hxq⟩
      have ha_notMem_erase : a ∉ q.support.toFinset.erase c := by
        simp [ha_notMem]
      rw [herase, Finset.prod_insert (M := R) ha_notMem_erase, pathWeight_cons]
      have hat : (Walk.cons hadj q).support.formPerm a = b := by
        rw [Walk.support_cons, hperm_eq, Perm.mul_apply, hq_out a ha_notMem, Equiv.swap_apply_left]
      rw [hat, ← hq_prod]
      refine congrArg (M a b * ·) ?_
      apply Finset.prod_congr rfl
      intro x hx
      rw [Finset.mem_erase, List.mem_toFinset] at hx
      have hxq_mem : q.support.formPerm x ∈ q.support :=
        List.formPerm_apply_mem_of_mem hx.2
      have hne_a : q.support.formPerm x ≠ a := fun h ↦ ha_notMem (h ▸ hxq_mem)
      have hne_b : q.support.formPerm x ≠ b := fun h ↦
        hx.1 (q.support.formPerm.injective (h.trans hq_last.symm))
      rw [Walk.support_cons, hperm_eq, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

private def walkFromPerm (σ : Perm V) (u v : V) : ℕ → List V
  | 0 => [u]
  | k + 1 => if u = v then [u] else u :: walkFromPerm σ (σ u) v k

private lemma mem_walkFromPerm_iff_pow (σ : Perm V) {v : V} :
    ∀ (k : ℕ) (x : V) (r : ℕ), r ≤ k → (σ ^ r) x = v → (∀ s < r, (σ ^ s) x ≠ v) →
      ∀ z : V, z ∈ walkFromPerm σ x v k ↔ ∃ s ≤ r, (σ ^ s) x = z := by
  intro k
  induction k with
  | zero =>
    intro x r hr0 hrv _ z
    obtain rfl : r = 0 := by omega
    simp [walkFromPerm, eq_comm]
  | succ k ih =>
    intro x r hrk hrv hmin z
    simp only [walkFromPerm]
    split_ifs with hxv
    · obtain rfl : r = 0 := by
        by_contra hr0
        exact hmin 0 (by omega) (by simpa using hxv)
      simp [eq_comm]
    · have hr_pos : 1 ≤ r := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hpos
        · exact (hxv (by simpa using hrv)).elim
        · exact hpos
      have hrv' : (σ ^ (r - 1)) (σ x) = v := by
        rw [← Perm.mul_apply, ← pow_succ, show r - 1 + 1 = r by omega]
        exact hrv
      have hmin' : ∀ s' < r - 1, (σ ^ s') (σ x) ≠ v := by
        intro s' hs' hcontra
        exact hmin (s' + 1) (by omega) (by rw [pow_succ, Perm.mul_apply]; exact hcontra)
      rw [List.mem_cons, ih (σ x) (r - 1) (by omega) hrv' hmin' z]
      constructor
      · rintro (rfl | ⟨s', hs', rfl⟩)
        · exact ⟨0, Nat.zero_le r, rfl⟩
        · exact ⟨s' + 1, by omega, by rw [pow_succ, Perm.mul_apply]⟩
      · rintro ⟨s, hsr, rfl⟩
        rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
        · exact Or.inl rfl
        · refine Or.inr ⟨s - 1, by omega, ?_⟩
          rw [← Perm.mul_apply, ← pow_succ]
          congr 2
          omega

private lemma walkFromPerm_spec (σ : Perm V) {v : V} :
    ∀ (k : ℕ) (x : V) (r : ℕ), r ≤ k → (σ ^ r) x = v → (∀ s < r, (σ ^ s) x ≠ v) →
      (walkFromPerm σ x v k).Nodup ∧
      (walkFromPerm σ x v k).getLast? = some v ∧
      (∀ z ∈ walkFromPerm σ x v k, z ≠ v → σ z ∈ walkFromPerm σ x v k) := by
  intro k
  induction k with
  | zero =>
    intro x r hr0 hrv _
    obtain rfl : r = 0 := by omega
    simp only [pow_zero, Perm.coe_one, id_eq] at hrv
    subst hrv
    simp [walkFromPerm]
  | succ k ih =>
    intro x r hrk hrv hmin
    simp only [walkFromPerm]
    split_ifs with hxv
    · subst hxv
      simp
    · have hr_pos : 1 ≤ r := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hpos
        · exact (hxv (by simpa using hrv)).elim
        · exact hpos
      have hrv' : (σ ^ (r - 1)) (σ x) = v := by
        rw [← Perm.mul_apply, ← pow_succ, show r - 1 + 1 = r by omega]
        exact hrv
      have hmin' : ∀ s' < r - 1, (σ ^ s') (σ x) ≠ v := by
        intro s' hs' hcontra
        exact hmin (s' + 1) (by omega) (by rw [pow_succ, Perm.mul_apply]; exact hcontra)
      obtain ⟨hnodup, hlast, hclosed⟩ := ih (σ x) (r - 1) (by omega) hrv' hmin'
      have hx_notMem : x ∉ walkFromPerm σ (σ x) v k := by
        rw [mem_walkFromPerm_iff_pow σ k (σ x) (r - 1) (by omega) hrv' hmin' x]
        rintro ⟨s', hs', hs'x⟩
        have hs1 : (σ ^ (s' + 1)) x = x := by rw [pow_succ, Perm.mul_apply]; exact hs'x
        rcases eq_or_lt_of_le (show s' + 1 ≤ r by omega) with heq_r | hlt_r
        · rw [heq_r, hrv] at hs1
          exact hxv hs1.symm
        · have hcontra : (σ ^ (r - (s' + 1))) x = v := by
            conv_lhs => rw [← hs1]
            rw [← Perm.mul_apply, ← pow_add, show r - (s' + 1) + (s' + 1) = r by omega]
            exact hrv
          exact hmin (r - (s' + 1)) (by omega) hcontra
      refine ⟨List.nodup_cons.mpr ⟨hx_notMem, hnodup⟩, ?_, ?_⟩
      · have hne_nil : walkFromPerm σ (σ x) v k ≠ [] := by
          cases k <;> simp [walkFromPerm]; split_ifs <;> simp
        rw [List.getLast?_cons_of_ne_nil hne_nil]
        exact hlast
      · intro z hz hzv
        rcases List.mem_cons.mp hz with hzx | hz'
        · rw [hzx]
          refine List.mem_cons_of_mem x ?_
          rw [mem_walkFromPerm_iff_pow σ k (σ x) (r - 1) (by omega) hrv' hmin' (σ x)]
          exact ⟨0, Nat.zero_le _, rfl⟩
        · exact List.mem_cons_of_mem x (hclosed z hz' hzv)

private lemma walkFromPerm_of_walk (M : Matrix V V R) {u v : V}
    (w : (supportGraph M).Walk u v) (hw : w.IsPath) (σ : Perm V)
    (hagree : ∀ x ∈ w.support, x ≠ v → σ x = w.support.formPerm x) :
    ∀ k : ℕ, w.length ≤ k → walkFromPerm σ u v k = w.support := by
  induction w with
  | nil =>
    intro k _
    cases k <;> simp [walkFromPerm]
  | @cons a b c hadj q ih =>
    intro k hk
    have hq : q.IsPath := hw.of_cons
    have ha_notMem : a ∉ q.support := (List.nodup_cons.mp hw.support_nodup).1
    have hac : a ≠ c := fun hac ↦ ha_notMem (hac ▸ q.end_mem_support)
    have hperm_eq := formPerm_cons_support_eq hadj q
    have hσa : σ a = b := by
      rw [hagree a List.mem_cons_self hac]
      have hq_out : q.support.formPerm a = a := (formPerm_walk_properties M q hq).2.1 a ha_notMem
      rw [Walk.support_cons, hperm_eq, Perm.mul_apply, hq_out, Equiv.swap_apply_left]
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [walkFromPerm, hac, ↓reduceIte, Walk.support_cons, hσa]
      congr 1
      refine ih hq (fun x hx hxc ↦ ?_) k (by simp at hk; omega)
      rw [hagree x (List.mem_cons_of_mem a hx) hxc]
      have hqx_mem : q.support.formPerm x ∈ q.support := List.formPerm_apply_mem_of_mem hx
      have hne_a : q.support.formPerm x ≠ a := fun h ↦ ha_notMem (h ▸ hqx_mem)
      have hq_last : q.support.formPerm c = b := (formPerm_walk_properties M q hq).1
      have hne_b : q.support.formPerm x ≠ b := fun h ↦
        hxc (q.support.formPerm.injective (h.trans hq_last.symm))
      rw [Walk.support_cons, hperm_eq, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]

private lemma walk_of_walkFromPerm {M : Matrix V V R} (hM : M.IsSymm) (σ : Perm V) (v : V) :
    ∀ (k : ℕ) (x : V),
      (walkFromPerm σ x v k).Nodup →
      (walkFromPerm σ x v k).getLast? = some v →
      (∀ z ∈ walkFromPerm σ x v k, z ≠ v → M z (σ z) ≠ 0) →
      ∃ w : (supportGraph M).Walk x v, w.IsPath ∧ w.support = walkFromPerm σ x v k ∧
        ∀ z ∈ walkFromPerm σ x v k, z ≠ v → (walkFromPerm σ x v k).formPerm z = σ z := by
  intro k
  induction k with
  | zero =>
    intro x _ hlast _
    simp only [walkFromPerm, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    refine ⟨.nil, Walk.IsPath.nil, rfl, fun z hz hzx ↦ ?_⟩
    exact (hzx (List.mem_singleton.mp hz)).elim
  | succ k ih =>
    intro x hnodup hlast hstep
    simp only [walkFromPerm] at hnodup hlast hstep ⊢
    split_ifs at hnodup hlast hstep ⊢ with hxv
    · subst hxv
      refine ⟨.nil, Walk.IsPath.nil, rfl, fun z hz hzx ↦ ?_⟩
      exact (hzx (List.mem_singleton.mp hz)).elim
    · rw [List.nodup_cons] at hnodup
      obtain ⟨hx_notMem, hnodup'⟩ := hnodup
      have hne_nil : walkFromPerm σ (σ x) v k ≠ [] := by
        cases k <;> simp [walkFromPerm]; split_ifs <;> simp
      rw [List.getLast?_cons_of_ne_nil hne_nil] at hlast
      have hMx : M x (σ x) ≠ 0 := hstep x List.mem_cons_self hxv
      have hσx_ne : σ x ≠ x := by
        intro heq
        rw [heq] at hx_notMem
        cases k with
        | zero => simp [walkFromPerm] at hx_notMem
        | succ k => simp [walkFromPerm, hxv] at hx_notMem
      have hadj : (supportGraph M).Adj x (σ x) :=
        ⟨hσx_ne.symm, hMx, hM.apply x (σ x) ▸ hMx⟩
      obtain ⟨q, hq_path, hq_supp, hq_agree⟩ :=
        ih (σ x) hnodup' hlast fun z hz hzv ↦ hstep z (List.mem_cons_of_mem x hz) hzv
      have hx_notMem_q : x ∉ q.support := hq_supp ▸ hx_notMem
      have hperm_eq := formPerm_cons_support_eq hadj q
      refine ⟨Walk.cons hadj q, Walk.IsPath.cons hq_path hx_notMem_q,
        by simp [hq_supp], fun z hz hzv ↦ ?_⟩
      rw [← hq_supp] at hz ⊢
      rcases List.mem_cons.mp hz with hzx | hz'
      · rw [hzx]
        have hq_out : q.support.formPerm x = x :=
          (formPerm_walk_properties M q hq_path).2.1 x hx_notMem_q
        rw [hperm_eq, Perm.mul_apply, hq_out, Equiv.swap_apply_left]
      · have hqz_mem : q.support.formPerm z ∈ q.support := List.formPerm_apply_mem_of_mem hz'
        have hne_z : q.support.formPerm z ≠ x := by
          intro h
          rw [h] at hqz_mem
          exact hx_notMem_q hqz_mem
        have hq_last : q.support.formPerm v = σ x := (formPerm_walk_properties M q hq_path).1
        have hne_σx : q.support.formPerm z ≠ σ x := fun h ↦
          hzv (q.support.formPerm.injective (h.trans hq_last.symm))
        rw [hperm_eq, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_z hne_σx, hq_supp]
        exact hq_agree z (hq_supp ▸ hz') hzv

private noncomputable def embedPathPerm {M : Matrix V V R} {u v : V}
    (p : (supportGraph M).Path u v) (τ : Perm {x : V // x ∉ p.1.support}) : Perm V :=
  p.1.support.formPerm * Perm.ofSubtype τ

private lemma embedPathPerm_apply_end {M : Matrix V V R} {u v : V}
    (p : (supportGraph M).Path u v) (τ : Perm {x : V // x ∉ p.1.support}) :
    embedPathPerm p τ v = u := by
  have hv_notMem : ¬ v ∉ p.1.support := not_not.mpr p.1.end_mem_support
  simp only [embedPathPerm, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem τ hv_notMem]
  exact (formPerm_walk_properties M p.1 p.2).1

private lemma embedPathPerm_agree {M : Matrix V V R} {u v : V}
    (p : (supportGraph M).Path u v) (τ : Perm {x : V // x ∉ p.1.support})
    {x : V} (hx : x ∈ p.1.support) :
    embedPathPerm p τ x = p.1.support.formPerm x := by
  have hx_notMem : ¬ x ∉ p.1.support := not_not.mpr hx
  simp only [embedPathPerm, Perm.mul_apply, Perm.ofSubtype_apply_of_not_mem τ hx_notMem]

omit [DecidableEq V] in
private lemma exists_pow_apply_eq_of_apply_eq [Fintype V] (σ : Perm V) {u v : V} (hσv : σ v = u) :
    ∃ k < Fintype.card V, (σ ^ k) u = v := by
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) ↦ (σ ^ (k : ℕ)) u)
      (by simp)
  wlog hlt : (i : ℕ) < (j : ℕ)
  · exact this σ hσv j i hij.symm heq.symm (by omega)
  have hpow_eq : (σ ^ ((j : ℕ) - (i : ℕ))) u = u := by
    have hadd : (j : ℕ) = (i : ℕ) + ((j : ℕ) - (i : ℕ)) := by omega
    rw [hadd, pow_add, Perm.mul_apply] at heq
    exact (σ ^ (i : ℕ)).injective heq.symm
  let m := (j : ℕ) - (i : ℕ)
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ Fintype.card V := by omega
  refine ⟨m - 1, by omega, ?_⟩
  apply σ.injective
  rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega, hpow_eq, hσv]

private lemma exists_path_of_perm [Fintype V] {M : Matrix V V R} (hM : M.IsSymm) {u v : V}
    (σ : Perm V) (hσv : σ v = u) (hprod : ∏ x ∈ Finset.univ.erase v, M x (σ x) ≠ 0) :
    ∃ p : (supportGraph M).Path u v,
      p.1.support = walkFromPerm σ u v (Fintype.card V) ∧
      ∀ x ∈ p.1.support, p.1.support.formPerm x = σ x := by
  classical
  have hex : ∃ r ≤ Fintype.card V, (σ ^ r) u = v := by
    obtain ⟨k, hk, heq⟩ := exists_pow_apply_eq_of_apply_eq σ hσv
    exact ⟨k, by omega, heq⟩
  let r := Nat.find hex
  obtain ⟨hr_le, hr_eq⟩ := Nat.find_spec hex
  have hr_min : ∀ s < r, (σ ^ s) u ≠ v :=
    fun s hs hsv ↦ Nat.find_min hex hs ⟨by omega, hsv⟩
  obtain ⟨hnodup, hlast, _⟩ :=
    walkFromPerm_spec σ (Fintype.card V) u r hr_le hr_eq hr_min
  obtain ⟨w, hw_path, hw_supp, hw_agree⟩ :=
    walk_of_walkFromPerm hM σ v (Fintype.card V) u hnodup hlast fun z _ hzv hMz0 ↦
      hprod (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩) hMz0)
  refine ⟨⟨w, hw_path⟩, hw_supp, fun x hx ↦ ?_⟩
  by_cases hxv : x = v
  · subst hxv
    rw [(formPerm_walk_properties M w hw_path).1, hσv]
  · rw [hw_supp] at hx ⊢
    exact hw_agree x hx hxv

private lemma embedPathPerm_injective [Finite V] {M : Matrix V V R} {u v : V} :
    Function.Injective
      (fun q : Σ p : (supportGraph M).Path u v, Perm {x : V // x ∉ p.1.support} ↦
        embedPathPerm q.1 q.2) := by
  cases nonempty_fintype V
  rintro ⟨p₁, τ₁⟩ ⟨p₂, τ₂⟩ heq
  have hlen₁ : p₁.1.length ≤ Fintype.card V := by
    have hcard := p₁.2.support_nodup.length_le_card
    rw [Walk.length_support] at hcard
    omega
  have hlen₂ : p₂.1.length ≤ Fintype.card V := by
    have hcard := p₂.2.support_nodup.length_le_card
    rw [Walk.length_support] at hcard
    omega
  have hsupp_eq : p₁.1.support = p₂.1.support := by
    calc p₁.1.support
        = walkFromPerm (embedPathPerm p₁ τ₁) u v (Fintype.card V) :=
          (walkFromPerm_of_walk M p₁.1 p₁.2 (embedPathPerm p₁ τ₁)
            (fun x hx _ ↦ embedPathPerm_agree p₁ τ₁ hx) (Fintype.card V) hlen₁).symm
      _ = walkFromPerm (embedPathPerm p₂ τ₂) u v (Fintype.card V) := by
          rw [show embedPathPerm p₁ τ₁ = embedPathPerm p₂ τ₂ from heq]
      _ = p₂.1.support :=
          walkFromPerm_of_walk M p₂.1 p₂.2 (embedPathPerm p₂ τ₂)
            (fun x hx _ ↦ embedPathPerm_agree p₂ τ₂ hx) (Fintype.card V) hlen₂
  have hp_eq : p₁ = p₂ := Subtype.ext (Walk.ext_support hsupp_eq)
  subst hp_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hsub_eq : Perm.ofSubtype τ₁ = Perm.ofSubtype τ₂ :=
    mul_left_cancel heq
  exact Perm.ofSubtype_injective hsub_eq

private lemma embedPathPerm_term [Fintype V] {M : Matrix V V R} {u v : V}
    (p : (supportGraph M).Path u v) (τ : Perm {x : V // x ∉ p.1.support}) :
    (Perm.sign (embedPathPerm p τ) : R) *
        (∏ x ∈ Finset.univ.erase v, M x (embedPathPerm p τ x)) =
      ((-1 : R) ^ p.1.length * pathWeight M p.1) *
        ((Perm.sign τ : R) * ∏ y : {x : V // x ∉ p.1.support}, M y.1 (τ y).1) := by
  have hsign : (Perm.sign (embedPathPerm p τ) : R) =
      (-1 : R) ^ p.1.length * (Perm.sign τ : R) := by
    simp only [embedPathPerm, map_mul, Units.val_mul, Int.cast_mul, Perm.sign_ofSubtype]
    rw [sign_formPerm_support p]
  have herase_split : Finset.univ.erase v =
      (p.1.support.toFinset.erase v) ∪
        (Finset.univ.filter (fun x : V ↦ x ∉ p.1.support)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, List.mem_toFinset, Finset.mem_union,
      Finset.mem_filter, true_and]
    by_cases hx : x ∈ p.1.support
    · simp [hx]
    · have hxv : x ≠ v := fun hxv ↦ hx (hxv ▸ p.1.end_mem_support)
      simp [hx, hxv]
  have hdisj : Disjoint (p.1.support.toFinset.erase v)
      (Finset.univ.filter (fun x : V ↦ x ∉ p.1.support)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_erase, List.mem_toFinset] at hx₁
    rw [Finset.mem_filter] at hx₂
    exact hx₂.2 hx₁.2
  have hprod₁ : (∏ x ∈ p.1.support.toFinset.erase v, M x (embedPathPerm p τ x)) =
      pathWeight M p.1 := by
    calc (∏ x ∈ p.1.support.toFinset.erase v, M x (embedPathPerm p τ x))
        = ∏ x ∈ p.1.support.toFinset.erase v, M x (p.1.support.formPerm x) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          rw [embedPathPerm_agree p τ (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx))]
      _ = pathWeight M p.1 := (formPerm_walk_properties M p.1 p.2).2.2
  have hprod₂ : (∏ x ∈ Finset.univ.filter (fun x : V ↦ x ∉ p.1.support),
      M x (embedPathPerm p τ x)) =
      ∏ y : {x : V // x ∉ p.1.support}, M y.1 (τ y).1 := by
    symm
    refine Finset.prod_bij (fun (y : {x : V // x ∉ p.1.support}) _ ↦ y.1)
      (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun y _ ↦ ?_)
    have hy_out : p.1.support.formPerm (τ y).1 = (τ y).1 :=
      (formPerm_walk_properties M p.1 p.2).2.1 (τ y).1 (τ y).2
    simp only [embedPathPerm, Perm.mul_apply, Perm.ofSubtype_apply_coe, hy_out]
  rw [hsign, herase_split, Finset.prod_union hdisj, hprod₁, hprod₂]
  ring

/-- **Jones–West adjugate path expansion (Theorem 4, cleared of denominators)**:
for any symmetric matrix `M : Matrix V V R` over a commutative ring `R` and any vertices `u, v : V`,
the `(u, v)` entry of `M.adjugate` equals the sum over all simple paths `p` in `supportGraph M`
from `u` to `v` of
`(-1) ^ p.1.length * pathWeight M p.1 * (omitSubmatrix M p.1.support.toFinset).det`. -/
theorem adjugate_apply_eq_sum_path [Fintype V] {M : Matrix V V R} (hM : M.IsSymm) (u v : V) :
    M.adjugate u v =
      ∑ p ∈ pathFinset (supportGraph M) u v,
        (-1 : R) ^ p.1.length * pathWeight M p.1 *
          (omitSubmatrix M p.1.support.toFinset).det := by
  classical
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  have hfilter : (∑ σ : Perm V, Perm.sign σ •
      ∏ x : V, (M.updateRow v (Pi.single u 1)) x (σ x)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Perm V ↦ σ v = u),
        (Perm.sign σ : R) * ∏ x ∈ Finset.univ.erase v, M x (σ x) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), Matrix.updateRow_self,
      Units.smul_def, zsmul_eq_mul]
    by_cases hσv : σ v = u
    · simp only [hσv, Pi.single_eq_same, one_mul, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hx)]
    · simp [hσv]
  rw [hfilter]
  let T_dom := Finset.univ.filter
    (fun σ : Perm V ↦ σ v = u ∧ ∏ x ∈ Finset.univ.erase v, M x (σ x) ≠ 0)
  let S_dom_all :=
    Finset.univ (α := Σ p : (supportGraph M).Path u v, Perm {x : V // x ∉ p.1.support})
  let S_dom := S_dom_all.filter
    (fun q ↦ ∏ x ∈ Finset.univ.erase v, M x (embedPathPerm q.1 q.2 x) ≠ 0)
  have hT_sub : (∑ σ ∈ Finset.univ.filter (fun σ : Perm V ↦ σ v = u),
      (Perm.sign σ : R) * ∏ x ∈ Finset.univ.erase v, M x (σ x)) =
      ∑ σ ∈ T_dom, (Perm.sign σ : R) * ∏ x ∈ Finset.univ.erase v, M x (σ x) := by
    symm
    refine Finset.sum_subset (fun σ hσ ↦ ?_) (fun σ hσ hnotMem ↦ ?_)
    · simp only [T_dom, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [T_dom, Finset.mem_filter, Finset.mem_univ, true_and] at hnotMem
      by_cases hzero : ∏ x ∈ Finset.univ.erase v, M x (σ x) = 0
      · rw [hzero, mul_zero]
      · exact (hnotMem ⟨hσ, hzero⟩).elim
  have hS_sub : (∑ q ∈ S_dom_all,
      (Perm.sign (embedPathPerm q.1 q.2) : R) *
        ∏ x ∈ Finset.univ.erase v, M x (embedPathPerm q.1 q.2 x)) =
      ∑ q ∈ S_dom,
        (Perm.sign (embedPathPerm q.1 q.2) : R) *
          ∏ x ∈ Finset.univ.erase v, M x (embedPathPerm q.1 q.2 x) := by
    symm
    refine Finset.sum_subset (fun q _ ↦ Finset.mem_univ q) (fun q _ hnotMem ↦ ?_)
    simp only [S_dom, S_dom_all, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotMem
    rw [hnotMem, mul_zero]
  have hbij : (∑ σ ∈ T_dom, (Perm.sign σ : R) * ∏ x ∈ Finset.univ.erase v, M x (σ x)) =
      ∑ q ∈ S_dom,
        (Perm.sign (embedPathPerm q.1 q.2) : R) *
          ∏ x ∈ Finset.univ.erase v, M x (embedPathPerm q.1 q.2 x) := by
    symm
    refine Finset.sum_nbij (fun q ↦ embedPathPerm q.1 q.2)
      (fun q hq ↦ ?_)
      (fun q₁ _ q₂ _ h ↦ embedPathPerm_injective h)
      (fun σ hσ ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [S_dom, S_dom_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, embedPathPerm_apply_end q.1 q.2, hq⟩
    · simp only [Finset.mem_coe, T_dom, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨p, _, hagree⟩ := exists_path_of_perm hM σ hσ.1 hσ.2
      let ρ : Perm V := p.1.support.formPerm⁻¹ * σ
      have hρ_fix : ∀ x ∈ p.1.support, ρ x = x := by
        intro x hx
        simp [ρ, ← hagree x hx]
      let τ : Perm {x : V // x ∉ p.1.support} :=
        ρ.subtypePerm fun x ↦ ⟨fun hx hmem ↦ by
            have hfix : ρ x = x := hρ_fix x hmem
            rw [hfix] at hx
            exact hx hmem,
          fun hx hmem ↦ by
            have hfix : ρ x = x := ρ.injective (hρ_fix (ρ x) hmem)
            rw [hfix] at hmem
            exact hx hmem⟩
      have heq : embedPathPerm p τ = σ := by
        ext x
        by_cases hx : x ∈ p.1.support
        · rw [embedPathPerm_agree p τ hx, hagree x hx]
        · rw [embedPathPerm, Perm.mul_apply, Perm.ofSubtype_apply_of_mem (ρ.subtypePerm _) hx]
          simp [ρ]
      refine ⟨⟨p, τ⟩, Finset.mem_coe.mpr ?_, heq⟩
      simp only [S_dom, S_dom_all, Finset.mem_filter, Finset.mem_univ, true_and, heq]
      exact hσ.2
  rw [hT_sub, hbij, ← hS_sub, Fintype.sum_sigma]
  have huniv_eq : (Finset.univ : Finset ((supportGraph M).Path u v)) =
      pathFinset (supportGraph M) u v := by
    ext p
    simp
  rw [huniv_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp_rw [embedPathPerm_term p]
  rw [← Finset.mul_sum, ← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply]
  congr 1
  let e : {x : V // x ∉ p.1.support} ≃ {x : V // x ∉ p.1.support.toFinset} :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun τ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Perm.sign_permCongr]
  congr 1
  refine Fintype.prod_equiv e _ _ fun y ↦ ?_
  simp [omitSubmatrix_apply, e]

/-- **Theorem 4 (Jones & West 2005)**: for any symmetric matrix
`M : Matrix V V K` over a field `K` and any vertices `u, v : V`, `M⁻¹ u v` equals the path-sum
expansion over simple paths in `supportGraph M` from `u` to `v`. -/
theorem inv_apply_eq_sum_path [Fintype V] {K : Type*} [Field K] {M : Matrix V V K}
    (hM : M.IsSymm) (u v : V) :
    M⁻¹ u v =
      ∑ p ∈ pathFinset (supportGraph M) u v,
        (-1 : K) ^ p.1.length * pathWeight M p.1 *
          ((omitSubmatrix M p.1.support.toFinset).det / M.det) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    adjugate_apply_eq_sum_path hM u v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

end PathExpansion

section ConnectedComponentsAndCompleteness

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `C : V → V → Prop` is an equivalence relation and a nonsingular matrix `M : Matrix V V K`
over a field `K` vanishes whenever `¬ C i j`, then `M⁻¹` also vanishes whenever `¬ C i j`. -/
theorem inv_apply_eq_zero_of_blockDiag {K : Type*} [Field K] {M : Matrix V V K}
    (hdet : M.det ≠ 0) {C : V → V → Prop} (hC : Equivalence C)
    (hzero : ∀ ⦃i j : V⦄, ¬ C i j → M i j = 0) {u v : V} (huv : ¬ C u v) :
    M⁻¹ u v = 0 := by
  let W : Submodule K (V → K) :=
    { carrier := {x : V → K | ∀ j : V, ¬ C v j → x j = 0}
      add_mem' := fun hx hy j hj ↦ by simp [hx j hj, hy j hj]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx j hj ↦ by simp [hx j hj] }
  have hmaps : ∀ x ∈ W, M.mulVecLin x ∈ W := by
    intro x hx k hk
    change (M.mulVec x) k = 0
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hvj : C v j
    · have hkj : ¬ C k j := fun hkj ↦ hk (hC.trans hvj (hC.symm hkj))
      simp [hzero hkj]
    · simp [hx j hvj]
  let f : W →ₗ[K] W :=
    { toFun := fun x ↦ ⟨M.mulVecLin x.1, hmaps x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add M.mulVecLin x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul M.mulVecLin c x.1) }
  have hinj_M : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hmul : M.mulVec x = 0 := hx
    calc x = (M⁻¹ * M).mulVec x := by rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      _ = M⁻¹.mulVec (M.mulVec x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hinj_f : Function.Injective f := fun x y hxy ↦
    Subtype.ext (hinj_M (congrArg Subtype.val hxy))
  have hsurj_f : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj_f
  let ev : W :=
    ⟨Pi.single v 1, fun j hj ↦ Pi.single_eq_of_ne (fun (h : j = v) ↦ hj (h ▸ hC.refl v)) _⟩
  obtain ⟨x, hx_eq⟩ := hsurj_f ev
  have hMx : M.mulVec x.1 = Pi.single v 1 := congrArg Subtype.val hx_eq
  have hx_val : x.1 = fun i ↦ M⁻¹ i v := by
    calc x.1 = (M⁻¹ * M).mulVec x.1 := by
          rw [Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      _ = M⁻¹.mulVec (M.mulVec x.1) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹.mulVec (Pi.single v 1) := by rw [hMx]
      _ = fun i ↦ M⁻¹ i v := by
          ext i
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hxu : x.1 u = 0 := x.2 u (fun hvu ↦ huv (hC.symm hvu))
  rw [hx_val] at hxu
  exact hxu

/-- **Lemma 5(i)**: for an invertible symmetric matrix `M : Matrix V V K`
over a field `K`, `supportGraph M⁻¹` and `supportGraph M` have the exact same connected components
(`(supportGraph M⁻¹).Reachable u v ↔ (supportGraph M).Reachable u v`). -/
theorem reachable_supportGraph_inv_iff {K : Type*} [Field K] {M : Matrix V V K}
    (hM : M.IsSymm) (hdet : M.det ≠ 0) (u v : V) :
    (supportGraph M⁻¹).Reachable u v ↔ (supportGraph M).Reachable u v := by
  have h_imp : ∀ {N : Matrix V V K}, N.IsSymm → N.det ≠ 0 →
      ∀ {a b : V}, (supportGraph N⁻¹).Reachable a b → (supportGraph N).Reachable a b := by
    intro N hNs hN a b hreach
    rcases hreach with ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | @cons x y z hab _ ih =>
      refine Reachable.trans ?_ ih
      by_cases hreach_xy : (supportGraph N).Reachable x y
      · exact hreach_xy
      · exfalso
        exact hab.2.1 (inv_apply_eq_zero_of_blockDiag hN
          (C := (supportGraph N).Reachable)
          ⟨Reachable.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
          (fun i j hnr' ↦ by
            by_contra hNij
            by_cases hij : i = j
            · subst hij; exact hnr' (Reachable.refl i)
            · exact hnr' (Adj.reachable ⟨hij, hNij, hNs.apply i j ▸ hNij⟩))
          hreach_xy)
  refine ⟨h_imp hM hdet, ?_⟩
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hinv_symm : M⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]
  have hinv_det : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv]
    exact hunit.ringInverse.ne_zero
  intro hreach
  have hreach' : (supportGraph (M⁻¹)⁻¹).Reachable u v := by
    rwa [Matrix.nonsing_inv_nonsing_inv M hunit]
  exact h_imp hinv_symm hinv_det hreach'

omit [Fintype V] [DecidableEq V] in
private lemma walk_map_induce_eq {G : SimpleGraph V} {U : Set V} {u v : V}
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ U) :
    (w.induce U hw).map (Embedding.induce U).toHom = w := by
  induction w with
  | nil => rfl
  | cons hadj q ih =>
    simp only [Walk.induce_cons, Walk.map_cons]
    congr 1
    exact ih _

/-- **Lemma 5(ii) (forward direction)**: if a connected component `c` of
`supportGraph S` (`S : Matrix V V ℝ`, `S.PosDef`) is a tree, then any two distinct vertices in
`c` are adjacent in `supportGraph S⁻¹` (the corresponding connected component of the concentration
graph is complete). -/
theorem adj_supportGraph_inv_of_isTree_connectedComponent {S : Matrix V V ℝ} (hS : S.PosDef)
    {c : (supportGraph S).ConnectedComponent} (hc : c.toSimpleGraph.IsTree)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (huv : u ≠ v) :
    (supportGraph S⁻¹).Adj u v := by
  have hS_symm : S.IsSymm := hS.isHermitian.isSymm
  have hS_det : S.det ≠ 0 := hS.det_pos.ne'
  have hinv_symm : S⁻¹.IsSymm := hS.inv.isHermitian.isSymm
  obtain ⟨p₀, hp₀⟩ := hc.connected.exists_isPath ⟨u, hu⟩ ⟨v, hv⟩
  let p : (supportGraph S).Path u v :=
    ⟨p₀.map c.toSimpleGraph_hom, hp₀.map fun _ _ hab ↦ Subtype.ext hab⟩
  have huniq : ∀ q : (supportGraph S).Path u v, q = p := by
    intro q
    have hq_mem : ∀ z ∈ q.1.support, z ∈ (c : Set V) := by
      intro z hz
      have hreach : (supportGraph S).Reachable u z :=
        (q.1.takeUntil z hz).reachable
      change z ∈ c
      rw [← hu]
      exact ConnectedComponent.sound hreach.symm
    let q₀ : c.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩ :=
      q.1.induce (c : Set V) hq_mem
    have hmap_eq : q₀.map c.toSimpleGraph_hom = q.1 :=
      walk_map_induce_eq q.1 hq_mem
    have hq₀_path : q₀.IsPath :=
      Walk.IsPath.of_map (hmap_eq.symm ▸ q.2)
    have heq₀ : (⟨q₀, hq₀_path⟩ : c.toSimpleGraph.Path ⟨u, hu⟩ ⟨v, hv⟩) = ⟨p₀, hp₀⟩ :=
      (hc.isAcyclic.subsingleton_path ⟨u, hu⟩ ⟨v, hv⟩).elim _ _
    exact Subtype.ext (hmap_eq.symm.trans (congrArg (fun r : c.toSimpleGraph.Path ⟨u, hu⟩ ⟨v, hv⟩ ↦
      r.1.map c.toSimpleGraph_hom) heq₀))
  have hsum : S⁻¹ u v = (-1 : ℝ) ^ p.1.length * pathWeight S p.1 *
      ((omitSubmatrix S p.1.support.toFinset).det / S.det) := by
    rw [inv_apply_eq_sum_path hS_symm u v, Finset.sum_eq_single p]
    · intro q _ hqp
      exact (hqp (huniq q)).elim
    · intro hp_notMem
      exact (hp_notMem (mem_pathFinset _ _ _ p)).elim
  have hne : S⁻¹ u v ≠ 0 := by
    rw [hsum]
    have hpow_ne : ((-1 : ℝ) ^ p.1.length) ≠ 0 :=
      pow_ne_zero p.1.length (neg_ne_zero.mpr one_ne_zero)
    refine mul_ne_zero (mul_ne_zero hpow_ne (pathWeight_ne_zero S p.1)) ?_
    have hsub_pd : (omitSubmatrix S p.1.support.toFinset).PosDef :=
      hS.submatrix Subtype.val_injective
    exact div_ne_zero hsub_pd.det_pos.ne' hS_det
  exact (supportGraph_adj_of_isSymm hinv_symm).mpr ⟨huv, hne⟩

/-- **Lemma 5(ii) (converse direction)**: if a connected component `c` of
`supportGraph S⁻¹` (`S : Matrix V V ℝ`, `S.PosDef`) is a tree, then any two distinct vertices in
`c` are adjacent in `supportGraph S` (the corresponding connected component of the covariance
graph is complete). -/
theorem adj_supportGraph_of_isTree_connectedComponent {S : Matrix V V ℝ} (hS : S.PosDef)
    {c : (supportGraph S⁻¹).ConnectedComponent} (hc : c.toSimpleGraph.IsTree)
    {u v : V} (hu : u ∈ c) (hv : v ∈ c) (huv : u ≠ v) :
    (supportGraph S).Adj u v := by
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  have hadj := adj_supportGraph_inv_of_isTree_connectedComponent hS.inv hc hu hv huv
  rwa [Matrix.nonsing_inv_nonsing_inv S hunit] at hadj

/-- **First unnumbered Remark (Section 4, `main.tex:385-389`, even cycles)**: if
`S : Matrix V V ℝ` is symmetric positive definite with strictly positive entries on all edges of
`G₀ = supportGraph S`, and every pair of distinct vertices `u ≠ v` is joined by at least one simple
path in `G₀` and all simple paths in `G₀` between `u` and `v` have the same length parity (for
example when `G₀` is an even cycle), then the concentration graph `supportGraph S⁻¹` is complete
(`supportGraph S⁻¹ = ⊤`). -/
theorem even_cycle_supportGraph_inv_eq_top {S : Matrix V V ℝ} (hS : S.PosDef)
    (hpos : ∀ ⦃a b : V⦄, (supportGraph S).Adj a b → 0 < S a b)
    (hconn : ∀ ⦃u v : V⦄, u ≠ v → Nonempty ((supportGraph S).Path u v))
    (hparity : ∀ ⦃u v : V⦄ (p q : (supportGraph S).Path u v),
      Even p.1.length ↔ Even q.1.length) :
    supportGraph S⁻¹ = ⊤ := by
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ?_⟩
  have hS_symm : S.IsSymm := hS.isHermitian.isSymm
  have hinv_symm : S⁻¹.IsSymm := hS.inv.isHermitian.isSymm
  obtain ⟨p₀⟩ := hconn huv
  have hterm_pos : ∀ p : (supportGraph S).Path u v,
      0 < pathWeight S p.1 * ((omitSubmatrix S p.1.support.toFinset).det / S.det) := by
    intro p
    have hsub_pd : (omitSubmatrix S p.1.support.toFinset).PosDef :=
      hS.submatrix Subtype.val_injective
    exact mul_pos (pathWeight_pos S hpos p.1) (div_pos hsub_pd.det_pos hS.det_pos)
  have hne : S⁻¹ u v ≠ 0 := by
    rw [inv_apply_eq_sum_path hS_symm u v]
    rcases Nat.even_or_odd p₀.1.length with heven | hodd
    · have hsum_pos : 0 < ∑ p ∈ pathFinset (supportGraph S) u v,
          (-1 : ℝ) ^ p.1.length * pathWeight S p.1 *
            ((omitSubmatrix S p.1.support.toFinset).det / S.det) := by
        refine Finset.sum_pos (fun p _ ↦ ?_) ⟨p₀, mem_pathFinset _ _ _ p₀⟩
        have hp_even : Even p.1.length := (hparity p p₀).mpr heven
        rw [hp_even.neg_one_pow, one_mul]
        exact hterm_pos p
      exact hsum_pos.ne'
    · have hsum_neg : ∑ p ∈ pathFinset (supportGraph S) u v,
          (-1 : ℝ) ^ p.1.length * pathWeight S p.1 *
            ((omitSubmatrix S p.1.support.toFinset).det / S.det) < 0 := by
        have hpos_neg : 0 < ∑ p ∈ pathFinset (supportGraph S) u v,
            pathWeight S p.1 * ((omitSubmatrix S p.1.support.toFinset).det / S.det) :=
          Finset.sum_pos (fun p _ ↦ hterm_pos p) ⟨p₀, mem_pathFinset _ _ _ p₀⟩
        have heq : (∑ p ∈ pathFinset (supportGraph S) u v,
            (-1 : ℝ) ^ p.1.length * pathWeight S p.1 *
              ((omitSubmatrix S p.1.support.toFinset).det / S.det)) =
            -(∑ p ∈ pathFinset (supportGraph S) u v,
              pathWeight S p.1 * ((omitSubmatrix S p.1.support.toFinset).det / S.det)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hp_odd : Odd p.1.length := by
            rw [← Nat.not_even_iff_odd]
            intro hpe
            exact Nat.not_even_iff_odd.mpr hodd ((hparity p p₀).mp hpe)
          rw [hp_odd.neg_one_pow]
          ring
        linarith
      exact hsum_neg.ne
  exact (supportGraph_adj_of_isSymm hinv_symm).mpr ⟨huv, hne⟩

end ConnectedComponentsAndCompleteness

end Papers.arxiv_0912_2407
