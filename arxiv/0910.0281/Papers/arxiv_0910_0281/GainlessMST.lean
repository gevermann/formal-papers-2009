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
import Papers.arxiv_0910_0281.Equivalence
import Papers.arxiv_0910_0281.PartitionUncrossing
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gainless MSTs and the Contraction Lemma (`thm:locopt`, Appendix B)

This module formalizes Appendix B (`main.tex:2478-2569`) and the MST/contraction foundations of
Section 4.2 (`main.tex:1950-1967, 2002`):

1. Minimum terminal spanning tree cost `mtstCost`, subset contraction weights `contractWeight`,
   `drop`, `gain`, and gainless terminal MSTs (`IsGainless`).
2. Kruskal's primal-dual construction (`exists_kruskal_dual`, `main.tex:2514-2569`) on the
   complete terminal graph `(⊤ : SimpleGraph R, d)`, yielding **Theorem `thm:locopt`**
   (`optP_eq_mtst_of_gainless`, `main.tex:1964-1967, 2482-2569`) and the scaled dual-fitting
   bound `mtstCost_le_mul_optP_of_drop_le`.
3. The **Contraction Lemma** (`drop_le_drop_of_le`, `main.tex:2002, 2106`): pointwise
   decreasing nonnegative terminal edge weights only decreases `drop d K`.

## Main definitions

* `Papers.«arxiv-0910.0281».mtstCost`: minimum spanning tree cost on `(⊤ : SimpleGraph R, d)`.
* `Papers.«arxiv-0910.0281».contractWeight`, `Papers.«arxiv-0910.0281».drop`,
  `Papers.«arxiv-0910.0281».gain`: contracted weights, drop, and gain of a hyperedge.
* `Papers.«arxiv-0910.0281».IsGainless`: gainless condition `∀ K ∈ 𝒦, drop d K ≤ C K`.
* `Papers.«arxiv-0910.0281».SteinerInstance.termCost`: terminal-terminal edge cost restriction.

## Main results

* `Papers.«arxiv-0910.0281».exists_kruskal_dual`: Kruskal primal-dual solution `y` with
  `objPD y = mtstCost d` and `∑ π, y π * rc_K^π = drop d K` for every nonempty `K`.
* `Papers.«arxiv-0910.0281».mtstCost_le_mul_optP_of_drop_le`: if `drop d K ≤ β * C_K` for all
  `K ∈ inst.hyperedges`, then `mtstCost d ≤ β * inst.optP`.
* `Papers.«arxiv-0910.0281».optP_eq_mtst_of_gainless`: Theorem `thm:locopt`
  (`main.tex:1964-1967, 2482-2569`).
* `Papers.«arxiv-0910.0281».drop_le_drop_of_le`: the Contraction Lemma (`main.tex:2002`).
-/

public section

namespace Papers.arxiv_0910_0281

open Finset SimpleGraph

/-! ### Minimum terminal spanning trees, contracted weights, drop, and gain -/

section MTSTDefs

variable {R : Type*}

/-- The complete graph on a nonempty vertex type is connected. -/
theorem top_connected [Nonempty R] : (⊤ : SimpleGraph R).Connected :=
  SimpleGraph.Connected.mk fun u v => by
    by_cases h : u = v
    · exact h ▸ SimpleGraph.Reachable.refl u
    · exact (by simpa using h : (⊤ : SimpleGraph R).Adj u v).reachable

/-- Minimum spanning tree cost on the complete graph `(⊤ : SimpleGraph R)` under weights `d`. -/
noncomputable def mtstCost (d : Sym2 R → ℝ) : ℝ :=
  sInf {w : ℝ | ∃ T : SimpleGraph R, SimpleGraph.IsSpanningTree ⊤ T ∧
    SimpleGraph.edgeWeightSum T d = w}

theorem mtstCost_eq_of_isMST {d : Sym2 R → ℝ} {T : SimpleGraph R}
    (hT : SimpleGraph.IsMST ⊤ d T) :
    mtstCost d = SimpleGraph.edgeWeightSum T d := by
  have hleast : IsLeast
      {w : ℝ | ∃ T' : SimpleGraph R, SimpleGraph.IsSpanningTree ⊤ T' ∧
        SimpleGraph.edgeWeightSum T' d = w}
      (SimpleGraph.edgeWeightSum T d) :=
    ⟨⟨T, hT.1, rfl⟩, by rintro _ ⟨T', hT', rfl⟩; exact hT.2 T' hT'⟩
  exact hleast.csInf_eq

theorem exists_isMST_top [Finite R] [Nonempty R] (d : Sym2 R → ℝ) :
    ∃ T : SimpleGraph R, SimpleGraph.IsMST ⊤ d T ∧ SimpleGraph.edgeWeightSum T d = mtstCost d := by
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST (top_connected (R := R)) d
  exact ⟨T, hT, (mtstCost_eq_of_isMST hT).symm⟩

theorem mtstCost_le_of_isSpanningTree [Finite R] [Nonempty R] {d : Sym2 R → ℝ}
    {T : SimpleGraph R} (hT : SimpleGraph.IsSpanningTree ⊤ T) :
    mtstCost d ≤ SimpleGraph.edgeWeightSum T d := by
  obtain ⟨T₀, hT₀, hEq⟩ := exists_isMST_top d
  rw [← hEq]
  exact hT₀.2 T hT

theorem mtstCost_le_of_connected [Finite R] [Nonempty R] {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e)
    {H : SimpleGraph R} (hH : H.Connected) :
    mtstCost d ≤ SimpleGraph.edgeWeightSum H d := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨T, hT⟩ := SimpleGraph.exists_isMST hH d
  have hspan : SimpleGraph.IsSpanningTree ⊤ T := ⟨le_top, hT.1.2⟩
  refine (mtstCost_le_of_isSpanningTree hspan).trans ?_
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hd e)
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono hT.1.1 he

theorem mtstCost_mono [Finite R] [Nonempty R] {d₁ d₂ : Sym2 R → ℝ} (h : ∀ e, d₁ e ≤ d₂ e) :
    mtstCost d₁ ≤ mtstCost d₂ := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨T₂, hT₂, hEq₂⟩ := exists_isMST_top d₂
  rw [← hEq₂]
  refine (mtstCost_le_of_isSpanningTree hT₂.1).trans ?_
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_le_sum fun e _ => h e

theorem mtstCost_nonneg [Finite R] [Nonempty R] {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e) :
    0 ≤ mtstCost d := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨T, _, hEq⟩ := exists_isMST_top d
  rw [← hEq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e _ => hd e

theorem mtstCost_scale [Finite R] [Nonempty R] {d : Sym2 R → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    mtstCost (fun e => α * d e) = α * mtstCost d := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨T, hT, hEq⟩ := exists_isMST_top d
  have hsum : ∀ H : SimpleGraph R,
      SimpleGraph.edgeWeightSum H (fun e => α * d e) = α * SimpleGraph.edgeWeightSum H d := by
    intro H
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      Finset.mul_sum]
  have hT_α : SimpleGraph.IsMST ⊤ (fun e => α * d e) T := by
    refine ⟨hT.1, fun T' hT' => ?_⟩
    rw [hsum T, hsum T']
    exact mul_le_mul_of_nonneg_left (hT.2 T' hT') hα
  rw [mtstCost_eq_of_isMST hT_α, hsum T, hEq]

/-- Weight function obtained by contracting a terminal subset `K`: edges with both endpoints in `K`
receive weight `0`, while all other edges keep weight `d e` (`main.tex:1955-1956`). -/
noncomputable def contractWeight (d : Sym2 R → ℝ) (K : Finset R) : Sym2 R → ℝ := by
  classical exact fun e => if ∀ v ∈ e, v ∈ K then 0 else d e

theorem contractWeight_mk [DecidableEq R] (d : Sym2 R → ℝ) (K : Finset R) (u v : R) :
    contractWeight d K s(u, v) = if u ∈ K ∧ v ∈ K then 0 else d s(u, v) := by
  classical
  simp only [contractWeight]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd ⟨h1 u (Sym2.mem_mk_left u v), h1 v (Sym2.mem_mk_right u v)⟩ h2
  · exfalso; refine h1 fun x hx => ?_
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact h3.1; exact h3.2]
  · rfl

theorem contractWeight_nonneg {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e) (K : Finset R) (e : Sym2 R) :
    0 ≤ contractWeight d K e := by
  dsimp only [contractWeight]; split_ifs <;> [exact le_rfl; exact hd e]

theorem contractWeight_le {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e) (K : Finset R) (e : Sym2 R) :
    contractWeight d K e ≤ d e := by
  dsimp only [contractWeight]; split_ifs <;> [exact hd e; exact le_rfl]

theorem contractWeight_scale (d : Sym2 R → ℝ) (K : Finset R) (α : ℝ) :
    contractWeight (fun e => α * d e) K = fun e => α * contractWeight d K e := by
  funext e; dsimp only [contractWeight]; split_ifs <;> ring

/-- The drop $\mathrm{drop}_T(K; d) := \mathrm{mtst}(d) - \mathrm{mtst}(d / K)$
(`main.tex:1956`). -/
noncomputable def drop (d : Sym2 R → ℝ) (K : Finset R) : ℝ :=
  mtstCost d - mtstCost (contractWeight d K)

theorem drop_eq_sub (d : Sym2 R → ℝ) (K : Finset R) :
    drop d K = mtstCost d - mtstCost (contractWeight d K) := by rfl

theorem drop_nonneg [Finite R] [Nonempty R] {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e) (K : Finset R) :
    0 ≤ drop d K := by
  rw [drop_eq_sub]; linarith [mtstCost_mono (contractWeight_le hd K)]

theorem drop_scale [Finite R] [Nonempty R] {d : Sym2 R → ℝ} {α : ℝ} (hα : 0 ≤ α) (K : Finset R) :
    drop (fun e => α * d e) K = α * drop d K := by
  rw [drop_eq_sub, drop_eq_sub, mtstCost_scale hα, contractWeight_scale, mtstCost_scale hα]; ring

theorem drop_eq_zero_of_zero_on {d : Sym2 R → ℝ} {K : Finset R}
    (hK0 : ∀ u ∈ K, ∀ v ∈ K, d s(u, v) = 0) : drop d K = 0 := by
  classical
  have heq : contractWeight d K = d := by
    funext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [contractWeight_mk]
      split_ifs with h <;> [exact (hK0 u h.1 v h.2).symm; rfl]
  simp [drop, heq]

/-- The gain $\mathrm{gain}_T(K; d, C) := \mathrm{drop}(d, K) - C_K$ (`main.tex:1957`). -/
noncomputable def gain (d : Sym2 R → ℝ) (C : Finset R → ℝ) (K : Finset R) : ℝ :=
  drop d K - C K

theorem gain_eq_sub (d : Sym2 R → ℝ) (C : Finset R → ℝ) (K : Finset R) :
    gain d C K = drop d K - C K := by rfl

/-- The terminal MST under weights `d` is *gainless* with respect to hyperedge family `𝒦` and costs
`C` if $\mathrm{gain}(K) \le 0$ for every $K \in \mathcal{K}$ (`main.tex:1958-1959`). -/
def IsGainless (d : Sym2 R → ℝ) (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) : Prop :=
  ∀ K ∈ 𝒦, gain d C K ≤ 0

theorem isGainless_iff (d : Sym2 R → ℝ) (𝒦 : Finset (Finset R)) (C : Finset R → ℝ) :
    IsGainless d 𝒦 C ↔ ∀ K ∈ 𝒦, drop d K ≤ C K := by
  simp only [IsGainless, gain, sub_nonpos]

/-- Terminal-terminal edge cost restriction of a `SteinerInstance`. -/
def SteinerInstance.termCost {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) : Sym2 inst.Terminal → ℝ :=
  fun e => inst.cost (Sym2.map Subtype.val e)

theorem SteinerInstance.termCost_mk {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) (u v : inst.Terminal) :
    inst.termCost s(u, v) = inst.cost s(u.1, v.1) := by rfl

theorem SteinerInstance.termCost_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) (e : Sym2 inst.Terminal) : 0 ≤ inst.termCost e :=
  inst.cost_nonneg _

end MTSTDefs

/-! ### Kruskal primal-dual theorem and Theorem `thm:locopt` (Appendix B) -/

section KruskalDual

variable {R : Type*}

/-- Connected-components partition induced by a simple graph `G`. -/
private def connPartition (G : SimpleGraph R) : Setoid R where
  r := G.Reachable
  iseqv := ⟨SimpleGraph.Reachable.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

private theorem connPartition_bot : connPartition (⊥ : SimpleGraph R) = ⊥ := by
  ext u v
  simp only [Setoid.bot_def]
  constructor
  · rintro ⟨w⟩
    cases w with
    | nil => rfl
    | cons h _ => exact h.elim
  · rintro rfl; exact SimpleGraph.Reachable.refl u

private theorem connPartition_eq_top_of_connected {G : SimpleGraph R} (hG : G.Connected) :
    connPartition G = ⊤ := by
  ext u v
  simp only [Setoid.top_def]
  exact ⟨fun _ => trivial, fun _ => hG u v⟩

private theorem connPartition_fromEdgeSet_insert [DecidableEq R] (S : Finset (Sym2 R))
    (u v : R) (hne : u ≠ v) :
    connPartition (SimpleGraph.fromEdgeSet (insert s(u, v) S : Set (Sym2 R))) =
      mergePartition (connPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 R)))) {u, v} := by
  let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 R))
  let G' := SimpleGraph.fromEdgeSet (insert s(u, v) S : Set (Sym2 R))
  have hG_le : G ≤ G' := SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _)
  have huv_adj : G'.Adj u v := by
    rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, hne⟩
  apply le_antisymm
  · intro x y ⟨w⟩
    induction w with
    | nil => exact (mergePartition (connPartition G) {u, v}).refl _
    | @cons a b c hab _ ih =>
      have hab' : (mergePartition (connPartition G) {u, v}).r a b := by
        rw [SimpleGraph.fromEdgeSet_adj] at hab
        rcases hab.1 with hEq | hmem
        · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (cliqueSetoid_le_mergePartition _ _)
              ((cliqueSetoid_rel_iff _ _ _).mpr (Or.inr ⟨by simp, by simp⟩))
          · exact (cliqueSetoid_le_mergePartition _ _)
              ((cliqueSetoid_rel_iff _ _ _).mpr (Or.inr ⟨by simp, by simp⟩))
        · have hadjG : G.Adj a b := by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨hmem, hab.2⟩
          exact (le_mergePartition _ _) hadjG.reachable
      exact (mergePartition (connPartition G) {u, v}).trans hab' ih
  · rw [mergePartition_le_iff]
    refine ⟨fun a b h => h.mono hG_le, fun a ha b hb => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact huv_adj.reachable
    · exact (G'.adj_symm huv_adj).reachable
    · exact SimpleGraph.Reachable.refl _

/-- Any connected graph `H` on `R` crosses every partition `τ : Setoid R` at least `rank τ - 1`
times. -/
private theorem rank_sub_one_le_sum_edgeFinset_rc [Finite R] [DecidableEq R] [Nonempty R]
    {H : SimpleGraph R} [Fintype H.edgeSet] (hH : H.Connected) (τ : Setoid R) :
    rank τ - 1 ≤ ∑ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun u v => rankContrib τ ({u, v} : Finset R),
        fun u v => by dsimp only; rw [Finset.pair_comm]⟩ e := by
  classical
  have hstep : ∀ (S : Finset (Sym2 R)),
      rank τ ≤ rank (τ ⊔ connPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 R)))) +
        ∑ e ∈ S, Sym2.lift ⟨fun u v => rankContrib τ ({u, v} : Finset R),
          fun u v => by dsimp only; rw [Finset.pair_comm]⟩ e := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : SimpleGraph.fromEdgeSet ((∅ : Finset (Sym2 R)) : Set (Sym2 R)) = ⊥ := by
        ext u v; simp
      rw [this, connPartition_bot, sup_bot_eq, Finset.sum_empty, add_zero]
    | insert e S he ih =>
      rw [Finset.sum_insert he]
      induction e using Sym2.ind with
      | _ u v =>
        by_cases huv : u = v
        · subst huv
          have heq : SimpleGraph.fromEdgeSet ((insert s(u, u) S : Finset (Sym2 R)) : Set (Sym2 R)) =
              SimpleGraph.fromEdgeSet (S : Set (Sym2 R)) := by
            ext a b
            simp only [SimpleGraph.fromEdgeSet_adj, Finset.coe_insert, Set.mem_insert_iff,
              Finset.mem_coe, Sym2.eq_iff]
            exact ⟨fun ⟨h, hne⟩ => ⟨h.resolve_left (fun h' => h'.elim
              (fun ⟨h1, h2⟩ => hne (h1.trans h2.symm))
              (fun ⟨h1, h2⟩ => hne (h1.trans h2.symm))), hne⟩,
              fun ⟨h, hne⟩ => ⟨Or.inr h, hne⟩⟩
          rw [heq]; omega
        · have hconn_ins :
              τ ⊔ connPartition (SimpleGraph.fromEdgeSet
                  ((insert s(u, v) S : Finset (Sym2 R)) : Set (Sym2 R))) =
                mergePartition
                  (τ ⊔ connPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 R)))) {u, v} := by
            rw [Finset.coe_insert, connPartition_fromEdgeSet_insert S u v huv,
              mergePartition_eq_sup, mergePartition_eq_sup, sup_assoc]
          have hdrop := rankContrib_eq_rank_sub_merge
            (τ ⊔ connPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 R)))) ({u, v} : Finset R)
          have hrc_le := rankContrib_mono_left
            (le_sup_left : τ ≤ τ ⊔ connPartition (SimpleGraph.fromEdgeSet (S : Set (Sym2 R))))
            ({u, v} : Finset R)
          rw [hconn_ins]; simp only [Sym2.lift_mk]; omega
  have hH_eq : SimpleGraph.fromEdgeSet (H.edgeFinset : Set (Sym2 R)) = H := by
    ext a b; simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]; exact ⟨fun h => h.1, fun h => ⟨h, H.ne_of_adj h⟩⟩
  have hbound := hstep H.edgeFinset
  rw [hH_eq, connPartition_eq_top_of_connected hH, sup_top_eq, rank_eq_one_iff.mpr rfl] at hbound
  omega

/-- Weak duality for Fulkerson's spanning-tree dual `(M_D)` (`eq:d-sp`, `main.tex:2505-2510`). -/
private theorem objPD_le_edgeWeightSum_of_dual [Finite R] [DecidableEq R] [Nonempty R]
    {H : SimpleGraph R} (hH : H.Connected) {d : Sym2 R → ℝ} {y : Setoid R → ℝ}
    [Fintype (Setoid R)] (hy_nn : ∀ τ, 0 ≤ y τ)
    (hy_edge : ∀ u v : R, H.Adj u v →
      ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤ d s(u, v)) :
    objPD y ≤ SimpleGraph.edgeWeightSum H d := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let rcE : Setoid R → Sym2 R → ℝ := fun τ e =>
    Sym2.lift ⟨fun u v => (rankContrib τ ({u, v} : Finset R) : ℝ),
      fun u v => by dsimp only; rw [Finset.pair_comm]⟩ e
  rw [objPD_eq_sum, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  calc ∑ τ : Setoid R, ((rank τ : ℝ) - 1) * y τ
      ≤ ∑ τ : Setoid R, (∑ e ∈ H.edgeFinset, rcE τ e) * y τ := by
        refine Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_right ?_ (hy_nn τ)
        have h1 : (1 : ℕ) ≤ rank τ := rank_pos τ
        have hnat := rank_sub_one_le_sum_edgeFinset_rc hH τ
        have hcast : ((rank τ - 1 : ℕ) : ℝ) ≤
            ((∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun u v => rankContrib τ ({u, v} : Finset R),
              fun u v => by dsimp only; rw [Finset.pair_comm]⟩ e : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_sum] at hcast
        refine hcast.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
        induction e using Sym2.ind with
        | _ u v => rfl
    _ = ∑ e ∈ H.edgeFinset, ∑ τ : Setoid R, y τ * rcE τ e := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ => mul_comm _ _
    _ ≤ ∑ e ∈ H.edgeFinset, d e := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v => exact hy_edge u v he

/-- Tree edge-swap: deleting a separating edge `e'` from a tree `T` and inserting `s(a, b)`
yields a spanning tree `T'` with `T'.edgeSet = insert s(a, b) (T.edgeSet \ {e'})`. -/
private theorem exists_spanningTree_swap [Finite R] [Nonempty R]
    {T : SimpleGraph R} (hT : T.IsTree) {a b : R} (hab : a ≠ b) {e' : Sym2 R}
    (he' : e' ∈ T.edgeSet) (hsep : ¬(T.deleteEdges {e'}).Reachable a b)
    (hnot : s(a, b) ∉ T.edgeSet) :
    ∃ T' : SimpleGraph R, SimpleGraph.IsSpanningTree ⊤ T' ∧
      T'.edgeSet = insert s(a, b) (T.edgeSet \ {e'}) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let Tdel := T.deleteEdges {e'}
  let S : Finset R := Finset.univ.filter fun x => Tdel.Reachable a x
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl a⟩
  have hbS : b ∉ S := fun h => hsep (Finset.mem_filter.mp h).2
  induction e' using Sym2.ind with
  | _ u v =>
    have huv_sep : (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := by
      have hcross : ∀ {x y : R} (p : T.Walk x y), x ∈ S → y ∉ S →
          (u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S) := by
        intro x y p
        induction p with
        | nil => intro hx hy; exact absurd hx hy
        | @cons x z w hxz _ ih =>
          intro hx hw
          by_cases hzS : z ∈ S
          · exact ih hzS hw
          · have heq_uv : s(x, z) = s(u, v) := by
              by_contra hne_e
              exact hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hx).2.trans
                  (SimpleGraph.deleteEdges_adj.mpr ⟨hxz, hne_e⟩).reachable⟩)
            rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hx, hzS⟩
            · exact Or.inr ⟨hzS, hx⟩
      obtain ⟨p⟩ := hT.connected a b
      exact hcross p haS hbS
    have hTdel_out : ∀ y : R, y ∉ S →
        ∃ w₀, w₀ ∉ S ∧ (w₀ = u ∨ w₀ = v) ∧ Tdel.Reachable w₀ y := by
      intro y hyS
      obtain ⟨p⟩ := hT.connected y a
      have hwalk : ∀ {x₀ z₀ : R} (q : T.Walk x₀ z₀), x₀ ∉ S → z₀ ∈ S →
          ∃ w₀, w₀ ∉ S ∧ (w₀ = u ∨ w₀ = v) ∧ Tdel.Reachable w₀ x₀ := by
        intro x₀ z₀ q
        induction q with
        | nil => intro hx hz; exact absurd hz hx
        | @cons x₀ y₀ z₀ hxy _ ih =>
          intro hx hz
          by_cases hy : y₀ ∈ S
          · have heq_uv : s(x₀, y₀) = s(u, v) := by
              by_contra hne_e
              exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hy).2.trans
                  (Tdel.adj_symm (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hne_e⟩)).reachable⟩)
            have hx_uv : x₀ = u ∨ x₀ = v := by
              rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
            exact ⟨x₀, hx, hx_uv, SimpleGraph.Reachable.refl x₀⟩
          · have hne_uv : s(x₀, y₀) ≠ s(u, v) := fun hEq => by
              rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases huv_sep with ⟨huS, _⟩ | ⟨_, hvS⟩
              · exact hx huS
              · exact hy hvS
              · exact hy huS
              · exact hx hvS
            obtain ⟨w₀, hw₀_not, hw₀_uv, hw₀_reach⟩ := ih hy hz
            exact ⟨w₀, hw₀_not, hw₀_uv, hw₀_reach.trans
              (Tdel.adj_symm (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, hne_uv⟩)).reachable⟩
      exact hwalk p hyS haS
    let T' : SimpleGraph R := Tdel ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
    have hT'_conn : T'.Connected := by
      have hreach_ab : ∀ x : R, Tdel.Reachable a x ∨ Tdel.Reachable b x := by
        intro x
        by_cases hxS : x ∈ S
        · exact Or.inl (Finset.mem_filter.mp hxS).2
        · obtain ⟨wb, hwb_not, hwb_uv, hwb_reach⟩ := hTdel_out b hbS
          obtain ⟨wx, hwx_not, hwx_uv, hwx_reach⟩ := hTdel_out x hxS
          have hweq : wb = wx := by
            rcases hwb_uv with rfl | rfl <;> rcases hwx_uv with rfl | rfl
            · rfl
            · rcases huv_sep with ⟨huS, _⟩ | ⟨_, hvS⟩
              · exact absurd huS hwb_not
              · exact absurd hvS hwx_not
            · rcases huv_sep with ⟨huS, _⟩ | ⟨_, hvS⟩
              · exact absurd huS hwx_not
              · exact absurd hvS hwb_not
            · rfl
          exact Or.inr (hwb_reach.symm.trans (hweq ▸ hwx_reach))
      have hab_adj : T'.Adj a b :=
        Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_singleton _, hab⟩)
      have hto_a : ∀ x : R, T'.Reachable a x := fun x =>
        (hreach_ab x).elim (fun h => h.mono le_sup_left)
          (fun h => hab_adj.reachable.trans (h.mono le_sup_left))
      exact SimpleGraph.Connected.mk fun x y => (hto_a x).symm.trans (hto_a y)
    have hedge_T' : T'.edgeSet = insert s(a, b) (T.edgeSet \ {s(u, v)}) := by
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      induction e using Sym2.ind with
      | _ x y =>
        simp only [T', Tdel, SimpleGraph.mem_edgeSet, SimpleGraph.sup_adj,
          SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨hEq, _⟩)
          · exact Or.inr ⟨h1, h2⟩
          · exact Or.inl hEq
        · rintro (hEq | ⟨h1, hne⟩)
          · refine Or.inr ⟨hEq, fun hxy => ?_⟩
            subst hxy
            rcases Sym2.eq_iff.mp hEq with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · exact hab h
            · exact hab h.symm
          · exact Or.inl ⟨h1, hne⟩
    have hedgeF_T' : T'.edgeFinset = insert s(a, b) (T.edgeFinset.erase s(u, v)) := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, hedge_T', Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset]
      simp [and_comm]
    have hT'_card : Nat.card T'.edgeSet + 1 = Nat.card R := by
      have hT_card := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
      rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hT_card ⊢
      rw [hedgeF_T', Finset.card_insert_of_notMem,
        Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr he')]
      · have hpos : 1 ≤ T.edgeFinset.card :=
          Finset.one_le_card.mpr ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr he'⟩
        omega
      · intro hIn
        exact hnot (SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase hIn))
    exact ⟨T', ⟨le_top, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT'_conn, hT'_card⟩⟩,
      hedge_T'⟩

/-- MST cycle property: every edge `e'` separating `a` and `b` in an MST `T` satisfies
`d e' ≤ d s(a, b)`. -/
private theorem mst_cycle_property [Finite R] [Nonempty R] {d : Sym2 R → ℝ} {T : SimpleGraph R}
    (hT : SimpleGraph.IsMST ⊤ d T) {a b : R} (hab : a ≠ b) {e' : Sym2 R}
    (he' : e' ∈ T.edgeSet) (hsep : ¬(T.deleteEdges {e'}).Reachable a b) :
    d e' ≤ d s(a, b) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  by_cases hEq : s(a, b) = e'
  · rw [hEq]
  · have hnot : s(a, b) ∉ T.edgeSet := fun hIn =>
      hsep (SimpleGraph.deleteEdges_adj.mpr ⟨hIn, hEq⟩).reachable
    obtain ⟨T', hT'_span, hedge_T'⟩ := exists_spanningTree_swap hT.1.2 hab he' hsep hnot
    have hedgeF_T' : T'.edgeFinset = insert s(a, b) (T.edgeFinset.erase e') := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, hedge_T', Finset.mem_insert, Finset.mem_erase,
        SimpleGraph.mem_edgeFinset]
      simp [and_comm]
    have hle := hT.2 T' hT'_span
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
      hedgeF_T', Finset.sum_insert (fun h => hnot (SimpleGraph.mem_edgeFinset.mp
        (Finset.mem_of_mem_erase h)))] at hle
    have hsplit := Finset.add_sum_erase T.edgeFinset d (SimpleGraph.mem_edgeFinset.mpr he')
    linarith

/-- Sort a finite set by a real-valued key in nondecreasing order. -/
private theorem exists_sorted_list {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = s ∧
      ∀ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i ≤ j → w l[i] ≤ w l[j] := by
  induction hn : s.card generalizing s with
  | zero =>
    exact ⟨[], List.nodup_nil, by simp [Finset.card_eq_zero.mp hn], fun _ _ hi => by simp at hi⟩
  | succ k ih =>
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image s w (Finset.card_pos.mp (by omega))
    obtain ⟨l, hnd, hfin, hord⟩ := ih (s.erase x) (by rw [Finset.card_erase_of_mem hx, hn]; omega)
    refine ⟨x :: l, List.nodup_cons.mpr ⟨fun hx_l =>
      (Finset.mem_erase.mp (hfin ▸ List.mem_toFinset.mpr hx_l)).1 rfl, hnd⟩,
      by rw [List.toFinset_cons, hfin, Finset.insert_erase hx], fun i j hi hj hij => ?_⟩
    cases i with
    | zero =>
      cases j with
      | zero => exact le_rfl
      | succ j' =>
        have hj' : j' < l.length := by simpa using hj
        simpa using hmin l[j'] (Finset.mem_of_mem_erase
          (hfin ▸ List.mem_toFinset.mpr (List.getElem_mem hj')))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' => exact hord i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- Discrete Abel summation identity. -/
private theorem sum_abel_mst (a b : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (a (j + 1) - a j) * b j =
      a n * b n - a 0 * b 0 + ∑ j ∈ Finset.range n, a (j + 1) * (b j - b (j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

/-- Merging two vertices `u, v` changes `rankContrib π K` by at most `1`, and by `1` iff `u` and
`v` lie in distinct parts of `π` that both intersect `K`. -/
private theorem rankContrib_merge_pair [DecidableEq R] (π : Setoid R) (K : Finset R) (u v : R) :
    rankContrib (mergePartition π {u, v}) K ≤ rankContrib π K ∧
    rankContrib π K ≤ rankContrib (mergePartition π {u, v}) K + 1 ∧
    (rankContrib (mergePartition π {u, v}) K < rankContrib π K ↔
      ¬π.r u v ∧ Quotient.mk π u ∈ touchedParts π K ∧ Quotient.mk π v ∈ touchedParts π K) := by
  classical
  let σ := mergePartition π {u, v}
  let f : Quotient π → Quotient σ := Setoid.map_of_le (le_mergePartition π {u, v})
  have hrel : ∀ a b : R, σ.r a b ↔
      π.r a b ∨ ((π.r a u ∨ π.r a v) ∧ (π.r b u ∨ π.r b v)) := by
    intro a b
    rw [mergePartition_rel_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  have hf_eq : ∀ c₁ c₂ : Quotient π, f c₁ = f c₂ ↔
      c₁ = c₂ ∨ ((c₁ = Quotient.mk π u ∨ c₁ = Quotient.mk π v) ∧
        (c₂ = Quotient.mk π u ∨ c₂ = Quotient.mk π v)) := by
    intro c₁ c₂
    obtain ⟨a, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep c₂
    constructor
    · intro h
      rcases (hrel a b).mp (Quotient.exact h) with hab | ⟨ha, hb⟩
      · exact Or.inl (Quotient.sound hab)
      · exact Or.inr ⟨ha.imp Quotient.sound Quotient.sound, hb.imp Quotient.sound Quotient.sound⟩
    · rintro (h | ⟨ha, hb⟩)
      · exact congrArg f h
      · exact Quotient.sound ((hrel a b).mpr
          (Or.inr ⟨ha.imp Quotient.exact Quotient.exact, hb.imp Quotient.exact Quotient.exact⟩))
  have himg : touchedParts σ K = (touchedParts π K).image f := by
    ext c
    simp only [mem_touchedParts, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨Quotient.mk π x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  let T := touchedParts π K
  by_cases hcond : ¬π.r u v ∧ Quotient.mk π u ∈ T ∧ Quotient.mk π v ∈ T
  · obtain ⟨huv_nr, huT, hvT⟩ := hcond
    have hq_ne : Quotient.mk π u ≠ Quotient.mk π v := fun h => huv_nr (Quotient.exact h)
    have hf_uv : f (Quotient.mk π u) = f (Quotient.mk π v) :=
      (hf_eq _ _).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
    have hEq_img : T.image f = (T.erase (Quotient.mk π v)).image f := by
      ext c
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨q, hqT, rfl⟩
        by_cases hqv : q = Quotient.mk π v
        · subst hqv; exact ⟨Quotient.mk π u, ⟨hq_ne, huT⟩, hf_uv⟩
        · exact ⟨q, ⟨hqv, hqT⟩, rfl⟩
      · rintro ⟨q, ⟨_, hqT⟩, rfl⟩; exact ⟨q, hqT, rfl⟩
    have hinj : Set.InjOn f (T.erase (Quotient.mk π v) : Set (Quotient π)) := by
      intro c₁ h₁ c₂ h₂ hEq
      have h1_ne : c₁ ≠ Quotient.mk π v := (Finset.mem_erase.mp h₁).1
      have h2_ne : c₂ ≠ Quotient.mk π v := (Finset.mem_erase.mp h₂).1
      rcases (hf_eq c₁ c₂).mp hEq with h | ⟨h1, h2⟩
      · exact h
      · exact (h1.resolve_right h1_ne).trans (h2.resolve_right h2_ne).symm
    have hT2 : 2 ≤ T.card := by
      have hsub : ({Quotient.mk π u, Quotient.mk π v} : Finset (Quotient π)) ⊆ T := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact huT
        · exact (Finset.mem_singleton.mp hq) ▸ hvT
      calc 2 = ({Quotient.mk π u, Quotient.mk π v} : Finset (Quotient π)).card :=
            (Finset.card_pair hq_ne).symm
        _ ≤ T.card := Finset.card_le_card hsub
    have hcard_eq : (touchedParts (mergePartition π {u, v}) K).card + 1 =
        (touchedParts π K).card := by
      change (touchedParts σ K).card + 1 = T.card
      rw [himg, hEq_img, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hvT]
      omega
    have hT2' : 2 ≤ (touchedParts π K).card := hT2
    rw [rankContrib_eq_card_touchedParts_sub_one, rankContrib_eq_card_touchedParts_sub_one]
    exact ⟨by omega, by omega, ⟨fun _ => ⟨huv_nr, huT, hvT⟩, fun _ => by omega⟩⟩
  · have hinj : Set.InjOn f (T : Set (Quotient π)) := by
      intro c₁ h₁ c₂ h₂ hEq
      rcases (hf_eq c₁ c₂).mp hEq with h | ⟨ha, hb⟩
      · exact h
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · by_cases huv_r : π.r u v
          · exact Quotient.sound huv_r
          · exact absurd ⟨huv_r, h₁, h₂⟩ hcond
        · by_cases huv_r : π.r u v
          · exact (Quotient.sound huv_r).symm
          · exact absurd ⟨huv_r, h₂, h₁⟩ hcond
        · rfl
    have hcard_eq : (touchedParts (mergePartition π {u, v}) K).card = (touchedParts π K).card := by
      change (touchedParts σ K).card = T.card
      rw [himg, Finset.card_image_of_injOn hinj]
    rw [rankContrib_eq_card_touchedParts_sub_one, rankContrib_eq_card_touchedParts_sub_one,
      hcard_eq]
    exact ⟨le_rfl, Nat.le_succ _, ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hcond⟩⟩

/-- **Kruskal Primal-Dual Package on `(⊤ : SimpleGraph R, d)`** (Appendix B,
`main.tex:2514-2569`), simultaneously providing the dual `y`, contracted dual `y_K`, and bottleneck
edge characterization for Theorem `thm:locopt` and the Contraction Lemma. -/
private theorem kruskal_dual_package [Finite R] [DecidableEq R] [Nonempty R]
    {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e) [Fintype (Setoid R)] :
    ∃ (T : SimpleGraph R) (y : Setoid R → ℝ),
      SimpleGraph.IsMST ⊤ d T ∧
      (∀ τ, 0 ≤ y τ) ∧
      objPD y = mtstCost d ∧
      (∀ u v : R, u ≠ v →
        ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤ d s(u, v)) ∧
      (∀ u v : R, u ≠ v → ∃ e' ∈ T.edgeSet, ¬(T.deleteEdges {e'}).Reachable u v ∧
        ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ) = d e') ∧
      (∀ K : Finset R, K.Nonempty →
        (∑ τ : Setoid R, y τ * (rankContrib τ K : ℝ) = drop d K) ∧
        ∃ yK : Setoid R → ℝ,
          (∀ τ, 0 ≤ yK τ) ∧
          objPD yK = mtstCost (contractWeight d K) ∧
          (∀ u v : R, u ≠ v →
            ∑ τ : Setoid R, yK τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤
              contractWeight d K s(u, v)) ∧
          (∀ u v : R, u ≠ v →
            ∑ τ : Setoid R, yK τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤
              ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ))) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨T, hT, hT_cost⟩ := exists_isMST_top d
  obtain ⟨l, hl_nd, hl_fin, hl_ord⟩ := exists_sorted_list T.edgeFinset d
  let m := l.length
  let E : ℕ → Finset (Sym2 R) := fun j => (l.take j).toFinset
  let G : ℕ → SimpleGraph R := fun j => SimpleGraph.fromEdgeSet (E j : Set (Sym2 R))
  let π : ℕ → Setoid R := fun j => connPartition (G j)
  have hE_zero : E 0 = ∅ := by simp [E]
  have hE_m : E m = T.edgeFinset := by simp [E, m, hl_fin]
  have hE_succ : ∀ j (hj : j < m), E (j + 1) = insert l[j] (E j) := fun j hj => by
    dsimp only [E]
    rw [List.take_succ_eq_append_getElem hj, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil]
    ext e; simp [or_comm]
  have hE_sub : ∀ j, E j ⊆ T.edgeFinset := fun j e he => by
    rw [← hl_fin, List.mem_toFinset]
    exact List.mem_of_mem_take (List.mem_toFinset.mp he)
  have hG_le : ∀ j, G j ≤ T := fun j u v huv => by
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact SimpleGraph.mem_edgeFinset.mp (hE_sub j huv.1)
  have hG_m : G m = T := by
    ext u v
    simp only [G, hE_m, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, T.ne_of_adj h⟩⟩
  have hπ_zero : π 0 = ⊥ := by
    have : G 0 = ⊥ := by ext u v; simp [G, hE_zero]
    rw [show π 0 = connPartition (G 0) from rfl, this, connPartition_bot]
  have hπ_m : π m = ⊤ := by
    rw [show π m = connPartition (G m) from rfl, hG_m]
    exact connPartition_eq_top_of_connected hT.1.2.connected
  have hl_mem_T : ∀ j (hj : j < m), l[j] ∈ T.edgeSet := fun j hj =>
    SimpleGraph.mem_edgeFinset.mp (hl_fin ▸ List.mem_toFinset.mpr (List.getElem_mem hj))
  have hl_not_E : ∀ j (hj : j < m), l[j] ∉ E j := fun j hj hIn => by
    rw [List.mem_toFinset] at hIn
    obtain ⟨k, hk, hEq⟩ := List.getElem_of_mem hIn
    have hk_j : k < j := by have := List.length_take_le j l; omega
    have hk_m : k < m := by omega
    have hEq' : l[k] = l[j] := by simpa using hEq
    have hkj : (⟨k, hk_m⟩ : Fin l.length) = ⟨j, hj⟩ :=
      List.nodup_iff_injective_getElem.mp hl_nd hEq'
    have : k = j := congrArg Fin.val hkj
    omega
  have hG_le_del : ∀ j (hj : j < m), G j ≤ T.deleteEdges {l[j]} := fun j hj u v huv => by
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hG_le j huv, fun hEq => ?_⟩
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact hl_not_E j hj (hEq ▸ huv.1)
  have htree_del_sep : ∀ {u v : R}, T.Adj u v → ¬(T.deleteEdges {s(u, v)}).Reachable u v := by
    intro u v huv ⟨w⟩
    let p := w.toPath
    have hp_T : (p.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).IsPath :=
      SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Walk.support_map])
    have hedge_path : (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [T.ne_of_adj huv])
    have huniq := congrArg Subtype.val
      ((hT.1.2.isAcyclic.subsingleton_path u v).elim ⟨_, hp_T⟩ ⟨_, hedge_path⟩)
    have hlen := congrArg SimpleGraph.Walk.length huniq
    simp only [SimpleGraph.Walk.length_map, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil] at hlen
    cases hp_eq : p.1 with
    | nil => simp [hp_eq] at hlen
    | @cons _ z _ h1 rest =>
      cases rest with
      | nil => exact (SimpleGraph.deleteEdges_adj.mp h1).2 rfl
      | cons _ _ => simp [hp_eq] at hlen
  have hπ_step : ∀ j (hj : j < m),
      rank (π (j + 1)) + 1 = rank (π j) ∧
      ∀ K : Finset R,
        rankContrib (π (j + 1)) K ≤ rankContrib (π j) K ∧
        rankContrib (π j) K ≤ rankContrib (π (j + 1)) K + 1 ∧
        (rankContrib (π (j + 1)) K < rankContrib (π j) K ↔
          ∃ u v, l[j] = s(u, v) ∧ Quotient.mk (π j) u ∈ touchedParts (π j) K ∧
            Quotient.mk (π j) v ∈ touchedParts (π j) K) := by
    intro j hj
    have hmemT := hl_mem_T j hj
    obtain ⟨⟨u, v⟩, huv_rep⟩ := Quot.exists_rep l[j]
    have huv_eq : l[j] = s(u, v) := huv_rep.symm
    have huv_T : T.Adj u v := by rwa [huv_eq] at hmemT
    have hne : u ≠ v := T.ne_of_adj huv_T
    have hπ_succ : π (j + 1) = mergePartition (π j) {u, v} := by
      dsimp only [π, G]
      rw [hE_succ j hj, huv_eq, Finset.coe_insert]
      exact connPartition_fromEdgeSet_insert (E j) u v hne
    have hnr : ¬(π j).r u v := fun hreach =>
      htree_del_sep huv_T (hreach.mono (huv_eq ▸ hG_le_del j hj))
    have hrc_uv : rankContrib (π j) ({u, v} : Finset R) = 1 := by
      rw [rankContrib_eq_card_touchedParts_sub_one, touchedParts_eq_image, Finset.image_insert,
        Finset.image_singleton, Finset.card_pair (fun h => hnr (Quotient.exact h))]
    refine ⟨by rw [hπ_succ, ← hrc_uv]; exact rankContrib_eq_rank_sub_merge (π j) {u, v},
      fun K => ?_⟩
    rw [hπ_succ]
    obtain ⟨h1, h2, h3⟩ := rankContrib_merge_pair (π j) K u v
    refine ⟨h1, h2, h3.trans ⟨fun ⟨_, huK, hvK⟩ => ⟨u, v, huv_eq, huK, hvK⟩, ?_⟩⟩
    rintro ⟨u', v', hEq', hu'K, hv'K⟩
    rcases Sym2.eq_iff.mp (huv_eq.symm.trans hEq') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hnr, hu'K, hv'K⟩
    · exact ⟨hnr, hv'K, hu'K⟩
  let w' : ℕ → ℝ := fun j => if h : 0 < j ∧ j ≤ m then d l[j - 1] else 0
  have hw'_zero : w' 0 = 0 := by simp [w']
  have hw'_succ : ∀ j (hj : j < m), w' (j + 1) = d l[j] := fun j hj => by
    have hc : 0 < j + 1 ∧ j + 1 ≤ m := ⟨by omega, by omega⟩
    simp only [w', hc, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  have hw'_mono : ∀ j < m, w' j ≤ w' (j + 1) := by
    intro j hj
    cases j with
    | zero => rw [hw'_zero, hw'_succ 0 hj]; exact hd _
    | succ k =>
      rw [hw'_succ k (by omega), hw'_succ (k + 1) hj]
      exact hl_ord k (k + 1) _ _ (by omega)
  let y : Setoid R → ℝ := fun τ => ∑ j ∈ Finset.range m, if π j = τ then w' (j + 1) - w' j else 0
  have hy_nn : ∀ τ, 0 ≤ y τ := fun τ => Finset.sum_nonneg fun j hj => by
    split_ifs
    · linarith [hw'_mono j (Finset.mem_range.mp hj)]
    · exact le_rfl
  have hsum_y : ∀ f : Setoid R → ℝ,
      ∑ τ : Setoid R, y τ * f τ = ∑ j ∈ Finset.range m, (w' (j + 1) - w' j) * f (π j) := by
    intro f
    simp_rw [y, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum_d_list : ∑ j ∈ Finset.range m, d (l.getD j (Sym2.diag (Classical.arbitrary R))) =
      mtstCost d := by
    have hlist : ∀ (s : List (Sym2 R)),
        (s.map d).sum =
          ∑ j ∈ Finset.range s.length, d (s.getD j (Sym2.diag (Classical.arbitrary R))) := by
      intro s
      induction s with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih, add_comm]
        simp [List.getD]
    rw [← hT_cost, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, ← hl_fin, List.sum_toFinset _ hl_nd]
    exact (hlist l).symm
  have hobj_y : objPD y = mtstCost d := by
    rw [objPD_eq_sum]
    have hcomm : ∑ τ : Setoid R, ((rank τ : ℝ) - 1) * y τ =
        ∑ τ : Setoid R, y τ * ((rank τ : ℝ) - 1) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, hsum_y, sum_abel_mst w' (fun j => (rank (π j) : ℝ) - 1) m, hw'_zero, zero_mul,
      sub_zero, rank_eq_one_iff.mpr hπ_m, Nat.cast_one, sub_self, mul_zero, zero_add, ← hsum_d_list]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m := Finset.mem_range.mp hj
    have hstep := (hπ_step j hj').1
    have hcast : (rank (π (j + 1)) : ℝ) + 1 = (rank (π j) : ℝ) := by exact_mod_cast hstep
    have hdiff : ((rank (π j) : ℝ) - 1) - ((rank (π (j + 1)) : ℝ) - 1) = 1 := by linarith
    rw [hw'_succ j hj', hdiff, mul_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rfl
  have hsum_rc : ∀ K : Finset R,
      ∑ τ : Setoid R, y τ * (rankContrib τ K : ℝ) =
        ∑ j ∈ Finset.range m,
          if rankContrib (π (j + 1)) K < rankContrib (π j) K then
            d (l.getD j (Sym2.diag (Classical.arbitrary R)))
          else 0 := by
    intro K
    rw [hsum_y, sum_abel_mst w' (fun j => (rankContrib (π j) K : ℝ)) m, hw'_zero, zero_mul,
      sub_zero, hπ_m, rankContrib_top, Nat.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m := Finset.mem_range.mp hj
    obtain ⟨hle1, hle2, _⟩ := (hπ_step j hj').2 K
    rw [hw'_succ j hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    dsimp only [Option.getD]
    split_ifs with hlt
    · have heq : rankContrib (π (j + 1)) K + 1 = rankContrib (π j) K := by omega
      have hcast : (rankContrib (π (j + 1)) K : ℝ) + 1 = (rankContrib (π j) K : ℝ) := by
        exact_mod_cast heq
      have hdiff : (rankContrib (π j) K : ℝ) - (rankContrib (π (j + 1)) K : ℝ) = 1 := by linarith
      rw [hdiff, mul_one]
    · have heq : rankContrib (π (j + 1)) K = rankContrib (π j) K := by omega
      rw [heq, sub_self, mul_zero]
  have hbottle : ∀ u v : R, u ≠ v →
      ∃ e' ∈ T.edgeSet, ¬(T.deleteEdges {e'}).Reachable u v ∧
        ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ) = d e' := by
    intro u v huv
    have hrc0 : rankContrib (π 0) ({u, v} : Finset R) = 1 := by
      rw [hπ_zero, rankContrib_bot, setRank_eq_card_sub_one, Finset.card_pair huv]
    have hrcm : rankContrib (π m) ({u, v} : Finset R) = 0 := by rw [hπ_m, rankContrib_top]
    have hex : ∃ j ∈ Finset.range m,
        rankContrib (π (j + 1)) ({u, v} : Finset R) < rankContrib (π j) ({u, v} : Finset R) := by
      by_contra hno; push Not at hno
      have hconst : ∀ j ≤ m, rankContrib (π j) ({u, v} : Finset R) = 1 := by
        intro j hj
        induction j with
        | zero => exact hrc0
        | succ k ih =>
          have h1 := ((hπ_step k (by omega)).2 ({u, v} : Finset R)).1
          have h2 := hno k (Finset.mem_range.mpr (by omega))
          have h3 := ih (by omega)
          omega
      have := hconst m le_rfl; omega
    obtain ⟨j₀, hj₀_mem, hj₀_lt⟩ := hex
    have hj₀ : j₀ < m := Finset.mem_range.mp hj₀_mem
    have huniq_drop : ∀ j ∈ Finset.range m,
        rankContrib (π (j + 1)) ({u, v} : Finset R) < rankContrib (π j) ({u, v} : Finset R) →
        j = j₀ := by
      have hmono : ∀ a b, a ≤ b → b ≤ m →
          rankContrib (π b) ({u, v} : Finset R) ≤ rankContrib (π a) ({u, v} : Finset R) := by
        intro a b hab hb
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          rw [ha0]
        | succ k ih =>
          by_cases hEq : a = k + 1
          · rw [hEq]
          · exact ((hπ_step k (by omega)).2 _).1.trans (ih (by omega) (by omega))
      intro j hj hlt
      have hj' : j < m := Finset.mem_range.mp hj
      have hrc_le1 : ∀ k ≤ m, rankContrib (π k) ({u, v} : Finset R) ≤ 1 := fun k hk =>
        (hmono 0 k (Nat.zero_le k) hk).trans (le_of_eq hrc0)
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hmono (j + 1) j₀ (by omega) (by omega)
        have := hrc_le1 j (by omega); omega
      · have := hmono (j₀ + 1) j (by omega) (by omega)
        have := hrc_le1 j₀ (by omega); omega
    have hsep : ¬(T.deleteEdges {l[j₀]}).Reachable u v := by
      have hrc_j0_1 : rankContrib (π j₀) ({u, v} : Finset R) = 1 := by
        have hle1 : rankContrib (π j₀) ({u, v} : Finset R) ≤ 1 := by
          have := rankContrib_le_setRank (π j₀) ({u, v} : Finset R)
          rw [setRank_eq_card_sub_one, Finset.card_pair huv] at this; exact this
        omega
      have hrc_j0_succ : rankContrib (π (j₀ + 1)) ({u, v} : Finset R) = 0 := by omega
      have hnr_j0 : ¬(π j₀).r u v := by
        intro hrel
        have hle : (touchedParts (π j₀) ({u, v} : Finset R)).card ≤ 1 := by
          rw [touchedParts_eq_image, Finset.image_insert, Finset.image_singleton,
            Quotient.sound hrel, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
          simp
        rw [rankContrib_eq_card_touchedParts_sub_one] at hrc_j0_1; omega
      have hr_succ : (π (j₀ + 1)).r u v := by
        have h1 := rankContrib_add_one (π := π (j₀ + 1)) (Finset.insert_nonempty u {v})
        have hcard1 : (touchedParts (π (j₀ + 1)) ({u, v} : Finset R)).card = 1 := by omega
        have hu_mem : Quotient.mk (π (j₀ + 1)) u ∈ touchedParts (π (j₀ + 1)) {u, v} :=
          mem_touchedParts.mpr ⟨u, by simp, rfl⟩
        have hv_mem : Quotient.mk (π (j₀ + 1)) v ∈ touchedParts (π (j₀ + 1)) {u, v} :=
          mem_touchedParts.mpr ⟨v, by simp, rfl⟩
        exact Quotient.exact (Finset.card_le_one.mp (le_of_eq hcard1)
          (Quotient.mk (π (j₀ + 1)) u) hu_mem (Quotient.mk (π (j₀ + 1)) v) hv_mem)
      intro ⟨w_del⟩
      obtain ⟨w_succ⟩ := hr_succ
      let p_del := w_del.toPath
      let p_succ := w_succ.toPath
      have hp_del_T :
          (p_del.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).IsPath :=
        SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Walk.support_map])
      have hp_succ_T : (p_succ.1.map (SimpleGraph.Hom.ofLE (hG_le (j₀ + 1)))).IsPath :=
        SimpleGraph.Walk.IsPath.mk' (by simp [SimpleGraph.Walk.support_map])
      have hp_eq : p_succ.1.map (SimpleGraph.Hom.ofLE (hG_le (j₀ + 1))) =
          p_del.1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)) :=
        congrArg Subtype.val
          ((hT.1.2.isAcyclic.subsingleton_path u v).elim ⟨_, hp_succ_T⟩ ⟨_, hp_del_T⟩)
      have hnot_mem_succ : l[j₀] ∉ p_succ.1.edges := by
        intro hIn
        have hIn_map : l[j₀] ∈ (p_succ.1.map (SimpleGraph.Hom.ofLE (hG_le (j₀ + 1)))).edges := by
          rw [SimpleGraph.Walk.edges_map]
          exact List.mem_map.mpr ⟨l[j₀], hIn, by induction l[j₀] using Sym2.ind with | _ x y => rfl⟩
        rw [hp_eq, SimpleGraph.Walk.edges_map] at hIn_map
        obtain ⟨e, he, heq⟩ := List.mem_map.mp hIn_map
        have he_eq : e = l[j₀] := by
          induction e using Sym2.ind with | _ x y => simpa using heq
        obtain ⟨⟨x, y⟩, hxy_rep⟩ := Quot.exists_rep l[j₀]
        have he_xy : e = s(x, y) := he_eq.trans hxy_rep.symm
        have hxy : s(x, y) ∈ p_del.1.edges := he_xy ▸ he
        exact (SimpleGraph.deleteEdges_adj.mp (p_del.1.adj_of_mem_edges hxy)).2 hxy_rep
      have htrans : ∀ {a b : R} (r : (G (j₀ + 1)).Walk a b),
          l[j₀] ∉ r.edges → (G j₀).Reachable a b := by
        intro a b r
        induction r with
        | nil => intro _; exact SimpleGraph.Reachable.refl _
        | @cons a c d hac rest ih =>
          intro hnot
          have hne_e : s(a, c) ≠ l[j₀] := fun hEq => hnot (by simp [hEq])
          have hac_E : s(a, c) ∈ E (j₀ + 1) := by
            rw [SimpleGraph.fromEdgeSet_adj] at hac; exact hac.1
          rw [hE_succ j₀ hj₀, Finset.mem_insert] at hac_E
          have hac_j0 : (G j₀).Adj a c := by
            rw [SimpleGraph.fromEdgeSet_adj]
            exact ⟨hac_E.resolve_left hne_e, (G (j₀ + 1)).ne_of_adj hac⟩
          exact hac_j0.reachable.trans (ih fun h => hnot (by simp [h]))
      exact hnr_j0 (htrans p_succ.1 hnot_mem_succ)
    refine ⟨l[j₀], hl_mem_T j₀ hj₀, hsep, ?_⟩
    rw [hsum_rc {u, v}, Finset.sum_eq_single j₀]
    · simp only [hj₀_lt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₀]
      rfl
    · intro j hj hne
      split_ifs with hlt
      · exact absurd (huniq_drop j hj hlt) hne
      · rfl
    · intro hnot; exact absurd hj₀_mem hnot
  have hy_edge : ∀ u v : R, u ≠ v →
      ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤ d s(u, v) := by
    intro u v huv
    obtain ⟨e', he', hsep, hEq⟩ := hbottle u v huv
    rw [hEq]
    exact mst_cycle_property hT huv he' hsep
  refine ⟨T, y, hT, hy_nn, hobj_y, hy_edge, hbottle, fun K _ => ?_⟩
  let σ : ℕ → Setoid R := fun j => mergePartition (π j) K
  let yK : Setoid R → ℝ := fun τ => ∑ j ∈ Finset.range m, if σ j = τ then w' (j + 1) - w' j else 0
  have hyK_nn : ∀ τ, 0 ≤ yK τ := fun τ => Finset.sum_nonneg fun j hj => by
    split_ifs
    · linarith [hw'_mono j (Finset.mem_range.mp hj)]
    · exact le_rfl
  have hsum_yK : ∀ f : Setoid R → ℝ,
      ∑ τ : Setoid R, yK τ * f τ = ∑ j ∈ Finset.range m, (w' (j + 1) - w' j) * f (σ j) := by
    intro f
    simp_rw [yK, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hobj_yK : objPD yK =
      ∑ j ∈ Finset.range m,
        if rankContrib (π (j + 1)) K < rankContrib (π j) K then 0
        else d (l.getD j (Sym2.diag (Classical.arbitrary R))) := by
    rw [objPD_eq_sum]
    have hcomm : ∑ τ : Setoid R, ((rank τ : ℝ) - 1) * yK τ =
        ∑ τ : Setoid R, yK τ * ((rank τ : ℝ) - 1) := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hσ_m : σ m = ⊤ := by
      dsimp only [σ]; rw [hπ_m, mergePartition_eq_sup, top_sup_eq]
    rw [hcomm, hsum_yK, sum_abel_mst w' (fun j => (rank (σ j) : ℝ) - 1) m, hw'_zero, zero_mul,
      sub_zero, rank_eq_one_iff.mpr hσ_m, Nat.cast_one, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < m := Finset.mem_range.mp hj
    have hr1 : (rank (σ j) : ℝ) + (rankContrib (π j) K : ℝ) = (rank (π j) : ℝ) := by
      exact_mod_cast rankContrib_eq_rank_sub_merge (π j) K
    have hr2 : (rank (σ (j + 1)) : ℝ) + (rankContrib (π (j + 1)) K : ℝ) =
        (rank (π (j + 1)) : ℝ) := by
      exact_mod_cast rankContrib_eq_rank_sub_merge (π (j + 1)) K
    have hr_step : (rank (π (j + 1)) : ℝ) + 1 = (rank (π j) : ℝ) := by
      exact_mod_cast (hπ_step j hj').1
    obtain ⟨hle1, hle2, _⟩ := (hπ_step j hj').2 K
    rw [hw'_succ j hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    dsimp only [Option.getD]
    split_ifs with hlt
    · have hEq : rankContrib (π (j + 1)) K + 1 = rankContrib (π j) K := by omega
      have hcast : (rankContrib (π (j + 1)) K : ℝ) + 1 = (rankContrib (π j) K : ℝ) := by
        exact_mod_cast hEq
      have hdiff : ((rank (σ j) : ℝ) - 1) - ((rank (σ (j + 1)) : ℝ) - 1) = 0 := by linarith
      rw [hdiff, mul_zero]
    · have hEq : rankContrib (π (j + 1)) K = rankContrib (π j) K := by omega
      have hdiff : ((rank (σ j) : ℝ) - 1) - ((rank (σ (j + 1)) : ℝ) - 1) = 1 := by
        rw [hEq] at hr2; linarith
      rw [hdiff, mul_one]
  have hyK_le_y : ∀ u v : R, u ≠ v →
      ∑ τ : Setoid R, yK τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤
        ∑ τ : Setoid R, y τ * (rankContrib τ ({u, v} : Finset R) : ℝ) := by
    intro u v _
    rw [hsum_yK, hsum_y]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
      (by linarith [hw'_mono j (Finset.mem_range.mp hj)])
    exact_mod_cast rankContrib_mono_left (le_mergePartition (π j) K) {u, v}
  have hyK_edge : ∀ u v : R, u ≠ v →
      ∑ τ : Setoid R, yK τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤
        contractWeight d K s(u, v) := by
    intro u v huv
    rw [contractWeight_mk]
    split_ifs with hKuv
    · rw [hsum_yK]
      have h0 : ∀ j, rankContrib (σ j) ({u, v} : Finset R) = 0 := fun j => by
        have hrel : (σ j).r u v :=
          (cliqueSetoid_le_mergePartition (π j) K)
            ((cliqueSetoid_rel_iff K u v).mpr (Or.inr hKuv))
        have hle : (touchedParts (σ j) ({u, v} : Finset R)).card ≤ 1 := by
          rw [touchedParts_eq_image, Finset.image_insert, Finset.image_singleton,
            Quotient.sound hrel, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
          simp
        rw [rankContrib_eq_card_touchedParts_sub_one]; omega
      simp [h0]
    · exact (hyK_le_y u v huv).trans (hy_edge u v huv)
  have hobj_yK_le : objPD yK ≤ mtstCost (contractWeight d K) := by
    obtain ⟨Tc, hTc, hTc_eq⟩ := exists_isMST_top (contractWeight d K)
    rw [← hTc_eq]
    exact objPD_le_edgeWeightSum_of_dual hTc.1.2.connected hyK_nn
      (fun u v huv => hyK_edge u v (Tc.ne_of_adj huv))
  let keepIdxs : Finset ℕ :=
    (Finset.range m).filter fun j => ¬(rankContrib (π (j + 1)) K < rankContrib (π j) K)
  let keepEdges : Finset (Sym2 R) :=
    keepIdxs.image fun j => l.getD j (Sym2.diag (Classical.arbitrary R))
  let cliqueK : SimpleGraph R :=
    { Adj := fun a b => a ≠ b ∧ a ∈ K ∧ b ∈ K
      symm := ⟨fun _ _ ⟨hne, ha, hb⟩ => ⟨hne.symm, hb, ha⟩⟩
      loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩ }
  let Hkeep : SimpleGraph R := SimpleGraph.fromEdgeSet (keepEdges : Set (Sym2 R)) ⊔ cliqueK
  have hHkeep_conn : Hkeep.Connected := by
    have hind : ∀ j ≤ m, π j ≤ connPartition Hkeep := by
      intro j hj
      induction j with
      | zero => rw [hπ_zero]; exact bot_le
      | succ k ih =>
        have hk : k < m := by omega
        obtain ⟨⟨u, v⟩, huv_rep⟩ := Quot.exists_rep l[k]
        have huv_eq : l[k] = s(u, v) := huv_rep.symm
        have hmemT := hl_mem_T k hk
        have huv_T : T.Adj u v := by rwa [huv_eq] at hmemT
        have hne : u ≠ v := T.ne_of_adj huv_T
        have hπ_succ : π (k + 1) = mergePartition (π k) {u, v} := by
          dsimp only [π, G]
          rw [hE_succ k hk, huv_eq, Finset.coe_insert]
          exact connPartition_fromEdgeSet_insert (E k) u v hne
        rw [hπ_succ, mergePartition_le_iff]
        refine ⟨ih (by omega), fun a ha b hb => ?_⟩
        have huv_reach : Hkeep.Reachable u v := by
          by_cases hdrop : rankContrib (π (k + 1)) K < rankContrib (π k) K
          · obtain ⟨u', v', hEq', hu'K, hv'K⟩ := ((hπ_step k hk).2 K).2.2.mp hdrop
            obtain ⟨ku, hkuK, hku_eq⟩ := mem_touchedParts.mp hu'K
            obtain ⟨kv, hkvK, hkv_eq⟩ := mem_touchedParts.mp hv'K
            have hku_r : Hkeep.Reachable ku u' := ih (by omega) (Quotient.exact hku_eq)
            have hkv_r : Hkeep.Reachable kv v' := ih (by omega) (Quotient.exact hkv_eq)
            have hk_r : Hkeep.Reachable ku kv := by
              by_cases hEq : ku = kv
              · exact hEq ▸ SimpleGraph.Reachable.refl _
              · have hadj : Hkeep.Adj ku kv := Or.inr ⟨hEq, hkuK, hkvK⟩
                exact hadj.reachable
            have hreach' : Hkeep.Reachable u' v' := hku_r.symm.trans (hk_r.trans hkv_r)
            rcases Sym2.eq_iff.mp (huv_eq.symm.trans hEq') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hreach'
            · exact hreach'.symm
          · have hk_keep : k ∈ keepIdxs :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hdrop⟩
            have he_mem : s(u, v) ∈ keepEdges := by
              refine Finset.mem_image.mpr ⟨k, hk_keep, ?_⟩
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
              exact huv_eq
            have hadj : Hkeep.Adj u v :=
              Or.inl (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he_mem, hne⟩)
            exact hadj.reachable
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact huv_reach
        · exact huv_reach.symm
        · exact SimpleGraph.Reachable.refl _
    have htop : (⊤ : Setoid R) ≤ connPartition Hkeep := hπ_m ▸ hind m le_rfl
    exact SimpleGraph.Connected.mk fun a b => htop (by trivial)
  have hmtst_le_yK : mtstCost (contractWeight d K) ≤ objPD yK := by
    refine (mtstCost_le_of_connected (contractWeight_nonneg hd K) hHkeep_conn).trans ?_
    rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hobj_yK]
    have hsub_sum : ∑ e ∈ Hkeep.edgeFinset, contractWeight d K e ≤ ∑ e ∈ keepEdges, d e := by
      have hsplit : ∑ e ∈ Hkeep.edgeFinset, contractWeight d K e =
          ∑ e ∈ Hkeep.edgeFinset.filter (· ∈ keepEdges), contractWeight d K e := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot => ?_
        rw [Finset.mem_filter] at hnot
        have hnot_keep : e ∉ keepEdges := fun h => hnot ⟨he, h⟩
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ a b =>
          rcases he with h1 | h2
          · rw [SimpleGraph.fromEdgeSet_adj] at h1
            exact absurd h1.1 hnot_keep
          · simp only [contractWeight_mk, h2.2.1, h2.2.2, and_self, ↓reduceIte]
      rw [hsplit]
      calc ∑ e ∈ Hkeep.edgeFinset.filter (· ∈ keepEdges), contractWeight d K e
          ≤ ∑ e ∈ Hkeep.edgeFinset.filter (· ∈ keepEdges), d e :=
            Finset.sum_le_sum fun e _ => contractWeight_le hd K e
        _ ≤ ∑ e ∈ keepEdges, d e :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
              fun e _ _ => hd e
    refine hsub_sum.trans ?_
    have hinj_keep : Set.InjOn (fun j => l.getD j (Sym2.diag (Classical.arbitrary R)))
        (keepIdxs : Set ℕ) := by
      intro i hi j hj hEq
      have hi' : i < m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp only at hEq
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at hEq
      have hfin : (⟨i, hi'⟩ : Fin l.length) = ⟨j, hj'⟩ :=
        List.nodup_iff_injective_getElem.mp hl_nd (by simpa using hEq)
      exact congrArg Fin.val hfin
    rw [Finset.sum_image hinj_keep, Finset.sum_filter]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl)
  have hobj_yK_eq : objPD yK = mtstCost (contractWeight d K) :=
    le_antisymm hobj_yK_le hmtst_le_yK
  have hrc_eq_drop : ∑ τ : Setoid R, y τ * (rankContrib τ K : ℝ) = drop d K := by
    rw [drop, ← hobj_yK_eq, hsum_rc K, hobj_yK, ← hsum_d_list]
    have hpart : ∑ j ∈ Finset.range m, d (l.getD j (Sym2.diag (Classical.arbitrary R))) =
        (∑ j ∈ Finset.range m,
          if rankContrib (π (j + 1)) K < rankContrib (π j) K then
            d (l.getD j (Sym2.diag (Classical.arbitrary R)))
          else 0) +
        (∑ j ∈ Finset.range m,
          if rankContrib (π (j + 1)) K < rankContrib (π j) K then 0
          else d (l.getD j (Sym2.diag (Classical.arbitrary R)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    linarith
  exact ⟨hrc_eq_drop, yK, hyK_nn, hobj_yK_eq, hyK_edge, hyK_le_y⟩

/-- **Kruskal Primal-Dual Theorem (Appendix B, `main.tex:2514-2569`)**: for any nonnegative
edge weights `d` on `(⊤ : SimpleGraph R)`, there exists a nonnegative partition dual `y` with
`objPD y = mtstCost d` and `∑ π, y π * rc_K^π = drop d K` for every nonempty `K ⊆ R`. -/
theorem exists_kruskal_dual [Finite R] [Nonempty R] {d : Sym2 R → ℝ} (hd : ∀ e, 0 ≤ d e)
    [Fintype (Setoid R)] :
    ∃ y : Setoid R → ℝ,
      (∀ τ, 0 ≤ y τ) ∧
      objPD y = mtstCost d ∧
      ∀ K : Finset R, K.Nonempty → ∑ τ : Setoid R, y τ * (rankContrib τ K : ℝ) = drop d K := by
  classical
  obtain ⟨_, y, _, hy_nn, hobj, _, _, hK⟩ := kruskal_dual_package hd
  exact ⟨y, hy_nn, hobj, fun K hKne => (hK K hKne).1⟩

/-- **Scaled gainless dual-fitting bound**: if `0 ≤ d` on terminal pairs and `drop d K ≤ β * C_K`
for every hyperedge `K ∈ inst.hyperedges` (`β > 0`), then `mtstCost d ≤ β * inst.optP`.
Unifies Theorem `thm:locopt` (`β = 1`), `mtst ≤ 2 OPT(P)` (`β = 2`), Equation `eq:dracula`
(`β = √2`), and Claim `claim:tf` (`β = (1 + α) / 2`). -/
theorem mtstCost_le_mul_optP_of_drop_le {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) {d : Sym2 inst.Terminal → ℝ} (hd : ∀ e, 0 ≤ d e)
    {β : ℝ} (hβ : 0 < β)
    (hdrop : ∀ K ∈ inst.hyperedges, drop d K ≤ β * inst.fullCompCost K) :
    mtstCost d ≤ β * inst.optP := by
  classical
  let _ : Fintype (Setoid inst.Terminal) := Fintype.ofFinite _
  obtain ⟨y, hy_nn, hobj, hy_drop⟩ := exists_kruskal_dual hd
  let y' : Setoid inst.Terminal → ℝ := fun τ => (1 / β) * y τ
  have hy'_feas : IsFeasiblePD inst.hyperedges inst.fullCompCost y' := by
    rw [isFeasiblePD_iff]
    refine ⟨fun τ => mul_nonneg (by positivity) (hy_nn τ), fun K => ?_⟩
    have hK_ne : K.1.Nonempty := (SteinerInstance.mem_hyperedges.mp K.2).1
    have hsum : ∑ τ : Setoid inst.Terminal, y' τ * (rankContrib τ K.1 : ℝ) =
        (1 / β) * ∑ τ : Setoid inst.Terminal, y τ * (rankContrib τ K.1 : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by dsimp only [y']; ring
    rw [hsum, hy_drop K.1 hK_ne]
    calc (1 / β) * drop d K.1 ≤ (1 / β) * (β * inst.fullCompCost K.1) :=
          mul_le_mul_of_nonneg_left (hdrop K.1 K.2) (by positivity)
      _ = inst.fullCompCost K.1 := by field_simp [ne_of_gt hβ]
  have hobj_y' : objPD y' = (1 / β) * mtstCost d := by
    rw [objPD_eq_sum, ← hobj, objPD_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => by dsimp only [y']; ring
  have hopt := objPD_le_optP inst.exists_feasibleP hy'_feas
  rw [hobj_y', ← inst.optP_eq, one_div_mul_eq_div, div_le_iff₀ hβ] at hopt
  linarith

/-- **Theorem `thm:locopt`** (`main.tex:1964-1967` & Appendix B `main.tex:2482-2569`): on a
complete Steiner tree instance, if the terminal MST `mtst(G; c)` is gainless, then
$\mathrm{OPT}(\mathcal{P}) = \mathrm{mtst}(G; c)$. -/
theorem optP_eq_mtst_of_gainless {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) (hcomp : inst.graph = ⊤)
    (hgainless : IsGainless inst.termCost inst.hyperedges inst.fullCompCost) :
    inst.optP = mtstCost inst.termCost := by
  classical
  apply le_antisymm
  · obtain ⟨T, hT, hT_eq⟩ := exists_isMST_top inst.termCost
    let edgeK : Sym2 inst.Terminal → Finset inst.Terminal :=
      Sym2.lift ⟨fun u v => ({u, v} : Finset inst.Terminal),
        fun u v => by dsimp only; exact Finset.pair_comm u v⟩
    have hedgeK_mem : ∀ e ∈ T.edgeFinset, edgeK e ∈ inst.hyperedges := fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u.1 ≠ v.1 := fun h => T.ne_of_adj he (Subtype.ext h)
        have hadj : inst.graph.Adj u.1 v.1 := by rw [hcomp]; simpa using huv
        exact SteinerInstance.mem_hyperedges.mpr
          ⟨Finset.insert_nonempty _ _, ⟨inst.edgeFullComponent hadj⟩⟩
    have hedgeK_cost : ∀ e ∈ T.edgeFinset, inst.fullCompCost (edgeK e) ≤ inst.termCost e := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u.1 ≠ v.1 := fun h => T.ne_of_adj he (Subtype.ext h)
        have hadj : inst.graph.Adj u.1 v.1 := by rw [hcomp]; simpa using huv
        simpa [edgeK, inst.termCost_mk, inst.edgeFullComponent_cost hadj] using
          inst.fullCompCost_le (inst.edgeFullComponent hadj)
    let x : inst.hyperedges → ℝ := fun K =>
      if K.1 ∈ T.edgeFinset.image edgeK then 1 else 0
    have hinj : Set.InjOn edgeK (T.edgeFinset : Set (Sym2 inst.Terminal)) := by
      intro e₁ h₁ e₂ h₂ hEq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h12 : ({u₁, v₁} : Finset inst.Terminal) = {u₂, v₂} := hEq
          have hu₁ : u₁ = u₂ ∨ u₁ = v₂ := by
            have : u₁ ∈ ({u₂, v₂} : Finset inst.Terminal) := h12 ▸ by simp
            simpa using this
          have hv₁ : v₁ = u₂ ∨ v₁ = v₂ := by
            have : v₁ ∈ ({u₂, v₂} : Finset inst.Terminal) := h12 ▸ by simp
            simpa using this
          have hne₁ : u₁ ≠ v₁ := T.ne_of_adj (SimpleGraph.mem_edgeFinset.mp h₁)
          rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
          · exact absurd rfl hne₁
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hne₁
    have hsum_T : ∀ f : Finset inst.Terminal → ℝ,
        ∑ K : inst.hyperedges, f K.1 * x K = ∑ e ∈ T.edgeFinset, f (edgeK e) := by
      intro f
      dsimp only [x]
      rw [Finset.sum_coe_sort inst.hyperedges
        (fun K => f K * if K ∈ T.edgeFinset.image edgeK then (1 : ℝ) else 0)]
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      have hfilt : inst.hyperedges.filter (· ∈ T.edgeFinset.image edgeK) =
          T.edgeFinset.image edgeK := by
        ext K; simp only [Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
        rintro ⟨e, he, rfl⟩; exact hedgeK_mem e he
      rw [hfilt, Finset.sum_image hinj]
    have hx_feas : IsFeasibleP inst.hyperedges x := by
      rw [isFeasibleP_iff]
      refine ⟨fun K => by dsimp only [x]; split_ifs <;> norm_num, fun τ => ?_⟩
      have hcomm : ∑ K : inst.hyperedges, x K * (rankContrib τ K.1 : ℝ) =
          ∑ K : inst.hyperedges, (rankContrib τ K.1 : ℝ) * x K :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, hsum_T (fun K => (rankContrib τ K : ℝ))]
      have hnat := rank_sub_one_le_sum_edgeFinset_rc hT.1.2.connected τ
      have h1 : (1 : ℕ) ≤ rank τ := rank_pos τ
      have hcast : ((rank τ - 1 : ℕ) : ℝ) ≤
          ((∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun u v => rankContrib τ ({u, v} : Finset inst.Terminal),
            fun u v => by dsimp only; rw [Finset.pair_comm]⟩ e : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_sum] at hcast
      refine hcast.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
      induction e using Sym2.ind with | _ u v => rfl
    have hobj_le : hyperObj inst.hyperedges inst.fullCompCost x ≤ mtstCost inst.termCost := by
      rw [hyperObj_eq_sum, ← hT_eq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hsum_T]
      exact Finset.sum_le_sum hedgeK_cost
    rw [inst.optP_eq]
    exact (optP_le_of_feasible (fun K _ => inst.fullCompCost_nonneg K) hx_feas).trans hobj_le
  · have h1 := mtstCost_le_mul_optP_of_drop_le inst inst.termCost_nonneg one_pos
      (fun K hK => by simpa using (isGainless_iff _ _ _).mp hgainless K hK)
    linarith

end KruskalDual

/-! ### The Contraction Lemma (`main.tex:2002, 2106`) -/

section ContractionLemma

variable {R : Type*}

/-- Single-edge Contraction Lemma: lowering the weight of a single edge `e₀` from `d₁ e₀` to
`d₂ e₀ ≤ d₁ e₀` cannot increase `drop d K`. -/
private theorem drop_le_drop_of_single_edge [Finite R] [Nonempty R]
    {d₁ d₂ : Sym2 R → ℝ} (hd₁ : ∀ e, 0 ≤ d₁ e)
    (e₀ : Sym2 R) (hle_e₀ : d₂ e₀ ≤ d₁ e₀) (heq_other : ∀ e, e ≠ e₀ → d₂ e = d₁ e)
    (K : Finset R) (hK : K.Nonempty) :
    drop d₂ K ≤ drop d₁ K := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let _ : Fintype (Setoid R) := Fintype.ofFinite _
  have hle_all : ∀ e, d₂ e ≤ d₁ e := fun e =>
    if h : e = e₀ then h ▸ hle_e₀ else le_of_eq (heq_other e h)
  induction e₀ using Sym2.ind with
  | _ a b =>
    by_cases hab : a = b
    · have hmtst_eq : ∀ (w₁ w₂ : Sym2 R → ℝ),
          (∀ u v, u ≠ v → w₁ s(u, v) = w₂ s(u, v)) → mtstCost w₁ = mtstCost w₂ := by
        intro w₁ w₂ hw
        have hsum : ∀ H : SimpleGraph R, SimpleGraph.edgeWeightSum H w₁ =
            SimpleGraph.edgeWeightSum H w₂ := fun H => by
          rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
            SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
          refine Finset.sum_congr rfl fun e he => ?_
          induction e using Sym2.ind with
          | _ x y => exact hw x y (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))
        refine le_antisymm ?_ ?_
        · obtain ⟨T, hT, hEq⟩ := exists_isMST_top w₂
          rw [← hEq, ← hsum T]; exact mtstCost_le_of_isSpanningTree hT.1
        · obtain ⟨T, hT, hEq⟩ := exists_isMST_top w₁
          rw [← hEq, hsum T]; exact mtstCost_le_of_isSpanningTree hT.1
      have hne_ab : ∀ u v : R, u ≠ v → s(u, v) ≠ s(a, b) := fun u v huv hEq => by
        subst hab; rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
      have h1 := hmtst_eq d₂ d₁ fun u v huv => heq_other s(u, v) (hne_ab u v huv)
      have h2 := hmtst_eq (contractWeight d₂ K) (contractWeight d₁ K) fun u v huv => by
        simp [contractWeight_mk, heq_other s(u, v) (hne_ab u v huv)]
      rw [drop, drop, h1, h2]
    · by_cases hKab : a ∈ K ∧ b ∈ K
      · have hc_eq : contractWeight d₂ K = contractWeight d₁ K := by
          funext e
          by_cases h : e = s(a, b)
          · subst h; simp [contractWeight_mk, hKab]
          · simp [contractWeight, heq_other e h]
        unfold drop; rw [hc_eq]; linarith [mtstCost_mono hle_all]
      · obtain ⟨T₁, y, hT₁, _, _, _, hbottle, hKpkg⟩ := kruskal_dual_package hd₁
        obtain ⟨e', he'_T, hsep, hM1_eq⟩ := hbottle a b hab
        obtain ⟨_, yK, hyK_nn, hobj_yK, hyK_edge, hyK_le_y⟩ := hKpkg K hK
        let M₁ : ℝ := ∑ τ : Setoid R, y τ * (rankContrib τ ({a, b} : Finset R) : ℝ)
        let MK : ℝ := ∑ τ : Setoid R, yK τ * (rankContrib τ ({a, b} : Finset R) : ℝ)
        have hMK_le_M1 : MK ≤ M₁ := hyK_le_y a b hab
        let ΔK : ℝ := max 0 (MK - d₂ s(a, b))
        have hlower : mtstCost (contractWeight d₁ K) - ΔK ≤ mtstCost (contractWeight d₂ K) := by
          obtain ⟨S, hS, hS_eq⟩ := exists_isMST_top (contractWeight d₂ K)
          rw [← hS_eq, ← hobj_yK]
          let d_adj : Sym2 R → ℝ := fun e =>
            contractWeight d₂ K e + if e = s(a, b) then ΔK else 0
          have hyK_adj : ∀ u v : R, S.Adj u v →
              ∑ τ : Setoid R, yK τ * (rankContrib τ ({u, v} : Finset R) : ℝ) ≤ d_adj s(u, v) := by
            intro u v huv
            dsimp only [d_adj]
            by_cases hEq : s(u, v) = s(a, b)
            · simp only [hEq, ↓reduceIte, contractWeight_mk, hKab]
              have hpair : ({u, v} : Finset R) = {a, b} := by
                rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · rfl
                · exact Finset.pair_comm _ _
              rw [hpair]; linarith [le_max_right 0 (MK - d₂ s(a, b))]
            · simp only [hEq, ↓reduceIte, add_zero]
              have hc : contractWeight d₂ K s(u, v) = contractWeight d₁ K s(u, v) := by
                simp [contractWeight, heq_other s(u, v) hEq]
              rw [hc]; exact hyK_edge u v (S.ne_of_adj huv)
          have hdual := objPD_le_edgeWeightSum_of_dual hS.1.2.connected hyK_nn hyK_adj
          have hsum_adj : SimpleGraph.edgeWeightSum S d_adj ≤
              SimpleGraph.edgeWeightSum S (contractWeight d₂ K) + ΔK := by
            rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
              SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
            dsimp only [d_adj]
            rw [Finset.sum_add_distrib]
            have hite : ∑ e ∈ S.edgeFinset, (if e = s(a, b) then ΔK else 0) ≤ ΔK := by
              rw [Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · exact le_max_left 0 _
            linarith
          linarith
        let Δ₁ : ℝ := max 0 (M₁ - d₂ s(a, b))
        have hupper : mtstCost d₂ ≤ mtstCost d₁ - Δ₁ := by
          by_cases hlt : d₂ s(a, b) < M₁
          · have hΔ₁ : Δ₁ = M₁ - d₂ s(a, b) := max_eq_right (by linarith)
            rw [hΔ₁]
            by_cases hIn : s(a, b) ∈ T₁.edgeSet
            · have hEq_e : s(a, b) = e' := by
                by_contra hne_e
                exact hsep (SimpleGraph.deleteEdges_adj.mpr ⟨hIn, hne_e⟩).reachable
              have hT₁_cost := mtstCost_eq_of_isMST hT₁
              have hle := mtstCost_le_of_isSpanningTree (d := d₂) hT₁.1
              rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at hle hT₁_cost
              have hdiff : ∑ e ∈ T₁.edgeFinset, d₂ e =
                  (∑ e ∈ T₁.edgeFinset, d₁ e) - d₁ s(a, b) + d₂ s(a, b) := by
                have h1 :=
                  Finset.add_sum_erase T₁.edgeFinset d₂ (SimpleGraph.mem_edgeFinset.mpr hIn)
                have h2 :=
                  Finset.add_sum_erase T₁.edgeFinset d₁ (SimpleGraph.mem_edgeFinset.mpr hIn)
                have hrest : ∑ e ∈ T₁.edgeFinset.erase s(a, b), d₂ e =
                    ∑ e ∈ T₁.edgeFinset.erase s(a, b), d₁ e :=
                  Finset.sum_congr rfl fun e he => heq_other e (Finset.mem_erase.mp he).1
                linarith
              have hM1' : M₁ = d₁ s(a, b) := hEq_e.symm ▸ hM1_eq
              linarith
            · obtain ⟨T', hT'_span, hedge_T'⟩ :=
                exists_spanningTree_swap hT₁.1.2 hab he'_T hsep hIn
              have hedgeF_T' : T'.edgeFinset = insert s(a, b) (T₁.edgeFinset.erase e') := by
                ext e
                rw [SimpleGraph.mem_edgeFinset, hedge_T', Finset.mem_insert, Finset.mem_erase,
                  SimpleGraph.mem_edgeFinset]
                simp [and_comm]
              have hT₁_cost := mtstCost_eq_of_isMST hT₁
              have hle := mtstCost_le_of_isSpanningTree (d := d₂) hT'_span
              rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, hedgeF_T', Finset.sum_insert] at hle
              · rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset] at hT₁_cost
                have hrest : ∑ e ∈ T₁.edgeFinset.erase e', d₂ e =
                    ∑ e ∈ T₁.edgeFinset.erase e', d₁ e :=
                  Finset.sum_congr rfl fun e he => heq_other e fun hEq =>
                    hIn (SimpleGraph.mem_edgeFinset.mp (hEq ▸ Finset.mem_of_mem_erase he))
                have hsplit := Finset.add_sum_erase T₁.edgeFinset d₁
                  (SimpleGraph.mem_edgeFinset.mpr he'_T)
                linarith [hM1_eq]
              · intro hMem
                exact hIn (SimpleGraph.mem_edgeFinset.mp (Finset.mem_of_mem_erase hMem))
          · have hΔ₁ : Δ₁ = 0 := max_eq_left (by linarith)
            rw [hΔ₁, sub_zero]
            exact mtstCost_mono hle_all
        have hΔK_le : ΔK ≤ Δ₁ := max_le_max_left 0 (by linarith)
        unfold drop
        linarith

/-- **Contraction Lemma** (`main.tex:2002, 2106`): if $0 \le d_2 \le d_1$ pointwise on terminal
pairs, then for every nonempty $K \subseteq R$,
$\mathrm{drop}(d_2, K) \le \mathrm{drop}(d_1, K)$. -/
theorem drop_le_drop_of_le [Finite R] [Nonempty R] {d₁ d₂ : Sym2 R → ℝ}
    (hd₂ : ∀ e, 0 ≤ d₂ e) (hle : ∀ e, d₂ e ≤ d₁ e) (K : Finset R) (hK : K.Nonempty) :
    drop d₂ K ≤ drop d₁ K := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  let diff := Finset.univ.filter fun e : Sym2 R => d₂ e ≠ d₁ e
  induction hn : diff.card generalizing d₁ with
  | zero =>
    have hempty : diff = ∅ := Finset.card_eq_zero.mp hn
    have heq : d₂ = d₁ := funext fun e => by_contra fun hne =>
      Finset.notMem_empty e (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    rw [heq]
  | succ k ih =>
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < diff.card)
    let d_mid : Sym2 R → ℝ := fun e => if e = e₀ then d₂ e₀ else d₁ e
    have hd₁ : ∀ e, 0 ≤ d₁ e := fun e => (hd₂ e).trans (hle e)
    have hle_mid : ∀ e, d₂ e ≤ d_mid e := fun e => by
      dsimp only [d_mid]; split_ifs with h
      · exact h ▸ le_rfl
      · exact hle e
    have hdiff_mid : (Finset.univ.filter fun e : Sym2 R => d₂ e ≠ d_mid e) = diff.erase e₀ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, diff, d_mid]
      by_cases h : e = e₀ <;> simp [h]
    have hcard_mid : (Finset.univ.filter fun e : Sym2 R => d₂ e ≠ d_mid e).card = k := by
      rw [hdiff_mid, Finset.card_erase_of_mem he₀, hn]; omega
    exact (ih hle_mid hcard_mid).trans (drop_le_drop_of_single_edge hd₁ e₀ (by simp [d_mid, hle e₀])
      (fun e hne => by simp [d_mid, hne]) K hK)

end ContractionLemma

end Papers.arxiv_0910_0281
