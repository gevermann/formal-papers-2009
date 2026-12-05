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

public import Papers.arxiv_0910_0281.BasePolyhedron
import Papers.arxiv_0910_0281.TotalUnimodularity
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Hypergraph Orientation Theorem of Frank, Király, and Király (`theorem:aloo`)

This module formalizes the crossing-supermodular hypergraph orientation theorem of Frank, Király,
and Király (`theorem:aloo`, `main.tex:2425-2436`) unconditionally on standard Lean axioms via
Fujishige's base polyhedron theorem (`BasePolyhedron.lean`) and Hall's marriage theorem.

It also records a discrepancy in `main.tex:2428-2436`: the paper omits the nonnegativity hypothesis
$p \ge 0$ when stating `theorem:aloo`, under which the theorem fails for signed
crossing-supermodular functions (`not_fkk_signed`). Adding $p \ge 0$ (which holds in the paper's
application at `main.tex:2438`) yields the sharp theorem `fkk_orientation_iff`.

## Main definitions

* `Papers.«arxiv-0910.0281».IsOrientation`: choice of a head vertex `head e ∈ 𝒳 e` per hyperedge.
* `Papers.«arxiv-0910.0281».inCut`: incoming hyperedges $\Delta^{\mathrm{in}}(U)$.
* `Papers.«arxiv-0910.0281».OrientationCovers`: $|\Delta^{\mathrm{in}}(U)| \ge p(U)$ for all `U`.

## Main results

* `Papers.«arxiv-0910.0281».not_fkk_signed`: public counterexample on `Fin 4` showing that
  `theorem:aloo` fails without $p \ge 0$.
* `Papers.«arxiv-0910.0281».fkk_orientation_iff`: repaired Theorem `theorem:aloo`
  (Frank–Király–Király 2003) for nonnegative crossing-supermodular `p`.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset Matrix

section OrientationDefs

/-- An orientation of an indexed hypergraph `𝒳 : ι → Finset R` assigns each hyperedge `e` a head
vertex `head e ∈ 𝒳 e` (`main.tex:2425`). -/
def IsOrientation {R ι : Type*} (𝒳 : ι → Finset R) (head : ι → R) : Prop :=
  ∀ e : ι, head e ∈ 𝒳 e

theorem isOrientation_iff {R ι : Type*} {𝒳 : ι → Finset R} {head : ι → R} :
    IsOrientation 𝒳 head ↔ ∀ e : ι, head e ∈ 𝒳 e :=
  Iff.rfl

/-- The set $\Delta^{\mathrm{in}}(U)$ of hyperedges directed into `U`, i.e., `head e ∈ U` and
`𝒳 e \ U ≠ ∅` (`main.tex:2425`). -/
def inCut {R ι : Type*} [DecidableEq R] [Fintype ι] (𝒳 : ι → Finset R) (head : ι → R)
    (U : Finset R) : Finset ι :=
  Finset.univ.filter fun e => head e ∈ U ∧ ¬𝒳 e ⊆ U

theorem mem_inCut {R ι : Type*} [DecidableEq R] [Fintype ι] {𝒳 : ι → Finset R} {head : ι → R}
    {U : Finset R} {e : ι} : e ∈ inCut 𝒳 head U ↔ head e ∈ U ∧ ¬𝒳 e ⊆ U := by
  simp [inCut]

/-- An orientation *covers* $p : 2^R \to \mathbb{Z}$ if $|\Delta^{\mathrm{in}}(U)| \ge p(U)$ for
every subset $U \subseteq R$ (`main.tex:2430`). -/
def OrientationCovers {R ι : Type*} [DecidableEq R] [Fintype ι] (𝒳 : ι → Finset R) (head : ι → R)
    (p : Finset R → ℤ) : Prop :=
  ∀ U : Finset R, p U ≤ ((inCut 𝒳 head U).card : ℤ)

theorem orientationCovers_iff {R ι : Type*} [DecidableEq R] [Fintype ι] {𝒳 : ι → Finset R}
    {head : ι → R} {p : Finset R → ℤ} :
    OrientationCovers 𝒳 head p ↔ ∀ U : Finset R, p U ≤ ((inCut 𝒳 head U).card : ℤ) :=
  Iff.rfl

end OrientationDefs

/-! ### Counterexample for signed `p` (`theorem:aloo`, `main.tex:2428-2436`) -/

section SignedCounterexample

/-- **Source Note (`theorem:aloo`, `main.tex:2428-2436`)**: without the nonnegativity
hypothesis `∀ U, 0 ≤ p U`, `theorem:aloo` fails for signed crossing-supermodular functions `p`.
On `R = Fin 4` with empty hyperedge set `𝒳 = ∅`, setting `p {0} = 1`, `p ∅ = p R = 0`, and
`p U = -1` otherwise produces a crossing-supermodular function (with actual crossing pairs such as
`{0, 1}` and `{1, 2}`) satisfying both partition conditions (a) and (b), yet admitting no
orientation covering `p`. -/
theorem not_fkk_signed :
    ∃ (p : Finset (Fin 4) → ℤ),
      IsCrossingSupermodular p ∧
      IsCrossing ({0, 1} : Finset (Fin 4)) {1, 2} ∧
      (∀ π : Setoid (Fin 4),
        (∑ P ∈ parts π, p P) ≤
          ∑ e : Empty, (min 1 (rankContrib π (Empty.elim e : Finset (Fin 4))) : ℤ)) ∧
      (∀ π : Setoid (Fin 4),
        (∑ P ∈ parts π, p (Finset.univ \ P)) ≤
          ∑ e : Empty, (rankContrib π (Empty.elim e : Finset (Fin 4)) : ℤ)) ∧
      ¬∃ head : Empty → Fin 4,
        IsOrientation (Empty.elim : Empty → Finset (Fin 4)) head ∧
        OrientationCovers (Empty.elim : Empty → Finset (Fin 4)) head p := by
  let p : Finset (Fin 4) → ℤ := fun U =>
    if U = {0} then 1 else if U = ∅ ∨ U = Finset.univ then 0 else -1
  have hp_ge : ∀ U : Finset (Fin 4), -1 ≤ p U := fun U => by
    dsimp only [p]; split_ifs <;> omega
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isCrossingSupermodular_iff]
    intro U W hcr
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := isCrossing_iff.mp hcr
    rw [Finset.mem_sdiff] at ha hb hd
    rw [Finset.mem_inter] at hc
    have hU_ne0 : U ≠ {0} := by
      intro h; subst h
      simp only [Finset.mem_singleton] at ha hc
      exact ha.2 (by rw [ha.1, ← hc.1]; exact hc.2)
    have hW_ne0 : W ≠ {0} := by
      intro h; subst h
      simp only [Finset.mem_singleton] at hb hc
      exact hb.2 (by rw [hb.1, ← hc.2]; exact hc.1)
    have hU_neE : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨c, hc.1⟩
    have hW_neE : W ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨c, hc.2⟩
    have hU_neU : U ≠ Finset.univ := fun h => hd.2 (Finset.mem_union_left W (h ▸ Finset.mem_univ d))
    have hW_neU : W ≠ Finset.univ := fun h =>
      hd.2 (Finset.mem_union_right U (h ▸ Finset.mem_univ d))
    have hpU : p U = -1 := by simp [p, hU_ne0, hU_neE, hU_neU]
    have hpW : p W = -1 := by simp [p, hW_ne0, hW_neE, hW_neU]
    linarith [hp_ge (U ∩ W), hp_ge (U ∪ W)]
  · rw [isCrossing_iff]
    refine ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩⟩
  · intro π
    rw [Fintype.sum_empty]
    by_cases htop : π = ⊤
    · subst htop; rw [parts_top, Finset.sum_singleton]
      have hnu : (Finset.univ : Finset (Fin 4)) ≠ {0} := by decide
      simp [p, hnu]
    · have hcard : 2 ≤ (parts π).card := by
        rw [card_parts]
        have hpos : 0 < rank π := rank_pos π
        have hne1 : rank π ≠ 1 := fun h => htop (rank_eq_one_iff.mp h)
        omega
      have hproper : ∀ P ∈ parts π, P ≠ ∅ ∧ P ≠ Finset.univ := by
        intro P hP
        obtain ⟨c, rfl⟩ := mem_parts_iff.mp hP
        refine ⟨Finset.nonempty_iff_ne_empty.mp (part_nonempty π c), fun huniv => ?_⟩
        apply htop
        rw [← rank_eq_one_iff, ← card_parts]
        have hsub : parts π ⊆ {Finset.univ} := by
          intro Q hQ
          obtain ⟨c', rfl⟩ := mem_parts_iff.mp hQ
          obtain ⟨x, hx⟩ := part_nonempty π c'
          have hx' : x ∈ part π c := huniv ▸ Finset.mem_univ x
          have hceq : c' = c := ((mem_part π c' x).mp hx).symm.trans ((mem_part π c x).mp hx')
          rw [Finset.mem_singleton, hceq, huniv]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hle
        have hpos : 0 < (parts π).card := by rw [card_parts]; exact rank_pos π
        omega
      by_cases h0 : ({0} : Finset (Fin 4)) ∈ parts π
      · rw [← Finset.add_sum_erase _ _ h0]
        have hp0 : p {0} = 1 := by simp [p]
        have herase : ∑ P ∈ (parts π).erase {0}, p P = -(((parts π).erase {0}).card : ℤ) := by
          calc ∑ P ∈ (parts π).erase {0}, p P
              = ∑ _P ∈ (parts π).erase {0}, (-1 : ℤ) := by
                refine Finset.sum_congr rfl fun P hP => ?_
                obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
                obtain ⟨h1, h2⟩ := hproper P hmem
                simp [p, hne, h1, h2]
            _ = -(((parts π).erase {0}).card : ℤ) := by simp
        have hce : 1 ≤ ((parts π).erase {0}).card := by
          rw [Finset.card_erase_of_mem h0]; omega
        omega
      · exact Finset.sum_nonpos fun P hP => by
          obtain ⟨h1, h2⟩ := hproper P hP
          have hne : P ≠ {0} := fun h => h0 (h ▸ hP)
          simp [p, hne, h1, h2]
  · intro π
    rw [Fintype.sum_empty]
    by_cases htop : π = ⊤
    · subst htop; rw [parts_top, Finset.sum_singleton, Finset.sdiff_self]; simp [p]
    · have hcard : 2 ≤ (parts π).card := by
        rw [card_parts]
        have hpos : 0 < rank π := rank_pos π
        have hne1 : rank π ≠ 1 := fun h => htop (rank_eq_one_iff.mp h)
        omega
      have hproper : ∀ P ∈ parts π, Finset.univ \ P ≠ ∅ ∧ Finset.univ \ P ≠ Finset.univ := by
        intro P hP
        obtain ⟨c, rfl⟩ := mem_parts_iff.mp hP
        obtain ⟨x, hx⟩ := part_nonempty π c
        refine ⟨?_, fun huniv => ?_⟩
        · intro heq
          have hpeq : part π c = Finset.univ :=
            Finset.Subset.antisymm (Finset.subset_univ _) (Finset.sdiff_eq_empty_iff_subset.mp heq)
          apply htop
          rw [← rank_eq_one_iff, ← card_parts]
          have hle : (parts π).card ≤ 1 := by
            have hss : parts π ⊆ {Finset.univ} := by
              intro Q hQ
              obtain ⟨c', rfl⟩ := mem_parts_iff.mp hQ
              obtain ⟨y, hy⟩ := part_nonempty π c'
              have hy' : y ∈ part π c := hpeq ▸ Finset.mem_univ y
              have hceq : c' = c := ((mem_part π c' y).mp hy).symm.trans ((mem_part π c y).mp hy')
              rw [Finset.mem_singleton, hceq, hpeq]
            simpa using Finset.card_le_card hss
          omega
        · exact (Finset.mem_sdiff.mp (huniv ▸ Finset.mem_univ x)).2 hx
      let S₀ : Finset (Fin 4) := Finset.univ \ {0}
      have hcomp_eq : ∀ P : Finset (Fin 4), Finset.univ \ P = {0} ↔ P = S₀ := by
        intro P
        constructor
        · intro h; ext x; have hx := Finset.ext_iff.mp h x
          simp only [S₀, Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢; tauto
        · rintro rfl; ext x
          simp only [S₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      by_cases hS : S₀ ∈ parts π
      · rw [← Finset.add_sum_erase _ _ hS]
        have hpS : p (Finset.univ \ S₀) = 1 := by
          rw [(hcomp_eq S₀).mpr rfl]; simp [p]
        have herase : ∑ P ∈ (parts π).erase S₀, p (Finset.univ \ P) =
            -(((parts π).erase S₀).card : ℤ) := by
          calc ∑ P ∈ (parts π).erase S₀, p (Finset.univ \ P)
              = ∑ _P ∈ (parts π).erase S₀, (-1 : ℤ) := by
                refine Finset.sum_congr rfl fun P hP => ?_
                obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
                obtain ⟨h1, h2⟩ := hproper P hmem
                have hne0 : Finset.univ \ P ≠ {0} := fun h => hne ((hcomp_eq P).mp h)
                simp [p, hne0, h1, h2]
            _ = -(((parts π).erase S₀).card : ℤ) := by simp
        have hce : 1 ≤ ((parts π).erase S₀).card := by
          rw [Finset.card_erase_of_mem hS]; omega
        omega
      · exact Finset.sum_nonpos fun P hP => by
          obtain ⟨h1, h2⟩ := hproper P hP
          have hne0 : Finset.univ \ P ≠ {0} := fun h => hS ((hcomp_eq P).mp h ▸ hP)
          simp [p, hne0, h1, h2]
  · rintro ⟨head, _, hcov⟩
    have h0 := (orientationCovers_iff.mp hcov) {0}
    simp [p, inCut] at h0

end SignedCounterexample


/-! ### Integrality of Fujishige base polyhedra via laminar TU -/

section BasePolyhedronInt

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Fujishige base-polyhedron integrality: if `g : Finset R → ℤ` is crossing supermodular with
`g ∅ = 0`, `g univ = M`, and the real base polyhedron is nonempty, then it contains an integral
point `m : R → ℤ`. -/
private theorem exists_int_basePolyhedron [Nonempty R] {g : Finset R → ℤ} {M : ℤ}
    (hg_cs : IsCrossingSupermodular g) (hg0 : g ∅ = 0) (hgU : g Finset.univ = M)
    (hreal : ∃ m : R → ℝ,
      (∑ v : R, m v = (M : ℝ)) ∧ ∀ U : Finset R, (g U : ℝ) ≤ ∑ v ∈ U, m v) :
    ∃ m : R → ℤ, (∑ v : R, m v = M) ∧ ∀ U : Finset R, g U ≤ ∑ v ∈ U, m v := by
  classical
  let ProperSub := {U : Finset R // U.Nonempty ∧ U ≠ Finset.univ}
  let B : Set (R → ℝ) :=
    {m | (∑ v : R, m v = (M : ℝ)) ∧ ∀ U : Finset R, (g U : ℝ) ≤ ∑ v ∈ U, m v}
  let χ : Finset R → (R → ℝ) := fun U v => if v ∈ U then 1 else 0
  let tight (m : R → ℝ) : Finset ProperSub :=
    Finset.univ.filter fun U => (∑ v ∈ U.1, m v) = (g U.1 : ℝ)
  let tightSpan (m : R → ℝ) : Submodule ℝ (R → ℝ) :=
    Submodule.span ℝ
      (insert (fun _ : R => (1 : ℝ)) ((fun U : ProperSub => χ U.1) '' (tight m : Set ProperSub)))
  have hdim_ex : ∃ d : ℕ, ∃ m ∈ B, Module.finrank ℝ (tightSpan m) = d :=
    let ⟨m, hm⟩ := hreal; ⟨_, m, hm, rfl⟩
  have hdim_bdd : ∀ d, (∃ m ∈ B, Module.finrank ℝ (tightSpan m) = d) → d ≤ Fintype.card R := by
    rintro d ⟨m, _, rfl⟩
    calc Module.finrank ℝ (tightSpan m) ≤ Module.finrank ℝ (R → ℝ) := Submodule.finrank_le _
      _ = Fintype.card R := Module.finrank_pi ℝ
  let S_dim : Finset ℕ := (Finset.range (Fintype.card R + 1)).filter
    fun d => ∃ m ∈ B, Module.finrank ℝ (tightSpan m) = d
  have hS_dim_ne : S_dim.Nonempty := by
    obtain ⟨d, hd⟩ := hdim_ex
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdim_bdd d hd)), hd⟩⟩
  obtain ⟨m₀, hm₀B, hm₀_dim⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_dim hS_dim_ne)).2
  have hdim_max : ∀ m ∈ B, Module.finrank ℝ (tightSpan m) ≤ Module.finrank ℝ (tightSpan m₀) := by
    intro m hm
    rw [hm₀_dim]
    exact Finset.le_max' S_dim _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdim_bdd _ ⟨m, hm, rfl⟩)), m, hm, rfl⟩)
  have hspan_top : tightSpan m₀ = ⊤ := by
    by_contra hne_top
    have hlt_dim : Module.finrank ℝ (tightSpan m₀) < Module.finrank ℝ (R → ℝ) :=
      Submodule.finrank_lt hne_top
    let L : (R → ℝ) →ₗ[ℝ] (tight m₀ ⊕ Unit → ℝ) :=
      { toFun := fun d idx =>
          match idx with
          | .inl U => ∑ v ∈ U.1.1, d v
          | .inr () => ∑ v : R, d v
        map_add' := fun x y => by
          funext idx; rcases idx with U | ⟨⟩ <;> simp [Finset.sum_add_distrib]
        map_smul' := fun a x => by
          funext idx; rcases idx with U | ⟨⟩ <;> simp [Finset.mul_sum] }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hker
      have hrank : Module.finrank ℝ (LinearMap.range L) = Module.finrank ℝ (R → ℝ) :=
        LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker)
      let M_mat : Matrix (tight m₀ ⊕ Unit) R ℝ := Matrix.of fun idx v =>
        match idx with
        | .inl U => χ U.1.1 v
        | .inr () => 1
      have hLM : L = M_mat.mulVecLin := by
        ext d idx
        rcases idx with U | ⟨⟩
        · simp [L, M_mat, χ, mulVec, dotProduct]
        · simp [L, M_mat, mulVec, dotProduct]
      have hrange_sub : LinearMap.range M_matᵀ.mulVecLin ≤ tightSpan m₀ := by
        rintro _ ⟨c, rfl⟩
        have hcomb : M_matᵀ *ᵥ c = ∑ idx : tight m₀ ⊕ Unit, c idx • M_mat idx := by
          funext v
          simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [Matrix.mulVecLin_apply, hcomb]
        refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
        rcases idx with U | ⟨⟩
        · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨U.1, U.2, rfl⟩)
        · exact Submodule.subset_span (Set.mem_insert _ _)
      have hle_fin := Submodule.finrank_mono hrange_sub
      have heq_rank : Module.finrank ℝ (LinearMap.range M_matᵀ.mulVecLin) =
          Module.finrank ℝ (LinearMap.range L) := by
        rw [hLM]; change M_matᵀ.rank = M_mat.rank; exact Matrix.rank_transpose M_mat
      omega
    obtain ⟨d, hd_ker, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hd_sum : ∑ v : R, d v = 0 := congrFun hd_ker (.inr ())
    have hd_tight : ∀ U ∈ tight m₀, ∑ v ∈ U.1, d v = 0 := fun U hU =>
      congrFun hd_ker (.inl ⟨U, hU⟩)
    have hneg_ex : (Finset.univ.filter fun U : ProperSub => (∑ v ∈ U.1, d v) < 0).Nonempty := by
      have hex_v : ∃ v : R, d v < 0 := by
        by_contra h; push Not at h
        exact hd_ne (funext fun v => by
          change d v = 0
          have hle := Finset.single_le_sum (fun w _ => h w) (Finset.mem_univ v)
          linarith [h v, hd_sum])
      obtain ⟨v, hv⟩ := hex_v
      have hv_nu : ({v} : Finset R) ≠ Finset.univ := fun heq => by
        have : ∑ w : R, d w = d v := by rw [← heq, Finset.sum_singleton]
        linarith
      exact ⟨⟨{v}, Finset.singleton_nonempty v, hv_nu⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
    let Neg := Finset.univ.filter fun U : ProperSub => (∑ v ∈ U.1, d v) < 0
    let ratio : ProperSub → ℝ :=
      fun U => ((∑ v ∈ U.1, m₀ v) - (g U.1 : ℝ)) / (-(∑ v ∈ U.1, d v))
    obtain ⟨Ustar, hUstar, hUstar_min⟩ := Finset.exists_min_image Neg ratio hneg_ex
    let t : ℝ := ratio Ustar
    have ht_pos : 0 < t := by
      have hneg := (Finset.mem_filter.mp hUstar).2
      have hnt : Ustar ∉ tight m₀ := fun h => by linarith [hd_tight Ustar h]
      have hstrict : (g Ustar.1 : ℝ) < ∑ v ∈ Ustar.1, m₀ v :=
        lt_of_le_of_ne (hm₀B.2 Ustar.1) (Ne.symm fun h =>
          hnt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      exact div_pos (by linarith) (by linarith)
    let m₁ : R → ℝ := fun v => m₀ v + t * d v
    have hm₁B : m₁ ∈ B := by
      refine ⟨?_, fun U => ?_⟩
      · simp only [m₁, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero, hm₀B.1]
      · by_cases hE : U = ∅
        · rw [hE, hg0]; simp
        · by_cases hU : U = Finset.univ
          · rw [hU, hgU]
            simp only [m₁, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, add_zero,
              hm₀B.1, le_refl]
          · let UP : ProperSub := ⟨U, Finset.nonempty_iff_ne_empty.mpr hE, hU⟩
            have hsum_m₁ : ∑ v ∈ U, m₁ v = (∑ v ∈ U, m₀ v) + t * (∑ v ∈ U, d v) := by
              simp only [m₁, Finset.sum_add_distrib, ← Finset.mul_sum]
            rw [hsum_m₁]
            by_cases hneg : (∑ v ∈ U, d v) < 0
            · have hle := hUstar_min UP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg⟩)
              have hpos_den : 0 < -(∑ v ∈ U, d v) := by linarith
              have hmul : t * (-(∑ v ∈ U, d v)) ≤ (∑ v ∈ U, m₀ v) - (g U : ℝ) := by
                calc t * (-(∑ v ∈ U, d v)) ≤ ratio UP * (-(∑ v ∈ U, d v)) :=
                      mul_le_mul_of_nonneg_right hle (le_of_lt hpos_den)
                  _ = (∑ v ∈ U, m₀ v) - (g U : ℝ) := div_mul_cancel₀ _ (ne_of_gt hpos_den)
              linarith
            · have hnn : 0 ≤ ∑ v ∈ U, d v := not_lt.mp hneg
              have := hm₀B.2 U
              nlinarith
    have htight_sub : tight m₀ ⊆ tight m₁ := fun U hU =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [m₁, Finset.sum_add_distrib, ← Finset.mul_sum, hd_tight U hU, mul_zero, add_zero]
        exact (Finset.mem_filter.mp hU).2⟩
    have hUstar_tight : Ustar ∈ tight m₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hneg := (Finset.mem_filter.mp hUstar).2
      have hpos_den : 0 < -(∑ v ∈ Ustar.1, d v) := by linarith
      have hmul : t * (-(∑ v ∈ Ustar.1, d v)) = (∑ v ∈ Ustar.1, m₀ v) - (g Ustar.1 : ℝ) :=
        div_mul_cancel₀ _ (ne_of_gt hpos_den)
      simp only [m₁, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hspan_lt : tightSpan m₀ < tightSpan m₁ := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.insert_subset_insert
        (Set.image_mono (Finset.coe_subset.mpr htight_sub)))) fun heq => ?_
      have hmem : χ Ustar.1 ∈ tightSpan m₀ :=
        heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨Ustar, hUstar_tight, rfl⟩)
      have horth : ∀ x ∈ tightSpan m₀, x ⬝ᵥ d = 0 := fun x hx =>
        Submodule.span_induction
          (fun y hy => by
            rcases Set.mem_insert_iff.mp hy with rfl | ⟨U, hU, rfl⟩
            · simpa [dotProduct] using hd_sum
            · simpa [χ, dotProduct, Finset.sum_filter] using hd_tight U hU)
          (by simp) (fun _ _ _ _ ha hb => by simp [add_dotProduct, ha, hb])
          (fun _ _ _ ha => by simp [smul_dotProduct, ha]) hx
      have h0 := horth (χ Ustar.1) hmem
      have hneg := (Finset.mem_filter.mp hUstar).2
      have hchi : χ Ustar.1 ⬝ᵥ d = ∑ v ∈ Ustar.1, d v := by simp [χ, dotProduct]
      linarith
    have hlt := Submodule.finrank_lt_finrank_of_lt hspan_lt
    have hle := hdim_max m₁ hm₁B
    omega
  have htight_uncross : ∀ U ∈ tight m₀, ∀ W ∈ tight m₀, IsCrossing U.1 W.1 →
      ∃ UI ∈ tight m₀, ∃ UJ ∈ tight m₀, UI.1 = U.1 ∩ W.1 ∧ UJ.1 = U.1 ∪ W.1 := by
    intro U hU W hW hcr
    obtain ⟨_, _, ⟨c, hc⟩, ⟨d, hd⟩⟩ := isCrossing_iff.mp hcr
    have hI_prop : (U.1 ∩ W.1).Nonempty ∧ U.1 ∩ W.1 ≠ Finset.univ :=
      ⟨⟨c, hc⟩, fun h => by
        have hdI : d ∈ U.1 ∩ W.1 := h.symm ▸ Finset.mem_univ d
        exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left W.1 (Finset.mem_inter.mp hdI).1)⟩
    have hJ_prop : (U.1 ∪ W.1).Nonempty ∧ U.1 ∪ W.1 ≠ Finset.univ :=
      ⟨⟨c, Finset.mem_union_left W.1 (Finset.mem_inter.mp hc).1⟩,
        fun h => (Finset.mem_sdiff.mp hd).2 (h.symm ▸ Finset.mem_univ d)⟩
    have hm_mod : (∑ v ∈ U.1 ∪ W.1, m₀ v) + (∑ v ∈ U.1 ∩ W.1, m₀ v) =
        (∑ v ∈ U.1, m₀ v) + (∑ v ∈ W.1, m₀ v) := Finset.sum_union_inter
    have hUeq := (Finset.mem_filter.mp hU).2
    have hWeq := (Finset.mem_filter.mp hW).2
    have hcs : (g U.1 : ℝ) + (g W.1 : ℝ) ≤ (g (U.1 ∩ W.1) : ℝ) + (g (U.1 ∪ W.1) : ℝ) := by
      exact_mod_cast (isCrossingSupermodular_iff.mp hg_cs) U.1 W.1 hcr
    have hI_le := hm₀B.2 (U.1 ∩ W.1)
    have hJ_le := hm₀B.2 (U.1 ∪ W.1)
    exact ⟨⟨U.1 ∩ W.1, hI_prop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩,
      ⟨U.1 ∪ W.1, hJ_prop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩, rfl, rfl⟩
  let CF := (tight m₀).powerset.filter fun ℱ => ∀ U ∈ ℱ, ∀ W ∈ ℱ, ¬IsCrossing U.1 W.1
  have hCF_ne : CF.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨ℱ, hℱ_mem, hℱ_max⟩ := Finset.exists_max_image CF Finset.card hCF_ne
  obtain ⟨hℱ_sub, hℱ_cf⟩ := Finset.mem_filter.mp hℱ_mem
  rw [Finset.mem_powerset] at hℱ_sub
  let spanℱ : Submodule ℝ (R → ℝ) :=
    Submodule.span ℝ
      (insert (fun _ : R => (1 : ℝ)) ((fun U : ProperSub => χ U.1) '' (ℱ : Set ProperSub)))
  have hspanℱ_top : spanℱ = ⊤ := by
    rw [← hspan_top]
    refine le_antisymm
      (Submodule.span_mono (Set.insert_subset_insert
        (Set.image_mono (Finset.coe_subset.mpr hℱ_sub))))
      (Submodule.span_le.mpr ?_)
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨U, hU, rfl⟩
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · suffices hrec : ∀ (k : ℕ) (U : ProperSub), U ∈ tight m₀ →
          (ℱ.filter fun W => IsCrossing U.1 W.1).card = k → χ U.1 ∈ spanℱ from
        hrec _ U hU rfl
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro U hUt hk
        by_cases hk0 : k = 0
        · have hU_ℱ : U ∈ ℱ := by
            by_contra hnot
            have hins : insert U ℱ ∈ CF := by
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_powerset.mpr (Finset.insert_subset hUt hℱ_sub), ?_⟩
              intro A hA B hB hcr
              have hno : ∀ W ∈ ℱ, ¬IsCrossing U.1 W.1 := fun W hW h => by
                have hpos : 0 < (ℱ.filter fun W => IsCrossing U.1 W.1).card :=
                  Finset.card_pos.mpr ⟨W, Finset.mem_filter.mpr ⟨hW, h⟩⟩
                omega
              rcases Finset.mem_insert.mp hA with rfl | hA' <;>
              rcases Finset.mem_insert.mp hB with rfl | hB'
              · obtain ⟨⟨a, ha⟩, _, _, _⟩ := isCrossing_iff.mp hcr
                exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp ha).1
              · exact hno B hB' hcr
              · have hcr' := isCrossing_iff.mp hcr
                exact hno A hA' (isCrossing_iff.mpr ⟨hcr'.2.1, hcr'.1,
                  by rw [Finset.inter_comm]; exact hcr'.2.2.1,
                  by rw [Finset.union_comm]; exact hcr'.2.2.2⟩)
              · exact hℱ_cf A hA' B hB' hcr
            have hle := hℱ_max (insert U ℱ) hins
            rw [Finset.card_insert_of_notMem hnot] at hle
            omega
          exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨U, hU_ℱ, rfl⟩)
        · obtain ⟨W, hW_filt⟩ := Finset.card_pos.mp
            (by omega : 0 < (ℱ.filter fun W => IsCrossing U.1 W.1).card)
          obtain ⟨hW_ℱ, hUW_cr⟩ := Finset.mem_filter.mp hW_filt
          obtain ⟨UI, hUI, UJ, hUJ, hUI_eq, hUJ_eq⟩ :=
            htight_uncross U hUt W (hℱ_sub hW_ℱ) hUW_cr
          have hI_lt : (ℱ.filter fun Z => IsCrossing UI.1 Z.1).card < k := by
            rw [← hk]
            refine Finset.card_lt_card ⟨fun Z hZ => ?_, fun hsub => ?_⟩
            · obtain ⟨hZℱ, hZcr⟩ := Finset.mem_filter.mp hZ
              rw [hUI_eq] at hZcr
              exact Finset.mem_filter.mpr
                ⟨hZℱ, isCrossing_of_inter_crossing hUW_cr (hℱ_cf W hW_ℱ Z hZℱ) hZcr⟩
            · have hWcr := (Finset.mem_filter.mp (hsub hW_filt)).2
              rw [hUI_eq] at hWcr
              obtain ⟨⟨a, ha⟩, _, _, _⟩ := isCrossing_iff.mp hWcr
              exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp ha).1).2
          have hJ_lt : (ℱ.filter fun Z => IsCrossing UJ.1 Z.1).card < k := by
            rw [← hk]
            refine Finset.card_lt_card ⟨fun Z hZ => ?_, fun hsub => ?_⟩
            · obtain ⟨hZℱ, hZcr⟩ := Finset.mem_filter.mp hZ
              rw [hUJ_eq] at hZcr
              exact Finset.mem_filter.mpr
                ⟨hZℱ, isCrossing_of_union_crossing hUW_cr (hℱ_cf W hW_ℱ Z hZℱ) hZcr⟩
            · have hWcr := (Finset.mem_filter.mp (hsub hW_filt)).2
              rw [hUJ_eq] at hWcr
              obtain ⟨_, ⟨b, hb⟩, _, _⟩ := isCrossing_iff.mp hWcr
              exact (Finset.mem_sdiff.mp hb).2
                (Finset.mem_union_right U.1 (Finset.mem_sdiff.mp hb).1)
          have hlin : χ U.1 = χ UI.1 + χ UJ.1 - χ W.1 := by
            funext v
            simp only [χ, hUI_eq, hUJ_eq, Pi.sub_apply, Pi.add_apply]
            by_cases h1 : v ∈ U.1 <;> by_cases h2 : v ∈ W.1 <;> simp [h1, h2]
          rw [hlin]
          exact Submodule.sub_mem _
            (Submodule.add_mem _ (ih _ hI_lt UI hUI rfl) (ih _ hJ_lt UJ hUJ rfl))
            (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨W, hW_ℱ, rfl⟩))
  obtain ⟨r⟩ := ‹Nonempty R›
  let S_lam : ℱ → Finset R := fun U => if r ∈ U.1.1 then Finset.univ \ U.1.1 else U.1.1
  have hS_lam : IsLaminarFamily S_lam := by
    rw [isLaminarFamily_iff]
    intro U₁ U₂
    exact sideAvoid_laminar r U₁.1.1 U₂.1.1 (hℱ_cf U₁.1 U₁.2 U₂.1 U₂.2)
  let A_tu : Matrix (ℱ ⊕ Unit) R ℤ := Matrix.of fun row v =>
    match row with
    | .inl U => if v ∈ S_lam U then (1 : ℤ) else 0
    | .inr () => 1
  have hA_tu : A_tu.IsTotallyUnimodular := by
    convert laminar_incidence_with_allOnes_isTotallyUnimodular S_lam hS_lam using 1
    ext r v; rcases r with U | ⟨⟩ <;> simp [A_tu]
  let b_tu : ℱ ⊕ Unit → ℤ := fun row =>
    match row with
    | .inl U => if r ∈ U.1.1 then M - g U.1.1 else g U.1.1
    | .inr () => M
  have hsum_ind : ∀ (T : Finset R) (f : R → ℝ),
      (∑ v : R, ((if v ∈ T then (1 : ℤ) else 0 : ℤ) : ℝ) * f v) = ∑ v ∈ T, f v := fun T f => by
    calc ∑ v : R, ((if v ∈ T then (1 : ℤ) else 0 : ℤ) : ℝ) * f v
        = ∑ v : R, if v ∈ T then f v else 0 := Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ = ∑ v ∈ Finset.univ.filter (fun v : R => v ∈ T), f v := (Finset.sum_filter _ _).symm
      _ = ∑ v ∈ T, f v := by congr 1; ext v; simp
  have hAm₀ : A_tu.map (Int.cast : ℤ → ℝ) *ᵥ m₀ = fun row => (b_tu row : ℝ) := by
    funext row
    rcases row with U | ⟨⟩
    · simp only [A_tu, b_tu, S_lam, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply]
      have hUtight := (Finset.mem_filter.mp (hℱ_sub U.2)).2
      by_cases hr : r ∈ U.1.1
      · simp only [hr, ↓reduceIte, Int.cast_sub, hsum_ind]
        have hcomp := Finset.sum_sdiff (f := m₀) (Finset.subset_univ U.1.1)
        linarith [hm₀B.1]
      · simp only [hr, ↓reduceIte, hsum_ind, hUtight]
    · simp only [A_tu, b_tu, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_one,
        one_mul]
      exact hm₀B.1
  have hmin : ∀ w : R → ℝ, (∀ v, m₀ v = 0 → w v = 0) →
      A_tu.map (Int.cast : ℤ → ℝ) *ᵥ w = 0 → w = 0 := by
    intro w _ hAw
    have hw_1 : ∑ v : R, w v = 0 := by
      simpa [A_tu, mulVec, dotProduct] using congrFun hAw (.inr ())
    have hw_U : ∀ U ∈ ℱ, ∑ v ∈ U.1, w v = 0 := by
      intro U hU
      have hrow := congrFun hAw (.inl ⟨U, hU⟩)
      simp only [A_tu, S_lam, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
        Pi.zero_apply] at hrow
      by_cases hr : r ∈ U.1
      · simp only [hr, ↓reduceIte, hsum_ind] at hrow
        have hcomp := Finset.sum_sdiff (f := w) (Finset.subset_univ U.1)
        linarith
      · simp only [hr, ↓reduceIte, hsum_ind] at hrow
        exact hrow
    have horth : ∀ x ∈ spanℱ, x ⬝ᵥ w = 0 := fun x hx =>
      Submodule.span_induction
        (fun y hy => by
          rcases Set.mem_insert_iff.mp hy with rfl | ⟨U, hU, rfl⟩
          · simpa [dotProduct] using hw_1
          · simpa [χ, dotProduct, Finset.sum_filter] using hw_U U hU)
        (by simp) (fun _ _ _ _ ha hb => by simp [add_dotProduct, ha, hb])
        (fun _ _ _ ha => by simp [smul_dotProduct, ha]) hx
    have hww : w ⬝ᵥ w = 0 := horth w (hspanℱ_top.symm ▸ Submodule.mem_top)
    funext v
    have hsq : w v * w v = 0 := by
      have hle : w v * w v ≤ ∑ u : R, w u * w u :=
        Finset.single_le_sum (fun u _ => mul_self_nonneg (w u)) (Finset.mem_univ v)
      have hnn := mul_self_nonneg (w v)
      change ∑ u : R, w u * w u = 0 at hww
      linarith
    exact mul_self_eq_zero.mp hsq
  obtain ⟨m_int, hm_eq⟩ := exists_int_solution_of_isTotallyUnimodular hA_tu hAm₀ hmin
  refine ⟨m_int, ?_, fun U => ?_⟩
  · have hsum := hm₀B.1; rw [hm_eq] at hsum; dsimp only at hsum; exact_mod_cast hsum
  · have hle := hm₀B.2 U; rw [hm_eq] at hle; dsimp only at hle; exact_mod_cast hle

/-- **Fujishige's base polyhedron theorem (integral existence)**: for a crossing-supermodular
function `g : Finset R → ℤ` with `g ∅ = 0`, `g univ = M`, satisfying the partition bound (A) and
co-partition bound (B), there exists an integral vector `m : R → ℤ` with `∑_v m v = M` and
`∀ U, g U ≤ ∑_{v ∈ U} m v`. -/
theorem exists_int_basePolyhedron_of_crossingSupermodular [Nonempty R]
    {g : Finset R → ℤ} {M : ℤ}
    (hg_cs : IsCrossingSupermodular g) (hg0 : g ∅ = 0) (hgU : g Finset.univ = M)
    (hA : ∀ π : Setoid R, (∑ P ∈ parts π, g P) ≤ M)
    (hB : ∀ π : Setoid R, (∑ P ∈ parts π, g (Finset.univ \ P)) ≤ ((rank π : ℤ) - 1) * M) :
    ∃ m : R → ℤ, (∑ v : R, m v = M) ∧ ∀ U : Finset R, g U ≤ ∑ v ∈ U, m v :=
  exists_int_basePolyhedron hg_cs hg0 hgU
    (exists_real_basePolyhedron_of_crossingSupermodular hg_cs hg0 hgU hA hB)


end BasePolyhedronInt

/-! ### Theorem `theorem:aloo` (Frank, Király & Király 2003) -/

section FKK

variable {R ι : Type*} [Fintype R] [DecidableEq R] [Fintype ι]

/-- Helper: counting pairs in `Σ v : R, Fin (k v)` whose first coordinate lies in `U`. -/
private theorem card_sigma_filter_fst (k : R → ℕ) (U : Finset R) :
    (Finset.univ.filter fun b : Σ v : R, Fin (k v) => b.1 ∈ U).card = ∑ v ∈ U, k v := by
  classical
  calc (Finset.univ.filter fun b : Σ v : R, Fin (k v) => b.1 ∈ U).card
      = ∑ v ∈ U, (Finset.univ.filter fun b : Σ v : R, Fin (k v) => b.1 = v).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext b; simp
        · intro v₁ _ v₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro b h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ = ∑ v ∈ U, k v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Fintype.card_fin (k v), ← Finset.card_univ]
        refine Finset.card_bij
          (fun (b : Σ v : R, Fin (k v)) (hb : b ∈ Finset.univ.filter fun b => b.1 = v) =>
            (show b.1 = v from (Finset.mem_filter.mp hb).2) ▸ b.2)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro b₁ h₁ b₂ h₂ heq
          have hv₁ : b₁.1 = v := (Finset.mem_filter.mp h₁).2
          have hv₂ : b₂.1 = v := (Finset.mem_filter.mp h₂).2
          cases b₁ with | mk v₁ k₁ =>
          cases b₂ with | mk v₂ k₂ =>
          dsimp only at hv₁ hv₂ heq
          cases hv₁; cases hv₂
          exact congrArg (Sigma.mk _) heq
        · intro j _
          exact ⟨⟨v, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩

/-- **Theorem `theorem:aloo`** (Frank, Király & Király [FKK03b], `main.tex:2431-2436`, with the
sharp nonnegativity hypothesis `hp_nn : ∀ U, 0 ≤ p U`): a hypergraph `(R, 𝒳)` admits an
orientation covering a nonnegative crossing-supermodular function `p : 2^R → ℤ` if and only if
every partition `π` of `R` satisfies both (a) and (b). -/
theorem fkk_orientation_iff [Nonempty R] (𝒳 : ι → Finset R) (h𝒳_ne : ∀ e, (𝒳 e).Nonempty)
    (p : Finset R → ℤ) (hp_nn : ∀ U, 0 ≤ p U) (hp_cs : IsCrossingSupermodular p) :
    (∃ head : ι → R, IsOrientation 𝒳 head ∧ OrientationCovers 𝒳 head p) ↔
      (∀ π : Setoid R,
        (∑ P ∈ parts π, p P) ≤ ∑ e : ι, (min 1 (rankContrib π (𝒳 e)) : ℤ)) ∧
      (∀ π : Setoid R,
        (∑ P ∈ parts π, p (Finset.univ \ P)) ≤ ∑ e : ι, (rankContrib π (𝒳 e) : ℤ)) := by
  classical
  constructor
  · rintro ⟨head, hori, hcov⟩
    refine ⟨fun π => ?_, fun π => ?_⟩
    · calc ∑ P ∈ parts π, p P
          ≤ ∑ P ∈ parts π, ((inCut 𝒳 head P).card : ℤ) :=
            Finset.sum_le_sum fun P _ => (orientationCovers_iff.mp hcov) P
        _ = ∑ e : ι, (((parts π).filter fun P => e ∈ inCut 𝒳 head P).card : ℤ) := by
            have h1 : ∀ P : Finset R, ((inCut 𝒳 head P).card : ℤ) =
                ∑ e : ι, if e ∈ inCut 𝒳 head P then (1 : ℤ) else 0 := fun P => by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_filter]
              congr 1; ext e; simp
            have h2 : ∀ e : ι, (((parts π).filter fun P => e ∈ inCut 𝒳 head P).card : ℤ) =
                ∑ P ∈ parts π, if e ∈ inCut 𝒳 head P then (1 : ℤ) else 0 := fun e => by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            simp_rw [h1, h2]
            exact Finset.sum_comm
        _ = ∑ e : ι, (min 1 (rankContrib π (𝒳 e)) : ℤ) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            let Pe := part π (Quotient.mk π (head e))
            have hPe_mem : Pe ∈ parts π := mem_parts_iff.mpr ⟨Quotient.mk π (head e), rfl⟩
            have hhead_Pe : head e ∈ Pe := (mem_part π _ _).mpr rfl
            have huniq_P : ∀ P ∈ parts π, head e ∈ P → P = Pe := by
              intro P hP hhead
              obtain ⟨c, rfl⟩ := mem_parts_iff.mp hP
              rw [((mem_part π c (head e)).mp hhead).symm]
            by_cases hsub : 𝒳 e ⊆ Pe
            · have hrc0 : rankContrib π (𝒳 e) = 0 := by
                have ht : touchedParts π (𝒳 e) = {Quotient.mk π (head e)} := by
                  ext c; simp only [mem_touchedParts, Finset.mem_singleton]
                  constructor
                  · rintro ⟨x, hx, rfl⟩; exact (mem_part π _ x).mp (hsub hx)
                  · rintro rfl; exact ⟨head e, hori e, rfl⟩
                rw [rankContrib_eq_card_touchedParts_sub_one, ht, Finset.card_singleton]
              have hempty : ((parts π).filter fun P => e ∈ inCut 𝒳 head P) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro P hP hmem
                obtain ⟨hh, hns⟩ := mem_inCut.mp hmem
                exact hns (huniq_P P hP hh ▸ hsub)
              rw [hempty, hrc0]; simp
            · have hrc_pos : 1 ≤ rankContrib π (𝒳 e) := by
                have hnotall : ∃ x ∈ 𝒳 e, x ∉ Pe := by
                  by_contra h; push Not at h; exact hsub h
                obtain ⟨x, hx, hxnot⟩ := hnotall
                have hne : Quotient.mk π x ≠ Quotient.mk π (head e) := fun h =>
                  hxnot ((mem_part π _ x).mpr h)
                have hsub2 : ({Quotient.mk π x, Quotient.mk π (head e)} : Finset (Quotient π)) ⊆
                    touchedParts π (𝒳 e) := by
                  intro c hc
                  rcases Finset.mem_insert.mp hc with rfl | hc'
                  · exact mem_touchedParts.mpr ⟨x, hx, rfl⟩
                  · rw [Finset.mem_singleton.mp hc']
                    exact mem_touchedParts.mpr ⟨head e, hori e, rfl⟩
                have hcard2 := Finset.card_le_card hsub2
                rw [Finset.card_pair hne] at hcard2
                rw [rankContrib_eq_card_touchedParts_sub_one]; omega
              have hsing : ((parts π).filter fun P => e ∈ inCut 𝒳 head P) = {Pe} := by
                ext P; simp only [Finset.mem_filter, Finset.mem_singleton]
                constructor
                · rintro ⟨hP, hmem⟩; exact huniq_P P hP (mem_inCut.mp hmem).1
                · rintro rfl; exact ⟨hPe_mem, mem_inCut.mpr ⟨hhead_Pe, hsub⟩⟩
              have h1 : (1 : ℤ) ≤ (rankContrib π (𝒳 e) : ℤ) := by exact_mod_cast hrc_pos
              rw [hsing, Finset.card_singleton, min_eq_left h1]; simp
    · calc ∑ P ∈ parts π, p (Finset.univ \ P)
          ≤ ∑ P ∈ parts π, ((inCut 𝒳 head (Finset.univ \ P)).card : ℤ) :=
            Finset.sum_le_sum fun P _ => (orientationCovers_iff.mp hcov) (Finset.univ \ P)
        _ = ∑ e : ι, (((parts π).filter fun P => e ∈ inCut 𝒳 head (Finset.univ \ P)).card : ℤ) := by
            have h1 : ∀ P : Finset R, ((inCut 𝒳 head (Finset.univ \ P)).card : ℤ) =
                ∑ e : ι, if e ∈ inCut 𝒳 head (Finset.univ \ P) then (1 : ℤ) else 0 := fun P => by
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_filter]
              congr 1; ext e; simp
            have h2 : ∀ e : ι,
                (((parts π).filter fun P => e ∈ inCut 𝒳 head (Finset.univ \ P)).card : ℤ) =
                ∑ P ∈ parts π, if e ∈ inCut 𝒳 head (Finset.univ \ P) then (1 : ℤ) else 0 := by
              intro e
              rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            simp_rw [h1, h2]
            exact Finset.sum_comm
        _ = ∑ e : ι, (rankContrib π (𝒳 e) : ℤ) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have hcard_eq : ((parts π).filter fun P => e ∈ inCut 𝒳 head (Finset.univ \ P)).card =
                rankContrib π (𝒳 e) := by
              have hhead_t : Quotient.mk π (head e) ∈ touchedParts π (𝒳 e) :=
                mem_touchedParts.mpr ⟨head e, hori e, rfl⟩
              have hbij : ((parts π).filter fun P => e ∈ inCut 𝒳 head (Finset.univ \ P)).card =
                  ((touchedParts π (𝒳 e)).erase (Quotient.mk π (head e))).card := by
                refine Finset.card_bij (fun P _ =>
                    if h : ∃ c : Quotient π, part π c = P then Classical.choose h else
                      Quotient.mk π (head e)) ?_ ?_ ?_
                · intro P hP
                  obtain ⟨hPpart, hin⟩ := Finset.mem_filter.mp hP
                  have hex := mem_parts_iff.mp hPpart
                  simp only [hex, ↓reduceDIte]
                  let c := Classical.choose hex
                  have hc : part π c = P := Classical.choose_spec hex
                  obtain ⟨hh, hns⟩ := mem_inCut.mp hin
                  have hne : c ≠ Quotient.mk π (head e) := fun hEq =>
                    (Finset.mem_sdiff.mp hh).2 (hc ▸ hEq ▸ (mem_part π _ _).mpr rfl)
                  have hnot_sub : ∃ x ∈ 𝒳 e, x ∈ P := by
                    by_contra hno; push Not at hno
                    exact hns fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno x hx⟩
                  obtain ⟨x, hx, hxP⟩ := hnot_sub
                  exact Finset.mem_erase.mpr
                    ⟨hne, mem_touchedParts.mpr ⟨x, hx, (mem_part π c x).mp (hc.symm ▸ hxP)⟩⟩
                · intro P₁ h₁ P₂ h₂ heq
                  have hex₁ := mem_parts_iff.mp (Finset.mem_filter.mp h₁).1
                  have hex₂ := mem_parts_iff.mp (Finset.mem_filter.mp h₂).1
                  simp only [hex₁, hex₂, ↓reduceDIte] at heq
                  rw [← Classical.choose_spec hex₁, ← Classical.choose_spec hex₂, heq]
                · intro c hc
                  obtain ⟨hne, hct⟩ := Finset.mem_erase.mp hc
                  obtain ⟨x, hx, hxc⟩ := mem_touchedParts.mp hct
                  refine ⟨part π c, Finset.mem_filter.mpr
                    ⟨mem_parts_iff.mpr ⟨c, rfl⟩, mem_inCut.mpr ⟨?_, ?_⟩⟩, ?_⟩
                  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
                    exact hne ((mem_part π c (head e)).mp h).symm
                  · intro hsub
                    exact (Finset.mem_sdiff.mp (hsub hx)).2 ((mem_part π c x).mpr hxc)
                  · have hex : ∃ c' : Quotient π, part π c' = part π c := ⟨c, rfl⟩
                    simp only [hex, ↓reduceDIte]
                    have hx' : x ∈ part π (Classical.choose hex) :=
                      (Classical.choose_spec hex).symm ▸ (mem_part π c x).mpr hxc
                    exact ((mem_part π _ x).mp hx').symm.trans hxc
              rw [hbij, Finset.card_erase_of_mem hhead_t, rankContrib_eq_card_touchedParts_sub_one]
            exact_mod_cast hcard_eq
  · rintro ⟨ha, hb⟩
    let i𝒳 : Finset R → ℕ := fun U => (Finset.univ.filter fun e : ι => 𝒳 e ⊆ U).card
    let g : Finset R → ℤ := fun U => p U + (i𝒳 U : ℤ)
    let M : ℤ := (Fintype.card ι : ℤ)
    have hp_top : p Finset.univ = 0 := by
      have h1 := ha ⊤
      rw [parts_top, Finset.sum_singleton] at h1
      have hrhs : (∑ e : ι, (min 1 (rankContrib (⊤ : Setoid R) (𝒳 e)) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        obtain ⟨x, hx⟩ := h𝒳_ne e
        have heq : touchedParts (⊤ : Setoid R) (𝒳 e) = {Quotient.mk ⊤ x} := by
          ext c; simp only [mem_touchedParts, Finset.mem_singleton]
          constructor
          · rintro ⟨y, _, rfl⟩; exact Quotient.sound trivial
          · rintro rfl; exact ⟨x, hx, rfl⟩
        rw [rankContrib_eq_card_touchedParts_sub_one, heq, Finset.card_singleton]; simp
      linarith [hp_nn Finset.univ]
    have hp_bot : p ∅ = 0 := by
      have h1 := hb ⊤
      rw [parts_top, Finset.sum_singleton, Finset.sdiff_self] at h1
      have hrhs : (∑ e : ι, (rankContrib (⊤ : Setoid R) (𝒳 e) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        obtain ⟨x, hx⟩ := h𝒳_ne e
        have heq : touchedParts (⊤ : Setoid R) (𝒳 e) = {Quotient.mk ⊤ x} := by
          ext c; simp only [mem_touchedParts, Finset.mem_singleton]
          constructor
          · rintro ⟨y, _, rfl⟩; exact Quotient.sound trivial
          · rintro rfl; exact ⟨x, hx, rfl⟩
        rw [rankContrib_eq_card_touchedParts_sub_one, heq, Finset.card_singleton]; simp
      linarith [hp_nn ∅]
    have hg0 : g ∅ = 0 := by
      have hi0 : i𝒳 ∅ = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ hsub; exact Finset.not_nonempty_empty ((h𝒳_ne e).mono hsub)
      simp [g, hp_bot, hi0]
    have hgU : g Finset.univ = M := by
      have hiU : i𝒳 Finset.univ = Fintype.card ι := by simp [i𝒳]
      simp [g, M, hp_top, hiU]
    have hg_cs : IsCrossingSupermodular g := by
      rw [isCrossingSupermodular_iff]
      intro U W hcr
      have hp_ineq := (isCrossingSupermodular_iff.mp hp_cs) U W hcr
      have hi_ineq : i𝒳 U + i𝒳 W ≤ i𝒳 (U ∩ W) + i𝒳 (U ∪ W) := by
        simp only [i𝒳, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases h1 : 𝒳 e ⊆ U <;> by_cases h2 : 𝒳 e ⊆ W
        · have hI : 𝒳 e ⊆ U ∩ W := Finset.subset_inter h1 h2
          have hJ : 𝒳 e ⊆ U ∪ W := h1.trans Finset.subset_union_left
          simp [h1, h2, hI, hJ]
        · have hJ : 𝒳 e ⊆ U ∪ W := h1.trans Finset.subset_union_left
          simp [h1, h2, hJ]
        · have hJ : 𝒳 e ⊆ U ∪ W := h2.trans Finset.subset_union_right
          simp [h1, h2, hJ]
        · simp [h1, h2]
      dsimp only [g]
      omega
    have hgA : ∀ π : Setoid R, (∑ P ∈ parts π, g P) ≤ M := by
      intro π
      have hi_sum : (∑ P ∈ parts π, (i𝒳 P : ℤ)) +
          (∑ e : ι, (min 1 (rankContrib π (𝒳 e)) : ℤ)) = M := by
        have hswap : ∑ P ∈ parts π, (i𝒳 P : ℤ) =
            ∑ e : ι, (((parts π).filter fun P => 𝒳 e ⊆ P).card : ℤ) := by
          simp_rw [i𝒳, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        calc ∑ e : ι, ((((parts π).filter fun P => 𝒳 e ⊆ P).card : ℤ) +
                (min 1 (rankContrib π (𝒳 e)) : ℤ))
            = ∑ _e : ι, (1 : ℤ) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              obtain ⟨x₀, hx₀⟩ := h𝒳_ne e
              let P₀ := part π (Quotient.mk π x₀)
              by_cases hsub : 𝒳 e ⊆ P₀
              · have hrc0 : rankContrib π (𝒳 e) = 0 := by
                  have ht : touchedParts π (𝒳 e) = {Quotient.mk π x₀} := by
                    ext c; simp only [mem_touchedParts, Finset.mem_singleton]
                    constructor
                    · rintro ⟨x, hx, rfl⟩; exact (mem_part π _ x).mp (hsub hx)
                    · rintro rfl; exact ⟨x₀, hx₀, rfl⟩
                  rw [rankContrib_eq_card_touchedParts_sub_one, ht, Finset.card_singleton]
                have hsing : ((parts π).filter fun P => 𝒳 e ⊆ P) = {P₀} := by
                  ext P; simp only [Finset.mem_filter, Finset.mem_singleton]
                  constructor
                  · rintro ⟨hP, hPsub⟩
                    obtain ⟨c, rfl⟩ := mem_parts_iff.mp hP
                    rw [((mem_part π c x₀).mp (hPsub hx₀)).symm]
                  · rintro rfl; exact ⟨mem_parts_iff.mpr ⟨Quotient.mk π x₀, rfl⟩, hsub⟩
                rw [hsing, hrc0]; simp
              · have hrc_pos : 1 ≤ rankContrib π (𝒳 e) := by
                  have hex : ∃ y ∈ 𝒳 e, y ∉ P₀ := by
                    by_contra h; push Not at h; exact hsub h
                  obtain ⟨y, hy, hynot⟩ := hex
                  have hne : Quotient.mk π y ≠ Quotient.mk π x₀ := fun h =>
                    hynot ((mem_part π _ y).mpr h)
                  have hsub2 : ({Quotient.mk π y, Quotient.mk π x₀} : Finset (Quotient π)) ⊆
                      touchedParts π (𝒳 e) := by
                    intro c hc
                    rcases Finset.mem_insert.mp hc with rfl | hc'
                    · exact mem_touchedParts.mpr ⟨y, hy, rfl⟩
                    · rw [Finset.mem_singleton.mp hc']; exact mem_touchedParts.mpr ⟨x₀, hx₀, rfl⟩
                  have hcard2 := Finset.card_le_card hsub2
                  rw [Finset.card_pair hne] at hcard2
                  rw [rankContrib_eq_card_touchedParts_sub_one]; omega
                have hempty : ((parts π).filter fun P => 𝒳 e ⊆ P) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro P hP hPsub
                  obtain ⟨c, rfl⟩ := mem_parts_iff.mp hP
                  have hceq : c = Quotient.mk π x₀ := ((mem_part π c x₀).mp (hPsub hx₀)).symm
                  rw [hceq] at hPsub
                  exact hsub hPsub
                have h1 : (1 : ℤ) ≤ (rankContrib π (𝒳 e) : ℤ) := by exact_mod_cast hrc_pos
                rw [hempty, min_eq_left h1]; simp
          _ = M := by simp [M]
      have hsplit : ∑ P ∈ parts π, g P = (∑ P ∈ parts π, p P) + ∑ P ∈ parts π, (i𝒳 P : ℤ) :=
        Finset.sum_add_distrib
      linarith [ha π]
    have hgB : ∀ π : Setoid R, (∑ P ∈ parts π, g (Finset.univ \ P)) ≤ ((rank π : ℤ) - 1) * M := by
      intro π
      have hi_sum : (∑ P ∈ parts π, (i𝒳 (Finset.univ \ P) : ℤ)) +
          (∑ e : ι, (rankContrib π (𝒳 e) : ℤ)) = ((rank π : ℤ) - 1) * M := by
        have hswap : ∑ P ∈ parts π, (i𝒳 (Finset.univ \ P) : ℤ) =
            ∑ e : ι, (((parts π).filter fun P => 𝒳 e ⊆ Finset.univ \ P).card : ℤ) := by
          simp_rw [i𝒳, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
          exact Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        calc ∑ e : ι, ((((parts π).filter fun P => 𝒳 e ⊆ Finset.univ \ P).card : ℤ) +
                (rankContrib π (𝒳 e) : ℤ))
            = ∑ _e : ι, ((rank π : ℤ) - 1) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              have hdisj_card : ((parts π).filter fun P => 𝒳 e ⊆ Finset.univ \ P).card +
                  ((parts π).filter fun P => ¬𝒳 e ⊆ Finset.univ \ P).card = (parts π).card :=
                Finset.card_filter_add_card_filter_not _
              have htouch : ((parts π).filter fun P => ¬𝒳 e ⊆ Finset.univ \ P).card =
                  (touchedParts π (𝒳 e)).card := by
                refine Finset.card_bij (fun P _ =>
                    if h : ∃ c : Quotient π, part π c = P then Classical.choose h else
                      Quotient.mk π (Classical.choose (h𝒳_ne e))) ?_ ?_ ?_
                · intro P hP
                  obtain ⟨hPpart, hns⟩ := Finset.mem_filter.mp hP
                  have hex := mem_parts_iff.mp hPpart
                  simp only [hex, ↓reduceDIte]
                  have hex_x : ∃ x ∈ 𝒳 e, x ∈ P := by
                    by_contra hno; push Not at hno
                    exact hns fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno x hx⟩
                  obtain ⟨x, hx, hxP⟩ := hex_x
                  exact mem_touchedParts.mpr
                    ⟨x, hx, (mem_part π _ x).mp ((Classical.choose_spec hex).symm ▸ hxP)⟩
                · intro P₁ h₁ P₂ h₂ heq
                  have hex₁ := mem_parts_iff.mp (Finset.mem_filter.mp h₁).1
                  have hex₂ := mem_parts_iff.mp (Finset.mem_filter.mp h₂).1
                  simp only [hex₁, hex₂, ↓reduceDIte] at heq
                  rw [← Classical.choose_spec hex₁, ← Classical.choose_spec hex₂, heq]
                · intro c hc
                  obtain ⟨x, hx, hxc⟩ := mem_touchedParts.mp hc
                  refine ⟨part π c, Finset.mem_filter.mpr
                    ⟨mem_parts_iff.mpr ⟨c, rfl⟩, fun hsub =>
                      (Finset.mem_sdiff.mp (hsub hx)).2 ((mem_part π c x).mpr hxc)⟩, ?_⟩
                  have hex : ∃ c' : Quotient π, part π c' = part π c := ⟨c, rfl⟩
                  simp only [hex, ↓reduceDIte]
                  have hx' : x ∈ part π (Classical.choose hex) :=
                    (Classical.choose_spec hex).symm ▸ (mem_part π c x).mpr hxc
                  exact ((mem_part π _ x).mp hx').symm.trans hxc
              have hrc_add := rankContrib_add_one (π := π) (h𝒳_ne e)
              have hcp := card_parts π
              omega
          _ = ((rank π : ℤ) - 1) * M := by simp [M]; ring
      have hsplit : ∑ P ∈ parts π, g (Finset.univ \ P) =
          (∑ P ∈ parts π, p (Finset.univ \ P)) + ∑ P ∈ parts π, (i𝒳 (Finset.univ \ P) : ℤ) :=
        Finset.sum_add_distrib
      linarith [hb π]
    obtain ⟨m, hm_sum, hm_ge⟩ :=
      exists_int_basePolyhedron_of_crossingSupermodular hg_cs hg0 hgU hgA hgB
    have hm_nn : ∀ v : R, 0 ≤ m v := fun v => by
      have h1 := hm_ge {v}; rw [Finset.sum_singleton] at h1
      have hg_nn : 0 ≤ g {v} := by
        dsimp only [g]; linarith [hp_nn {v}, Nat.cast_nonneg (α := ℤ) (i𝒳 {v})]
      linarith
    let B := Σ v : R, Fin (m v).toNat
    let t : ι → Finset B := fun e => Finset.univ.filter fun b => b.1 ∈ 𝒳 e
    have hhall : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := by
      intro s
      let U_s : Finset R := s.biUnion 𝒳
      have hcard_bi : (s.biUnion t).card = ∑ v ∈ U_s, (m v).toNat := by
        have hset : s.biUnion t = Finset.univ.filter (fun b : B => b.1 ∈ U_s) := by
          ext b; simp [t, U_s]
        rw [hset]
        exact card_sigma_filter_fst (fun v => (m v).toNat) U_s
      have hs_le_i : s.card ≤ i𝒳 U_s :=
        Finset.card_le_card fun e he =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_biUnion_of_mem 𝒳 he⟩
      have hm_le : (i𝒳 U_s : ℤ) ≤ ∑ v ∈ U_s, m v := by
        have h1 := hm_ge U_s; have h2 := hp_nn U_s; dsimp only [g] at h1; linarith
      have hcast_m : ((∑ v ∈ U_s, (m v).toNat : ℕ) : ℤ) = ∑ v ∈ U_s, m v := by
        push_cast; exact Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (hm_nn v)
      rw [hcard_bi]; omega
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
    have hcard_B : Fintype.card B = Fintype.card ι := by
      rw [Fintype.card_sigma]
      have hcast : ((∑ v : R, Fintype.card (Fin (m v).toNat) : ℕ) : ℤ) = (Fintype.card ι : ℤ) := by
        simp only [Fintype.card_fin, Nat.cast_sum]
        change _ = M
        rw [← hm_sum]
        exact Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (hm_nn v)
      exact_mod_cast hcast
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_B.symm⟩
    let head : ι → R := fun e => (f e).1
    refine ⟨head, fun e => (Finset.mem_filter.mp (hf_mem e)).2, ?_⟩
    rw [orientationCovers_iff]
    intro U
    have hdeg_U : ((Finset.univ.filter fun e : ι => head e ∈ U).card : ℤ) = ∑ v ∈ U, m v := by
      have h1 : (Finset.univ.filter fun e : ι => head e ∈ U).card =
          (Finset.univ.filter fun b : B => b.1 ∈ U).card := by
        refine Finset.card_bij (fun e _ => f e)
          (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
          (fun _ _ _ _ h => hf_inj h) ?_
        intro b hb
        obtain ⟨e, rfl⟩ := hf_bij.2 b
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩
      rw [h1, card_sigma_filter_fst (fun v => (m v).toNat) U, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ => Int.toNat_of_nonneg (hm_nn v)
    have hsplit : (Finset.univ.filter fun e : ι => head e ∈ U).card =
        i𝒳 U + (inCut 𝒳 head U).card := by
      have hdisj : Disjoint (Finset.univ.filter fun e : ι => 𝒳 e ⊆ U) (inCut 𝒳 head U) := by
        rw [Finset.disjoint_left]; intro e h1 h2
        exact (mem_inCut.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : (Finset.univ.filter fun e : ι => 𝒳 e ⊆ U) ∪ inCut 𝒳 head U =
          Finset.univ.filter fun e : ι => head e ∈ U := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_inCut]
        constructor
        · rintro (hsub | ⟨hh, _⟩)
          · exact hsub (Finset.mem_filter.mp (hf_mem e)).2
          · exact hh
        · intro hh
          by_cases hsub : 𝒳 e ⊆ U
          · exact Or.inl hsub
          · exact Or.inr ⟨hh, hsub⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hge := hm_ge U; dsimp only [g] at hge; omega

end FKK

end Papers.arxiv_0910_0281
