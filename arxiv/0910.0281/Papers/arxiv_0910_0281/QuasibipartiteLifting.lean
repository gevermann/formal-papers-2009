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

public import Papers.arxiv_0910_0281.BidirectedComparison
public import Papers.arxiv_0910_0281.TotalUnimodularity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bidirected Cut vs. Directed Hypergraph Relaxation in Quasibipartite Instances (Section 3.3)

This module formalizes Section 3.3 of Deeparnab Chakrabarty, Jochen Könemann, and David Pritchard,
*"Hypergraphic LP Relaxations for Steiner Trees"* (`arXiv:0910.0281`, `main.tex:1239-1521`).

## Main results

* `Papers.«arxiv-0910.0281».exists_feasibleBD_of_laminar_DD`: Lemma `lem:main-qb`, lifting a
  laminar feasible solution of `(D_D)` to a feasible solution of `(B_D)` of equal value on any
  quasibipartite Steiner tree instance.
* `Papers.«arxiv-0910.0281».optD_le_optB_of_quasibipartite`: Theorem `theorem:lifting`,
  $\mathrm{OPT}(\mathcal{D}) \le \mathrm{OPT}(\mathcal{B})$ on quasibipartite instances.
* `Papers.«arxiv-0910.0281».optB_eq_optD_of_quasibipartite`: combining Lemma `lem:simple` and
  Theorem `theorem:lifting`, $\mathrm{OPT}(\mathcal{B}) = \mathrm{OPT}(\mathcal{D})$ on
  quasibipartite instances.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset Matrix

/-! ### Lifting Procedure for Quasibipartite Instances (`lem:main-qb`, `theorem:lifting`) -/

section QuasibipartiteLifting

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Project a vertex subset `U ⊆ V` onto the terminal subtype `inst.Terminal`. -/
def projTerm (inst : SteinerInstance V) (U : Finset V) : Finset inst.Terminal :=
  Finset.univ.filter fun t : inst.Terminal => t.1 ∈ U

theorem mem_projTerm (inst : SteinerInstance V) (U : Finset V) (t : inst.Terminal) :
    t ∈ projTerm inst U ↔ t.1 ∈ U := by
  simp [projTerm]

/-- Project a valid vertex subset `U ∈ valid(V)` onto `ValidSubset inst.rootTerm`. -/
def projValidTerm (inst : SteinerInstance V) (U : ValidVertSubset inst) :
    ValidSubset inst.rootTerm :=
  ⟨projTerm inst U.1,
    by
      obtain ⟨v, hv⟩ := U.2.1
      rw [Finset.mem_inter] at hv
      exact ⟨⟨v, hv.2⟩, (mem_projTerm inst U.1 _).mpr hv.1⟩,
    fun h => by
      have h1 : inst.rootTerm.1 ∈ U.1 := (mem_projTerm inst U.1 _).mp h
      rw [inst.rootTerm_val] at h1
      exact U.2.2 h1⟩

/-- Invariant maintained while lifting a laminar `(D_D)` solution `z₀` over a processed set of
Steiner vertices (`main.tex:1330-1340`). -/
private structure LiftState (inst : SteinerInstance V)
    (z₀ : ValidSubset inst.rootTerm → ℝ) (Processed : Finset V) where
  z : ValidVertSubset inst → ℝ
  nonneg : ∀ U, 0 ≤ z U
  proj_inv : ∀ S : ValidSubset inst.rootTerm,
    ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst => projValidTerm inst U = S), z U = z₀ S
  supp_sub : ∀ U : ValidVertSubset inst, 0 < z U → ∀ v ∈ U.1, v ∈ inst.terminals ∨ v ∈ Processed
  arcs_sat : ∀ a : Arc inst,
    a.src ∈ inst.terminals ∪ Processed → a.dst ∈ inst.terminals ∪ Processed →
      ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst => arcLeaves U.1 a), z U ≤
        inst.cost s(a.src, a.dst)

/-- Base lifting state (`Processed = ∅`): lift `z₀` directly to subsets of `inst.terminals`. -/
private def initLiftState (inst : SteinerInstance V)
    {z₀ : ValidSubset inst.rootTerm → ℝ} (hz₀ : IsFeasibleDD inst.rootTerm inst.hyperedges
      inst.fullCompCost z₀) : LiftState inst z₀ ∅ where
  z := fun U => if U.1 ⊆ inst.terminals then z₀ (projValidTerm inst U) else 0
  nonneg := fun U => by
    split_ifs
    · exact (isFeasibleDD_iff.mp hz₀).1 _
    · exact le_rfl
  proj_inv := fun S => by
    let U₀ : ValidVertSubset inst :=
      ⟨inst.liftTermSet S.1,
        by
          obtain ⟨t, ht⟩ := S.2.1
          exact ⟨t.1, Finset.mem_inter.mpr
            ⟨(inst.mem_liftTermSet S.1 t.1).mpr ⟨t.2, ht⟩, t.2⟩⟩,
        fun h => by
          obtain ⟨_, hmem⟩ := (inst.mem_liftTermSet S.1 inst.root).mp h
          have heq : (⟨inst.root, inst.root_mem⟩ : inst.Terminal) = inst.rootTerm :=
            Subtype.ext inst.rootTerm_val.symm
          rw [heq] at hmem
          exact S.2.2 hmem⟩
    have hU₀_proj : projValidTerm inst U₀ = S := by
      ext t
      simp [projValidTerm, mem_projTerm, U₀, inst.mem_liftTermSet]
    have hU₀_sub : U₀.1 ⊆ inst.terminals := inst.liftTermSet_subset S.1
    rw [Finset.sum_eq_single U₀]
    · simp [hU₀_sub, hU₀_proj]
    · intro U hU hne
      have hproj : projValidTerm inst U = S := (Finset.mem_filter.mp hU).2
      split_ifs with hsub
      · exfalso
        apply hne
        apply Subtype.ext
        ext v
        simp only [U₀, inst.mem_liftTermSet]
        constructor
        · intro hvU
          have hvt : v ∈ inst.terminals := hsub hvU
          refine ⟨hvt, ?_⟩
          have : (⟨v, hvt⟩ : inst.Terminal) ∈ (projValidTerm inst U).1 :=
            (mem_projTerm inst U.1 _).mpr hvU
          rwa [hproj] at this
        · rintro ⟨hvt, hvS⟩
          have : (⟨v, hvt⟩ : inst.Terminal) ∈ (projValidTerm inst U).1 := hproj.symm ▸ hvS
          exact (mem_projTerm inst U.1 _).mp this
      · rfl
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U₀, hU₀_proj⟩) hnot
  supp_sub := fun U hpos v hv => by
    by_cases hsub : U.1 ⊆ inst.terminals
    · exact Or.inl (hsub hv)
    · simp [hsub] at hpos
  arcs_sat := fun a hsrc hdst => by
    simp only [Finset.union_empty] at hsrc hdst
    let t₁ : inst.Terminal := ⟨a.src, hsrc⟩
    let t₂ : inst.Terminal := ⟨a.dst, hdst⟩
    let hF : inst.FullComponent {t₁, t₂} := inst.edgeFullComponent (t₁ := t₁) (t₂ := t₂) a.adj
    have hKmem : ({t₁, t₂} : Finset inst.Terminal) ∈ inst.hyperedges :=
      SteinerInstance.mem_hyperedges.mpr ⟨⟨t₁, by simp⟩, ⟨hF⟩⟩
    let e : DirHyperedge inst.hyperedges := ⟨{t₁, t₂}, hKmem, t₂, by simp⟩
    have hcost_le : inst.fullCompCost {t₁, t₂} ≤ inst.cost s(a.src, a.dst) :=
      (inst.fullCompCost_le hF).trans_eq (inst.edgeFullComponent_cost (t₁ := t₁) (t₂ := t₂) a.adj)
    have hbij : (∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst => arcLeaves U.1 a),
          if U.1 ⊆ inst.terminals then z₀ (projValidTerm inst U) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : ValidSubset inst.rootTerm => dirLeaves S.1 e), z₀ S := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun U _ => projValidTerm inst U) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro U hU
        rw [Finset.mem_filter] at hU
        obtain ⟨haU, hsub⟩ := hU
        obtain ⟨hsrcU, hdstU⟩ := (arcLeaves_iff U.1 a).mp (Finset.mem_filter.mp haU).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (dirLeaves_iff _ e).mpr ⟨?_, ?_⟩⟩
        · exact ⟨t₁, Finset.mem_inter.mpr ⟨(mem_projTerm inst U.1 t₁).mpr hsrcU, by simp [e]⟩⟩
        · intro h; exact hdstU ((mem_projTerm inst U.1 t₂).mp h)
      · intro U₁ h₁ U₂ h₂ heq
        have hsub1 : U₁.1 ⊆ inst.terminals := (Finset.mem_filter.mp h₁).2
        have hsub2 : U₂.1 ⊆ inst.terminals := (Finset.mem_filter.mp h₂).2
        apply Subtype.ext
        ext v
        constructor
        · intro hv1
          have hvt : v ∈ inst.terminals := hsub1 hv1
          have hmem : (⟨v, hvt⟩ : inst.Terminal) ∈ (projValidTerm inst U₁).1 :=
            (mem_projTerm inst U₁.1 _).mpr hv1
          rw [heq] at hmem
          exact (mem_projTerm inst U₂.1 _).mp hmem
        · intro hv2
          have hvt : v ∈ inst.terminals := hsub2 hv2
          have hmem : (⟨v, hvt⟩ : inst.Terminal) ∈ (projValidTerm inst U₂).1 :=
            (mem_projTerm inst U₂.1 _).mpr hv2
          rw [← heq] at hmem
          exact (mem_projTerm inst U₁.1 _).mp hmem
      · intro S hS
        obtain ⟨⟨t, ht⟩, hh⟩ := (dirLeaves_iff S.1 e).mp (Finset.mem_filter.mp hS).2
        rw [Finset.mem_inter] at ht
        have ht1S : t₁ ∈ S.1 := by
          simp only [e, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht.2 with rfl | rfl
          · exact ht.1
          · exact absurd ht.1 hh
        let U : ValidVertSubset inst :=
          ⟨inst.liftTermSet S.1,
            ⟨t₁.1, Finset.mem_inter.mpr ⟨(inst.mem_liftTermSet S.1 t₁.1).mpr ⟨t₁.2, ht1S⟩, t₁.2⟩⟩,
            fun h => by
              obtain ⟨_, hmem⟩ := (inst.mem_liftTermSet S.1 inst.root).mp h
              have hrt : inst.rootTerm ∈ S.1 := by
                convert hmem using 1
                exact Subtype.ext inst.rootTerm_val
              exact S.2.2 hrt⟩
        refine ⟨U, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (arcLeaves_iff U.1 a).mpr ⟨?_, ?_⟩⟩, inst.liftTermSet_subset S.1⟩
          · exact (inst.mem_liftTermSet S.1 a.src).mpr ⟨hsrc, ht1S⟩
          · intro h
            obtain ⟨_, hmem⟩ := (inst.mem_liftTermSet S.1 a.dst).mp h
            exact hh hmem
        · ext t; simp [U, projValidTerm, mem_projTerm, inst.mem_liftTermSet]
    rw [hbij]
    exact ((isFeasibleDD_iff.mp hz₀).2 e).trans hcost_le

/-- Helper for Claim `claim:dual`: the reduced integer objective `F(a)` is nonnegative for every
nonnegative integer vector `a : Γ → ℕ` and unit vector `β₀ : Γ → ℕ` (`∑ β₀ = 1`). -/
private theorem claim_dual_int_nonneg (inst : SteinerInstance V)
    {z₀ : ValidSubset inst.rootTerm → ℝ}
    (hz₀ : IsFeasibleDD inst.rootTerm inst.hyperedges inst.fullCompCost z₀)
    {Processed : Finset V} (st : LiftState inst z₀ Processed)
    {v : V} (hv : v ∉ inst.terminals)
    (Γ : Finset V) (hΓ_adj : ∀ u : Γ, inst.graph.Adj v u.1)
    (hΓ_term : ∀ u : Γ, u.1 ∈ inst.terminals)
    (𝒰 : Finset (ValidVertSubset inst))
    (h𝒰 : ∀ U : ValidVertSubset inst, U ∈ 𝒰 ↔ 0 < st.z U ∧ (U.1 ∩ Γ).Nonempty)
    (β₀ : Γ → ℕ) (hβ₀_sum : ∑ u : Γ, β₀ u = 1) (a : Γ → ℕ) :
    0 ≤ (∑ U : 𝒰,
          ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)) - 1 : ℕ) : ℝ)) *
          st.z U.1) +
        (∑ u : Γ, (a u : ℝ) * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, (β₀ u : ℝ) * inst.cost s(u.1, v)) := by
  classical
  let F : (Γ → ℕ) → ℝ := fun a =>
    (∑ U : 𝒰,
      ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)) - 1 : ℕ) : ℝ)) *
      st.z U.1) +
    (∑ u : Γ, (a u : ℝ) * (inst.cost s(u.1, v) -
      ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
    (∑ u : Γ, (β₀ u : ℝ) * inst.cost s(u.1, v))
  suffices hF_nonneg : ∀ (n : ℕ) (a : Γ → ℕ), (∑ u : Γ, a u) = n → 0 ≤ F a from
    hF_nonneg _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a hna
    by_cases h01 : ∀ u : Γ, a u + β₀ u ≤ 1
    · obtain ⟨u₀, hu₀⟩ : ∃ u : Γ, β₀ u = 1 := by
        by_contra hno
        push Not at hno
        have hall0 : ∀ u : Γ, β₀ u = 0 := fun u => by
          have hle : β₀ u ≤ 1 := by
            calc β₀ u ≤ ∑ w : Γ, β₀ w :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
              _ = 1 := hβ₀_sum
          have hne := hno u
          omega
        simp [hall0] at hβ₀_sum
      have hβ_other : ∀ u : Γ, u ≠ u₀ → β₀ u = 0 := by
        intro u hne
        have hpair : β₀ u + β₀ u₀ ≤ ∑ w : Γ, β₀ w := by
          have hsub : ({u, u₀} : Finset Γ) ⊆ Finset.univ := Finset.subset_univ _
          calc β₀ u + β₀ u₀ = ∑ w ∈ ({u, u₀} : Finset Γ), β₀ w := (Finset.sum_pair hne).symm
            _ ≤ ∑ w : Γ, β₀ w := Finset.sum_le_sum_of_subset hsub
        omega
      let K_Γ : Finset Γ := Finset.univ.filter fun u => a u + β₀ u = 1
      have hu₀_KΓ : u₀ ∈ K_Γ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have := h01 u₀
        omega
      let K : Finset inst.Terminal := K_Γ.image fun u => ⟨u.1, hΓ_term u⟩
      have hKne : K.Nonempty := ⟨⟨u₀.1, hΓ_term u₀⟩, Finset.mem_image_of_mem _ hu₀_KΓ⟩
      let u₀T : inst.Terminal := ⟨u₀.1, hΓ_term u₀⟩
      have hu₀T_K : u₀T ∈ K := Finset.mem_image_of_mem _ hu₀_KΓ
      have hK_adj : ∀ t ∈ K, inst.graph.Adj v t.1 := by
        intro t ht
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
        exact hΓ_adj u
      let F_star : inst.FullComponent K := inst.starFullComponent v hv K hKne hK_adj
      have hK_mem : K ∈ inst.hyperedges :=
        SteinerInstance.mem_hyperedges.mpr ⟨hKne, ⟨F_star⟩⟩
      let e : DirHyperedge inst.hyperedges := ⟨K, hK_mem, u₀T, hu₀T_K⟩
      have hcost_K : inst.fullCompCost K ≤ ∑ u ∈ K_Γ, inst.cost s(u.1, v) := by
        calc inst.fullCompCost K
            ≤ F_star.cost := inst.fullCompCost_le F_star
          _ = ∑ t ∈ K, inst.cost s(v, t.1) := inst.starFullComponent_cost v hv K hKne hK_adj
          _ = ∑ u ∈ K_Γ, inst.cost s(u.1, v) := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun u _ => by rw [Sym2.eq_swap]
              · intro u₁ _ u₂ _ h
                exact Subtype.ext (congrArg (fun t : inst.Terminal => t.1) h)
      have hcost_sum : (∑ u : Γ, (a u : ℝ) * inst.cost s(u.1, v)) +
          (∑ u : Γ, (β₀ u : ℝ) * inst.cost s(u.1, v)) = ∑ u ∈ K_Γ, inst.cost s(u.1, v) := by
        rw [← Finset.sum_add_distrib]
        have : ∑ u : Γ, ((a u : ℝ) * inst.cost s(u.1, v) + (β₀ u : ℝ) * inst.cost s(u.1, v)) =
            ∑ u : Γ, if u ∈ K_Γ then inst.cost s(u.1, v) else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hle := h01 u
          by_cases hu : u ∈ K_Γ
          · have heq : a u + β₀ u = 1 := (Finset.mem_filter.mp hu).2
            have hcast : (a u : ℝ) + (β₀ u : ℝ) = 1 := by exact_mod_cast heq
            simp only [hu, ↓reduceIte]
            rw [← add_mul, hcast, one_mul]
          · have hne : a u + β₀ u ≠ 1 := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have ha0 : a u = 0 := by omega
            have hb0 : β₀ u = 0 := by omega
            simp [hu, ha0, hb0]
        rw [this, ← Finset.sum_filter]
        congr 1; ext u; simp
      have ha_u₀ : a u₀ = 0 := by have := h01 u₀; omega
      have hα_K : ∀ u : Γ, a u = if u ∈ K_Γ ∧ u ≠ u₀ then 1 else 0 := by
        intro u
        have hle := h01 u
        by_cases hu : u = u₀
        · subst hu; simp [ha_u₀]
        · have hb0 := hβ_other u hu
          by_cases hmem : u ∈ K_Γ
          · have heq : a u + β₀ u = 1 := (Finset.mem_filter.mp hmem).2
            simp [hmem, hu]; omega
          · have hne : a u + β₀ u ≠ 1 := fun h =>
              hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hmem]; omega
      have hz_coeff : (∑ U : 𝒰,
            ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)) - 1 : ℕ) : ℝ)) *
              st.z U.1) -
          (∑ u : Γ, (a u : ℝ) *
            ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) =
          -(∑ U ∈ Finset.univ.filter (fun U : 𝒰 => dirLeaves (projValidTerm inst U.1).1 e),
              st.z U.1) := by
        have hswap_a : (∑ u : Γ, (a u : ℝ) *
            ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) =
            ∑ U : 𝒰, (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u : ℝ)) *
              st.z U.1 := by
          calc ∑ u : Γ, (a u : ℝ) *
                ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1
              = ∑ u : Γ, ∑ U : 𝒰, if u.1 ∈ U.1.1 then (a u : ℝ) * st.z U.1 else 0 := by
                refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_filter]
            _ = ∑ U : 𝒰, ∑ u : Γ, if u.1 ∈ U.1.1 then (a u : ℝ) * st.z U.1 else 0 :=
                Finset.sum_comm
            _ = ∑ U : 𝒰, (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u : ℝ)) *
                  st.z U.1 := by
                refine Finset.sum_congr rfl fun U _ => by rw [Finset.sum_mul, Finset.sum_filter]
        rw [hswap_a, ← Finset.sum_sub_distrib, Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun U _ => ?_
        let A_U : Finset Γ := K_Γ.filter fun u => u.1 ∈ U.1.1
        have hsum_ab : ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u) =
            A_U.card := by
          calc ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)
              = ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
                  if u ∈ K_Γ then 1 else 0 := by
                refine Finset.sum_congr rfl fun u _ => ?_
                have hle := h01 u
                by_cases hu : u ∈ K_Γ
                · simp [hu, (Finset.mem_filter.mp hu).2]
                · have hne : a u + β₀ u ≠ 1 := fun h =>
                    hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                  simp [hu]; omega
            _ = A_U.card := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1; ext u; simp [A_U, and_comm]
        have hsum_a : ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u : ℝ) =
            ((A_U.erase u₀).card : ℝ) := by
          have hnat : ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), a u =
              (A_U.erase u₀).card := by
            calc ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), a u
                = ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
                    if u ∈ K_Γ ∧ u ≠ u₀ then 1 else 0 :=
                  Finset.sum_congr rfl fun u _ => hα_K u
              _ = (A_U.erase u₀).card := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                  congr 1; ext u; simp [A_U]; tauto
          exact_mod_cast hnat
        have hdir_iff : dirLeaves (projValidTerm inst U.1).1 e ↔
            A_U.Nonempty ∧ u₀.1 ∉ U.1.1 := by
          rw [dirLeaves_iff]
          simp only [e, projValidTerm, mem_projTerm, u₀T]
          refine and_congr ?_ Iff.rfl
          constructor
          · rintro ⟨t, ht⟩
            rw [Finset.mem_inter, mem_projTerm] at ht
            obtain ⟨u, huKΓ, rfl⟩ := Finset.mem_image.mp ht.2
            exact ⟨u, Finset.mem_filter.mpr ⟨huKΓ, ht.1⟩⟩
          · rintro ⟨u, hu⟩
            obtain ⟨huKΓ, huU⟩ := Finset.mem_filter.mp hu
            exact ⟨⟨u.1, hΓ_term u⟩, Finset.mem_inter.mpr
              ⟨(mem_projTerm inst U.1.1 _).mpr huU, Finset.mem_image_of_mem _ huKΓ⟩⟩
        rw [hsum_ab, hsum_a]
        by_cases hAU : A_U.Nonempty
        · by_cases hu₀U : u₀.1 ∈ U.1.1
          · have hu₀A : u₀ ∈ A_U := Finset.mem_filter.mpr ⟨hu₀_KΓ, hu₀U⟩
            have hcard_er : (A_U.erase u₀).card = A_U.card - 1 := Finset.card_erase_of_mem hu₀A
            have hndir : ¬dirLeaves (projValidTerm inst U.1).1 e := fun h =>
              (hdir_iff.mp h).2 hu₀U
            simp only [hndir, ↓reduceIte, hcard_er]
            ring
          · have hu₀nA : u₀ ∉ A_U := fun h => hu₀U (Finset.mem_filter.mp h).2
            have hcard_er : (A_U.erase u₀).card = A_U.card :=
              congrArg Finset.card (Finset.erase_eq_of_notMem hu₀nA)
            have hdir : dirLeaves (projValidTerm inst U.1).1 e := hdir_iff.mpr ⟨hAU, hu₀U⟩
            have hpos : 1 ≤ A_U.card := Finset.one_le_card.mpr hAU
            simp only [hdir, ↓reduceIte, hcard_er]
            push_cast [hpos]
            ring
        · rw [Finset.not_nonempty_iff_eq_empty] at hAU
          have hndir : ¬dirLeaves (projValidTerm inst U.1).1 e := fun h => by
            have := (hdir_iff.mp h).1; rw [hAU] at this; exact Finset.not_nonempty_empty this
          simp [hndir, hAU]
      have hproj_sum : (∑ U ∈ Finset.univ.filter (fun U : 𝒰 =>
            dirLeaves (projValidTerm inst U.1).1 e), st.z U.1) =
          ∑ S ∈ Finset.univ.filter (fun S : ValidSubset inst.rootTerm => dirLeaves S.1 e),
            z₀ S := by
        have hsub_all : (∑ U ∈ Finset.univ.filter (fun U : 𝒰 =>
              dirLeaves (projValidTerm inst U.1).1 e), st.z U.1) =
            ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst =>
              dirLeaves (projValidTerm inst U).1 e), st.z U := by
          rw [Finset.sum_filter, Finset.sum_filter]
          have h1 : (∑ U : 𝒰, if dirLeaves (projValidTerm inst U.1).1 e then st.z U.1 else 0) =
              ∑ U ∈ 𝒰, if dirLeaves (projValidTerm inst U).1 e then st.z U else 0 :=
            Finset.sum_coe_sort 𝒰
              (fun U => if dirLeaves (projValidTerm inst U).1 e then st.z U else 0)
          rw [h1]
          refine Finset.sum_subset (Finset.subset_univ 𝒰) fun U _ hUnot => ?_
          split_ifs with hdir
          · by_contra hzne
            have hzpos : 0 < st.z U := lt_of_le_of_ne (st.nonneg U) (Ne.symm hzne)
            obtain ⟨⟨t, ht⟩, _⟩ := (dirLeaves_iff _ e).mp hdir
            obtain ⟨ht1', ht2'⟩ := Finset.mem_inter.mp ht
            have ht1 : t.1 ∈ U.1 := (mem_projTerm inst U.1 t).mp ht1'
            obtain ⟨u, _, htu⟩ := Finset.mem_image.mp ht2'
            have huU : u.1 ∈ U.1 := (congrArg (fun x : inst.Terminal => x.1) htu) ▸ ht1
            exact hUnot ((h𝒰 U).mpr ⟨hzpos, ⟨u.1, Finset.mem_inter.mpr ⟨huU, u.2⟩⟩⟩)
          · rfl
        rw [hsub_all]
        calc ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst =>
                dirLeaves (projValidTerm inst U).1 e), st.z U
            = ∑ S ∈ Finset.univ.filter (fun S : ValidSubset inst.rootTerm => dirLeaves S.1 e),
                ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst =>
                  projValidTerm inst U = S), st.z U := by
              rw [← Finset.sum_fiberwise_of_maps_to
                (g := projValidTerm inst)
                (t := Finset.univ.filter (fun S : ValidSubset inst.rootTerm => dirLeaves S.1 e))
                (fun U hU =>
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2⟩)]
              refine Finset.sum_congr rfl fun S hS => ?_
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext U
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨_, hEq⟩; exact hEq
              · intro hEq; exact ⟨hEq.symm ▸ (Finset.mem_filter.mp hS).2, hEq⟩
          _ = ∑ S ∈ Finset.univ.filter (fun S : ValidSubset inst.rootTerm => dirLeaves S.1 e),
                z₀ S := Finset.sum_congr rfl fun S _ => st.proj_inv S
      have hFeq : F a = (∑ u ∈ K_Γ, inst.cost s(u.1, v)) -
          ∑ S ∈ Finset.univ.filter (fun S : ValidSubset inst.rootTerm => dirLeaves S.1 e),
            z₀ S := by
        dsimp only [F]
        have hα_exp : ∑ u : Γ, (a u : ℝ) * (inst.cost s(u.1, v) -
            ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) =
            (∑ u : Γ, (a u : ℝ) * inst.cost s(u.1, v)) -
            (∑ u : Γ, (a u : ℝ) *
              ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      have hDD := (isFeasibleDD_iff.mp hz₀).2 e
      dsimp only [e] at hDD
      linarith
    · push Not at h01
      obtain ⟨uStar, huStar⟩ := h01
      have hβle1 : β₀ uStar ≤ 1 := by
        calc β₀ uStar ≤ ∑ w : Γ, β₀ w :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ uStar)
          _ = 1 := hβ₀_sum
      have ha_pos : 1 ≤ a uStar := by omega
      let a' : Γ → ℕ := fun u => if u = uStar then a uStar - 1 else a u
      have hsum_lt : (∑ u : Γ, a' u) < n := by
        rw [← hna]
        refine Finset.sum_lt_sum (fun u _ => ?_) ⟨uStar, Finset.mem_univ _, ?_⟩
        · dsimp only [a']
          split_ifs with h
          · subst h; omega
          · exact le_rfl
        · simp only [a', ↓reduceIte]; omega
      have hF_ih : 0 ≤ F a' := ih _ hsum_lt a' rfl
      have hF_drop : F a - F a' = inst.cost s(uStar.1, v) := by
        have h1 : (∑ U : 𝒰,
            ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)) - 1 : ℕ) : ℝ)) *
              st.z U.1) -
            (∑ U : 𝒰,
              ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
                  (a' u + β₀ u)) - 1 : ℕ) : ℝ)) * st.z U.1) =
            ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => uStar.1 ∈ U.1.1), st.z U.1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_filter]
          refine Finset.sum_congr rfl fun U _ => ?_
          by_cases hu : uStar.1 ∈ U.1.1
          · have hmem : uStar ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
            have hsum_ge2 : 2 ≤ ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
                (a u + β₀ u) := by
              have hle := Finset.single_le_sum (f := fun u : Γ => a u + β₀ u)
                (fun _ _ => Nat.zero_le _) hmem
              omega
            have hsum_step :
                (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a' u + β₀ u)) + 1 =
                ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u) := by
              have hsplit := Finset.add_sum_erase
                (Finset.univ.filter fun u : Γ => u.1 ∈ U.1.1) (fun u => a u + β₀ u) hmem
              have hsplit' := Finset.add_sum_erase
                (Finset.univ.filter fun u : Γ => u.1 ∈ U.1.1) (fun u => a' u + β₀ u) hmem
              have heq_rest : ∑ u ∈ (Finset.univ.filter fun u : Γ => u.1 ∈ U.1.1).erase uStar,
                  (a' u + β₀ u) =
                  ∑ u ∈ (Finset.univ.filter fun u : Γ => u.1 ∈ U.1.1).erase uStar,
                    (a u + β₀ u) :=
                Finset.sum_congr rfl fun u hu' => by
                  simp [a', (Finset.mem_erase.mp hu').1]
              have ha'_u : a' uStar = a uStar - 1 := by simp only [a', ↓reduceIte]
              rw [ha'_u, heq_rest] at hsplit'
              omega
            have hsub_eq : (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)) - 1 =
                ((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a' u + β₀ u)) - 1) + 1 := by
              omega
            simp only [hu, ↓reduceIte, hsub_eq, Nat.cast_add, Nat.cast_one]
            ring
          · have heq_sum : ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a' u + β₀ u) =
                ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u) :=
              Finset.sum_congr rfl fun u hu' => by
                have hne : u ≠ uStar := fun h => hu (h ▸ (Finset.mem_filter.mp hu').2)
                simp [a', hne]
            simp only [hu, ↓reduceIte, heq_sum, sub_self]
        have h2 : (∑ u : Γ, (a u : ℝ) * (inst.cost s(u.1, v) -
              ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) -
            (∑ u : Γ, (a' u : ℝ) * (inst.cost s(u.1, v) -
              ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) =
            inst.cost s(uStar.1, v) -
              ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => uStar.1 ∈ U.1.1), st.z U.1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single uStar]
          · simp only [a', ↓reduceIte]
            push_cast [ha_pos]
            ring
          · intro u _ hne; simp [a', hne]
          · intro h; exact absurd (Finset.mem_univ uStar) h
        dsimp only [F]
        linarith
      linarith [inst.cost_nonneg s(uStar.1, v)]

/-- **Claim `claim:dual`** (`main.tex:1420-1479`): the Farkas dual system
`(D1)`, `(D2')`, `(D3)` has no nonnegative solution when `z` satisfies `(PI)` against a laminar
feasible `(D_D)` solution `z₀` on a quasibipartite instance. -/
private theorem claim_dual (inst : SteinerInstance V) (hqb : inst.IsQuasibipartite)
    {z₀ : ValidSubset inst.rootTerm → ℝ}
    (hz₀ : IsFeasibleDD inst.rootTerm inst.hyperedges inst.fullCompCost z₀)
    (hlam₀ : ∀ U₁ U₂ : ValidSubset inst.rootTerm,
      0 < z₀ U₁ → 0 < z₀ U₂ → Finset.NestedOrDisjoint U₁.1 U₂.1)
    {Processed : Finset V} (st : LiftState inst z₀ Processed)
    {v : V} (hv : v ∉ inst.terminals)
    (Γ : Finset V) (hΓ : ∀ u : V, u ∈ Γ ↔ inst.graph.Adj v u)
    (𝒰 : Finset (ValidVertSubset inst))
    (h𝒰 : ∀ U : ValidVertSubset inst, U ∈ 𝒰 ↔ 0 < st.z U ∧ (U.1 ∩ Γ).Nonempty)
    (lam : 𝒰 → ℝ) (α β : Γ → ℝ)
    (hlam_nn : ∀ U, 0 ≤ lam U) (hα_nn : ∀ u, 0 ≤ α u) (hβ_nn : ∀ u, 0 ≤ β u)
    (hD2' : ∀ U : 𝒰, 0 ≤ lam U - (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
      (α u + β u)) + 1)
    (hD3 : ∑ u : Γ, β u = 1) :
    0 ≤ (∑ U : 𝒰, lam U * st.z U.1) +
        (∑ u : Γ, α u * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, β u * inst.cost s(u.1, v)) := by
  classical
  have hΓ_adj : ∀ u : Γ, inst.graph.Adj v u.1 := fun u => (hΓ u.1).mp u.2
  have hΓ_term : ∀ u : Γ, u.1 ∈ inst.terminals := fun u =>
    ((inst.isQuasibipartite_iff.mp hqb) v u.1 (hΓ_adj u)).resolve_left hv
  have h𝒰_pos : ∀ U : 𝒰, 0 < st.z U.1 := fun U => ((h𝒰 U.1).mp U.2).1
  -- The family `{U ∩ Γ : U ∈ 𝒰}` is laminar because `z₀` has laminar support and `(PI)` holds.
  have hlam_Γ : IsLaminarFamily (fun U : 𝒰 => U.1.1 ∩ Γ) := by
    rw [isLaminarFamily_iff]
    intro U₁ U₂
    have hz₀_pos : ∀ U : 𝒰, 0 < z₀ (projValidTerm inst U.1) := by
      intro U
      rw [← st.proj_inv (projValidTerm inst U.1)]
      have hmem : U.1 ∈ Finset.univ.filter (fun W : ValidVertSubset inst =>
          projValidTerm inst W = projValidTerm inst U.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      calc 0 < st.z U.1 := h𝒰_pos U
        _ ≤ ∑ W ∈ Finset.univ.filter (fun W : ValidVertSubset inst =>
              projValidTerm inst W = projValidTerm inst U.1), st.z W :=
            Finset.single_le_sum (fun W _ => st.nonneg W) hmem
    have hnd := Finset.nestedOrDisjoint_def.mp
      (hlam₀ (projValidTerm inst U₁.1) (projValidTerm inst U₂.1) (hz₀_pos U₁) (hz₀_pos U₂))
    rcases hnd with hsub | hsub | hdisj
    · refine Finset.NestedOrDisjoint.of_subset fun w hw => ?_
      rw [Finset.mem_inter] at hw ⊢
      have hwt : w ∈ inst.terminals := hΓ_term ⟨w, hw.2⟩
      have h1 : (⟨w, hwt⟩ : inst.Terminal) ∈ (projValidTerm inst U₁.1).1 :=
        (mem_projTerm inst U₁.1.1 _).mpr hw.1
      exact ⟨(mem_projTerm inst U₂.1.1 _).mp (hsub h1), hw.2⟩
    · refine Finset.NestedOrDisjoint.of_superset fun w hw => ?_
      rw [Finset.mem_inter] at hw ⊢
      have hwt : w ∈ inst.terminals := hΓ_term ⟨w, hw.2⟩
      have h2 : (⟨w, hwt⟩ : inst.Terminal) ∈ (projValidTerm inst U₂.1).1 :=
        (mem_projTerm inst U₂.1.1 _).mpr hw.1
      exact ⟨(mem_projTerm inst U₁.1.1 _).mp (hsub h2), hw.2⟩
    · refine Finset.NestedOrDisjoint.of_disjoint (Finset.disjoint_left.mpr fun w hw1 hw2 => ?_)
      rw [Finset.mem_inter] at hw1 hw2
      have hwt : w ∈ inst.terminals := hΓ_term ⟨w, hw1.2⟩
      exact Finset.disjoint_left.mp hdisj
        ((mem_projTerm inst U₁.1.1 ⟨w, hwt⟩).mpr hw1.1)
        ((mem_projTerm inst U₂.1.1 ⟨w, hwt⟩).mpr hw2.1)
  -- Express the LP minimizing `(D1)` over `(D2'), (D3)` in standard TU form `A_std *ᵥ y = rhs`.
  -- Variables `y : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰` = `(lam, (α, β), slack)`.
  let A₀ : Matrix (𝒰 ⊕ Unit) (𝒰 ⊕ (Γ ⊕ Γ)) ℤ := Matrix.of fun r c =>
    match r, c with
    | .inl U, .inl U' => if U = U' then (1 : ℤ) else 0
    | .inl U, .inr (.inl u) => if u.1 ∈ U.1.1 ∩ Γ then (-1 : ℤ) else 0
    | .inl U, .inr (.inr u) => if u.1 ∈ U.1.1 ∩ Γ then (-1 : ℤ) else 0
    | .inr (), .inl _ => 0
    | .inr (), .inr (.inl _) => 0
    | .inr (), .inr (.inr _) => 1
  have hA₀_tu : A₀.IsTotallyUnimodular := by
    convert liftingDualMatrix_isTotallyUnimodular Γ (fun U : 𝒰 => U.1.1 ∩ Γ) hlam_Γ using 1
    ext r c
    rcases r with U | ⟨⟩ <;> rcases c with U' | (u | u) <;> simp [A₀]
  let B : Matrix (𝒰 ⊕ Unit) 𝒰 ℤ := Matrix.of fun r U' =>
    match r with
    | .inl U => if U = U' then (-1 : ℤ) else 0
    | .inr () => 0
  let A_std : Matrix (𝒰 ⊕ Unit) ((𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰) ℤ := Matrix.fromCols A₀ B
  have hA_std_tu : A_std.IsTotallyUnimodular := by
    rw [← Matrix.transpose_isTotallyUnimodular_iff, Matrix.transpose_fromCols]
    refine hA₀_tu.transpose.fromRows_unitlike fun _ U' => ?_
    refine ⟨Sum.inl U', -1, ?_⟩
    funext r
    cases r with
    | inl U => simp [B, Pi.single_apply, eq_comm]
    | inr u => cases u; simp [B]
  let b_std : 𝒰 ⊕ Unit → ℤ := Sum.elim (fun _ => -1) (fun _ => 1)
  let c_std : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ := fun idx =>
    match idx with
    | .inl (.inl U) => st.z U.1
    | .inl (.inr (.inl u)) =>
        inst.cost s(u.1, v) - ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1
    | .inl (.inr (.inr u)) => inst.cost s(u.1, v)
    | .inr _ => 0
  have heq_std : ∀ y : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ,
      A_std.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun r => (b_std r : ℝ)) ↔
        (∀ U : 𝒰, y (.inl (.inl U)) -
          (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
            (y (.inl (.inr (.inl u))) + y (.inl (.inr (.inr u))))) -
          y (.inr U) = -1) ∧
        (∑ u : Γ, y (.inl (.inr (.inr u))) = 1) := by
    intro y
    constructor
    · intro h
      refine ⟨fun U => ?_, ?_⟩
      · have hU := congrFun h (.inl U)
        simp only [A_std, A₀, B, b_std, mulVec, dotProduct, Matrix.map_apply,
          Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.of_apply, Sum.elim_inl, Int.cast_neg, Int.cast_one] at hU
        have h1 : (∑ U' : 𝒰, ((if U = U' then (1 : ℤ) else 0 : ℤ) : ℝ) * y (.inl (.inl U'))) =
            y (.inl (.inl U)) := by
          rw [Finset.sum_eq_single U]
          · simp
          · intro U' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ U) h
        have h2 : (∑ U' : 𝒰, ((if U = U' then (-1 : ℤ) else 0 : ℤ) : ℝ) * y (.inr U')) =
            -y (.inr U) := by
          rw [Finset.sum_eq_single U]
          · simp
          · intro U' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ U) h
        have h3 : (∑ u : Γ, ((if u.1 ∈ U.1.1 ∩ Γ then (-1 : ℤ) else 0 : ℤ) : ℝ) *
              y (.inl (.inr (.inl u)))) =
            -(∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), y (.inl (.inr (.inl u)))) := by
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hu : u.1 ∈ U.1.1 <;> simp [hu, u.2]
        have h4 : (∑ u : Γ, ((if u.1 ∈ U.1.1 ∩ Γ then (-1 : ℤ) else 0 : ℤ) : ℝ) *
              y (.inl (.inr (.inr u)))) =
            -(∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), y (.inl (.inr (.inr u)))) := by
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hu : u.1 ∈ U.1.1 <;> simp [hu, u.2]
        rw [h1, h2, h3, h4] at hU
        rw [Finset.sum_add_distrib]
        linarith
      · have hu := congrFun h (.inr ())
        simp only [A_std, A₀, B, b_std, mulVec, dotProduct, Matrix.map_apply,
          Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.of_apply, Sum.elim_inr, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
          Finset.sum_const_zero, zero_add, add_zero] at hu
        exact hu
    · rintro ⟨hUall, hβ⟩
      funext r
      rcases r with U | ⟨⟩
      · have hU := hUall U
        simp only [A_std, A₀, B, b_std, mulVec, dotProduct, Matrix.map_apply,
          Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.of_apply, Sum.elim_inl, Int.cast_neg, Int.cast_one]
        have h1 : (∑ U' : 𝒰, ((if U = U' then (1 : ℤ) else 0 : ℤ) : ℝ) * y (.inl (.inl U'))) =
            y (.inl (.inl U)) := by
          rw [Finset.sum_eq_single U]
          · simp
          · intro U' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ U) h
        have h2 : (∑ U' : 𝒰, ((if U = U' then (-1 : ℤ) else 0 : ℤ) : ℝ) * y (.inr U')) =
            -y (.inr U) := by
          rw [Finset.sum_eq_single U]
          · simp
          · intro U' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ U) h
        have h3 : (∑ u : Γ, ((if u.1 ∈ U.1.1 ∩ Γ then (-1 : ℤ) else 0 : ℤ) : ℝ) *
              y (.inl (.inr (.inl u)))) =
            -(∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), y (.inl (.inr (.inl u)))) := by
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hu : u.1 ∈ U.1.1 <;> simp [hu, u.2]
        have h4 : (∑ u : Γ, ((if u.1 ∈ U.1.1 ∩ Γ then (-1 : ℤ) else 0 : ℤ) : ℝ) *
              y (.inl (.inr (.inr u)))) =
            -(∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), y (.inl (.inr (.inr u)))) := by
          rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun u _ => by
            by_cases hu : u.1 ∈ U.1.1 <;> simp [hu, u.2]
        rw [h1, h2, h3, h4]
        rw [Finset.sum_add_distrib] at hU
        linarith
      · simp only [A_std, A₀, B, b_std, mulVec, dotProduct, Matrix.map_apply,
          Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
          Matrix.of_apply, Sum.elim_inr, Int.cast_zero, Int.cast_one, zero_mul, one_mul,
          Finset.sum_const_zero, zero_add, add_zero]
        exact hβ
  have hobj_std : ∀ y : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ,
      c_std ⬝ᵥ y = (∑ U : 𝒰, y (.inl (.inl U)) * st.z U.1) +
        (∑ u : Γ, y (.inl (.inr (.inl u))) * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, y (.inl (.inr (.inr u))) * inst.cost s(u.1, v)) := by
    intro y
    simp only [dotProduct, c_std, Fintype.sum_sum_type, zero_mul, Finset.sum_const_zero, add_zero]
    rw [← add_assoc]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun U _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun u _ => mul_comm _ _
    · exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  -- Construct initial feasible standard-form vector `y_in` from `(lam, α, β)`.
  let y_in : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ := fun idx =>
    match idx with
    | .inl (.inl U) => lam U
    | .inl (.inr (.inl u)) => α u
    | .inl (.inr (.inr u)) => β u
    | .inr U => lam U - (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α u + β u)) + 1
  have hy_in_nn : 0 ≤ y_in := by
    rintro ((U | (u | u)) | U)
    · exact hlam_nn U
    · exact hα_nn u
    · exact hβ_nn u
    · exact hD2' U
  have hy_in_eq : A_std.map (Int.cast : ℤ → ℝ) *ᵥ y_in = (fun r => (b_std r : ℝ)) :=
    (heq_std y_in).mpr ⟨fun U => by dsimp only [y_in]; ring, hD3⟩
  -- Show the objective `c_std ⬝ᵥ y` is bounded below by `-∑ U, st.z U.1` on the feasible region.
  have hlower : ∀ y : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ,
      0 ≤ y → A_std.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun r => (b_std r : ℝ)) →
      -(∑ U : 𝒰, st.z U.1) ≤ c_std ⬝ᵥ y := by
    intro y hy0 hy_eq
    obtain ⟨hUall, _⟩ := (heq_std y).mp hy_eq
    rw [hobj_std y]
    have hlam_ge : ∀ U : 𝒰,
        ((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
          (y (.inl (.inr (.inl u))) + y (.inl (.inr (.inr u))))) - 1) * st.z U.1 ≤
        y (.inl (.inl U)) * st.z U.1 := by
      intro U
      have h1 : (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
          (y (.inl (.inr (.inl u))) + y (.inl (.inr (.inr u))))) - 1 ≤ y (.inl (.inl U)) := by
        have := hUall U
        have hs : 0 ≤ y (.inr U) := hy0 (.inr U)
        linarith
      exact mul_le_mul_of_nonneg_right h1 (le_of_lt (h𝒰_pos U))
    have hsum1 : ∑ U : 𝒰,
        ((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
          (y (.inl (.inr (.inl u))) + y (.inl (.inr (.inr u))))) - 1) * st.z U.1 ≤
        ∑ U : 𝒰, y (.inl (.inl U)) * st.z U.1 := Finset.sum_le_sum fun U _ => hlam_ge U
    have hswap : ∀ f : Γ → ℝ,
        ∑ U : 𝒰, (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), f u) * st.z U.1 =
        ∑ u : Γ, f u * ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1 := by
      intro f
      calc ∑ U : 𝒰, (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), f u) * st.z U.1
          = ∑ U : 𝒰, ∑ u : Γ, if u.1 ∈ U.1.1 then f u * st.z U.1 else 0 := by
            refine Finset.sum_congr rfl fun U _ => by rw [Finset.sum_mul, Finset.sum_filter]
        _ = ∑ u : Γ, ∑ U : 𝒰, if u.1 ∈ U.1.1 then f u * st.z U.1 else 0 := Finset.sum_comm
        _ = ∑ u : Γ, f u * ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1 := by
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_filter]
    have hexpand : ∑ U : 𝒰,
        ((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
          (y (.inl (.inr (.inl u))) + y (.inl (.inr (.inr u))))) - 1) * st.z U.1 =
        (∑ u : Γ, y (.inl (.inr (.inl u))) *
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) +
        (∑ u : Γ, y (.inl (.inr (.inr u))) *
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) -
        ∑ U : 𝒰, st.z U.1 := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, add_mul,
        Finset.sum_add_distrib, hswap]
    have hα_term : 0 ≤ ∑ u : Γ, y (.inl (.inr (.inl u))) * inst.cost s(u.1, v) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hy0 _) (inst.cost_nonneg _)
    have hβ_term : 0 ≤ ∑ u : Γ, y (.inl (.inr (.inr u))) * inst.cost s(u.1, v) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hy0 _) (inst.cost_nonneg _)
    have hβz_term : 0 ≤ ∑ u : Γ, y (.inl (.inr (.inr u))) *
        ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1 :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hy0 _) (Finset.sum_nonneg fun U _ => st.nonneg U.1)
    have hα_split : ∑ u : Γ, y (.inl (.inr (.inl u))) * (inst.cost s(u.1, v) -
        ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) =
        (∑ u : Γ, y (.inl (.inr (.inl u))) * inst.cost s(u.1, v)) -
        (∑ u : Γ, y (.inl (.inr (.inl u))) *
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  -- Attain the LP minimum via `exists_isLeast_of_bddBelow` on the dual form `Aᵀ ᵥ* y = b`.
  have hmin_ex : ∃ y₀ : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ,
      0 ≤ y₀ ∧ A_std.map (Int.cast : ℤ → ℝ) *ᵥ y₀ = (fun r => (b_std r : ℝ)) ∧
      ∀ y : (𝒰 ⊕ (Γ ⊕ Γ)) ⊕ 𝒰 → ℝ, 0 ≤ y →
        A_std.map (Int.cast : ℤ → ℝ) *ᵥ y = (fun r => (b_std r : ℝ)) →
        c_std ⬝ᵥ y₀ ≤ c_std ⬝ᵥ y := by
    let Aℝ := A_std.map (Int.cast : ℤ → ℝ)
    have hD_ex : ∃ y, 0 ≤ y ∧ y ᵥ* Aℝᵀ = fun r => (b_std r : ℝ) :=
      ⟨y_in, hy_in_nn, by rw [vecMul_transpose]; exact hy_in_eq⟩
    have hbdd_b : BddBelow ((· ⬝ᵥ c_std) '' {y | 0 ≤ y ∧ y ᵥ* Aℝᵀ = fun r => (b_std r : ℝ)}) := by
      refine ⟨-(∑ U : 𝒰, st.z U.1), ?_⟩
      rintro _ ⟨y, ⟨hy0, hyA⟩, rfl⟩
      rw [vecMul_transpose] at hyA
      dsimp only
      rw [dotProduct_comm]
      exact hlower y hy0 hyA
    obtain ⟨v_opt, ⟨y₀, ⟨hy₀0, hy₀A⟩, hy₀v⟩, hleast⟩ :=
      Matrix.exists_isLeast_of_bddBelow Aℝᵀ c_std (fun r => (b_std r : ℝ)) hD_ex hbdd_b
    rw [vecMul_transpose] at hy₀A
    refine ⟨y₀, hy₀0, hy₀A, fun y hy0 hyA => ?_⟩
    dsimp only at hy₀v
    rw [dotProduct_comm c_std y₀, dotProduct_comm c_std y, hy₀v]
    exact hleast ⟨y, ⟨hy0, by rw [vecMul_transpose]; exact hyA⟩, rfl⟩
  obtain ⟨y₀, hy₀_nn, hy₀_eq, hy₀_opt⟩ := hmin_ex
  -- By TU integrality (`exists_int_opt_of_isTotallyUnimodular`), obtain an integral optimum.
  obtain ⟨z_int, hz_nn, hz_eq, hz_opt⟩ :=
    exists_int_opt_of_isTotallyUnimodular hA_std_tu hy₀_nn hy₀_eq hy₀_opt
  have hz_eq_real : A_std.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (z_int j : ℝ)) =
      fun r => (b_std r : ℝ) := by
    funext r
    have hr := congrFun hz_eq r
    simpa [mulVec, dotProduct, Matrix.map_apply] using congrArg (Int.cast : ℤ → ℝ) hr
  -- Extract nonnegative integers `α* u, β* u : ℕ` with `∑ β* u = 1`.
  let α₀ : Γ → ℕ := fun u => (z_int (.inl (.inr (.inl u)))).toNat
  let β₀ : Γ → ℕ := fun u => (z_int (.inl (.inr (.inr u)))).toNat
  have hα₀_cast : ∀ u, (α₀ u : ℝ) = (z_int (.inl (.inr (.inl u))) : ℝ) := fun u => by
    have hnn : (0 : ℤ) ≤ z_int (.inl (.inr (.inl u))) := hz_nn (.inl (.inr (.inl u)))
    have hZ : ((α₀ u : ℤ)) = z_int (.inl (.inr (.inl u))) := Int.toNat_of_nonneg hnn
    exact_mod_cast hZ
  have hβ₀_cast : ∀ u, (β₀ u : ℝ) = (z_int (.inl (.inr (.inr u))) : ℝ) := fun u => by
    have hnn : (0 : ℤ) ≤ z_int (.inl (.inr (.inr u))) := hz_nn (.inl (.inr (.inr u)))
    have hZ : ((β₀ u : ℤ)) = z_int (.inl (.inr (.inr u))) := Int.toNat_of_nonneg hnn
    exact_mod_cast hZ
  have hβ₀_sum : ∑ u : Γ, β₀ u = 1 := by
    have h1 := ((heq_std (fun j => (z_int j : ℝ))).mp hz_eq_real).2
    have h2 : (∑ u : Γ, (β₀ u : ℝ)) = 1 := by
      simpa only [hβ₀_cast] using h1
    exact_mod_cast h2
  -- Define the reduced objective `F α := obj(λ(α, β₀), α, β₀)` where
  -- `λ(α, β₀)_U = (∑_{u ∈ U ∩ Γ} (α u + β₀ u)) - 1` (in `ℕ`, matching `max (· - 1) 0`).
  let F : (Γ → ℕ) → ℝ := fun a =>
    (∑ U : 𝒰,
      ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (a u + β₀ u)) - 1 : ℕ) : ℝ)) *
      st.z U.1) +
    (∑ u : Γ, (a u : ℝ) * (inst.cost s(u.1, v) -
      ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
    (∑ u : Γ, (β₀ u : ℝ) * inst.cost s(u.1, v))
  have hF_le_zint : F α₀ ≤ c_std ⬝ᵥ (fun j => (z_int j : ℝ)) := by
    rw [hobj_std]
    have hlam_ge : ∀ U : 𝒰,
        ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α₀ u + β₀ u)) - 1 : ℕ) : ℝ)) ≤
          (z_int (.inl (.inl U)) : ℝ) := by
      intro U
      have hU := ((heq_std (fun j => (z_int j : ℝ))).mp hz_eq_real).1 U
      have hs : (0 : ℝ) ≤ (z_int (.inr U) : ℝ) := by exact_mod_cast hz_nn (.inr U)
      have hl : (0 : ℝ) ≤ (z_int (.inl (.inl U)) : ℝ) := by exact_mod_cast hz_nn (.inl (.inl U))
      have hsum_cast : ((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
            (α₀ u + β₀ u) : ℕ) : ℝ) =
          ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1),
            ((z_int (.inl (.inr (.inl u))) : ℝ) + (z_int (.inl (.inr (.inr u))) : ℝ)) := by
        push_cast
        refine Finset.sum_congr rfl fun u _ => by rw [hα₀_cast u, hβ₀_cast u]
      by_cases h0 : ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α₀ u + β₀ u) = 0
      · rw [h0]; simp [hl]
      · have hpos : 1 ≤ ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α₀ u + β₀ u) :=
          Nat.one_le_iff_ne_zero.mpr h0
        rw [Nat.cast_sub hpos, Nat.cast_one, hsum_cast]
        linarith
    have h1 : ∑ U : 𝒰,
        ((((∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α₀ u + β₀ u)) - 1 : ℕ) : ℝ)) *
          st.z U.1 ≤ ∑ U : 𝒰, (z_int (.inl (.inl U)) : ℝ) * st.z U.1 :=
      Finset.sum_le_sum fun U _ => mul_le_mul_of_nonneg_right (hlam_ge U) (le_of_lt (h𝒰_pos U))
    have h2 : ∑ u : Γ, (α₀ u : ℝ) * (inst.cost s(u.1, v) -
        ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) =
        ∑ u : Γ, (z_int (.inl (.inr (.inl u))) : ℝ) * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) :=
      Finset.sum_congr rfl fun u _ => by rw [hα₀_cast u]
    have h3 : ∑ u : Γ, (β₀ u : ℝ) * inst.cost s(u.1, v) =
        ∑ u : Γ, (z_int (.inl (.inr (.inr u))) : ℝ) * inst.cost s(u.1, v) :=
      Finset.sum_congr rfl fun u _ => by rw [hβ₀_cast u]
    dsimp only [F]
    linarith
  have hF0 : 0 ≤ F α₀ :=
    claim_dual_int_nonneg inst hz₀ st hv Γ hΓ_adj hΓ_term 𝒰 h𝒰 β₀ hβ₀_sum α₀
  have hopt_le : c_std ⬝ᵥ (fun j => (z_int j : ℝ)) ≤ c_std ⬝ᵥ y_in := by
    rw [hz_opt]
    exact hy₀_opt y_in hy_in_nn hy_in_eq
  rw [hobj_std y_in] at hopt_le
  dsimp only [y_in] at hopt_le
  linarith

/-- One lifting step at a single Steiner vertex `v` (`claim:primal` + Farkas + `claim:dual`). -/
private theorem lift_step (inst : SteinerInstance V) (hqb : inst.IsQuasibipartite)
    {z₀ : ValidSubset inst.rootTerm → ℝ}
    (hz₀ : IsFeasibleDD inst.rootTerm inst.hyperedges inst.fullCompCost z₀)
    (hlam₀ : ∀ U₁ U₂ : ValidSubset inst.rootTerm,
      0 < z₀ U₁ → 0 < z₀ U₂ → Finset.NestedOrDisjoint U₁.1 U₂.1)
    {Processed : Finset V} (st : LiftState inst z₀ Processed)
    {v : V} (hv_term : v ∉ inst.terminals) (hv_proc : v ∉ Processed) :
    Nonempty (LiftState inst z₀ (insert v Processed)) := by
  classical
  let Γ : Finset V := Finset.univ.filter fun u => inst.graph.Adj v u
  let 𝒰 : Finset (ValidVertSubset inst) :=
    Finset.univ.filter fun U => 0 < st.z U ∧ (U.1 ∩ Γ).Nonempty
  have hv_not_U : ∀ U : 𝒰, v ∉ U.1.1 := by
    intro U hvU
    have hpos : 0 < st.z U.1 := (Finset.mem_filter.mp U.2).2.1
    rcases st.supp_sub U.1 hpos v hvU with h1 | h2
    · exact hv_term h1
    · exact hv_proc h2
  -- Show `(L1)-(L3)` with `x ≥ 0` is feasible using Farkas + `claim_dual`.
  let M : Matrix (𝒰 ⊕ (𝒰 ⊕ (Γ ⊕ Γ))) 𝒰 ℝ := Matrix.of fun row U =>
    match row with
    | .inl U' => if U' = U then (-1 : ℝ) else 0
    | .inr (.inl U') => if U' = U then (1 : ℝ) else 0
    | .inr (.inr (.inl u)) => if u.1 ∈ U.1.1 then (-1 : ℝ) else 0
    | .inr (.inr (.inr u)) => if u.1 ∉ U.1.1 then (1 : ℝ) else 0
  let rhs : 𝒰 ⊕ (𝒰 ⊕ (Γ ⊕ Γ)) → ℝ := fun row =>
    match row with
    | .inl _ => 0
    | .inr (.inl U) => st.z U.1
    | .inr (.inr (.inl u)) =>
        inst.cost s(u.1, v) - ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1
    | .inr (.inr (.inr u)) => inst.cost s(u.1, v)
  have hex_x : ∃ x : 𝒰 → ℝ, M *ᵥ x ≤ rhs := by
    by_contra hno
    obtain ⟨y, hy0, hyM, hyrhs⟩ := (Matrix.not_exists_mulVec_le_iff M rhs).mp hno
    let lam : 𝒰 → ℝ := fun U => y (.inr (.inl U))
    let α : Γ → ℝ := fun u => y (.inr (.inr (.inl u)))
    let β : Γ → ℝ := fun u => y (.inr (.inr (.inr u)))
    have hlam_nn : ∀ U, 0 ≤ lam U := fun U => hy0 _
    have hα_nn : ∀ u, 0 ≤ α u := fun u => hy0 _
    have hβ_nn : ∀ u, 0 ≤ β u := fun u => hy0 _
    have hD2 : ∀ U : 𝒰, 0 ≤ lam U -
        (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), α u) +
        (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∉ U.1.1), β u) := by
      intro U
      have hU := congrFun hyM U
      simp only [vecMul, dotProduct, M, Matrix.of_apply, Fintype.sum_sum_type, Pi.zero_apply] at hU
      have h1 : (∑ U' : 𝒰, y (.inl U') * if U' = U then (-1 : ℝ) else 0) = -y (.inl U) := by
        rw [Finset.sum_eq_single U]
        · simp
        · intro U' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ U) h
      have h2 : (∑ U' : 𝒰, y (.inr (.inl U')) * if U' = U then (1 : ℝ) else 0) = lam U := by
        rw [Finset.sum_eq_single U]
        · simp [lam]
        · intro U' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ U) h
      have h3 : (∑ u : Γ, y (.inr (.inr (.inl u))) * if u.1 ∈ U.1.1 then (-1 : ℝ) else 0) =
          -(∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), α u) := by
        rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [α]
      have h4 : (∑ u : Γ, y (.inr (.inr (.inr u))) * if u.1 ∉ U.1.1 then (1 : ℝ) else 0) =
          ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∉ U.1.1), β u := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [β]
      rw [h1, h2, h3, h4] at hU
      have hμ : 0 ≤ y (.inl U) := hy0 _
      linarith
    have hD1 : (∑ U : 𝒰, lam U * st.z U.1) +
        (∑ u : Γ, α u * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, β u * inst.cost s(u.1, v)) < 0 := by
      simp only [dotProduct, rhs, Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero,
        zero_add] at hyrhs
      simpa only [lam, α, β, add_assoc] using hyrhs
    have hβ_sum_pos : 0 < ∑ u : Γ, β u := by
      by_contra hle0
      have hβ0 : ∀ u : Γ, β u = 0 := fun u => by
        have hsum0 : ∑ w : Γ, β w = 0 := le_antisymm (le_of_not_gt hle0)
          (Finset.sum_nonneg fun w _ => hβ_nn w)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hβ_nn w).mp hsum0 u (Finset.mem_univ u)
      have hsum_D2 : 0 ≤ ∑ U : 𝒰,
          (lam U - ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), α u) * st.z U.1 := by
        refine Finset.sum_nonneg fun U _ => mul_nonneg ?_ (st.nonneg U.1)
        have h := hD2 U
        have h0 : ∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∉ U.1.1), β u = 0 :=
          Finset.sum_eq_zero fun u _ => hβ0 u
        linarith
      have hswap : ∑ U : 𝒰,
          (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), α u) * st.z U.1 =
          ∑ u : Γ, α u * ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1 := by
        calc ∑ U : 𝒰, (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), α u) * st.z U.1
            = ∑ U : 𝒰, ∑ u : Γ, if u.1 ∈ U.1.1 then α u * st.z U.1 else 0 := by
              refine Finset.sum_congr rfl fun U _ => by rw [Finset.sum_mul, Finset.sum_filter]
          _ = ∑ u : Γ, ∑ U : 𝒰, if u.1 ∈ U.1.1 then α u * st.z U.1 else 0 := Finset.sum_comm
          _ = ∑ u : Γ, α u * ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1 := by
              refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_filter]
      have h1 : 0 ≤ (∑ U : 𝒰, lam U * st.z U.1) -
          ∑ u : Γ, α u * ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hswap] at hsum_D2
        exact hsum_D2
      have h2 : 0 ≤ ∑ u : Γ, α u * inst.cost s(u.1, v) :=
        Finset.sum_nonneg fun u _ => mul_nonneg (hα_nn u) (inst.cost_nonneg _)
      have h3 : ∑ u : Γ, β u * inst.cost s(u.1, v) = 0 :=
        Finset.sum_eq_zero fun u _ => by simp [hβ0 u]
      have h4 : ∑ u : Γ, α u * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) =
          (∑ u : Γ, α u * inst.cost s(u.1, v)) -
          (∑ u : Γ, α u * ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    let s : ℝ := ∑ u : Γ, β u
    have hs_pos : 0 < s := hβ_sum_pos
    let lam' : 𝒰 → ℝ := fun U => lam U / s
    let α' : Γ → ℝ := fun u => α u / s
    let β' : Γ → ℝ := fun u => β u / s
    have hD3' : ∑ u : Γ, β' u = 1 := by
      simp only [β', ← Finset.sum_div]
      exact div_self (ne_of_gt hs_pos)
    have hD2'' : ∀ U : 𝒰, 0 ≤ lam' U -
        (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α' u + β' u)) + 1 := by
      intro U
      have hsplit_β : (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), β u) +
          (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∉ U.1.1), β u) = s :=
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Γ => u.1 ∈ U.1.1) β
      have hD2_u := hD2 U
      have hnum : 0 ≤ lam U -
          (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α u + β u)) + s := by
        rw [Finset.sum_add_distrib]; linarith
      have hdiv : 0 ≤ (lam U -
          (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α u + β u)) + s) / s :=
        div_nonneg hnum (le_of_lt hs_pos)
      have heq : (lam U -
          (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α u + β u)) + s) / s =
          lam' U - (∑ u ∈ Finset.univ.filter (fun u : Γ => u.1 ∈ U.1.1), (α' u + β' u)) + 1 := by
        simp only [lam', α', β', add_div, sub_div, Finset.sum_div, div_self (ne_of_gt hs_pos)]
      linarith
    have hdual_nn := claim_dual inst hqb hz₀ hlam₀ st hv_term Γ
      (fun u => by simp [Γ]) 𝒰 (fun U => by simp [𝒰]) lam' α' β'
      (fun U => div_nonneg (hlam_nn U) (le_of_lt hs_pos))
      (fun u => div_nonneg (hα_nn u) (le_of_lt hs_pos))
      (fun u => div_nonneg (hβ_nn u) (le_of_lt hs_pos))
      hD2'' hD3'
    have hD1_scaled : ((∑ U : 𝒰, lam' U * st.z U.1) +
        (∑ u : Γ, α' u * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, β' u * inst.cost s(u.1, v))) * s =
        (∑ U : 𝒰, lam U * st.z U.1) +
        (∑ u : Γ, α u * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, β u * inst.cost s(u.1, v)) := by
      simp only [lam', α', β', add_mul, Finset.sum_mul, div_mul_eq_mul_div,
        div_mul_cancel₀ _ (ne_of_gt hs_pos)]
    have hpos_prod : 0 ≤ ((∑ U : 𝒰, lam' U * st.z U.1) +
        (∑ u : Γ, α' u * (inst.cost s(u.1, v) -
          ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), st.z U.1)) +
        (∑ u : Γ, β' u * inst.cost s(u.1, v))) * s := mul_nonneg hdual_nn (le_of_lt hs_pos)
    linarith
  obtain ⟨x, hxM⟩ := hex_x
  -- Unpack `0 ≤ x`, `(L1)`, `(L2)`, `(L3)` (`claim:primal`).
  have hx0 : ∀ U : 𝒰, 0 ≤ x U := fun U => by
    have h := hxM (.inl U)
    simp only [M, rhs, mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    linarith
  have hL1 : ∀ U : 𝒰, x U ≤ st.z U.1 := fun U => by
    have h := hxM (.inr (.inl U))
    simp only [M, rhs, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hL2 : ∀ u : Γ, ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), (st.z U.1 - x U) ≤
      inst.cost s(u.1, v) := fun u => by
    have h := hxM (.inr (.inr (.inl u)))
    simp only [M, rhs, mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul, zero_mul,
      ← Finset.sum_filter, Finset.sum_neg_distrib] at h
    rw [Finset.sum_sub_distrib]
    linarith
  have hL3 : ∀ u : Γ, ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∉ U.1.1), x U ≤
      inst.cost s(u.1, v) := fun u => by
    have h := hxM (.inr (.inr (.inr u)))
    simp only [M, rhs, mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter] at h
    exact h
  -- Inserting/erasing `v ∉ inst.terminals` preserves `ValidVertSubset inst` and `projValidTerm`.
  have hroot_ne_v : inst.root ≠ v := fun h => hv_term (h ▸ inst.root_mem)
  let addV : ValidVertSubset inst → ValidVertSubset inst := fun U =>
    ⟨insert v U.1,
      by
        obtain ⟨t, ht⟩ := U.2.1
        rw [Finset.mem_inter] at ht
        exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ht.1, ht.2⟩⟩,
      fun h => by
        rcases Finset.mem_insert.mp h with heq | hmem
        · exact hroot_ne_v heq
        · exact U.2.2 hmem⟩
  let delV : ValidVertSubset inst → ValidVertSubset inst := fun U =>
    ⟨U.1.erase v,
      by
        obtain ⟨t, ht⟩ := U.2.1
        rw [Finset.mem_inter] at ht
        have htv : t ≠ v := fun h => hv_term (h ▸ ht.2)
        exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨htv, ht.1⟩, ht.2⟩⟩,
      fun h => U.2.2 (Finset.erase_subset v U.1 h)⟩
  have hproj_addV : ∀ U, projValidTerm inst (addV U) = projValidTerm inst U := fun U => by
    ext t
    simp only [projValidTerm, mem_projTerm, addV, Finset.mem_insert]
    exact ⟨fun h => h.resolve_left fun ht => hv_term (ht ▸ t.2), Or.inr⟩
  have hdel_addV : ∀ U : 𝒰, delV (addV U.1) = U.1 := fun U => by
    apply Subtype.ext
    exact Finset.erase_insert (hv_not_U U)
  have hadd_delV : ∀ W : ValidVertSubset inst, v ∈ W.1 → addV (delV W) = W := fun W hvW => by
    apply Subtype.ext
    exact Finset.insert_erase hvW
  let z' : ValidVertSubset inst → ℝ := fun W =>
    if hW : W ∈ 𝒰 then st.z W - x ⟨W, hW⟩
    else if hvW : v ∈ W.1 ∧ delV W ∈ 𝒰 then x ⟨delV W, hvW.2⟩
    else st.z W
  have hpair_z' : ∀ U : ValidVertSubset inst, v ∉ U.1 →
      z' U + z' (addV U) = st.z U := by
    intro U hvU
    by_cases hU : U ∈ 𝒰
    · have hadd_not𝒰 : addV U ∉ 𝒰 := fun h =>
        hv_not_U ⟨addV U, h⟩ (Finset.mem_insert_self v U.1)
      have hv_in : v ∈ (addV U).1 := Finset.mem_insert_self v U.1
      have hdel_eq : delV (addV U) = U := hdel_addV ⟨U, hU⟩
      have hcond : v ∈ (addV U).1 ∧ delV (addV U) ∈ 𝒰 := ⟨hv_in, hdel_eq.symm ▸ hU⟩
      have hz1 : z' U = st.z U - x ⟨U, hU⟩ := by simp only [z', hU, ↓reduceDIte]
      have hz2 : z' (addV U) = x ⟨U, hU⟩ := by
        simp only [z', hadd_not𝒰, hcond, ↓reduceDIte]
        exact congrArg x (Subtype.ext hdel_eq)
      rw [hz1, hz2]
      ring
    · have hadd_not𝒰 : addV U ∉ 𝒰 := fun h =>
        hv_not_U ⟨addV U, h⟩ (Finset.mem_insert_self v U.1)
      have hdel_eq : delV (addV U) = U := Subtype.ext (Finset.erase_insert hvU)
      have hnot_cond : ¬(v ∈ (addV U).1 ∧ delV (addV U) ∈ 𝒰) := fun h => hU (hdel_eq ▸ h.2)
      have hnot_cond0 : ¬(v ∈ U.1 ∧ delV U ∈ 𝒰) := fun h => hvU h.1
      have hst_add : st.z (addV U) = 0 := by
        by_contra hne
        have hpos : 0 < st.z (addV U) := lt_of_le_of_ne (st.nonneg _) (Ne.symm hne)
        rcases st.supp_sub (addV U) hpos v (Finset.mem_insert_self v U.1) with h1 | h2
        · exact hv_term h1
        · exact hv_proc h2
      have hz1 : z' U = st.z U := by simp only [z', hU, hnot_cond0, ↓reduceDIte]
      have hz2 : z' (addV U) = 0 := by simp only [z', hadd_not𝒰, hnot_cond, ↓reduceDIte, hst_add]
      rw [hz1, hz2, add_zero]
  refine ⟨{
    z := z'
    nonneg := fun W => by
      dsimp only [z']
      split_ifs with h1 h2
      · linarith [hL1 ⟨W, h1⟩]
      · exact hx0 ⟨delV W, h2.2⟩
      · exact st.nonneg W
    proj_inv := fun S => by
      let B_S : Finset (ValidVertSubset inst) :=
        Finset.univ.filter fun W => projValidTerm inst W = S
      let B0 : Finset (ValidVertSubset inst) := B_S.filter fun W => v ∉ W.1
      let B1 : Finset (ValidVertSubset inst) := B_S.filter fun W => v ∈ W.1
      have hdisj : Disjoint B0 B1 := by
        rw [Finset.disjoint_left]; intro W h0 h1
        exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
      have hunion : B0 ∪ B1 = B_S := by
        ext W; simp only [B0, B1, Finset.mem_union, Finset.mem_filter]; tauto
      have hB1_eq : ∑ W ∈ B1, z' W = ∑ U ∈ B0, z' (addV U) := by
        symm
        refine Finset.sum_bij (fun U _ => addV U) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro U hU
          obtain ⟨hUS, _⟩ := Finset.mem_filter.mp hU
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hproj_addV U).trans (Finset.mem_filter.mp hUS).2⟩,
              Finset.mem_insert_self v U.1⟩
        · intro U₁ h₁ U₂ h₂ heq
          have hv1 : v ∉ U₁.1 := (Finset.mem_filter.mp h₁).2
          have hv2 : v ∉ U₂.1 := (Finset.mem_filter.mp h₂).2
          have h1' : delV (addV U₁) = U₁ := Subtype.ext (Finset.erase_insert hv1)
          have h2' : delV (addV U₂) = U₂ := Subtype.ext (Finset.erase_insert hv2)
          rw [← h1', ← h2', heq]
        · intro W hW
          obtain ⟨hWS, hvW⟩ := Finset.mem_filter.mp hW
          have hdel_proj : projValidTerm inst (delV W) = S := by
            rw [← hproj_addV (delV W), hadd_delV W hvW]
            exact (Finset.mem_filter.mp hWS).2
          exact ⟨delV W,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel_proj⟩,
              Finset.notMem_erase v W.1⟩,
            hadd_delV W hvW⟩
      have hB1_zero : ∑ W ∈ B1, st.z W = 0 := by
        refine Finset.sum_eq_zero fun W hW => ?_
        by_contra hne
        have hpos : 0 < st.z W := lt_of_le_of_ne (st.nonneg W) (Ne.symm hne)
        rcases st.supp_sub W hpos v (Finset.mem_filter.mp hW).2 with h1 | h2
        · exact hv_term h1
        · exact hv_proc h2
      calc ∑ W ∈ B_S, z' W
          = (∑ W ∈ B0, z' W) + (∑ W ∈ B1, z' W) := by rw [← hunion, Finset.sum_union hdisj]
        _ = ∑ U ∈ B0, (z' U + z' (addV U)) := by rw [hB1_eq, ← Finset.sum_add_distrib]
        _ = ∑ U ∈ B0, st.z U := Finset.sum_congr rfl fun U hU =>
            hpair_z' U (Finset.mem_filter.mp hU).2
        _ = (∑ W ∈ B0, st.z W) + (∑ W ∈ B1, st.z W) := by rw [hB1_zero, add_zero]
        _ = ∑ W ∈ B_S, st.z W := by rw [← Finset.sum_union hdisj, hunion]
        _ = z₀ S := st.proj_inv S
    supp_sub := fun W hpos w hw => by
      dsimp only [z'] at hpos
      split_ifs at hpos with h1 h2
      · have hzpos : 0 < st.z W := (Finset.mem_filter.mp h1).2.1
        rcases st.supp_sub W hzpos w hw with ht | hp
        · exact Or.inl ht
        · exact Or.inr (Finset.mem_insert_of_mem hp)
      · by_cases hwv : w = v
        · exact Or.inr (hwv ▸ Finset.mem_insert_self v Processed)
        · have hzpos : 0 < st.z (delV W) := (Finset.mem_filter.mp h2.2).2.1
          have hw_del : w ∈ (delV W).1 := Finset.mem_erase.mpr ⟨hwv, hw⟩
          rcases st.supp_sub (delV W) hzpos w hw_del with ht | hp
          · exact Or.inl ht
          · exact Or.inr (Finset.mem_insert_of_mem hp)
      · rcases st.supp_sub W hpos w hw with ht | hp
        · exact Or.inl ht
        · exact Or.inr (Finset.mem_insert_of_mem hp)
    arcs_sat := fun a hsrc hdst => by
      by_cases hsv : a.src = v
      · -- Arc `(v, u)` with `u ∈ Γ`: bounded by `(L3)`.
        have huΓ : a.dst ∈ Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsv ▸ a.adj⟩
        let u : Γ := ⟨a.dst, huΓ⟩
        have hsum : (∑ W ∈ Finset.univ.filter (fun W : ValidVertSubset inst => arcLeaves W.1 a),
              z' W) =
            ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∉ U.1.1), x U := by
          rw [Finset.sum_filter, Finset.sum_filter]
          have h1 : (∑ W : ValidVertSubset inst, if arcLeaves W.1 a then z' W else 0) =
              ∑ W ∈ (Finset.univ : Finset 𝒰).image (fun U : 𝒰 => addV U.1),
                if arcLeaves W.1 a then z' W else 0 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun W _ hWnot => ?_
            split_ifs with hleave
            · obtain ⟨hvW, _⟩ := (arcLeaves_iff W.1 a).mp hleave
              rw [hsv] at hvW
              dsimp only [z']
              have hnot𝒰 : W ∉ 𝒰 := fun h => hv_not_U ⟨W, h⟩ hvW
              have hnot_del : ¬(v ∈ W.1 ∧ delV W ∈ 𝒰) := fun h =>
                hWnot (Finset.mem_image.mpr ⟨⟨delV W, h.2⟩, Finset.mem_univ _, hadd_delV W h.1⟩)
              simp only [hnot𝒰, hnot_del, ↓reduceDIte]
              by_contra hne
              have hpos : 0 < st.z W := lt_of_le_of_ne (st.nonneg W) (Ne.symm hne)
              rcases st.supp_sub W hpos v hvW with h1 | h2
              · exact hv_term h1
              · exact hv_proc h2
            · rfl
          rw [h1, Finset.sum_image]
          · refine Finset.sum_congr rfl fun U _ => ?_
            have hleave_iff : arcLeaves (addV U.1).1 a ↔ u.1 ∉ U.1.1 := by
              rw [arcLeaves_iff]
              have hne : a.dst ≠ v := a.adj.ne.symm |> fun h => hsv ▸ h
              simp [addV, hsv, u, hne]
            have hz'_add : z' (addV U.1) = x U := by
              have hnot𝒰 : addV U.1 ∉ 𝒰 := fun h =>
                hv_not_U ⟨addV U.1, h⟩ (Finset.mem_insert_self v U.1.1)
              have hcond : v ∈ (addV U.1).1 ∧ delV (addV U.1) ∈ 𝒰 :=
                ⟨Finset.mem_insert_self v U.1.1, (hdel_addV U).symm ▸ U.2⟩
              simp only [z', hnot𝒰, hcond, ↓reduceDIte]
              exact congrArg x (Subtype.ext (hdel_addV U))
            simp only [hleave_iff, hz'_add]
          · intro U₁ _ U₂ _ heq
            dsimp only at heq
            have h1 := hdel_addV U₁
            have h2 := hdel_addV U₂
            rw [heq] at h1
            exact Subtype.ext (h1.symm.trans h2)
        rw [hsum, hsv, Sym2.eq_swap]
        exact hL3 u
      · by_cases hdv : a.dst = v
        · -- Arc `(u, v)` with `u ∈ Γ`: bounded by `(L2)`.
          have huΓ : a.src ∈ Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdv ▸ a.adj).symm⟩
          let u : Γ := ⟨a.src, huΓ⟩
          have hsum : (∑ W ∈ Finset.univ.filter (fun W : ValidVertSubset inst => arcLeaves W.1 a),
                z' W) =
              ∑ U ∈ Finset.univ.filter (fun U : 𝒰 => u.1 ∈ U.1.1), (st.z U.1 - x U) := by
            rw [Finset.sum_filter, Finset.sum_filter]
            have h1 : (∑ W : ValidVertSubset inst, if arcLeaves W.1 a then z' W else 0) =
                ∑ W ∈ 𝒰, if arcLeaves W.1 a then z' W else 0 := by
              symm
              refine Finset.sum_subset (Finset.subset_univ 𝒰) fun W _ hWnot => ?_
              split_ifs with hleave
              · obtain ⟨huW, hvW⟩ := (arcLeaves_iff W.1 a).mp hleave
                rw [hdv] at hvW
                dsimp only [z']
                have hnot2 : ¬(v ∈ W.1 ∧ delV W ∈ 𝒰) := fun h => hvW h.1
                simp only [hWnot, hnot2, ↓reduceDIte]
                by_contra hne
                have hpos : 0 < st.z W := lt_of_le_of_ne (st.nonneg W) (Ne.symm hne)
                have hmem𝒰 : W ∈ 𝒰 := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hpos, ⟨a.src, Finset.mem_inter.mpr ⟨huW, huΓ⟩⟩⟩
                exact hWnot hmem𝒰
              · rfl
            rw [h1, ← Finset.sum_coe_sort 𝒰]
            refine Finset.sum_congr rfl fun U _ => ?_
            have hleave_iff : arcLeaves U.1.1 a ↔ u.1 ∈ U.1.1 := by
              rw [arcLeaves_iff]
              simp [hdv, hv_not_U U, u]
            have hz'_U : z' U.1 = st.z U.1 - x U := by
              simp only [z', U.2, ↓reduceDIte]
            simp only [hleave_iff, hz'_U]
          rw [hsum, hdv]
          exact hL2 u
        · -- Previously satisfied arc (neither endpoint is `v`): dual load is unchanged!
          have hsrc' : a.src ∈ inst.terminals ∪ Processed := by
            rw [Finset.mem_union] at hsrc ⊢
            rcases hsrc with ht | hp
            · exact Or.inl ht
            · exact Or.inr ((Finset.mem_insert.mp hp).resolve_left hsv)
          have hdst' : a.dst ∈ inst.terminals ∪ Processed := by
            rw [Finset.mem_union] at hdst ⊢
            rcases hdst with ht | hp
            · exact Or.inl ht
            · exact Or.inr ((Finset.mem_insert.mp hp).resolve_left hdv)
          have hleave_addV :
              ∀ U : ValidVertSubset inst, arcLeaves (addV U).1 a ↔ arcLeaves U.1 a := by
            intro U
            rw [arcLeaves_iff, arcLeaves_iff]
            simp [addV, hsv, hdv]
          let L := Finset.univ.filter fun W : ValidVertSubset inst => arcLeaves W.1 a
          let L0 := L.filter fun W => v ∉ W.1
          let L1 := L.filter fun W => v ∈ W.1
          have hdisj : Disjoint L0 L1 := by
            rw [Finset.disjoint_left]; intro W h0 h1
            exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
          have hunion : L0 ∪ L1 = L := by
            ext W; simp only [L0, L1, Finset.mem_union, Finset.mem_filter]; tauto
          have hL1_eq : ∑ W ∈ L1, z' W = ∑ U ∈ L0, z' (addV U) := by
            symm
            refine Finset.sum_bij (fun U _ => addV U) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro U hU
              obtain ⟨hUL, _⟩ := Finset.mem_filter.mp hU
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (hleave_addV U).mpr (Finset.mem_filter.mp hUL).2⟩,
                  Finset.mem_insert_self v U.1⟩
            · intro U₁ h₁ U₂ h₂ heq
              have hv1 : v ∉ U₁.1 := (Finset.mem_filter.mp h₁).2
              have hv2 : v ∉ U₂.1 := (Finset.mem_filter.mp h₂).2
              have h1' : delV (addV U₁) = U₁ := Subtype.ext (Finset.erase_insert hv1)
              have h2' : delV (addV U₂) = U₂ := Subtype.ext (Finset.erase_insert hv2)
              rw [← h1', ← h2', heq]
            · intro W hW
              obtain ⟨hWL, hvW⟩ := Finset.mem_filter.mp hW
              have hdel_leave : arcLeaves (delV W).1 a := by
                rw [← hleave_addV (delV W), hadd_delV W hvW]
                exact (Finset.mem_filter.mp hWL).2
              exact ⟨delV W,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdel_leave⟩,
                  Finset.notMem_erase v W.1⟩,
                hadd_delV W hvW⟩
          have hL1_zero : ∑ W ∈ L1, st.z W = 0 := by
            refine Finset.sum_eq_zero fun W hW => ?_
            by_contra hne
            have hpos : 0 < st.z W := lt_of_le_of_ne (st.nonneg W) (Ne.symm hne)
            rcases st.supp_sub W hpos v (Finset.mem_filter.mp hW).2 with h1 | h2
            · exact hv_term h1
            · exact hv_proc h2
          have hsame : ∑ W ∈ L, z' W = ∑ W ∈ L, st.z W := by
            calc ∑ W ∈ L, z' W
                = (∑ W ∈ L0, z' W) + (∑ W ∈ L1, z' W) := by rw [← hunion, Finset.sum_union hdisj]
              _ = ∑ U ∈ L0, (z' U + z' (addV U)) := by rw [hL1_eq, ← Finset.sum_add_distrib]
              _ = ∑ U ∈ L0, st.z U := Finset.sum_congr rfl fun U hU =>
                  hpair_z' U (Finset.mem_filter.mp hU).2
              _ = (∑ W ∈ L0, st.z W) + (∑ W ∈ L1, st.z W) := by rw [hL1_zero, add_zero]
              _ = ∑ W ∈ L, st.z W := by rw [← Finset.sum_union hdisj, hunion]
          rw [show (Finset.univ.filter fun W : ValidVertSubset inst => arcLeaves W.1 a) = L
                from rfl,
            hsame]
          exact st.arcs_sat a hsrc' hdst' }⟩

/-- **Lemma `lem:main-qb`** (`main.tex:1274-1521`): on any quasibipartite Steiner tree instance,
every feasible solution `z₀` of `(D_D)` with laminar support lifts to a feasible solution `z` of
`(B_D)` of the same objective value. -/
theorem exists_feasibleBD_of_laminar_DD (inst : SteinerInstance V) (hqb : inst.IsQuasibipartite)
    {z₀ : ValidSubset inst.rootTerm → ℝ}
    (hz₀ : IsFeasibleDD inst.rootTerm inst.hyperedges inst.fullCompCost z₀)
    (hlam₀ : ∀ U₁ U₂ : ValidSubset inst.rootTerm,
      0 < z₀ U₁ → 0 < z₀ U₂ → Finset.NestedOrDisjoint U₁.1 U₂.1) :
    ∃ z : ValidVertSubset inst → ℝ, IsFeasibleBD inst z ∧ objBD z = objDD z₀ := by
  classical
  have hind : ∀ P : Finset V, Disjoint P inst.terminals → Nonempty (LiftState inst z₀ P) := by
    intro P
    induction P using Finset.induction with
    | empty => intro _; exact ⟨initLiftState inst hz₀⟩
    | @insert v P hvP ih =>
      intro hdisj
      have hdisj' : Disjoint P inst.terminals :=
        hdisj.mono_left (Finset.subset_insert v P)
      have hv_term : v ∉ inst.terminals :=
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_self v P)
      obtain ⟨st⟩ := ih hdisj'
      exact lift_step inst hqb hz₀ hlam₀ st hv_term hvP
  obtain ⟨st⟩ := hind (Finset.univ \ inst.terminals) disjoint_sdiff_self_left
  refine ⟨st.z, (isFeasibleBD_iff inst).mpr ⟨st.nonneg, fun a => ?_⟩, ?_⟩
  · have hunion : inst.terminals ∪ (Finset.univ \ inst.terminals) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    exact st.arcs_sat a (hunion.symm ▸ Finset.mem_univ _) (hunion.symm ▸ Finset.mem_univ _)
  · rw [objBD_eq_sum, objDD_eq_sum]
    calc ∑ U : ValidVertSubset inst, st.z U
        = ∑ S : ValidSubset inst.rootTerm,
            ∑ U ∈ Finset.univ.filter (fun U : ValidVertSubset inst =>
              projValidTerm inst U = S), st.z U := by
          exact (Finset.sum_fiberwise_of_maps_to (g := projValidTerm inst)
            (fun _ _ => Finset.mem_univ _) st.z).symm
      _ = ∑ S : ValidSubset inst.rootTerm, z₀ S := Finset.sum_congr rfl fun S _ => st.proj_inv S

/-- **Theorem `theorem:lifting`** (`main.tex:1241-1243`): on quasibipartite Steiner tree instances,
$\mathrm{OPT}(\mathcal{D}) \le \mathrm{OPT}(\mathcal{B})$. -/
theorem optD_le_optB_of_quasibipartite (inst : SteinerInstance V) (hqb : inst.IsQuasibipartite) :
    inst.optD ≤ optB inst := by
  obtain ⟨_, _, heqD⟩ := strongDuality_D
    (fun K _ => inst.fullCompCost_nonneg K) (exists_feasibleD inst)
  obtain ⟨z₀, hz₀feas, hz₀opt, hlam₀⟩ := exists_opt_laminar_DD
    (fun K _ => inst.fullCompCost_nonneg K) (exists_feasibleD inst)
  obtain ⟨z, hzfeas, hzval⟩ := exists_feasibleBD_of_laminar_DD inst hqb hz₀feas hlam₀
  calc inst.optD
      = optD inst.rootTerm inst.hyperedges inst.fullCompCost := inst.optD_eq
    _ = optDD inst.rootTerm inst.hyperedges inst.fullCompCost := heqD.symm
    _ = objDD z₀ := hz₀opt.symm
    _ = objBD z := hzval.symm
    _ ≤ optB inst := objBD_le_optB inst (exists_feasibleB inst) hzfeas

/-- Combining Lemma `lem:simple` and Theorem `theorem:lifting`: on quasibipartite Steiner tree
instances, $\mathrm{OPT}(\mathcal{B}) = \mathrm{OPT}(\mathcal{D})$. -/
theorem optB_eq_optD_of_quasibipartite (inst : SteinerInstance V) (hqb : inst.IsQuasibipartite) :
    optB inst = inst.optD :=
  le_antisymm (optB_le_optD inst) (optD_le_optB_of_quasibipartite inst hqb)

end QuasibipartiteLifting

end Papers.arxiv_0910_0281
