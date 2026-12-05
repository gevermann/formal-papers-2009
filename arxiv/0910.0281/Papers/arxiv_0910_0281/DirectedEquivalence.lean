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
public import Papers.arxiv_0910_0281.PartitionUncrossing
import Papers.arxiv_0910_0281.BidirectedComparison
import Papers.arxiv_0910_0281.Equivalence
import Papers.arxiv_0910_0281.HypergraphOrientation
import Papers.arxiv_0910_0281.QuasibipartiteLifting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence of the Partition LP `(P)` and Directed Hypergraph LP `(D)` (`theorem:franky`)

This module formalizes Appendix A (`main.tex:2418-2476`): for every Steiner tree instance (and
more generally every hypergraph with nonempty hyperedges and nonnegative costs for which `(P)` is
feasible), $\mathrm{OPT}(\mathcal{P}) = \mathrm{OPT}(\mathcal{D})$ (`theorem:franky`).

Together with Sections 3.1–3.3 (`Equivalence.lean` and `QuasibipartiteLifting.lean`), this yields
the complete equivalence chain
$\mathrm{OPT}(\mathcal{P}) = \mathrm{OPT}(\mathcal{P}') = \mathrm{OPT}(\mathcal{S}) =
\mathrm{OPT}(\mathcal{D})$ for all Steiner tree instances, and equality with
$\mathrm{OPT}(\mathcal{B})$ on quasibipartite instances.

## Main results

* `Papers.«arxiv-0910.0281».exists_optimal_basicFeasibleP`: existence of an optimal basic feasible
  solution to `(P)`.
* `Papers.«arxiv-0910.0281».exists_rational_of_basicFeasibleP`: every basic feasible solution of
  `(P)` is rational (integral after scaling by a positive integer `M`).
* `Papers.«arxiv-0910.0281».optP_eq_optD_of_hypergraph`: $\mathrm{OPT}(\mathcal{P}) =
  \mathrm{OPT}(\mathcal{D})$ for general hypergraphs (`theorem:franky`).
* `Papers.«arxiv-0910.0281».optP_eq_optD`: Theorem `theorem:franky` for any `SteinerInstance`.
* `Papers.«arxiv-0910.0281».all_hypergraphic_lps_eq`: full equivalence of `(P)`, `(P')`, `(S)`,
  and `(D)` on any `SteinerInstance`.
* `Papers.«arxiv-0910.0281».all_lps_eq_of_quasibipartite`: equality of all five LPs `(B)`, `(D)`,
  `(P)`, `(P')`, and `(S)` on quasibipartite `SteinerInstance`s.
-/

public section

namespace Papers.arxiv_0910_0281

open Finset Matrix

section OptimalBasicRational

variable {R : Type*}

/-- Every feasible LP `(P)` with nonnegative costs attains its optimum at a basic feasible
solution `x*` (`IsBasicFeasibleP 𝒦 x*`). -/
theorem exists_optimal_basicFeasibleP [Finite R] {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hP : ∃ x : 𝒦 → ℝ, IsFeasibleP 𝒦 x) :
    ∃ x : 𝒦 → ℝ, IsBasicFeasibleP 𝒦 x ∧ hyperObj 𝒦 C x = optP 𝒦 C := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  obtain ⟨⟨x_init, hx_init_feas, hx_init_opt⟩, _, _⟩ := strongDuality_P hC hP
  let OptFace : Set (𝒦 → ℝ) := {x | IsFeasibleP 𝒦 x ∧ hyperObj 𝒦 C x = optP 𝒦 C}
  let tightK (x : 𝒦 → ℝ) : Finset 𝒦 := Finset.univ.filter fun K => x K = 0
  let tightPi (x : 𝒦 → ℝ) : Finset (Setoid R) := Finset.univ.filter fun π => IsTightP 𝒦 x π
  let rcVec (π : Setoid R) : 𝒦 → ℝ := fun K => (rankContrib π K.1 : ℝ)
  let tightSpan (x : 𝒦 → ℝ) : Submodule ℝ (𝒦 → ℝ) :=
    Submodule.span ℝ
      (((fun K : 𝒦 => Pi.single K (1 : ℝ)) '' (tightK x : Set 𝒦)) ∪
       (rcVec '' (tightPi x : Set (Setoid R))))
  have hdim_bdd : ∀ d, (∃ x ∈ OptFace, Module.finrank ℝ (tightSpan x) = d) →
      d ≤ Fintype.card 𝒦 := by
    rintro d ⟨x, _, rfl⟩
    calc Module.finrank ℝ (tightSpan x) ≤ Module.finrank ℝ (𝒦 → ℝ) := Submodule.finrank_le _
      _ = Fintype.card 𝒦 := Module.finrank_pi ℝ
  let S_dim : Finset ℕ := (Finset.range (Fintype.card 𝒦 + 1)).filter
    fun d => ∃ x ∈ OptFace, Module.finrank ℝ (tightSpan x) = d
  have hS_ne : S_dim.Nonempty :=
    ⟨Module.finrank ℝ (tightSpan x_init), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdim_bdd _ ⟨x_init, ⟨hx_init_feas, hx_init_opt⟩,
        rfl⟩)), x_init, ⟨hx_init_feas, hx_init_opt⟩, rfl⟩⟩
  obtain ⟨x₀, ⟨hx₀_feas, hx₀_opt⟩, hx₀_dim⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem S_dim hS_ne)).2
  have hdim_max : ∀ x ∈ OptFace,
      Module.finrank ℝ (tightSpan x) ≤ Module.finrank ℝ (tightSpan x₀) := by
    intro x hx
    rw [hx₀_dim]
    exact Finset.le_max' S_dim _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdim_bdd _ ⟨x, hx, rfl⟩)), x, hx, rfl⟩)
  refine ⟨x₀, isBasicFeasibleP_iff.mpr ⟨hx₀_feas, ?_⟩, hx₀_opt⟩
  intro w hw0 hwt
  by_contra hw_ne
  obtain ⟨hx₀0, hx₀P⟩ := isFeasibleP_iff.mp hx₀_feas
  -- For small `ε > 0`, both `x₀ ± ε • w` are feasible, forcing `∑ C K * w K = 0`.
  have hCw : ∑ K : 𝒦, C K.1 * w K = 0 := by
    let S_pos := Finset.univ.filter fun K : 𝒦 => x₀ K ≠ 0
    let S_sl := Finset.univ.filter fun π : Setoid R => ¬IsTightP 𝒦 x₀ π
    let M₁ : ℝ := 1 + ∑ K : 𝒦, |w K|
    let M₂ : ℝ := 1 + ∑ π : Setoid R, |∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)|
    have hM₁ : 0 < M₁ := by
      have : 0 ≤ ∑ K : 𝒦, |w K| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hM₂ : 0 < M₂ := by
      have : 0 ≤ ∑ π : Setoid R, |∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    let δ₁ : ℝ := if h : S_pos.Nonempty then S_pos.inf' h x₀ else 1
    let δ₂ : ℝ := if h : S_sl.Nonempty then
      S_sl.inf' h fun π => (∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) else 1
    have hδ₁ : 0 < δ₁ := by
      dsimp only [δ₁]; split_ifs with h
      · rw [Finset.lt_inf'_iff]; intro K hK
        exact lt_of_le_of_ne (hx₀0 K) (Ne.symm (Finset.mem_filter.mp hK).2)
      · norm_num
    have hδ₂ : 0 < δ₂ := by
      dsimp only [δ₂]; split_ifs with h
      · rw [Finset.lt_inf'_iff]; intro π hπ
        have hne := (Finset.mem_filter.mp hπ).2
        rw [isTightP_iff] at hne
        exact sub_pos.mpr (lt_of_le_of_ne (hx₀P π) (Ne.symm hne))
      · norm_num
    let ε : ℝ := min (δ₁ / M₁) (δ₂ / M₂)
    have hε : 0 < ε := lt_min (div_pos hδ₁ hM₁) (div_pos hδ₂ hM₂)
    have hfeas_pm : ∀ s : ℝ, |s| ≤ ε → IsFeasibleP 𝒦 (fun K => x₀ K + s * w K) := by
      intro s hs
      rw [isFeasibleP_iff]
      refine ⟨fun K => ?_, fun π => ?_⟩
      · by_cases hK : x₀ K = 0
        · rw [hK, hw0 K hK]; simp
        · have hmem : K ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK⟩
          have hδK : δ₁ ≤ x₀ K := by
            simp only [δ₁, show S_pos.Nonempty from ⟨K, hmem⟩, ↓reduceDIte]
            exact Finset.inf'_le x₀ hmem
          have hwM : |w K| ≤ M₁ := by
            have := Finset.single_le_sum (f := fun J : 𝒦 => |w J|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ K)
            linarith
          have habs : |s * w K| ≤ x₀ K := by
            calc |s * w K| = |s| * |w K| := abs_mul s (w K)
              _ ≤ (δ₁ / M₁) * M₁ := mul_le_mul (hs.trans (min_le_left _ _)) hwM (abs_nonneg _)
                    (div_nonneg (le_of_lt hδ₁) (le_of_lt hM₁))
              _ = δ₁ := div_mul_cancel₀ δ₁ (ne_of_gt hM₁)
              _ ≤ x₀ K := hδK
          linarith [(abs_le.mp habs).1]
      · simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        by_cases hπ : IsTightP 𝒦 x₀ π
        · rw [hwt π hπ, mul_zero, add_zero]; exact hx₀P π
        · have hmem : π ∈ S_sl := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ⟩
          have hδπ : δ₂ ≤ (∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) := by
            simp only [δ₂, show S_sl.Nonempty from ⟨π, hmem⟩, ↓reduceDIte]
            exact Finset.inf'_le _ hmem
          have hwM : |∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)| ≤ M₂ := by
            have := Finset.single_le_sum
              (f := fun σ : Setoid R => |∑ K : 𝒦, w K * (rankContrib σ K.1 : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ π)
            linarith
          have habs : |s * (∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ))| ≤
              (∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) := by
            calc |s * (∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ))|
                = |s| * |∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)| := abs_mul _ _
              _ ≤ (δ₂ / M₂) * M₂ := mul_le_mul (hs.trans (min_le_right _ _)) hwM (abs_nonneg _)
                    (div_nonneg (le_of_lt hδ₂) (le_of_lt hM₂))
              _ = δ₂ := div_mul_cancel₀ δ₂ (ne_of_gt hM₂)
              _ ≤ _ := hδπ
          linarith [(abs_le.mp habs).1]
    have hplus := optP_le_of_feasible hC (hfeas_pm ε (by rw [abs_of_pos hε]))
    have hminus := optP_le_of_feasible hC (hfeas_pm (-ε) (by rw [abs_neg, abs_of_pos hε]))
    rw [← hx₀_opt, hyperObj_eq_sum, hyperObj_eq_sum] at hplus hminus
    have h1 : (∑ K : 𝒦, C K.1 * (x₀ K + ε * w K)) =
        (∑ K : 𝒦, C K.1 * x₀ K) + ε * (∑ K : 𝒦, C K.1 * w K) := by
      simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (C _), ← Finset.mul_sum]
    have h2 : (∑ K : 𝒦, C K.1 * (x₀ K + (-ε) * w K)) =
        (∑ K : 𝒦, C K.1 * x₀ K) - ε * (∑ K : 𝒦, C K.1 * w K) := by
      simp_rw [neg_mul, ← sub_eq_add_neg, mul_sub, Finset.sum_sub_distrib,
        mul_left_comm (C _), ← Finset.mul_sum]
    rw [h1] at hplus; rw [h2] at hminus
    nlinarith
  -- Choose sign `d = ±w` so some coordinate `K₀` has `d K₀ < 0`.
  have hex_neg : ∃ d : 𝒦 → ℝ, (∀ K, x₀ K = 0 → d K = 0) ∧
      (∀ π, IsTightP 𝒦 x₀ π → ∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ) = 0) ∧
      (∑ K : 𝒦, C K.1 * d K = 0) ∧ (∃ K₀ : 𝒦, d K₀ < 0) := by
    have hex_nz : ∃ K₀ : 𝒦, w K₀ ≠ 0 := by
      by_contra h; push Not at h; exact hw_ne (funext h)
    obtain ⟨K₀, hK₀⟩ := hex_nz
    rcases lt_or_gt_of_ne hK₀ with hlt | hgt
    · exact ⟨w, hw0, hwt, hCw, ⟨K₀, hlt⟩⟩
    · refine ⟨-w, fun K hK => by simp [hw0 K hK], fun π hπ => ?_, ?_, ⟨K₀, by simp [hgt]⟩⟩
      · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hwt π hπ, neg_zero]
      · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hCw, neg_zero]
  obtain ⟨d, hd0, hdt, hCd, ⟨K₀, hK₀⟩⟩ := hex_neg
  -- Step along `+d` until the first non-tight constraint (coordinate or partition) becomes tight.
  let NegIdx : Finset (𝒦 ⊕ Setoid R) := Finset.univ.filter fun idx =>
    match idx with
    | .inl K => d K < 0
    | .inr π => (∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)) < 0
  have hNeg_ne : NegIdx.Nonempty :=
    ⟨.inl K₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₀⟩⟩
  let ratio : 𝒦 ⊕ Setoid R → ℝ := fun idx =>
    match idx with
    | .inl K => x₀ K / (-d K)
    | .inr π => ((∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ)) /
        (-(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)))
  obtain ⟨idxStar, hidx_mem, hidx_min⟩ := Finset.exists_min_image NegIdx ratio hNeg_ne
  let t : ℝ := ratio idxStar
  have ht_pos : 0 < t := by
    cases idxStar with
    | inl K =>
      have hdK : d K < 0 := (Finset.mem_filter.mp hidx_mem).2
      have hxK : 0 < x₀ K := lt_of_le_of_ne (hx₀0 K) (Ne.symm fun h => by linarith [hd0 K h])
      exact div_pos hxK (by linarith)
    | inr π =>
      have hdπ : (∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)) < 0 := (Finset.mem_filter.mp hidx_mem).2
      have hnt : ¬IsTightP 𝒦 x₀ π := fun h => by linarith [hdt π h]
      rw [isTightP_iff] at hnt
      have hsl : 0 < (∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne (hx₀P π) (Ne.symm hnt))
      exact div_pos hsl (by linarith)
  let x₁ : 𝒦 → ℝ := fun K => x₀ K + t * d K
  have hx₁_opt : x₁ ∈ OptFace := by
    refine ⟨(isFeasibleP_iff.mpr ⟨fun K => ?_, fun π => ?_⟩), ?_⟩
    · by_cases hlt : d K < 0
      · have hle := hidx_min (.inl K) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hpos : 0 < -d K := by linarith
        have hmul : t * (-d K) ≤ x₀ K := by
          calc t * (-d K) ≤ (x₀ K / (-d K)) * (-d K) :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
            _ = x₀ K := div_mul_cancel₀ _ (ne_of_gt hpos)
        dsimp only [x₁]; linarith
      · have hnn : 0 ≤ d K := not_lt.mp hlt
        dsimp only [x₁]; have := hx₀0 K; nlinarith
    · simp_rw [x₁, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      by_cases hlt : (∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)) < 0
      · have hle := hidx_min (.inr π) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        have hpos : 0 < -(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)) := by linarith
        have hmul : t * (-(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ))) ≤
            (∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) := by
          calc t * (-(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)))
              ≤ ratio (.inr π) * (-(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ))) :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
            _ = _ := div_mul_cancel₀ _ (ne_of_gt hpos)
        linarith
      · have hnn : 0 ≤ ∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ) := not_lt.mp hlt
        have := hx₀P π; nlinarith
    · rw [hyperObj_eq_sum, ← hx₀_opt, hyperObj_eq_sum]
      simp_rw [x₁, mul_add, Finset.sum_add_distrib, mul_left_comm (C _),
        ← Finset.mul_sum, hCd, mul_zero, add_zero]
  have hK_sub : tightK x₀ ⊆ tightK x₁ := fun K hK =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have h0 := (Finset.mem_filter.mp hK).2
      simp [x₁, h0, hd0 K h0]⟩
  have hPi_sub : tightPi x₀ ⊆ tightPi x₁ := fun π hπ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have ht0 := (Finset.mem_filter.mp hπ).2
      rw [isTightP_iff]
      simp_rw [x₁, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hdt π ht0,
        mul_zero, add_zero]
      exact isTightP_iff.mp ht0⟩
  have horth : ∀ v ∈ tightSpan x₀, v ⬝ᵥ d = 0 := fun v hv =>
    Submodule.span_induction
      (fun y hy => by
        rcases hy with ⟨K, hK, rfl⟩ | ⟨π, hπ, rfl⟩
        · simp [dotProduct, Pi.single_apply, hd0 K (Finset.mem_filter.mp hK).2]
        · have h0 := hdt π (Finset.mem_filter.mp hπ).2
          simpa [rcVec, dotProduct, mul_comm] using h0)
      (by simp) (fun _ _ _ _ ha hb => by simp [add_dotProduct, ha, hb])
      (fun _ _ _ ha => by simp [smul_dotProduct, ha]) hv
  have hspan_lt : tightSpan x₀ < tightSpan x₁ := by
    refine lt_of_le_of_ne (Submodule.span_mono (Set.union_subset_union
      (Set.image_mono (Finset.coe_subset.mpr hK_sub))
      (Set.image_mono (Finset.coe_subset.mpr hPi_sub)))) fun heq => ?_
    cases idxStar with
    | inl K =>
      have hdK : d K < 0 := (Finset.mem_filter.mp hidx_mem).2
      have hx₁K : x₁ K = 0 := by
        dsimp only [x₁, t, ratio]
        have hpos : 0 < -d K := by linarith
        have hmul : (x₀ K / (-d K)) * (-d K) = x₀ K := div_mul_cancel₀ _ (ne_of_gt hpos)
        linarith
      have hmem : Pi.single K (1 : ℝ) ∈ tightSpan x₀ :=
        heq ▸ Submodule.subset_span (Set.mem_union_left _
          ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁K⟩, rfl⟩)
      have h0 := horth _ hmem
      simp [dotProduct, Pi.single_apply] at h0
      linarith
    | inr π =>
      have hdπ : (∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)) < 0 := (Finset.mem_filter.mp hidx_mem).2
      have htight₁ : IsTightP 𝒦 x₁ π := by
        rw [isTightP_iff]
        simp_rw [x₁, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hpos : 0 < -(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ)) := by linarith
        have hmul : t * (-(∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ))) =
            (∑ K : 𝒦, x₀ K * (rankContrib π K.1 : ℝ)) - (rank π - 1 : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hpos)
        linarith
      have hmem : rcVec π ∈ tightSpan x₀ :=
        heq ▸ Submodule.subset_span (Set.mem_union_right _
          ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htight₁⟩, rfl⟩)
      have h0 := horth _ hmem
      have hdot : rcVec π ⬝ᵥ d = ∑ K : 𝒦, d K * (rankContrib π K.1 : ℝ) := by
        simp [rcVec, dotProduct, mul_comm]
      linarith
  have hlt := Submodule.finrank_lt_finrank_of_lt hspan_lt
  have hle := hdim_max x₁ hx₁_opt
  omega

/-- Every basic feasible solution `x` of `(P)` is rational: there exists a positive integer `M`
and `n : 𝒦 → ℕ` such that `(M : ℝ) * x K = (n K : ℝ)` for every `K : 𝒦`. -/
theorem exists_rational_of_basicFeasibleP [Finite R] {𝒦 : Finset (Finset R)}
    {x : 𝒦 → ℝ} (hbfs : IsBasicFeasibleP 𝒦 x) :
    ∃ (M : ℕ) (n : 𝒦 → ℕ), 0 < M ∧ ∀ K : 𝒦, (M : ℝ) * x K = (n K : ℝ) := by
  classical
  let _ : Fintype (Setoid R) := Fintype.ofFinite (Setoid R)
  let S := {K : 𝒦 // x K ≠ 0}
  let T := {π : Setoid R // IsTightP 𝒦 x π}
  let A : Matrix T 𝒦 ℤ := Matrix.of fun π K => (rankContrib π.1 K.1 : ℤ)
  let b : T → ℤ := fun π => (rank π.1 : ℤ) - 1
  let Aℝ : Matrix T 𝒦 ℝ := A.map (Int.cast : ℤ → ℝ)
  let M_mat : Matrix T S ℝ := Aℝ.submatrix id Subtype.val
  have hMx : M_mat *ᵥ (fun s : S => x s.1) = fun π => (b π : ℝ) := by
    funext π
    have htx := isTightP_iff.mp π.2
    simp only [M_mat, Aℝ, A, b, mulVec, dotProduct, submatrix_apply, id_eq, Matrix.map_apply,
      Matrix.of_apply, Int.cast_natCast, Int.cast_sub, Int.cast_one]
    have hsub : ∑ s : S, (rankContrib π.1 s.1.1 : ℝ) * x s.1 =
        ∑ K : 𝒦, x K * (rankContrib π.1 K.1 : ℝ) := by
      calc ∑ s : S, (rankContrib π.1 s.1.1 : ℝ) * x s.1
          = ∑ K ∈ Finset.univ.filter (fun K : 𝒦 => x K ≠ 0),
              (rankContrib π.1 K.1 : ℝ) * x K :=
            (Finset.sum_subtype (Finset.univ.filter fun K : 𝒦 => x K ≠ 0) (p := fun K => x K ≠ 0)
              (by simp) (fun K => (rankContrib π.1 K.1 : ℝ) * x K)).symm
        _ = ∑ K : 𝒦, (rankContrib π.1 K.1 : ℝ) * x K := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun K _ hK => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hK
            simp [hK]
        _ = ∑ K : 𝒦, x K * (rankContrib π.1 K.1 : ℝ) :=
            Finset.sum_congr rfl fun K _ => mul_comm _ _
    rw [hsub, htx]
  have hMinj : Function.Injective M_mat.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    let w : 𝒦 → ℝ := fun K => if h : x K ≠ 0 then v ⟨K, h⟩ else 0
    have hw0 : ∀ K, x K = 0 → w K = 0 := fun K hK => by simp [w, hK]
    have hwt : ∀ π, IsTightP 𝒦 x π → ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ) = 0 := by
      intro π hπ
      have h0 : (M_mat *ᵥ v) ⟨π, hπ⟩ = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨π, hπ⟩
      rw [← h0]
      simp only [M_mat, Aℝ, A, mulVec, dotProduct, submatrix_apply, id_eq, Matrix.map_apply,
        Matrix.of_apply, Int.cast_natCast]
      calc ∑ K : 𝒦, w K * (rankContrib π K.1 : ℝ)
          = ∑ K ∈ Finset.univ.filter (fun K : 𝒦 => x K ≠ 0),
              w K * (rankContrib π K.1 : ℝ) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun K _ hK => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hK
            simp [w, hK]
        _ = ∑ s : S, w s.1 * (rankContrib π s.1.1 : ℝ) :=
            Finset.sum_subtype (Finset.univ.filter fun K : 𝒦 => x K ≠ 0) (p := fun K => x K ≠ 0)
              (by simp) (fun K => w K * (rankContrib π K.1 : ℝ))
        _ = ∑ s : S, (rankContrib π s.1.1 : ℝ) * v s :=
            Finset.sum_congr rfl fun s _ => by simp [w, s.2, mul_comm]
    have hw : w = 0 := (isBasicFeasibleP_iff.mp hbfs).2 w hw0 hwt
    funext s
    have hs := congrFun hw s.1
    simpa [w, s.2] using hs
  have hspan_top : Submodule.span ℝ (Set.range (fun i : T => M_mat i)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrange : LinearMap.range M_matᵀ.mulVecLin =
        Submodule.span ℝ (Set.range (fun i : T => M_mat i)) := by
      ext v
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
        Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c, funext fun s => ?_⟩
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      · rintro ⟨c, rfl⟩
        refine ⟨c, funext fun s => ?_⟩
        simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hrange]
    change M_matᵀ.rank = Module.finrank ℝ (S → ℝ)
    rw [Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hMinj]
  obtain ⟨t, ht_sub, hspan_t, hlin_t⟩ :=
    exists_linearIndependent ℝ (Set.range (fun i : T => M_mat i))
  rw [hspan_top] at hspan_t
  let B_bas : Module.Basis t ℝ (S → ℝ) := Module.Basis.mk hlin_t (by
    rw [Subtype.range_coe_subtype]; exact le_of_eq hspan_t.symm)
  have ht_fin : Set.Finite t := (Set.finite_range _).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  have hcard : Fintype.card S = Fintype.card t := by
    have h1 := Module.finrank_eq_card_basis B_bas
    rw [Module.finrank_pi] at h1; exact h1
  let e : S ≃ t := Fintype.equivOfCardEq hcard
  have hf_ex : ∀ s : S, ∃ i : T, M_mat i = (e s).1 := fun s => ht_sub (e s).2
  choose f hf using hf_ex
  let Bℤ : Matrix S S ℤ := A.submatrix f Subtype.val
  let Bℝ : Matrix S S ℝ := Bℤ.map (Int.cast : ℤ → ℝ)
  have hBℝ_eq : Bℝ = M_mat.submatrix f id := by ext s₁ s₂; simp [Bℝ, Bℤ, M_mat, Aℝ]
  have hBℝ_det : Bℝ.det ≠ 0 := by
    intro hdet0
    rw [← Matrix.det_transpose] at hdet0
    obtain ⟨v, hv0, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hlin' : LinearIndependent ℝ (fun s : S => (e s).1) := hlin_t.comp e e.injective
    have hsum : ∑ s : S, v s • (e s).1 = 0 := by
      funext s'
      have hs' := congrFun hBv s'
      rw [hBℝ_eq] at hs'
      simp only [mulVec, dotProduct, transpose_apply, submatrix_apply, id_eq, Pi.zero_apply] at hs'
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      trans ∑ s : S, M_mat (f s) s' * v s
      · refine Finset.sum_congr rfl fun s _ => by rw [← hf s, mul_comm]
      · exact hs'
    exact hv0 (funext fun s => Fintype.linearIndependent_iff.mp hlin' v hsum s)
  have hBℤ_det : Bℤ.det ≠ 0 := by
    intro h0
    have hcast : ((Bℤ.det : ℤ) : ℝ) = Bℝ.det := (Int.castRingHom ℝ).map_det Bℤ
    rw [h0, Int.cast_zero] at hcast
    exact hBℝ_det hcast.symm
  have hBℝ_x : Bℝ *ᵥ (fun s : S => x s.1) = fun s => (b (f s) : ℝ) := by
    funext s; rw [hBℝ_eq]; exact congrFun hMx (f s)
  have hcramer : ∀ s : S, (Bℤ.det : ℝ) * x s.1 = ((Bℤ.adjugate *ᵥ (fun s' => b (f s'))) s : ℝ) := by
    have hvec : Bℝ.det • (fun s : S => x s.1) = Bℝ.adjugate *ᵥ (fun s => (b (f s) : ℝ)) := by
      calc Bℝ.det • (fun s : S => x s.1)
          = (Bℝ.adjugate * Bℝ) *ᵥ (fun s : S => x s.1) := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = Bℝ.adjugate *ᵥ (Bℝ *ᵥ (fun s : S => x s.1)) := by rw [Matrix.mulVec_mulVec]
        _ = Bℝ.adjugate *ᵥ (fun s => (b (f s) : ℝ)) := by rw [hBℝ_x]
    intro s
    have hs := congrFun hvec s
    simp only [Pi.smul_apply, smul_eq_mul] at hs
    have hdet_cast : ((Bℤ.det : ℤ) : ℝ) = Bℝ.det := (Int.castRingHom ℝ).map_det Bℤ
    have hadj_cast : Bℝ.adjugate = Bℤ.adjugate.map (Int.cast : ℤ → ℝ) :=
      ((Int.castRingHom ℝ).map_adjugate Bℤ).symm
    rw [hdet_cast, hs, hadj_cast]
    simp [mulVec, dotProduct, Matrix.map_apply]
  let M : ℕ := Bℤ.det.natAbs
  have hM_pos : 0 < M := Int.natAbs_pos.mpr hBℤ_det
  let sgn : ℤ := if 0 ≤ Bℤ.det then 1 else -1
  have hsgn_det : (M : ℝ) = (sgn : ℝ) * (Bℤ.det : ℝ) := by
    dsimp only [M, sgn]
    split_ifs with h
    · have hZ : ((Bℤ.det.natAbs : ℤ)) = Bℤ.det := Int.natAbs_of_nonneg h
      have hR : (Bℤ.det.natAbs : ℝ) = (Bℤ.det : ℝ) := by rw [← Int.cast_natCast, hZ]
      simp [hR]
    · have hneg : Bℤ.det < 0 := not_le.mp h
      have hZ : ((Bℤ.det.natAbs : ℤ)) = -Bℤ.det := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      have hR : (Bℤ.det.natAbs : ℝ) = -(Bℤ.det : ℝ) := by rw [← Int.cast_natCast, hZ, Int.cast_neg]
      simp [hR]
  let z : 𝒦 → ℤ := fun K =>
    if h : x K ≠ 0 then sgn * (Bℤ.adjugate *ᵥ (fun s' => b (f s'))) ⟨K, h⟩ else 0
  have hz_eq : ∀ K : 𝒦, (M : ℝ) * x K = (z K : ℝ) := by
    intro K
    by_cases h : x K ≠ 0
    · rw [hsgn_det, mul_assoc, hcramer ⟨K, h⟩]
      dsimp only [z]
      split_ifs
      rw [Int.cast_mul]
    · push Not at h; simp [z, h]
  have hz_nn : ∀ K : 𝒦, 0 ≤ z K := fun K => by
    have hxK := (isFeasibleP_iff.mp (isBasicFeasibleP_iff.mp hbfs).1).1 K
    have hR : (0 : ℝ) ≤ (z K : ℝ) := by rw [← hz_eq K]; exact mul_nonneg (Nat.cast_nonneg _) hxK
    exact_mod_cast hR
  refine ⟨M, fun K => (z K).toNat, hM_pos, fun K => ?_⟩
  rw [hz_eq K]
  have hZ : (((z K).toNat : ℤ)) = z K := Int.toNat_of_nonneg (hz_nn K)
  exact_mod_cast hZ.symm

end OptimalBasicRational

/-! ### Theorem `theorem:franky`: $\mathrm{OPT}(\mathcal{P}) = \mathrm{OPT}(\mathcal{D})$ -/

section DirectedEquivalence

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- Easy direction (`main.tex:2423`): $\mathrm{OPT}(\mathcal{P}) \le \mathrm{OPT}(\mathcal{D})$.
Ignoring hyperedge orientations sends any feasible `(D)` solution to a feasible `(P)` solution of
equal cost. -/
theorem optP_le_optD (r : R) {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (hC : ∀ K ∈ 𝒦, 0 ≤ C K) (hD : ∃ x : DirHyperedge 𝒦 → ℝ, IsFeasibleD r 𝒦 x) :
    optP 𝒦 C ≤ optD r 𝒦 C := by
  classical
  have : Nonempty R := ⟨r⟩
  obtain ⟨⟨x, hxD, hx_opt⟩, _, _⟩ := strongDuality_D hC hD
  obtain ⟨hx0, hx_cut⟩ := isFeasibleD_iff.mp hxD
  let x' : 𝒦 → ℝ := fun K =>
    ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 => e.edge = K.1), x e
  have hx'_feas : IsFeasibleP 𝒦 x' := by
    rw [isFeasibleP_iff]
    refine ⟨fun K => Finset.sum_nonneg fun e _ => hx0 e, fun π => ?_⟩
    let _ : Fintype (Quotient π) := Fintype.ofFinite _
    let nonRoot := (Finset.univ : Finset (Quotient π)).erase (Quotient.mk π r)
    have hcard_nr : (nonRoot.card : ℝ) = (rank π : ℝ) - 1 := by
      have hcard_q : (Finset.univ : Finset (Quotient π)).card = rank π := by
        rw [Finset.card_univ, rank_eq_blocks]; exact (Nat.card_eq_fintype_card).symm
      have hpos : 1 ≤ rank π := rank_pos π
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard_q, Nat.cast_sub hpos, Nat.cast_one]
    have hsum_cut : (nonRoot.card : ℝ) ≤
        ∑ c ∈ nonRoot, ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
          dirLeaves (part π c) e), x e := by
      calc (nonRoot.card : ℝ)
          = ∑ _c ∈ nonRoot, (1 : ℝ) := by simp
        _ ≤ ∑ c ∈ nonRoot, ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
              dirLeaves (part π c) e), x e := by
            refine Finset.sum_le_sum fun c hc => ?_
            have hne : c ≠ Quotient.mk π r := (Finset.mem_erase.mp hc).1
            have hnr : r ∉ part π c := fun hr => hne ((mem_part π c r).mp hr).symm
            exact hx_cut ⟨part π c, part_nonempty π c, hnr⟩
    have hswap : (∑ c ∈ nonRoot, ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
          dirLeaves (part π c) e), x e) =
        ∑ e : DirHyperedge 𝒦,
          x e * ((nonRoot.filter fun c => dirLeaves (part π c) e).card : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_le : ∀ e : DirHyperedge 𝒦,
        (nonRoot.filter fun c => dirLeaves (part π c) e).card ≤ rankContrib π e.edge := by
      intro e
      have hsub : (nonRoot.filter fun c => dirLeaves (part π c) e) ⊆
          (touchedParts π e.edge).erase (Quotient.mk π e.head) := by
        intro c hc
        obtain ⟨_, hdir⟩ := Finset.mem_filter.mp hc
        obtain ⟨⟨t, ht⟩, hnh⟩ := (dirLeaves_iff _ e).mp hdir
        obtain ⟨htp, hte⟩ := Finset.mem_inter.mp ht
        refine Finset.mem_erase.mpr ⟨fun hEq => hnh ((mem_part π c e.head).mpr hEq.symm),
          mem_touchedParts.mpr ⟨t, hte, (mem_part π c t).mp htp⟩⟩
      have hhead_t : Quotient.mk π e.head ∈ touchedParts π e.edge :=
        mem_touchedParts.mpr ⟨e.head, e.head_mem, rfl⟩
      calc (nonRoot.filter fun c => dirLeaves (part π c) e).card
          ≤ ((touchedParts π e.edge).erase (Quotient.mk π e.head)).card := Finset.card_le_card hsub
        _ = (touchedParts π e.edge).card - 1 := Finset.card_erase_of_mem hhead_t
        _ = rankContrib π e.edge := (rankContrib_eq_card_touchedParts_sub_one π e.edge).symm
    have hsum_rc : (∑ e : DirHyperedge 𝒦, x e * (rankContrib π e.edge : ℝ)) =
        ∑ K : 𝒦, x' K * (rankContrib π K.1 : ℝ) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (DirHyperedge 𝒦))) (t := (Finset.univ : Finset 𝒦))
        (g := fun e : DirHyperedge 𝒦 => (⟨e.edge, e.edge_mem⟩ : 𝒦))
        (fun _ _ => Finset.mem_univ _) (fun e => x e * (rankContrib π e.edge : ℝ))
      rw [← hfib]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr ?_ fun e he => by rw [(Finset.mem_filter.mp he).2]
      ext e; simp [Subtype.ext_iff]
    calc (rank π : ℝ) - 1 = (nonRoot.card : ℝ) := hcard_nr.symm
      _ ≤ ∑ e : DirHyperedge 𝒦,
            x e * ((nonRoot.filter fun c => dirLeaves (part π c) e).card : ℝ) := by
          rw [← hswap]; exact hsum_cut
      _ ≤ ∑ e : DirHyperedge 𝒦, x e * (rankContrib π e.edge : ℝ) :=
          Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le e) (hx0 e)
      _ = ∑ K : 𝒦, x' K * (rankContrib π K.1 : ℝ) := hsum_rc
  have hobj : hyperObj 𝒦 C x' = dirObj 𝒦 C x := by
    rw [hyperObj_eq_sum, dirObj_eq_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (DirHyperedge 𝒦))) (t := (Finset.univ : Finset 𝒦))
      (g := fun e : DirHyperedge 𝒦 => (⟨e.edge, e.edge_mem⟩ : 𝒦))
      (fun _ _ => Finset.mem_univ _) (fun e => C e.edge * x e)
    rw [← hfib]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun e he => by
      have hEq : e.edge = K.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
      rw [hEq]
    ext e; simp [Subtype.ext_iff]
  calc optP 𝒦 C ≤ hyperObj 𝒦 C x' := optP_le_of_feasible hC hx'_feas
    _ = dirObj 𝒦 C x := hobj
    _ = optD r 𝒦 C := hx_opt

/-- Hard direction (`main.tex:2425-2476`): $\mathrm{OPT}(\mathcal{D}) \le \mathrm{OPT}(\mathcal{P})$
proved by orienting an integral scaling $Mx^*$ of a rational optimal basic feasible solution $x^*$
via `fkk_orientation_iff` (`theorem:aloo`). -/
theorem optD_le_optP (r : R) {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (h𝒦_ne : ∀ K ∈ 𝒦, K.Nonempty) (hC : ∀ K ∈ 𝒦, 0 ≤ C K)
    (hP : ∃ x : 𝒦 → ℝ, IsFeasibleP 𝒦 x) :
    optD r 𝒦 C ≤ optP 𝒦 C := by
  classical
  have : Nonempty R := ⟨r⟩
  obtain ⟨x, hx_bfs, hx_opt⟩ := exists_optimal_basicFeasibleP hC hP
  obtain ⟨M, n, hM_pos, hMx⟩ := exists_rational_of_basicFeasibleP hx_bfs
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  -- Multiset `𝒳` with `n K` copies of each `K ∈ 𝒦`, and demand `p(U) = M` iff `r ∈ U ≠ univ`.
  let ι := Σ K : 𝒦, Fin (n K)
  let 𝒳 : ι → Finset R := fun e => e.1.1
  have h𝒳_ne : ∀ e : ι, (𝒳 e).Nonempty := fun e => h𝒦_ne e.1.1 e.1.2
  let p : Finset R → ℤ := fun U => if r ∈ U ∧ U ≠ Finset.univ then (M : ℤ) else 0
  have hp_nn : ∀ U : Finset R, 0 ≤ p U := fun U => by dsimp only [p]; split_ifs <;> omega
  have hp_cs : IsCrossingSupermodular p := by
    rw [isCrossingSupermodular_iff]
    intro U W hcr
    obtain ⟨_, _, _, ⟨d, hd⟩⟩ := isCrossing_iff.mp hcr
    have hd_not : d ∉ U ∪ W := (Finset.mem_sdiff.mp hd).2
    have hJ_nu : U ∪ W ≠ Finset.univ := fun h => hd_not (h.symm ▸ Finset.mem_univ d)
    have hI_nu : U ∩ W ≠ Finset.univ := fun h =>
      hd_not (Finset.mem_union_left W (Finset.mem_inter.mp (h.symm ▸ Finset.mem_univ d)).1)
    by_cases hrU : r ∈ U <;> by_cases hrW : r ∈ W
    · simp only [p, hrU, hrW, Finset.mem_inter, Finset.mem_union, true_and, and_self, or_self]
      split_ifs <;> omega
    · simp only [p, hrU, hrW, Finset.mem_inter, Finset.mem_union, true_and, false_and,
        and_false, true_or, ↓reduceIte]
      split_ifs <;> omega
    · simp only [p, hrU, hrW, Finset.mem_inter, Finset.mem_union, true_and, false_and,
        or_true, ↓reduceIte]
      split_ifs <;> omega
    · simp only [p, hrU, hrW, Finset.mem_inter, Finset.mem_union, false_and, or_self, ↓reduceIte,
        add_zero, le_refl]
  -- Helper: summing a function of `e.1` over `ι = Σ K, Fin (n K)`.
  have hsum_ι : ∀ f : 𝒦 → ℤ, (∑ e : ι, f e.1) = ∑ K : 𝒦, (n K : ℤ) * f K := fun f => by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun K _ => by simp [Finset.sum_const]
  -- Claim (`main.tex:2440`): conditions (b) and (a) of `theorem:aloo` hold.
  have hb : ∀ π : Setoid R,
      (∑ P ∈ parts π, p (Finset.univ \ P)) ≤ ∑ e : ι, (rankContrib π (𝒳 e) : ℤ) := by
    intro π
    let Pr := part π (Quotient.mk π r)
    have hPr_mem : Pr ∈ parts π := mem_parts_iff.mpr ⟨Quotient.mk π r, rfl⟩
    have hlhs : ∑ P ∈ parts π, p (Finset.univ \ P) = ((rank π : ℤ) - 1) * (M : ℤ) := by
      rw [← Finset.add_sum_erase _ _ hPr_mem]
      have hPr0 : p (Finset.univ \ Pr) = 0 := by
        have hr : r ∈ Pr := (mem_part π _ _).mpr rfl
        simp [p, hr]
      have hrest : ∑ P ∈ (parts π).erase Pr, p (Finset.univ \ P) =
          (((parts π).erase Pr).card : ℤ) * (M : ℤ) := by
        calc ∑ P ∈ (parts π).erase Pr, p (Finset.univ \ P)
            = ∑ _P ∈ (parts π).erase Pr, (M : ℤ) := by
              refine Finset.sum_congr rfl fun P hP => ?_
              obtain ⟨hne, hPmem⟩ := Finset.mem_erase.mp hP
              obtain ⟨c, rfl⟩ := mem_parts_iff.mp hPmem
              have hrnot : r ∉ part π c := fun hr => hne (by
                have hceq : c = Quotient.mk π r := ((mem_part π c r).mp hr).symm
                rw [hceq])
              have hnu : Finset.univ \ part π c ≠ Finset.univ := fun h => by
                obtain ⟨x, hx⟩ := part_nonempty π c
                exact (Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_univ x)).2 hx
              simp [p, hrnot, hnu]
          _ = (((parts π).erase Pr).card : ℤ) * (M : ℤ) := by simp
      rw [hPr0, zero_add, hrest, Finset.card_erase_of_mem hPr_mem, card_parts]
      have hpos : 1 ≤ rank π := rank_pos π
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hrhs_real : (((rank π : ℤ) - 1) * (M : ℤ) : ℝ) ≤
        ((∑ e : ι, (rankContrib π (𝒳 e) : ℤ) : ℤ) : ℝ) := by
      rw [hsum_ι (fun K => (rankContrib π K.1 : ℤ))]
      push_cast
      have hfeas := (isFeasibleP_iff.mp (isBasicFeasibleP_iff.mp hx_bfs).1).2 π
      have hmul := mul_le_mul_of_nonneg_left hfeas (le_of_lt hM_real)
      rw [Finset.mul_sum] at hmul
      have hEq : (∑ K : 𝒦, (M : ℝ) * (x K * (rankContrib π K.1 : ℝ))) =
          ∑ K : 𝒦, (n K : ℝ) * (rankContrib π K.1 : ℝ) :=
        Finset.sum_congr rfl fun K _ => by rw [← mul_assoc, hMx K]
      linarith
    rw [hlhs]
    exact_mod_cast hrhs_real
  have ha : ∀ π : Setoid R,
      (∑ P ∈ parts π, p P) ≤ ∑ e : ι, (min 1 (rankContrib π (𝒳 e)) : ℤ) := by
    intro π
    let Pr := part π (Quotient.mk π r)
    have hPr_mem : Pr ∈ parts π := mem_parts_iff.mpr ⟨Quotient.mk π r, rfl⟩
    have hlhs : ∑ P ∈ parts π, p P = p Pr := by
      rw [Finset.sum_eq_single Pr]
      · intro P hP hne
        obtain ⟨c, rfl⟩ := mem_parts_iff.mp hP
        have hrnot : r ∉ part π c := fun hr => hne (by
          rw [((mem_part π c r).mp hr).symm])
        simp [p, hrnot]
      · intro h; exact absurd hPr_mem h
    rw [hlhs]
    by_cases hPr_univ : Pr = Finset.univ
    · simp only [p, hPr_univ, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
      exact Finset.sum_nonneg fun e _ => by
        have : (0 : ℤ) ≤ min 1 (rankContrib π (𝒳 e) : ℤ) := le_min (by omega) (Nat.cast_nonneg _)
        exact this
    · have hrPr : r ∈ Pr := (mem_part π _ _).mpr rfl
      have hpPr : p Pr = (M : ℤ) := by simp [p, hrPr, hPr_univ]
      -- Build the 2-part partition `σ = {Pr, univ \ Pr}`.
      let σ : Setoid R :=
        { r := fun x y => (x ∈ Pr ∧ y ∈ Pr) ∨ (x ∉ Pr ∧ y ∉ Pr)
          iseqv :=
            { refl := fun x => by by_cases hx : x ∈ Pr <;> simp [hx]
              symm := fun h => h.imp And.symm And.symm
              trans := fun h₁ h₂ => by tauto } }
      have hPr_compl_ne : (Finset.univ \ Pr).Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
        exact hPr_univ (Finset.Subset.antisymm (Finset.subset_univ _) h)
      obtain ⟨y₀, hy₀⟩ := hPr_compl_ne
      have hy₀_not : y₀ ∉ Pr := (Finset.mem_sdiff.mp hy₀).2
      have hparts_σ : parts σ = {Pr, Finset.univ \ Pr} := by
        ext P; rw [mem_parts_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨c, rfl⟩
          obtain ⟨x, rfl⟩ := Quotient.exists_rep c
          by_cases hx : x ∈ Pr
          · left; ext z; rw [mem_part]
            constructor
            · intro h; rcases Quotient.exact h with ⟨hz, _⟩ | ⟨_, hnx⟩
              · exact hz
              · exact absurd hx hnx
            · intro hz; exact Quotient.sound (Or.inl ⟨hz, hx⟩)
          · right; ext z; rw [mem_part, Finset.mem_sdiff]
            constructor
            · intro h; refine ⟨Finset.mem_univ _, ?_⟩
              rcases Quotient.exact h with ⟨_, hxx⟩ | ⟨hnz, _⟩
              · exact absurd hxx hx
              · exact hnz
            · rintro ⟨_, hnz⟩; exact Quotient.sound (Or.inr ⟨hnz, hx⟩)
        · rintro (rfl | rfl)
          · refine ⟨Quotient.mk σ r, ?_⟩
            ext z; rw [mem_part]
            constructor
            · intro h; rcases Quotient.exact h with ⟨hz, _⟩ | ⟨_, hnr⟩
              · exact hz
              · exact absurd hrPr hnr
            · intro hz; exact Quotient.sound (Or.inl ⟨hz, hrPr⟩)
          · refine ⟨Quotient.mk σ y₀, ?_⟩
            ext z; rw [mem_part, Finset.mem_sdiff]
            constructor
            · intro h; refine ⟨Finset.mem_univ _, ?_⟩
              rcases Quotient.exact h with ⟨_, hy⟩ | ⟨hnz, _⟩
              · exact absurd hy hy₀_not
              · exact hnz
            · rintro ⟨_, hnz⟩; exact Quotient.sound (Or.inr ⟨hnz, hy₀_not⟩)
      have hne_σ : Pr ≠ Finset.univ \ Pr := fun h =>
        (Finset.mem_sdiff.mp (h ▸ hrPr)).2 hrPr
      have hM_eq_σ : (M : ℤ) = ∑ Q ∈ parts σ, p (Finset.univ \ Q) := by
        rw [hparts_σ, Finset.sum_pair hne_σ, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
        simp [p, hrPr, hPr_univ]
      have hrc_le : ∀ K : Finset R, (rankContrib σ K : ℤ) ≤ min 1 (rankContrib π K : ℤ) := by
        intro K
        have hσ_le1 : rankContrib σ K ≤ 1 := by
          have hcard2 : (touchedParts σ K).card ≤ 2 := by
            have hle : (touchedParts σ K).card ≤ rank σ := by
              let _ : Fintype (Quotient σ) := Fintype.ofFinite _
              calc (touchedParts σ K).card ≤ (Finset.univ : Finset (Quotient σ)).card :=
                    Finset.card_le_card (Finset.subset_univ _)
                _ = rank σ := by
                  rw [Finset.card_univ, rank_eq_blocks]
                  exact (Nat.card_eq_fintype_card).symm
            have hrσ : rank σ = 2 := by rw [← card_parts, hparts_σ, Finset.card_pair hne_σ]
            omega
          rw [rankContrib_eq_card_touchedParts_sub_one]; omega
        have hσ_le_π : rankContrib σ K ≤ rankContrib π K := by
          by_cases h0 : rankContrib σ K = 0
          · omega
          · have h2 : 2 ≤ (touchedParts σ K).card := by
              rw [rankContrib_eq_card_touchedParts_sub_one] at h0; omega
            obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ :=
              Finset.one_lt_card.mp (by omega : 1 < (touchedParts σ K).card)
            obtain ⟨x₁, hx₁, rfl⟩ := mem_touchedParts.mp hc₁
            obtain ⟨x₂, hx₂, rfl⟩ := mem_touchedParts.mp hc₂
            have hπ_ne : Quotient.mk π x₁ ≠ Quotient.mk π x₂ := fun hEq => by
              apply hcne
              have hx_iff : x₁ ∈ Pr ↔ x₂ ∈ Pr := by
                simp only [Pr, mem_part, hEq]
              by_cases h1 : x₁ ∈ Pr
              · exact Quotient.sound (Or.inl ⟨h1, hx_iff.mp h1⟩)
              · exact Quotient.sound (Or.inr ⟨h1, mt hx_iff.mpr h1⟩)
            have hsub2 : ({Quotient.mk π x₁, Quotient.mk π x₂} : Finset (Quotient π)) ⊆
                touchedParts π K := by
              intro c hc
              rcases Finset.mem_insert.mp hc with rfl | hc'
              · exact mem_touchedParts.mpr ⟨x₁, hx₁, rfl⟩
              · rw [Finset.mem_singleton.mp hc']; exact mem_touchedParts.mpr ⟨x₂, hx₂, rfl⟩
            have hcard_π := Finset.card_le_card hsub2
            rw [Finset.card_pair hπ_ne] at hcard_π
            have hπ_ge1 : 1 ≤ rankContrib π K := by
              rw [rankContrib_eq_card_touchedParts_sub_one]; omega
            omega
        exact le_min (by exact_mod_cast hσ_le1) (by exact_mod_cast hσ_le_π)
      calc p Pr = (M : ℤ) := hpPr
        _ = ∑ Q ∈ parts σ, p (Finset.univ \ Q) := hM_eq_σ
        _ ≤ ∑ e : ι, (rankContrib σ (𝒳 e) : ℤ) := hb σ
        _ ≤ ∑ e : ι, (min 1 (rankContrib π (𝒳 e)) : ℤ) :=
            Finset.sum_le_sum fun e _ => hrc_le (𝒳 e)
  -- Apply `fkk_orientation_iff` to obtain an orientation `head : ι → R` covering `p`.
  obtain ⟨head, hori, hcov⟩ := (fkk_orientation_iff 𝒳 h𝒳_ne p hp_nn hp_cs).mpr ⟨ha, hb⟩
  -- Define fractional directed solution `x'_e := #{i : ι | i.1 = e.edge ∧ head i = e.head} / M`.
  let x' : DirHyperedge 𝒦 → ℝ := fun e =>
    ((Finset.univ.filter fun i : ι => i.1.1 = e.edge ∧ head i = e.head).card : ℝ) / (M : ℝ)
  have hx'_feas : IsFeasibleD r 𝒦 x' := by
    rw [isFeasibleD_iff]
    refine ⟨fun e => div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_real), fun U => ?_⟩
    have hsum_dir : (∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 => dirLeaves U.1 e),
          ((Finset.univ.filter fun i : ι => i.1.1 = e.edge ∧ head i = e.head).card : ℝ)) =
        ((inCut 𝒳 head (Finset.univ \ U.1)).card : ℝ) := by
      have hnat : (∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 => dirLeaves U.1 e),
            (Finset.univ.filter fun i : ι => i.1.1 = e.edge ∧ head i = e.head).card) =
          (inCut 𝒳 head (Finset.univ \ U.1)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_inCut]
          constructor
          · rintro ⟨e, hdir, hEq, hh⟩
            obtain ⟨⟨t, ht⟩, hnh⟩ := (dirLeaves_iff U.1 e).mp hdir
            obtain ⟨htU, hte⟩ := Finset.mem_inter.mp ht
            refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hh.symm ▸ hnh⟩, fun hsub => ?_⟩
            have hti : t ∈ 𝒳 i := by dsimp only [𝒳]; rw [hEq]; exact hte
            exact (Finset.mem_sdiff.mp (hsub hti)).2 htU
          · rintro ⟨hh, hns⟩
            have hnh : head i ∉ U.1 := (Finset.mem_sdiff.mp hh).2
            have hex : ∃ t ∈ 𝒳 i, t ∈ U.1 := by
              by_contra hno; push Not at hno
              exact hns fun t ht => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno t ht⟩
            obtain ⟨t, hti, htU⟩ := hex
            refine ⟨⟨i.1.1, i.1.2, head i, isOrientation_iff.mp hori i⟩, ?_, rfl, rfl⟩
            exact (dirLeaves_iff U.1 _).mpr ⟨⟨t, Finset.mem_inter.mpr ⟨htU, hti⟩⟩, hnh⟩
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro i h1 h2
          obtain ⟨hE1, hh1⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨hE2, hh2⟩ := (Finset.mem_filter.mp h2).2
          exact hne (DirHyperedge.ext (hE1.symm.trans hE2) (hh1.symm.trans hh2))
      exact_mod_cast hnat
    have hcovU := (orientationCovers_iff.mp hcov) (Finset.univ \ U.1)
    have hpU : p (Finset.univ \ U.1) = (M : ℤ) := by
      have hnu : Finset.univ \ U.1 ≠ Finset.univ := fun h => by
        obtain ⟨x, hx⟩ := U.2.1
        exact (Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_univ x)).2 hx
      simp [p, U.2.2, hnu]
    rw [hpU] at hcovU
    have hcov_real : (M : ℝ) ≤ ((inCut 𝒳 head (Finset.univ \ U.1)).card : ℝ) := by
      exact_mod_cast hcovU
    calc (1 : ℝ) = (M : ℝ) / (M : ℝ) := (div_self (ne_of_gt hM_real)).symm
      _ ≤ ((inCut 𝒳 head (Finset.univ \ U.1)).card : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right hcov_real (le_of_lt hM_real)
      _ = ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 => dirLeaves U.1 e), x' e := by
          rw [← hsum_dir, Finset.sum_div]
  have hobj : dirObj 𝒦 C x' = hyperObj 𝒦 C x := by
    rw [dirObj_eq_sum, hyperObj_eq_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (DirHyperedge 𝒦))) (t := (Finset.univ : Finset 𝒦))
      (g := fun e : DirHyperedge 𝒦 => (⟨e.edge, e.edge_mem⟩ : 𝒦))
      (fun _ _ => Finset.mem_univ _) (fun e => C e.edge * x' e)
    rw [← hfib]
    refine Finset.sum_congr rfl fun K _ => ?_
    have hsum_K : (∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
          (⟨e.edge, e.edge_mem⟩ : 𝒦) = K), x' e) = x K := by
      have hcard_K : (∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
            (⟨e.edge, e.edge_mem⟩ : 𝒦) = K),
          (Finset.univ.filter fun i : ι => i.1.1 = e.edge ∧ head i = e.head).card) = n K := by
        rw [← Finset.card_biUnion]
        · have heq_set : (Finset.univ.filter fun e : DirHyperedge 𝒦 =>
              (⟨e.edge, e.edge_mem⟩ : 𝒦) = K).biUnion
              (fun e => Finset.univ.filter fun i : ι => i.1.1 = e.edge ∧ head i = e.head) =
              Finset.univ.filter fun i : ι => i.1 = K := by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨e, heK, hE, _⟩; exact Subtype.ext (hE.trans (congrArg Subtype.val heK))
            · rintro rfl
              exact ⟨⟨i.1.1, i.1.2, head i, isOrientation_iff.mp hori i⟩, rfl, rfl, rfl⟩
          rw [heq_set]
          rw [← Fintype.card_fin (n K), ← Finset.card_univ]
          refine Finset.card_bij
            (fun (i : ι) (hi : i ∈ Finset.univ.filter fun i : ι => i.1 = K) =>
              (show i.1 = K from (Finset.mem_filter.mp hi).2) ▸ i.2)
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro i₁ h₁ i₂ h₂ heq
            have hk₁ : i₁.1 = K := (Finset.mem_filter.mp h₁).2
            have hk₂ : i₂.1 = K := (Finset.mem_filter.mp h₂).2
            cases i₁ with | mk K₁ j₁ =>
            cases i₂ with | mk K₂ j₂ =>
            dsimp only at hk₁ hk₂ heq; cases hk₁; cases hk₂
            exact congrArg (Sigma.mk _) heq
          · intro j _; exact ⟨⟨K, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro e₁ _ e₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro i h1 h2
          obtain ⟨hE1, hh1⟩ := (Finset.mem_filter.mp h1).2
          obtain ⟨hE2, hh2⟩ := (Finset.mem_filter.mp h2).2
          exact hne (DirHyperedge.ext (hE1.symm.trans hE2) (hh1.symm.trans hh2))
      have hdiv : (∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
            (⟨e.edge, e.edge_mem⟩ : 𝒦) = K), x' e) = (n K : ℝ) / (M : ℝ) := by
        dsimp only [x']
        rw [← Finset.sum_div]
        have hcast : (∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 =>
            (⟨e.edge, e.edge_mem⟩ : 𝒦) = K),
            ((Finset.univ.filter fun i : ι => i.1.1 = e.edge ∧ head i = e.head).card : ℝ)) =
            (n K : ℝ) := by exact_mod_cast hcard_K
        rw [hcast]
      rw [hdiv, ← hMx K, mul_div_cancel_left₀ _ (ne_of_gt hM_real)]
    calc ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 => (⟨e.edge, e.edge_mem⟩ : 𝒦) = K),
          C e.edge * x' e
        = ∑ e ∈ Finset.univ.filter (fun e : DirHyperedge 𝒦 => (⟨e.edge, e.edge_mem⟩ : 𝒦) = K),
          C K.1 * x' e := Finset.sum_congr rfl fun e he => by
            have hEq : e.edge = K.1 := congrArg Subtype.val (Finset.mem_filter.mp he).2
            rw [hEq]
      _ = C K.1 * x K := by rw [← Finset.mul_sum, hsum_K]
  calc optD r 𝒦 C ≤ dirObj 𝒦 C x' := optD_le_of_feasible hC hx'_feas
    _ = hyperObj 𝒦 C x := hobj
    _ = optP 𝒦 C := hx_opt

/-- **Theorem `theorem:franky` (general hypergraph form, `main.tex:2419-2476`)**: for any
hypergraph `(R, 𝒦)` with nonempty hyperedges, nonnegative costs `C`, and feasible `(P)`,
$\mathrm{OPT}(\mathcal{P}) = \mathrm{OPT}(\mathcal{D})$. -/
theorem optP_eq_optD_of_hypergraph (r : R) {𝒦 : Finset (Finset R)} {C : Finset R → ℝ}
    (h𝒦_ne : ∀ K ∈ 𝒦, K.Nonempty) (hC : ∀ K ∈ 𝒦, 0 ≤ C K)
    (hP : ∃ x : 𝒦 → ℝ, IsFeasibleP 𝒦 x) (hD : ∃ x : DirHyperedge 𝒦 → ℝ, IsFeasibleD r 𝒦 x) :
    optP 𝒦 C = optD r 𝒦 C :=
  le_antisymm (optP_le_optD r hC hD) (optD_le_optP r h𝒦_ne hC hP)

/-- **Theorem `theorem:franky`** (`main.tex:2419-2421`): for any Steiner tree instance,
$\mathrm{OPT}(\mathcal{P}) = \mathrm{OPT}(\mathcal{D})$. -/
theorem optP_eq_optD {V : Type*} [Fintype V] [DecidableEq V] (inst : SteinerInstance V) :
    inst.optP = inst.optD := by
  rw [inst.optP_eq, inst.optD_eq]
  exact optP_eq_optD_of_hypergraph inst.rootTerm
    (fun K hK => (SteinerInstance.mem_hyperedges.mp hK).1)
    (fun K _ => inst.fullCompCost_nonneg K)
    (inst.exists_feasibleP) (exists_feasibleD inst)

/-- Full hypergraphic LP equivalence (`main.tex:285-293`): for any Steiner tree instance, all four
hypergraphic LP relaxations `(P)`, `(P')`, `(S)`, and `(D)` have equal optimal value. -/
theorem all_hypergraphic_lps_eq {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) :
    inst.optP = inst.optP' ∧ inst.optP' = inst.optS ∧ inst.optS = inst.optD := by
  have h1 : inst.optP' = inst.optP := optP'_eq_optP inst
  have h2 : inst.optP' = inst.optS := SteinerInstance.optP'_eq_optS inst
  have h3 : inst.optP = inst.optD := optP_eq_optD inst
  exact ⟨h1.symm, h2, h2.symm.trans (h1.trans h3)⟩

/-- Full five-LP equivalence on quasibipartite instances (`main.tex:295-297`, `theorem:lifting`,
`theorem:franky`, `theorem:p-pu`, `theorem:spe`): `(B)`, `(D)`, `(P)`, `(P')`, and `(S)` all
have equal optimal value. -/
theorem all_lps_eq_of_quasibipartite {V : Type*} [Fintype V] [DecidableEq V]
    (inst : SteinerInstance V) (hqb : inst.IsQuasibipartite) :
    optB inst = inst.optD ∧ inst.optD = inst.optP ∧ inst.optP = inst.optP' ∧
      inst.optP' = inst.optS := by
  obtain ⟨h1, h2, h3⟩ := all_hypergraphic_lps_eq inst
  exact ⟨optB_eq_optD_of_quasibipartite inst hqb, (optP_eq_optD inst).symm, h1, h2⟩

end DirectedEquivalence

end Papers.arxiv_0910_0281
