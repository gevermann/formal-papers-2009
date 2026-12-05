module

public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Martingale.Basic

/-!
# Multi-Index Box Maximal Inequalities and Degenerate Convergence Criterion

Two-dimensional Lévy maximal inequality, $d$-dimensional Cairoli–Doob $L^2$ box maximal
inequality on `Papers.«arxiv-0904.0538».BoxIndex`, and the degenerate convergence criterion for
triangular arrays (`arXiv:0904.0538`, Sections 1, 3, and 4).

## Main declarations

* `Papers.«arxiv-0904.0538».measureReal_maxBoxPartialSum_gt_le_four_mul`,
  `Papers.«arxiv-0904.0538».BoxIndex`,
  `Papers.«arxiv-0904.0538».integral_maxBoxPartialSum_sq_le`.
* `Papers.«arxiv-0904.0538».truncZ`, `Papers.«arxiv-0904.0538».truncZ_def`,
  `Papers.«arxiv-0904.0538».truncZ_apply`,
  `Papers.«arxiv-0904.0538».tendsto_prob_sum_sub_trunc_mean_zero`.

## Source correspondence

* Section 1 (`\label{thmzwei}`), Section 3 (`\label{thmprob}`, degenerate convergence criterion),
  and Section 4 (`\label{thmc}`, two-dimensional Lévy inequalities) of `arXiv:0904.0538`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Two-Dimensional Lévy and $d$-Dimensional Doob $L^2$ Box Maximal Inequalities -/

section BoxMaximalInequalities

private lemma iIndepFun_curry_finite {α β Ω γ : Type*} [Finite β]
    [MeasurableSpace Ω] [MeasurableSpace γ] {P : Measure Ω} {Y : α × β → Ω → γ}
    (hY : ∀ p, Measurable (Y p)) (hind : iIndepFun Y P) :
    iIndepFun (fun a ω (b : β) ↦ Y (a, b) ω) P := by
  cases nonempty_fintype β
  let F : α → Ω → (β → γ) := fun a ω b ↦ Y (a, b) ω
  have hF_meas : ∀ a : α, Measurable (F a) := fun a ↦ measurable_pi_iff.mpr fun b ↦ hY (a, b)
  let π : α → Set (Set Ω) := fun a ↦
    {E | ∃ t : β → Set γ, (∀ b, MeasurableSet (t b)) ∧ E = F a ⁻¹' univ.pi t}
  have hπ_pi : ∀ a, IsPiSystem (π a) := by
    intro a E₁ ⟨t₁, ht₁, hE₁⟩ E₂ ⟨t₂, ht₂, hE₂⟩ _
    refine ⟨fun b ↦ t₁ b ∩ t₂ b, fun b ↦ (ht₁ b).inter (ht₂ b), ?_⟩
    subst hE₁ hE₂; ext ω; simp [Set.mem_pi, forall_and]
  have hπ_gen :
      ∀ a, MeasurableSpace.comap (F a) inferInstance = MeasurableSpace.generateFrom (π a) := by
    intro a
    rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
    congr 1; ext E
    simp only [π, Set.mem_image, mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨t, ht, hpt⟩, hE⟩ ↦ ⟨t, fun b ↦ ht b (mem_univ b), by rw [← hE, ← hpt]⟩,
      fun ⟨t, ht, hE⟩ ↦ ⟨univ.pi t, ⟨t, fun b _ ↦ ht b, rfl⟩, hE.symm⟩⟩
  have hπ_ind : iIndepSets π P := by
    classical
    rw [iIndepSets_iff]
    intro S f hf
    choose t ht hf_eq using fun a : S ↦ hf a.1 a.2
    have hinter : (⋂ a ∈ S, f a) =
        ⋂ p ∈ S ×ˢ (Finset.univ : Finset β),
          Y p ⁻¹' (if hp : p.1 ∈ S then t ⟨p.1, hp⟩ p.2 else univ) := by
      ext ω
      simp only [mem_iInter, Finset.mem_product, Finset.mem_univ, and_true, Prod.forall]
      exact ⟨fun h a b ha ↦ by
          have ha' := h a ha; rw [hf_eq ⟨a, ha⟩] at ha'; simpa [F, ha] using ha' b (mem_univ b),
        fun h a ha ↦ by rw [hf_eq ⟨a, ha⟩]; intro b _; simpa [F, ha] using h a b ha⟩
    rw [hinter, hind.measure_inter_preimage_eq_mul _ (fun p hp ↦ by
      have hp1 : p.1 ∈ S := (Finset.mem_product.mp hp).1
      simp [hp1, ht ⟨p.1, hp1⟩ p.2]), Finset.prod_product]
    refine Finset.prod_congr rfl fun a ha ↦ ?_
    rw [hf_eq ⟨a, ha⟩]
    have hpre_a : F a ⁻¹' univ.pi (t ⟨a, ha⟩) = ⋂ b : β, Y (a, b) ⁻¹' t ⟨a, ha⟩ b := by
      ext ω; simp [F]
    rw [hpre_a, (hind.precomp (Prod.mk_right_injective a)).meas_iInter
      fun b ↦ ⟨t ⟨a, ha⟩ b, ht ⟨a, ha⟩ b, rfl⟩]
    exact Finset.prod_congr rfl fun b _ ↦ by simp [ha]
  exact iIndepSets.iIndep (fun a ↦ (hF_meas a).comap_le) π hπ_pi hπ_gen hπ_ind

private lemma map_pi_neg_eq_self {β Ω : Type*} [Finite β] [MeasurableSpace Ω] {P : Measure Ω}
    {g : β → Ω → ℝ} (hg : ∀ b, Measurable (g b)) (hind : iIndepFun g P)
    (hsymm : ∀ b, P.map (g b) = P.map (-g b)) :
    P.map (fun ω b ↦ g b ω) = P.map (fun ω b ↦ -g b ω) := by
  cases nonempty_fintype β
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hind_neg : iIndepFun (fun b ↦ -g b) P :=
    hind.comp (fun _ ↦ Neg.neg) fun _ ↦ measurable_neg
  change P.map (fun ω b ↦ g b ω) = P.map (fun ω b ↦ (-g b) ω)
  rw [hind.map_fun_eq_pi_map (fun b ↦ (hg b).aemeasurable),
    hind_neg.map_fun_eq_pi_map (fun b ↦ (hg b).neg.aemeasurable)]
  congr 1; funext b; exact hsymm b

private lemma finset_sup'_abs_nonneg {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    0 ≤ s.sup' hs fun a ↦ |f a| := by
  obtain ⟨a, ha⟩ := hs
  exact (abs_nonneg (f a)).trans (Finset.le_sup' (fun b ↦ |f b|) ha)

private lemma pi_norm_eq_univ_sup' {α : Type*} [Fintype α] [Nonempty α] (v : α → ℝ) :
    ‖v‖ = (Finset.univ : Finset α).sup' Finset.univ_nonempty fun a ↦ |v a| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (finset_sup'_abs_nonneg _ _ v)]
    exact fun a ↦ (Real.norm_eq_abs (v a)).le.trans
      (Finset.le_sup' (fun b ↦ |v b|) (Finset.mem_univ a))
  · exact Finset.sup'_le _ _ fun a _ ↦ (Real.norm_eq_abs (v a)).symm.le.trans (norm_le_pi_norm v a)

/-- **Two-dimensional Lévy maximal inequality**: for mutually independent symmetrically distributed
random variables `X : Fin (m + 1) → Fin (n + 1) → Ω → ℝ`, the strict tail probability of the
maximum rectangular partial sum is at most `4` times that of the full box sum. -/
theorem measureReal_maxBoxPartialSum_gt_le_four_mul
    {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin (m + 1) → Fin (n + 1) → Ω → ℝ}
    (hX : ∀ k l, AEMeasurable (X k l) P)
    (hind : iIndepFun (Function.uncurry X) P)
    (hsymm : ∀ k l, P.map (X k l) = P.map (-X k l)) (t : ℝ) :
    P.real {ω | t < (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
        Finset.univ_nonempty fun μν ↦
          |∑ k : Fin (m + 1) with k.1 ≤ μν.1.1, ∑ l : Fin (n + 1) with l.1 ≤ μν.2.1, X k l ω|} ≤
      4 * P.real {ω | t < |∑ k : Fin (m + 1), ∑ l : Fin (n + 1), X k l ω|} := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · have hlhs : {ω : Ω | t < (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
        Finset.univ_nonempty fun μν ↦
          |∑ k : Fin (m + 1) with k.1 ≤ μν.1.1, ∑ l : Fin (n + 1) with l.1 ≤ μν.2.1, X k l ω|} =
        univ := eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (finset_sup'_abs_nonneg _ _ _)
    have hrhs : {ω : Ω | t < |∑ k : Fin (m + 1), ∑ l : Fin (n + 1), X k l ω|} = univ :=
      eq_univ_of_forall fun ω ↦ lt_of_lt_of_le ht (abs_nonneg _)
    rw [hlhs, hrhs, probReal_univ]; norm_num
  push Not at ht
  let X' : Fin (m + 1) → Fin (n + 1) → Ω → ℝ := fun k l ↦ (hX k l).mk (X k l)
  have hX'_meas : ∀ k l, Measurable (X' k l) := fun k l ↦ (hX k l).measurable_mk
  have hX'_ae : ∀ k l, X' k l =ᵐ[P] X k l := fun k l ↦ (hX k l).ae_eq_mk.symm
  have hall : ∀ᵐ ω ∂P, ∀ k l, X' k l ω = X k l ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun l ↦ hX'_ae k l
  have hind' : iIndepFun (Function.uncurry X') P := hind.congr fun ⟨k, l⟩ ↦ (hX k l).ae_eq_mk
  have hsymm' : ∀ k l, P.map (X' k l) = P.map (-X' k l) := fun k l ↦ by
    rw [Measure.map_congr (hX'_ae k l), hsymm k l, Measure.map_congr (hX'_ae k l).neg.symm]
  let L : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
    fun u ν ↦ ∑ l : Fin (n + 1) with l.1 ≤ ν.1, u l
  have hL_meas : Measurable L := measurable_pi_iff.mpr fun ν ↦
    Finset.measurable_sum _ fun l _ ↦ measurable_pi_apply l
  let V : Fin (m + 1) → Ω → (Fin (n + 1) → ℝ) := fun k ω ↦ L (fun l ↦ X' k l ω)
  have hV_meas : ∀ k, Measurable (V k) :=
    fun k ↦ hL_meas.comp (measurable_pi_iff.mpr fun l ↦ hX'_meas k l)
  have hV_indep : iIndepFun V P :=
    (iIndepFun_curry_finite (fun ⟨k, l⟩ ↦ hX'_meas k l) hind').comp (fun _ ↦ L) fun _ ↦ hL_meas
  have hV_symm : ∀ k, P.map (V k) = P.map (-V k) := fun k ↦ by
    have hrow := map_pi_neg_eq_self (hX'_meas k)
      (hind'.precomp (Prod.mk_right_injective k)) (hsymm' k)
    have hnegL : (-V k) = L ∘ fun ω b ↦ -X' k b ω := by
      ext ω ν; simp [V, L, Finset.sum_neg_distrib]
    refine (Measure.map_map hL_meas (measurable_pi_iff.mpr (hX'_meas k))).symm.trans ?_
    rw [hrow, hnegL]
    exact Measure.map_map hL_meas (measurable_pi_iff.mpr fun b ↦ (hX'_meas k b).neg)
  let C : Fin (n + 1) → Ω → ℝ := fun l ω ↦ ∑ k : Fin (m + 1), X' k l ω
  have hC_meas : ∀ l, Measurable (C l) := fun l ↦ Finset.measurable_sum _ fun k _ ↦ hX'_meas k l
  have hind_swap : iIndepFun (fun p : Fin (n + 1) × Fin (m + 1) ↦ X' p.2 p.1) P :=
    hind'.precomp (Equiv.prodComm _ _).injective
  have hC_indep : iIndepFun C P :=
    (iIndepFun_curry_finite (fun ⟨l, k⟩ ↦ hX'_meas k l) hind_swap).comp
      (fun _ (u : Fin (m + 1) → ℝ) ↦ ∑ k : Fin (m + 1), u k)
      fun _ ↦ Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
  have hC_symm : ∀ l, P.map (C l) = P.map (-C l) := fun l ↦ by
    have hcol := map_pi_neg_eq_self (fun k ↦ hX'_meas k l)
      (hind_swap.precomp (Prod.mk_right_injective l)) (fun k ↦ hsymm' k l)
    let S_sum : (Fin (m + 1) → ℝ) → ℝ := fun u ↦ ∑ k : Fin (m + 1), u k
    have hS_meas : Measurable S_sum := Finset.measurable_sum _ fun k _ ↦ measurable_pi_apply k
    have hnegS : (-C l) = S_sum ∘ fun ω b ↦ -X' b l ω := by
      ext ω; simp [C, S_sum, Finset.sum_neg_distrib]
    refine (Measure.map_map hS_meas (measurable_pi_iff.mpr fun b ↦ hX'_meas b l)).symm.trans ?_
    rw [hcol, hnegS]
    exact Measure.map_map hS_meas (measurable_pi_iff.mpr fun b ↦ (hX'_meas b l).neg)
  have hstep1 := measureReal_maxPartialNorm_gt_le_two_mul
    (fun k ↦ (hV_meas k).aemeasurable) hV_indep hV_symm t
  have hstep2 := measureReal_maxPartialNorm_gt_le_two_mul
    (fun l ↦ (hC_meas l).aemeasurable) hC_indep hC_symm t
  have hlhs_le : P.real {ω | t < (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
        Finset.univ_nonempty fun μν ↦
          |∑ k : Fin (m + 1) with k.1 ≤ μν.1.1, ∑ l : Fin (n + 1) with l.1 ≤ μν.2.1, X k l ω|} ≤
      P.real {ω | t < maxPartialNorm V ω} := by
    have hae_set : ({ω | t < (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
        Finset.univ_nonempty fun μν ↦
          |∑ k : Fin (m + 1) with k.1 ≤ μν.1.1, ∑ l : Fin (n + 1) with l.1 ≤ μν.2.1, X k l ω|} :
        Set Ω) =ᵐ[P]
      {ω | t < (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).sup'
        Finset.univ_nonempty fun μν ↦
          |∑ k : Fin (m + 1) with k.1 ≤ μν.1.1, ∑ l : Fin (n + 1) with l.1 ≤ μν.2.1, X' k l ω|} :=
      by filter_upwards [hall] with ω hω; simp only [hω]
    rw [measureReal_congr hae_set]
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Finset.lt_sup'_iff, Finset.mem_univ, true_and,
      lt_maxPartialNorm_iff] at hω ⊢
    obtain ⟨⟨μ, ν⟩, hgt⟩ := hω
    refine ⟨μ.1 + 1, Nat.succ_le_of_lt μ.2, ?_⟩
    rw [pi_norm_eq_univ_sup', Finset.lt_sup'_iff]
    have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 < μ.1 + 1) =
        Finset.univ.filter fun k : Fin (m + 1) ↦ k.1 ≤ μ.1 := by ext k; simp
    exact ⟨ν, Finset.mem_univ ν, by simpa only [Finset.sum_apply, V, L, hfilt] using hgt⟩
  have hmid_le : P.real {ω | t < ‖∑ k : Fin (m + 1), V k ω‖} ≤
      P.real {ω | t < maxPartialNorm C ω} := by
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, pi_norm_eq_univ_sup', Finset.lt_sup'_iff, Finset.mem_univ,
      true_and, lt_maxPartialNorm_iff] at hω ⊢
    obtain ⟨ν, hgt⟩ := hω
    have hfilt : (Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 < ν.1 + 1) =
        Finset.univ.filter fun l : Fin (n + 1) ↦ l.1 ≤ ν.1 := by ext l; simp
    have hsum_comm : (∑ k : Fin (m + 1), V k ω) ν =
        ∑ l : Fin (n + 1) with l.1 < ν.1 + 1, C l ω := by
      simp only [Finset.sum_apply, V, L, C, hfilt]; exact Finset.sum_comm
    exact ⟨ν.1 + 1, Nat.succ_le_of_lt ν.2, by simpa only [Real.norm_eq_abs, hsum_comm] using hgt⟩
  have hrhs_eq : P.real {ω | t < ‖∑ l : Fin (n + 1), C l ω‖} =
      P.real {ω | t < |∑ k : Fin (m + 1), ∑ l : Fin (n + 1), X k l ω|} :=
    measureReal_congr (by filter_upwards [hall] with ω hω
                          simp only [Real.norm_eq_abs, C, hω]; rw [Finset.sum_comm])
  linarith

/-- Finite $d$-dimensional box index type `∀ i : Fin d, Fin (N i + 1)` with coordinatewise product
order `k ≤ n`. -/
abbrev BoxIndex {d : ℕ} (N : Fin d → ℕ) : Type :=
  ∀ i : Fin d, Fin (N i + 1)

private lemma memLp_finsetSum {α Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} {p : ℝ≥0∞} (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, MemLp (f a) p P) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) p P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma stronglyMeasurable_finset_sum {α Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] (s : Finset α) {f : α → Ω → E}
    (hf : ∀ a ∈ s, StronglyMeasurable[m] (f a)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ a ∈ s, f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact stronglyMeasurable_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma martingale_prefixSum_pi_of_iIndepFun {q : ℕ} {α Ω : Type*} [Fintype α]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Fin (q + 1) → Ω → (α → ℝ)} (hZ_meas : ∀ s, Measurable (Z s))
    (hZ_indep : iIndepFun Z P) (hZ_int : ∀ s, Integrable (Z s) P)
    (hZ_mean : ∀ s a, ∫ ω, Z s ω a ∂P = 0) :
    ∃ ℱ : Filtration ℕ mΩ,
      Martingale (fun m ω ↦ ∑ s : Fin (q + 1) with s.1 ≤ m, Z s ω) ℱ P := by
  have : IsProbabilityMeasure P := hZ_indep.isProbabilityMeasure
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun m ↦ ⨆ (s : Fin (q + 1)) (_ : s.1 ≤ m), MeasurableSpace.comap (Z s) inferInstance
      mono' := fun m₁ m₂ hm ↦ iSup₂_mono' fun s hs ↦ ⟨s, hs.trans hm, le_rfl⟩
      le' := fun m ↦ iSup₂_le fun s _ ↦ (hZ_meas s).comap_le }
  let M : ℕ → Ω → (α → ℝ) := fun m ω ↦ ∑ s : Fin (q + 1) with s.1 ≤ m, Z s ω
  have hM_adapt : StronglyAdapted ℱ M := fun m ↦
    stronglyMeasurable_finset_sum _ fun s hs ↦
      ((@comap_measurable _ _ _ (Z s)).mono
        (le_iSup₂_of_le s (Finset.mem_filter.mp hs).2 le_rfl) le_rfl).stronglyMeasurable
  have hM_int : ∀ m, Integrable (M m) P :=
    fun m ↦ integrable_finsetSum _ fun s _ ↦ hZ_int s
  refine ⟨ℱ, (StronglyAdapted.martingale_iff_setIntegral_eq hM_adapt hM_int).mpr ?_⟩
  intro m₁ m₂ hm A hA
  have hsub : (Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ m₁) ⊆
      Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ m₂ :=
    fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ s, (Finset.mem_filter.mp hs).2.trans hm⟩
  have hdiff : ∀ ω, M m₂ ω - M m₁ ω =
      ∑ s ∈ (Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ m₂) \
        (Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ m₁), Z s ω :=
    fun ω ↦ (Finset.sum_sdiff_eq_sub hsub).symm
  have hint_sub : ∫ ω in A, M m₂ ω ∂P - ∫ ω in A, M m₁ ω ∂P = 0 := by
    rw [← integral_sub (hM_int m₂).integrableOn (hM_int m₁).integrableOn]
    simp_rw [hdiff]
    rw [integral_finsetSum _ fun s _ ↦ (hZ_int s).integrableOn]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_not : ¬ s.1 ≤ m₁ :=
      fun h ↦ (Finset.mem_sdiff.mp hs).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩)
    have hdisj : Disjoint {j : Fin (q + 1) | j.1 ≤ m₁} ({s} : Set (Fin (q + 1))) :=
      Set.disjoint_singleton_right.mpr hs_not
    have hind_m : Indep (ℱ m₁) (MeasurableSpace.comap (Z s) inferInstance) P := by
      have h := indep_iSup_of_disjoint (fun j ↦ (hZ_meas j).comap_le) hZ_indep hdisj
      rwa [_root_.iSup_singleton] at h
    have hind_ind : (A.indicator fun _ : Ω ↦ (1 : ℝ)) ⟂ᵢ[P] Z s :=
      Indep.indicator_indepFun (1 : ℝ) hA hind_m
    have hA_meas : MeasurableSet A := ℱ.le m₁ A hA
    ext a
    have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) a).integral_comp_comm
      ((hZ_int s).integrableOn (s := A))
    dsimp only [ContinuousLinearMap.proj_apply] at hproj
    rw [Pi.zero_apply, ← hproj, ← integral_indicator hA_meas]
    have hmul_eq : (fun ω ↦ A.indicator (fun ω' ↦ Z s ω' a) ω) =
        fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) ω * Z s ω a := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    have hind_a : (A.indicator fun _ : Ω ↦ (1 : ℝ)) ⟂ᵢ[P] (fun ω ↦ Z s ω a) :=
      hind_ind.comp measurable_id (measurable_pi_apply a)
    rw [hmul_eq, hind_a.integral_fun_mul_eq_mul_integral
      ((integrable_const (1 : ℝ)).indicator hA_meas).aestronglyMeasurable
      ((measurable_pi_apply a).comp (hZ_meas s)).aestronglyMeasurable,
      hZ_mean s a, mul_zero]
  exact (sub_eq_zero.mp hint_sub).symm

private def boxCons {d : ℕ} {N : Fin (d + 1) → ℕ}
    (r : Fin (N 0 + 1)) (k' : BoxIndex fun i : Fin d ↦ N i.succ) : BoxIndex N :=
  @Fin.cases d (fun i ↦ Fin (N i + 1)) r k'

private def boxConsEquiv {d : ℕ} (N : Fin (d + 1) → ℕ) :
    Fin (N 0 + 1) × BoxIndex (fun i : Fin d ↦ N i.succ) ≃ BoxIndex N where
  toFun p := boxCons p.1 p.2
  invFun k := (k 0, fun j ↦ k j.succ)
  left_inv := fun ⟨r, k'⟩ ↦ Prod.ext
    (@Fin.cases_zero d (fun i ↦ Fin (N i + 1)) r k')
    (funext fun j ↦ @Fin.cases_succ d (fun i ↦ Fin (N i + 1)) r k' j)
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

private lemma boxIndex_sum_le_boxCons {d : ℕ} {N : Fin (d + 1) → ℕ}
    (g : BoxIndex N → ℝ) (r : Fin (N 0 + 1)) (n' : BoxIndex fun i : Fin d ↦ N i.succ) :
    (∑ k : BoxIndex N with k ≤ boxCons r n', g k) =
      ∑ s : Fin (N 0 + 1) with s.1 ≤ r.1,
        ∑ k' : BoxIndex (fun i : Fin d ↦ N i.succ) with k' ≤ n', g (boxCons s k') := by
  let e := boxConsEquiv N
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun k _ ↦ e.symm k) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩)
    (fun k _ ↦ (congrArg g (e.apply_symm_apply k)).symm)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hk ⊢
    refine ⟨?_, fun j ↦ ?_⟩
    · have h0 : k 0 ≤ boxCons r n' 0 := hk 0
      rwa [boxCons, Fin.cases_zero] at h0
    · have hj : k j.succ ≤ boxCons r n' j.succ := hk j.succ
      rwa [boxCons, Fin.cases_succ] at hj
  · rcases p with ⟨s, k'⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · change boxCons s k' 0 ≤ boxCons r n' 0
      rw [boxCons, boxCons, Fin.cases_zero, Fin.cases_zero]; exact hp.1
    · change boxCons s k' j.succ ≤ boxCons r n' j.succ
      rw [boxCons, boxCons, Fin.cases_succ, Fin.cases_succ]; exact hp.2 j

/-- **$d$-dimensional Cairoli–Doob $L^2$ maximal inequality**: for mutually independent centered
square-integrable random variables `X : BoxIndex N → Ω → ℝ` on a finite $d$-dimensional box, the
second moment of the maximum absolute rectangular partial sum is bounded by `4 ^ d` times the sum
of second moments of the summands. -/
theorem integral_maxBoxPartialSum_sq_le
    {d : ℕ} {N : Fin d → ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : BoxIndex N → Ω → ℝ}
    (hind : iIndepFun X P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hLp : ∀ k, MemLp (X k) 2 P) :
    ∫ ω, ((Finset.univ : Finset (BoxIndex N)).sup' Finset.univ_nonempty fun n ↦
        |∑ k : BoxIndex N with k ≤ n, X k ω|) ^ 2 ∂P ≤
      (4 : ℝ) ^ d * ∑ k : BoxIndex N, ∫ ω, (X k ω) ^ 2 ∂P := by
  induction d with
  | zero =>
    let k₀ : BoxIndex N := 0
    have huniv : (Finset.univ : Finset (BoxIndex N)) = {k₀} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim k k₀
    have hfilt : ∀ n : BoxIndex N,
        (Finset.univ.filter fun k : BoxIndex N ↦ k ≤ n) = {k₀} := fun n ↦ by
      rw [huniv]; ext k; simp [Subsingleton.elim k k₀, Subsingleton.elim n k₀]
    rw [pow_zero, one_mul]
    simp_rw [hfilt, Finset.sum_singleton]
    simp only [huniv, Finset.sup'_singleton, Finset.sum_singleton, sq_abs, le_rfl]
  | succ d ih =>
    have : IsProbabilityMeasure P := hind.isProbabilityMeasure
    let q : ℕ := N 0
    let N' : Fin d → ℕ := fun i ↦ N i.succ
    let X' : BoxIndex N → Ω → ℝ := fun k ↦ (hLp k).aemeasurable.mk (X k)
    have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hLp k).aemeasurable.measurable_mk
    have hX'_ae : ∀ k, X' k =ᵐ[P] X k := fun k ↦ (hLp k).aemeasurable.ae_eq_mk.symm
    have hall : ∀ᵐ ω ∂P, ∀ k, X' k ω = X k ω := ae_all_iff.mpr hX'_ae
    have hind' : iIndepFun X' P := hind.congr fun k ↦ (hLp k).aemeasurable.ae_eq_mk
    have hLp' : ∀ k, MemLp (X' k) 2 P := fun k ↦ (hLp k).ae_eq (hX'_ae k).symm
    have hmean' : ∀ k, ∫ ω, X' k ω ∂P = 0 := fun k ↦ by
      rw [integral_congr_ae (hX'_ae k), hmean k]
    let consIdx : Fin (q + 1) × BoxIndex N' ≃ BoxIndex N := boxConsEquiv N
    have hind_prod : iIndepFun (fun p : Fin (q + 1) × BoxIndex N' ↦ X' (consIdx p)) P :=
      hind'.precomp consIdx.injective
    let E := BoxIndex N' → ℝ
    let L_box : E → E := fun u n' ↦ ∑ k' : BoxIndex N' with k' ≤ n', u k'
    have hL_meas : Measurable L_box := measurable_pi_iff.mpr fun n' ↦
      Finset.measurable_sum _ fun k' _ ↦ measurable_pi_apply k'
    let Z : Fin (q + 1) → Ω → E := fun s ω ↦ L_box (fun k' ↦ X' (consIdx (s, k')) ω)
    have hZ_meas : ∀ s, Measurable (Z s) :=
      fun s ↦ hL_meas.comp (measurable_pi_iff.mpr fun k' ↦ hX'_meas (consIdx (s, k')))
    have hZ_indep : iIndepFun Z P :=
      (iIndepFun_curry_finite (fun ⟨s, k'⟩ ↦ hX'_meas (consIdx (s, k'))) hind_prod).comp
        (fun _ ↦ L_box) fun _ ↦ hL_meas
    have hZ_Lp : ∀ s, MemLp (Z s) 2 P := fun s ↦ by
      have hdom : MemLp (fun ω ↦ ∑ k' : BoxIndex N', |X' (consIdx (s, k')) ω|) 2 P :=
        memLp_finsetSum _ fun k' _ ↦ (hLp' (consIdx (s, k'))).abs
      refine hdom.mono' (hZ_meas s).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [pi_norm_eq_univ_sup', Finset.sup'_le_iff]
      intro n' _
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k' ↦ abs_nonneg _)
    have hZ_int : ∀ s, Integrable (Z s) P := fun s ↦ (hZ_Lp s).integrable one_le_two
    have hZ_mean : ∀ s n', ∫ ω, Z s ω n' ∂P = 0 := fun s n' ↦ by
      simp only [Z, L_box]
      rw [integral_finsetSum _ fun k' _ ↦ (hLp' (consIdx (s, k'))).integrable one_le_two]
      exact Finset.sum_eq_zero fun k' _ ↦ hmean' (consIdx (s, k'))
    obtain ⟨ℱ, hM_mart⟩ := martingale_prefixSum_pi_of_iIndepFun hZ_meas hZ_indep hZ_int hZ_mean
    let M : ℕ → Ω → E := fun m ω ↦ ∑ s : Fin (q + 1) with s.1 ≤ m, Z s ω
    have hMq_Lp : MemLp (M q) (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]; exact memLp_finsetSum _ fun s _ ↦ hZ_Lp s
    have hdoob := hM_mart.integral_rpow_partialSups_norm_le (by norm_num : (1 : ℝ) < 2) hMq_Lp
    rw [show ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 by norm_num] at hdoob
    have hlhs_eq : ∫ ω, ((Finset.univ : Finset (BoxIndex N)).sup' Finset.univ_nonempty fun n ↦
          |∑ k : BoxIndex N with k ≤ n, X k ω|) ^ 2 ∂P =
        ∫ ω, partialSups (fun m ω' ↦ ‖M m ω'‖) q ω ^ (2 : ℝ) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hall] with ω hω
      rw [Real.rpow_two]; congr 1
      rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro n _
        have hn0_mem : (n 0).1 ∈ Finset.range (q + 1) := Finset.mem_range.mpr (n 0).isLt
        refine le_trans ?_ (Finset.le_sup' (f := fun m ↦ ‖M m ω‖) hn0_mem)
        rw [pi_norm_eq_univ_sup']
        let n_tail : BoxIndex N' := fun j ↦ n j.succ
        refine le_trans ?_ (Finset.le_sup' (f := fun n' ↦ |M (n 0).1 ω n'|)
          (Finset.mem_univ n_tail))
        have hn_eq : boxCons (n 0) n_tail = n := consIdx.apply_symm_apply n
        have hbox : (∑ k : BoxIndex N with k ≤ n, X k ω) = M (n 0).1 ω n_tail := by
          simp_rw [← hω]
          conv_lhs => rw [← hn_eq]
          rw [boxIndex_sum_le_boxCons (fun k ↦ X' k ω) (n 0) n_tail]
          simp only [M, Z, L_box]
          rw [Finset.sum_apply]
          rfl
        rw [hbox]
      · rw [Finset.sup'_le_iff]
        intro m _
        let r : Fin (q + 1) := ⟨min m q, Nat.lt_succ_of_le (Nat.min_le_right m q)⟩
        have hfilt_r : (Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ m) =
            Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ r.1 := by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r]
          exact ⟨fun h ↦ le_min h (Nat.lt_succ_iff.mp s.2), fun h ↦ h.trans (Nat.min_le_left m q)⟩
        rw [pi_norm_eq_univ_sup', Finset.sup'_le_iff]
        intro n' _
        have hMr : M m ω n' = ∑ k : BoxIndex N with k ≤ consIdx (r, n'), X k ω := by
          simp_rw [← hω]
          simp only [M, hfilt_r, Z, L_box]
          rw [Finset.sum_apply]
          exact (boxIndex_sum_le_boxCons (fun k ↦ X' k ω) r n').symm
        rw [hMr]
        exact Finset.le_sup'
          (f := fun n : BoxIndex N ↦ |∑ k : BoxIndex N with k ≤ n, X k ω|)
          (Finset.mem_univ (consIdx (r, n')))
    let Y : BoxIndex N' → Ω → ℝ := fun k' ω ↦ ∑ s : Fin (q + 1), X' (consIdx (s, k')) ω
    have hind_swap : iIndepFun (fun p : BoxIndex N' × Fin (q + 1) ↦ X' (consIdx (p.2, p.1))) P :=
      hind_prod.precomp (Equiv.prodComm _ _).injective
    have hY_indep : iIndepFun Y P :=
      (iIndepFun_curry_finite (fun ⟨k', s⟩ ↦ hX'_meas (consIdx (s, k'))) hind_swap).comp
        (fun _ (u : Fin (q + 1) → ℝ) ↦ ∑ s : Fin (q + 1), u s)
        fun _ ↦ Finset.measurable_sum _ fun s _ ↦ measurable_pi_apply s
    have hY_mean : ∀ k', ∫ ω, Y k' ω ∂P = 0 := fun k' ↦ by
      rw [integral_finsetSum _ fun s _ ↦ (hLp' (consIdx (s, k'))).integrable one_le_two]
      exact Finset.sum_eq_zero fun s _ ↦ hmean' (consIdx (s, k'))
    have hY_Lp : ∀ k', MemLp (Y k') 2 P :=
      fun k' ↦ memLp_finsetSum _ fun s _ ↦ hLp' (consIdx (s, k'))
    have hMq_norm_eq : ∀ ω, ‖M q ω‖ ^ (2 : ℝ) =
        ((Finset.univ : Finset (BoxIndex N')).sup' Finset.univ_nonempty fun n' ↦
          |∑ k' : BoxIndex N' with k' ≤ n', Y k' ω|) ^ 2 := by
      intro ω
      rw [Real.rpow_two, pi_norm_eq_univ_sup']
      congr 1
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun n' _ ↦ ?_
      have hfilt_all : (Finset.univ.filter fun s : Fin (q + 1) ↦ s.1 ≤ q) = Finset.univ :=
        Finset.filter_true_of_mem fun s _ ↦ Nat.lt_succ_iff.mp s.2
      simp only [M, hfilt_all, Z, L_box, Y]
      rw [Finset.sum_apply, Finset.sum_comm]
    have hvar_Y : ∀ k' : BoxIndex N',
        ∫ ω, (Y k' ω) ^ 2 ∂P = ∑ s : Fin (q + 1), ∫ ω, (X (consIdx (s, k')) ω) ^ 2 ∂P := by
      intro k'
      have hslice_ind : iIndepFun (fun s : Fin (q + 1) ↦ X' (consIdx (s, k'))) P :=
        hind_swap.precomp (Prod.mk_right_injective k')
      have hY_sum : Y k' = ∑ s ∈ (Finset.univ : Finset (Fin (q + 1))),
          fun ω ↦ X' (consIdx (s, k')) ω := by ext ω; simp [Y]
      have h1 : variance (Y k') P = ∫ ω, (Y k' ω) ^ 2 ∂P :=
        variance_of_integral_eq_zero (hY_Lp k').aemeasurable (hY_mean k')
      rw [← h1, hY_sum, IndepFun.variance_sum (fun s _ ↦ hLp' (consIdx (s, k')))
        (fun s₁ _ s₂ _ hne ↦ hslice_ind.indepFun hne)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [variance_of_integral_eq_zero (hLp' (consIdx (s, k'))).aemeasurable
        (hmean' (consIdx (s, k')))]
      exact integral_congr_ae ((hX'_ae (consIdx (s, k'))).pow_const 2)
    have hsum_reindex : (∑ k' : BoxIndex N', ∑ s : Fin (q + 1),
          ∫ ω, (X (consIdx (s, k')) ω) ^ 2 ∂P) =
        ∑ k : BoxIndex N, ∫ ω, (X k ω) ^ 2 ∂P := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv consIdx _ _ fun _ ↦ rfl
    calc ∫ ω, ((Finset.univ : Finset (BoxIndex N)).sup' Finset.univ_nonempty fun n ↦
          |∑ k : BoxIndex N with k ≤ n, X k ω|) ^ 2 ∂P
        = ∫ ω, partialSups (fun m ω' ↦ ‖M m ω'‖) q ω ^ (2 : ℝ) ∂P := hlhs_eq
      _ ≤ 4 * ∫ ω, ‖M q ω‖ ^ (2 : ℝ) ∂P := hdoob
      _ = 4 * ∫ ω, ((Finset.univ : Finset (BoxIndex N')).sup' Finset.univ_nonempty fun n' ↦
          |∑ k' : BoxIndex N' with k' ≤ n', Y k' ω|) ^ 2 ∂P := by simp_rw [hMq_norm_eq]
      _ ≤ 4 * ((4 : ℝ) ^ d * ∑ k' : BoxIndex N', ∫ ω, (Y k' ω) ^ 2 ∂P) :=
            mul_le_mul_of_nonneg_left (ih hY_indep hY_mean hY_Lp) (by norm_num)
      _ = (4 : ℝ) ^ (d + 1) * ∑ k : BoxIndex N, ∫ ω, (X k ω) ^ 2 ∂P := by
            simp_rw [hvar_Y]; rw [hsum_reindex, pow_succ']; ring

end BoxMaximalInequalities

/-! ### Degenerate Convergence Criterion for Independent Triangular Arrays -/

section DegenerateConvergence

/-- Unit-threshold truncation `if |Z i j ω| ≤ 1 then Z i j ω else 0` of a triangular array
`Z : (i : ι) → Fin (N i) → Ω → ℝ`. -/
noncomputable def truncZ {ι Ω : Type*} {N : ι → ℕ} (Z : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ι) (j : Fin (N i)) (ω : Ω) : ℝ :=
  if |Z i j ω| ≤ 1 then Z i j ω else 0

/-- Unfolding definition of `Papers.«arxiv-0904.0538».truncZ`. -/
theorem truncZ_def {ι Ω : Type*} {N : ι → ℕ} (Z : ∀ i, Fin (N i) → Ω → ℝ) :
    truncZ Z = fun i j ω ↦ if |Z i j ω| ≤ 1 then Z i j ω else 0 := by rfl

@[simp, grind =]
theorem truncZ_apply {ι Ω : Type*} {N : ι → ℕ} (Z : ∀ i, Fin (N i) → Ω → ℝ)
    (i : ι) (j : Fin (N i)) (ω : Ω) :
    truncZ Z i j ω = if |Z i j ω| ≤ 1 then Z i j ω else 0 := by rfl

/-- **Elementary degenerate convergence criterion**: for a triangular array of row-wise mutually
independent random variables `Z : (i : ι) → Fin (N i) → Ω → ℝ` along a filter `l`, if both the
unit-exceedance probability sums `∑ j, P.real {1 < |Z i j|}` and the unit-truncated variance sums
`∑ j, ∫ (truncZ Z i j - ∫ truncZ Z i j) ^ 2 ∂P` tend to `0` along `l`, then the centered sums
`∑ j, Z i j - ∑ j, ∫ truncZ Z i j ∂P` converge to `0` in probability along `l`. -/
theorem tendsto_prob_sum_sub_trunc_mean_zero
    {ι Ω : Type*} {N : ι → ℕ} {l : Filter ι} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ∀ i, Fin (N i) → Ω → ℝ}
    (hZ : ∀ i j, AEMeasurable (Z i j) P)
    (hind : ∀ i, iIndepFun (Z i) P)
    (htail : Tendsto (fun i ↦ ∑ j : Fin (N i), P.real {ω | 1 < |Z i j ω|}) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∑ j : Fin (N i),
        ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P.real {ω | ε < |∑ j : Fin (N i), Z i j ω -
        ∑ j : Fin (N i), ∫ ω', truncZ Z i j ω' ∂P|}) l (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with h_empty | hne
  · intro _ _; rw [Subsingleton.elim l ⊥]; exact tendsto_bot
  obtain ⟨i₀⟩ := hne
  have : IsProbabilityMeasure P := (hind i₀).isProbabilityMeasure
  intro ε hε
  let g : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator id
  have hg_meas : Measurable g := measurable_id.indicator measurableSet_Icc
  have htrunc_eq : ∀ (i : ι) (j : Fin (N i)), truncZ Z i j = g ∘ Z i j := by
    intro i j; ext ω
    by_cases h : -1 ≤ Z i j ω ∧ Z i j ω ≤ 1 <;> simp [truncZ, g, abs_le, Set.indicator, h]
  have hub_lim : Tendsto (fun i ↦ (∑ j : Fin (N i), P.real {ω | 1 < |Z i j ω|}) +
      (∑ j : Fin (N i), ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P) / ε ^ 2)
      l (𝓝 0) := by
    simpa only [zero_div, add_zero] using htail.add (hvar.div_const (ε ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_lim
    (fun _ ↦ measureReal_nonneg) fun i ↦ ?_
  have hY_indep : iIndepFun (truncZ Z i) P := by
    rw [show truncZ Z i = fun j ↦ g ∘ Z i j from funext (htrunc_eq i)]
    exact (hind i).comp (fun _ ↦ g) fun _ ↦ hg_meas
  have hY_Lp : ∀ j : Fin (N i), MemLp (truncZ Z i j) 2 P := by
    intro j
    have haesm : AEStronglyMeasurable (truncZ Z i j) P := by
      rw [htrunc_eq i j]
      exact (hg_meas.comp_aemeasurable (hZ i j)).aestronglyMeasurable
    refine MemLp.of_bound haesm 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, truncZ_apply]
    split_ifs with hle
    · exact hle
    · norm_num
  let S_trunc : Ω → ℝ := ∑ j ∈ (Finset.univ : Finset (Fin (N i))), truncZ Z i j
  have hS_Lp : MemLp S_trunc 2 P := by
    have h := memLp_finsetSum (Finset.univ : Finset (Fin (N i))) fun j _ ↦ hY_Lp j
    exact h.ae_eq (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm)
  have hS_mean : ∫ ω, S_trunc ω ∂P = ∑ j : Fin (N i), ∫ ω', truncZ Z i j ω' ∂P := by
    dsimp only [S_trunc]
    simp_rw [Finset.sum_apply]
    exact integral_finsetSum _ fun j _ ↦ (hY_Lp j).integrable one_le_two
  have hS_var : variance S_trunc P =
      ∑ j : Fin (N i), ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P := by
    rw [IndepFun.variance_sum (fun j _ ↦ hY_Lp j)
      (fun j₁ _ j₂ _ hne ↦ hY_indep.indepFun hne)]
    exact Finset.sum_congr rfl fun j _ ↦ variance_eq_integral (hY_Lp j).aemeasurable
  have hcover : {ω : Ω | ε < |∑ j : Fin (N i), Z i j ω -
        ∑ j : Fin (N i), ∫ ω', truncZ Z i j ω' ∂P|} ⊆
      (⋃ j ∈ (Finset.univ : Finset (Fin (N i))), {ω : Ω | 1 < |Z i j ω|}) ∪
        {ω : Ω | ε ≤ |S_trunc ω - ∫ ω', S_trunc ω' ∂P|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    by_cases hex : ∃ j : Fin (N i), 1 < |Z i j ω|
    · obtain ⟨j, hj⟩ := hex
      exact Or.inl (mem_biUnion (Finset.mem_univ j) hj)
    · push Not at hex
      refine Or.inr ?_
      change ε ≤ |S_trunc ω - ∫ ω', S_trunc ω' ∂P|
      rw [hS_mean]
      dsimp only [S_trunc]
      have hsum_eq : (∑ j : Fin (N i), truncZ Z i j ω) = ∑ j : Fin (N i), Z i j ω :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [truncZ_apply, ite_eq_left_iff.mpr fun h ↦ (h (hex j)).elim]
      rw [Finset.sum_apply, hsum_eq]
      exact hω.le
  have hcheb_enn := meas_ge_le_variance_div_sq hS_Lp hε
  have hcheb_real : P.real {ω | ε ≤ |S_trunc ω - ∫ ω', S_trunc ω' ∂P|} ≤
      (∑ j : Fin (N i), ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P) / ε ^ 2 := by
    rw [← hS_var, measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn).trans
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))).le
  calc P.real {ω | ε < |∑ j : Fin (N i), Z i j ω -
        ∑ j : Fin (N i), ∫ ω', truncZ Z i j ω' ∂P|}
      ≤ P.real ((⋃ j ∈ (Finset.univ : Finset (Fin (N i))), {ω : Ω | 1 < |Z i j ω|}) ∪
          {ω : Ω | ε ≤ |S_trunc ω - ∫ ω', S_trunc ω' ∂P|}) := measureReal_mono hcover
    _ ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin (N i))), {ω : Ω | 1 < |Z i j ω|}) +
          P.real {ω : Ω | ε ≤ |S_trunc ω - ∫ ω', S_trunc ω' ∂P|} := measureReal_union_le _ _
    _ ≤ (∑ j : Fin (N i), P.real {ω | 1 < |Z i j ω|}) +
          (∑ j : Fin (N i), ∫ ω, (truncZ Z i j ω - ∫ ω', truncZ Z i j ω' ∂P) ^ 2 ∂P) / ε ^ 2 :=
        add_le_add (measureReal_biUnion_finset_le _ _) hcheb_real

end DegenerateConvergence

end Papers.arxiv_0904_0538
