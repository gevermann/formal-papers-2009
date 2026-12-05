module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "Balls are Maximizers of
   the Riesz-Type Functionals with Supermodular Integrands", arXiv:0903.2821 (v1),
   https://arxiv.org/abs/0903.2821. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_2821.Defs
public import Papers.arxiv_0903_2821.MainResultPart1

import PaperLib.MeasureTheory.Function.SymmetricRearrangement
import Papers.arxiv_0903_2821.RieszSupermodularRearrangement
import Papers.arxiv_0903_2821.SupermodularDecomposition

/-!
# Main Result (Parts 2 and 3): General Supermodular Integrands

Formalizes Section 3, Parts 2 and 3 (`main.tex`, lines 270–291)
and the Main Result (`main.tex`, lines 59–73) of Hichem Hajaiej,
*"Balls are maximizers of the Riesz-type functionals with supermodular integrands"*
(`arXiv:0903.2821v1`):

For any H-Borel integrand `Ψ : ℝ → ℝ → ℝ` satisfying `(Ψ1)`, `(Ψ2)`, `(Ψ3)(i)`, and `(Ψ3)(ii)`
(without assuming continuity, Luzin's condition `(N)`, or global boundedness), any Riesz kernel `j`
satisfying `(j1)`, any `k₁, l₁, k₂, l₂ > 0`, and any `(f₁, f₂) ∈ C`,
$$J(f_1, f_2) \le J(k_1 \mathbf{1}_{B_1}, k_2 \mathbf{1}_{B_2}),$$
where $B_1$ and $B_2$ are the centered open balls of volumes $\ell_1 / k_1$ and $\ell_2 / k_2$.

## Main declarations

* `Papers.«arxiv-0903.2821».rieszFunctional_le_centeredBalls`: full Main Result covering both
  Part 2 (bounded integrands) and Part 3 (general unbounded H-Borel supermodular integrands)
  satisfying `(Ψ1)`, `(Ψ2)`, `(Ψ3)`.

## Source correspondence

* Section 1, Main Result (`main.tex`, lines 61–73).
* Section 3, Part 2 (`main.tex`, lines 270–287).
* Section 3, Part 3 (`main.tex`, lines 288–291).

## Formalization notes

Because admissible pairs in `C` satisfy `0 ≤ f₁ ≤ k₁` and `0 ≤ f₂ ≤ k₂`, Part 3 is proved by
restricting directly to `[0, k₁] × [0, k₂]` (avoiding the argument clipping
`Ψ^L(s₁, s₂) = Ψ(min(s₁, L), min(s₂, L))`, which does not preserve `(Ψ3)` for `x > L`).
-/

public section

noncomputable section

namespace Papers.arxiv_0903_2821

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

section GeneralSupermodularIntegrands

private lemma measurable_comp_nonneg_of_isBorelOnNonneg {α : Type*} [MeasurableSpace α]
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ) {f g : α → ℝ}
    (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_nn : ∀ x : α, 0 ≤ f x) (hg_nn : ∀ y : α, 0 ≤ g y) :
    Measurable fun p : α × α ↦ Ψ (f p.1) (g p.2) := by
  let pairMap : α × α → (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) :=
    (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)).codRestrict (fun p : α × α ↦ (f p.1, g p.2))
      fun p ↦ ⟨hf_nn p.1, hg_nn p.2⟩
  have hpair_meas : Measurable pairMap :=
    ((hf_m.comp measurable_fst).prodMk (hg_m.comp measurable_snd)).codRestrict _
  exact hborel.comp hpair_meas

private lemma measurable_nonneg_prod_of_isBorelOnNonneg {Ψ : ℝ → ℝ → ℝ}
    (hborel : IsBorelOnNonneg Ψ) :
    Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
  measurable_comp_nonneg_of_isBorelOnNonneg hborel
    (measurable_id.max measurable_const) (measurable_id.max measurable_const)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)

private lemma measurable_nondecreasing_on_nonneg {φ : ℝ → ℝ}
    (hmono : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → φ u₁ ≤ φ u₂) :
    Measurable fun u : ℝ ↦ φ (max u 0) := by
  have hmono_all : Monotone fun u : ℝ ↦ φ (max u 0) := fun a b hab ↦
    hmono (le_max_right a 0) (max_le_max hab le_rfl)
  exact hmono_all.measurable

private lemma measurable_comp_nondecreasing {α : Type*} [MeasurableSpace α]
    {φ : ℝ → ℝ} (hmono : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → φ u₁ ≤ φ u₂)
    {u : α → ℝ} (hu_m : Measurable u) (hu_nn : ∀ x : α, 0 ≤ u x) :
    Measurable fun x : α ↦ φ (u x) := by
  have : (fun x : α ↦ φ (u x)) = fun x : α ↦ φ (max (u x) 0) :=
    funext fun x ↦ by rw [max_eq_left (hu_nn x)]
  rw [this]
  exact (measurable_nondecreasing_on_nonneg hmono).comp hu_m

private lemma measurable_of_monotone_lipschitz {F : ℝ → ℝ → ℝ}
    (hmono : ∀ s : ℝ, Monotone fun u : ℝ ↦ F u s)
    (hlip : ∀ u : ℝ, LipschitzWith 1 fun s : ℝ ↦ F u s) :
    Measurable fun p : ℝ × ℝ ↦ F p.1 p.2 := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hset : (fun p : ℝ × ℝ ↦ F p.1 p.2) ⁻¹' Ioi c =
      ⋃ (q : ℚ) (m : ℕ),
        {u : ℝ | c + (1 / (m + 1 : ℝ)) < F u q} ×ˢ
          Ioo ((q : ℝ) - 1 / (m + 1 : ℝ)) ((q : ℝ) + 1 / (m + 1 : ℝ)) := by
    ext ⟨u, s⟩
    simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_prod, mem_ofPred_eq, mem_Ioo]
    constructor
    · intro hlt
      obtain ⟨m, hm⟩ := exists_nat_gt (2 / (F u s - c))
      have hm_pos : (0 : ℝ) < m + 1 := by positivity
      have h_eps_pos : 0 < 1 / (m + 1 : ℝ) := by positivity
      have h2m : 2 / (m + 1 : ℝ) < F u s - c := by
        rw [div_lt_iff₀ hm_pos]
        have h1 : 2 < (F u s - c) * (m + 1 : ℝ) := by
          have h2 := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hm
          linarith
        linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (by linarith : s - 1 / (m + 1 : ℝ) < s + 1 / (m + 1 : ℝ))
      have hdist : dist s q ≤ 1 / (m + 1 : ℝ) := by
        rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
      have hF_dist : |F u s - F u q| ≤ 1 / (m + 1 : ℝ) := by
        have h1 := (lipschitzWith_iff_dist_le_mul.mp (hlip u)) s q
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        exact h1.trans hdist
      have h2_split : 2 / (m + 1 : ℝ) = 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := by ring
      refine ⟨q, m, ?_, by linarith, by linarith⟩
      linarith [(abs_sub_le_iff.mp hF_dist).1]
    · rintro ⟨q, m, hFuq, hq1, hq2⟩
      have hdist : dist s q ≤ 1 / (m + 1 : ℝ) := by
        rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
      have hF_dist : |F u s - F u q| ≤ 1 / (m + 1 : ℝ) := by
        have h1 := (lipschitzWith_iff_dist_le_mul.mp (hlip u)) s q
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at h1
        exact h1.trans hdist
      linarith [(abs_sub_le_iff.mp hF_dist).2]
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun m ↦ ?_
  exact ((hmono q).measurable measurableSet_Ioi).prod measurableSet_Ioo

/-- McShane-Whitney Lipschitz regularization along the second coordinate preserving
`(Ψ1)`, `(Ψ2)`, and ray subhomogeneity `(Ψ3)(i)`. -/
private lemma exists_mcshane_ray_extension {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {Ψ : ℝ → ℝ → ℝ} (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ) :
    ∃ (M : ℝ) (φ₂ : ℝ → ℝ) (Ψ_hat : ℝ → ℝ → ℝ),
      0 ≤ M ∧ φ₂ 0 = 0 ∧
      (∀ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → φ₂ v₁ ≤ φ₂ v₂) ∧
      (∀ v : ℝ, 0 ≤ v → 0 ≤ φ₂ v ∧ φ₂ v ≤ M) ∧
      (∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ_hat u (φ₂ v) = Ψ (min u k₁) (min v k₂)) ∧
      VanishesAtHyperplanes Ψ_hat ∧
      IsSupermodular Ψ_hat ∧
      (∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
        AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ_hat s₁ u) 0 b) ∧
      (∀ ⦃x t s : ℝ⦄, 0 ≤ x → x ≤ k₁ → 0 < t → t < 1 → 0 ≤ s →
        Ψ_hat (t * x) s ≤ t * Ψ_hat x s) ∧
      Measurable fun p : ℝ × ℝ ↦ Ψ_hat (max p.1 0) (max p.2 0) := by
  let Ψ_box : ℝ → ℝ → ℝ := fun u v ↦ Ψ (min u k₁) (min v k₂)
  let M : ℝ := Ψ k₁ k₂
  have hM : 0 ≤ M := hsup.nonneg hvan hk₁.le hk₂.le
  have hbox_bound : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ_box u v ≤ M := by
    intro u v hu hv
    exact (hsup.mono_left hvan (le_min hu hk₁.le) (min_le_right u k₁) (le_min hv hk₂.le)).trans
      (hsup.mono_right hvan hk₁.le (le_min hv hk₂.le) (min_le_right v k₂))
  have hbox_van : VanishesAtHyperplanes Ψ_box :=
    ⟨fun u hu ↦ by simp [Ψ_box, min_eq_left hk₂.le, hvan.1 _ (le_min hu hk₁.le)],
     fun v hv ↦ by simp [Ψ_box, min_eq_left hk₁.le, hvan.2 _ (le_min hv hk₂.le)]⟩
  have hbox_sup : IsSupermodular Ψ_box := fun a b c d ha hab hc hcd ↦
    hsup.diff_nonneg (le_min ha hk₁.le) (min_le_min hab.le le_rfl)
      (le_min hc hk₂.le) (min_le_min hcd.le le_rfl)
  let φ₂ : ℝ → ℝ := fun v ↦ sSup {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = Ψ_box u v}
  have hφ₂_ne : ∀ v : ℝ, {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = Ψ_box u v}.Nonempty := fun v ↦
    ⟨Ψ_box 0 v, 0, le_rfl, rfl⟩
  have hφ₂_bdd : ∀ v : ℝ, 0 ≤ v → BddAbove {y : ℝ | ∃ u : ℝ, 0 ≤ u ∧ y = Ψ_box u v} :=
    fun v hv ↦ ⟨M, by rintro _ ⟨u, hu, rfl⟩; exact hbox_bound hu hv⟩
  have hφ₂0 : φ₂ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (hφ₂_ne 0) ?_
      rintro _ ⟨u, hu, rfl⟩; rw [hbox_van.1 u hu]
    · exact le_csSup (hφ₂_bdd 0 le_rfl) ⟨0, le_rfl, (hbox_van.1 0 le_rfl).symm⟩
  have hφ₂_mono : ∀ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → v₁ ≤ v₂ → φ₂ v₁ ≤ φ₂ v₂ := fun v₁ v₂ hv₁ hv ↦ by
    refine csSup_le (hφ₂_ne v₁) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (hbox_sup.mono_right hbox_van hu hv₁ hv).trans
      (le_csSup (hφ₂_bdd v₂ (hv₁.trans hv)) ⟨u, hu, rfl⟩)
  have hφ₂_bounds : ∀ v : ℝ, 0 ≤ v → 0 ≤ φ₂ v ∧ φ₂ v ≤ M := fun v hv ↦
    ⟨by rw [← hφ₂0]; exact hφ₂_mono le_rfl hv,
      csSup_le (hφ₂_ne v) (by rintro _ ⟨u, hu, rfl⟩; exact hbox_bound hu hv)⟩
  have hΨ_lip_v : ∀ ⦃u v₁ v₂ : ℝ⦄, 0 ≤ u → 0 ≤ v₁ → v₁ ≤ v₂ →
      Ψ_box u v₂ - Ψ_box u v₁ ≤ 1 * (φ₂ v₂ - φ₂ v₁) := fun u v₁ v₂ hu hv₁ hv ↦ by
    rw [one_mul]
    have hbound_w : ∀ w : ℝ, 0 ≤ w → Ψ_box u v₂ - Ψ_box u v₁ ≤ φ₂ v₂ - Ψ_box w v₁ := fun w hw ↦ by
      rcases le_total u w with huw | hwu
      · have h1 : Ψ_box u v₂ - Ψ_box u v₁ ≤ Ψ_box w v₂ - Ψ_box w v₁ := by
          linarith [hbox_sup.diff_nonneg hu huw hv₁ hv]
        have h2 : Ψ_box w v₂ ≤ φ₂ v₂ := le_csSup (hφ₂_bdd v₂ (hv₁.trans hv)) ⟨w, hw, rfl⟩
        linarith
      · have h1 : Ψ_box w v₁ ≤ Ψ_box u v₁ := hbox_sup.mono_left hbox_van hw hwu hv₁
        have h2 : Ψ_box u v₂ ≤ φ₂ v₂ := le_csSup (hφ₂_bdd v₂ (hv₁.trans hv)) ⟨u, hu, rfl⟩
        linarith
    have hshift : φ₂ v₁ ≤ φ₂ v₂ - (Ψ_box u v₂ - Ψ_box u v₁) := by
      refine csSup_le (hφ₂_ne v₁) ?_
      rintro _ ⟨w, hw, rfl⟩
      linarith [hbound_w w hw]
    linarith
  obtain ⟨Ψ_hat, hΨ_hat_def⟩ :
      ∃ F : ℝ → ℝ → ℝ, F = fun u s ↦ mcshaneMonotoneExt 1 φ₂ (fun v ↦ Ψ_box u v) s :=
    ⟨_, rfl⟩
  have hΨh_comp : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ_hat u (φ₂ v) = Ψ_box u v := fun u v hu hv ↦ by
    rw [hΨ_hat_def]
    exact mcshaneMonotoneExt_comp_eq zero_le_one hφ₂0 hφ₂_mono (fun w hw ↦ (hφ₂_bounds w hw).2)
      (hbox_van.1 u hu) (fun _ _ hv₁ hv ↦ hbox_sup.mono_right hbox_van hu hv₁ hv)
      (fun _ _ hv₁ hv ↦ hΨ_lip_v hu hv₁ hv) hv
  have hΨh_van : VanishesAtHyperplanes Ψ_hat := by
    refine ⟨fun u hu ↦ ?_, fun s hs ↦ ?_⟩
    · calc Ψ_hat u 0 = Ψ_hat u (φ₂ 0) := by rw [hφ₂0]
        _ = Ψ_box u 0 := hΨh_comp hu le_rfl
        _ = 0 := hbox_van.1 u hu
    · rw [hΨ_hat_def]
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨Ψ_box 0 0 - 1 * max (φ₂ 0 - s) 0, 0, le_rfl, rfl⟩ ?_
        rintro _ ⟨v, hv, rfl⟩
        dsimp only
        rw [hbox_van.2 v hv]
        linarith [le_max_right (φ₂ v - s) 0]
      · refine le_trans ?_ (le_csSup ⟨1 * M, by
            rintro _ ⟨v, hv, rfl⟩
            have h1 := hΨ_lip_v le_rfl le_rfl hv
            rw [hbox_van.1 0 le_rfl, hφ₂0, sub_zero, sub_zero, one_mul] at h1
            have h2 := (hφ₂_bounds v hv).2
            have h3 : 0 ≤ 1 * max (φ₂ v - s) 0 := mul_nonneg zero_le_one (le_max_right _ _)
            linarith⟩ ⟨0, le_rfl, rfl⟩)
        dsimp only
        rw [hbox_van.2 0 le_rfl, hφ₂0, max_eq_right (by linarith)]
        simp
  have hΨh_sup : IsSupermodular Ψ_hat := by
    rw [hΨ_hat_def]
    exact mcshaneMonotoneExt_supermodular (M := M) zero_le_one hφ₂0 hφ₂_mono
      (fun w hw ↦ (hφ₂_bounds w hw).2) hbox_van.1 hΨ_lip_v
      (fun u₁ u₂ v₁ v₂ hu₁ hu hv₁ hv ↦ hbox_sup.diff_nonneg hu₁ hu hv₁ hv)
  have hΨh_lip_s : ∀ s₁ : ℝ, 0 ≤ s₁ → LipschitzWith 1 (fun u : ℝ ↦ Ψ_hat s₁ u) := by
    intro s₁ hs₁
    rw [hΨ_hat_def]
    simpa only [Real.toNNReal_one] using
      mcshaneMonotoneExt_lipschitzWith (M := M) zero_le_one hφ₂0
        (fun w hw ↦ (hφ₂_bounds w hw).2) (hbox_van.1 s₁ hs₁)
        (fun _ _ hv₁ hv ↦ hΨ_lip_v hs₁ hv₁ hv)
  have hΨh_ac : ∀ s₁ : ℝ, 0 ≤ s₁ → ∀ b : ℝ, 0 ≤ b →
      AbsolutelyContinuousOnInterval (fun u : ℝ ↦ Ψ_hat s₁ u) 0 b := by
    intro s₁ hs₁ b hb
    have hmono : MonotoneOn (fun u : ℝ ↦ Ψ_hat s₁ u) (uIcc 0 b) := by
      rw [uIcc_of_le hb]
      exact fun u₁ hu₁ u₂ hu₂ hu ↦ hΨh_sup.mono_right hΨh_van hs₁ hu₁.1 hu
    rw [absContinuousOnInterval_iff_continuousOn_and_luzinN hmono]
    exact ⟨(hΨh_lip_s s₁ hs₁).continuous.continuousOn,
      ((hΨh_lip_s s₁ hs₁).lipschitzOnWith (s := uIcc 0 b)).hasLuzinNPropertyOn⟩
  have hΨh_ray : ∀ ⦃x t s : ℝ⦄, 0 ≤ x → x ≤ k₁ → 0 < t → t < 1 → 0 ≤ s →
      Ψ_hat (t * x) s ≤ t * Ψ_hat x s := by
    intro x t s hx hxk ht₀ ht₁ _
    rw [hΨ_hat_def]
    refine mcshaneMonotoneExt_subhomogeneous (M := M) zero_le_one hφ₂0
      (fun w hw ↦ (hφ₂_bounds w hw).2) (hbox_van.1 x hx)
      (fun _ _ hv₁ hv ↦ hΨ_lip_v hx hv₁ hv) ht₀.le ht₁.le (fun v hv ↦ ?_) s
    have htx_le : t * x ≤ k₁ := by nlinarith
    have hv_nn : 0 ≤ min v k₂ := le_min hv hk₂.le
    have h1 := hsub₁.le_zero hvan hx le_rfl hv_nn ht₀.le ht₁.le
    rw [hvan.1 (t * x) (mul_nonneg ht₀.le hx), hvan.1 x hx] at h1
    simp only [Ψ_box, min_eq_left htx_le, min_eq_left hxk]
    linarith
  have hΨh_meas : Measurable fun p : ℝ × ℝ ↦ Ψ_hat (max p.1 0) (max p.2 0) :=
    measurable_of_monotone_lipschitz (F := fun u s : ℝ ↦ Ψ_hat (max u 0) (max s 0))
      (fun s a b hab ↦ hΨh_sup.mono_left hΨh_van (le_max_right a 0)
        (max_le_max hab le_rfl) (le_max_right s 0))
      (fun u ↦ by
        have hlip := hΨh_lip_s (max u 0) (le_max_right u 0)
        refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
        have h1 := (lipschitzWith_iff_dist_le_mul.mp hlip) (max s₁ 0) (max s₂ 0)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg 1))
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total s₁ 0 with hs₁ | hs₁ <;> rcases le_total s₂ 0 with hs₂ | hs₂
        · simp [max_eq_right hs₁, max_eq_right hs₂, abs_nonneg]
        · rw [max_eq_right hs₁, max_eq_left hs₂, zero_sub, abs_neg, abs_of_nonneg hs₂,
            abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · rw [max_eq_left hs₁, max_eq_right hs₂, sub_zero, abs_of_nonneg hs₁,
            abs_of_nonneg (by linarith)]
          linarith
        · simp [max_eq_left hs₁, max_eq_left hs₂])
  exact ⟨M, φ₂, Ψ_hat, hM, hφ₂0, hφ₂_mono, hφ₂_bounds, hΨh_comp,
    hΨh_van, hΨh_sup, hΨh_ac, hΨh_ray, hΨh_meas⟩

section AmbientEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma vanishesAtInfinity_of_lintegral_lt_top {f : E → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ x : E, 0 ≤ f x) (hf_int : (∫⁻ x : E, ENNReal.ofReal (f x)) < ⊤) :
    VanishesAtInfinity f := by
  refine ⟨hf_meas, hf_nn, fun t ht ↦ ?_⟩
  have hsub : {x : E | t < f x} ⊆ {x : E | ENNReal.ofReal t ≤ ENNReal.ofReal (f x)} := fun x hx ↦
    ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have hmarkov := mul_meas_ge_le_lintegral (μ := volume)
    (ENNReal.measurable_ofReal.comp hf_meas) (ENNReal.ofReal t)
  have hlt : ENNReal.ofReal t * volume {x : E | t < f x} < ⊤ :=
    ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans_lt hf_int
  exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne (ENNReal.ofReal_pos.mpr ht).ne'

private lemma symmetrizedBall_ge_ae_eq [Nontrivial E] {u : E → ℝ} (hu : VanishesAtInfinity u)
    {r : ℝ} (hr : 0 < r) :
    {x : E | r ≤ schwarzSymm u x} =ᵐ[volume] symmetrizedBall volume {z : E | r ≤ u z} := by
  have hfin : volume {z : E | r ≤ u z} ≠ ⊤ := by
    have hsub : {z : E | r ≤ u z} ⊆ {z : E | r / 2 < u z} := fun z hz ↦ by
      simp only [mem_ofPred_eq] at hz ⊢; linarith
    exact ((measure_mono hsub).trans_lt (hu.2.2 (r / 2) (half_pos hr))).ne
  let R := centeredBallRadius E (volume {z : E | r ≤ u z}).toReal
  have hball_vol : volume (Metric.ball (0 : E) R) = volume {z : E | r ≤ u z} :=
    (volume_centeredBall (E := E) ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hfin)
  have hR_ball : symmetrizedBall volume {z : E | r ≤ u z} = Metric.ball (0 : E) R :=
    MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume hball_vol
  have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
  obtain ⟨k₀, hk₀⟩ := (hpow.eventually (gt_mem_nhds (half_pos hr))).exists
  have hvol_eq : volume {x : E | r ≤ schwarzSymm u x} = volume {z : E | r ≤ u z} := by
    have h_shift_star : {x : E | r ≤ schwarzSymm u x} =
        ⋂ k : ℕ, {x : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < schwarzSymm u x} := by
      ext x; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h k ↦ by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + k₀))],
        fun hall ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
      have hle : (2 : ℝ)⁻¹ ^ (k + k₀) ≤ (2 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k k₀)
      linarith [hall k]
    have h_shift_u : {z : E | r ≤ u z} =
        ⋂ k : ℕ, {z : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < u z} := by
      ext z; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h k ↦ by linarith [(by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (k + k₀))],
        fun hall ↦ ?_⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := (hpow.eventually (gt_mem_nhds hε)).exists
      have hle : (2 : ℝ)⁻¹ ^ (k + k₀) ≤ (2 : ℝ)⁻¹ ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right k k₀)
      linarith [hall k]
    have h_anti_star :
        Antitone fun k : ℕ ↦ {x : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < schwarzSymm u x} := by
      intro m n hmn x hx
      simp only [mem_ofPred_eq] at hx ⊢
      have hle : (2 : ℝ)⁻¹ ^ (n + k₀) ≤ (2 : ℝ)⁻¹ ^ (m + k₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hmn k₀)
      linarith
    have h_anti_u : Antitone fun k : ℕ ↦ {z : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < u z} := by
      intro m n hmn z hz
      simp only [mem_ofPred_eq] at hz ⊢
      have hle : (2 : ℝ)⁻¹ ^ (n + k₀) ≤ (2 : ℝ)⁻¹ ^ (m + k₀) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hmn k₀)
      linarith
    have hfin0_u : volume {z : E | r - (2 : ℝ)⁻¹ ^ (0 + k₀) < u z} ≠ ⊤ := by
      have hpos0 : 0 < r - (2 : ℝ)⁻¹ ^ (0 + k₀) := by simp only [zero_add]; linarith
      exact (hu.2.2 _ hpos0).ne
    have h_each_eq : ∀ k : ℕ,
        volume {x : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < schwarzSymm u x} =
        volume {z : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < u z} := by
      intro k
      have hposk : 0 < r - (2 : ℝ)⁻¹ ^ (k + k₀) := by
        have hle : (2 : ℝ)⁻¹ ^ (k + k₀) ≤ (2 : ℝ)⁻¹ ^ k₀ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left k₀ k)
        linarith
      calc volume {x : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < schwarzSymm u x}
          = volume (symmetrizedBall volume {z : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < u z}) :=
            measure_congr (setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hu hposk.le)
        _ = volume {z : E | r - (2 : ℝ)⁻¹ ^ (k + k₀) < u z} :=
            MeasureTheory.measure_symmetrizedBall volume _
    have hfin0_star : volume {x : E | r - (2 : ℝ)⁻¹ ^ (0 + k₀) < schwarzSymm u x} ≠ ⊤ := by
      rw [h_each_eq 0]; exact hfin0_u
    rw [h_shift_star, h_shift_u]
    have ht1 := tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_lt measurable_const (measurable_schwarzSymm u)).nullMeasurableSet)
      h_anti_star ⟨0, hfin0_star⟩
    have ht2 := tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_lt measurable_const hu.1).nullMeasurableSet)
      h_anti_u ⟨0, hfin0_u⟩
    exact tendsto_nhds_unique (ht1.congr fun k ↦ h_each_eq k) ht2
  have hsub : {x : E | r ≤ schwarzSymm u x} ⊆ Metric.closedBall (0 : E) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hpos_gap : 0 < volume (Metric.ball (0 : E) ‖x‖ \ Metric.closedBall (0 : E) R) := by
      obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
      let m := (R + ‖x‖) / 2
      have hm_pos : 0 < m := by
        dsimp only [m]
        have hR_nn : 0 ≤ R :=
          (centeredBallRadius_spec (E := E) (v := (volume {z : E | r ≤ u z}).toReal)
            ENNReal.toReal_nonneg).1
        linarith
      have hm_norm : ‖m • e‖ = m := by
        rw [norm_smul, Real.norm_of_nonneg hm_pos.le, he, mul_one]
      refine (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume
        ⟨m • e, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, hm_norm]; dsimp only [m]; linarith
      · rw [Metric.mem_closedBall, dist_zero_right, hm_norm, not_le]; dsimp only [m]; linarith
    have h_meas_big : volume (Metric.ball (0 : E) R) < volume {z : E | r ≤ schwarzSymm u z} := by
      have hsub2 : Metric.ball (0 : E) ‖x‖ \ {(0 : E)} ⊆ {z : E | r ≤ schwarzSymm u z} := by
        rintro y ⟨hy, hy_ne⟩
        rw [Metric.mem_ball, dist_zero_right] at hy
        exact hx.trans (schwarzSymm_le_of_norm_le u hy.le (hu.schwarzRearrangement_ne_top hy_ne))
      have hdiff_le : volume (Metric.ball (0 : E) ‖x‖ \ Metric.closedBall (0 : E) R) ≤
          volume (Metric.ball (0 : E) ‖x‖) - volume (Metric.ball (0 : E) R) := by
        calc volume (Metric.ball (0 : E) ‖x‖ \ Metric.closedBall (0 : E) R)
            ≤ volume (Metric.ball (0 : E) ‖x‖ \ Metric.ball (0 : E) R) :=
              measure_mono (sdiff_subset_sdiff_right Metric.ball_subset_closedBall)
          _ = volume (Metric.ball (0 : E) ‖x‖) - volume (Metric.ball (0 : E) R) :=
              MeasureTheory.measure_sdiff (Metric.ball_subset_ball hgt.le)
                Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne
      have hlt1 : volume (Metric.ball (0 : E) R) < volume (Metric.ball (0 : E) ‖x‖) :=
        tsub_pos_iff_lt.mp (hpos_gap.trans_le hdiff_le)
      have hball_diff : volume (Metric.ball (0 : E) ‖x‖ \ {(0 : E)}) =
          volume (Metric.ball (0 : E) ‖x‖) :=
        MeasureTheory.measure_sdiff_null (measure_singleton (0 : E))
      rw [← hball_diff] at hlt1
      exact hlt1.trans_le (measure_mono hsub2)
    have hball_vol : volume (Metric.ball (0 : E) R) = volume {z : E | r ≤ u z} :=
      (volume_centeredBall (E := E) ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hfin)
    rw [hvol_eq, hball_vol] at h_meas_big
    exact lt_irrefl _ h_meas_big
  have hball_vol : volume (Metric.ball (0 : E) R) = volume {z : E | r ≤ u z} :=
    (volume_centeredBall (E := E) ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hfin)
  have h_ae_closed : {x : E | r ≤ schwarzSymm u x} =ᵐ[volume] Metric.closedBall (0 : E) R := by
    refine ae_eq_of_subset_of_measure_ge hsub ?_
      (measurableSet_le measurable_const (measurable_schwarzSymm u)).nullMeasurableSet
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]; exact measure_ball_lt_top.ne)
    rw [Measure.addHaar_closedBall_eq_addHaar_ball, hball_vol, hvol_eq]
  have h_ae_ball : Metric.ball (0 : E) R =ᵐ[volume] Metric.closedBall (0 : E) R :=
    ae_eq_of_subset_of_measure_ge Metric.ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball])
      Metric.isOpen_ball.nullMeasurableSet
      (by rw [Measure.addHaar_closedBall_eq_addHaar_ball]; exact measure_ball_lt_top.ne)
  rw [hR_ball]
  exact h_ae_closed.trans h_ae_ball.symm

private lemma schwarzSymm_comp_ae_eq [Nontrivial E] {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_mono : ∀ ⦃u₁ u₂ : ℝ⦄, 0 ≤ u₁ → u₁ ≤ u₂ → φ u₁ ≤ φ u₂)
    {u : E → ℝ} (hu : VanishesAtInfinity u) {M : ℝ} (hu_bdd : ∀ x : E, u x ≤ M) :
    schwarzSymm (fun x : E ↦ φ (u x)) =ᵐ[volume] fun x : E ↦ φ (schwarzSymm u x) := by
  have hφ_nn : ∀ x : E, 0 ≤ φ (u x) := fun x ↦ hφ0 ▸ hφ_mono le_rfl (hu.2.1 x)
  have hφ_bdd : ∀ x : E, φ (u x) ≤ φ (max M 0) := fun x ↦
    hφ_mono (hu.2.1 x) ((hu_bdd x).trans (le_max_left M 0))
  have h_lev : ∀ q : ℚ, 0 < q →
      {x : E | (q : ℝ) < schwarzSymm (fun z ↦ φ (u z)) x} =ᵐ[volume]
      {x : E | (q : ℝ) < φ (schwarzSymm u x)} := by
    intro q hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    rw [setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd hφ_nn hφ_bdd hq_pos.le]
    let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ (q : ℝ) < φ r}
    by_cases hS_empty : S = ∅
    · have hemp1 : {z : E | (q : ℝ) < φ (u z)} = ∅ := by
        ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_contra! hlt
        have hmem : u z ∈ S := ⟨hu.2.1 z, hlt⟩
        rw [hS_empty] at hmem; exact hmem
      have hemp2 : {x : E | (q : ℝ) < φ (schwarzSymm u x)} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_contra! hlt
        have hmem : schwarzSymm u x ∈ S := ⟨schwarzSymm_nonneg u x, hlt⟩
        rw [hS_empty] at hmem; exact hmem
      rw [hemp1, symmetrizedBall_empty, hemp2]
    · obtain ⟨r₀, hr₀⟩ := nonempty_iff_ne_empty.2 hS_empty
      have hS_bddBelow : BddBelow S := ⟨0, fun r hr ↦ hr.1⟩
      let r_q : ℝ := sInf S
      have hr_q_nn : 0 ≤ r_q := le_csInf ⟨r₀, hr₀⟩ fun r hr ↦ hr.1
      by_cases hmem_rq : (q : ℝ) < φ r_q
      · have hset1 : {z : E | (q : ℝ) < φ (u z)} = {z : E | r_q ≤ u z} := by
          ext z; simp only [mem_ofPred_eq]; constructor
          · intro hlt; exact csInf_le hS_bddBelow ⟨hu.2.1 z, hlt⟩
          · intro hle; exact hmem_rq.trans_le (hφ_mono hr_q_nn hle)
        have hset2 : {x : E | (q : ℝ) < φ (schwarzSymm u x)} = {x : E | r_q ≤ schwarzSymm u x} := by
          ext x; simp only [mem_ofPred_eq]; constructor
          · intro hlt; exact csInf_le hS_bddBelow ⟨schwarzSymm_nonneg u x, hlt⟩
          · intro hle; exact hmem_rq.trans_le (hφ_mono hr_q_nn hle)
        have hr_q_pos : 0 < r_q := by
          by_contra! hle
          have hr0 : r_q = 0 := le_antisymm hle hr_q_nn
          rw [hr0, hφ0] at hmem_rq
          exact not_lt.mpr hq_pos.le hmem_rq
        rw [hset1, hset2]
        exact (symmetrizedBall_ge_ae_eq hu hr_q_pos).symm
      · have hset1 : {z : E | (q : ℝ) < φ (u z)} = {z : E | r_q < u z} := by
          ext z; simp only [mem_ofPred_eq]; constructor
          · intro hlt
            have hle := csInf_le hS_bddBelow ⟨hu.2.1 z, hlt⟩
            refine lt_of_le_of_ne hle fun heq ↦ hmem_rq ?_
            rwa [heq]
          · intro hlt
            obtain ⟨r₁, hr₁S, hr₁_lt⟩ := exists_lt_of_csInf_lt ⟨r₀, hr₀⟩ hlt
            exact hr₁S.2.trans_le (hφ_mono hr₁S.1 hr₁_lt.le)
        have hset2 : {x : E | (q : ℝ) < φ (schwarzSymm u x)} = {x : E | r_q < schwarzSymm u x} := by
          ext x; simp only [mem_ofPred_eq]; constructor
          · intro hlt
            have hle := csInf_le hS_bddBelow ⟨schwarzSymm_nonneg u x, hlt⟩
            refine lt_of_le_of_ne hle fun heq ↦ hmem_rq ?_
            rwa [heq]
          · intro hlt
            obtain ⟨r₁, hr₁S, hr₁_lt⟩ := exists_lt_of_csInf_lt ⟨r₀, hr₀⟩ hlt
            exact hr₁S.2.trans_le (hφ_mono hr₁S.1 hr₁_lt.le)
        rw [hset1, hset2]
        exact (setOf_lt_schwarzSymm_ae_eq_symmetrizedBall hu hr_q_nn).symm
  have hall_q : ∀ᵐ x ∂volume, ∀ q : ℚ, 0 < q →
      ((q : ℝ) < schwarzSymm (fun z ↦ φ (u z)) x ↔ (q : ℝ) < φ (schwarzSymm u x)) := by
    rw [ae_all_iff]
    intro q
    by_cases hqp : 0 < q
    · filter_upwards [h_lev q hqp] with x hx _; exact hx
    · filter_upwards with _ h; exact False.elim (hqp h)
  filter_upwards [hall_q] with x hx
  have hφ_nn_star : 0 ≤ φ (schwarzSymm u x) := hφ0 ▸ hφ_mono le_rfl (schwarzSymm_nonneg u x)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_rat_imp_le fun q hq_lt ↦ ?_
    have hqp : 0 < q := by exact_mod_cast hφ_nn_star.trans_lt hq_lt
    exact not_lt.mp fun hlt ↦ not_lt.mpr hq_lt.le ((hx q hqp).mp hlt)
  · refine le_of_forall_lt_rat_imp_le fun q hq_lt ↦ ?_
    have hqp : 0 < q := by exact_mod_cast (schwarzSymm_nonneg _ x).trans_lt hq_lt
    exact not_lt.mp fun hlt ↦ not_lt.mpr hq_lt.le ((hx q hqp).mpr hlt)

/-- If `w` is radial and radially nonincreasing with `w ≤ M` and finite superlevel sets, then
`schwarzSymm w =ᵐ[volume] w`. -/
private lemma schwarzSymm_eq_self_of_radial_antitone [Nontrivial E] {w : E → ℝ}
    (hw : VanishesAtInfinity w) {M : ℝ} (hw_bdd : ∀ x : E, w x ≤ M)
    (hw_anti : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → w y ≤ w x) :
    schwarzSymm w =ᵐ[volume] w := by
  have h_lev : ∀ q : ℚ, 0 < q →
      {x : E | (q : ℝ) < schwarzSymm w x} =ᵐ[volume] {x : E | (q : ℝ) < w x} := by
    intro q hq
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    rw [setOf_lt_schwarzSymm_eq_symmetrizedBall_of_bdd hw.2.1 hw_bdd hq_pos.le]
    have hfin : volume {z : E | (q : ℝ) < w z} ≠ ⊤ := (hw.2.2 _ hq_pos).ne
    let R := centeredBallRadius E (volume {z : E | (q : ℝ) < w z}).toReal
    have hball_vol : volume (Metric.ball (0 : E) R) = volume {z : E | (q : ℝ) < w z} :=
      (volume_centeredBall (E := E) ENNReal.toReal_nonneg).trans (ENNReal.ofReal_toReal hfin)
    have hR_ball : symmetrizedBall volume {z : E | (q : ℝ) < w z} = Metric.ball (0 : E) R :=
      MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume hball_vol
    rw [hR_ball]
    by_cases hR0 : R ≤ 0
    · have hemp_ball : Metric.ball (0 : E) R = ∅ := Metric.ball_eq_empty.mpr hR0
      have hvol0 : volume {z : E | (q : ℝ) < w z} = 0 := by
        rw [← hball_vol, hemp_ball, measure_empty]
      have hemp_set : ({z : E | (q : ℝ) < w z} : Set E) =ᵐ[volume] (∅ : Set E) := by
        rw [Filter.eventuallyEqSet_iff, ae_iff]; simpa using hvol0
      have hemp_ball_ae : (Metric.ball (0 : E) R : Set E) =ᵐ[volume] (∅ : Set E) :=
        Filter.Eventually.of_forall fun z ↦ by simp [hemp_ball]
      exact hemp_ball_ae.trans hemp_set.symm
    · push Not at hR0
      have hsub : Metric.ball (0 : E) R ⊆ {z : E | (q : ℝ) < w z} := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right] at hx
        by_contra hle
        simp only [mem_ofPred_eq, not_lt] at hle
        have hsub_compl : {z : E | (q : ℝ) < w z} ⊆ Metric.ball (0 : E) ‖x‖ := by
          intro z hz; simp only [mem_ofPred_eq] at hz
          rw [Metric.mem_ball, dist_zero_right]
          by_contra hxz
          simp only [not_lt] at hxz
          exact not_lt.mpr ((hw_anti hxz).trans hle) hz
        have hpos_gap : 0 < volume (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) ‖x‖) := by
          obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
          let m := (‖x‖ + R) / 2
          have hm_pos : 0 < m := by dsimp only [m]; linarith [norm_nonneg x]
          have hm_norm : ‖m • e‖ = m := by
            rw [norm_smul, Real.norm_of_nonneg hm_pos.le, he, mul_one]
          refine (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measure_pos volume
            ⟨m • e, ?_, ?_⟩
          · rw [Metric.mem_ball, dist_zero_right, hm_norm]; dsimp only [m]; linarith
          · rw [Metric.mem_closedBall, dist_zero_right, hm_norm, not_le]; dsimp only [m]; linarith
        have hle_vol : volume (Metric.ball (0 : E) R) ≤ volume (Metric.ball (0 : E) ‖x‖) :=
          hball_vol.trans_le (measure_mono hsub_compl)
        have hdiff_le : volume (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) ‖x‖) ≤
            volume (Metric.ball (0 : E) R) - volume (Metric.ball (0 : E) ‖x‖) := by
          calc volume (Metric.ball (0 : E) R \ Metric.closedBall (0 : E) ‖x‖)
              ≤ volume (Metric.ball (0 : E) R \ Metric.ball (0 : E) ‖x‖) :=
                measure_mono (sdiff_subset_sdiff_right Metric.ball_subset_closedBall)
            _ = volume (Metric.ball (0 : E) R) - volume (Metric.ball (0 : E) ‖x‖) :=
                MeasureTheory.measure_sdiff (Metric.ball_subset_ball hx.le)
                  Metric.isOpen_ball.nullMeasurableSet measure_ball_lt_top.ne
        exact not_le.mpr (tsub_pos_iff_lt.mp (hpos_gap.trans_le hdiff_le)) hle_vol
      exact ae_eq_of_subset_of_measure_ge hsub hball_vol.ge
        Metric.isOpen_ball.nullMeasurableSet (hw.2.2 _ hq_pos).ne
  have hall_q : ∀ᵐ x ∂volume, ∀ q : ℚ, 0 < q → ((q : ℝ) < schwarzSymm w x ↔ (q : ℝ) < w x) := by
    rw [ae_all_iff]
    intro q
    by_cases hqp : 0 < q
    · filter_upwards [h_lev q hqp] with x hx _; exact hx
    · filter_upwards with _ h; exact False.elim (hqp h)
  filter_upwards [hall_q] with x hx
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt_rat_imp_le fun q hq_lt ↦ ?_
    have hqp : 0 < q := by exact_mod_cast (hw.2.1 x).trans_lt hq_lt
    exact not_lt.mp fun hlt ↦ not_lt.mpr hq_lt.le ((hx q hqp).mp hlt)
  · refine le_of_forall_lt_rat_imp_le fun q hq_lt ↦ ?_
    have hqp : 0 < q := by exact_mod_cast (schwarzSymm_nonneg w x).trans_lt hq_lt
    exact not_lt.mp fun hlt ↦ not_lt.mpr hq_lt.le ((hx q hqp).mpr hlt)

/-- First inequality `J(f₁, f₂) ≤ J(f₁*, f₂*)` for arbitrary H-Borel supermodular integrands
satisfying `(Ψ1)` and `(Ψ2)` on `InConstraintSet k₁ l₁ k₂ l₂`. -/
private theorem rieszFunctional_le_schwarzRearrangement_general [Nontrivial E] {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j f₁ f₂ ≤ rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) := by
  let Ψ_box : ℝ → ℝ → ℝ := fun u v ↦ Ψ (min u k₁) (min v k₂)
  let M : ℝ := Ψ k₁ k₂
  have hM : 0 ≤ M := hsup.nonneg hvan hk₁.le hk₂.le
  have hbox_bound : ∀ ⦃u v : ℝ⦄, 0 ≤ u → 0 ≤ v → Ψ_box u v ≤ M := by
    intro u v hu hv
    exact (hsup.mono_left hvan (le_min hu hk₁.le) (min_le_right u k₁) (le_min hv hk₂.le)).trans
      (hsup.mono_right hvan hk₁.le (le_min hv hk₂.le) (min_le_right v k₂))
  have hbox_van : VanishesAtHyperplanes Ψ_box :=
    ⟨fun u hu ↦ by simp [Ψ_box, min_eq_left hk₂.le, hvan.1 _ (le_min hu hk₁.le)],
     fun v hv ↦ by simp [Ψ_box, min_eq_left hk₁.le, hvan.2 _ (le_min hv hk₂.le)]⟩
  have hbox_sup : IsSupermodular Ψ_box := fun a b c d ha hab hc hcd ↦
    hsup.diff_nonneg (le_min ha hk₁.le) (min_le_min hab.le le_rfl)
      (le_min hc hk₂.le) (min_le_min hcd.le le_rfl)
  obtain ⟨φ₁, φ₂, Ψ_tilde, hφ₁0, hφ₂0, hφ₁_mono, hφ₂_mono, _, _,
    hΨt_r0, hΨt_0s, hΨt_lip1, hΨt_lip2, _, _, hΨt_sup, hΨt_comp, _⟩ :=
    supermodular_bounded_decomp hM hbox_bound hbox_van hbox_sup
  have hΨt_van : VanishesAtHyperplanes Ψ_tilde := ⟨hΨt_r0, hΨt_0s⟩
  have hΨt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ_tilde p.1 p.2) (Ici 0 ×ˢ Ici 0) :=
    continuousOn_of_isSupermodular_separate hΨt_van hΨt_sup
      (fun y _ ↦ (hΨt_lip1 y).continuous.continuousOn)
      (fun x _ ↦ (hΨt_lip2 x).continuous.continuousOn)
  have hΨ_eq_box : ∀ ⦃u v : ℝ⦄, 0 ≤ u → u ≤ k₁ → 0 ≤ v → v ≤ k₂ →
      Ψ_tilde (φ₁ u) (φ₂ v) = Ψ u v := by
    intro u v hu huk hv hvk
    rw [hΨt_comp hu hv]
    simp [Ψ_box, min_eq_left huk, min_eq_left hvk]
  let f₁_n : ℕ → E → ℝ := fun n x ↦ (Metric.ball (0 : E) (n + 1 : ℝ)).indicator f₁ x
  let f₂_n : ℕ → E → ℝ := fun n y ↦ (Metric.ball (0 : E) (n + 1 : ℝ)).indicator f₂ y
  have hf₁_n_m : ∀ n : ℕ, Measurable (f₁_n n) := fun _ ↦ hc.1.indicator isOpen_ball.measurableSet
  have hf₂_n_m : ∀ n : ℕ, Measurable (f₂_n n) := fun _ ↦ hc.2.1.indicator isOpen_ball.measurableSet
  have hf₁_n_nn : ∀ n x, 0 ≤ f₁_n n x := fun _ x ↦
    Set.indicator_nonneg (fun z _ ↦ (hc.2.2.1 z).1) x
  have hf₂_n_nn : ∀ n y, 0 ≤ f₂_n n y := fun _ y ↦
    Set.indicator_nonneg (fun z _ ↦ (hc.2.2.2.1 z).1) y
  have hf₁_n_le : ∀ n x, f₁_n n x ≤ f₁ x := fun n x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E) (n + 1 : ℝ)
    · simp [f₁_n, hx]
    · simp [f₁_n, hx, (hc.2.2.1 x).1]
  have hf₂_n_le : ∀ n y, f₂_n n y ≤ f₂ y := fun n y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
    · simp [f₂_n, hy]
    · simp [f₂_n, hy, (hc.2.2.2.1 y).1]
  have hvan_comp1 : ∀ n : ℕ, VanishesAtInfinity (fun x : E ↦ φ₁ (f₁_n n x)) := by
    intro n
    refine ⟨measurable_comp_nondecreasing hφ₁_mono (hf₁_n_m n) (hf₁_n_nn n),
      fun x ↦ hφ₁0 ▸ hφ₁_mono le_rfl (hf₁_n_nn n x), fun t ht ↦ ?_⟩
    have hsub : {x : E | t < φ₁ (f₁_n n x)} ⊆ Metric.ball (0 : E) (n + 1 : ℝ) := by
      intro x hx; by_contra hnot
      simp only [mem_ofPred_eq, f₁_n, indicator_of_notMem hnot, hφ₁0] at hx
      exact not_lt.mpr ht.le hx
    exact (measure_mono hsub).trans_lt measure_ball_lt_top
  have hvan_comp2 : ∀ n : ℕ, VanishesAtInfinity (fun y : E ↦ φ₂ (f₂_n n y)) := by
    intro n
    refine ⟨measurable_comp_nondecreasing hφ₂_mono (hf₂_n_m n) (hf₂_n_nn n),
      fun y ↦ hφ₂0 ▸ hφ₂_mono le_rfl (hf₂_n_nn n y), fun t ht ↦ ?_⟩
    have hsub : {y : E | t < φ₂ (f₂_n n y)} ⊆ Metric.ball (0 : E) (n + 1 : ℝ) := by
      intro y hy; by_contra hnot
      simp only [mem_ofPred_eq, f₂_n, indicator_of_notMem hnot, hφ₂0] at hy
      exact not_lt.mpr ht.le hy
    exact (measure_mono hsub).trans_lt measure_ball_lt_top
  have hc_star := hc.schwarzSymm hk₁.le hk₂.le
  have h_n_le : ∀ n : ℕ,
      rieszFunctional Ψ j (f₁_n n) (f₂_n n) ≤
        rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) := by
    intro n
    have hrew_n : rieszFunctional Ψ j (f₁_n n) (f₂_n n) =
        rieszFunctional Ψ_tilde j (fun x ↦ φ₁ (f₁_n n x)) (fun y ↦ φ₂ (f₂_n n y)) := by
      simp only [rieszFunctional_def]
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [hΨ_eq_box (hf₁_n_nn n x) ((hf₁_n_le n x).trans (hc.2.2.1 x).2)
        (hf₂_n_nn n y) ((hf₂_n_le n y).trans (hc.2.2.2.1 y).2)]
    have hrew_star : rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) =
        rieszFunctional Ψ_tilde j (fun x ↦ φ₁ (schwarzSymm f₁ x))
          (fun y ↦ φ₂ (schwarzSymm f₂ y)) := by
      simp only [rieszFunctional_def]
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [hΨ_eq_box (schwarzSymm_nonneg f₁ x) (hc_star.2.2.1 x).2
        (schwarzSymm_nonneg f₂ y) (hc_star.2.2.2.1 y).2]
    rw [hrew_n, hrew_star]
    calc rieszFunctional Ψ_tilde j (fun x ↦ φ₁ (f₁_n n x)) (fun y ↦ φ₂ (f₂_n n y))
        ≤ rieszFunctional Ψ_tilde j (schwarzSymm (fun x ↦ φ₁ (f₁_n n x)))
            (schwarzSymm (fun y ↦ φ₂ (f₂_n n y))) :=
          rieszFunctional_le_schwarzRearrangement hΨt_cont hΨt_van hΨt_sup hj
            (hvan_comp1 n) (hvan_comp2 n)
      _ = rieszFunctional Ψ_tilde j (fun x ↦ φ₁ (schwarzSymm (f₁_n n) x))
            (fun y ↦ φ₂ (schwarzSymm (f₂_n n) y)) :=
          rieszFunctional_congr_ae
            (schwarzSymm_comp_ae_eq hφ₁0 hφ₁_mono
              (vanishesAtInfinity_of_lintegral_lt_top (hf₁_n_m n) (hf₁_n_nn n)
                ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hf₁_n_le n x)).trans_lt
                  (hc.2.2.2.2.1.trans_lt ENNReal.ofReal_lt_top)))
              (fun x ↦ (hf₁_n_le n x).trans (hc.2.2.1 x).2))
            (schwarzSymm_comp_ae_eq hφ₂0 hφ₂_mono
              (vanishesAtInfinity_of_lintegral_lt_top (hf₂_n_m n) (hf₂_n_nn n)
                ((lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (hf₂_n_le n y)).trans_lt
                  (hc.2.2.2.2.2.trans_lt ENNReal.ofReal_lt_top)))
              (fun y ↦ (hf₂_n_le n y).trans (hc.2.2.2.1 y).2))
      _ ≤ rieszFunctional Ψ_tilde j (fun x ↦ φ₁ (schwarzSymm f₁ x))
            (fun y ↦ φ₂ (schwarzSymm f₂ y)) := by
          simp only [rieszFunctional_def]
          refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
          have hle1 : schwarzSymm (f₁_n n) x ≤ schwarzSymm f₁ x :=
            ENNReal.toReal_mono
              ((schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.1 z).2) x).trans_lt
                ENNReal.ofReal_lt_top).ne
              (TauCeti.schwarzRearrangement_mono volume
                (fun z ↦ ENNReal.ofReal_le_ofReal (hf₁_n_le n z)) x)
          have hle2 : schwarzSymm (f₂_n n) y ≤ schwarzSymm f₂ y :=
            ENNReal.toReal_mono
              ((schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.2.1 z).2) y).trans_lt
                ENNReal.ofReal_lt_top).ne
              (TauCeti.schwarzRearrangement_mono volume
                (fun z ↦ ENNReal.ofReal_le_ofReal (hf₂_n_le n z)) y)
          have hΨ_le := (hΨt_sup.mono_left hΨt_van
            (hφ₁0 ▸ hφ₁_mono le_rfl (schwarzSymm_nonneg (f₁_n n) x))
            (hφ₁_mono (schwarzSymm_nonneg (f₁_n n) x) hle1)
            (hφ₂0 ▸ hφ₂_mono le_rfl (schwarzSymm_nonneg (f₂_n n) y))).trans
            (hΨt_sup.mono_right hΨt_van
              (hφ₁0 ▸ hφ₁_mono le_rfl (schwarzSymm_nonneg f₁ x))
              (hφ₂0 ▸ hφ₂_mono le_rfl (schwarzSymm_nonneg (f₂_n n) y))
              (hφ₂_mono (schwarzSymm_nonneg (f₂_n n) y) hle2))
          exact mul_le_mul_of_nonneg_right hΨ_le (hj.1 _ (norm_nonneg _))
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
    have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
      funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
    rw [this]; exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm
  have hm_n : ∀ n : ℕ, Measurable fun p : E × E ↦
      ENNReal.ofReal (Ψ (f₁_n n p.1) (f₂_n n p.2) * j ‖p.1 - p.2‖) := fun n ↦
    ENNReal.measurable_ofReal.comp
      ((measurable_comp_nonneg_of_isBorelOnNonneg hborel (hf₁_n_m n) (hf₂_n_m n)
        (hf₁_n_nn n) (hf₂_n_nn n)).mul hj_meas)
  have hm_lim : Measurable fun p : E × E ↦
      ENNReal.ofReal (Ψ (f₁ p.1) (f₂ p.2) * j ‖p.1 - p.2‖) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_comp_nonneg_of_isBorelOnNonneg hborel hc.1 hc.2.1
        (fun x ↦ (hc.2.2.1 x).1) (fun y ↦ (hc.2.2.2.1 y).1)).mul hj_meas)
  have h_to_prod : ∀ n : ℕ, rieszFunctional Ψ j (f₁_n n) (f₂_n n) =
      ∫⁻ p : E × E, ENNReal.ofReal (Ψ (f₁_n n p.1) (f₂_n n p.2) * j ‖p.1 - p.2‖) := fun n ↦ by
    simp only [rieszFunctional_def]
    exact (lintegral_prod _ (hm_n n).aemeasurable).symm
  have h_to_prod_lim : rieszFunctional Ψ j f₁ f₂ =
      ∫⁻ p : E × E, ENNReal.ofReal (Ψ (f₁ p.1) (f₂ p.2) * j ‖p.1 - p.2‖) := by
    simp only [rieszFunctional_def]
    exact (lintegral_prod _ hm_lim.aemeasurable).symm
  have hseq_mono : Monotone fun n : ℕ ↦ fun p : E × E ↦
      ENNReal.ofReal (Ψ (f₁_n n p.1) (f₂_n n p.2) * j ‖p.1 - p.2‖) := by
    intro m n hmn p
    refine ENNReal.ofReal_le_ofReal ?_
    have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have h1 : f₁_n m p.1 ≤ f₁_n n p.1 := by
      by_cases hx : p.1 ∈ Metric.ball (0 : E) (m + 1 : ℝ)
      · simp [f₁_n, hx, Metric.ball_subset_ball hmn' hx]
      · simp [f₁_n, hx, hf₁_n_nn n p.1]
    have h2 : f₂_n m p.2 ≤ f₂_n n p.2 := by
      by_cases hy : p.2 ∈ Metric.ball (0 : E) (m + 1 : ℝ)
      · simp [f₂_n, hy, Metric.ball_subset_ball hmn' hy]
      · simp [f₂_n, hy, hf₂_n_nn n p.2]
    have hΨ_le := (hsup.mono_left hvan (hf₁_n_nn m p.1) h1 (hf₂_n_nn m p.2)).trans
      (hsup.mono_right hvan (hf₁_n_nn n p.1) (hf₂_n_nn m p.2) h2)
    exact mul_le_mul_of_nonneg_right hΨ_le (hj.1 _ (norm_nonneg _))
  have h_sup_pt : ∀ p : E × E,
      (⨆ n : ℕ, ENNReal.ofReal (Ψ (f₁_n n p.1) (f₂_n n p.2) * j ‖p.1 - p.2‖)) =
        ENNReal.ofReal (Ψ (f₁ p.1) (f₂ p.2) * j ‖p.1 - p.2‖) := by
    intro p
    obtain ⟨N, hN⟩ := exists_nat_gt (max ‖p.1‖ ‖p.2‖)
    have hp1 : p.1 ∈ Metric.ball (0 : E) (N + 1 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_left ‖p.1‖ ‖p.2‖]
    have hp2 : p.2 ∈ Metric.ball (0 : E) (N + 1 : ℝ) := by
      rw [Metric.mem_ball, dist_zero_right]; linarith [le_max_right ‖p.1‖ ‖p.2‖]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · have hΨ_le := (hsup.mono_left hvan (hf₁_n_nn n p.1) (hf₁_n_le n p.1) (hf₂_n_nn n p.2)).trans
        (hsup.mono_right hvan (hc.2.2.1 p.1).1 (hf₂_n_nn n p.2) (hf₂_n_le n p.2))
      exact mul_le_mul_of_nonneg_right hΨ_le (hj.1 _ (norm_nonneg _))
    · have hval : Ψ (f₁_n N p.1) (f₂_n N p.2) = Ψ (f₁ p.1) (f₂ p.2) := by
        simp [f₁_n, f₂_n, hp1, hp2]
      rw [← hval]
      exact le_iSup (fun n ↦ ENNReal.ofReal (Ψ (f₁_n n p.1) (f₂_n n p.2) * j ‖p.1 - p.2‖)) N
  rw [h_to_prod_lim, ← lintegral_congr h_sup_pt, lintegral_iSup hm_n hseq_mono]
  refine iSup_le fun n ↦ ?_
  rw [← h_to_prod n]
  exact h_n_le n

/-- One-sided replacement inequality `J(f₁*, f₂*) ≤ J(k₁ • 1_{B₁}, f₂*)` for general H-Borel
supermodular integrands satisfying `(Ψ1)`, `(Ψ2)`, `(Ψ3)(i)`. -/
private theorem rieszFunctional_le_centeredBall_left_general [Nontrivial E] {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (_hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) := by
  obtain ⟨M, φ₂, Ψ_hat, hM, hφ₂0, hφ₂_mono, hφ₂_bounds, hΨh_comp,
    hΨh_van, hΨh_sup, hΨh_ac, hΨh_ray, hΨh_meas⟩ :=
    exists_mcshane_ray_extension hk₁ hk₂ hvan hsup hsub₁
  have hc_star := hc.schwarzSymm hk₁.le hk₂.le
  let B₁ := centeredBall E (l₁ / k₁)
  let b₁ : E → ℝ := B₁.indicator (fun _ ↦ k₁)
  have hb₁_meas : Measurable b₁ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hb₁_nn : ∀ x : E, 0 ≤ b₁ x := fun x ↦ by
    by_cases hx : x ∈ B₁ <;> simp [b₁, hx, hk₁.le]
  let g_n : ℕ → E → ℝ := fun n y ↦
    (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (schwarzSymm f₂) y
  have hg_n_m : ∀ n : ℕ, Measurable (g_n n) := fun _ ↦
    (measurable_schwarzSymm f₂).indicator isOpen_ball.measurableSet
  have hg_n_nn : ∀ n y, 0 ≤ g_n n y := fun _ y ↦
    Set.indicator_nonneg (fun z _ ↦ schwarzSymm_nonneg f₂ z) y
  have hg_n_le : ∀ n y, g_n n y ≤ schwarzSymm f₂ y := fun n y ↦ by
    by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
    · simp [g_n, hy]
    · simp [g_n, hy, schwarzSymm_nonneg f₂ y]
  have h_n_bound : ∀ n : ℕ,
      rieszFunctional Ψ j (schwarzSymm f₁) (g_n n) ≤ rieszFunctional Ψ j b₁ (g_n n) := by
    intro n
    let M' : ℝ := M + 1
    let l₂' : ℝ := M' * (volume (Metric.ball (0 : E) (n + 1 : ℝ))).toReal + 1
    have hM'_pos : 0 < M' := by linarith
    have hl₂'_pos : 0 < l₂' := by positivity
    have hvan_gn : VanishesAtInfinity (g_n n) := by
      refine ⟨hg_n_m n, hg_n_nn n, fun t ht ↦ ?_⟩
      have hsub : {y : E | t < g_n n y} ⊆ Metric.ball (0 : E) (n + 1 : ℝ) := by
        intro y hy; by_contra hnot
        simp only [mem_ofPred_eq, g_n, indicator_of_notMem hnot] at hy
        exact not_lt.mpr ht.le hy
      exact (measure_mono hsub).trans_lt measure_ball_lt_top
    have hgn_symm : schwarzSymm (g_n n) =ᵐ[volume] g_n n := by
      refine schwarzSymm_eq_self_of_radial_antitone hvan_gn
        (fun y ↦ (hg_n_le n y).trans (hc_star.2.2.2.1 y).2)
        (fun y₁ y₂ hy ↦ ?_)
      by_cases hy₂ : y₂ ∈ Metric.ball (0 : E) (n + 1 : ℝ)
      · have hy₁ : y₁ ∈ Metric.ball (0 : E) (n + 1 : ℝ) := by
          rw [Metric.mem_ball, dist_zero_right] at hy₂ ⊢; exact hy.trans_lt hy₂
        simp only [g_n, hy₁, hy₂, indicator_of_mem]
        have hfin₁ : TauCeti.schwarzRearrangement volume
            (fun z : E ↦ ENNReal.ofReal (f₂ z)) y₁ ≠ ⊤ :=
          ((schwarzRearrangement_ofReal_le_of_le_const (fun z ↦ (hc.2.2.2.1 z).2) y₁).trans_lt
            ENNReal.ofReal_lt_top).ne
        exact schwarzSymm_le_of_norm_le f₂ hy hfin₁
      · simp [g_n, hy₂, hg_n_nn n y₁]
    have hc_n : InConstraintSet k₁ l₁ M' l₂' f₁ (fun y : E ↦ φ₂ (g_n n y)) := by
      refine ⟨hc.1, measurable_comp_nondecreasing hφ₂_mono (hg_n_m n) (hg_n_nn n),
        hc.2.2.1, fun y ↦ ⟨(hφ₂_bounds _ (hg_n_nn n y)).1,
          (hφ₂_bounds _ (hg_n_nn n y)).2.trans (by linarith)⟩, hc.2.2.2.2.1, ?_⟩
      have hsub_supp : ∀ y : E,
          ENNReal.ofReal (φ₂ (g_n n y)) ≤
            (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (fun _ ↦ ENNReal.ofReal M') y := by
        intro y
        by_cases hy : y ∈ Metric.ball (0 : E) (n + 1 : ℝ)
        · simp only [hy, indicator_of_mem]
          exact ENNReal.ofReal_le_ofReal ((hφ₂_bounds _ (hg_n_nn n y)).2.trans (by linarith))
        · simp [g_n, hy, hφ₂0]
      calc (∫⁻ y : E, ENNReal.ofReal (φ₂ (g_n n y)))
          ≤ ∫⁻ y : E, (Metric.ball (0 : E) (n + 1 : ℝ)).indicator (fun _ ↦ ENNReal.ofReal M') y :=
            lintegral_mono hsub_supp
        _ = ENNReal.ofReal M' * volume (Metric.ball (0 : E) (n + 1 : ℝ)) := by
            rw [lintegral_indicator isOpen_ball.measurableSet, setLIntegral_const]
        _ ≤ ENNReal.ofReal l₂' := by
            rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
              ← ENNReal.ofReal_mul hM'_pos.le]
            exact ENNReal.ofReal_le_ofReal (by dsimp only [l₂']; linarith)
    have hcomp_ae : schwarzSymm (fun y : E ↦ φ₂ (g_n n y)) =ᵐ[volume]
        fun y : E ↦ φ₂ (g_n n y) :=
      (schwarzSymm_comp_ae_eq hφ₂0 hφ₂_mono hvan_gn
        (fun y ↦ (hg_n_le n y).trans (hc_star.2.2.2.1 y).2)).trans
        (hgn_symm.mono fun y hy ↦ by simp [hy])
    have h_eq_lhs : rieszFunctional Ψ j (schwarzSymm f₁) (g_n n) =
        rieszFunctional Ψ_hat j (schwarzSymm f₁) (schwarzSymm (fun y : E ↦ φ₂ (g_n n y))) := by
      rw [rieszFunctional_congr_ae (Ψ := Ψ_hat) (j := j) EventuallyEq.rfl hcomp_ae]
      simp only [rieszFunctional_def]
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [hΨh_comp (schwarzSymm_nonneg f₁ x) (hg_n_nn n y)]
      simp [min_eq_left (hc_star.2.2.1 x).2,
        min_eq_left ((hg_n_le n y).trans (hc_star.2.2.2.1 y).2)]
    have h_eq_rhs : rieszFunctional Ψ j b₁ (g_n n) =
        rieszFunctional Ψ_hat j b₁ (schwarzSymm (fun y : E ↦ φ₂ (g_n n y))) := by
      rw [rieszFunctional_congr_ae (Ψ := Ψ_hat) (j := j) EventuallyEq.rfl hcomp_ae]
      simp only [rieszFunctional_def]
      refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
      rw [hΨh_comp (hb₁_nn x) (hg_n_nn n y)]
      have hb₁_le : b₁ x ≤ k₁ := by by_cases hx : x ∈ B₁ <;> simp [b₁, hx, hk₁.le]
      simp [min_eq_left hb₁_le,
        min_eq_left ((hg_n_le n y).trans (hc_star.2.2.2.1 y).2)]
    rw [h_eq_lhs, h_eq_rhs]
    exact rieszFunctional_le_centeredBall_left_of_ray hk₁ hl₁ hM'_pos hl₂'_pos
      hΨh_meas hΨh_van hΨh_sup hΨh_ray hΨh_ac hj hc_n
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hj_meas : Measurable fun p : E × E ↦ j ‖p.1 - p.2‖ := by
    have : (fun p : E × E ↦ j ‖p.1 - p.2‖) = fun p : E × E ↦ j (max ‖p.1 - p.2‖ 0) :=
      funext fun p ↦ by rw [max_eq_left (norm_nonneg _)]
    rw [this]; exact hj_anti.measurable.comp (measurable_fst.sub measurable_snd).norm
  have h_pass_lim : ∀ (u : E → ℝ), Measurable u → (∀ x, 0 ≤ u x) →
      rieszFunctional Ψ j u (schwarzSymm f₂) =
        ⨆ n : ℕ, rieszFunctional Ψ j u (g_n n) := by
    intro u hu_m hu_nn
    have hm_n : ∀ n : ℕ, Measurable fun p : E × E ↦
        ENNReal.ofReal (Ψ (u p.1) (g_n n p.2) * j ‖p.1 - p.2‖) := fun n ↦
      ENNReal.measurable_ofReal.comp
        ((measurable_comp_nonneg_of_isBorelOnNonneg hborel hu_m (hg_n_m n) hu_nn (hg_n_nn n)).mul
          hj_meas)
    have hm_lim : Measurable fun p : E × E ↦
        ENNReal.ofReal (Ψ (u p.1) (schwarzSymm f₂ p.2) * j ‖p.1 - p.2‖) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_comp_nonneg_of_isBorelOnNonneg hborel hu_m (measurable_schwarzSymm f₂)
          hu_nn (schwarzSymm_nonneg f₂)).mul hj_meas)
    have hseq_mono : Monotone fun n : ℕ ↦ fun p : E × E ↦
        ENNReal.ofReal (Ψ (u p.1) (g_n n p.2) * j ‖p.1 - p.2‖) := by
      intro m n hmn p
      refine ENNReal.ofReal_le_ofReal ?_
      have hmn' : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have h2 : g_n m p.2 ≤ g_n n p.2 := by
        by_cases hy : p.2 ∈ Metric.ball (0 : E) (m + 1 : ℝ)
        · simp [g_n, hy, Metric.ball_subset_ball hmn' hy]
        · simp [g_n, hy, hg_n_nn n p.2]
      exact mul_le_mul_of_nonneg_right
        (hsup.mono_right hvan (hu_nn p.1) (hg_n_nn m p.2) h2) (hj.1 _ (norm_nonneg _))
    have h_sup_pt : ∀ p : E × E,
        (⨆ n : ℕ, ENNReal.ofReal (Ψ (u p.1) (g_n n p.2) * j ‖p.1 - p.2‖)) =
          ENNReal.ofReal (Ψ (u p.1) (schwarzSymm f₂ p.2) * j ‖p.1 - p.2‖) := by
      intro p
      obtain ⟨N, hN⟩ := exists_nat_gt ‖p.2‖
      have hp2 : p.2 ∈ Metric.ball (0 : E) (N + 1 : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · exact mul_le_mul_of_nonneg_right
          (hsup.mono_right hvan (hu_nn p.1) (hg_n_nn n p.2) (hg_n_le n p.2))
          (hj.1 _ (norm_nonneg _))
      · have hval : g_n N p.2 = schwarzSymm f₂ p.2 := by simp [g_n, hp2]
        rw [← hval]
        exact le_iSup (fun n ↦ ENNReal.ofReal (Ψ (u p.1) (g_n n p.2) * j ‖p.1 - p.2‖)) N
    simp only [rieszFunctional_def]
    rw [(lintegral_prod _ hm_lim.aemeasurable).symm, ← lintegral_congr h_sup_pt,
      lintegral_iSup hm_n hseq_mono]
    refine iSup_congr fun n ↦ ?_
    exact lintegral_prod _ (hm_n n).aemeasurable
  rw [h_pass_lim (schwarzSymm f₁) (measurable_schwarzSymm f₁) (schwarzSymm_nonneg f₁),
    h_pass_lim b₁ hb₁_meas hb₁_nn]
  exact iSup_mono h_n_bound

/-- One-sided replacement inequality `J(k₁ • 1_{B₁}, f₂*) ≤ J(k₁ • 1_{B₁}, k₂ • 1_{B₂})` for
general H-Borel supermodular integrands satisfying `(Ψ1)`, `(Ψ2)`, `(Ψ3)(ii)`. -/
private theorem rieszFunctional_le_centeredBall_right_general [Nontrivial E] {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₂ : SubhomogeneousSecondDiff Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  let b₁ : E → ℝ := (centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)
  let b₂ : E → ℝ := (centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)
  have hb₁_meas : Measurable b₁ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hb₂_meas : Measurable b₂ := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hb₁_nn : ∀ x : E, 0 ≤ b₁ x := fun x ↦ by
    by_cases hx : x ∈ centeredBall E (l₁ / k₁) <;> simp [b₁, hx, hk₁.le]
  have hb₂_nn : ∀ x : E, 0 ≤ b₂ x := fun x ↦ by
    by_cases hx : x ∈ centeredBall E (l₂ / k₂) <;> simp [b₂, hx, hk₂.le]
  have hj_anti : Antitone fun r : ℝ ↦ j (max r 0) := fun a b hab ↦
    hj.2 (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hΨ_meas : Measurable fun p : ℝ × ℝ ↦ Ψ (max p.1 0) (max p.2 0) :=
    measurable_nonneg_prod_of_isBorelOnNonneg hborel
  rw [rieszFunctional_swap Ψ j b₁ (schwarzSymm f₂) hb₁_meas (measurable_schwarzSymm f₂)
      hb₁_nn (schwarzSymm_nonneg f₂) hΨ_meas hj_anti.measurable,
    rieszFunctional_swap Ψ j b₁ b₂ hb₁_meas hb₂_meas hb₁_nn hb₂_nn hΨ_meas hj_anti.measurable]
  have hc_balls := centeredBall_indicators_mem_constraintSet (E := E) hk₁ hl₁ hk₂ hl₂
  have hc_swap : InConstraintSet k₂ l₂ k₁ l₁ f₂ b₁ :=
    ⟨hc.2.1, hc_balls.1, hc.2.2.2.1, hc_balls.2.2.1, hc.2.2.2.2.2, hc_balls.2.2.2.2.1⟩
  have hborel_swap : IsBorelOnNonneg (fun a b ↦ Ψ b a) := by
    let s_nonneg : Set (ℝ × ℝ) := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)
    exact hborel.comp
      (((measurable_snd.comp measurable_subtype_coe).prodMk
        (measurable_fst.comp measurable_subtype_coe)).codRestrict
          (s := s_nonneg) fun p ↦ ⟨p.2.2, p.2.1⟩)
  have hvan_swap : VanishesAtHyperplanes (fun a b ↦ Ψ b a) := ⟨hvan.2, hvan.1⟩
  have hsup_swap : IsSupermodular (fun a b ↦ Ψ b a) := fun a b c d ha hab hc hcd ↦ by
    have h := hsup hc hcd ha hab; linarith
  have hsub_swap : SubhomogeneousFirstDiff (fun a b ↦ Ψ b a) := fun x b₁ b₂ t hx hb₁ hb₂ ht₀ ht₁ ↦
    hsub₂ hx hb₁ hb₂ ht₀ ht₁
  have hres := rieszFunctional_le_centeredBall_left_general hk₂ hl₂ hk₁ hl₁ hborel_swap
    hvan_swap hsup_swap hsub_swap hj hc_swap
  simpa only [b₁, schwarzSymm_centeredBall_indicator hk₁ hl₁] using hres

/-- **Main Result (Section 3, Parts 2 and 3)**: for any H-Borel integrand `Ψ : ℝ → ℝ → ℝ`
satisfying `(Ψ1)` (`VanishesAtHyperplanes`), `(Ψ2)` (`IsSupermodular`), `(Ψ3)(i)`
(`SubhomogeneousFirstDiff`), and `(Ψ3)(ii)` (`SubhomogeneousSecondDiff`), any Riesz kernel `j`
(`IsRieszKernel j`), any `k₁, l₁, k₂, l₂ > 0`, and any `(f₁, f₂) ∈ InConstraintSet k₁ l₁ k₂ l₂`,
$$J(f_1, f_2) \le J(k_1 \mathbf{1}_{B_1}, k_2 \mathbf{1}_{B_2}),$$
where $B_1$ and $B_2$ are the centered open balls of volumes $\ell_1 / k_1$ and $\ell_2 / k_2$. -/
theorem rieszFunctional_le_centeredBalls [Nontrivial E] {k₁ l₁ k₂ l₂ : ℝ}
    (hk₁ : 0 < k₁) (hl₁ : 0 < l₁) (hk₂ : 0 < k₂) (hl₂ : 0 < l₂)
    {Ψ : ℝ → ℝ → ℝ} (hborel : IsBorelOnNonneg Ψ)
    (hvan : VanishesAtHyperplanes Ψ) (hsup : IsSupermodular Ψ)
    (hsub₁ : SubhomogeneousFirstDiff Ψ) (hsub₂ : SubhomogeneousSecondDiff Ψ)
    {j : ℝ → ℝ} (hj : IsRieszKernel j) {f₁ f₂ : E → ℝ}
    (hc : InConstraintSet k₁ l₁ k₂ l₂ f₁ f₂) :
    rieszFunctional Ψ j f₁ f₂ ≤
      rieszFunctional Ψ j
        ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
        ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) := by
  calc rieszFunctional Ψ j f₁ f₂
      ≤ rieszFunctional Ψ j (schwarzSymm f₁) (schwarzSymm f₂) :=
        rieszFunctional_le_schwarzRearrangement_general hk₁ hk₂ hborel hvan hsup hj hc
    _ ≤ rieszFunctional Ψ j
          ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁)) (schwarzSymm f₂) :=
        rieszFunctional_le_centeredBall_left_general hk₁ hl₁ hk₂ hl₂ hborel hvan hsup hsub₁ hj hc
    _ ≤ rieszFunctional Ψ j
          ((centeredBall E (l₁ / k₁)).indicator (fun _ ↦ k₁))
          ((centeredBall E (l₂ / k₂)).indicator (fun _ ↦ k₂)) :=
        rieszFunctional_le_centeredBall_right_general hk₁ hl₁ hk₂ hl₂ hborel hvan hsup hsub₂ hj hc

end AmbientEuclidean

end GeneralSupermodularIntegrands

end Papers.arxiv_0903_2821
