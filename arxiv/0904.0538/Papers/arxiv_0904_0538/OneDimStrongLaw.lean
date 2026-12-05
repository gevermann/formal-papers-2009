module

public import Papers.arxiv_0904_0538.OneDimComplete

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.StrongLaw
import Papers.arxiv_0904_0538.WeakLaw

/-!
# One-Dimensional Cesàro Strong Law

Almost-sure $(C, \alpha)$-summability ($0 < \alpha \le 1$) for i.i.d. real random variables
(Theorem 1.1, `\label{asconv}`, `main.tex` lines 292–299) from Allan Gut and Ulrich Stadtmüller,
*Cesàro summation for random fields* (`arXiv:0904.0538v1`, Section 1), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_ae_of_integrable`: sufficiency of
  $\mathbb{E}|X_0|^{1/\alpha} < \infty$ and $\mathbb{E}[X_0] = \mu$ for almost-sure
  $(C, \alpha)$-summability to $\mu$ ($0 < \alpha \le 1$), combining complete convergence for
  $0 < \alpha < 1 / 2$, Kolmogorov's strong law at $\alpha = 1$, and product-space symmetrization,
  diagonal tail truncation, von Bahr–Esseen $L^p$ bounds, iterated Hoffmann–Jørgensen
  inequalities, and desymmetrization via the Cesàro weak law for $1 / 2 \le \alpha < 1$.
* `Papers.«arxiv-0904.0538».tendsto_div_cesaroCoeff_zero_of_isCesaroSummable1D`: deterministic
  Cesàro inversion rate bound $x_n / A_n^\alpha \to 0$ from $(C, \alpha)$-summability.
* `Papers.«arxiv-0904.0538».integrable_rpow_of_ae_exists_cesaroMean1D`: necessity of
  $\mathbb{E}|X_0|^{1/\alpha} < \infty$ from almost-sure $(C, \alpha)$-summability via the second
  Borel–Cantelli lemma and layercake integration.
* `Papers.«arxiv-0904.0538».integrable_rpow_and_integral_of_cesaroMean1D_tendsto_ae`,
  `Papers.«arxiv-0904.0538».cesaroMean1D_tendsto_ae_iff`,
  `Papers.«arxiv-0904.0538».ae_exists_cesaroMean1D_iff`,
  `Papers.«arxiv-0904.0538».exists_cesaroMean1D_tendsto_ae_iff`: full and existential
  equivalences for Theorem 1.1 (`\label{asconv}`).

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 1):
* Theorem 1.1 (`\label{asconv}`, lines 292–299): `cesaroMean1D_tendsto_ae_of_integrable`,
  `tendsto_div_cesaroCoeff_zero_of_isCesaroSummable1D`,
  `integrable_rpow_of_ae_exists_cesaroMean1D`,
  `integrable_rpow_and_integral_of_cesaroMean1D_tendsto_ae`,
  `cesaroMean1D_tendsto_ae_iff`, `ae_exists_cesaroMean1D_iff`,
  `exists_cesaroMean1D_tendsto_ae_iff`.

## Formalization notes

* **Index origin in Theorem 1.1 (`main.tex` lines 288, 293, 296)**: The prose writes
  $\{X_k,\, k \ge 1\}$ while the Cesàro sum in line 296 starts at $k = 0$; `X` is indexed by `ℕ`
  starting at `0`.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Diagonal Truncation and Iterated Hoffmann–Jørgensen Bounds -/

private lemma summable_tail_rpow_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α c : ℝ} (hα0 : 0 < α) (hc : 0 < c)
    {W₀ : Ω → ℝ} (hmom : Integrable (fun ω ↦ |W₀ ω| ^ (1 / α)) P) :
    Summable (fun k : ℕ ↦ P.real {ω | c * ((k : ℝ) + 1) ^ α < |W₀ ω|}) := by
  let Z' : Ω → ℝ := hmom.aemeasurable.mk (fun ω ↦ |W₀ ω| ^ (1 / α))
  have hZ'_meas : Measurable Z' := hmom.aemeasurable.measurable_mk
  have hZ'_ae : (fun ω ↦ |W₀ ω| ^ (1 / α)) =ᵐ[P] Z' := hmom.aemeasurable.ae_eq_mk
  have hZ'_lint : ∫⁻ ω, ENNReal.ofReal (Z' ω) ∂P < ⊤ := (hmom.congr hZ'_ae).lintegral_lt_top
  let a : ℕ → ℝ := fun k ↦ c ^ (1 / α) * (k : ℝ)
  have hdisj : Pairwise fun i j ↦ Disjoint (Ioc (a i) (a (i + 1))) (Ioc (a j) (a (j + 1))) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hle : a (i + 1) ≤ a j := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.succ_le_of_lt hlt) (by positivity)
      linarith [ht1.2, ht2.1]
    · refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hle : a (j + 1) ≤ a i := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.succ_le_of_lt hgt) (by positivity)
      linarith [ht1.1, ht2.2]
  have hsub_Ioi : (⋃ k : ℕ, Ioc (a k) (a (k + 1))) ⊆ Ioi (0 : ℝ) :=
    iUnion_subset fun k _ ht ↦ lt_of_le_of_lt (by dsimp [a]; positivity) ht.1
  have hstep : ∀ k : ℕ,
      ENNReal.ofReal (c ^ (1 / α)) * P {ω | c * ((k : ℝ) + 1) ^ α < |W₀ ω|} ≤
        ∫⁻ t in Ioc (a k) (a (k + 1)), P {ω | t < Z' ω} := fun k ↦ by
    have hvol : volume (Ioc (a k) (a (k + 1))) = ENNReal.ofReal (c ^ (1 / α)) := by
      rw [Real.volume_Ioc]; dsimp [a]; rw [Nat.cast_add_one]; congr 1; ring
    rw [← hvol, mul_comm, ← setLIntegral_const (μ := volume) (s := Ioc (a k) (a (k + 1)))
      (c := P {ω | c * ((k : ℝ) + 1) ^ α < |W₀ ω|})]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
    calc P {ω | c * ((k : ℝ) + 1) ^ α < |W₀ ω|}
        ≤ P {ω | t < |W₀ ω| ^ (1 / α)} := measure_mono fun ω hω ↦ ?_
      _ = P {ω | t < Z' ω} := measure_congr (hZ'_ae.mono fun ω h ↦ by
          simp only [mem_ofPred_eq]; dsimp only at h; rw [h])
    have ht_pos : 0 < t := lt_of_le_of_lt (by dsimp [a]; positivity) ht.1
    have ht_le : t ≤ c ^ (1 / α) * ((k : ℝ) + 1) := by
      simpa [a, Nat.cast_add_one] using ht.2
    have h1 := Real.rpow_le_rpow ht_pos.le ht_le hα0.le
    have ha1 : (c ^ (1 / α) * ((k : ℝ) + 1)) ^ α = c * ((k : ℝ) + 1) ^ α := by
      rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (by positivity),
        ← Real.rpow_mul hc.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    rw [ha1] at h1
    have hlt_rpow : t ^ α < |W₀ ω| := h1.trans_lt hω
    have hr := Real.rpow_lt_rpow (Real.rpow_nonneg ht_pos.le α) hlt_rpow (one_div_pos.mpr hα0)
    rwa [← Real.rpow_mul ht_pos.le, mul_one_div_cancel hα0.ne', Real.rpow_one] at hr
  have htsum_lt : ∑' k : ℕ, P {ω | c * ((k : ℝ) + 1) ^ α < |W₀ ω|} < ⊤ := by
    have hmul_lt : ENNReal.ofReal (c ^ (1 / α)) *
        ∑' k : ℕ, P {ω | c * ((k : ℝ) + 1) ^ α < |W₀ ω|} < ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      refine lt_of_le_of_lt ((tsum_le_tsum hstep).trans_eq
        (lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj _).symm) ?_
      refine lt_of_le_of_lt (lintegral_mono_set hsub_Ioi) ?_
      rwa [← lintegral_eq_lintegral_meas_lt P
        (hZ'_ae.symm.mono fun _ h ↦ h ▸ Real.rpow_nonneg (abs_nonneg _) _) hZ'_meas.aemeasurable]
    have hc_ne : ENNReal.ofReal (c ^ (1 / α)) ≠ 0 := by
      have hc_pos : 0 < c ^ (1 / α) := Real.rpow_pos_of_pos hc _
      exact (ENNReal.ofReal_pos.mpr hc_pos).ne'
    rcases ENNReal.mul_lt_top_iff.mp hmul_lt with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hc_ne
    · simp [h0]
  exact (tsum_measure_ne_top_iff_summable_measureReal _).mp htsum_lt.ne

private lemma exists_monotone_tendsto_atTop_summable_diag
    {u : ℕ → ℕ → ℝ} (hu_nn : ∀ m k, 0 ≤ u m k) (hu_sum : ∀ m, Summable (u m)) :
    ∃ m : ℕ → ℕ, Monotone m ∧ Tendsto m atTop atTop ∧ Summable (fun k ↦ u (m k) k) := by
  classical
  have htail_ex : ∀ M : ℕ, ∃ N : ℕ, ∑' j : ℕ, u M (j + N) ≤ (1 / 2 : ℝ) ^ M := by
    intro M
    have heq : (fun N : ℕ ↦ ∑' j : ℕ, u M (j + N)) =
        fun N : ℕ ↦ (∑' i, u M i) - ∑ i ∈ Finset.range N, u M i := funext fun N ↦
      eq_sub_of_add_eq' ((hu_sum M).sum_add_tsum_nat_add N)
    have hlim : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, u M (j + N)) atTop (𝓝 0) := by
      rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' i, u M i)).sub (hu_sum M).hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually
      (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ M)))
    have hball : |∑' j : ℕ, u M (j + N)| < (1 / 2 : ℝ) ^ M := by
      simpa [Real.dist_eq] using hN N le_rfl
    exact ⟨N, (le_abs_self _).trans hball.le⟩
  let K : ℕ → ℕ := Nat.rec 0 fun r prev ↦ max (prev + 1) (Nat.find (htail_ex (r + 1)))
  have hK0 : K 0 = 0 := rfl
  have hK_strict : StrictMono K := strictMono_nat_of_lt_succ fun r ↦
    show K r < max (K r + 1) (Nat.find (htail_ex (r + 1))) from
      lt_of_lt_of_le (Nat.lt_succ_self (K r)) (le_max_left _ _)
  have hK_tail : ∀ M ≥ 1, ∑' j : ℕ, u M (j + K M) ≤ (1 / 2 : ℝ) ^ M := by
    intro M hM; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hM
    let N₀ := Nat.find (htail_ex (r + 1))
    have hle_K : N₀ ≤ K (r + 1) := le_max_right _ _
    have hsum2 : Summable (fun j : ℕ ↦ u (r + 1) (j + N₀)) :=
      (summable_nat_add_iff N₀).mpr (hu_sum (r + 1))
    refine le_trans ?_ (Nat.find_spec (htail_ex (r + 1)))
    rw [← Summable.sum_add_tsum_nat_add (K (r + 1) - N₀) hsum2]
    have heq_s : (fun j : ℕ ↦ u (r + 1) (j + (K (r + 1) - N₀) + N₀)) =
        fun j : ℕ ↦ u (r + 1) (j + K (r + 1)) := funext fun j ↦ by congr 1; omega
    rw [heq_s]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ hu_nn _ _)
  let S_idx (k : ℕ) : Finset ℕ :=
    @Finset.filter ℕ (fun r ↦ K r ≤ k) (fun r ↦ Nat.decLe (K r) k) (Finset.range (k + 1))
  have hS_nonempty : ∀ k, (S_idx k).Nonempty := fun k ↦
    ⟨0, (@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k) _ _).mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ k), by simp [hK0]⟩⟩
  let m : ℕ → ℕ := fun k ↦ (S_idx k).max' (hS_nonempty k)
  have hm_le : ∀ k, K (m k) ≤ k := fun k ↦
    ((@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k) _ _).mp
      (Finset.max'_mem (S_idx k) (hS_nonempty k))).2
  have hm_mono : Monotone m := fun k₁ k₂ hk ↦
    Finset.max'_le (S_idx k₁) (hS_nonempty k₁) (m k₂) fun r hr ↦ by
      have hr' := (@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k₁) _ _).mp hr
      exact Finset.le_max' (S_idx k₂) r
        ((@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k₂) _ _).mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr'.1; omega), hr'.2.trans hk⟩)
  have hm_lim : Tendsto m atTop atTop := Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨K M, fun k hk ↦
    Finset.le_max' (S_idx k) M
      ((@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k) _ _).mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hK_strict.id_le M).trans hk)), hk⟩)⟩
  have hm_lt_succ : ∀ k, k < K (m k + 1) := by
    intro k; by_contra hle; push Not at hle
    have h1 : m k + 1 ≤ m k := Finset.le_max' (S_idx k) (m k + 1)
      ((@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k) _ _).mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hK_strict.id_le (m k + 1)).trans hle)), hle⟩)
    omega
  have hm_eq_on_Ico : ∀ M k, k ∈ Finset.Ico (K M) (K (M + 1)) → m k = M := by
    intro M k hk; obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hge : M ≤ m k := Finset.le_max' (S_idx k) M
      ((@Finset.mem_filter ℕ _ (fun r ↦ Nat.decLe (K r) k) _ _).mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hK_strict.id_le M).trans hk1)), hk1⟩)
    have hlt : m k < M + 1 := by
      by_contra hnot; push Not at hnot
      have hK_le := (hK_strict.monotone hnot).trans (hm_le k); omega
    omega
  refine ⟨m, hm_mono, hm_lim, summable_of_sum_range_le (fun k ↦ hu_nn (m k) k)
    (c := (∑' j, u 0 j) + 2) fun N ↦ ?_⟩
  have hcov : Finset.range N ⊆
      (Finset.range N).biUnion (fun M ↦ Finset.Ico (K M) (K (M + 1))) := fun k hk ↦
    Finset.mem_biUnion.mpr ⟨m k, Finset.mem_range.mpr
      (((hK_strict.id_le (m k)).trans (hm_le k)).trans_lt (Finset.mem_range.mp hk)),
      Finset.mem_Ico.mpr ⟨hm_le k, hm_lt_succ k⟩⟩
  have hblock : ∀ M : ℕ, ∑ k ∈ Finset.Ico (K M) (K (M + 1)), u (m k) k ≤
      if M = 0 then ∑' j, u 0 j else (1 / 2 : ℝ) ^ M := fun M ↦ by
    have hset : Finset.Ico (K M) (K (M + 1)) =
        (Finset.range (K (M + 1) - K M)).image (· + K M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - K M, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
    have hrew : ∑ k ∈ Finset.Ico (K M) (K (M + 1)), u (m k) k =
        ∑ j ∈ Finset.range (K (M + 1) - K M), u M (j + K M) := by
      rw [hset, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hm_eq_on_Ico M (j + K M) (hset ▸ Finset.mem_image_of_mem _ hj)]
    rw [hrew]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp only [↓reduceIte, hK0, add_zero]; exact (hu_sum 0).sum_le_tsum _ fun j _ ↦ hu_nn 0 j
    · rw [ite_eq_right fun h ↦ absurd h hM.ne']
      exact (((summable_nat_add_iff (K M)).mpr (hu_sum M)).sum_le_tsum _
        fun j _ ↦ hu_nn M (j + K M)).trans (hK_tail M hM)
  have hdisj_Ico : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, a ≠ b →
      Disjoint (Finset.Ico (K a) (K (a + 1))) (Finset.Ico (K b) (K (b + 1))) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_Ico.mp hk1
    have h2 := Finset.mem_Ico.mp hk2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hle : K (a + 1) ≤ K b := hK_strict.monotone (Nat.succ_le_of_lt hlt); omega
    · have hle : K (b + 1) ≤ K a := hK_strict.monotone (Nat.succ_le_of_lt hgt); omega
  calc ∑ k ∈ Finset.range N, u (m k) k
      ≤ ∑ k ∈ (Finset.range N).biUnion (fun M ↦ Finset.Ico (K M) (K (M + 1))), u (m k) k :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun k _ _ ↦ hu_nn (m k) k
    _ = ∑ M ∈ Finset.range N, ∑ k ∈ Finset.Ico (K M) (K (M + 1)), u (m k) k :=
        Finset.sum_biUnion hdisj_Ico
    _ ≤ ∑ M ∈ Finset.range N, (if M = 0 then ∑' j, u 0 j else (1 / 2 : ℝ) ^ M) :=
        Finset.sum_le_sum fun M _ ↦ hblock M
    _ ≤ (∑' j, u 0 j) + 2 := by
        cases N with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty]
          exact add_nonneg (tsum_nonneg fun j ↦ hu_nn 0 j) zero_le_two
        | succ n =>
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          rw [add_comm _ (∑' j, u 0 j)]
          refine add_le_add (le_rfl : (∑' j, u 0 j) ≤ ∑' j, u 0 j) ?_
          have h1 := sum_geometric_two_le n
          have h2 : ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1)) ≤
              ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) :=
            Finset.sum_le_sum fun k _ ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Nat.le_succ k)
          linarith

private lemma iter_hoffmannJorgensen_symm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Fin n → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P) (hZ_ind : iIndepFun Z P)
    (hZ_symm : ∀ i, P.map (Z i) = P.map (-Z i)) {s : ℝ} (hs : 0 ≤ s)
    (hZ_bdd : ∀ i ω, |Z i ω| ≤ s) (t₀ : ℝ) (r : ℕ) :
    P.real {ω | (2 : ℝ) ^ r * t₀ + ((2 : ℝ) ^ r - 1) * s < |∑ i : Fin n, Z i ω|} ≤
      (8 : ℝ) ^ (2 ^ r - 1) * (P.real {ω | t₀ < |∑ i : Fin n, Z i ω|}) ^ (2 ^ r) := by
  have : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  have hs_zero : P.real {ω | s < maxSingleNorm Z ω} = 0 := by
    have hemp : {ω | s < maxSingleNorm Z ω} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
      not_lt_of_ge (maxSingleNorm_le_iff.mpr ⟨hs, fun i ↦ by
        simpa [Real.norm_eq_abs] using hZ_bdd i ω⟩) hω
    rw [hemp, measureReal_empty]
  induction r with
  | zero => simp
  | succ r ih =>
    let t_r : ℝ := (2 : ℝ) ^ r * t₀ + ((2 : ℝ) ^ r - 1) * s
    have ht_succ : (2 : ℝ) ^ (r + 1) * t₀ + ((2 : ℝ) ^ (r + 1) - 1) * s = 2 * t_r + s := by
      dsimp [t_r]; rw [pow_succ]; ring
    rw [ht_succ]
    have hhj := measureReal_norm_sum_gt_two_mul_add_le_of_symm hZ_meas hZ_ind hZ_symm t_r s
    simp only [Real.norm_eq_abs, hs_zero, zero_add] at hhj
    have hpow : (P.real {ω | t_r < |∑ i : Fin n, Z i ω|}) ^ 2 ≤
        ((8 : ℝ) ^ (2 ^ r - 1) * (P.real {ω | t₀ < |∑ i : Fin n, Z i ω|}) ^ (2 ^ r)) ^ 2 :=
      pow_le_pow_left₀ measureReal_nonneg ih 2
    refine hhj.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans_eq ?_)
    rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul, mul_comm (2 ^ r - 1) 2, ← pow_succ']
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 2 * (2 ^ r - 1) + 1 = 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
    have h3 : 2 ^ r * 2 = 2 ^ (r + 1) := by rw [pow_succ]
    rw [h2, h3]

private lemma integral_eq_zero_of_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} (hf_int : Integrable f P) (hsymm : P.map f = P.map (-f)) :
    ∫ ω, f ω ∂P = 0 := by
  have hid : IdentDistrib f (-f) P P := ⟨hf_int.aemeasurable, hf_int.aemeasurable.neg, hsymm⟩
  have h1 : ∫ ω, f ω ∂P = ∫ ω, (-f) ω ∂P := hid.integral_eq
  rw [show (∫ ω, (-f) ω ∂P) = -∫ ω, f ω ∂P from integral_neg f] at h1
  linarith

/-! ### 2. Symmetric Case for $1 / 2 \le \alpha < 1$ and Sufficiency of Theorem 1.1 -/

private lemma cesaroMean1D_tendsto_ae_zero_symm_of_half_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1)
    {W : ℕ → Ω → ℝ} {W₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (W k) W₀ P P)
    (hind : iIndepFun W P) (hsymm : ∀ k, P.map (W k) = P.map (-W k))
    (hmom : Integrable (fun ω ↦ |W₀ ω| ^ (1 / α)) P) :
    ∀ᵐ ω ∂P, Tendsto (cesaroMean1D α (fun k ↦ W k ω)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hα0 : 0 < α := by linarith
  have hα1 : α ≤ 1 := hα_hi.le
  let p : ℝ := 1 / α
  have hp1 : 1 < p := (one_lt_div hα0).mpr hα_hi
  have hp2 : p ≤ 2 := (div_le_iff₀ hα0).mpr (by linarith)
  have hp_pos : 0 < p := by linarith
  obtain ⟨m, hm_mono, hm_lim, hm_sum⟩ := exists_monotone_tendsto_atTop_summable_diag
    (u := fun r k ↦ P.real {ω | (1 / ((r : ℝ) + 1)) * ((k : ℝ) + 1) ^ α < |W₀ ω|})
    (fun _ _ ↦ measureReal_nonneg)
    (fun r ↦ summable_tail_rpow_succ hα0 (by positivity) hmom)
  let η : ℕ → ℝ := fun k ↦ 1 / ((m k : ℝ) + 1)
  have hη_pos : ∀ k, 0 < η k := fun _ ↦ by positivity
  have hη_anti : Antitone η := fun k₁ k₂ hk ↦
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (hm_mono hk) 1)
  have hη_lim : Tendsto η atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop.comp hm_lim))).congr
      fun k ↦ by simp [η]
  let W' : ℕ → Ω → ℝ := fun k ω ↦ if |W k ω| ≤ η k * ((k : ℝ) + 1) ^ α then W k ω else 0
  have hae_eq : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, W' k ω = W k ω := by
    have hsum' : Summable (fun k : ℕ ↦ P.real {ω | η k * ((k : ℝ) + 1) ^ α < |W k ω|}) :=
      hm_sum.congr fun k ↦ by
        have hm_set : MeasurableSet {x : ℝ | η k * ((k : ℝ) + 1) ^ α < |x|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        simpa [η, measureReal_def] using
          congrArg ENNReal.toReal ((hident k).symm.measure_mem_eq hm_set)
    filter_upwards [ae_not_frequently_of_summable hsum'] with ω hω
    simp only [Filter.frequently_atTop, not_exists, not_forall, not_and] at hω
    obtain ⟨K₀, hK₀⟩ := hω
    exact eventually_atTop.mpr
      ⟨K₀, fun k hk ↦ ite_eq_left_iff.mpr fun hn ↦ absurd (not_le.mp hn) (hK₀ k hk)⟩
  obtain ⟨c₁, _, hc₁, _, hc⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  obtain ⟨_, a₂, ha₁_tmp, ha₁₂, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hα0
  have ha₂_pos : 0 < a₂ := ha₁_tmp.trans_le ha₁₂
  let w : ℕ → ℕ → ℝ := fun n k ↦ cesaroCoeff (α - 1) (n - k) / cesaroCoeff α n
  have hw_pos : ∀ n k, 0 < w n k := fun n k ↦
    div_pos (cesaroCoeff_pos (by linarith) (n - k)) (cesaroCoeff_pos (by linarith) n)
  have hpref_lim : ∀ K₀ (y : ℕ → ℝ),
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range K₀, w n k * y k) atTop (𝓝 0) := by
    intro K₀ y
    induction Finset.range K₀ using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      simpa using ((tendsto_cesaroWeight_zero hα0 hα1 k).mul_const (y k)).add ih
  let C_b : ℝ := 2 * max 1 a₂ / c₁
  have hCb_pos : 0 < C_b := by positivity
  let M_p : ℝ := ∫ ω, |W₀ ω| ^ p ∂P
  have hMp_nn : 0 ≤ M_p := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hvp : ∃ C_v q : ℝ, 0 < C_v ∧ 0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (2 - p) * (∑ k ∈ Finset.range (n + 1), (w n k) ^ p) * M_p ≤
        C_v * (n : ℝ) ^ (-q) := by
    have hrew : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (w n k) ^ p =
        (1 + ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ p) /
          (cesaroCoeff α n) ^ p := fun n ↦ by
      rw [← Finset.sum_range_reflect (fun k ↦ (w n k) ^ p) (n + 1)]
      have hcongr : ∑ k ∈ Finset.range (n + 1), (w n (n + 1 - 1 - k)) ^ p =
          ∑ k ∈ Finset.range (n + 1), (cesaroCoeff (α - 1) k / cesaroCoeff α n) ^ p :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          dsimp [w]; rw [show n - (n - k) = k by omega]
      rw [hcongr, Finset.sum_range_succ', cesaroCoeff_zero]
      have hdiv : ∀ k, (cesaroCoeff (α - 1) k / cesaroCoeff α n) ^ p =
          (cesaroCoeff (α - 1) k) ^ p / (cesaroCoeff α n) ^ p := fun k ↦
        Real.div_rpow (cesaroCoeff_nonneg (by linarith) _) (cesaroCoeff_nonneg (by linarith) _) p
      simp_rw [hdiv, ← Finset.sum_div]
      rw [Real.div_rpow zero_le_one (cesaroCoeff_nonneg (by linarith) n), Real.one_rpow]
      rw [sum_Icc_eq_sum_range]; ring
    have hden : ∀ n : ℕ, 1 ≤ n → c₁ ^ p * (n : ℝ) ≤ (cesaroCoeff α n) ^ p := fun n hn ↦ by
      have h1 := Real.rpow_le_rpow (by positivity) (hc n hn).1 hp_pos.le
      rwa [Real.mul_rpow hc₁.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hα0.ne', Real.rpow_one] at h1
    have hterm : ∀ j : ℕ, 1 ≤ j →
        (cesaroCoeff (α - 1) j) ^ p ≤ a₂ ^ p * (j : ℝ) ^ (-(1 / α - 1)) := fun j hj ↦ by
      have h1 := Real.rpow_le_rpow (cesaroCoeff_nonneg (by linarith) j) (ha j hj).2 hp_pos.le
      rw [Real.mul_rpow ha₂_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      refine h1.trans_eq ?_; congr 2; dsimp [p]; field_simp [hα0.ne']; ring
    have hfrom_sum : ∀ {A q : ℝ}, 0 < A → 0 < q →
        (∀ n : ℕ, 1 ≤ n → 1 + ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ p ≤
          A * (n : ℝ) ^ (1 - q)) →
        ∃ C_v q' : ℝ, 0 < C_v ∧ 0 < q' ∧ ∀ n : ℕ, 1 ≤ n →
          (2 : ℝ) ^ (2 - p) * (∑ k ∈ Finset.range (n + 1), (w n k) ^ p) * M_p ≤
            C_v * (n : ℝ) ^ (-q') := by
      intro A q hA hq hA_bound
      refine ⟨(2 : ℝ) ^ (2 - p) * (A / c₁ ^ p) * (M_p + 1), q, by positivity, hq, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hdiv : ∑ k ∈ Finset.range (n + 1), (w n k) ^ p ≤ (A / c₁ ^ p) * (n : ℝ) ^ (-q) := by
        rw [hrew n, div_le_iff₀ (Real.rpow_pos_of_pos (cesaroCoeff_pos (by linarith) n) _)]
        calc 1 + ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ p
            ≤ A * (n : ℝ) ^ (1 - q) := hA_bound n hn
          _ = ((A / c₁ ^ p) * (n : ℝ) ^ (-q)) * (c₁ ^ p * (n : ℝ)) := by
              have heq : (n : ℝ) ^ (-q) * (n : ℝ) = (n : ℝ) ^ (1 - q) := by
                conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
                rw [← Real.rpow_add hn_pos]; congr 1; ring
              rw [← heq]; field_simp [hc₁.ne']
          _ ≤ ((A / c₁ ^ p) * (n : ℝ) ^ (-q)) * (cesaroCoeff α n) ^ p :=
              mul_le_mul_of_nonneg_left (hden n hn) (by positivity)
      calc (2 : ℝ) ^ (2 - p) * (∑ k ∈ Finset.range (n + 1), (w n k) ^ p) * M_p
          ≤ (2 : ℝ) ^ (2 - p) * ((A / c₁ ^ p) * (n : ℝ) ^ (-q)) * (M_p + 1) := by
            gcongr; linarith
        _ = (2 : ℝ) ^ (2 - p) * (A / c₁ ^ p) * (M_p + 1) * (n : ℝ) ^ (-q) := by ring
    rcases hα_lo.eq_or_lt with rfl | hgt
    · refine hfrom_sum (A := 1 + 8 * a₂ ^ p) (q := 3 / 4) (by positivity) (by norm_num)
        fun n hn ↦ ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have hsum_j : ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (1 / 2 - 1) j) ^ p ≤
          8 * a₂ ^ p * (n : ℝ) ^ (1 / 4 : ℝ) := by
        refine (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).1).trans ?_
        rw [← Finset.mul_sum]
        have hinv : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) ^ (-(1 / (1 / 2 : ℝ) - 1)) =
            ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [show -(1 / (1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one]
        rw [hinv]
        have hle := (sum_Icc_inv_le_cesaroLogPlus n).trans
          (mul_le_mul_of_nonneg_left (cesaroLogPlus_le_four_rpow hn1) zero_le_two)
        calc a₂ ^ p * ∑ j ∈ Finset.Icc 1 n, (j : ℝ)⁻¹
            ≤ a₂ ^ p * (2 * (4 * (n : ℝ) ^ (1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = 8 * a₂ ^ p * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num]; linarith
    · have hr0 : 0 ≤ 1 / α - 1 := by linarith
      have hr1 : 1 / α - 1 < 1 := by
        have : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
        linarith
      have h2sub : 0 < 2 - 1 / α := by linarith
      let K_α : ℝ := 1 + a₂ ^ p * (1 + 1 / (2 - 1 / α))
      refine hfrom_sum (A := K_α) (q := 1 / α - 1) (by dsimp [K_α]; positivity) (by linarith)
        fun n hn ↦ ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn_pow : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 1 / α) := Real.one_le_rpow hn1 h2sub.le
      have hsum_j : ∑ j ∈ Finset.Icc 1 n, (cesaroCoeff (α - 1) j) ^ p ≤
          a₂ ^ p * (1 + 1 / (2 - 1 / α)) * (n : ℝ) ^ (2 - 1 / α) := by
        refine (Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_Icc.mp hj).1).trans ?_
        rw [← Finset.mul_sum]
        have hle := sum_Icc_rpow_neg_le hr0 hr1 n
        rw [show 1 - (1 / α - 1) = 2 - 1 / α by ring] at hle
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
      rw [show 1 - (1 / α - 1) = 2 - 1 / α by ring]; dsimp [K_α]; linarith
  obtain ⟨C_v, q, hCv, hq, hvp_bound⟩ := hvp
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (1 / q) (by norm_num : (1 : ℝ) < 2)
  have hrq : 1 < (2 : ℝ) ^ r * q := by have := (div_lt_iff₀ hq).mp hr; linarith
  have hall_eps : ∀ᵐ ω ∂P, ∀ m₀ : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      |cesaroMean1D α (fun k ↦ W' k ω) n| < 1 / ((m₀ : ℝ) + 1) := by
    rw [ae_all_iff]; intro m₀
    let ε : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hη_lim.eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (4 * (2 : ℝ) ^ r * C_b))))
    let K : ℕ := max K₁ 1
    have hK_ge1 : 1 ≤ K := le_max_right _ _
    have hηK_le : C_b * η K ≤ ε / (4 * (2 : ℝ) ^ r) := by
      have hball : |η K| < ε / (4 * (2 : ℝ) ^ r * C_b) := by
        simpa [Real.dist_eq] using hK₁ K (le_max_left _ _)
      calc C_b * η K ≤ C_b * (ε / (4 * (2 : ℝ) ^ r * C_b)) :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hball.le) hCb_pos.le
        _ = ε / (4 * (2 : ℝ) ^ r) := by field_simp [hCb_pos.ne']
    let Z : ∀ n : ℕ, Fin (n + 1 - K) → Ω → ℝ := fun n j ω ↦ w n (K + j.1) * W' (K + j.1) ω
    have hZ_meas : ∀ n j, AEMeasurable (Z n j) P := fun n j ↦
      ((Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const).comp_aemeasurable
        (hident (K + j.1)).aemeasurable_fst).const_mul _
    have hZ_ind : ∀ n, iIndepFun (Z n) P := fun n ↦
      (hind.precomp (g := fun j : Fin (n + 1 - K) ↦ K + j.1)
        (fun a b h ↦ Fin.ext (Nat.add_left_cancel h))).comp
        (fun (j : Fin (n + 1 - K)) x ↦
          w n (K + j.1) * if |x| ≤ η (K + j.1) * (((K + j.1 : ℕ) : ℝ) + 1) ^ α then x else 0)
        fun j ↦ measurable_const.mul (Measurable.ite
          (measurableSet_le continuous_abs.measurable measurable_const)
          measurable_id measurable_const)
    have hZ_symm : ∀ n j, P.map (Z n j) = P.map (-Z n j) := fun n j ↦ by
      let g : ℝ → ℝ := fun x ↦
        w n (K + j.1) * if |x| ≤ η (K + j.1) * (((K + j.1 : ℕ) : ℝ) + 1) ^ α then x else 0
      have hg : Measurable g := measurable_const.mul (Measurable.ite
        (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const)
      have hneg : (-Z n j) = g ∘ (-W (K + j.1)) := by
        ext ω; dsimp [Z, W', g]; simp only [abs_neg]; split_ifs <;> ring
      rw [show Z n j = g ∘ W (K + j.1) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
          (hident (K + j.1)).aemeasurable_fst,
        hsymm (K + j.1), AEMeasurable.map_map_of_aemeasurable hg.aemeasurable
          (hident (K + j.1)).aemeasurable_fst.neg, ← hneg]
      rfl
    have hZ_bdd : ∀ n (j : Fin (n + 1 - K)) ω, |Z n j ω| ≤ C_b * η K := fun n j ω ↦ by
      have hk_le_n : K + j.1 ≤ n := by omega
      have hn1 : 1 ≤ n := hK_ge1.trans ((Nat.le_add_right K j.1).trans hk_le_n)
      have hk_pos : (0 : ℝ) < ((K + j.1 : ℕ) : ℝ) + 1 := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hw_le : w n (K + j.1) ≤ C_b * (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α) := by
        have hnum : cesaroCoeff (α - 1) (n - (K + j.1)) ≤ max 1 a₂ := by
          rcases Nat.eq_zero_or_pos (n - (K + j.1)) with h0 | hpos
          · rw [h0, cesaroCoeff_zero]; exact le_max_left 1 a₂
          · refine (ha (n - (K + j.1)) hpos).2.trans ((mul_le_of_le_one_right ha₂_pos.le ?_).trans
              (le_max_right 1 a₂))
            exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hpos) (by linarith)
        have hkn2 : ((K + j.1 : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
          have : ((K + j.1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith
        have hpow_n : (n : ℝ) ^ (-α) ≤ 2 * (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hk_pos hkn2 (by linarith : -α ≤ 0)
          rw [Real.mul_rpow zero_le_two hn_pos.le] at h1
          have h2a : (2 : ℝ) ^ α ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hα1
          have h3 : (2 : ℝ) ^ (-α) * (2 : ℝ) ^ α = 1 := by
            rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
          calc (n : ℝ) ^ (-α) = ((2 : ℝ) ^ (-α) * (n : ℝ) ^ (-α)) * (2 : ℝ) ^ α := by
                rw [mul_comm ((2 : ℝ) ^ (-α)), mul_assoc, h3, mul_one]
            _ ≤ (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α) * 2 :=
                mul_le_mul h1 h2a (by positivity) (by positivity)
            _ = 2 * (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α) := by ring
        calc w n (K + j.1) ≤ max 1 a₂ / (c₁ * (n : ℝ) ^ α) :=
              div_le_div₀ (by positivity) hnum (by positivity) (hc n hn1).1
          _ = (max 1 a₂ / c₁) * (n : ℝ) ^ (-α) := by
              rw [div_eq_mul_inv, mul_inv_rev, Real.rpow_neg hn_pos.le]; ring
          _ ≤ (max 1 a₂ / c₁) * (2 * (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α)) :=
              mul_le_mul_of_nonneg_left hpow_n (by positivity)
          _ = C_b * (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α) := by dsimp [C_b]; ring
      have hW'_le : |W' (K + j.1) ω| ≤ η K * (((K + j.1 : ℕ) : ℝ) + 1) ^ α := by
        dsimp [W']; split_ifs with h
        · exact h.trans
            (mul_le_mul_of_nonneg_right (hη_anti (Nat.le_add_right K j.1)) (by positivity))
        · simp only [abs_zero]; positivity
      rw [abs_mul, abs_of_pos (hw_pos n (K + j.1))]
      calc w n (K + j.1) * |W' (K + j.1) ω|
          ≤ (C_b * (((K + j.1 : ℕ) : ℝ) + 1) ^ (-α)) *
              (η K * (((K + j.1 : ℕ) : ℝ) + 1) ^ α) :=
            mul_le_mul hw_le hW'_le (abs_nonneg _) (by positivity)
        _ = C_b * η K *
              ((((K + j.1 : ℕ) : ℝ) + 1) ^ (-α) * (((K + j.1 : ℕ) : ℝ) + 1) ^ α) := by ring
        _ = C_b * η K := by rw [← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    let t₀ : ℝ := ε / (4 * (2 : ℝ) ^ r)
    have ht₀ : 0 < t₀ := by positivity
    have htail_sum : Summable (fun n : ℕ ↦
        P.real {ω | ε / 2 < |∑ j : Fin (n + 1 - K), Z n j ω|}) := by
      let C_fin : ℝ := (8 : ℝ) ^ (2 ^ r - 1) * (C_v / t₀ ^ p) ^ (2 ^ r)
      have hsum_rpow : Summable (fun n : ℕ ↦ C_fin * (n : ℝ) ^ (-((2 : ℝ) ^ r * q))) :=
        (Real.summable_nat_rpow.mpr (by linarith)).mul_left C_fin
      rw [← summable_nat_add_iff K] at hsum_rpow ⊢
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun d ↦ ?_) hsum_rpow
      let n : ℕ := d + K
      have hn1 : 1 ≤ n := hK_ge1.trans (Nat.le_add_left K d)
      have hZ_int_p : ∀ j : Fin (n + 1 - K), Integrable (fun ω ↦ |Z n j ω| ^ p) P := fun j ↦
        (integrable_const ((C_b * η K) ^ p)).mono'
          (((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp_aemeasurable
            (hZ_meas n j)).aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hZ_bdd n j ω) hp_pos.le)
      have hZ_mean : ∀ j : Fin (n + 1 - K), ∫ ω, Z n j ω ∂P = 0 := fun j ↦
        integral_eq_zero_of_symm
          (integrable_of_integrable_abs_rpow hp1.le (hZ_meas n j) (hZ_int_p j)) (hZ_symm n j)
      have hvbe := (hZ_ind n).integral_abs_sum_rpow_le (s := Finset.univ) hp1 hp2
        (fun j _ ↦ hZ_meas n j) (fun j _ ↦ hZ_int_p j) (fun j _ ↦ hZ_mean j)
      have hterm_p : ∀ j : Fin (n + 1 - K),
          ∫ ω, |Z n j ω| ^ p ∂P ≤ (w n (K + j.1)) ^ p * M_p := fun j ↦ by
        have hW_id : IdentDistrib (fun ω ↦ |W (K + j.1) ω| ^ p) (fun ω ↦ |W₀ ω| ^ p) P P :=
          (hident (K + j.1)).comp
            (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable
        calc ∫ ω, |Z n j ω| ^ p ∂P
            ≤ ∫ ω, (w n (K + j.1)) ^ p * |W (K + j.1) ω| ^ p ∂P := by
              refine integral_mono (hZ_int_p j)
                ((hW_id.integrable_iff.mpr hmom).const_mul _) fun ω ↦ ?_
              dsimp [Z, W']; rw [abs_mul, abs_of_pos (hw_pos n (K + j.1)),
                Real.mul_rpow (hw_pos n (K + j.1)).le (abs_nonneg _)]
              refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hw_pos n (K + j.1)).le p)
              split_ifs
              · exact le_rfl
              · rw [abs_zero, Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (abs_nonneg _) _
          _ = (w n (K + j.1)) ^ p * M_p := by rw [integral_const_mul, hW_id.integral_eq]
      have hsum_Z_p : ∫ ω, |∑ j : Fin (n + 1 - K), Z n j ω| ^ p ∂P ≤
          C_v * (n : ℝ) ^ (-q) := by
        have hsum_j : ∑ j : Fin (n + 1 - K), ∫ ω, |Z n j ω| ^ p ∂P ≤
            (∑ k ∈ Finset.range (n + 1), w n k ^ p) * M_p := by
          refine (Finset.sum_le_sum fun j _ ↦ hterm_p j).trans ?_
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ hMp_nn
          rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ (w n (K + j)) ^ p)]
          have hset : Finset.Ico K (n + 1) = (Finset.range (n + 1 - K)).image (K + ·) := by
            ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - K, by omega, by omega⟩, fun ⟨j, hj, hjk⟩ ↦ by omega⟩
          have himg : ∑ k ∈ Finset.Ico K (n + 1), w n k ^ p =
              ∑ i ∈ Finset.range (n + 1 - K), w n (K + i) ^ p := by
            rw [hset, Finset.sum_image (fun a _ b _ h ↦ by omega)]
          rw [← himg]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ ↦ Real.rpow_nonneg (hw_pos _ _).le p
        refine hvbe.trans ((mul_le_mul_of_nonneg_left hsum_j (by positivity)).trans ?_)
        rw [← mul_assoc]; exact hvp_bound n hn1
      have hp0 : P.real {ω | t₀ < |∑ j : Fin (n + 1 - K), Z n j ω|} ≤
          (C_v / t₀ ^ p) * (n : ℝ) ^ (-q) := by
        have hsum_int : Integrable (fun ω ↦ |∑ j : Fin (n + 1 - K), Z n j ω| ^ p) P := by
          refine (integrable_const ((((n + 1 - K : ℕ) : ℝ) * (C_b * η K)) ^ p)).mono' ?_
            (.of_forall fun ω ↦ ?_)
          · exact ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp_aemeasurable
              (Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hZ_meas n j)).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ ↦ hZ_bdd n j ω).trans_eq (by simp))) hp_pos.le
        have hm := mul_meas_ge_le_integral_of_nonneg
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_int (t₀ ^ p)
        have h1 := ((mul_le_mul_of_nonneg_left
          (measureReal_mono (s₁ := {ω | t₀ < |∑ j : Fin (n + 1 - K), Z n j ω|})
            (s₂ := {ω | t₀ ^ p ≤ |∑ j : Fin (n + 1 - K), Z n j ω| ^ p}) fun ω hω ↦
            Real.rpow_le_rpow ht₀.le (le_of_lt (by simpa only [mem_ofPred_eq] using hω))
              hp_pos.le)
          (by positivity)).trans hm).trans hsum_Z_p
        exact (le_div_iff₀' (by positivity)).mpr h1 |>.trans_eq (by ring)
      have htr_le : (2 : ℝ) ^ r * t₀ + ((2 : ℝ) ^ r - 1) * (C_b * η K) ≤ ε / 2 := by
        have h1 : (2 : ℝ) ^ r * t₀ = ε / 4 := by dsimp [t₀]; field_simp
        have h2 : ((2 : ℝ) ^ r - 1) * (C_b * η K) ≤ (2 : ℝ) ^ r * (ε / (4 * (2 : ℝ) ^ r)) :=
          mul_le_mul (by linarith) hηK_le (by positivity) (by positivity)
        have h3 : (2 : ℝ) ^ r * (ε / (4 * (2 : ℝ) ^ r)) = ε / 4 := by field_simp
        linarith
      refine (measureReal_mono fun ω hω ↦ htr_le.trans_lt hω).trans
        ((iter_hoffmannJorgensen_symm (hZ_meas n) (hZ_ind n) (hZ_symm n)
          (by positivity) (hZ_bdd n) t₀ r).trans ?_)
      calc (8 : ℝ) ^ (2 ^ r - 1) *
              (P.real {ω | t₀ < |∑ j : Fin (n + 1 - K), Z n j ω|}) ^ (2 ^ r)
          ≤ (8 : ℝ) ^ (2 ^ r - 1) * ((C_v / t₀ ^ p) * (n : ℝ) ^ (-q)) ^ (2 ^ r) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg hp0 _) (by positivity)
        _ = C_fin * (n : ℝ) ^ (-((2 : ℝ) ^ r * q)) := by
            rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast ((n : ℝ) ^ (-q)) (2 ^ r),
              ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_pow, Nat.cast_ofNat, neg_mul]
            dsimp [C_fin]; ring_nf
    filter_upwards [ae_not_frequently_of_summable htail_sum] with ω hω
    simp only [Filter.frequently_atTop, not_exists, not_forall, not_and, not_lt] at hω
    obtain ⟨N₁, hN₁⟩ := hω
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((hpref_lim K fun k ↦ W' k ω).eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
    refine ⟨max K (max N₁ N₂), fun n hn ↦ ?_⟩
    have hnK : K ≤ n := (le_max_left _ _).trans hn
    have hsplit_cm : cesaroMean1D α (fun k ↦ W' k ω) n =
        (∑ k ∈ Finset.range K, w n k * W' k ω) + ∑ j : Fin (n + 1 - K), Z n j ω := by
      rw [cesaroMean1D_def, Finset.sum_div]
      have hrange : n + 1 = K + (n + 1 - K) := by omega
      conv_lhs => rw [hrange, Finset.sum_range_add]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring) ?_
      rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ w n (K + j) * W' (K + j) ω)]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    rw [hsplit_cm]
    have hp1_lt : |∑ k ∈ Finset.range K, w n k * W' k ω| < ε / 2 := by
      simpa [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
    have hp2_le : |∑ j : Fin (n + 1 - K), Z n j ω| ≤ ε / 2 :=
      hN₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
    exact (abs_add_le _ _).trans_lt (by linarith)
  filter_upwards [hae_eq, hall_eps] with ω hW_ev hall
  have hlim' : Tendsto (cesaroMean1D α (fun k ↦ W' k ω)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
    obtain ⟨N, hN⟩ := hall m₀
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 : 1 / ((m₀ : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : 1 < (m₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hm₀
      nlinarith
    exact (hN n hn).trans h1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hW_ev
  have hdiff_lim : Tendsto (fun n : ℕ ↦
      cesaroMean1D α (fun k ↦ W k ω) n - cesaroMean1D α (fun k ↦ W' k ω) n) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦
          cesaroMean1D α (fun k ↦ W k ω) n - cesaroMean1D α (fun k ↦ W' k ω) n) =
        fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), w n k * (W k ω - W' k ω) := funext fun n ↦ by
      rw [← cesaroMean1D_sub, cesaroMean1D_def, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ by dsimp [w]; ring
    rw [hrew]
    refine Tendsto.congr' (eventually_atTop.mpr ⟨K₀, fun n hn ↦ ?_⟩)
      (hpref_lim K₀ fun k ↦ W k ω - W' k ω)
    dsimp only
    rw [← Finset.sum_subset (Finset.range_mono (Nat.lt_succ_of_le hn).le)]
    intro k _ hk_not
    simp [hK₀ k (not_lt.mp (Finset.mem_range.not.mp hk_not))]
  simpa using hdiff_lim.add hlim'

/-- For $0 < \alpha \le 1$, if $\{X_k,\, k \ge 0\}$ are mutually independent copies of $X_0$ with
$\mathbb{E}|X_0|^{1/\alpha} < \infty$ and $\mathbb{E}[X_0] = \mu$, then $\{X_k\}$ is almost surely
$(C, \alpha)$-summable to $\mu$. -/
theorem cesaroMean1D_tendsto_ae_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) (hmom : Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P)
    {μ : ℝ} (hmean : ∫ ω, X₀ ω ∂P = μ) :
    ∀ᵐ ω ∂P, IsCesaroSummable1D α (fun k ↦ X k ω) μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  have hX₀_int : Integrable X₀ P :=
    integrable_of_integrable_abs_rpow ((one_le_div hα0).mpr hα1) hX₀_aem hmom
  by_cases hlt : α < 1 / 2
  · exact ae_isCesaroSummable1D_of_complete_convergence
      (cesaroMean1D_complete_convergence_of_moment hα0 hα1
        hident hind ((hasCompleteMoment1D_lt_half hlt P X₀).mpr hmom) hmean)
  · simp_rw [isCesaroSummable1D_iff]
    have hhalf_le : 1 / 2 ≤ α := not_lt.mp hlt
    rcases hα1.eq_or_lt with rfl | hlt1
    · have hslln := strong_law_ae_real X ((hident 0).integrable_iff.mpr hX₀_int)
        (fun _ _ hij ↦ hind.indepFun hij) fun i ↦ (hident i).trans (hident 0).symm
      rw [((hident 0).integral_eq).trans hmean] at hslln
      filter_upwards [hslln] with ω hω
      refine ((tendsto_add_atTop_iff_nat 1).mpr hω).congr fun n ↦ ?_
      rw [cesaroMean1D_one_eq, Nat.cast_add_one]
    · let Y : ℕ → Ω → ℝ := fun k ω ↦ X k ω - μ
      let Y₀ : Ω → ℝ := fun ω ↦ X₀ ω - μ
      have hY_ident : ∀ k, IdentDistrib (Y k) Y₀ P P := fun k ↦
        (hident k).comp (measurable_id.sub measurable_const)
      have hY_ind : iIndepFun Y P :=
        hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub measurable_const
      have hY₀_aem : AEMeasurable Y₀ P := hX₀_aem.sub aemeasurable_const
      have hY₀_int : Integrable Y₀ P := hX₀_int.sub (integrable_const μ)
      have hY₀_mean : ∫ ω, Y₀ ω ∂P = 0 := by
        rw [integral_sub hX₀_int (integrable_const μ), hmean, integral_const, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
      have hsymm_ae := cesaroMean1D_tendsto_ae_zero_symm_of_half_le hhalf_le hlt1
        (identDistrib_symmDiff_copy hY₀_aem hY_ident)
        (iIndepFun_symmDiff (fun k ↦ (hY_ident k).aemeasurable_fst) hY_ind)
        (map_neg_symmDiff (fun k ↦ (hY_ident k).aemeasurable_fst))
        (integrable_abs_symmDiff_rpow (by positivity) hY₀_aem
          (integrable_abs_sub_const_rpow (by positivity) hX₀_aem hmom μ))
      have hsymm_diff : ∀ᵐ p ∂(P.prod P), Tendsto (fun n : ℕ ↦
          cesaroMean1D α (fun k ↦ Y k p.1) n - cesaroMean1D α (fun k ↦ Y k p.2) n)
          atTop (𝓝 0) := by
        filter_upwards [hsymm_ae] with p hp
        refine hp.congr fun n ↦ ?_
        simp only [symmDiff_apply]; rw [cesaroMean1D_sub]
      have hprob := cesaroMean1D_tendsto_prob_zero_of_integral_eq_zero hα0 hα1
        hY₀_int hY₀_mean hY_ident hY_ind
      have hY_ae := ae_tendsto_zero_of_ae_tendsto_symm_of_tendsto_prob
        (U := fun n ω ↦ cesaroMean1D α (fun k ↦ Y k ω) n) hsymm_diff fun ε hε ↦ by
          simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal (hprob ε hε)
      filter_upwards [hY_ae] with ω hω
      have heq : cesaroMean1D α (fun k ↦ X k ω) =
          fun n ↦ cesaroMean1D α (fun k ↦ Y k ω) n + μ := funext fun n ↦ by
        dsimp [Y]; rw [cesaroMean1D_sub, cesaroMean1D_const (by linarith)]; ring
      rw [heq]; simpa using hω.add tendsto_const_nhds

/-! ### 3. Cesàro Inversion, Necessity, and Equivalences -/

/-- Deterministic Cesàro inversion rate bound: if $0 < \alpha \le 1$ and $x : \mathbb{N} \to
\mathbb{R}$ is $(C, \alpha)$-summable to $l$, then $x_n / A_n^\alpha \to 0$ as $n \to \infty$. -/
theorem tendsto_div_cesaroCoeff_zero_of_isCesaroSummable1D {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x : ℕ → ℝ} {l : ℝ} (hx : IsCesaroSummable1D α x l) :
    Tendsto (fun n : ℕ ↦ x n / cesaroCoeff α n) atTop (𝓝 0) := by
  let y : ℕ → ℝ := fun k ↦ x k - l
  let s : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k) * y k
  have hs_lim : Tendsto (fun n : ℕ ↦ s n / cesaroCoeff α n) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ s n / cesaroCoeff α n) = fun n ↦ cesaroMean1D α x n - l :=
      funext fun n ↦ by
        dsimp [s, y]; rw [← cesaroMean1D_def, cesaroMean1D_sub, cesaroMean1D_const (by linarith)]
    rw [heq]; simpa using (isCesaroSummable1D_iff α x l |>.mp hx).sub (tendsto_const_nhds (x := l))
  have hy_lim : Tendsto (fun n : ℕ ↦ y n / cesaroCoeff α n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hsum_inv := summable_abs_cesaroCoeff_neg_sub_one hα0 hα1
    obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp (hs_lim.eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / 4)))
    let S_init : Finset ℝ := insert (max 1 (ε / 4))
      ((Finset.range I₀).image fun m ↦ |s m / cesaroCoeff α m|)
    let M : ℝ := S_init.max' (Finset.insert_nonempty _ _)
    have hM_ge1 : 1 ≤ M :=
      (le_max_left 1 (ε / 4)).trans (Finset.le_max' S_init _ (Finset.mem_insert_self _ _))
    have hM_ge_eps4 : ε / 4 ≤ M :=
      (le_max_right 1 (ε / 4)).trans (Finset.le_max' S_init _ (Finset.mem_insert_self _ _))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, |cesaroCoeff (-α - 1) (j + N)|)
        atTop (𝓝 0) := by
      have heq : (fun N : ℕ ↦ ∑' j : ℕ, |cesaroCoeff (-α - 1) (j + N)|) =
          fun N : ℕ ↦ (∑' i, |cesaroCoeff (-α - 1) i|) -
            ∑ i ∈ Finset.range N, |cesaroCoeff (-α - 1) i| :=
        funext fun N ↦ eq_sub_of_add_eq' (hsum_inv.sum_add_tsum_nat_add N)
      rw [heq]
      simpa using (tendsto_const_nhds (x := ∑' i, |cesaroCoeff (-α - 1) i|)).sub
        hsum_inv.hasSum.tendsto_sum_nat
    obtain ⟨I₁, hI₁⟩ := eventually_atTop.mp (htail_lim.eventually
      (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (2 * M))))
    let I : ℕ := max I₀ I₁
    refine eventually_atTop.mpr ⟨2 * I, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, div_eq_mul_inv, ← cesaro_inversion_1D α y n, Finset.sum_mul]
    have hmono : ∀ i ≤ n, |cesaroCoeff (-α - 1) i * s (n - i) * (cesaroCoeff α n)⁻¹| ≤
        |cesaroCoeff (-α - 1) i| * |s (n - i) / cesaroCoeff α (n - i)| := fun i _ ↦ by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (cesaroCoeff_pos (by linarith) n)), mul_assoc,
        abs_div, abs_of_pos (cesaroCoeff_pos (by linarith) (n - i)), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (inv_anti₀ (cesaroCoeff_pos (by linarith) (n - i))
          (cesaroCoeff_monotone hα0.le (Nat.sub_le n i))) (abs_nonneg _)) (abs_nonneg _)
    have hsplit : Finset.range (n + 1) = Finset.range I ∪ Finset.Ico I (n + 1) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hbound :
        |∑ i ∈ Finset.range (n + 1), cesaroCoeff (-α - 1) i * s (n - i) * (cesaroCoeff α n)⁻¹| ≤
        (∑ i ∈ Finset.range I, |cesaroCoeff (-α - 1) i| * (ε / 4)) +
          (∑ i ∈ Finset.Ico I (n + 1), |cesaroCoeff (-α - 1) i| * M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) (Finset.sum_le_sum fun i hi ↦ ?_)
      · have hiI : i < I := Finset.mem_range.mp hi
        have hball : |s (n - i) / cesaroCoeff α (n - i)| < ε / 4 := by
          rw [← sub_zero (_ / _), ← Real.dist_eq]; exact hI₀ (n - i) (by omega)
        exact (hmono i (by omega)).trans (mul_le_mul_of_nonneg_left hball.le (abs_nonneg _))
      · refine (hmono i (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2)).trans
          (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
        by_cases hlt : n - i < I₀
        · exact Finset.le_max' S_init _ (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)))
        · have hball : |s (n - i) / cesaroCoeff α (n - i)| < ε / 4 := by
            rw [← sub_zero (_ / _), ← Real.dist_eq]; exact hI₀ (n - i) (not_lt.mp hlt)
          exact hball.le.trans hM_ge_eps4
    have hp1 : (∑ i ∈ Finset.range I, |cesaroCoeff (-α - 1) i| * (ε / 4)) ≤ ε / 2 := by
      rw [← Finset.sum_mul]
      have h1 := (hsum_inv.sum_le_tsum (Finset.range I) fun _ _ ↦ abs_nonneg _).trans_eq
        (tsum_abs_cesaroCoeff_neg_sub_one_eq_two hα0 hα1)
      nlinarith
    have hp2 : (∑ i ∈ Finset.Ico I (n + 1), |cesaroCoeff (-α - 1) i| * M) < ε / 2 := by
      rw [← Finset.sum_mul]
      have hset : Finset.Ico I (n + 1) = (Finset.range (n + 1 - I)).image (· + I) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨i - I, by omega, by omega⟩, fun ⟨j, hj, hji⟩ ↦ by omega⟩
      rw [hset, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      have hle_tail := ((summable_nat_add_iff I).mpr hsum_inv).sum_le_tsum
        (Finset.range (n + 1 - I)) fun _ _ ↦ abs_nonneg _
      have hball : |∑' j : ℕ, (|cesaroCoeff (-α - 1) (j + I)|)| < ε / (2 * M) := by
        simpa [Real.dist_eq] using hI₁ I (le_max_right _ _)
      have hmul := mul_lt_mul_of_pos_right
        (hle_tail.trans_lt ((le_abs_self _).trans_lt hball)) hM_pos
      exact lt_of_lt_of_eq hmul (by field_simp [hM_pos.ne'])
    exact hbound.trans_lt (by linarith)
  have heq : (fun n : ℕ ↦ x n / cesaroCoeff α n) =
      fun n : ℕ ↦ y n / cesaroCoeff α n + l / cesaroCoeff α n := funext fun n ↦ by dsimp [y]; ring
  rw [heq]; simpa using hy_lim.add (tendsto_const_nhds.div_atTop (cesaroCoeff_tendsto_atTop hα0))

/-- For $0 < \alpha \le 1$, if an i.i.d. sequence $\{X_k,\, k \ge 0\}$ distributed as $X_0$ is
almost surely $(C, \alpha)$-summable (even to an $\omega$-dependent limit), then
$\mathbb{E}|X_0|^{1/\alpha} < \infty$. -/
theorem integrable_rpow_of_ae_exists_cesaroMean1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P)
    (hconv : ∀ᵐ ω ∂P, ∃ l : ℝ, IsCesaroSummable1D α (fun k ↦ X k ω) l) :
    Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident 0).aemeasurable_snd
  obtain ⟨_, c₂, hc₁_tmp, hc₁₂, hc⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  have hc₂ : 0 < c₂ := hc₁_tmp.trans_le hc₁₂
  let X' : ℕ → Ω → ℝ := fun k ↦ (hident k).aemeasurable_fst.mk (X k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hident k).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ k, X k =ᵐ[P] X' k := fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk
  have hind' : iIndepFun X' P := hind.congr hX'_ae
  let E : ℕ → Set Ω := fun n ↦ {ω | c₂ * (n : ℝ) ^ α < |X' n ω|}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX'_meas n))
  have hE_indep : Pairwise (fun i j ↦ IndepSet (E i) (E j) P) := fun i j hij ↦ by
    dsimp only
    rw [indepSet_iff_measure_inter_eq_mul (hE_meas i) (hE_meas j) (μ := P)]
    exact (hind'.indepFun hij).measure_inter_preimage_eq_mul (s := {x : ℝ | c₂ * (i : ℝ) ^ α < |x|})
      (t := {x : ℝ | c₂ * (j : ℝ) ^ α < |x|})
      (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurableSet_lt measurable_const continuous_abs.measurable)
  have hE_limsup : P (limsup E atTop) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp (hconv.and (ae_all_iff.mpr hX'_ae)))
    rintro ⟨⟨l, hl⟩, hXeq⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_div_cesaroCoeff_zero_of_isCesaroSummable1D hα0 hα1 hl).eventually
        (Metric.ball_mem_nhds 0 zero_lt_one))
    rw [limsup_eq_iInf_iSup_of_nat] at hω
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion] at hω
    have hfreq : ∃ᶠ n in atTop, ω ∈ E n :=
      Filter.frequently_atTop.mpr fun N₀ ↦ let ⟨n, hn, hmem⟩ := hω N₀; ⟨n, hn, hmem⟩
    obtain ⟨n, hn, hEn⟩ := Filter.frequently_atTop.mp hfreq (max N 1)
    have hgt : c₂ * (n : ℝ) ^ α < |X n ω| := by simpa [E, hXeq n] using hEn
    have h1 : |X n ω| / cesaroCoeff α n < 1 := by
      have hdist : |X n ω / cesaroCoeff α n| < 1 := by
        have hd := hN n ((le_max_left _ _).trans hn)
        rwa [Real.dist_eq, sub_zero] at hd
      have hpos_c : 0 < cesaroCoeff α n := cesaroCoeff_pos (by linarith) n
      rwa [abs_div, abs_of_pos hpos_c] at hdist
    have hpos_c : 0 < cesaroCoeff α n := cesaroCoeff_pos (by linarith) n
    rw [div_lt_one hpos_c] at h1
    linarith [(hc n ((le_max_right _ _).trans hn)).2]
  have hE_sum : Summable (fun n : ℕ ↦ P.real (E n)) := by
    by_contra hnot
    have h1 := measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE_meas hE_indep hnot
    rw [measureReal_def, hE_limsup, ENNReal.toReal_zero] at h1; norm_num at h1
  let X₀' : Ω → ℝ := hX₀_aem.mk X₀
  have hX₀'_meas : Measurable X₀' := hX₀_aem.measurable_mk
  have hX₀'_ae : X₀ =ᵐ[P] X₀' := hX₀_aem.ae_eq_mk
  have htail_enn : ∑' n : ℕ, P {ω | c₂ * (n : ℝ) ^ α < |X₀' ω|} < ⊤ := by
    have heq : ∀ n : ℕ, P {ω | c₂ * (n : ℝ) ^ α < |X₀' ω|} =
        ENNReal.ofReal (P.real (E n)) := fun n ↦ by
      rw [ofReal_measureReal]
      have hm_set : MeasurableSet {x : ℝ | c₂ * (n : ℝ) ^ α < |x|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have h1 : P (X' n ⁻¹' {x : ℝ | c₂ * (n : ℝ) ^ α < |x|}) =
          P (X₀ ⁻¹' {x : ℝ | c₂ * (n : ℝ) ^ α < |x|}) :=
        ((IdentDistrib.of_ae_eq (hX'_meas n).aemeasurable (hX'_ae n).symm).trans
          (hident n)).measure_mem_eq hm_set
      exact (measure_congr (hX₀'_ae.symm.mono fun ω hω ↦ by simp [hω])).trans h1.symm
    simp_rw [heq]; exact hE_sum.tsum_ofReal_ne_top.lt_top
  let a : ℕ → ℝ := fun n ↦ (c₂ * (n : ℝ) ^ α) ^ (1 / α)
  have ha0 : a 0 = 0 := by
    dsimp [a]
    rw [Nat.cast_zero, Real.zero_rpow hα0.ne', mul_zero, Real.zero_rpow (one_div_pos.mpr hα0).ne']
  have ha_succ : ∀ n : ℕ, a n = c₂ ^ (1 / α) * (n : ℝ) := fun n ↦ by
    dsimp [a]
    rw [Real.mul_rpow hc₂.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ← Real.rpow_mul (Nat.cast_nonneg n), mul_one_div_cancel hα0.ne', Real.rpow_one]
  have ha_lim : Tendsto a atTop atTop := by
    rw [show a = fun n : ℕ ↦ c₂ ^ (1 / α) * (n : ℝ) from funext ha_succ]
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hcov : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Ioc (a n) (a (n + 1)) := by
    classical
    intro t ht
    have hex : ∃ n : ℕ, t ≤ a n := by
      obtain ⟨N_t, hN_t⟩ := eventually_atTop.mp (ha_lim.eventually_ge_atTop t)
      exact ⟨N_t, hN_t N_t le_rfl⟩
    let n₀ := Nat.find hex
    have hn₀ : t ≤ a n₀ := Nat.find_spec hex
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0
      have hn0 : n₀ = 0 := by omega
      rw [hn0, ha0] at hn₀
      have ht0 : 0 < t := mem_Ioi.mp ht
      linarith
    refine mem_iUnion.mpr ⟨n₀ - 1, ?_, by rwa [Nat.sub_add_cancel hn₀_pos]⟩
    by_contra hle; push Not at hle
    exact Nat.find_min hex (show n₀ - 1 < n₀ by omega) hle
  have hlint_lt : ∫⁻ ω, ENNReal.ofReal (|X₀' ω| ^ (1 / α)) ∂P < ⊤ := by
    rw [lintegral_eq_lintegral_meas_lt P (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ((continuous_abs.rpow_const fun _ ↦
        Or.inr (by positivity)).measurable.comp hX₀'_meas).aemeasurable]
    refine lt_of_le_of_lt ((lintegral_mono_set hcov).trans (lintegral_iUnion_le _ _)) ?_
    have hstep : ∀ n : ℕ,
        (∫⁻ t in Ioc (a n) (a (n + 1)), P {ω | t < |X₀' ω| ^ (1 / α)}) ≤
          ENNReal.ofReal (c₂ ^ (1 / α)) *
            (if n = 0 then 1 else P {ω | c₂ * (n : ℝ) ^ α < |X₀' ω|}) := fun n ↦ by
      have hvol : volume (Ioc (a n) (a (n + 1))) = ENNReal.ofReal (c₂ ^ (1 / α)) := by
        rw [Real.volume_Ioc, ha_succ (n + 1), ha_succ n, Nat.cast_add_one]; congr 1; ring
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [↓reduceIte, mul_one]
        exact (setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ prob_le_one).trans_eq
          (by rw [setLIntegral_const (μ := volume) (s := Ioc (a 0) (a 1)), one_mul, hvol])
      · rw [ite_eq_right fun h ↦ absurd h hn.ne']
        refine (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ measure_mono fun ω hω ↦ ?_).trans_eq
          (by rw [setLIntegral_const (μ := volume) (s := Ioc (a n) (a (n + 1)))
            (c := P {ω | c₂ * (n : ℝ) ^ α < |X₀' ω|}), hvol, mul_comm])
        have h1 : (a n) ^ α < (|X₀' ω| ^ (1 / α)) ^ α :=
          Real.rpow_lt_rpow (by dsimp [a]; positivity) ((mem_Ioc.mp ht).1.trans hω) hα0
        have han_pow : (a n) ^ α = c₂ * (n : ℝ) ^ α := by
          dsimp [a]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one]
        have hX_pow : (|X₀' ω| ^ (1 / α)) ^ α = |X₀' ω| := by
          rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hα0.ne', Real.rpow_one]
        rwa [han_pow, hX_pow] at h1
    refine lt_of_le_of_lt (tsum_le_tsum hstep) ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (ennreal_tsum_le_zero_add_pos
        (fun n : ℕ ↦ if n = 0 then 1 else P {ω | c₂ * (n : ℝ) ^ α < |X₀' ω|})
        (fun n : ℕ ↦ P {ω | c₂ * (n : ℝ) ^ α < |X₀' ω|})
        fun n hn ↦ by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))])
        (ENNReal.add_lt_top.mpr ⟨by simp, htail_enn⟩))
  have hint' : Integrable (fun ω ↦ |X₀' ω| ^ (1 / α)) P :=
    ⟨((continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).measurable.comp
      hX₀'_meas).aestronglyMeasurable, by
      simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
        using hlint_lt⟩
  exact hint'.congr (hX₀'_ae.symm.mono fun ω hω ↦ by simp [hω])

/-- For $0 < \alpha \le 1$, almost sure $(C, \alpha)$-summability of an i.i.d. sequence $\{X_k\}$
to $\mu$ implies $\mathbb{E}|X_0|^{1/\alpha} < \infty$ and $\mathbb{E}[X_0] = \mu$. -/
theorem integrable_rpow_and_integral_of_cesaroMean1D_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) {μ : ℝ}
    (hconv : ∀ᵐ ω ∂P, IsCesaroSummable1D α (fun k ↦ X k ω) μ) :
    Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P ∧ ∫ ω, X₀ ω ∂P = μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hmom := integrable_rpow_of_ae_exists_cesaroMean1D hα0 hα1 hident hind
    (hconv.mono fun _ h ↦ ⟨μ, h⟩)
  have hX₀_int : Integrable X₀ P :=
    integrable_of_integrable_abs_rpow ((one_le_div hα0).mpr hα1) (hident 0).aemeasurable_snd hmom
  refine ⟨hmom, prob_eq_prob_of_tendsto_prob
    (cesaroMean1D_tendsto_prob_of_integrable hα0 hα1 hX₀_int hident hind) fun ε hε ↦ ?_⟩
  have hmeas := tendstoInMeasure_of_tendsto_ae (fun n ↦ by
    simp only [cesaroMean1D_def]
    exact ((Finset.aemeasurable_fun_sum _ fun k _ ↦
      ((hident k).aemeasurable_fst).const_mul _).div_const _).aestronglyMeasurable)
    (hconv.mono fun ω h ↦ (isCesaroSummable1D_iff α _ μ).mp h)
  rw [tendstoInMeasure_iff_dist] at hmeas
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hmeas (ε / 2) (half_pos hε))
  simp only [Function.comp_def, ENNReal.toReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
  rw [measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
  simp only [mem_ofPred_eq, Real.dist_eq] at hω ⊢
  linarith [half_lt_self hε]

/-- Almost-sure $(C, \alpha)$-summability equivalence ($0 < \alpha \le 1$): an i.i.d. sequence
$\{X_k,\, k \ge 0\}$ distributed as $X_0$ is almost surely $(C, \alpha)$-summable to $\mu$ if and
only if $\mathbb{E}|X_0|^{1/\alpha} < \infty$ and $\mathbb{E}[X_0] = \mu$. -/
theorem cesaroMean1D_tendsto_ae_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) (μ : ℝ) :
    (∀ᵐ ω ∂P, IsCesaroSummable1D α (fun k ↦ X k ω) μ) ↔
      Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P ∧ ∫ ω, X₀ ω ∂P = μ :=
  ⟨integrable_rpow_and_integral_of_cesaroMean1D_tendsto_ae hα0 hα1 hident hind,
   fun ⟨hmom, hmean⟩ ↦ cesaroMean1D_tendsto_ae_of_integrable hα0 hα1 hident hind hmom hmean⟩

/-- Almost-sure $(C, \alpha)$-summability equivalence ($0 < \alpha \le 1$, Theorem 1.1
`\label{asconv}`, first part): an i.i.d. sequence $\{X_k,\, k \ge 0\}$ distributed as $X_0$ is
$P$-almost surely $(C, \alpha)$-summable if and only if $\mathbb{E}|X_0|^{1/\alpha} < \infty$. -/
theorem ae_exists_cesaroMean1D_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) :
    (∀ᵐ ω ∂P, ∃ μ : ℝ, IsCesaroSummable1D α (fun k ↦ X k ω) μ) ↔
      Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P :=
  ⟨integrable_rpow_of_ae_exists_cesaroMean1D hα0 hα1 hident hind, fun hmom ↦
    (cesaroMean1D_tendsto_ae_of_integrable hα0 hα1 hident hind hmom rfl).mono
      fun _ h ↦ ⟨∫ ω', X₀ ω' ∂P, h⟩⟩

/-- Existential almost-sure $(C, \alpha)$-summability equivalence ($0 < \alpha \le 1$): an i.i.d.
sequence $\{X_k,\, k \ge 0\}$ distributed as $X_0$ is almost surely $(C, \alpha)$-summable to some
finite deterministic limit if and only if $\mathbb{E}|X_0|^{1/\alpha} < \infty$. -/
theorem exists_cesaroMean1D_tendsto_ae_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {X : ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ k, IdentDistrib (X k) X₀ P P)
    (hind : iIndepFun X P) :
    (∃ μ : ℝ, ∀ᵐ ω ∂P, IsCesaroSummable1D α (fun k ↦ X k ω) μ) ↔
      Integrable (fun ω ↦ |X₀ ω| ^ (1 / α)) P :=
  ⟨fun ⟨_, hμ⟩ ↦
     (integrable_rpow_and_integral_of_cesaroMean1D_tendsto_ae hα0 hα1 hident hind hμ).1,
   fun hmom ↦ ⟨∫ ω, X₀ ω ∂P,
     cesaroMean1D_tendsto_ae_of_integrable hα0 hα1 hident hind hmom rfl⟩⟩

end Papers.arxiv_0904_0538
