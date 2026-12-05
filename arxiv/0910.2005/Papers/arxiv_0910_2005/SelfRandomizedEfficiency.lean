module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0910_2005.RaabStegerLinear
public import Papers.arxiv_0910_2005.SelfRandomizedConcentration

/-!
# End-to-End Theorem 3 (`thm:gamma1`) on the Self-Randomized Modulation Code

Bridges `selfRandEncode` and its realized stopping-time rewrite count and storage efficiency
directly to `BallsConfig`, proving end-to-end Theorem 3 (`thm:gamma1`) in the logarithmic and
linear regimes, two-sided logarithmic-regime concentration via Lambert-$W$, the literal-$\theta$,
literal-$c$, linear-regime, and constant-$q$ overflow witnesses, and the Remark 8 constant
comparison (`arXiv:0910.2005v1`).
-/

public section

namespace Papers.arxiv_0910_2005

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

/-! ### Part 1: Exact Bridge Between `selfRandEncode` and `BallsConfig` -/

/-- Cell charge of `selfRandEncode` after `m` steps equals `binLoad` of `selfRandWriteTrace`. -/
theorem stateTrajectory_selfRand_eq_binLoad {n m : ℕ} [NeZero n]
    (ω : Fin m → ZMod n) (j : Fin n) :
    stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m j =
      binLoad (selfRandWriteTrace n m ω) j := by
  rw [stateTrajectory_selfRand_eq_card_fiber, binLoad_def]

/-- `maxBinLoad (selfRandWriteTrace n m ω)` equals `cellMaxCharge` of the `m`-step trajectory. -/
theorem maxBinLoad_selfRandWriteTrace_eq_cellMaxCharge {n m : ℕ} [NeZero n]
    (ω : Fin m → ZMod n) :
    maxBinLoad (selfRandWriteTrace n m ω) =
      cellMaxCharge (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m) :=
  Finset.sup_congr rfl fun j _ ↦ (stateTrajectory_selfRand_eq_binLoad ω j).symm

/-- Exact distributional equivalence between `IsWithinCapacity q` for `selfRandEncode` under i.i.d.
uniform inputs on `ZMod n` and `uniformBallsProb` of `maxBinLoad cfg < q`. -/
theorem measureReal_selfRand_withinCapacity_eq_uniformBallsProb {n m q : ℕ} [NeZero n] :
    (Measure.pi fun _ : Fin m ↦ uniformZModMeasure n).real
        {ω | IsWithinCapacity q
          (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m)} =
      uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig m n ↦ maxBinLoad cfg < q) := by
  let A := Finset.univ.filter fun cfg : BallsConfig m n ↦ maxBinLoad cfg < q
  have hpre : {ω : Fin m → ZMod n | IsWithinCapacity q
          (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m)} =
        selfRandWriteTrace n m ⁻¹' (A : Set (BallsConfig m n)) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.mem_coe, A, Finset.mem_filter,
      Finset.mem_univ, true_and, isWithinCapacity_iff]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact ⟨fun h ↦ absurd (h ⟨0, NeZero.pos n⟩) (Nat.not_lt_zero _),
        fun h ↦ absurd h (Nat.not_lt_zero _)⟩
    · rw [maxBinLoad_lt_iff _ hq]
      exact forall_congr' fun j ↦ by rw [stateTrajectory_selfRand_eq_binLoad]
  have hpi := isProbabilityMeasure_uniformZModMeasure n
  rw [hpre, measureReal_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    measurePreserving_selfRandWriteTrace n m]
  exact (uniformBallsProb_eq_measurePi (Nat.succ_le_of_lt (NeZero.pos n)) A).symm

/-- Operational rewrite count of `selfRandEncode` strictly before any cell reaches level `q`. -/
@[expose] noncomputable def selfRandRewriteCount (n q : ℕ) [NeZero n]
    (ω : Fin (n * q) → ZMod n) : ℕ :=
  cellStoppingTime q (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω))
    (exists_le_cellMaxCharge_selfRand q _) - 1

theorem selfRandRewriteCount_def (n q : ℕ) [NeZero n] (ω : Fin (n * q) → ZMod n) :
    selfRandRewriteCount n q ω =
      cellStoppingTime q (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω))
        (exists_le_cellMaxCharge_selfRand q _) - 1 := rfl

/-- Realized storage efficiency (in nats, $I_0 = k \ln l$) at `selfRandRewriteCount`. -/
@[expose] noncomputable def selfRandRealizedEfficiencyNat (l k q : ℕ) [NeZero (l ^ k)]
    (ω : Fin (l ^ k * q) → ZMod (l ^ k)) : ℝ :=
  storageEfficiency (l ^ k) q (selfRandRewriteCount (l ^ k) q ω : ℝ)
    ((k : ℝ) * Real.log (l : ℝ))

theorem selfRandRealizedEfficiencyNat_def (l k q : ℕ) [NeZero (l ^ k)]
    (ω : Fin (l ^ k * q) → ZMod (l ^ k)) :
    selfRandRealizedEfficiencyNat l k q ω =
      storageEfficiency (l ^ k) q (selfRandRewriteCount (l ^ k) q ω : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) := rfl

private lemma stateTrajectory_selfRand_extendInputs_castLE {n q m : ℕ} [NeZero n]
    (hm : m ≤ n * q) (ω : Fin (n * q) → ZMod n) :
    stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω) m =
      stateTrajectory selfRandEncode (zeroCellState n)
        (extendInputs (fun i : Fin m ↦ ω (Fin.castLE hm i))) m := by
  ext j; simp only [stateTrajectory_selfRand_apply]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htm : t < m := Finset.mem_range.mp ht
  suffices h : closedFormWriteCell (extendInputs ω) t =
      closedFormWriteCell (extendInputs (fun i : Fin m ↦ ω (Fin.castLE hm i))) t by rw [h]
  apply Fin.ext; simp only [val_closedFormWriteCell]
  rw [extendInputs_of_lt _ (lt_of_lt_of_le htm hm), extendInputs_of_lt _ htm]
  cases t with
  | zero => rfl
  | succ s =>
    have hsm : s < m := Nat.lt_of_succ_lt htm
    rw [prevInput_succ, prevInput_succ, extendInputs_of_lt _ (lt_of_lt_of_le hsm hm),
      extendInputs_of_lt _ hsm]; rfl

private lemma le_selfRandRewriteCount_iff {n q m : ℕ} [NeZero n] (hq : 1 ≤ q)
    (hm : m ≤ n * q) (ω : Fin (n * q) → ZMod n) :
    m ≤ selfRandRewriteCount n q ω ↔
      IsWithinCapacity q (stateTrajectory selfRandEncode (zeroCellState n)
        (extendInputs (fun i : Fin m ↦ ω (Fin.castLE hm i))) m) := by
  let traj := stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω)
  have h_ex := exists_le_cellMaxCharge_selfRand q (extendInputs ω)
  let τ := cellStoppingTime q traj h_ex
  have hτ_pos : 1 ≤ τ := by
    by_contra h0; have hτ0 : τ = 0 := by omega
    have hge := q_le_cellMaxCharge_cellStoppingTime q traj h_ex
    change q ≤ cellMaxCharge (traj τ) at hge; rw [hτ0] at hge
    have : cellMaxCharge (traj 0) = 0 := by simp [traj]
    omega
  rw [selfRandRewriteCount_def]; change m ≤ τ - 1 ↔ _
  rw [← stateTrajectory_selfRand_extendInputs_castLE hm ω]
  refine ⟨fun hle j ↦ lt_of_le_of_lt (le_cellMaxCharge (traj m) j)
    (cellMaxCharge_lt_of_lt_cellStoppingTime q traj h_ex (by omega : m < τ)), fun hcap ↦ ?_⟩
  have hlt : cellMaxCharge (traj m) < q := by
    have := (cellMaxCharge_le_iff (traj m) (q - 1)).mpr fun j ↦ Nat.le_sub_one_of_lt (hcap j)
    omega
  have hm_lt : m < τ := by
    by_contra hle
    have hmono := cellMaxCharge_mono (isValidModulationCode_selfRand.monotone_stateTrajectory
      (zeroCellState n) (extendInputs ω) (Nat.le_of_not_lt hle))
    have hge := q_le_cellMaxCharge_cellStoppingTime q traj h_ex
    change q ≤ cellMaxCharge (traj τ) at hge; dsimp only [traj] at hge hlt; omega
  omega

private lemma measurePi_map_castLE {n M m : ℕ} [NeZero n] (hm : m ≤ M) :
    (Measure.pi fun _ : Fin M ↦ uniformZModMeasure n).map
        (fun (ω : Fin M → ZMod n) (i : Fin m) ↦ ω (Fin.castLE hm i)) =
      Measure.pi fun _ : Fin m ↦ uniformZModMeasure n := by
  have hpi := isProbabilityMeasure_uniformZModMeasure n
  let proj : (Fin M → ZMod n) → (Fin m → ZMod n) := fun ω i ↦ ω (Fin.castLE hm i)
  refine Measure.ext_of_singleton fun ω' ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton ω')]
  have hpre : proj ⁻¹' {ω'} = Set.pi Set.univ fun i : Fin M ↦
      if hi : i.val < m then ({ω' ⟨i.val, hi⟩} : Set (ZMod n)) else Set.univ := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      true_implies, proj, funext_iff]
    exact ⟨fun h i ↦ by split_ifs with hi <;> [exact h ⟨i.val, hi⟩; trivial],
      fun h j ↦ by simpa [j.isLt] using h (Fin.castLE hm j)⟩
  have hsub : Finset.univ.image (Fin.castLE hm) ⊆ (Finset.univ : Finset (Fin M)) :=
    Finset.subset_univ _
  have hone : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      i ∉ Finset.univ.image (Fin.castLE hm) →
      uniformZModMeasure n (if hi : i.val < m then {ω' ⟨i.val, hi⟩} else Set.univ) = 1 := by
    intro i _ hi
    have hnot : ¬ i.val < m := fun hlt ↦
      hi (Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hnot, measure_univ]
  rw [hpre, Measure.pi_pi, Measure.pi_singleton, ← Finset.prod_subset hsub hone,
    Finset.prod_image (fun a _ b _ h ↦ Fin.castLE_injective hm h)]
  exact Finset.prod_congr rfl fun j _ ↦ by simp [j.isLt]

/-- Exact stopping-time probability bridge: for `1 ≤ q` and `m ≤ n * q`, the probability under
`n * q` i.i.d. uniform inputs on `ZMod n` that `selfRandEncode` executes at least `m` rewrites
within capacity `q` equals `uniformBallsProb {cfg : BallsConfig m n | maxBinLoad cfg < q}`. -/
theorem measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb {n q m : ℕ} [NeZero n]
    (hq : 1 ≤ q) (hm : m ≤ n * q) :
    (Measure.pi fun _ : Fin (n * q) ↦ uniformZModMeasure n).real
        {ω | m ≤ selfRandRewriteCount n q ω} =
      uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig m n ↦ maxBinLoad cfg < q) := by
  let proj : (Fin (n * q) → ZMod n) → (Fin m → ZMod n) := fun ω i ↦ ω (Fin.castLE hm i)
  have hset : {ω : Fin (n * q) → ZMod n | m ≤ selfRandRewriteCount n q ω} =
      proj ⁻¹' {ω' : Fin m → ZMod n | IsWithinCapacity q
        (stateTrajectory selfRandEncode (zeroCellState n) (extendInputs ω') m)} := by
    ext ω; exact le_selfRandRewriteCount_iff hq hm ω
  have hpi := isProbabilityMeasure_uniformZModMeasure n
  rw [hset, measureReal_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    measurePi_map_castLE hm]
  exact measureReal_selfRand_withinCapacity_eq_uniformBallsProb

/-! ### Part 2: End-to-End Theorem 3 (`thm:gamma1`) on `selfRandEncode` -/

/-- Inverse Lambert-$W$ parametrization $c(d) = -d\, W_0(-e^{-1 - 1/d})$ for Theorem 3. -/
@[expose] noncomputable def raabStegerParam (d : ℝ) : ℝ :=
  -d * Real.lambertW (-Real.exp (-1 - 1 / d))

private lemma raabStegerParam_bounds {d : ℝ} (hd : 0 < d) :
    0 < raabStegerParam d ∧ raabStegerParam d < d := by
  have hx_gt : -Real.exp (-1) < -Real.exp (-1 - 1 / d) := by
    rw [neg_lt_neg_iff, Real.exp_lt_exp]; linarith [one_div_pos.mpr hd]
  have hw_gt := Real.lambertW_neg_one_lt hx_gt
  have hw_lt : Real.lambertW (-Real.exp (-1 - 1 / d)) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn (Set.mem_Ici.mpr hx_gt.le)
      (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1)])) (neg_neg_of_pos (Real.exp_pos _))
  unfold raabStegerParam; exact ⟨by nlinarith, by nlinarith⟩

/-- For every $d > 0$, `raabStegerParam d` is strictly positive. -/
theorem raabStegerParam_pos {d : ℝ} (hd : 0 < d) : 0 < raabStegerParam d :=
  (raabStegerParam_bounds hd).1

/-- For every $d > 0$, `raabStegerRoot (raabStegerParam d) = d`. -/
theorem raabStegerRoot_raabStegerParam {d : ℝ} (hd : 0 < d) :
    raabStegerRoot (raabStegerParam d) = d := by
  obtain ⟨hc_pos, hcd⟩ := raabStegerParam_bounds hd
  have hx_ge : -Real.exp (-1) ≤ -Real.exp (-1 - 1 / d) := by
    rw [neg_le_neg_iff, Real.exp_le_exp]; linarith [one_div_pos.mpr hd]
  have hdiv : -raabStegerParam d / d = Real.lambertW (-Real.exp (-1 - 1 / d)) := by
    unfold raabStegerParam; field_simp [hd.ne']
  exact (existsUnique_raabStegerRoot hc_pos).unique
    ⟨lt_raabStegerRoot hc_pos, raabStegerFunc_raabStegerRoot hc_pos⟩
    ⟨hcd, (raabStegerFunc_eq_zero_iff_lambertW hc_pos hd).mpr
      (by rw [hdiv]; exact Real.lambertW_mul_exp hx_ge)⟩

/-- At $c = 1$, the Raab–Steger root equals $e$: `raabStegerRoot 1 = Real.exp 1`. -/
theorem raabStegerRoot_one_eq_exp : raabStegerRoot 1 = Real.exp 1 :=
  (existsUnique_raabStegerRoot zero_lt_one).unique
    ⟨lt_raabStegerRoot zero_lt_one, raabStegerFunc_raabStegerRoot zero_lt_one⟩
    ⟨Real.one_lt_exp_iff.mpr zero_lt_one,
      by rw [raabStegerFunc_def, Real.log_one, Real.log_exp]; ring⟩

private lemma continuousAt_raabStegerParam {d : ℝ} (hd : 0 < d) :
    ContinuousAt raabStegerParam d := by
  have hx_gt : -Real.exp (-1) < -Real.exp (-1 - 1 / d) := by
    rw [neg_lt_neg_iff, Real.exp_lt_exp]; linarith [one_div_pos.mpr hd]
  have harg : ContinuousAt (fun x : ℝ ↦ -Real.exp (-1 - 1 / x)) d :=
    (Real.continuous_exp.continuousAt.comp
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id hd.ne'))).neg
  exact continuousAt_id.neg.mul ((Real.continuousAt_lambertW hx_gt).comp_of_eq harg rfl)

private lemma tendsto_natPow_atTop' {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun k : ℕ ↦ l ^ k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (Nat.lt_pow_self (n := k) (by omega : 1 < l)).le) tendsto_id

private lemma probReal_pi_zmod_le_one (n M : ℕ) [NeZero n] (S : Set (Fin M → ZMod n)) :
    (Measure.pi fun _ : Fin M ↦ uniformZModMeasure n).real S ≤ 1 := by
  have := isProbabilityMeasure_uniformZModMeasure n
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma tendsto_floor_mul_div_atTop' {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop atTop) (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ (⌊a * f k⌋₊ : ℝ) / f k) atTop (nhds a) := by
  have hlow : Tendsto (fun k : ℕ ↦ a - 1 / f k) atTop (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (hf.eventually (eventually_gt_atTop 0) |>.mono fun k hk ↦
      (div_le_iff₀ hk).mpr (Nat.floor_le (mul_nonneg ha.le hk.le)))
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk
  have hgt : a * f k - 1 < (⌊a * f k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (a * f k)]
  calc a - 1 / f k = (a * f k - 1) / f k := by field_simp [hk.ne']
    _ ≤ (⌊a * f k⌋₊ : ℝ) / f k := div_le_div_of_nonneg_right hgt.le hk.le

private lemma tendsto_storageEfficiency_log_div {l : ℕ} {c d : ℝ}
    (hl : 2 ≤ l) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k) (⌊d * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1)
        (⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) / ((k : ℝ) * Real.log (l : ℝ)))
      atTop (nhds (c / d)) := by
  have hlnl_pos := Real.log_pos (Nat.one_lt_cast.mpr hl)
  let I₀ : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.log (l : ℝ)
  have hI := Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop
  have hnI : Tendsto (fun k : ℕ ↦ ((l ^ k : ℕ) : ℝ) * I₀ k) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_natPow_atTop' hl)).atTop_mul_atTop₀ hI
  have hq : Tendsto (fun k ↦ (⌊d * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) / I₀ k) atTop (nhds d) := by
    simpa only [I₀, Nat.cast_pow, Real.log_pow] using tendsto_floor_mul_div_atTop' hI hd
  refine ((tendsto_floor_mul_div_atTop' hnI hc).div hq hd.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1, hq.eventually (Ioi_mem_nhds (half_lt_self hd))]
    with k hk hq_gt
  have hI_pos : 0 < I₀ k := mul_pos (Nat.cast_pos.mpr hk) hlnl_pos
  have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < l) k
  have hq_pos := (div_pos_iff_of_pos_right hI_pos).mp ((half_pos hd).trans hq_gt)
  dsimp only [Pi.div_apply, I₀]
  rw [storageEfficiency_def]
  simp_rw [Nat.cast_pow, Real.log_pow]
  rw [← mul_assoc c, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hn_pow_ne : (l : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hn_pow_ne, hq_pos.ne', hI_pos.ne']

private lemma floor_mul_log_le_mul_succ {l k : ℕ} {a b : ℝ} (hl : 2 ≤ l) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    ⌊a * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ ≤
      l ^ k * (⌊b * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1) := by
  have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < l) k
  have hln_nonneg := Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k l (by omega) :
    (1 : ℝ) ≤ ((l ^ k : ℕ) : ℝ))
  have hlt := Nat.lt_floor_add_one (b * Real.log ((l ^ k : ℕ) : ℝ))
  exact_mod_cast (show (⌊a * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) ≤
      ((l ^ k * (⌊b * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1) : ℕ) : ℝ) from by
    calc (⌊a * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ≤ ((l ^ k : ℕ) : ℝ) * (a * Real.log ((l ^ k : ℕ) : ℝ)) := by
          linarith [Nat.floor_le (by positivity : 0 ≤ a * ((l ^ k : ℕ) : ℝ) *
            Real.log ((l ^ k : ℕ) : ℝ))]
      _ ≤ ((l ^ k : ℕ) : ℝ) * ((⌊b * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hab hln_nonneg).trans hlt.le)
            hn_pos.le
      _ = ((l ^ k * (⌊b * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1) : ℕ) : ℝ) := by push_cast; rfl)

private lemma eventually_two_le_floor_log_succ {l : ℕ} {a : ℝ} (hl : 2 ≤ l) (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, 2 ≤ ⌊a * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1 := by
  have hlim := Tendsto.const_mul_atTop ha
    (Tendsto.atTop_mul_const (Real.log_pos (Nat.one_lt_cast.mpr hl)) tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (eventually_ge_atTop 1)] with k hk
  rw [← Real.log_pow, ← Nat.cast_pow] at hk
  have : 1 ≤ ⌊a * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ := Nat.floor_pos.mpr hk
  omega

private lemma storageEfficiency_le_of_le {n q m₁ m₂ : ℕ} {I₀ : ℝ}
    (hn : 0 < n) (hq : 2 ≤ q) (hI : 0 ≤ I₀) (hm : m₁ ≤ m₂) :
    storageEfficiency n q (m₁ : ℝ) I₀ ≤ storageEfficiency n q (m₂ : ℝ) I₀ := by
  have hden := mul_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr (by exact_mod_cast hq : (1 : ℝ) < q))
  rw [storageEfficiency_def, storageEfficiency_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hI) hden.le

private lemma tendsto_prob_inter_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {A B : ∀ k, Set (Ω k)}
    (hAm : ∀ k, MeasurableSet (A k)) (hBm : ∀ k, MeasurableSet (B k))
    (hA : Tendsto (fun k ↦ (μ k).real (A k)) atTop (nhds 1))
    (hB : Tendsto (fun k ↦ (μ k).real (B k)) atTop (nhds 1)) :
    Tendsto (fun k ↦ (μ k).real (A k ∩ B k)) atTop (nhds 1) := by
  have hlow : Tendsto (fun k ↦ 1 - ((1 - (μ k).real (A k)) + (1 - (μ k).real (B k))))
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hA).add
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hB))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k ↦ ?_)
    (fun k ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hcompl := (measureReal_mono (Set.compl_inter (A k) (B k)).le).trans
    (measureReal_union_le (μ := μ k) (A k)ᶜ (B k)ᶜ)
  rw [measureReal_compl ((hAm k).inter (hBm k)), measureReal_compl (hAm k),
    measureReal_compl (hBm k), probReal_univ] at hcompl; linarith

private lemma tendsto_selfRand_lower_efficiency {l : ℕ} (hl : 2 ≤ l)
    {q m : ℕ → ℕ} {target : ℕ → ℝ} (hq2 : ∀ᶠ k : ℕ in atTop, 2 ≤ q k)
    (hm_prob : Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | m k ≤ selfRandRewriteCount (l ^ k) (q k) ω}) atTop (nhds 1))
    (htarg : ∀ᶠ k : ℕ in atTop,
      target k ≤ storageEfficiency (l ^ k) (q k) (m k : ℝ) ((k : ℝ) * Real.log (l : ℝ))) :
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | target k ≤ selfRandRealizedEfficiencyNat l k (q k) ω}) atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm_prob tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hq2, htarg] with k _ hqk ht
    dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    have := isProbabilityMeasure_uniformZModMeasure (l ^ k)
    refine measureReal_mono fun ω hω ↦ ?_
    have hI : 0 ≤ (k : ℝ) * Real.log (l : ℝ) :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l)))
    exact ht.trans ((storageEfficiency_le_of_le (pow_pos (by omega : 0 < l) k) hqk hI hω).trans_eq
      (selfRandRealizedEfficiencyNat_def l k (q k) ω).symm)
  · filter_upwards with k; dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact probReal_pi_zmod_le_one (l ^ k) (l ^ k * q k) _

private lemma uniformBallsProb_ge_eq_one_sub_lt {m n q : ℕ} (hn : 0 < n) :
    1 - uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig m n ↦ maxBinLoad cfg < q) =
      uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig m n ↦ q ≤ maxBinLoad cfg) := by
  have hsum : uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig m n ↦ maxBinLoad cfg < q) +
      uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig m n ↦ q ≤ maxBinLoad cfg) = 1 := by
    rw [uniformBallsProb_def, uniformBallsProb_def, ← add_div, ← Nat.cast_add,
      ← Finset.card_union_of_disjoint, show (Finset.univ.filter fun cfg : BallsConfig m n ↦
        maxBinLoad cfg < q) ∪ (Finset.univ.filter fun cfg : BallsConfig m n ↦
        q ≤ maxBinLoad cfg) = Finset.univ from by ext cfg; simp [lt_or_ge],
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
      div_self (pow_ne_zero _ (Nat.cast_pos.mpr hn).ne')]
    rw [Finset.disjoint_filter]; intro cfg _ h1 h2; omega
  linarith

private lemma tendsto_selfRandRewriteCount_lt_logRegime {l : ℕ} {c d : ℝ}
    (hl : 2 ≤ l) (hc : 0 < c) (hcd : c ≤ d) (hd_lt : d < raabStegerRoot c) :
    let q : ℕ → ℕ := fun k ↦ ⌊d * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1
    let m : ℕ → ℕ := fun k ↦ ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRewriteCount (l ^ k) (q k) ω < m k}) atTop (nhds 1) := by
  intro q m; set δ : ℝ := (d + raabStegerRoot c) / 2
  have hq_le_δ : ∀ᶠ k : ℕ in atTop, (q k : ℝ) ≤ δ * Real.log ((l ^ k : ℕ) : ℝ) := by
    have hlim := Tendsto.const_mul_atTop (by dsimp [δ]; linarith : 0 < δ - d)
      (Tendsto.atTop_mul_const (Real.log_pos (Nat.one_lt_cast.mpr hl)) tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually (eventually_ge_atTop 1)] with k hk
    rw [← Real.log_pow, ← Nat.cast_pow] at hk
    have hfl := Nat.floor_le (mul_nonneg (hc.le.trans hcd) (Real.log_nonneg
      (by exact_mod_cast Nat.one_le_pow k l (by omega) : (1 : ℝ) ≤ ((l ^ k : ℕ) : ℝ))))
    dsimp [q]; rw [Nat.cast_add, Nat.cast_one]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_uniformBallsProb_le_maxBinLoad_logRegime hc
      (by dsimp [δ]; linarith : δ < raabStegerRoot c)).comp (tendsto_natPow_atTop' hl))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hq_le_δ] with k hqk; dsimp only
    let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    have := isProbabilityMeasure_uniformZModMeasure (l ^ k)
    rw [show {ω : Fin (l ^ k * q k) → ZMod (l ^ k) |
          selfRandRewriteCount (l ^ k) (q k) ω < m k} =
        {ω | m k ≤ selfRandRewriteCount (l ^ k) (q k) ω}ᶜ from by ext ω; simp [not_le],
      measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb
        (Nat.succ_le_succ (Nat.zero_le _)) (floor_mul_log_le_mul_succ hl hc.le hcd),
      uniformBallsProb_ge_eq_one_sub_lt (pow_pos (by omega : 0 < l) k)]
    exact uniformBallsProb_filter_mono fun cfg hcfg ↦ Nat.cast_le.mp (hqk.trans hcfg)
  · filter_upwards with k; dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact probReal_pi_zmod_le_one (l ^ k) (l ^ k * q k) _

/-- End-to-end Theorem 3 (`thm:gamma1`, logarithmic regime, lines 583–593) directly on
`selfRandEncode` and `selfRandRealizedEfficiencyNat`. -/
theorem theorem_gamma1_selfRand_logRegime {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    let q : ℕ → ℕ := fun k ↦ ⌊raabStegerRoot c * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ ≤
          selfRandRewriteCount (l ^ k) (q k) ω})
      atTop (nhds 1) ∧
    ∀ ε > 0, Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | (1 - ε) * ((c / raabStegerRoot c) * ((k : ℝ) * Real.log (l : ℝ))) ≤
          selfRandRealizedEfficiencyNat l k (q k) ω})
      atTop (nhds 1) := by
  intro q; have hcd := lt_raabStegerRoot hc; have hd_pos := hc.trans hcd
  have hprob : Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ ≤
          selfRandRewriteCount (l ^ k) (q k) ω}) atTop (nhds 1) := by
    refine (theorem_gamma1_logRegime_upper hl hc).1.congr fun k ↦ ?_
    dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact (measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb
      (Nat.succ_le_succ (Nat.zero_le _)) (floor_mul_log_le_mul_succ hl hc.le hcd.le)).symm
  refine ⟨hprob, fun ε hε ↦ ?_⟩
  have hlnl_pos := Real.log_pos (Nat.one_lt_cast.mpr hl)
  have htarg : ∀ᶠ k : ℕ in atTop,
      (1 - ε) * ((c / raabStegerRoot c) * ((k : ℝ) * Real.log (l : ℝ))) ≤
        storageEfficiency (l ^ k) (q k)
          (⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
          ((k : ℝ) * Real.log (l : ℝ)) := by
    have hlt : (1 - ε) * (c / raabStegerRoot c) < c / raabStegerRoot c := by
      have : 0 < c / raabStegerRoot c := div_pos hc hd_pos; nlinarith
    filter_upwards [eventually_ge_atTop 1,
      (theorem_gamma1_logRegime_upper hl hc).2.eventually (Ici_mem_nhds hlt)] with k hk hle
    have hI_pos := mul_pos (Nat.cast_pos.mpr hk) hlnl_pos
    have h1 := mul_le_mul_of_nonneg_right hle hI_pos.le
    rw [div_mul_cancel₀ _ hI_pos.ne'] at h1; linarith
  exact tendsto_selfRand_lower_efficiency hl (eventually_two_le_floor_log_succ hl hd_pos)
    hprob htarg

/-- End-to-end Theorem 3 (`thm:gamma1`, two-sided logarithmic-regime concentration, lines 583–593)
on `selfRandRealizedEfficiencyNat`: for $l \ge 2$ and $d > 0$, with
$c = -d\, W_0(-e^{-1 - 1/d})$ and $q(k) = \lfloor d \ln(l^k) \rfloor + 1$,
$\gamma_{\mathrm{real}}(k) / (k \ln l) \to c / d$ in probability. -/
theorem theorem_gamma1_selfRand_logRegime_twoSided {l : ℕ} {d : ℝ} (hl : 2 ≤ l) (hd : 0 < d) :
    let c : ℝ := -d * Real.lambertW (-Real.exp (-1 - 1 / d))
    let q : ℕ → ℕ := fun k ↦ ⌊d * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1
    ∀ ε > 0, Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | |selfRandRealizedEfficiencyNat l k (q k) ω /
          ((k : ℝ) * Real.log (l : ℝ)) - c / d| ≤ ε})
      atTop (nhds 1) := by
  intro c q ε hε; have hc_eq : c = raabStegerParam d := rfl
  have hcont := continuousAt_raabStegerParam hd
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhds_iff.mp ((lt_mem_nhds hd).and
    ((hcont.eventually (gt_mem_nhds (raabStegerParam_bounds hd).2)).and
      ((hcont.div_const d).tendsto.eventually
        (Metric.ball_mem_nhds (raabStegerParam d / d) (half_pos hε)))))
  set d₁ : ℝ := d - δ / 2; set d₂ : ℝ := d + δ / 2
  obtain ⟨hd₁_pos, hc₁_lt_d, hc₁_close⟩ := hδ_mem (by
    rw [Metric.mem_ball, Real.dist_eq, show d₁ - d = -(δ / 2) by dsimp [d₁]; ring, abs_neg,
      abs_of_pos (half_pos hδ_pos)]; linarith)
  obtain ⟨hd₂_pos, hc₂_lt_d, hc₂_close⟩ := hδ_mem (by
    rw [Metric.mem_ball, Real.dist_eq, show d₂ - d = δ / 2 by dsimp [d₂]; ring,
      abs_of_pos (half_pos hδ_pos)]; linarith)
  have hd₁_lt_d : d₁ < d := by dsimp [d₁]; linarith
  have hd_lt_d₂ : d < d₂ := by dsimp [d₂]; linarith
  set c₁ := raabStegerParam d₁; set c₂ := raabStegerParam d₂
  have hc₁_pos := raabStegerParam_pos hd₁_pos; have hc₂_pos := raabStegerParam_pos hd₂_pos
  let m₁ : ℕ → ℕ := fun k ↦ ⌊c₁ * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊
  let m₂ : ℕ → ℕ := fun k ↦ ⌊c₂ * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊
  have hm₁_prob : Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | m₁ k ≤ selfRandRewriteCount (l ^ k) (q k) ω}) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (theorem_gamma1_logRegime_upper hl hc₁_pos).1 tendsto_const_nhds (fun k ↦ ?_) (fun k ↦ ?_)
    · dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      rw [measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb
        (Nat.succ_le_succ (Nat.zero_le _)) (floor_mul_log_le_mul_succ hl hc₁_pos.le hc₁_lt_d.le)]
      refine uniformBallsProb_filter_mono fun cfg hcfg ↦ lt_of_lt_of_le hcfg ?_
      rw [raabStegerRoot_raabStegerParam hd₁_pos]
      exact Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_right hd₁_lt_d.le
        (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k l (by omega))))) 1
    · dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      exact probReal_pi_zmod_le_one (l ^ k) (l ^ k * q k) _
  have hrd₂ : d < raabStegerRoot c₂ := by
    rw [raabStegerRoot_raabStegerParam hd₂_pos]; exact hd_lt_d₂
  have hm₂_prob := tendsto_selfRandRewriteCount_lt_logRegime hl hc₂_pos hc₂_lt_d.le hrd₂
  have hlnl_pos := Real.log_pos (Nat.one_lt_cast.mpr hl)
  have hlow_ev := (tendsto_storageEfficiency_log_div hl hc₁_pos hd).eventually
    (Ici_mem_nhds (by
      rw [hc_eq]; rw [Real.dist_eq, abs_lt] at hc₁_close
      linarith : c / d - ε < c₁ / d))
  have hhigh_ev := (tendsto_storageEfficiency_log_div hl hc₂_pos hd).eventually
    (Iic_mem_nhds (by
      rw [hc_eq]; rw [Real.dist_eq, abs_lt] at hc₂_close
      linarith : c₂ / d < c / d + ε))
  have hinter : Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        ({ω | m₁ k ≤ selfRandRewriteCount (l ^ k) (q k) ω} ∩
          {ω | selfRandRewriteCount (l ^ k) (q k) ω < m₂ k})) atTop (nhds 1) := by
    have : ∀ k : ℕ, NeZero (l ^ k) := fun k ↦ ⟨pow_ne_zero k (by omega)⟩
    have : ∀ k : ℕ, IsProbabilityMeasure (uniformZModMeasure (l ^ k)) :=
      fun k ↦ isProbabilityMeasure_uniformZModMeasure (l ^ k)
    exact tendsto_prob_inter_one (fun _ ↦ MeasurableSet.of_discrete)
      (fun _ ↦ MeasurableSet.of_discrete) hm₁_prob hm₂_prob
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinter tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, eventually_two_le_floor_log_succ hl hd,
      hlow_ev, hhigh_ev] with k hk hqk hlow hhigh
    dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    have := isProbabilityMeasure_uniformZModMeasure (l ^ k)
    refine measureReal_mono fun ω ⟨hω₁, hω₂⟩ ↦ ?_
    have hI_pos := mul_pos (Nat.cast_pos.mpr hk) hlnl_pos
    have hle₁ := storageEfficiency_le_of_le (pow_pos (by omega : 0 < l) k) hqk hI_pos.le hω₁
    have hle₂ := storageEfficiency_le_of_le (pow_pos (by omega : 0 < l) k) hqk hI_pos.le hω₂.le
    rw [← selfRandRealizedEfficiencyNat_def] at hle₁ hle₂
    have hdiv₁ := (div_le_div_of_nonneg_right hle₁ hI_pos.le).trans' hlow
    have hdiv₂ := (div_le_div_of_nonneg_right hle₂ hI_pos.le).trans hhigh
    exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hdiv₂, sub_le_comm.mp hdiv₁⟩
  · filter_upwards with k; dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact probReal_pi_zmod_le_one (l ^ k) (l ^ k * q k) _

private lemma tendsto_linearRegime_B_atTop {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      Real.log ((l ^ k : ℕ) : ℝ) / Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)) atTop atTop := by
  have hlnl_pos := Real.log_pos (Nat.one_lt_cast.mpr hl)
  have hI := Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun k : ℕ ↦
      Real.log ((k : ℝ) * Real.log (l : ℝ) / c) / ((k : ℝ) * Real.log (l : ℝ)))
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun x : ℝ ↦ Real.log x / x - Real.log c / x) atTop (nhds 0) := by
        simpa using tendsto_log_div_self.sub (tendsto_const_nhds.div_atTop tendsto_id)
      refine (hsub.comp hI).congr' (eventually_ge_atTop 1 |>.mono fun k hk ↦ ?_)
      have hx_pos := mul_pos (Nat.cast_pos.mpr hk) hlnl_pos
      simp only [Function.comp]; rw [Real.log_div hx_pos.ne' hc.ne']; ring
    · filter_upwards [hI.eventually (eventually_gt_atTop c)] with k hk
      exact div_pos (Real.log_pos ((one_lt_div hc).mpr hk)) (hc.trans hk)
  exact (tendsto_inv_nhdsGT_zero.comp h0).congr'
    (Eventually.of_forall fun k ↦ by simp [Function.comp, inv_div])

/-- End-to-end Theorem 3 (`thm:gamma1`, linear regime, lines 595–598) directly on
`selfRandEncode` and `selfRandRealizedEfficiencyNat`. -/
theorem theorem_gamma1_selfRand_linearRegime {l : ℕ} {c ε : ℝ} (hl : 2 ≤ l) (hc : 0 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let q : ℕ → ℕ := fun k ↦
      ⌊(1 + ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c))⌋₊ + 1
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ ≤ selfRandRewriteCount (l ^ k) (q k) ω})
      atTop (nhds 1) ∧
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | ((1 - ε) / (1 + ε)) * (c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c)) ≤
          selfRandRealizedEfficiencyNat l k (q k) ω})
      atTop (nhds 1) := by
  intro q; have hlnl_pos := Real.log_pos (Nat.one_lt_cast.mpr hl)
  have hB_atTop := tendsto_linearRegime_B_atTop hl hc
  have hm_le_nq : ∀ᶠ k : ℕ in atTop, ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ ≤ l ^ k * q k := by
    filter_upwards [hB_atTop.eventually (eventually_ge_atTop c)] with k hBk
    have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < l) k
    have hlt := Nat.lt_floor_add_one
      ((1 + ε) * (Real.log ((l ^ k : ℕ) : ℝ) / Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)))
    have hq_ge : c ≤ (q k : ℝ) := by
      dsimp [q]; rw [Nat.cast_add, Nat.cast_one]; nlinarith
    exact_mod_cast (show (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) ≤ ((l ^ k * q k : ℕ) : ℝ) from by
      calc (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) ≤ c * ((l ^ k : ℕ) : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (q k : ℝ) * ((l ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq_ge hn_pos.le
        _ = ((l ^ k * q k : ℕ) : ℝ) := by push_cast; ring)
  have hprob : Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ ≤ selfRandRewriteCount (l ^ k) (q k) ω}) atTop (nhds 1) := by
    refine (theorem_gamma1_linearRegime hl hc hε0).1.congr' ?_
    filter_upwards [hm_le_nq] with k hmk; dsimp only
    let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact (measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb
      (Nat.succ_le_succ (Nat.zero_le _)) hmk).symm
  refine ⟨hprob, ?_⟩
  have hq2 : ∀ᶠ k : ℕ in atTop, 2 ≤ q k := by
    filter_upwards [hB_atTop.eventually (eventually_ge_atTop 1)] with k hBk
    have : 1 ≤ ⌊(1 + ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c))⌋₊ := Nat.floor_pos.mpr (by nlinarith)
    dsimp [q]; omega
  have hU_atTop := Real.tendsto_log_atTop.comp
    ((Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop).atTop_div_const hc)
  have htarg : ∀ᶠ k : ℕ in atTop,
      ((1 - ε) / (1 + ε)) * (c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c)) ≤
        storageEfficiency (l ^ k) (q k) (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
          ((k : ℝ) * Real.log (l : ℝ)) := by
    have hlt : (1 - ε) / (1 + ε) < 1 / (1 + ε) :=
      div_lt_div_of_pos_right (by linarith) (by linarith)
    filter_upwards [hU_atTop.eventually (eventually_gt_atTop 0),
      (theorem_gamma1_linearRegime hl hc hε0).2.eventually (Ici_mem_nhds hlt)] with k hU hle
    dsimp only [Function.comp] at hU hle ⊢
    have hcU_pos := mul_pos hc hU
    have h1 := mul_le_mul_of_nonneg_right hle hcU_pos.le
    rwa [div_mul_cancel₀ _ hcU_pos.ne'] at h1
  exact tendsto_selfRand_lower_efficiency hl hq2 hprob htarg

/-- Linear-regime overflow sharpness for `selfRandEncode`: below the Raab–Steger threshold, with
$q(k) = \lfloor (1 - \varepsilon)\frac{\ln(l^k)}{\ln(\ln(l^k)/c)} \rfloor + 1$,
`selfRandRewriteCount (l ^ k) (q k) ω < ⌊c l^k⌋` with probability $1 - o(1)$. -/
theorem theorem_gamma1_selfRand_linearRegime_overflow {l : ℕ} {c ε : ℝ} (hl : 2 ≤ l) (hc : 0 < c)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let q : ℕ → ℕ := fun k ↦
      ⌊(1 - ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c))⌋₊ + 1
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRewriteCount (l ^ k) (q k) ω < ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊})
      atTop (nhds 1) := by
  intro q; have hB_atTop := tendsto_linearRegime_B_atTop hl hc
  have hm_le_nq : ∀ᶠ k : ℕ in atTop, ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ ≤ l ^ k * q k := by
    filter_upwards [hB_atTop.eventually (eventually_ge_atTop (c / (1 - ε)))] with k hBk
    have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < l) k
    have h1e_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hc_le : c ≤ (1 - ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)) := by
      have := mul_le_mul_of_nonneg_left hBk h1e_pos.le
      rwa [mul_div_cancel₀ _ h1e_pos.ne'] at this
    have hlt := Nat.lt_floor_add_one
      ((1 - ε) * (Real.log ((l ^ k : ℕ) : ℝ) / Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)))
    have hq_ge : c ≤ (q k : ℝ) := by dsimp [q]; rw [Nat.cast_add, Nat.cast_one]; linarith
    exact_mod_cast (show (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) ≤ ((l ^ k * q k : ℕ) : ℝ) from by
      calc (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) ≤ c * ((l ^ k : ℕ) : ℝ) := Nat.floor_le (by positivity)
        _ ≤ (q k : ℝ) * ((l ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq_ge hn_pos.le
        _ = ((l ^ k * q k : ℕ) : ℝ) := by push_cast; ring)
  have hq_le : ∀ᶠ k : ℕ in atTop,
      (q k : ℝ) ≤ (1 - ε / 2) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)) := by
    filter_upwards [hB_atTop.eventually (eventually_ge_atTop (2 / ε))] with k hBk
    have hB_nonneg : 0 ≤ Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c) :=
      le_trans (div_nonneg zero_le_two hε0.le) hBk
    have hfl := Nat.floor_le (mul_nonneg (sub_nonneg.mpr hε1.le) hB_nonneg)
    have h1_le : 1 ≤ (ε / 2) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)) := by
      have := mul_le_mul_of_nonneg_left hBk (half_pos hε0).le
      rwa [show (ε / 2) * (2 / ε) = 1 by field_simp] at this
    dsimp [q]; rw [Nat.cast_add, Nat.cast_one]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_uniformBallsProb_le_maxBinLoad_linearRegime hc (half_pos hε0)
      (by linarith : ε / 2 < 1)).comp (tendsto_natPow_atTop' hl))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [hm_le_nq, hq_le] with k hmk hqk; dsimp only [Function.comp]
    let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    have := isProbabilityMeasure_uniformZModMeasure (l ^ k)
    rw [show {ω : Fin (l ^ k * q k) → ZMod (l ^ k) |
          selfRandRewriteCount (l ^ k) (q k) ω < ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊} =
        {ω | ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ ≤ selfRandRewriteCount (l ^ k) (q k) ω}ᶜ from by
          ext ω; simp [not_le],
      measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb
        (Nat.succ_le_succ (Nat.zero_le _)) hmk,
      uniformBallsProb_ge_eq_one_sub_lt (pow_pos (by omega : 0 < l) k)]
    exact uniformBallsProb_filter_mono fun cfg hcfg ↦ Nat.cast_le.mp (hqk.trans hcfg)
  · filter_upwards with k; dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact probReal_pi_zmod_le_one (l ^ k) (l ^ k * q k) _

/-- Overflow witness for the literal $\theta = e - 1$ choice at $c = 1$: with
$q(k) = \lfloor (e - 1)\ln(l^k) \rfloor + 1$ and $m(k) = \lfloor l^k \ln(l^k) \rfloor$,
`selfRandRewriteCount (l ^ k) (q k) ω < m(k)` with probability $1 - o(1)$. -/
theorem theorem_gamma1_literal_theta_overflow_witness {l : ℕ} (hl : 2 ≤ l) :
    let θ : ℝ := Real.exp 1 - 1
    let q : ℕ → ℕ := fun k ↦ ⌊θ * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRewriteCount (l ^ k) (q k) ω <
          ⌊((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊})
      atTop (nhds 1) := by
  intro θ q
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hθ_gt1 : 1 < θ := by dsimp [θ]; linarith
  have hθ_lt : θ < raabStegerRoot 1 := by rw [raabStegerRoot_one_eq_exp]; dsimp [θ]; linarith
  simpa only [one_mul] using
    tendsto_selfRandRewriteCount_lt_logRegime hl zero_lt_one hθ_gt1.le hθ_lt

/-- Overflow witness for the literal choice $q(k) = \lfloor c \ln(l^k) \rfloor + 1$ at any $c > 0$:
since $c < d(c)$, `selfRandRewriteCount (l ^ k) (q k) ω < ⌊c l^k \ln(l^k)⌋` with probability
$1 - o(1)$. -/
theorem theorem_gamma1_literal_c_overflow_witness {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    let q : ℕ → ℕ := fun k ↦ ⌊c * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q k) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRewriteCount (l ^ k) (q k) ω <
          ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊})
      atTop (nhds 1) :=
  tendsto_selfRandRewriteCount_lt_logRegime hl hc le_rfl (lt_raabStegerRoot hc)

private lemma pow_sub_le_descFactorial' (m q : ℕ) : (m - q) ^ q ≤ m.descFactorial q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega)
      ((Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ q) m) q).trans ih)

private lemma tendsto_pow_div_log_pow_atTop {l : ℕ} (hl : 2 ≤ l) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ ((l ^ k : ℕ) : ℝ) / (Real.log ((l ^ k : ℕ) : ℝ)) ^ r) atTop atTop := by
  have hL : Tendsto (fun k : ℕ ↦ Real.log ((l ^ k : ℕ) : ℝ)) atTop atTop :=
    (Tendsto.atTop_mul_const (Real.log_pos (Nat.one_lt_cast.mpr hl))
      tendsto_natCast_atTop_atTop).congr fun k ↦ by rw [Nat.cast_pow, Real.log_pow]
  refine ((Real.tendsto_exp_div_pow_atTop r).comp hL).congr fun k ↦ ?_
  simp only [Function.comp]
  rw [Real.exp_log (by exact_mod_cast pow_pos (by omega : 0 < l) k)]

private lemma tendsto_uniformBallsProb_constQ_overflow {l q : ℕ} (hl : 2 ≤ l) :
    let m : ℕ → ℕ := fun k ↦ ⌊((l ^ k : ℕ) : ℝ) / (Real.log ((l ^ k : ℕ) : ℝ)) ^ 2⌋₊
    Tendsto (fun k : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun cfg : BallsConfig (m k) (l ^ k) ↦
        q ≤ maxBinLoad cfg)) atTop (nhds 1) := by
  intro m
  have hL_atTop : Tendsto (fun k : ℕ ↦ Real.log ((l ^ k : ℕ) : ℝ)) atTop atTop :=
    (Tendsto.atTop_mul_const (Real.log_pos (Nat.one_lt_cast.mpr hl))
      tendsto_natCast_atTop_atTop).congr fun k ↦ by rw [Nat.cast_pow, Real.log_pow]
  have hm_ratio := tendsto_pow_div_log_pow_atTop hl 2
  have h2q_le_m : ∀ᶠ k : ℕ in atTop, 2 * q ≤ m k := by
    filter_upwards [hm_ratio.eventually (eventually_ge_atTop (2 * (q : ℝ)))] with k hk
    exact Nat.le_floor (by exact_mod_cast hk)
  have hnp_atTop : Tendsto (fun k : ℕ ↦
      ((l ^ k : ℕ) : ℝ) *
        uniformBallsProb (binLoadEqEvent (m k) (l ^ k) ⟨0, pow_pos (by omega : 0 < l) k⟩ q))
      atTop atTop := by
    set C : ℝ := 1 / (2 * (q.factorial : ℝ) * (2 : ℝ) ^ q)
    have hC_pos : 0 < C := by positivity
    refine tendsto_atTop_mono' atTop ?_
      (Tendsto.const_mul_atTop hC_pos (tendsto_pow_div_log_pow_atTop hl (2 * q)))
    filter_upwards [eventually_ge_atTop 1, hL_atTop.eventually (eventually_ge_atTop 2),
      hm_ratio.eventually (eventually_ge_atTop (2 * ((q : ℝ) + 1)))] with k hk hL2 hmr
    set n : ℝ := ((l ^ k : ℕ) : ℝ); set L : ℝ := Real.log ((l ^ k : ℕ) : ℝ)
    have hn_ge2 : (2 : ℝ) ≤ n :=
      Nat.ofNat_le_cast.mpr (hl.trans (Nat.le_self_pow (by omega) l))
    have hn_pos : 0 < n := by linarith
    have hL_pos : 0 < L := by linarith
    have h2q : 2 * q ≤ m k :=
      Nat.le_floor (by rw [Nat.cast_mul, Nat.cast_two]; linarith)
    have hqm : q ≤ m k := by omega
    rw [uniformBallsProb_binLoadEqEvent ⟨0, pow_pos (by omega : 0 < l) k⟩ hqm]
    have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hdesc : ((m k - q : ℕ) : ℝ) ^ q ≤ ((m k).choose q : ℝ) * (q.factorial : ℝ) := by
      exact_mod_cast (by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact pow_sub_le_descFactorial' (m k) q)
    have hmq_ge : n / (2 * L ^ 2) ≤ ((m k - q : ℕ) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (n / L ^ 2)
      have hhalf : n / (2 * L ^ 2) = (1 / 2) * (n / L ^ 2) := by ring
      rw [Nat.cast_sub hqm, hhalf]; dsimp [m]; linarith
    have hchoose_ge : (n / (2 * L ^ 2)) ^ q / (q.factorial : ℝ) ≤ ((m k).choose q : ℝ) :=
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmq_ge q) hfact_pos.le).trans
        ((div_le_iff₀ hfact_pos).mpr hdesc)
    have htail_ge : (1 / 2 : ℝ) ≤ (1 - 1 / n) ^ (m k - q) := by
      have hneg : (-2 : ℝ) ≤ -(1 / n) := by
        have : 1 / n ≤ 1 := (div_le_one hn_pos).mpr (by linarith); linarith
      have hbern := one_add_mul_le_pow hneg (m k - q)
      have hmq_le : ((m k - q : ℕ) : ℝ) ≤ n / L ^ 2 :=
        (Nat.cast_le.mpr (Nat.sub_le (m k) q)).trans (Nat.floor_le (by positivity))
      have hprod_le : ((m k - q : ℕ) : ℝ) * (1 / n) ≤ 1 / 2 := by
        calc ((m k - q : ℕ) : ℝ) * (1 / n) ≤ (n / L ^ 2) * (1 / n) :=
              mul_le_mul_of_nonneg_right hmq_le (by positivity)
          _ = 1 / L ^ 2 := by field_simp [hn_pos.ne']
          _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      rw [show (1 : ℝ) + -(1 / n) = 1 - 1 / n by ring] at hbern
      linarith
    have halg : C * (n / L ^ (2 * q)) =
        n * (((n / (2 * L ^ 2)) ^ q / (q.factorial : ℝ)) * (1 / n) ^ q * (1 / 2)) := by
      have hpow : (n / (2 * L ^ 2)) ^ q * (1 / n) ^ q = 1 / ((2 : ℝ) ^ q * L ^ (2 * q)) := by
        rw [← mul_pow, show (n / (2 * L ^ 2)) * (1 / n) = 1 / (2 * L ^ 2) by
          field_simp [hn_pos.ne'], one_div_pow, mul_pow, ← pow_mul]
      dsimp [C]
      calc (1 / (2 * (q.factorial : ℝ) * (2 : ℝ) ^ q)) * (n / L ^ (2 * q))
          = n * ((1 / ((2 : ℝ) ^ q * L ^ (2 * q))) / (q.factorial : ℝ) * (1 / 2)) := by
              field_simp [hfact_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) q).ne',
                (pow_pos hL_pos (2 * q)).ne']
        _ = n * (((n / (2 * L ^ 2)) ^ q / (q.factorial : ℝ)) * (1 / n) ^ q * (1 / 2)) := by
              rw [← hpow]; ring
    rw [halg]
    gcongr
  have hfactor_one : Tendsto (fun k : ℕ ↦ (1 + 1 / (((l ^ k : ℕ) : ℝ) - 1)) ^ (2 * q))
      atTop (nhds 1) := by
    have hn1_atTop : Tendsto (fun k : ℕ ↦ ((l ^ k : ℕ) : ℝ) - 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_natPow_atTop' hl)).atTop_add tendsto_const_nhds
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hn1_atTop)).pow (2 * q)
  have hlb_one : Tendsto (fun k : ℕ ↦
      1 / (1 / (((l ^ k : ℕ) : ℝ) *
        uniformBallsProb (binLoadEqEvent (m k) (l ^ k) ⟨0, pow_pos (by omega : 0 < l) k⟩ q)) +
        (1 + 1 / (((l ^ k : ℕ) : ℝ) - 1)) ^ (2 * q))) atTop (nhds 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnp_atTop).add hfactor_one) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_one tendsto_const_nhds ?_
    (Eventually.of_forall fun k ↦ uniformBallsProb_le_one (Nat.one_le_pow k l (by omega)) _)
  filter_upwards [eventually_ge_atTop 1, h2q_le_m,
    hnp_atTop.eventually (eventually_gt_atTop 0)] with k hk h2qm hnp_pos
  have hn2 : 2 ≤ l ^ k := hl.trans (Nat.le_self_pow (by omega) l)
  have hp_pos : 0 < uniformBallsProb (binLoadEqEvent (m k) (l ^ k) ⟨0, by omega⟩ q) :=
    pos_of_mul_pos_right hnp_pos (by positivity : (0 : ℝ) ≤ ((l ^ k : ℕ) : ℝ))
  exact inv_add_le_uniformBallsProb_le_maxBinLoad hn2 h2qm hp_pos

/-- Constant-$q$ refutation of the literal constant-cell-level efficiency claim: for every fixed
integer $q \ge 2$ and alphabet base $l \ge 2$, setting $m(k) = \lfloor l^k / (\ln(l^k))^2 \rfloor$,
overflow occurs before $m(k)$ rewrites with probability $1 - o(1)$, and the realized storage
efficiency `selfRandRealizedEfficiencyNat l k q` converges to $0$ in probability. -/
theorem theorem_gamma1_literal_constQ_tendsto_zero {l q : ℕ} (hl : 2 ≤ l) (hq : 2 ≤ q) :
    let m : ℕ → ℕ := fun k ↦ ⌊((l ^ k : ℕ) : ℝ) / (Real.log ((l ^ k : ℕ) : ℝ)) ^ 2⌋₊
    Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRewriteCount (l ^ k) q ω < m k})
      atTop (nhds 1) ∧
    ∀ {ε : ℝ}, 0 < ε → Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRealizedEfficiencyNat l k q ω ≤ ε})
      atTop (nhds 1) := by
  intro m
  have hL_atTop : Tendsto (fun k : ℕ ↦ Real.log ((l ^ k : ℕ) : ℝ)) atTop atTop :=
    (Tendsto.atTop_mul_const (Real.log_pos (Nat.one_lt_cast.mpr hl))
      tendsto_natCast_atTop_atTop).congr fun k ↦ by rw [Nat.cast_pow, Real.log_pow]
  have hm_le_nq : ∀ᶠ k : ℕ in atTop, m k ≤ l ^ k * q := by
    filter_upwards [hL_atTop.eventually (eventually_ge_atTop 1)] with k hL1
    have hL2 : 1 ≤ (Real.log ((l ^ k : ℕ) : ℝ)) ^ 2 := by nlinarith
    have hn_nonneg : (0 : ℝ) ≤ ((l ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
    have hm_le_n : (m k : ℝ) ≤ ((l ^ k : ℕ) : ℝ) :=
      (Nat.floor_le (by positivity)).trans (div_le_self hn_nonneg hL2)
    have hmn : m k ≤ l ^ k := by exact_mod_cast hm_le_n
    exact hmn.trans (Nat.le_mul_of_pos_right (l ^ k) (by omega))
  have hlt_prob : Tendsto (fun k : ℕ ↦
      let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
      (Measure.pi fun _ : Fin (l ^ k * q) ↦ uniformZModMeasure (l ^ k)).real
        {ω | selfRandRewriteCount (l ^ k) q ω < m k}) atTop (nhds 1) := by
    refine (tendsto_uniformBallsProb_constQ_overflow (q := q) hl).congr' ?_
    filter_upwards [hm_le_nq] with k hmk; dsimp only
    let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    have := isProbabilityMeasure_uniformZModMeasure (l ^ k)
    rw [show {ω : Fin (l ^ k * q) → ZMod (l ^ k) | selfRandRewriteCount (l ^ k) q ω < m k} =
        {ω | m k ≤ selfRandRewriteCount (l ^ k) q ω}ᶜ from by ext ω; simp [not_le],
      measureReal_compl MeasurableSet.of_discrete, probReal_univ,
      measureReal_selfRandRewriteCount_ge_eq_uniformBallsProb (by omega : 1 ≤ q) hmk,
      uniformBallsProb_ge_eq_one_sub_lt (pow_pos (by omega : 0 < l) k)]
  refine ⟨hlt_prob, fun {ε} hε ↦ ?_⟩
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hq : (1 : ℝ) < q)
  have hbound_zero : Tendsto (fun k : ℕ ↦
      1 / (((q : ℝ) - 1) * Real.log ((l ^ k : ℕ) : ℝ))) atTop (nhds 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Tendsto.const_mul_atTop hq1_pos hL_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlt_prob tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hL_atTop.eventually (eventually_gt_atTop 0),
      hbound_zero.eventually (Iic_mem_nhds hε)] with k _ hL_pos hbd
    dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    have := isProbabilityMeasure_uniformZModMeasure (l ^ k)
    refine measureReal_mono fun ω hω ↦ ?_
    have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega : 0 < l) k
    have hL_eq : (k : ℝ) * Real.log (l : ℝ) = Real.log ((l ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
    have hI_nonneg : 0 ≤ (k : ℝ) * Real.log (l : ℝ) := hL_eq ▸ hL_pos.le
    have hle := storageEfficiency_le_of_le (pow_pos (by omega : 0 < l) k) hq
      hI_nonneg (Nat.le_of_lt hω)
    rw [← selfRandRealizedEfficiencyNat_def] at hle
    refine hle.trans (le_trans ?_ hbd)
    rw [storageEfficiency_def, hL_eq]
    calc (m k : ℝ) * Real.log ((l ^ k : ℕ) : ℝ) / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1))
        ≤ (((l ^ k : ℕ) : ℝ) / (Real.log ((l ^ k : ℕ) : ℝ)) ^ 2) *
            Real.log ((l ^ k : ℕ) : ℝ) / (((l ^ k : ℕ) : ℝ) * ((q : ℝ) - 1)) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = 1 / (((q : ℝ) - 1) * Real.log ((l ^ k : ℕ) : ℝ)) := by
          field_simp [hn_pos.ne', hL_pos.ne', hq1_pos.ne']
  · filter_upwards with k; dsimp only; let _ : NeZero (l ^ k) := ⟨pow_ne_zero k (by omega)⟩
    exact probReal_pi_zmod_le_one (l ^ k) (l ^ k * q) _

/-! ### Part 3: Remark 8 Constant Comparison -/

/-- Remark 8 constant comparison: for every $c > 0$, $c / d(c) < 1$ because $c < d(c)$. -/
theorem div_raabStegerRoot_lt_one {c : ℝ} (hc : 0 < c) : c / raabStegerRoot c < 1 :=
  (div_lt_one (hc.trans (lt_raabStegerRoot hc))).mpr (lt_raabStegerRoot hc)

/-- Remark 8 constant comparison: for every $c \ge 1$, $c / (d(c) - 1) < 1$ because
$f_c(c + 1) = (c + 1)\ln\frac{c}{c + 1} + 2 > 0$, forcing $d(c) > c + 1$. -/
theorem div_raabStegerRoot_sub_one_lt_one {c : ℝ} (hc : 1 ≤ c) :
    c / (raabStegerRoot c - 1) < 1 := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc; have hc1_pos : 0 < c + 1 := by linarith
  have hlog_lt : Real.log ((c + 1) / c) < 1 / c := by
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hc1_pos hc_pos)
      ((one_lt_div hc_pos).mpr (by linarith)).ne'
    have h2 : (c + 1) / c - 1 = 1 / c := by field_simp; ring
    linarith
  have hmul_lt := (lt_div_iff₀' hc1_pos).mp
    (hlog_lt.trans_le (by rw [div_le_div_iff₀ hc_pos hc1_pos]; linarith : 1 / c ≤ 2 / (c + 1)))
  have hf_pos : 0 < raabStegerFunc c (c + 1) := by
    rw [raabStegerFunc_def, show Real.log c - Real.log (c + 1) = -Real.log ((c + 1) / c) from by
      rw [Real.log_div hc1_pos.ne' hc_pos.ne']; ring]; linarith
  have hc1_lt : c + 1 < raabStegerRoot c := by
    by_contra hle; push Not at hle
    have hanti := strictAntiOn_raabStegerFunc hc_pos (lt_raabStegerRoot hc_pos).le
      (by linarith : c ≤ c + 1)
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq, raabStegerFunc_raabStegerRoot hc_pos] at hf_pos; exact lt_irrefl 0 hf_pos
    · have := hanti hlt; rw [raabStegerFunc_raabStegerRoot hc_pos] at this; linarith
  exact (div_lt_one (by linarith : 0 < raabStegerRoot c - 1)).mpr (by linarith)

end Papers.arxiv_0910_2005
