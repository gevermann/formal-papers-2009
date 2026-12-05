module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0910_2005.RaabSteger

/-!
# Raab–Steger Maximum-Load Asymptotics: Two-Sided Concentration & End-to-End Theorem 3

Formalizes the Raab–Steger (1998) Theorem 1 lower bounds and two-sided concentration in both
the logarithmic regime ($m = c n \ln n$) and the linear regime ($m = c n$), and connects them
end-to-end to the flash-memory storage efficiency `storageEfficiency` in Theorem 3 (`thm:gamma1`,
lines 573–598) of Fan Zhang and Henry D. Pfister, *Modulation Codes for Flash Memory Based on
Load-Balancing Theory* (`arXiv:0910.2005v1`).

## Main declarations

* `tendsto_uniformBallsProb_le_maxBinLoad_logRegime`, `theorem_raabSteger_logRegime`:
  Raab–Steger (1998) Theorem 1 lower bound and two-sided concentration in the logarithmic regime
  $m = c n \ln n$.
* `tendsto_uniformBallsProb_maxBinLoad_le_linearRegime`,
  `tendsto_uniformBallsProb_le_maxBinLoad_linearRegime`, `theorem_raabSteger_linearRegime`:
  Raab–Steger (1998) Theorem 1 upper bound, lower bound, and two-sided concentration in the
  linear regime $m = c n$.
* `one_lt_raabStegerRoot_of_one_le`, `theorem_gamma1_logRegime_upper`,
  `theorem_gamma1_logRegime_lower`, `theorem_gamma1_linearRegime`,
  `tendsto_storageEfficiency_linearRegime_exact`:
  end-to-end probabilistic Theorem 3 (`thm:gamma1`) connecting `maxBinLoad` safety/overflow
  thresholds to `storageEfficiency` for $n = l^k$ ($l \ge 2$, $k \to \infty$).
-/

public section

namespace Papers.arxiv_0910_2005

open Filter Topology
open scoped BigOperators

/-! ### Part 1: Raab–Steger (1998) Theorem 1 — Logarithmic Regime Lower Bound & Concentration -/

private lemma pow_sub_le_descFactorial (m k : ℕ) : (m - k) ^ k ≤ m.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega)
      ((Nat.pow_le_pow_left (Nat.sub_le_sub_left (Nat.le_succ k) m) k).trans ih)

private lemma singleBinEqProb_ge {m n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) :
    (1 / (Real.exp 1 * (k : ℝ))) *
      ((((m : ℝ) - (k : ℝ)) / (n : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k *
      (1 - 1 / (n : ℝ)) ^ m ≤ singleBinEqProb m n k := by
  have hn_pos_nat : 0 < n := by omega
  rw [singleBinEqProb_eq_of_pos hn_pos_nat, uniformBallsProb_binLoadEqEvent ⟨0, hn_pos_nat⟩ hkm]
  have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1sub_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; exact hn_gt
  have hpow_sub : (1 - 1 / (n : ℝ)) ^ m ≤ (1 - 1 / (n : ℝ)) ^ (m - k) :=
    pow_le_pow_of_le_one h1sub_pos.le (by linarith [div_pos one_pos hn_pos]) (Nat.sub_le m k)
  have hdesc : ((m - k : ℕ) : ℝ) ^ k ≤ (m.choose k : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact pow_sub_le_descFactorial m k)
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_ge : (1 / (Real.exp 1 * (k : ℝ))) *
      (((m : ℝ) - (k : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k ≤ (m.choose k : ℝ) := by
    have heq : (1 / (Real.exp 1 * (k : ℝ))) *
        (((m : ℝ) - (k : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k =
        ((m - k : ℕ) : ℝ) ^ k / (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) := by
      rw [Nat.cast_sub hkm]; simp only [div_pow, mul_pow]; field_simp
    exact heq.le.trans ((div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg _) k) hfact_pos
      (factorial_le_exp_mul_self_div_exp_pow hk)).trans ((div_le_iff₀ hfact_pos).mpr hdesc))
  have hmul_eq : (1 / (Real.exp 1 * (k : ℝ))) *
      ((((m : ℝ) - (k : ℝ)) / (n : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k =
      ((1 / (Real.exp 1 * (k : ℝ))) * (((m : ℝ) - (k : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k) *
        (1 / (n : ℝ)) ^ k := by simp only [div_pow, one_pow, mul_pow]; field_simp
  rw [hmul_eq]; gcongr

private lemma one_sub_inv_pow_ge_exp {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Real.exp (-(m : ℝ) / ((n : ℝ) - 1)) ≤ (1 - 1 / (n : ℝ)) ^ m := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn_gt
  have h1sub_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; exact hn_gt
  have hlog_inv : -(1 / ((n : ℝ) - 1)) ≤ Real.log (1 - 1 / (n : ℝ)) := by
    have hdiv_eq : (1 - 1 / (n : ℝ))⁻¹ = (n : ℝ) / ((n : ℝ) - 1) := by
      have := hn_pos.ne'; have := hn1_pos.ne'; field_simp
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
    have hsub : (n : ℝ) / ((n : ℝ) - 1) - 1 = 1 / ((n : ℝ) - 1) := by
      have := hn1_pos.ne'; field_simp; ring
    rw [hsub, ← hdiv_eq, Real.log_inv] at hlog_le; linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1sub_pos, Real.exp_le_exp]
  calc -(m : ℝ) / ((n : ℝ) - 1) = -(1 / ((n : ℝ) - 1)) * (m : ℝ) := by ring
    _ ≤ Real.log (1 - 1 / (n : ℝ)) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_inv (Nat.cast_nonneg m)

private lemma singleBinEqProb_log_ge {m n k : ℕ} {a : ℝ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m) (ha : 0 < a)
    (hmk : a ≤ ((m : ℝ) - (k : ℝ)) / (n : ℝ)) :
    (1 / (Real.exp 1 * (k : ℝ))) *
      Real.exp (Real.log (n : ℝ) + (k : ℝ) * Real.log (a * Real.exp 1 / (k : ℝ)) -
        (m : ℝ) / ((n : ℝ) - 1)) ≤ (n : ℝ) * singleBinEqProb m n k := by
  have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hbase_pos : 0 < a * Real.exp 1 / (k : ℝ) := by positivity
  have hbase := singleBinEqProb_ge hn hk hkm; have h1sub := one_sub_inv_pow_ge_exp hn m
  have hmk_nonneg : 0 ≤ (m : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkm)
  have hpow_le : (a * Real.exp 1 / (k : ℝ)) ^ k ≤
      ((((m : ℝ) - (k : ℝ)) / (n : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k :=
    pow_le_pow_left₀ hbase_pos.le (by gcongr) k
  have hexp_eq : (n : ℝ) * (a * Real.exp 1 / (k : ℝ)) ^ k *
      Real.exp (-(m : ℝ) / ((n : ℝ) - 1)) =
      Real.exp (Real.log (n : ℝ) + (k : ℝ) * Real.log (a * Real.exp 1 / (k : ℝ)) -
        (m : ℝ) / ((n : ℝ) - 1)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
    nth_rw 1 [(Real.exp_log hn_pos).symm]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (1 / (Real.exp 1 * (k : ℝ))) *
        Real.exp (Real.log (n : ℝ) + (k : ℝ) * Real.log (a * Real.exp 1 / (k : ℝ)) -
          (m : ℝ) / ((n : ℝ) - 1))
      = (n : ℝ) * ((1 / (Real.exp 1 * (k : ℝ))) * (a * Real.exp 1 / (k : ℝ)) ^ k *
          Real.exp (-(m : ℝ) / ((n : ℝ) - 1))) := by rw [← hexp_eq]; ring
    _ ≤ (n : ℝ) * ((1 / (Real.exp 1 * (k : ℝ))) *
          ((((m : ℝ) - (k : ℝ)) / (n : ℝ)) * Real.exp 1 / (k : ℝ)) ^ k *
          (1 - 1 / (n : ℝ)) ^ m) := by gcongr
    _ ≤ (n : ℝ) * singleBinEqProb m n k := mul_le_mul_of_nonneg_left hbase hn_pos.le

private lemma one_sub_pow_ge_exp_neg_two_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (k : ℕ) :
    Real.exp (-2 * (k : ℝ) * ε) ≤ (1 - ε) ^ k := by
  have hpos : 0 < 1 - ε := by linarith
  have hlog : -2 * ε ≤ Real.log (1 - ε) := by
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hle
    have hsub : (1 - ε)⁻¹ - 1 ≤ 2 * ε := by
      rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]; nlinarith
    linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, Real.exp_le_exp]
  calc -2 * (k : ℝ) * ε = (-2 * ε) * (k : ℝ) := by ring
    _ ≤ Real.log (1 - ε) * (k : ℝ) := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg k)

private lemma tendsto_one_add_inv_pred_pow_two_mul_one {k : ℕ → ℕ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k n)) atTop (nhds 1) := by
  have hlog_zero : Tendsto (fun n : ℕ ↦
      Real.log ((1 + 1 / ((n : ℝ) - 1)) ^ (2 * k n))) atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ ↦ 4 * ((k n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
      rw [Real.log_pow]
      exact mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn_gt
      have hlog_le : Real.log (1 + 1 / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / ((n : ℝ) - 1))]
      have hinv_le : 1 / ((n : ℝ) - 1) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ hn1_pos hn_pos]
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_two]
      calc (2 * (k n : ℝ)) * Real.log (1 + 1 / ((n : ℝ) - 1))
          ≤ (2 * (k n : ℝ)) * (2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hlog_le.trans hinv_le) (by positivity)
        _ = 4 * ((k n : ℝ) / (n : ℝ)) := by ring
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Real.exp (Real.log ((1 + 1 / ((n : ℝ) - 1)) ^ (2 * k n)))) atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hlog_zero
  refine hexp_lim.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have : 0 < (n : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hn)
  exact Real.exp_log (by positivity)

private lemma tendsto_uniformBallsProb_le_maxBinLoad_of_secondMoment
    {m : ℕ → ℕ} {k : ℕ → ℕ} {K : ℕ → ℝ}
    (hk_ge : ∀ᶠ n : ℕ in atTop, K n ≤ (k n : ℝ))
    (hk_div_n : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (h2k_le_m : ∀ᶠ n : ℕ in atTop, 2 * k n ≤ m n)
    (hnp_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * singleBinEqProb (m n) n (k n)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig (m n) n ↦
        K n ≤ (maxBinLoad ω : ℝ))) atTop (nhds 1) := by
  have hlb_one : Tendsto (fun n : ℕ ↦
      1 / (1 / ((n : ℝ) * singleBinEqProb (m n) n (k n)) +
        (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k n))) atTop (nhds 1) := by
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (1 : ℝ))).div
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnp_atTop).add
        (tendsto_one_add_inv_pred_pow_two_mul_one hk_div_n)) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_one tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one hn _)
  filter_upwards [eventually_ge_atTop 2, hk_ge, h2k_le_m,
    hnp_atTop.eventually (eventually_gt_atTop 0)] with n hn hK h2km hnp_pos
  have hn_pos : 0 < n := by omega
  have hp_pos : 0 < uniformBallsProb (binLoadEqEvent (m n) n ⟨0, hn_pos⟩ (k n)) := by
    rw [singleBinEqProb_eq_of_pos hn_pos] at hnp_pos
    exact pos_of_mul_pos_right hnp_pos (Nat.cast_pos.mpr hn_pos).le
  rw [singleBinEqProb_eq_of_pos hn_pos]
  exact (inv_add_le_uniformBallsProb_le_maxBinLoad hn h2km hp_pos).trans
    (uniformBallsProb_filter_mono fun ω hω ↦ hK.trans (Nat.cast_le.mpr hω))

private lemma tendsto_ceil_mul_log_div_log {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (⌈δ * Real.log (n : ℝ)⌉₊ : ℝ) / Real.log (n : ℝ))
      atTop (nhds δ) := by
  have hup : Tendsto (fun n : ℕ ↦ δ + 1 / Real.log (n : ℝ)) atTop (nhds δ) := by
    simpa using (tendsto_const_nhds (x := δ)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_natCast_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    rw [le_div_iff₀ (Real.log_pos (Nat.one_lt_cast.mpr hn))]; exact Nat.le_ceil _
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
    have hlt : (⌈δ * Real.log (n : ℝ)⌉₊ : ℝ) < δ * Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hδ.le hln_pos.le)
    calc (⌈δ * Real.log (n : ℝ)⌉₊ : ℝ) / Real.log (n : ℝ)
        ≤ (δ * Real.log (n : ℝ) + 1) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlt.le hln_pos.le
      _ = δ + 1 / Real.log (n : ℝ) := by have := hln_pos.ne'; field_simp

private lemma tendsto_uniformBallsProb_le_maxBinLoad_logRegime_of_gt {c δ : ℝ}
    (hc : 0 < c) (hcδ : c < δ) (hδd : δ < raabStegerRoot c) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
        ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊ n ↦
        δ * Real.log (n : ℝ) ≤ (maxBinLoad ω : ℝ)))
      atTop (nhds 1) := by
  set η : ℝ := raabStegerFunc c δ
  have hη_pos : 0 < η := by
    have hanti := strictAntiOn_raabStegerFunc hc hcδ.le (lt_raabStegerRoot hc).le hδd
    rwa [raabStegerFunc_raabStegerRoot hc] at hanti
  let m : ℕ → ℕ := fun n ↦ ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊
  let k : ℕ → ℕ := fun n ↦ ⌈δ * Real.log (n : ℝ)⌉₊
  have hk_div_log := tendsto_ceil_mul_log_div_log (hc.trans hcδ)
  have hk_div_n : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hmul_zero : Tendsto (fun n : ℕ ↦
        ((k n : ℝ) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
      simpa using hk_div_log.mul tendsto_log_div_natCast_atTop
    refine hmul_zero.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
    have hln_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne'
    dsimp [k]; field_simp
  have hf_tend : Tendsto (fun n : ℕ ↦ raabStegerFunc c ((k n : ℝ) / Real.log (n : ℝ)))
      atTop (nhds η) :=
    (hasDerivAt_raabStegerFunc c (hc.trans hcδ).ne').continuousAt.tendsto.comp hk_div_log
  have h2k_le_m : ∀ᶠ n : ℕ in atTop, 2 * k n ≤ m n := by
    have hratio : Tendsto (fun n : ℕ ↦
        2 * ((k n : ℝ) / (n : ℝ)) / Real.log (n : ℝ) + 1 / ((n : ℝ) * Real.log (n : ℝ)))
        atTop (nhds 0) := by
      simpa using (((tendsto_const_nhds (x := (2 : ℝ))).mul hk_div_n).div_atTop
        tendsto_log_natCast_atTop).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ tendsto_log_natCast_atTop))
    filter_upwards [eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds hc)] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
    have hlt' : (2 * (k n : ℝ) + 1) / ((n : ℝ) * Real.log (n : ℝ)) < c := by
      convert hlt using 1; have := hn_pos.ne'; have := hln_pos.ne'; field_simp
    have hlt'' : 2 * (k n : ℝ) + 1 < c * (n : ℝ) * Real.log (n : ℝ) := by
      rw [mul_assoc]; exact (div_lt_iff₀ (mul_pos hn_pos hln_pos)).mp hlt'
    have hm_gt : c * (n : ℝ) * Real.log (n : ℝ) < (m n : ℝ) + 1 :=
      Nat.lt_floor_add_one (c * (n : ℝ) * Real.log (n : ℝ))
    exact (Nat.cast_lt.mp (by push_cast; linarith : ((2 * k n : ℕ) : ℝ) < (m n : ℝ))).le
  have hnp_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * singleBinEqProb (m n) n (k n))
      atTop atTop := by
    let ε : ℕ → ℝ := fun n ↦ ((k n : ℝ) + 1) / (c * (n : ℝ) * Real.log (n : ℝ))
    have hε_zero : Tendsto ε atTop (nhds 0) := by
      have hsum : Tendsto (fun n : ℕ ↦ ((k n : ℝ) / (n : ℝ)) / (c * Real.log (n : ℝ)) +
          1 / (c * (n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
        simpa using (hk_div_n.div_atTop
          (Tendsto.const_mul_atTop hc tendsto_log_natCast_atTop)).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            ((Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop).atTop_mul_atTop₀
              tendsto_log_natCast_atTop))
      refine hsum.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have hln_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne'
      dsimp [ε]; field_simp
    have hkε_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) * ε n) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦
          ((k n : ℝ) / Real.log (n : ℝ)) * ((k n : ℝ) / (n : ℝ) + 1 / (n : ℝ)) / c)
          atTop (nhds 0) := by
        simpa using (hk_div_log.mul (hk_div_n.add tendsto_inv_natCast_atTop)).div_const c
      refine h1.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
      have hln_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne'
      dsimp [k, ε]; field_simp
    have hrem_zero : Tendsto (fun n : ℕ ↦
        2 * ((k n : ℝ) * ε n) + c * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hkε_zero).add
        ((tendsto_const_nhds.mul tendsto_log_div_natCast_atTop).mul tendsto_natCast_div_pred_atTop)
    have hmain_atTop : Tendsto (fun n : ℕ ↦
        Real.exp (-2) * (Real.exp ((η / 2) * Real.log (n : ℝ)) / (k n : ℝ))) atTop atTop := by
      have hrec : Tendsto (fun n : ℕ ↦ 1 / ((k n : ℝ) / Real.log (n : ℝ)))
          atTop (nhds (1 / δ)) := tendsto_const_nhds.div hk_div_log (hc.trans hcδ).ne'
      have hdiv_atTop : Tendsto (fun n : ℕ ↦
          Real.exp ((η / 2) * Real.log (n : ℝ)) / (k n : ℝ)) atTop atTop := by
        have hprod := Tendsto.atTop_mul_pos (one_div_pos.mpr (hc.trans hcδ))
          ((tendsto_exp_mul_div_self_atTop (half_pos hη_pos)).comp tendsto_log_natCast_atTop) hrec
        refine hprod.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
        have hln_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hn)).ne'
        simp only [Function.comp]; field_simp
      exact Tendsto.const_mul_atTop (Real.exp_pos (-2)) hdiv_atTop
    refine tendsto_atTop_mono' atTop ?_ hmain_atTop
    filter_upwards [eventually_ge_atTop 2, h2k_le_m,
      hf_tend.eventually (lt_mem_nhds (half_lt_self hη_pos)),
      hε_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hrem_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn h2km hf_gt hε_lt hrem_lt
    have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn_gt
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
    have hk_ge : 1 ≤ k n := Nat.one_le_ceil_iff.mpr (mul_pos (hc.trans hcδ) hln_pos)
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_ge
    have hε0 : 0 ≤ ε n := by dsimp [ε]; positivity
    have h1mε_pos : 0 < 1 - ε n := by linarith
    set a : ℝ := c * Real.log (n : ℝ) * (1 - ε n)
    have ha_pos : 0 < a := mul_pos (mul_pos hc hln_pos) h1mε_pos
    have hm_gt := Nat.lt_floor_add_one (c * (n : ℝ) * Real.log (n : ℝ))
    have hm_le : (m n : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hmk_ge : a ≤ ((m n : ℝ) - (k n : ℝ)) / (n : ℝ) := by
      have hrew : a = (c * (n : ℝ) * Real.log (n : ℝ) - 1 - (k n : ℝ)) / (n : ℝ) := by
        dsimp [a, ε]; have := hn_pos.ne'; have := hln_pos.ne'; field_simp; ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hbase := singleBinEqProb_log_ge hn hk_ge (by omega : k n ≤ m n) ha_pos hmk_ge
    have h1sub_log : -2 * (k n : ℝ) * ε n ≤ (k n : ℝ) * Real.log (1 - ε n) := by
      rw [← Real.exp_le_exp, mul_comm (k n : ℝ), ← Real.rpow_def_of_pos h1mε_pos,
        Real.rpow_natCast]
      exact one_sub_pow_ge_exp_neg_two_mul hε0 hε_lt.le (k n)
    set x : ℝ := (k n : ℝ) / Real.log (n : ℝ)
    have hx_pos : 0 < x := div_pos hk_pos hln_pos
    have hlog_split : Real.log (a * Real.exp 1 / (k n : ℝ)) =
        Real.log (c / x * Real.exp 1) + Real.log (1 - ε n) := by
      have hrew : a * Real.exp 1 / (k n : ℝ) = (c / x * Real.exp 1) * (1 - ε n) := by
        dsimp [a, x]; have := hln_pos.ne'; have := hk_pos.ne'; field_simp
      rw [hrew, Real.log_mul (by positivity) h1mε_pos.ne']
    have hrs_eq : Real.log (n : ℝ) + (k n : ℝ) * Real.log (c / x * Real.exp 1) -
        c * Real.log (n : ℝ) = raabStegerFunc c x * Real.log (n : ℝ) := by
      have hk_eq : (k n : ℝ) = x * Real.log (n : ℝ) := by dsimp [x]; have := hln_pos.ne'; field_simp
      rw [hk_eq, ← log_raabSteger_eq hc hx_pos]
    have hm_div_le : (m n : ℝ) / ((n : ℝ) - 1) ≤
        c * Real.log (n : ℝ) + c * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
      have hrew : (c * (n : ℝ) * Real.log (n : ℝ)) / ((n : ℝ) - 1) =
          c * Real.log (n : ℝ) + c * (Real.log (n : ℝ) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
        have := hn_pos.ne'; have := hn1_pos.ne'; field_simp; ring
      rw [← hrew]; exact div_le_div_of_nonneg_right hm_le hn1_pos.le
    have hexp_arg_ge : (η / 2) * Real.log (n : ℝ) - 1 ≤
        Real.log (n : ℝ) + (k n : ℝ) * Real.log (a * Real.exp 1 / (k n : ℝ)) -
          (m n : ℝ) / ((n : ℝ) - 1) := by
      rw [hlog_split, mul_add]
      have h1 : (η / 2) * Real.log (n : ℝ) ≤ raabStegerFunc c x * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hf_gt.le hln_pos.le
      linarith
    have hmain_rew : Real.exp (-2) * (Real.exp ((η / 2) * Real.log (n : ℝ)) / (k n : ℝ)) =
        (1 / (Real.exp 1 * (k n : ℝ))) * Real.exp ((η / 2) * Real.log (n : ℝ) - 1) := by
      rw [sub_eq_add_neg, Real.exp_add, show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.exp_add,
        Real.exp_neg]; ring
    rw [hmain_rew]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg_ge) (by positivity)).trans hbase
  exact tendsto_uniformBallsProb_le_maxBinLoad_of_secondMoment
    (eventually_ge_atTop 2 |>.mono fun n _ ↦ Nat.le_ceil _) hk_div_n h2k_le_m hnp_atTop

/-- Raab–Steger (1998) Theorem 1 lower bound in the logarithmic regime $m = c n \ln n$:
for every $c > 0$ and every $\delta < d(c)$,
$\lim_{n \to \infty} \Pr\{\delta \ln n \le \mathrm{maxBinLoad}\,\omega\} = 1$. -/
theorem tendsto_uniformBallsProb_le_maxBinLoad_logRegime {c δ : ℝ} (hc : 0 < c)
    (hδ : δ < raabStegerRoot c) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
        ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊ n ↦
        δ * Real.log (n : ℝ) ≤ (maxBinLoad ω : ℝ)))
      atTop (nhds 1) := by
  set d : ℝ := raabStegerRoot c; have hcd : c < d := lt_raabStegerRoot hc
  have ht := tendsto_uniformBallsProb_le_maxBinLoad_logRegime_of_gt hc
    (lt_of_lt_of_le (by linarith) (le_max_right δ ((c + d) / 2))) (max_lt hδ (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one hn _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact uniformBallsProb_filter_mono fun ω hω ↦
    (mul_le_mul_of_nonneg_right (le_max_left δ _)
      (Real.log_nonneg (Nat.one_le_cast.mpr hn))).trans hω

/-- Raab–Steger (1998) Theorem 1 two-sided concentration in the logarithmic regime
$m = c n \ln n$ (`flashcodes.tex`, line 585): for every $c > 0$,
$\lim_{n \to \infty} \Pr\{(d(c) - 1)\ln n \le \mathrm{maxBinLoad}\,\omega \le d(c)\ln n\} = 1$. -/
theorem theorem_raabSteger_logRegime {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
        ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊ n ↦
        (raabStegerRoot c - 1) * Real.log (n : ℝ) ≤ (maxBinLoad ω : ℝ) ∧
          (maxBinLoad ω : ℝ) ≤ raabStegerRoot c * Real.log (n : ℝ)))
      atTop (nhds 1) := by
  refine (tendsto_uniformBallsProb_inter_one
    (tendsto_uniformBallsProb_le_maxBinLoad_logRegime hc
      (by linarith : raabStegerRoot c - 1 < raabStegerRoot c))
    (tendsto_uniformBallsProb_maxBinLoad_le_raabStegerRoot hc)).congr fun n ↦ ?_
  congr 1; ext ω; simp [Finset.mem_inter, Finset.mem_filter]

/-! ### Part 2: Raab–Steger (1998) Theorem 1 — Linear Regime ($m = c n$) -/

private lemma tendsto_log_div_log_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / c)) atTop atTop := by
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) / c) / Real.log (n : ℝ))
      atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun x : ℝ ↦ Real.log x / x - Real.log c / x) atTop (nhds 0) := by
        simpa using tendsto_log_div_self.sub (tendsto_const_nhds.div_atTop tendsto_id)
      refine (hsub.comp tendsto_log_natCast_atTop).congr'
        (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hn)
      simp only [Function.comp]; rw [Real.log_div hln_pos.ne' hc.ne']; ring
    · filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop c)] with n hn
      exact div_pos (Real.log_pos ((one_lt_div hc).mpr hn)) (hc.trans hn)
  exact (tendsto_inv_nhdsGT_zero.comp h0).congr'
    (Eventually.of_forall fun n ↦ by simp [Function.comp, inv_div])

private lemma tendsto_log_div_const_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ) / c)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_log_natCast_atTop.atTop_div_const hc)

/-- Raab–Steger (1998) Theorem 1 upper bound in the linear regime $m = c n$
(`flashcodes.tex`, line 595): for every $c > 0$ and $\varepsilon > 0$,
$\lim_{n \to \infty} \Pr\bigl\{\mathrm{maxBinLoad}\,\omega \le
(1 + \varepsilon)\frac{\ln n}{\ln((\ln n)/c)}\bigr\} = 1$. -/
theorem tendsto_uniformBallsProb_maxBinLoad_le_linearRegime {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊c * (n : ℝ)⌋₊ n ↦
        (maxBinLoad ω : ℝ) ≤
          (1 + ε) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / c))))
      atTop (nhds 1) := by
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  let U : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ) / c)
  let K : ℕ → ℝ := fun n ↦ (1 + ε) * (L n / U n)
  have hU_atTop : Tendsto U atTop atTop := tendsto_log_div_const_atTop hc
  have hLU_atTop : Tendsto (fun n : ℕ ↦ L n / U n) atTop atTop := tendsto_log_div_log_div_atTop hc
  have htail_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * maxLoadTailBound (c * (n : ℝ)) (n : ℝ) (K n))
      atTop (nhds 0) := by
    have hlog_U : Tendsto (fun n : ℕ ↦
        (1 + ε) * ((Real.log (U n) + 1 - Real.log (1 + ε)) / U n)) atTop (nhds 0) := by
      have h12 : Tendsto (fun n : ℕ ↦
          Real.log (U n) / U n + (1 - Real.log (1 + ε)) / U n) atTop (nhds 0) := by
        simpa using (tendsto_log_div_self.comp hU_atTop).add (tendsto_const_nhds.div_atTop hU_atTop)
      simpa using tendsto_const_nhds.mul (h12.congr fun n ↦ by ring)
    have hexp_zero : Tendsto (fun n : ℕ ↦ Real.exp (-(ε / 2) * L n)) atTop (nhds 0) := by
      have hbot : Tendsto (fun n : ℕ ↦ -(ε / 2) * L n) atTop atBot := by
        simpa [Function.comp_def, L, neg_mul] using tendsto_neg_atTop_atBot.comp
          (Tendsto.const_mul_atTop (half_pos hε) tendsto_log_natCast_atTop)
      exact Real.tendsto_exp_atBot.comp hbot
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
    · filter_upwards [eventually_ge_atTop 2, hU_atTop.eventually (eventually_gt_atTop 0)]
        with n hn hU_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_pos : 0 < L n := Real.log_pos (Nat.one_lt_cast.mpr hn)
      have hK_pos : 0 < K n := by dsimp [K]; positivity
      rw [maxLoadTailBound_def]; positivity
    · filter_upwards [eventually_ge_atTop 2, hU_atTop.eventually (eventually_gt_atTop 1),
        hlog_U.eventually (gt_mem_nhds (half_pos hε))] with n hn hU_gt hU_small
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_pos : 0 < L n := Real.log_pos (Nat.one_lt_cast.mpr hn)
      have hU_pos : 0 < U n := zero_lt_one.trans hU_gt
      have hK_pos : 0 < K n := by dsimp [K]; positivity
      have hbase_eq : c * (n : ℝ) * Real.exp 1 / ((n : ℝ) * K n) =
          (c * Real.exp 1 * U n) / ((1 + ε) * L n) := by
        dsimp [K]; have := hn_pos.ne'; have := hU_pos.ne'; field_simp
      have hbase_pos : 0 < c * (n : ℝ) * Real.exp 1 / ((n : ℝ) * K n) := by
        rw [hbase_eq]; positivity
      have hprod_pos : 0 < (n : ℝ) * maxLoadTailBound (c * (n : ℝ)) (n : ℝ) (K n) := by
        rw [maxLoadTailBound_def]; positivity
      rw [← Real.exp_log hprod_pos, Real.exp_le_exp, maxLoadTailBound_def]
      rw [Real.log_mul hn_pos.ne' (Real.rpow_pos_of_pos hbase_pos _).ne',
        Real.log_rpow hbase_pos, hbase_eq]
      have hlog_L : Real.log (L n) = U n + Real.log c := by
        dsimp [U]; rw [Real.log_div hL_pos.ne' hc.ne']; ring
      have h1e_pos : 0 < 1 + ε := by linarith
      have hlog_base : Real.log ((c * Real.exp 1 * U n) / ((1 + ε) * L n)) =
          -U n + Real.log (U n) + 1 - Real.log (1 + ε) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) hU_pos.ne', Real.log_mul hc.ne' (Real.exp_pos 1).ne',
          Real.log_mul h1e_pos.ne' hL_pos.ne', Real.log_exp, hlog_L]; ring
      rw [hlog_base]
      have hrew : L n + K n * (-U n + Real.log (U n) + 1 - Real.log (1 + ε)) =
          L n * (-ε + (1 + ε) * ((Real.log (U n) + 1 - Real.log (1 + ε)) / U n)) := by
        dsimp [K]; have := hU_pos.ne'; field_simp; ring
      rw [hrew]; nlinarith [hU_small.le]
  have hlow_one : Tendsto (fun n : ℕ ↦
      1 - (n : ℝ) * maxLoadTailBound (c * (n : ℝ)) (n : ℝ) (K n)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htail_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_one tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one hn _)
  filter_upwards [eventually_ge_atTop 1,
    hLU_atTop.eventually (eventually_ge_atTop (c / (1 + ε)))] with n hn hLU_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
  have hK_ge : c * (n : ℝ) / (n : ℝ) ≤ K n := by
    rw [mul_div_cancel_right₀ c hn_pos.ne']; dsimp [K]; have h1e_pos : 0 < 1 + ε := by linarith
    calc c = (1 + ε) * (c / (1 + ε)) := by field_simp
      _ ≤ (1 + ε) * (L n / U n) := mul_le_mul_of_nonneg_left hLU_ge h1e_pos.le
  exact one_sub_mul_maxLoadTailBound_le_uniformBallsProb_maxBinLoad_le _ hn hM_pos
    (Nat.floor_le hM_pos.le) hK_ge

/-- Raab–Steger (1998) Theorem 1 lower bound in the linear regime $m = c n$
(`flashcodes.tex`, line 595): for every $c > 0$ and $0 < \varepsilon < 1$,
$\lim_{n \to \infty} \Pr\bigl\{(1 - \varepsilon)\frac{\ln n}{\ln((\ln n)/c)} \le
\mathrm{maxBinLoad}\,\omega\bigr\} = 1$. -/
theorem tendsto_uniformBallsProb_le_maxBinLoad_linearRegime {c ε : ℝ}
    (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊c * (n : ℝ)⌋₊ n ↦
        (1 - ε) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / c)) ≤
          (maxBinLoad ω : ℝ)))
      atTop (nhds 1) := by
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  let U : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ) / c)
  let m : ℕ → ℕ := fun n ↦ ⌊c * (n : ℝ)⌋₊
  let k : ℕ → ℕ := fun n ↦ ⌈(1 - ε) * (L n / U n)⌉₊
  have hU_atTop : Tendsto U atTop atTop := tendsto_log_div_const_atTop hc
  have hLU_atTop : Tendsto (fun n : ℕ ↦ L n / U n) atTop atTop := tendsto_log_div_log_div_atTop hc
  have hk_div_n : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ ↦ (1 - ε) * (Real.log (n : ℝ) / (n : ℝ)) / U n +
        (1 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds.mul tendsto_log_div_natCast_atTop).div_atTop
        hU_atTop).add tendsto_inv_natCast_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2, hU_atTop.eventually (eventually_gt_atTop 0)]
      with n hn hU_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_nonneg : 0 ≤ L n := Real.log_nonneg (Nat.one_lt_cast.mpr hn).le
    have hk_lt := Nat.ceil_lt_add_one
      (mul_nonneg (sub_pos.mpr hε1).le (div_nonneg hL_nonneg hU_pos.le))
    calc (k n : ℝ) / (n : ℝ) ≤ ((1 - ε) * (L n / U n) + 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right hk_lt.le hn_pos.le
      _ = (1 - ε) * (Real.log (n : ℝ) / (n : ℝ)) / U n + (1 : ℝ) / (n : ℝ) := by dsimp [L]; ring
  set δ₁ : ℝ := 1 - ε / 2; set δ₂ : ℝ := 1 - ε / 4
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; linarith
  have hδ₁_lt_δ₂ : δ₁ < δ₂ := by dsimp [δ₁, δ₂]; linarith
  have h2k_le_m : ∀ᶠ n : ℕ in atTop, 2 * k n ≤ m n := by
    have hratio : Tendsto (fun n : ℕ ↦ 2 * ((k n : ℝ) / (n : ℝ)) + 1 / (n : ℝ))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hk_div_n).add tendsto_inv_natCast_atTop
    filter_upwards [eventually_ge_atTop 2, hratio.eventually (gt_mem_nhds hc)] with n hn hlt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1' : 2 * (k n : ℝ) + 1 < c * (n : ℝ) :=
      (div_lt_iff₀ hn_pos).mp (by convert hlt using 1; ring)
    have hm_gt := Nat.lt_floor_add_one (c * (n : ℝ))
    exact (Nat.cast_lt.mp (by push_cast; linarith : ((2 * k n : ℕ) : ℝ) < (m n : ℝ))).le
  have hnp_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) * singleBinEqProb (m n) n (k n))
      atTop atTop := by
    have hk_le_δ₁ : ∀ᶠ n : ℕ in atTop, (k n : ℝ) ≤ δ₁ * (L n / U n) := by
      filter_upwards [hLU_atTop.eventually (eventually_gt_atTop 0),
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hLU_atTop).eventually
          (gt_mem_nhds (half_pos hε0))]
        with n hLU_pos hinv_lt
      have hk_lt := Nat.ceil_lt_add_one (mul_nonneg (sub_pos.mpr hε1).le hLU_pos.le)
      have h1_le : 1 ≤ (ε / 2) * (L n / U n) := by
        have := (div_lt_iff₀ hLU_pos).mp hinv_lt; linarith
      have hδ₁_eq : δ₁ * (L n / U n) = (1 - ε) * (L n / U n) + (ε / 2) * (L n / U n) := by
        dsimp [δ₁]; ring
      linarith
    have hmk_ge : ∀ᶠ n : ℕ in atTop, c / 2 ≤ ((m n : ℝ) - (k n : ℝ)) / (n : ℝ) := by
      have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) + (k n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa using tendsto_inv_natCast_atTop.add hk_div_n
      filter_upwards [eventually_ge_atTop 2, hsum.eventually (gt_mem_nhds (half_pos hc))]
        with n hn hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : 1 + (k n : ℝ) < (c / 2) * (n : ℝ) :=
        (div_lt_iff₀ hn_pos).mp (by convert hlt using 1; ring)
      have hm_gt := Nat.lt_floor_add_one (c * (n : ℝ))
      rw [le_div_iff₀ hn_pos]; linarith
    have hU_est : ∀ᶠ n : ℕ in atTop,
        -(δ₂ / δ₁) * U n ≤ -U n + Real.log (U n) + Real.log (Real.exp 1 / (2 * δ₁)) := by
      set C : ℝ := Real.log (Real.exp 1 / (2 * δ₁))
      have hlim : Tendsto (fun u : ℝ ↦ Real.log u / u + C / u) atTop (nhds 0) := by
        simpa using tendsto_log_div_self.add (tendsto_const_nhds.div_atTop tendsto_id)
      have hgap : 1 - δ₂ / δ₁ < 0 := sub_neg.mpr ((one_lt_div hδ₁_pos).mpr hδ₁_lt_δ₂)
      filter_upwards [hU_atTop.eventually (eventually_gt_atTop 0),
        (hlim.comp hU_atTop).eventually (lt_mem_nhds hgap)] with n hU_pos hlt
      have hle : (1 - δ₂ / δ₁) * U n ≤ Real.log (U n) + C :=
        ((lt_div_iff₀ hU_pos).mp (by convert hlt using 1; simp [Function.comp, add_div])).le
      linarith
    have hmain_atTop : Tendsto (fun n : ℕ ↦
        Real.exp (-2 * c - 1) * (Real.exp ((ε / 4) * L n) / L n)) atTop atTop :=
      Tendsto.const_mul_atTop (Real.exp_pos _)
        ((tendsto_exp_mul_div_self_atTop (by linarith)).comp tendsto_log_natCast_atTop)
    refine tendsto_atTop_mono' atTop ?_ hmain_atTop
    filter_upwards [eventually_ge_atTop 2, h2k_le_m, hk_le_δ₁, hmk_ge, hU_est,
      hU_atTop.eventually (eventually_ge_atTop 1)] with n hn h2km hk_δ₁ hmk hU_ineq hU_ge1
    have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn_gt
    have hL_pos : 0 < L n := Real.log_pos hn_gt
    have hU_pos : 0 < U n := zero_lt_one.trans_le hU_ge1
    have hk_ge : 1 ≤ k n := Nat.one_le_ceil_iff.mpr (mul_pos (by linarith) (div_pos hL_pos hU_pos))
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr hk_ge
    have hbase := singleBinEqProb_log_ge hn hk_ge (by omega : k n ≤ m n) (half_pos hc) hmk
    have hm_le : (m n : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hm_div_le : (m n : ℝ) / ((n : ℝ) - 1) ≤ 2 * c := by
      have hn_le_2n1 : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
      rw [div_le_iff₀ hn1_pos]
      calc (m n : ℝ) ≤ c * (n : ℝ) := hm_le
        _ ≤ c * (2 * ((n : ℝ) - 1)) := mul_le_mul_of_nonneg_left hn_le_2n1 hc.le
        _ = 2 * c * ((n : ℝ) - 1) := by ring
    have hk_le_L : (k n : ℝ) ≤ L n := by
      have hδ₁_le1 : δ₁ ≤ 1 := by dsimp [δ₁]; linarith
      have hdiv_le : L n / U n ≤ L n := div_le_self hL_pos.le hU_ge1
      nlinarith
    have hlog_ge : Real.log ((c / 2) * Real.exp 1 / (k n : ℝ)) ≥
        -U n + Real.log (U n) + Real.log (Real.exp 1 / (2 * δ₁)) := by
      have hk_log_le := Real.log_le_log hk_pos hk_δ₁
      have hlog_L : Real.log (L n) = U n + Real.log c := by
        dsimp [U]; rw [Real.log_div hL_pos.ne' hc.ne']; ring
      rw [Real.log_div (by positivity) hk_pos.ne']
      have hrew : Real.log ((c / 2) * Real.exp 1) - Real.log (δ₁ * (L n / U n)) =
          -U n + Real.log (U n) + Real.log (Real.exp 1 / (2 * δ₁)) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_div hc.ne' (by norm_num),
          Real.log_mul hδ₁_pos.ne' (div_pos hL_pos hU_pos).ne', Real.log_div hL_pos.ne' hU_pos.ne',
          Real.log_div (Real.exp_pos 1).ne' (by positivity),
          Real.log_mul (by norm_num) hδ₁_pos.ne', Real.log_exp, hlog_L]; ring
      linarith
    have hmul_ge : (k n : ℝ) * (-(δ₂ / δ₁) * U n) ≥ -δ₂ * L n := by
      have hneg_le : -(δ₂ / δ₁) * U n ≤ 0 := by
        have : 0 < δ₂ / δ₁ := div_pos (by linarith) hδ₁_pos; nlinarith
      calc (k n : ℝ) * (-(δ₂ / δ₁) * U n) ≥ (δ₁ * (L n / U n)) * (-(δ₂ / δ₁) * U n) :=
            mul_le_mul_of_nonpos_right hk_δ₁ hneg_le
        _ = -δ₂ * L n := by have := hδ₁_pos.ne'; have := hU_pos.ne'; field_simp
    have hexp_arg_ge : (ε / 4) * L n - 2 * c ≤
        Real.log (n : ℝ) + (k n : ℝ) * Real.log ((c / 2) * Real.exp 1 / (k n : ℝ)) -
          (m n : ℝ) / ((n : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left (hU_ineq.trans hlog_ge) hk_pos.le
      have h2 : (ε / 4) * L n = L n + (-δ₂ * L n) := by dsimp [δ₂]; ring
      linarith
    have hmain_rew : Real.exp (-2 * c - 1) * (Real.exp ((ε / 4) * L n) / L n) ≤
        (1 / (Real.exp 1 * (k n : ℝ))) * Real.exp ((ε / 4) * L n - 2 * c) := by
      rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
        div_eq_mul_inv, neg_mul]
      calc (Real.exp (-(2 * c)) * (Real.exp 1)⁻¹) * (Real.exp ((ε / 4) * L n) / L n)
          ≤ (Real.exp (-(2 * c)) * (Real.exp 1)⁻¹) * (Real.exp ((ε / 4) * L n) / (k n : ℝ)) := by
            gcongr
        _ = (1 / (Real.exp 1 * (k n : ℝ))) * (Real.exp ((ε / 4) * L n) * Real.exp (-(2 * c))) := by
            ring
    exact hmain_rew.trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg_ge) (by positivity)).trans hbase)
  exact tendsto_uniformBallsProb_le_maxBinLoad_of_secondMoment
    (eventually_ge_atTop 2 |>.mono fun n _ ↦ Nat.le_ceil _) hk_div_n h2k_le_m hnp_atTop

/-- Raab–Steger (1998) Theorem 1 two-sided concentration in the linear regime $m = c n$
(`flashcodes.tex`, line 595): for every $c > 0$ and $0 < \varepsilon < 1$,
$\lim_{n \to \infty} \Pr\bigl\{(1 - \varepsilon)\frac{\ln n}{\ln((\ln n)/c)} \le
\mathrm{maxBinLoad}\,\omega \le
(1 + \varepsilon)\frac{\ln n}{\ln((\ln n)/c)}\bigr\} = 1$. -/
theorem theorem_raabSteger_linearRegime {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊c * (n : ℝ)⌋₊ n ↦
        (1 - ε) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / c)) ≤ (maxBinLoad ω : ℝ) ∧
          (maxBinLoad ω : ℝ) ≤
            (1 + ε) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / c))))
      atTop (nhds 1) := by
  refine (tendsto_uniformBallsProb_inter_one
    (tendsto_uniformBallsProb_le_maxBinLoad_linearRegime hc hε0 hε1)
    (tendsto_uniformBallsProb_maxBinLoad_le_linearRegime hc (by linarith : 0 < ε))).congr
    fun n ↦ ?_
  congr 1; ext ω; simp [Finset.mem_inter, Finset.mem_filter]

/-! ### Part 3: End-to-End Theorem 3 (`thm:gamma1`) Connected to `storageEfficiency` -/

/-- For every $c \ge 1$, the Raab–Steger root satisfies $1 < d(c)$, so $\theta = d(c) - 1 > 0$. -/
theorem one_lt_raabStegerRoot_of_one_le {c : ℝ} (hc : 1 ≤ c) : 1 < raabStegerRoot c :=
  hc.trans_lt (lt_raabStegerRoot (zero_lt_one.trans_le hc))

private lemma tendsto_natPow_atTop {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun k : ℕ ↦ l ^ k) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ (Nat.lt_pow_self (n := k) (by omega : 1 < l)).le) tendsto_id

private lemma tendsto_floor_mul_div_atTop {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop atTop) (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ (⌊a * f k⌋₊ : ℝ) / f k) atTop (nhds a) := by
  have hlow : Tendsto (fun k : ℕ ↦ a - 1 / f k) atTop (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (hf.eventually (eventually_gt_atTop 0) |>.mono fun k hk_pos ↦
      (div_le_iff₀ hk_pos).mpr (Nat.floor_le (mul_nonneg ha.le hk_pos.le)))
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk_pos
  have hgt : a * f k - 1 < (⌊a * f k⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (a * f k)]
  calc a - 1 / f k = (a * f k - 1) / f k := by have := hk_pos.ne'; field_simp
    _ ≤ (⌊a * f k⌋₊ : ℝ) / f k := div_le_div_of_nonneg_right hgt.le hk_pos.le

private lemma tendsto_ceil_mul_div_atTop {f : ℕ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop atTop) (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ (⌈a * f k⌉₊ : ℝ) / f k) atTop (nhds a) := by
  have hup : Tendsto (fun k : ℕ ↦ a + 1 / f k) atTop (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (hf.eventually (eventually_gt_atTop 0) |>.mono fun k hk_pos ↦
      (le_div_iff₀ hk_pos).mpr (Nat.le_ceil (a * f k))) ?_
  filter_upwards [hf.eventually (eventually_gt_atTop 0)] with k hk_pos
  have hlt : (⌈a * f k⌉₊ : ℝ) < a * f k + 1 := Nat.ceil_lt_add_one (mul_nonneg ha.le hk_pos.le)
  calc (⌈a * f k⌉₊ : ℝ) / f k ≤ (a * f k + 1) / f k := div_le_div_of_nonneg_right hlt.le hk_pos.le
    _ = a + 1 / f k := by have := hk_pos.ne'; field_simp

private lemma log_natCast_pow_eq (l k : ℕ) :
    Real.log ((l ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (l : ℝ) := by
  rw [Nat.cast_pow, Real.log_pow]

private lemma tendsto_linearRegime_binBound_atTop {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      ((k : ℝ) * Real.log (l : ℝ)) / Real.log ((k : ℝ) * Real.log (l : ℝ) / c))
      atTop atTop :=
  ((tendsto_log_div_log_div_atTop hc).comp (tendsto_natPow_atTop hl)).congr
    fun k ↦ by simp only [Function.comp, log_natCast_pow_eq]

private lemma storageEfficiency_log_div_eq {n q : ℕ} {m I : ℝ}
    (hn : (n : ℝ) ≠ 0) (hq : (q : ℝ) ≠ 0) (hI : I ≠ 0) :
    (m / ((n : ℝ) * I)) / ((q : ℝ) / I) = storageEfficiency n (q + 1) m I / I := by
  rw [storageEfficiency_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; field_simp

private lemma storageEfficiency_lin_div_eq {n q : ℕ} {m I c U : ℝ}
    (hn : (n : ℝ) ≠ 0) (hq : (q : ℝ) ≠ 0) (hI : I ≠ 0) (hc : c ≠ 0) (hU : U ≠ 0) :
    ((m / (n : ℝ)) / c) / ((q : ℝ) / (I / U)) =
      storageEfficiency n (q + 1) m I / (c * U) := by
  rw [storageEfficiency_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; field_simp

private lemma tendsto_storageEfficiency_logRegime_aux {l : ℕ} {c α : ℝ}
    (hl : 2 ≤ l) (hc : 0 < c) (hα : 0 < α) {q : ℕ → ℕ}
    (hq : Tendsto (fun k : ℕ ↦ (q k : ℝ) / ((k : ℝ) * Real.log (l : ℝ))) atTop (nhds α)) :
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k) (q k + 1)
        (⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) / ((k : ℝ) * Real.log (l : ℝ)))
      atTop (nhds (c / α)) := by
  have hlnl_pos : 0 < Real.log (l : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hl)
  let I₀ : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.log (l : ℝ)
  let nI : ℕ → ℝ := fun k ↦ ((l ^ k : ℕ) : ℝ) * I₀ k
  have hnI_atTop : Tendsto nI atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_natPow_atTop hl)).atTop_mul_atTop₀
      (Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop)
  refine ((tendsto_floor_mul_div_atTop hnI_atTop hc).div hq hα.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    hq.eventually (lt_mem_nhds (half_lt_self hα))] with k hk hq_gt
  have hI_pos : 0 < I₀ k := mul_pos (Nat.cast_pos.mpr hk) hlnl_pos
  have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
  have hq_pos : (0 : ℝ) < (q k : ℝ) :=
    (div_pos_iff_of_pos_right hI_pos).mp (lt_trans (half_pos hα) hq_gt)
  dsimp only [Pi.div_apply, nI, I₀]; rw [log_natCast_pow_eq, ← mul_assoc c]
  exact storageEfficiency_log_div_eq hn_pos.ne' hq_pos.ne' hI_pos.ne'

private lemma tendsto_storageEfficiency_linearRegime_aux {l : ℕ} {c α : ℝ}
    (hl : 2 ≤ l) (hc : 0 < c) (hα : 0 < α) {q : ℕ → ℕ}
    (hq : Tendsto (fun k : ℕ ↦
      (q k : ℝ) / (((k : ℝ) * Real.log (l : ℝ)) / Real.log ((k : ℝ) * Real.log (l : ℝ) / c)))
      atTop (nhds α)) :
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k) (q k + 1) (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) / (c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c)))
      atTop (nhds (1 / α)) := by
  have hlnl_pos : 0 < Real.log (l : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hl)
  let I₀ : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.log (l : ℝ)
  let U : ℕ → ℝ := fun k ↦ Real.log (I₀ k / c)
  have hU_atTop : Tendsto U atTop atTop := Real.tendsto_log_atTop.comp
    ((Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop).atTop_div_const hc)
  have hnum : Tendsto (fun k : ℕ ↦
      ((⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ) / ((l ^ k : ℕ) : ℝ)) / c) atTop (nhds 1) := by
    simpa [div_self hc.ne'] using (tendsto_floor_mul_div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_natPow_atTop hl)) hc).div_const c
  refine (hnum.div hq hα.ne').congr' ?_
  filter_upwards [eventually_ge_atTop 1, hU_atTop.eventually (eventually_gt_atTop 0),
    hq.eventually (lt_mem_nhds (half_lt_self hα))] with k hk hU_pos hq_gt
  have hI_pos : 0 < I₀ k := mul_pos (Nat.cast_pos.mpr hk) hlnl_pos
  have hn_pos : (0 : ℝ) < ((l ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
  have hq_pos : (0 : ℝ) < (q k : ℝ) :=
    (div_pos_iff_of_pos_right (div_pos hI_pos hU_pos)).mp (lt_trans (half_pos hα) hq_gt)
  dsimp only [Pi.div_apply, U, I₀]
  exact storageEfficiency_lin_div_eq hn_pos.ne' hq_pos.ne' hI_pos.ne' hc.ne' hU_pos.ne'

/-- End-to-end Theorem 3 (`thm:gamma1`, logarithmic regime upper threshold, lines 583–593):
for alphabet base $l \ge 2$ and $c > 0$, setting $n(k) = l^k$,
$m(k) = \lfloor c n(k) \ln n(k) \rfloor$, and
$q_{\mathrm{upper}}(k) = \lfloor d(c) \ln n(k) \rfloor + 1$:
1. With probability $1 - o(1)$ as $k \to \infty$, every cell remains strictly below capacity
   ($\mathrm{maxBinLoad}\,\omega < q_{\mathrm{upper}}(k)$) after $m(k)$ random writes; and
2. The normalized storage efficiency $\gamma(k) / (k \ln l)$ converges to $c / d(c)$
   as $k \to \infty$. -/
theorem theorem_gamma1_logRegime_upper {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
        ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ (l ^ k) ↦
        maxBinLoad ω < ⌊raabStegerRoot c * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1))
      atTop (nhds 1) ∧
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k)
        (⌊raabStegerRoot c * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ + 1)
        (⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) / ((k : ℝ) * Real.log (l : ℝ)))
      atTop (nhds (c / raabStegerRoot c)) := by
  set d : ℝ := raabStegerRoot c; have hd_pos : 0 < d := hc.trans (lt_raabStegerRoot hc)
  have hlnl_pos : 0 < Real.log (l : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hl)
  refine ⟨?_, ?_⟩
  · refine ((tendsto_uniformBallsProb_maxBinLoad_le_raabStegerRoot hc).comp
      (tendsto_natPow_atTop hl)).congr fun k ↦ ?_
    simp only [Function.comp]; congr 1; ext ω
    have hK_nonneg : 0 ≤ d * Real.log ((l ^ k : ℕ) : ℝ) :=
      mul_nonneg hd_pos.le (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k l (by omega)))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff,
      Nat.le_floor_iff hK_nonneg]; rfl
  · exact tendsto_storageEfficiency_logRegime_aux hl hc hd_pos (by
      simpa only [log_natCast_pow_eq] using tendsto_floor_mul_div_atTop
        (Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop) hd_pos)

/-- End-to-end Theorem 3 (`thm:gamma1`, logarithmic regime lower threshold, lines 585 & 590–593):
for alphabet base $l \ge 2$ and $c > 0$ with $1 < d(c)$ (in particular any $c \ge 1$), setting
$\theta = d(c) - 1 > 0$, $n(k) = l^k$, and $m(k) = \lfloor c n(k) \ln n(k) \rfloor$:
1. At capacity threshold $q_{\mathrm{lower}}(k) = \lceil \theta \ln n(k) \rceil + 1$, the normalized
   storage efficiency $\gamma(k) / (k \ln l)$ converges to $c / \theta$ as $k \to \infty$;
2. At threshold $\lfloor \theta \ln n(k) \rfloor$, with probability $1 - o(1)$ as $k \to \infty$,
   $\lfloor \theta \ln n(k) \rfloor \le \mathrm{maxBinLoad}\,\omega$ (cell overflow occurs); and
3. For every $\varepsilon \in (0, \theta)$, at threshold
   $\lfloor (\theta - \varepsilon) \ln n(k) \rfloor$, overflow occurs with probability $1 - o(1)$
   as $k \to \infty$. -/
theorem theorem_gamma1_logRegime_lower {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c)
    (hd : 1 < raabStegerRoot c) :
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k)
        (⌈(raabStegerRoot c - 1) * Real.log ((l ^ k : ℕ) : ℝ)⌉₊ + 1)
        (⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) / ((k : ℝ) * Real.log (l : ℝ)))
      atTop (nhds (c / (raabStegerRoot c - 1))) ∧
    Tendsto (fun k : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
        ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ (l ^ k) ↦
        ⌊(raabStegerRoot c - 1) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ ≤ maxBinLoad ω))
      atTop (nhds 1) ∧
    (∀ {ε : ℝ}, 0 < ε → ε < raabStegerRoot c - 1 →
      Tendsto (fun k : ℕ ↦
        uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
          ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ (l ^ k) ↦
          ⌊(raabStegerRoot c - 1 - ε) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ ≤ maxBinLoad ω))
        atTop (nhds 1)) := by
  set d : ℝ := raabStegerRoot c; set θ : ℝ := d - 1
  have hθ_pos : 0 < θ := sub_pos.mpr hd
  have hlnl_pos : 0 < Real.log (l : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hl)
  have hfloor_prob : ∀ {δ : ℝ}, 0 ≤ δ → δ < d →
      Tendsto (fun k : ℕ ↦
        uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
          ⌊c * ((l ^ k : ℕ) : ℝ) * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ (l ^ k) ↦
          ⌊δ * Real.log ((l ^ k : ℕ) : ℝ)⌋₊ ≤ maxBinLoad ω))
        atTop (nhds 1) := by
    intro δ hδ0 hδd
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_uniformBallsProb_le_maxBinLoad_logRegime hc hδd).comp
        (tendsto_natPow_atTop hl)) tendsto_const_nhds ?_
      (Eventually.of_forall fun k ↦ uniformBallsProb_le_one (Nat.one_le_pow k l (by omega)) _)
    filter_upwards with k
    have harg_nonneg : 0 ≤ δ * Real.log ((l ^ k : ℕ) : ℝ) :=
      mul_nonneg hδ0 (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k l (by omega)))
    simp only [Function.comp]
    exact uniformBallsProb_filter_mono fun ω hω ↦
      Nat.cast_le.mp ((Nat.floor_le harg_nonneg).trans hω)
  refine ⟨?_, hfloor_prob hθ_pos.le (by linarith), fun {ε} hε0 hεθ ↦
    hfloor_prob (by linarith) (by linarith)⟩
  exact tendsto_storageEfficiency_logRegime_aux hl hc hθ_pos (by
    simpa only [log_natCast_pow_eq] using tendsto_ceil_mul_div_atTop
      (Tendsto.atTop_mul_const hlnl_pos tendsto_natCast_atTop_atTop) hθ_pos)

/-- End-to-end Theorem 3 (`thm:gamma1`, linear regime, lines 595–598):
for alphabet base $l \ge 2$, $c > 0$, and $\varepsilon > 0$, setting $n(k) = l^k$,
$m(k) = \lfloor c n(k) \rfloor$, and
$q_{\mathrm{lin}}(k) = \lfloor (1 + \varepsilon) \frac{\ln n(k)}{\ln((\ln n(k))/c)} \rfloor + 1$:
1. With probability $1 - o(1)$ as $k \to \infty$, every cell remains strictly below capacity
   ($\mathrm{maxBinLoad}\,\omega < q_{\mathrm{lin}}(k)$) after $m(k)$ random writes; and
2. The ratio of achieved storage efficiency $\gamma(k)$ to the nominal asymptotic efficiency
   $c \ln\bigl(\frac{k \ln l}{c}\bigr)$ converges to $1 / (1 + \varepsilon)$ as $k \to \infty$. -/
theorem theorem_gamma1_linearRegime {l : ℕ} {c ε : ℝ} (hl : 2 ≤ l) (hc : 0 < c) (hε : 0 < ε) :
    Tendsto (fun k : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig ⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ (l ^ k) ↦
        maxBinLoad ω <
          ⌊(1 + ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
            Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c))⌋₊ + 1))
      atTop (nhds 1) ∧
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k)
        (⌊(1 + ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
          Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c))⌋₊ + 1)
        (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) /
        (c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c)))
      atTop (nhds (1 / (1 + ε))) := by
  have hB_atTop := tendsto_linearRegime_binBound_atTop hl hc
  refine ⟨?_, ?_⟩
  · refine ((tendsto_uniformBallsProb_maxBinLoad_le_linearRegime hc hε).comp
      (tendsto_natPow_atTop hl)).congr' ?_
    filter_upwards [hB_atTop.eventually (eventually_ge_atTop 0)] with k hB_nonneg
    simp only [Function.comp]; congr 1; ext ω
    have hK_nonneg : 0 ≤ (1 + ε) * (Real.log ((l ^ k : ℕ) : ℝ) /
        Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)) := by
      rw [log_natCast_pow_eq]; exact mul_nonneg (by linarith) hB_nonneg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.lt_succ_iff,
      Nat.le_floor_iff hK_nonneg]
  · have h1e_pos : 0 < 1 + ε := by linarith
    exact tendsto_storageEfficiency_linearRegime_aux hl hc h1e_pos (by
      simpa only [log_natCast_pow_eq] using tendsto_floor_mul_div_atTop hB_atTop h1e_pos)

/-- End-to-end Theorem 3 (`thm:gamma1`, linear regime exact threshold $\varepsilon = 0$,
lines 595–598): for alphabet base $l \ge 2$ and $c > 0$, at the exact ceiling threshold
$q_{\mathrm{exact}}(k) = \lceil \frac{\ln n(k)}{\ln((\ln n(k))/c)} \rceil + 1$, the ratio of
achieved storage efficiency $\gamma(k)$ to $c \ln\bigl(\frac{k \ln l}{c}\bigr)$ converges to $1$
as $k \to \infty$. -/
theorem tendsto_storageEfficiency_linearRegime_exact {l : ℕ} {c : ℝ} (hl : 2 ≤ l) (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦
      storageEfficiency (l ^ k)
        (⌈Real.log ((l ^ k : ℕ) : ℝ) /
          Real.log (Real.log ((l ^ k : ℕ) : ℝ) / c)⌉₊ + 1)
        (⌊c * ((l ^ k : ℕ) : ℝ)⌋₊ : ℝ)
        ((k : ℝ) * Real.log (l : ℝ)) /
        (c * Real.log ((k : ℝ) * Real.log (l : ℝ) / c)))
      atTop (nhds 1) := by
  have hB_atTop := tendsto_linearRegime_binBound_atTop hl hc
  simpa only [div_one] using tendsto_storageEfficiency_linearRegime_aux hl hc one_pos (by
    simpa only [log_natCast_pow_eq, one_mul] using tendsto_ceil_mul_div_atTop hB_atTop one_pos)

end Papers.arxiv_0910_2005
