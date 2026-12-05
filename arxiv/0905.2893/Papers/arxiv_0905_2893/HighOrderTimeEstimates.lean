module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.HighOrderDivElectricTimeEstimates

/-!
# High-Order Time-Derivative Energy Estimates (Lemma 2.6)

This module completes Lemma 2.6 (eq. (2.65)) of `arXiv:0905.2893v1`, combining the
time-differentiated high-order differential inequalities `err_zt_laplacian_deriv_le`,
`err_div_electric_timeDeriv_deriv_le`, and `err_vt_laplacian_deriv_le` and integrating on `[0, t]`
to obtain the sharp `λ⁴`-weighted version `lemma_2_6_high_order_time_sharp` (preserving the `λ⁴`
prefactor on `‖∇ div Ẽ^λ‖²` from eqs. (2.67), (2.69), (2.71), (2.73))
and `lemma_2_6_high_order_time` (eq. (2.65)).

## Main declarations

* `Papers.arxiv_0905_2893.lemma_2_6_high_order_time_sharp`:
  sharp high-order time-derivative energy estimate retaining `λ⁴ ‖∇ div Ẽ^λ‖²`.
* `Papers.arxiv_0905_2893.lemma_2_6_high_order_time`:
  uniform-in-`λ` high-order time-derivative energy estimate (Lemma 2.6, eq. (2.65)).

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Lemma 2.6, eqs. (2.65), (2.69), (2.73), (2.78):
    `Papers.arxiv_0905_2893.lemma_2_6_high_order_time_sharp`,
    `Papers.arxiv_0905_2893.lemma_2_6_high_order_time`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Integrated High-Order Time-Derivative Bound (Lemma 2.6, eq. (2.65)) -/

section Lemma26

private lemma combine_high_order_time_algebra {μ κ₀ K1 K2 K3 : ℝ}
    (hμ : 0 < μ) (hκ₀ : 0 < κ₀) (hK1 : 0 < K1) (hK2 : 0 < K2) (hK3 : 0 < K3) :
    ∃ δ₇ > 0, ∃ δ₈ > 0, ∃ c₀ > 0, ∃ K > 0, ∃ lam₀ > 0, lam₀ ≤ 1 ∧
      ∀ {lam dzt dEt dvt lapzt lapvt divEt gradDivEt
        z zt gradz gradzt v vt gradv gradvt
        E Et divE gradDivE W Qz QE : ℝ},
        0 < lam → lam ≤ lam₀ →
        0 ≤ lapzt → 0 ≤ lapvt → 0 ≤ divEt → 0 ≤ gradDivEt →
        0 ≤ z → 0 ≤ zt → 0 ≤ gradz → 0 ≤ gradzt →
        0 ≤ v → 0 ≤ vt → 0 ≤ gradv → 0 ≤ gradvt →
        0 ≤ E → 0 ≤ Et → 0 ≤ divE → 0 ≤ gradDivE →
        0 ≤ W → 0 ≤ Qz → 0 ≤ QE →
        dzt + lapzt ≤
          K1 * (Et + divEt) +
          K1 * (gradz + gradzt + v + vt) +
          K1 * lam ^ 4 * (E + Et + divE + divEt + gradDivE + gradDivEt) +
          K1 * W ^ 2 + K1 * lam ^ 2 * W * QE + K1 * lam ^ 4 →
        lam ^ 2 * dEt + (3 / 2 : ℝ) * lam ^ 2 * gradDivEt + κ₀ * divEt ≤
          K2 * (E + Et + divE) +
          K2 * (z + zt + gradz + gradzt) +
          K2 * (v + vt) +
          K2 * lam ^ 4 * (v + vt + gradDivE) +
          K2 * W ^ 2 + K2 * W * Qz + K2 * lam ^ 4 →
        dvt + μ * lapvt ≤
          K3 * (gradv + gradvt + v + vt + E + Et) +
          K3 * lam ^ 4 * (divE + divEt + E + Et) +
          K3 * W ^ 2 + K3 * lam ^ 4 →
        δ₇ * dzt + lam ^ 2 * dEt + δ₈ * dvt +
          c₀ * (lapzt + lapvt + divEt + lam ^ 2 * gradDivEt) ≤
        K * (z + zt + gradz + gradzt + v + vt + gradv + gradvt) +
        K * (E + Et + divE + lam ^ 4 * gradDivE) +
        K * W ^ 2 + K * W * Qz + K * lam ^ 2 * W * QE + K * lam ^ 4 := by
  let Kb := max K1 (max K2 K3)
  have hKb_pos : 0 < Kb := lt_of_lt_of_le hK1 (le_max_left _ _)
  have hK1_le : K1 ≤ Kb := le_max_left _ _
  have hK2_le : K2 ≤ Kb := (le_max_left _ _).trans (le_max_right _ _)
  have hK3_le : K3 ≤ Kb := (le_max_right _ _).trans (le_max_right _ _)
  let δ₇ : ℝ := min 1 (κ₀ / (6 * Kb))
  let δ₈ : ℝ := min 1 (κ₀ / (6 * Kb))
  have hδ₇_pos : 0 < δ₇ := by positivity
  have hδ₈_pos : 0 < δ₈ := by positivity
  have hδ₇_le1 : δ₇ ≤ 1 := min_le_left _ _
  have hδ₈_le1 : δ₈ ≤ 1 := min_le_left _ _
  let lam₀ : ℝ := min 1 (1 / Real.sqrt Kb)
  have hlam₀_pos : 0 < lam₀ := by positivity
  let c₀ : ℝ := min (min δ₇ (δ₈ * μ)) (min (κ₀ / 2) (1 / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  let K : ℝ := 5 * Kb + 1
  refine ⟨δ₇, hδ₇_pos, δ₈, hδ₈_pos, c₀, hc₀_pos, K, by positivity, lam₀, hlam₀_pos,
    min_le_left _ _,
    fun {lam dzt dEt dvt lapzt lapvt divEt gradDivEt z zt gradz gradzt v vt gradv gradvt
      E Et divE gradDivE W Qz QE} hlam hlam_le hlapzt hlapvt hdivEt hgradDivEt hz hzt
      hgradz hgradzt hv hvt hgradv hgradvt hE hEt hdivE hgradDivE hW hQz hQE
      h1 h2 h3 ↦ ?_⟩
  have hlam1 : lam ≤ 1 := hlam_le.trans (min_le_left _ _)
  have hl2_1 : lam ^ 2 ≤ 1 := by
    have hp := pow_le_pow_left₀ hlam.le hlam1 2
    linarith only [hp]
  have hl4_1 : lam ^ 4 ≤ 1 := by
    have hsq : lam ^ 4 = (lam ^ 2) ^ 2 := by ring
    have hp := pow_le_pow_left₀ (sq_nonneg lam) hl2_1 2
    linarith only [hsq, hp]
  have hl2_kb : lam ^ 2 ≤ 1 / Kb := by
    calc lam ^ 2 ≤ (1 / Real.sqrt Kb) ^ 2 :=
          pow_le_pow_left₀ hlam.le (hlam_le.trans (min_le_right _ _)) 2
      _ = 1 / Kb := by rw [one_div_pow, Real.sq_sqrt hKb_pos.le]
  have hδ₇_K1 : δ₇ * K1 ≤ κ₀ / 6 := by
    calc δ₇ * K1 ≤ (κ₀ / (6 * Kb)) * Kb :=
          mul_le_mul (min_le_right _ _) hK1_le hK1.le (by positivity)
      _ = κ₀ / 6 := by field_simp
  have hδ₈_K3 : δ₈ * K3 ≤ κ₀ / 6 := by
    calc δ₈ * K3 ≤ (κ₀ / (6 * Kb)) * Kb :=
          mul_le_mul (min_le_right _ _) hK3_le hK3.le (by positivity)
      _ = κ₀ / 6 := by field_simp
  have hδ₇_K1_le : δ₇ * K1 ≤ Kb := by
    calc δ₇ * K1 ≤ 1 * Kb := mul_le_mul hδ₇_le1 hK1_le hK1.le zero_le_one
      _ = Kb := one_mul _
  have hδ₈_K3_le : δ₈ * K3 ≤ Kb := by
    calc δ₈ * K3 ≤ 1 * Kb := mul_le_mul hδ₈_le1 hK3_le hK3.le zero_le_one
      _ = Kb := one_mul _
  have hKb_l2 : Kb * lam ^ 2 ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hl2_kb hKb_pos.le
    have hdiv : Kb * (1 / Kb) = 1 := by field_simp
    linarith only [hm, hdiv]
  have hl4_nn : 0 ≤ lam ^ 4 := pow_nonneg hlam.le 4
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  have hδ₇_K1_l4 : δ₇ * K1 * lam ^ 4 ≤ δ₇ * K1 := by
    calc δ₇ * K1 * lam ^ 4 = (δ₇ * K1) * lam ^ 4 := by ring
      _ ≤ (δ₇ * K1) * 1 := mul_le_mul_of_nonneg_left hl4_1 (by positivity)
      _ = δ₇ * K1 := mul_one _
  have hδ₈_K3_l4 : δ₈ * K3 * lam ^ 4 ≤ δ₈ * K3 := by
    calc δ₈ * K3 * lam ^ 4 = (δ₈ * K3) * lam ^ 4 := by ring
      _ ≤ (δ₈ * K3) * 1 := mul_le_mul_of_nonneg_left hl4_1 (by positivity)
      _ = δ₈ * K3 := mul_one _
  have hK2_l4 : K2 * lam ^ 4 ≤ Kb := by
    calc K2 * lam ^ 4 ≤ K2 * 1 := mul_le_mul_of_nonneg_left hl4_1 hK2.le
      _ = K2 := mul_one _
      _ ≤ Kb := hK2_le
  have hz_m := mul_le_mul_of_nonneg_left h1 hδ₇_pos.le
  have hv_m := mul_le_mul_of_nonneg_left h3 hδ₈_pos.le
  have ha_divEt : (δ₇ * K1 + δ₇ * K1 * lam ^ 4 + δ₈ * K3 * lam ^ 4) * divEt ≤
      (κ₀ / 2) * divEt :=
    mul_le_mul_of_nonneg_right (by linarith only [hδ₇_K1, hδ₇_K1_l4, hδ₈_K3, hδ₈_K3_l4]) hdivEt
  have ha_gradDivEt : (δ₇ * K1 * lam ^ 4) * gradDivEt ≤ lam ^ 2 * gradDivEt := by
    refine mul_le_mul_of_nonneg_right ?_ hgradDivEt
    calc δ₇ * K1 * lam ^ 4 = ((δ₇ * K1) * lam ^ 2) * lam ^ 2 := by ring
      _ ≤ (Kb * lam ^ 2) * lam ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ₇_K1_le (sq_nonneg lam))
            (sq_nonneg lam)
      _ ≤ 1 * lam ^ 2 := mul_le_mul_of_nonneg_right hKb_l2 (sq_nonneg lam)
      _ = lam ^ 2 := one_mul _
  have hc_zv :
      K2 * z + K2 * zt + (δ₇ * K1 + K2) * gradz + (δ₇ * K1 + K2) * gradzt +
      (δ₇ * K1 + K2 + K2 * lam ^ 4 + δ₈ * K3) * v +
      (δ₇ * K1 + K2 + K2 * lam ^ 4 + δ₈ * K3) * vt +
      (δ₈ * K3) * gradv + (δ₈ * K3) * gradvt ≤
      K * (z + zt + gradz + gradzt + v + vt + gradv + gradvt) := by
    have cz := mul_le_mul_of_nonneg_right
      (show K2 ≤ K by dsimp only [K]; linarith only [hK2_le, hKb_pos]) hz
    have czt := mul_le_mul_of_nonneg_right
      (show K2 ≤ K by dsimp only [K]; linarith only [hK2_le, hKb_pos]) hzt
    have cgz := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hKb_pos]) hgradz
    have cgzt := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hKb_pos]) hgradzt
    have cv := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 + K2 * lam ^ 4 + δ₈ * K3 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hK2_l4, hδ₈_K3_le, hKb_pos]) hv
    have cvt := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 + K2 * lam ^ 4 + δ₈ * K3 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hK2_l4, hδ₈_K3_le, hKb_pos]) hvt
    have cgv := mul_le_mul_of_nonneg_right
      (show δ₈ * K3 ≤ K by dsimp only [K]; linarith only [hδ₈_K3_le, hKb_pos]) hgradv
    have cgvt := mul_le_mul_of_nonneg_right
      (show δ₈ * K3 ≤ K by dsimp only [K]; linarith only [hδ₈_K3_le, hKb_pos]) hgradvt
    linarith only [cz, czt, cgz, cgzt, cv, cvt, cgv, cgvt]
  have hc_E :
      (δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 + δ₈ * K3 * lam ^ 4) * E +
      (δ₇ * K1 + δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 + δ₈ * K3 * lam ^ 4) * Et +
      (δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 * lam ^ 4) * divE +
      (δ₇ * K1 * lam ^ 4 + K2 * lam ^ 4) * gradDivE ≤
      K * (E + Et + divE + lam ^ 4 * gradDivE) := by
    have cE := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 + δ₈ * K3 * lam ^ 4 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hδ₇_K1_l4, hK2_le, hδ₈_K3_le, hδ₈_K3_l4, hKb_pos])
      hE
    have cEt := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 + δ₈ * K3 * lam ^ 4 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hδ₇_K1_l4, hK2_le, hδ₈_K3_le, hδ₈_K3_l4, hKb_pos])
      hEt
    have cdE := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 * lam ^ 4 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hδ₇_K1_l4, hK2_le, hδ₈_K3_le, hδ₈_K3_l4, hKb_pos])
      hdivE
    have cgdE := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hKb_pos])
      (mul_nonneg hl4_nn hgradDivE)
    linarith only [cE, cEt, cdE, cgdE,
      show (δ₇ * K1 * lam ^ 4 + K2 * lam ^ 4) * gradDivE =
        (δ₇ * K1 + K2) * (lam ^ 4 * gradDivE) by ring]
  have hc_W2 : (δ₇ * K1 + K2 + δ₈ * K3) * W ^ 2 ≤ K * W ^ 2 :=
    mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 + δ₈ * K3 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hδ₈_K3_le, hKb_pos])
      hW2
  have hc_Qz : K2 * W * Qz ≤ K * W * Qz := by
    have hm := mul_le_mul_of_nonneg_right
      (show K2 ≤ K by dsimp only [K]; linarith only [hK2_le, hKb_pos]) (mul_nonneg hW hQz)
    linarith only [hm, show K2 * W * Qz = K2 * (W * Qz) by ring,
      show K * W * Qz = K * (W * Qz) by ring]
  have hc_QE : δ₇ * K1 * lam ^ 2 * W * QE ≤ K * lam ^ 2 * W * QE := by
    have hnn := mul_nonneg (mul_nonneg (sq_nonneg lam) hW) hQE
    have hm := mul_le_mul_of_nonneg_right
      (show δ₇ * K1 ≤ K by dsimp only [K]; linarith only [hδ₇_K1_le, hKb_pos]) hnn
    linarith only [hm, show δ₇ * K1 * lam ^ 2 * W * QE = δ₇ * K1 * (lam ^ 2 * W * QE) by ring,
      show K * lam ^ 2 * W * QE = K * (lam ^ 2 * W * QE) by ring]
  have hc_l4 : (δ₇ * K1 + K2 + δ₈ * K3) * lam ^ 4 ≤ K * lam ^ 4 :=
    mul_le_mul_of_nonneg_right
      (show δ₇ * K1 + K2 + δ₈ * K3 ≤ K by
        dsimp only [K]; linarith only [hδ₇_K1_le, hK2_le, hδ₈_K3_le, hKb_pos]) hl4_nn
  have hlow : c₀ * (lapzt + lapvt + divEt + lam ^ 2 * gradDivEt) ≤
      δ₇ * lapzt + (δ₈ * μ) * lapvt + (κ₀ / 2) * divEt + (1 / 2 : ℝ) * (lam ^ 2 * gradDivEt) := by
    have c1 := mul_le_mul_of_nonneg_right
      ((min_le_left (min δ₇ (δ₈ * μ)) (min (κ₀ / 2) (1 / 2))).trans (min_le_left δ₇ (δ₈ * μ)))
      hlapzt
    have c2 := mul_le_mul_of_nonneg_right
      ((min_le_left (min δ₇ (δ₈ * μ)) (min (κ₀ / 2) (1 / 2))).trans (min_le_right δ₇ (δ₈ * μ)))
      hlapvt
    have c3 := mul_le_mul_of_nonneg_right
      ((min_le_right (min δ₇ (δ₈ * μ)) (min (κ₀ / 2) (1 / 2))).trans
        (min_le_left (κ₀ / 2) (1 / 2)))
      hdivEt
    have c4 := mul_le_mul_of_nonneg_right
      ((min_le_right (min δ₇ (δ₈ * μ)) (min (κ₀ / 2) (1 / 2))).trans
        (min_le_right (κ₀ / 2) (1 / 2)))
      (mul_nonneg (sq_nonneg lam) hgradDivEt)
    linarith only [c1, c2, c3, c4]
  have hid :
      δ₇ * (K1 * (Et + divEt) + K1 * (gradz + gradzt + v + vt) +
        K1 * lam ^ 4 * (E + Et + divE + divEt + gradDivE + gradDivEt) +
        K1 * W ^ 2 + K1 * lam ^ 2 * W * QE + K1 * lam ^ 4) +
      (K2 * (E + Et + divE) + K2 * (z + zt + gradz + gradzt) + K2 * (v + vt) +
        K2 * lam ^ 4 * (v + vt + gradDivE) +
        K2 * W ^ 2 + K2 * W * Qz + K2 * lam ^ 4) +
      δ₈ * (K3 * (gradv + gradvt + v + vt + E + Et) +
        K3 * lam ^ 4 * (divE + divEt + E + Et) + K3 * W ^ 2 + K3 * lam ^ 4) =
      (K2 * z + K2 * zt + (δ₇ * K1 + K2) * gradz + (δ₇ * K1 + K2) * gradzt +
        (δ₇ * K1 + K2 + K2 * lam ^ 4 + δ₈ * K3) * v +
        (δ₇ * K1 + K2 + K2 * lam ^ 4 + δ₈ * K3) * vt +
        (δ₈ * K3) * gradv + (δ₈ * K3) * gradvt) +
      ((δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 + δ₈ * K3 * lam ^ 4) * E +
        (δ₇ * K1 + δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 + δ₈ * K3 * lam ^ 4) * Et +
        (δ₇ * K1 * lam ^ 4 + K2 + δ₈ * K3 * lam ^ 4) * divE +
        (δ₇ * K1 * lam ^ 4 + K2 * lam ^ 4) * gradDivE) +
      (δ₇ * K1 + δ₇ * K1 * lam ^ 4 + δ₈ * K3 * lam ^ 4) * divEt +
      (δ₇ * K1 * lam ^ 4) * gradDivEt +
      (δ₇ * K1 + K2 + δ₈ * K3) * W ^ 2 +
      K2 * W * Qz +
      δ₇ * K1 * lam ^ 2 * W * QE +
      (δ₇ * K1 + K2 + δ₈ * K3) * lam ^ 4 := by ring
  have hz_m' := (show δ₇ * dzt + δ₇ * lapzt = δ₇ * (dzt + lapzt) by ring).trans_le hz_m
  have hv_m' := (show δ₈ * dvt + (δ₈ * μ) * lapvt = δ₈ * (dvt + μ * lapvt) by ring).trans_le hv_m
  linarith only [hz_m', h2, hv_m', ha_divEt, ha_gradDivEt, hc_zv, hc_E, hc_W2,
    hc_Qz, hc_QE, hc_l4, hlow, hid,
    show κ₀ * divEt = (κ₀ / 2) * divEt + (κ₀ / 2) * divEt by ring,
    show (3 / 2 : ℝ) * lam ^ 2 * gradDivEt =
      lam ^ 2 * gradDivEt + (1 / 2 : ℝ) * (lam ^ 2 * gradDivEt) by ring,
    show (δ₈ * μ) * lapvt = δ₈ * μ * lapvt by ring]

private lemma finalize_lemma_2_6_algebra {m M₀ c₀ K₁ T t lam
    Et E0 intD intAzv intAE intN1 intN2 intN3 intQ : ℝ}
    (hm : 0 < m) (hK₁ : 0 < K₁) (htT : t ≤ T) (hlam : 0 ≤ lam) (hintD : 0 ≤ intD)
    (hintQ : 0 ≤ intQ) (hm_c₀ : m ≤ c₀) (hK₁_M₀ : K₁ ≤ M₀) (hK₁T_M₀ : K₁ * T ≤ M₀)
    (hQ_eq : intQ = intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3)
    (hftc : m * Et - M₀ * E0 ≤ -c₀ * intD + K₁ * intQ + K₁ * lam ^ 4 * t) :
    Et + intD ≤
      (M₀ / m) * E0 + (M₀ / m) * intAzv + (M₀ / m) * intAE +
        (M₀ / m) * intN1 + (M₀ / m) * intN2 +
        (M₀ / m) * lam ^ 2 * intN3 + (M₀ / m) * lam ^ 4 := by
  have hlam4 : 0 ≤ lam ^ 4 := pow_nonneg hlam 4
  have h_lhs : m * (Et + intD) ≤ m * Et + c₀ * intD := by
    have hm1 := mul_le_mul_of_nonneg_right hm_c₀ hintD
    linarith only [hm1, show m * (Et + intD) = m * Et + m * intD by ring]
  have h_rhs : M₀ * E0 + K₁ * intQ + K₁ * lam ^ 4 * t ≤
      M₀ * (E0 + (intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3) + lam ^ 4) := by
    have h1 := mul_le_mul_of_nonneg_right hK₁_M₀ hintQ
    have h2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT hK₁.le) hlam4).trans
      (mul_le_mul_of_nonneg_right hK₁T_M₀ hlam4)
    have hq : M₀ * intQ = M₀ * (intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3) := by
      rw [hQ_eq]
    linarith only [h1, h2, hq,
      show K₁ * lam ^ 4 * t = K₁ * t * lam ^ 4 by ring,
      show M₀ * (E0 + (intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3) + lam ^ 4) =
        M₀ * E0 + M₀ * (intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3) +
          M₀ * lam ^ 4 by ring]
  have h_div : m * (Et + intD) ≤
      M₀ * (E0 + (intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3) + lam ^ 4) := by
    linarith only [h_lhs, h_rhs, hftc]
  have hdiv2 := (le_div_iff₀' hm).2 h_div
  have h_exp :
      (M₀ * (E0 + (intAzv + intAE + intN1 + intN2 + lam ^ 2 * intN3) + lam ^ 4)) / m =
      (M₀ / m) * E0 + (M₀ / m) * intAzv + (M₀ / m) * intAE +
        (M₀ / m) * intN1 + (M₀ / m) * intN2 +
        (M₀ / m) * lam ^ 2 * intN3 + (M₀ / m) * lam ^ 4 := by ring
  linarith only [hdiv2, h_exp]

private lemma continuousOn_weightedNormSq {TMax : WithTop ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht_lt : (t : WithTop ℝ) < TMax) (lam : ℝ)
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz_sm : IsSmoothOnTimeTorus TMax z) (hE_sm : IsSmoothVecOnTimeTorus TMax E)
    (hv_sm : IsSmoothVecOnTimeTorus TMax v) :
    ContinuousOn (weightedNormSq lam z E v) (Set.Icc 0 t) := by
  rw [show weightedNormSq lam z E v = fun s ↦ torusH2Sq (z s) + lam ^ 2 * torusVecH2Sq (E s) +
      torusVecH2Sq (v s) + torusH1Sq (timeDeriv z s) + lam ^ 2 * torusVecH1Sq (vecTimeDeriv E s) +
      torusVecH1Sq (vecTimeDeriv v s) + torusVecH1Sq (E s) from
    funext fun s ↦ weightedNormSq_def lam z E v s]
  exact ((((((continuousOn_torusH2Sq ht0 ht_lt hz_sm).add
    (continuousOn_const.mul (continuousOn_torusVecH2Sq ht0 ht_lt hE_sm))).add
    (continuousOn_torusVecH2Sq ht0 ht_lt hv_sm)).add
    (continuousOn_torusH1Sq ht0 ht_lt hz_sm.timeDeriv)).add
    (continuousOn_const.mul (continuousOn_torusVecH1Sq ht0 ht_lt hE_sm.vecTimeDeriv))).add
    (continuousOn_torusVecH1Sq ht0 ht_lt hv_sm.vecTimeDeriv)).add
    (continuousOn_torusVecH1Sq ht0 ht_lt hE_sm)

/-- Sharp high-order time-derivative energy bound retaining the `λ⁴` prefactor on
`‖∇ div Ẽ^λ‖²` from eqs. (2.67), (2.69), (2.71), (2.73) for
`0 < λ ≤ λ₀ ≤ 1` and `t ∈ [0, T]`. -/
theorem lemma_2_6_high_order_time_sharp
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∃ lam₀ > 0, lam₀ ≤ 1 ∧
      ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
        ∀ {TStar : WithTop ℝ}
          {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
          {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
          IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
          (T : WithTop ℝ) < min T₀ TStar →
          ∀ t ∈ Set.Icc 0 T,
            torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
              lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
              (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
                vecTimeDeriv (errVec vLam v) t x k))) +
              (∫ s in (0 : ℝ)..t,
                (torusL2Sq (torusLaplacian (timeDeriv (errTotalDensity nLam pLam n p) s)) +
                  torusVecL2Sq (torusVecLaplacian (vecTimeDeriv (errVec vLam v) s)) +
                  torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)) +
                  lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) s))))) ≤
            K * (torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) 0)) +
                lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) 0)) +
                (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
                  vecTimeDeriv (errVec vLam v) 0 x k)))) +
              K * (∫ s in (0 : ℝ)..t,
                (torusL2Sq (errTotalDensity nLam pLam n p s) +
                  torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
                  torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p s)) +
                  torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) s)) +
                  torusVecL2Sq (errVec vLam v s) +
                  torusVecL2Sq (vecTimeDeriv (errVec vLam v) s) +
                  (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))) +
                  (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
                    vecTimeDeriv (errVec vLam v) s x k))))) +
              K * (∫ s in (0 : ℝ)..t,
                (torusVecL2Sq (errVec ELam E s) +
                  torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
                  torusL2Sq (torusDiv (errVec ELam E s)) +
                  lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (errVec ELam E s))))) +
              K * (∫ s in (0 : ℝ)..t,
                (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s) ^ 2) +
              K * (∫ s in (0 : ℝ)..t,
                weightedNormSq lam (errTotalDensity nLam pLam n p)
                    (errVec ELam E) (errVec vLam v) s *
                  (torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)) +
                    torusH2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
                    torusVecH1Sq (vecTimeDeriv (errVec ELam E) s) +
                    torusVecH1Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) s)))) +
              K * lam ^ 2 * (∫ s in (0 : ℝ)..t,
                weightedNormSq lam (errTotalDensity nLam pLam n p)
                    (errVec ELam E) (errVec vLam v) s *
                  (torusVecH2Sq (vecTimeDeriv (errVec ELam E) s) +
                    torusH1Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)) +
                    torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) s))))) +
              K * lam ^ 4 := by
  obtain ⟨K1, hK1, hbd_z⟩ := err_zt_laplacian_deriv_le hLim hT0 hT_lim
  obtain ⟨K2, hK2, hbd_E⟩ :=
    err_div_electric_timeDeriv_deriv_le hLim hκ₀ hκ₀_pos hT0 hT_lim
  obtain ⟨K3, hK3, hbd_v⟩ := err_vt_laplacian_deriv_le hLim hT0 hT_lim
  obtain ⟨δ₇, hδ₇, δ₈, hδ₈, c₀, hc₀, K₁, hK₁, lam₀, hlam₀, hlam₀_le1, halg⟩ :=
    combine_high_order_time_algebra hLim.mu_pos hκ₀_pos hK1 hK2 hK3
  let m : ℝ := min (min δ₇ δ₈) (min 1 c₀)
  let M₀ : ℝ := max (max (max δ₇ δ₈) (max 1 K₁)) (K₁ * T)
  have hm_pos : 0 < m := lt_min (lt_min hδ₇ hδ₈) (lt_min zero_lt_one hc₀)
  have hM₀_pos : 0 < M₀ :=
    lt_of_lt_of_le hK₁ ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨M₀ / m, div_pos hM₀_pos hm_pos, lam₀, hlam₀, hlam₀_le1,
    fun {lam} hlam hlam_le {TStar nLam pLam ΦLam pressLam ELam vLam} hSol hT t ht ↦ ?_⟩
  let zTil := errTotalDensity nLam pLam n p
  let ETil := errVec ELam E
  let vTil := errVec vLam v
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hv_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hv_comp := (isSmoothVecOnTimeTorus_iff (min T₀ TStar) vTil).1 hv_sm
  have hvt_comp :=
    (isSmoothVecOnTimeTorus_iff (min T₀ TStar) (vecTimeDeriv vTil)).1 hv_sm.vecTimeDeriv
  have ht_lt : (t : WithTop ℝ) < min T₀ TStar := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hT
  let Ef : ℝ → ℝ := fun s ↦
    δ₇ * torusVecL2Sq (torusGrad (timeDeriv zTil s)) +
      lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil s)) +
      δ₈ * ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil s x k))
  let Ef' : ℝ → ℝ := fun s ↦
    δ₇ * (2 * ∫ x, timeDeriv (timeDeriv zTil) s x * (-torusLaplacian (timeDeriv zTil s) x)) +
      lam ^ 2 * (2 * ∫ x, torusDiv (vecTimeDeriv ETil s) x *
        torusDiv (vecTimeDeriv (vecTimeDeriv ETil) s) x) +
      δ₈ * (2 * ∫ x, vecDot (vecTimeDeriv (vecTimeDeriv vTil) s x)
        (fun k ↦ -torusVecLaplacian (vecTimeDeriv vTil s) x k))
  let Df : ℝ → ℝ := fun s ↦
    torusL2Sq (torusLaplacian (timeDeriv zTil s)) +
      torusVecL2Sq (torusVecLaplacian (vecTimeDeriv vTil s)) +
      torusL2Sq (torusDiv (vecTimeDeriv ETil s)) +
      lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil s)))
  let A_zv : ℝ → ℝ := fun s ↦
    torusL2Sq (zTil s) + torusL2Sq (timeDeriv zTil s) +
      torusVecL2Sq (torusGrad (zTil s)) + torusVecL2Sq (torusGrad (timeDeriv zTil s)) +
      torusVecL2Sq (vTil s) + torusVecL2Sq (vecTimeDeriv vTil s) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil s x k))) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil s x k)))
  let A_E : ℝ → ℝ := fun s ↦
    torusVecL2Sq (ETil s) + torusVecL2Sq (vecTimeDeriv ETil s) +
      torusL2Sq (torusDiv (ETil s)) + lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (ETil s)))
  let N1 : ℝ → ℝ := fun s ↦ (weightedNormSq lam zTil ETil vTil s) ^ 2
  let N2 : ℝ → ℝ := fun s ↦ weightedNormSq lam zTil ETil vTil s *
    (torusL2Sq (torusDiv (vecTimeDeriv ETil s)) + torusH2Sq (timeDeriv zTil s) +
      torusVecH1Sq (vecTimeDeriv ETil s) + torusVecH1Sq (torusGrad (timeDeriv zTil s)))
  let N3 : ℝ → ℝ := fun s ↦ weightedNormSq lam zTil ETil vTil s *
    (torusVecH2Sq (vecTimeDeriv ETil s) + torusH1Sq (torusDiv (vecTimeDeriv ETil s)) +
      torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil s))))
  let Qf : ℝ → ℝ := fun s ↦ A_zv s + A_E s + N1 s + N2 s + lam ^ 2 * N3 s
  let Rf : ℝ → ℝ := fun s ↦ -c₀ * Df s + K₁ * Qf s + K₁ * lam ^ 4
  have hE_cont : ContinuousOn Ef (Set.Icc 0 t) :=
    ((continuousOn_const.mul (continuousOn_torusVecL2Sq ht.1 ht_lt hz_sm.timeDeriv.torusGrad)).add
      (continuousOn_const.mul
        (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv))).add
      (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht.1 ht_lt (hvt_comp k).torusGrad))
  have hD_cont : ContinuousOn Df (Set.Icc 0 t) :=
    (((continuousOn_torusL2Sq ht.1 ht_lt hz_sm.timeDeriv.torusLaplacian).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm.vecTimeDeriv.torusVecLaplacian)).add
      (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv)).add
      (continuousOn_const.mul
        (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv.torusGrad))
  have hAzv_cont : ContinuousOn A_zv (Set.Icc 0 t) :=
    (((((((continuousOn_torusL2Sq ht.1 ht_lt hz_sm).add
      (continuousOn_torusL2Sq ht.1 ht_lt hz_sm.timeDeriv)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hz_sm.torusGrad)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hz_sm.timeDeriv.torusGrad)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hv_sm.vecTimeDeriv)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht.1 ht_lt (hv_comp k).torusGrad)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht.1 ht_lt (hvt_comp k).torusGrad)
  have hAE_cont : ContinuousOn A_E (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv)).add
      (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.torusDiv)).add
      (continuousOn_const.mul
        (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.torusDiv.torusGrad))
  have hW_cont : ContinuousOn (weightedNormSq lam zTil ETil vTil) (Set.Icc 0 t) :=
    continuousOn_weightedNormSq ht.1 ht_lt lam hz_sm hE_sm hv_sm
  have hN1_cont : ContinuousOn N1 (Set.Icc 0 t) := hW_cont.pow 2
  have hN2_cont : ContinuousOn N2 (Set.Icc 0 t) :=
    hW_cont.mul
      ((((continuousOn_torusL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv).add
        (continuousOn_torusH2Sq ht.1 ht_lt hz_sm.timeDeriv)).add
        (continuousOn_torusVecH1Sq ht.1 ht_lt hE_sm.vecTimeDeriv)).add
        (continuousOn_torusVecH1Sq ht.1 ht_lt hz_sm.timeDeriv.torusGrad))
  have hN3_cont : ContinuousOn N3 (Set.Icc 0 t) :=
    hW_cont.mul
      (((continuousOn_torusVecH2Sq ht.1 ht_lt hE_sm.vecTimeDeriv).add
        (continuousOn_torusH1Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv)).add
        (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv.torusDiv.torusGrad))
  have hQ_cont : ContinuousOn Qf (Set.Icc 0 t) :=
    (((hAzv_cont.add hAE_cont).add hN1_cont).add hN2_cont).add (continuousOn_const.mul hN3_cont)
  have hR_cont : ContinuousOn Rf (Set.Icc 0 t) :=
    ((continuousOn_const.mul hD_cont).add (continuousOn_const.mul hQ_cont)).add continuousOn_const
  have hE_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt Ef (Ef' s) (Set.Ici 0) s := fun s hs ↦ by
    have hs_ti : s ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval ht_lt ⟨hs.1, hs.2.le⟩
    exact (((hasDerivWithinAt_grad_l2Sq hz_sm.timeDeriv hs_ti).const_mul δ₇).add
      ((hasDerivWithinAt_div_l2Sq hE_sm.vecTimeDeriv hs_ti).const_mul (lam ^ 2))).add
      ((hasDerivWithinAt_vecGrad_l2Sq hv_sm.vecTimeDeriv hs_ti).const_mul δ₈)
  have hbound : ∀ s ∈ Set.Ico 0 t, Ef' s ≤ Rf s := fun s hs ↦ by
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.le.trans ht.2⟩
    have hc := halg hlam hlam_le
      (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _) (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
      (torusL2Sq_nonneg _) (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
      (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
      (torusVecL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
      (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _)
      (weightedNormSq_nonneg _ _ _ _ _)
      (add_nonneg (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusH2Sq_nonneg _))
        (torusVecH1Sq_nonneg _)) (torusVecH1Sq_nonneg _))
      (add_nonneg (add_nonneg (torusVecH2Sq_nonneg _) (torusH1Sq_nonneg _))
        (torusVecL2Sq_nonneg _))
      (hbd_z hSol hT s hsT) (hbd_E hSol hT s hsT) (hbd_v hSol hT s hsT)
    dsimp only [Ef', Rf, Df, Qf, A_zv, A_E, N1, N2, N3, zTil, ETil, vTil] at hc ⊢
    have hq_exp : K₁ * (A_zv s + A_E s + N1 s + N2 s + lam ^ 2 * N3 s) =
        K₁ * A_zv s + K₁ * A_E s + K₁ * N1 s + K₁ * N2 s +
        K₁ * lam ^ 2 * weightedNormSq lam zTil ETil vTil s *
          (torusVecH2Sq (vecTimeDeriv ETil s) + torusH1Sq (torusDiv (vecTimeDeriv ETil s)) +
            torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil s)))) := by
      dsimp only [N3]; ring
    dsimp only [A_zv, A_E, N1, N2, zTil, ETil, vTil] at hq_exp
    linarith only [hc, hq_exp]
  have hftc := energy_integral_le_of_hasDerivWithinAt ht.1 hE_cont hE_deriv hR_cont hbound
  have hD_int : IntervalIntegrable Df volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hD_cont).intervalIntegrable
  have hAzv_int : IntervalIntegrable A_zv volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hAzv_cont).intervalIntegrable
  have hAE_int : IntervalIntegrable A_E volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hAE_cont).intervalIntegrable
  have hN1_int : IntervalIntegrable N1 volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hN1_cont).intervalIntegrable
  have hN2_int : IntervalIntegrable N2 volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hN2_cont).intervalIntegrable
  have hN3_int : IntervalIntegrable N3 volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hN3_cont).intervalIntegrable
  have hQ_int : IntervalIntegrable Qf volume 0 t :=
    (Set.uIcc_of_le ht.1 ▸ hQ_cont).intervalIntegrable
  have hQ_eq : (∫ s in (0 : ℝ)..t, Qf s) =
      (∫ s in (0 : ℝ)..t, A_zv s) + (∫ s in (0 : ℝ)..t, A_E s) +
        (∫ s in (0 : ℝ)..t, N1 s) + (∫ s in (0 : ℝ)..t, N2 s) +
        lam ^ 2 * (∫ s in (0 : ℝ)..t, N3 s) := by
    dsimp only [Qf]
    rw [intervalIntegral.integral_add (((hAzv_int.add hAE_int).add hN1_int).add hN2_int)
          (hN3_int.const_mul (lam ^ 2)),
      intervalIntegral.integral_add ((hAzv_int.add hAE_int).add hN1_int) hN2_int,
      intervalIntegral.integral_add (hAzv_int.add hAE_int) hN1_int,
      intervalIntegral.integral_add hAzv_int hAE_int,
      intervalIntegral.integral_const_mul (lam ^ 2) N3]
  have hR_int : (∫ s in (0 : ℝ)..t, Rf s) =
      -c₀ * (∫ s in (0 : ℝ)..t, Df s) + K₁ * (∫ s in (0 : ℝ)..t, Qf s) + K₁ * lam ^ 4 * t := by
    have h1 := intervalIntegral.integral_add ((hD_int.const_mul (-c₀)).add (hQ_int.const_mul K₁))
      (intervalIntegrable_const (c := K₁ * lam ^ 4))
    have h2 := intervalIntegral.integral_add (hD_int.const_mul (-c₀)) (hQ_int.const_mul K₁)
    have h3 : (∫ _s in (0 : ℝ)..t, K₁ * lam ^ 4) = K₁ * lam ^ 4 * t := by
      rw [intervalIntegral.integral_const]; simp; ring
    dsimp only [Rf]
    rw [h1, h2, intervalIntegral.integral_const_mul (-c₀) Df,
      intervalIntegral.integral_const_mul K₁ Qf, h3]
  have hm_1 : m ≤ δ₇ := (min_le_left _ _).trans (min_le_left _ _)
  have hm_2 : m ≤ δ₈ := (min_le_left _ _).trans (min_le_right _ _)
  have hm_3 : m ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hm_4 : m ≤ c₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hM₀_1 : δ₇ ≤ M₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hM₀_2 : δ₈ ≤ M₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hM₀_3 : 1 ≤ M₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM₀_4 : K₁ ≤ M₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hM₀_5 : K₁ * T ≤ M₀ := le_max_right _ _
  set Et := torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
    lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
    (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)))
  set E0 := torusVecL2Sq (torusGrad (timeDeriv zTil 0)) +
    lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil 0)) +
    (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k)))
  have h_ef_t : m * Et ≤ Ef t := by
    dsimp only [Ef, Et]
    have := torusVecL2Sq_nonneg (torusGrad (timeDeriv zTil t))
    have := mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil t)))
    have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hm_1 ‹0 ≤ torusVecL2Sq _›
    have h2 := mul_le_mul_of_nonneg_right hm_3 ‹0 ≤ lam ^ 2 * torusL2Sq _›
    have h3 := mul_le_mul_of_nonneg_right hm_2
      ‹0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k))›
    linarith [show m * (torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
          lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t)) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k)))) =
        m * torusVecL2Sq (torusGrad (timeDeriv zTil t)) +
          m * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil t))) +
          m * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil t x k))) by ring]
  have h_ef_0 : Ef 0 ≤ M₀ * E0 := by
    dsimp only [Ef, E0]
    have := torusVecL2Sq_nonneg (torusGrad (timeDeriv zTil 0))
    have := mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil 0)))
    have : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hM₀_1 ‹0 ≤ torusVecL2Sq _›
    have h2 := mul_le_mul_of_nonneg_right hM₀_3 ‹0 ≤ lam ^ 2 * torusL2Sq _›
    have h3 := mul_le_mul_of_nonneg_right hM₀_2
      ‹0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k))›
    linarith [show M₀ * (torusVecL2Sq (torusGrad (timeDeriv zTil 0)) +
          lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil 0)) +
          (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k)))) =
        M₀ * torusVecL2Sq (torusGrad (timeDeriv zTil 0)) +
          M₀ * (lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil 0))) +
          M₀ * (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k))) by ring]
  have hftc' : m * Et - M₀ * E0 ≤
      -c₀ * (∫ s in (0 : ℝ)..t, Df s) + K₁ * (∫ s in (0 : ℝ)..t, Qf s) + K₁ * lam ^ 4 * t := by
    rw [hR_int] at hftc; linarith
  exact finalize_lemma_2_6_algebra hm_pos hK₁ ht.2 hlam.le
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ add_nonneg (add_nonneg (add_nonneg
      (torusL2Sq_nonneg _) (torusVecL2Sq_nonneg _)) (torusL2Sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (torusVecL2Sq_nonneg _)))
    (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ by
      have ha_zv : 0 ≤ A_zv s := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusL2Sq_nonneg _))
          (torusVecL2Sq_nonneg _)) (torusVecL2Sq_nonneg _)) (torusVecL2Sq_nonneg _))
        (torusVecL2Sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
      have ha_E : 0 ≤ A_E s := add_nonneg (add_nonneg (add_nonneg (torusVecL2Sq_nonneg _)
        (torusVecL2Sq_nonneg _)) (torusL2Sq_nonneg _))
        (mul_nonneg (pow_nonneg hlam.le 4) (torusVecL2Sq_nonneg _))
      have hn1 : 0 ≤ N1 s := sq_nonneg _
      have hn2 : 0 ≤ N2 s := mul_nonneg (weightedNormSq_nonneg _ _ _ _ _)
        (add_nonneg (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusH2Sq_nonneg _))
          (torusVecH1Sq_nonneg _)) (torusVecH1Sq_nonneg _))
      have hn3 : 0 ≤ N3 s := mul_nonneg (weightedNormSq_nonneg _ _ _ _ _)
        (add_nonneg (add_nonneg (torusVecH2Sq_nonneg _) (torusH1Sq_nonneg _))
          (torusVecL2Sq_nonneg _))
      have hlam2_n3 : 0 ≤ lam ^ 2 * N3 s := mul_nonneg (sq_nonneg lam) hn3
      dsimp only [Qf]; linarith only [ha_zv, ha_E, hn1, hn2, hlam2_n3])
    hm_4 hM₀_4 hM₀_5 hQ_eq hftc'

/-- Uniform-in-`λ` high-order time-derivative energy bound (Lemma 2.6, eq. (2.65))
controlling `(∇ ∂_t z̃^λ(t), λ div ∂_t Ẽ^λ(t), ∇ ∂_t ṽ^λ(t))` in `L²` and the time-integrated
dissipation `(Δ ∂_t z̃^λ, Δ ∂_t ṽ^λ, div ∂_t Ẽ^λ, λ ∇ div ∂_t Ẽ^λ)` on `[0, t]` for
`0 < λ ≤ λ₀` and `t ∈ [0, T]`. -/
theorem lemma_2_6_high_order_time
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ K > 0, ∃ lam₀ > 0,
      ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
        ∀ {TStar : WithTop ℝ}
          {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
          {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
          IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
          (T : WithTop ℝ) < min T₀ TStar →
          ∀ t ∈ Set.Icc 0 T,
            torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) t)) +
              lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) t)) +
              (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
                vecTimeDeriv (errVec vLam v) t x k))) +
              (∫ s in (0 : ℝ)..t,
                (torusL2Sq (torusLaplacian (timeDeriv (errTotalDensity nLam pLam n p) s)) +
                  torusVecL2Sq (torusVecLaplacian (vecTimeDeriv (errVec vLam v) s)) +
                  torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)) +
                  lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) s))))) ≤
            K * (torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) 0)) +
                lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) 0)) +
                (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
                  vecTimeDeriv (errVec vLam v) 0 x k)))) +
              K * (∫ s in (0 : ℝ)..t,
                (torusL2Sq (errTotalDensity nLam pLam n p s) +
                  torusL2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
                  torusVecL2Sq (torusGrad (errTotalDensity nLam pLam n p s)) +
                  torusVecL2Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) s)) +
                  torusVecL2Sq (errVec vLam v s) +
                  torusVecL2Sq (vecTimeDeriv (errVec vLam v) s) +
                  (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ errVec vLam v s x k))) +
                  (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦
                    vecTimeDeriv (errVec vLam v) s x k))))) +
              K * (∫ s in (0 : ℝ)..t,
                (torusVecL2Sq (errVec ELam E s) +
                  torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
                  torusL2Sq (torusDiv (errVec ELam E s)) +
                  torusVecL2Sq (torusGrad (torusDiv (errVec ELam E s))))) +
              K * (∫ s in (0 : ℝ)..t,
                (weightedNormSq lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s) ^ 2) +
              K * (∫ s in (0 : ℝ)..t,
                weightedNormSq lam (errTotalDensity nLam pLam n p)
                    (errVec ELam E) (errVec vLam v) s *
                  (torusL2Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)) +
                    torusH2Sq (timeDeriv (errTotalDensity nLam pLam n p) s) +
                    torusVecH1Sq (vecTimeDeriv (errVec ELam E) s) +
                    torusVecH1Sq (torusGrad (timeDeriv (errTotalDensity nLam pLam n p) s)))) +
              K * lam ^ 2 * (∫ s in (0 : ℝ)..t,
                weightedNormSq lam (errTotalDensity nLam pLam n p)
                    (errVec ELam E) (errVec vLam v) s *
                  (torusVecH2Sq (vecTimeDeriv (errVec ELam E) s) +
                    torusH1Sq (torusDiv (vecTimeDeriv (errVec ELam E) s)) +
                    torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv (errVec ELam E) s))))) +
              K * lam ^ 4 := by
  obtain ⟨K, hK, lam₀, hlam₀, hlam₀_le1, hsharp⟩ :=
    lemma_2_6_high_order_time_sharp hLim hκ₀ hκ₀_pos hT0 hT_lim
  refine ⟨K, hK, lam₀, hlam₀,
    fun {lam} hlam hlam_le {TStar nLam pLam ΦLam pressLam ELam vLam} hSol hT t ht ↦ ?_⟩
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have ht_lt : (t : WithTop ℝ) < min T₀ TStar := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hT
  have h1_cont : ContinuousOn (fun s ↦
      torusVecL2Sq (errVec ELam E s) + torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
      torusL2Sq (torusDiv (errVec ELam E s)) +
      lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (errVec ELam E s)))) (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv)).add
      (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.torusDiv)).add
      (continuousOn_const.mul
        (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.torusDiv.torusGrad))
  have h2_cont : ContinuousOn (fun s ↦
      torusVecL2Sq (errVec ELam E s) + torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
      torusL2Sq (torusDiv (errVec ELam E s)) +
      torusVecL2Sq (torusGrad (torusDiv (errVec ELam E s)))) (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.vecTimeDeriv)).add
      (continuousOn_torusL2Sq ht.1 ht_lt hE_sm.torusDiv)).add
      (continuousOn_torusVecL2Sq ht.1 ht_lt hE_sm.torusDiv.torusGrad)
  have hlam4_le1 : lam ^ 4 ≤ 1 := pow_le_one₀ hlam.le (hlam_le.trans hlam₀_le1)
  have hint_le : (∫ s in (0 : ℝ)..t,
      (torusVecL2Sq (errVec ELam E s) + torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
        torusL2Sq (torusDiv (errVec ELam E s)) +
        lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (errVec ELam E s))))) ≤
      (∫ s in (0 : ℝ)..t,
        (torusVecL2Sq (errVec ELam E s) + torusVecL2Sq (vecTimeDeriv (errVec ELam E) s) +
          torusL2Sq (torusDiv (errVec ELam E s)) +
          torusVecL2Sq (torusGrad (torusDiv (errVec ELam E s))))) := by
    refine intervalIntegral.integral_mono_on ht.1
      (Set.uIcc_of_le ht.1 ▸ h1_cont).intervalIntegrable
      (Set.uIcc_of_le ht.1 ▸ h2_cont).intervalIntegrable fun s _ ↦ ?_
    have hnn := torusVecL2Sq_nonneg (torusGrad (torusDiv (errVec ELam E s)))
    have hmul := mul_le_mul_of_nonneg_right hlam4_le1 hnn
    linarith only [hmul]
  have hs := hsharp hlam hlam_le hSol hT t ht
  have hkmul := mul_le_mul_of_nonneg_left hint_le hK.le
  linarith only [hs, hkmul]

end Lemma26

end Papers.arxiv_0905_2893
