module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.InitialBounds

import Papers.arxiv_0905_2893.HighOrderSpatialEstimates
import Papers.arxiv_0905_2893.HighOrderTimeEstimates
import Papers.arxiv_0905_2893.LowOrderH1Estimates
import Papers.arxiv_0905_2893.LowOrderTimeEstimates

/-!
# Relative Entropy-Production Integral Inequality

This module combines the uniform-in-`λ` low-order and high-order energy estimates (Lemmas 2.2–2.6
of `arXiv:0905.2893v1`) into the relative entropy-production integral inequality (3.8)
(cf. eq. (1.18)).

## Main declarations

* `Papers.arxiv_0905_2893.entropy_production_inequality` (eqs. (3.8), (1.18)):
  relative entropy-production integral inequality for `(Γ^λ, G^λ, \bar{Γ}^λ(0))`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Eqs. (1.18), (3.8): `Papers.arxiv_0905_2893.entropy_production_inequality`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### Relative Entropy-Production Integral Inequality (eq. (3.8)) -/

section EntropyProductionInequality

private lemma continuousOn_weightedNormSq_local {TMax : WithTop ℝ} {t : ℝ}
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

private lemma continuousOn_highOrder_z_terms {TMax : WithTop ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht_lt : (t : WithTop ℝ) < TMax)
    {z : ℝ → UnitAddTorus (Fin 3) → ℝ} {E : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz_sm : IsSmoothOnTimeTorus TMax z) (hE_sm : IsSmoothVecOnTimeTorus TMax E) :
    ContinuousOn (fun s ↦
      torusL2Sq (torusDiv (vecTimeDeriv E s)) + torusH2Sq (timeDeriv z s) +
        torusVecH1Sq (vecTimeDeriv E s) + torusVecH1Sq (torusGrad (timeDeriv z s)))
      (Set.Icc 0 t) :=
  (((continuousOn_torusL2Sq ht0 ht_lt hE_sm.vecTimeDeriv.torusDiv).add
    (continuousOn_torusH2Sq ht0 ht_lt hz_sm.timeDeriv)).add
    (continuousOn_torusVecH1Sq ht0 ht_lt hE_sm.vecTimeDeriv)).add
    (continuousOn_torusVecH1Sq ht0 ht_lt hz_sm.timeDeriv.torusGrad)

private lemma continuousOn_highOrder_E_terms {TMax : WithTop ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht_lt : (t : WithTop ℝ) < TMax)
    {E : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hE_sm : IsSmoothVecOnTimeTorus TMax E) :
    ContinuousOn (fun s ↦
      torusVecH2Sq (vecTimeDeriv E s) + torusH1Sq (torusDiv (vecTimeDeriv E s)) +
        torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv E s))))
      (Set.Icc 0 t) :=
  ((continuousOn_torusVecH2Sq ht0 ht_lt hE_sm.vecTimeDeriv).add
    (continuousOn_torusH1Sq ht0 ht_lt hE_sm.vecTimeDeriv.torusDiv)).add
    (continuousOn_torusVecL2Sq ht0 ht_lt hE_sm.vecTimeDeriv.torusDiv.torusGrad)

private lemma entropy_production_combine_integrals
    {lam cG w26 K22 K23 K26 : ℝ}
    (hcG1 : cG ≤ 1 / 2) (hcG2 : cG ≤ w26)
    (hw26_K26 : w26 * K26 ≤ 1 / 2)
    (hw26_nn : 0 ≤ w26) (hK22 : 0 ≤ K22) (hK23 : 0 ≤ K23) (hK26 : 0 ≤ K26)
    (hlam2_le1 : lam ^ 2 ≤ 1)
    {T₀ TStar : WithTop ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht_lt : (t : WithTop ℝ) < min T₀ TStar)
    {nLam pLam ΦLam n p Φ : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {ELam vLam E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hz_sm : IsSmoothOnTimeTorus (min T₀ TStar) (errTotalDensity nLam pLam n p))
    (hE_sm : IsSmoothVecOnTimeTorus (min T₀ TStar) (errVec ELam E))
    (hv_sm : IsSmoothVecOnTimeTorus (min T₀ TStar) (errVec vLam v))
    (hΦ_sm : IsSmoothOnTimeTorus (min T₀ TStar) (errScalar ΦLam Φ))
    (hE_grad : ∀ s ∈ timeInterval (min T₀ TStar), ∀ x j,
      errVec ELam E s x j = -torusGrad (errScalar ΦLam Φ s) x j)
    (hEt_grad : ∀ s ∈ timeInterval (min T₀ TStar), ∀ x j,
      vecTimeDeriv (errVec ELam E) s x j = -torusGrad (timeDeriv (errScalar ΦLam Φ) s) x j) :
    let zTil := errTotalDensity nLam pLam n p
    let ETil := errVec ELam E
    let vTil := errVec vLam v
    let Γ := lyapunovFunctional lam zTil ETil vTil
    let G := dissipationFunctional lam zTil ETil vTil
    let W := weightedNormSq lam zTil ETil vTil
    let H22 := fun s ↦ torusVecL2Sq (torusGrad (zTil s)) + lam ^ 2 * torusL2Sq (torusDiv (ETil s)) +
      torusVecL2Sq (ETil s) + ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil s x k))
    let D23 := fun s ↦ torusVecL2Sq (torusGrad (timeDeriv zTil s)) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil s x k))) +
      torusVecL2Sq (vecTimeDeriv ETil s) + lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil s))
    let D26 := fun s ↦ torusL2Sq (torusLaplacian (timeDeriv zTil s)) +
      torusVecL2Sq (torusVecLaplacian (vecTimeDeriv vTil s)) +
      torusL2Sq (torusDiv (vecTimeDeriv ETil s)) +
      lam ^ 2 * torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil s)))
    let Q22 := fun s ↦ torusL2Sq (zTil s) + torusVecL2Sq (vTil s) + (W s) ^ 2
    let L23 := fun s ↦ torusL2Sq (zTil s) + torusL2Sq (timeDeriv zTil s) + torusVecL2Sq (vTil s) +
      torusVecL2Sq (vecTimeDeriv vTil s) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil s x k))) +
      torusVecL2Sq (ETil s) + torusL2Sq (torusDiv (ETil s))
    let N23 := fun s ↦ (W s) ^ 2 + W s * torusVecL2Sq (vecTimeDeriv ETil s)
    let Azv := fun s ↦ torusL2Sq (zTil s) + torusL2Sq (timeDeriv zTil s) +
      torusVecL2Sq (torusGrad (zTil s)) + torusVecL2Sq (torusGrad (timeDeriv zTil s)) +
      torusVecL2Sq (vTil s) + torusVecL2Sq (vecTimeDeriv vTil s) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil s x k))) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil s x k)))
    let AE := fun s ↦ torusVecL2Sq (ETil s) + torusVecL2Sq (vecTimeDeriv ETil s) +
      torusL2Sq (torusDiv (ETil s)) + lam ^ 4 * torusVecL2Sq (torusGrad (torusDiv (ETil s)))
    let N26a := fun s ↦ W s * (torusL2Sq (torusDiv (vecTimeDeriv ETil s)) +
      torusH2Sq (timeDeriv zTil s) + torusVecH1Sq (vecTimeDeriv ETil s) +
      torusVecH1Sq (torusGrad (timeDeriv zTil s)))
    let N26b := fun s ↦ W s * (torusVecH2Sq (vecTimeDeriv ETil s) +
      torusH1Sq (torusDiv (vecTimeDeriv ETil s)) +
      torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil s))))
    cG * (∫ s in (0 : ℝ)..t, G s) -
      (∫ s in (0 : ℝ)..t, H22 s) - (∫ s in (0 : ℝ)..t, D23 s) -
      w26 * (∫ s in (0 : ℝ)..t, D26 s) +
      K22 * (∫ s in (0 : ℝ)..t, Q22 s) +
      K23 * (∫ s in (0 : ℝ)..t, L23 s) +
      K23 * (∫ s in (0 : ℝ)..t, N23 s) +
      w26 * K26 * (∫ s in (0 : ℝ)..t, Azv s) +
      w26 * K26 * (∫ s in (0 : ℝ)..t, AE s) +
      w26 * K26 * (∫ s in (0 : ℝ)..t, (W s) ^ 2) +
      w26 * K26 * (∫ s in (0 : ℝ)..t, N26a s) +
      w26 * K26 * lam ^ 2 * (∫ s in (0 : ℝ)..t, N26b s) ≤
    (2 * K23 + 18 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s * G s) +
      (4 * K22 + 4 * K23 + 12 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s + (Γ s) ^ 2) := by
  intro zTil ETil vTil Γ G W H22 D23 D26 Q22 L23 N23 Azv AE N26a N26b
  have hv_comp := (isSmoothVecOnTimeTorus_iff (min T₀ TStar) vTil).1 hv_sm
  have hvt_comp := (isSmoothVecOnTimeTorus_iff (min T₀ TStar) (vecTimeDeriv vTil)).1
    hv_sm.vecTimeDeriv
  have hΓ_cont : ContinuousOn Γ (Set.Icc 0 t) :=
    continuousOn_lyapunovFunctional ht0 ht_lt lam hz_sm hE_sm hv_sm
  have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
    continuousOn_dissipationFunctional ht0 ht_lt lam hz_sm hE_sm hv_sm
  have hW_cont : ContinuousOn W (Set.Icc 0 t) :=
    continuousOn_weightedNormSq_local ht0 ht_lt lam hz_sm hE_sm hv_sm
  have hEt_cont : ContinuousOn (fun s ↦ torusVecL2Sq (vecTimeDeriv ETil s)) (Set.Icc 0 t) :=
    continuousOn_torusVecL2Sq ht0 ht_lt hE_sm.vecTimeDeriv
  have hD23_cont : ContinuousOn D23 (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht0 ht_lt hz_sm.timeDeriv.torusGrad).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht0 ht_lt (hvt_comp k).torusGrad)).add hEt_cont).add
      (continuousOn_const.mul (continuousOn_torusL2Sq ht0 ht_lt hE_sm.vecTimeDeriv.torusDiv))
  have hD26_cont : ContinuousOn D26 (Set.Icc 0 t) :=
    (((continuousOn_torusL2Sq ht0 ht_lt hz_sm.timeDeriv.torusLaplacian).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hv_sm.vecTimeDeriv.torusVecLaplacian)).add
      (continuousOn_torusL2Sq ht0 ht_lt hE_sm.vecTimeDeriv.torusDiv)).add
      (continuousOn_const.mul
        (continuousOn_torusVecL2Sq ht0 ht_lt hE_sm.vecTimeDeriv.torusDiv.torusGrad))
  have hQ22_cont : ContinuousOn Q22 (Set.Icc 0 t) :=
    ((continuousOn_torusL2Sq ht0 ht_lt hz_sm).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hv_sm)).add (hW_cont.pow 2)
  have hL23_cont : ContinuousOn L23 (Set.Icc 0 t) :=
    ((((((continuousOn_torusL2Sq ht0 ht_lt hz_sm).add
      (continuousOn_torusL2Sq ht0 ht_lt hz_sm.timeDeriv)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hv_sm)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hv_sm.vecTimeDeriv)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht0 ht_lt (hv_comp k).torusGrad)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hE_sm)).add
      (continuousOn_torusL2Sq ht0 ht_lt hE_sm.torusDiv)
  have hN23_cont : ContinuousOn N23 (Set.Icc 0 t) :=
    (hW_cont.pow 2).add (hW_cont.mul hEt_cont)
  have hAzv_cont : ContinuousOn Azv (Set.Icc 0 t) :=
    (((((((continuousOn_torusL2Sq ht0 ht_lt hz_sm).add
      (continuousOn_torusL2Sq ht0 ht_lt hz_sm.timeDeriv)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hz_sm.torusGrad)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hz_sm.timeDeriv.torusGrad)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hv_sm)).add
      (continuousOn_torusVecL2Sq ht0 ht_lt hv_sm.vecTimeDeriv)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht0 ht_lt (hv_comp k).torusGrad)).add
      (continuousOn_finsetSum Finset.univ fun k _ ↦
        continuousOn_torusVecL2Sq ht0 ht_lt (hvt_comp k).torusGrad)
  have hAE_cont : ContinuousOn AE (Set.Icc 0 t) :=
    (((continuousOn_torusVecL2Sq ht0 ht_lt hE_sm).add hEt_cont).add
      (continuousOn_torusL2Sq ht0 ht_lt hE_sm.torusDiv)).add
      (continuousOn_const.mul
        (continuousOn_torusVecL2Sq ht0 ht_lt hE_sm.torusDiv.torusGrad))
  have hN26a_cont : ContinuousOn N26a (Set.Icc 0 t) :=
    hW_cont.mul (continuousOn_highOrder_z_terms ht0 ht_lt hz_sm hE_sm)
  have hN26b_cont : ContinuousOn N26b (Set.Icc 0 t) :=
    hW_cont.mul (continuousOn_highOrder_E_terms ht0 ht_lt hE_sm)
  have hΓG_cont : ContinuousOn (fun s ↦ Γ s * G s) (Set.Icc 0 t) := hΓ_cont.mul hG_cont
  have hΓ2_cont : ContinuousOn (fun s ↦ (Γ s) ^ 2) (Set.Icc 0 t) := hΓ_cont.pow 2
  have hG_int : IntervalIntegrable G volume 0 t := hG_cont.intervalIntegrable_of_Icc ht0
  have hEt_int : IntervalIntegrable (fun s ↦ torusVecL2Sq (vecTimeDeriv ETil s)) volume 0 t :=
    hEt_cont.intervalIntegrable_of_Icc ht0
  have hD23_int : IntervalIntegrable D23 volume 0 t := hD23_cont.intervalIntegrable_of_Icc ht0
  have hD26_int : IntervalIntegrable D26 volume 0 t := hD26_cont.intervalIntegrable_of_Icc ht0
  have hΓ_int : IntervalIntegrable Γ volume 0 t := hΓ_cont.intervalIntegrable_of_Icc ht0
  have hΓ2_int : IntervalIntegrable (fun s ↦ (Γ s) ^ 2) volume 0 t :=
    hΓ2_cont.intervalIntegrable_of_Icc ht0
  have hΓG_int : IntervalIntegrable (fun s ↦ Γ s * G s) volume 0 t :=
    hΓG_cont.intervalIntegrable_of_Icc ht0
  have hsub : Set.Icc (0 : ℝ) t ⊆ timeInterval (min T₀ TStar) :=
    Icc_subset_timeInterval ht_lt
  have hW_le : ∀ s ∈ Set.Icc (0 : ℝ) t, W s ≤ 2 * Γ s := fun s hs ↦ by
    have hs_ti := hsub hs
    have heq := lyapunov_equiv_weightedNormSq (lam := lam)
      (hz_sm.at_time hs_ti) (hv_sm.at_time hs_ti)
      (hΦ_sm.at_time hs_ti) (hΦ_sm.timeDeriv.at_time hs_ti)
      (hE_grad s hs_ti) (hEt_grad s hs_ti)
    linarith [heq.1]
  have hW2_le : ∀ s ∈ Set.Icc (0 : ℝ) t, (W s) ^ 2 ≤ 4 * (Γ s) ^ 2 := fun s hs ↦ by
    have h1 := hW_le s hs
    have hnn := weightedNormSq_nonneg lam zTil ETil vTil s
    nlinarith
  have hH22_nn : 0 ≤ ∫ s in (0 : ℝ)..t, H22 s :=
    intervalIntegral.integral_nonneg ht0 fun s _ ↦ add_nonneg (add_nonneg (add_nonneg
      (torusVecL2Sq_nonneg _) (mul_nonneg (sq_nonneg _) (torusL2Sq_nonneg _)))
      (torusVecL2Sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
  have hEt_le_D23 : ∫ s in (0 : ℝ)..t, torusVecL2Sq (vecTimeDeriv ETil s) ≤
      ∫ s in (0 : ℝ)..t, D23 s := by
    refine intervalIntegral.integral_mono_on ht0 hEt_int hD23_int fun s _ ↦ ?_
    have h1 := torusVecL2Sq_nonneg (torusGrad (timeDeriv zTil s))
    have h2 : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil s x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have h3 := mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil s)))
    dsimp only [D23]; linarith
  have hEt_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, torusVecL2Sq (vecTimeDeriv ETil s) :=
    intervalIntegral.integral_nonneg ht0 fun _ _ ↦ torusVecL2Sq_nonneg _
  have hcG_le : cG * (∫ s in (0 : ℝ)..t, G s) ≤
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, torusVecL2Sq (vecTimeDeriv ETil s)) +
        w26 * (∫ s in (0 : ℝ)..t, D26 s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hEt_int.const_mul (1 / 2)) (hD26_int.const_mul w26)]
    refine intervalIntegral.integral_mono_on ht0 (hG_int.const_mul cG)
      ((hEt_int.const_mul (1 / 2)).add (hD26_int.const_mul w26)) fun s _ ↦ ?_
    exact dissipation_from_components_le hcG1 hcG2 zTil ETil vTil s
  have hQ22_le : ∫ s in (0 : ℝ)..t, Q22 s ≤
      (∫ s in (0 : ℝ)..t, Γ s) + 4 * (∫ s in (0 : ℝ)..t, (Γ s) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hΓ_int
      (hΓ2_int.const_mul 4)]
    refine intervalIntegral.integral_mono_on ht0 (hQ22_cont.intervalIntegrable_of_Icc ht0)
      (hΓ_int.add (hΓ2_int.const_mul 4)) fun s hs ↦ ?_
    have hl := lowOrder_integrand_le_lyapunov lam zTil ETil vTil s
    have h1 := torusL2Sq_nonneg (timeDeriv zTil s)
    have h2 := torusVecL2Sq_nonneg (vecTimeDeriv vTil s)
    have h3 : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vTil s x k)) :=
      Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
    have h4 := torusVecL2Sq_nonneg (ETil s)
    have h5 := torusL2Sq_nonneg (torusDiv (ETil s))
    have hW2 := hW2_le s hs
    dsimp only [Q22]; linarith
  have hL23_le : ∫ s in (0 : ℝ)..t, L23 s ≤ ∫ s in (0 : ℝ)..t, Γ s :=
    intervalIntegral.integral_mono_on ht0 (hL23_cont.intervalIntegrable_of_Icc ht0)
      hΓ_int fun s _ ↦ lowOrder_integrand_le_lyapunov lam zTil ETil vTil s
  have hN23_le : ∫ s in (0 : ℝ)..t, N23 s ≤
      2 * (∫ s in (0 : ℝ)..t, Γ s * G s) + 4 * (∫ s in (0 : ℝ)..t, (Γ s) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hΓG_int.const_mul 2) (hΓ2_int.const_mul 4)]
    refine intervalIntegral.integral_mono_on ht0 (hN23_cont.intervalIntegrable_of_Icc ht0)
      ((hΓG_int.const_mul 2).add (hΓ2_int.const_mul 4)) fun s hs ↦ ?_
    have hW := hW_le s hs
    have hEt_le_G : torusVecL2Sq (vecTimeDeriv ETil s) ≤ G s := by
      have h1 := torusL2Sq_nonneg (torusLaplacian (timeDeriv zTil s))
      have h2 := torusVecL2Sq_nonneg (torusVecLaplacian (vecTimeDeriv vTil s))
      have h3 := torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil s))
      have h4 := mul_nonneg (sq_nonneg lam)
        (torusVecL2Sq_nonneg (torusGrad (torusDiv (vecTimeDeriv ETil s))))
      dsimp only [G]; rw [dissipationFunctional_def]; linarith
    have hprod : W s * torusVecL2Sq (vecTimeDeriv ETil s) ≤ 2 * (Γ s * G s) := by
      calc W s * torusVecL2Sq (vecTimeDeriv ETil s)
          ≤ (2 * Γ s) * G s := mul_le_mul hW hEt_le_G (torusVecL2Sq_nonneg _)
            (mul_nonneg zero_le_two (lyapunovFunctional_nonneg _ _ _ _ _))
        _ = 2 * (Γ s * G s) := by ring
    have hW2 := hW2_le s hs
    dsimp only [N23]; linarith
  have hAzv_le : ∫ s in (0 : ℝ)..t, Azv s ≤ ∫ s in (0 : ℝ)..t, Γ s :=
    intervalIntegral.integral_mono_on ht0 (hAzv_cont.intervalIntegrable_of_Icc ht0)
      hΓ_int fun s _ ↦ highOrder_zv_integrand_le_lyapunov lam zTil ETil vTil s
  have hAE_le : ∫ s in (0 : ℝ)..t, AE s ≤
      (∫ s in (0 : ℝ)..t, Γ s) + ∫ s in (0 : ℝ)..t, torusVecL2Sq (vecTimeDeriv ETil s) := by
    rw [← intervalIntegral.integral_add hΓ_int hEt_int]
    refine intervalIntegral.integral_mono_on ht0 (hAE_cont.intervalIntegrable_of_Icc ht0)
      (hΓ_int.add hEt_int) fun s _ ↦ ?_
    have hE_hi := highOrder_E_integrand_le_lyapunov hlam2_le1 zTil ETil vTil s
    dsimp only [AE]; linarith
  have hW2_int_le : ∫ s in (0 : ℝ)..t, (W s) ^ 2 ≤ 4 * (∫ s in (0 : ℝ)..t, (Γ s) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht0
      ((hW_cont.pow 2).intervalIntegrable_of_Icc ht0) (hΓ2_int.const_mul 4) hW2_le
  have hN26a_le : ∫ s in (0 : ℝ)..t, N26a s ≤
      8 * (∫ s in (0 : ℝ)..t, Γ s * G s) + 8 * (∫ s in (0 : ℝ)..t, (Γ s) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hΓG_int.const_mul 8) (hΓ2_int.const_mul 8)]
    refine intervalIntegral.integral_mono_on ht0 (hN26a_cont.intervalIntegrable_of_Icc ht0)
      ((hΓG_int.const_mul 8).add (hΓ2_int.const_mul 8)) fun s hs ↦ ?_
    have hs_ti := hsub hs
    have hdz := dissipation_high_order_z_bound (lam := lam) (z := zTil) (E := ETil) (v := vTil)
      (hz_sm.timeDeriv.at_time hs_ti) (hΦ_sm.timeDeriv.at_time hs_ti) (hEt_grad s hs_ti)
    have hW := hW_le s hs
    have hW_nn := weightedNormSq_nonneg lam zTil ETil vTil s
    have hG_nn := dissipationFunctional_nonneg lam zTil ETil vTil s
    have hΓ_nn := lyapunovFunctional_nonneg lam zTil ETil vTil s
    have hmul : W s * (torusL2Sq (torusDiv (vecTimeDeriv ETil s)) + torusH2Sq (timeDeriv zTil s) +
        torusVecH1Sq (vecTimeDeriv ETil s) + torusVecH1Sq (torusGrad (timeDeriv zTil s))) ≤
        (2 * Γ s) * (4 * Γ s + 4 * G s) := by
      refine mul_le_mul hW (by linarith) ?_ (by positivity)
      exact add_nonneg (add_nonneg (add_nonneg (torusL2Sq_nonneg _) (torusH2Sq_nonneg _))
        (torusVecH1Sq_nonneg _)) (torusVecH1Sq_nonneg _)
    dsimp only [N26a, Γ, G]
    linarith [show (2 * Γ s) * (4 * Γ s + 4 * G s) = 8 * (Γ s * G s) + 8 * (Γ s) ^ 2 by ring]
  have hN26b_le : lam ^ 2 * (∫ s in (0 : ℝ)..t, N26b s) ≤
      10 * (∫ s in (0 : ℝ)..t, Γ s * G s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht0
      ((hN26b_cont.intervalIntegrable_of_Icc ht0).const_mul (lam ^ 2))
      (hΓG_int.const_mul 10) fun s hs ↦ ?_
    have hs_ti := hsub hs
    have hdE := dissipation_high_order_electric_bound (lam := lam) (z := zTil) (E := ETil)
      (v := vTil) (hΦ_sm.timeDeriv.at_time hs_ti) (hEt_grad s hs_ti)
    have hG_nn := dissipationFunctional_nonneg lam zTil ETil vTil s
    have hΓ_nn := lyapunovFunctional_nonneg lam zTil ETil vTil s
    have h2l_le : (2 * lam ^ 2 + 3) * G s ≤ 5 * G s :=
      mul_le_mul_of_nonneg_right (by linarith) hG_nn
    have hW := hW_le s hs
    have hinner : lam ^ 2 * (torusVecH2Sq (vecTimeDeriv ETil s) +
        torusH1Sq (torusDiv (vecTimeDeriv ETil s)) +
        torusVecL2Sq (torusGrad (torusDiv (vecTimeDeriv ETil s)))) ≤ 5 * G s :=
      hdE.trans h2l_le
    have hmul : lam ^ 2 * N26b s ≤ (2 * Γ s) * (5 * G s) := by
      dsimp only [N26b]
      rw [mul_left_comm (lam ^ 2) (W s)]
      exact mul_le_mul hW hinner (mul_nonneg (sq_nonneg _)
        (add_nonneg (add_nonneg (torusVecH2Sq_nonneg _) (torusH1Sq_nonneg _))
          (torusVecL2Sq_nonneg _))) (by positivity)
    linarith [show (2 * Γ s) * (5 * G s) = 10 * (Γ s * G s) by ring]
  have hw26K26_nn : 0 ≤ w26 * K26 := mul_nonneg hw26_nn hK26
  have hEt_sub : (w26 * K26) * (∫ s in (0 : ℝ)..t, torusVecL2Sq (vecTimeDeriv ETil s)) ≤
      (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, torusVecL2Sq (vecTimeDeriv ETil s)) :=
    mul_le_mul_of_nonneg_right hw26_K26 hEt_int_nn
  have hΓ_sum_split :
      (4 * K22 + 4 * K23 + 12 * (w26 * K26)) *
          ((∫ s in (0 : ℝ)..t, Γ s) + (∫ s in (0 : ℝ)..t, (Γ s) ^ 2)) =
        (4 * K22 + 4 * K23 + 12 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s + (Γ s) ^ 2) := by
    rw [intervalIntegral.integral_add hΓ_int hΓ2_int]
  have hΓ_int_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Γ s :=
    intervalIntegral.integral_nonneg ht0 fun _ _ ↦ lyapunovFunctional_nonneg _ _ _ _ _
  have hΓ_lin : (K22 + K23 + 2 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s) ≤
      (4 * K22 + 4 * K23 + 12 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s) :=
    mul_le_mul_of_nonneg_right (by linarith) hΓ_int_nn
  have b1 := mul_le_mul_of_nonneg_left hQ22_le hK22
  have b2 := mul_le_mul_of_nonneg_left hL23_le hK23
  have b3 := mul_le_mul_of_nonneg_left hN23_le hK23
  have b4 := mul_le_mul_of_nonneg_left hAzv_le hw26K26_nn
  have b5 := mul_le_mul_of_nonneg_left hAE_le hw26K26_nn
  have b6 := mul_le_mul_of_nonneg_left hW2_int_le hw26K26_nn
  have b7 := mul_le_mul_of_nonneg_left hN26a_le hw26K26_nn
  have b8 := mul_le_mul_of_nonneg_left hN26b_le hw26K26_nn
  have hassoc : w26 * K26 * lam ^ 2 * (∫ s in (0 : ℝ)..t, N26b s) =
      (w26 * K26) * (lam ^ 2 * (∫ s in (0 : ℝ)..t, N26b s)) := by ring
  rw [hassoc]
  linarith [hH22_nn, hEt_le_D23, hcG_le, hEt_sub, hΓ_sum_split, hΓ_lin, b1, b2, b3, b4, b5, b6, b7,
    b8]

private lemma entropy_production_pt_step
    {w24 w25 w26 cL K24 K25 Γ
      z2 v2 lE2 zt2 vt2 lEt2 gz gv E2 ldivE lapz lapv divE lgdivE gzt ldivEt gvt : ℝ}
    (hw24 : 0 ≤ w24) (hw24_K24 : w24 * K24 = 1 / 4)
    (hw25_K25_1 : w25 * K25 ≤ 1 / 4)
    (hw25_K25_2 : w25 * K25 ≤ w24 / 2)
    (hw25_K25_3 : w25 * K25 ≤ w26 / 2)
    (hz2 : 0 ≤ z2) (hv2 : 0 ≤ v2) (hlE2 : 0 ≤ lE2)
    (hgz : 0 ≤ gz) (hgv : 0 ≤ gv) (hldivE : 0 ≤ ldivE)
    (hgzt : 0 ≤ gzt) (hldivEt : 0 ≤ ldivEt) (hgvt : 0 ≤ gvt)
    (hE2 : 0 ≤ E2)
    (hlyap : cL * Γ ≤
      (1 / 2 : ℝ) * (z2 + v2 + lE2) +
      (3 / 4 : ℝ) * (zt2 + vt2 + lEt2) +
      (w24 / 2) * (gz + gv + E2 + ldivE) +
      w25 * (lapz + lapv + divE + lgdivE) +
      (w26 / 2) * (gzt + ldivEt + gvt)) :
    cL * Γ ≤
      (z2 + v2 + lE2) + (zt2 + vt2 + lEt2) +
      w24 * (gz + gv + E2 + ldivE) +
      w25 * (lapz + lapv + divE + lgdivE) +
      w26 * (gzt + ldivEt + gvt) -
      (w24 * (K24 * (z2 + zt2 + v2 + vt2) + K24 * lEt2) +
        w25 * (K25 * (z2 + gz + gzt + v2 + gv + gvt + E2) + K25 * ldivEt)) := by
  have c1 : (w25 * K25) * (z2 + v2) ≤ (1 / 4 : ℝ) * (z2 + v2) :=
    mul_le_mul_of_nonneg_right hw25_K25_1 (add_nonneg hz2 hv2)
  have c2 : (w25 * K25) * (gz + gv + E2) ≤ (w24 / 2) * (gz + gv + E2) :=
    mul_le_mul_of_nonneg_right hw25_K25_2 (add_nonneg (add_nonneg hgz hgv) hE2)
  have c3 : (w25 * K25) * (gzt + ldivEt + gvt) ≤ (w26 / 2) * (gzt + ldivEt + gvt) :=
    mul_le_mul_of_nonneg_right hw25_K25_3 (add_nonneg (add_nonneg hgzt hldivEt) hgvt)
  have hldiv : (w24 / 2) * ldivE ≤ w24 * ldivE :=
    mul_le_mul_of_nonneg_right (by linarith) hldivE
  have h24_eq : w24 * (K24 * (z2 + zt2 + v2 + vt2) + K24 * lEt2) =
      (1 / 4 : ℝ) * (z2 + v2) + (1 / 4 : ℝ) * (zt2 + vt2 + lEt2) := by
    calc w24 * (K24 * (z2 + zt2 + v2 + vt2) + K24 * lEt2)
        = (w24 * K24) * (z2 + v2) + (w24 * K24) * (zt2 + vt2 + lEt2) := by ring
      _ = (1 / 4 : ℝ) * (z2 + v2) + (1 / 4 : ℝ) * (zt2 + vt2 + lEt2) := by rw [hw24_K24]
  have h25_eq : w25 * (K25 * (z2 + gz + gzt + v2 + gv + gvt + E2) + K25 * ldivEt) =
      (w25 * K25) * (z2 + v2) + (w25 * K25) * (gz + gv + E2) +
      (w25 * K25) * (gzt + ldivEt + gvt) := by ring
  have hsplit :
      (1 / 2 : ℝ) * (z2 + v2 + lE2) + (3 / 4 : ℝ) * (zt2 + vt2 + lEt2) +
        (w24 / 2) * (gz + gv + E2 + ldivE) +
        w25 * (lapz + lapv + divE + lgdivE) +
        (w26 / 2) * (gzt + ldivEt + gvt) =
      ((1 / 2 : ℝ) * (z2 + v2) + (1 / 2 : ℝ) * lE2) +
        (3 / 4 : ℝ) * (zt2 + vt2 + lEt2) +
        ((w24 / 2) * (gz + gv + E2) + (w24 / 2) * ldivE) +
        w25 * (lapz + lapv + divE + lgdivE) +
        (w26 / 2) * (gzt + ldivEt + gvt) := by ring
  linarith [hlyap, c1, c2, c3, hldiv, h24_eq, h25_eq, hsplit, hlE2]

private lemma entropy_production_combine_step
    {cL cG Kraw Γ intG Γbar0 Wt2 lam4 intΓG intΓs
      w24 w25 w26 K22 K23 K24 K25 K26
      L22 L23 L24 L25 L26 R24 R25 B22_0 B23_0 B26_0
      intH22 intD23 intD26 intQ22 intL23 intN23 intAzv intAE intW2 intN26a l2N26b : ℝ}
    (hcL_pos : 0 < cL) (hw24_nn : 0 ≤ w24) (hw25_nn : 0 ≤ w25) (hw26_nn : 0 ≤ w26)
    (he22 : L22 + intH22 ≤ K22 * B22_0 + K22 * intQ22 + K22 * lam4)
    (he23 : L23 + intD23 ≤ K23 * B23_0 + K23 * intL23 + K23 * intN23 + K23 * lam4)
    (he24 : L24 ≤ R24 + K24 * Wt2 + K24 * lam4)
    (he25 : L25 ≤ R25 + K25 * Wt2 + K25 * lam4)
    (he26 : L26 + intD26 ≤ K26 * B26_0 + K26 * intAzv + K26 * intAE + K26 * intW2 +
      K26 * intN26a + K26 * l2N26b + K26 * lam4)
    (hint :
      cG * intG - intH22 - intD23 - w26 * intD26 +
        K22 * intQ22 + K23 * intL23 + K23 * intN23 +
        w26 * K26 * intAzv + w26 * K26 * intAE + w26 * K26 * intW2 +
        w26 * K26 * intN26a + w26 * K26 * l2N26b ≤
      (2 * K23 + 18 * (w26 * K26)) * intΓG + (4 * K22 + 4 * K23 + 12 * (w26 * K26)) * intΓs)
    (hpt : cL * Γ ≤ L22 + L23 + w24 * L24 + w25 * L25 + w26 * L26 - (w24 * R24 + w25 * R25))
    (hinit : K22 * B22_0 + K23 * B23_0 + w26 * K26 * B26_0 ≤ Kraw * Γbar0)
    (hW_t : (w24 * K24 + w25 * K25) * Wt2 ≤ Kraw * Γ ^ 2)
    (hlam4 : (K22 + K23 + w24 * K24 + w25 * K25 + w26 * K26) * lam4 ≤ Kraw * lam4)
    (hΓG : (2 * K23 + 18 * (w26 * K26)) * intΓG ≤ Kraw * intΓG)
    (hΓs : (4 * K22 + 4 * K23 + 12 * (w26 * K26)) * intΓs ≤ Kraw * intΓs) :
    Γ + (cG / cL) * intG ≤
      (Kraw / cL) * Γbar0 + (Kraw / cL) * Γ ^ 2 + (Kraw / cL) * lam4 +
        (Kraw / cL) * intΓG + (Kraw / cL) * intΓs := by
  have he24w := mul_le_mul_of_nonneg_left he24 hw24_nn
  have he25w := mul_le_mul_of_nonneg_left he25 hw25_nn
  have he26w := mul_le_mul_of_nonneg_left he26 hw26_nn
  have hraw : cL * Γ + cG * intG ≤
      Kraw * Γbar0 + Kraw * Γ ^ 2 + Kraw * lam4 + Kraw * intΓG + Kraw * intΓs := by
    linarith [he22, he23, he24w, he25w, he26w, hint, hpt, hinit, hW_t, hlam4, hΓG, hΓs]
  have hdiv := (div_le_div_iff_of_pos_right hcL_pos).2 hraw
  have hcL_ne : cL ≠ 0 := hcL_pos.ne'
  have hlhs : (cL * Γ + cG * intG) / cL = Γ + (cG / cL) * intG := by field_simp
  have hrhs : (Kraw * Γbar0 + Kraw * Γ ^ 2 + Kraw * lam4 + Kraw * intΓG + Kraw * intΓs) / cL =
      (Kraw / cL) * Γbar0 + (Kraw / cL) * Γ ^ 2 + (Kraw / cL) * lam4 +
        (Kraw / cL) * intΓG + (Kraw / cL) * intΓs := by ring
  rwa [hlhs, hrhs] at hdiv

private lemma init_comp_le_initReducedFunctional (lam : ℝ)
    (zTil : ℝ → UnitAddTorus (Fin 3) → ℝ) (ETil vTil : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    (torusL2Sq (zTil 0) + torusVecL2Sq (vTil 0) + lam ^ 2 * torusVecL2Sq (ETil 0) ≤
      initReducedFunctional lam zTil ETil vTil) ∧
    (torusL2Sq (timeDeriv zTil 0) + torusVecL2Sq (vecTimeDeriv vTil 0) +
      lam ^ 2 * torusVecL2Sq (vecTimeDeriv ETil 0) ≤
      initReducedFunctional lam zTil ETil vTil) ∧
    (torusVecL2Sq (torusGrad (timeDeriv zTil 0)) +
      lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil 0)) +
      (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k))) ≤
      initReducedFunctional lam zTil ETil vTil) := by
  rw [initReducedFunctional_def]
  have a1 := torusL2Sq_nonneg (zTil 0)
  have a2 := torusVecL2Sq_nonneg (vTil 0)
  have a3 := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (ETil 0))
  have a4 := torusL2Sq_nonneg (timeDeriv zTil 0)
  have a5 := torusVecL2Sq_nonneg (vecTimeDeriv vTil 0)
  have a6 := mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (vecTimeDeriv ETil 0))
  have a7 := torusVecL2Sq_nonneg (torusGrad (timeDeriv zTil 0))
  have a8 := mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil 0)))
  have a9 : 0 ≤ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k)) :=
    Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Relative entropy-production integral inequality (eqs. (3.8), (1.18) of
`arXiv:0905.2893v1`) for `(Γ^λ, G^λ, \bar{Γ}^λ(0))` on `[0, T]` with `λ`-independent positive
constants `c₀, K > 0` and `0 < lam₀ ≤ 1`. -/
theorem entropy_production_inequality
    {μ κ₀ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    (hκ₀ : ∀ s ∈ timeInterval T₀, ∀ x, κ₀ ≤ n s x + p s x)
    (hκ₀_pos : 0 < κ₀)
    {T : ℝ} (hT0 : 0 ≤ T) (hT_lim : (T : WithTop ℝ) < T₀) :
    ∃ c₀ > 0, ∃ K > 0, ∃ lam₀ > 0, lam₀ ≤ 1 ∧
      ∀ {lam : ℝ}, 0 < lam → lam ≤ lam₀ →
        ∀ {TStar : WithTop ℝ}
          {nLam pLam ΦLam pressLam : ℝ → UnitAddTorus (Fin 3) → ℝ}
          {ELam vLam : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ},
          IsElectroDiffusionSolution lam μ D TStar nLam pLam ΦLam pressLam ELam vLam →
          (T : WithTop ℝ) < TStar →
          ∀ t ∈ Set.Icc 0 T,
            lyapunovFunctional lam (errTotalDensity nLam pLam n p)
                (errVec ELam E) (errVec vLam v) t +
              c₀ * (∫ s in (0 : ℝ)..t,
                dissipationFunctional lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s) ≤
            K * initReducedFunctional lam (errTotalDensity nLam pLam n p)
                (errVec ELam E) (errVec vLam v) +
              K * (lyapunovFunctional lam (errTotalDensity nLam pLam n p)
                (errVec ELam E) (errVec vLam v) t) ^ 2 +
              K * lam ^ 4 +
              K * (∫ s in (0 : ℝ)..t,
                lyapunovFunctional lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s *
                dissipationFunctional lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s) +
              K * (∫ s in (0 : ℝ)..t,
                (lyapunovFunctional lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s +
                (lyapunovFunctional lam (errTotalDensity nLam pLam n p)
                  (errVec ELam E) (errVec vLam v) s) ^ 2)) := by
  obtain ⟨K22, hK22, lam22, hlam22, h22⟩ := lemma_2_2_low_order_l2 hLim hκ₀ hκ₀_pos
  obtain ⟨K23, hK23, lam23, hlam23, h23⟩ :=
    lemma_2_3_low_order_timeDeriv hLim hκ₀ hκ₀_pos hT_lim
  obtain ⟨K24, hK24, lam24, hlam24, h24⟩ := lemma_2_4_low_order_h1 hLim hκ₀ hκ₀_pos
  obtain ⟨K25, hK25, lam25, hlam25, h25⟩ :=
    lemma_2_5_high_order_spatial hLim hκ₀ hκ₀_pos hT0 hT_lim
  obtain ⟨K26, hK26, lam26, hlam26, hlam26_le1, h26⟩ :=
    lemma_2_6_high_order_time_sharp hLim hκ₀ hκ₀_pos hT0 hT_lim
  let w24 : ℝ := 1 / (4 * K24)
  let w26 : ℝ := min 1 (1 / (2 * K26))
  let w25 : ℝ := min (1 / (4 * K25)) (min (w24 / (2 * K25)) (w26 / (2 * K25)))
  let cL : ℝ := min (1 / 2) (min (w24 / 2) (min (w26 / 2) w25))
  let cG : ℝ := min (1 / 2) w26
  let lam₀ : ℝ := min lam22 (min lam23 (min lam24 (min lam25 lam26)))
  have hw24_pos : 0 < w24 := by positivity
  have hw26_pos : 0 < w26 := lt_min zero_lt_one (by positivity)
  have hw25_pos : 0 < w25 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcL_pos : 0 < cL :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) hw25_pos))
  have hcG_pos : 0 < cG := lt_min (by norm_num) hw26_pos
  have hlam₀_pos : 0 < lam₀ :=
    lt_min hlam22 (lt_min hlam23 (lt_min hlam24 (lt_min hlam25 hlam26)))
  have hlam₀_le1 : lam₀ ≤ 1 :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))).trans hlam26_le1
  let Kraw : ℝ := 4 * K22 + 4 * K23 + 4 * (w24 * K24 + w25 * K25) + 30 * (w26 * K26)
  have hKraw_pos : 0 < Kraw := by positivity
  refine ⟨cG / cL, div_pos hcG_pos hcL_pos, Kraw / cL, div_pos hKraw_pos hcL_pos,
    lam₀, hlam₀_pos, hlam₀_le1, ?_⟩
  intro lam hlam hlam_le TStar nLam pLam ΦLam pressLam ELam vLam hSol hTStar t ht
  have hT_min : (T : WithTop ℝ) < min T₀ TStar := lt_min hT_lim hTStar
  have ht_lt : (t : WithTop ℝ) < min T₀ TStar := lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hT_min
  have ht_ti : t ∈ timeInterval (min T₀ TStar) := Icc_subset_timeInterval hT_min ht
  have hlam22_le : lam ≤ lam22 := hlam_le.trans (min_le_left _ _)
  have hlam23_le : lam ≤ lam23 := hlam_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlam24_le : lam ≤ lam24 :=
    hlam_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlam25_le : lam ≤ lam25 :=
    hlam_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hlam26_le : lam ≤ lam26 :=
    hlam_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hlam_le1 : lam ≤ 1 := hlam_le.trans hlam₀_le1
  have hlam2_le1 : lam ^ 2 ≤ 1 := by nlinarith [hlam.le, hlam_le1]
  have e22 := h22 hSol hlam22_le hT_min t ht
  have e23 := h23 hSol hlam23_le hTStar t ht
  have e24 := h24 hSol hlam24_le hT_min t ht
  have e25 := h25 hlam hlam25_le hSol hT_min t ht
  have e26 := h26 hlam hlam26_le hSol hT_min t ht
  rw [mul_assoc K24 (lam ^ 2)] at e24
  rw [mul_assoc K25 (lam ^ 2)] at e25
  rw [mul_assoc K26 (lam ^ 2)] at e26
  have hw24_K24 : w24 * K24 = 1 / 4 := by dsimp only [w24]; field_simp
  have hw26_K26 : w26 * K26 ≤ 1 / 2 := by
    have h1 : w26 ≤ 1 / (2 * K26) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hK26.le
    rwa [show (1 / (2 * K26)) * K26 = 1 / 2 by field_simp] at h2
  have hw25_K25_1 : w25 * K25 ≤ 1 / 4 := by
    have h1 : w25 ≤ 1 / (4 * K25) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hK25.le
    rwa [show (1 / (4 * K25)) * K25 = 1 / 4 by field_simp] at h2
  have hw25_K25_2 : w25 * K25 ≤ w24 / 2 := by
    have h1 : w25 ≤ w24 / (2 * K25) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hK25.le
    rwa [show (w24 / (2 * K25)) * K25 = w24 / 2 by field_simp] at h2
  have hw25_K25_3 : w25 * K25 ≤ w26 / 2 := by
    have h1 : w25 ≤ w26 / (2 * K25) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hK25.le
    rwa [show (w26 / (2 * K25)) * K25 = w26 / 2 by field_simp] at h2
  have hw24K24_nn : 0 ≤ w24 * K24 := mul_nonneg hw24_pos.le hK24.le
  have hw25K25_nn : 0 ≤ w25 * K25 := mul_nonneg hw25_pos.le hK25.le
  have hw26K26_nn : 0 ≤ w26 * K26 := mul_nonneg hw26_pos.le hK26.le
  let zTil := errTotalDensity nLam pLam n p
  let ETil := errVec ELam E
  let vTil := errVec vLam v
  let Γ := lyapunovFunctional lam zTil ETil vTil
  let G := dissipationFunctional lam zTil ETil vTil
  let W := weightedNormSq lam zTil ETil vTil
  let Γbar0 := initReducedFunctional lam zTil ETil vTil
  have hz_sm := isSmoothOnTimeTorus_errTotalDensity hSol.smooth_nLam hSol.smooth_pLam
    hLim.smooth_n hLim.smooth_p
  have hE_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_ELam hLim.smooth_E
  have hv_sm := isSmoothVecOnTimeTorus_errVec hSol.smooth_vLam hLim.smooth_v
  have hΦ_sm := isSmoothOnTimeTorus_errScalar hSol.smooth_ΦLam hLim.smooth_Φ
  have hint := entropy_production_combine_integrals (min_le_left _ _) (min_le_right _ _)
    hw26_K26 hw26_pos.le hK22.le hK23.le hK26.le hlam2_le1 ht.1 ht_lt hz_sm hE_sm hv_sm hΦ_sm
    (fun _ hs ↦ errElectric_eq_neg_grad_errPot hSol hLim hs)
    (fun _ hs ↦ errElectric_timeDeriv_eq_neg_grad hSol hLim hs)
  dsimp only at hint
  rw [mul_assoc (w26 * K26) (lam ^ 2)] at hint
  have hlyap_comp := lyapunov_from_components_le (lam := lam) (c := cL) (w24 := w24)
    (w25 := w25) (w26 := w26)
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    zTil ETil vTil t
  have hWt_le : W t ≤ 2 * Γ t := by
    have heq := lyapunov_equiv_weightedNormSq (lam := lam)
      (hz_sm.at_time ht_ti) (hv_sm.at_time ht_ti)
      (hΦ_sm.at_time ht_ti) (hΦ_sm.timeDeriv.at_time ht_ti)
      (errElectric_eq_neg_grad_errPot hSol hLim ht_ti)
      (errElectric_timeDeriv_eq_neg_grad hSol hLim ht_ti)
    clear e22 e23 e24 e25 e26 hint hlyap_comp
    linarith [heq.1]
  have hWt2_le : (W t) ^ 2 ≤ 4 * (Γ t) ^ 2 := by
    have hnn : 0 ≤ W t := weightedNormSq_nonneg lam zTil ETil vTil t
    have hΓnn : 0 ≤ 2 * Γ t :=
      mul_nonneg zero_le_two (lyapunovFunctional_nonneg lam zTil ETil vTil t)
    calc (W t) ^ 2 = W t * W t := sq _
      _ ≤ (2 * Γ t) * (2 * Γ t) := mul_le_mul hWt_le hWt_le hnn hΓnn
      _ = 4 * (Γ t) ^ 2 := by ring
  obtain ⟨hL22_0_le, hL23_0_le, hL26_0_le⟩ :=
    init_comp_le_initReducedFunctional lam zTil ETil vTil
  have hinit_bd : K22 * (torusL2Sq (zTil 0) + torusVecL2Sq (vTil 0) +
        lam ^ 2 * torusVecL2Sq (ETil 0)) +
      K23 * (torusL2Sq (timeDeriv zTil 0) + torusVecL2Sq (vecTimeDeriv vTil 0) +
        lam ^ 2 * torusVecL2Sq (vecTimeDeriv ETil 0)) +
      w26 * K26 * (torusVecL2Sq (torusGrad (timeDeriv zTil 0)) +
        lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv ETil 0)) +
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ vecTimeDeriv vTil 0 x k)))) ≤
      Kraw * Γbar0 := by
    have hΓ0_nn := initReducedFunctional_nonneg lam zTil ETil vTil
    have b1 := mul_le_mul_of_nonneg_left hL22_0_le hK22.le
    have b2 := mul_le_mul_of_nonneg_left hL23_0_le hK23.le
    have b3 := mul_le_mul_of_nonneg_left hL26_0_le hw26K26_nn
    have hk_le : K22 + K23 + w26 * K26 ≤ Kraw := by
      clear e22 e23 e24 e25 e26 hint hlyap_comp hL22_0_le hL23_0_le hL26_0_le
      dsimp only [Kraw]
      linarith [hK22.le, hK23.le, hw24K24_nn, hw25K25_nn, hw26K26_nn]
    have b4 := mul_le_mul_of_nonneg_right hk_le hΓ0_nn
    clear e22 e23 e24 e25 e26 hint hlyap_comp hL22_0_le hL23_0_le hL26_0_le
    linarith [b1, b2, b3, b4]
  have hpt_bd := entropy_production_pt_step hw24_pos.le hw24_K24 hw25_K25_1 hw25_K25_2 hw25_K25_3
    (torusL2Sq_nonneg (zTil t)) (torusVecL2Sq_nonneg (vTil t))
    (mul_nonneg (sq_nonneg lam) (torusVecL2Sq_nonneg (ETil t)))
    (torusVecL2Sq_nonneg (torusGrad (zTil t)))
    (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
    (mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (ETil t))))
    (torusVecL2Sq_nonneg (torusGrad (timeDeriv zTil t)))
    (mul_nonneg (sq_nonneg lam) (torusL2Sq_nonneg (torusDiv (vecTimeDeriv ETil t))))
    (Finset.sum_nonneg fun _ _ ↦ torusVecL2Sq_nonneg _)
    (torusVecL2Sq_nonneg (ETil t)) hlyap_comp
  have hW_t_bd : (w24 * K24 + w25 * K25) * (W t) ^ 2 ≤ Kraw * (Γ t) ^ 2 := by
    have h0 := mul_le_mul_of_nonneg_left hWt2_le (add_nonneg hw24K24_nn hw25K25_nn)
    have hcoeff : 4 * (w24 * K24 + w25 * K25) ≤ Kraw := by
      clear e22 e23 e24 e25 e26 hint hlyap_comp hpt_bd hinit_bd
      dsimp only [Kraw]
      linarith [hK22.le, hK23.le, hw24K24_nn, hw25K25_nn, hw26K26_nn]
    have h1 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (Γ t))
    rw [show (w24 * K24 + w25 * K25) * (4 * (Γ t) ^ 2) =
        4 * (w24 * K24 + w25 * K25) * (Γ t) ^ 2 by ring] at h0
    exact h0.trans h1
  have hlam4_bd : (K22 + K23 + w24 * K24 + w25 * K25 + w26 * K26) * lam ^ 4 ≤ Kraw * lam ^ 4 := by
    have hcoeff : K22 + K23 + w24 * K24 + w25 * K25 + w26 * K26 ≤ Kraw := by
      clear e22 e23 e24 e25 e26 hint hlyap_comp hpt_bd hinit_bd
      dsimp only [Kraw]
      linarith [hK22.le, hK23.le, hw24K24_nn, hw25K25_nn, hw26K26_nn]
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hlam.le 4)
  have hΓG_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Γ s * G s :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      mul_nonneg (lyapunovFunctional_nonneg _ _ _ _ _) (dissipationFunctional_nonneg _ _ _ _ _)
  have hΓs_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Γ s + (Γ s) ^ 2 :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      add_nonneg (lyapunovFunctional_nonneg _ _ _ _ _) (sq_nonneg _)
  have hΓG_bd : (2 * K23 + 18 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s * G s) ≤
      Kraw * (∫ s in (0 : ℝ)..t, Γ s * G s) := by
    have hcoeff : 2 * K23 + 18 * (w26 * K26) ≤ Kraw := by
      clear e22 e23 e24 e25 e26 hint hlyap_comp hpt_bd hinit_bd
      dsimp only [Kraw]
      linarith [hK22.le, hK23.le, hw24K24_nn, hw25K25_nn, hw26K26_nn]
    exact mul_le_mul_of_nonneg_right hcoeff hΓG_nn
  have hΓs_bd : (4 * K22 + 4 * K23 + 12 * (w26 * K26)) * (∫ s in (0 : ℝ)..t, Γ s + (Γ s) ^ 2) ≤
      Kraw * (∫ s in (0 : ℝ)..t, Γ s + (Γ s) ^ 2) := by
    have hcoeff : 4 * K22 + 4 * K23 + 12 * (w26 * K26) ≤ Kraw := by
      clear e22 e23 e24 e25 e26 hint hlyap_comp hpt_bd hinit_bd
      dsimp only [Kraw]
      linarith [hK22.le, hK23.le, hw24K24_nn, hw25K25_nn, hw26K26_nn]
    exact mul_le_mul_of_nonneg_right hcoeff hΓs_nn
  exact entropy_production_combine_step hcL_pos hw24_pos.le hw25_pos.le hw26_pos.le
    e22 e23 e24 e25 e26 hint hpt_bd hinit_bd hW_t_bd hlam4_bd hΓG_bd hΓs_bd

end EntropyProductionInequality

end Papers.arxiv_0905_2893
