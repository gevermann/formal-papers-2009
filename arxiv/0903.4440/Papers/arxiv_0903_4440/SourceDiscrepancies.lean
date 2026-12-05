module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Leznov, "To the question of the
   integration of Plebansky Equation", arXiv:0903.4440 (v1), https://arxiv.org/abs/0903.4440.
   Original paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_4440.Calculus
public import Papers.arxiv_0903_4440.SymmetrySystem
public import Papers.arxiv_0903_4440.SimilarityReduction
public import Papers.arxiv_0903_4440.DiscreteTransformation
public import Papers.arxiv_0903_4440.ParticularBarIndep6A
public import Papers.arxiv_0903_4440.ParticularBUITMA3
public import Papers.arxiv_0903_4440.ParticularSolutions6B
public import Papers.arxiv_0903_4440.JointWitnesses

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Disproofs of Compiled Source Discrepancies for `arXiv:0903.4440v1`

Provides formal disproofs of all eleven compiled sign, index, and branch discrepancies in
`main.tex` (`v1`, lines 1--518), each proven under all standing
and local assumptions of the corresponding paper passage:
1. `disproof_static_hodograph_120_121` (`main.tex` ll. 120--121)
2. `disproof_pos_theta_choice_159_164` (`main.tex` ll. 159, 164)
3. `disproof_wronskian_sign_185_187` (`main.tex` ll. 185, 187--188)
4. `disproof_hj_sign_196` (`main.tex` l. 196)
5. `disproof_barReduced_sign_290_348` (`main.tex` ll. 290, 348)
6. `disproof_barAnsatz_sign_362_368` (`main.tex` ll. 362, 368)
7. `disproof_buit_theta_sign_390` (`main.tex` l. 390)
8. `disproof_ma3_pos_branch_397_402` (`main.tex` ll. 397, 402)
9. `disproof_rational_ansatz_420_424_428_431` (`main.tex` ll. 420, 424, 428, 431)
10. `disproof_sepTransport_451_453` (`main.tex` ll. 451, 453)
11. `disproof_discrete_fsai_471` (`main.tex` l. 471, Eq. (25))

## Source correspondence

Corresponds to the compiled source discrepancies of `main.tex`
(`v1`, lines 103--476).
-/

public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Private calculus helpers -/

private lemma cd_proj {n : ℕ} {m : ℕ∞ω} (i : Fin n) : ContDiff ℝ m (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma da_proj {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u i) x := differentiableAt_pi.mp differentiableAt_id i

private lemma da_div_c {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun u ↦ f u / c) x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private lemma pderiv_div_c {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin n) : pderiv i (fun y ↦ f y / c) x = pderiv i f x / c :=
  by simp only [div_eq_mul_inv]; exact pderiv_mul_const c⁻¹ hf i

private lemma da_rpow_c {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (p : ℝ)
    (hf : DifferentiableAt ℝ f x) (hx : 0 < f x) : DifferentiableAt ℝ (fun y ↦ f y ^ p) x := by
  simpa only [Function.comp_def] using
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).comp_hasFDerivAt x
      hf.hasFDerivAt).differentiableAt

private lemma cd_rpow_c {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)} (p : ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hpos : ∀ x ∈ U, 0 < f x) :
    ContDiffOn ℝ ∞ (fun y ↦ f y ^ p) U := fun x hx ↦ by
  simpa only [Function.comp_def, id_eq] using
    ((Real.contDiffAt_rpow_of_ne (f x, p) (hpos x hx).ne' (n := ∞)).fun_comp (f x)
      (contDiffAt_id.prodMk contDiffAt_const)).comp_contDiffWithinAt x (hf x hx)

private lemma pderiv_upd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {i : Fin n} {v : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hv : HasDerivAt (fun t ↦ f (Function.update x i t)) v (x i)) : pderiv i f x = v := by
  have hpi : HasFDerivAt (fun t ↦ Function.update x i t) (ContinuousLinearMap.pi fun j ↦
      if j = i then ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) else 0) (x i) :=
    hasFDerivAt_pi.mpr fun j ↦ by
      obtain rfl | hj := eq_or_ne j i
      · simpa only [Function.update_apply, ↓reduceIte] using (hasDerivAt_id' (x j)).hasFDerivAt
      · simpa only [Function.update_apply, hj, ↓reduceIte] using hasFDerivAt_const (x j) (x i)
  have hu : HasDerivAt (fun t ↦ Function.update x i t) (Pi.single i (1 : ℝ)) (x i) :=
    hpi.hasDerivAt.congr_deriv (by ext j; simp [Pi.single_apply]; split_ifs <;> simp)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  refine HasDerivAt.unique ?_ hv
  simpa [pderiv_apply, Function.comp_def] using hf'.comp_hasDerivAt (x i) hu

private lemma cd_simLogD : ContDiffOn ℝ ∞ simLogD simDomain := by
  rw [show simLogD = fun x : Fin 4 → ℝ ↦ Real.log (x 1 / x 0) from funext simLogD_def]
  have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := simDomain)
  exact ((hp 1).div (hp 0) fun _ hx ↦ hx.1.ne').log fun _ hx ↦ (div_pos hx.2 hx.1).ne'

private lemma cd_expProd : ContDiffOn ℝ 2 (fun q : Fin 2 → ℝ ↦ q 0 * Real.exp (q 1)) Set.univ :=
  ((cd_proj (n := 2) (m := 2) 0).mul
    (Real.contDiff_exp.comp (cd_proj (n := 2) (m := 2) 1))).contDiffOn

private lemma pderiv_expProd (q : Fin 2 → ℝ) :
    pderiv 0 (fun u : Fin 2 → ℝ ↦ u 0 * Real.exp (u 1)) q = Real.exp (q 1) ∧
      pderiv 1 (fun u : Fin 2 → ℝ ↦ u 0 * Real.exp (u 1)) q = q 0 * Real.exp (q 1) :=
  ⟨by rw [pderiv_mul (da_proj q 0) (da_proj q 1).exp 0]; simp [pderiv_exp (da_proj q 1)],
    by rw [pderiv_mul (da_proj q 0) (da_proj q 1).exp 1]; simp [pderiv_exp (da_proj q 1)]⟩

private lemma pderiv_prod2 (q : Fin 2 → ℝ) :
    pderiv 0 (fun u : Fin 2 → ℝ ↦ u 0 * u 1) q = q 1 ∧
      pderiv 1 (fun u : Fin 2 → ℝ ↦ u 0 * u 1) q = q 0 :=
  ⟨by rw [pderiv_mul (da_proj q 0) (da_proj q 1) 0]; simp,
    by rw [pderiv_mul (da_proj q 0) (da_proj q 1) 1]; simp⟩

private lemma pderiv_X_shear (q : Fin 3 → ℝ) :
    pderiv 0 X_shear q = q 1 + q 2 ^ 2 ∧ pderiv 1 X_shear q = q 0 + 2 * (q 1 + q 2 ^ 2) ∧
      pderiv 2 X_shear q = 2 * q 2 * (q 0 + 2 * (q 1 + q 2 ^ 2)) - 1 := by
  have hd := contDiff_X_shear.differentiable (by simp) q
  refine ⟨pderiv_upd hd ?_, pderiv_upd hd ?_, pderiv_upd hd ?_⟩
  · simpa [Function.update_apply] using ((((hasDerivAt_id' (q 0)).mul_const
      (q 1 + q 2 ^ 2)).sub_const (q 2)).add_const ((q 1 + q 2 ^ 2) ^ 2)).congr_deriv (by ring)
  · have hS := (hasDerivAt_id' (q 1)).add_const (q 2 ^ 2)
    simpa [Function.update_apply] using
      (((hS.const_mul (q 0)).sub_const (q 2)).fun_add (hS.fun_pow 2)).congr_deriv (by ring)
  · have hS := (hasDerivAt_pow 2 (q 2)).const_add (q 1)
    simpa [Function.update_apply] using (((hS.const_mul (q 0)).fun_sub
      (hasDerivAt_id' (q 2))).fun_add (hS.fun_pow 2)).congr_deriv (by ring)

/-! ### Formal Disproofs of Compiled Source Discrepancies (`main.tex`, lines 103--476) -/

/-- Discrepancy 1 (`main.tex` ll. 120--121): for `(staticSolEx, staticThetaEx, staticThetaTildeEx)`
satisfying `IsStaticPlebanskiSolOn` and `IsStaticSymRecursionOn` globally, both literal hodograph
displays at `u = 0` fail (`1 ≠ -1` and `1 ≠ 0`). -/
theorem disproof_static_hodograph_120_121 :
    let u : Fin 3 → ℝ := 0
    let p := hodographPt staticSolEx u
    IsStaticPlebanskiSolOn staticSolEx Set.univ ∧
      IsStaticSymRecursionOn staticSolEx
        (fun y ↦ staticThetaEx (hodographPt staticSolEx y))
        (fun y ↦ staticThetaTildeEx (hodographPt staticSolEx y)) Set.univ ∧
      pderiv 0 staticThetaEx p * pderiv 0 (pderiv 2 staticSolEx) u + pderiv 2 staticThetaEx p ≠
        pderiv 0 staticThetaTildeEx p - pderiv 0 (pderiv 2 staticSolEx) u * staticThetaTildeEx p ∧
      pderiv 0 staticThetaEx p * pderiv 0 (pderiv 0 staticSolEx) u ≠
        -pderiv 0 (pderiv 0 staticSolEx) u * pderiv 1 staticThetaTildeEx p := by
  intro u p
  have hs0 : pderiv 0 staticSolEx u = 0 := pderiv_upd (contDiff_staticSolEx.differentiable
    (by simp) u) (by simpa [Function.update_apply, u] using (((((hasDerivAt_pow 2 (u 0)).div_const
      2).fun_add ((hasDerivAt_id' (u 0)).mul_const (u 2))).add_const (u 1 * u 2)).add_const
      (u 2 ^ 2 / 2)).congr_deriv (by simp [u]))
  have hTeq : staticThetaEx = fun q : Fin 3 → ℝ ↦ q 0 + q 1 := funext staticThetaEx_apply
  have hTteq : staticThetaTildeEx = fun q : Fin 3 → ℝ ↦ q 2 - q 0 :=
    funext staticThetaTildeEx_apply
  have hT0 : pderiv 0 staticThetaEx p = 1 := by
    rw [hTeq, pderiv_add (da_proj p 0) (da_proj p 1) 0]; simp
  have hT2 : pderiv 2 staticThetaEx p = 0 := by
    rw [hTeq, pderiv_add (da_proj p 0) (da_proj p 1) 2]; simp
  have hTt0 : pderiv 0 staticThetaTildeEx p = -1 := by
    rw [hTteq, pderiv_sub (da_proj p 2) (da_proj p 0) 0]; simp
  have hTt1 : pderiv 1 staticThetaTildeEx p = 0 := by
    rw [hTteq, pderiv_sub (da_proj p 2) (da_proj p 0) 1]; simp
  refine ⟨isStaticPlebanskiSolOn_staticSolEx.1, static_hodograph_joint_witness.2, ?_, ?_⟩
  · rw [hT0, hT2, (isStaticPlebanskiSolOn_staticSolEx.2.2 u).2, hTt0, staticThetaTildeEx_apply,
      show p 0 = 0 by simp [p, hodographPt_zero, hs0], show p 2 = 0 by simp [p, hodographPt_two, u]]
    norm_num
  · rw [hT0, (isStaticPlebanskiSolOn_staticSolEx.2.2 u).1, hTt1]
    norm_num

/-- Discrepancy 2 (`main.tex` ll. 159 vs. 164): `v(x) = x 0 * x 2 + (x 1 + 1) * x 3` solves
`IsPlebanskiSolOn v Set.univ` and literal l. 164 (`IsFirstOrderSystemI v (-pderivYBar v)`), yet
`¬ IsFirstOrderSystemI v (pderivYBar v) Set.univ`. -/
theorem disproof_pos_theta_choice_159_164 :
    let v : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 2 + (x 1 + 1) * x 3
    IsPlebanskiSolOn v Set.univ ∧
      (∀ x : Fin 4 → ℝ,
        pderivYBar v x = x 0 * pderivY (pderivYBar v) x + x 1 * pderivZ (pderivYBar v) x ∧
        pderivZBar v x =
          1 + x 0 * pderivY (pderivZBar v) x + x 1 * pderivZ (pderivZBar v) x) ∧
      IsFirstOrderSystemI v (-pderivYBar v) Set.univ ∧
      ¬ IsFirstOrderSystemI v (pderivYBar v) Set.univ := by
  intro v
  have hv_pd (x : Fin 4 → ℝ) : pderiv 2 v x = x 0 ∧ pderiv 3 v x = x 1 + 1 := by
    have hd := ((da_proj x 0).fun_mul (da_proj x 2)).fun_add
      (((da_proj x 1).add_const 1).fun_mul (da_proj x 3))
    exact ⟨pderiv_upd hd (by simpa [v, Function.update_apply] using
        ((hasDerivAt_id' (x 2)).const_mul (x 0)).add_const ((x 1 + 1) * x 3)),
      pderiv_upd hd (by simpa [v, Function.update_apply] using
        ((hasDerivAt_id' (x 3)).const_mul (x 1 + 1)).const_add (x 0 * x 2))⟩
  have hv2 (x : Fin 4 → ℝ) : pderiv 0 (pderiv 2 v) x = 1 ∧ pderiv 1 (pderiv 2 v) x = 0 ∧
      pderiv 0 (pderiv 3 v) x = 0 ∧ pderiv 1 (pderiv 3 v) x = 1 := by
    have h2 (i : Fin 4) : pderiv i (pderiv 2 v) x = if (0 : Fin 4) = i then 1 else 0 :=
      (pderiv_congr_on isOpen_univ (fun y _ ↦ (hv_pd y).1) (Set.mem_univ x) i).trans
        (by rw [pderiv_proj])
    have h3 (i : Fin 4) : pderiv i (pderiv 3 v) x = if (1 : Fin 4) = i then 1 else 0 :=
      (pderiv_congr_on isOpen_univ (fun y _ ↦ (hv_pd y).2) (Set.mem_univ x) i).trans
        (by rw [pderiv_add_const 1 (da_proj x 1) i, pderiv_proj])
    exact ⟨by simpa using h2 0, by simpa using h2 1, by simpa using h3 0, by simpa using h3 1⟩
  have hpleb : IsPlebanskiSolOn v Set.univ := fun x _ ↦ by
    obtain ⟨h02, h12, h03, h13⟩ := hv2 x
    simp only [plebanskiDet_def, pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq,
      h02, h13, h03, h12]; norm_num
  have hl164 : ∀ x : Fin 4 → ℝ,
      pderivYBar v x = x 0 * pderivY (pderivYBar v) x + x 1 * pderivZ (pderivYBar v) x ∧
      pderivZBar v x = 1 + x 0 * pderivY (pderivZBar v) x + x 1 * pderivZ (pderivZBar v) x := by
    intro x; obtain ⟨h02, h12, h03, h13⟩ := hv2 x
    simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq, (hv_pd x).1, (hv_pd x).2,
      h02, h12, h03, h13]; constructor <;> ring
  refine ⟨hpleb, hl164, (isFirstOrderSystemI_neg_pderivYBar_iff hpleb).mpr fun x _ ↦ hl164 x, ?_⟩
  intro hpos
  have h := ((isFirstOrderSystemI_pos_pderivYBar_iff hpleb).mp hpos 0 (Set.mem_univ _)).2
  simp only [pderivZBar_eq, (hv_pd 0).2, Pi.zero_apply, zero_mul, add_zero] at h; norm_num at h

/-- Discrepancy 3 (`main.tex` ll. 185 vs. 187--188): normalizing `wronskianSimParam Φ = 1`
(solving `Φ_{D,D} = 0`) with canonical bracket Jacobian `1` gives `mongeAmpereSimOp = -1 ≠ 1`. -/
theorem disproof_wronskian_sign_185_187 :
    let Φ : (Fin 3 → ℝ) → ℝ := fun p ↦ p 1 * p 0 + p 2
    let c₁ : (Fin 2 → ℝ) → ℝ := fun r ↦ r 0
    let c₂ : (Fin 2 → ℝ) → ℝ := fun r ↦ r 1
    ∀ q : Fin 3 → ℝ,
      pderiv 0 (pderiv 0 Φ) (simParamMap c₁ c₂ q) = 0 ∧
      wronskianSimParam Φ (simParamMap c₁ c₂ q) = 1 ∧
      (pderiv 0 c₁ (coord2 (q 1) (q 2)) * pderiv 1 c₂ (coord2 (q 1) (q 2)) -
        pderiv 1 c₁ (coord2 (q 1) (q 2)) * pderiv 0 c₂ (coord2 (q 1) (q 2)) = 1) ∧
      mongeAmpereSimOp (simParamComp Φ c₁ c₂) q = -1 ∧
      mongeAmpereSimOp (simParamComp Φ c₁ c₂) q ≠ 1 := by
  intro Φ c₁ c₂ q
  have hΦ : ContDiffOn ℝ 2 Φ Set.univ := (((cd_proj 1).mul (cd_proj 0)).add (cd_proj 2)).contDiffOn
  have hΦ_pd (p : Fin 3 → ℝ) : pderiv 0 Φ p = p 1 ∧ pderiv 1 Φ p = p 0 ∧ pderiv 2 Φ p = 1 := by
    have hd := ((da_proj p 1).fun_mul (da_proj p 0)).fun_add (da_proj p 2)
    exact ⟨pderiv_upd hd (by simpa [Φ, Function.update_apply] using
        ((hasDerivAt_id' (p 0)).const_mul (p 1)).add_const (p 2)),
      pderiv_upd hd (by simpa [Φ, Function.update_apply] using
        ((hasDerivAt_id' (p 1)).mul_const (p 0)).add_const (p 2)),
      pderiv_upd hd (by simpa [Φ, Function.update_apply] using
        (hasDerivAt_id' (p 2)).const_add (p 1 * p 0))⟩
  have hΦ2 (p : Fin 3 → ℝ) (i : Fin 3) :
      pderiv i (pderiv 0 Φ) p = if (1 : Fin 3) = i then 1 else 0 := by
    rw [pderiv_congr_on isOpen_univ (fun u _ ↦ (hΦ_pd u).1) (Set.mem_univ p) i, pderiv_proj]
  have hwr : wronskianSimParam Φ (simParamMap c₁ c₂ q) = 1 := by
    rw [wronskianSimParam_def, hΦ2 _ 1, hΦ2 _ 2, (hΦ_pd _).2.1, (hΦ_pd _).2.2]; norm_num
  have hjac : pderiv 0 c₁ (coord2 (q 1) (q 2)) * pderiv 1 c₂ (coord2 (q 1) (q 2)) -
      pderiv 1 c₁ (coord2 (q 1) (q 2)) * pderiv 0 c₂ (coord2 (q 1) (q 2)) = 1 := by
    simp only [c₁, c₂, pderiv_proj, ↓reduceIte, Fin.reduceEq]; norm_num
  have hma : mongeAmpereSimOp (simParamComp Φ c₁ c₂) q = -1 := by
    rw [mongeAmpereSimOp_simParamComp isOpen_univ isOpen_univ hΦ (cd_proj 0).contDiffOn
      (cd_proj 1).contDiffOn (Set.mem_univ _) (Set.mem_univ _), hwr, hjac]; norm_num
  exact ⟨by simpa using hΦ2 _ 0, hwr, hjac, hma, by rw [hma]; norm_num⟩

/-- Discrepancy 4 (`main.tex` l. 196): literal `\bar{z} = +W_{\bar{y}}` yields
`mongeAmpereSimOp X q = -1 ≠ 1`, whereas corrected `IsHJCanonicalOn` (`\bar{z} = -W_{\bar{y}}`)
gives `mongeAmpereSimOp X' q = 1`. -/
theorem disproof_hj_sign_196 :
    let X : (Fin 3 → ℝ) → ℝ := fun q ↦ q 2 + q 0 * q 1
    let W : (Fin 3 → ℝ) → ℝ := fun r ↦ r 0 * r 1 - r 2 * r 1 ^ 2 / 2
    let X' : (Fin 3 → ℝ) → ℝ := fun q ↦ q 2 - q 0 * q 1
    let W' : (Fin 3 → ℝ) → ℝ := fun r ↦ -(r 0 * r 1) - r 2 * r 1 ^ 2 / 2
    ∀ q r : Fin 3 → ℝ,
      (pderiv 0 X q = pderiv 0 W (hjPt X q) ∧ q 2 = pderiv 1 W (hjPt X q) ∧
        pderiv 2 W r + pderiv 0 W r ^ 2 / 2 = 0 ∧
        mongeAmpereSimOp X q = -1 ∧ mongeAmpereSimOp X q ≠ 1) ∧
      (IsHJCanonicalOn X' W' Set.univ Set.univ ∧
        pderiv 2 W' r + pderiv 0 W' r ^ 2 / 2 = 0 ∧ mongeAmpereSimOp X' q = 1) := by
  intro X W X' W' q r
  have hX_pd (s : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
      pderiv i (fun a : Fin 3 → ℝ ↦ a 2 + s * (a 0 * a 1)) u =
        (if (2 : Fin 3) = i then 1 else 0) + s * (u 0 * (if (1 : Fin 3) = i then 1 else 0) +
          (if (0 : Fin 3) = i then 1 else 0) * u 1) := by
    rw [pderiv_add (da_proj u 2) (((da_proj u 0).fun_mul (da_proj u 1)).const_mul s) i,
      pderiv_const_mul s ((da_proj u 0).fun_mul (da_proj u 1)) i,
      pderiv_mul (da_proj u 0) (da_proj u 1) i, pderiv_proj, pderiv_proj, pderiv_proj]
  have hW_pd (s : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) :
      pderiv i (fun a : Fin 3 → ℝ ↦ s * (a 0 * a 1) - a 2 * a 1 ^ 2 / 2) u =
        s * (u 0 * (if (1 : Fin 3) = i then 1 else 0) + (if (0 : Fin 3) = i then 1 else 0) * u 1)
          - (u 2 * (2 * u 1 * (if (1 : Fin 3) = i then 1 else 0)) +
            (if (2 : Fin 3) = i then 1 else 0) * u 1 ^ 2) / 2 := by
    have hm := (da_proj u 2).fun_mul ((da_proj u 1).fun_pow 2)
    rw [pderiv_sub (((da_proj u 0).fun_mul (da_proj u 1)).const_mul s) (da_div_c 2 hm) i,
      pderiv_const_mul s ((da_proj u 0).fun_mul (da_proj u 1)) i, pderiv_mul (da_proj u 0)
        (da_proj u 1) i, pderiv_div_c 2 hm i, pderiv_mul (da_proj u 2) ((da_proj u 1).fun_pow 2) i,
      pderiv_sq (da_proj u 1) i, pderiv_proj, pderiv_proj, pderiv_proj]
  have hX_eq : X = fun a : Fin 3 → ℝ ↦ a 2 + 1 * (a 0 * a 1) := funext fun _ ↦ by simp [X]
  have hW_eq : W = fun a : Fin 3 → ℝ ↦ 1 * (a 0 * a 1) - a 2 * a 1 ^ 2 / 2 :=
    funext fun _ ↦ by simp [W]
  have hX'_eq : X' = fun a : Fin 3 → ℝ ↦ a 2 + (-1) * (a 0 * a 1) :=
    funext fun _ ↦ by simp [X']; ring
  have hW'_eq : W' = fun a : Fin 3 → ℝ ↦ (-1) * (a 0 * a 1) - a 2 * a 1 ^ 2 / 2 :=
    funext fun _ ↦ by simp [W']
  have hmaX : mongeAmpereSimOp X q = -1 := by
    have hdj_eq : ∀ u ∈ (Set.univ : Set (Fin 3 → ℝ)), pderiv 0 X u = u 1 := fun u _ ↦ by
      rw [hX_eq, hX_pd 1 u 0]; simp
    have hdj (i : Fin 3) : pderiv i (pderiv 0 X) q = if (1 : Fin 3) = i then 1 else 0 := by
      rw [pderiv_congr_on isOpen_univ hdj_eq (Set.mem_univ q) i, pderiv_proj]
    rw [mongeAmpereSimOp_def, hdj 1, hdj 2, hX_eq, hX_pd 1 q 1, hX_pd 1 q 2]; simp
  have hhj : IsHJCanonicalOn X' W' Set.univ Set.univ := by
    rw [isHJCanonicalOn_iff]; intro u _
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · rw [hX'_eq, hW'_eq, hX_pd (-1) u 0, hW_pd (-1) _ 0, hjPt_one]; simp
    · rw [hW'_eq, hW_pd (-1) _ 1, hjPt_zero, hjPt_one, hjPt_two]; dsimp only [X']; simp; ring
  have hcX' : ContDiffOn ℝ 2 X' Set.univ :=
    ((cd_proj 2).sub ((cd_proj 0).mul (cd_proj 1))).contDiffOn
  have hcW' : ContDiffOn ℝ 2 W' Set.univ :=
    ((((cd_proj 0).mul (cd_proj 1)).neg).sub
      (((cd_proj 2).mul ((cd_proj 1).pow 2)).div_const 2)).contDiffOn
  refine ⟨⟨?_, ?_, ?_, hmaX, by rw [hmaX]; norm_num⟩, hhj, ?_,
      (mongeAmpereSimOp_of_isHJCanonicalOn isOpen_univ isOpen_univ hcX' hcW' hhj
        (Set.mem_univ q)).1⟩
  · rw [hX_eq, hW_eq, hX_pd 1 q 0, hW_pd 1 _ 0, hjPt_one]; simp
  · rw [hW_eq, hW_pd 1 _ 1, hjPt_zero, hjPt_one, hjPt_two]; dsimp only [X]; simp; ring
  · rw [hW_eq, hW_pd 1 r 2, hW_pd 1 r 0]; simp
  · rw [hW'_eq, hW_pd (-1) r 2, hW_pd (-1) r 0]; simp

/-- Discrepancy 5 (`main.tex` ll. 290, 348): `deltaBarReducedEx` solves `IsBarReducedAt` and
`IsGR1At` at `vec4 1 1 0 1 ∈ barReducedExDom`, yet the literal unsigned display
`barReducedLHS Δ q = (e^Δ)_{θ,\bar{y}}` fails (`-8/125 ≠ 8/125`). -/
theorem disproof_barReduced_sign_290_348 :
    let q := vec4 1 1 0 1
    q ∈ barReducedExDom ∧
      IsBarReducedAt deltaBarReducedEx q ∧
      IsGR1At deltaBarReducedEx q ∧
      barReducedLHS deltaBarReducedEx q ≠
        pderiv 0 (pderiv 2 (fun p ↦ Real.exp (deltaBarReducedEx p))) q := by
  intro q
  have hbar := (isBarReducedSolOn_iff _ _).mp barReduced_and_gr1_witness.1 q
    vec4_mem_barReducedExDom
  refine ⟨vec4_mem_barReducedExDom, hbar,
    (isGR1SolOn_iff _ _).mp barReduced_and_gr1_witness.2.1 q vec4_mem_barReducedExDom,
    fun hEq ↦ barReduced_and_gr1_witness.2.2.1 ?_⟩
  have h2 := (isBarReducedAt_iff _ _).mp hbar
  rw [barReducedRHS_def] at h2 ⊢; linarith

/-- Discrepancy 6 (`main.tex` ll. 362, 368): `profileBracket X = 1` with `g_θ > 0` and
`y z = g_D / g_θ` gives `plebanskiDet (barAnsatz 1 X g θ) x = -1 ≠ 1` on `simDomain`. -/
theorem disproof_barAnsatz_sign_362_368 :
    let θ : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 * p 1
    let g : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 * Real.exp (q 1)
    let X : (Fin 3 → ℝ) → ℝ := fun r ↦ r 0 * r 1 + r 2
    (∀ r : Fin 3 → ℝ, profileBracket X r = 1) ∧
      ∀ x ∈ simDomain,
        0 < pderiv 0 g (barSimCoords θ x) ∧
        x 0 * x 1 = pderiv 1 g (barSimCoords θ x) / pderiv 0 g (barSimCoords θ x) ∧
        plebanskiDet (barAnsatz 1 X g θ) x = -1 ∧
        plebanskiDet (barAnsatz 1 X g θ) x ≠ 1 := by
  intro θ g X
  have hX : ContDiffOn ℝ 2 X Set.univ := (((cd_proj 0).mul (cd_proj 1)).add (cd_proj 2)).contDiffOn
  have hX_pd (r : Fin 3 → ℝ) : pderiv 0 X r = r 1 ∧ pderiv 1 X r = r 0 ∧ pderiv 2 X r = 1 := by
    have hd := ((da_proj r 0).fun_mul (da_proj r 1)).fun_add (da_proj r 2)
    exact ⟨pderiv_upd hd (by simpa [X, Function.update_apply] using
        ((hasDerivAt_id' (r 0)).mul_const (r 1)).add_const (r 2)),
      pderiv_upd hd (by simpa [X, Function.update_apply] using
        ((hasDerivAt_id' (r 1)).const_mul (r 0)).add_const (r 2)),
      pderiv_upd hd (by simpa [X, Function.update_apply] using
        (hasDerivAt_id' (r 2)).const_add (r 0 * r 1))⟩
  have hpb (r : Fin 3 → ℝ) : profileBracket X r = 1 := by
    have h0j (i : Fin 3) : pderiv i (pderiv 0 X) r = if (1 : Fin 3) = i then 1 else 0 := by
      rw [pderiv_congr_on isOpen_univ (fun u _ ↦ (hX_pd u).1) (Set.mem_univ r) i, pderiv_proj]
    rw [profileBracket_def, h0j 1, h0j 2, (hX_pd r).2.2]; norm_num
  have hgpos (u : Fin 4 → ℝ) (_ : u ∈ simDomain) : 0 < pderiv 0 g (barSimCoords θ u) := by
    rw [(pderiv_expProd _).1]; exact Real.exp_pos _
  have hprod (u : Fin 4 → ℝ) (_ : u ∈ simDomain) :
      u 0 * u 1 = pderiv 1 g (barSimCoords θ u) / pderiv 0 g (barSimCoords θ u) := by
    rw [(pderiv_expProd _).1, (pderiv_expProd _).2, mul_div_cancel_right₀ _ (Real.exp_ne_zero _),
      barSimCoords_zero]; rfl
  refine ⟨hpb, fun x hx ↦ ⟨hgpos x hx, hprod x hx, ?_⟩⟩
  have hdet : plebanskiDet (barAnsatz 1 X g θ) x = -1 := by
    have h := plebanskiDet_barAnsatz_of_profileBracket (s_g := 1) isOpen_simDomain isOpen_univ
      isOpen_univ Set.Subset.rfl cd_expProd hX (fun u _ ↦ (da_proj _ 0).fun_mul (da_proj _ 1))
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) (by norm_num)
      (fun u hu ↦ by simpa only [one_mul] using hgpos u hu) hprod hx (hpb _)
    linarith
  exact ⟨hdet, by rw [hdet]; norm_num⟩

/-- Discrepancy 7 (`main.tex` l. 390): for `F(q) = q 1 ^ 2 / 2`, `FBar(q) = q 0 * q 1`, and
`ψ(r) = -(e^{r 0} + r 2)` solving `IsBUITOn F FBar ψ Set.univ`, no open neighborhood `W` of `0`
supports a `C^2` potential `Θ` with `Θ_Δ = e^Δ ψ` and `Θ_{\bar{y}} = -\bar{F}_{\bar{y}}`. -/
theorem disproof_buit_theta_sign_390 :
    let F : (Fin 2 → ℝ) → ℝ := fun q ↦ q 1 ^ 2 / 2
    let FBar : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 * q 1
    let ψ : (Fin 4 → ℝ) → ℝ := fun r ↦ -(Real.exp (r 0) + r 2)
    IsBUITOn F FBar ψ Set.univ ∧
      ¬ ∃ (W : Set (Fin 4 → ℝ)) (Θ : (Fin 4 → ℝ) → ℝ),
        IsOpen W ∧ (0 : Fin 4 → ℝ) ∈ W ∧ ContDiffOn ℝ 2 Θ W ∧
        (∀ p ∈ W, pderiv 0 Θ p = Real.exp (p 0) * ψ p) ∧
        (∀ p ∈ W, pderiv 2 Θ p = -pderiv 0 FBar (coord2 (p 2) (ψ p))) := by
  intro F FBar ψ
  have hF : ContDiffOn ℝ 2 F Set.univ := (((cd_proj 1).pow 2).div_const 2).contDiffOn
  have hFB : ContDiffOn ℝ 2 FBar Set.univ := ((cd_proj 0).mul (cd_proj 1)).contDiffOn
  have hF1 (q : Fin 2 → ℝ) : pderiv 1 F q = q 1 := by
    rw [show F = fun u : Fin 2 → ℝ ↦ u 1 ^ 2 / 2 from rfl,
      pderiv_div_c 2 ((da_proj q 1).fun_pow 2) 1, pderiv_sq (da_proj q 1) 1, pderiv_proj]; simp
  have hFB1 (q : Fin 2 → ℝ) : pderiv 1 FBar q = q 0 := (pderiv_prod2 q).2
  have hbuit : IsBUITOn F FBar ψ Set.univ := by
    rw [isBUITOn_iff]; intro r _
    rw [isBUITAt_iff, hF1, hFB1, coord2_zero, coord2_one]; simp only [ψ]; ring
  refine ⟨hbuit, ?_⟩
  rintro ⟨W, Θ, hW, h0, hΘ, hΘ0, hΘ2⟩
  have hψ_cd : ContDiffOn ℝ 1 ψ W := by
    change ContDiffOn ℝ 1 (fun r : Fin 4 → ℝ ↦ -(Real.exp (r 0) + r 2)) W
    exact ((Real.contDiff_exp.comp (cd_proj 0)).add (cd_proj 2)).neg.contDiffOn
  have hcompat := buit_theta_compat (ψ := ψ) (s_bar := -1) hW isOpen_univ isOpen_univ hF hFB
    hψ_cd hΘ (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    ((isBUITOn_iff F FBar ψ W).mpr fun r _ ↦
      (isBUITOn_iff F FBar ψ Set.univ).mp hbuit r (Set.mem_univ _))
    hΘ0 (fun p hp ↦ by simpa only [neg_one_mul] using hΘ2 p hp) h0
  have hFB01 : pderiv 0 (pderiv 1 FBar) (coord2 ((0 : Fin 4 → ℝ) 2) (ψ 0)) = 1 := by
    rw [pderiv_congr_on isOpen_univ (fun u _ ↦ hFB1 u) (Set.mem_univ _) 0, pderiv_proj]; simp
  rw [hFB01] at hcompat; norm_num at hcompat

/-- Discrepancy 8 (`main.tex` ll. 397, 402): on nonempty open `U`, explicit `C^∞` `v` matches
literal Eq. (23) (`v_{\bar{y}} = e^\Delta \sqrt{\psi}`, `v_{\bar{z}} = \sqrt{\psi}`,
`0 < \psi`, Eq. (22), `y z + F_D = 0`), yet `plebanskiDet v x = -1 ≠ 1` and literal
l. 402 fails. -/
theorem disproof_ma3_pos_branch_397_402 :
    let U : Set (Fin 4 → ℝ) := {x ∈ simDomain |
      x 0 * x 1 + simLogD x < 0 ∧ 0 < 2 * (x 0 * x 1) + simLogD x - x 2}
    let F : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 * q 1 + q 1 ^ 2 + q 0 ^ 2 / 2
    let FBar : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 * q 1
    let Δ : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.log (2 * (x 0 * x 1) + simLogD x - x 2)
    let ψ : (Fin 4 → ℝ) → ℝ := fun x ↦ -(x 0 * x 1 + simLogD x)
    let v : (Fin 4 → ℝ) → ℝ := fun x ↦
      ((2 * (x 0 * x 1) + simLogD x) * x 2 - x 2 ^ 2 / 2 + x 3) * Real.sqrt (ψ x)
    IsOpen U ∧ vec4 1 (Real.exp (-2)) (-5) 0 ∈ U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀ x ∈ U,
        0 < ψ x ∧ pderivYBar v x = Real.exp (Δ x) * Real.sqrt (ψ x) ∧
        pderivZBar v x = Real.sqrt (ψ x) ∧
        Real.exp (Δ x) + pderiv 1 F (coord2 (simLogD x) (ψ x)) +
          pderiv 1 FBar (coord2 (x 2) (ψ x)) = 0 ∧
        x 0 * x 1 + pderiv 0 F (coord2 (simLogD x) (ψ x)) = 0 ∧
        plebanskiDet v x = -1 ∧ plebanskiDet v x ≠ 1 ∧
        (1 / 2 : ℝ) * (pderivY (fun u ↦ Real.exp (Δ u)) x * pderivZ ψ x -
          pderivZ (fun u ↦ Real.exp (Δ u)) x * pderivY ψ x) ≠
          -(1 / 2 : ℝ) * pderiv 0 (pderiv 1 F) (coord2 (simLogD x) (ψ x)) *
            ((x 0 * pderivY ψ x + x 1 * pderivZ ψ x) / (x 0 * x 1)) ∧
        (1 / 2 : ℝ) * (pderivY (fun u ↦ Real.exp (Δ u)) x * pderivZ ψ x -
          pderivZ (fun u ↦ Real.exp (Δ u)) x * pderivY ψ x) ≠ 1 := by
  intro U F FBar Δ ψ v
  have hUsub : U ⊆ simDomain := fun _ hx ↦ hx.1
  have hp4 := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := U)
  have hc_log : ContDiffOn ℝ ∞ simLogD U := cd_simLogD.mono hUsub
  have hc_A : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ 2 * (x 0 * x 1) + simLogD x - x 2) U :=
    ((contDiffOn_const.mul ((hp4 0).mul (hp4 1))).add hc_log).sub (hp4 2)
  have hc_ψ : ContDiffOn ℝ ∞ ψ U := (((hp4 0).mul (hp4 1)).add hc_log).neg
  have hU : IsOpen U := by
    have hc1 : ContinuousOn (fun x : Fin 4 → ℝ ↦ x 0 * x 1 + simLogD x) simDomain :=
      ((continuous_apply 0).mul (continuous_apply 1)).continuousOn.add cd_simLogD.continuousOn
    have hc2 : ContinuousOn (fun x : Fin 4 → ℝ ↦ 2 * (x 0 * x 1) + simLogD x - x 2) simDomain :=
      (((continuous_const.mul ((continuous_apply 0).mul (continuous_apply 1))).continuousOn).add
        cd_simLogD.continuousOn).sub (continuous_apply 2).continuousOn
    rw [show U = (simDomain ∩ (fun x : Fin 4 → ℝ ↦ x 0 * x 1 + simLogD x) ⁻¹' Set.Iio 0) ∩
        (simDomain ∩ (fun x : Fin 4 → ℝ ↦ 2 * (x 0 * x 1) + simLogD x - x 2) ⁻¹' Set.Ioi 0) by
      ext x; simp [U, and_left_comm, and_comm]]
    exact (hc1.isOpen_inter_preimage isOpen_simDomain isOpen_Iio).inter
      (hc2.isOpen_inter_preimage isOpen_simDomain isOpen_Ioi)
  have hmem : vec4 1 (Real.exp (-2)) (-5) 0 ∈ U := by
    have hpos : 0 < Real.exp (-2) := Real.exp_pos _
    have hle : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    refine ⟨⟨by simp, by simpa using hpos⟩, ?_, ?_⟩ <;>
      simp [simLogD_def, vec4_zero, vec4_one, vec4_two, Real.log_exp] <;> linarith
  have hcv : ContDiffOn ℝ ∞ v U :=
    (((((contDiffOn_const.mul ((hp4 0).mul (hp4 1))).add hc_log).mul (hp4 2)).sub
      (((hp4 2).pow 2).div_const 2)).add (hp4 3)).mul (by
      simpa only [Real.sqrt_eq_rpow] using cd_rpow_c (1 / 2 : ℝ) hc_ψ fun x hx ↦ by
        dsimp only [ψ]; linarith [hx.2.1])
  have hF_cd : ContDiffOn ℝ 2 F Set.univ :=
    (((cd_proj 0).mul (cd_proj 1)).add ((cd_proj 1).pow 2) |>.add
      (((cd_proj 0).pow 2).div_const 2)).contDiffOn
  have hFB_cd : ContDiffOn ℝ 2 FBar Set.univ := ((cd_proj 0).mul (cd_proj 1)).contDiffOn
  have hΔ_cd : ContDiffOn ℝ 1 Δ U := (hc_A.log fun _ hx ↦ hx.2.2.ne').of_le (by simp)
  have hF_pd (q : Fin 2 → ℝ) : pderiv 0 F q = q 1 + q 0 ∧ pderiv 1 F q = q 0 + 2 * q 1 := by
    have hd := (hF_cd.contDiffAt (isOpen_univ.mem_nhds
      (Set.mem_univ q))).differentiableAt (by simp)
    exact ⟨pderiv_upd hd (by simpa [F, Function.update_apply] using
        ((((hasDerivAt_id' (q 0)).mul_const (q 1)).add_const (q 1 ^ 2)).fun_add
          ((hasDerivAt_pow 2 (q 0)).div_const 2)).congr_deriv (by ring)),
      pderiv_upd hd (by simpa [F, Function.update_apply] using
        ((((hasDerivAt_id' (q 1)).const_mul (q 0)).fun_add
          (hasDerivAt_pow 2 (q 1))).add_const (q 0 ^ 2 / 2)).congr_deriv (by ring))⟩
  have hv_bar {x : Fin 4 → ℝ} (hx : x ∈ U) :
      pderivYBar v x = Real.exp (Δ x) * Real.sqrt (ψ x) ∧ pderivZBar v x = Real.sqrt (ψ x) := by
    have hvd := (hcv.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hupd (i : Fin 4) (h0 : (0 : Fin 4) ≠ i) (h1 : (1 : Fin 4) ≠ i) (t : ℝ) :
        simLogD (Function.update x i t) = simLogD x ∧ ψ (Function.update x i t) = ψ x := by
      simp only [ψ, simLogD_def, Function.update_of_ne h0, Function.update_of_ne h1, and_self]
    have hp2 : pderiv 2 v x = (2 * (x 0 * x 1) + simLogD x - x 2) * Real.sqrt (ψ x) := by
      refine pderiv_upd hvd ?_
      rw [show (fun t ↦ v (Function.update x 2 t)) = fun t ↦
          ((2 * (x 0 * x 1) + simLogD x) * t - t ^ 2 / 2 + x 3) * Real.sqrt (ψ x) from
        funext fun t ↦ by have hu := hupd 2 (by decide) (by decide) t; simp only [v, hu.1, hu.2,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]]
      exact (((((hasDerivAt_id' (x 2)).const_mul (2 * (x 0 * x 1) + simLogD x)).fun_sub
        ((hasDerivAt_pow 2 (x 2)).div_const 2)).add_const (x 3)).mul_const
        (Real.sqrt (ψ x))).congr_deriv (by ring)
    have hp3 : pderiv 3 v x = Real.sqrt (ψ x) := by
      refine pderiv_upd hvd ?_
      rw [show (fun t ↦ v (Function.update x 3 t)) = fun t ↦
          ((2 * (x 0 * x 1) + simLogD x) * x 2 - x 2 ^ 2 / 2 + t) * Real.sqrt (ψ x) from
        funext fun t ↦ by have hu := hupd 3 (by decide) (by decide) t; simp only [v, hu.1, hu.2,
          Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]]
      exact (((hasDerivAt_id' (x 3)).const_add _).mul_const
        (Real.sqrt (ψ x))).congr_deriv (by ring)
    exact ⟨by rw [pderivYBar_eq, hp2, Real.exp_log hx.2.2], by rw [pderivZBar_eq, hp3]⟩
  have hbuit (x : Fin 4 → ℝ) (hx : x ∈ U) :
      Real.exp (Δ x) + pderiv 1 F (coord2 (simLogD x) (ψ x)) +
        pderiv 1 FBar (coord2 (x 2) (ψ x)) = 0 := by
    rw [Real.exp_log hx.2.2, (hF_pd _).2, (pderiv_prod2 _).2]; simp [ψ]; ring
  have hma3 (x : Fin 4 → ℝ) (_ : x ∈ U) :
      x 0 * x 1 + pderiv 0 F (coord2 (simLogD x) (ψ x)) = 0 := by
    rw [(hF_pd _).1]; simp [ψ]
  refine ⟨hU, hmem, hcv, fun x hx ↦ ?_⟩
  have hψpos : 0 < ψ x := by dsimp [ψ]; linarith [hx.2.1]
  have hdet : plebanskiDet v x = -1 :=
    plebanskiDet_ma3_literal hU isOpen_univ isOpen_univ hUsub hF_cd hFB_cd hΔ_cd
      (hc_ψ.of_le (by simp)) (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      (fun u hu ↦ (hv_bar hu).1) (fun u hu ↦ (hv_bar hu).2) hbuit hma3 hx hψpos
  have hexp_id : (1 / 2 : ℝ) * (pderivY (fun u ↦ Real.exp (Δ u)) x * pderivZ ψ x -
      pderivZ (fun u ↦ Real.exp (Δ u)) x * pderivY ψ x) = -1 := by
    have h := ma3_det_exp_eq (s_ψ := 1) hU hΔ_cd (hc_ψ.of_le (by simp))
      (fun u hu ↦ by simpa using (hv_bar hu).1) (fun u hu ↦ by simpa using (hv_bar hu).2) hx
      (by simpa using hψpos)
    linarith [h, hdet]
  have hmid : -(1 / 2 : ℝ) * pderiv 0 (pderiv 1 F) (coord2 (simLogD x) (ψ x)) *
      ((x 0 * pderivY ψ x + x 1 * pderivZ ψ x) / (x 0 * x 1)) = 1 := by
    have h := ma3_yz_psi_sum (s_F := 1) hU isOpen_univ hUsub hF_cd (hc_ψ.of_le (by simp))
      (fun _ _ ↦ Set.mem_univ _) (fun u hu ↦ by simpa using hma3 u hu) hx
    have hxy : x 0 * x 1 ≠ 0 := mul_ne_zero hx.1.1.ne' hx.1.2.ne'
    have h1 : pderiv 0 (pderiv 1 F) (coord2 (simLogD x) (ψ x)) *
        (x 0 * pderivY ψ x + x 1 * pderivZ ψ x) = -2 * (x 0 * x 1) := by simpa using h
    rw [mul_assoc, mul_div_assoc', h1, mul_div_cancel_right₀ _ hxy]; norm_num
  refine ⟨hψpos, (hv_bar hx).1, (hv_bar hx).2, hbuit x hx, hma3 x hx, hdet,
    by rw [hdet]; norm_num, by rw [hexp_id, hmid]; norm_num, by rw [hexp_id]; norm_num⟩

/-- Discrepancy 9 (`main.tex` ll. 420, 424, 428, 431): four disproofs of the rational ansatz
errors: missing `-1` factor in `\Theta_\Delta`, missing minus sign in `r^3(1/r)_{D,\bar{y}} =
-r_{D,\bar{z}}`, and sign flip in `r = -X_{\bar{z}}/X_{\bar{y}}` and `r_D`. -/
theorem disproof_rational_ansatz_420_424_428_431 :
    let r0 : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
    let p0 := vec4 1 0 0 0
    let q := coord3 1 0 1
    let p1 := vec4 0 1 0 1
    (pderiv 0 (rationalTheta r0) p0 ≠ Real.exp (-p0 0 / 2) * rationalTheta r0 p0 ^ 2) ∧
    (IsGR2At (rationalTheta (r3OfX 1 X_shear)) p1 ∧
      r3OfX 1 X_shear q ^ 3 * pderiv 0 (pderiv 1 (fun u ↦ (r3OfX 1 X_shear u)⁻¹)) q ≠
        pderiv 0 (pderiv 2 (r3OfX 1 X_shear)) q) ∧
    (¬ IsGR2At (rationalTheta (r3OfX (-1) X_shear)) p1) ∧
    (pderiv 0 (r3OfX (-1) X_shear) q = -(1 / pderiv 1 X_shear q ^ 2) ∧
      pderiv 0 (r3OfX (-1) X_shear) q ≠ 1 / pderiv 1 X_shear q ^ 2) := by
  intro r0 p0 q p1
  have h420 : pderiv 0 (rationalTheta r0) p0 ≠
      Real.exp (-p0 0 / 2) * rationalTheta r0 p0 ^ 2 := by
    have hne : Real.exp (-p0 0) - r0 (coord3 (p0 1) (p0 2) (p0 3)) ≠ 0 := by
      simp [r0, Real.exp_ne_zero]
    rw [pderiv_zero_rationalTheta (differentiableAt_const 0) hne]
    intro heq
    have hex := Real.exp_injective (mul_right_cancel₀
      (by rw [rationalTheta_apply]; exact pow_ne_zero 2 (inv_ne_zero hne)) heq)
    simp only [p0, vec4_zero] at hex; norm_num at hex
  have h1 : pderiv 1 X_shear q ≠ 0 := by rw [isMongeAmpereSimSolOn_X_shear.2.1]; norm_num
  have h2 : pderiv 2 X_shear q ≠ 0 := by rw [isMongeAmpereSimSolOn_X_shear.2.2.1]; norm_num
  have h424 : r3OfX 1 X_shear q ^ 3 * pderiv 0 (pderiv 1 (fun u ↦ (r3OfX 1 X_shear u)⁻¹)) q ≠
      pderiv 0 (pderiv 2 (r3OfX 1 X_shear)) q := by
    have hred := ratReducedOp_r3OfX_one isOpen_univ (contDiff_X_shear.contDiffOn.of_le (by simp))
      isMongeAmpereSimSolOn_X_shear.1 (Set.mem_univ q) h1 h2
    rw [ratReducedOp_apply] at hred
    let W₁ : Set (Fin 3 → ℝ) := {u | u 0 + 2 * (u 1 + u 2 ^ 2) ≠ 0}
    have hW₁ : IsOpen W₁ := (((continuous_apply 0).add (continuous_const.mul
      ((continuous_apply 1).add ((continuous_apply 2).pow 2)))).isOpen_preimage _
        isOpen_compl_singleton)
    have hqW : q ∈ W₁ := by simp [W₁, q]; norm_num
    have hcX : ContDiffOn ℝ 3 X_shear Set.univ := contDiff_X_shear.contDiffOn.of_le (by simp)
    have hX3 : ContDiffOn ℝ ((2 : ℕ) + 1) X_shear Set.univ := by convert hcX using 2; norm_num
    have hr_c2 : ContDiffOn ℝ 2 (r3OfX 1 X_shear) W₁ := by
      rw [r3OfX_def]
      exact contDiffOn_const.mul (((contDiffOn_pderiv_of_open isOpen_univ hX3 2).mono
        (Set.subset_univ _)).div ((contDiffOn_pderiv_of_open isOpen_univ hX3 1).mono
        (Set.subset_univ _)) fun u hu ↦ by rw [(pderiv_X_shear u).2.1]; exact hu)
    have h02 : pderiv 0 (pderiv 2 (r3OfX 1 X_shear)) q = -(8 / 27) := by
      have h0eq : ∀ u ∈ W₁, pderiv 0 (r3OfX 1 X_shear) u =
          ((u 0 + 2 * (u 1 + u 2 ^ 2)) ^ 2)⁻¹ := fun u hu ↦ by
        rw [pderiv_zero_r3OfX isOpen_univ hcX isMongeAmpereSimSolOn_X_shear.1 (Set.mem_univ u)
          (by rw [(pderiv_X_shear u).2.1]; exact hu), (pderiv_X_shear u).2.1, one_div]
      have hA : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 0 + 2 * (u 1 + u 2 ^ 2)) q :=
        (da_proj q 0).fun_add (((da_proj q 1).fun_add ((da_proj q 2).fun_pow 2)).const_mul 2)
      rw [pderiv_comm_on hW₁ hr_c2 hqW 0 2, pderiv_congr_on hW₁ h0eq hqW 2,
        pderiv_inv (hA.fun_pow 2) (pow_ne_zero 2 hqW) 2, pderiv_sq hA 2,
        pderiv_add (da_proj q 0) (((da_proj q 1).fun_add ((da_proj q 2).fun_pow 2)).const_mul 2) 2,
        pderiv_const_mul 2 ((da_proj q 1).fun_add ((da_proj q 2).fun_pow 2)) 2,
        pderiv_add (da_proj q 1) ((da_proj q 2).fun_pow 2) 2, pderiv_sq (da_proj q 2) 2,
        pderiv_proj, pderiv_proj, pderiv_proj]; simp [q]; norm_num
    intro heq; linarith [hred, h02, heq]
  have h428 : ¬ IsGR2At (rationalTheta (r3OfX (-1) X_shear)) p1 := by
    have hne : Real.exp (-p1 0) - r3OfX (-1) X_shear (coord3 (p1 1) (p1 2) (p1 3)) ≠ 0 := by
      dsimp only [p1]; rw [r3OfX_apply, vec4_zero, vec4_one, vec4_two, vec4_three,
        isMongeAmpereSimSolOn_X_shear.2.1, isMongeAmpereSimSolOn_X_shear.2.2.1]; norm_num
    have h12 : pderiv 1 (pderiv 2 X_shear) (coord3 (p1 1) (p1 2) (p1 3)) ≠ 0 := by
      simp only [p1, vec4_one, vec4_two, vec4_three, isMongeAmpereSimSolOn_X_shear.2.2.2]; norm_num
    exact not_isGR2At_rationalTheta_r3OfX_neg_one isOpen_univ
      (contDiff_X_shear.contDiffOn.of_le (by simp)) isMongeAmpereSimSolOn_X_shear.1
      (Set.mem_univ _) (by simpa [p1, q] using h1) (by simpa [p1, q] using h2) hne h12
  have h431 : pderiv 0 (r3OfX (-1) X_shear) q = -(1 / pderiv 1 X_shear q ^ 2) := by
    rw [pderiv_zero_r3OfX isOpen_univ (contDiff_X_shear.contDiffOn.of_le (by simp))
      isMongeAmpereSimSolOn_X_shear.1 (Set.mem_univ q) h1]; ring
  refine ⟨h420, ⟨isGR2At_rationalTheta_X_shear_witness, h424⟩, h428, h431, ?_⟩
  rw [h431, isMongeAmpereSimSolOn_X_shear.2.1]; norm_num

/-- Discrepancy 10 (`main.tex` ll. 451, 453): choosing `s = +1` (`v_{\bar{y}} = (e^\Delta /
\Delta_\theta)^{1/2}`, `v_{\bar{z}} = (e^{-\Delta} / \Delta_\theta)^{1/2}`, `\Delta_\theta > 0`)
together with `s_Q = +1` (`y z = -Q_D`) yields `plebanskiDet v x = -1 ≠ 1` on open nonempty `U`.
-/
theorem disproof_sepTransport_451_453 :
    let U : Set (Fin 4 → ℝ) := {x ∈ simDomain |
      0 < Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 - simLogD x}
    let P3 := sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0)
    let Q2 : (Fin 2 → ℝ) → ℝ := fun q ↦ -(q 0 * q 1)
    let Δ : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let Δ_θ : (Fin 4 → ℝ) → ℝ := fun x ↦
      (pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) + pderiv 0 Q2 (coord2 (Δ x) (simLogD x)))⁻¹
    let v : (Fin 4 → ℝ) → ℝ := fun x ↦
      (2 / 3 : ℝ) * (Real.exp (-(x 0 * x 1) / 2) * x 3 +
        Real.exp (x 0 * x 1 / 2) * x 2 - simLogD x) ^ ((3 : ℝ) / 2)
    IsOpen U ∧ vec4 1 1 1 0 ∈ U ∧ ContDiffOn ℝ ∞ v U ∧
      ∀ x ∈ U,
        0 < Δ_θ x ∧
        pderivYBar v x = Real.sqrt (Real.exp (Δ x) / Δ_θ x) ∧
        pderivZBar v x = Real.sqrt (Real.exp (-Δ x) / Δ_θ x) ∧
        x 0 * x 1 = -pderiv 1 Q2 (coord2 (Δ x) (simLogD x)) ∧
        plebanskiDet v x = -1 ∧ plebanskiDet v x ≠ 1 := by
  intro U P3 Q2 Δ Δ_θ v
  let A : (Fin 4 → ℝ) → ℝ := fun x ↦
    Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 - simLogD x
  have hp4 := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := U)
  have hcA : ContDiffOn ℝ ∞ A simDomain := by
    have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := simDomain)
    exact ((((hp 0).mul (hp 1)).neg.div_const 2).exp.mul (hp 3)).add
      ((((hp 0).mul (hp 1)).div_const 2).exp.mul (hp 2)) |>.sub cd_simLogD
  have hU : IsOpen U := hcA.continuousOn.isOpen_inter_preimage isOpen_simDomain isOpen_Ioi
  have hmem : vec4 1 1 1 0 ∈ U := ⟨⟨by simp, by simp⟩, by
    simp [simLogD_def, vec4_zero, vec4_one, vec4_two, vec4_three, Real.exp_pos]⟩
  have hcv : ContDiffOn ℝ ∞ v U :=
    contDiffOn_const.mul (cd_rpow_c ((3 : ℝ) / 2) (hcA.mono fun _ hx ↦ hx.1) fun _ hx ↦ hx.2)
  have hP0 (u : Fin 3 → ℝ) :
      pderiv 0 P3 u = Real.exp (-u 0 / 2) * u 2 + Real.exp (u 0 / 2) * u 1 :=
    pderiv_zero_sepTransportIntegral (cd_proj 0) u
  have hQ0 (q : Fin 2 → ℝ) : pderiv 0 Q2 q = -q 1 := by
    rw [show Q2 = fun u : Fin 2 → ℝ ↦ -(u 0 * u 1) from rfl, pderiv_neg, (pderiv_prod2 q).1]
  have hQ1 (q : Fin 2 → ℝ) : pderiv 1 Q2 q = -q 0 := by
    rw [show Q2 = fun u : Fin 2 → ℝ ↦ -(u 0 * u 1) from rfl, pderiv_neg, (pderiv_prod2 q).2]
  have hA_eq (x : Fin 4 → ℝ) :
      pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) + pderiv 0 Q2 (coord2 (Δ x) (simLogD x)) = A x := by
    rw [hP0, hQ0]; simp [Δ, A]; ring
  have hA_bar {x : Fin 4 → ℝ} (hx : x ∈ U) :
      pderivYBar v x = Real.exp (Δ x / 2) * Real.sqrt (A x) ∧
      pderivZBar v x = Real.exp (-Δ x / 2) * Real.sqrt (A x) := by
    have hAd := (hcA.contDiffAt (isOpen_simDomain.mem_nhds hx.1)).differentiableAt (by simp)
    have hA32 := da_rpow_c ((3 : ℝ) / 2) hAd hx.2
    have hupd (i : Fin 4) (h0 : (0 : Fin 4) ≠ i) (h1 : (1 : Fin 4) ≠ i) (t : ℝ) :
        simLogD (Function.update x i t) = simLogD x := by
      simp only [simLogD_def, Function.update_of_ne h0, Function.update_of_ne h1]
    have hA_pd : pderiv 2 A x = Real.exp (Δ x / 2) ∧ pderiv 3 A x = Real.exp (-Δ x / 2) := by
      refine ⟨pderiv_upd hAd ?_, pderiv_upd hAd ?_⟩
      · rw [show (fun t ↦ A (Function.update x 2 t)) = fun t ↦
            Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * t - simLogD x from
          funext fun t ↦ by simp only [A, hupd 2 (by decide) (by decide) t, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2)]]
        simpa [Δ] using (((hasDerivAt_id' (x 2)).const_mul (Real.exp (x 0 * x 1 / 2))).const_add
          (Real.exp (-(x 0 * x 1) / 2) * x 3)).sub_const (simLogD x)
      · rw [show (fun t ↦ A (Function.update x 3 t)) = fun t ↦
            Real.exp (-(x 0 * x 1) / 2) * t + Real.exp (x 0 * x 1 / 2) * x 2 - simLogD x from
          funext fun t ↦ by simp only [A, hupd 3 (by decide) (by decide) t, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]]
        simpa [Δ] using (((hasDerivAt_id' (x 3)).const_mul (Real.exp (-(x 0 * x 1) / 2))).add_const
          (Real.exp (x 0 * x 1 / 2) * x 2)).sub_const (simLogD x)
    have hstep (i : Fin 4) (c : ℝ) (hc : pderiv i A x = c) :
        pderiv i v x = c * Real.sqrt (A x) := by
      rw [show v = fun u ↦ (2 / 3 : ℝ) * A u ^ ((3 : ℝ) / 2) from rfl,
        pderiv_const_mul (2 / 3 : ℝ) hA32 i, pderiv_rpow_const ((3 : ℝ) / 2) hAd hx.2 i, hc,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
    exact ⟨by rw [pderivYBar_eq, hstep 2 _ hA_pd.1], by rw [pderivZBar_eq, hstep 3 _ hA_pd.2]⟩
  have hP_cd : ContDiffOn ℝ 2 P3 Set.univ :=
    (contDiff_sepTransportIntegral (cd_proj (n := 2) (m := 2) 0)).contDiffOn
  have hQ_cd : ContDiffOn ℝ 2 Q2 Set.univ := ((cd_proj 0).mul (cd_proj 1)).neg.contDiffOn
  have hΔ_cd : ContDiffOn ℝ 1 Δ U := ((hp4 0).mul (hp4 1)).of_le (by simp)
  have hdet (x : Fin 4 → ℝ) (hx : x ∈ U) : plebanskiDet v x = -1 := by
    have h := plebanskiDet_sepTransport (v := v) (Δ := Δ) (P3 := P3) (Q2 := Q2) (s := 1) (sQ := 1)
      hU (fun _ hu ↦ hu.1) isOpen_univ isOpen_univ hΔ_cd hP_cd hQ_cd (by norm_num)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      (fun u hu ↦ by simpa only [← simLogD_def, hA_eq u, one_mul] using hu.2)
      (fun u hu ↦ by simpa only [← simLogD_def, hA_eq u, one_mul] using (hA_bar hu).1)
      (fun u hu ↦ by simpa only [← simLogD_def, hA_eq u, one_mul] using (hA_bar hu).2)
      (fun u _ ↦ by simp [hQ1, Δ]) hx
    linarith
  refine ⟨hU, hmem, hcv, fun x hx ↦ ?_⟩
  have hpos : 0 < Δ_θ x := inv_pos.mpr (by rw [hA_eq x]; exact hx.2)
  have hsq (t : ℝ) : Real.sqrt (Real.exp (2 * t) / Δ_θ x) = Real.exp t * Real.sqrt (A x) := by
    rw [show Δ_θ x = (A x)⁻¹ from by rw [← hA_eq x], div_inv_eq_mul,
      show (2 : ℝ) * t = (2 : ℕ) * t by norm_num, Real.exp_nat_mul,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  exact ⟨hpos, by rw [(hA_bar hx).1, ← hsq (Δ x / 2), show 2 * (Δ x / 2) = Δ x by ring],
    by rw [(hA_bar hx).2, ← hsq (-Δ x / 2), show 2 * (-Δ x / 2) = -Δ x by ring],
    by simp [hQ1, Δ], hdet x hx, by rw [hdet x hx]; norm_num⟩

/-- Discrepancy 11 (`main.tex` l. 471, Eq. (25)): for `discreteSeedSol`
(`IsPlebanskiSolOn discreteSeedSol Set.univ`) and `discreteTransformedSol`
(`IsPlebanskiSolOn discreteTransformedSol {x : Fin 4 → ℝ | 0 < x 0}`), which satisfy the
intended `IsDiscreteLinearSystemOn discreteSeedSol discreteTransformedSol {x | 0 < x 0}`,
the literal second equation printed at line 471 with `\tilde{v}_{\bar{y}}` on the LHS fails
at `vec4 1 0 0 0` (`1 ≠ 0`). -/
theorem disproof_discrete_fsai_471 :
    vec4 1 0 0 0 ∈ {x : Fin 4 → ℝ | 0 < x 0} ∧
      IsPlebanskiSolOn discreteSeedSol Set.univ ∧
      IsPlebanskiSolOn discreteTransformedSol {x : Fin 4 → ℝ | 0 < x 0} ∧
      IsDiscreteLinearSystemOn discreteSeedSol discreteTransformedSol {x : Fin 4 → ℝ | 0 < x 0} ∧
      pderivYBar discreteTransformedSol (vec4 1 0 0 0) ≠
        -(eulerOp (pderivZ discreteSeedSol) (vec4 1 0 0 0)) *
          pderivY (pderivZBar discreteTransformedSol) (vec4 1 0 0 0) +
        eulerOp (pderivY discreteSeedSol) (vec4 1 0 0 0) *
          pderivZ (pderivZBar discreteTransformedSol) (vec4 1 0 0 0) +
        eulerOp (pderivZBar discreteTransformedSol) (vec4 1 0 0 0) := by
  let x₀ := vec4 1 0 0 0
  let U : Set (Fin 4 → ℝ) := {x : Fin 4 → ℝ | 0 < x 0}
  have hx₀ : x₀ ∈ U := by simp [U, x₀, vec4_zero]
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_apply 0)
  have hseed (u : Fin 4 → ℝ) :
      pderiv 0 discreteSeedSol u = u 2 + 2 * u 0 * u 3 ∧ pderiv 1 discreteSeedSol u = u 3 := by
    have hp := da_proj u
    have hd := ((hp 0).fun_mul (hp 2)).fun_add ((hp 1).fun_mul (hp 3)) |>.fun_add
      (((hp 0).fun_pow 2).fun_mul (hp 3))
    rw [← discreteSeedSol_eq] at hd
    exact ⟨pderiv_upd hd (by simpa [discreteSeedSol_eq, Function.update_apply] using
        ((((hasDerivAt_id' (u 0)).mul_const (u 2)).add_const (u 1 * u 3)).fun_add
          ((hasDerivAt_pow 2 (u 0)).mul_const (u 3))).congr_deriv (by ring)),
      pderiv_upd hd (by simpa [discreteSeedSol_eq, Function.update_apply] using
        ((((hasDerivAt_id' (u 1)).mul_const (u 3)).const_add (u 0 * u 2)).add_const
          (u 0 ^ 2 * u 3)).congr_deriv (by ring))⟩
  have htr : ∀ u ∈ U, pderiv 2 discreteTransformedSol u = u 0 ∧
      pderiv 3 discreteTransformedSol u = u 1 - 2 * u 0 * u 3 * Real.log (u 0) := by
    intro u (hu : 0 < u 0); have hp := da_proj u
    have hd := ((hp 0).fun_mul (hp 2)).fun_add ((hp 1).fun_mul (hp 3)) |>.fun_sub
      (((hp 0).fun_mul ((hp 3).fun_pow 2)).fun_mul ((hp 0).log hu.ne'))
    rw [← discreteTransformedSol_eq] at hd
    refine ⟨pderiv_upd hd ?_, pderiv_upd hd ?_⟩
    · simpa [discreteTransformedSol_eq, Function.update_apply] using
        ((((hasDerivAt_id' (u 2)).const_mul (u 0)).add_const (u 1 * u 3)).sub_const
          (u 0 * u 3 ^ 2 * Real.log (u 0))).congr_deriv (by ring)
    · have hd3 : HasDerivAt (fun t ↦ u 0 * u 2 + u 1 * t - u 0 * t ^ 2 * Real.log (u 0))
          (u 1 - 2 * u 0 * u 3 * Real.log (u 0)) (u 3) :=
        ((((hasDerivAt_id' (u 3)).const_mul (u 1)).const_add (u 0 * u 2)).fun_sub
          (((hasDerivAt_pow 2 (u 3)).const_mul (u 0)).mul_const (Real.log (u 0)))).congr_deriv
          (by ring)
      simpa [discreteTransformedSol_eq, Function.update_apply] using hd3
  have hp0 := da_proj x₀
  have hEOZ : eulerOp (pderivZ discreteSeedSol) x₀ = 0 := by
    rw [eulerOp_def, pderivY_eq, pderivZ_eq, pderivZ_eq,
      pderiv_congr_on isOpen_univ (fun u _ ↦ (hseed u).2) (Set.mem_univ x₀) 0,
      pderiv_congr_on isOpen_univ (fun u _ ↦ (hseed u).2) (Set.mem_univ x₀) 1,
      pderiv_proj, pderiv_proj]; simp
  have hEOY : eulerOp (pderivY discreteSeedSol) x₀ = 0 := by
    have h2x := (differentiableAt_const (2 : ℝ)).fun_mul (hp0 0)
    rw [eulerOp_def, pderivY_eq, pderivZ_eq, pderivY_eq,
      pderiv_congr_on isOpen_univ (fun u _ ↦ (hseed u).1) (Set.mem_univ x₀) 0,
      pderiv_congr_on isOpen_univ (fun u _ ↦ (hseed u).1) (Set.mem_univ x₀) 1,
      pderiv_add (hp0 2) (h2x.fun_mul (hp0 3)) 0, pderiv_add (hp0 2) (h2x.fun_mul (hp0 3)) 1,
      pderiv_mul h2x (hp0 3) 0, pderiv_mul h2x (hp0 3) 1, pderiv_proj, pderiv_proj, pderiv_proj]
    simp [x₀, vec4_zero, vec4_three]
  have hZB (i : Fin 4) : pderiv i (pderivZBar discreteTransformedSol) x₀ =
      (if (1 : Fin 4) = i then 1 else 0) -
        (2 * x₀ 0 * x₀ 3 * ((if (0 : Fin 4) = i then 1 else 0) / x₀ 0) +
          (2 * x₀ 0 * (if (3 : Fin 4) = i then 1 else 0) +
            2 * (if (0 : Fin 4) = i then 1 else 0) * x₀ 3) * Real.log (x₀ 0)) := by
    have h3 : ∀ u ∈ U, pderivZBar discreteTransformedSol u =
        u 1 - 2 * u 0 * u 3 * Real.log (u 0) :=
      fun u hu ↦ by rw [pderivZBar_eq]; exact (htr u hu).2
    have h2x := (differentiableAt_const (2 : ℝ)).fun_mul (hp0 0)
    rw [pderiv_congr_on hU h3 hx₀ i,
      pderiv_sub (hp0 1) ((h2x.fun_mul (hp0 3)).fun_mul ((hp0 0).log hx₀.ne')) i,
      pderiv_mul (h2x.fun_mul (hp0 3)) ((hp0 0).log hx₀.ne') i,
      pderiv_mul h2x (hp0 3) i, pderiv_const_mul 2 (hp0 0) i, pderiv_log (hp0 0) hx₀.ne' i,
      pderiv_proj, pderiv_proj, pderiv_proj]
  have hEOZB : eulerOp (pderivZBar discreteTransformedSol) x₀ = 0 := by
    rw [eulerOp_def, pderivY_eq, pderivZ_eq, hZB 0, hZB 1]
    simp [x₀, vec4_zero, vec4_one, vec4_three]
  have hYB : pderivYBar discreteTransformedSol x₀ = 1 := by
    rw [pderivYBar_eq, (htr x₀ hx₀).1]; simp [x₀, vec4_zero]
  refine ⟨hx₀, isPlebanskiSolOn_discreteSeedSol, isPlebanskiSolOn_discreteTransformedSol,
    isDiscreteLinearSystemOn_discretePair, ?_⟩
  rw [hYB, hEOZ, hEOY, hEOZB]; norm_num

end Papers.arxiv_0903_4440
