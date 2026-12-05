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
public import Papers.arxiv_0903_4440.HodographCoordinates
public import Papers.arxiv_0903_4440.IntegralFormAndGR3
public import Papers.arxiv_0903_4440.ParticularBarIndep6A
public import Papers.arxiv_0903_4440.ParticularSolutions6B
public import Papers.arxiv_0903_4440.AppendixSolution
public import Papers.arxiv_0903_4440.JointWitnesses

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Particular Solution and Appendix Hodograph Witnesses for `arXiv:0903.4440v1`

Provides genuine non-degenerate smooth witnesses on open domains under standard Lean axioms for:
1. Section 6.1--6.2 particular solution witnesses (`barAnsatzEx_isPlebanskiSolOn`,
   `sepTransport_theta_ex`, `sepTransport_and_gr2A_joint_witness`).
2. Negative-branch separable-transport witness (`sepTransportNegDom`, `sepTransportNegEx`,
   `sepTransport_neg_branch_witness`) instantiating `plebanskiDet_sepTransport` at
   `(s = -1, sQ = 1)` with literal `y z = -Q_D` and $\Delta_\theta < 0$.
3. Appendix hodograph witness (`appR`, `appThetaX`, `appHodoA`, `appY`, `appDeltaH`, `appRH`,
   `isExpBarParamOn_appSol`, `isFirstOrderRDSystemOn_appSol`, `isFirstOrderSystemI_appSol`,
   `appSol_hodograph_witness`) instantiating `hodograph_exp_neg_R_of_sol` on `appSol` over all of
   `appMatchDom`.
-/

public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Private calculus helpers -/

private lemma cd_proj {n : ℕ} {m : ℕ∞ω} (i : Fin n) :
    ContDiff ℝ m (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma da_proj {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u i) x :=
  differentiableAt_pi.mp differentiableAt_id i

private lemma da_comp {m n : ℕ} {F : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (g x))
    (hg : ∀ j, DifferentiableAt ℝ (fun u ↦ g u j) x) :
    DifferentiableAt ℝ (fun u ↦ F (g u)) x :=
  hF.comp x (differentiableAt_pi.mpr hg)

private lemma da_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f u / g u) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hne)

private lemma da_div_c {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : DifferentiableAt ℝ (fun u ↦ f u / c) x := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

private lemma da_rpow_c {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (p : ℝ)
    (hf : DifferentiableAt ℝ f x) (hx : 0 < f x) :
    DifferentiableAt ℝ (fun y ↦ f y ^ p) x := by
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
  have hpi : HasFDerivAt (fun t ↦ Function.update x i t)
      (ContinuousLinearMap.pi fun j ↦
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
  have hp0 := (cd_proj (n := 4) (m := ∞) 0).contDiffOn (s := simDomain)
  have hp1 := (cd_proj (n := 4) (m := ∞) 1).contDiffOn (s := simDomain)
  exact (hp1.div hp0 fun _ hx ↦ hx.1.ne').log fun _ hx ↦ (div_pos hx.2 hx.1).ne'

private lemma da_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) : DifferentiableAt ℝ simLogD x := by
  rw [show simLogD = fun u ↦ Real.log (u 1 / u 0) from funext simLogD_def]
  exact (da_div (da_proj x 1) (da_proj x 0) hx.1.ne').log (div_pos hx.2 hx.1).ne'

private lemma pderiv_simLogD_ex {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i simLogD x = if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0 := by
  rw [show simLogD = fun u ↦ Real.log (u 1 / u 0) from funext simLogD_def,
    pderiv_log (da_div (da_proj x 1) (da_proj x 0) hx.1.ne') (div_pos hx.2 hx.1).ne' i,
    pderiv_div (da_proj x 1) (da_proj x 0) hx.1.ne' i, pderiv_proj, pderiv_proj]
  have hx0 := hx.1.ne'; have hx1 := hx.2.ne'
  fin_cases i <;> simp <;> field_simp [hx0, hx1]

/-! ### Part 1: Ported Section 6.1--6.2 particular solution witnesses -/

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

/-- Joint non-vacuity of `barAnsatz 1 X_shear g θ` on `simDomain` with `θ(y, z) = y z` and
`g(θ, D) = θ e^D`. -/
theorem barAnsatzEx_isPlebanskiSolOn :
    let θ : (Fin 2 → ℝ) → ℝ := fun p ↦ p 0 * p 1
    let g : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 * Real.exp (q 1)
    IsPlebanskiSolOn (barAnsatz 1 X_shear g θ) simDomain := by
  intro θ g
  refine isPlebanskiSolOn_barAnsatz_of_mongeAmpere isOpen_simDomain isOpen_univ isOpen_univ
    Set.Subset.rfl cd_expProd (contDiff_X_shear.contDiffOn.of_le (by simp))
    (fun u _ ↦ (da_proj _ 0).fun_mul (da_proj _ 1))
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    (fun u _ ↦ by rw [(pderiv_expProd _).1]; exact Real.exp_pos _)
    (fun u _ ↦ by
      rw [(pderiv_expProd _).1, (pderiv_expProd _).2, mul_div_cancel_right₀ _ (Real.exp_ne_zero _),
        barSimCoords_zero]; rfl)
    isMongeAmpereSimSolOn_X_shear.1

/-- Explicit $\theta$ potential for `sepTransportExample`, realizing `IsPlebanskiSolOn`,
`IsExpBarParamOn`, and `IsFirstOrderRDSystemOn` jointly on `sepTransportDomain`. -/
noncomputable def sepTransport_theta_ex (x : Fin 4 → ℝ) : ℝ :=
  -(sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0)
      (coord3 (x 0 * x 1) (x 2) (x 3)) + x 0 * x 1 * simLogD x)

lemma sepTransport_theta_ex_def :
    sepTransport_theta_ex = fun x : Fin 4 → ℝ ↦
      -(sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0)
        (coord3 (x 0 * x 1) (x 2) (x 3)) + x 0 * x 1 * simLogD x) :=
  funext fun _ ↦ by rw [sepTransport_theta_ex]

@[simp] lemma sepTransport_theta_ex_apply (x : Fin 4 → ℝ) :
    sepTransport_theta_ex x =
      -(sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0)
        (coord3 (x 0 * x 1) (x 2) (x 3)) + x 0 * x 1 * simLogD x) := by
  rw [sepTransport_theta_ex]

private lemma sepSumTheta_contDiff {P3 : (Fin 3 → ℝ) → ℝ} (hP3 : ContDiff ℝ ∞ P3)
    {Q : (Fin 2 → ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q) :
    ContDiffOn ℝ 3 (sepSumTheta P3 Q) Set.univ := by
  rw [sepSumTheta_def]
  have hp := fun i : Fin 4 ↦ cd_proj (n := 4) (m := ∞) i
  have hc3 : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ coord3 (p 0) (p 2) (p 3)) :=
    contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact hp 0; exact hp 2; exact hp 3]
  have hc2 : ContDiff ℝ ∞ (fun p : Fin 4 → ℝ ↦ coord2 (p 0) (p 1)) :=
    contDiff_pi.mpr fun j ↦ by fin_cases j <;> [exact hp 0; exact hp 1]
  exact ((hP3.fun_comp hc3).add (hQ.fun_comp hc2)).contDiffOn.of_le (by simp)

private lemma pderiv_zero_sepSumTheta {P3 : (Fin 3 → ℝ) → ℝ} (hP3 : ContDiff ℝ ∞ P3)
    {Q : (Fin 2 → ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q) (p : Fin 4 → ℝ) :
    pderiv 0 (sepSumTheta P3 Q) p =
      pderiv 0 P3 (coord3 (p 0) (p 2) (p 3)) + pderiv 0 Q (coord2 (p 0) (p 1)) := by
  have harg3 (j : Fin 3) :
      DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ coord3 (u 0) (u 2) (u 3) j) p := by
    fin_cases j <;> [exact da_proj p 0; exact da_proj p 2; exact da_proj p 3]
  have harg2 (j : Fin 2) :
      DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ coord2 (u 0) (u 1) j) p := by
    fin_cases j <;> [exact da_proj p 0; exact da_proj p 1]
  rw [sepSumTheta_def, pderiv_add (da_comp (hP3.differentiable (by simp) _) harg3)
      (da_comp (hQ.differentiable (by simp) _) harg2) 0,
    pderiv_comp_three (hP3.differentiable (by simp) _) harg3 0,
    pderiv_comp_two (hQ.differentiable (by simp) _) harg2 0]
  simp only [coord3_zero, coord3_one, coord3_two, coord2_zero, coord2_one, pderiv_proj,
    ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero]

/-- Joint non-vacuity of `IsPlebanskiSolOn`, `IsExpBarParamOn`, `IsFirstOrderRDSystemOn`,
`IsGR2AAt`, and `IsGR2ASignedAt (-1)` via `sepTransportExample` and `sepSumTheta`. -/
theorem sepTransport_and_gr2A_joint_witness :
    let w : (Fin 4 → ℝ) → ℝ := fun x ↦
      Real.exp (-(x 0 * x 1) / 2) * x 3 + Real.exp (x 0 * x 1 / 2) * x 2 + simLogD x
    let R : (Fin 4 → ℝ) → ℝ := fun x ↦ Real.log (w x)
    let Δ : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    let P3 := sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0)
    let Q2 : (Fin 2 → ℝ) → ℝ := fun q ↦ q 0 * q 1
    let Q2neg : (Fin 2 → ℝ) → ℝ := fun q ↦ -(q 0 * q 1)
    IsPlebanskiSolOn sepTransportExample sepTransportDomain ∧
      IsExpBarParamOn sepTransportExample R Δ sepTransportDomain ∧
      IsFirstOrderRDSystemOn R Δ sepTransport_theta_ex sepTransportDomain ∧
      IsGR2AAt (sepSumTheta P3 Q2) (vec4 0 0 1 1) ∧
      IsGR2ASignedAt (-1) (sepSumTheta P3 Q2neg) (vec4 0 1 0 0) := by
  intro w R Δ P3 Q2 Q2neg
  have hw_pos : ∀ x ∈ sepTransportDomain, 0 < w x := fun x hx ↦ by
    simpa only [w, simLogD_def] using ((mem_sepTransportDomain_iff x).mp hx).2
  have hw_cont : ContDiffOn ℝ ∞ w sepTransportDomain := by
    have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := sepTransportDomain)
    exact ((((hp 0).mul (hp 1)).neg.div_const 2).exp.mul (hp 3)).add
      ((((hp 0).mul (hp 1)).div_const 2).exp.mul (hp 2)) |>.add
        (cd_simLogD.mono fun _ hu ↦ ((mem_sepTransportDomain_iff _).mp hu).1)
  have hP3 : ContDiff ℝ ∞ P3 := contDiff_sepTransportIntegral (cd_proj 0)
  have hP0 (u : Fin 3 → ℝ) :
      pderiv 0 P3 u = Real.exp (-u 0 / 2) * u 2 + Real.exp (u 0 / 2) * u 1 :=
    pderiv_zero_sepTransportIntegral (cd_proj 0) u
  have hwd {x : Fin 4 → ℝ} (hx : x ∈ sepTransportDomain) : DifferentiableAt ℝ w x :=
    (hw_cont.contDiffAt (isOpen_sepTransportDomain.mem_nhds hx)).differentiableAt (by simp)
  have hΔ_pd {x : Fin 4 → ℝ} (i : Fin 4) : pderiv i Δ x =
      x 0 * (if (1 : Fin 4) = i then 1 else 0) + (if (0 : Fin 4) = i then 1 else 0) * x 1 := by
    rw [show Δ = fun u : Fin 4 → ℝ ↦ u 0 * u 1 from rfl,
      pderiv_mul (da_proj x 0) (da_proj x 1) i, pderiv_proj, pderiv_proj]
  have hw_pd23 {x : Fin 4 → ℝ} (hx : x ∈ sepTransportDomain) :
      pderiv 2 w x = Real.exp (x 0 * x 1 / 2) ∧ pderiv 3 w x = Real.exp (-(x 0 * x 1) / 2) := by
    refine ⟨pderiv_upd (hwd hx) ?_, pderiv_upd (hwd hx) ?_⟩
    · simpa [w, simLogD_def, Function.update_apply] using
        (((hasDerivAt_id' (x 2)).const_mul (Real.exp (x 0 * x 1 / 2))).const_add
          (Real.exp (-(x 0 * x 1) / 2) * x 3)).add_const (Real.log (x 1 / x 0))
    · simpa [w, simLogD_def, Function.update_apply] using
        (((hasDerivAt_id' (x 3)).const_mul (Real.exp (-(x 0 * x 1) / 2))).add_const
          (Real.exp (x 0 * x 1 / 2) * x 2)).add_const (Real.log (x 1 / x 0))
  have hexp_bar : IsExpBarParamOn sepTransportExample R Δ sepTransportDomain := by
    rw [isExpBarParamOn_iff]; intro x hx
    have hwp := hw_pos x hx; have hw32 := da_rpow_c ((3 : ℝ) / 2) (hwd hx) hwp
    have hex_eq : sepTransportExample = fun u ↦ (2 / 3 : ℝ) * w u ^ ((3 : ℝ) / 2) := funext
      fun u ↦ by simp only [sepTransportExample_apply, w, simLogD_def]
    have hw_sqrt : Real.exp (R x / 2) = Real.sqrt (w x) := by
      rw [show R x / 2 = Real.log (w x) * (1 / 2) by simp only [R]; ring, Real.exp_mul,
        Real.exp_log hwp, ← Real.sqrt_eq_rpow]
    have hp2 : pderivYBar sepTransportExample x = Real.exp (x 0 * x 1 / 2) * Real.sqrt (w x) := by
      rw [pderivYBar_eq, hex_eq, pderiv_const_mul (2 / 3 : ℝ) hw32 2,
        pderiv_rpow_const ((3 : ℝ) / 2) (hwd hx) hwp 2, (hw_pd23 hx).1,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
    have hp3 : pderivZBar sepTransportExample x =
        Real.exp (-(x 0 * x 1) / 2) * Real.sqrt (w x) := by
      rw [pderivZBar_eq, hex_eq, pderiv_const_mul (2 / 3 : ℝ) hw32 3,
        pderiv_rpow_const ((3 : ℝ) / 2) (hwd hx) hwp 3, (hw_pd23 hx).2,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]; ring
    exact ⟨hp2.trans (by rw [add_div, Real.exp_add, hw_sqrt, mul_comm]),
      hp3.trans (by rw [sub_div, Real.exp_sub, hw_sqrt, div_eq_mul_inv (Real.sqrt (w x)),
        ← Real.exp_neg, mul_comm, show -(Δ x / 2) = -(x 0 * x 1) / 2 by dsimp only [Δ]; ring])⟩
  have hfsi_rd : IsFirstOrderRDSystemOn R Δ sepTransport_theta_ex sepTransportDomain := by
    rw [isFirstOrderRDSystemOn_iff]
    intro x hx
    have hxsim := ((mem_sepTransportDomain_iff x).mp hx).1
    have hwp := hw_pos x hx; have hx0ne := hxsim.1.ne'; have hx1ne := hxsim.2.ne'
    have hΔd := (da_proj x 0).fun_mul (da_proj x 1)
    have hθ_step (i : Fin 4) (hi : i = 0 ∨ i = 1) : pderiv i sepTransport_theta_ex x =
        -(pderiv 0 P3 (coord3 (x 0 * x 1) (x 2) (x 3)) * pderiv i Δ x +
          (pderiv i Δ x * simLogD x + Δ x * pderiv i simLogD x)) := by
      have harg (j : Fin 3) : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦
          coord3 (u 0 * u 1) (u 2) (u 3) j) x := by
        fin_cases j <;> [exact hΔd; exact da_proj x 2; exact da_proj x 3]
      have hPc := da_comp (hP3.differentiable (by simp) _) harg
      rw [sepTransport_theta_ex_def,
        pderiv_neg (fun u ↦ P3 (coord3 (u 0 * u 1) (u 2) (u 3)) + Δ u * simLogD u) i x,
        pderiv_add hPc (hΔd.fun_mul (da_simLogD hxsim)) i, pderiv_mul hΔd (da_simLogD hxsim) i,
        pderiv_comp_three (hP3.differentiable (by simp) _) harg i]
      simp only [coord3_zero, coord3_one, coord3_two, pderiv_proj]
      rcases hi with rfl | rfl <;> simp [Δ] <;> ring
    have hθ0 : pderivY sepTransport_theta_ex x = -(x 1 * w x - x 1) := by
      rw [pderivY_eq, hθ_step 0 (Or.inl rfl), hΔ_pd 0, pderiv_simLogD_ex hxsim 0, hP0]
      simp only [coord3_zero, coord3_one, coord3_two, Fin.reduceEq, ↓reduceIte, mul_zero]
      dsimp only [Δ, w]; field_simp [hx0ne]; ring
    have hθ1 : pderivZ sepTransport_theta_ex x = -(x 0 * w x + x 0) := by
      rw [pderivZ_eq, hθ_step 1 (Or.inr rfl), hΔ_pd 1, pderiv_simLogD_ex hxsim 1, hP0]
      simp only [coord3_zero, coord3_one, coord3_two, Fin.reduceEq, ↓reduceIte]
      dsimp only [Δ, w]; field_simp [hx1ne]; ring
    have hw0 : pderiv 0 w x = Real.exp (-(x 0 * x 1) / 2) * (-(x 1 / 2)) * x 3 +
        Real.exp (x 0 * x 1 / 2) * (x 1 / 2) * x 2 - (x 0)⁻¹ := by
      refine pderiv_upd (hwd hx) ?_
      have hd0p := ((hasDerivAt_id' (x 0)).mul_const (x 1)).div_const 2
      have hd0m := ((hasDerivAt_id' (x 0)).mul_const (x 1)).fun_neg.div_const 2
      have hlog0 := ((hasDerivAt_const (x 0) (x 1)).fun_div (hasDerivAt_id' (x 0)) hx0ne).log
        (div_pos hxsim.2 hxsim.1).ne'
      simpa [w, simLogD_def, Function.update_apply] using
        (((hd0m.exp.mul_const (x 3)).fun_add (hd0p.exp.mul_const (x 2))).fun_add hlog0).congr_deriv
          (by field_simp [hx0ne]; ring)
    have hw1 : pderiv 1 w x = Real.exp (-(x 0 * x 1) / 2) * (-(x 0 / 2)) * x 3 +
        Real.exp (x 0 * x 1 / 2) * (x 0 / 2) * x 2 + (x 1)⁻¹ := by
      refine pderiv_upd (hwd hx) ?_
      have hd1p := ((hasDerivAt_id' (x 1)).const_mul (x 0)).div_const 2
      have hd1m := ((hasDerivAt_id' (x 1)).const_mul (x 0)).fun_neg.div_const 2
      have hlog1 := ((hasDerivAt_id' (x 1)).div_const (x 0)).log (div_pos hxsim.2 hxsim.1).ne'
      simpa [w, simLogD_def, Function.update_apply] using
        (((hd1m.exp.mul_const (x 3)).fun_add (hd1p.exp.mul_const (x 2))).fun_add hlog1).congr_deriv
          (by field_simp [hx1ne])
    have hR_pd (i : Fin 4) : pderiv i R x = pderiv i w x / w x := by
      rw [show R = fun u ↦ Real.log (w u) from rfl, pderiv_log (hwd hx) hwp.ne' i]
    exact ⟨by
        rw [pderivY_eq R, pderivZ_eq R, hR_pd 0, hR_pd 1, hθ0, hθ1, hw0, hw1]
        field_simp [hwp.ne', hx0ne, hx1ne]; ring,
      by rw [pderivY_eq Δ, pderivZ_eq Δ, hΔ_pd 0, hΔ_pd 1, hθ0, hθ1]; simp; ring⟩
  have hQ2_cd : ContDiff ℝ ∞ Q2 := (cd_proj (n := 2) (m := ∞) 0).mul (cd_proj (n := 2) (m := ∞) 1)
  have hgr2a_pos : IsGR2AAt (sepSumTheta P3 Q2) (vec4 0 0 1 1) := by
    have hpos0 : 0 < pderiv 0 (sepSumTheta P3 Q2) (vec4 0 0 1 1) := by
      rw [pderiv_zero_sepSumTheta hP3 hQ2_cd, hP0, (pderiv_prod2 _).1]
      simp [coord3_zero, coord3_one, coord3_two, coord2_one]
    exact (isGR2At_iff_isGR2AAt_pos isOpen_univ (sepSumTheta_contDiff hP3 hQ2_cd)
      (Set.mem_univ _) hpos0).mp
      (isGR2At_sepSumTheta_sepTransportIntegral (cd_proj (n := 2) (m := 2) 0) isOpen_univ
        (hQ2_cd.contDiffOn.of_le (by simp)) (p := vec4 0 0 1 1) (Set.mem_univ _))
  have hgr2a_neg : IsGR2ASignedAt (-1) (sepSumTheta P3 Q2neg) (vec4 0 1 0 0) := by
    have hneg0 : pderiv 0 (sepSumTheta P3 Q2neg) (vec4 0 1 0 0) < 0 := by
      rw [pderiv_zero_sepSumTheta hP3 hQ2_cd.neg, hP0,
        show (fun x ↦ -Q2 x) = fun u : Fin 2 → ℝ ↦ -(u 0 * u 1) from rfl,
        pderiv_neg, (pderiv_prod2 _).1]
      simp [coord3_zero, coord3_one, coord3_two, coord2_one]
    exact (isGR2At_iff_isGR2AAt_neg isOpen_univ (sepSumTheta_contDiff hP3 hQ2_cd.neg)
      (Set.mem_univ _) hneg0).mp
      (isGR2At_sepSumTheta_sepTransportIntegral (cd_proj (n := 2) (m := 2) 0) isOpen_univ
        (hQ2_cd.neg.contDiffOn.of_le (by simp)) (p := vec4 0 1 0 0) (Set.mem_univ _))
  exact ⟨isPlebanskiSolOn_sepTransportExample, hexp_bar, hfsi_rd, hgr2a_pos, hgr2a_neg⟩

/-! ### Part 2: Negative-branch separable-transport witness (`(s = -1, sQ = 1)`) -/

/-- Open domain for the negative-branch separable-transport solution `sepTransportNegEx`. -/
def sepTransportNegDom : Set (Fin 4 → ℝ) :=
  {x ∈ simDomain |
    0 < simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2}

lemma sepTransportNegDom_def :
    sepTransportNegDom =
      {x ∈ simDomain |
        0 < simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2} := by
  rw [sepTransportNegDom]

@[simp] lemma mem_sepTransportNegDom_iff (x : Fin 4 → ℝ) :
    x ∈ sepTransportNegDom ↔
      x ∈ simDomain ∧
        0 < simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2 := by
  rw [sepTransportNegDom]; rfl

private noncomputable def sepNegBase (x : Fin 4 → ℝ) : ℝ :=
  simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2

private lemma sepNegBase_def :
    sepNegBase = fun x : Fin 4 → ℝ ↦
      simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2 :=
  rfl

private lemma contDiffOn_sepNegBase : ContDiffOn ℝ ∞ sepNegBase simDomain := by
  rw [sepNegBase_def]
  have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := simDomain)
  exact (cd_simLogD.sub ((((hp 0).mul (hp 1)).neg.div_const 2).exp.mul (hp 3))).sub
    ((((hp 0).mul (hp 1)).div_const 2).exp.mul (hp 2))

/-- `sepTransportNegDom` is open in $\mathbb{R}^4$. -/
theorem isOpen_sepTransportNegDom : IsOpen sepTransportNegDom := by
  rw [sepTransportNegDom_def]
  exact contDiffOn_sepNegBase.continuousOn.isOpen_inter_preimage isOpen_simDomain isOpen_Ioi

/-- `vec4 1 2 0 0` lies in `sepTransportNegDom`. -/
theorem vec4_mem_sepTransportNegDom : vec4 1 2 0 0 ∈ sepTransportNegDom := by
  rw [mem_sepTransportNegDom_iff, mem_simDomain_iff]
  simp only [vec4_zero, vec4_one, vec4_two, vec4_three, simLogD_def, mul_zero, sub_zero]
  refine ⟨⟨by norm_num, by norm_num⟩, Real.log_pos (by norm_num)⟩

/-- Explicit negative-branch separable-transport solution
$v = -\frac{2}{3}(\ln(z/y) - e^{-yz/2}\bar{z} - e^{yz/2}\bar{y})^{3/2}$. -/
noncomputable def sepTransportNegEx (x : Fin 4 → ℝ) : ℝ :=
  -(2 / 3 : ℝ) *
    (simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2) ^
      ((3 : ℝ) / 2)

lemma sepTransportNegEx_def :
    sepTransportNegEx = fun x : Fin 4 → ℝ ↦
      -(2 / 3 : ℝ) *
        (simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2) ^
          ((3 : ℝ) / 2) :=
  funext fun _ ↦ by rw [sepTransportNegEx]

@[simp] lemma sepTransportNegEx_apply (x : Fin 4 → ℝ) :
    sepTransportNegEx x =
      -(2 / 3 : ℝ) *
        (simLogD x - Real.exp (-(x 0 * x 1) / 2) * x 3 - Real.exp (x 0 * x 1 / 2) * x 2) ^
          ((3 : ℝ) / 2) := by
  rw [sepTransportNegEx]

/-- `sepTransportNegEx` is $C^\infty$ on `sepTransportNegDom`. -/
theorem contDiffOn_sepTransportNegEx : ContDiffOn ℝ ∞ sepTransportNegEx sepTransportNegDom := by
  rw [sepTransportNegEx_def]
  exact contDiffOn_const.mul (cd_rpow_c ((3 : ℝ) / 2)
    (contDiffOn_sepNegBase.mono fun _ hx ↦ ((mem_sepTransportNegDom_iff _).mp hx).1)
    fun _ hx ↦ ((mem_sepTransportNegDom_iff _).mp hx).2)

/-- Negative-branch `(s = -1, sQ = 1)` witness: `sepTransportNegEx` solves the Plebański
equation on `sepTransportNegDom` via `plebanskiDet_sepTransport` with literal $y z = -Q_D$,
$\Delta_\theta < 0$, and `IsGR2ASignedAt (-1)` at `vec4 2 (Real.log 2) 0 0`. -/
theorem sepTransport_neg_branch_witness :
    let P3 := sepTransportIntegral (fun q : Fin 2 → ℝ ↦ q 0)
    let Q2 : (Fin 2 → ℝ) → ℝ := fun q ↦ -(q 0 * q 1)
    let Δ : (Fin 4 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    IsPlebanskiSolOn sepTransportNegEx sepTransportNegDom ∧
      (∀ x ∈ sepTransportNegDom,
        pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
          pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))) < 0 ∧
        pderivYBar sepTransportNegEx x =
          Real.exp (Δ x / 2) * Real.sqrt (-(pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
            pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))))) ∧
        pderivZBar sepTransportNegEx x =
          Real.exp (-Δ x / 2) * Real.sqrt (-(pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
            pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))))) ∧
        x 0 * x 1 = -pderiv 1 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0)))) ∧
      IsGR2ASignedAt (-1) (sepSumTheta P3 Q2) (vec4 2 (Real.log 2) 0 0) := by
  intro P3 Q2 Δ
  have hP3 : ContDiff ℝ ∞ P3 := contDiff_sepTransportIntegral (cd_proj 0)
  have hP0 (u : Fin 3 → ℝ) :
      pderiv 0 P3 u = Real.exp (-u 0 / 2) * u 2 + Real.exp (u 0 / 2) * u 1 :=
    pderiv_zero_sepTransportIntegral (cd_proj 0) u
  have hQ2_cd : ContDiff ℝ ∞ Q2 :=
    ((cd_proj (n := 2) (m := ∞) 0).mul (cd_proj (n := 2) (m := ∞) 1)).neg
  have hQ0 (q : Fin 2 → ℝ) : pderiv 0 Q2 q = -q 1 := by
    rw [show Q2 = fun u : Fin 2 → ℝ ↦ -(u 0 * u 1) from rfl, pderiv_neg, (pderiv_prod2 q).1]
  have hQ1 (q : Fin 2 → ℝ) : pderiv 1 Q2 q = -q 0 := by
    rw [show Q2 = fun u : Fin 2 → ℝ ↦ -(u 0 * u 1) from rfl, pderiv_neg, (pderiv_prod2 q).2]
  have hneg_sum (x : Fin 4 → ℝ) :
      -(pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
          pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0)))) = sepNegBase x := by
    rw [hP0, hQ0]; simp [Δ, sepNegBase, simLogD_def]; ring
  have hpt : ∀ x ∈ sepTransportNegDom,
      pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
        pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))) < 0 ∧
      pderivYBar sepTransportNegEx x =
        Real.exp (Δ x / 2) * Real.sqrt (-(pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
          pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))))) ∧
      pderivZBar sepTransportNegEx x =
        Real.exp (-Δ x / 2) * Real.sqrt (-(pderiv 0 P3 (coord3 (Δ x) (x 2) (x 3)) +
          pderiv 0 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))))) ∧
      x 0 * x 1 = -pderiv 1 Q2 (coord2 (Δ x) (Real.log (x 1 / x 0))) := by
    intro x hx
    have hpos : 0 < sepNegBase x := ((mem_sepTransportNegDom_iff x).mp hx).2
    have hdw : DifferentiableAt ℝ sepNegBase x :=
      (contDiffOn_sepNegBase.contDiffAt
        (isOpen_simDomain.mem_nhds ((mem_sepTransportNegDom_iff x).mp hx).1)).differentiableAt
          (by simp)
    have hex_eq : sepTransportNegEx = fun u ↦ -(2 / 3 : ℝ) * sepNegBase u ^ ((3 : ℝ) / 2) :=
      funext fun u ↦ by simp only [sepTransportNegEx_apply, sepNegBase]
    have hpow : DifferentiableAt ℝ (fun u ↦ sepNegBase u ^ ((3 : ℝ) / 2)) x :=
      da_rpow_c ((3 : ℝ) / 2) hdw hpos
    have hpd2 : pderiv 2 sepNegBase x = -Real.exp (x 0 * x 1 / 2) := pderiv_upd hdw (by
      simpa [sepNegBase, simLogD_def, Function.update_apply] using
        (((hasDerivAt_const (x 2) (Real.log (x 1 / x 0) -
          Real.exp (-(x 0 * x 1) / 2) * x 3)).fun_sub
            ((hasDerivAt_id' (x 2)).const_mul (Real.exp (x 0 * x 1 / 2))))).congr_deriv
          (by ring))
    have hpd3 : pderiv 3 sepNegBase x = -Real.exp (-(x 0 * x 1) / 2) := pderiv_upd hdw (by
      simpa [sepNegBase, simLogD_def, Function.update_apply] using
        (((hasDerivAt_const (x 3) (Real.log (x 1 / x 0))).fun_sub
          ((hasDerivAt_id' (x 3)).const_mul (Real.exp (-(x 0 * x 1) / 2)))).sub_const
            (Real.exp (x 0 * x 1 / 2) * x 2)).congr_deriv (by ring))
    refine ⟨by linarith [hneg_sum x], ?_, ?_, by rw [hQ1]; simp [Δ]⟩
    · rw [pderivYBar_eq, hex_eq, pderiv_const_mul (-(2 / 3 : ℝ)) hpow 2,
        pderiv_rpow_const ((3 : ℝ) / 2) hdw hpos 2, hpd2,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hneg_sum x]
      dsimp only [Δ]; ring
    · rw [pderivZBar_eq, hex_eq, pderiv_const_mul (-(2 / 3 : ℝ)) hpow 3,
        pderiv_rpow_const ((3 : ℝ) / 2) hdw hpos 3, hpd3,
        show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hneg_sum x]
      dsimp only [Δ]; ring
  have hsol : IsPlebanskiSolOn sepTransportNegEx sepTransportNegDom := fun x hx ↦ by
    have h := plebanskiDet_sepTransport (v := sepTransportNegEx) (Δ := Δ) (P3 := P3) (Q2 := Q2)
      (s := -1) (sQ := 1) isOpen_sepTransportNegDom
      (fun _ hu ↦ ((mem_sepTransportNegDom_iff _).mp hu).1) isOpen_univ isOpen_univ
      ((cd_proj (n := 4) (m := 1) 0).mul (cd_proj (n := 4) (m := 1) 1)).contDiffOn
      (hP3.contDiffOn.of_le (by simp)) (hQ2_cd.contDiffOn.of_le (by simp)) (by norm_num)
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
      (fun u hu ↦ by linarith [(hpt u hu).1])
      (fun u hu ↦ by simpa only [neg_one_mul] using (hpt u hu).2.1)
      (fun u hu ↦ by simpa only [neg_one_mul] using (hpt u hu).2.2.1)
      (fun u hu ↦ by simpa only [neg_one_mul, neg_mul, one_mul] using (hpt u hu).2.2.2) hx
    linarith
  have hgr2a : IsGR2ASignedAt (-1) (sepSumTheta P3 Q2) (vec4 2 (Real.log 2) 0 0) := by
    have hneg0 : pderiv 0 (sepSumTheta P3 Q2) (vec4 2 (Real.log 2) 0 0) < 0 := by
      rw [pderiv_zero_sepSumTheta hP3 hQ2_cd, hP0, hQ0]
      simp only [coord3_zero, coord3_one, coord3_two, coord2_one, vec4_zero, vec4_one, vec4_two,
        vec4_three, mul_zero, add_zero, zero_add, neg_lt_zero]
      exact Real.log_pos (by norm_num)
    exact (isGR2At_iff_isGR2AAt_neg isOpen_univ (sepSumTheta_contDiff hP3 hQ2_cd)
      (Set.mem_univ _) hneg0).mp
      (isGR2At_sepSumTheta_sepTransportIntegral (cd_proj (n := 2) (m := 2) 0) isOpen_univ
        (hQ2_cd.contDiffOn.of_le (by simp)) (p := vec4 2 (Real.log 2) 0 0) (Set.mem_univ _))
  exact ⟨hsol, hpt, hgr2a⟩

/-! ### Part 3: Appendix hodograph witness instantiating `hodograph_exp_neg_R_of_sol` -/

/-- Appendix exponential variable $R(x) = \Delta(x) + \ln(y z + \ln(z / y))$ on `appMatchDom`. -/
noncomputable def appR (x : Fin 4 → ℝ) : ℝ := appDelta x + Real.log (x 0 * x 1 + simLogD x)

lemma appR_def :
    appR = fun x ↦ appDelta x + Real.log (x 0 * x 1 + simLogD x) := funext fun _ ↦ by rw [appR]

@[simp] lemma appR_apply (x : Fin 4 → ℝ) :
    appR x = appDelta x + Real.log (x 0 * x 1 + simLogD x) := by rw [appR]

/-- Symmetry potential $\theta(x) = \Theta(\Delta(x), \ln(z / y), \bar{y}, \bar{z})$ on
`appMatchDom`. -/
noncomputable def appThetaX (x : Fin 4 → ℝ) : ℝ :=
  appTheta (vec4 (appDelta x) (simLogD x) (x 2) (x 3))

lemma appThetaX_def :
    appThetaX = fun x ↦ appTheta (vec4 (appDelta x) (simLogD x) (x 2) (x 3)) :=
  funext fun _ ↦ by rw [appThetaX]

@[simp] lemma appThetaX_apply (x : Fin 4 → ℝ) :
    appThetaX x = appTheta (vec4 (appDelta x) (simLogD x) (x 2) (x 3)) := by rw [appThetaX]

/-- Hodograph intermediate quantity $A(p) = \sqrt{(\ln(d)^2 + \bar{y}^2)/2 - \theta}$. -/
noncomputable def appHodoA (p : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((Real.log (p 1) ^ 2 + p 2 ^ 2) / 2 - p 0)

lemma appHodoA_def :
    appHodoA = fun p ↦ Real.sqrt ((Real.log (p 1) ^ 2 + p 2 ^ 2) / 2 - p 0) :=
  funext fun _ ↦ by rw [appHodoA]

@[simp] lemma appHodoA_apply (p : Fin 4 → ℝ) :
    appHodoA p = Real.sqrt ((Real.log (p 1) ^ 2 + p 2 ^ 2) / 2 - p 0) := by rw [appHodoA]

/-- Hodograph inverse coordinate $Y(p) = \sqrt{(A(p) - \ln d) / d}$. -/
noncomputable def appY (p : Fin 4 → ℝ) : ℝ :=
  Real.sqrt ((appHodoA p - Real.log (p 1)) / p 1)

lemma appY_def :
    appY = fun p ↦ Real.sqrt ((appHodoA p - Real.log (p 1)) / p 1) :=
  funext fun _ ↦ by rw [appY]

@[simp] lemma appY_apply (p : Fin 4 → ℝ) :
    appY p = Real.sqrt ((appHodoA p - Real.log (p 1)) / p 1) := by rw [appY]

/-- Hodograph representation $\Delta_h(p) = \ln(2 A(p) - \ln d - \bar{y})$. -/
noncomputable def appDeltaH (p : Fin 4 → ℝ) : ℝ :=
  Real.log (2 * appHodoA p - Real.log (p 1) - p 2)

lemma appDeltaH_def :
    appDeltaH = fun p ↦ Real.log (2 * appHodoA p - Real.log (p 1) - p 2) :=
  funext fun _ ↦ by rw [appDeltaH]

@[simp] lemma appDeltaH_apply (p : Fin 4 → ℝ) :
    appDeltaH p = Real.log (2 * appHodoA p - Real.log (p 1) - p 2) := by rw [appDeltaH]

/-- Hodograph representation $R_h(p) = \Delta_h(p) + \ln A(p)$. -/
noncomputable def appRH (p : Fin 4 → ℝ) : ℝ := appDeltaH p + Real.log (appHodoA p)

lemma appRH_def : appRH = fun p ↦ appDeltaH p + Real.log (appHodoA p) :=
  funext fun _ ↦ by rw [appRH]

@[simp] lemma appRH_apply (p : Fin 4 → ℝ) : appRH p = appDeltaH p + Real.log (appHodoA p) := by
  rw [appRH]

/-- `appSol` satisfies the exponential parameterization `IsExpBarParamOn appSol appR appDelta`
over all of `appMatchDom`. -/
theorem isExpBarParamOn_appSol : IsExpBarParamOn appSol appR appDelta appMatchDom := by
  rw [isExpBarParamOn_iff]
  intro x hx
  have hEpos : 0 < 2 * (x 0 * x 1) + simLogD x - x 2 := ((mem_appMatchDom_iff x).mp hx).2
  have hdom := appMatchDom_subset_appDom hx
  have hUpos : 0 < x 0 * x 1 + simLogD x := ((mem_appDom_iff x).mp hdom).2
  have hexpΔ : Real.exp (appDelta x) = 2 * (x 0 * x 1) + simLogD x - x 2 := by
    rw [appDelta_apply, Real.exp_log hEpos]
  have hsqrt : Real.exp (Real.log (x 0 * x 1 + simLogD x) / 2) =
      Real.sqrt (x 0 * x 1 + simLogD x) := by
    rw [Real.sqrt_eq_rpow, show Real.log (x 0 * x 1 + simLogD x) / 2 =
      Real.log (x 0 * x 1 + simLogD x) * (1 / 2) by ring, Real.exp_mul, Real.exp_log hUpos]
  refine ⟨?_, ?_⟩
  · rw [pderivYBar_appSol hdom, appR_apply,
      show (appDelta x + Real.log (x 0 * x 1 + simLogD x) + appDelta x) / 2 =
        appDelta x + Real.log (x 0 * x 1 + simLogD x) / 2 by ring,
      Real.exp_add, hexpΔ, hsqrt]
  · rw [pderivZBar_appSol hdom, appR_apply,
      show (appDelta x + Real.log (x 0 * x 1 + simLogD x) - appDelta x) / 2 =
        Real.log (x 0 * x 1 + simLogD x) / 2 by ring,
      hsqrt]

private lemma app_derivs {x : Fin 4 → ℝ} (hx : x ∈ appMatchDom) :
    DifferentiableAt ℝ appDelta x ∧ DifferentiableAt ℝ appR x ∧
      DifferentiableAt ℝ appThetaX x ∧
      pderivY appDelta x = (2 * x 1 - (x 0)⁻¹) / (2 * (x 0 * x 1) + simLogD x - x 2) ∧
      pderivZ appDelta x = (2 * x 0 + (x 1)⁻¹) / (2 * (x 0 * x 1) + simLogD x - x 2) ∧
      pderivY appR x = (2 * x 1 - (x 0)⁻¹) / (2 * (x 0 * x 1) + simLogD x - x 2) +
        (x 1 - (x 0)⁻¹) / (x 0 * x 1 + simLogD x) ∧
      pderivZ appR x = (2 * x 0 + (x 1)⁻¹) / (2 * (x 0 * x 1) + simLogD x - x 2) +
        (x 0 + (x 1)⁻¹) / (x 0 * x 1 + simLogD x) ∧
      pderivY appThetaX x = -2 * (x 0 * x 1 + simLogD x) * (x 1 - (x 0)⁻¹) -
        simLogD x * (x 0)⁻¹ ∧
      pderivZ appThetaX x = -2 * (x 0 * x 1 + simLogD x) * (x 0 + (x 1)⁻¹) +
        simLogD x * (x 1)⁻¹ := by
  have hEpos : 0 < 2 * (x 0 * x 1) + simLogD x - x 2 := ((mem_appMatchDom_iff x).mp hx).2
  have hdom := appMatchDom_subset_appDom hx
  have hUpos : 0 < x 0 * x 1 + simLogD x := ((mem_appDom_iff x).mp hdom).2
  have hxsim := appDom_subset_simDomain hdom
  have hdlog := da_simLogD hxsim
  have hmul01 := (da_proj x 0).fun_mul (da_proj x 1)
  have hdU : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x :=
    hmul01.fun_add hdlog
  have hdE : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ 2 * (u 0 * u 1) + simLogD u - u 2) x :=
    ((hmul01.const_mul 2).fun_add hdlog).fun_sub (da_proj x 2)
  have hdΔ : DifferentiableAt ℝ appDelta x := by
    rw [appDelta_def]; exact hdE.log hEpos.ne'
  have hdR : DifferentiableAt ℝ appR x := by
    rw [appR_def]; exact hdΔ.fun_add (hdU.log hUpos.ne')
  have hθ_eq : ∀ u ∈ appMatchDom,
      appThetaX u = -(u 0 * u 1 + simLogD u) ^ 2 + (simLogD u ^ 2 + u 2 ^ 2) / 2 := by
    intro u hu
    have huE : 0 < 2 * (u 0 * u 1) + simLogD u - u 2 := ((mem_appMatchDom_iff u).mp hu).2
    rw [appThetaX_apply, appTheta_apply, vec4_zero, vec4_one, vec4_two,
      show Real.exp (2 * appDelta u) = Real.exp (appDelta u) ^ 2 by
        rw [← Real.exp_nat_mul]; ring_nf,
      appDelta_apply, Real.exp_log huE]
    ring
  have hdθ : DifferentiableAt ℝ appThetaX x := by
    rw [appThetaX_def]
    refine da_comp (contDiff_appTheta.differentiable (by simp) _) fun j ↦ ?_
    fin_cases j <;> [exact hdΔ; exact hdlog; exact da_proj x 2; exact da_proj x 3]
  have hpU (i : Fin 4) : pderiv i (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x =
      if i = 0 then x 1 - (x 0)⁻¹ else if i = 1 then x 0 + (x 1)⁻¹ else 0 := by
    rw [pderiv_add hmul01 hdlog i, pderiv_mul (da_proj x 0) (da_proj x 1) i,
      pderiv_simLogD_ex hxsim i, pderiv_proj, pderiv_proj]
    fin_cases i <;> simp; ring
  have hpE (i : Fin 4) : pderiv i (fun u : Fin 4 → ℝ ↦ 2 * (u 0 * u 1) + simLogD u - u 2) x =
      if i = 0 then 2 * x 1 - (x 0)⁻¹ else if i = 1 then 2 * x 0 + (x 1)⁻¹
      else if i = 2 then -1 else 0 := by
    rw [pderiv_sub ((hmul01.const_mul 2).fun_add hdlog) (da_proj x 2) i,
      pderiv_add (hmul01.const_mul 2) hdlog i, pderiv_const_mul 2 hmul01 i,
      pderiv_mul (da_proj x 0) (da_proj x 1) i, pderiv_simLogD_ex hxsim i,
      pderiv_proj, pderiv_proj, pderiv_proj]
    fin_cases i <;> simp; ring
  have hpΔ (i : Fin 4) : pderiv i appDelta x =
      pderiv i (fun u : Fin 4 → ℝ ↦ 2 * (u 0 * u 1) + simLogD u - u 2) x /
        (2 * (x 0 * x 1) + simLogD x - x 2) := by
    rw [appDelta_def, pderiv_log hdE hEpos.ne' i]
  have hpR (i : Fin 4) : pderiv i appR x = pderiv i appDelta x +
      pderiv i (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x / (x 0 * x 1 + simLogD x) := by
    rw [appR_def, pderiv_add hdΔ (hdU.log hUpos.ne') i, pderiv_log hdU hUpos.ne' i]
  have hpθ (i : Fin 4) : pderiv i appThetaX x =
      -(2 * (x 0 * x 1 + simLogD x) * pderiv i (fun u : Fin 4 → ℝ ↦ u 0 * u 1 + simLogD u) x) +
        (2 * simLogD x * pderiv i simLogD x +
          2 * x 2 * (if (2 : Fin 4) = i then 1 else 0)) / 2 := by
    rw [pderiv_congr_on isOpen_appMatchDom hθ_eq hx i,
      pderiv_add (hdU.fun_pow 2).fun_neg (da_div_c 2 ((hdlog.fun_pow 2).fun_add
        ((da_proj x 2).fun_pow 2))) i,
      pderiv_neg, pderiv_sq hdU i,
      show (fun u : Fin 4 → ℝ ↦ (simLogD u ^ 2 + u 2 ^ 2) / 2) =
        fun u ↦ (1 / 2 : ℝ) * (simLogD u ^ 2 + u 2 ^ 2) from funext fun _ ↦ by ring,
      pderiv_const_mul (1 / 2) ((hdlog.fun_pow 2).fun_add ((da_proj x 2).fun_pow 2)) i,
      pderiv_add (hdlog.fun_pow 2) ((da_proj x 2).fun_pow 2) i, pderiv_sq hdlog i,
      pderiv_sq (da_proj x 2) i, pderiv_proj]
    ring
  refine ⟨hdΔ, hdR, hdθ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [pderivY_eq, hpΔ 0, hpE 0, ↓reduceIte]
  · simp only [pderivZ_eq, hpΔ 1, hpE 1, Fin.reduceEq, ↓reduceIte]
  · simp only [pderivY_eq, hpR 0, hpΔ 0, hpE 0, hpU 0, ↓reduceIte]
  · simp only [pderivZ_eq, hpR 1, hpΔ 1, hpE 1, hpU 1, Fin.reduceEq, ↓reduceIte]
  · simp only [pderivY_eq, hpθ 0, hpU 0, pderiv_simLogD_ex hxsim 0, ↓reduceIte, Fin.reduceEq,
      mul_zero, add_zero]; ring
  · simp only [pderivZ_eq, hpθ 1, hpU 1, pderiv_simLogD_ex hxsim 1, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero]; ring

/-- `(appR, appDelta, appThetaX)` solves `IsFirstOrderRDSystemOn` over all of `appMatchDom`. -/
theorem isFirstOrderRDSystemOn_appSol :
    IsFirstOrderRDSystemOn appR appDelta appThetaX appMatchDom := by
  rw [isFirstOrderRDSystemOn_iff]
  intro x hx
  have hEpos : 0 < 2 * (x 0 * x 1) + simLogD x - x 2 := ((mem_appMatchDom_iff x).mp hx).2
  have hdom := appMatchDom_subset_appDom hx
  have hUpos : 0 < x 0 * x 1 + simLogD x := ((mem_appDom_iff x).mp hdom).2
  have hxsim := appDom_subset_simDomain hdom
  obtain ⟨_, _, _, hΔy, hΔz, hRy, hRz, hθy, hθz⟩ := app_derivs hx
  have hEne : 2 * (x 0 * x 1) + simLogD x - x 2 ≠ 0 := hEpos.ne'
  have hUne : x 0 * x 1 + simLogD x ≠ 0 := hUpos.ne'
  have hUne' : x 1 * x 0 + simLogD x ≠ 0 := by simpa [mul_comm] using hUne
  have hx0ne : x 0 ≠ 0 := hxsim.1.ne'
  have hx1ne : x 1 ≠ 0 := hxsim.2.ne'
  refine ⟨?_, ?_⟩
  · rw [hRy, hRz, hθy, hθz]; field_simp [hEne, hUne, hUne', hx0ne, hx1ne]; ring
  · rw [hΔy, hΔz, hθy, hθz]; field_simp [hEne, hx0ne, hx1ne]; ring

/-- `(appSol, appThetaX)` solves the first-order linear system `IsFirstOrderSystemI` over all of
`appMatchDom`. -/
theorem isFirstOrderSystemI_appSol : IsFirstOrderSystemI appSol appThetaX appMatchDom :=
  (isFirstOrderSystemI_iff_isFirstOrderRDSystemOn isOpen_appMatchDom
    (fun _ hx ↦ (app_derivs hx).2.1.differentiableWithinAt)
    (fun _ hx ↦ (app_derivs hx).1.differentiableWithinAt) isExpBarParamOn_appSol).mpr
    isFirstOrderRDSystemOn_appSol

private lemma app_hodo_props {x : Fin 4 → ℝ} (hx : x ∈ appMatchDom) :
    appHodoA (hodographCoords appThetaX x) = x 0 * x 1 + simLogD x ∧
      appY (hodographCoords appThetaX x) = x 0 ∧
      appDeltaH (hodographCoords appThetaX x) = appDelta x ∧
      appRH (hodographCoords appThetaX x) = appR x ∧
      DifferentiableAt ℝ appY (hodographCoords appThetaX x) ∧
      DifferentiableAt ℝ appDeltaH (hodographCoords appThetaX x) ∧
      DifferentiableAt ℝ appRH (hodographCoords appThetaX x) := by
  have hEpos : 0 < 2 * (x 0 * x 1) + simLogD x - x 2 := ((mem_appMatchDom_iff x).mp hx).2
  have hdom := appMatchDom_subset_appDom hx
  have hUpos : 0 < x 0 * x 1 + simLogD x := ((mem_appDom_iff x).mp hdom).2
  have hxsim := appDom_subset_simDomain hdom
  have hx0 : 0 < x 0 := hxsim.1
  have hx1 : 0 < x 1 := hxsim.2
  let p := hodographCoords appThetaX x
  have hp1_pos : 0 < p 1 := by simp only [p, hodographCoords_one]; exact div_pos hx1 hx0
  have hlogp1 : Real.log (p 1) = simLogD x := by
    simp only [p, hodographCoords_one, simLogD_def]
  have hθ_eq : appThetaX x = -(x 0 * x 1 + simLogD x) ^ 2 + (simLogD x ^ 2 + x 2 ^ 2) / 2 := by
    rw [appThetaX_apply, appTheta_apply, vec4_zero, vec4_one, vec4_two,
      show Real.exp (2 * appDelta x) = Real.exp (appDelta x) ^ 2 by
        rw [← Real.exp_nat_mul]; ring_nf,
      appDelta_apply, Real.exp_log hEpos]
    ring
  have hArg_val : (Real.log (p 1) ^ 2 + p 2 ^ 2) / 2 - p 0 = (x 0 * x 1 + simLogD x) ^ 2 := by
    simp only [p, hodographCoords_zero, hodographCoords_two, hlogp1, hθ_eq]; ring
  have hA_val : appHodoA p = x 0 * x 1 + simLogD x := by
    rw [appHodoA_apply, hArg_val, Real.sqrt_sq hUpos.le]
  have hYarg_val : (appHodoA p - Real.log (p 1)) / p 1 = x 0 ^ 2 := by
    rw [hA_val, hlogp1]; simp only [p, hodographCoords_one]; field_simp [hx0.ne', hx1.ne']; ring
  have hY_val : appY p = x 0 := by rw [appY_apply, hYarg_val, Real.sqrt_sq hx0.le]
  have hΔarg_val : 2 * appHodoA p - Real.log (p 1) - p 2 = 2 * (x 0 * x 1) + simLogD x - x 2 := by
    rw [hA_val, hlogp1]; simp only [p, hodographCoords_two]; ring
  have hΔ_val : appDeltaH p = appDelta x := by rw [appDeltaH_apply, hΔarg_val, appDelta_apply]
  have hR_val : appRH p = appR x := by rw [appRH_apply, hΔ_val, hA_val, appR_apply]
  have hdl : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦ Real.log (q 1)) p :=
    (da_proj p 1).log hp1_pos.ne'
  have hdArg : DifferentiableAt ℝ (fun q : Fin 4 → ℝ ↦
      (Real.log (q 1) ^ 2 + q 2 ^ 2) / 2 - q 0) p :=
    (da_div_c 2 ((hdl.fun_pow 2).fun_add ((da_proj p 2).fun_pow 2))).fun_sub (da_proj p 0)
  have hdA : DifferentiableAt ℝ appHodoA p := by
    rw [appHodoA_def]; exact hdArg.sqrt (by rw [hArg_val]; exact (sq_pos_of_pos hUpos).ne')
  have hdY : DifferentiableAt ℝ appY p := by
    rw [appY_def]
    exact (da_div (hdA.fun_sub hdl) (da_proj p 1) hp1_pos.ne').sqrt
      (by rw [hYarg_val]; exact (sq_pos_of_pos hx0).ne')
  have hdΔ : DifferentiableAt ℝ appDeltaH p := by
    rw [appDeltaH_def]
    exact (((hdA.const_mul 2).fun_sub hdl).fun_sub (da_proj p 2)).log
      (by rw [hΔarg_val]; exact hEpos.ne')
  have hdR : DifferentiableAt ℝ appRH p := by
    rw [appRH_def]; exact hdΔ.fun_add (hdA.log (by rw [hA_val]; exact hUpos.ne'))
  exact ⟨hA_val, hY_val, hΔ_val, hR_val, hdY, hdΔ, hdR⟩

/-- Full Appendix hodograph witness instantiating `hodograph_exp_neg_R_of_sol` on `appSol` over all
of `appMatchDom`, with explicit nonzero evaluation at `vec4 1 1 0 0 ∈ appMatchDom`. -/
theorem appSol_hodograph_witness :
    IsPlebanskiSolOn appSol appMatchDom ∧
      IsFirstOrderSystemI appSol appThetaX appMatchDom ∧
      IsExpBarParamOn appSol appR appDelta appMatchDom ∧
      DifferentiableOn ℝ appR appMatchDom ∧
      DifferentiableOn ℝ appDelta appMatchDom ∧
      (∀ x ∈ appMatchDom,
        x 0 ≠ 0 ∧
        DifferentiableAt ℝ appThetaX x ∧
        DifferentiableAt ℝ appY (hodographCoords appThetaX x) ∧
        DifferentiableAt ℝ appRH (hodographCoords appThetaX x) ∧
        DifferentiableAt ℝ appDeltaH (hodographCoords appThetaX x) ∧
        appY (hodographCoords appThetaX x) = x 0 ∧
        appR x = appRH (hodographCoords appThetaX x) ∧
        appDelta x = appDeltaH (hodographCoords appThetaX x) ∧
        Real.exp (-appRH (hodographCoords appThetaX x)) =
          -pderiv 0 appDeltaH (hodographCoords appThetaX x)) ∧
      vec4 1 1 0 0 ∈ appMatchDom ∧
      -pderiv 0 appDeltaH (hodographCoords appThetaX (vec4 1 1 0 0)) = 1 / 2 ∧
      appY (hodographCoords appThetaX (vec4 1 1 0 0)) = 1 := by
  have hsol : IsPlebanskiSolOn appSol appMatchDom :=
    fun x hx ↦ isPlebanskiSolOn_appSol x (appMatchDom_subset_appDom hx)
  have hRd : DifferentiableOn ℝ appR appMatchDom :=
    fun _ hx ↦ (app_derivs hx).2.1.differentiableWithinAt
  have hΔd : DifferentiableOn ℝ appDelta appMatchDom :=
    fun _ hx ↦ (app_derivs hx).1.differentiableWithinAt
  have hYeq : ∀ u ∈ appMatchDom, appY (hodographCoords appThetaX u) = u 0 :=
    fun u hu ↦ (app_hodo_props hu).2.1
  have hReq : ∀ u ∈ appMatchDom, appR u = appRH (hodographCoords appThetaX u) :=
    fun u hu ↦ (app_hodo_props hu).2.2.2.1.symm
  have hΔeq : ∀ u ∈ appMatchDom, appDelta u = appDeltaH (hodographCoords appThetaX u) :=
    fun u hu ↦ (app_hodo_props hu).2.2.1.symm
  have hpt : ∀ x ∈ appMatchDom,
      x 0 ≠ 0 ∧
      DifferentiableAt ℝ appThetaX x ∧
      DifferentiableAt ℝ appY (hodographCoords appThetaX x) ∧
      DifferentiableAt ℝ appRH (hodographCoords appThetaX x) ∧
      DifferentiableAt ℝ appDeltaH (hodographCoords appThetaX x) ∧
      appY (hodographCoords appThetaX x) = x 0 ∧
      appR x = appRH (hodographCoords appThetaX x) ∧
      appDelta x = appDeltaH (hodographCoords appThetaX x) ∧
      Real.exp (-appRH (hodographCoords appThetaX x)) =
        -pderiv 0 appDeltaH (hodographCoords appThetaX x) := by
    intro x hx
    have hx0 : x 0 ≠ 0 := (appDom_subset_simDomain (appMatchDom_subset_appDom hx)).1.ne'
    have hθ := (app_derivs hx).2.2.1
    obtain ⟨_, _, _, _, hdY, hdΔ, hdR⟩ := app_hodo_props hx
    refine ⟨hx0, hθ, hdY, hdR, hdΔ, hYeq x hx, hReq x hx, hΔeq x hx, ?_⟩
    exact hodograph_exp_neg_R_of_sol isOpen_appMatchDom hsol isFirstOrderSystemI_appSol
      isExpBarParamOn_appSol hRd hΔd hx hx0 hθ hdY hdR hdΔ hYeq hReq hΔeq
  have hx0_mem : vec4 1 1 0 0 ∈ appMatchDom := by
    rw [mem_appMatchDom_iff, mem_appDom_iff, mem_simDomain_iff]
    simp only [vec4_zero, vec4_one, vec4_two, simLogD_def]
    norm_num
  have hval_eval : -pderiv 0 appDeltaH (hodographCoords appThetaX (vec4 1 1 0 0)) = 1 / 2 := by
    rw [← (hpt _ hx0_mem).2.2.2.2.2.2.2.2, ← hReq _ hx0_mem, appR_apply, appDelta_apply]
    simp only [vec4_zero, vec4_one, vec4_two, simLogD_def]
    norm_num [Real.exp_neg, Real.exp_log]
  exact ⟨hsol, isFirstOrderSystemI_appSol, isExpBarParamOn_appSol, hRd, hΔd, hpt,
    hx0_mem, hval_eval, hYeq _ hx0_mem⟩

end Papers.arxiv_0903_4440
