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
public import Papers.arxiv_0903_4440.StaticReduction
public import Papers.arxiv_0903_4440.SimilarityReduction
public import Papers.arxiv_0903_4440.HodographCoordinates
public import Papers.arxiv_0903_4440.HodographGR1GR2
public import Papers.arxiv_0903_4440.IntegralFormAndGR3
public import Papers.arxiv_0903_4440.ParticularSolutions6B

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses for `arXiv:0903.4440v1` (Part 1)

Provides genuine non-degenerate smooth witnesses on open domains satisfying all standing
hypotheses of Subsection 3.1, Section 4, Section 5 (Eqs. (18)--(20) and reduced
bar-integrability), and Subsubsection 6.2.1 simultaneously under standard Lean axioms:

1. Static case and hodograph Cauchy--Riemann witnesses (`staticLaplaceEx`, `staticSolEx`,
   `staticThetaEx`, `staticThetaTildeEx`, `static_hodograph_joint_witness`).
2. Similarity Monge--Ampère shear solution (`X_shear`, `isMongeAmpereSimSolOn_X_shear`),
   rational Eq. (19) solution (`isGR2At_rationalTheta_X_shear_witness`), and coupled reduced-bar /
   Eq. (18) witness (`deltaBarReducedEx`, `barReduced_and_gr1_witness`).
3. Dual Eq. (20) and Eq. (18) witnesses `xShearD` and `xShearDelta` obtained from `X_shear` and
   `rationalTheta (r3OfX 1 X_shear)` via `isGR2At_iff_isGR3At` and `isGR1At_iff_isGR2At` with
   strictly nonzero PDE evaluations (`xShear_gr1_gr2_gr3_joint_witness`).

## Source correspondence

Corresponds to Subsection 3.1, Section 4, Section 5, and Subsubsection 6.2.1 of
`main.tex` (`arXiv:0903.4440v1`).
-/

public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Private calculus helpers -/

private lemma cd_proj {n : ℕ} {m : ℕ∞ω} (i : Fin n) : ContDiff ℝ m (fun x : Fin n → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff

private lemma da_proj {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u i) x := differentiableAt_pi.mp differentiableAt_id i

private lemma da_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f u / g u) x := by
  simpa only [div_eq_mul_inv] using hf.fun_mul (hg.fun_inv hne)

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

/-! #### 1.1 Static case and hodograph Cauchy--Riemann witnesses (Subsection 3.1) -/

/-- Explicit 3D Laplace potential $L(p, y, \bar{y}) = p^2 / 2 - y \bar{y} + p y$. -/
noncomputable def staticLaplaceEx (q : Fin 3 → ℝ) : ℝ := q 0 ^ 2 / 2 - q 1 * q 2 + q 0 * q 1
lemma staticLaplaceEx_def :
    staticLaplaceEx = fun q : Fin 3 → ℝ ↦ q 0 ^ 2 / 2 - q 1 * q 2 + q 0 * q 1 :=
  funext fun _ ↦ by rw [staticLaplaceEx]
@[simp] lemma staticLaplaceEx_apply (q : Fin 3 → ℝ) :
    staticLaplaceEx q = q 0 ^ 2 / 2 - q 1 * q 2 + q 0 * q 1 := by rw [staticLaplaceEx]

/-- Explicit static Plebański potential
$w(s, y, \bar{y}) = s^2 / 2 + s \bar{y} + y \bar{y} + \bar{y}^2 / 2$. -/
noncomputable def staticSolEx (u : Fin 3 → ℝ) : ℝ :=
  u 0 ^ 2 / 2 + u 0 * u 2 + u 1 * u 2 + u 2 ^ 2 / 2
lemma staticSolEx_def :
    staticSolEx = fun u : Fin 3 → ℝ ↦ u 0 ^ 2 / 2 + u 0 * u 2 + u 1 * u 2 + u 2 ^ 2 / 2 :=
  funext fun _ ↦ by rw [staticSolEx]
@[simp] lemma staticSolEx_apply (u : Fin 3 → ℝ) :
    staticSolEx u = u 0 ^ 2 / 2 + u 0 * u 2 + u 1 * u 2 + u 2 ^ 2 / 2 := by rw [staticSolEx]

/-- First hodograph CR potential $\Theta(p, y, \bar{y}) = p + y$. -/
def staticThetaEx (q : Fin 3 → ℝ) : ℝ := q 0 + q 1
lemma staticThetaEx_def : staticThetaEx = fun q : Fin 3 → ℝ ↦ q 0 + q 1 :=
  funext fun _ ↦ by rw [staticThetaEx]
@[simp] lemma staticThetaEx_apply (q : Fin 3 → ℝ) : staticThetaEx q = q 0 + q 1 := by
  rw [staticThetaEx]

/-- Conjugate hodograph CR potential $\tilde{\Theta}(p, y, \bar{y}) = \bar{y} - p$. -/
def staticThetaTildeEx (q : Fin 3 → ℝ) : ℝ := q 2 - q 0
lemma staticThetaTildeEx_def : staticThetaTildeEx = fun q : Fin 3 → ℝ ↦ q 2 - q 0 :=
  funext fun _ ↦ by rw [staticThetaTildeEx]
@[simp] lemma staticThetaTildeEx_apply (q : Fin 3 → ℝ) : staticThetaTildeEx q = q 2 - q 0 := by
  rw [staticThetaTildeEx]

theorem contDiff_staticLaplaceEx : ContDiff ℝ ∞ staticLaplaceEx := by
  rw [staticLaplaceEx_def]; have hp := fun i : Fin 3 ↦ cd_proj (n := 3) (m := ∞) i
  exact ((((hp 0).pow 2).div_const 2).sub ((hp 1).mul (hp 2))).add ((hp 0).mul (hp 1))

theorem contDiff_staticSolEx : ContDiff ℝ ∞ staticSolEx := by
  rw [staticSolEx_def]; have hp := fun i : Fin 3 ↦ cd_proj (n := 3) (m := ∞) i
  exact (((((hp 0).pow 2).div_const 2).add ((hp 0).mul (hp 2))).add
    ((hp 1).mul (hp 2))).add (((hp 2).pow 2).div_const 2)

theorem contDiff_staticThetaEx : ContDiff ℝ ∞ staticThetaEx := by
  rw [staticThetaEx_def]; exact (cd_proj 0).add (cd_proj 1)

theorem contDiff_staticThetaTildeEx : ContDiff ℝ ∞ staticThetaTildeEx := by
  rw [staticThetaTildeEx_def]; exact (cd_proj 2).sub (cd_proj 0)

private lemma pderiv_staticLaplaceEx (q : Fin 3 → ℝ) :
    pderiv 0 staticLaplaceEx q = q 0 + q 1 ∧ pderiv 1 staticLaplaceEx q = q 0 - q 2 ∧
      pderiv 2 staticLaplaceEx q = -q 1 := by
  have hd := contDiff_staticLaplaceEx.differentiable (by simp) q
  refine ⟨pderiv_upd hd ?_, pderiv_upd hd ?_, pderiv_upd hd ?_⟩
  · simpa [Function.update_apply] using ((((hasDerivAt_pow 2 (q 0)).div_const 2).sub_const
      (q 1 * q 2)).fun_add ((hasDerivAt_id' (q 0)).mul_const (q 1))).congr_deriv (by ring)
  · simpa [Function.update_apply] using ((((hasDerivAt_const (q 1) (q 0 ^ 2 / 2)).fun_sub
      ((hasDerivAt_id' (q 1)).mul_const (q 2))).fun_add ((hasDerivAt_id' (q 1)).const_mul
        (q 0)))).congr_deriv (by ring)
  · simpa [Function.update_apply] using ((((hasDerivAt_const (q 2) (q 0 ^ 2 / 2)).fun_sub
      ((hasDerivAt_id' (q 2)).const_mul (q 1))).add_const (q 0 * q 1))).congr_deriv (by ring)

private lemma pderiv_staticSolEx (u : Fin 3 → ℝ) :
    pderiv 0 staticSolEx u = u 0 + u 2 ∧ pderiv 1 staticSolEx u = u 2 ∧
      pderiv 2 staticSolEx u = u 0 + u 1 + u 2 := by
  have hd := contDiff_staticSolEx.differentiable (by simp) u
  refine ⟨pderiv_upd hd ?_, pderiv_upd hd ?_, pderiv_upd hd ?_⟩
  · simpa [Function.update_apply] using (((((hasDerivAt_pow 2 (u 0)).div_const 2).fun_add
      ((hasDerivAt_id' (u 0)).mul_const (u 2))).add_const (u 1 * u 2)).add_const
      (u 2 ^ 2 / 2)).congr_deriv (by ring)
  · simpa [Function.update_apply] using ((((hasDerivAt_const (u 1) (u 0 ^ 2 / 2 +
    u 0 * u 2)).fun_add
      ((hasDerivAt_id' (u 1)).mul_const (u 2))).add_const (u 2 ^ 2 / 2))).congr_deriv (by ring)
  · simpa [Function.update_apply] using (((((hasDerivAt_const (u 2) (u 0 ^ 2 / 2)).fun_add
      ((hasDerivAt_id' (u 2)).const_mul (u 0))).fun_add ((hasDerivAt_id' (u 2)).const_mul
      (u 1))).fun_add ((hasDerivAt_pow 2 (u 2)).div_const 2))).congr_deriv (by ring)

private lemma pderiv2_staticSolEx (u : Fin 3 → ℝ) :
    pderiv 0 (pderiv 0 staticSolEx) u = 1 ∧ pderiv 0 (pderiv 1 staticSolEx) u = 0 ∧
      pderiv 0 (pderiv 2 staticSolEx) u = 1 ∧ pderiv 1 (pderiv 0 staticSolEx) u = 0 ∧
      pderiv 1 (pderiv 2 staticSolEx) u = 1 ∧ pderiv 2 (pderiv 0 staticSolEx) u = 1 ∧
      pderiv 2 (pderiv 1 staticSolEx) u = 1 := by
  have hu : u ∈ (Set.univ : Set (Fin 3 → ℝ)) := Set.mem_univ u
  have d0 := da_proj u 0; have d1 := da_proj u 1; have d2 := da_proj u 2
  have s0 (i : Fin 3) : pderiv i (pderiv 0 staticSolEx) u =
      (if (0 : Fin 3) = i then 1 else 0) + (if (2 : Fin 3) = i then 1 else 0) := by
    rw [pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_staticSolEx y).1) hu i,
      pderiv_add d0 d2 i, pderiv_proj, pderiv_proj]
  have s1 (i : Fin 3) : pderiv i (pderiv 1 staticSolEx) u = if (2 : Fin 3) = i then 1 else 0 := by
    rw [pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_staticSolEx y).2.1) hu i, pderiv_proj]
  have s2 (i : Fin 3) : pderiv i (pderiv 2 staticSolEx) u =
      ((if (0 : Fin 3) = i then 1 else 0) + (if (1 : Fin 3) = i then 1 else 0)) +
        (if (2 : Fin 3) = i then 1 else 0) := by
    rw [pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_staticSolEx y).2.2) hu i,
      pderiv_add (d0.fun_add d1) d2 i, pderiv_add d0 d1 i, pderiv_proj, pderiv_proj, pderiv_proj]
  exact ⟨by simpa using s0 0, by simpa using s1 0, by simpa using s2 0,
    by simpa using s0 1, by simpa using s2 1, by simpa using s0 2, by simpa using s1 2⟩

private lemma pderiv_staticThetaEx (q : Fin 3 → ℝ) :
    pderiv 0 staticThetaEx q = 1 ∧ pderiv 1 staticThetaEx q = 1 ∧ pderiv 2 staticThetaEx q = 0 := by
  have d0 := da_proj q 0; have d1 := da_proj q 1; rw [staticThetaEx_def]
  exact ⟨by rw [pderiv_add d0 d1 0]; simp, by rw [pderiv_add d0 d1 1]; simp,
    by rw [pderiv_add d0 d1 2]; simp⟩

private lemma pderiv_staticThetaTildeEx (q : Fin 3 → ℝ) :
    pderiv 0 staticThetaTildeEx q = -1 ∧ pderiv 1 staticThetaTildeEx q = 0 ∧
      pderiv 2 staticThetaTildeEx q = 1 := by
  have d0 := da_proj q 0; have d2 := da_proj q 2; rw [staticThetaTildeEx_def]
  exact ⟨by rw [pderiv_sub d2 d0 0]; simp, by rw [pderiv_sub d2 d0 1]; simp,
    by rw [pderiv_sub d2 d0 2]; simp⟩

/-- `staticLaplaceEx` solves the 3D static Laplace equation globally on `Set.univ`. -/
theorem isStaticLaplace3D_staticLaplaceEx : IsStaticLaplace3D staticLaplaceEx Set.univ := by
  rw [isStaticLaplace3D_iff]; intro q _
  rw [pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_staticLaplaceEx y).1) (Set.mem_univ q) 0,
    pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_staticLaplaceEx y).2.2) (Set.mem_univ q) 1,
    pderiv_add (da_proj q 0) (da_proj q 1) 0, pderiv_neg, pderiv_proj, pderiv_proj, pderiv_proj]
  norm_num

/-- `(staticSolEx, staticLaplaceEx)` satisfies the implicit static hodograph relation globally
on `Set.univ × Set.univ`. -/
theorem isImplicitStaticSolOn_staticSolEx :
    IsImplicitStaticSolOn staticSolEx staticLaplaceEx Set.univ Set.univ := by
  rw [isImplicitStaticSolOn_iff]; intro u _
  have hs := pderiv_staticSolEx u; have hL := pderiv_staticLaplaceEx (hodographPt staticSolEx u)
  simp only [hodographPt_zero, hodographPt_one, hodographPt_two, hs.1] at hL
  exact ⟨Set.mem_univ _, by rw [hs.2.2, hL.1]; ring, by rw [hL.2.1]; ring⟩

/-- `staticSolEx` satisfies the 3D static Plebański equation globally on `Set.univ`, with
nondegenerate second partials `w_{s,s} = 1` and `w_{s,\bar{y}} = 1`. -/
theorem isStaticPlebanskiSolOn_staticSolEx :
    IsStaticPlebanskiSolOn staticSolEx Set.univ ∧
      IsPlebanskiSolOn (staticLift staticSolEx) Set.univ ∧
      (∀ u, pderiv 0 (pderiv 0 staticSolEx) u = 1 ∧ pderiv 0 (pderiv 2 staticSolEx) u = 1) := by
  have hst : IsStaticPlebanskiSolOn staticSolEx Set.univ := by
    rw [isStaticPlebanskiSolOn_iff]; intro u _
    obtain ⟨h00, _, h02, h10, h12, _, _⟩ := pderiv2_staticSolEx u
    rw [staticPlebanskiDet_def, h12, h00, h10, h02]; ring
  exact ⟨hst, isPlebanskiSolOn_staticLift isOpen_univ (contDiff_staticSolEx.contDiffOn.of_le
    (by simp)) (Set.mapsTo_univ _ _) hst,
    fun u ↦ ⟨(pderiv2_staticSolEx u).1, (pderiv2_staticSolEx u).2.2.1⟩⟩

/-- `(staticThetaEx, staticThetaTildeEx)` solves the hodograph CR system on `Set.univ` and pulls
back to a global solution of `IsStaticSymRecursionOn` along `staticSolEx`. -/
theorem static_hodograph_joint_witness :
    IsHodographCROn staticThetaEx staticThetaTildeEx Set.univ ∧ IsStaticSymRecursionOn staticSolEx
      (fun u ↦ staticThetaEx (hodographPt staticSolEx u))
      (fun u ↦ staticThetaTildeEx (hodographPt staticSolEx u)) Set.univ := by
  refine ⟨?_, ?_⟩
  · rw [isHodographCROn_iff]; intro q _
    obtain ⟨h0, h1, _⟩ := pderiv_staticThetaEx q; obtain ⟨ht0, _, ht2⟩ :=
      pderiv_staticThetaTildeEx q
    rw [h0, h1, ht0, ht2]; exact ⟨rfl, rfl⟩
  · rw [isStaticSymRecursionOn_iff]; intro u _
    have hϑ : (fun y ↦ staticThetaEx (hodographPt staticSolEx y)) = fun y ↦ y 0 + y 1 + y 2 :=
      funext fun y ↦ by simp only [staticThetaEx_apply, hodographPt_zero, hodographPt_one,
        (pderiv_staticSolEx y).1]; ring
    have hϑT : (fun y ↦ staticThetaTildeEx (hodographPt staticSolEx y)) = fun y ↦ -y 0 :=
      funext fun y ↦ by simp only [staticThetaTildeEx_apply, hodographPt_zero, hodographPt_two,
        (pderiv_staticSolEx y).1]; ring
    have d0 := da_proj u 0; have d1 := da_proj u 1; have d2 := da_proj u 2
    have h01 (i : Fin 3) (hi : i = 0 ∨ i = 1) :
        pderiv i (fun y ↦ staticThetaEx (hodographPt staticSolEx y)) u = 1 := by
      rw [hϑ, pderiv_add (d0.fun_add d1) d2 i, pderiv_add d0 d1 i, pderiv_proj, pderiv_proj,
        pderiv_proj]; rcases hi with rfl | rfl <;> norm_num
    obtain ⟨h00, h01', _, _, _, h20, h21⟩ := pderiv2_staticSolEx u
    rw [h01 0 (Or.inl rfl), h01 1 (Or.inr rfl), hϑT, pderiv_neg, pderiv_neg, pderiv_proj,
      pderiv_proj, h21, h20, h01', h00]; exact ⟨by norm_num, by norm_num⟩

/-! #### 1.2 Sections 4--6 joint non-vacuity witnesses -/

/-- Explicit smooth solution $X(D, \bar{y}, \bar{z}) = D(\bar{y} + \bar{z}^2) - \bar{z} +
(\bar{y} + \bar{z}^2)^2$ of the similarity Monge--Ampère equation `mongeAmpereSimOp X = 1`. -/
def X_shear (q : Fin 3 → ℝ) : ℝ := q 0 * (q 1 + q 2 ^ 2) - q 2 + (q 1 + q 2 ^ 2) ^ 2
lemma X_shear_def :
    X_shear = fun q : Fin 3 → ℝ ↦ q 0 * (q 1 + q 2 ^ 2) - q 2 + (q 1 + q 2 ^ 2) ^ 2 :=
  funext fun _ ↦ by rw [X_shear]
@[simp] lemma X_shear_apply (q : Fin 3 → ℝ) :
    X_shear q = q 0 * (q 1 + q 2 ^ 2) - q 2 + (q 1 + q 2 ^ 2) ^ 2 := by rw [X_shear]

theorem contDiff_X_shear : ContDiff ℝ ∞ X_shear := by
  rw [X_shear_def]; have hp := fun i : Fin 3 ↦ cd_proj (n := 3) (m := ∞) i
  have hsum : ContDiff ℝ ∞ (fun q : Fin 3 → ℝ ↦ q 1 + q 2 ^ 2) := (hp 1).add ((hp 2).pow 2)
  exact (((hp 0).mul hsum).sub (hp 2)).add (hsum.pow 2)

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

private lemma pderiv2_X_shear (q : Fin 3 → ℝ) :
    pderiv 1 (pderiv 0 X_shear) q = 1 ∧ pderiv 2 (pderiv 0 X_shear) q = 2 * q 2 ∧
      pderiv 1 (pderiv 2 X_shear) q = 4 * q 2 := by
  have hq : q ∈ (Set.univ : Set (Fin 3 → ℝ)) := Set.mem_univ q
  have d0 := da_proj q 0; have d1 := da_proj q 1; have d2 := da_proj q 2
  have hS (i : Fin 3) : pderiv i (pderiv 0 X_shear) q =
      (if (1 : Fin 3) = i then 1 else 0) + 2 * q 2 * (if (2 : Fin 3) = i then 1 else 0) := by
    rw [pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_X_shear y).1) hq i,
      pderiv_add d1 (d2.fun_pow 2) i, pderiv_sq d2 i, pderiv_proj, pderiv_proj]
  refine ⟨by simpa using hS 1, by simpa using hS 2, ?_⟩
  have dT := d0.fun_add ((d1.fun_add (d2.fun_pow 2)).const_mul 2)
  rw [pderiv_congr_on isOpen_univ (fun y _ ↦ (pderiv_X_shear y).2.2) hq 1,
    pderiv_sub_const 1 ((d2.const_mul 2).fun_mul dT) 1, pderiv_mul (d2.const_mul 2) dT 1,
    pderiv_const_mul 2 d2 1, pderiv_proj, pderiv_add d0 ((d1.fun_add (d2.fun_pow 2)).const_mul 2) 1,
    pderiv_proj, pderiv_const_mul 2 (d1.fun_add (d2.fun_pow 2)) 1, pderiv_add d1 (d2.fun_pow 2) 1,
    pderiv_sq d2 1, pderiv_proj, pderiv_proj]; simp only [↓reduceIte, Fin.reduceEq]; ring

/-- `X_shear` satisfies `IsMongeAmpereSimSolOn X_shear Set.univ` with nondegenerate derivatives at
`coord3 1 0 1`. -/
theorem isMongeAmpereSimSolOn_X_shear :
    IsMongeAmpereSimSolOn X_shear Set.univ ∧ pderiv 1 X_shear (coord3 1 0 1) = 3 ∧
      pderiv 2 X_shear (coord3 1 0 1) = 5 ∧ pderiv 1 (pderiv 2 X_shear) (coord3 1 0 1) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMongeAmpereSimSolOn_iff]; intro q _
    obtain ⟨_, h1, h2⟩ := pderiv_X_shear q; obtain ⟨h10, h20, _⟩ := pderiv2_X_shear q
    rw [mongeAmpereSimOp_def, h1, h2, h10, h20]; ring
  · simp only [(pderiv_X_shear _).2.1, coord3_zero, coord3_one, coord3_two]; norm_num
  · simp only [(pderiv_X_shear _).2.2, coord3_zero, coord3_one, coord3_two]; norm_num
  · simp only [(pderiv2_X_shear _).2.2, coord3_two]; norm_num

/-- `rationalTheta (r3OfX 1 X_shear)` satisfies Eq. (19) at `vec4 0 1 0 1`. -/
theorem isGR2At_rationalTheta_X_shear_witness :
    IsGR2At (rationalTheta (r3OfX 1 X_shear)) (vec4 0 1 0 1) := by
  have h1 : pderiv 1 X_shear (coord3 1 0 1) ≠ 0 := by
    rw [isMongeAmpereSimSolOn_X_shear.2.1]; norm_num
  have h2 : pderiv 2 X_shear (coord3 1 0 1) ≠ 0 := by
    rw [isMongeAmpereSimSolOn_X_shear.2.2.1]; norm_num
  have hne : Real.exp (-(vec4 0 1 0 1 0)) -
      r3OfX 1 X_shear (coord3 (vec4 0 1 0 1 1) (vec4 0 1 0 1 2) (vec4 0 1 0 1 3)) ≠ 0 := by
    rw [r3OfX_apply, vec4_zero, vec4_one, vec4_two, vec4_three, isMongeAmpereSimSolOn_X_shear.2.1,
      isMongeAmpereSimSolOn_X_shear.2.2.1]; norm_num
  exact isGR2At_rationalTheta_r3OfX_one isOpen_univ (contDiff_X_shear.contDiffOn.of_le (by simp))
    isMongeAmpereSimSolOn_X_shear.1 (Set.mem_univ _) h1 h2 hne

/-- Nonempty open domain for the coupled reduced bar-integrability and Eq. (18) witness
`deltaBarReducedEx`. -/
def barReducedExDom : Set (Fin 4 → ℝ) :=
  {q : Fin 4 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 0 * q 1 + 2 * (q 2 + q 3 ^ 2) ∧
    0 < 2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1}
lemma barReducedExDom_def :
    barReducedExDom = {q : Fin 4 → ℝ | 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 0 * q 1 + 2 * (q 2 + q 3 ^ 2) ∧
      0 < 2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1} := by rw [barReducedExDom]
lemma mem_barReducedExDom_iff (q : Fin 4 → ℝ) :
    q ∈ barReducedExDom ↔ 0 < q 0 ∧ 0 < q 1 ∧ 0 < q 0 * q 1 + 2 * (q 2 + q 3 ^ 2) ∧
      0 < 2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1 := by rw [barReducedExDom_def]; rfl

theorem isOpen_barReducedExDom : IsOpen barReducedExDom := by
  have hcU : Continuous (fun q : Fin 4 → ℝ ↦ q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) :=
    ((continuous_apply 0).mul (continuous_apply 1)).add
      (continuous_const.mul ((continuous_apply 2).add ((continuous_apply 3).pow 2)))
  have hcV : Continuous (fun q : Fin 4 → ℝ ↦ 2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1) :=
    ((continuous_const.mul (continuous_apply 3)).mul hcU).sub continuous_const
  rw [barReducedExDom_def]; exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt continuous_const (continuous_apply 1)).inter
      ((isOpen_lt continuous_const hcU).inter (isOpen_lt continuous_const hcV)))

theorem vec4_mem_barReducedExDom : vec4 1 1 0 1 ∈ barReducedExDom := by
  rw [mem_barReducedExDom_iff]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num

/-- Explicit smooth witness
$\Delta_h(\theta, d, \bar{y}, \bar{z}) =
\ln\!\left(\frac{\theta d + 2(\bar{y} + \bar{z}^2)}{2\bar{z}(\theta d + 2(\bar{y} + \bar{z}^2))
- 1}\right)$ solving both `IsBarReducedSolOn` and `IsGR1SolOn` non-trivially on
`barReducedExDom`. -/
noncomputable def deltaBarReducedEx (q : Fin 4 → ℝ) : ℝ :=
  Real.log ((q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) / (2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1))
lemma deltaBarReducedEx_def :
    deltaBarReducedEx = fun q : Fin 4 → ℝ ↦ Real.log ((q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) /
      (2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1)) := funext fun _ ↦ by rw [deltaBarReducedEx]
@[simp] lemma deltaBarReducedEx_apply (q : Fin 4 → ℝ) :
    deltaBarReducedEx q = Real.log ((q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) /
      (2 * q 3 * (q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)) - 1)) := by rw [deltaBarReducedEx]

private noncomputable def barU (q : Fin 4 → ℝ) : ℝ := q 0 * q 1 + 2 * (q 2 + q 3 ^ 2)
private noncomputable def barV (q : Fin 4 → ℝ) : ℝ := 2 * q 3 * barU q - 1
private lemma barU_def : barU = fun q : Fin 4 → ℝ ↦ q 0 * q 1 + 2 * (q 2 + q 3 ^ 2) :=
  funext fun _ ↦ by rw [barU]
private lemma barV_def : barV = fun q : Fin 4 → ℝ ↦ 2 * q 3 * barU q - 1 :=
  funext fun _ ↦ by rw [barV]

theorem contDiffOn_deltaBarReducedEx : ContDiffOn ℝ ∞ deltaBarReducedEx barReducedExDom := by
  have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := barReducedExDom)
  have hcU : ContDiffOn ℝ ∞ barU barReducedExDom := by
    rw [barU_def]; exact ((hp 0).mul (hp 1)).add (contDiffOn_const.mul ((hp 2).add ((hp 3).pow 2)))
  have hcV : ContDiffOn ℝ ∞ barV barReducedExDom := by
    rw [barV_def]; exact ((contDiffOn_const.mul (hp 3)).mul hcU).sub contDiffOn_const
  rw [deltaBarReducedEx_def]
  exact (hcU.div hcV fun _ hq ↦ ((mem_barReducedExDom_iff _).mp hq).2.2.2.ne').log
    fun _ hq ↦ (div_pos ((mem_barReducedExDom_iff _).mp hq).2.2.1
      ((mem_barReducedExDom_iff _).mp hq).2.2.2).ne'

private lemma barU_ne_zero {q : Fin 4 → ℝ} (hq : q ∈ barReducedExDom) : barU q ≠ 0 :=
  by rw [barU]; exact ((mem_barReducedExDom_iff q).mp hq).2.2.1.ne'
private lemma barV_ne_zero {q : Fin 4 → ℝ} (hq : q ∈ barReducedExDom) : barV q ≠ 0 :=
  by rw [barV, barU]; exact ((mem_barReducedExDom_iff q).mp hq).2.2.2.ne'

private lemma barExp_eq_on {q : Fin 4 → ℝ} (hq : q ∈ barReducedExDom) :
    Real.exp (deltaBarReducedEx q) = barU q / barV q ∧
      Real.exp (-deltaBarReducedEx q) = barV q / barU q := by
  obtain ⟨_, _, hU, hV⟩ := (mem_barReducedExDom_iff q).mp hq
  have h1 : Real.exp (deltaBarReducedEx q) = barU q / barV q := by
    rw [deltaBarReducedEx_apply]; exact Real.exp_log (div_pos hU hV)
  exact ⟨h1, by rw [Real.exp_neg, h1, inv_div]⟩

private lemma da_barU (q : Fin 4 → ℝ) : DifferentiableAt ℝ barU q := by
  rw [barU_def]; exact ((da_proj q 0).fun_mul (da_proj q 1)).fun_add
    (((da_proj q 2).fun_add ((da_proj q 3).fun_pow 2)).const_mul 2)
private lemma da_barV (q : Fin 4 → ℝ) : DifferentiableAt ℝ barV q := by
  rw [barV_def]; exact (((da_proj q 3).const_mul 2).fun_mul (da_barU q)).sub_const 1

private lemma pderiv_barU (q : Fin 4 → ℝ) : pderiv 0 barU q = q 1 ∧ pderiv 1 barU q = q 0 ∧
    pderiv 2 barU q = 2 ∧ pderiv 3 barU q = 4 * q 3 := by
  have hd := da_barU q; rw [barU_def] at hd
  refine ⟨pderiv_upd hd ?_, pderiv_upd hd ?_, pderiv_upd hd ?_, pderiv_upd hd ?_⟩
  · simpa [barU, Function.update_apply] using (((hasDerivAt_id' (q 0)).mul_const (q 1)).add_const
      (2 * (q 2 + q 3 ^ 2))).congr_deriv (by ring)
  · simpa [barU, Function.update_apply] using (((hasDerivAt_id' (q 1)).const_mul (q 0)).add_const
      (2 * (q 2 + q 3 ^ 2))).congr_deriv (by ring)
  · simpa [barU, Function.update_apply] using ((((hasDerivAt_id' (q 2)).add_const
      (q 3 ^ 2)).const_mul 2).const_add (q 0 * q 1)).congr_deriv (by ring)
  · simpa [barU, Function.update_apply] using (((((hasDerivAt_pow 2 (q 3)).const_add
      (q 2)).const_mul 2).const_add (q 0 * q 1))).congr_deriv (by ring)

private lemma pderiv_barV (q : Fin 4 → ℝ) (i : Fin 4) :
    pderiv i barV q = 2 * q 3 * pderiv i barU q + (if (3 : Fin 4) = i then 2 * barU q else 0) := by
  rw [barV_def, pderiv_sub_const 1 (((da_proj q 3).const_mul 2).fun_mul (da_barU q)) i,
    pderiv_mul ((da_proj q 3).const_mul 2) (da_barU q) i,
    pderiv_const_mul 2 (da_proj q 3) i, pderiv_proj]; split_ifs <;> ring

private lemma pderiv_deltaBarReducedEx_zero {q : Fin 4 → ℝ} (hq : q ∈ barReducedExDom) :
    pderiv 0 deltaBarReducedEx q = -(q 1 / (barU q * barV q)) ∧
      pderiv 1 deltaBarReducedEx q = -(q 0 / (barU q * barV q)) := by
  obtain ⟨_, _, hU, hV⟩ := (mem_barReducedExDom_iff q).mp hq
  have hUq := barU_ne_zero hq; have hVq := barV_ne_zero hq
  have hlog : ∀ p ∈ barReducedExDom, deltaBarReducedEx p = Real.log (barU p / barV p) :=
    fun p _ ↦ by rw [deltaBarReducedEx_apply, barV, barU]
  have hd_div := da_div (da_barU q) (da_barV q) hVq
  have step (i : Fin 4) (hi : i ≠ 3) :
      pderiv i deltaBarReducedEx q = -(pderiv i barU q / (barU q * barV q)) := by
    rw [pderiv_congr_on isOpen_barReducedExDom hlog hq i, pderiv_log hd_div (div_pos hU hV).ne' i,
      pderiv_div (da_barU q) (da_barV q) hVq i, pderiv_barV q i,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi, add_zero]
    have hVid : barV q = 2 * q 3 * barU q - 1 := by rw [barV]
    field_simp [hUq, hVq]; rw [hVid]; ring
  exact ⟨by rw [step 0 (by decide), (pderiv_barU q).1],
    by rw [step 1 (by decide), (pderiv_barU q).2.1]⟩

private lemma barReduced_exp_derivs {q : Fin 4 → ℝ} (hq : q ∈ barReducedExDom) :
    pderiv 0 (pderiv 3 (fun p ↦ Real.exp (-deltaBarReducedEx p))) q =
      -(8 * q 1 * q 3 / barU q ^ 3) ∧
      pderiv 0 (pderiv 2 (fun p ↦ Real.exp (deltaBarReducedEx p))) q = 8 * q 1 * q 3 / barV q ^ 3 ∧
      pderiv 0 (pderiv 1 (fun p ↦ Real.exp (deltaBarReducedEx p))) q =
        (-barV q + 4 * q 0 * q 1 * q 3) / barV q ^ 3 ∧
      pderiv 0 (pderiv 0 (fun p ↦ Real.exp (deltaBarReducedEx p))) q =
        4 * q 1 ^ 2 * q 3 / barV q ^ 3 ∧
      pderiv 2 (pderiv 1 (fun p ↦ Real.exp (deltaBarReducedEx p))) q =
        8 * q 0 * q 3 / barV q ^ 3 := by
  have heneg : ∀ p ∈ barReducedExDom, Real.exp (-deltaBarReducedEx p) = 2 * p 3 - (barU p)⁻¹ :=
    fun p hp ↦ by
      rw [(barExp_eq_on hp).2, barV, sub_div, mul_div_cancel_right₀ _ (barU_ne_zero hp), one_div]
  have h3 : ∀ p ∈ barReducedExDom,
      pderiv 3 (fun u ↦ Real.exp (-deltaBarReducedEx u)) p = 2 + 4 * p 3 / barU p ^ 2 := by
    intro p hp; have hU := barU_ne_zero hp
    rw [pderiv_congr_on isOpen_barReducedExDom heneg hp 3,
      pderiv_sub ((da_proj p 3).const_mul 2) ((da_barU p).fun_inv hU) 3,
      pderiv_const_mul 2 (da_proj p 3) 3, pderiv_proj, pderiv_inv (da_barU p) hU 3,
      (pderiv_barU p).2.2.2]; simp only [↓reduceIte, mul_one]; field_simp [hU]; ring
  have he_i {i : Fin 4} (hi : i ≠ 3) : ∀ p ∈ barReducedExDom,
      pderiv i (fun u ↦ Real.exp (deltaBarReducedEx u)) p = -(pderiv i barU p / barV p ^ 2) := by
    intro p hp; have hV := barV_ne_zero hp
    rw [pderiv_congr_on isOpen_barReducedExDom (fun u hu ↦ (barExp_eq_on hu).1) hp i,
      pderiv_div (da_barU p) (da_barV p) hV i, pderiv_barV p i,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hi, add_zero]
    have hVid : barV p = 2 * p 3 * barU p - 1 := by rw [barV]
    field_simp [hV]; rw [hVid]; ring
  have hUq := barU_ne_zero hq; have hVq := barV_ne_zero hq
  have hV0q : pderiv 0 barV q = 2 * q 3 * q 1 := by rw [pderiv_barV q 0, (pderiv_barU q).1]; simp
  have hV2q : pderiv 2 barV q = 4 * q 3 := by
    rw [pderiv_barV q 2, (pderiv_barU q).2.2.1]; simp; ring
  have hdivV (num : (Fin 4 → ℝ) → ℝ) (hnum : DifferentiableAt ℝ num q) (i : Fin 4) :
      pderiv i (fun p ↦ -(num p / barV p ^ 2)) q =
        -(pderiv i num q * barV q - 2 * num q * pderiv i barV q) / barV q ^ 3 := by
    rw [pderiv_neg, pderiv_div hnum ((da_barV q).fun_pow 2) (pow_ne_zero 2 hVq) i,
      pderiv_sq (da_barV q) i]; field_simp [hVq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pderiv_congr_on isOpen_barReducedExDom h3 hq 0, pderiv_add (differentiableAt_const 2)
        (da_div ((da_proj q 3).const_mul 4) ((da_barU q).fun_pow 2) (pow_ne_zero 2 hUq)) 0,
      pderiv_const, zero_add, pderiv_div ((da_proj q 3).const_mul 4) ((da_barU q).fun_pow 2)
      (pow_ne_zero 2 hUq) 0, pderiv_const_mul 4 (da_proj q 3) 0, pderiv_proj,
      pderiv_sq (da_barU q) 0, (pderiv_barU q).1]
    simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, zero_sub]; field_simp [hUq]; ring
  · rw [pderiv_congr_on isOpen_barReducedExDom (fun p hp ↦ by rw [he_i (by decide) p hp,
      (pderiv_barU p).2.2.1]) hq 0, hdivV _ (differentiableAt_const 2) 0, pderiv_const, hV0q]; ring
  · rw [pderiv_congr_on isOpen_barReducedExDom (fun p hp ↦ by rw [he_i (by decide) p hp,
      (pderiv_barU p).2.1]) hq 0, hdivV _ (da_proj q 0) 0, pderiv_proj, hV0q]; simp; ring
  · rw [pderiv_congr_on isOpen_barReducedExDom (fun p hp ↦ by rw [he_i (by decide) p hp,
      (pderiv_barU p).1]) hq 0, hdivV _ (da_proj q 1) 0, pderiv_proj, hV0q]; simp; ring
  · rw [pderiv_congr_on isOpen_barReducedExDom (fun p hp ↦ by rw [he_i (by decide) p hp,
      (pderiv_barU p).2.1]) hq 2, hdivV _ (da_proj q 0) 2, pderiv_proj, hV2q]; simp; ring

/-- `deltaBarReducedEx` solves both `IsBarReducedSolOn` and `IsGR1SolOn` on `barReducedExDom`,
with strictly nonzero evaluations at `vec4 1 1 0 1`. -/
theorem barReduced_and_gr1_witness :
    IsBarReducedSolOn deltaBarReducedEx barReducedExDom ∧
      IsGR1SolOn deltaBarReducedEx barReducedExDom ∧
      barReducedRHS deltaBarReducedEx (vec4 1 1 0 1) ≠ 0 ∧
      gr1RHS deltaBarReducedEx (vec4 1 1 0 1) ≠ 0 := by
  have hbar : IsBarReducedSolOn deltaBarReducedEx barReducedExDom := by
    rw [isBarReducedSolOn_iff]; intro q hq
    rw [isBarReducedAt_iff, barReducedLHS_def, barReducedRHS_def]
    obtain ⟨h03, h02, _, _, _⟩ := barReduced_exp_derivs hq
    have hex : Real.exp (3 * deltaBarReducedEx q) = (barU q / barV q) ^ 3 := by
      rw [show 3 * deltaBarReducedEx q = (3 : ℕ) * deltaBarReducedEx q by norm_num,
        Real.exp_nat_mul, (barExp_eq_on hq).1]
    rw [hex, h03, h02]; field_simp [barU_ne_zero hq, barV_ne_zero hq]
  have hgr1 : IsGR1SolOn deltaBarReducedEx barReducedExDom := by
    rw [isGR1SolOn_iff]; intro q hq
    let Y : (Fin 4 → ℝ) → ℝ := fun p ↦ Real.sqrt (p 0 / p 1)
    obtain ⟨hq0, hq1, _, _⟩ := (mem_barReducedExDom_iff q).mp hq
    have hdiv : DifferentiableAt ℝ (fun p : Fin 4 → ℝ ↦ p 0 / p 1) q :=
      da_div (da_proj q 0) (da_proj q 1) hq1.ne'
    have hY : DifferentiableAt ℝ Y q := hdiv.sqrt (div_pos hq0 hq1).ne'
    have hYbar (k : Fin 4) (hk : k = 2 ∨ k = 3) : pderiv k Y q = 0 := by
      rw [show Y = fun p ↦ Real.sqrt (p 0 / p 1) from rfl, pderiv_sqrt hdiv (div_pos hq0 hq1).ne' k,
        pderiv_div (da_proj q 0) (da_proj q 1) hq1.ne' k, pderiv_proj, pderiv_proj]
      rcases hk with rfl | rfl <;> simp
    have hMS3 : ∀ p ∈ barReducedExDom,
        pderiv 1 deltaBarReducedEx p = Y p ^ 2 * pderiv 0 deltaBarReducedEx p := fun p hp ↦ by
      obtain ⟨hp0, hp1, _, _⟩ := (mem_barReducedExDom_iff p).mp hp
      obtain ⟨h0, h1⟩ := pderiv_deltaBarReducedEx_zero hp
      rw [h0, h1, show Y p ^ 2 = p 0 / p 1 from Real.sq_sqrt (div_pos hp0 hp1).le]
      field_simp [hp1.ne']
    have hYsq : ∀ p ∈ barReducedExDom, Y p ^ 2 = p 0 / p 1 := fun p hp ↦
      Real.sq_sqrt (div_pos ((mem_barReducedExDom_iff p).mp hp).1
        ((mem_barReducedExDom_iff p).mp hp).2.1).le
    have hYsq0 : pderiv 0 (fun p ↦ Y p ^ 2) q ≠ 0 := by
      rw [pderiv_congr_on isOpen_barReducedExDom hYsq hq 0,
        pderiv_div (da_proj q 0) (da_proj q 1) hq1.ne' 0, pderiv_proj, pderiv_proj]; simp [hq1.ne']
    have hΔ0 : pderiv 0 deltaBarReducedEx q ≠ 0 := by
      rw [(pderiv_deltaBarReducedEx_zero hq).1]
      exact neg_ne_zero.mpr (div_ne_zero hq1.ne' (mul_ne_zero (barU_ne_zero hq) (barV_ne_zero hq)))
    exact (isGR1At_iff_isBarReducedAt isOpen_barReducedExDom hq
      (contDiffOn_deltaBarReducedEx.of_le (by simp)) hY (hYbar 2 (Or.inl rfl))
      (hYbar 3 (Or.inr rfl)) hMS3 hYsq0 hΔ0).mpr ((isBarReducedSolOn_iff _ _).mp hbar q hq)
  refine ⟨hbar, hgr1, ?_, ?_⟩
  · obtain ⟨_, h02, _, _, _⟩ := barReduced_exp_derivs vec4_mem_barReducedExDom
    rw [barReducedRHS_def, h02, barV, barU]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
    norm_num
  · obtain ⟨_, h02, h01, h00, h21⟩ := barReduced_exp_derivs vec4_mem_barReducedExDom
    rw [gr1RHS_def, h02, h01, h00, h21, barV, barU]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num

/-! #### 1.3 Dual Eq. (20) and Eq. (18) witnesses from `X_shear` via `isGR2At_iff_isGR3At` and
`isGR1At_iff_isGR2At` -/

/-- Nonempty open domain for the dual Eq. (20) solution `xShearD`. -/
def xShearDDom : Set (Fin 4 → ℝ) :=
  {s : Fin 4 → ℝ | s 1 ≠ 0 ∧ 2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹ ≠ 0 ∧
    Real.exp (-s 0) - (s 1)⁻¹ ≠ 0}
lemma xShearDDom_def : xShearDDom = {s : Fin 4 → ℝ | s 1 ≠ 0 ∧
    2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹ ≠ 0 ∧ Real.exp (-s 0) - (s 1)⁻¹ ≠ 0} := by rw [xShearDDom]
lemma mem_xShearDDom_iff (s : Fin 4 → ℝ) : s ∈ xShearDDom ↔ s 1 ≠ 0 ∧
    2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹ ≠ 0 ∧ Real.exp (-s 0) - (s 1)⁻¹ ≠ 0 := by
  rw [xShearDDom_def]; rfl

theorem isOpen_xShearDDom : IsOpen xShearDDom := by
  let U1 : Set (Fin 4 → ℝ) := {s : Fin 4 → ℝ | s 1 ≠ 0}
  have hU1 : IsOpen U1 := (continuous_apply 1).isOpen_preimage _ isOpen_compl_singleton
  have hce : Continuous (fun s : Fin 4 → ℝ ↦ Real.exp (-s 0)) :=
    Real.continuous_exp.comp (continuous_apply 0).neg
  have hinv : ContinuousOn (fun s : Fin 4 → ℝ ↦ (s 1)⁻¹) U1 :=
    (continuous_apply 1).continuousOn.inv₀ fun _ hs ↦ hs
  have hcA : ContinuousOn (fun s : Fin 4 → ℝ ↦ 2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹) U1 :=
    ((continuous_const.mul (continuous_apply 3)).sub hce).continuousOn.add hinv
  have hcB : ContinuousOn (fun s : Fin 4 → ℝ ↦ Real.exp (-s 0) - (s 1)⁻¹) U1 :=
    hce.continuousOn.sub hinv
  rw [show xShearDDom = (U1 ∩ (fun s : Fin 4 → ℝ ↦ 2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹) ⁻¹'
      {(0 : ℝ)}ᶜ) ∩ (fun s : Fin 4 → ℝ ↦ Real.exp (-s 0) - (s 1)⁻¹) ⁻¹' {(0 : ℝ)}ᶜ by
    ext s; simp only [U1, mem_xShearDDom_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, and_assoc]]
  exact (hcB.mono Set.inter_subset_left).isOpen_inter_preimage
    (hcA.isOpen_inter_preimage hU1 isOpen_compl_singleton) isOpen_compl_singleton

theorem vec4_mem_xShearDDom : vec4 0 (-3 / 2) 0 1 ∈ xShearDDom := by
  rw [mem_xShearDDom_iff]; simp only [vec4_zero, vec4_one, vec4_three]; norm_num

/-- Dual Eq. (20) solution $d = D(\Delta, \theta, \bar{y}, \bar{z})$ (in logarithmic variable
$D = \ln d$) obtained by inverting `rationalTheta (r3OfX 1 X_shear)`:
$D(\Delta, \theta, \bar{y}, \bar{z}) = (2\bar{z} - e^{-\Delta} + \theta^{-1})^{-1} -
2(\bar{y} + \bar{z}^2)$. -/
noncomputable def xShearD (s : Fin 4 → ℝ) : ℝ :=
  (2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹)⁻¹ - 2 * (s 2 + s 3 ^ 2)
lemma xShearD_def : xShearD = fun s : Fin 4 → ℝ ↦
    (2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹)⁻¹ - 2 * (s 2 + s 3 ^ 2) := funext fun _ ↦ by rw [xShearD]
@[simp] lemma xShearD_apply (s : Fin 4 → ℝ) :
    xShearD s = (2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹)⁻¹ - 2 * (s 2 + s 3 ^ 2) := by rw [xShearD]
private noncomputable def xShearDenom (s : Fin 4 → ℝ) : ℝ := 2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹
private lemma xShearDenom_def : xShearDenom = fun s : Fin 4 → ℝ ↦
    2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹ := funext fun _ ↦ by rw [xShearDenom]

theorem contDiffOn_xShearD : ContDiffOn ℝ ∞ xShearD xShearDDom := by
  have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := xShearDDom)
  have hcA : ContDiffOn ℝ ∞ xShearDenom xShearDDom := by
    rw [xShearDenom_def]; exact ((contDiffOn_const.mul (hp 3)).sub ((hp 0).neg.exp)).add
      ((hp 1).inv fun _ hs ↦ ((mem_xShearDDom_iff _).mp hs).1)
  rw [xShearD_def]; exact (hcA.inv fun _ hs ↦ ((mem_xShearDDom_iff _).mp hs).2.1).sub
    (contDiffOn_const.mul ((hp 2).add ((hp 3).pow 2)))

/-- Nonempty open domain for the dual Eq. (18) solution `xShearDelta`. -/
def xShearDeltaDom : Set (Fin 4 → ℝ) :=
  {q : Fin 4 → ℝ | q 0 ≠ 0 ∧ q 1 + 2 * (q 2 + q 3 ^ 2) ≠ 0 ∧
    2 * q 3 * (q 1 + 2 * (q 2 + q 3 ^ 2)) - 1 ≠ 0 ∧
    0 < 2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹}
lemma xShearDeltaDom_def : xShearDeltaDom = {q : Fin 4 → ℝ | q 0 ≠ 0 ∧
    q 1 + 2 * (q 2 + q 3 ^ 2) ≠ 0 ∧ 2 * q 3 * (q 1 + 2 * (q 2 + q 3 ^ 2)) - 1 ≠ 0 ∧
    0 < 2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹} := by rw [xShearDeltaDom]
lemma mem_xShearDeltaDom_iff (q : Fin 4 → ℝ) : q ∈ xShearDeltaDom ↔ q 0 ≠ 0 ∧
    q 1 + 2 * (q 2 + q 3 ^ 2) ≠ 0 ∧ 2 * q 3 * (q 1 + 2 * (q 2 + q 3 ^ 2)) - 1 ≠ 0 ∧
    0 < 2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹ := by rw [xShearDeltaDom_def]; rfl

theorem isOpen_xShearDeltaDom : IsOpen xShearDeltaDom := by
  have hcC : Continuous (fun q : Fin 4 → ℝ ↦ q 1 + 2 * (q 2 + q 3 ^ 2)) := (continuous_apply 1).add
    (continuous_const.mul ((continuous_apply 2).add ((continuous_apply 3).pow 2)))
  have hcP : Continuous (fun q : Fin 4 → ℝ ↦ 2 * q 3 * (q 1 + 2 * (q 2 + q 3 ^ 2)) - 1) :=
    ((continuous_const.mul (continuous_apply 3)).mul hcC).sub continuous_const
  let U0 : Set (Fin 4 → ℝ) := {q : Fin 4 → ℝ | q 0 ≠ 0 ∧ q 1 + 2 * (q 2 + q 3 ^ 2) ≠ 0 ∧
    2 * q 3 * (q 1 + 2 * (q 2 + q 3 ^ 2)) - 1 ≠ 0}
  have hU0 : IsOpen U0 := ((continuous_apply 0).isOpen_preimage _ isOpen_compl_singleton).inter
    ((hcC.isOpen_preimage _ isOpen_compl_singleton).inter
      (hcP.isOpen_preimage _ isOpen_compl_singleton))
  have hcCinv : ContinuousOn (fun q : Fin 4 → ℝ ↦ (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹) U0 :=
    hcC.continuousOn.inv₀ fun _ h ↦ h.2.1
  have hc0inv : ContinuousOn (fun q : Fin 4 → ℝ ↦ (q 0)⁻¹) U0 :=
    (continuous_apply 0).continuousOn.inv₀ fun _ h ↦ h.1
  have hcB : ContinuousOn (fun q : Fin 4 → ℝ ↦
      2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹) U0 :=
    ((continuous_const.mul (continuous_apply 3)).continuousOn.sub hcCinv).add hc0inv
  rw [show xShearDeltaDom = U0 ∩ (fun q : Fin 4 → ℝ ↦
      2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹) ⁻¹' Set.Ioi 0 by
    ext q; simp only [mem_xShearDeltaDom_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
      Set.mem_ofPred_eq, U0, and_assoc]]
  exact hcB.isOpen_inter_preimage hU0 isOpen_Ioi

theorem vec4_mem_xShearDeltaDom : vec4 (-3 / 2) 1 0 1 ∈ xShearDeltaDom := by
  rw [mem_xShearDeltaDom_iff]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num

/-- Dual Eq. (18) solution $\Delta_h(\theta, D, \bar{y}, \bar{z}) =
-\ln(2\bar{z} - (D + 2(\bar{y} + \bar{z}^2))^{-1} + \theta^{-1})$ obtained by inverting
`rationalTheta (r3OfX 1 X_shear)` in $\Delta$. -/
noncomputable def xShearDelta (q : Fin 4 → ℝ) : ℝ :=
  -Real.log (2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹)
lemma xShearDelta_def : xShearDelta = fun q : Fin 4 → ℝ ↦
    -Real.log (2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹) :=
  funext fun _ ↦ by rw [xShearDelta]
@[simp] lemma xShearDelta_apply (q : Fin 4 → ℝ) :
    xShearDelta q = -Real.log (2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹) := by
  rw [xShearDelta]
private def xShearC (q : Fin 4 → ℝ) : ℝ := q 1 + 2 * (q 2 + q 3 ^ 2)
private noncomputable def xShearB (q : Fin 4 → ℝ) : ℝ := 2 * q 3 - (xShearC q)⁻¹ + (q 0)⁻¹
private lemma xShearC_def : xShearC = fun q : Fin 4 → ℝ ↦ q 1 + 2 * (q 2 + q 3 ^ 2) :=
  funext fun _ ↦ by rw [xShearC]
private lemma xShearB_def : xShearB = fun q : Fin 4 → ℝ ↦ 2 * q 3 - (xShearC q)⁻¹ + (q 0)⁻¹ :=
  funext fun _ ↦ by rw [xShearB]

theorem contDiffOn_xShearDelta : ContDiffOn ℝ ∞ xShearDelta xShearDeltaDom := by
  have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := ∞) i).contDiffOn (s := xShearDeltaDom)
  have hcC : ContDiffOn ℝ ∞ xShearC xShearDeltaDom := by
    rw [xShearC_def]; exact (hp 1).add (contDiffOn_const.mul ((hp 2).add ((hp 3).pow 2)))
  have hcB : ContDiffOn ℝ ∞ xShearB xShearDeltaDom := by
    rw [xShearB_def]; exact ((contDiffOn_const.mul (hp 3)).sub
      (hcC.inv fun _ hq ↦ ((mem_xShearDeltaDom_iff _).mp hq).2.1)).add
      ((hp 0).inv fun _ hq ↦ ((mem_xShearDeltaDom_iff _).mp hq).1)
  rw [xShearDelta_def]; exact (hcB.log fun _ hq ↦ ((mem_xShearDeltaDom_iff _).mp hq).2.2.2.ne').neg

private noncomputable def xShearThetaDom : Set (Fin 4 → ℝ) :=
  {p : Fin 4 → ℝ | p 1 + 2 * (p 2 + p 3 ^ 2) ≠ 0 ∧
    2 * p 3 * (p 1 + 2 * (p 2 + p 3 ^ 2)) - 1 ≠ 0 ∧
    Real.exp (-p 0) - (2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹) ≠ 0}

private lemma isOpen_xShearThetaDom : IsOpen xShearThetaDom := by
  have hcC : Continuous (fun p : Fin 4 → ℝ ↦ p 1 + 2 * (p 2 + p 3 ^ 2)) := (continuous_apply 1).add
    (continuous_const.mul ((continuous_apply 2).add ((continuous_apply 3).pow 2)))
  have hcP : Continuous (fun p : Fin 4 → ℝ ↦ 2 * p 3 * (p 1 + 2 * (p 2 + p 3 ^ 2)) - 1) :=
    ((continuous_const.mul (continuous_apply 3)).mul hcC).sub continuous_const
  let U0 : Set (Fin 4 → ℝ) := {p : Fin 4 → ℝ | p 1 + 2 * (p 2 + p 3 ^ 2) ≠ 0 ∧
    2 * p 3 * (p 1 + 2 * (p 2 + p 3 ^ 2)) - 1 ≠ 0}
  have hU0 : IsOpen U0 := (hcC.isOpen_preimage _ isOpen_compl_singleton).inter
    (hcP.isOpen_preimage _ isOpen_compl_singleton)
  have hcE : ContinuousOn (fun p : Fin 4 → ℝ ↦
      Real.exp (-p 0) - (2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹)) U0 :=
    (Real.continuous_exp.comp (continuous_apply 0).neg).continuousOn.sub
      ((continuous_const.mul (continuous_apply 3)).continuousOn.sub
        (hcC.continuousOn.inv₀ fun _ h ↦ h.1))
  rw [show xShearThetaDom = U0 ∩ (fun p : Fin 4 → ℝ ↦
      Real.exp (-p 0) - (2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹)) ⁻¹' {(0 : ℝ)}ᶜ by
    ext p; simp only [xShearThetaDom, U0, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, and_assoc]]
  exact hcE.isOpen_inter_preimage hU0 isOpen_compl_singleton

private lemma rationalTheta_X_shear_eq {p : Fin 4 → ℝ} (hp1 : p 1 + 2 * (p 2 + p 3 ^ 2) ≠ 0) :
    r3OfX 1 X_shear (coord3 (p 1) (p 2) (p 3)) = 2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹ ∧
      rationalTheta (r3OfX 1 X_shear) p =
        (Real.exp (-p 0) - (2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹))⁻¹ := by
  have h1 := (pderiv_X_shear (coord3 (p 1) (p 2) (p 3))).2.1
  have h2 := (pderiv_X_shear (coord3 (p 1) (p 2) (p 3))).2.2
  simp only [coord3_zero, coord3_one, coord3_two] at h1 h2
  have hr : r3OfX 1 X_shear (coord3 (p 1) (p 2) (p 3)) =
      2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹ := by
        rw [r3OfX_apply, one_mul, h1, h2]; field_simp [hp1]
  exact ⟨hr, by rw [rationalTheta_apply, hr]⟩

private lemma contDiffOn_rationalTheta_X_shear :
    ContDiffOn ℝ 2 (rationalTheta (r3OfX 1 X_shear)) xShearThetaDom := by
  have hp := fun i : Fin 4 ↦ (cd_proj (n := 4) (m := 2) i).contDiffOn (s := xShearThetaDom)
  have hcC : ContDiffOn ℝ 2 (fun p : Fin 4 → ℝ ↦ p 1 + 2 * (p 2 + p 3 ^ 2)) xShearThetaDom :=
    (hp 1).add (contDiffOn_const.mul ((hp 2).add ((hp 3).pow 2)))
  have hcG : ContDiffOn ℝ 2 (fun p : Fin 4 → ℝ ↦
      Real.exp (-p 0) - (2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹)) xShearThetaDom :=
    ((hp 0).neg.exp).sub ((contDiffOn_const.mul (hp 3)).sub (hcC.inv fun _ h ↦ h.1))
  exact (hcG.inv fun _ h ↦ h.2.2).congr fun p hp ↦ (rationalTheta_X_shear_eq hp.1).2

private lemma isGR2At_rationalTheta_X_shear_on {p : Fin 4 → ℝ} (hp : p ∈ xShearThetaDom) :
    IsGR2At (rationalTheta (r3OfX 1 X_shear)) p :=
  isGR2At_rationalTheta_r3OfX_one isOpen_univ (contDiff_X_shear.contDiffOn.of_le (by simp))
    isMongeAmpereSimSolOn_X_shear.1 (Set.mem_univ _)
    (by simpa [(pderiv_X_shear _).2.1] using hp.1) (by simpa [(pderiv_X_shear _).2.2] using hp.2.1)
    (by rw [(rationalTheta_X_shear_eq hp.1).1]; exact hp.2.2)

private lemma xShearTheta_mapsTo_xShearDDom {p : Fin 4 → ℝ} (hp : p ∈ xShearThetaDom) :
    vec4 (p 0) (rationalTheta (r3OfX 1 X_shear) p) (p 2) (p 3) ∈ xShearDDom ∧
      xShearD (vec4 (p 0) (rationalTheta (r3OfX 1 X_shear) p) (p 2) (p 3)) = p 1 := by
  have hΘ := (rationalTheta_X_shear_eq hp.1).2
  have hinv : (rationalTheta (r3OfX 1 X_shear) p)⁻¹ =
      Real.exp (-p 0) - (2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹) := by rw [hΘ, inv_inv]
  have hden : 2 * p 3 - Real.exp (-p 0) + (rationalTheta (r3OfX 1 X_shear) p)⁻¹ =
      (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹ := by rw [hinv]; ring
  have hsub : Real.exp (-p 0) - (rationalTheta (r3OfX 1 X_shear) p)⁻¹ =
      (2 * p 3 * (p 1 + 2 * (p 2 + p 3 ^ 2)) - 1) / (p 1 + 2 * (p 2 + p 3 ^ 2)) := by
    rw [hinv]; field_simp [hp.1]; ring
  refine ⟨?_, ?_⟩
  · rw [mem_xShearDDom_iff]; simp only [vec4_zero, vec4_one, vec4_three]
    exact ⟨by rw [hΘ]; exact inv_ne_zero hp.2.2, by rw [hden]; exact inv_ne_zero hp.1,
      by rw [hsub]; exact div_ne_zero hp.2.1 hp.1⟩
  · simp only [xShearD_apply, vec4_zero, vec4_one, vec4_two, vec4_three]; rw [hden, inv_inv]; ring

private lemma xShearTheta_mapsTo_xShearDeltaDom {p : Fin 4 → ℝ} (hp : p ∈ xShearThetaDom) :
    vec4 (rationalTheta (r3OfX 1 X_shear) p) (p 1) (p 2) (p 3) ∈ xShearDeltaDom ∧
      xShearDelta (vec4 (rationalTheta (r3OfX 1 X_shear) p) (p 1) (p 2) (p 3)) = p 0 := by
  have hΘ := (rationalTheta_X_shear_eq hp.1).2
  have hB : 2 * p 3 - (p 1 + 2 * (p 2 + p 3 ^ 2))⁻¹ +
      (rationalTheta (r3OfX 1 X_shear) p)⁻¹ = Real.exp (-p 0) := by rw [hΘ, inv_inv]; ring
  refine ⟨?_, ?_⟩
  · rw [mem_xShearDeltaDom_iff]; simp only [vec4_zero, vec4_one, vec4_two, vec4_three]
    exact ⟨by rw [hΘ]; exact inv_ne_zero hp.2.2, hp.1, hp.2.1, by rw [hB]; exact Real.exp_pos _⟩
  · simp only [xShearDelta_apply, vec4_zero, vec4_one, vec4_two, vec4_three]
    rw [hB, Real.log_exp, neg_neg]

/-- `xShearD` solves Eq. (20) on `xShearDDom` via `isGR2At_iff_isGR3At`. -/
theorem isGR3SolOn_xShearD : IsGR3SolOn xShearD xShearDDom := by
  rw [isGR3SolOn_iff]; intro s hs
  obtain ⟨hs1, hsA, hsB⟩ := (mem_xShearDDom_iff s).mp hs
  let r := vec4 (s 0) (xShearD s) (s 2) (s 3)
  have hC : r 1 + 2 * (r 2 + r 3 ^ 2) = (2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹)⁻¹ := by
    simp only [r, vec4_one, vec4_two, vec4_three, xShearD_apply]; ring
  have hr_mem : r ∈ xShearThetaDom := by
    refine ⟨by rw [hC]; exact inv_ne_zero hsA, ?_, ?_⟩
    · have heq : 2 * r 3 * (r 1 + 2 * (r 2 + r 3 ^ 2)) - 1 =
          (Real.exp (-s 0) - (s 1)⁻¹) / (2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹) := by
        rw [hC]; simp only [r, vec4_three]
        rw [eq_div_iff hsA, sub_mul, mul_assoc, inv_mul_cancel₀ hsA, mul_one]; ring
      rw [heq]; exact div_ne_zero hsB hsA
    · rw [show Real.exp (-r 0) - (2 * r 3 - (r 1 + 2 * (r 2 + r 3 ^ 2))⁻¹) = (s 1)⁻¹ by
        rw [hC, inv_inv]; simp only [r, vec4_zero, vec4_three]; ring]; exact inv_ne_zero hs1
  have hΘr : rationalTheta (r3OfX 1 X_shear) r = s 1 := by
    rw [(rationalTheta_X_shear_eq hr_mem.1).2, hC, inv_inv]; simp only [r, vec4_zero, vec4_three]
    rw [show Real.exp (-s 0) - (2 * s 3 - (2 * s 3 - Real.exp (-s 0) + (s 1)⁻¹)) = (s 1)⁻¹
      by ring, inv_inv]
  have hs_eq : vec4 (r 0) (rationalTheta (r3OfX 1 X_shear) r) (r 2) (r 3) = s := by
    ext i; fin_cases i <;> [rfl; exact hΘr; rfl; rfl]
  rw [← hs_eq]; exact (isGR2At_iff_isGR3At isOpen_xShearThetaDom isOpen_xShearDDom
    contDiffOn_rationalTheta_X_shear (contDiffOn_xShearD.of_le (by simp))
    (fun _ hp ↦ (xShearTheta_mapsTo_xShearDDom hp).1)
    (fun _ hp ↦ (xShearTheta_mapsTo_xShearDDom hp).2) hr_mem).mp
    (isGR2At_rationalTheta_X_shear_on hr_mem)

/-- `xShearDelta` solves Eq. (18) on `xShearDeltaDom` via `isGR1At_iff_isGR2At`. -/
theorem isGR1SolOn_xShearDelta : IsGR1SolOn xShearDelta xShearDeltaDom := by
  rw [isGR1SolOn_iff]; intro q hq
  obtain ⟨hq0, hqC, hqP, hqB⟩ := (mem_xShearDeltaDom_iff q).mp hq
  let r := vec4 (xShearDelta q) (q 1) (q 2) (q 3)
  have hexp : Real.exp (-r 0) = 2 * q 3 - (q 1 + 2 * (q 2 + q 3 ^ 2))⁻¹ + (q 0)⁻¹ := by
    simp only [r, vec4_zero, xShearDelta_apply, neg_neg]; exact Real.exp_log hqB
  have hr_mem : r ∈ xShearThetaDom := by
    refine ⟨by simpa [r] using hqC, by simpa [r] using hqP, ?_⟩
    rw [show Real.exp (-r 0) - (2 * r 3 - (r 1 + 2 * (r 2 + r 3 ^ 2))⁻¹) = (q 0)⁻¹ by
      rw [hexp]; simp only [r, vec4_one, vec4_two, vec4_three]; ring]; exact inv_ne_zero hq0
  have hΘr : rationalTheta (r3OfX 1 X_shear) r = q 0 := by
    rw [(rationalTheta_X_shear_eq hr_mem.1).2, show Real.exp (-r 0) -
      (2 * r 3 - (r 1 + 2 * (r 2 + r 3 ^ 2))⁻¹) = (q 0)⁻¹ by
        rw [hexp]; simp only [r, vec4_one, vec4_two, vec4_three]; ring, inv_inv]
  have hq_eq : vec4 (rationalTheta (r3OfX 1 X_shear) r) (r 1) (r 2) (r 3) = q := by
    ext i; fin_cases i <;> [exact hΘr; rfl; rfl; rfl]
  rw [← hq_eq]; exact (isGR1At_iff_isGR2At isOpen_xShearDeltaDom isOpen_xShearThetaDom
    (contDiffOn_xShearDelta.of_le (by simp)) contDiffOn_rationalTheta_X_shear
    (fun _ hp ↦ (xShearTheta_mapsTo_xShearDeltaDom hp).1)
    (fun _ hp ↦ (xShearTheta_mapsTo_xShearDeltaDom hp).2) hr_mem).mpr
    (isGR2At_rationalTheta_X_shear_on hr_mem)

private lemma xShearD_gr3LHS_at : gr3LHS xShearD (vec4 0 (-3 / 2) 0 1) = -1152 := by
  let s₀ := vec4 0 (-3 / 2) 0 1; have hs₀ : s₀ ∈ xShearDDom := vec4_mem_xShearDDom
  have daA {s : Fin 4 → ℝ} (hs : s ∈ xShearDDom) : DifferentiableAt ℝ xShearDenom s := by
    rw [xShearDenom_def]
    exact (((da_proj s 3).const_mul 2).fun_sub (da_proj s 0).fun_neg.exp).fun_add
      ((da_proj s 1).fun_inv ((mem_xShearDDom_iff s).mp hs).1)
  have hS1 {s : Fin 4 → ℝ} (hs : s ∈ xShearDDom) : pderiv 0 xShearDenom s = Real.exp (-s 0) ∧
      pderiv 1 xShearDenom s = -(s 1 ^ 2)⁻¹ ∧ pderiv 3 xShearDenom s = 2 := by
    have hd := daA hs; rw [xShearDenom_def] at hd
    refine ⟨pderiv_upd hd ?_, pderiv_upd hd ?_, pderiv_upd hd ?_⟩
    · simpa [xShearDenom, Function.update_apply] using (((hasDerivAt_const (s 0) (2 * s 3)).fun_sub
        ((hasDerivAt_id' (s 0)).fun_neg).exp).add_const (s 1)⁻¹).congr_deriv (by ring)
    · simpa [xShearDenom, Function.update_apply] using ((hasDerivAt_const (s 1)
        (2 * s 3 - Real.exp (-s 0))).fun_add (hasDerivAt_inv
        ((mem_xShearDDom_iff s).mp hs).1)).congr_deriv (by ring)
    · simpa [xShearDenom,
      Function.update_apply] using ((((hasDerivAt_id' (s 3)).const_mul 2).sub_const
        (Real.exp (-s 0))).add_const (s 1)⁻¹).congr_deriv (by ring)
  have hD1 : ∀ s ∈ xShearDDom, pderiv 0 xShearD s = -(Real.exp (-s 0) * (xShearDenom s ^ 2)⁻¹) ∧
      pderiv 1 xShearD s = (s 1 ^ 2)⁻¹ * (xShearDenom s ^ 2)⁻¹ ∧
      pderiv 3 xShearD s = -(2 * (xShearDenom s ^ 2)⁻¹) - 4 * s 3 := fun s hs ↦ by
    have hdA := daA hs; have hAn : xShearDenom s ≠ 0 := ((mem_xShearDDom_iff s).mp hs).2.1
    have hdB : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ 2 * (y 2 + y 3 ^ 2)) s :=
      ((da_proj s 2).fun_add ((da_proj s 3).fun_pow 2)).const_mul 2
    have hpd (i : Fin 4) : pderiv i xShearD s = -(xShearDenom s ^ 2)⁻¹ * pderiv i xShearDenom s -
        (if i = 2 then 2 else if i = 3 then 4 * s 3 else 0) := by
      rw [pderiv_congr_on isOpen_xShearDDom (g := fun u ↦ (xShearDenom u)⁻¹ - 2 * (u 2 + u 3 ^ 2))
        (fun u _ ↦ by rw [xShearD_apply, xShearDenom]) hs i, pderiv_sub (hdA.fun_inv hAn) hdB i,
        pderiv_inv hdA hAn i,
          pderiv_const_mul 2 ((da_proj s 2).fun_add ((da_proj s 3).fun_pow 2)) i,
        pderiv_add (da_proj s 2) ((da_proj s 3).fun_pow 2) i, pderiv_sq (da_proj s 3) i,
        pderiv_proj, pderiv_proj]; fin_cases i <;> simp; ring
    exact ⟨by rw [hpd 0, (hS1 hs).1]; simp [mul_comm], by rw [hpd 1, (hS1 hs).2.1]; simp; ring,
      by rw [hpd 3, (hS1 hs).2.2]; simp; ring⟩
  have hA0s : xShearDenom s₀ = 1 / 3 := by
    rw [xShearDenom]; simp only [s₀, vec4_zero, vec4_one, vec4_three]; norm_num
  have hAsq : DifferentiableAt ℝ (fun u ↦ (xShearDenom u ^ 2)⁻¹) s₀ :=
    ((daA hs₀).fun_pow 2).fun_inv (by rw [hA0s]; norm_num)
  have hpdAsq (i : Fin 4) : pderiv i (fun u ↦ (xShearDenom u ^ 2)⁻¹) s₀ =
      -(2 * xShearDenom s₀ * pderiv i xShearDenom s₀ / (xShearDenom s₀ ^ 2) ^ 2) := by
    rw [pderiv_inv ((daA hs₀).fun_pow 2) (by rw [hA0s]; norm_num) i, pderiv_sq (daA hs₀) i]; ring
  have hs1n : s₀ 1 ≠ 0 := by simp [s₀]
  have h00 : pderiv 0 (pderiv 0 xShearD) s₀ = 63 := by
    rw [pderiv_congr_on isOpen_xShearDDom (fun u hu ↦ (hD1 u hu).1) hs₀ 0, pderiv_neg,
      pderiv_mul (da_proj s₀ 0).fun_neg.exp hAsq 0, pderiv_exp (da_proj s₀ 0).fun_neg 0,
      pderiv_neg, pderiv_proj, hpdAsq 0, (hS1 hs₀).1, hA0s]; simp [s₀]; norm_num
  have h01' (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      pderiv i (pderiv 1 xShearD) s₀ = if i = 0 then -24 else 16 := by
    rw [pderiv_congr_on isOpen_xShearDDom (fun u hu ↦ (hD1 u hu).2.1) hs₀ i,
      pderiv_mul (((da_proj s₀ 1).fun_pow 2).fun_inv (pow_ne_zero 2 hs1n)) hAsq i,
      pderiv_inv ((da_proj s₀ 1).fun_pow 2) (pow_ne_zero 2 hs1n) i, pderiv_sq (da_proj s₀ 1) i,
      pderiv_proj, hpdAsq i, hA0s]
    rcases hi with rfl | rfl <;> [rw [(hS1 hs₀).1]; rw [(hS1 hs₀).2.1]] <;> simp [s₀] <;> norm_num
  have h03' (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      pderiv i (pderiv 3 xShearD) s₀ = if i = 0 then 108 else -48 := by
    rw [pderiv_congr_on isOpen_xShearDDom (fun u hu ↦ (hD1 u hu).2.2) hs₀ i,
      pderiv_sub (hAsq.const_mul 2 |>.fun_neg) ((da_proj s₀ 3).const_mul 4) i, pderiv_neg,
      pderiv_const_mul 2 hAsq i, pderiv_const_mul 4 (da_proj s₀ 3) i, pderiv_proj, hpdAsq i, hA0s]
    rcases hi with rfl | rfl <;> [rw [(hS1 hs₀).1]; rw [(hS1 hs₀).2.1]] <;> simp [s₀] <;> norm_num
  have h10 : pderiv 1 (pderiv 0 xShearD) s₀ = -24 := by
    rw [pderiv_comm_on isOpen_xShearDDom (contDiffOn_xShearD.of_le (by simp)) hs₀ 1 0,
      h01' 0 (Or.inl rfl)]; simp
  obtain ⟨hd0, hd1, hd3⟩ := hD1 s₀ hs₀
  rw [hA0s] at hd0 hd1 hd3; simp only [s₀, vec4_zero, vec4_one, vec4_three] at hd0 hd1 hd3
  rw [gr3LHS_def, gr3LHSMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]
  rw [hd0, hd1, hd3, h00, h01' 0 (Or.inl rfl), h01' 1 (Or.inr rfl), h03' 0 (Or.inl rfl),
    h03' 1 (Or.inr rfl), h10]; norm_num [s₀]

private lemma xShearDelta_gr1LHS_at : gr1LHS xShearDelta (vec4 (-3 / 2) 1 0 1) = -128 / 729 := by
  let q₀ := vec4 (-3 / 2) 1 0 1; have hq₀ : q₀ ∈ xShearDeltaDom := vec4_mem_xShearDeltaDom
  have heneg : ∀ p ∈ xShearDeltaDom, Real.exp (-xShearDelta p) = xShearB p := fun p hp ↦ by
    rw [xShearDelta_apply, neg_neg, xShearB, xShearC]
    exact Real.exp_log ((mem_xShearDeltaDom_iff p).mp hp).2.2.2
  have daC (p : Fin 4 → ℝ) : DifferentiableAt ℝ xShearC p := by
    rw [xShearC_def]; exact (da_proj p 1).fun_add
      (((da_proj p 2).fun_add ((da_proj p 3).fun_pow 2)).const_mul 2)
  have hC0 {p : Fin 4 → ℝ} (hp : p ∈ xShearDeltaDom) : xShearC p ≠ 0 := by
    rw [xShearC]; exact ((mem_xShearDeltaDom_iff p).mp hp).2.1
  have hB1 : ∀ p ∈ xShearDeltaDom, pderiv 0 xShearB p = -(p 0 ^ 2)⁻¹ ∧
      pderiv 1 xShearB p = (xShearC p ^ 2)⁻¹ ∧
      pderiv 3 xShearB p = 2 + 4 * p 3 * (xShearC p ^ 2)⁻¹ := fun p hp ↦ by
    have hp0 := ((mem_xShearDeltaDom_iff p).mp hp).1; have hCn := hC0 hp
    have hdB : DifferentiableAt ℝ xShearB p := by
      rw [xShearB_def]; exact (((da_proj p 3).const_mul 2).fun_sub ((daC p).fun_inv hCn)).fun_add
        ((da_proj p 0).fun_inv hp0)
    rw [xShearB_def] at hdB; refine ⟨pderiv_upd hdB ?_, pderiv_upd hdB ?_, pderiv_upd hdB ?_⟩
    · simpa [xShearB, xShearC, Function.update_apply] using ((hasDerivAt_const (p 0)
        (2 * p 3 - (xShearC p)⁻¹)).fun_add (hasDerivAt_inv hp0)).congr_deriv (by ring)
    · have hc : HasDerivAt (fun t ↦ t + 2 * (p 2 + p 3 ^ 2)) 1 (p 1) := by
        simpa using (hasDerivAt_id' (p 1)).add_const (2 * (p 2 + p 3 ^ 2))
      simpa [xShearB, xShearC, Function.update_apply] using
        (((hasDerivAt_const (p 1) (2 * p 3)).fun_sub (hc.inv hCn)).add_const (p 0)⁻¹).congr_deriv
          (by ring)
    · have hc : HasDerivAt (fun t ↦ p 1 + 2 * (p 2 + t ^ 2)) (4 * p 3) (p 3) := by
        simpa using ((((hasDerivAt_pow 2 (p 3)).const_add (p 2)).const_mul 2).const_add
          (p 1)).congr_deriv (by ring)
      simpa [xShearB, xShearC, Function.update_apply] using
        ((((hasDerivAt_id' (p 3)).const_mul 2).fun_sub (hc.inv hCn)).add_const (p 0)⁻¹).congr_deriv
          (by ring)
  have hpe {j : Fin 4} (p : Fin 4 → ℝ) (hp : p ∈ xShearDeltaDom) :
      pderiv j (fun u ↦ Real.exp (-xShearDelta u)) p = pderiv j xShearB p :=
    pderiv_congr_on isOpen_xShearDeltaDom heneg hp j
  have hq0n : q₀ 0 ≠ 0 := by simp [q₀]
  have h00 : pderiv 0 (pderiv 0 (fun u ↦ Real.exp (-xShearDelta u))) q₀ = -16 / 27 := by
    rw [pderiv_congr_on isOpen_xShearDeltaDom (fun p hp ↦ by rw [hpe p hp, (hB1 p hp).1]) hq₀ 0,
      pderiv_neg, pderiv_inv ((da_proj q₀ 0).fun_pow 2) (pow_ne_zero 2 hq0n) 0,
      pderiv_sq (da_proj q₀ 0) 0, pderiv_proj]; simp [q₀]; norm_num
  have h01 : pderiv 0 (pderiv 1 (fun u ↦ Real.exp (-xShearDelta u))) q₀ = 0 := by
    rw [pderiv_congr_on isOpen_xShearDeltaDom (fun p hp ↦ by rw [hpe p hp, (hB1 p hp).2.1]) hq₀ 0]
    exact pderiv_upd (((daC q₀).fun_pow 2).fun_inv (pow_ne_zero 2 (hC0 hq₀)))
      (by simpa [xShearC, Function.update_apply] using hasDerivAt_const (q₀ 0) _)
  have h03 : pderiv 0 (pderiv 3 (fun u ↦ Real.exp (-xShearDelta u))) q₀ = 0 := by
    rw [pderiv_congr_on isOpen_xShearDeltaDom (fun p hp ↦ by rw [hpe p hp, (hB1 p hp).2.2]) hq₀ 0]
    exact pderiv_upd ((differentiableAt_const 2).fun_add (((da_proj q₀ 3).const_mul 4).fun_mul
      (((daC q₀).fun_pow 2).fun_inv (pow_ne_zero 2 (hC0 hq₀)))))
      (by simpa [xShearC, Function.update_apply] using hasDerivAt_const (q₀ 0) _)
  have h31 : pderiv 3 (pderiv 1 (fun u ↦ Real.exp (-xShearDelta u))) q₀ = -8 / 27 := by
    rw [pderiv_congr_on isOpen_xShearDeltaDom (fun p hp ↦ by rw [hpe p hp, (hB1 p hp).2.1]) hq₀ 3,
      pderiv_inv ((daC q₀).fun_pow 2) (pow_ne_zero 2 (hC0 hq₀)) 3, pderiv_sq (daC q₀) 3]
    have hc3 : pderiv 3 xShearC q₀ = 4 := pderiv_upd (daC q₀) (by
      simpa [xShearC, q₀, vec4_one, vec4_two, vec4_three, Function.update_apply] using
        ((((hasDerivAt_pow 2 (q₀ 3)).const_add (q₀ 2)).const_mul 2).const_add
          (q₀ 1)).congr_deriv (by simp [q₀]; norm_num))
    rw [hc3, show xShearC q₀ = 3 by rw [xShearC]; simp [q₀]; norm_num]; norm_num
  rw [gr1LHS_def, show xShearDelta q₀ = 0 by rw [xShearDelta_apply]; simp [q₀]; norm_num,
    h03, h01, h00, h31]; norm_num

/-- Joint non-trivial witness connecting `X_shear`, `rationalTheta (r3OfX 1 X_shear)` (Eq.
(19)), `xShearD` (Eq. (20) via `isGR2At_iff_isGR3At`), and `xShearDelta` (Eq.
(18) via `isGR1At_iff_isGR2At`), with strictly nonzero PDE evaluations on both sides of
Eqs. (20) and (18). -/
theorem xShear_gr1_gr2_gr3_joint_witness :
    IsGR3SolOn xShearD xShearDDom ∧ IsGR1SolOn xShearDelta xShearDeltaDom ∧
      IsGR2At (rationalTheta (r3OfX 1 X_shear)) (vec4 0 1 0 1) ∧
      xShearD (vec4 0 (rationalTheta (r3OfX 1 X_shear) (vec4 0 1 0 1)) 0 1) = 1 ∧
      xShearDelta (vec4 (rationalTheta (r3OfX 1 X_shear) (vec4 0 1 0 1)) 1 0 1) = 0 ∧
      gr3LHS xShearD (vec4 0 (-3 / 2) 0 1) ≠ 0 ∧ gr3RHS xShearD (vec4 0 (-3 / 2) 0 1) ≠ 0 ∧
      gr1LHS xShearDelta (vec4 (-3 / 2) 1 0 1) ≠ 0 ∧
        gr1RHS xShearDelta (vec4 (-3 / 2) 1 0 1) ≠ 0 := by
  have hΘ0 : rationalTheta (r3OfX 1 X_shear) (vec4 0 1 0 1) = -3 / 2 := by
    rw [(rationalTheta_X_shear_eq (by simp; norm_num : (vec4 0 1 0 1 : Fin 4 → ℝ) 1 +
      2 * ((vec4 0 1 0 1 : Fin 4 → ℝ) 2 + (vec4 0 1 0 1 : Fin 4 → ℝ) 3 ^ 2) ≠ 0)).2]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num
  have h3L : gr3LHS xShearD (vec4 0 (-3 / 2) 0 1) ≠ 0 := by rw [xShearD_gr3LHS_at]; norm_num
  have h3R : gr3RHS xShearD (vec4 0 (-3 / 2) 0 1) ≠ 0 := by
    rw [← (isGR3At_iff _ _).mp ((isGR3SolOn_iff _ _).mp isGR3SolOn_xShearD _ vec4_mem_xShearDDom)]
    exact h3L
  have h1L : gr1LHS xShearDelta (vec4 (-3 / 2) 1 0 1) ≠ 0 := by
    rw [xShearDelta_gr1LHS_at]; norm_num
  have h1R : gr1RHS xShearDelta (vec4 (-3 / 2) 1 0 1) ≠ 0 := by
    rw [← (isGR1At_iff _ _).mp ((isGR1SolOn_iff _ _).mp isGR1SolOn_xShearDelta _
      vec4_mem_xShearDeltaDom)]; exact h1L
  refine ⟨isGR3SolOn_xShearD, isGR1SolOn_xShearDelta, isGR2At_rationalTheta_X_shear_witness,
    ?_, ?_, h3L, h3R, h1L, h1R⟩
  · rw [hΘ0]; simp only [xShearD_apply, vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num
  · rw [hΘ0]; simp only [xShearDelta_apply, vec4_zero, vec4_one, vec4_two, vec4_three]; norm_num

end Papers.arxiv_0903_4440
