module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.WeightedEnergy

/-!
# Shared Sobolev, Bilinear, and Background Bounds for Energy Estimates

This module provides reusable 3D periodic Sobolev product and `L^∞` embedding constants,
weighted-norm domination lemmas, total-density coercivity bounds, divergence and Laplacian
Cauchy–Schwarz helpers, and uniform background regularity bounds on `[0, T]` used across the
low-order and high-order energy estimates (Section 2 of `arXiv:0905.2893v1`).

## Main declarations

* `Papers.arxiv_0905_2893.sobolevProductConst`, `Papers.arxiv_0905_2893.sobolevProduct_le`:
  3D periodic Sobolev product inequality `‖f g‖_{L²}² ≤ C_S ‖f‖_{H¹}² ‖g‖_{H¹}²`.
* `Papers.arxiv_0905_2893.sobolevSupConst`, `Papers.arxiv_0905_2893.sobolevSup_le`:
  3D periodic Sobolev `H² ↪ L^∞` inequality `|f(x)|² ≤ C_S' ‖f‖_{H²}²`.
* `Papers.arxiv_0905_2893.HasBackgroundBounds`,
  `Papers.arxiv_0905_2893.exists_backgroundBounds`:
  uniform `L^∞` bounds on `[0, T] × 𝕋³` for the smooth limiting solution `(D, Z, E, v)` and its
  spatial and time derivatives needed in Section 2.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`):
  * Lemma 2.1, eq. (2.12):
    `Papers.arxiv_0905_2893.sobolevProductConst`, `Papers.arxiv_0905_2893.sobolevProduct_le`
  * Section 2 Sobolev `H²(𝕋³) ↪ L^∞(𝕋³)` and background regularity bounds:
    `Papers.arxiv_0905_2893.sobolevSupConst`, `Papers.arxiv_0905_2893.sobolevSup_le`,
    `Papers.arxiv_0905_2893.HasBackgroundBounds`,
    `Papers.arxiv_0905_2893.exists_backgroundBounds`

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. 3D Periodic Sobolev Product and `L^∞` Constants -/

section SobolevConstants

/-- Canonical positive constant `C_S` in the 3D periodic product estimate
`‖f g‖_{L²}² ≤ C_S ‖f‖_{H¹}² ‖g‖_{H¹}²`. -/
def sobolevProductConst : ℝ :=
  Classical.choose exists_smooth_mul_l2_sq_le_h1_sq

theorem sobolevProductConst_pos : 0 < sobolevProductConst :=
  (Classical.choose_spec exists_smooth_mul_l2_sq_le_h1_sq).1

/-- Smooth 3D periodic Sobolev product inequality:
`torusL2Sq (f * g) ≤ sobolevProductConst * torusH1Sq f * torusH1Sq g`. -/
theorem sobolevProduct_le {f g : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (hg : IsSmoothTorus g) :
    torusL2Sq (fun x ↦ f x * g x) ≤ sobolevProductConst * torusH1Sq f * torusH1Sq g := by
  rw [torusL2Sq_def, torusH1Sq_def, torusH1Sq_def, torusVecL2Sq_def, torusVecL2Sq_def]
  simp only [torusGrad_apply, torusL2Sq_def]
  exact (Classical.choose_spec exists_smooth_mul_l2_sq_le_h1_sq).2 f g
    ((isSmoothTorus_iff f).1 hf) ((isSmoothTorus_iff g).1 hg)

/-- Canonical positive constant `C_S'` in the 3D periodic embedding `H²(𝕋³) ↪ L^∞(𝕋³)`:
`(f x)² ≤ C_S' ‖f‖_{H²}²`. -/
def sobolevSupConst : ℝ :=
  Classical.choose exists_smooth_sq_le_h2_sq

theorem sobolevSupConst_pos : 0 < sobolevSupConst :=
  (Classical.choose_spec exists_smooth_sq_le_h2_sq).1

/-- Smooth 3D periodic `H² ↪ L^∞` embedding: `(f x)² ≤ sobolevSupConst * torusH2Sq f`. -/
theorem sobolevSup_le {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) (x : UnitAddTorus (Fin 3)) :
    (f x) ^ 2 ≤ sobolevSupConst * torusH2Sq f := by
  rw [torusH2Sq_def, torusH1Sq_def, torusVecL2Sq_def]
  simp only [torusGrad_apply, torusL2Sq_def]
  exact (Classical.choose_spec exists_smooth_sq_le_h2_sq).2 f ((isSmoothTorus_iff f).1 hf) x

/-- Scalar-vector `H¹ × H¹ → L²` product estimate on `UnitAddTorus (Fin 3)`. -/
theorem sobolevProduct_scalar_vec_le {f : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hF : IsSmoothTorusVec F) :
    torusVecL2Sq (fun x j ↦ f x * F x j) ≤ sobolevProductConst * torusH1Sq f * torusVecH1Sq F := by
  rw [torusVecL2Sq_def, torusVecH1Sq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact sobolevProduct_le hf ((isSmoothTorusVec_iff F).1 hF j)

/-- Scalar-vector `H² × L² → L²` product estimate on `UnitAddTorus (Fin 3)`. -/
theorem sobolevSup_scalar_vec_le {f : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hf : IsSmoothTorus f) (hF : IsSmoothTorusVec F) :
    torusVecL2Sq (fun x j ↦ f x * F x j) ≤ sobolevSupConst * torusH2Sq f * torusVecL2Sq F := by
  have hnonneg : 0 ≤ sobolevSupConst * torusH2Sq f :=
    mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg f)
  rw [torusVecL2Sq_def, torusVecL2Sq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hbd := torusL2Sq_mul_le_sup_mul hf ((isSmoothTorusVec_iff F).1 hF j)
    (M := Real.sqrt (sobolevSupConst * torusH2Sq f)) fun x ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (sobolevSup_le hf x)
  rwa [Real.sq_sqrt hnonneg] at hbd

/-- Vector-scalar `H² × L² → L²` product estimate on `UnitAddTorus (Fin 3)`. -/
theorem sobolevSup_vec_scalar_le {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    {g : UnitAddTorus (Fin 3) → ℝ} (hF : IsSmoothTorusVec F) (hg : IsSmoothTorus g) :
    torusVecL2Sq (fun x j ↦ F x j * g x) ≤ sobolevSupConst * torusVecH2Sq F * torusL2Sq g := by
  rw [torusVecL2Sq_def, torusVecH2Sq_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (isSmoothTorusVec_iff F).1 hF j
  have hnonneg : 0 ≤ sobolevSupConst * torusH2Sq (fun x ↦ F x j) :=
    mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _)
  have hbd := torusL2Sq_mul_le_sup_mul hj hg
    (M := Real.sqrt (sobolevSupConst * torusH2Sq (fun x ↦ F x j))) fun x ↦ by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (sobolevSup_le hj x)
  rwa [Real.sq_sqrt hnonneg] at hbd

private lemma integrable_sq_of_isSmoothTorus {p : UnitAddTorus (Fin 3) → ℝ}
    (hp : IsSmoothTorus p) : Integrable (fun x : UnitAddTorus (Fin 3) ↦ (p x) ^ 2) := by
  simpa only [sq] using integrable_of_isSmoothTorus (hp.mul hp)

/-- `H² × H¹ → L²` estimate for the advection operator `(u · ∇) v`. -/
theorem sobolevSup_advect_le {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) :
    torusVecL2Sq (torusAdvect u v) ≤
      3 * sobolevSupConst * torusVecH2Sq u *
        (∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v x k))) := by
  have hu' := (isSmoothTorusVec_iff u).1 hu
  have hv' := (isSmoothTorusVec_iff v).1 hv
  have hadv' := (isSmoothTorusVec_iff (torusAdvect u v)).1 (hu.torusAdvect hv)
  rw [torusVecL2Sq_def]
  have hcomp : ∀ k : Fin 3,
      torusL2Sq (fun x ↦ torusAdvect u v x k) ≤
        3 * sobolevSupConst * torusVecH2Sq u * torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by
    intro k
    have hpt : ∀ x, (torusAdvect u v x k) ^ 2 ≤
        3 * ∑ j : Fin 3, (u x j * torusGrad (fun y ↦ v y k) x j) ^ 2 := by
      intro x
      simp only [torusAdvect_apply, torusGrad_apply, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u x 0 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 0 x -
          u x 1 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 1 x),
        sq_nonneg (u x 0 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 0 x -
          u x 2 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 2 x),
        sq_nonneg (u x 1 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 1 x -
          u x 2 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 2 x)]
    have hterm_int : ∀ j : Fin 3,
        Integrable (fun x : UnitAddTorus (Fin 3) ↦
          (u x j * torusGrad (fun y ↦ v y k) x j) ^ 2) := fun j ↦
      integrable_sq_of_isSmoothTorus
        ((hu' j).mul ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j))
    have hint1 : torusL2Sq (fun x ↦ torusAdvect u v x k) ≤
        3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) := by
      rw [torusL2Sq_def]
      have hsum_int : (∫ x : UnitAddTorus (Fin 3),
            3 * ∑ j : Fin 3, (u x j * torusGrad (fun y ↦ v y k) x j) ^ 2) =
          3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) := by
        rw [integral_const_mul]
        simp only [Fin.sum_univ_three, torusL2Sq_def]
        rw [integral_add
            (f := fun x ↦ (u x 0 * torusGrad (fun y ↦ v y k) x 0) ^ 2 +
              (u x 1 * torusGrad (fun y ↦ v y k) x 1) ^ 2)
            (g := fun x ↦ (u x 2 * torusGrad (fun y ↦ v y k) x 2) ^ 2)
            ((hterm_int 0).add (hterm_int 1)) (hterm_int 2),
          integral_add (hterm_int 0) (hterm_int 1)]
      rw [← hsum_int]
      refine integral_mono (integrable_sq_of_isSmoothTorus (hadv' k)) ?_ hpt
      simp only [Fin.sum_univ_three]
      exact (((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).const_mul 3
    have hsum_bd : ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) ≤
        sobolevSupConst * torusVecH2Sq u * torusVecL2Sq (torusGrad (fun y ↦ v y k)) := by
      rw [torusVecH2Sq_def, torusVecL2Sq_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnonneg : 0 ≤ sobolevSupConst * torusH2Sq (fun x ↦ u x j) :=
        mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _)
      have hbd := torusL2Sq_mul_le_sup_mul (hu' j)
        ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j)
        (M := Real.sqrt (sobolevSupConst * torusH2Sq (fun x ↦ u x j))) fun x ↦ by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (sobolevSup_le (hu' j) x)
      rw [Real.sq_sqrt hnonneg] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i ↦ sobolevSupConst * torusH2Sq (fun x ↦ u x i))
          (fun i _ ↦ mul_nonneg sobolevSupConst_pos.le (torusH2Sq_nonneg _))
          (Finset.mem_univ j))
        (torusL2Sq_nonneg _))
    linarith
  calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect u v x k)
      ≤ ∑ k : Fin 3, 3 * sobolevSupConst * torusVecH2Sq u *
          torusVecL2Sq (torusGrad (fun x ↦ v x k)) := Finset.sum_le_sum fun k _ ↦ hcomp k
    _ = 3 * sobolevSupConst * torusVecH2Sq u *
          ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ v x k)) := by rw [← Finset.mul_sum]

/-- `H¹ × H² → L²` estimate for the advection operator `(u · ∇) v`. -/
theorem sobolevProduct_advect_le {u v : UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) :
    torusVecL2Sq (torusAdvect u v) ≤
      3 * sobolevProductConst * torusVecH1Sq u *
        (∑ k : Fin 3, torusVecH1Sq (torusGrad (fun x ↦ v x k))) := by
  have hu' := (isSmoothTorusVec_iff u).1 hu
  have hv' := (isSmoothTorusVec_iff v).1 hv
  have hadv' := (isSmoothTorusVec_iff (torusAdvect u v)).1 (hu.torusAdvect hv)
  rw [torusVecL2Sq_def]
  have hcomp : ∀ k : Fin 3,
      torusL2Sq (fun x ↦ torusAdvect u v x k) ≤
        3 * sobolevProductConst * torusVecH1Sq u * torusVecH1Sq (torusGrad (fun x ↦ v x k)) := by
    intro k
    have hpt : ∀ x, (torusAdvect u v x k) ^ 2 ≤
        3 * ∑ j : Fin 3, (u x j * torusGrad (fun y ↦ v y k) x j) ^ 2 := by
      intro x
      simp only [torusAdvect_apply, torusGrad_apply, Fin.sum_univ_three]
      nlinarith [sq_nonneg (u x 0 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 0 x -
          u x 1 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 1 x),
        sq_nonneg (u x 0 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 0 x -
          u x 2 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 2 x),
        sq_nonneg (u x 1 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 1 x -
          u x 2 * TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ v y k) 2 x)]
    have hterm_int : ∀ j : Fin 3,
        Integrable (fun x : UnitAddTorus (Fin 3) ↦
          (u x j * torusGrad (fun y ↦ v y k) x j) ^ 2) := fun j ↦
      integrable_sq_of_isSmoothTorus
        ((hu' j).mul ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j))
    have hint1 : torusL2Sq (fun x ↦ torusAdvect u v x k) ≤
        3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) := by
      rw [torusL2Sq_def]
      have hsum_int : (∫ x : UnitAddTorus (Fin 3),
            3 * ∑ j : Fin 3, (u x j * torusGrad (fun y ↦ v y k) x j) ^ 2) =
          3 * ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) := by
        rw [integral_const_mul]
        simp only [Fin.sum_univ_three, torusL2Sq_def]
        rw [integral_add
            (f := fun x ↦ (u x 0 * torusGrad (fun y ↦ v y k) x 0) ^ 2 +
              (u x 1 * torusGrad (fun y ↦ v y k) x 1) ^ 2)
            (g := fun x ↦ (u x 2 * torusGrad (fun y ↦ v y k) x 2) ^ 2)
            ((hterm_int 0).add (hterm_int 1)) (hterm_int 2),
          integral_add (hterm_int 0) (hterm_int 1)]
      rw [← hsum_int]
      refine integral_mono (integrable_sq_of_isSmoothTorus (hadv' k)) ?_ hpt
      simp only [Fin.sum_univ_three]
      exact (((hterm_int 0).add (hterm_int 1)).add (hterm_int 2)).const_mul 3
    have hsum_bd : ∑ j : Fin 3, torusL2Sq (fun x ↦ u x j * torusGrad (fun y ↦ v y k) x j) ≤
        sobolevProductConst * torusVecH1Sq u * torusVecH1Sq (torusGrad (fun y ↦ v y k)) := by
      rw [torusVecH1Sq_def, torusVecH1Sq_def, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hbd := sobolevProduct_le (hu' j) ((isSmoothTorusVec_iff _).1 (hv' k).torusGrad j)
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i ↦ sobolevProductConst * torusH1Sq (fun x ↦ u x i))
          (fun i _ ↦ mul_nonneg sobolevProductConst_pos.le (torusH1Sq_nonneg _))
          (Finset.mem_univ j))
        (torusH1Sq_nonneg _))
    linarith
  calc ∑ k : Fin 3, torusL2Sq (fun x ↦ torusAdvect u v x k)
      ≤ ∑ k : Fin 3, 3 * sobolevProductConst * torusVecH1Sq u *
          torusVecH1Sq (torusGrad (fun x ↦ v x k)) := Finset.sum_le_sum fun k _ ↦ hcomp k
    _ = 3 * sobolevProductConst * torusVecH1Sq u *
          ∑ k : Fin 3, torusVecH1Sq (torusGrad (fun x ↦ v x k)) := by rw [← Finset.mul_sum]

end SobolevConstants

/-! ### 2. Domination of Individual Sobolev Norms by `weightedNormSq` -/

section WeightedNormDomination

variable {lam : ℝ} {z : ℝ → UnitAddTorus (Fin 3) → ℝ}
  {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} {t : ℝ}

theorem torusH2Sq_z_le_weightedNormSq :
    torusH2Sq (z t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusVecH2Sq_nonneg (v t); have := torusH1Sq_nonneg (timeDeriv z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t); have := torusVecH1Sq_nonneg (E t)
  linarith

theorem torusH1Sq_zt_le_weightedNormSq :
    torusH1Sq (timeDeriv z t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusVecH2Sq_nonneg (v t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t); have := torusVecH1Sq_nonneg (E t)
  linarith

theorem torusVecH2Sq_v_le_weightedNormSq :
    torusVecH2Sq (v t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusH1Sq_nonneg (timeDeriv z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t); have := torusVecH1Sq_nonneg (E t)
  linarith

theorem torusVecH1Sq_vt_le_weightedNormSq :
    torusVecH1Sq (vecTimeDeriv v t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusVecH2Sq_nonneg (v t); have := torusH1Sq_nonneg (timeDeriv z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (E t)
  linarith

theorem torusVecH1Sq_E_le_weightedNormSq :
    torusVecH1Sq (E t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusVecH2Sq_nonneg (v t); have := torusH1Sq_nonneg (timeDeriv z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t)
  linarith

theorem lam_sq_torusVecH2Sq_E_le_weightedNormSq :
    lam ^ 2 * torusVecH2Sq (E t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t)
  have := torusVecH2Sq_nonneg (v t); have := torusH1Sq_nonneg (timeDeriv z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH1Sq_nonneg (vecTimeDeriv E t))
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t); have := torusVecH1Sq_nonneg (E t)
  linarith

theorem lam_sq_torusVecH1Sq_Et_le_weightedNormSq :
    lam ^ 2 * torusVecH1Sq (vecTimeDeriv E t) ≤ weightedNormSq lam z E v t := by
  rw [weightedNormSq_def]
  have := torusH2Sq_nonneg (z t)
  have := mul_nonneg (sq_nonneg lam) (torusVecH2Sq_nonneg (E t))
  have := torusVecH2Sq_nonneg (v t); have := torusH1Sq_nonneg (timeDeriv z t)
  have := torusVecH1Sq_nonneg (vecTimeDeriv v t); have := torusVecH1Sq_nonneg (E t)
  linarith

theorem lam_sq_torusH1Sq_divE_le_three_weightedNormSq (hE : IsSmoothTorusVec (E t)) :
    lam ^ 2 * torusH1Sq (torusDiv (E t)) ≤ 3 * weightedNormSq lam z E v t := by
  have h1 := torusH1Sq_div_le_three_mul_torusVecH2Sq hE
  have h2 := lam_sq_torusVecH2Sq_E_le_weightedNormSq
    (lam := lam) (z := z) (E := E) (v := v) (t := t)
  nlinarith [sq_nonneg lam]

theorem lam_sq_torusL2Sq_divEt_le_three_weightedNormSq (hEt : IsSmoothTorusVec (vecTimeDeriv E t)) :
    lam ^ 2 * torusL2Sq (torusDiv (vecTimeDeriv E t)) ≤ 3 * weightedNormSq lam z E v t := by
  have h1 := torusL2Sq_div_le_three_mul_torusVecH1Sq hEt
  have h2 := lam_sq_torusVecH1Sq_Et_le_weightedNormSq
    (lam := lam) (z := z) (E := E) (v := v) (t := t)
  nlinarith [sq_nonneg lam]

theorem torusVecH1Sq_grad_z_le_weightedNormSq :
    torusVecH1Sq (torusGrad (z t)) ≤ weightedNormSq lam z E v t := by
  have h1 : torusVecH1Sq (torusGrad (z t)) ≤ torusH2Sq (z t) := by
    rw [torusVecH1Sq_def, torusH2Sq_def, torusH1Sq_def, torusVecL2Sq_def]
    simp_rw [torusH1Sq_def, torusVecL2Sq_def, torusGrad_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    linarith [torusL2Sq_nonneg (z t)]
  exact h1.trans torusH2Sq_z_le_weightedNormSq

theorem sum_torusVecH1Sq_grad_v_le_weightedNormSq :
    ∑ k : Fin 3, torusVecH1Sq (torusGrad (fun x ↦ v t x k)) ≤ weightedNormSq lam z E v t := by
  have h1 : ∑ k : Fin 3, torusVecH1Sq (torusGrad (fun x ↦ v t x k)) ≤ torusVecH2Sq (v t) := by
    rw [torusVecH2Sq_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [torusVecH1Sq_def, torusH2Sq_def, torusH1Sq_def, torusVecL2Sq_def]
    simp_rw [torusH1Sq_def, torusVecL2Sq_def, torusGrad_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    linarith [torusL2Sq_nonneg (fun x ↦ v t x k)]
  exact h1.trans torusVecH2Sq_v_le_weightedNormSq

end WeightedNormDomination

/-! ### 3. Total-Density Coercivity and Divergence / Potential Testing Helpers -/

section CoercivityAndIntegration

/-- Positivity `Z = n + p ≥ κ₀` gives `κ₀ ‖f‖²_{L²} ≤ ∫ Z f²`. -/
theorem coercive_totalDensity_scalar {n p : ℝ → UnitAddTorus (Fin 3) → ℝ} {t κ₀ : ℝ}
    (hZ : IsSmoothTorus (totalDensity n p t)) (hκ₀ : ∀ x, κ₀ ≤ totalDensity n p t x)
    {f : UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothTorus f) :
    κ₀ * torusL2Sq f ≤ ∫ x : UnitAddTorus (Fin 3), totalDensity n p t x * (f x) ^ 2 := by
  have hf2 : IsSmoothTorus (fun x ↦ (f x) ^ 2) := by
    simpa only [sq] using hf.mul hf
  rw [torusL2Sq_def, ← integral_const_mul]
  refine integral_mono ((integrable_of_isSmoothTorus hf2).const_mul κ₀)
    (integrable_of_isSmoothTorus (hZ.mul hf2)) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_right (hκ₀ x) (sq_nonneg _)

/-- Positivity `Z = n + p ≥ κ₀` gives `κ₀ ‖F‖²_{L²} ≤ ∫ Z |F|²`. -/
theorem coercive_totalDensity_vec {n p : ℝ → UnitAddTorus (Fin 3) → ℝ} {t κ₀ : ℝ}
    (hZ : IsSmoothTorus (totalDensity n p t)) (hκ₀ : ∀ x, κ₀ ≤ totalDensity n p t x)
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    κ₀ * torusVecL2Sq F ≤ ∫ x : UnitAddTorus (Fin 3), totalDensity n p t x * vecSq (F x) := by
  rw [torusVecL2Sq_eq_integral hF, ← integral_const_mul]
  refine integral_mono ((integrable_of_isSmoothTorus hF.vecSq).const_mul κ₀)
    (integrable_of_isSmoothTorus (hZ.mul hF.vecSq)) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_right (hκ₀ x) (vecSq_nonneg _)

/-- Cauchy–Schwarz / Young bound after integrating `φ · div F` by parts:
`|∫ φ div F| ≤ ε ‖∇φ‖² + (1 / (4ε)) ‖F‖²`. -/
theorem abs_integral_mul_torusDiv_le_eps {φ : UnitAddTorus (Fin 3) → ℝ}
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hφ : IsSmoothTorus φ) (hF : IsSmoothTorusVec F)
    {ε : ℝ} (hε : 0 < ε) :
    |∫ x : UnitAddTorus (Fin 3), φ x * torusDiv F x| ≤
      ε * torusVecL2Sq (torusGrad φ) + (1 / (4 * ε)) * torusVecL2Sq F := by
  rw [integral_mul_torusDiv hφ hF, abs_neg]
  exact integral_vecDot_le_eps_add hφ.torusGrad hF hε

/-- Testing `div F` against `Φ` when `E = -∇Φ` yields `∫ E · F`. -/
theorem integral_pot_mul_torusDiv_eq {Φ : UnitAddTorus (Fin 3) → ℝ}
    {E F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hΦ : IsSmoothTorus Φ) (hF : IsSmoothTorusVec F)
    (hE : ∀ x j, E x j = -torusGrad Φ x j) :
    ∫ x : UnitAddTorus (Fin 3), Φ x * torusDiv F x =
      ∫ x : UnitAddTorus (Fin 3), vecDot (E x) (F x) := by
  rw [integral_mul_torusDiv hΦ hF]
  have h1 : (-∫ x : UnitAddTorus (Fin 3), vecDot (torusGrad Φ x) (F x)) =
      ∫ x : UnitAddTorus (Fin 3), -vecDot (torusGrad Φ x) (F x) :=
    (integral_neg _).symm
  rw [h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [vecDot_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hE x j]
  ring

end CoercivityAndIntegration

/-! ### 4. Uniform `L^∞` Bounds for the Limiting Solution on `[0, T]` -/

section BackgroundBounds

/-- Uniform `L^∞` bounds (with constant `M ≥ 1`) on `[0, T] × UnitAddTorus (Fin 3)` for the
smooth limiting solution `(D, Z, E, v)` and all its spatial and time derivatives appearing in the
energy estimates of Section 2. -/
def HasBackgroundBounds (D : UnitAddTorus (Fin 3) → ℝ)
    (n p : ℝ → UnitAddTorus (Fin 3) → ℝ)
    (E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) (T M : ℝ) : Prop :=
  (∀ x, |D x| ≤ M) ∧
    (∀ x j, |torusGrad D x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, |totalDensity n p t x| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (totalDensity n p t) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, |timeDeriv (totalDensity n p) t x| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (timeDeriv (totalDensity n p) t) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |E t x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (E t) x| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (E t)) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv E t x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x, |torusDiv (vecTimeDeriv E t) x| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusGrad (torusDiv (vecTimeDeriv E t)) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusVecLaplacian (E t) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv (vecTimeDeriv E) t x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusVecLaplacian (vecTimeDeriv E t) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv (vecTimeDeriv (vecTimeDeriv E)) t x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |torusVecLaplacian (vecTimeDeriv (vecTimeDeriv E) t) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |v t x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ v t y k) x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j, |vecTimeDeriv v t x j| ≤ M) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x j k, |torusGrad (fun y ↦ vecTimeDeriv v t y k) x j| ≤ M)

private lemma le_max4_1 {x a b c d : ℝ} (h : x ≤ a) : x ≤ max (max a b) (max c d) :=
  h.trans ((le_max_left a b).trans (le_max_left _ _))
private lemma le_max4_2 {x a b c d : ℝ} (h : x ≤ b) : x ≤ max (max a b) (max c d) :=
  h.trans ((le_max_right a b).trans (le_max_left _ _))
private lemma le_max4_3 {x a b c d : ℝ} (h : x ≤ c) : x ≤ max (max a b) (max c d) :=
  h.trans ((le_max_left c d).trans (le_max_right _ _))
private lemma le_max4_4 {x a b c d : ℝ} (h : x ≤ d) : x ≤ max (max a b) (max c d) :=
  h.trans ((le_max_right c d).trans (le_max_right _ _))

/-- Existence of a uniform `L^∞` bound `M ≥ 1` on `[0, T] × 𝕋³` for any smooth quasineutral
limit solution when `0 ≤ T` and `T < T₀`. -/
theorem exists_backgroundBounds {μ : ℝ} {D : UnitAddTorus (Fin 3) → ℝ} {T₀ : WithTop ℝ}
    {n p Φ press : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {E v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hLim : IsQuasineutralLimitSolution μ D T₀ n p Φ press E v)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < T₀) :
    ∃ M : ℝ, 1 ≤ M ∧ HasBackgroundBounds D n p E v T M := by
  have hDm := isSmoothOnTimeTorus_of_spatial T₀ hLim.smooth_D
  have hZ := hLim.smooth_n.totalDensity hLim.smooth_p
  have hE := hLim.smooth_E
  have hv := hLim.smooth_v
  have hv_comp := (isSmoothVecOnTimeTorus_iff T₀ v).1 hv
  have hvt_comp := (isSmoothVecOnTimeTorus_iff T₀ (vecTimeDeriv v)).1 hv.vecTimeDeriv
  obtain ⟨M1, _, h1⟩ := exists_uniform_bound_on_Icc hT0 hT hDm
  obtain ⟨M2, _, h2⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hDm.torusGrad
  obtain ⟨M3, _, h3⟩ := exists_uniform_bound_on_Icc hT0 hT hZ
  obtain ⟨M4, _, h4⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.torusGrad
  obtain ⟨M5, _, h5⟩ := exists_uniform_bound_on_Icc hT0 hT hZ.timeDeriv
  obtain ⟨M6, _, h6⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hZ.timeDeriv.torusGrad
  obtain ⟨M7, _, h7⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE
  obtain ⟨M8, _, h8⟩ := exists_uniform_bound_on_Icc hT0 hT hE.torusDiv
  obtain ⟨M9, _, h9⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE.torusDiv.torusGrad
  obtain ⟨M10, _, h10⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE.vecTimeDeriv
  obtain ⟨M11, _, h11⟩ := exists_uniform_bound_on_Icc hT0 hT hE.vecTimeDeriv.torusDiv
  obtain ⟨M12, _, h12⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE.vecTimeDeriv.torusDiv.torusGrad
  obtain ⟨M13, _, h13⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE.torusVecLaplacian
  obtain ⟨M14, _, h14⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE.vecTimeDeriv.vecTimeDeriv
  obtain ⟨M15, _, h15⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hE.vecTimeDeriv.torusVecLaplacian
  obtain ⟨M16, _, h16⟩ := exists_uniform_vec_bound_on_Icc hT0 hT
    hE.vecTimeDeriv.vecTimeDeriv.vecTimeDeriv
  obtain ⟨M17, _, h17⟩ := exists_uniform_vec_bound_on_Icc hT0 hT
    hE.vecTimeDeriv.vecTimeDeriv.torusVecLaplacian
  obtain ⟨M18, _, h18⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hv
  obtain ⟨M190, _, h190⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 0).torusGrad
  obtain ⟨M191, _, h191⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 1).torusGrad
  obtain ⟨M192, _, h192⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hv_comp 2).torusGrad
  obtain ⟨M20, _, h20⟩ := exists_uniform_vec_bound_on_Icc hT0 hT hv.vecTimeDeriv
  obtain ⟨M210, _, h210⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hvt_comp 0).torusGrad
  obtain ⟨M211, _, h211⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hvt_comp 1).torusGrad
  obtain ⟨M212, _, h212⟩ := exists_uniform_vec_bound_on_Icc hT0 hT (hvt_comp 2).torusGrad
  let GA := max (max M1 M2) (max M3 M4)
  let GB := max (max M5 M6) (max M7 M8)
  let GC := max (max M9 M10) (max M11 M12)
  let GD := max (max M13 M14) (max M15 M16)
  let GE := max (max M17 M18) (max M190 (max M191 M192))
  let GF := max M20 (max M210 (max M211 M212))
  let M := max 1 (max (max GA GB) (max (max GC GD) (max GE GF)))
  have hGA : GA ≤ M := le_max_of_le_right (le_max4_1 le_rfl)
  have hGB : GB ≤ M := le_max_of_le_right (le_max4_2 le_rfl)
  have hGC : GC ≤ M := le_max_of_le_right (le_max4_3 (le_max_left _ _))
  have hGD : GD ≤ M := le_max_of_le_right (le_max4_3 (le_max_right _ _))
  have hGE : GE ≤ M := le_max_of_le_right (le_max4_4 (le_max_left _ _))
  have hGF : GF ≤ M := le_max_of_le_right (le_max4_4 (le_max_right _ _))
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT0⟩
  refine ⟨M, le_max_left _ _, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x; exact (le_max4_1 (h1 0 ht0 x)).trans hGA
  · intro x j; exact (le_max4_2 (h2 0 ht0 x j)).trans hGA
  · intro t ht x; exact (le_max4_3 (h3 t ht x)).trans hGA
  · intro t ht x j; exact (le_max4_4 (h4 t ht x j)).trans hGA
  · intro t ht x; exact (le_max4_1 (h5 t ht x)).trans hGB
  · intro t ht x j; exact (le_max4_2 (h6 t ht x j)).trans hGB
  · intro t ht x j; exact (le_max4_3 (h7 t ht x j)).trans hGB
  · intro t ht x; exact (le_max4_4 (h8 t ht x)).trans hGB
  · intro t ht x j; exact (le_max4_1 (h9 t ht x j)).trans hGC
  · intro t ht x j; exact (le_max4_2 (h10 t ht x j)).trans hGC
  · intro t ht x; exact (le_max4_3 (h11 t ht x)).trans hGC
  · intro t ht x j; exact (le_max4_4 (h12 t ht x j)).trans hGC
  · intro t ht x j; exact (le_max4_1 (h13 t ht x j)).trans hGD
  · intro t ht x j; exact (le_max4_2 (h14 t ht x j)).trans hGD
  · intro t ht x j; exact (le_max4_3 (h15 t ht x j)).trans hGD
  · intro t ht x j; exact (le_max4_4 (h16 t ht x j)).trans hGD
  · intro t ht x j; exact (le_max4_1 (h17 t ht x j)).trans hGE
  · intro t ht x j; exact (le_max4_2 (h18 t ht x j)).trans hGE
  · intro t ht x j k
    fin_cases k
    · exact (le_max4_3 (h190 t ht x j)).trans hGE
    · exact (le_max4_4 ((h191 t ht x j).trans (le_max_left _ _))).trans hGE
    · exact (le_max4_4 ((h192 t ht x j).trans (le_max_right _ _))).trans hGE
  · intro t ht x j; exact ((h20 t ht x j).trans (le_max_left _ _)).trans hGF
  · intro t ht x j k
    fin_cases k
    · exact (((h210 t ht x j).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hGF
    · exact (((h211 t ht x j).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
        (le_max_right _ _)).trans hGF
    · exact (((h212 t ht x j).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
        (le_max_right _ _)).trans hGF

end BackgroundBounds

end Papers.arxiv_0905_2893
