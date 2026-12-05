module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fucai Li, "Quasineutral limit of the electro-diffusion model arising in Electrohydrodynamics",
arXiv:0905.2893 (v1), https://arxiv.org/abs/0905.2893v1 (J. Differential Equations 246 (2009),
3620-3641). Original paper copyright (c) 2009 Fucai Li, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_0905_2893.TorusCalculus

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time-Dependent Smooth Calculus on the 3D Unit Torus

This module develops smooth time-dependent scalar functions and 3D vector fields on
`[0, TMax) × UnitAddTorus (Fin 3)`, time differentiation on `Set.Ici 0`, space-time commutation
identities, uniform bounds on compact cylinders `[0, T] × UnitAddTorus (Fin 3)`, continuity of
classical `L²`, `H¹`, and `H²` Sobolev norms in time, Leibniz differentiation under the spatial
integral sign, higher-order energy time-derivative identities, and the Fundamental Theorem of
Calculus energy integration inequality.

## Main declarations

* **Time intervals and smoothness**: `Papers.arxiv_0905_2893.timeInterval`,
  `Papers.arxiv_0905_2893.zero_mem_timeInterval`,
  `Papers.arxiv_0905_2893.Icc_subset_timeInterval`,
  `Papers.arxiv_0905_2893.IsSmoothOnTimeTorus`, `Papers.arxiv_0905_2893.IsSmoothVecOnTimeTorus`,
  `Papers.arxiv_0905_2893.timeDeriv`, `Papers.arxiv_0905_2893.vecTimeDeriv`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_timeDeriv`.
* **Pointwise time derivatives and space-time commutation**:
  `Papers.arxiv_0905_2893.timeDeriv_of_spatial`,
  `Papers.arxiv_0905_2893.vecTimeDeriv_of_spatial`,
  `Papers.arxiv_0905_2893.timeDeriv_finsetSum`,
  `Papers.arxiv_0905_2893.vecTimeDeriv_torusAdvect`,
  `Papers.arxiv_0905_2893.timeDeriv_torusPartDeriv`,
  `Papers.arxiv_0905_2893.timeDeriv_torusGrad`,
  `Papers.arxiv_0905_2893.timeDeriv_torusDiv`,
  `Papers.arxiv_0905_2893.timeDeriv_torusLaplacian`,
  `Papers.arxiv_0905_2893.vecTimeDeriv_torusVecLaplacian`,
  `Papers.arxiv_0905_2893.timeDeriv_torusDiv_scalar_mul`.
* **Compact bounds, norm continuity, differentiation under the integral, and FTC**:
  `Papers.arxiv_0905_2893.exists_uniform_bound_on_Icc`,
  `Papers.arxiv_0905_2893.exists_uniform_vec_bound_on_Icc`,
  `Papers.arxiv_0905_2893.continuousOn_integral_torus`,
  `Papers.arxiv_0905_2893.continuousOn_torusL2Sq`,
  `Papers.arxiv_0905_2893.continuousOn_torusVecL2Sq`,
  `Papers.arxiv_0905_2893.continuousOn_torusH1Sq`,
  `Papers.arxiv_0905_2893.continuousOn_torusH2Sq`,
  `Papers.arxiv_0905_2893.continuousOn_torusVecH1Sq`,
  `Papers.arxiv_0905_2893.continuousOn_torusVecH2Sq`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_integral_torus`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_torusL2Sq`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_torusVecL2Sq`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_grad_l2Sq`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_vecGrad_l2Sq`,
  `Papers.arxiv_0905_2893.hasDerivWithinAt_div_l2Sq`,
  `Papers.arxiv_0905_2893.energy_integral_le_of_hasDerivWithinAt`.

## Source correspondence

* `main.tex` (`arXiv:0905.2893v1`, Sections 2–3):
  time-dependent differentiation under the integral sign, space-time operator commutation, and
  energy integration on `[0, t]` underlying Lemmas 2.2–2.6.

-/

public section

noncomputable section

open Filter MeasureTheory Set Topology TauCeti.UnitAddTorus
open scoped ContDiff Real

namespace Papers.arxiv_0905_2893

/-! ### 1. Time Domains, Smoothness, and Time Differentiation -/

section TimeDomainsAndSmoothness

/-- Half-open time interval `[0, TMax) ⊆ ℝ` for `TMax : WithTop ℝ`. -/
def timeInterval (TMax : WithTop ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < TMax}

/-- Unfolding lemma for `timeInterval`. -/
theorem timeInterval_def (TMax : WithTop ℝ) :
    timeInterval TMax = {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < TMax} := by rfl

@[simp, grind =]
theorem mem_timeInterval_iff {TMax : WithTop ℝ} {t : ℝ} :
    t ∈ timeInterval TMax ↔ 0 ≤ t ∧ (t : WithTop ℝ) < TMax := by rfl

/-- Zero belongs to `timeInterval TMax` whenever `0 < TMax`. -/
theorem zero_mem_timeInterval {TMax : WithTop ℝ} (hTMax : 0 < TMax) :
    (0 : ℝ) ∈ timeInterval TMax := by
  rw [mem_timeInterval_iff]
  exact ⟨le_rfl, hTMax⟩

/-- Any closed interval `[0, T]` with `(T : WithTop ℝ) < TMax` lies inside `timeInterval TMax`. -/
theorem Icc_subset_timeInterval {TMax : WithTop ℝ} {T : ℝ} (hT : (T : WithTop ℝ) < TMax) :
    Set.Icc 0 T ⊆ timeInterval TMax := fun _ hs ↦ by
  rw [mem_timeInterval_iff]
  exact ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.2 hs.2) hT⟩

/-- Smoothness of a time-dependent scalar function on `[0, TMax) × UnitAddTorus (Fin 3)`, defined
via `C^∞` regularity of its periodic lift on `timeInterval TMax ×ˢ Set.univ`. -/
def IsSmoothOnTimeTorus (TMax : WithTop ℝ) (f : ℝ → UnitAddTorus (Fin 3) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle)))
    (timeInterval TMax ×ˢ Set.univ)

/-- Unfolding lemma for `IsSmoothOnTimeTorus`. -/
theorem IsSmoothOnTimeTorus_def (TMax : WithTop ℝ) (f : ℝ → UnitAddTorus (Fin 3) → ℝ) :
    IsSmoothOnTimeTorus TMax f =
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) := by rfl

@[simp, grind =]
theorem isSmoothOnTimeTorus_iff (TMax : WithTop ℝ) (f : ℝ → UnitAddTorus (Fin 3) → ℝ) :
    IsSmoothOnTimeTorus TMax f ↔
      ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) := by rfl

/-- Smoothness of a time-dependent 3D vector field on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
def IsSmoothVecOnTimeTorus (TMax : WithTop ℝ)
    (F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) : Prop :=
  ∀ j : Fin 3, IsSmoothOnTimeTorus TMax (fun t x ↦ F t x j)

/-- Unfolding lemma for `IsSmoothVecOnTimeTorus`. -/
theorem IsSmoothVecOnTimeTorus_def (TMax : WithTop ℝ)
    (F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsSmoothVecOnTimeTorus TMax F =
      ∀ j : Fin 3, IsSmoothOnTimeTorus TMax (fun t x ↦ F t x j) := by rfl

@[simp, grind =]
theorem isSmoothVecOnTimeTorus_iff (TMax : WithTop ℝ)
    (F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    IsSmoothVecOnTimeTorus TMax F ↔
      ∀ j : Fin 3, IsSmoothOnTimeTorus TMax (fun t x ↦ F t x j) := by rfl

/-- Time derivative on `[0, ∞)` of a time-dependent scalar function on `UnitAddTorus (Fin 3)`. -/
def timeDeriv (f : ℝ → UnitAddTorus (Fin 3) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin 3)) : ℝ :=
  derivWithin (fun s ↦ f s x) (Set.Ici 0) t

/-- Unfolding lemma for `timeDeriv`. -/
theorem timeDeriv_def (f : ℝ → UnitAddTorus (Fin 3) → ℝ) :
    timeDeriv f = fun t x ↦ derivWithin (fun s ↦ f s x) (Set.Ici 0) t := by rfl

@[simp, grind =]
theorem timeDeriv_apply (f : ℝ → UnitAddTorus (Fin 3) → ℝ) (t : ℝ) (x : UnitAddTorus (Fin 3)) :
    timeDeriv f t x = derivWithin (fun s ↦ f s x) (Set.Ici 0) t := by rfl

/-- Componentwise time derivative on `[0, ∞)` of a time-dependent 3D vector field. -/
def vecTimeDeriv (F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) : ℝ :=
  timeDeriv (fun s y ↦ F s y j) t x

/-- Unfolding lemma for `vecTimeDeriv`. -/
theorem vecTimeDeriv_def (F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ) :
    vecTimeDeriv F = fun t x j ↦ timeDeriv (fun s y ↦ F s y j) t x := by rfl

@[simp, grind =]
theorem vecTimeDeriv_apply (F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ)
    (t : ℝ) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv F t x j = timeDeriv (fun s y ↦ F s y j) t x := by rfl

private lemma timeInterval_eq_Ici_or_Ico (TMax : WithTop ℝ) :
    timeInterval TMax = Set.Ici (0 : ℝ) ∨ ∃ b : ℝ, timeInterval TMax = Set.Ico 0 b := by
  cases TMax with
  | top =>
    left; ext t; simp [timeInterval]
  | coe b =>
    right; refine ⟨b, ?_⟩; ext t; simp [timeInterval]

private lemma uniqueDiffOn_timeInterval (TMax : WithTop ℝ) :
    UniqueDiffOn ℝ (timeInterval TMax) := by
  rcases timeInterval_eq_Ici_or_Ico TMax with h | ⟨b, h⟩ <;> rw [h]
  · exact uniqueDiffOn_Ici 0
  · exact uniqueDiffOn_Ico 0 b

private lemma uniqueDiffOn_timeInterval_prod (TMax : WithTop ℝ) :
    UniqueDiffOn ℝ (timeInterval TMax ×ˢ (Set.univ : Set (Fin 3 → ℝ))) :=
  (uniqueDiffOn_timeInterval TMax).prod uniqueDiffOn_univ

private lemma timeInterval_mem_nhdsWithin_Ici {TMax : WithTop ℝ} {t : ℝ}
    (ht : t ∈ timeInterval TMax) :
    timeInterval TMax ∈ 𝓝[Set.Ici 0] t := by
  rcases timeInterval_eq_Ici_or_Ico TMax with h | ⟨b, h⟩
  · rw [h]; exact self_mem_nhdsWithin
  · rw [h] at ht ⊢
    exact mem_nhdsWithin.2 ⟨Set.Iio b, isOpen_Iio, ht.2, fun s hs ↦ ⟨hs.2, hs.1⟩⟩

private lemma mem_closure_interior_timeInterval {TMax : WithTop ℝ} {t : ℝ}
    (ht : t ∈ timeInterval TMax) :
    t ∈ closure (interior (timeInterval TMax)) := by
  rcases timeInterval_eq_Ici_or_Ico TMax with h | ⟨b, h⟩
  · rw [h, interior_Ici, closure_Ioi]; exact ht.1
  · rw [h] at ht ⊢
    have hb : (0 : ℝ) < b := lt_of_le_of_lt ht.1 ht.2
    rw [interior_Ico, closure_Ioo hb.ne]
    exact ⟨ht.1, ht.2.le⟩

private lemma mem_closure_interior_timeInterval_prod {TMax : WithTop ℝ} {t : ℝ}
    (ht : t ∈ timeInterval TMax) (y : Fin 3 → ℝ) :
    (t, y) ∈ closure (interior (timeInterval TMax ×ˢ (Set.univ : Set (Fin 3 → ℝ)))) := by
  rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
  exact ⟨mem_closure_interior_timeInterval ht, Set.mem_univ y⟩

private lemma hasDerivWithinAt_time_of_smooth {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (y : Fin 3 → ℝ) :
    HasDerivWithinAt (fun s ↦ f s (fun i ↦ (y i : UnitAddCircle)))
      (fderivWithin ℝ (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) (t, y) (1, 0))
      (Set.Ici 0) t := by
  rw [isSmoothOnTimeTorus_iff] at hf
  set F : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle))
  have hFdiff : HasFDerivWithinAt F
      (fderivWithin ℝ F (timeInterval TMax ×ˢ Set.univ) (t, y))
      (timeInterval TMax ×ˢ Set.univ) (t, y) :=
    (hf.differentiableOn (by simp) (t, y) ⟨ht, Set.mem_univ y⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun s : ℝ ↦ (s, y)) (1, 0) (timeInterval TMax) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (s, y)) (timeInterval TMax)
      (timeInterval TMax ×ˢ Set.univ) := fun s hs ↦ ⟨hs, Set.mem_univ y⟩
  have hd_ti : HasDerivWithinAt (F ∘ fun s : ℝ ↦ (s, y))
      (fderivWithin ℝ F (timeInterval TMax ×ˢ Set.univ) (t, y) (1, 0))
      (timeInterval TMax) t :=
    hFdiff.comp_hasDerivWithinAt t hpath hmaps
  exact hd_ti.mono_of_mem_nhdsWithin (timeInterval_mem_nhdsWithin_Ici ht)

private lemma timeDeriv_coe_eq_fderivWithin {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (y : Fin 3 → ℝ) :
    timeDeriv f t (fun i ↦ (y i : UnitAddCircle)) =
      fderivWithin ℝ (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) (t, y) (1, 0) :=
  (hasDerivWithinAt_time_of_smooth hf ht y).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

private lemma torusPartDeriv_coe_eq_fderivWithin {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (i : Fin 3) (y : Fin 3 → ℝ) :
    TauCeti.UnitAddTorus.torusPartDeriv (f t) i (fun j ↦ (y j : UnitAddCircle)) =
      fderivWithin ℝ (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun j ↦ (p.2 j : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) (t, y) (0, Pi.single i 1) := by
  rw [isSmoothOnTimeTorus_iff] at hf
  set F : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ f p.1 (fun j ↦ (p.2 j : UnitAddCircle))
  have hFdiff : HasFDerivWithinAt F
      (fderivWithin ℝ F (timeInterval TMax ×ˢ Set.univ) (t, y))
      (timeInterval TMax ×ˢ Set.univ) (t, y) :=
    (hf.differentiableOn (by simp) (t, y) ⟨ht, Set.mem_univ y⟩).hasFDerivWithinAt
  have hpath : HasFDerivAt (fun z : Fin 3 → ℝ ↦ (t, z))
      (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
  have hcomp : HasFDerivAt (torusLift (f t))
      ((fderivWithin ℝ F (timeInterval TMax ×ˢ Set.univ) (t, y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))) y := by
    have hfun : torusLift (f t) = F ∘ fun z : Fin 3 → ℝ ↦ (t, z) :=
      funext fun z ↦ torusLift_apply (f t) z
    rw [hfun]
    exact hFdiff.comp_hasFDerivAt y hpath (Eventually.of_forall fun z ↦ ⟨ht, Set.mem_univ z⟩)
  rw [torusPartDeriv_coe_eq_fderiv hcomp.differentiableAt, hcomp.fderiv]
  rfl

/-- At each time `t ∈ timeInterval TMax`, `s ↦ f s x` has right/within derivative
`timeDeriv f t x` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_timeDeriv {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    HasDerivWithinAt (fun s ↦ f s x) (timeDeriv f t x) (Set.Ici 0) t := by
  obtain ⟨y, rfl⟩ := surjective_coe x
  rw [timeDeriv_coe_eq_fderivWithin hf ht y]
  exact hasDerivWithinAt_time_of_smooth hf ht y

end TimeDomainsAndSmoothness

/-! ### 2. Smoothness Closure and Fixed-Time Evaluation -/

section SmoothnessClosure

/-- Evaluation at a fixed time `t ∈ timeInterval TMax` yields a smooth spatial torus function. -/
theorem IsSmoothOnTimeTorus.at_time {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) {t : ℝ} (ht : t ∈ timeInterval TMax) :
    IsSmoothTorus (f t) := by
  rw [isSmoothOnTimeTorus_iff] at hf
  rw [isSmoothTorus_iff]
  have hcomp : torusLift (f t) =
      (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle))) ∘
        fun y : Fin 3 → ℝ ↦ (t, y) := funext fun y ↦ torusLift_apply (f t) y
  rw [hcomp]
  exact hf.comp_contDiff (contDiff_const.prodMk contDiff_id) fun y ↦ ⟨ht, Set.mem_univ y⟩

/-- Evaluation of a smooth time-dependent vector field at `t ∈ timeInterval TMax` is smooth. -/
theorem IsSmoothVecOnTimeTorus.at_time {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    IsSmoothTorusVec (F t) := by
  rw [isSmoothTorusVec_iff]
  intro j
  exact ((isSmoothVecOnTimeTorus_iff TMax F).1 hF j).at_time ht

/-- Restriction of `IsSmoothOnTimeTorus` to a smaller time horizon. -/
theorem IsSmoothOnTimeTorus.mono {T₁ T₂ : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus T₂ f) (hT : T₁ ≤ T₂) :
    IsSmoothOnTimeTorus T₁ f := by
  rw [isSmoothOnTimeTorus_iff] at hf ⊢
  exact hf.mono (Set.prod_mono (fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩) Subset.rfl)

/-- Restriction of `IsSmoothVecOnTimeTorus` to a smaller time horizon. -/
theorem IsSmoothVecOnTimeTorus.mono {T₁ T₂ : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus T₂ F) (hT : T₁ ≤ T₂) :
    IsSmoothVecOnTimeTorus T₁ F := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  exact fun j ↦ (hF j).mono hT

/-- Constant scalar functions are smooth on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem isSmoothOnTimeTorus_const (TMax : WithTop ℝ) (c : ℝ) :
    IsSmoothOnTimeTorus TMax (fun _ _ ↦ c) := by
  rw [isSmoothOnTimeTorus_iff]
  exact contDiffOn_const

/-- Time-independent smooth spatial functions are smooth on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem isSmoothOnTimeTorus_of_spatial (TMax : WithTop ℝ) {f : UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothTorus f) :
    IsSmoothOnTimeTorus TMax (fun _ x ↦ f x) := by
  rw [isSmoothTorus_iff] at hf
  rw [isSmoothOnTimeTorus_iff]
  have hcomp : (fun p : ℝ × (Fin 3 → ℝ) ↦ f (fun i ↦ (p.2 i : UnitAddCircle))) =
      torusLift f ∘ Prod.snd := funext fun p ↦ (torusLift_apply f p.2).symm
  rw [hcomp]
  exact (hf.comp contDiff_snd).contDiffOn

/-- Constant vector fields are smooth on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem isSmoothVecOnTimeTorus_const (TMax : WithTop ℝ) (c : Fin 3 → ℝ) :
    IsSmoothVecOnTimeTorus TMax (fun _ _ ↦ c) := by
  rw [isSmoothVecOnTimeTorus_iff]
  exact fun j ↦ isSmoothOnTimeTorus_const TMax (c j)

/-- Time-independent smooth spatial vector fields are smooth on
`[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem isSmoothVecOnTimeTorus_of_spatial (TMax : WithTop ℝ)
    {F : UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothTorusVec F) :
    IsSmoothVecOnTimeTorus TMax (fun _ x ↦ F x) := by
  rw [isSmoothTorusVec_iff] at hF
  rw [isSmoothVecOnTimeTorus_iff]
  exact fun j ↦ isSmoothOnTimeTorus_of_spatial TMax (hF j)

/-- Sum of smooth time-dependent scalar functions is smooth. -/
theorem IsSmoothOnTimeTorus.add {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ f t x + g t x) := by
  rw [isSmoothOnTimeTorus_iff] at hf hg ⊢
  exact ContDiffOn.add hf hg

/-- Difference of smooth time-dependent scalar functions is smooth. -/
theorem IsSmoothOnTimeTorus.sub {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ f t x - g t x) := by
  rw [isSmoothOnTimeTorus_iff] at hf hg ⊢
  exact ContDiffOn.sub hf hg

/-- Negation of a smooth time-dependent scalar function is smooth. -/
theorem IsSmoothOnTimeTorus.neg {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ -f t x) := by
  rw [isSmoothOnTimeTorus_iff] at hf ⊢
  exact ContDiffOn.neg hf

/-- Pointwise product of smooth time-dependent scalar functions is smooth. -/
theorem IsSmoothOnTimeTorus.mul {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ f t x * g t x) := by
  rw [isSmoothOnTimeTorus_iff] at hf hg ⊢
  exact ContDiffOn.mul hf hg

/-- Constant scalar multiplication preserves `IsSmoothOnTimeTorus`. -/
theorem IsSmoothOnTimeTorus.smul {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (c : ℝ) (hf : IsSmoothOnTimeTorus TMax f) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ c * f t x) := by
  rw [isSmoothOnTimeTorus_iff] at hf ⊢
  exact contDiffOn_const.mul hf

/-- Finite sums of smooth time-dependent scalar functions are smooth. -/
theorem isSmoothOnTimeTorus_finsetSum {TMax : WithTop ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : ∀ i ∈ s, IsSmoothOnTimeTorus TMax (f i)) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothOnTimeTorus_const TMax 0
  | insert a s ha ih =>
    have hfun : (fun t x ↦ ∑ i ∈ insert a s, f i t x) =
        fun t x ↦ f a t x + ∑ i ∈ s, f i t x := funext fun t ↦ funext fun x ↦ Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Sum of smooth time-dependent vector fields is smooth. -/
theorem IsSmoothVecOnTimeTorus.add {TMax : WithTop ℝ}
    {F G : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hG : IsSmoothVecOnTimeTorus TMax G) :
    IsSmoothVecOnTimeTorus TMax (fun t x j ↦ F t x j + G t x j) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF hG ⊢
  exact fun j ↦ (hF j).add (hG j)

/-- Difference of smooth time-dependent vector fields is smooth. -/
theorem IsSmoothVecOnTimeTorus.sub {TMax : WithTop ℝ}
    {F G : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hG : IsSmoothVecOnTimeTorus TMax G) :
    IsSmoothVecOnTimeTorus TMax (fun t x j ↦ F t x j - G t x j) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF hG ⊢
  exact fun j ↦ (hF j).sub (hG j)

/-- Negation of a smooth time-dependent vector field is smooth. -/
theorem IsSmoothVecOnTimeTorus.neg {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothVecOnTimeTorus TMax (fun t x j ↦ -F t x j) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  exact fun j ↦ (hF j).neg

/-- Scaling a smooth time-dependent vector field by a smooth scalar function is smooth. -/
theorem IsSmoothVecOnTimeTorus.scalar_mul {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothVecOnTimeTorus TMax (fun t x j ↦ f t x * F t x j) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  exact fun j ↦ hf.mul (hF j)

/-- Constant scalar multiplication preserves `IsSmoothVecOnTimeTorus`. -/
theorem IsSmoothVecOnTimeTorus.const_smul {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (c : ℝ) (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothVecOnTimeTorus TMax (fun t x j ↦ c * F t x j) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  exact fun j ↦ (hF j).smul c

/-- Pointwise dot product of smooth time-dependent vector fields is smooth. -/
theorem IsSmoothVecOnTimeTorus.vecDot {TMax : WithTop ℝ}
    {F G : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hG : IsSmoothVecOnTimeTorus TMax G) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ vecDot (F t x) (G t x)) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF hG
  simp only [vecDot_apply]
  exact isSmoothOnTimeTorus_finsetSum Finset.univ fun j _ ↦ (hF j).mul (hG j)

/-- Pointwise squared Euclidean norm of a smooth time-dependent vector field is smooth. -/
theorem IsSmoothVecOnTimeTorus.vecSq {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ vecSq (F t x)) := by
  simpa only [← vecDot_self] using hF.vecDot hF

/-- Time differentiation preserves `IsSmoothOnTimeTorus`. -/
theorem IsSmoothOnTimeTorus.timeDeriv {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    IsSmoothOnTimeTorus TMax (timeDeriv f) := by
  have hf' := (isSmoothOnTimeTorus_iff TMax f).1 hf
  rw [isSmoothOnTimeTorus_iff]
  have hcd : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦
      fderivWithin ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ f q.1 (fun i ↦ (q.2 i : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) p (1, 0))
      (timeInterval TMax ×ˢ Set.univ) :=
    (hf'.fderivWithin (uniqueDiffOn_timeInterval_prod TMax) (by simp)).clm_apply contDiffOn_const
  exact hcd.congr fun p hp ↦ timeDeriv_coe_eq_fderivWithin hf hp.1 p.2

/-- Spatial coordinate differentiation preserves `IsSmoothOnTimeTorus`. -/
theorem IsSmoothOnTimeTorus.torusPartDeriv {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (i : Fin 3) :
    IsSmoothOnTimeTorus TMax (fun t x ↦ TauCeti.UnitAddTorus.torusPartDeriv (f t) i x) := by
  have hf' := (isSmoothOnTimeTorus_iff TMax f).1 hf
  rw [isSmoothOnTimeTorus_iff]
  have hcd : ContDiffOn ℝ ∞ (fun p : ℝ × (Fin 3 → ℝ) ↦
      fderivWithin ℝ (fun q : ℝ × (Fin 3 → ℝ) ↦ f q.1 (fun j ↦ (q.2 j : UnitAddCircle)))
        (timeInterval TMax ×ˢ Set.univ) p (0, Pi.single i 1))
      (timeInterval TMax ×ˢ Set.univ) :=
    (hf'.fderivWithin (uniqueDiffOn_timeInterval_prod TMax) (by simp)).clm_apply contDiffOn_const
  exact hcd.congr fun p hp ↦ torusPartDeriv_coe_eq_fderivWithin hf hp.1 i p.2

/-- Spatial gradient preserves smoothness on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem IsSmoothOnTimeTorus.torusGrad {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    IsSmoothVecOnTimeTorus TMax (fun t ↦ torusGrad (f t)) := by
  rw [isSmoothVecOnTimeTorus_iff]
  intro j
  simp only [torusGrad_apply]
  exact hf.torusPartDeriv j

/-- Spatial scalar Laplacian preserves smoothness on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem IsSmoothOnTimeTorus.torusLaplacian {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    IsSmoothOnTimeTorus TMax (fun t ↦ torusLaplacian (f t)) := by
  simp only [torusLaplacian_def]
  exact isSmoothOnTimeTorus_finsetSum Finset.univ fun j _ ↦ (hf.torusPartDeriv j).torusPartDeriv j

/-- Time differentiation preserves `IsSmoothVecOnTimeTorus`. -/
theorem IsSmoothVecOnTimeTorus.vecTimeDeriv {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothVecOnTimeTorus TMax (vecTimeDeriv F) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  intro j
  simp only [vecTimeDeriv_apply]
  exact (hF j).timeDeriv

/-- Spatial coordinate differentiation preserves `IsSmoothVecOnTimeTorus`. -/
theorem IsSmoothVecOnTimeTorus.torusPartDeriv {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    (i : Fin 3) :
    IsSmoothVecOnTimeTorus TMax
      (fun t x j ↦ TauCeti.UnitAddTorus.torusPartDeriv (fun y ↦ F t y j) i x) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  exact fun j ↦ (hF j).torusPartDeriv i

/-- Spatial divergence preserves smoothness on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem IsSmoothVecOnTimeTorus.torusDiv {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothOnTimeTorus TMax (fun t ↦ torusDiv (F t)) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  simp only [torusDiv_def]
  exact isSmoothOnTimeTorus_finsetSum Finset.univ fun j _ ↦ (hF j).torusPartDeriv j

/-- Spatial vector Laplacian preserves smoothness on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem IsSmoothVecOnTimeTorus.torusVecLaplacian {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F) :
    IsSmoothVecOnTimeTorus TMax (fun t ↦ torusVecLaplacian (F t)) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF ⊢
  intro k
  simp only [torusVecLaplacian_apply]
  exact (hF k).torusLaplacian

/-- Advection `(u · ∇) v` preserves smoothness on `[0, TMax) × UnitAddTorus (Fin 3)`. -/
theorem IsSmoothVecOnTimeTorus.torusAdvect {TMax : WithTop ℝ}
    {u v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothVecOnTimeTorus TMax u) (hv : IsSmoothVecOnTimeTorus TMax v) :
    IsSmoothVecOnTimeTorus TMax (fun t ↦ torusAdvect (u t) (v t)) := by
  rw [isSmoothVecOnTimeTorus_iff] at hu hv ⊢
  intro k
  simp only [torusAdvect_def]
  exact isSmoothOnTimeTorus_finsetSum Finset.univ fun j _ ↦
    (hu j).mul ((hv k).torusPartDeriv j)

end SmoothnessClosure

/-! ### 3. Pointwise Time-Derivative Rules and Space-Time Commutation -/

section TimeDerivRules

/-- Time derivative of a constant function vanishes for `t ≥ 0`. -/
theorem timeDeriv_const (c : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun _ _ ↦ c) t x = 0 :=
  (hasDerivWithinAt_const t (Set.Ici 0) c).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Time derivative of a time-independent spatial scalar function vanishes for `t ≥ 0`. -/
theorem timeDeriv_of_spatial (f : UnitAddTorus (Fin 3) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun _ y ↦ f y) t x = 0 :=
  timeDeriv_const (f x) ht x

/-- Time derivative of a time-independent spatial vector field vanishes for `t ≥ 0`. -/
theorem vecTimeDeriv_of_spatial (F : UnitAddTorus (Fin 3) → Fin 3 → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun _ y ↦ F y) t x j = 0 :=
  timeDeriv_const (F x j) ht x

/-- Additivity of `timeDeriv` on `timeInterval TMax`. -/
theorem timeDeriv_add {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s y ↦ f s y + g s y) t x = timeDeriv f t x + timeDeriv g t x :=
  ((hasDerivWithinAt_timeDeriv hf ht x).add (hasDerivWithinAt_timeDeriv hg ht x)).derivWithin
    (uniqueDiffOn_Ici 0 t ht.1)

/-- Linearity of `timeDeriv` under subtraction on `timeInterval TMax`. -/
theorem timeDeriv_sub {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s y ↦ f s y - g s y) t x = timeDeriv f t x - timeDeriv g t x :=
  ((hasDerivWithinAt_timeDeriv hf ht x).sub (hasDerivWithinAt_timeDeriv hg ht x)).derivWithin
    (uniqueDiffOn_Ici 0 t ht.1)

/-- `timeDeriv` commutes with negation on `timeInterval TMax`. -/
theorem timeDeriv_neg {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s y ↦ -f s y) t x = -timeDeriv f t x :=
  (hasDerivWithinAt_timeDeriv hf ht x).neg.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- `timeDeriv` commutes with constant scalar multiplication on `timeInterval TMax`. -/
theorem timeDeriv_const_mul {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (c : ℝ) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s y ↦ c * f s y) t x = c * timeDeriv f t x :=
  ((hasDerivWithinAt_timeDeriv hf ht x).const_mul c).derivWithin (uniqueDiffOn_Ici 0 t ht.1)

/-- Product rule for `timeDeriv` on `timeInterval TMax`. -/
theorem timeDeriv_mul {TMax : WithTop ℝ} {f g : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hg : IsSmoothOnTimeTorus TMax g)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s y ↦ f s y * g s y) t x =
      timeDeriv f t x * g t x + f t x * timeDeriv g t x :=
  ((hasDerivWithinAt_timeDeriv hf ht x).mul (hasDerivWithinAt_timeDeriv hg ht x)).derivWithin
    (uniqueDiffOn_Ici 0 t ht.1)

/-- `timeDeriv` commutes with finite sums on `timeInterval TMax`. -/
theorem timeDeriv_finsetSum {TMax : WithTop ℝ} {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : ∀ i ∈ s, IsSmoothOnTimeTorus TMax (f i))
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun r y ↦ ∑ i ∈ s, f i r y) t x = ∑ i ∈ s, timeDeriv (f i) t x :=
  (HasDerivWithinAt.fun_sum fun i hi ↦ hasDerivWithinAt_timeDeriv (hf i hi) ht x).derivWithin
    (uniqueDiffOn_Ici 0 t ht.1)

/-- Additivity of `vecTimeDeriv` on `timeInterval TMax`. -/
theorem vecTimeDeriv_add {TMax : WithTop ℝ} {F G : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hG : IsSmoothVecOnTimeTorus TMax G)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s y k ↦ F s y k + G s y k) t x j =
      vecTimeDeriv F t x j + vecTimeDeriv G t x j := by
  rw [isSmoothVecOnTimeTorus_iff] at hF hG
  exact timeDeriv_add (hF j) (hG j) ht x

/-- Linearity of `vecTimeDeriv` under subtraction on `timeInterval TMax`. -/
theorem vecTimeDeriv_sub {TMax : WithTop ℝ} {F G : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (hG : IsSmoothVecOnTimeTorus TMax G)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s y k ↦ F s y k - G s y k) t x j =
      vecTimeDeriv F t x j - vecTimeDeriv G t x j := by
  rw [isSmoothVecOnTimeTorus_iff] at hF hG
  exact timeDeriv_sub (hF j) (hG j) ht x

/-- `vecTimeDeriv` commutes with negation on `timeInterval TMax`. -/
theorem vecTimeDeriv_neg {TMax : WithTop ℝ} {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s y k ↦ -F s y k) t x j = -vecTimeDeriv F t x j := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  exact timeDeriv_neg (hF j) ht x

/-- `vecTimeDeriv` commutes with constant scalar multiplication on `timeInterval TMax`. -/
theorem vecTimeDeriv_const_mul {TMax : WithTop ℝ} {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) (c : ℝ) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s y k ↦ c * F s y k) t x j = c * vecTimeDeriv F t x j := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  exact timeDeriv_const_mul (hF j) c ht x

/-- Product rule for `vecTimeDeriv` of a scalar-valued multiple of a vector field. -/
theorem vecTimeDeriv_scalar_mul {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s y k ↦ f s y * F s y k) t x j =
      timeDeriv f t x * F t x j + f t x * vecTimeDeriv F t x j := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  exact timeDeriv_mul hf (hF j) ht x

/-- Space-time commutation of partial derivatives on `timeInterval TMax`:
`∂_t (∂_i f) = ∂_i (∂_t f)`. -/
theorem timeDeriv_torusPartDeriv {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (i : Fin 3) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s y ↦ TauCeti.UnitAddTorus.torusPartDeriv (f s) i y) t x =
      TauCeti.UnitAddTorus.torusPartDeriv (timeDeriv f t) i x := by
  have hf' := (isSmoothOnTimeTorus_iff TMax f).1 hf
  obtain ⟨y, rfl⟩ := surjective_coe x
  set S : Set (ℝ × (Fin 3 → ℝ)) := timeInterval TMax ×ˢ Set.univ
  set F : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ f p.1 (fun j ↦ (p.2 j : UnitAddCircle))
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_timeInterval_prod TMax
  have hp : (t, y) ∈ S := ⟨ht, Set.mem_univ y⟩
  have hfd_diff : DifferentiableWithinAt ℝ (fderivWithin ℝ F S) S (t, y) :=
    (hf'.fderivWithin (m := 1) hS (by simp)).differentiableOn one_ne_zero (t, y) hp
  have heval_eq : ∀ v w : ℝ × (Fin 3 → ℝ),
      fderivWithin ℝ (fun q ↦ fderivWithin ℝ F S q v) S (t, y) w =
        fderivWithin ℝ (fderivWithin ℝ F S) S (t, y) w v := fun v w ↦ by
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasFDerivWithinAt (t, y)
      hfd_diff.hasFDerivWithinAt
    exact congrArg (fun L ↦ L w) (hcomp.fderivWithin (hS (t, y) hp))
  have hlhs : timeDeriv (fun s z ↦ TauCeti.UnitAddTorus.torusPartDeriv (f s) i z) t
      (fun j ↦ (y j : UnitAddCircle)) =
      fderivWithin ℝ (fderivWithin ℝ F S) S (t, y) (1, 0) (0, Pi.single i 1) := by
    rw [timeDeriv_coe_eq_fderivWithin (hf.torusPartDeriv i) ht y]
    have hcongr : Set.EqOn
        (fun q : ℝ × (Fin 3 → ℝ) ↦
          TauCeti.UnitAddTorus.torusPartDeriv (f q.1) i (fun j ↦ (q.2 j : UnitAddCircle)))
        (fun q : ℝ × (Fin 3 → ℝ) ↦ fderivWithin ℝ F S q (0, Pi.single i 1)) S :=
      fun q hq ↦ torusPartDeriv_coe_eq_fderivWithin hf hq.1 i q.2
    rw [fderivWithin_congr hcongr (hcongr hp), heval_eq]
  have hrhs : TauCeti.UnitAddTorus.torusPartDeriv (timeDeriv f t) i
      (fun j ↦ (y j : UnitAddCircle)) =
      fderivWithin ℝ (fderivWithin ℝ F S) S (t, y) (0, Pi.single i 1) (1, 0) := by
    rw [torusPartDeriv_coe_eq_fderivWithin hf.timeDeriv ht i y]
    have hcongr : Set.EqOn
        (fun q : ℝ × (Fin 3 → ℝ) ↦ timeDeriv f q.1 (fun j ↦ (q.2 j : UnitAddCircle)))
        (fun q : ℝ × (Fin 3 → ℝ) ↦ fderivWithin ℝ F S q (1, 0)) S :=
      fun q hq ↦ timeDeriv_coe_eq_fderivWithin hf hq.1 q.2
    rw [fderivWithin_congr hcongr (hcongr hp), heval_eq]
  rw [hlhs, hrhs]
  exact ((hf' (t, y) hp).isSymmSndFDerivWithinAt (by simp) hS
    (mem_closure_interior_timeInterval_prod ht y) hp).eq (1, 0) (0, Pi.single i 1)

/-- Space-time commutation for the gradient: `∂_t (∇f) = ∇(∂_t f)`. -/
theorem timeDeriv_torusGrad {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) (j : Fin 3) :
    vecTimeDeriv (fun s ↦ torusGrad (f s)) t x j = torusGrad (timeDeriv f t) x j := by
  simp only [vecTimeDeriv_apply, torusGrad_apply]
  exact timeDeriv_torusPartDeriv hf j ht x

/-- Space-time commutation for the divergence: `∂_t (div F) = div (∂_t F)`. -/
theorem timeDeriv_torusDiv {TMax : WithTop ℝ} {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s ↦ torusDiv (F s)) t x = torusDiv (vecTimeDeriv F t) x := by
  have hF' := (isSmoothVecOnTimeTorus_iff TMax F).1 hF
  simp only [torusDiv_def, vecTimeDeriv_apply]
  rw [timeDeriv_finsetSum Finset.univ (fun j _ ↦ (hF' j).torusPartDeriv j) ht x]
  exact Finset.sum_congr rfl fun j _ ↦ timeDeriv_torusPartDeriv (hF' j) j ht x

/-- Space-time commutation for the scalar Laplacian: `∂_t (Δf) = Δ(∂_t f)`. -/
theorem timeDeriv_torusLaplacian {TMax : WithTop ℝ} {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) {t : ℝ} (ht : t ∈ timeInterval TMax)
    (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s ↦ torusLaplacian (f s)) t x = torusLaplacian (timeDeriv f t) x := by
  have heq : (fun s ↦ torusLaplacian (f s)) = fun s ↦ torusDiv (torusGrad (f s)) :=
    funext fun s ↦ funext fun y ↦ (torusDiv_torusGrad (f s) y).symm
  have h2 : vecTimeDeriv (fun s ↦ torusGrad (f s)) t = torusGrad (timeDeriv f t) :=
    funext fun y ↦ funext fun j ↦ timeDeriv_torusGrad hf ht y j
  rw [heq, timeDeriv_torusDiv hf.torusGrad ht x, h2, torusDiv_torusGrad]

/-- Space-time commutation for the vector Laplacian: `∂_t (ΔF) = Δ(∂_t F)`. -/
theorem vecTimeDeriv_torusVecLaplacian {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv (fun s ↦ torusVecLaplacian (F s)) t x k =
      torusVecLaplacian (vecTimeDeriv F t) x k := by
  have hF' := (isSmoothVecOnTimeTorus_iff TMax F).1 hF
  simp only [vecTimeDeriv_apply, torusVecLaplacian_def]
  exact timeDeriv_torusLaplacian (hF' k) ht x

/-- Product rule for the time derivative of advection:
`∂_t ((u · ∇) v) = (∂_t u · ∇) v + (u · ∇) ∂_t v`. -/
theorem vecTimeDeriv_torusAdvect {TMax : WithTop ℝ}
    {u v : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hu : IsSmoothVecOnTimeTorus TMax u) (hv : IsSmoothVecOnTimeTorus TMax v)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) (k : Fin 3) :
    vecTimeDeriv (fun s ↦ torusAdvect (u s) (v s)) t x k =
      torusAdvect (vecTimeDeriv u t) (v t) x k +
        torusAdvect (u t) (vecTimeDeriv v t) x k := by
  have hu' := (isSmoothVecOnTimeTorus_iff TMax u).1 hu
  have hv' := (isSmoothVecOnTimeTorus_iff TMax v).1 hv
  simp only [vecTimeDeriv_apply, torusAdvect_def]
  rw [timeDeriv_finsetSum Finset.univ (fun j _ ↦ (hu' j).mul ((hv' k).torusPartDeriv j)) ht x,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [timeDeriv_mul (hu' j) ((hv' k).torusPartDeriv j) ht x,
    timeDeriv_torusPartDeriv (hv' k) j ht x]

/-- Leibniz identity for the time derivative of `div (f F)`:
`∂_t div (f F) = div (∂_t f • F + f • ∂_t F)`. -/
theorem timeDeriv_torusDiv_scalar_mul {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) (x : UnitAddTorus (Fin 3)) :
    timeDeriv (fun s ↦ torusDiv (fun y j ↦ f s y * F s y j)) t x =
      torusDiv (fun y j ↦ timeDeriv f t y * F t y j + f t y * vecTimeDeriv F t y j) x := by
  rw [timeDeriv_torusDiv (hF.scalar_mul hf) ht x]
  have heq : vecTimeDeriv (fun s y j ↦ f s y * F s y j) t =
      fun y j ↦ timeDeriv f t y * F t y j + f t y * vecTimeDeriv F t y j :=
    funext fun y ↦ funext fun j ↦ vecTimeDeriv_scalar_mul hf hF ht y j
  rw [heq]

end TimeDerivRules

/-! ### 4. Compact Bounds, Norm Continuity, Differentiation Under `∫`, and FTC -/

section BoundsContinuityAndFTC

private lemma continuousOn_timeTorus_Icc {TMax : WithTop ℝ} {T : ℝ}
    (hT : (T : WithTop ℝ) < TMax) {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) ↦ f p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have hf' := (isSmoothOnTimeTorus_iff TMax f).1 hf
  have hsub : Set.Icc (0 : ℝ) T ⊆ timeInterval TMax := Icc_subset_timeInterval hT
  have hcont_lift : ContinuousOn
      (fun p : ℝ × (Fin 3 → ℝ) ↦ f p.1 (fun i ↦ (p.2 i : UnitAddCircle)))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    hf'.continuousOn.mono (Set.prod_mono hsub Subset.rfl)
  have hcont_sub : Continuous (fun p : (Set.Icc (0 : ℝ) T) × (Fin 3 → ℝ) ↦
      f p.1.1 (fun i ↦ (p.2 i : UnitAddCircle))) :=
    hcont_lift.comp_continuous (continuous_subtype_val.prodMap continuous_id)
      fun p ↦ ⟨p.1.2, Set.mem_univ p.2⟩
  have hq_sub : IsOpenQuotientMap (Prod.map (id : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T)
      (fun y : Fin 3 → ℝ ↦ (fun i ↦ (y i : UnitAddCircle) : UnitAddTorus (Fin 3)))) :=
    IsOpenQuotientMap.prodMap IsOpenQuotientMap.id isOpenQuotientMap_coe
  have hcont_torus : Continuous (fun p : (Set.Icc (0 : ℝ) T) × UnitAddTorus (Fin 3) ↦
      f p.1.1 p.2) :=
    hq_sub.isQuotientMap.continuous_iff.2 hcont_sub
  rw [continuousOn_iff_continuous_domRestrict]
  let e : ↥(Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))) →
      (Set.Icc (0 : ℝ) T) × UnitAddTorus (Fin 3) :=
    fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
  have he : Continuous e :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _ |>.prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hcont_torus.comp he

/-- Uniform bound on compact time-space cylinders `[0, T] × UnitAddTorus (Fin 3)` for smooth
scalar functions on `[0, TMax) × UnitAddTorus (Fin 3)` whenever `0 ≤ T` and `T < TMax`. -/
theorem exists_uniform_bound_on_Icc {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ∀ x : UnitAddTorus (Fin 3), |f t x| ≤ M := by
  have hK : IsCompact (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))) :=
    isCompact_Icc.prod isCompact_univ
  have hne : (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (UnitAddTorus (Fin 3)))).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT0⟩, Set.mem_univ _⟩
  have hcont : ContinuousOn (fun p : ℝ × UnitAddTorus (Fin 3) ↦ |f p.1 p.2|)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_timeTorus_Icc hT hf).abs
  obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne hcont
  refine ⟨|f p₀.1 p₀.2|, abs_nonneg _, fun t ht x ↦ ?_⟩
  exact hp₀ (a := (t, x)) ⟨ht, Set.mem_univ x⟩

/-- Uniform bound on compact time-space cylinders `[0, T] × UnitAddTorus (Fin 3)` for smooth
3D vector fields on `[0, TMax) × UnitAddTorus (Fin 3)` whenever `0 ≤ T` and `T < TMax`. -/
theorem exists_uniform_vec_bound_on_Icc {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Set.Icc 0 T, ∀ (x : UnitAddTorus (Fin 3)) (j : Fin 3), |F t x j| ≤ M := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  obtain ⟨M0, hM0_nn, hM0⟩ := exists_uniform_bound_on_Icc hT0 hT (hF 0)
  obtain ⟨M1, hM1_nn, hM1⟩ := exists_uniform_bound_on_Icc hT0 hT (hF 1)
  obtain ⟨M2, hM2_nn, hM2⟩ := exists_uniform_bound_on_Icc hT0 hT (hF 2)
  refine ⟨max M0 (max M1 M2), le_trans hM0_nn (le_max_left _ _), fun t ht x j ↦ ?_⟩
  fin_cases j
  · exact (hM0 t ht x).trans (le_max_left _ _)
  · exact (hM1 t ht x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hM2 t ht x).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Continuity of the spatial integral `t ↦ ∫ x, f t x` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_integral_torus {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    ContinuousOn (fun t ↦ ∫ x : UnitAddTorus (Fin 3), f t x) (Set.Icc 0 T) := by
  obtain ⟨M, _, hM⟩ := exists_uniform_bound_on_Icc hT0 hT hf
  have hsub : Set.Icc (0 : ℝ) T ⊆ timeInterval TMax := Icc_subset_timeInterval hT
  have hcont_joint := continuousOn_timeTorus_Icc hT hf
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated (bound := fun _ ↦ M)
    (fun t ↦ (continuous_of_isSmoothTorus (hf.at_time (hsub t.2))).aestronglyMeasurable)
    (fun t ↦ Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hM t.1 t.2 x)
    (integrable_const M)
    (Eventually.of_forall fun x ↦ ?_)
  exact hcont_joint.comp_continuous (continuous_subtype_val.prodMk continuous_const)
    fun t : Set.Icc (0 : ℝ) T ↦ ⟨t.2, Set.mem_univ x⟩

/-- Continuity of `t ↦ torusL2Sq (f t)` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_torusL2Sq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    ContinuousOn (fun t ↦ torusL2Sq (f t)) (Set.Icc 0 T) := by
  have heq : (fun t ↦ torusL2Sq (f t)) = fun t ↦ ∫ x, f t x * f t x :=
    funext fun t ↦ by simp only [torusL2Sq_def, sq]
  rw [heq]
  exact continuousOn_integral_torus hT0 hT (hf.mul hf)

/-- Continuity of `t ↦ torusVecL2Sq (F t)` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_torusVecL2Sq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) :
    ContinuousOn (fun t ↦ torusVecL2Sq (F t)) (Set.Icc 0 T) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  have heq : (fun t ↦ torusVecL2Sq (F t)) = fun t ↦ ∑ j : Fin 3, torusL2Sq (fun x ↦ F t x j) :=
    funext fun t ↦ torusVecL2Sq_def (F t)
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun j _ ↦ continuousOn_torusL2Sq hT0 hT (hF j)

/-- Continuity of `t ↦ torusH1Sq (f t)` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_torusH1Sq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    ContinuousOn (fun t ↦ torusH1Sq (f t)) (Set.Icc 0 T) := by
  have heq : (fun t ↦ torusH1Sq (f t)) = fun t ↦ torusL2Sq (f t) + torusVecL2Sq (torusGrad (f t)) :=
    funext fun t ↦ torusH1Sq_def (f t)
  rw [heq]
  exact (continuousOn_torusL2Sq hT0 hT hf).add
    (continuousOn_torusVecL2Sq hT0 hT hf.torusGrad)

/-- Continuity of `t ↦ torusH2Sq (f t)` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_torusH2Sq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {f : ℝ → UnitAddTorus (Fin 3) → ℝ}
    (hf : IsSmoothOnTimeTorus TMax f) :
    ContinuousOn (fun t ↦ torusH2Sq (f t)) (Set.Icc 0 T) := by
  have heq : (fun t ↦ torusH2Sq (f t)) = fun t ↦
      torusH1Sq (f t) + ∑ i : Fin 3, ∑ j : Fin 3,
        torusL2Sq (TauCeti.UnitAddTorus.torusPartDeriv
          (TauCeti.UnitAddTorus.torusPartDeriv (f t) j) i) :=
    funext fun t ↦ torusH2Sq_def (f t)
  rw [heq]
  exact (continuousOn_torusH1Sq hT0 hT hf).add
    (continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦
        continuousOn_torusL2Sq hT0 hT ((hf.torusPartDeriv j).torusPartDeriv i))

/-- Continuity of `t ↦ torusVecH1Sq (F t)` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_torusVecH1Sq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) :
    ContinuousOn (fun t ↦ torusVecH1Sq (F t)) (Set.Icc 0 T) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  have heq : (fun t ↦ torusVecH1Sq (F t)) = fun t ↦ ∑ k : Fin 3, torusH1Sq (fun x ↦ F t x k) :=
    funext fun t ↦ torusVecH1Sq_def (F t)
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_torusH1Sq hT0 hT (hF k)

/-- Continuity of `t ↦ torusVecH2Sq (F t)` on `[0, T]` for `0 ≤ T < TMax`. -/
theorem continuousOn_torusVecH2Sq {TMax : WithTop ℝ} {T : ℝ}
    (hT0 : 0 ≤ T) (hT : (T : WithTop ℝ) < TMax) {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ}
    (hF : IsSmoothVecOnTimeTorus TMax F) :
    ContinuousOn (fun t ↦ torusVecH2Sq (F t)) (Set.Icc 0 T) := by
  rw [isSmoothVecOnTimeTorus_iff] at hF
  have heq : (fun t ↦ torusVecH2Sq (F t)) = fun t ↦ ∑ k : Fin 3, torusH2Sq (fun x ↦ F t x k) :=
    funext fun t ↦ torusVecH2Sq_def (F t)
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦ continuousOn_torusH2Sq hT0 hT (hF k)

/-- Differentiation under the integral sign on `UnitAddTorus (Fin 3)` for smooth time-dependent
functions on `[0, TMax)`. -/
theorem hasDerivWithinAt_integral_torus {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    HasDerivWithinAt (fun s ↦ ∫ x : UnitAddTorus (Fin 3), f s x)
      (∫ x : UnitAddTorus (Fin 3), timeDeriv f t x) (Set.Ici 0) t := by
  rw [mem_timeInterval_iff] at ht
  obtain ⟨T, hT_gt, hT_lt⟩ : ∃ T : ℝ, t < T ∧ (T : WithTop ℝ) < TMax := by
    cases TMax with
    | top => exact ⟨t + 1, by linarith, WithTop.coe_lt_top _⟩
    | coe b =>
      have htb : t < b := WithTop.coe_lt_coe.1 ht.2
      exact ⟨(t + b) / 2, by linarith, WithTop.coe_lt_coe.2 (by linarith)⟩
  have hT0 : 0 ≤ T := (lt_of_le_of_lt ht.1 hT_gt).le
  obtain ⟨M, _, hM⟩ := exists_uniform_bound_on_Icc hT0 hT_lt hf.timeDeriv
  have hsub : Set.Icc (0 : ℝ) T ⊆ timeInterval TMax := Icc_subset_timeInterval hT_lt
  have hint_t : Integrable (f t) := integrable_of_isSmoothTorus (hf.at_time ht)
  have hslope_bound : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x : UnitAddTorus (Fin 3),
      |f s x - f t x| ≤ M * |s - t| := fun s hs x ↦ by
    have hdiff_s : ∀ r ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun u ↦ f u x) (timeDeriv f r x) (Set.Icc 0 T) r := fun r hr ↦
      (hasDerivWithinAt_timeDeriv hf (hsub hr) x).mono fun u hu ↦ hu.1
    have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ f u x) (f' := fun r ↦ timeDeriv f r x) (s := Set.Icc 0 T) (C := M)
      hdiff_s (fun r hr ↦ by rw [Real.norm_eq_abs]; exact hM r hr x)
      (convex_Icc 0 T) ⟨ht.1, hT_gt.le⟩ hs
    simpa only [Real.norm_eq_abs] using hnorm
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hmem : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0 \ {t}] t := by
    refine mem_nhdsWithin.2 ⟨Set.Iio T, isOpen_Iio, hT_gt, fun s hs ↦ ?_⟩
    exact ⟨hs.2.1, hs.1.le⟩
  have hslope_eq : ∀ᶠ s in 𝓝[Set.Ici 0 \ {t}] t,
      slope (fun u ↦ ∫ x : UnitAddTorus (Fin 3), f u x) t s =
        ∫ x : UnitAddTorus (Fin 3), slope (fun u ↦ f u x) t s := by
    filter_upwards [hmem] with s hs
    have hint_s : Integrable (f s) := integrable_of_isSmoothTorus (hf.at_time (hsub hs))
    simp only [slope_def_field]
    rw [← integral_sub hint_s hint_t, ← integral_div]
  refine (Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [hmem] with s hs
    have hc : Continuous (fun x ↦ slope (fun u ↦ f u x) t s) := by
      simp only [slope_def_field]
      exact ((continuous_of_isSmoothTorus (hf.at_time (hsub hs))).sub
        (continuous_of_isSmoothTorus (hf.at_time ht))).div_const _
    exact hc.aestronglyMeasurable
  · filter_upwards [hmem, self_mem_nhdsWithin] with s hs hne
    refine Eventually.of_forall fun x ↦ ?_
    have hs_ne : s - t ≠ 0 := sub_ne_zero.2 (Set.mem_sdiff_singleton.1 hne).2
    rw [Real.norm_eq_abs, slope_def_field, abs_div, div_le_iff₀ (abs_pos.2 hs_ne)]
    exact hslope_bound s hs x
  · refine Eventually.of_forall fun x ↦ ?_
    exact (hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_timeDeriv hf ht x))

/-- Time derivative of `torusL2Sq (f t)`:
`d/dt ‖f(t)‖²_{L²} = 2 ∫ f(t, x) ∂_t f(t, x) dx`. -/
theorem hasDerivWithinAt_torusL2Sq {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    HasDerivWithinAt (fun s ↦ torusL2Sq (f s))
      (2 * ∫ x : UnitAddTorus (Fin 3), f t x * timeDeriv f t x) (Set.Ici 0) t := by
  have heq : (fun s ↦ torusL2Sq (f s)) = fun s ↦ ∫ x, f s x * f s x :=
    funext fun s ↦ by simp only [torusL2Sq_def, sq]
  rw [heq]
  have hd := hasDerivWithinAt_integral_torus (hf.mul hf) ht
  have hval : ∫ x : UnitAddTorus (Fin 3), timeDeriv (fun s y ↦ f s y * f s y) t x =
      2 * ∫ x : UnitAddTorus (Fin 3), f t x * timeDeriv f t x := by
    have hpt : (fun x ↦ timeDeriv (fun s y ↦ f s y * f s y) t x) =
        fun x ↦ 2 * (f t x * timeDeriv f t x) := funext fun x ↦ by
      rw [timeDeriv_mul hf hf ht x]; ring
    rw [hpt, integral_const_mul]
  rwa [hval] at hd

/-- Time derivative of `torusVecL2Sq (F t)`:
`d/dt ‖F(t)‖²_{L²} = 2 ∫ vecDot (F t x) (vecTimeDeriv F t x) dx`. -/
theorem hasDerivWithinAt_torusVecL2Sq {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    HasDerivWithinAt (fun s ↦ torusVecL2Sq (F s))
      (2 * ∫ x : UnitAddTorus (Fin 3), vecDot (F t x) (vecTimeDeriv F t x)) (Set.Ici 0) t := by
  have hF' := (isSmoothVecOnTimeTorus_iff TMax F).1 hF
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin 3, torusL2Sq (fun x ↦ F s x j))
      (∑ j : Fin 3, 2 * ∫ x : UnitAddTorus (Fin 3), F t x j * timeDeriv (fun s y ↦ F s y j) t x)
      (Set.Ici 0) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ hasDerivWithinAt_torusL2Sq (hF' j) ht
  have hval : ∑ j : Fin 3, 2 * ∫ x : UnitAddTorus (Fin 3),
        F t x j * timeDeriv (fun s y ↦ F s y j) t x =
      2 * ∫ x : UnitAddTorus (Fin 3), vecDot (F t x) (vecTimeDeriv F t x) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [vecDot_apply, vecTimeDeriv_apply]
    exact (integral_finsetSum Finset.univ fun j _ ↦
      integrable_of_isSmoothTorus (((hF' j).at_time ht).mul ((hF' j).timeDeriv.at_time ht))).symm
  simpa only [torusVecL2Sq_def, hval] using hsum

/-- Time derivative of `‖∇ f(t)‖²_{L²}` via Green's identity:
`d/dt ‖∇ f(t)‖²_{L²} = 2 ∫ ∂_t f(t, x) (-Δ f(t, x)) dx`. -/
theorem hasDerivWithinAt_grad_l2Sq {TMax : WithTop ℝ}
    {f : ℝ → UnitAddTorus (Fin 3) → ℝ} (hf : IsSmoothOnTimeTorus TMax f)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    HasDerivWithinAt (fun s ↦ torusVecL2Sq (torusGrad (f s)))
      (2 * ∫ x : UnitAddTorus (Fin 3), timeDeriv f t x * (-torusLaplacian (f t) x))
      (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_torusVecL2Sq hf.torusGrad ht
  have hcomm : (fun x ↦ vecDot (torusGrad (f t) x) (vecTimeDeriv (fun s ↦ torusGrad (f s)) t x)) =
      fun x ↦ vecDot (torusGrad (timeDeriv f t) x) (torusGrad (f t) x) := by
    funext x
    rw [vecDot_comm]
    simp only [vecDot_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [timeDeriv_torusGrad hf ht x j]
  have hibp := integral_mul_torusLaplacian (hf.timeDeriv.at_time ht) (hf.at_time ht)
  have hneg : ∫ x : UnitAddTorus (Fin 3), timeDeriv f t x * (-torusLaplacian (f t) x) =
      ∫ x : UnitAddTorus (Fin 3), vecDot (torusGrad (timeDeriv f t) x) (torusGrad (f t) x) := by
    have hpt : (fun x ↦ timeDeriv f t x * (-torusLaplacian (f t) x)) =
        fun x ↦ -(timeDeriv f t x * torusLaplacian (f t) x) := funext fun x ↦ by ring
    rw [hpt, integral_neg, hibp, neg_neg]
  rwa [hcomm, ← hneg] at hd

/-- Time derivative of `∑ k, ‖∇ F_k(t)‖²_{L²}` via componentwise Green's identity:
`d/dt ‖∇ F(t)‖²_{L²} = 2 ∫ vecDot (∂_t F(t, x)) (-Δ F(t, x)) dx`. -/
theorem hasDerivWithinAt_vecGrad_l2Sq {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    HasDerivWithinAt (fun s ↦ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ F s x k)))
      (2 * ∫ x : UnitAddTorus (Fin 3),
        vecDot (vecTimeDeriv F t x) (fun k ↦ -torusVecLaplacian (F t) x k))
      (Set.Ici 0) t := by
  have hF' := (isSmoothVecOnTimeTorus_iff TMax F).1 hF
  have hd : HasDerivWithinAt (fun s ↦ ∑ k : Fin 3, torusVecL2Sq (torusGrad (fun x ↦ F s x k)))
      (∑ k : Fin 3,
        2 * ∫ x : UnitAddTorus (Fin 3),
          timeDeriv (fun s y ↦ F s y k) t x * (-torusLaplacian (fun x ↦ F t x k) x))
      (Set.Ici 0) t :=
    HasDerivWithinAt.fun_sum fun k _ ↦ hasDerivWithinAt_grad_l2Sq (hF' k) ht
  have hint : ∀ k : Fin 3, Integrable (fun x : UnitAddTorus (Fin 3) ↦
      vecTimeDeriv F t x k * (-torusVecLaplacian (F t) x k)) := fun k ↦
    integrable_of_isSmoothTorus
      ((((isSmoothTorusVec_iff _).1 (hF.vecTimeDeriv.at_time ht)) k).mul
        (((isSmoothTorusVec_iff _).1 (hF.torusVecLaplacian.at_time ht)) k).neg)
  have hval : (∑ k : Fin 3,
        2 * ∫ x : UnitAddTorus (Fin 3),
          timeDeriv (fun s y ↦ F s y k) t x * (-torusLaplacian (fun x ↦ F t x k) x)) =
      2 * ∫ x : UnitAddTorus (Fin 3),
        vecDot (vecTimeDeriv F t x) (fun k ↦ -torusVecLaplacian (F t) x k) := by
    rw [← Finset.mul_sum]
    congr 1
    simp only [← vecTimeDeriv_apply, ← torusVecLaplacian_apply, vecDot_apply]
    exact (integral_finsetSum Finset.univ fun k _ ↦ hint k).symm
  rwa [hval] at hd

/-- Time derivative of `‖div F(t)‖²_{L²}`:
`d/dt ‖div F(t)‖²_{L²} = 2 ∫ div F(t, x) * div (∂_t F(t, x)) dx`. -/
theorem hasDerivWithinAt_div_l2Sq {TMax : WithTop ℝ}
    {F : ℝ → UnitAddTorus (Fin 3) → Fin 3 → ℝ} (hF : IsSmoothVecOnTimeTorus TMax F)
    {t : ℝ} (ht : t ∈ timeInterval TMax) :
    HasDerivWithinAt (fun s ↦ torusL2Sq (torusDiv (F s)))
      (2 * ∫ x : UnitAddTorus (Fin 3), torusDiv (F t) x * torusDiv (vecTimeDeriv F t) x)
      (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_torusL2Sq hF.torusDiv ht
  have heq : (fun x ↦ torusDiv (F t) x * timeDeriv (fun s ↦ torusDiv (F s)) t x) =
      fun x ↦ torusDiv (F t) x * torusDiv (vecTimeDeriv F t) x :=
    funext fun x ↦ by rw [timeDeriv_torusDiv hF ht x]
  rwa [heq] at hd

/-- Fundamental-theorem-of-calculus energy integration inequality on `[0, t]`: if `E` is continuous
on `[0, t]`, has right/within derivative `E'(s) ≤ R(s)` on `[0, t)`, and `R` is continuous on
`[0, t]`, then `E t - E 0 ≤ ∫ s in 0..t, R s`. -/
theorem energy_integral_le_of_hasDerivWithinAt {E E' R : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hE_cont : ContinuousOn E (Set.Icc 0 t))
    (hE_deriv : ∀ s ∈ Set.Ico 0 t, HasDerivWithinAt E (E' s) (Set.Ici 0) s)
    (hR_cont : ContinuousOn R (Set.Icc 0 t))
    (hbound : ∀ s ∈ Set.Ico 0 t, E' s ≤ R s) :
    E t - E 0 ≤ ∫ s in (0 : ℝ)..t, R s :=
  intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le_Ico ht hE_cont
    (fun s hs ↦ (hE_deriv s hs).mono fun _ hr ↦ le_trans hs.1 hr.le)
    hR_cont.integrableOn_Icc hbound

end BoundsContinuityAndFTC

end Papers.arxiv_0905_2893
