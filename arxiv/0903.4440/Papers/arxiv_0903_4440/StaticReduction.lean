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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Static Reduction and Hodograph Solution of the Plebański Equation

Formalizes Subsection 3.1 (the static reduction, hodograph symmetry recursion, 3D Laplace
equation, and implicit generating-function solution) of `arXiv:0903.4440v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-0903.4440».staticArgs`, `Papers.«arxiv-0903.4440».staticLift`,
  `Papers.«arxiv-0903.4440».staticPlebanskiDet`, `Papers.«arxiv-0903.4440».IsStaticPlebanskiSolOn`,
  `Papers.«arxiv-0903.4440».isPlebanskiSolOn_staticLift_iff`: reduction of the 4D Plebański
  equation under $v(y, z, \bar{y}, \bar{z}) = w(z + \bar{z}, y, \bar{y})$.
* `Papers.«arxiv-0903.4440».IsStaticSymRecursionOn`,
  `Papers.«arxiv-0903.4440».isSymRecursionI_staticLift_iff`: equivalence between the static and
  4D symmetry recursion operators.
* `Papers.«arxiv-0903.4440».hodographPt`, `Papers.«arxiv-0903.4440».IsHodographCROn`,
  `Papers.«arxiv-0903.4440».IsStaticLaplace3D`,
  `Papers.«arxiv-0903.4440».isHodographCROn_of_isStaticSymRecursionOn`,
  `Papers.«arxiv-0903.4440».isStaticLaplace3D_of_isStaticSymRecursionOn`: hodograph
  Cauchy--Riemann system and 3D Laplace-type equations in $(p, y, \bar{y})$.
* `Papers.«arxiv-0903.4440».IsImplicitStaticSolOn`,
  `Papers.«arxiv-0903.4440».isStaticPlebanskiSolOn_of_isImplicitStaticSolOn`,
  `Papers.«arxiv-0903.4440».isStaticLaplace3D_of_isImplicitStaticSolOn`,
  `Papers.«arxiv-0903.4440».exists_implicitHodographCoord`: verification and local solvability of
  the implicit static solution.
* `Papers.«arxiv-0903.4440».staticPlebanskiDet_eq_poissonBracket`,
  `Papers.«arxiv-0903.4440».staticPlebanskiDet_eq_schwarz`,
  `Papers.«arxiv-0903.4440».implicitStatic_converse_compatibility`: Poisson-bracket form of the
  static Plebański determinant and converse compatibility identities for the canonical generating
  function $L(p, y, \bar{y})$.

## Source correspondence

Corresponds to `main.tex` (lines 103--150), Subsection 3.1 and
Eq. (10):
- Static Plebański equation and symmetry recursion (lines 107--116): `staticArgs`, `staticLift`,
  `staticPlebanskiDet`, `IsStaticPlebanskiSolOn`, `IsStaticSymRecursionOn`.
- Hodograph Cauchy--Riemann system and 3D Laplace equation (lines 117--129): `hodographPt`,
  `IsHodographCROn`, `IsStaticLaplace3D`.
- Implicit generating-function solution Eq. (10) and canonical bracket compatibility
  (lines 131--150): `IsImplicitStaticSolOn`, `isStaticPlebanskiSolOn_of_isImplicitStaticSolOn`,
  `isStaticLaplace3D_of_isImplicitStaticSolOn`, `exists_implicitHodographCoord`,
  `staticPlebanskiDet_eq_poissonBracket`, `implicitStatic_converse_compatibility`.

## Formalization notes

In `main.tex` (`v1`, lines 120--121), the intermediate hodograph
coordinate display swaps $\theta$ and $\tilde{\theta}$ and omits a derivative factor compared
with the direct chain-rule expansion of `IsStaticSymRecursionOn`; the resulting system on line
125 (`IsHodographCROn`) and the 3D Laplace reduction (`IsStaticLaplace3D`) hold as stated and are
proved directly from `IsStaticSymRecursionOn` in `hodographCR_at_of_isStaticSymRecursionOn`.
-/

@[expose] public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

private lemma differentiableAt_coord3 {n : ℕ} {f g h : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ coord3 (f y) (g y) (h y) j) x := by
  fin_cases j <;> simpa using ‹_›

/-! ### Subsection 3.1: Static reduction and hodograph transformation -/

/-- Static coordinate projection $(y, z, \bar{y}, \bar{z}) \mapsto (z + \bar{z}, y, \bar{y})$. -/
def staticArgs (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  coord3 (x 1 + x 3) (x 0) (x 2)

/-- Definitional formula for `staticArgs`. -/
lemma staticArgs_def (x : Fin 4 → ℝ) :
    staticArgs x = coord3 (x 1 + x 3) (x 0) (x 2) := rfl

@[simp] lemma staticArgs_zero (x : Fin 4 → ℝ) : staticArgs x 0 = x 1 + x 3 := rfl
@[simp] lemma staticArgs_one (x : Fin 4 → ℝ) : staticArgs x 1 = x 0 := rfl
@[simp] lemma staticArgs_two (x : Fin 4 → ℝ) : staticArgs x 2 = x 2 := rfl

/-- Static lift $v(y, z, \bar{y}, \bar{z}) = w(z + \bar{z}, y, \bar{y})$. -/
def staticLift (w : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  w (staticArgs x)

/-- Definitional formula for `staticLift`. -/
lemma staticLift_def (w : (Fin 3 → ℝ) → ℝ) :
    staticLift w = fun x ↦ w (staticArgs x) := rfl

/-- Pointwise evaluation of `staticLift`. -/
@[simp]
lemma staticLift_apply (w : (Fin 3 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    staticLift w x = w (staticArgs x) := rfl

/-- `staticArgs` is continuous everywhere. -/
lemma continuous_staticArgs : Continuous staticArgs := by
  refine continuous_pi fun j ↦ ?_
  fin_cases j
  · exact (continuous_apply 1).add (continuous_apply 3)
  · exact continuous_apply 0
  · exact continuous_apply 2

/-- `staticArgs` is $C^k$ for every smoothness order `k`. -/
lemma contDiff_staticArgs (k : ℕ∞ω) : ContDiff ℝ k staticArgs := by
  refine contDiff_pi.mpr fun j ↦ ?_
  fin_cases j
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.add
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff

/-- `staticArgs` is surjective with an explicit right inverse. -/
lemma staticArgs_surjective : Function.Surjective staticArgs := by
  intro u
  refine ⟨fun i ↦ match i with | 0 => u 1 | 1 => u 0 | 2 => u 2 | 3 => 0, ?_⟩
  ext j
  fin_cases j <;> simp

/-- `staticLift w` inherits $C^k$ smoothness on `U` from `ContDiffOn ℝ k w V`. -/
lemma contDiffOn_staticLift {k : ℕ∞ω} {w : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    {V : Set (Fin 3 → ℝ)} (hw : ContDiffOn ℝ k w V) (hUV : Set.MapsTo staticArgs U V) :
    ContDiffOn ℝ k (staticLift w) U :=
  hw.comp (contDiff_staticArgs k).contDiffOn hUV

private def staticCoordIdx : Fin 4 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 0

private lemma pderiv_staticArgs_coord (i : Fin 4) (j : Fin 3) (x : Fin 4 → ℝ) :
    pderiv i (fun y ↦ staticArgs y j) x = if j = staticCoordIdx i then 1 else 0 := by
  have hp1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hp3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 3) x :=
    differentiableAt_pi.mp differentiableAt_id 3
  fin_cases j <;> fin_cases i <;>
    simp [staticCoordIdx, pderiv_add hp1 hp3, pderiv_proj]

private lemma pderiv_staticLift_idx {w : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hw : DifferentiableAt ℝ w (staticArgs x)) (i : Fin 4) :
    pderiv i (staticLift w) x = pderiv (staticCoordIdx i) w (staticArgs x) := by
  have harg : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ staticArgs y j) x := fun j ↦
    (contDiff_staticArgs 1).differentiable one_ne_zero |>.differentiableAt |>
      fun h ↦ differentiableAt_pi.mp h j
  rw [staticLift_def, pderiv_comp_three hw harg i]
  simp only [pderiv_staticArgs_coord]
  fin_cases i <;> simp [staticCoordIdx]

/-- Chain rule for the $y$-partial of `staticLift w`. -/
lemma pderivY_staticLift {w : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hw : DifferentiableAt ℝ w (staticArgs x)) :
    pderivY (staticLift w) x = pderiv 1 w (staticArgs x) := by
  rw [pderivY_eq]
  exact pderiv_staticLift_idx hw 0

/-- Chain rule for the $z$-partial of `staticLift w`. -/
lemma pderivZ_staticLift {w : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hw : DifferentiableAt ℝ w (staticArgs x)) :
    pderivZ (staticLift w) x = pderiv 0 w (staticArgs x) := by
  rw [pderivZ_eq]
  exact pderiv_staticLift_idx hw 1

/-- Chain rule for the $\bar{y}$-partial of `staticLift w`. -/
lemma pderivYBar_staticLift {w : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hw : DifferentiableAt ℝ w (staticArgs x)) :
    pderivYBar (staticLift w) x = pderiv 2 w (staticArgs x) := by
  rw [pderivYBar_eq]
  exact pderiv_staticLift_idx hw 2

/-- Chain rule for the $\bar{z}$-partial of `staticLift w`. -/
lemma pderivZBar_staticLift {w : (Fin 3 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (hw : DifferentiableAt ℝ w (staticArgs x)) :
    pderivZBar (staticLift w) x = pderiv 0 w (staticArgs x) := by
  rw [pderivZBar_eq]
  exact pderiv_staticLift_idx hw 3

private lemma pderiv_pderiv_staticLift_idx {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {x : Fin 4 → ℝ} (hx : staticArgs x ∈ V)
    (i j : Fin 4) :
    pderiv i (pderiv j (staticLift w)) x =
      pderiv (staticCoordIdx i) (pderiv (staticCoordIdx j) w) (staticArgs x) := by
  have hpre : IsOpen (staticArgs ⁻¹' V) := hV.preimage continuous_staticArgs
  have hcongr : ∀ y ∈ staticArgs ⁻¹' V,
      pderiv j (staticLift w) y = staticLift (pderiv (staticCoordIdx j) w) y := fun y hy ↦
    pderiv_staticLift_idx (differentiableAt_of_contDiffOn_two hV hw hy) j
  rw [pderiv_congr_on hpre hcongr hx i]
  exact pderiv_staticLift_idx (differentiableAt_pderiv_of_contDiffOn_open hV hw hx _) i

/-- Second-partial chain rule $\partial_y \partial_{\bar{y}} (\mathrm{staticLift}\ w) =
w_{\bar{y}, y}$. -/
lemma pderivY_pderivYBar_staticLift {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {x : Fin 4 → ℝ} (hx : staticArgs x ∈ V) :
    pderivY (pderivYBar (staticLift w)) x = pderiv 1 (pderiv 2 w) (staticArgs x) := by
  simp only [pderivY_eq, pderivYBar_eq]
  exact pderiv_pderiv_staticLift_idx hV hw hx 0 2

/-- Second-partial chain rule $\partial_y \partial_{\bar{z}} (\mathrm{staticLift}\ w) =
w_{s, y}$. -/
lemma pderivY_pderivZBar_staticLift {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {x : Fin 4 → ℝ} (hx : staticArgs x ∈ V) :
    pderivY (pderivZBar (staticLift w)) x = pderiv 1 (pderiv 0 w) (staticArgs x) := by
  simp only [pderivY_eq, pderivZBar_eq]
  exact pderiv_pderiv_staticLift_idx hV hw hx 0 3

/-- Second-partial chain rule $\partial_z \partial_{\bar{y}} (\mathrm{staticLift}\ w) =
w_{\bar{y}, s}$. -/
lemma pderivZ_pderivYBar_staticLift {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {x : Fin 4 → ℝ} (hx : staticArgs x ∈ V) :
    pderivZ (pderivYBar (staticLift w)) x = pderiv 0 (pderiv 2 w) (staticArgs x) := by
  simp only [pderivZ_eq, pderivYBar_eq]
  exact pderiv_pderiv_staticLift_idx hV hw hx 1 2

/-- Second-partial chain rule $\partial_z \partial_{\bar{z}} (\mathrm{staticLift}\ w) =
w_{s, s}$. -/
lemma pderivZ_pderivZBar_staticLift {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {x : Fin 4 → ℝ} (hx : staticArgs x ∈ V) :
    pderivZ (pderivZBar (staticLift w)) x = pderiv 0 (pderiv 0 w) (staticArgs x) := by
  simp only [pderivZ_eq, pderivZBar_eq]
  exact pderiv_pderiv_staticLift_idx hV hw hx 1 3

/-- The 3D static Plebański determinant
$w_{y,\bar{y}} w_{s,s} - w_{y,s} w_{s,\bar{y}}$ in variables $(s, y, \bar{y})$. -/
noncomputable def staticPlebanskiDet (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  pderiv 1 (pderiv 2 w) u * pderiv 0 (pderiv 0 w) u -
    pderiv 1 (pderiv 0 w) u * pderiv 0 (pderiv 2 w) u

/-- Definitional formula for `staticPlebanskiDet`. -/
lemma staticPlebanskiDet_def (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    staticPlebanskiDet w u =
      pderiv 1 (pderiv 2 w) u * pderiv 0 (pderiv 0 w) u -
        pderiv 1 (pderiv 0 w) u * pderiv 0 (pderiv 2 w) u := rfl

/-- `w` solves the static Plebański equation on `V` if `staticPlebanskiDet w u = 1` on `V`. -/
def IsStaticPlebanskiSolOn (w : (Fin 3 → ℝ) → ℝ) (V : Set (Fin 3 → ℝ)) : Prop :=
  ∀ u ∈ V, staticPlebanskiDet w u = 1

/-- Definitional unfolding of `IsStaticPlebanskiSolOn`. -/
lemma isStaticPlebanskiSolOn_iff (w : (Fin 3 → ℝ) → ℝ) (V : Set (Fin 3 → ℝ)) :
    IsStaticPlebanskiSolOn w V ↔ ∀ u ∈ V, staticPlebanskiDet w u = 1 := Iff.rfl

/-- `plebanskiDet` of a $C^2$ static lift reduces to `staticPlebanskiDet`. -/
theorem plebanskiDet_staticLift {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {x : Fin 4 → ℝ} (hx : staticArgs x ∈ V) :
    plebanskiDet (staticLift w) x = staticPlebanskiDet w (staticArgs x) := by
  rw [plebanskiDet_def, pderivY_pderivYBar_staticLift hV hw hx,
    pderivZ_pderivZBar_staticLift hV hw hx, pderivY_pderivZBar_staticLift hV hw hx,
    pderivZ_pderivYBar_staticLift hV hw hx, staticPlebanskiDet_def]

/-- A solution of the static Plebański equation lifts to a 4D Plebański solution. -/
theorem isPlebanskiSolOn_staticLift {w : (Fin 3 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V)
    (hUV : Set.MapsTo staticArgs U V) (hsol : IsStaticPlebanskiSolOn w V) :
    IsPlebanskiSolOn (staticLift w) U := by
  intro x hx
  rw [plebanskiDet_staticLift hV hw (hUV hx)]
  exact hsol (staticArgs x) (hUV hx)

/-- Equivalence between `IsPlebanskiSolOn (staticLift w) (staticArgs ⁻¹' V)` and
`IsStaticPlebanskiSolOn w V`. -/
theorem isPlebanskiSolOn_staticLift_iff {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) :
    IsPlebanskiSolOn (staticLift w) (staticArgs ⁻¹' V) ↔ IsStaticPlebanskiSolOn w V := by
  refine ⟨fun h u hu ↦ ?_, isPlebanskiSolOn_staticLift hV hw (Set.mapsTo_preimage _ _)⟩
  obtain ⟨x, rfl⟩ := staticArgs_surjective u
  simpa [plebanskiDet_staticLift hV hw hu] using h x hu

/-- The static symmetry recursion system on `V`:
$w_{\bar{y},y} \vartheta_s - w_{\bar{y},s} \vartheta_y = \tilde{\vartheta}_{\bar{y}}$ and
$w_{s,y} \vartheta_s - w_{s,s} \vartheta_y = \tilde{\vartheta}_s$. -/
def IsStaticSymRecursionOn (w ϑ ϑTilde : (Fin 3 → ℝ) → ℝ) (V : Set (Fin 3 → ℝ)) : Prop :=
  ∀ u ∈ V,
    pderiv 2 (pderiv 1 w) u * pderiv 0 ϑ u -
      pderiv 2 (pderiv 0 w) u * pderiv 1 ϑ u = pderiv 2 ϑTilde u ∧
    pderiv 0 (pderiv 1 w) u * pderiv 0 ϑ u -
      pderiv 0 (pderiv 0 w) u * pderiv 1 ϑ u = pderiv 0 ϑTilde u

/-- Definitional unfolding of `IsStaticSymRecursionOn`. -/
lemma isStaticSymRecursionOn_iff (w ϑ ϑTilde : (Fin 3 → ℝ) → ℝ) (V : Set (Fin 3 → ℝ)) :
    IsStaticSymRecursionOn w ϑ ϑTilde V ↔
      ∀ u ∈ V,
        pderiv 2 (pderiv 1 w) u * pderiv 0 ϑ u -
          pderiv 2 (pderiv 0 w) u * pderiv 1 ϑ u = pderiv 2 ϑTilde u ∧
        pderiv 0 (pderiv 1 w) u * pderiv 0 ϑ u -
          pderiv 0 (pderiv 0 w) u * pderiv 1 ϑ u = pderiv 0 ϑTilde u := Iff.rfl

/-- Equivalence between the 4D recursion system `IsSymRecursionI` on static lifts and the 3D
static symmetry recursion system `IsStaticSymRecursionOn`. -/
theorem isSymRecursionI_staticLift_iff {w ϑ ϑTilde : (Fin 3 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V)
    (hϑ : ContDiffOn ℝ 1 ϑ V) (hϑT : ContDiffOn ℝ 1 ϑTilde V)
    (hmaps : Set.MapsTo staticArgs U V) (hsurj : Set.SurjOn staticArgs U V) :
    IsSymRecursionI (staticLift w) (staticLift ϑ) (staticLift ϑTilde) U ↔
      IsStaticSymRecursionOn w ϑ ϑTilde V := by
  have pt_iff : ∀ x (hx : staticArgs x ∈ V),
      (pderivYBar (pderivY (staticLift w)) x * pderivZ (staticLift ϑ) x -
        pderivYBar (pderivZ (staticLift w)) x * pderivY (staticLift ϑ) x =
          pderivYBar (staticLift ϑTilde) x ∧
       pderivZBar (pderivY (staticLift w)) x * pderivZ (staticLift ϑ) x -
        pderivZBar (pderivZ (staticLift w)) x * pderivY (staticLift ϑ) x =
          pderivZBar (staticLift ϑTilde) x) ↔
      (pderiv 2 (pderiv 1 w) (staticArgs x) * pderiv 0 ϑ (staticArgs x) -
        pderiv 2 (pderiv 0 w) (staticArgs x) * pderiv 1 ϑ (staticArgs x) =
          pderiv 2 ϑTilde (staticArgs x) ∧
       pderiv 0 (pderiv 1 w) (staticArgs x) * pderiv 0 ϑ (staticArgs x) -
        pderiv 0 (pderiv 0 w) (staticArgs x) * pderiv 1 ϑ (staticArgs x) =
          pderiv 0 ϑTilde (staticArgs x)) := by
    intro x hx
    have dϑ := differentiableAt_of_contDiffOn_open hV le_rfl hϑ hx
    have dϑT := differentiableAt_of_contDiffOn_open hV le_rfl hϑT hx
    simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
    rw [pderiv_pderiv_staticLift_idx hV hw hx 2 0,
      pderiv_pderiv_staticLift_idx hV hw hx 2 1,
      pderiv_pderiv_staticLift_idx hV hw hx 3 0,
      pderiv_pderiv_staticLift_idx hV hw hx 3 1,
      pderiv_staticLift_idx dϑ 1, pderiv_staticLift_idx dϑ 0,
      pderiv_staticLift_idx dϑT 2, pderiv_staticLift_idx dϑT 3]
    rfl
  constructor
  · intro h u hu
    obtain ⟨x, hxU, rfl⟩ := hsurj hu
    exact (pt_iff x hu).mp (h x hxU)
  · intro h x hxU
    exact (pt_iff x (hmaps hxU)).mpr (h (staticArgs x) (hmaps hxU))

/-- Hodograph coordinates $(p, y, \bar{y}) = (w_s(s, y, \bar{y}), y, \bar{y})$. -/
noncomputable def hodographPt (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  coord3 (pderiv 0 w u) (u 1) (u 2)

/-- Definitional formula for `hodographPt`. -/
lemma hodographPt_def (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    hodographPt w u = coord3 (pderiv 0 w u) (u 1) (u 2) := rfl

@[simp] lemma hodographPt_zero (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    hodographPt w u 0 = pderiv 0 w u := rfl
@[simp] lemma hodographPt_one (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    hodographPt w u 1 = u 1 := rfl
@[simp] lemma hodographPt_two (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    hodographPt w u 2 = u 2 := rfl

private lemma pderiv_comp_hodographPt {w f : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {u : Fin 3 → ℝ} (hu : u ∈ V)
    (hf : DifferentiableAt ℝ f (hodographPt w u)) (i : Fin 3) :
    pderiv i (fun y ↦ f (hodographPt w y)) u =
      pderiv 0 f (hodographPt w u) * pderiv i (pderiv 0 w) u +
        (if i = 1 then pderiv 1 f (hodographPt w u) else 0) +
        (if i = 2 then pderiv 2 f (hodographPt w u) else 0) := by
  have hdw := differentiableAt_pderiv_of_contDiffOn_open hV hw hu 0
  have h1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) u :=
    differentiableAt_pi.mp differentiableAt_id 1
  have h2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) u :=
    differentiableAt_pi.mp differentiableAt_id 2
  have harg := differentiableAt_coord3 hdw h1 h2
  rw [pderiv_comp_three hf harg i]
  fin_cases i <;> simp [hodographPt_def, pderiv_proj]

/-- Hodograph Cauchy--Riemann system $\tilde{\Theta}_{\bar{y}} = \Theta_p$ and
$\tilde{\Theta}_p = -\Theta_y$ in coordinates $(p, y, \bar{y})$ on `W`. -/
def IsHodographCROn (Θ ΘTilde : (Fin 3 → ℝ) → ℝ) (W : Set (Fin 3 → ℝ)) : Prop :=
  ∀ q ∈ W, pderiv 2 ΘTilde q = pderiv 0 Θ q ∧ pderiv 0 ΘTilde q = -pderiv 1 Θ q

/-- Definitional unfolding of `IsHodographCROn`. -/
lemma isHodographCROn_iff (Θ ΘTilde : (Fin 3 → ℝ) → ℝ) (W : Set (Fin 3 → ℝ)) :
    IsHodographCROn Θ ΘTilde W ↔
      ∀ q ∈ W, pderiv 2 ΘTilde q = pderiv 0 Θ q ∧ pderiv 0 ΘTilde q = -pderiv 1 Θ q := Iff.rfl

/-- Three-dimensional Laplace-type equation $L_{p,p} + L_{y,\bar{y}} = 0$ on `W`. -/
def IsStaticLaplace3D (L : (Fin 3 → ℝ) → ℝ) (W : Set (Fin 3 → ℝ)) : Prop :=
  ∀ q ∈ W, pderiv 0 (pderiv 0 L) q + pderiv 1 (pderiv 2 L) q = 0

/-- Definitional unfolding of `IsStaticLaplace3D`. -/
lemma isStaticLaplace3D_iff (L : (Fin 3 → ℝ) → ℝ) (W : Set (Fin 3 → ℝ)) :
    IsStaticLaplace3D L W ↔
      ∀ q ∈ W, pderiv 0 (pderiv 0 L) q + pderiv 1 (pderiv 2 L) q = 0 := Iff.rfl

/-- In hodograph coordinates $q = (w_s, y, \bar{y})$, when `staticPlebanskiDet w u = 1` and
$w_{s,s}(u) \neq 0$, the static recursion system implies the hodograph Cauchy--Riemann
equations $\tilde{\Theta}_{\bar{y}} = \Theta_p$ and $\tilde{\Theta}_p = -\Theta_y$. -/
theorem hodographCR_at_of_isStaticSymRecursionOn {w ϑ ϑTilde Θ ΘTilde : (Fin 3 → ℝ) → ℝ}
    {V : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V)
    (hϑ : ∀ y ∈ V, ϑ y = Θ (hodographPt w y))
    (hϑT : ∀ y ∈ V, ϑTilde y = ΘTilde (hodographPt w y))
    (hrec : IsStaticSymRecursionOn w ϑ ϑTilde V)
    {u : Fin 3 → ℝ} (hu : u ∈ V)
    (hΘ : DifferentiableAt ℝ Θ (hodographPt w u))
    (hΘT : DifferentiableAt ℝ ΘTilde (hodographPt w u))
    (hdet : staticPlebanskiDet w u = 1) (hss : pderiv 0 (pderiv 0 w) u ≠ 0) :
    pderiv 2 ΘTilde (hodographPt w u) = pderiv 0 Θ (hodographPt w u) ∧
      pderiv 0 ΘTilde (hodographPt w u) = -pderiv 1 Θ (hodographPt w u) := by
  obtain ⟨r1, r2⟩ := hrec u hu
  rw [pderiv_congr_on hV hϑ hu 0, pderiv_congr_on hV hϑ hu 1,
    pderiv_congr_on hV hϑT hu 2] at r1
  rw [pderiv_congr_on hV hϑ hu 0, pderiv_congr_on hV hϑ hu 1,
    pderiv_congr_on hV hϑT hu 0] at r2
  rw [pderiv_comp_hodographPt hV hw hu hΘ 0, pderiv_comp_hodographPt hV hw hu hΘ 1,
    pderiv_comp_hodographPt hV hw hu hΘT 2] at r1
  rw [pderiv_comp_hodographPt hV hw hu hΘ 0, pderiv_comp_hodographPt hV hw hu hΘ 1,
    pderiv_comp_hodographPt hV hw hu hΘT 0] at r2
  simp only [Fin.reduceEq, ↓reduceIte, add_zero] at r1 r2
  rw [pderiv_comm_on hV hw hu 1 0] at r1 r2
  rw [pderiv_comm_on hV hw hu 2 0] at r1
  rw [staticPlebanskiDet_def, pderiv_comm_on hV hw hu 1 2,
    pderiv_comm_on hV hw hu 1 0] at hdet
  have hp : pderiv 0 ΘTilde (hodographPt w u) = -pderiv 1 Θ (hodographPt w u) := by
    apply mul_right_cancel₀ hss
    linear_combination -r2
  refine ⟨?_, hp⟩
  linear_combination -r1 + pderiv 0 Θ (hodographPt w u) * hdet - pderiv 0 (pderiv 2 w) u * hp

/-- Set-level derivation of `IsHodographCROn` on `W` from `IsStaticSymRecursionOn`. -/
theorem isHodographCROn_of_isStaticSymRecursionOn {w ϑ ϑTilde Θ ΘTilde : (Fin 3 → ℝ) → ℝ}
    {V W : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hW : IsOpen W) (hw : ContDiffOn ℝ 2 w V)
    (hΘ : ContDiffOn ℝ 1 Θ W) (hΘT : ContDiffOn ℝ 1 ΘTilde W)
    (hϑ : ∀ y ∈ V, ϑ y = Θ (hodographPt w y))
    (hϑT : ∀ y ∈ V, ϑTilde y = ΘTilde (hodographPt w y))
    (hrec : IsStaticSymRecursionOn w ϑ ϑTilde V) (hsol : IsStaticPlebanskiSolOn w V)
    (hcov : ∀ q ∈ W, ∃ u ∈ V, hodographPt w u = q ∧ pderiv 0 (pderiv 0 w) u ≠ 0) :
    IsHodographCROn Θ ΘTilde W := by
  intro q hq
  obtain ⟨u, hu, rfl, hss⟩ := hcov q hq
  exact hodographCR_at_of_isStaticSymRecursionOn hV hw hϑ hϑT hrec hu
    (differentiableAt_of_contDiffOn_open hW le_rfl hΘ hq)
    (differentiableAt_of_contDiffOn_open hW le_rfl hΘT hq) (hsol u hu) hss

/-- Any $C^2$ pair solving `IsHodographCROn` on an open set `W` satisfies the 3D Laplace-type
equation `IsStaticLaplace3D` individually. -/
theorem isStaticLaplace3D_of_isHodographCROn {Θ ΘTilde : (Fin 3 → ℝ) → ℝ}
    {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hΘ : ContDiffOn ℝ 2 Θ W) (hΘT : ContDiffOn ℝ 2 ΘTilde W)
    (hcr : IsHodographCROn Θ ΘTilde W) :
    IsStaticLaplace3D Θ W ∧ IsStaticLaplace3D ΘTilde W := by
  constructor
  · intro q hq
    have h1 := pderiv_congr_on hW (fun y hy ↦ (hcr y hy).1) hq 0
    have h2 := pderiv_congr_on hW (fun y hy ↦ (hcr y hy).2) hq 2
    rw [pderiv_neg] at h2
    rw [pderiv_comm_on hW hΘT hq 0 2] at h1
    rw [pderiv_comm_on hW hΘ hq 1 2]
    linear_combination h2 - h1
  · intro q hq
    have h1 := pderiv_congr_on hW (fun y hy ↦ (hcr y hy).1) hq 1
    have h2 := pderiv_congr_on hW (fun y hy ↦ (hcr y hy).2) hq 0
    rw [pderiv_neg] at h2
    rw [pderiv_comm_on hW hΘ hq 0 1] at h2
    linear_combination h2 + h1

/-- From `IsStaticSymRecursionOn` on `V` and a nondegenerate hodograph cover of `W`, both $\Theta$
and $\tilde{\Theta}$ solve the 3D Laplace-type equation on `W`. -/
theorem isStaticLaplace3D_of_isStaticSymRecursionOn {w ϑ ϑTilde Θ ΘTilde : (Fin 3 → ℝ) → ℝ}
    {V W : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hW : IsOpen W) (hw : ContDiffOn ℝ 2 w V)
    (hΘ : ContDiffOn ℝ 2 Θ W) (hΘT : ContDiffOn ℝ 2 ΘTilde W)
    (hϑ : ∀ y ∈ V, ϑ y = Θ (hodographPt w y))
    (hϑT : ∀ y ∈ V, ϑTilde y = ΘTilde (hodographPt w y))
    (hrec : IsStaticSymRecursionOn w ϑ ϑTilde V) (hsol : IsStaticPlebanskiSolOn w V)
    (hcov : ∀ q ∈ W, ∃ u ∈ V, hodographPt w u = q ∧ pderiv 0 (pderiv 0 w) u ≠ 0) :
    IsStaticLaplace3D Θ W ∧ IsStaticLaplace3D ΘTilde W :=
  isStaticLaplace3D_of_isHodographCROn hW hΘ hΘT
    (isHodographCROn_of_isStaticSymRecursionOn hV hW hw (hΘ.of_le (by norm_num))
      (hΘT.of_le (by norm_num)) hϑ hϑT hrec hsol hcov)

/-- Implicit static solution relation:
$w_{\bar{y}} = L_p(w_s, y, \bar{y})$ and $s = L_y(w_s, y, \bar{y})$, with `hodographPt w u ∈ W`. -/
def IsImplicitStaticSolOn (w L : (Fin 3 → ℝ) → ℝ) (V W : Set (Fin 3 → ℝ)) : Prop :=
  ∀ u ∈ V, hodographPt w u ∈ W ∧
    pderiv 2 w u = pderiv 0 L (hodographPt w u) ∧ u 0 = pderiv 1 L (hodographPt w u)

/-- Definitional unfolding of `IsImplicitStaticSolOn`. -/
lemma isImplicitStaticSolOn_iff (w L : (Fin 3 → ℝ) → ℝ) (V W : Set (Fin 3 → ℝ)) :
    IsImplicitStaticSolOn w L V W ↔
      ∀ u ∈ V, hodographPt w u ∈ W ∧
        pderiv 2 w u = pderiv 0 L (hodographPt w u) ∧ u 0 = pderiv 1 L (hodographPt w u) := Iff.rfl

private lemma implicitStatic_derivs {w L : (Fin 3 → ℝ) → ℝ} {V W : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hW : IsOpen W) (hw : ContDiffOn ℝ 2 w V) (hL : ContDiffOn ℝ 2 L W)
    (himp : IsImplicitStaticSolOn w L V W) {u : Fin 3 → ℝ} (hu : u ∈ V) :
    pderiv 0 (pderiv 1 L) (hodographPt w u) * pderiv 0 (pderiv 0 w) u = 1 ∧
    pderiv 0 (pderiv 1 L) (hodographPt w u) * pderiv 2 (pderiv 0 w) u +
      pderiv 2 (pderiv 1 L) (hodographPt w u) = 0 ∧
    pderiv 0 (pderiv 2 w) u =
      pderiv 0 (pderiv 0 L) (hodographPt w u) * pderiv 0 (pderiv 0 w) u ∧
    pderiv 1 (pderiv 2 w) u =
      pderiv 0 (pderiv 0 L) (hodographPt w u) * pderiv 1 (pderiv 0 w) u +
        pderiv 1 (pderiv 0 L) (hodographPt w u) := by
  have hq := (himp u hu).1
  have dL0 := differentiableAt_pderiv_of_contDiffOn_open hW hL hq 0
  have dL1 := differentiableAt_pderiv_of_contDiffOn_open hW hL hq 1
  have heq0 := pderiv_congr_on hV (fun y hy ↦ (himp y hy).2.1) hu 0
  have heq1 := pderiv_congr_on hV (fun y hy ↦ (himp y hy).2.1) hu 1
  have hs0 := pderiv_congr_on hV (fun y hy ↦ (himp y hy).2.2) hu 0
  have hs2 := pderiv_congr_on hV (fun y hy ↦ (himp y hy).2.2) hu 2
  rw [pderiv_comp_hodographPt hV hw hu dL0 0] at heq0
  rw [pderiv_comp_hodographPt hV hw hu dL0 1] at heq1
  rw [pderiv_comp_hodographPt hV hw hu dL1 0, pderiv_proj] at hs0
  rw [pderiv_comp_hodographPt hV hw hu dL1 2, pderiv_proj] at hs2
  simp only [Fin.reduceEq, ↓reduceIte, add_zero] at heq0 heq1 hs0 hs2
  exact ⟨hs0.symm, hs2.symm, heq0, heq1⟩

/-- Every $C^2$ solution of `IsImplicitStaticSolOn w L V W` (with $C^2$ generating function $L$)
automatically satisfies `IsStaticPlebanskiSolOn w V`. -/
theorem isStaticPlebanskiSolOn_of_isImplicitStaticSolOn {w L : (Fin 3 → ℝ) → ℝ}
    {V W : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hW : IsOpen W)
    (hw : ContDiffOn ℝ 2 w V) (hL : ContDiffOn ℝ 2 L W)
    (himp : IsImplicitStaticSolOn w L V W) : IsStaticPlebanskiSolOn w V := by
  intro u hu
  have hq := (himp u hu).1
  obtain ⟨h1, _, h3, h4⟩ := implicitStatic_derivs hV hW hw hL himp hu
  have hLcomm := pderiv_comm_on hW hL hq 1 0
  rw [staticPlebanskiDet_def, h3, h4]
  linear_combination h1 + pderiv 0 (pderiv 0 w) u * hLcomm

/-- Every $C^2$ solution of `IsImplicitStaticSolOn w L V W` lifts to a 4D Plebański solution. -/
theorem isPlebanskiSolOn_staticLift_of_isImplicitStaticSolOn {w L : (Fin 3 → ℝ) → ℝ}
    {V W : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hW : IsOpen W)
    (hw : ContDiffOn ℝ 2 w V) (hL : ContDiffOn ℝ 2 L W)
    (himp : IsImplicitStaticSolOn w L V W) :
    IsPlebanskiSolOn (staticLift w) (staticArgs ⁻¹' V) :=
  (isPlebanskiSolOn_staticLift_iff hV hw).mpr
    (isStaticPlebanskiSolOn_of_isImplicitStaticSolOn hV hW hw hL himp)

/-- Every $C^2$ solution of `IsImplicitStaticSolOn w L V W` forces $L$ to satisfy the 3D Laplace
equation `IsStaticLaplace3D L` at every point `hodographPt w u` (`u ∈ V`). -/
theorem isStaticLaplace3D_of_isImplicitStaticSolOn {w L : (Fin 3 → ℝ) → ℝ}
    {V W : Set (Fin 3 → ℝ)} (hV : IsOpen V) (hW : IsOpen W)
    (hw : ContDiffOn ℝ 2 w V) (hL : ContDiffOn ℝ 2 L W)
    (himp : IsImplicitStaticSolOn w L V W) :
    IsStaticLaplace3D L (hodographPt w '' V) := by
  rintro _ ⟨u, hu, rfl⟩
  have hq := (himp u hu).1
  obtain ⟨h1, h2, h3, _⟩ := implicitStatic_derivs hV hW hw hL himp hu
  have hwcomm := pderiv_comm_on hV hw hu 2 0
  have hLcomm := pderiv_comm_on hW hL hq 1 2
  linear_combination hLcomm + h2 -
    pderiv 0 (pderiv 1 L) (hodographPt w u) * (h3 + hwcomm) -
    pderiv 0 (pderiv 0 L) (hodographPt w u) * h1

/-- Local existence of the implicit hodograph coordinate function $p(s, y, \bar{y})$ solving
$L_y(p, y, \bar{y}) = s$ near $q_0$ when $L_{p,y}(q_0) \neq 0$, constructed via
`HasStrictFDerivAt.implicitFunctionOfProdDomain`. -/
theorem exists_implicitHodographCoord {L : (Fin 3 → ℝ) → ℝ} {W : Set (Fin 3 → ℝ)}
    (hW : IsOpen W) (hL : ContDiffOn ℝ 2 L W) {q₀ : Fin 3 → ℝ} (hq₀ : q₀ ∈ W)
    (hnondeg : pderiv 0 (pderiv 1 L) q₀ ≠ 0) :
    let u₀ : Fin 3 → ℝ := coord3 (pderiv 1 L q₀) (q₀ 1) (q₀ 2)
    ∃ p : (Fin 3 → ℝ) → ℝ,
      p u₀ = q₀ 0 ∧
      (∀ᶠ u in 𝓝 u₀,
        coord3 (p u) (u 1) (u 2) ∈ W ∧ pderiv 1 L (coord3 (p u) (u 1) (u 2)) = u 0) ∧
      DifferentiableAt ℝ p u₀ ∧
      pderiv 0 p u₀ = (pderiv 0 (pderiv 1 L) q₀)⁻¹ := by
  intro u₀
  let fstL := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ
  let sndL := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ
  let proj0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).comp fstL
  let proj1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).comp fstL
  let proj2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp fstL
  let argMapL : ((Fin 3 → ℝ) × ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ match i with | 0 => sndL | 1 => proj1 | 2 => proj2
  have harg_eq : ∀ z : (Fin 3 → ℝ) × ℝ, argMapL z = coord3 z.2 (z.1 1) (z.1 2) := by
    intro z; ext i; fin_cases i <;> rfl
  have harg_q₀ : argMapL (u₀, q₀ 0) = q₀ := by
    rw [harg_eq]
    exact coord3_eta q₀
  have hL1 : ContDiffOn ℝ 1 (pderiv 1 L) W := by
    have hL' : ContDiffOn ℝ ((1 : ℕ) + 1) L W := by
      convert hL using 2
      norm_num
    exact contDiffOn_pderiv_of_open hW hL' 1
  have hstrict1 : HasStrictFDerivAt (pderiv 1 L) (fderiv ℝ (pderiv 1 L) q₀) q₀ :=
    (hL1.contDiffAt (hW.mem_nhds hq₀)).hasStrictFDerivAt_fderiv one_ne_zero
  have hstrict1' :
      HasStrictFDerivAt (pderiv 1 L) (fderiv ℝ (pderiv 1 L) q₀) (argMapL (u₀, q₀ 0)) := by
    rw [harg_q₀]
    exact hstrict1
  have hstrict_comp :
      HasStrictFDerivAt (fun z : (Fin 3 → ℝ) × ℝ ↦ pderiv 1 L (argMapL z))
        ((fderiv ℝ (pderiv 1 L) q₀).comp argMapL) (u₀, q₀ 0) :=
    hstrict1'.comp (u₀, q₀ 0) argMapL.hasStrictFDerivAt
  let G : (Fin 3 → ℝ) × ℝ → ℝ := fun z ↦ pderiv 1 L (argMapL z) - proj0 z
  let G' : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ := (fderiv ℝ (pderiv 1 L) q₀).comp argMapL - proj0
  have hG : HasStrictFDerivAt G G' (u₀, q₀ 0) := hstrict_comp.sub proj0.hasStrictFDerivAt
  let c : ℝ := pderiv 0 (pderiv 1 L) q₀
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ c * t
      invFun := fun t ↦ c⁻¹ * t
      left_inv := fun t ↦ by simp [c, hnondeg]
      right_inv := fun t ↦ by simp [c, hnondeg]
      map_add' := fun a b ↦ mul_add c a b
      map_smul' := fun r a ↦ by simp [mul_left_comm]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hG'inr : (e : ℝ →L[ℝ] ℝ) = G' ∘L ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ := by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    have harg0 : argMapL (0, t) = t • Pi.single 0 (1 : ℝ) := by
      ext i; fin_cases i <;> simp [argMapL, sndL, proj1, proj2, fstL]
    have hproj0 : proj0 (0, t) = 0 := rfl
    simp [G', harg0, hproj0, e, c, pderiv_apply, mul_comm]
  have hinv : (G' ∘L ContinuousLinearMap.inr ℝ (Fin 3 → ℝ) ℝ).IsInvertible := ⟨e, hG'inr⟩
  let p : (Fin 3 → ℝ) → ℝ := hG.implicitFunctionOfProdDomain hinv
  have hp_eq : p u₀ = q₀ 0 :=
    (hG.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hG0 : G (u₀, q₀ 0) = 0 := by
    simp [G, harg_q₀, proj0, fstL, u₀]
  have hp_sol : ∀ᶠ u in 𝓝 u₀, pderiv 1 L (coord3 (p u) (u 1) (u 2)) = u 0 := by
    filter_upwards [hG.eventually_apply_implicitFunctionOfProdDomain hinv] with u hu
    change pderiv 1 L (argMapL (u, p u)) - proj0 (u, p u) = G (u₀, q₀ 0) at hu
    rw [hG0, harg_eq] at hu
    exact sub_eq_zero.mp hu
  have hp_tend : Filter.Tendsto (fun u ↦ coord3 (p u) (u 1) (u 2)) (𝓝 u₀) (𝓝 q₀) := by
    have hlim : Filter.Tendsto (fun u ↦ argMapL (u, p u)) (𝓝 u₀) (𝓝 (argMapL (u₀, q₀ 0))) :=
      argMapL.continuous.continuousAt.tendsto.comp
        (Filter.tendsto_id.prodMk_nhds (hG.tendsto_implicitFunctionOfProdDomain hinv))
    rw [harg_q₀] at hlim
    simpa only [harg_eq] using hlim
  have hp_mem : ∀ᶠ u in 𝓝 u₀, coord3 (p u) (u 1) (u 2) ∈ W := hp_tend (hW.mem_nhds hq₀)
  have hp_diff : DifferentiableAt ℝ p u₀ :=
    (hG.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt
  have hp_deriv : pderiv 0 p u₀ = (pderiv 0 (pderiv 1 L) q₀)⁻¹ := by
    have h1 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 1) u₀ :=
      differentiableAt_pi.mp differentiableAt_id 1
    have h2 : DifferentiableAt ℝ (fun u : Fin 3 → ℝ ↦ u 2) u₀ :=
      differentiableAt_pi.mp differentiableAt_id 2
    have hcomp : pderiv 0 (fun u ↦ pderiv 1 L (coord3 (p u) (u 1) (u 2))) u₀ =
        pderiv 0 (fun u : Fin 3 → ℝ ↦ u 0) u₀ :=
      pderiv_congr_of_eventuallyEq hp_sol 0
    have hcoord_q₀ : coord3 (p u₀) (u₀ 1) (u₀ 2) = q₀ := by
      simp [hp_eq, u₀, coord3_eta]
    rw [pderiv_comp_three (by rw [hcoord_q₀]; exact hstrict1.hasFDerivAt.differentiableAt)
      (differentiableAt_coord3 hp_diff h1 h2) 0, hcoord_q₀] at hcomp
    simp only [coord3_zero, coord3_one, coord3_two, pderiv_proj, Fin.reduceEq, ↓reduceIte,
      mul_zero, add_zero] at hcomp
    exact eq_inv_of_mul_eq_one_right hcomp
  exact ⟨p, hp_eq, hp_mem.and hp_sol, hp_diff, hp_deriv⟩

/-- Poisson-bracket form $(w_{\bar{y}})_y (w_s)_s - (w_s)_y (w_{\bar{y}})_s$ of the 3D static
Plebański determinant. -/
theorem staticPlebanskiDet_eq_poissonBracket (w : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    pderiv 1 (pderiv 2 w) u * pderiv 0 (pderiv 0 w) u -
      pderiv 1 (pderiv 0 w) u * pderiv 0 (pderiv 2 w) u = staticPlebanskiDet w u :=
  (staticPlebanskiDet_def w u).symm

/-- Schwarz-commuted form $w_{\bar{y}, y} w_{s, s} - w_{y, s} w_{s, \bar{y}}$ of the 3D static
Plebański determinant for a $C^2$ function on an open set `V`. -/
theorem staticPlebanskiDet_eq_schwarz {w : (Fin 3 → ℝ) → ℝ} {V : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hw : ContDiffOn ℝ 2 w V) {u : Fin 3 → ℝ} (hu : u ∈ V) :
    pderiv 1 (pderiv 2 w) u * pderiv 0 (pderiv 0 w) u -
      pderiv 0 (pderiv 1 w) u * pderiv 2 (pderiv 0 w) u = staticPlebanskiDet w u := by
  rw [staticPlebanskiDet_def, pderiv_comm_on hV hw hu 1 0, pderiv_comm_on hV hw hu 0 2]

private lemma pderiv_comp_coord3_first {p f : (Fin 3 → ℝ) → ℝ} {u : Fin 3 → ℝ}
    (hp : DifferentiableAt ℝ p u) (hf : DifferentiableAt ℝ f (coord3 (p u) (u 1) (u 2)))
    (i : Fin 3) :
    pderiv i (fun y ↦ f (coord3 (p y) (y 1) (y 2))) u =
      pderiv 0 f (coord3 (p u) (u 1) (u 2)) * pderiv i p u +
        (if i = 1 then pderiv 1 f (coord3 (p u) (u 1) (u 2)) else 0) +
        (if i = 2 then pderiv 2 f (coord3 (p u) (u 1) (u 2)) else 0) := by
  have h1 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 1) u :=
    differentiableAt_pi.mp differentiableAt_id 1
  have h2 : DifferentiableAt ℝ (fun y : Fin 3 → ℝ ↦ y 2) u :=
    differentiableAt_pi.mp differentiableAt_id 2
  rw [pderiv_comp_three hf (differentiableAt_coord3 hp h1 h2) i]
  fin_cases i <;> simp [pderiv_proj]

/-- Converse compatibility identities for the implicit static ansatz $q = L_p(p, y, \bar{y})$,
$s = L_y(p, y, \bar{y})$: differentiating $L_y(p, y, \bar{y}) = s$ yields
$L_{p,y} p_s = 1$, the unit Poisson bracket $q_y p_s - p_y q_s = 1$, and the cross-derivative
identity $q_s - p_{\bar{y}} = (L_{p,p} + L_{y,\bar{y}}) p_s$. -/
theorem implicitStatic_converse_compatibility {L p : (Fin 3 → ℝ) → ℝ} {V W : Set (Fin 3 → ℝ)}
    (hV : IsOpen V) (hW : IsOpen W) (hp : ContDiffOn ℝ 2 p V) (hL : ContDiffOn ℝ 2 L W)
    (hVW : ∀ u ∈ V, coord3 (p u) (u 1) (u 2) ∈ W)
    (himp : ∀ u ∈ V, pderiv 1 L (coord3 (p u) (u 1) (u 2)) = u 0)
    {u : Fin 3 → ℝ} (hu : u ∈ V) :
    let q : (Fin 3 → ℝ) → ℝ := fun y ↦ pderiv 0 L (coord3 (p y) (y 1) (y 2))
    pderiv 0 (pderiv 1 L) (coord3 (p u) (u 1) (u 2)) * pderiv 0 p u = 1 ∧
      pderiv 1 q u * pderiv 0 p u - pderiv 1 p u * pderiv 0 q u = 1 ∧
      (pderiv 0 q u - pderiv 2 p u =
        (pderiv 0 (pderiv 0 L) (coord3 (p u) (u 1) (u 2)) +
          pderiv 1 (pderiv 2 L) (coord3 (p u) (u 1) (u 2))) * pderiv 0 p u) := by
  intro q
  have hpt : coord3 (p u) (u 1) (u 2) ∈ W := hVW u hu
  have dpu : DifferentiableAt ℝ p u := differentiableAt_of_contDiffOn_two hV hp hu
  have dL0 : DifferentiableAt ℝ (pderiv 0 L) (coord3 (p u) (u 1) (u 2)) :=
    differentiableAt_pderiv_of_contDiffOn_open hW hL hpt 0
  have dL1 : DifferentiableAt ℝ (pderiv 1 L) (coord3 (p u) (u 1) (u 2)) :=
    differentiableAt_pderiv_of_contDiffOn_open hW hL hpt 1
  have hs0 := pderiv_congr_on hV himp hu 0
  have hs2 := pderiv_congr_on hV himp hu 2
  rw [pderiv_comp_coord3_first dpu dL1 0, pderiv_proj] at hs0
  rw [pderiv_comp_coord3_first dpu dL1 2, pderiv_proj] at hs2
  simp only [Fin.reduceEq, ↓reduceIte, add_zero] at hs0 hs2
  have hq0 : pderiv 0 q u = pderiv 0 (pderiv 0 L) (coord3 (p u) (u 1) (u 2)) * pderiv 0 p u := by
    dsimp only [q]
    rw [pderiv_comp_coord3_first dpu dL0 0]
    simp
  have hq1 : pderiv 1 q u =
      pderiv 0 (pderiv 0 L) (coord3 (p u) (u 1) (u 2)) * pderiv 1 p u +
        pderiv 1 (pderiv 0 L) (coord3 (p u) (u 1) (u 2)) := by
    dsimp only [q]
    rw [pderiv_comp_coord3_first dpu dL0 1]
    simp
  have hL10 : pderiv 1 (pderiv 0 L) (coord3 (p u) (u 1) (u 2)) =
      pderiv 0 (pderiv 1 L) (coord3 (p u) (u 1) (u 2)) :=
    pderiv_comm_on hW hL hpt 1 0
  have hL21 : pderiv 2 (pderiv 1 L) (coord3 (p u) (u 1) (u 2)) =
      pderiv 1 (pderiv 2 L) (coord3 (p u) (u 1) (u 2)) :=
    pderiv_comm_on hW hL hpt 2 1
  refine ⟨hs0, ?_, ?_⟩
  · linear_combination hs0 + pderiv 0 p u * hL10 + pderiv 0 p u * hq1 - pderiv 1 p u * hq0
  · linear_combination hq0 + pderiv 2 p u * hs0 - pderiv 0 p u * hs2 + pderiv 0 p u * hL21

end Papers.arxiv_0903_4440
