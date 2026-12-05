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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_0903_4440.Calculus

/-!
# Plebański First Heavenly Equation, Linearized Symmetry System, and Recursion Operators

Formalizes Sections 1--3 (general theory) of `arXiv:0903.4440v1`:
1. The Plebański first heavenly equation $v_{y,\bar{y}} v_{z,\bar{z}} -
   v_{y,\bar{z}} v_{z,\bar{y}} = 1$ (`plebanskiDet`, `IsPlebanskiSolOn`) and its $2 \times 2$
   complex-Hessian determinant formulation (`plebanskiHessian`, `plebanskiDet_eq_det_hessian`).
2. The two equivalent divergence forms (`divFormI`, `divFormII`), their partial resolutions via
   a symmetry potential $\theta$ (`IsStreamSystemI`, `IsStreamSystemII`), and the resolved
   first-order linear systems (`IsFirstOrderSystemI`, `IsFirstOrderSystemII`).
3. Compatibility of the first-order systems yielding the linearized Plebański symmetry equation
   (`plebanskiSymOp`, `IsPlebanskiSymmetryOn`).
4. The Bäcklund-type recursion systems (`IsSymRecursionI`, `IsSymRecursionII`) generating new
   solutions $\tilde{\theta}$ of the symmetry equation from a known solution $\theta$, and the
   four coordinate-derivative seed solutions $v_y, v_z, v_{\bar{y}}, v_{\bar{z}}$.

## Main declarations

* `Papers.«arxiv-0903.4440».plebanskiDet`, `Papers.«arxiv-0903.4440».IsPlebanskiSolOn`:
  the Plebański Monge--Ampère determinant and solution predicate.
* `Papers.«arxiv-0903.4440».divFormI_eq_two_plebanskiDet`,
  `Papers.«arxiv-0903.4440».divFormII_eq_two_plebanskiDet`: equivalence with the divergence forms.
* `Papers.«arxiv-0903.4440».isStreamSystemI_iff_isFirstOrderSystemI`,
  `Papers.«arxiv-0903.4440».isStreamSystemII_iff_isFirstOrderSystemII`: algebraic inversion of the
  stream-potential systems when $\det = 1$.
* `Papers.«arxiv-0903.4440».isPlebanskiSymmetryOn_of_isFirstOrderSystemI`,
  `Papers.«arxiv-0903.4440».isPlebanskiSymmetryOn_of_isFirstOrderSystemII`: derivation of the
  linearized symmetry equation from mixed-partial equality.
* `Papers.«arxiv-0903.4440».isPlebanskiSymmetryOn_tilde_of_isSymRecursionI`,
  `Papers.«arxiv-0903.4440».isPlebanskiSymmetryOn_tilde_of_isSymRecursionII`: symmetry preservation
  under the recursion operators.
* `Papers.«arxiv-0903.4440».isPlebanskiSymmetryOn_pderivY`, `isPlebanskiSymmetryOn_pderivZ`,
  `isPlebanskiSymmetryOn_pderivYBar`, `isPlebanskiSymmetryOn_pderivZBar`: coordinate-derivative
  seed solutions of the symmetry equation.

## Source correspondence

Corresponds to `main.tex` (lines 21--102):
- Section 1, Eqs. (1) and (2): `plebanskiHessian`, `plebanskiDet`,
  `IsPlebanskiSolOn`.
- Section 2, Eqs. (3) and (4): `divFormI`, `divFormII`.
- Section 2, Eqs. (5) and (6): `IsFirstOrderSystemI`,
  `IsFirstOrderSystemII`.
- Section 2, Eq. (7): `plebanskiSymOp`, `IsPlebanskiSymmetryOn`.
- Section 3, Eqs. (8) and (9): `IsSymRecursionI`, `IsSymRecursionII`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Plebański first heavenly equation (Section 1) -/

/-- The $2 \times 2$ mixed-partial Hessian matrix
$\begin{pmatrix} v_{y,\bar{y}} & v_{y,\bar{z}} \\ v_{z,\bar{y}} & v_{z,\bar{z}} \end{pmatrix}$
entering the $n = 2$ complex Monge--Ampère equation. -/
noncomputable def plebanskiHessian (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i.val, j.val with
    | 0, 0 => pderivY (pderivYBar v) x
    | 0, 1 => pderivY (pderivZBar v) x
    | 1, 0 => pderivZ (pderivYBar v) x
    | _, _ => pderivZ (pderivZBar v) x

/-- Definitional entry formula for `plebanskiHessian`. -/
lemma plebanskiHessian_apply (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) (i j : Fin 2) :
    plebanskiHessian v x i j =
      match i.val, j.val with
      | 0, 0 => pderivY (pderivYBar v) x
      | 0, 1 => pderivY (pderivZBar v) x
      | 1, 0 => pderivZ (pderivYBar v) x
      | _, _ => pderivZ (pderivZBar v) x := rfl

/-- The Plebański Monge--Ampère determinant
$v_{y,\bar{y}} v_{z,\bar{z}} - v_{y,\bar{z}} v_{z,\bar{y}}$. -/
noncomputable def plebanskiDet (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pderivY (pderivYBar v) x * pderivZ (pderivZBar v) x -
    pderivY (pderivZBar v) x * pderivZ (pderivYBar v) x

/-- Definitional formula for `plebanskiDet`. -/
lemma plebanskiDet_def (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    plebanskiDet v x =
      pderivY (pderivYBar v) x * pderivZ (pderivZBar v) x -
        pderivY (pderivZBar v) x * pderivZ (pderivYBar v) x := rfl

/-- Function-level definitional formula for `plebanskiDet`. -/
lemma plebanskiDet_eq (v : (Fin 4 → ℝ) → ℝ) :
    plebanskiDet v = fun x ↦
      pderivY (pderivYBar v) x * pderivZ (pderivZBar v) x -
        pderivY (pderivZBar v) x * pderivZ (pderivYBar v) x := rfl

/-- The determinant of `plebanskiHessian v x` equals `plebanskiDet v x`. -/
lemma plebanskiDet_eq_det_hessian (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    (plebanskiHessian v x).det = plebanskiDet v x := by
  rw [Matrix.det_fin_two, plebanskiDet_def]
  rfl

/-- `v` satisfies the Plebański first heavenly equation on an open domain `U` if
$v_{y,\bar{y}} v_{z,\bar{z}} - v_{y,\bar{z}} v_{z,\bar{y}} = 1$ at every point of `U`. -/
def IsPlebanskiSolOn (v : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U, plebanskiDet v x = 1

/-- Definitional unfolding of `IsPlebanskiSolOn`. -/
lemma isPlebanskiSolOn_iff (v : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsPlebanskiSolOn v U ↔ ∀ x ∈ U, plebanskiDet v x = 1 := Iff.rfl

/-- For a $C^2$ function on an open set, `plebanskiDet` is invariant under reversing the
mixed-partial order (`∂_{\bar{y}} ∂_y v` vs `∂_y ∂_{\bar{y}} v`). -/
lemma plebanskiDet_eq_comm {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiDet v x =
      pderivYBar (pderivY v) x * pderivZBar (pderivZ v) x -
        pderivZBar (pderivY v) x * pderivYBar (pderivZ v) x := by
  simp only [plebanskiDet_def, pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv hx 0 2, pderiv_comm_on hU hv hx 1 3,
    pderiv_comm_on hU hv hx 0 3, pderiv_comm_on hU hv hx 1 2]

/-! ### Divergence forms and first-order stream systems (Section 2) -/

/-- First divergence form $(v_{\bar{y}} v_{z,\bar{z}} - v_{\bar{z}} v_{z,\bar{y}})_y +
(v_{y,\bar{y}} v_{\bar{z}} - v_{y,\bar{z}} v_{\bar{y}})_z$. -/
noncomputable def divFormI (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pderivY (fun u ↦ pderivYBar v u * pderivZ (pderivZBar v) u -
    pderivZBar v u * pderivZ (pderivYBar v) u) x +
  pderivZ (fun u ↦ pderivY (pderivYBar v) u * pderivZBar v u -
    pderivY (pderivZBar v) u * pderivYBar v u) x

/-- Definitional formula for `divFormI`. -/
lemma divFormI_def (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    divFormI v x =
      pderivY (fun u ↦ pderivYBar v u * pderivZ (pderivZBar v) u -
        pderivZBar v u * pderivZ (pderivYBar v) u) x +
      pderivZ (fun u ↦ pderivY (pderivYBar v) u * pderivZBar v u -
        pderivY (pderivZBar v) u * pderivYBar v u) x := rfl

/-- Second divergence form $(v_y v_{z,\bar{z}} - v_z v_{\bar{z},y})_{\bar{y}} +
(v_{y,\bar{y}} v_z - v_{\bar{y},z} v_y)_{\bar{z}}$. -/
noncomputable def divFormII (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pderivYBar (fun u ↦ pderivY v u * pderivZ (pderivZBar v) u -
    pderivZ v u * pderivY (pderivZBar v) u) x +
  pderivZBar (fun u ↦ pderivY (pderivYBar v) u * pderivZ v u -
    pderivZ (pderivYBar v) u * pderivY v u) x

/-- Definitional formula for `divFormII`. -/
lemma divFormII_def (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    divFormII v x =
      pderivYBar (fun u ↦ pderivY v u * pderivZ (pderivZBar v) u -
        pderivZ v u * pderivY (pderivZBar v) u) x +
      pderivZBar (fun u ↦ pderivY (pderivYBar v) u * pderivZ v u -
        pderivZ (pderivYBar v) u * pderivY v u) x := rfl

/-- Helper expanding `pderiv i (fun u ↦ a u * b u - c u * d u) x`. -/
private lemma pderiv_det2_pair {n : ℕ} {a b c d : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) (i : Fin n) :
    pderiv i (fun u ↦ a u * b u - c u * d u) x =
      a x * pderiv i b x + pderiv i a x * b x -
        (c x * pderiv i d x + pderiv i c x * d x) := by
  rw [pderiv_sub (ha.fun_mul hb) (hc.fun_mul hd) i, pderiv_mul ha hb i, pderiv_mul hc hd i]

/-- Helper permuting third mixed partials `∂_i ∂_j ∂_k f = ∂_l ∂_j ∂_m f` when `{i,k} = {l,m}`. -/
private lemma pderiv_comm_three_outer_on {n : ℕ} {f : (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) {x : Fin n → ℝ} (hx : x ∈ U) (i j k : Fin n) :
    pderiv i (pderiv j (pderiv k f)) x = pderiv k (pderiv j (pderiv i f)) x := by
  rw [pderiv_comm_three_right_on hU hf hx i j k,
    pderiv_comm_three_left_on hU hf hx i k j,
    pderiv_comm_three_right_on hU hf hx k i j]

/-- For a $C^3$ function `v` on an open set `U`, `divFormI v x = 2 * plebanskiDet v x`. -/
theorem divFormI_eq_two_plebanskiDet {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    divFormI v x = 2 * plebanskiDet v x := by
  have hd1 := differentiableAt_pderiv_of_contDiffOn_three hU hv hx
  have hd2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  rw [divFormI_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_det2_pair (hd1 2) (hd2 1 3) (hd1 3) (hd2 1 2) 0,
    pderiv_det2_pair (hd2 0 2) (hd1 3) (hd2 0 3) (hd1 2) 1,
    pderiv_comm_three_left_on hU hv hx 0 1 3,
    pderiv_comm_three_left_on hU hv hx 0 1 2,
    plebanskiDet_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  ring

/-- For a $C^3$ function `v` on an open set `U`, `divFormII v x = 2 * plebanskiDet v x`. -/
theorem divFormII_eq_two_plebanskiDet {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    divFormII v x = 2 * plebanskiDet v x := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hd1 := differentiableAt_pderiv_of_contDiffOn_three hU hv hx
  have hd2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  rw [divFormII_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_det2_pair (hd1 0) (hd2 1 3) (hd1 1) (hd2 0 3) 2,
    pderiv_det2_pair (hd2 0 2) (hd1 1) (hd2 1 2) (hd1 0) 3,
    pderiv_comm_three_outer_on hU hv hx 2 1 3,
    pderiv_comm_three_outer_on hU hv hx 2 0 3,
    pderiv_comm_on hU hv2 hx 2 0, pderiv_comm_on hU hv2 hx 2 1,
    pderiv_comm_on hU hv2 hx 3 1, pderiv_comm_on hU hv2 hx 3 0,
    plebanskiDet_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  ring

/-- Unbarred stream-potential system partially resolving the first divergence form:
$v_{\bar{y}} v_{z,\bar{z}} - v_{\bar{z}} v_{z,\bar{y}} = \theta_z + y$ and
$v_{y,\bar{y}} v_{\bar{z}} - v_{y,\bar{z}} v_{\bar{y}} = -\theta_y + z$. -/
def IsStreamSystemI (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivYBar v x * pderivZ (pderivZBar v) x -
      pderivZBar v x * pderivZ (pderivYBar v) x = pderivZ θ x + x 0 ∧
    pderivY (pderivYBar v) x * pderivZBar v x -
      pderivY (pderivZBar v) x * pderivYBar v x = -pderivY θ x + x 1

/-- Definitional unfolding of `IsStreamSystemI`. -/
lemma isStreamSystemI_iff (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsStreamSystemI v θ U ↔
      ∀ x ∈ U,
        pderivYBar v x * pderivZ (pderivZBar v) x -
          pderivZBar v x * pderivZ (pderivYBar v) x = pderivZ θ x + x 0 ∧
        pderivY (pderivYBar v) x * pderivZBar v x -
          pderivY (pderivZBar v) x * pderivYBar v x = -pderivY θ x + x 1 := Iff.rfl

/-- Barred stream-potential system partially resolving the second divergence form:
$v_y v_{z,\bar{z}} - v_z v_{\bar{z},y} = \theta_{\bar{z}} + \bar{y}$ and
$v_{y,\bar{y}} v_z - v_{\bar{y},z} v_y = -\theta_{\bar{y}} + \bar{z}$. -/
def IsStreamSystemII (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivY v x * pderivZ (pderivZBar v) x -
      pderivZ v x * pderivY (pderivZBar v) x = pderivZBar θ x + x 2 ∧
    pderivY (pderivYBar v) x * pderivZ v x -
      pderivZ (pderivYBar v) x * pderivY v x = -pderivYBar θ x + x 3

/-- Definitional unfolding of `IsStreamSystemII`. -/
lemma isStreamSystemII_iff (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsStreamSystemII v θ U ↔
      ∀ x ∈ U,
        pderivY v x * pderivZ (pderivZBar v) x -
          pderivZ v x * pderivY (pderivZBar v) x = pderivZBar θ x + x 2 ∧
        pderivY (pderivYBar v) x * pderivZ v x -
          pderivZ (pderivYBar v) x * pderivY v x = -pderivYBar θ x + x 3 := Iff.rfl

/-- Resolved first-order linear system for $(v_{\bar{y}}, v_{\bar{z}})$:
$v_{\bar{y}} = v_{y,\bar{y}} \theta_z - v_{z,\bar{y}} \theta_y + z v_{z,\bar{y}} +
y v_{y,\bar{y}}$ and
$v_{\bar{z}} = v_{y,\bar{z}} \theta_z - v_{z,\bar{z}} \theta_y + z v_{z,\bar{z}} +
y v_{y,\bar{z}}$. -/
def IsFirstOrderSystemI (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivYBar v x = pderivY (pderivYBar v) x * pderivZ θ x -
      pderivZ (pderivYBar v) x * pderivY θ x +
      x 1 * pderivZ (pderivYBar v) x + x 0 * pderivY (pderivYBar v) x ∧
    pderivZBar v x = pderivY (pderivZBar v) x * pderivZ θ x -
      pderivZ (pderivZBar v) x * pderivY θ x +
      x 1 * pderivZ (pderivZBar v) x + x 0 * pderivY (pderivZBar v) x

/-- Definitional unfolding of `IsFirstOrderSystemI`. -/
lemma isFirstOrderSystemI_iff (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsFirstOrderSystemI v θ U ↔
      ∀ x ∈ U,
        pderivYBar v x = pderivY (pderivYBar v) x * pderivZ θ x -
          pderivZ (pderivYBar v) x * pderivY θ x +
          x 1 * pderivZ (pderivYBar v) x + x 0 * pderivY (pderivYBar v) x ∧
        pderivZBar v x = pderivY (pderivZBar v) x * pderivZ θ x -
          pderivZ (pderivZBar v) x * pderivY θ x +
          x 1 * pderivZ (pderivZBar v) x + x 0 * pderivY (pderivZBar v) x := Iff.rfl

/-- Resolved first-order linear system for $(v_y, v_z)$:
$v_y = v_{y,\bar{y}} \theta_{\bar{z}} - v_{y,\bar{z}} \theta_{\bar{y}} +
\bar{z} v_{y,\bar{z}} + \bar{y} v_{y,\bar{y}}$ and
$v_z = v_{z,\bar{y}} \theta_{\bar{z}} - v_{z,\bar{z}} \theta_{\bar{y}} +
\bar{z} v_{z,\bar{z}} + \bar{y} v_{z,\bar{y}}$. -/
def IsFirstOrderSystemII (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivY v x = pderivY (pderivYBar v) x * pderivZBar θ x -
      pderivY (pderivZBar v) x * pderivYBar θ x +
      x 3 * pderivY (pderivZBar v) x + x 2 * pderivY (pderivYBar v) x ∧
    pderivZ v x = pderivZ (pderivYBar v) x * pderivZBar θ x -
      pderivZ (pderivZBar v) x * pderivYBar θ x +
      x 3 * pderivZ (pderivZBar v) x + x 2 * pderivZ (pderivYBar v) x

/-- Definitional unfolding of `IsFirstOrderSystemII`. -/
lemma isFirstOrderSystemII_iff (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsFirstOrderSystemII v θ U ↔
      ∀ x ∈ U,
        pderivY v x = pderivY (pderivYBar v) x * pderivZBar θ x -
          pderivY (pderivZBar v) x * pderivYBar θ x +
          x 3 * pderivY (pderivZBar v) x + x 2 * pderivY (pderivYBar v) x ∧
        pderivZ v x = pderivZ (pderivYBar v) x * pderivZBar θ x -
          pderivZ (pderivZBar v) x * pderivYBar θ x +
          x 3 * pderivZ (pderivZBar v) x + x 2 * pderivZ (pderivYBar v) x := Iff.rfl

/-- Any $C^3$ solution of `IsStreamSystemI` with $C^2$ stream function $\theta$ solves the
Plebański equation `IsPlebanskiSolOn v U`. -/
theorem isPlebanskiSolOn_of_isStreamSystemI {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hs : IsStreamSystemI v θ U) : IsPlebanskiSolOn v U := by
  intro x hx
  have hdθ := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  have h1 : pderivY (fun u ↦ pderivYBar v u * pderivZ (pderivZBar v) u -
      pderivZBar v u * pderivZ (pderivYBar v) u) x = pderivY (fun u ↦ pderivZ θ u + u 0) x :=
    pderiv_congr_on hU (fun u hu ↦ (hs u hu).1) hx 0
  have h2 : pderivZ (fun u ↦ pderivY (pderivYBar v) u * pderivZBar v u -
      pderivY (pderivZBar v) u * pderivYBar v u) x = pderivZ (fun u ↦ -pderivY θ u + u 1) x :=
    pderiv_congr_on hU (fun u hu ↦ (hs u hu).2) hx 1
  have hp0 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 0) x :=
    differentiableAt_pi.mp differentiableAt_id 0
  have hp1 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 1) x :=
    differentiableAt_pi.mp differentiableAt_id 1
  have hdiv : divFormI v x = 2 := by
    rw [divFormI_def, h1, h2]
    simp only [pderivY_eq, pderivZ_eq]
    rw [pderiv_add (hdθ 1) hp0 0,
      pderiv_add (DifferentiableAt.fun_neg (hdθ 0)) hp1 1,
      pderiv_neg, pderiv_proj, pderiv_proj]
    simp only [↓reduceIte, pderiv_comm_on hU hθ hx 0 1]
    ring
  linarith [divFormI_eq_two_plebanskiDet hU hv hx]

/-- Any $C^3$ solution of `IsStreamSystemII` with $C^2$ stream function $\theta$ solves the
Plebański equation `IsPlebanskiSolOn v U`. -/
theorem isPlebanskiSolOn_of_isStreamSystemII {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hs : IsStreamSystemII v θ U) : IsPlebanskiSolOn v U := by
  intro x hx
  have hdθ := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  have h1 : pderivYBar (fun u ↦ pderivY v u * pderivZ (pderivZBar v) u -
      pderivZ v u * pderivY (pderivZBar v) u) x = pderivYBar (fun u ↦ pderivZBar θ u + u 2) x :=
    pderiv_congr_on hU (fun u hu ↦ (hs u hu).1) hx 2
  have h2 : pderivZBar (fun u ↦ pderivY (pderivYBar v) u * pderivZ v u -
      pderivZ (pderivYBar v) u * pderivY v u) x = pderivZBar (fun u ↦ -pderivYBar θ u + u 3) x :=
    pderiv_congr_on hU (fun u hu ↦ (hs u hu).2) hx 3
  have hp2 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 2) x :=
    differentiableAt_pi.mp differentiableAt_id 2
  have hp3 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u 3) x :=
    differentiableAt_pi.mp differentiableAt_id 3
  have hdiv : divFormII v x = 2 := by
    rw [divFormII_def, h1, h2]
    simp only [pderivYBar_eq, pderivZBar_eq]
    rw [pderiv_add (hdθ 3) hp2 2,
      pderiv_add (DifferentiableAt.fun_neg (hdθ 2)) hp3 3,
      pderiv_neg, pderiv_proj, pderiv_proj]
    simp only [↓reduceIte, pderiv_comm_on hU hθ hx 2 3]
    ring
  linarith [divFormII_eq_two_plebanskiDet hU hv hx]

/-- When `v` satisfies the Plebański equation on `U`, `IsStreamSystemI v θ U` is equivalent to
the resolved first-order system `IsFirstOrderSystemI v θ U`. -/
theorem isStreamSystemI_iff_isFirstOrderSystemI {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hv : IsPlebanskiSolOn v U) : IsStreamSystemI v θ U ↔ IsFirstOrderSystemI v θ U := by
  constructor
  · intro hs x hx
    obtain ⟨h1, h2⟩ := hs x hx
    have hdet := hv x hx
    rw [plebanskiDet_def] at hdet
    constructor
    · linear_combination pderivY (pderivYBar v) x * h1 +
        pderivZ (pderivYBar v) x * h2 - pderivYBar v x * hdet
    · linear_combination pderivY (pderivZBar v) x * h1 +
        pderivZ (pderivZBar v) x * h2 - pderivZBar v x * hdet
  · intro hf x hx
    obtain ⟨h1, h2⟩ := hf x hx
    have hdet := hv x hx
    rw [plebanskiDet_def] at hdet
    constructor
    · linear_combination pderivZ (pderivZBar v) x * h1 -
        pderivZ (pderivYBar v) x * h2 + (pderivZ θ x + x 0) * hdet
    · linear_combination -pderivY (pderivZBar v) x * h1 +
        pderivY (pderivYBar v) x * h2 + (-pderivY θ x + x 1) * hdet

/-- When `v` satisfies the Plebański equation on `U`, `IsStreamSystemII v θ U` is equivalent to
the resolved first-order system `IsFirstOrderSystemII v θ U`. -/
theorem isStreamSystemII_iff_isFirstOrderSystemII {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hv : IsPlebanskiSolOn v U) : IsStreamSystemII v θ U ↔ IsFirstOrderSystemII v θ U := by
  constructor
  · intro hs x hx
    obtain ⟨h1, h2⟩ := hs x hx
    have hdet := hv x hx
    rw [plebanskiDet_def] at hdet
    constructor
    · linear_combination pderivY (pderivYBar v) x * h1 +
        pderivY (pderivZBar v) x * h2 - pderivY v x * hdet
    · linear_combination pderivZ (pderivYBar v) x * h1 +
        pderivZ (pderivZBar v) x * h2 - pderivZ v x * hdet
  · intro hf x hx
    obtain ⟨h1, h2⟩ := hf x hx
    have hdet := hv x hx
    rw [plebanskiDet_def] at hdet
    constructor
    · linear_combination pderivZ (pderivZBar v) x * h1 -
        pderivY (pderivZBar v) x * h2 + (pderivZBar θ x + x 2) * hdet
    · linear_combination -pderivZ (pderivYBar v) x * h1 +
        pderivY (pderivYBar v) x * h2 + (-pderivYBar θ x + x 3) * hdet

/-! ### Linearized symmetry equation (Section 2, Eq. (7)) -/

/-- The linearized Plebański symmetry operator
$v_{\bar{y}, y} \theta_{z, \bar{z}} + \theta_{\bar{y}, y} v_{z, \bar{z}} -
v_{y, \bar{z}} \theta_{\bar{y}, z} - \theta_{y, \bar{z}} v_{\bar{y}, z}$. -/
noncomputable def plebanskiSymOp (v θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pderivYBar (pderivY v) x * pderivZ (pderivZBar θ) x +
    pderivYBar (pderivY θ) x * pderivZ (pderivZBar v) x -
    pderivY (pderivZBar v) x * pderivYBar (pderivZ θ) x -
    pderivY (pderivZBar θ) x * pderivYBar (pderivZ v) x

/-- Definitional formula for `plebanskiSymOp`. -/
lemma plebanskiSymOp_def (v θ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    plebanskiSymOp v θ x =
      pderivYBar (pderivY v) x * pderivZ (pderivZBar θ) x +
        pderivYBar (pderivY θ) x * pderivZ (pderivZBar v) x -
        pderivY (pderivZBar v) x * pderivYBar (pderivZ θ) x -
        pderivY (pderivZBar θ) x * pderivYBar (pderivZ v) x := rfl

/-- `θ` solves the Plebański symmetry equation on `U` relative to `v` if `plebanskiSymOp v θ x = 0`
for all `x ∈ U`. -/
def IsPlebanskiSymmetryOn (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U, plebanskiSymOp v θ x = 0

/-- Definitional unfolding of `IsPlebanskiSymmetryOn`. -/
lemma isPlebanskiSymmetryOn_iff (v θ : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsPlebanskiSymmetryOn v θ U ↔ ∀ x ∈ U, plebanskiSymOp v θ x = 0 := Iff.rfl

/-- Symmetry of the linearized operator in its two function arguments on $C^2$ functions. -/
lemma plebanskiSymOp_symm {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) (hθ : ContDiffOn ℝ 2 θ U)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiSymOp v θ x = plebanskiSymOp θ v x := by
  simp only [plebanskiSymOp_def, pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv hx 2 0, pderiv_comm_on hU hθ hx 1 3,
    pderiv_comm_on hU hθ hx 2 0, pderiv_comm_on hU hv hx 1 3,
    pderiv_comm_on hU hv hx 0 3, pderiv_comm_on hU hθ hx 2 1,
    pderiv_comm_on hU hθ hx 0 3, pderiv_comm_on hU hv hx 2 1]
  ring

/-- Helper computing `pderiv i (fun u ↦ a u * b u - c u * d u + u k1 * c u + u k2 * a u) x`. -/
private lemma pderiv_fs_rhs {a b c d : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x)
    (k1 k2 i : Fin 4) :
    pderiv i (fun u ↦ a u * b u - c u * d u + u k1 * c u + u k2 * a u) x =
      (a x * pderiv i b x + pderiv i a x * b x - (c x * pderiv i d x + pderiv i c x * d x)) +
      (x k1 * pderiv i c x + (if k1 = i then 1 else 0) * c x) +
      (x k2 * pderiv i a x + (if k2 = i then 1 else 0) * a x) := by
  have hp1 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u k1) x :=
    differentiableAt_pi.mp differentiableAt_id k1
  have hp2 : DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u k2) x :=
    differentiableAt_pi.mp differentiableAt_id k2
  have h12 : DifferentiableAt ℝ (fun u ↦ a u * b u - c u * d u) x :=
    DifferentiableAt.sub (ha.fun_mul hb) (hc.fun_mul hd)
  have h123 : DifferentiableAt ℝ (fun u ↦ a u * b u - c u * d u + u k1 * c u) x :=
    DifferentiableAt.add h12 (hp1.fun_mul hc)
  rw [pderiv_add h123 (hp2.fun_mul ha) i,
    pderiv_add h12 (hp1.fun_mul hc) i,
    pderiv_det2_pair ha hb hc hd i,
    pderiv_mul hp1 hc i, pderiv_mul hp2 ha i, pderiv_proj, pderiv_proj]

/-- Equating $\partial_{\bar{z}}(v_{\bar{y}}) = \partial_{\bar{y}}(v_{\bar{z}})$ in
`IsFirstOrderSystemI v θ U` shows that $\theta$ solves the symmetry equation (7). -/
theorem isPlebanskiSymmetryOn_of_isFirstOrderSystemI {v θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hf : IsFirstOrderSystemI v θ U) : IsPlebanskiSymmetryOn v θ U := by
  intro x hx
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hθ1 := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  have heq : pderiv 3 (pderiv 2 v) x = pderiv 2 (pderiv 3 v) x :=
    pderiv_comm_on hU hv2c hx 3 2
  have h1 := pderiv_congr_on hU (fun u hu ↦ (hf u hu).1) hx 3
  have h2 := pderiv_congr_on hU (fun u hu ↦ (hf u hu).2) hx 2
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at h1 h2
  have hdiff :
      pderiv 3 (fun u ↦ pderiv 0 (pderiv 2 v) u * pderiv 1 θ u -
        pderiv 1 (pderiv 2 v) u * pderiv 0 θ u +
        u 1 * pderiv 1 (pderiv 2 v) u + u 0 * pderiv 0 (pderiv 2 v) u) x -
      pderiv 2 (fun u ↦ pderiv 0 (pderiv 3 v) u * pderiv 1 θ u -
        pderiv 1 (pderiv 3 v) u * pderiv 0 θ u +
        u 1 * pderiv 1 (pderiv 3 v) u + u 0 * pderiv 0 (pderiv 3 v) u) x = 0 := by
    rw [← h1, ← h2, heq, sub_self]
  rw [pderiv_fs_rhs (hv2 0 2) (hθ1 1) (hv2 1 2) (hθ1 0) 1 0 3,
    pderiv_fs_rhs (hv2 0 3) (hθ1 1) (hv2 1 3) (hθ1 0) 1 0 2] at hdiff
  simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero] at hdiff
  rw [pderiv_comm_three_outer_on hU hv hx 3 0 2,
    pderiv_comm_three_outer_on hU hv hx 3 1 2,
    pderiv_comm_on hU hθ hx 3 1, pderiv_comm_on hU hθ hx 3 0] at hdiff
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [← pderiv_comm_on hU hv2c hx 0 2, ← pderiv_comm_on hU hv2c hx 1 2]
  linear_combination hdiff

/-- Equating $\partial_z(v_y) = \partial_y(v_z)$ in `IsFirstOrderSystemII v θ U` shows that
$\theta$ solves the symmetry equation (7). -/
theorem isPlebanskiSymmetryOn_of_isFirstOrderSystemII {v θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hf : IsFirstOrderSystemII v θ U) : IsPlebanskiSymmetryOn v θ U := by
  intro x hx
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hθ1 := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  have heq : pderiv 1 (pderiv 0 v) x = pderiv 0 (pderiv 1 v) x :=
    pderiv_comm_on hU hv2c hx 1 0
  have h1 := pderiv_congr_on hU (fun u hu ↦ (hf u hu).1) hx 1
  have h2 := pderiv_congr_on hU (fun u hu ↦ (hf u hu).2) hx 0
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at h1 h2
  have hdiff :
      pderiv 1 (fun u ↦ pderiv 0 (pderiv 2 v) u * pderiv 3 θ u -
        pderiv 0 (pderiv 3 v) u * pderiv 2 θ u +
        u 3 * pderiv 0 (pderiv 3 v) u + u 2 * pderiv 0 (pderiv 2 v) u) x -
      pderiv 0 (fun u ↦ pderiv 1 (pderiv 2 v) u * pderiv 3 θ u -
        pderiv 1 (pderiv 3 v) u * pderiv 2 θ u +
        u 3 * pderiv 1 (pderiv 3 v) u + u 2 * pderiv 1 (pderiv 2 v) u) x = 0 := by
    rw [← h1, ← h2, heq, sub_self]
  rw [pderiv_fs_rhs (hv2 0 2) (hθ1 3) (hv2 0 3) (hθ1 2) 3 2 1,
    pderiv_fs_rhs (hv2 1 2) (hθ1 3) (hv2 1 3) (hθ1 2) 3 2 0] at hdiff
  simp only [Fin.reduceEq, ↓reduceIte, zero_mul, add_zero] at hdiff
  rw [pderiv_comm_three_left_on hU hv hx 1 0 2,
    pderiv_comm_three_left_on hU hv hx 1 0 3,
    pderiv_comm_on hU hθ hx 1 2, pderiv_comm_on hU hθ hx 0 2] at hdiff
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [← pderiv_comm_on hU hv2c hx 0 2, ← pderiv_comm_on hU hv2c hx 1 2]
  linear_combination hdiff

/-! ### Recurrent formula for solutions of the symmetry equation (Section 3) -/

/-- First recursion system Eq. (8) linking a symmetry $\theta$ to a new potential
$\tilde{\theta}$:
$v_{\bar{y}, y} \theta_z - v_{\bar{y}, z} \theta_y = \tilde{\theta}_{\bar{y}}$ and
$v_{\bar{z}, y} \theta_z - v_{\bar{z}, z} \theta_y = \tilde{\theta}_{\bar{z}}$. -/
def IsSymRecursionI (v θ θTilde : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivYBar (pderivY v) x * pderivZ θ x -
      pderivYBar (pderivZ v) x * pderivY θ x = pderivYBar θTilde x ∧
    pderivZBar (pderivY v) x * pderivZ θ x -
      pderivZBar (pderivZ v) x * pderivY θ x = pderivZBar θTilde x

/-- Definitional unfolding of `IsSymRecursionI`. -/
lemma isSymRecursionI_iff (v θ θTilde : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsSymRecursionI v θ θTilde U ↔
      ∀ x ∈ U,
        pderivYBar (pderivY v) x * pderivZ θ x -
          pderivYBar (pderivZ v) x * pderivY θ x = pderivYBar θTilde x ∧
        pderivZBar (pderivY v) x * pderivZ θ x -
          pderivZBar (pderivZ v) x * pderivY θ x = pderivZBar θTilde x := Iff.rfl

/-- Second recursion system Eq. (9) linking a symmetry $\theta$ to a new potential
$\tilde{\theta}$:
$v_{\bar{y}, y} \theta_{\bar{z}} - v_{\bar{z}, y} \theta_{\bar{y}} = \tilde{\theta}_y$ and
$v_{\bar{y}, z} \theta_{\bar{z}} - v_{\bar{z}, z} \theta_{\bar{y}} = \tilde{\theta}_z$. -/
def IsSymRecursionII (v θ θTilde : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivYBar (pderivY v) x * pderivZBar θ x -
      pderivZBar (pderivY v) x * pderivYBar θ x = pderivY θTilde x ∧
    pderivYBar (pderivZ v) x * pderivZBar θ x -
      pderivZBar (pderivZ v) x * pderivYBar θ x = pderivZ θTilde x

/-- Definitional unfolding of `IsSymRecursionII`. -/
lemma isSymRecursionII_iff (v θ θTilde : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsSymRecursionII v θ θTilde U ↔
      ∀ x ∈ U,
        pderivYBar (pderivY v) x * pderivZBar θ x -
          pderivZBar (pderivY v) x * pderivYBar θ x = pderivY θTilde x ∧
        pderivYBar (pderivZ v) x * pderivZBar θ x -
          pderivZBar (pderivZ v) x * pderivYBar θ x = pderivZ θTilde x := Iff.rfl

/-- Helper equating cross-derivatives of two `2 × 2` determinant expressions equal to partials of
a potential. -/
private lemma pderiv_cross_eq_zero {pot : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U)
    {a1 b1 c1 d1 a2 b2 c2 d2 : (Fin 4 → ℝ) → ℝ} (i j k l : Fin 4)
    (h1 : ∀ u ∈ U, a1 u * b1 u - c1 u * d1 u = pderiv k pot u)
    (h2 : ∀ u ∈ U, a2 u * b2 u - c2 u * d2 u = pderiv l pot u)
    (hcomm : pderiv i (pderiv k pot) x = pderiv j (pderiv l pot) x) :
    pderiv i (fun u ↦ a1 u * b1 u - c1 u * d1 u) x -
      pderiv j (fun u ↦ a2 u * b2 u - c2 u * d2 u) x = 0 := by
  rw [pderiv_congr_on hU h1 hx i, pderiv_congr_on hU h2 hx j, hcomm, sub_self]

/-- The linearized symmetry operator `plebanskiSymOp v θ x` equals the Schwarz cross-derivative
compatibility residual of the first recursion system Eq. (8). -/
theorem plebanskiSymOp_eq_curl_symRecursionI {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivZBar (fun u ↦ pderivYBar (pderivY v) u * pderivZ θ u -
        pderivYBar (pderivZ v) u * pderivY θ u) x -
      pderivYBar (fun u ↦ pderivZBar (pderivY v) u * pderivZ θ u -
        pderivZBar (pderivZ v) u * pderivY θ u) x = plebanskiSymOp v θ x := by
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hθ1 := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_det2_pair (hv2 2 0) (hθ1 1) (hv2 2 1) (hθ1 0) 3,
    pderiv_det2_pair (hv2 3 0) (hθ1 1) (hv2 3 1) (hθ1 0) 2,
    pderiv_comm_three_left_on hU hv hx 3 2 0, pderiv_comm_three_left_on hU hv hx 3 2 1,
    pderiv_comm_on hU hθ hx 3 1, pderiv_comm_on hU hθ hx 3 0,
    plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2c hx 0 3, pderiv_comm_on hU hv2c hx 1 3]
  ring

/-- The linearized symmetry operator `plebanskiSymOp v θ x` equals the Schwarz cross-derivative
compatibility residual of the second recursion system Eq. (9). -/
theorem plebanskiSymOp_eq_curl_symRecursionII {v θ : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivZ (fun u ↦ pderivYBar (pderivY v) u * pderivZBar θ u -
        pderivZBar (pderivY v) u * pderivYBar θ u) x -
      pderivY (fun u ↦ pderivYBar (pderivZ v) u * pderivZBar θ u -
        pderivZBar (pderivZ v) u * pderivYBar θ u) x = plebanskiSymOp v θ x := by
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hθ1 := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_det2_pair (hv2 2 0) (hθ1 3) (hv2 3 0) (hθ1 2) 1,
    pderiv_det2_pair (hv2 2 1) (hθ1 3) (hv2 3 1) (hθ1 2) 0,
    pderiv_comm_three_outer_on hU hv hx 1 2 0, pderiv_comm_three_outer_on hU hv hx 1 3 0,
    pderiv_comm_on hU hθ hx 1 2, pderiv_comm_on hU hθ hx 0 2,
    plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2c hx 0 3, pderiv_comm_on hU hv2c hx 1 3]
  ring

/-- Compatibility of `IsSymRecursionI v θ θTilde U` implies that $\theta$ satisfies the
Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_of_isSymRecursionI {v θ θTilde : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hθT : ContDiffOn ℝ 2 θTilde U) (hr : IsSymRecursionI v θ θTilde U) :
    IsPlebanskiSymmetryOn v θ U := by
  intro x hx
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hθ1 := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  have hdiff := pderiv_cross_eq_zero hU hx 3 2 2 3
    (fun u hu ↦ (hr u hu).1) (fun u hu ↦ (hr u hu).2) (pderiv_comm_on hU hθT hx 3 2)
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hdiff
  rw [pderiv_det2_pair (hv2 2 0) (hθ1 1) (hv2 2 1) (hθ1 0) 3,
    pderiv_det2_pair (hv2 3 0) (hθ1 1) (hv2 3 1) (hθ1 0) 2,
    pderiv_comm_three_left_on hU hv hx 3 2 0, pderiv_comm_three_left_on hU hv hx 3 2 1,
    pderiv_comm_on hU hθ hx 3 1, pderiv_comm_on hU hθ hx 3 0] at hdiff
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2c hx 0 3, pderiv_comm_on hU hv2c hx 1 3]
  linear_combination hdiff

/-- When `v` satisfies the Plebański equation on `U`, any $\tilde{\theta}$ generated from $\theta$
via `IsSymRecursionI v θ θTilde U` also satisfies the Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_tilde_of_isSymRecursionI {v θ θTilde : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hθT : ContDiffOn ℝ 2 θTilde U) (hsol : IsPlebanskiSolOn v U)
    (hr : IsSymRecursionI v θ θTilde U) : IsPlebanskiSymmetryOn v θTilde U := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hθT1 (u : Fin 4 → ℝ) (hu : u ∈ U) := differentiableAt_pderiv_of_contDiffOn_open hU hθT hu
  have hv2d (u : Fin 4 → ℝ) (hu : u ∈ U) :=
    differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hu
  have hinv : ∀ u ∈ U,
      pderivZBar (pderivZ v) u * pderivYBar θTilde u -
        pderivYBar (pderivZ v) u * pderivZBar θTilde u = pderivZ θ u ∧
      pderivZBar (pderivY v) u * pderivYBar θTilde u -
        pderivYBar (pderivY v) u * pderivZBar θTilde u = pderivY θ u := by
    intro u hu
    obtain ⟨r1, r2⟩ := hr u hu
    have hdet := plebanskiDet_eq_comm hU hv2 hu
    rw [hsol u hu] at hdet
    constructor
    · linear_combination -pderivZBar (pderivZ v) u * r1 +
        pderivYBar (pderivZ v) u * r2 - pderivZ θ u * hdet
    · linear_combination -pderivZBar (pderivY v) u * r1 +
        pderivYBar (pderivY v) u * r2 - pderivY θ u * hdet
  intro x hx
  have hdiff := pderiv_cross_eq_zero hU hx 0 1 1 0
    (fun u hu ↦ (hinv u hu).1) (fun u hu ↦ (hinv u hu).2) (pderiv_comm_on hU hθ hx 0 1)
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hdiff
  rw [pderiv_det2_pair (hv2d x hx 3 1) (hθT1 x hx 2) (hv2d x hx 2 1) (hθT1 x hx 3) 0,
    pderiv_det2_pair (hv2d x hx 3 0) (hθT1 x hx 2) (hv2d x hx 2 0) (hθT1 x hx 3) 1,
    pderiv_comm_three_outer_on hU hv hx 0 3 1, pderiv_comm_three_outer_on hU hv hx 0 2 1,
    pderiv_comm_on hU hθT hx 1 2, pderiv_comm_on hU hθT hx 0 2] at hdiff
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2 hx 0 3, pderiv_comm_on hU hv2 hx 1 3]
  linear_combination hdiff

/-- Compatibility of `IsSymRecursionII v θ θTilde U` implies that $\theta$ satisfies the
Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_of_isSymRecursionII {v θ θTilde : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hθT : ContDiffOn ℝ 2 θTilde U) (hr : IsSymRecursionII v θ θTilde U) :
    IsPlebanskiSymmetryOn v θ U := by
  intro x hx
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2 := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hθ1 := differentiableAt_pderiv_of_contDiffOn_open hU hθ hx
  have hdiff := pderiv_cross_eq_zero hU hx 1 0 0 1
    (fun u hu ↦ (hr u hu).1) (fun u hu ↦ (hr u hu).2) (pderiv_comm_on hU hθT hx 1 0)
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hdiff
  rw [pderiv_det2_pair (hv2 2 0) (hθ1 3) (hv2 3 0) (hθ1 2) 1,
    pderiv_det2_pair (hv2 2 1) (hθ1 3) (hv2 3 1) (hθ1 2) 0,
    pderiv_comm_three_outer_on hU hv hx 1 2 0, pderiv_comm_three_outer_on hU hv hx 1 3 0,
    pderiv_comm_on hU hθ hx 1 2, pderiv_comm_on hU hθ hx 0 2] at hdiff
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2c hx 0 3, pderiv_comm_on hU hv2c hx 1 3]
  linear_combination hdiff

/-- When `v` satisfies the Plebański equation on `U`, any $\tilde{\theta}$ generated from $\theta$
via `IsSymRecursionII v θ θTilde U` also satisfies the Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_tilde_of_isSymRecursionII {v θ θTilde : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hθ : ContDiffOn ℝ 2 θ U)
    (hθT : ContDiffOn ℝ 2 θTilde U) (hsol : IsPlebanskiSolOn v U)
    (hr : IsSymRecursionII v θ θTilde U) : IsPlebanskiSymmetryOn v θTilde U := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hθT1 (u : Fin 4 → ℝ) (hu : u ∈ U) := differentiableAt_pderiv_of_contDiffOn_open hU hθT hu
  have hv2d (u : Fin 4 → ℝ) (hu : u ∈ U) :=
    differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hu
  have hinv : ∀ u ∈ U,
      pderivZBar (pderivZ v) u * pderivY θTilde u -
        pderivZBar (pderivY v) u * pderivZ θTilde u = pderivZBar θ u ∧
      pderivYBar (pderivZ v) u * pderivY θTilde u -
        pderivYBar (pderivY v) u * pderivZ θTilde u = pderivYBar θ u := by
    intro u hu
    obtain ⟨r1, r2⟩ := hr u hu
    have hdet := plebanskiDet_eq_comm hU hv2 hu
    rw [hsol u hu] at hdet
    constructor
    · linear_combination -pderivZBar (pderivZ v) u * r1 +
        pderivZBar (pderivY v) u * r2 - pderivZBar θ u * hdet
    · linear_combination -pderivYBar (pderivZ v) u * r1 +
        pderivYBar (pderivY v) u * r2 - pderivYBar θ u * hdet
  intro x hx
  have hdiff := pderiv_cross_eq_zero hU hx 2 3 3 2
    (fun u hu ↦ (hinv u hu).1) (fun u hu ↦ (hinv u hu).2) (pderiv_comm_on hU hθ hx 2 3)
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hdiff
  rw [pderiv_det2_pair (hv2d x hx 3 1) (hθT1 x hx 0) (hv2d x hx 3 0) (hθT1 x hx 1) 2,
    pderiv_det2_pair (hv2d x hx 2 1) (hθT1 x hx 0) (hv2d x hx 2 0) (hθT1 x hx 1) 3,
    pderiv_comm_three_left_on hU hv hx 2 3 1, pderiv_comm_three_left_on hU hv hx 2 3 0,
    pderiv_comm_on hU hθT hx 3 1, pderiv_comm_on hU hθT hx 3 0] at hdiff
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2 hx 0 3, pderiv_comm_on hU hv2 hx 1 3]
  linear_combination hdiff

/-- General coordinate-derivative seed lemma: differentiating `plebanskiDet v = 1` in any
coordinate direction `i : Fin 4` shows that `pderiv i v` satisfies the linearized symmetry
equation. -/
theorem isPlebanskiSymmetryOn_pderiv {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsol : IsPlebanskiSolOn v U) (i : Fin 4) :
    IsPlebanskiSymmetryOn v (pderiv i v) U := by
  intro x hx
  have hv2c : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv2d := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have hconst : pderiv i (plebanskiDet v) x = 0 := by
    rw [pderiv_congr_on hU (fun u hu ↦ hsol u hu) hx i, pderiv_const]
  rw [plebanskiDet_eq] at hconst
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hconst
  rw [pderiv_det2_pair (hv2d 0 2) (hv2d 1 3) (hv2d 0 3) (hv2d 1 2) i] at hconst
  have hc1 := pderiv_comm_three_outer_on hU hv hx i 0 2
  have hc2 : pderiv i (pderiv 1 (pderiv 3 v)) x = pderiv 1 (pderiv 3 (pderiv i v)) x := by
    rw [pderiv_comm_three_left_on hU hv hx i 1 3, pderiv_comm_three_right_on hU hv hx 1 i 3]
  have hc3 : pderiv i (pderiv 0 (pderiv 3 v)) x = pderiv 0 (pderiv 3 (pderiv i v)) x := by
    rw [pderiv_comm_three_left_on hU hv hx i 0 3, pderiv_comm_three_right_on hU hv hx 0 i 3]
  have hc4 := pderiv_comm_three_outer_on hU hv hx i 1 2
  rw [hc1, hc2, hc3, hc4] at hconst
  rw [plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [← pderiv_comm_on hU hv2c hx 0 2, ← pderiv_comm_on hU hv2c hx 1 2]
  linear_combination hconst

/-- $v_y$ solves the linearized Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_pderivY {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsol : IsPlebanskiSolOn v U) :
    IsPlebanskiSymmetryOn v (pderivY v) U :=
  isPlebanskiSymmetryOn_pderiv hU hv hsol 0

/-- $v_z$ solves the linearized Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_pderivZ {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsol : IsPlebanskiSolOn v U) :
    IsPlebanskiSymmetryOn v (pderivZ v) U :=
  isPlebanskiSymmetryOn_pderiv hU hv hsol 1

/-- $v_{\bar{y}}$ solves the linearized Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_pderivYBar {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsol : IsPlebanskiSolOn v U) :
    IsPlebanskiSymmetryOn v (pderivYBar v) U :=
  isPlebanskiSymmetryOn_pderiv hU hv hsol 2

/-- $v_{\bar{z}}$ solves the linearized Plebański symmetry equation. -/
theorem isPlebanskiSymmetryOn_pderivZBar {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsol : IsPlebanskiSolOn v U) :
    IsPlebanskiSymmetryOn v (pderivZBar v) U :=
  isPlebanskiSymmetryOn_pderiv hU hv hsol 3

end Papers.arxiv_0903_4440
