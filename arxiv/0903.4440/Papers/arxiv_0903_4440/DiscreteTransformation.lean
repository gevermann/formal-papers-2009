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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Transformation of the Plebański First Heavenly Equation

Formalizes Section 7 of `arXiv:0903.4440v1`:
1. Euler homogeneity operator $O = y \partial_y + z \partial_z$ (`eulerOp`) and discrete
   symmetry $\tilde{\theta} = v - y v_y - z v_z$ (`discreteSym`), with partial derivatives and
   commutation with $\partial_{\bar{y}}, \partial_{\bar{z}}$.
2. Link between `IsFirstOrderSystemI` and `IsSymRecursionI v θ (discreteSym v) U`, and direct
   proof that `discreteSym v` satisfies `IsPlebanskiSymmetryOn` for any $C^3$ solution $v$.
3. The linear system Eq. (25) (`IsDiscreteLinearSystemOn`), equivalence with
   `IsFirstOrderSystemI vTilde (discreteSym v) U`, and determinant transport
   (`discreteCharDet_transport`).
4. Explicit nonlinear solution pair `(discreteSeedSol, discreteTransformedSol)` on
   $\{x \mid 0 < x_0\}$.

## Main declarations

* `Papers.«arxiv-0903.4440».eulerOp`, `Papers.«arxiv-0903.4440».discreteSym`
* `Papers.«arxiv-0903.4440».isSymRecursionI_discreteSym_of_isFirstOrderSystemI`,
  `Papers.«arxiv-0903.4440».isPlebanskiSymmetryOn_discreteSym`
* `Papers.«arxiv-0903.4440».IsDiscreteLinearSystemOn`,
  `Papers.«arxiv-0903.4440».isFirstOrderSystemI_discreteSym_iff_isDiscreteLinearSystemOn`,
  `Papers.«arxiv-0903.4440».discreteCharDet_transport`
* `Papers.«arxiv-0903.4440».discreteSeedSol`, `Papers.«arxiv-0903.4440».discreteTransformedSol`,
  `Papers.«arxiv-0903.4440».isDiscreteLinearSystemOn_discretePair`

## Source correspondence

Corresponds to `main.tex` Section 7 (lines 455--477):
Eq. (24) and unnumbered recursion lines (458--469), and Eq. (25) (470--476).

## Formalization notes

In `main.tex` (`v1`, line 471, Eq. (25)), the LHS of the
second equation prints `\tilde v_{\bar y}` instead of `\tilde v_{\bar z}`; line 474 describes
Eq. (25) as the system for `(\tilde v_{\bar y}, \tilde v_{\bar z})`, so
`IsDiscreteLinearSystemOn` formalizes the intended LHS `pderivZBar vTilde x`.
-/

public section

namespace Papers.arxiv_0903_4440

open scoped Topology ContDiff

/-! ### Euler homogeneity operator and discrete symmetry -/

/-- The Euler homogeneity operator $O f = y \partial_y f + z \partial_z f$ on `Fin 4 → ℝ`. -/
noncomputable def eulerOp (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  x 0 * pderivY f x + x 1 * pderivZ f x

/-- Pointwise definitional formula for `eulerOp`. -/
lemma eulerOp_def (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    eulerOp f x = x 0 * pderivY f x + x 1 * pderivZ f x := by rfl

/-- Function-level definitional formula for `eulerOp`. -/
lemma eulerOp_eq (f : (Fin 4 → ℝ) → ℝ) :
    eulerOp f = fun x ↦ x 0 * pderivY f x + x 1 * pderivZ f x := by rfl

/-- The discrete symmetry potential $\tilde{\theta} = v - y v_y - z v_z = v - O v$. -/
noncomputable def discreteSym (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  v x - eulerOp v x

/-- Pointwise definitional formula for `discreteSym`. -/
lemma discreteSym_def (v : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    discreteSym v x = v x - eulerOp v x := by rfl

/-- Function-level definitional formula for `discreteSym`. -/
lemma discreteSym_eq (v : (Fin 4 → ℝ) → ℝ) :
    discreteSym v = fun x ↦ v x - eulerOp v x := by rfl

private lemma contDiffOn_proj (k : ℕ) (U : Set (Fin 4 → ℝ)) (j : Fin 4) :
    ContDiffOn ℝ k (fun x : Fin 4 → ℝ ↦ x j) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).contDiff.contDiffOn

private lemma diffAt_proj (x : Fin 4 → ℝ) (j : Fin 4) :
    DifferentiableAt ℝ (fun u : Fin 4 → ℝ ↦ u j) x :=
  differentiableAt_pi.mp differentiableAt_id j

/-- If `f` is $C^{k+1}$ on an open set `U`, then `eulerOp f` is $C^k$ on `U`. -/
lemma contDiffOn_eulerOp {k : ℕ} {f : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 1) f U) : ContDiffOn ℝ k (eulerOp f) U := by
  rw [eulerOp_eq]; simp only [pderivY_eq, pderivZ_eq]
  exact ((contDiffOn_proj k U 0).mul (contDiffOn_pderiv_of_open hU hf 0)).add
    ((contDiffOn_proj k U 1).mul (contDiffOn_pderiv_of_open hU hf 1))

/-- If `v` is $C^{k+1}$ on an open set `U`, then `discreteSym v` is $C^k$ on `U`. -/
lemma contDiffOn_discreteSym {k : ℕ} {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ (k + 1) v U) : ContDiffOn ℝ k (discreteSym v) U := by
  rw [discreteSym_eq]
  exact (hv.of_le le_self_add).sub (contDiffOn_eulerOp hU hv)

/-- Helper computing $\partial_i (O v)$ for a $C^2$ function on an open set `U`. -/
private lemma pderiv_eulerOp {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) (i : Fin 4) :
    pderiv i (eulerOp v) x =
      (if (0 : Fin 4) = i then pderivY v x else 0) +
        (if (1 : Fin 4) = i then pderivZ v x else 0) + eulerOp (pderiv i v) x := by
  have hd1 := differentiableAt_pderiv_of_contDiffOn_open hU hv hx
  rw [eulerOp_eq]; simp only [pderivY_eq, pderivZ_eq]
  rw [pderiv_add ((diffAt_proj x 0).fun_mul (hd1 0)) ((diffAt_proj x 1).fun_mul (hd1 1)) i,
    pderiv_mul (diffAt_proj x 0) (hd1 0) i, pderiv_mul (diffAt_proj x 1) (hd1 1) i,
    pderiv_proj, pderiv_proj, pderiv_comm_on hU hv hx i 0, pderiv_comm_on hU hv hx i 1]
  simp only [eulerOp_def, pderivY_eq, pderivZ_eq]
  by_cases h0 : (0 : Fin 4) = i <;> by_cases h1 : (1 : Fin 4) = i <;> simp [h0, h1] <;> ring

/-- Helper computing $\partial_i (v - O v)$ for a $C^2$ function on an open set `U`. -/
private lemma pderiv_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) (i : Fin 4) :
    pderiv i (discreteSym v) x = pderiv i v x -
      ((if (0 : Fin 4) = i then pderivY v x else 0) +
        (if (1 : Fin 4) = i then pderivZ v x else 0) + eulerOp (pderiv i v) x) := by
  have hv0 : DifferentiableAt ℝ v x := differentiableAt_of_contDiffOn_two hU hv hx
  have heo : DifferentiableAt ℝ (eulerOp v) x := differentiableAt_of_contDiffOn_open hU le_rfl
    (contDiffOn_eulerOp hU (by convert hv using 2; norm_num)) hx
  rw [discreteSym_eq, pderiv_sub hv0 heo i, pderiv_eulerOp hU hv hx i]

/-- Commutation of $\partial_{\bar{y}}$ with the Euler homogeneity operator `eulerOp`. -/
lemma pderivYBar_eulerOp {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivYBar (eulerOp v) x = eulerOp (pderivYBar v) x := by
  rw [pderivYBar_eq, pderiv_eulerOp hU hv hx 2]; simp [pderivYBar_eq]

/-- Commutation of $\partial_{\bar{z}}$ with the Euler homogeneity operator `eulerOp`. -/
lemma pderivZBar_eulerOp {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivZBar (eulerOp v) x = eulerOp (pderivZBar v) x := by
  rw [pderivZBar_eq, pderiv_eulerOp hU hv hx 3]; simp [pderivZBar_eq]

/-- Commutation of $\partial_{\bar{y}}$ with `discreteSym`. -/
lemma pderivYBar_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivYBar (discreteSym v) x = discreteSym (pderivYBar v) x := by
  rw [pderivYBar_eq, pderiv_discreteSym hU hv hx 2]; simp [discreteSym_def, pderivYBar_eq]

/-- Commutation of $\partial_{\bar{z}}$ with `discreteSym`. -/
lemma pderivZBar_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivZBar (discreteSym v) x = discreteSym (pderivZBar v) x := by
  rw [pderivZBar_eq, pderiv_discreteSym hU hv hx 3]; simp [discreteSym_def, pderivZBar_eq]

/-- The $y$-derivative of `eulerOp v` is $v_y + O(v_y)$. -/
lemma pderivY_eulerOp {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivY (eulerOp v) x = pderivY v x + eulerOp (pderivY v) x := by
  rw [pderivY_eq, pderiv_eulerOp hU hv hx 0]; simp [pderivY_eq]

/-- The $z$-derivative of `eulerOp v` is $v_z + O(v_z)$. -/
lemma pderivZ_eulerOp {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivZ (eulerOp v) x = pderivZ v x + eulerOp (pderivZ v) x := by
  rw [pderivZ_eq, pderiv_eulerOp hU hv hx 1]; simp [pderivZ_eq]

/-- The $y$-derivative of `discreteSym v` equals $-O(v_y)$. -/
lemma pderivY_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivY (discreteSym v) x = -eulerOp (pderivY v) x := by
  rw [pderivY_eq, pderiv_discreteSym hU hv hx 0]
  simp only [↓reduceIte, Fin.reduceEq, add_zero, pderivY_eq]; ring

/-- The $z$-derivative of `discreteSym v` equals $-O(v_z)$. -/
lemma pderivZ_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    pderivZ (discreteSym v) x = -eulerOp (pderivZ v) x := by
  rw [pderivZ_eq, pderiv_discreteSym hU hv hx 1]
  simp only [Fin.reduceEq, ↓reduceIte, zero_add, pderivZ_eq]; ring

/-! ### Symmetry invariance and recursion link -/

/-- A solution pair `(v, θ)` of `IsFirstOrderSystemI` yields
`IsSymRecursionI v θ (discreteSym v) U`, reproducing
$v_{\bar{y}} = \tilde{\theta}_{\bar{y}} + z v_{z,\bar{y}} + y v_{y,\bar{y}}$ and
$v_{\bar{z}} = \tilde{\theta}_{\bar{z}} + z v_{z,\bar{z}} + y v_{y,\bar{z}}$ for
$\tilde{\theta} = v - y v_y - z v_z$. -/
theorem isSymRecursionI_discreteSym_of_isFirstOrderSystemI {v θ : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U)
    (hfs : IsFirstOrderSystemI v θ U) : IsSymRecursionI v θ (discreteSym v) U := by
  rw [isSymRecursionI_iff]; intro x hx; obtain ⟨h1, h2⟩ := hfs x hx
  have hyb := pderivYBar_discreteSym hU hv hx
  have hzb := pderivZBar_discreteSym hU hv hx
  rw [discreteSym_def, eulerOp_def] at hyb hzb
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at h1 h2 hyb hzb ⊢
  rw [pderiv_comm_on hU hv hx 0 2, pderiv_comm_on hU hv hx 1 2] at h1 hyb
  rw [pderiv_comm_on hU hv hx 0 3, pderiv_comm_on hU hv hx 1 3] at h2 hzb
  constructor <;> linarith

/-- Evaluating the linearized Plebański symmetry operator at `(v, v)` yields
$2 \det(v_{y,\bar{y}}, v_{y,\bar{z}}; v_{z,\bar{y}}, v_{z,\bar{z}})$. -/
theorem plebanskiSymOp_self {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiSymOp v v x = 2 * plebanskiDet v x := by
  rw [plebanskiSymOp_def, plebanskiDet_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv hx 2 0, pderiv_comm_on hU hv hx 2 1]; ring

/-- Helper expanding `eulerOp (fun u ↦ a u * b u - c u * d u) x` by the product rule. -/
private lemma eulerOp_det2_pair {a b c d : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    eulerOp (fun u ↦ a u * b u - c u * d u) x =
      a x * eulerOp b x + eulerOp a x * b x - (c x * eulerOp d x + eulerOp c x * d x) := by
  rw [eulerOp_def, pderivY_eq, pderivZ_eq, pderiv_sub (ha.fun_mul hb) (hc.fun_mul hd) 0,
    pderiv_sub (ha.fun_mul hb) (hc.fun_mul hd) 1, pderiv_mul ha hb 0, pderiv_mul hc hd 0,
    pderiv_mul ha hb 1, pderiv_mul hc hd 1]
  simp only [eulerOp_def, pderivY_eq, pderivZ_eq]; ring

/-- Action of the linearized Plebański symmetry operator on `eulerOp v`:
`plebanskiSymOp v (eulerOp v) x = 2 * plebanskiDet v x + eulerOp (plebanskiDet v) x`. -/
theorem plebanskiSymOp_eulerOp {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiSymOp v (eulerOp v) x = 2 * plebanskiDet v x + eulerOp (plebanskiDet v) x := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv3 : ContDiffOn ℝ ((2 : ℕ) + 1) v U := by convert hv using 2; norm_num
  have heo2 : ContDiffOn ℝ 2 (eulerOp v) U := contDiffOn_eulerOp hU hv3
  have hyb2 : ContDiffOn ℝ 2 (pderivYBar v) U := by
    rw [pderivYBar_eq]; exact contDiffOn_pderiv_of_open hU hv3 2
  have hzb2 : ContDiffOn ℝ 2 (pderivZBar v) U := by
    rw [pderivZBar_eq]; exact contDiffOn_pderiv_of_open hU hv3 3
  have hcYBar (u) (hu : u ∈ U) := pderivYBar_eulerOp hU hv2 hu
  have hcZBar (u) (hu : u ∈ U) := pderivZBar_eulerOp hU hv2 hu
  have hyy : pderivYBar (pderivY (eulerOp v)) x =
      pderivY (pderivYBar v) x + eulerOp (pderivY (pderivYBar v)) x := by
    rw [pderivYBar_eq, pderivY_eq, pderiv_comm_on hU heo2 hx 2 0, ← pderivYBar_eq,
      pderiv_congr_on hU hcYBar hx 0, ← pderivY_eq, pderivY_eulerOp hU hyb2 hx]
  have hzz : pderivZ (pderivZBar (eulerOp v)) x =
      pderivZ (pderivZBar v) x + eulerOp (pderivZ (pderivZBar v)) x := by
    rw [pderivZ_eq, pderiv_congr_on hU hcZBar hx 1, ← pderivZ_eq, pderivZ_eulerOp hU hzb2 hx]
  have hyz : pderivYBar (pderivZ (eulerOp v)) x =
      pderivZ (pderivYBar v) x + eulerOp (pderivZ (pderivYBar v)) x := by
    rw [pderivYBar_eq, pderivZ_eq, pderiv_comm_on hU heo2 hx 2 1, ← pderivYBar_eq,
      pderiv_congr_on hU hcYBar hx 1, ← pderivZ_eq, pderivZ_eulerOp hU hyb2 hx]
  have hzy : pderivY (pderivZBar (eulerOp v)) x =
      pderivY (pderivZBar v) x + eulerOp (pderivY (pderivZBar v)) x := by
    rw [pderivY_eq, pderiv_congr_on hU hcZBar hx 0, ← pderivY_eq, pderivY_eulerOp hU hzb2 hx]
  have hv2d := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hv hx
  have heodet := eulerOp_det2_pair (hv2d 0 2) (hv2d 1 3) (hv2d 0 3) (hv2d 1 2)
  simp only [← pderivY_eq, ← pderivZ_eq, ← pderivYBar_eq, ← pderivZBar_eq] at heodet
  rw [← plebanskiDet_eq] at heodet
  rw [plebanskiSymOp_def, hyy, hzz, hyz, hzy, heodet, plebanskiDet_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_comm_on hU hv2 hx 2 0, pderiv_comm_on hU hv2 hx 2 1]; ring

/-- Linearity of `plebanskiSymOp` under subtraction in its second argument. -/
private lemma plebanskiSymOp_sub {v f g : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiSymOp v (fun u ↦ f u - g u) x = plebanskiSymOp v f x - plebanskiSymOp v g x := by
  have hsub (i : Fin 4) (u : Fin 4 → ℝ) (hu : u ∈ U) :
      pderiv i (fun w ↦ f w - g w) u = pderiv i f u - pderiv i g u :=
    pderiv_sub (differentiableAt_of_contDiffOn_two hU hf hu)
      (differentiableAt_of_contDiffOn_two hU hg hu) i
  have hf1 := differentiableAt_pderiv_of_contDiffOn_open hU hf hx
  have hg1 := differentiableAt_pderiv_of_contDiffOn_open hU hg hx
  rw [plebanskiSymOp_def, plebanskiSymOp_def, plebanskiSymOp_def]
  simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
  rw [pderiv_congr_on hU (hsub 0) hx 2, pderiv_congr_on hU (hsub 3) hx 1,
    pderiv_congr_on hU (hsub 1) hx 2, pderiv_congr_on hU (hsub 3) hx 0,
    pderiv_sub (hf1 0) (hg1 0) 2, pderiv_sub (hf1 3) (hg1 3) 1,
    pderiv_sub (hf1 1) (hg1 1) 2, pderiv_sub (hf1 3) (hg1 3) 0]; ring

/-- Action of the linearized symmetry operator on `discreteSym v`:
`plebanskiSymOp v (discreteSym v) x = -eulerOp (plebanskiDet v) x`. -/
theorem plebanskiSymOp_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiSymOp v (discreteSym v) x = -eulerOp (plebanskiDet v) x := by
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  rw [discreteSym_eq, plebanskiSymOp_sub hU hv2
    (contDiffOn_eulerOp hU (by convert hv using 2; norm_num)) hx,
    plebanskiSymOp_self hU hv2 hx, plebanskiSymOp_eulerOp hU hv hx]; ring

/-- For every $C^3$ solution `v` of the Plebański equation on an open set `U`, the discrete
symmetry potential $\tilde{\theta} = v - y v_y - z v_z$ solves the linearized Plebański symmetry
equation on `U`. -/
theorem isPlebanskiSymmetryOn_discreteSym {v : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hsol : IsPlebanskiSolOn v U) :
    IsPlebanskiSymmetryOn v (discreteSym v) U := by
  intro x hx
  have hconst (i : Fin 4) : pderiv i (plebanskiDet v) x = 0 := by
    rw [pderiv_congr_on hU hsol hx i, pderiv_const]
  rw [plebanskiSymOp_discreteSym hU hv hx, eulerOp_def, pderivY_eq, pderivZ_eq,
    hconst 0, hconst 1]; ring

/-! ### Linear system Eq. (25) and characteristic determinant transport -/

/-- The discrete-transformation linear system for $(\tilde{v}_{\bar{y}}, \tilde{v}_{\bar{z}})$
associated with $v$:
$\tilde{v}_{\bar{y}} = (-(O v_z) \partial_y + (O v_y) \partial_z + O)\tilde{v}_{\bar{y}}$ and
$\tilde{v}_{\bar{z}} = (-(O v_z) \partial_y + (O v_y) \partial_z + O)\tilde{v}_{\bar{z}}$. -/
def IsDiscreteLinearSystemOn (v vTilde : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) : Prop :=
  ∀ x ∈ U,
    pderivYBar vTilde x =
      -(eulerOp (pderivZ v) x) * pderivY (pderivYBar vTilde) x +
        (eulerOp (pderivY v) x) * pderivZ (pderivYBar vTilde) x +
        eulerOp (pderivYBar vTilde) x ∧
    pderivZBar vTilde x =
      -(eulerOp (pderivZ v) x) * pderivY (pderivZBar vTilde) x +
        (eulerOp (pderivY v) x) * pderivZ (pderivZBar vTilde) x +
        eulerOp (pderivZBar vTilde) x

/-- Definitional unfolding of `IsDiscreteLinearSystemOn`. -/
lemma isDiscreteLinearSystemOn_iff (v vTilde : (Fin 4 → ℝ) → ℝ) (U : Set (Fin 4 → ℝ)) :
    IsDiscreteLinearSystemOn v vTilde U ↔
      ∀ x ∈ U,
        pderivYBar vTilde x =
          -(eulerOp (pderivZ v) x) * pderivY (pderivYBar vTilde) x +
            (eulerOp (pderivY v) x) * pderivZ (pderivYBar vTilde) x +
            eulerOp (pderivYBar vTilde) x ∧
        pderivZBar vTilde x =
          -(eulerOp (pderivZ v) x) * pderivY (pderivZBar vTilde) x +
            (eulerOp (pderivY v) x) * pderivZ (pderivZBar vTilde) x +
            eulerOp (pderivZBar vTilde) x := Iff.rfl

/-- Substitution of $\theta = \tilde{\theta} = v - O v$ into `IsFirstOrderSystemI vTilde θ U`
yields `IsDiscreteLinearSystemOn v vTilde U` identically for $C^2$ functions `v` on open `U`. -/
theorem isFirstOrderSystemI_discreteSym_iff_isDiscreteLinearSystemOn
    {v vTilde : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 2 v U) :
    IsFirstOrderSystemI vTilde (discreteSym v) U ↔ IsDiscreteLinearSystemOn v vTilde U := by
  rw [isFirstOrderSystemI_iff, isDiscreteLinearSystemOn_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [pderivY_discreteSym hU hv hx, pderivZ_discreteSym hU hv hx]; simp only [eulerOp_def]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
    [linear_combination h1; linear_combination h2;
     linear_combination h1; linear_combination h2]

/-- Any $C^3$ pair `(v, vTilde)` solving `IsDiscreteLinearSystemOn v vTilde U` makes
`discreteSym v` a solution of the linearized symmetry equation relative to `vTilde`. -/
theorem isPlebanskiSymmetryOn_of_isDiscreteLinearSystemOn {v vTilde : (Fin 4 → ℝ) → ℝ}
    {U : Set (Fin 4 → ℝ)} (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U)
    (hvT : ContDiffOn ℝ 3 vTilde U) (hlin : IsDiscreteLinearSystemOn v vTilde U) :
    IsPlebanskiSymmetryOn vTilde (discreteSym v) U :=
  isPlebanskiSymmetryOn_of_isFirstOrderSystemI hU hvT
    (contDiffOn_discreteSym hU (by convert hv using 2; norm_num))
    ((isFirstOrderSystemI_discreteSym_iff_isDiscreteLinearSystemOn hU
      (hv.of_le (by norm_num))).mpr hlin)

/-- Characteristic transport PDE for `plebanskiDet vTilde` along any $C^3$ solution of
`IsDiscreteLinearSystemOn v vTilde U`:
$(y - O v_z) \partial_y (\mathrm{det}\,\tilde{v}) +
(z + O v_y) \partial_z (\mathrm{det}\,\tilde{v}) = 0$. -/
theorem discreteCharDet_transport {v vTilde : (Fin 4 → ℝ) → ℝ} {U : Set (Fin 4 → ℝ)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 3 v U) (hvT : ContDiffOn ℝ 3 vTilde U)
    (hlin : IsDiscreteLinearSystemOn v vTilde U) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    (x 0 - eulerOp (pderivZ v) x) * pderivY (plebanskiDet vTilde) x +
      (x 1 + eulerOp (pderivY v) x) * pderivZ (plebanskiDet vTilde) x = 0 := by
  let A : (Fin 4 → ℝ) → ℝ := fun u ↦ u 0 - eulerOp (pderivZ v) u
  let B : (Fin 4 → ℝ) → ℝ := fun u ↦ u 1 + eulerOp (pderivY v) u
  have hv2 : ContDiffOn ℝ 2 v U := hv.of_le (by norm_num)
  have hv3 : ContDiffOn ℝ ((2 : ℕ) + 1) v U := by convert hv using 2; norm_num
  have hvY2 : ContDiffOn ℝ 2 (pderivY v) U := by
    rw [pderivY_eq]; exact contDiffOn_pderiv_of_open hU hv3 0
  have hvZ2 : ContDiffOn ℝ 2 (pderivZ v) U := by
    rw [pderivZ_eq]; exact contDiffOn_pderiv_of_open hU hv3 1
  have hEOY : DifferentiableAt ℝ (eulerOp (pderivY v)) x := differentiableAt_of_contDiffOn_open
    hU le_rfl (contDiffOn_eulerOp hU (by convert hvY2 using 2; norm_num)) hx
  have hEOZ : DifferentiableAt ℝ (eulerOp (pderivZ v)) x := differentiableAt_of_contDiffOn_open
    hU le_rfl (contDiffOn_eulerOp hU (by convert hvZ2 using 2; norm_num)) hx
  have hA : DifferentiableAt ℝ A x := (diffAt_proj x 0).sub hEOZ
  have hB : DifferentiableAt ℝ B x := (diffAt_proj x 1).add hEOY
  have hvTd := differentiableAt_pderiv_pderiv_of_contDiffOn_three hU hvT hx
  have hdet : DifferentiableAt ℝ (plebanskiDet vTilde) x := by
    rw [plebanskiDet_eq]; simp only [pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq]
    exact ((hvTd 0 2).fun_mul (hvTd 1 3)).sub ((hvTd 0 3).fun_mul (hvTd 1 2))
  have hC1 : ∀ u ∈ U, pderivYBar vTilde u * pderivZ (pderivZBar vTilde) u -
      pderivZBar vTilde u * pderivZ (pderivYBar vTilde) u = A u * plebanskiDet vTilde u := by
    intro u hu; obtain ⟨h1, h2⟩ := hlin u hu
    rw [plebanskiDet_def]; dsimp only [A]; simp only [eulerOp_def] at h1 h2 ⊢
    linear_combination pderivZ (pderivZBar vTilde) u * h1 - pderivZ (pderivYBar vTilde) u * h2
  have hC2 : ∀ u ∈ U, pderivY (pderivYBar vTilde) u * pderivZBar vTilde u -
      pderivY (pderivZBar vTilde) u * pderivYBar vTilde u = B u * plebanskiDet vTilde u := by
    intro u hu; obtain ⟨h1, h2⟩ := hlin u hu
    rw [plebanskiDet_def]; dsimp only [B]; simp only [eulerOp_def] at h1 h2 ⊢
    linear_combination pderivY (pderivYBar vTilde) u * h2 - pderivY (pderivZBar vTilde) u * h1
  have hdivA : pderivY A x = 1 - (pderivY (pderivZ v) x + eulerOp (pderivY (pderivZ v)) x) := by
    dsimp only [A]; rw [pderivY_eq, pderiv_sub (diffAt_proj x 0) hEOZ 0, pderiv_proj,
      ← pderivY_eq, pderivY_eulerOp hU hvZ2 hx]; simp
  have hdivB : pderivZ B x = 1 + (pderivZ (pderivY v) x + eulerOp (pderivZ (pderivY v)) x) := by
    dsimp only [B]; rw [pderivZ_eq, pderiv_add (diffAt_proj x 1) hEOY 1, pderiv_proj,
      ← pderivZ_eq, pderivZ_eulerOp hU hvY2 hx]; simp
  have hdiv_sum : pderivY A x + pderivZ B x = 2 := by
    rw [hdivA, hdivB, eulerOp_def, eulerOp_def]; simp only [pderivY_eq, pderivZ_eq]
    rw [pderiv_comm_on hU hv2 hx 0 1, pderiv_comm_three_right_on hU hv hx 0 0 1,
      pderiv_comm_three_right_on hU hv hx 1 0 1]; ring
  have hdiv := divFormI_eq_two_plebanskiDet hU hvT hx
  rw [divFormI_def] at hdiv
  simp only [pderivY_eq, pderivZ_eq] at hdiv hC1 hC2
  rw [pderiv_congr_on hU hC1 hx 0, pderiv_congr_on hU hC2 hx 1,
    pderiv_mul hA hdet 0, pderiv_mul hB hdet 1] at hdiv
  simp only [← pderivY_eq, ← pderivZ_eq] at hdiv
  dsimp only [A, B] at hdiv hdiv_sum
  linear_combination hdiv - plebanskiDet vTilde x * hdiv_sum

/-! ### Explicit nontrivial nonlinear solution pair -/

/-- Seed nonlinear Plebański solution $v_B(y, z, \bar{y}, \bar{z}) = y \bar{y} + z \bar{z} +
y^2 \bar{z}$. -/
def discreteSeedSol (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 2 + x 1 * x 3 + x 0 ^ 2 * x 3

/-- Pointwise definitional formula for `discreteSeedSol`. -/
lemma discreteSeedSol_def (x : Fin 4 → ℝ) :
    discreteSeedSol x = x 0 * x 2 + x 1 * x 3 + x 0 ^ 2 * x 3 := by rfl

/-- Function-level definitional formula for `discreteSeedSol`. -/
lemma discreteSeedSol_eq :
    discreteSeedSol = fun x : Fin 4 → ℝ ↦ x 0 * x 2 + x 1 * x 3 + x 0 ^ 2 * x 3 := by rfl

/-- Transformed nonlinear Plebański solution
$\tilde{v}(y, z, \bar{y}, \bar{z}) = y \bar{y} + z \bar{z} - y \bar{z}^2 \ln y$. -/
noncomputable def discreteTransformedSol (x : Fin 4 → ℝ) : ℝ :=
  x 0 * x 2 + x 1 * x 3 - x 0 * x 3 ^ 2 * Real.log (x 0)

/-- Pointwise definitional formula for `discreteTransformedSol`. -/
lemma discreteTransformedSol_def (x : Fin 4 → ℝ) :
    discreteTransformedSol x = x 0 * x 2 + x 1 * x 3 - x 0 * x 3 ^ 2 * Real.log (x 0) := by rfl

/-- Function-level definitional formula for `discreteTransformedSol`. -/
lemma discreteTransformedSol_eq :
    discreteTransformedSol =
      fun x : Fin 4 → ℝ ↦ x 0 * x 2 + x 1 * x 3 - x 0 * x 3 ^ 2 * Real.log (x 0) := by rfl

/-- Smoothness of `discreteSeedSol` on `Set.univ`. -/
theorem contDiffOn_discreteSeedSol : ContDiffOn ℝ 3 discreteSeedSol Set.univ := by
  let hp := contDiffOn_proj 3 Set.univ
  rw [discreteSeedSol_eq]
  exact (((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3))).add (((hp 0).pow 2).mul (hp 3))

/-- Smoothness of `discreteTransformedSol` on $\{x \mid 0 < x_0\}$. -/
theorem contDiffOn_discreteTransformedSol :
    ContDiffOn ℝ 3 discreteTransformedSol {x : Fin 4 → ℝ | 0 < x 0} := by
  let hp := contDiffOn_proj 3 {x : Fin 4 → ℝ | 0 < x 0}
  rw [discreteTransformedSol_eq]
  exact (((hp 0).mul (hp 2)).add ((hp 1).mul (hp 3))).sub
    (((hp 0).mul ((hp 3).pow 2)).mul ((hp 0).log fun _ hx ↦ ne_of_gt hx))

private lemma isOpen_posY : IsOpen {x : Fin 4 → ℝ | 0 < x 0} :=
  isOpen_lt continuous_const (continuous_apply 0)

private lemma pderiv_discreteSeedSol (x : Fin 4 → ℝ) :
    pderiv 0 discreteSeedSol x = x 2 + 2 * x 0 * x 3 ∧ pderiv 1 discreteSeedSol x = x 3 ∧
      pderiv 2 discreteSeedSol x = x 0 ∧ pderiv 3 discreteSeedSol x = x 1 + x 0 ^ 2 := by
  let hp := diffAt_proj x
  have hcalc (i : Fin 4) : pderiv i discreteSeedSol x =
      (x 0 * (if 2 = i then 1 else 0) + (if 0 = i then 1 else 0) * x 2) +
        (x 1 * (if 3 = i then 1 else 0) + (if 1 = i then 1 else 0) * x 3) +
        (x 0 ^ 2 * (if 3 = i then 1 else 0) + (2 * x 0 * (if 0 = i then 1 else 0)) * x 3) := by
    rw [discreteSeedSol_eq,
      pderiv_add (((hp 0).fun_mul (hp 2)).fun_add ((hp 1).fun_mul (hp 3)))
        (((hp 0).fun_pow 2).fun_mul (hp 3)) i,
      pderiv_add ((hp 0).fun_mul (hp 2)) ((hp 1).fun_mul (hp 3)) i,
      pderiv_mul (hp 0) (hp 2) i, pderiv_mul (hp 1) (hp 3) i,
      pderiv_mul ((hp 0).fun_pow 2) (hp 3) i, pderiv_sq (hp 0) i,
      pderiv_proj, pderiv_proj, pderiv_proj, pderiv_proj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> [have := hcalc 0; have := hcalc 1; have := hcalc 2; have := hcalc 3]
    <;> simp only [Fin.reduceEq, ↓reduceIte] at this <;> linarith

private lemma pderivBar_discreteTransformedSol {x : Fin 4 → ℝ}
    (hx : x ∈ {u : Fin 4 → ℝ | 0 < u 0}) :
    pderiv 2 discreteTransformedSol x = x 0 ∧
      pderiv 3 discreteTransformedSol x = x 1 - 2 * x 0 * x 3 * Real.log (x 0) := by
  let hp := diffAt_proj x; have hlog := (hp 0).log (ne_of_gt hx)
  have hcalc (i : Fin 4) : pderiv i discreteTransformedSol x =
      (x 0 * (if 2 = i then 1 else 0) + (if 0 = i then 1 else 0) * x 2) +
        (x 1 * (if 3 = i then 1 else 0) + (if 1 = i then 1 else 0) * x 3) -
        (x 0 * x 3 ^ 2 * ((if 0 = i then 1 else 0) / x 0) +
          (x 0 * (2 * x 3 * (if 3 = i then 1 else 0)) + (if 0 = i then 1 else 0) * x 3 ^ 2) *
            Real.log (x 0)) := by
    rw [discreteTransformedSol_eq,
      pderiv_sub (((hp 0).fun_mul (hp 2)).fun_add ((hp 1).fun_mul (hp 3)))
        (((hp 0).fun_mul ((hp 3).fun_pow 2)).fun_mul hlog) i,
      pderiv_add ((hp 0).fun_mul (hp 2)) ((hp 1).fun_mul (hp 3)) i,
      pderiv_mul (hp 0) (hp 2) i, pderiv_mul (hp 1) (hp 3) i,
      pderiv_mul ((hp 0).fun_mul ((hp 3).fun_pow 2)) hlog i,
      pderiv_mul (hp 0) ((hp 3).fun_pow 2) i, pderiv_sq (hp 3) i,
      pderiv_log (hp 0) (ne_of_gt hx) i, pderiv_proj, pderiv_proj, pderiv_proj, pderiv_proj]
  refine ⟨?_, ?_⟩ <;> [have := hcalc 2; have := hcalc 3] <;>
    simp only [Fin.reduceEq, ↓reduceIte, zero_div] at this <;> linarith

private lemma pderiv_pderivBar_discreteTransformedSol {x : Fin 4 → ℝ}
    (hx : x ∈ {u : Fin 4 → ℝ | 0 < u 0}) :
    pderivY (pderivYBar discreteTransformedSol) x = 1 ∧
      pderivZ (pderivYBar discreteTransformedSol) x = 0 ∧
      pderivY (pderivZBar discreteTransformedSol) x = -2 * x 3 * (Real.log (x 0) + 1) ∧
      pderivZ (pderivZBar discreteTransformedSol) x = 1 := by
  let hp := diffAt_proj x; have hlog := (hp 0).log (ne_of_gt hx)
  have h2x := (differentiableAt_const (2 : ℝ)).fun_mul (hp 0)
  have h2 : ∀ u ∈ {u : Fin 4 → ℝ | 0 < u 0}, pderivYBar discreteTransformedSol u = u 0 :=
    fun u hu ↦ (pderivBar_discreteTransformedSol hu).1
  have h3 : ∀ u ∈ {u : Fin 4 → ℝ | 0 < u 0},
      pderivZBar discreteTransformedSol u = u 1 - 2 * u 0 * u 3 * Real.log (u 0) :=
    fun u hu ↦ (pderivBar_discreteTransformedSol hu).2
  have hd3 (i : Fin 4) : pderiv i (pderivZBar discreteTransformedSol) x =
      (if 1 = i then 1 else 0) - (2 * x 0 * x 3 * ((if 0 = i then 1 else 0) / x 0) +
        (2 * x 0 * (if 3 = i then 1 else 0) + 2 * (if 0 = i then 1 else 0) * x 3) *
          Real.log (x 0)) := by
    rw [pderiv_congr_on isOpen_posY h3 hx i,
      pderiv_sub (hp 1) ((h2x.fun_mul (hp 3)).fun_mul hlog) i,
      pderiv_mul (h2x.fun_mul (hp 3)) hlog i, pderiv_mul h2x (hp 3) i,
      pderiv_const_mul 2 (hp 0) i, pderiv_log (hp 0) (ne_of_gt hx) i,
      pderiv_proj, pderiv_proj, pderiv_proj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pderivY_eq, pderiv_congr_on isOpen_posY h2 hx 0, pderiv_proj]; simp
  · rw [pderivZ_eq, pderiv_congr_on isOpen_posY h2 hx 1, pderiv_proj]; simp
  · have h := hd3 0; simp only [Fin.reduceEq, ↓reduceIte] at h
    rw [pderivY_eq, h]; have hx0 : x 0 ≠ 0 := ne_of_gt hx; field_simp [hx0]; ring
  · have h := hd3 1; simp only [Fin.reduceEq, ↓reduceIte, zero_div] at h; rw [pderivZ_eq, h]; ring

/-- Explicit formula for `discreteSym discreteSeedSol`, showing it is nonzero away from
$y \bar{z} = 0$. -/
lemma discreteSym_discreteSeedSol (x : Fin 4 → ℝ) :
    discreteSym discreteSeedSol x = -(x 0 ^ 2 * x 3) := by
  obtain ⟨h0, h1, _, _⟩ := pderiv_discreteSeedSol x
  rw [discreteSym_def, eulerOp_def, discreteSeedSol_def, pderivY_eq, pderivZ_eq, h0, h1]; ring

/-- `discreteSeedSol` solves the Plebański first heavenly equation everywhere on `Set.univ`. -/
theorem isPlebanskiSolOn_discreteSeedSol : IsPlebanskiSolOn discreteSeedSol Set.univ := by
  intro x _; let hp := diffAt_proj x
  have h2 : ∀ u ∈ (Set.univ : Set (Fin 4 → ℝ)), pderivYBar discreteSeedSol u = u 0 :=
    fun u _ ↦ (pderiv_discreteSeedSol u).2.2.1
  have h3 : ∀ u ∈ (Set.univ : Set (Fin 4 → ℝ)), pderivZBar discreteSeedSol u = u 1 + u 0 ^ 2 :=
    fun u _ ↦ (pderiv_discreteSeedSol u).2.2.2
  rw [plebanskiDet_def, pderivY_eq, pderiv_congr_on isOpen_univ h2 (Set.mem_univ x) 0, pderiv_proj,
    pderivZ_eq, pderiv_congr_on isOpen_univ h3 (Set.mem_univ x) 1,
    pderiv_add (hp 1) ((hp 0).fun_pow 2) 1, pderiv_sq (hp 0) 1, pderiv_proj, pderiv_proj,
    pderivY_eq, pderiv_congr_on isOpen_univ h3 (Set.mem_univ x) 0,
    pderiv_add (hp 1) ((hp 0).fun_pow 2) 0, pderiv_sq (hp 0) 0, pderiv_proj, pderiv_proj,
    pderivZ_eq, pderiv_congr_on isOpen_univ h2 (Set.mem_univ x) 1, pderiv_proj]; norm_num

/-- `discreteTransformedSol` solves the Plebański first heavenly equation on
$\{x \mid 0 < x_0\}$. -/
theorem isPlebanskiSolOn_discreteTransformedSol :
    IsPlebanskiSolOn discreteTransformedSol {x : Fin 4 → ℝ | 0 < x 0} := by
  intro x hx; obtain ⟨h20, h21, _, h31⟩ := pderiv_pderivBar_discreteTransformedSol hx
  rw [plebanskiDet_def, h20, h21, h31]; ring

/-- The explicit pair `(discreteSeedSol, discreteTransformedSol)` satisfies the
discrete-transformation linear system Eq. (25) on $\{x \mid 0 < x_0\}$. -/
theorem isDiscreteLinearSystemOn_discretePair :
    IsDiscreteLinearSystemOn discreteSeedSol discreteTransformedSol {x : Fin 4 → ℝ | 0 < x 0} := by
  rw [isDiscreteLinearSystemOn_iff]; intro x hx
  let U : Set (Fin 4 → ℝ) := {u | 0 < u 0}; let hp := diffAt_proj x
  have h2x := (differentiableAt_const (2 : ℝ)).fun_mul (hp 0)
  have hvY : ∀ u ∈ U, pderiv 0 discreteSeedSol u = u 2 + 2 * u 0 * u 3 :=
    fun u _ ↦ (pderiv_discreteSeedSol u).1
  have hvZ : ∀ u ∈ U, pderiv 1 discreteSeedSol u = u 3 := fun u _ ↦ (pderiv_discreteSeedSol u).2.1
  have hEOvY : eulerOp (pderivY discreteSeedSol) x = 2 * x 0 * x 3 := by
    rw [eulerOp_def, pderivY_eq, pderivZ_eq, pderivY_eq, pderiv_congr_on isOpen_posY hvY hx 0,
      pderiv_congr_on isOpen_posY hvY hx 1, pderiv_add (hp 2) (h2x.fun_mul (hp 3)) 0,
      pderiv_add (hp 2) (h2x.fun_mul (hp 3)) 1, pderiv_mul h2x (hp 3) 0, pderiv_mul h2x (hp 3) 1,
      pderiv_const_mul 2 (hp 0) 0, pderiv_const_mul 2 (hp 0) 1,
      pderiv_proj, pderiv_proj, pderiv_proj, pderiv_proj, pderiv_proj, pderiv_proj]
    simp only [Fin.reduceEq, ↓reduceIte]; ring
  have hEOvZ : eulerOp (pderivZ discreteSeedSol) x = 0 := by
    rw [eulerOp_def, pderivY_eq, pderivZ_eq, pderivZ_eq, pderiv_congr_on isOpen_posY hvZ hx 0,
      pderiv_congr_on isOpen_posY hvZ hx 1, pderiv_proj, pderiv_proj]; simp
  obtain ⟨h20, h21, h30, h31⟩ := pderiv_pderivBar_discreteTransformedSol hx
  obtain ⟨h2_pt, h3_pt⟩ := pderivBar_discreteTransformedSol hx
  rw [← pderivYBar_eq] at h2_pt; rw [← pderivZBar_eq] at h3_pt; rw [hEOvY, hEOvZ]; constructor
  · rw [eulerOp_def, h2_pt, h20, h21]; ring
  · rw [eulerOp_def, h3_pt, h30, h31]; ring

/-- The discrete symmetry `discreteSym discreteSeedSol` satisfies the linearized symmetry equation
relative to `discreteSeedSol` on `Set.univ`. -/
theorem isPlebanskiSymmetryOn_discreteSeedSol_discreteSym :
    IsPlebanskiSymmetryOn discreteSeedSol (discreteSym discreteSeedSol) Set.univ :=
  isPlebanskiSymmetryOn_discreteSym isOpen_univ contDiffOn_discreteSeedSol
    isPlebanskiSolOn_discreteSeedSol

/-- The discrete symmetry `discreteSym discreteSeedSol` satisfies the linearized symmetry equation
relative to `discreteTransformedSol` on $\{x \mid 0 < x_0\}$. -/
theorem isPlebanskiSymmetryOn_discreteTransformedSol_discreteSym :
    IsPlebanskiSymmetryOn discreteTransformedSol (discreteSym discreteSeedSol)
      {x : Fin 4 → ℝ | 0 < x 0} :=
  isPlebanskiSymmetryOn_of_isDiscreteLinearSystemOn isOpen_posY
    (contDiffOn_discreteSeedSol.mono (Set.subset_univ _))
    contDiffOn_discreteTransformedSol isDiscreteLinearSystemOn_discretePair

end Papers.arxiv_0903_4440
