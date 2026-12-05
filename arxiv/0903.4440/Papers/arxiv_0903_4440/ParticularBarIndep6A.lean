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
public import Papers.arxiv_0903_4440.HodographGR1GR2
public import Papers.arxiv_0903_4440.IntegralFormAndGR3

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Particular Solutions: Bar-Independent Symmetry $\theta = \theta(y, z)$

Formalizes Subsection 6.1 of `arXiv:0903.4440v1` (`main.tex`,
lines 344--369) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
tracking explicit branch signs `(s_Δ, s_X, s_g)`:
1. Characteristic ratio consistency $\Delta_D / \Delta_\theta = g_D / g_\theta$ and reduction of
   $\Delta_D$ to a function of $(g(\theta, D), \bar{y}, \bar{z})$ (`barProfile_delta_ratio`,
   `barProfile_of_delta_ratio`).
2. Reduction of `IsBarReducedAt` via $e^{\Delta_D} = s_\Delta X_{\bar{y}} / X_{\bar{z}}$ to
   $X_{\bar{y}} J_{\bar{z}} = X_{\bar{z}} J_{\bar{y}}$ for `profileBracket X`
   (`barReduced_iff_profileBracket_signed`, `isBarReducedAt_iff_profileBracket`,
   `literalBarReduced_iff_profileBracket`), integration `profileBracket X = F(X, g)`
   (`profileBracket_eq_comp_implies_jacobian_zero`), reparameterization covariance
   (`profileBracket_reparam`, `profileBracket_reparam_unit`), and the exponential ratio
   `barProfile_exp_delta_div_neg_deriv`.
3. Plebański solution ansatz $v = (s_g g_\theta)^{-1/2} X(g(\theta, D), \bar{y}, \bar{z})$
   (`barAnsatz`), its barred derivatives, the Jacobian identity `barAnsatz_jacobian_identity`,
   `plebanskiDet (barAnsatz s_g X g θ) x = s_g * mongeAmpereSimOp X r`
   (`plebanskiDet_barAnsatz`), and Plebański solution theorems
   (`isPlebanskiSolOn_barAnsatz_of_mongeAmpere`, `isPlebanskiSolOn_barAnsatz_of_profileBracket`).

## Formalization notes

In `main.tex` (`arXiv:0903.4440v1`, lines 344--369):
1. Lines 348 and 353 omit the minus sign in reduced bar-integrability and adopt a single branch
   $e^\Delta = -X_{\bar{y}} / X_{\bar{z}}$; `barReduced_iff_profileBracket_signed` tracks
   `s_Δ` (`s_Δ ^ 2 = 1`), specializing to `IsBarReducedAt` at `s_Δ = 1`
   (`isBarReducedAt_iff_profileBracket`) and the literal line 353 display at `s_Δ = -1`
   (`literalBarReduced_iff_profileBracket`).
2. Line 362 sets `profileBracket X = 1` (`= -mongeAmpereSimOp X`), whereas line 368 uses the
   positive branch $v = g_\theta^{-1/2} X$ (`s_g = 1`), giving `plebanskiDet v = -1`.
   `plebanskiDet_barAnsatz` tracks `s_g` (`s_g ^ 2 = 1`), yielding Plebański solutions both for
   `(mongeAmpereSimOp X = 1, s_g = 1)` (`isPlebanskiSolOn_barAnsatz_of_mongeAmpere`) and for
   `(profileBracket X = 1, s_g = -1)` (`isPlebanskiSolOn_barAnsatz_of_profileBracket`).
3. Line 367 omits the closing parenthesis in `\exp({R+\Delta\over 2}`; the corresponding exponential
   ratio identity $e^{\Delta_D} / (-\Delta_\theta) = (-s_\Delta s_X) X_{\bar{y}}^2 / g_\theta$ is
   proved in `barProfile_exp_delta_div_neg_deriv`.
-/

public section
namespace Papers.arxiv_0903_4440
open scoped Topology ContDiff

private lemma diffAt_proj {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    DifferentiableAt ℝ (fun u : Fin n → ℝ ↦ u j) x := differentiableAt_pi.mp differentiableAt_id j
private lemma diffAt_div {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    DifferentiableAt ℝ (fun u ↦ f u / g u) x := by
  simpa [div_eq_mul_inv] using hf.fun_mul (hg.inv hne)
private lemma diffAt_comp {m n : ℕ} {F : (Fin m → ℝ) → ℝ} {g : (Fin n → ℝ) → Fin m → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (g x)) (hg : ∀ j, DifferentiableAt ℝ (fun u ↦
      g u j) x) : DifferentiableAt ℝ (fun u ↦ F (g u)) x := hF.comp x (differentiableAt_pi.mpr hg)
private lemma diffAt_coord2 {n : ℕ} {a b : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (j : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ coord2 (a u) (b u) j) x := by fin_cases j <;> assumption
private lemma diffAt_coord3 {n : ℕ} {a b c : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x)
    (j : Fin 3) : DifferentiableAt ℝ (fun u ↦ coord3 (a u) (b u) (c u) j) x := by
  fin_cases j <;> assumption
private lemma da_c2 {n : ℕ} {F : (Fin 2 → ℝ) → ℝ} {a b : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (coord2 (a x) (b x))) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) : DifferentiableAt ℝ (fun u ↦ F (coord2 (a u) (b u))) x :=
  diffAt_comp hF (diffAt_coord2 ha hb)
private lemma pderiv_comp_coord2 {n : ℕ} {F : (Fin 2 → ℝ) → ℝ} {a b : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (coord2 (a x) (b x))) (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (i : Fin n) : pderiv i (fun u ↦ F (coord2 (a u) (b u))) x =
      pderiv 0 F (coord2 (a x) (b x)) * pderiv i a x + pderiv 1 F (coord2 (a x) (b x)) *
        pderiv i b x := by rw [pderiv_comp_two hF (diffAt_coord2 ha hb) i]; simp
private lemma pderiv_comp_coord3 {n : ℕ} {F : (Fin 3 → ℝ) → ℝ} {a b c : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hF : DifferentiableAt ℝ F (coord3 (a x) (b x) (c x)))
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x)
    (i : Fin n) : pderiv i (fun u ↦ F (coord3 (a u) (b u) (c u))) x = pderiv 0 F (coord3 (a x)
      (b x) (c x)) * pderiv i a x + pderiv 1 F (coord3 (a x) (b x) (c x)) * pderiv i b x +
      pderiv 2 F (coord3 (a x) (b x) (c x)) * pderiv i c x := by
  rw [pderiv_comp_three hF (diffAt_coord3 ha hb hc) i]; simp
private lemma da_cd1 {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 1 f S) {x : Fin n → ℝ} (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  differentiableAt_of_contDiffOn_open hS le_rfl hf hx
private lemma da_pd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S) {x : Fin n → ℝ} (hx : x ∈ S) (i : Fin n) :
    DifferentiableAt ℝ (pderiv i f) x := differentiableAt_pderiv_of_contDiffOn_open hS hf hx i
private lemma cd_pd {n : ℕ} {f : (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)} {k : ℕ} (hS : IsOpen S)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) f S) (i : Fin n) : ContDiffOn ℝ k (pderiv i f) S :=
  contDiffOn_pderiv_of_open hS (by convert hf using 2; simp [Nat.cast_add]) i

/-! ### Subsection 6.1: Bar-independent symmetry $\theta = \theta(y, z)$ -/
/-- Profile coordinates $(g(\theta, D), \bar{y}, \bar{z})$ for $(\theta, D, \bar{y}, \bar{z})$. -/
def barProfilePt (g : (Fin 2 → ℝ) → ℝ) (q : Fin 4 → ℝ) : Fin 3 → ℝ :=
  coord3 (g (coord2 (q 0) (q 1))) (q 2) (q 3)
lemma barProfilePt_def (g : (Fin 2 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    barProfilePt g q = coord3 (g (coord2 (q 0) (q 1))) (q 2) (q 3) := by rw [barProfilePt]
@[simp] lemma barProfilePt_zero (g : (Fin 2 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    barProfilePt g q 0 = g (coord2 (q 0) (q 1)) := by rw [barProfilePt_def, coord3_zero]
@[simp] lemma barProfilePt_one (g : (Fin 2 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    barProfilePt g q 1 = q 2 := by rw [barProfilePt_def, coord3_one]
@[simp] lemma barProfilePt_two (g : (Fin 2 → ℝ) → ℝ) (q : Fin 4 → ℝ) :
    barProfilePt g q 2 = q 3 := by rw [barProfilePt_def, coord3_two]
/-- 3D Wronskian bracket $J(X) = X_{\bar{y},g} X_{\bar{z}} - X_{\bar{z},g} X_{\bar{y}}$. -/
noncomputable def profileBracket (X : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  pderiv 1 (pderiv 0 X) r * pderiv 2 X r - pderiv 2 (pderiv 0 X) r * pderiv 1 X r
lemma profileBracket_def (X : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    profileBracket X r = pderiv 1 (pderiv 0 X) r * pderiv 2 X r -
      pderiv 2 (pderiv 0 X) r * pderiv 1 X r := by rw [profileBracket]
/-- `profileBracket X r` equals `-mongeAmpereSimOp X r`. -/
lemma profileBracket_eq_neg_mongeAmpereSimOp (X : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    profileBracket X r = -mongeAmpereSimOp X r := by
  rw [profileBracket_def, mongeAmpereSimOp_def]; ring

private lemma pderiv_comp_barProfile {F : (Fin 3 → ℝ) → ℝ} {g : (Fin 2 → ℝ) → ℝ} {q : Fin 4 → ℝ}
    (hF : DifferentiableAt ℝ F (barProfilePt g q)) (hg : DifferentiableAt ℝ g (coord2 (q 0)
    (q 1))) (i : Fin 4) : pderiv i (fun p ↦ F (barProfilePt g p)) q = if i = 0 then pderiv 0 F
      (barProfilePt g q) * pderiv 0 g (coord2 (q 0) (q 1)) else if i = 1 then pderiv 0 F
      (barProfilePt g q) * pderiv 1 g (coord2 (q 0) (q 1)) else if i = 2 then pderiv 1 F
      (barProfilePt g q) else pderiv 2 F (barProfilePt g q) := by
  simp only [barProfilePt] at hF ⊢
  rw [pderiv_comp_coord3 hF (da_c2 hg (diffAt_proj q 0) (diffAt_proj q 1)) (diffAt_proj q 2)
    (diffAt_proj q 3) i, pderiv_comp_coord2 hg (diffAt_proj q 0) (diffAt_proj q 1) i]
  simp only [pderiv_proj]; fin_cases i <;> simp
private lemma diffAt_profileBracket {X : (Fin 3 → ℝ) → ℝ} {W : Set (Fin 3 → ℝ)} (hW : IsOpen W)
    (hX : ContDiffOn ℝ 3 X W) {r : Fin 3 → ℝ} (hr : r ∈ W) :
    DifferentiableAt ℝ (profileBracket X) r := by
  rw [show profileBracket X = fun u ↦ pderiv 1 (pderiv 0 X) u * pderiv 2 X u -
    pderiv 2 (pderiv 0 X) u * pderiv 1 X u from funext (profileBracket_def X)]
  have d k := da_pd hW (cd_pd (k := 2) hW hX 0) hr k
  have e k := da_pd hW (hX.of_le (by norm_num)) hr k
  exact ((d 1).fun_mul (e 2)).fun_sub ((d 2).fun_mul (e 1))

/-- Functional dependence `profileBracket X u = F(X u, u 0)` on open `W` (line 362) automatically
solves the compatibility condition $X_{\bar{y}} J_{\bar{z}} = X_{\bar{z}} J_{\bar{y}}$. -/
theorem profileBracket_eq_comp_implies_jacobian_zero {X : (Fin 3 → ℝ) → ℝ}
    {F : (Fin 2 → ℝ) → ℝ} {W : Set (Fin 3 → ℝ)} (hW : IsOpen W) (hX : ContDiffOn ℝ 1 X W)
    {r : Fin 3 → ℝ} (hr : r ∈ W) (hF : DifferentiableAt ℝ F (coord2 (X r) (r 0)))
    (hJ : ∀ u ∈ W, profileBracket X u = F (coord2 (X u) (u 0))) :
    pderiv 1 X r * pderiv 2 (profileBracket X) r =
      pderiv 2 X r * pderiv 1 (profileBracket X) r := by
  have hXd := da_cd1 hW hX hr
  have h1 := pderiv_congr_on hW hJ hr 1
  have h2 := pderiv_congr_on hW hJ hr 2
  rw [pderiv_comp_coord2 hF hXd (diffAt_proj r 0) 1, pderiv_proj] at h1
  rw [pderiv_comp_coord2 hF hXd (diffAt_proj r 0) 2, pderiv_proj] at h2
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero] at h1 h2
  rw [h1, h2]
  ring

/-- Reparameterization covariance under $X \mapsto Y(X, g)$ (line 364):
`profileBracket (Y(X, g)) r = Y_X(X r, g)^2 * profileBracket X r`. -/
theorem profileBracket_reparam {X : (Fin 3 → ℝ) → ℝ} {Y : (Fin 2 → ℝ) → ℝ}
    {W : Set (Fin 3 → ℝ)} {M : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hM : IsOpen M)
    (hX : ContDiffOn ℝ 2 X W) (hY : ContDiffOn ℝ 2 Y M)
    (hWM : ∀ u ∈ W, coord2 (X u) (u 0) ∈ M) {r : Fin 3 → ℝ} (hr : r ∈ W) :
    profileBracket (fun u ↦ Y (coord2 (X u) (u 0))) r =
      pderiv 0 Y (coord2 (X r) (r 0)) ^ 2 * profileBracket X r := by
  let q := coord2 (X r) (r 0)
  have hXd := differentiableAt_of_contDiffOn_two hW hX hr
  have hYd := differentiableAt_of_contDiffOn_two hM hY (hWM r hr)
  have hY0d := da_pd hM hY (hWM r hr) 0
  have hY1d := da_pd hM hY (hWM r hr) 1
  have hfirst {u : Fin 3 → ℝ} (hu : u ∈ W) (i : Fin 3) :
      pderiv i (fun w ↦ Y (coord2 (X w) (w 0))) u =
        pderiv 0 Y (coord2 (X u) (u 0)) * pderiv i X u +
          pderiv 1 Y (coord2 (X u) (u 0)) * (if (0 : Fin 3) = i then 1 else 0) := by
    rw [pderiv_comp_coord2 (differentiableAt_of_contDiffOn_two hM hY (hWM u hu))
      (differentiableAt_of_contDiffOn_two hW hX hu) (diffAt_proj u 0) i, pderiv_proj]
  have h0k (k : Fin 3) (hk : k = 1 ∨ k = 2) :
      pderiv k (pderiv 0 (fun w ↦ Y (coord2 (X w) (w 0)))) r =
        (pderiv 0 (pderiv 0 Y) q * pderiv k X r) * pderiv 0 X r +
          pderiv 0 Y q * pderiv k (pderiv 0 X) r +
          pderiv 0 (pderiv 1 Y) q * pderiv k X r := by
    have h0eq : ∀ u ∈ W, pderiv 0 (fun w ↦ Y (coord2 (X w) (w 0))) u =
        pderiv 0 Y (coord2 (X u) (u 0)) * pderiv 0 X u + pderiv 1 Y (coord2 (X u) (u 0)) :=
      fun u hu ↦ by simpa using hfirst hu 0
    have hc0 := da_c2 hY0d hXd (diffAt_proj r 0)
    have hc1 := da_c2 hY1d hXd (diffAt_proj r 0)
    rw [pderiv_congr_on hW h0eq hr k, pderiv_add (hc0.fun_mul (da_pd hW hX hr 0)) hc1 k,
      pderiv_mul hc0 (da_pd hW hX hr 0) k, pderiv_comp_coord2 hY0d hXd (diffAt_proj r 0) k,
      pderiv_comp_coord2 hY1d hXd (diffAt_proj r 0) k, pderiv_proj]
    rcases hk with rfl | rfl <;> simp [q] <;> ring
  rw [profileBracket_def, profileBracket_def, h0k 1 (Or.inl rfl), h0k 2 (Or.inr rfl),
    hfirst hr 1, hfirst hr 2]
  simp only [Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, q]
  ring

/-- Unit normalization via $X \mapsto Y(X, g)$ (line 364): when `profileBracket X r = F(X r, g)`
and $Y_X(X r, g)^2 F(X r, g) = 1$, the transformed profile has `profileBracket = 1`. -/
theorem profileBracket_reparam_unit {X : (Fin 3 → ℝ) → ℝ} {Y F : (Fin 2 → ℝ) → ℝ}
    {W : Set (Fin 3 → ℝ)} {M : Set (Fin 2 → ℝ)} (hW : IsOpen W) (hM : IsOpen M)
    (hX : ContDiffOn ℝ 2 X W) (hY : ContDiffOn ℝ 2 Y M)
    (hWM : ∀ u ∈ W, coord2 (X u) (u 0) ∈ M) {r : Fin 3 → ℝ} (hr : r ∈ W)
    (hJ : profileBracket X r = F (coord2 (X r) (r 0)))
    (hnorm : pderiv 0 Y (coord2 (X r) (r 0)) ^ 2 * F (coord2 (X r) (r 0)) = 1) :
    profileBracket (fun u ↦ Y (coord2 (X u) (u 0))) r = 1 := by
  rw [profileBracket_reparam hW hM hX hY hWM hr, hJ, hnorm]

section BarProfile
variable {Δ_D : (Fin 4 → ℝ) → ℝ} {X : (Fin 3 → ℝ) → ℝ} {g : (Fin 2 → ℝ) → ℝ}
variable {Q : Set (Fin 4 → ℝ)} {W : Set (Fin 3 → ℝ)} {G : Set (Fin 2 → ℝ)}

/-- Forward ratio consistency (lines 349--351): if $\Delta_D(p) = F(g(\theta, D), \bar{y}, \bar{z})$
on open `Q`, then $\Delta_D$ satisfies $(\Delta_D)_D g_\theta = g_D (\Delta_D)_\theta$. -/
theorem barProfile_delta_ratio {F : (Fin 3 → ℝ) → ℝ} (hQ : IsOpen Q) (hW : IsOpen W)
    (hG : IsOpen G) (hF : ContDiffOn ℝ 1 F W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ}
    (hq : q ∈ Q) (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W)
    (hΔeq : ∀ p ∈ Q, Δ_D p = F (barProfilePt g p)) :
    pderiv 1 Δ_D q * pderiv 0 g (coord2 (q 0) (q 1)) =
      pderiv 1 g (coord2 (q 0) (q 1)) * pderiv 0 Δ_D q := by
  have hFd := da_cd1 hW hF hrW
  have hgd := da_cd1 hG hg hqG
  rw [pderiv_congr_on hQ hΔeq hq 1, pderiv_congr_on hQ hΔeq hq 0,
    pderiv_comp_barProfile hFd hgd 1, pderiv_comp_barProfile hFd hgd 0]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

/-- Characteristic reduction (lines 349--351): writing $\Delta_D(p) = \tilde{F}(g(\theta, D), D,
\bar{y}, \bar{z})$ on open `Q`, the ratio relation $(\Delta_D)_D g_\theta = g_D (\Delta_D)_\theta$
with $g_\theta \neq 0$ forces $\tilde{F}_D = 0$, so $\Delta_D$ depends only on $(g, \bar{y},
\bar{z})$.
-/
theorem barProfile_of_delta_ratio {F_tilde : (Fin 4 → ℝ) → ℝ} {V : Set (Fin 4 → ℝ)}
    (hQ : IsOpen Q) (hV : IsOpen V) (hG : IsOpen G) (hF : ContDiffOn ℝ 1 F_tilde V)
    (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ} (hq : q ∈ Q) (hqG : coord2 (q 0) (q 1) ∈ G)
    (hqV : vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3) ∈ V)
    (hΔeq : ∀ p ∈ Q, Δ_D p = F_tilde (vec4 (g (coord2 (p 0) (p 1))) (p 1) (p 2) (p 3)))
    (hratio : pderiv 1 Δ_D q * pderiv 0 g (coord2 (q 0) (q 1)) =
      pderiv 1 g (coord2 (q 0) (q 1)) * pderiv 0 Δ_D q)
    (hg0 : pderiv 0 g (coord2 (q 0) (q 1)) ≠ 0) :
    pderiv 1 F_tilde (vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3)) = 0 := by
  have hFd := da_cd1 hV hF hqV
  have hgd := da_cd1 hG hg hqG
  have hgc := da_c2 hgd (diffAt_proj q 0) (diffAt_proj q 1)
  have hvec (j : Fin 4) : DifferentiableAt ℝ (fun p ↦ vec4 (g (coord2 (p 0) (p 1)))
      (p 1) (p 2) (p 3) j) q := by
    fin_cases j
    · exact hgc
    · exact diffAt_proj q 1
    · exact diffAt_proj q 2
    · exact diffAt_proj q 3
  have hpd (i : Fin 4) : pderiv i Δ_D q =
      pderiv 0 F_tilde (vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3)) *
        pderiv i (fun p ↦ g (coord2 (p 0) (p 1))) q +
      pderiv 1 F_tilde (vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3)) *
        (if (1 : Fin 4) = i then 1 else 0) +
      pderiv 2 F_tilde (vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3)) *
        (if (2 : Fin 4) = i then 1 else 0) +
      pderiv 3 F_tilde (vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3)) *
        (if (3 : Fin 4) = i then 1 else 0) := by
    rw [pderiv_congr_on hQ hΔeq hq i, pderiv_comp_four hFd hvec i]
    simp only [vec4_zero, vec4_one, vec4_two, vec4_three, pderiv_proj]
  have h0 := hpd 0
  have h1 := hpd 1
  rw [pderiv_comp_coord2 hgd (diffAt_proj q 0) (diffAt_proj q 1) 0, pderiv_proj, pderiv_proj] at h0
  rw [pderiv_comp_coord2 hgd (diffAt_proj q 0) (diffAt_proj q 1) 1, pderiv_proj, pderiv_proj] at h1
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero] at h0 h1
  rw [h0, h1] at hratio
  have hmul : pderiv 1 F_tilde (vec4 (g (coord2 (q 0) (q 1))) (q 1) (q 2) (q 3)) *
      pderiv 0 g (coord2 (q 0) (q 1)) = 0 := by linear_combination hratio
  exact (mul_eq_zero.mp hmul).resolve_right hg0

/-- Line 367 identity: when $e^{\Delta_D} = s_\Delta X_{\bar{y}} / X_{\bar{z}}$ and
`profileBracket X (barProfilePt g q) = s_X` with $s_\Delta^2 = s_X^2 = 1$,
$\exp(\Delta_D) / (-\Delta_\theta) = (-s_\Delta s_X) X_{\bar{y}}^2 / g_\theta$. -/
theorem barProfile_exp_delta_div_neg_deriv {s_Δ s_X : ℝ} (hQ : IsOpen Q) (hW : IsOpen W)
    (hG : IsOpen G) (hX : ContDiffOn ℝ 2 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ}
    (hq : q ∈ Q) (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W)
    (hsΔ : s_Δ ^ 2 = 1) (hsX : s_X ^ 2 = 1) (hg0 : pderiv 0 g (coord2 (q 0) (q 1)) ≠ 0)
    (hX1 : pderiv 1 X (barProfilePt g q) ≠ 0) (hX2 : pderiv 2 X (barProfilePt g q) ≠ 0)
    (hpos : 0 < s_Δ * (pderiv 1 X (barProfilePt g q) / pderiv 2 X (barProfilePt g q)))
    (hΔeq : ∀ p ∈ Q, Δ_D p =
      Real.log (s_Δ * (pderiv 1 X (barProfilePt g p) / pderiv 2 X (barProfilePt g p))))
    (hJ : profileBracket X (barProfilePt g q) = s_X) :
    Real.exp (Δ_D q) / (-pderiv 0 Δ_D q) =
      (-s_Δ * s_X) * (pderiv 1 X (barProfilePt g q) ^ 2 / pderiv 0 g (coord2 (q 0) (q 1))) := by
  let r := barProfilePt g q
  let G0 : (Fin 3 → ℝ) → ℝ := fun u ↦ s_Δ * (pderiv 1 X u / pderiv 2 X u)
  let F : (Fin 3 → ℝ) → ℝ := fun u ↦ Real.log (G0 u)
  have hX1d := da_pd hW hX hrW 1
  have hX2d := da_pd hW hX hrW 2
  have hG0d : DifferentiableAt ℝ G0 r := (diffAt_div hX1d hX2d hX2).const_mul s_Δ
  have hFd : DifferentiableAt ℝ F r := hG0d.log hpos.ne'
  have hgd := da_cd1 hG hg hqG
  have hΔ0 : pderiv 0 Δ_D q = pderiv 0 F r * pderiv 0 g (coord2 (q 0) (q 1)) := by
    rw [pderiv_congr_on hQ hΔeq hq 0,
      pderiv_comp_barProfile hFd hgd 0]
    simp only [↓reduceIte, r]
  have hF0 : pderiv 0 F r = s_X / (pderiv 1 X r * pderiv 2 X r) := by
    have hG00 : pderiv 0 G0 r = s_Δ * s_X / pderiv 2 X r ^ 2 := by
      rw [show G0 = fun u ↦ s_Δ * (pderiv 1 X u / pderiv 2 X u) from rfl,
        pderiv_const_mul s_Δ (diffAt_div hX1d hX2d hX2) 0, pderiv_div hX1d hX2d hX2 0,
        pderiv_comm_on hW hX hrW 0 1, pderiv_comm_on hW hX hrW 0 2]
      dsimp only [r]
      rw [← hJ, profileBracket_def]
      ring
    have hsΔ_ne : s_Δ ≠ 0 := fun h ↦ by simp [h] at hsΔ
    rw [show F = fun u ↦ Real.log (G0 u) from rfl, pderiv_log hG0d hpos.ne' 0, hG00]
    dsimp only [G0, r]
    field_simp [hsΔ_ne, hX1, hX2]
  have hsX_ne : s_X ≠ 0 := fun h ↦ by simp [h] at hsX
  rw [hΔeq q hq, Real.exp_log hpos, hΔ0, hF0]
  dsimp only [r] at hX1 hX2 ⊢
  field_simp [hsX_ne, hg0, hX1, hX2]
  ring_nf
  rw [hsX]
  ring

private lemma barProfile_pderiv_zero_bar {s_Δ : ℝ} (hQ : IsOpen Q) (hW : IsOpen W) (hG : IsOpen G)
    (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ} (hq : q ∈ Q)
    (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W) (hpos : 0 < s_Δ * (pderiv 1 X
      (barProfilePt g q) / pderiv 2 X (barProfilePt g q))) (f : (Fin 4 → ℝ) → ℝ) (k : Fin 3)
    (hk : k = 1 ∨ k = 2) (hF : ∀ p ∈ Q, 0 < s_Δ * (pderiv 1 X (barProfilePt g p) / pderiv 2 X
      (barProfilePt g p)) → f p = s_Δ * (pderiv k X (barProfilePt g p) / pderiv (if k = 1 then 2
      else 1) X (barProfilePt g p))) : pderiv 0 (pderiv k.succ f) q = (if k = 2 then -s_Δ else s_Δ)
      * pderiv 0 g (coord2 (q 0) (q 1)) * pderiv k (fun u ↦ profileBracket X u / pderiv (if k = 1
      then 2 else 1) X u ^ 2) (barProfilePt g q) := by
  have hX2 := hX.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hm := differentiableAt_pi.mpr (diffAt_coord2 (diffAt_proj q 0) (diffAt_proj q 1))
  have hbp := differentiableAt_pi.mpr (diffAt_coord3 ((da_cd1 hG hg hqG).comp q hm)
    (diffAt_proj q 2) (diffAt_proj q 3))
  have hdc (j : Fin 3) := ((da_pd hW hX2 hrW j).comp q hbp).continuousAt
  obtain ⟨Q₀, hs, hQ₀, hq0⟩ := mem_nhds_iff.mp (Filter.inter_mem (hQ.mem_nhds hq)
    (Filter.inter_mem (hm.continuousAt.preimage_mem_nhds (hG.mem_nhds hqG)) (Filter.inter_mem
      (hbp.continuousAt.preimage_mem_nhds (hW.mem_nhds hrW)) ((continuousAt_const.mul ((hdc 1).div
        (hdc 2) (fun h ↦ lt_irrefl (0 : ℝ) (by simp_all [barProfilePt])))).eventually
        (lt_mem_nhds hpos)))))
  let d : Fin 3 := if k = 1 then 2 else 1; let F := fun u ↦ s_Δ * (pderiv k X u / pderiv d X u)
  let Wd := W ∩ {u | pderiv d X u ≠ 0}; have hXc := cd_pd (k := 2) hW hX
  have hWd : IsOpen Wd := (hXc d).continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hFd : ContDiffOn ℝ 2 F Wd := contDiffOn_const.mul (((hXc k).mono Set.inter_subset_left).div
    ((hXc d).mono Set.inter_subset_left) fun _ h ↦ h.2)
  have hne : ∀ p ∈ Q₀, pderiv d X (barProfilePt g p) ≠ 0 := fun p hp h0 ↦ lt_irrefl (0 : ℝ)
    (by have hp0 := (hs hp).2.2.2; rcases hk with rfl | rfl <;> simp_all [d])
  have hpk : ∀ p ∈ Q₀, pderiv k.succ f p = pderiv k F (barProfilePt g p) := fun p hp ↦ by
    rw [pderiv_congr_on hQ₀ (fun u hu ↦ hF u (hs hu).1 (hs hu).2.2.2) hp k.succ,
      pderiv_comp_barProfile (differentiableAt_of_contDiffOn_two hWd hFd
      ⟨(hs hp).2.2.1, hne p hp⟩) (da_cd1 hG hg (hs hp).2.1) k.succ]
    rcases hk with rfl | rfl <;> simp
  have h0F (u) (hu : u ∈ Wd) : pderiv 0 F u = (if k = 2 then -s_Δ else s_Δ) *
      (profileBracket X u / pderiv d X u ^ 2) := by
    have hdk := da_pd hW hX2 hu.1 k; have hdd := da_pd hW hX2 hu.1 d
    rw [pderiv_const_mul s_Δ (diffAt_div hdk hdd hu.2) 0, pderiv_div hdk hdd hu.2 0,
      pderiv_comm_on hW hX2 hu.1 0 k, pderiv_comm_on hW hX2 hu.1 0 d, profileBracket_def]
    rcases hk with rfl | rfl <;> simp only [Fin.reduceEq, ↓reduceIte, d] <;> ring
  rw [pderiv_congr_on hQ₀ hpk hq0 0, pderiv_comp_barProfile (da_pd hWd hFd ⟨hrW, hne q hq0⟩ k)
    (da_cd1 hG hg hqG) 0]
  simp only [↓reduceIte, pderiv_comm_on hWd hFd ⟨hrW, hne q hq0⟩ 0 k, pderiv_congr_on hWd h0F
    ⟨hrW, hne q hq0⟩ k, pderiv_const_mul _ (diffAt_div (diffAt_profileBracket hW hX hrW)
      ((da_pd hW hX2 hrW d).fun_pow 2) (pow_ne_zero 2 (hne q hq0))) k]; ring

/-- Line 358 LHS expansion for $e^{\Delta_D} = s_\Delta X_{\bar{y}}/X_{\bar{z}}$, $s_\Delta^2=1$. -/
theorem barReducedLHS_of_barProfile {s_Δ : ℝ} (hQ : IsOpen Q) (hW : IsOpen W) (hG : IsOpen G)
    (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ} (hq : q ∈ Q)
    (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W) (hsΔ : s_Δ ^ 2 = 1) (hpos : 0 < s_Δ
      * (pderiv 1 X (barProfilePt g q) / pderiv 2 X (barProfilePt g q))) (hΔeq : ∀ p ∈ Q, Δ_D p =
      Real.log (s_Δ * (pderiv 1 X (barProfilePt g p) / pderiv 2 X (barProfilePt g p)))) :
    barReducedLHS Δ_D q = -pderiv 0 g (coord2 (q 0) (q 1)) * (pderiv 1 X (barProfilePt g q) /
      pderiv 2 X (barProfilePt g q)) ^ 3 * pderiv 2 (fun u ↦ profileBracket X u /
      pderiv 1 X u ^ 2) (barProfilePt g q) := by
  have h03 := barProfile_pderiv_zero_bar hQ hW hG hX hg hq hqG hrW hpos (fun p ↦ Real.exp (-Δ_D p))
    2 (Or.inr rfl) fun p hp hp0 ↦ by rw [hΔeq p hp, Real.exp_neg, Real.exp_log hp0, mul_inv,
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hsΔ), inv_div]; simp
  rw [barReducedLHS_def, show (3 : Fin 4) = (2 : Fin 3).succ from rfl, h03, show 3 * Δ_D q =
    (3 : ℕ) * Δ_D q by norm_num, Real.exp_nat_mul, hΔeq q hq, Real.exp_log hpos, mul_pow,
    show s_Δ ^ 3 = s_Δ * s_Δ ^ 2 by ring, hsΔ, mul_one]
  simp only [Fin.reduceEq, ↓reduceIte]; ring_nf; rw [hsΔ]; ring
/-- Line 358 RHS derivative $(e^{\Delta_D})_{\theta,\bar{y}}$. -/
theorem pderiv_zero_pderiv_two_exp_of_barProfile {s_Δ : ℝ} (hQ : IsOpen Q) (hW : IsOpen W)
    (hG : IsOpen G) (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ}
    (hq : q ∈ Q) (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W) (hpos : 0 < s_Δ *
      (pderiv 1 X (barProfilePt g q) / pderiv 2 X (barProfilePt g q))) (hΔeq : ∀ p ∈ Q, Δ_D p =
      Real.log (s_Δ * (pderiv 1 X (barProfilePt g p) / pderiv 2 X (barProfilePt g p)))) :
    pderiv 0 (pderiv 2 (fun p ↦ Real.exp (Δ_D p))) q = s_Δ * pderiv 0 g (coord2 (q 0) (q 1)) *
      pderiv 1 (fun u ↦ profileBracket X u / pderiv 2 X u ^ 2) (barProfilePt g q) := by
  have h02 := barProfile_pderiv_zero_bar hQ hW hG hX hg hq hqG hrW hpos (fun p ↦ Real.exp (Δ_D p))
    1 (Or.inl rfl) fun p hp hp0 ↦ by rw [hΔeq p hp, Real.exp_log hp0]; simp
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, h02]; simp only [Fin.reduceEq, ↓reduceIte]
/-- `barReducedRHS` expansion for $e^{\Delta_D} = s_\Delta X_{\bar{y}} / X_{\bar{z}}$. -/
theorem barReducedRHS_of_barProfile {s_Δ : ℝ} (hQ : IsOpen Q) (hW : IsOpen W) (hG : IsOpen G)
    (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ} (hq : q ∈ Q)
    (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W) (hpos : 0 < s_Δ * (pderiv 1 X
      (barProfilePt g q) / pderiv 2 X (barProfilePt g q))) (hΔeq : ∀ p ∈ Q, Δ_D p = Real.log (s_Δ *
      (pderiv 1 X (barProfilePt g p) / pderiv 2 X (barProfilePt g p)))) : barReducedRHS Δ_D q =
      -s_Δ * pderiv 0 g (coord2 (q 0) (q 1)) * pderiv 1 (fun u ↦ profileBracket X u / pderiv 2 X u
      ^ 2) (barProfilePt g q) := by
  rw [barReducedRHS_def, pderiv_zero_pderiv_two_exp_of_barProfile hQ hW hG hX hg hq hqG hrW hpos
    hΔeq]; ring
/-- Signed reduction of bar-integrability to $X_{\bar{y}} J_{\bar{z}} = X_{\bar{z}} J_{\bar{y}}$. -/
theorem barReduced_iff_profileBracket_signed {s_Δ : ℝ} (hQ : IsOpen Q) (hW : IsOpen W)
    (hG : IsOpen G) (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ}
    (hq : q ∈ Q) (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W) (hsΔ : s_Δ ^ 2 = 1)
    (hg0 : pderiv 0 g (coord2 (q 0) (q 1)) ≠ 0) (hpos : 0 < s_Δ * (pderiv 1 X (barProfilePt g q) /
      pderiv 2 X (barProfilePt g q))) (hΔeq : ∀ p ∈ Q, Δ_D p = Real.log (s_Δ * (pderiv 1 X
      (barProfilePt g p) / pderiv 2 X (barProfilePt g p)))) :
    (barReducedLHS Δ_D q = s_Δ * barReducedRHS Δ_D q) ↔ pderiv 1 X (barProfilePt g q) *
      pderiv 2 (profileBracket X) (barProfilePt g q) = pderiv 2 X (barProfilePt g q) *
      pderiv 1 (profileBracket X) (barProfilePt g q) := by
  let r := barProfilePt g q; have hX2 := hX.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  have hr1 : pderiv 1 X r ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, zero_div, mul_zero] at hpos)
  have hr2 : pderiv 2 X r ≠ 0 := fun h ↦ lt_irrefl (0 : ℝ) (by rwa [h, div_zero, mul_zero] at hpos)
  have hdiv (k d : Fin 3) (hd : pderiv d X r ≠ 0) : pderiv k (fun u ↦ profileBracket X u /
      pderiv d X u ^ 2) r = (pderiv k (profileBracket X) r * pderiv d X r ^ 2 - profileBracket X r *
        (2 * pderiv d X r * pderiv k (pderiv d X) r)) / pderiv d X r ^ 4 := by
    rw [pderiv_div (diffAt_profileBracket hW hX hrW) ((da_pd hW hX2 hrW d).fun_pow 2)
      (pow_ne_zero 2 hd) k, pderiv_sq (da_pd hW hX2 hrW d) k]; ring
  rw [← sub_eq_zero, show barReducedLHS Δ_D q - s_Δ * barReducedRHS Δ_D q = -(pderiv 0 g
    (coord2 (q 0) (q 1)) / pderiv 2 X r ^ 3) * (pderiv 1 X r * pderiv 2 (profileBracket X) r -
      pderiv 2 X r * pderiv 1 (profileBracket X) r) from by
    dsimp only [r] at hr1 hr2 hdiv ⊢
    rw [barReducedLHS_of_barProfile hQ hW hG hX hg hq hqG hrW hsΔ hpos hΔeq,
      barReducedRHS_of_barProfile hQ hW hG hX hg hq hqG hrW hpos hΔeq, hdiv 2 1 hr1, hdiv 1 2 hr2,
      pderiv_comm_on hW hX2 hrW 2 1]
    field_simp [hr1, hr2]; ring_nf; rw [hsΔ]; ring, mul_eq_zero, ← sub_eq_zero]
  dsimp only [r] at hr2 ⊢; simp [hg0, hr2, sub_eq_zero]
/-- Consistent branch $e^{\Delta_D} = X_{\bar{y}}/X_{\bar{z}}$ reduces `IsBarReducedAt`. -/
theorem isBarReducedAt_iff_profileBracket (hQ : IsOpen Q) (hW : IsOpen W) (hG : IsOpen G)
    (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ} (hq : q ∈ Q)
    (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W)
    (hg0 : pderiv 0 g (coord2 (q 0) (q 1)) ≠ 0) (hpos : 0 < pderiv 1 X (barProfilePt g q) /
      pderiv 2 X (barProfilePt g q)) (hΔeq : ∀ p ∈ Q, Δ_D p = Real.log (pderiv 1 X
      (barProfilePt g p) / pderiv 2 X (barProfilePt g p))) : IsBarReducedAt Δ_D q ↔
      pderiv 1 X (barProfilePt g q) * pderiv 2 (profileBracket X) (barProfilePt g q) =
        pderiv 2 X (barProfilePt g q) * pderiv 1 (profileBracket X) (barProfilePt g q) := by
  simpa only [one_mul, isBarReducedAt_iff] using barReduced_iff_profileBracket_signed (s_Δ := 1)
    hQ hW hG hX hg hq hqG hrW (by norm_num) hg0 (by simpa only [one_mul] using hpos)
    (fun p hp ↦ by simpa only [one_mul] using hΔeq p hp)
/-- Literal line 353 branch $e^{\Delta_D} = -X_{\bar{y}}/X_{\bar{z}}$ ($s_\Delta = -1$). -/
theorem literalBarReduced_iff_profileBracket (hQ : IsOpen Q) (hW : IsOpen W) (hG : IsOpen G)
    (hX : ContDiffOn ℝ 3 X W) (hg : ContDiffOn ℝ 1 g G) {q : Fin 4 → ℝ} (hq : q ∈ Q)
    (hqG : coord2 (q 0) (q 1) ∈ G) (hrW : barProfilePt g q ∈ W) (hg0 : pderiv 0 g
      (coord2 (q 0) (q 1)) ≠ 0) (hpos : 0 < -(pderiv 1 X (barProfilePt g q) / pderiv 2 X
      (barProfilePt g q))) (hΔeq : ∀ p ∈ Q, Δ_D p = Real.log (-(pderiv 1 X (barProfilePt g p) /
      pderiv 2 X (barProfilePt g p)))) : (barReducedLHS Δ_D q = pderiv 0 (pderiv 2 (fun p ↦
      Real.exp (Δ_D p))) q) ↔ pderiv 1 X (barProfilePt g q) * pderiv 2 (profileBracket X)
      (barProfilePt g q) = pderiv 2 X (barProfilePt g q) * pderiv 1 (profileBracket X)
      (barProfilePt g q) := by
  simpa only [barReducedRHS_def, neg_one_mul, neg_neg] using barReduced_iff_profileBracket_signed
    (s_Δ := -1) hQ hW hG hX hg hq hqG hrW (by norm_num) hg0
    (by simpa only [neg_one_mul] using hpos)
    (fun p hp ↦ by simpa only [neg_one_mul] using hΔeq p hp)

end BarProfile

/-! ### Lines 365--369: Plebański solution verification -/
/-- Logarithmic similarity variable $D = \ln(z / y)$ on `Fin 4 → ℝ`. -/
noncomputable def simLogD (x : Fin 4 → ℝ) : ℝ := Real.log (x 1 / x 0)
lemma simLogD_def (x : Fin 4 → ℝ) : simLogD x = Real.log (x 1 / x 0) := by rw [simLogD]
/-- Pair $(\theta(y, z), \ln(z / y))$ entering $g(\theta, D)$ in Subsection 6.1. -/
noncomputable def barSimCoords (θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 2 → ℝ :=
  coord2 (θ (coord2 (x 0) (x 1))) (simLogD x)
lemma barSimCoords_def (θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSimCoords θ x = coord2 (θ (coord2 (x 0) (x 1))) (simLogD x) := by rw [barSimCoords]
@[simp] lemma barSimCoords_zero (θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSimCoords θ x 0 = θ (coord2 (x 0) (x 1)) := by rw [barSimCoords_def, coord2_zero]
@[simp] lemma barSimCoords_one (θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSimCoords θ x 1 = simLogD x := by rw [barSimCoords_def, coord2_one]
/-- Three-variable argument $(g(\theta(y,z), \ln(z/y)), \bar{y}, \bar{z})$ for `X`. -/
noncomputable def barSolProfilePt (g θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  coord3 (g (barSimCoords θ x)) (x 2) (x 3)
lemma barSolProfilePt_def (g θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSolProfilePt g θ x = coord3 (g (barSimCoords θ x)) (x 2) (x 3) := by rw [barSolProfilePt]
@[simp] lemma barSolProfilePt_zero (g θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSolProfilePt g θ x 0 = g (barSimCoords θ x) := by rw [barSolProfilePt_def, coord3_zero]
@[simp] lemma barSolProfilePt_one (g θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSolProfilePt g θ x 1 = x 2 := by rw [barSolProfilePt_def, coord3_one]
@[simp] lemma barSolProfilePt_two (g θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barSolProfilePt g θ x 2 = x 3 := by rw [barSolProfilePt_def, coord3_two]
/-- Plebański solution ansatz $v = (s_g g_\theta)^{-1/2} X(g(\theta, D), \bar{y}, \bar{z})$. -/
noncomputable def barAnsatz (s_g : ℝ) (X : (Fin 3 → ℝ) → ℝ) (g θ : (Fin 2 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ * X (barSolProfilePt g θ x)
lemma barAnsatz_def (s_g : ℝ) (X : (Fin 3 → ℝ) → ℝ) (g θ : (Fin 2 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    barAnsatz s_g X g θ x = (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ *
      X (barSolProfilePt g θ x) := by rw [barAnsatz]
/-- Function-level definitional formula for `barAnsatz`. -/
lemma barAnsatz_eq (s_g : ℝ) (X : (Fin 3 → ℝ) → ℝ) (g θ : (Fin 2 → ℝ) → ℝ) : barAnsatz s_g X g θ =
    fun x ↦ (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ * X (barSolProfilePt g θ x) :=
  funext (barAnsatz_def s_g X g θ)

private lemma diffAt_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) :
    DifferentiableAt ℝ simLogD x :=
  (diffAt_div (diffAt_proj x 1) (diffAt_proj x 0) hx.1.ne').log (div_pos hx.2 hx.1).ne'
private lemma pderiv_simLogD {x : Fin 4 → ℝ} (hx : x ∈ simDomain) (i : Fin 4) :
    pderiv i simLogD x = if i = 0 then -(x 0)⁻¹ else if i = 1 then (x 1)⁻¹ else 0 := by
  rw [show simLogD = fun u : Fin 4 → ℝ ↦ Real.log (u 1 / u 0) from rfl, pderiv_log (diffAt_div
    (diffAt_proj x 1) (diffAt_proj x 0) hx.1.ne') (div_pos hx.2 hx.1).ne' i, pderiv_div
    (diffAt_proj x 1) (diffAt_proj x 0) hx.1.ne' i, pderiv_proj, pderiv_proj]
  have hx0 := hx.1.ne'; have hx1 := hx.2.ne'; fin_cases i <;> simp <;> field_simp [hx0, hx1]
private lemma diffAt_barSimCoords {θ : (Fin 2 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ simDomain)
    (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1))) (j : Fin 2) :
    DifferentiableAt ℝ (fun u ↦ barSimCoords θ u j) x := by
  fin_cases j <;> [simpa using da_c2 hθ (diffAt_proj x 0) (diffAt_proj x 1);
    simpa using diffAt_simLogD hx]
private lemma pderiv_comp_barSimCoords {F θ : (Fin 2 → ℝ) → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ simDomain)
    (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1))) (hF : DifferentiableAt ℝ F (barSimCoords θ x))
    (i : Fin 4) : pderiv i (fun u ↦ F (barSimCoords θ u)) x = if i = 0 then pderiv 0 F
      (barSimCoords θ x) * pderiv 0 θ (coord2 (x 0) (x 1)) - pderiv 1 F (barSimCoords θ x) *
      (x 0)⁻¹ else if i = 1 then pderiv 0 F (barSimCoords θ x) * pderiv 1 θ (coord2 (x 0) (x 1)) +
      pderiv 1 F (barSimCoords θ x) * (x 1)⁻¹ else 0 := by
  simp only [barSimCoords] at hF ⊢
  rw [pderiv_comp_coord2 hF (da_c2 hθ (diffAt_proj x 0) (diffAt_proj x 1)) (diffAt_simLogD hx) i,
    pderiv_comp_coord2 hθ (diffAt_proj x 0) (diffAt_proj x 1) i, pderiv_simLogD hx i]
  simp only [pderiv_proj]; fin_cases i <;> simp [sub_eq_add_neg]
private lemma diffAt_barAnsatz_coeff {s_g : ℝ} {g θ : (Fin 2 → ℝ) → ℝ} {G : Set (Fin 2 → ℝ)}
    (hG : IsOpen G) (hg : ContDiffOn ℝ 2 g G) {x : Fin 4 → ℝ} (hx : x ∈ simDomain)
    (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1))) (hxG : barSimCoords θ x ∈ G)
    (hgpos : 0 < s_g * pderiv 0 g (barSimCoords θ x)) :
    DifferentiableAt ℝ (fun u ↦ (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ u)))⁻¹) x :=
  (((diffAt_comp (da_pd hG hg hxG 0) (diffAt_barSimCoords hx hθ)).const_mul s_g).sqrt
    hgpos.ne').inv (Real.sqrt_pos.mpr hgpos).ne'
private lemma pderiv_bar_barAnsatz {s_g : ℝ} {X : (Fin 3 → ℝ) → ℝ} {g θ : (Fin 2 → ℝ) → ℝ}
    {G : Set (Fin 2 → ℝ)} (hG : IsOpen G) (hg : ContDiffOn ℝ 2 g G) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1))) (hxG : barSimCoords θ
    x ∈ G) (hX : DifferentiableAt ℝ X (barSolProfilePt g θ x)) (hgpos : 0 < s_g * pderiv 0 g
    (barSimCoords θ x)) (k : Fin 3) (hk : k = 1 ∨ k = 2) : pderiv k.succ (barAnsatz s_g X g θ) x
    = (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ * pderiv k X (barSolProfilePt g θ x) := by
  have hg2 := differentiableAt_of_contDiffOn_two hG hg hxG
  have hgd := diffAt_comp hg2 (diffAt_barSimCoords hx hθ)
  have hg0d := diffAt_comp (da_pd hG hg hxG 0) (diffAt_barSimCoords hx hθ)
  have hX' : DifferentiableAt ℝ X (coord3 (g (barSimCoords θ x)) (x 2) (x 3)) := hX
  have hXda : DifferentiableAt ℝ (fun u ↦ X (barSolProfilePt g θ u)) x :=
    diffAt_comp hX' (diffAt_coord3 hgd (diffAt_proj x 2) (diffAt_proj x 3))
  have hXpt : pderiv k.succ (fun u ↦ X (barSolProfilePt g θ u)) x =
      pderiv k X (barSolProfilePt g θ x) := by
    rw [show (fun u ↦ X (barSolProfilePt g θ u)) = fun u ↦
        X (coord3 (g (barSimCoords θ u)) (u 2) (u 3)) from rfl,
      pderiv_comp_coord3 hX' hgd (diffAt_proj x 2) (diffAt_proj x 3) k.succ,
      pderiv_comp_barSimCoords hx hθ hg2 k.succ, pderiv_proj, pderiv_proj, ← barSolProfilePt_def]
    rcases hk with rfl | rfl <;> simp
  rw [barAnsatz_eq, pderiv_mul (diffAt_barAnsatz_coeff hG hg hx hθ hxG hgpos) hXda k.succ,
    pderiv_inv ((hg0d.const_mul s_g).sqrt hgpos.ne') (Real.sqrt_pos.mpr hgpos).ne' k.succ,
    pderiv_sqrt (hg0d.const_mul s_g) hgpos.ne' k.succ, pderiv_const_mul s_g hg0d k.succ,
    pderiv_comp_barSimCoords hx hθ (da_pd hG hg hxG 0) k.succ, hXpt]
  rcases hk with rfl | rfl <;> simp

section BarAnsatz
variable {s_g : ℝ} {X : (Fin 3 → ℝ) → ℝ} {g θ : (Fin 2 → ℝ) → ℝ}
variable {U : Set (Fin 4 → ℝ)} {G : Set (Fin 2 → ℝ)} {W : Set (Fin 3 → ℝ)}

/-- First $\bar{y}$-partial of `barAnsatz`: $v_{\bar{y}} = (s_g g_\theta)^{-1/2} X_{\bar{y}}$. -/
theorem pderivYBar_barAnsatz (hG : IsOpen G) (hg : ContDiffOn ℝ 2 g G) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1)))
    (hxG : barSimCoords θ x ∈ G) (hX : DifferentiableAt ℝ X (barSolProfilePt g θ x))
    (hgpos : 0 < s_g * pderiv 0 g (barSimCoords θ x)) : pderivYBar (barAnsatz s_g X g θ) x =
      (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ * pderiv 1 X (barSolProfilePt g θ x) := by
  rw [pderivYBar_eq]; exact pderiv_bar_barAnsatz hG hg hx hθ hxG hX hgpos 1 (Or.inl rfl)
/-- First $\bar{z}$-partial of `barAnsatz`: $v_{\bar{z}} = (s_g g_\theta)^{-1/2} X_{\bar{z}}$. -/
theorem pderivZBar_barAnsatz (hG : IsOpen G) (hg : ContDiffOn ℝ 2 g G) {x : Fin 4 → ℝ}
    (hx : x ∈ simDomain) (hθ : DifferentiableAt ℝ θ (coord2 (x 0) (x 1)))
    (hxG : barSimCoords θ x ∈ G) (hX : DifferentiableAt ℝ X (barSolProfilePt g θ x))
    (hgpos : 0 < s_g * pderiv 0 g (barSimCoords θ x)) : pderivZBar (barAnsatz s_g X g θ) x =
      (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ * pderiv 2 X (barSolProfilePt g θ x) := by
  rw [pderivZBar_eq]; exact pderiv_bar_barAnsatz hG hg hx hθ hxG hX hgpos 2 (Or.inr rfl)
/-- Key Jacobian identity under $y z = g_D / g_\theta$: $a (a_y G_z - a_z G_y) = s_g$. -/
theorem barAnsatz_jacobian_identity (hU : IsOpen U) (hG : IsOpen G) (hU_sub : U ⊆ simDomain)
    (hg : ContDiffOn ℝ 2 g G) (hθ : ∀ u ∈ U, DifferentiableAt ℝ θ (coord2 (u 0) (u 1)))
    (hUG : ∀ u ∈ U, barSimCoords θ u ∈ G) (hs_g : s_g ^ 2 = 1) (hgpos : ∀ u ∈ U, 0 < s_g *
      pderiv 0 g (barSimCoords θ u)) (hprod : ∀ u ∈ U, u 0 * u 1 = pderiv 1 g (barSimCoords θ u) /
      pderiv 0 g (barSimCoords θ u)) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)))⁻¹ * (pderivY (fun u ↦ (Real.sqrt (s_g *
      pderiv 0 g (barSimCoords θ u)))⁻¹) x * pderivZ (fun u ↦ g (barSimCoords θ u)) x - pderivZ
      (fun u ↦ (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ u)))⁻¹) x * pderivY (fun u ↦ g
      (barSimCoords θ u)) x) = s_g := by
  let q := barSimCoords θ x; let p := coord2 (x 0) (x 1); have hxsim := hU_sub hx
  have hq := hUG x hx; have hpos := hgpos x hx; have hθx := hθ x hx
  have hg0ne : pderiv 0 g q ≠ 0 := fun h ↦ by dsimp only [q] at h; simp [h] at hpos
  have h2 : (pderiv 1 (pderiv 0 g) q * pderiv 0 g q - pderiv 1 g q * pderiv 0 (pderiv 0 g) q) *
      (x 0 * pderiv 0 θ p + x 1 * pderiv 1 θ p) = 2 * (x 0 * x 1) * pderiv 0 g q ^ 2 := by
    have h0 := pderiv_congr_on hU hprod hx 0; have h1 := pderiv_congr_on hU hprod hx 1
    simp only [pderiv_mul (diffAt_proj x 0) (diffAt_proj x 1), pderiv_proj,
      pderiv_comp_barSimCoords hxsim hθx (diffAt_div (da_pd hG hg hq 1) (da_pd hG hg hq 0) hg0ne),
      pderiv_div (da_pd hG hg hq 1) (da_pd hG hg hq 0) hg0ne, pderiv_comm_on hG hg hq 0 1,
      ↓reduceIte, Fin.reduceEq, mul_zero, zero_add, one_mul] at h0 h1
    dsimp only [q, p] at hg0ne ⊢; field_simp [hxsim.1.ne', hxsim.2.ne', hg0ne] at h0 h1
    linear_combination -h0 - h1
  have hsqne : Real.sqrt (s_g * pderiv 0 g q) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hg0d := diffAt_comp (da_pd hG hg hq 0) (diffAt_barSimCoords hxsim hθx)
  have hda (i : Fin 4) : pderiv i (fun u ↦ (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ u)))⁻¹)
      x = -(s_g * pderiv i (fun u ↦ pderiv 0 g (barSimCoords θ u)) x) /
        (2 * Real.sqrt (s_g * pderiv 0 g q) ^ 3) := by
    rw [pderiv_inv ((hg0d.const_mul s_g).sqrt hpos.ne') hsqne i, pderiv_sqrt (hg0d.const_mul s_g)
      hpos.ne' i, pderiv_const_mul s_g hg0d i]; dsimp only [q]; field_simp [hsqne]
  simp only [pderivY_eq, pderivZ_eq, hda, pderiv_comp_barSimCoords hxsim hθx (da_pd hG hg hq 0),
    pderiv_comp_barSimCoords hxsim hθx (differentiableAt_of_contDiffOn_two hG hg hq), ↓reduceIte,
    Fin.reduceEq]
  dsimp only [q, p] at h2 hsqne hg0ne hpos ⊢; field_simp [hsqne, hg0ne, hxsim.1.ne', hxsim.2.ne']
  rw [show Real.sqrt (s_g * pderiv 0 g (barSimCoords θ x)) ^ 4 = pderiv 0 g (barSimCoords θ x) ^ 2
    by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hpos.le, mul_pow, hs_g, one_mul]]
  linear_combination s_g * h2
/-- `plebanskiDet (barAnsatz s_g X g θ) x = s_g * mongeAmpereSimOp X (barSolProfilePt g θ x)`. -/
theorem plebanskiDet_barAnsatz (hU : IsOpen U) (hG : IsOpen G) (hW : IsOpen W)
    (hU_sub : U ⊆ simDomain) (hg : ContDiffOn ℝ 2 g G) (hX : ContDiffOn ℝ 2 X W)
    (hθ : ∀ u ∈ U, DifferentiableAt ℝ θ (coord2 (u 0) (u 1))) (hUG : ∀ u ∈ U, barSimCoords θ u ∈ G)
    (hUW : ∀ u ∈ U, barSolProfilePt g θ u ∈ W) (hs_g : s_g ^ 2 = 1) (hgpos : ∀ u ∈ U, 0 < s_g *
      pderiv 0 g (barSimCoords θ u)) (hprod : ∀ u ∈ U, u 0 * u 1 = pderiv 1 g (barSimCoords θ u) /
      pderiv 0 g (barSimCoords θ u)) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    plebanskiDet (barAnsatz s_g X g θ) x = s_g * mongeAmpereSimOp X (barSolProfilePt g θ x) := by
  let a : (Fin 4 → ℝ) → ℝ := fun u ↦ (Real.sqrt (s_g * pderiv 0 g (barSimCoords θ u)))⁻¹
  let r := barSolProfilePt g θ x; have hGd := diffAt_comp (differentiableAt_of_contDiffOn_two hG hg
    (hUG x hx)) (diffAt_barSimCoords (hU_sub hx) (hθ x hx))
  have ha : DifferentiableAt ℝ a x :=
    (((diffAt_comp (da_pd hG hg (hUG x hx) 0) (diffAt_barSimCoords (hU_sub hx)
      (hθ x hx))).const_mul s_g).sqrt (hgpos x hx).ne').inv (Real.sqrt_pos.mpr (hgpos x hx)).ne'
  have hderiv (i : Fin 4) (hi : i = 0 ∨ i = 1) (k : Fin 3) (hk : k = 1 ∨ k = 2) :
      pderiv i (pderiv k.succ (barAnsatz s_g X g θ)) x = pderiv i a x * pderiv k X r + a x *
        (pderiv 0 (pderiv k X) r * pderiv i (fun u ↦ g (barSimCoords θ u)) x) := by
    have hXdk := da_pd hW hX (hUW x hx) k
    have hXc : DifferentiableAt ℝ (fun u ↦ pderiv k X (barSolProfilePt g θ u)) x :=
      diffAt_comp hXdk (diffAt_coord3 hGd (diffAt_proj x 2) (diffAt_proj x 3))
    rw [pderiv_congr_on hU (fun u hu ↦ pderiv_bar_barAnsatz hG hg (hU_sub hu) (hθ u hu) (hUG u hu)
        (differentiableAt_of_contDiffOn_two hW hX (hUW u hu)) (hgpos u hu) k hk) hx i,
      pderiv_mul ha hXc i, show (fun u ↦ pderiv k X (barSolProfilePt g θ u)) = fun u ↦ pderiv k X
        (coord3 (g (barSimCoords θ u)) (u 2) (u 3)) from rfl, pderiv_comp_coord3 hXdk hGd
        (diffAt_proj x 2) (diffAt_proj x 3) i, pderiv_proj, pderiv_proj, ← barSolProfilePt_def]
    rcases hi with rfl | rfl <;> simp [r, a]; all_goals ring
  have hjac := barAnsatz_jacobian_identity hU hG hU_sub hg hθ hUG hs_g hgpos hprod hx
  simp only [plebanskiDet_def, pderivY_eq, pderivZ_eq, pderivYBar_eq, pderivZBar_eq] at hjac ⊢
  rw [show (2 : Fin 4) = (1 : Fin 3).succ from rfl, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
    hderiv 0 (Or.inl rfl) 1 (Or.inl rfl), hderiv 1 (Or.inr rfl) 2 (Or.inr rfl),
    hderiv 0 (Or.inl rfl) 2 (Or.inr rfl), hderiv 1 (Or.inr rfl) 1 (Or.inl rfl),
    mongeAmpereSimOp_def, pderiv_comm_on hW hX (hUW x hx) 0 1, pderiv_comm_on hW hX (hUW x hx) 0 2]
  linear_combination
    (pderiv 1 X r * pderiv 2 (pderiv 0 X) r - pderiv 2 X r * pderiv 1 (pderiv 0 X) r) * hjac
/-- When `IsMongeAmpereSimSolOn X W`, `barAnsatz 1 X g θ` solves the Plebański equation. -/
theorem isPlebanskiSolOn_barAnsatz_of_mongeAmpere (hU : IsOpen U) (hG : IsOpen G) (hW : IsOpen W)
    (hU_sub : U ⊆ simDomain) (hg : ContDiffOn ℝ 2 g G) (hX : ContDiffOn ℝ 2 X W)
    (hθ : ∀ u ∈ U, DifferentiableAt ℝ θ (coord2 (u 0) (u 1))) (hUG : ∀ u ∈ U, barSimCoords θ u ∈ G)
    (hUW : ∀ u ∈ U, barSolProfilePt g θ u ∈ W) (hgpos : ∀ u ∈ U, 0 < pderiv 0 g (barSimCoords θ u))
    (hprod : ∀ u ∈ U, u 0 * u 1 = pderiv 1 g (barSimCoords θ u) / pderiv 0 g (barSimCoords θ u))
    (hMA : IsMongeAmpereSimSolOn X W) : IsPlebanskiSolOn (barAnsatz 1 X g θ) U := fun x hx ↦ by
  rw [plebanskiDet_barAnsatz hU hG hW hU_sub hg hX hθ hUG hUW (by norm_num)
    (fun u hu ↦ by simpa only [one_mul] using hgpos u hu) hprod hx, hMA _ (hUW x hx), mul_one]
/-- When `profileBracket X r = 1` (line 362), `plebanskiDet (barAnsatz s_g X g θ) x = -s_g`. -/
theorem plebanskiDet_barAnsatz_of_profileBracket (hU : IsOpen U) (hG : IsOpen G) (hW : IsOpen W)
    (hU_sub : U ⊆ simDomain) (hg : ContDiffOn ℝ 2 g G) (hX : ContDiffOn ℝ 2 X W)
    (hθ : ∀ u ∈ U, DifferentiableAt ℝ θ (coord2 (u 0) (u 1))) (hUG : ∀ u ∈ U, barSimCoords θ u ∈ G)
    (hUW : ∀ u ∈ U, barSolProfilePt g θ u ∈ W) (hs_g : s_g ^ 2 = 1) (hgpos : ∀ u ∈ U, 0 < s_g *
      pderiv 0 g (barSimCoords θ u)) (hprod : ∀ u ∈ U, u 0 * u 1 = pderiv 1 g (barSimCoords θ u) /
      pderiv 0 g (barSimCoords θ u)) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (hpb : profileBracket X (barSolProfilePt g θ x) = 1) :
    plebanskiDet (barAnsatz s_g X g θ) x = -s_g := by
  rw [plebanskiDet_barAnsatz hU hG hW hU_sub hg hX hθ hUG hUW hs_g hgpos hprod hx,
    ← neg_neg (mongeAmpereSimOp X _), ← profileBracket_eq_neg_mongeAmpereSimOp, hpb]; ring
/-- On `s_g = -1`, `profileBracket X = 1` gives a Plebański solution `barAnsatz (-1) X g θ`. -/
theorem isPlebanskiSolOn_barAnsatz_of_profileBracket (hU : IsOpen U) (hG : IsOpen G) (hW : IsOpen W)
    (hU_sub : U ⊆ simDomain) (hg : ContDiffOn ℝ 2 g G) (hX : ContDiffOn ℝ 2 X W)
    (hθ : ∀ u ∈ U, DifferentiableAt ℝ θ (coord2 (u 0) (u 1))) (hUG : ∀ u ∈ U, barSimCoords θ u ∈ G)
    (hUW : ∀ u ∈ U, barSolProfilePt g θ u ∈ W) (hgneg : ∀ u ∈ U, pderiv 0 g (barSimCoords θ u) < 0)
    (hprod : ∀ u ∈ U, u 0 * u 1 = pderiv 1 g (barSimCoords θ u) / pderiv 0 g (barSimCoords θ u))
    (hpb : ∀ r ∈ W, profileBracket X r = 1) : IsPlebanskiSolOn (barAnsatz (-1) X g θ) U :=
  fun x hx ↦ by
    rw [plebanskiDet_barAnsatz_of_profileBracket hU hG hW hU_sub hg hX hθ hUG hUW (by norm_num)
      (fun u hu ↦ by linarith [hgneg u hu]) hprod hx (hpb _ (hUW x hx))]; norm_num

end BarAnsatz

end Papers.arxiv_0903_4440
