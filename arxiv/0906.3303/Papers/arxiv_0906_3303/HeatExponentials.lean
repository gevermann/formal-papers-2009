module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Shklyar, "On Zero Controllability of
   Evolution Equations", arXiv:0906.3303 (v1), https://arxiv.org/abs/0906.3303v1. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HeatExponentialBiorthogonal
public import Papers.arxiv_0906_3303.Defs

/-!
# Strong Minimality of Heat Exponentials on $[0, t_1]$

Formalization of the Section 3 worked example of B. Shklyar, *"On Zero Controllability of
Evolution Equations"* (`arXiv:0906.3303v1`), proving that the heat exponential sequence
$\{t \mapsto e^{((n + 1)\pi)^2 t}\}_{n \in \mathbb{N}}$ is strongly minimal in
$L^2([0, t_1], \mathbb{C})$ for every horizon $t_1 > 0$ under standard Lean axioms.

Given $t_1 > 0$, setting $t_2 = t_1 / 2 > 0$ and $\varepsilon = t_2 / 2 \in (0, t_2)$, the
Fattorini--Russell subexponential biorthogonal system $\{w_n\}_{n \in \mathbb{N}}$ on $[0, t_2]$
(`Fourier.exists_biorthogonal_heatExponential`) satisfies
$\|w_n\|_{L^2([0, t_2])} < K_\varepsilon e^{\varepsilon ((n + 1)\pi)^2}$. Translating and scaling
$w_n$ to $[t_2, t_1] = [t_2, 2 t_2]$ via
$h_n(t) = e^{-((n + 1)\pi)^2 t_2} w_n(t - t_2) \mathbf{1}_{[t_2, t_1]}(t)$ yields a biorthogonal
sequence for $\{e^{((m + 1)\pi)^2 t}\}_{m \in \mathbb{N}}$ on $[0, t_1]$ whose squared norms
$\|h_n\|_{L^2([0, t_1])}^2 \le K_\varepsilon^2 e^{-2((n + 1)\pi)^2 (t_2 - \varepsilon)}$ are
summable. Cauchy--Schwarz (the Kaczmarz--Steinhaus / Boas lower bound) then gives a uniform
positive Riesz--Fischer constant $\gamma > 0$ on all finite linear combinations, establishing
strong minimality.

## Main declarations

- `Papers.arxiv_0906_3303.shiftedHeatBiorthogonalFn`: piecewise shifted biorthogonal function
  supported on $[t_2, \infty)$.
- `Papers.arxiv_0906_3303.exists_shifted_biorthogonal_heatExponentialLp`: existence of a
  square-summable biorthogonal sequence in $L^2([0, t_1], \mathbb{C})$ for
  `Fourier.heatExponentialLp t₁` together with its finite synthesis upper bound.
- `Papers.arxiv_0906_3303.exists_pos_fin_bound_heatExponentialLp`: uniform finite Riesz--Fischer
  lower bound for `Fourier.heatExponentialLp t₁`.
- `Papers.arxiv_0906_3303.isStronglyMinimal_heatExponentialLp`: strong minimality of
  `Fourier.heatExponentialLp t₁` for every $t_1 > 0$.
- `Papers.arxiv_0906_3303.expMomentVec_neg_heatEigenvalue_one`: identification of
  `expMomentVec t₁ (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)) 1` with `Fourier.heatExponentialLp t₁ n`.
- `Papers.arxiv_0906_3303.isStronglyMinimal_expMomentVec_heat`: strong minimality of the
  unit-weight heat moment vectors on $[0, t_1]$ for every $t_1 > 0$.

## Source correspondence

From `main.tex` (`arXiv:0906.3303v1`, Section 3, `main.tex:649-735`):

- Eq. `(3.12)` (`main.tex:656-665`): Fattorini--Russell biorthogonal norm bound via
  `Fourier.exists_biorthogonal_heatExponential`.
- Eq. `(3.13)` & shifted family $h_n$ (`main.tex:667-724`): `shiftedHeatBiorthogonalFn`,
  `exists_shifted_biorthogonal_heatExponentialLp`.
- Eq. `(3.14)` & strong minimality conclusion (`main.tex:725-735`):
  `exists_pos_fin_bound_heatExponentialLp`, `isStronglyMinimal_heatExponentialLp`,
  `isStronglyMinimal_expMomentVec_heat`.
-/

open scoped BigOperators ENNReal InnerProductSpace Real Topology
open MeasureTheory Filter

namespace Papers.arxiv_0906_3303

@[expose] public section

/-- Shifted piecewise biorthogonal function associated to a family `wfn : ℕ → ℝ → ℂ` on `[0, t₂]`,
defined as `exp (-(((n + 1) * π) ^ 2 * t₂)) * wfn n (t - t₂)` for `t ≥ t₂` and `0` for
`t < t₂`. -/
noncomputable def shiftedHeatBiorthogonalFn (t₂ : ℝ) (wfn : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  if t₂ ≤ t then
    (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * wfn n (t - t₂)
  else 0

/-- Function-level unfolding of `shiftedHeatBiorthogonalFn`. -/
theorem shiftedHeatBiorthogonalFn_def (t₂ : ℝ) (wfn : ℕ → ℝ → ℂ) (n : ℕ) :
    shiftedHeatBiorthogonalFn t₂ wfn n = fun t : ℝ ↦
      if t₂ ≤ t then
        (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * wfn n (t - t₂)
      else 0 :=
  rfl

/-- Pointwise evaluation of `shiftedHeatBiorthogonalFn`. -/
@[simp, grind =]
theorem shiftedHeatBiorthogonalFn_apply (t₂ : ℝ) (wfn : ℕ → ℝ → ℂ) (n : ℕ) (t : ℝ) :
    shiftedHeatBiorthogonalFn t₂ wfn n t =
      if t₂ ≤ t then
        (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * wfn n (t - t₂)
      else 0 :=
  rfl

private lemma norm_sq_toLp_eq_integral {μ : Measure ℝ} {f : ℝ → ℂ} (hmem : MemLp f 2 μ) :
    ‖hmem.toLp f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 ∂μ := by
  have hre : ‖hmem.toLp f‖ ^ 2 = RCLike.re ⟪hmem.toLp f, hmem.toLp f⟫_ℂ :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have hre_int : RCLike.re (∫ t : ℝ, ⟪(hmem.toLp f) t, (hmem.toLp f) t⟫_ℂ ∂μ) =
      ∫ t : ℝ, ‖(hmem.toLp f) t‖ ^ 2 ∂μ := by
    rw [← integral_re (L2.integrable_inner _ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
      inner_self_eq_norm_sq (𝕜 := ℂ) ((hmem.toLp f) t))
  rw [hre, L2.inner_def, hre_int]
  refine integral_congr_ae ?_
  filter_upwards [hmem.coeFn_toLp] with t ht
  rw [ht]

private lemma shiftedHeatBiorthogonalFn_eq_mul {t₂ : ℝ} {wfn : ℕ → ℝ → ℂ}
    (hw_supp : ∀ n : ℕ, ∀ t : ℝ, t ∉ Set.Icc 0 t₂ → wfn n t = 0) (n : ℕ) (t : ℝ) :
    shiftedHeatBiorthogonalFn t₂ wfn n t =
      (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * wfn n (t - t₂) := by
  rw [shiftedHeatBiorthogonalFn_apply]
  split_ifs with ht
  · rfl
  · have hnot : t - t₂ ∉ Set.Icc 0 t₂ := fun hmem ↦ ht (by linarith [hmem.1])
    rw [hw_supp n (t - t₂) hnot, mul_zero]

private lemma continuous_shiftedHeatBiorthogonalFn {t₂ : ℝ} {wfn : ℕ → ℝ → ℂ}
    (hw_cont : ∀ n : ℕ, Continuous (wfn n))
    (hw_supp : ∀ n : ℕ, ∀ t : ℝ, t ∉ Set.Icc 0 t₂ → wfn n t = 0) (n : ℕ) :
    Continuous (shiftedHeatBiorthogonalFn t₂ wfn n) := by
  have heq : shiftedHeatBiorthogonalFn t₂ wfn n = fun t : ℝ ↦
      (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * wfn n (t - t₂) :=
    funext (shiftedHeatBiorthogonalFn_eq_mul hw_supp n)
  rw [heq]
  exact continuous_const.mul ((hw_cont n).comp (continuous_id.sub continuous_const))

private lemma integral_shiftedHeatBiorthogonalFn_mul_heatExponential {t₁ t₂ : ℝ}
    (ht₂ : 0 < t₂) (ht₁ : t₁ = 2 * t₂) {wfn : ℕ → ℝ → ℂ}
    (hw_cont : ∀ n : ℕ, Continuous (wfn n))
    (hw_supp : ∀ n : ℕ, ∀ t : ℝ, t ∉ Set.Icc 0 t₂ → wfn n t = 0)
    (hw_bio : ∀ m n : ℕ,
      (∫ τ in Set.Icc 0 t₂, star (wfn n τ) * Fourier.heatExponential m τ) =
        if m = n then 1 else 0)
    (m n : ℕ) :
    (∫ t in Set.Icc 0 t₁,
        star (shiftedHeatBiorthogonalFn t₂ wfn n t) * Fourier.heatExponential m t) =
      if m = n then 1 else 0 := by
  let F : ℝ → ℂ := fun t ↦
    star (shiftedHeatBiorthogonalFn t₂ wfn n t) * Fourier.heatExponential m t
  have hcont_exp : Continuous (Fourier.heatExponential m) := by
    rw [Fourier.heatExponential_def]
    fun_prop
  have hF_cont : Continuous F :=
    (continuous_star.comp (continuous_shiftedHeatBiorthogonalFn hw_cont hw_supp n)).mul hcont_exp
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂₁ : t₂ ≤ t₁ := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₁_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable 0 t₂) (hF_cont.intervalIntegrable t₂ t₁)]
  have hleft : ∫ t in (0 : ℝ)..t₂, F t = 0 := by
    rw [intervalIntegral.integral_of_le ht₂.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot : ¬ t₂ ≤ t := not_le.mpr ht.2
    simp [F, shiftedHeatBiorthogonalFn_apply, hnot]
  rw [hleft, zero_add]
  have hright_congr : ∫ t in t₂..t₁, F t = ∫ t in t₂..t₁,
      (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * star (wfn n (t - t₂)) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (((t - t₂) + t₂ : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht₂₁] at ht
    have hle : t₂ ≤ t := ht.1
    change star (shiftedHeatBiorthogonalFn t₂ wfn n t) * Fourier.heatExponential m t = _
    rw [shiftedHeatBiorthogonalFn_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      star_mul', Complex.star_def, Complex.conj_ofReal, Fourier.heatExponential_apply]
    congr 2
    push_cast
    ring
  have hsub := intervalIntegral.integral_comp_sub_right (a := t₂) (b := t₁) (d := t₂)
    (fun τ : ℝ ↦
      (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * star (wfn n τ) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * ((τ + t₂ : ℝ) : ℂ)))
  rw [hright_congr, hsub, sub_self, show t₁ - t₂ = t₂ by linarith]
  have hpull : (∫ τ in (0 : ℝ)..t₂,
      (Real.exp (-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) : ℂ) * star (wfn n τ) *
        Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * ((τ + t₂ : ℝ) : ℂ))) =
      Complex.exp (((((m + 1 : ℕ) : ℝ) * π) ^ 2 - (((n + 1 : ℕ) : ℝ) * π) ^ 2) * (t₂ : ℂ)) *
        ∫ τ in Set.Icc 0 t₂, star (wfn n τ) * Fourier.heatExponential m τ := by
    rw [intervalIntegral.integral_of_le ht₂.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun τ _ ↦ ?_
    rw [Complex.ofReal_exp, Fourier.heatExponential_apply]
    have hexp_add : Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * ((τ + t₂ : ℝ) : ℂ)) =
        Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t₂ : ℂ)) *
          Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (τ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hexp_diff : Complex.exp
        (((((m + 1 : ℕ) : ℝ) * π) ^ 2 - (((n + 1 : ℕ) : ℝ) * π) ^ 2) * (t₂ : ℂ)) =
        Complex.exp (((-(((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂ : ℝ) : ℂ)) *
          Complex.exp ((((m + 1 : ℕ) : ℝ) * π) ^ 2 * (t₂ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp_add, hexp_diff]
    ring
  rw [hpull, hw_bio m n]
  by_cases hmn : m = n
  · subst hmn
    simp
  · simp [hmn]

private lemma integral_norm_sq_shiftedHeatBiorthogonalFn {t₁ t₂ : ℝ}
    (ht₂ : 0 < t₂) (ht₁ : t₁ = 2 * t₂) {wfn : ℕ → ℝ → ℂ}
    (hw_cont : ∀ n : ℕ, Continuous (wfn n))
    (hw_supp : ∀ n : ℕ, ∀ t : ℝ, t ∉ Set.Icc 0 t₂ → wfn n t = 0) (n : ℕ) :
    (∫ t in Set.Icc 0 t₁, ‖shiftedHeatBiorthogonalFn t₂ wfn n t‖ ^ 2) =
      Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) *
        ∫ τ in Set.Icc 0 t₂, ‖wfn n τ‖ ^ 2 := by
  let G : ℝ → ℝ := fun t ↦ ‖shiftedHeatBiorthogonalFn t₂ wfn n t‖ ^ 2
  have hG_cont : Continuous G :=
    (continuous_shiftedHeatBiorthogonalFn hw_cont hw_supp n).norm.pow 2
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₂₁ : t₂ ≤ t₁ := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht₁_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hG_cont.intervalIntegrable 0 t₂) (hG_cont.intervalIntegrable t₂ t₁)]
  have hleft : ∫ t in (0 : ℝ)..t₂, G t = 0 := by
    rw [intervalIntegral.integral_of_le ht₂.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot : ¬ t₂ ≤ t := not_le.mpr ht.2
    simp [G, shiftedHeatBiorthogonalFn_apply, hnot]
  rw [hleft, zero_add]
  have hright_congr : ∫ t in t₂..t₁, G t = ∫ t in t₂..t₁,
      Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) * ‖wfn n (t - t₂)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht₂₁] at ht
    have hle : t₂ ≤ t := ht.1
    change ‖shiftedHeatBiorthogonalFn t₂ wfn n t‖ ^ 2 = _
    rw [shiftedHeatBiorthogonalFn_apply, ite_eq_left_iff.mpr fun h ↦ absurd hle h,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hsub := intervalIntegral.integral_comp_sub_right (a := t₂) (b := t₁) (d := t₂)
    (fun τ : ℝ ↦ Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) * ‖wfn n τ‖ ^ 2)
  rw [hright_congr, hsub, sub_self, show t₁ - t₂ = t₂ by linarith,
    intervalIntegral.integral_of_le ht₂.le, ← integral_Icc_eq_integral_Ioc, integral_const_mul]

private lemma summable_exp_neg_two_heatEigenvalue_mul {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ ↦ Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * δ) := by
  let r : ℝ := Real.exp (-2 * π ^ 2 * δ)
  have hr_nonneg : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [Real.exp_lt_one_iff]
    have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
    nlinarith
  refine (summable_geometric_of_lt_one hr_nonneg hr_lt_one).of_nonneg_of_le
    (fun _ ↦ (Real.exp_pos _).le) fun n ↦ ?_
  dsimp [r]
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hpos : 0 ≤ 2 * π ^ 2 * δ := by positivity [Real.pi_pos]
  calc -2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * δ
      = -(2 * π ^ 2 * δ * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
    _ ≤ -(2 * π ^ 2 * δ * (n : ℝ)) := neg_le_neg (mul_le_mul_of_nonneg_left hn hpos)
    _ = (n : ℝ) * (-2 * π ^ 2 * δ) := by ring

private lemma synthesis_norm_sq_le_of_summable {H : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℂ H] {h : ℕ → H} (hsum : Summable fun n : ℕ ↦ ‖h n‖ ^ 2)
    (p : ℕ) (c : Fin p → ℂ) :
    ‖∑ n : Fin p, c n • h n‖ ^ 2 ≤ (∑' n : ℕ, ‖h n‖ ^ 2) * ∑ n : Fin p, ‖c n‖ ^ 2 := by
  have htri : ‖∑ n : Fin p, c n • h n‖ ≤ ∑ n : Fin p, ‖c n‖ * ‖h n‖ :=
    (norm_sum_le Finset.univ fun n : Fin p ↦ c n • h n).trans_eq
      (Finset.sum_congr rfl fun n _ ↦ norm_smul (c n) (h n))
  have hsq : ‖∑ n : Fin p, c n • h n‖ ^ 2 ≤ (∑ n : Fin p, ‖c n‖ * ‖h n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ n : Fin p, ‖c n‖ * ‖h n‖) ^ 2 ≤
      (∑ n : Fin p, ‖c n‖ ^ 2) * ∑ n : Fin p, ‖h n‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n : Fin p ↦ ‖c n‖) (fun n : Fin p ↦ ‖h n‖)
  have htail : ∑ n : Fin p, ‖h n‖ ^ 2 ≤ ∑' n : ℕ, ‖h n‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ‖h k‖ ^ 2) p]
    exact hsum.sum_le_tsum (Finset.range p) fun _ _ ↦ sq_nonneg _
  calc ‖∑ n : Fin p, c n • h n‖ ^ 2
      ≤ (∑ n : Fin p, ‖c n‖ ^ 2) * ∑ n : Fin p, ‖h n‖ ^ 2 := hsq.trans hcs
    _ ≤ (∑ n : Fin p, ‖c n‖ ^ 2) * ∑' n : ℕ, ‖h n‖ ^ 2 :=
        mul_le_mul_of_nonneg_left htail (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (∑' n : ℕ, ‖h n‖ ^ 2) * ∑ n : Fin p, ‖c n‖ ^ 2 := mul_comm _ _

private lemma inner_biorthogonal_fin_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e h : ℕ → H}
    (hbio : ∀ m n : ℕ, ⟪h n, e m⟫_ℂ = if m = n then 1 else 0)
    (p : ℕ) (c : Fin p → ℂ) :
    ⟪∑ n : Fin p, c n • h n, ∑ m : Fin p, c m • e m⟫_ℂ =
      ((∑ n : Fin p, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
  rw [sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_left, inner_sum]
  have hterm : ∀ m : Fin p, ⟪h n, c m • e m⟫_ℂ = if m = n then c m else 0 := fun m ↦ by
    rw [inner_smul_right, hbio (m : ℕ) (n : ℕ)]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hval : (m : ℕ) ≠ (n : ℕ) := fun hv ↦ hmn (Fin.ext hv)
      simp [hmn, hval]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ n,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ n) h, Complex.conj_mul']
  norm_cast

private lemma memLp_two_Icc_of_continuous {a b : ℝ} {f : ℝ → ℂ} (hc : Continuous f) :
    MemLp f 2 (volume.restrict (Set.Icc a b)) :=
  (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    ((hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc)

/-- For every `t₁ > 0`, shifting the Fattorini--Russell biorthogonal system from `[0, t₁ / 2]` to
`[t₁ / 2, t₁]` produces a sequence `h : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc 0 t₁))` that vanishes
almost everywhere on `[0, t₁ / 2)`, is biorthogonal to `Fourier.heatExponentialLp t₁`, has
square-summable norms `Summable (fun n : ℕ ↦ ‖h n‖ ^ 2)`, and satisfies a uniform synthesis upper
bound on all finite linear combinations. -/
theorem exists_shifted_biorthogonal_heatExponentialLp {t₁ : ℝ} (ht1 : 0 < t₁) :
    ∃ (h : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc 0 t₁))) (B : ℝ),
      0 < B ∧
      (∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ico 0 (t₁ / 2))), (h n : ℝ → ℂ) t = 0) ∧
      (∀ m n : ℕ, ⟪h n, Fourier.heatExponentialLp t₁ m⟫_ℂ = if m = n then 1 else 0) ∧
      Summable (fun n : ℕ ↦ ‖h n‖ ^ 2) ∧
      (∀ (p : ℕ) (c : Fin p → ℂ),
        ‖∑ n : Fin p, c n • h n‖ ^ 2 ≤ B * ∑ n : Fin p, ‖c n‖ ^ 2) := by
  let t₂ : ℝ := t₁ / 2
  let ε : ℝ := t₂ / 2
  have ht₂ : 0 < t₂ := half_pos ht1
  have hε : 0 < ε := half_pos ht₂
  have ht₁_eq : t₁ = 2 * t₂ := by dsimp [t₂]; ring
  have ht₂_sub_ε : 0 < t₂ - ε := by dsimp [ε]; linarith
  obtain ⟨wfn, K, hK, hw_cont, hw_supp, hw_bio, hw_norm⟩ :=
    Fourier.exists_biorthogonal_heatExponential ht₂ hε
  let hfn : ℕ → ℝ → ℂ := shiftedHeatBiorthogonalFn t₂ wfn
  have hmem : ∀ n : ℕ, MemLp (hfn n) 2 (volume.restrict (Set.Icc 0 t₁)) := fun n ↦
    memLp_two_Icc_of_continuous (continuous_shiftedHeatBiorthogonalFn hw_cont hw_supp n)
  let h : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc 0 t₁)) := fun n ↦ (hmem n).toLp (hfn n)
  have hnorm_bound : ∀ n : ℕ,
      ‖h n‖ ^ 2 ≤ K ^ 2 * Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * (t₂ - ε)) := fun n ↦ by
    have hsq_eq : ‖h n‖ ^ 2 =
        Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) *
          ∫ τ in Set.Icc 0 t₂, ‖wfn n τ‖ ^ 2 := by
      rw [norm_sq_toLp_eq_integral (hmem n)]
      exact integral_norm_sq_shiftedHeatBiorthogonalFn ht₂ ht₁_eq hw_cont hw_supp n
    have hint_nn : 0 ≤ ∫ τ in Set.Icc 0 t₂, ‖wfn n τ‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hw_sq : ∫ τ in Set.Icc 0 t₂, ‖wfn n τ‖ ^ 2 ≤
        K ^ 2 * Real.exp (2 * ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2) := by
      have hlt := (hw_norm n).le
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt 2
      rw [Real.sq_sqrt hint_nn, mul_pow, ← Real.exp_nat_mul] at hsq
      refine hsq.trans_eq ?_
      congr 2
      push_cast
      ring
    calc ‖h n‖ ^ 2
        = Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) *
            ∫ τ in Set.Icc 0 t₂, ‖wfn n τ‖ ^ 2 := hsq_eq
      _ ≤ Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) *
            (K ^ 2 * Real.exp (2 * ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)) :=
          mul_le_mul_of_nonneg_left hw_sq (Real.exp_pos _).le
      _ = K ^ 2 * (Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * t₂) *
            Real.exp (2 * ε * (((n + 1 : ℕ) : ℝ) * π) ^ 2)) := by ring
      _ = K ^ 2 * Real.exp (-2 * (((n + 1 : ℕ) : ℝ) * π) ^ 2 * (t₂ - ε)) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hsum : Summable fun n : ℕ ↦ ‖h n‖ ^ 2 :=
    ((summable_exp_neg_two_heatEigenvalue_mul ht₂_sub_ε).mul_left (K ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) hnorm_bound
  let B : ℝ := (∑' n : ℕ, ‖h n‖ ^ 2) + 1
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑' n : ℕ, ‖h n‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
    dsimp [B]
    linarith
  refine ⟨h, B, hB_pos, ?_, ?_, hsum, ?_⟩
  · intro n
    have hsub_ico : Set.Ico 0 t₂ ⊆ Set.Icc 0 t₁ :=
      Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith))
    have hae_icc : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 t₁)), (h n : ℝ → ℂ) t = hfn n t :=
      (hmem n).coeFn_toLp
    have hae_ico : ∀ᵐ t ∂(volume.restrict (Set.Ico 0 t₂)), (h n : ℝ → ℂ) t = hfn n t :=
      ae_mono (Measure.restrict_mono hsub_ico le_rfl) hae_icc
    refine (ae_restrict_iff' measurableSet_Ico).mpr ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp hae_ico] with t ht ht_mem
    rw [ht ht_mem]
    have hnot : ¬ t₂ ≤ t := not_le.mpr ht_mem.2
    simp [hfn, shiftedHeatBiorthogonalFn_apply, hnot]
  · intro m n
    rw [L2.inner_def]
    have hae : (fun t : ℝ ↦ ⟪(h n : ℝ → ℂ) t, (Fourier.heatExponentialLp t₁ m : ℝ → ℂ) t⟫_ℂ) =ᵐ[
        volume.restrict (Set.Icc 0 t₁)]
        fun t : ℝ ↦ star (hfn n t) * Fourier.heatExponential m t := by
      filter_upwards [(hmem n).coeFn_toLp, Fourier.coeFn_heatExponentialLp t₁ m] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [integral_congr_ae hae]
    exact integral_shiftedHeatBiorthogonalFn_mul_heatExponential ht₂ ht₁_eq hw_cont hw_supp
      hw_bio m n
  · intro p c
    calc ‖∑ n : Fin p, c n • h n‖ ^ 2
        ≤ (∑' n : ℕ, ‖h n‖ ^ 2) * ∑ n : Fin p, ‖c n‖ ^ 2 :=
          synthesis_norm_sq_le_of_summable hsum p c
      _ ≤ B * ∑ n : Fin p, ‖c n‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          dsimp [B]
          linarith

/-- Uniform Kaczmarz--Steinhaus / Riesz--Fischer finite lower bound for the heat exponential
family `Fourier.heatExponentialLp t₁` on `[0, t₁]` (`t₁ > 0`). -/
theorem exists_pos_fin_bound_heatExponentialLp {t₁ : ℝ} (ht1 : 0 < t₁) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (p : ℕ) (c : Fin p → ℂ),
      γ * ∑ n : Fin p, ‖c n‖ ^ 2 ≤ ‖∑ n : Fin p, c n • Fourier.heatExponentialLp t₁ n‖ ^ 2 := by
  obtain ⟨h, B, hB_pos, _, hbio, _, hsyn⟩ := exists_shifted_biorthogonal_heatExponentialLp ht1
  refine ⟨B⁻¹, inv_pos.mpr hB_pos, fun p c ↦ ?_⟩
  let u := ∑ m : Fin p, c m • Fourier.heatExponentialLp t₁ m
  let v := ∑ n : Fin p, c n • h n
  let S : ℝ := ∑ n : Fin p, ‖c n‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpair : ⟪v, u⟫_ℂ = (S : ℂ) := inner_biorthogonal_fin_sum hbio p c
  have hS_le : S ≤ ‖v‖ * ‖u‖ := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) v u
    rw [hpair, Complex.norm_real, Real.norm_of_nonneg hS_nn] at hcs
    exact hcs
  have hS_sq : S ^ 2 ≤ (B * S) * ‖u‖ ^ 2 := by
    calc S ^ 2
        ≤ (‖v‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ hS_nn hS_le 2
      _ = ‖v‖ ^ 2 * ‖u‖ ^ 2 := mul_pow ‖v‖ ‖u‖ 2
      _ ≤ (B * S) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hsyn p c) (sq_nonneg ‖u‖)
  change B⁻¹ * S ≤ ‖u‖ ^ 2
  rw [inv_mul_le_iff₀ hB_pos]
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · rw [← hS0]
    positivity
  · nlinarith

/-- Strong minimality of the heat exponential sequence `{t ↦ exp (((n + 1) * π) ^ 2 * t)}_{n ∈ ℕ}`
in `L²([0, t₁], ℂ)` for every `t₁ > 0`. -/
theorem isStronglyMinimal_heatExponentialLp {t₁ : ℝ} (ht1 : 0 < t₁) :
    InnerProductSpace.IsStronglyMinimal ℂ (Fourier.heatExponentialLp t₁) :=
  InnerProductSpace.isStronglyMinimal_iff_exists_pos_fin_bound.mpr
    (exists_pos_fin_bound_heatExponentialLp ht1)

/-- Identification of the unit-weight exponential moment vector at `-(((n + 1) * π) ^ 2)` with
`Fourier.heatExponentialLp t₁ n` in `L²([0, t₁], ℂ)`. -/
theorem expMomentVec_neg_heatEigenvalue_one (t₁ : ℝ) (n : ℕ) :
    expMomentVec t₁ (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)) 1 = Fourier.heatExponentialLp t₁ n := by
  apply Lp.ext
  filter_upwards [coeFn_expMomentVec t₁ (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)) 1,
    Fourier.coeFn_heatExponentialLp t₁ n] with τ h1 h2
  rw [h1, h2, Fourier.heatExponential_apply]
  simp only [neg_neg, mul_one]

/-- Strong minimality of `{expMomentVec t₁ (-((((n + 1) * π) ^ 2 : ℂ))) 1}_{n ∈ ℕ}` in
`L²([0, t₁], ℂ)` for every `t₁ > 0`. -/
theorem isStronglyMinimal_expMomentVec_heat {t₁ : ℝ} (ht1 : 0 < t₁) :
    InnerProductSpace.IsStronglyMinimal ℂ
      (fun n : ℕ ↦ expMomentVec t₁ (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)) 1) := by
  have heq : (fun n : ℕ ↦ expMomentVec t₁ (-((((n + 1 : ℕ) : ℝ) * π) ^ 2 : ℂ)) 1) =
      Fourier.heatExponentialLp t₁ :=
    funext (expMomentVec_neg_heatEigenvalue_one t₁)
  rw [heq]
  exact isStronglyMinimal_heatExponentialLp ht1

end

end Papers.arxiv_0906_3303
