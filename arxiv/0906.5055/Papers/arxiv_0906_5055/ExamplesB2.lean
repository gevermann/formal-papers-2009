module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_0906_5055.Defs
public import Papers.arxiv_0906_5055.ExamplesA
public import Papers.arxiv_0906_5055.ExamplesHelpers
public import Papers.arxiv_0906_5055.PolynomialHullAndHoles

import PaperLib.Analysis.GeneralizedFrame.Shift
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.PSeries
import Papers.arxiv_0906_5055.DrazinAscentDescent
import Papers.arxiv_0906_5055.SemiFredholmBlocks
import Papers.arxiv_0906_5055.SpectraStructure

/-!
# Section 5 Counterexamples: Polynomial Hulls, Left/Right Drazin Spectra, and Semi-Regular Spectra

Concrete complex Hilbert-space counterexamples completing Section 5 (`Examples 5.8–5.10`) under
standard Lean axioms:

* **Example 5.8** (`main.tex:1498-1512`): strict inequality across the polynomially convex hull
  chain $\eta(\sigma(T)) \neq \eta(\sigma_b(T)) \neq \eta(\sigma_D(T)) \neq
  \eta(\mathrm{acc}\,\sigma(T))$ on $X_n \oplus \ell^2 \oplus \ell^2$ (`example5_8_A_spectra`,
  `example5_8_T_spectra`, `example5_8_T_hulls`, `example5_8`).
* **Example 5.9** (`main.tex:1522-1531`): failure of $\sigma_*(M_C) \subseteq \sigma_*(A) \cup
  \sigma_*(B)$ and of the generalized filling-in-hole property for both the right Drazin spectrum
  $\sigma_{rD}$ and the left Drazin spectrum $\sigma_{lD}$ (`example5_9_rightDrazin`,
  `example5_9_leftDrazin`).
* **Example 5.10** (`main.tex:1535-1581`): disproof of equation (14) for the semi-regular spectrum
  $\sigma_{se}$ (`pointSpec`, `example5_10_i`, `example5_10_ii`, `example5_10_iii`, `example5_10`).
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Submodule Module.End Filter
open scoped Topology ENNReal InnerProductSpace InnerProduct

public noncomputable section

/-! ### 1. Point Spectrum and Finite-Set Hull / Derived-Set Helpers -/

/-- The point spectrum $\sigma_p(T) = \{\lambda \in \mathbb{C} \mid \ker(T - \lambda I) \neq \bot\}$
(`main.tex:1537`). -/
def pointSpec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X) : Set ℂ :=
  {μ : ℂ | (T - μ • ContinuousLinearMap.id ℂ X).ker ≠ ⊥}

theorem pointSpec_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (T : X →L[ℂ] X) :
    pointSpec T = {μ : ℂ | (T - μ • ContinuousLinearMap.id ℂ X).ker ≠ ⊥} := (rfl)

@[simp, grind =] theorem mem_pointSpec_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpec T ↔ (T - μ • ContinuousLinearMap.id ℂ X).ker ≠ ⊥ := Iff.rfl

theorem mem_pointSpec_iff_exists_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ pointSpec T ↔ ∃ x : X, x ≠ 0 ∧ T x = μ • x := by
  rw [mem_pointSpec_iff]
  constructor
  · intro hne
    obtain ⟨x, hx_ker, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨x, hx_ne, sub_eq_zero.mp hx_ker⟩
  · rintro ⟨x, hx_ne, hTx⟩ hbot
    apply hx_ne
    have hx_ker : x ∈ (T - μ • ContinuousLinearMap.id ℂ X).ker := by
      change T x - μ • x = 0
      rw [hTx, sub_self]
    rwa [hbot, Submodule.mem_bot] at hx_ker

private lemma derivedSet_eq_empty_of_finite {s : Set ℂ} (hs : s.Finite) :
    derivedSet s = ∅ := by
  ext μ
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [mem_derivedSet, accPt_iff_frequently_nhdsNE]
  intro hfreq
  have hcl : IsClosed (s \ {μ}) := (hs.subset sdiff_subset).isClosed
  have hnhds : (s \ {μ})ᶜ ∈ 𝓝 μ := hcl.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  have hev : ∀ᶠ z in 𝓝[≠] μ, z ∉ s := by
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with z hz1 hz2 hzs
    exact hz1 ⟨hzs, hz2⟩
  exact hfreq hev

private lemma eval_prod_sub_C (s : Finset ℂ) (z : ℂ) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C a)).eval z = ∏ a ∈ s, (z - a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih]

private lemma polynomialHull_eq_self_of_finite {s : Set ℂ} (hs : s.Finite) :
    Complex.polynomialHull s = s := by
  refine Set.Subset.antisymm ?_ (Complex.subset_polynomialHull s)
  intro z hz
  by_contra hzs
  let F : Finset ℂ := hs.toFinset
  let P : Polynomial ℂ := ∏ a ∈ F, (Polynomial.X - Polynomial.C a)
  have hbound : ∀ w ∈ s, ‖P.eval w‖ ≤ 0 := by
    intro w hw
    have hwF : w ∈ F := hs.mem_toFinset.mpr hw
    have h0 : P.eval w = 0 := by
      rw [eval_prod_sub_C]
      exact Finset.prod_eq_zero hwF (sub_self w)
    simp [h0]
  have hz0 : ‖P.eval z‖ ≤ 0 := hz P 0 hbound
  have hPz : P.eval z = 0 := norm_le_zero_iff.mp hz0
  rw [eval_prod_sub_C, Finset.prod_eq_zero_iff] at hPz
  obtain ⟨a, haF, hza⟩ := hPz
  exact hzs (sub_eq_zero.mp hza ▸ hs.mem_toFinset.mp haF)

private lemma not_isOpen_singleton_zero : ¬ IsOpen ({0} : Set ℂ) := by
  intro hopen
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
  have hmem : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact half_lt_self hr
  exact (ne_of_gt (half_pos hr))
    (Complex.ofReal_eq_zero.mp (Set.mem_singleton_iff.mp (hball hmem)))

/-! ### 2. Example 5.8 (`main.tex:1498-1512`) -/

private def weightInvDiag : L2 →L[ℂ] L2 := by
  have hinv_le : ∀ n : ℕ, ‖((n + 1 : ℂ)⁻¹)‖ ≤ 1 := fun n ↦ by
    rw [norm_inv]
    have hge : (1 : ℝ) ≤ ‖(n + 1 : ℂ)‖ := by
      have hnorm : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
        rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_le_one_of_one_le₀ hge
  have hmem : ∀ x : L2, Memℓp (fun n : ℕ ↦ ((n + 1 : ℂ)⁻¹) * x n) 2 := by
    intro x
    have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hx
    rw [norm_mul]
    have hmul : ‖((n + 1 : ℂ)⁻¹)‖ * ‖x n‖ ≤ ‖x n‖ := by
      simpa using mul_le_mul_of_nonneg_right (hinv_le n) (norm_nonneg (x n))
    exact Real.rpow_le_rpow (by positivity) hmul (by norm_num)
  let L : L2 →ₗ[ℂ] L2 :=
    { toFun := fun x ↦ ⟨fun n ↦ ((n + 1 : ℂ)⁻¹) * x n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        change ((n + 1 : ℂ)⁻¹) * (x n + y n) = ((n + 1 : ℂ)⁻¹) * x n + ((n + 1 : ℂ)⁻¹) * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change ((n + 1 : ℂ)⁻¹) * (c * x n) = c * (((n + 1 : ℂ)⁻¹) * x n)
        ring }
  refine L.mkContinuous 1 fun x ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx
  have hLx : Memℓp (L x : ℕ → ℂ) 2 := lp.memℓp (L x)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hLx
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hLx hx
  change ‖((n + 1 : ℂ)⁻¹) * x n‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x n‖ ^ (2 : ℝ≥0∞).toReal
  rw [norm_mul]
  exact Real.rpow_le_rpow (by positivity)
    (by simpa using mul_le_mul_of_nonneg_right (hinv_le n) (norm_nonneg (x n))) (by norm_num)

private lemma weightInvDiag_apply (x : L2) (n : ℕ) :
    weightInvDiag x n = ((n + 1 : ℂ)⁻¹) * x n := rfl

/-- Weighted right-shift operator $A \in B(\ell^2)$ of Example 5.8 (`main.tex:1499-1501`),
sending $\{x_1, x_2, x_3, \dots\}$ to $\{0, \frac{1}{2}x_1, \frac{1}{3}x_2, \frac{1}{4}x_3, \dots\}$
(in $0$-based indexing: $(Ax)_0 = 0$ and $(Ax)_{k+1} = \frac{1}{k+2} x_k$). -/
def ex5_8_A : L2 →L[ℂ] L2 :=
  weightInvDiag.comp (InnerProductSpace.lpRightShift ℂ ℂ)

@[simp] theorem ex5_8_A_apply_zero (x : L2) : ex5_8_A x 0 = 0 := by
  simp [ex5_8_A, comp_apply, weightInvDiag_apply]

@[simp] theorem ex5_8_A_apply_succ (x : L2) (k : ℕ) :
    ex5_8_A x (k + 1) = ((k + 2 : ℂ)⁻¹) * x k := by
  simp only [ex5_8_A, comp_apply, InnerProductSpace.lpRightShift_apply_succ, weightInvDiag_apply]
  congr 2
  push_cast
  ring

theorem ex5_8_A_single (k : ℕ) :
    ex5_8_A (lp.single 2 k (1 : ℂ)) = ((k + 2 : ℂ)⁻¹) • lp.single 2 (k + 1) (1 : ℂ) := by
  ext j
  rcases j with _ | j
  · simp [lp.single_apply]
  · by_cases hjk : j = k
    · subst hjk
      simp [ex5_8_A_apply_succ, lp.single_apply]
    · have hne : j + 1 ≠ k + 1 := by omega
      simp [ex5_8_A_apply_succ, lp.single_apply, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hne]

private lemma injective_ex5_8_A : Function.Injective ex5_8_A := by
  intro x y hxy
  ext k
  have hk := congrArg (fun z : L2 ↦ z (k + 1)) hxy
  simp only [ex5_8_A_apply_succ] at hk
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast (show k + 2 ≠ 0 by omega))) hk

private lemma norm_ex5_8_A_pow (n : ℕ) :
    (∀ (x : L2) (j : ℕ), j < n → ((ex5_8_A ^ n) x) j = 0) ∧
      ‖ex5_8_A ^ n‖ ≤ ((n.factorial : ℝ))⁻¹ := by
  induction n with
  | zero =>
    refine ⟨fun _ _ h ↦ (Nat.not_lt_zero _ h).elim, ?_⟩
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    have hsupp : ∀ (x : L2) (j : ℕ), j < n + 1 → ((ex5_8_A ^ (n + 1)) x) j = 0 := by
      intro x j hj
      rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
      rcases j with _ | k
      · exact ex5_8_A_apply_zero _
      · rw [ex5_8_A_apply_succ, ih.1 x k (by omega), mul_zero]
    have hnorm : ‖ex5_8_A ^ (n + 1)‖ ≤ (((n + 1).factorial : ℝ))⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
      set y : L2 := (ex5_8_A ^ n) x
      have hy0 : ∀ j < n, y j = 0 := ih.1 x
      have hAy : ‖ex5_8_A y‖ ≤ ((n + 1 : ℝ))⁻¹ * ‖y‖ := by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
          lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        have hpos : (0 : ℝ) ≤ ((n + 1 : ℝ))⁻¹ := by positivity
        have hscale : ((n + 1 : ℝ))⁻¹ =
            (((n + 1 : ℝ))⁻¹ ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal) := by
          rw [← Real.rpow_mul hpos]; norm_num
        rw [hscale, ← Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
          ← tsum_mul_left]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
        have hsumA : Memℓp (ex5_8_A y : ℕ → ℂ) 2 := lp.memℓp (ex5_8_A y)
        have hsumy : Memℓp (y : ℕ → ℂ) 2 := lp.memℓp y
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hsumA hsumy
        rw [hsumA.tsum_eq_zero_add, ex5_8_A_apply_zero, norm_zero,
          Real.zero_rpow (by norm_num), zero_add]
        refine Summable.tsum_le_tsum (fun j ↦ ?_) ((_root_.summable_nat_add_iff 1).mpr hsumA)
          (hsumy.mul_left _)
        by_cases hj : j < n
        · simp [ex5_8_A_apply_succ, hy0 j hj]
        · rw [ex5_8_A_apply_succ, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : ‖((j + 2 : ℂ)⁻¹)‖ ≤ ((n + 1 : ℝ))⁻¹ := by
            rw [norm_inv]
            have hnorm_j : ‖(j + 2 : ℂ)‖ = (j : ℝ) + 2 := by
              rw [show (j + 2 : ℂ) = ((j + 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
            rw [hnorm_j]
            exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ j + 2))
          exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
      calc ‖(ex5_8_A ^ (n + 1)) x‖
          = ‖ex5_8_A y‖ := by rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
        _ ≤ ((n + 1 : ℝ))⁻¹ * ‖y‖ := hAy
        _ ≤ ((n + 1 : ℝ))⁻¹ * (‖ex5_8_A ^ n‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left ((ex5_8_A ^ n).le_opNorm x) (by positivity)
        _ ≤ ((n + 1 : ℝ))⁻¹ * (((n.factorial : ℝ))⁻¹ * ‖x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ih.2 (norm_nonneg x)) (by positivity)
        _ = (((n + 1).factorial : ℝ))⁻¹ * ‖x‖ := by
            rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_assoc]; push_cast; rfl
    exact ⟨hsupp, hnorm⟩

private lemma ex5_8_A_pow_single_zero (k : ℕ) :
    (ex5_8_A ^ k) (lp.single 2 0 (1 : ℂ)) =
      (((k + 1).factorial : ℂ)⁻¹) • lp.single 2 k (1 : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, ih, map_smul, ex5_8_A_single,
      smul_smul]
    congr 1
    have hfac : ((k + 1 + 1).factorial : ℂ) = ((k + 2 : ℂ)) * ((k + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul]
      push_cast; ring
    rw [hfac, mul_inv, mul_comm]

private lemma toLinearMap_pow_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (k : ℕ) (x : E) :
    ((T.toLinearMap : Module.End ℂ E) ^ k) x = (T ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, ih, pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    rfl

/-- Spectral identities for the weighted right shift $A$ in Example 5.8 (`main.tex:1501-1503`):
$\sigma(A) = \sigma_D(A) = \sigma_{des}(A) = \{0\}$ and $\mathrm{acc}\,\sigma(A) = \emptyset$. -/
theorem example5_8_A_spectra :
    spec ex5_8_A = {0} ∧
      drazinSpec ex5_8_A = {0} ∧
      descentSpec ex5_8_A = {0} ∧
      derivedSet (spec ex5_8_A) = ∅ := by
  have hspec_sub : spec ex5_8_A ⊆ {0} :=
    spec_subset_zero_of_norm_pow_le_inv_factorial fun n ↦ (norm_ex5_8_A_pow n).2
  have h0_des : (0 : ℂ) ∈ descentSpec ex5_8_A := by
    rw [mem_descentSpec_iff, zero_smul, sub_zero]
    rintro ⟨k, hk⟩
    have hmem_k : lp.single 2 k (1 : ℂ) ∈
        LinearMap.range ((ex5_8_A.toLinearMap : Module.End ℂ L2) ^ k) := by
      refine ⟨((k + 1).factorial : ℂ) • lp.single 2 0 (1 : ℂ), ?_⟩
      rw [map_smul, toLinearMap_pow_apply, ex5_8_A_pow_single_zero, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
    rw [hk] at hmem_k
    obtain ⟨u, hu⟩ := hmem_k
    rw [toLinearMap_pow_apply] at hu
    have hk_eval := congrArg (fun z : L2 ↦ z k) hu
    rw [(norm_ex5_8_A_pow (k + 1)).1 u k (Nat.lt_succ_self k), lp.single_apply_self] at hk_eval
    exact zero_ne_one hk_eval
  have hdes_sub_drazin : descentSpec ex5_8_A ⊆ drazinSpec ex5_8_A := by
    rw [drazinSpec_eq_union]; exact Set.subset_union_right
  have hdrazin_sub_spec : drazinSpec ex5_8_A ⊆ spec ex5_8_A :=
    (drazinSpec_subset_browderSpec ex5_8_A).trans (browderSpec_subset_spec ex5_8_A)
  have hdes : descentSpec ex5_8_A = {0} :=
    Set.Subset.antisymm (hdes_sub_drazin.trans (hdrazin_sub_spec.trans hspec_sub))
      (Set.singleton_subset_iff.mpr h0_des)
  have hdrazin : drazinSpec ex5_8_A = {0} :=
    Set.Subset.antisymm (hdrazin_sub_spec.trans hspec_sub)
      (hdes ▸ hdes_sub_drazin)
  have hspec : spec ex5_8_A = {0} :=
    Set.Subset.antisymm hspec_sub (hdrazin ▸ hdrazin_sub_spec)
  have hacc : derivedSet (spec ex5_8_A) = ∅ := by
    rw [hspec]; exact derivedSet_eq_empty_of_finite (Set.finite_singleton 0)
  exact ⟨hspec, hdrazin, hdes, hacc⟩

/-- The Hilbert direct sum $X_n \oplus \ell^2 \oplus \ell^2$ for Example 5.8 (`main.tex:1509`),
where $X_n = \mathbb{C}^n$ (`EuclideanSpace ℂ (Fin n)`) is an $n$-dimensional complex Hilbert
space. -/
abbrev Ex5_8_Space (n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℂ (Fin n) × WithLp 2 (L2 × L2))

private def ex5_8_equiv (n : ℕ) :
    Ex5_8_Space n ≃L[ℂ] EuclideanSpace ℂ (Fin n) × (L2 × L2) :=
  (prodWithLp2Equiv (EuclideanSpace ℂ (Fin n)) (WithLp 2 (L2 × L2))).trans
    ((ContinuousLinearEquiv.refl ℂ (EuclideanSpace ℂ (Fin n))).prodCongr
      (prodWithLp2Equiv L2 L2))

/-- The $3 \times 3$ diagonal block operator $T = 0_{X_n} \oplus 3 I_{\ell^2} \oplus (5 I_{\ell^2} +
A)$ on $X_n \oplus \ell^2 \oplus \ell^2$ from Example 5.8 (`main.tex:1503-1509`). -/
def ex5_8_T (n : ℕ) : Ex5_8_Space n →L[ℂ] Ex5_8_Space n :=
  (ex5_8_equiv n).symm.conjContinuousAlgEquiv
    ((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).prodMap
      (((3 : ℂ) • ContinuousLinearMap.id ℂ L2).prodMap
        ((5 : ℂ) • ContinuousLinearMap.id ℂ L2 + ex5_8_A)))

theorem ex5_8_T_apply (n : ℕ) (p : Ex5_8_Space n) :
    ex5_8_T n p =
      WithLp.toLp 2
        (0, WithLp.toLp 2
          ((3 : ℂ) • (WithLp.ofLp (WithLp.ofLp p).2).1,
            (5 : ℂ) • (WithLp.ofLp (WithLp.ofLp p).2).2 +
              ex5_8_A (WithLp.ofLp (WithLp.ofLp p).2).2)) := by
  suffices Prod.map ((3 : ℂ) • id) ((5 : ℂ) • id + ⇑ex5_8_A) (WithLp.snd p).ofLp =
      ((3 : ℂ) • (WithLp.snd p).fst,
        (5 : ℂ) • (WithLp.snd p).snd + ex5_8_A (WithLp.snd p).snd) by
    simpa [ex5_8_T, ex5_8_equiv, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  exact Prod.ext (by simp) (by simp)

private lemma prodMap_sub_smul_id {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) (μ : ℂ) :
    A.prodMap B - μ • ContinuousLinearMap.id ℂ (E × F) =
      (A - μ • ContinuousLinearMap.id ℂ E).prodMap (B - μ • ContinuousLinearMap.id ℂ F) :=
  ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)

private lemma spec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    spec (A.prodMap B) = spec A ∪ spec B := by
  ext μ
  simp only [mem_spec_iff, Set.mem_union, prodMap_sub_smul_id, isUnit_prodMap_iff, not_and_or]

private lemma isDrazinInvertible_prodMap_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    IsDrazinInvertible (A.prodMap B) ↔ IsDrazinInvertible A ∧ IsDrazinInvertible B := by
  rw [show A.prodMap B = upperTriangularBlock A B 0 from
    (upperTriangularBlock_zero_corner A B).symm]
  constructor
  · intro h
    obtain ⟨hasc, hdsc⟩ :=
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp h
    have hascA := hasFiniteAscent_left_of_upperTriangularBlock hasc
    have hdscB := hasFiniteDescent_right_of_upperTriangularBlock hdsc
    have hswap : (ContinuousLinearEquiv.prodComm ℂ E F).conjContinuousAlgEquiv
        (upperTriangularBlock A B 0) = upperTriangularBlock B A 0 :=
      ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext
        (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply])
        (by simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply])
    have hDswap : IsDrazinInvertible (upperTriangularBlock B A 0) := by
      rw [← hswap]
      obtain ⟨X, k, hXk⟩ := h
      exact ⟨(ContinuousLinearEquiv.prodComm ℂ E F).conjContinuousAlgEquiv X, k,
        hXk.map (ContinuousLinearEquiv.prodComm ℂ E F).conjContinuousAlgEquiv⟩
    obtain ⟨hasc', hdsc'⟩ :=
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mp hDswap
    exact ⟨ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
        ⟨hascA, hasFiniteDescent_right_of_upperTriangularBlock hdsc'⟩,
      ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent.mpr
        ⟨hasFiniteAscent_left_of_upperTriangularBlock hasc', hdscB⟩⟩
  · rintro ⟨hA, hB⟩
    exact isDrazinInvertible_upperTriangularBlock_of_left_right 0 hA hB

private lemma drazinSpec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    drazinSpec (A.prodMap B) = drazinSpec A ∪ drazinSpec B := by
  ext μ
  simp only [mem_drazinSpec_iff, Set.mem_union, prodMap_sub_smul_id,
    isDrazinInvertible_prodMap_iff, not_and_or]

private lemma isBrowder_iff_isFredholm_and_isDrazinInvertible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {T : E →L[ℂ] E} :
    T.IsBrowder ↔ T.IsFredholm ∧ IsDrazinInvertible T := by
  rw [ContinuousLinearMap.isBrowder_iff,
    ContinuousLinearMap.isDrazinInvertible_iff_hasFiniteAscent_and_hasFiniteDescent]

private lemma browderSpec_prodMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] E) (B : F →L[ℂ] F) :
    browderSpec (A.prodMap B) = browderSpec A ∪ browderSpec B := by
  ext μ
  simp only [mem_browderSpec_iff, Set.mem_union, prodMap_sub_smul_id,
    isBrowder_iff_isFredholm_and_isDrazinInvertible,
    isFredholm_prodMap_iff', isDrazinInvertible_prodMap_iff]
  tauto

private lemma smul_id_add_sub_smul_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) (T : E →L[ℂ] E) (μ : ℂ) :
    (c • ContinuousLinearMap.id ℂ E + T) - μ • ContinuousLinearMap.id ℂ E =
      T - (μ - c) • ContinuousLinearMap.id ℂ E := by
  ext x; simp [sub_smul]; abel

/-- Exact spectrum, Browder spectrum, Drazin spectrum, and accumulation-point spectrum of
$T = 0_{X_n} \oplus 3 I_{\ell^2} \oplus (5 I_{\ell^2} + A)$ for $n > 0$ (`main.tex:1509-1511`). -/
theorem example5_8_T_spectra (n : ℕ) (hn : 0 < n) :
    spec (ex5_8_T n) = {0, 3, 5} ∧
      browderSpec (ex5_8_T n) = {3, 5} ∧
      drazinSpec (ex5_8_T n) = {5} ∧
      derivedSet (spec (ex5_8_T n)) = ∅ := by
  obtain ⟨hspecA, hdrazinA, _, _⟩ := example5_8_A_spectra
  have hbrowderA : browderSpec ex5_8_A = {0} :=
    Set.Subset.antisymm ((browderSpec_subset_spec ex5_8_A).trans hspecA.subset)
      (hdrazinA ▸ drazinSpec_subset_browderSpec ex5_8_A)
  have hD_Xn : drazinSpec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅ :=
    drazinSpec_zero
  have hB_Xn : browderSpec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = ∅ := by
    ext μ
    simp only [mem_browderSpec_iff, Set.mem_empty_iff_false, iff_false, not_not]
    rw [isBrowder_iff_isFredholm_and_isDrazinInvertible]
    refine ⟨?_, ?_⟩
    · have hclosed : IsClosed
          (((0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) -
              μ • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).range :
            Set (EuclideanSpace ℂ (Fin n))) :=
        Submodule.isClosed_of_finiteDimensional _
      exact (ContinuousLinearMap.isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker _).mpr
        ⟨.of_isClosed_range_of_finite_ker _ hclosed inferInstance,
          .of_cofg_range _ inferInstance⟩
    · have hnot : μ ∉ drazinSpec
          (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
        rw [hD_Xn]; exact Set.notMem_empty μ
      exact not_not.mp (mt mem_drazinSpec_iff.mpr hnot)
  have hS_Xn : spec (0 : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = {0} := by
    refine Set.Subset.antisymm spec_zero_subset ?_
    rw [Set.singleton_subset_iff, mem_spec_iff, zero_smul, sub_zero]
    intro hu
    have hinj := (isUnit_iff_bijective.mp hu).1
    have hv : EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ) = 0 := hinj (by simp)
    have h10 := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v ⟨0, hn⟩) hv
    simp at h10
  have h0_L2_b : browderSpec (0 : L2 →L[ℂ] L2) = {0} :=
    Set.Subset.antisymm ((browderSpec_subset_spec _).trans spec_zero_subset)
      (Set.singleton_subset_iff.mpr
        (weylSpec_subset_browderSpec _
          (essentialSpec_subset_weylSpec _
            (katoSpec_subset_essentialSpec _ zero_mem_katoSpec_zero_L2))))
  have h0_L2_s : spec (0 : L2 →L[ℂ] L2) = {0} :=
    Set.Subset.antisymm spec_zero_subset (h0_L2_b ▸ browderSpec_subset_spec _)
  have h3_eq : (3 : ℂ) • ContinuousLinearMap.id ℂ L2 =
      (3 : ℂ) • ContinuousLinearMap.id ℂ L2 + (0 : L2 →L[ℂ] L2) := by simp
  have h3_s : spec ((3 : ℂ) • ContinuousLinearMap.id ℂ L2) = {3} := by
    ext μ
    rw [h3_eq, mem_spec_iff, smul_id_add_sub_smul_id, ← mem_spec_iff, h0_L2_s,
      Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  have h3_b : browderSpec ((3 : ℂ) • ContinuousLinearMap.id ℂ L2) = {3} := by
    ext μ
    rw [h3_eq, mem_browderSpec_iff, smul_id_add_sub_smul_id, ← mem_browderSpec_iff, h0_L2_b,
      Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  have h3_D : drazinSpec ((3 : ℂ) • ContinuousLinearMap.id ℂ L2) = ∅ := by
    ext μ
    rw [h3_eq, mem_drazinSpec_iff, smul_id_add_sub_smul_id, ← mem_drazinSpec_iff, drazinSpec_zero]
    simp
  have h5_s : spec ((5 : ℂ) • ContinuousLinearMap.id ℂ L2 + ex5_8_A) = {5} := by
    ext μ
    rw [mem_spec_iff, smul_id_add_sub_smul_id, ← mem_spec_iff, hspecA,
      Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  have h5_b : browderSpec ((5 : ℂ) • ContinuousLinearMap.id ℂ L2 + ex5_8_A) = {5} := by
    ext μ
    rw [mem_browderSpec_iff, smul_id_add_sub_smul_id, ← mem_browderSpec_iff, hbrowderA,
      Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  have h5_D : drazinSpec ((5 : ℂ) • ContinuousLinearMap.id ℂ L2 + ex5_8_A) = {5} := by
    ext μ
    rw [mem_drazinSpec_iff, smul_id_add_sub_smul_id, ← mem_drazinSpec_iff, hdrazinA,
      Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]
  have hT_s : spec (ex5_8_T n) = {0, 3, 5} := by
    rw [ex5_8_T, spec_conjContinuousAlgEquiv, spec_prodMap, spec_prodMap, hS_Xn, h3_s, h5_s]
    ext μ; simp; tauto
  have hT_b : browderSpec (ex5_8_T n) = {3, 5} := by
    rw [ex5_8_T, browderSpec_conjContinuousAlgEquiv, browderSpec_prodMap, browderSpec_prodMap,
      hB_Xn, h3_b, h5_b]
    ext μ; simp; tauto
  have hT_D : drazinSpec (ex5_8_T n) = {5} := by
    rw [ex5_8_T, drazinSpec_conjContinuousAlgEquiv, drazinSpec_prodMap, drazinSpec_prodMap,
      hD_Xn, h3_D, h5_D]
    simp
  have hT_acc : derivedSet (spec (ex5_8_T n)) = ∅ := by
    rw [hT_s]
    exact derivedSet_eq_empty_of_finite (by simp)
  exact ⟨hT_s, hT_b, hT_D, hT_acc⟩

/-- Polynomially convex hulls of $\sigma(T)$, $\sigma_b(T)$, $\sigma_D(T)$, and $\mathrm{acc}\,
\sigma(T)$ in Example 5.8 (`main.tex:1509-1511`). -/
theorem example5_8_T_hulls (n : ℕ) (hn : 0 < n) :
    Complex.polynomialHull (spec (ex5_8_T n)) = {0, 3, 5} ∧
      Complex.polynomialHull (browderSpec (ex5_8_T n)) = {3, 5} ∧
      Complex.polynomialHull (drazinSpec (ex5_8_T n)) = {5} ∧
      Complex.polynomialHull (derivedSet (spec (ex5_8_T n))) = ∅ := by
  obtain ⟨hT_s, hT_b, hT_D, hT_acc⟩ := example5_8_T_spectra n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT_s]; exact polynomialHull_eq_self_of_finite (by simp)
  · rw [hT_b]; exact polynomialHull_eq_self_of_finite (by simp)
  · rw [hT_D]; exact polynomialHull_eq_self_of_finite (by simp)
  · rw [hT_acc]; exact polynomialHull_eq_self_of_finite Set.finite_empty

/-- Example 5.8 (`main.tex:1511-1512`): for every $n > 0$, all three inclusions in the
polynomially convex hull chain $\eta(\sigma(T)) \supseteq \eta(\sigma_b(T)) \supseteq
\eta(\sigma_D(T)) \supseteq \eta(\mathrm{acc}\,\sigma(T))$ are strict. -/
theorem example5_8 (n : ℕ) (hn : 0 < n) :
    Complex.polynomialHull (spec (ex5_8_T n)) ≠
        Complex.polynomialHull (browderSpec (ex5_8_T n)) ∧
      Complex.polynomialHull (browderSpec (ex5_8_T n)) ≠
        Complex.polynomialHull (drazinSpec (ex5_8_T n)) ∧
      Complex.polynomialHull (drazinSpec (ex5_8_T n)) ≠
        Complex.polynomialHull (derivedSet (spec (ex5_8_T n))) := by
  obtain ⟨hs, hb, hD, hacc⟩ := example5_8_T_hulls n hn
  rw [hs, hb, hD, hacc]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (0 : ℂ) ∈ ({3, 5} : Set ℂ) := h ▸ by simp
    norm_num at h0
  · have h3 : (3 : ℂ) ∈ ({5} : Set ℂ) := h ▸ by simp
    norm_num at h3
  · have h5 : (5 : ℂ) ∈ (∅ : Set ℂ) := h ▸ by simp
    exact h5

/-! ### 3. Example 5.9 (`main.tex:1522-1531`) -/

private def diagInvSqrt : L2 →L[ℂ] L2 := by
  have hinv_le : ∀ n : ℕ, ‖((Real.sqrt (n + 1) : ℂ)⁻¹)‖ ≤ 1 := fun n ↦ by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : (1 : ℝ) ≤ Real.sqrt (n + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (n + 1) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact inv_le_one_of_one_le₀ h1
  have hmem : ∀ x : L2, Memℓp (fun n : ℕ ↦ ((Real.sqrt (n + 1) : ℂ)⁻¹) * x n) 2 := by
    intro x
    have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hx
    rw [norm_mul]
    have hmul : ‖((Real.sqrt (n + 1) : ℂ)⁻¹)‖ * ‖x n‖ ≤ ‖x n‖ := by
      simpa using mul_le_mul_of_nonneg_right (hinv_le n) (norm_nonneg (x n))
    exact Real.rpow_le_rpow (by positivity) hmul (by norm_num)
  let L : L2 →ₗ[ℂ] L2 :=
    { toFun := fun x ↦ ⟨fun n ↦ ((Real.sqrt (n + 1) : ℂ)⁻¹) * x n, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        change ((Real.sqrt (n + 1) : ℂ)⁻¹) * (x n + y n) =
          ((Real.sqrt (n + 1) : ℂ)⁻¹) * x n + ((Real.sqrt (n + 1) : ℂ)⁻¹) * y n
        ring
      map_smul' := fun c x ↦ by
        ext n
        change ((Real.sqrt (n + 1) : ℂ)⁻¹) * (c * x n) =
          c * (((Real.sqrt (n + 1) : ℂ)⁻¹) * x n)
        ring }
  refine L.mkContinuous 1 fun x ↦ ?_
  rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
    lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
  have hx : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx
  have hLx : Memℓp (L x : ℕ → ℂ) 2 := lp.memℓp (L x)
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hLx
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hLx hx
  change ‖((Real.sqrt (n + 1) : ℂ)⁻¹) * x n‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖x n‖ ^ (2 : ℝ≥0∞).toReal
  rw [norm_mul]
  exact Real.rpow_le_rpow (by positivity)
    (by simpa using mul_le_mul_of_nonneg_right (hinv_le n) (norm_nonneg (x n))) (by norm_num)

private lemma diagInvSqrt_apply (x : L2) (n : ℕ) :
    diagInvSqrt x n = ((Real.sqrt (n + 1) : ℂ)⁻¹) * x n := rfl

/-- Upper-left block $A = 0$ on $\ell^2$ in Example 5.9 (`main.tex:1522`). -/
def ex5_9_A : L2 →L[ℂ] L2 := 0

/-- Lower-right block $B\{x_1, x_2, x_3, \dots\} = \{x_2, x_4, x_6, \dots\}$ on $\ell^2$ in
Example 5.9 (`main.tex:1524`). -/
def ex5_9_B : L2 →L[ℂ] L2 := evenExtractShift

/-- Upper-right corner $C\{x_1, x_2, x_3, \dots\} = \{x_1, \frac{1}{\sqrt{2}} x_3,
\frac{1}{\sqrt{3}} x_5, \dots\}$ on $\ell^2$ in Example 5.9 (`main.tex:1525-1526`). -/
def ex5_9_C : L2 →L[ℂ] L2 := diagInvSqrt.comp (evenSlotIsometry†)

@[simp] theorem ex5_9_C_apply (x : L2) (k : ℕ) :
    ex5_9_C x k = ((Real.sqrt (k + 1) : ℂ)⁻¹) * x (2 * k) := by
  rw [ex5_9_C, comp_apply, diagInvSqrt_apply, oddExtractShift_apply]

/-- The $2 \times 2$ block operator $M_C$ on $\ell^2 \oplus \ell^2$ in Example 5.9
(`main.tex:1527`). -/
def ex5_9_M : (L2 × L2) →L[ℂ] (L2 × L2) :=
  upperTriangularBlock ex5_9_A ex5_9_B ex5_9_C

private lemma ex5_9_C_single_mem_range (k : ℕ) (c : ℂ) :
    lp.single 2 k c ∈ ex5_9_C.range := by
  refine ⟨lp.single 2 (2 * k) ((Real.sqrt (k + 1) : ℂ) * c), ?_⟩
  change ex5_9_C (lp.single 2 (2 * k) ((Real.sqrt (k + 1) : ℂ) * c)) = lp.single 2 k c
  ext j
  rw [ex5_9_C_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [lp.single_apply_self, lp.single_apply_self, ← mul_assoc]
    have hpos : (0 : ℝ) < Real.sqrt (j + 1) :=
      Real.sqrt_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hne : (Real.sqrt (j + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [inv_mul_cancel₀ hne, one_mul]
  · have h2 : 2 * j ≠ 2 * k := by omega
    simp [lp.single_apply, Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne h2]

private lemma ex5_9_C_range_ne_top : ex5_9_C.range ≠ ⊤ := by
  have hmem_harmonic_sq : Memℓp (fun k : ℕ ↦ ((k + 1 : ℂ)⁻¹)) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hs : Summable (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ : ℝ)) :=
      (_root_.summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    refine hs.congr fun k ↦ ?_
    have hnorm : ‖((k + 1 : ℂ)⁻¹)‖ = ((k : ℝ) + 1)⁻¹ := by
      rw [norm_inv, show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hnorm, show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two, inv_pow]
    push_cast
    rfl
  let yBad : L2 := ⟨fun k ↦ ((k + 1 : ℂ)⁻¹), hmem_harmonic_sq⟩
  intro htop
  have hy : yBad ∈ ex5_9_C.range := htop ▸ Submodule.mem_top
  obtain ⟨x, hx⟩ := hy
  have hx' : ex5_9_C x = yBad := hx
  have hx_mem : Memℓp (x : ℕ → ℂ) 2 := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx_mem
  have heven_sum : Summable (fun k : ℕ ↦ ‖x (2 * k)‖ ^ (2 : ℝ≥0∞).toReal) :=
    hx_mem.comp_injective (fun _ _ h ↦ by omega)
  have hharm : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
    refine heven_sum.congr fun k ↦ ?_
    have hk : ex5_9_C x k = ((k + 1 : ℂ)⁻¹) := congrArg (fun z : L2 ↦ z k) hx'
    rw [ex5_9_C_apply] at hk
    have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos_sq : (0 : ℝ) < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hpos_k
    have hnorm_eq := congrArg norm hk
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos_sq.le, norm_inv,
      show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hpos_k.le] at hnorm_eq
    have hx_simp : ‖x (2 * k)‖ = Real.sqrt (k + 1) * ((k : ℝ) + 1)⁻¹ := by
      calc ‖x (2 * k)‖ = Real.sqrt (k + 1) * ((Real.sqrt (k + 1))⁻¹ * ‖x (2 * k)‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos_sq.ne', one_mul]
        _ = Real.sqrt (k + 1) * ((k : ℝ) + 1)⁻¹ := by rw [hnorm_eq]
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, Real.rpow_two, hx_simp, mul_pow,
      Real.sq_sqrt hpos_k.le]
    push_cast
    field_simp [hpos_k.ne']
  exact Real.not_summable_natCast_inv ((_root_.summable_nat_add_iff 1).mp hharm)

private lemma not_isClosed_ex5_9_C_range : ¬ IsClosed (ex5_9_C.range : Set L2) := by
  intro hcl
  apply ex5_9_C_range_ne_top
  let _ : CompleteSpace ex5_9_C.range := hcl.completeSpace_coe
  rw [eq_top_iff]
  intro y _
  have horth_zero : y - (ex5_9_C.range.starProjection y : L2) = 0 := by
    have hmem_orth : y - (ex5_9_C.range.starProjection y : L2) ∈ ex5_9_C.rangeᗮ :=
      Submodule.sub_starProjection_mem_orthogonal y
    ext k
    rw [lp_apply_eq_inner_single, lp.coeFn_zero, Pi.zero_apply]
    exact (Submodule.mem_orthogonal ex5_9_C.range _).mp hmem_orth _
      (ex5_9_C_single_mem_range k 1)
  rw [sub_eq_zero.mp horth_zero]
  exact Submodule.starProjection_apply_mem ex5_9_C.range y

private lemma ex5_9_M_range_eq :
    ex5_9_M.range = ex5_9_C.range.prod ⊤ := by
  ext ⟨u, v⟩
  simp only [LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_top, and_true]
  constructor
  · rintro ⟨⟨x, y⟩, hxy⟩
    refine ⟨y, ?_⟩
    have h1 := congrArg Prod.fst hxy
    simpa [ex5_9_M, ex5_9_A, upperTriangularBlock_apply] using h1
  · rintro ⟨y₀, rfl⟩
    let w : L2 := evenSlotIsometry ((evenSlotIsometry†) y₀) + oddSlotIsometry v
    refine ⟨(0, w), ?_⟩
    change ex5_9_M (0, w) = (ex5_9_C y₀, v)
    rw [ex5_9_M, upperTriangularBlock_apply]
    refine Prod.ext ?_ ?_
    · ext k
      simp only [ex5_9_A, zero_apply, zero_add, ex5_9_C_apply, w, lp.coeFn_add, Pi.add_apply,
        evenSlotIsometry_apply_even, oddSlotIsometry_apply_even, add_zero, oddExtractShift_apply]
    · ext k
      simp [ex5_9_B, w]

private lemma ex5_9_M_pow_succ_range_eq (n : ℕ) :
    LinearMap.range ((ex5_9_M.toLinearMap : Module.End ℂ (L2 × L2)) ^ (n + 1)) =
      ex5_9_C.range.prod ⊤ := by
  induction n with
  | zero => simpa [pow_one] using ex5_9_M_range_eq
  | succ n ih =>
    refine le_antisymm ?_ ?_
    · rw [pow_succ']
      exact (LinearMap.range_comp_le_range _ _).trans ex5_9_M_range_eq.le
    · rintro ⟨u, v⟩ huv
      have huv' : (u, v) ∈ ex5_9_M.range := ex5_9_M_range_eq.symm ▸ huv
      obtain ⟨⟨x, y⟩, hxy⟩ := huv'
      have h0y_eq : ex5_9_M (0, y) = (u, v) := by
        simpa [ex5_9_M, ex5_9_A, upperTriangularBlock_apply] using hxy
      have h0y_mem : ((0 : L2), y) ∈
          LinearMap.range ((ex5_9_M.toLinearMap : Module.End ℂ (L2 × L2)) ^ (n + 1)) := by
        rw [ih]
        exact ⟨⟨0, map_zero ex5_9_C⟩, trivial⟩
      obtain ⟨p, hp⟩ := h0y_mem
      refine ⟨p, ?_⟩
      rw [pow_succ', _root_.mul_apply_eq_comp, hp]
      exact h0y_eq

private lemma isRightDrazin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsRightDrazin (0 : E →L[ℂ] E) := by
  rw [isRightDrazin_iff]
  refine ⟨⟨1, (hasDescentAt_iff _ 1).mpr (by simp)⟩, ?_⟩
  rcases (descent (0 : E →L[ℂ] E).toLinearMap).toNat with _ | n
  · rw [pow_zero]
    have htop : LinearMap.range (1 : Module.End ℂ E) = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
    rw [htop]; exact isClosed_univ
  · have h0pow : ((0 : E →L[ℂ] E).toLinearMap : Module.End ℂ E) ^ (n + 1) = 0 := by
      simp [zero_pow (Nat.succ_ne_zero n)]
    rw [h0pow, LinearMap.range_zero]
    exact isClosed_singleton

private lemma isRightDrazin_of_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : Function.Surjective T) : IsRightDrazin T := by
  have hpow_surj : ∀ n : ℕ, Function.Surjective ((T.toLinearMap : Module.End ℂ E) ^ n) := by
    intro n
    induction n with
    | zero => exact fun x ↦ ⟨x, rfl⟩
    | succ n ih =>
      rw [pow_succ']
      exact hT.comp ih
  have hran : ∀ n : ℕ, LinearMap.range ((T.toLinearMap : Module.End ℂ E) ^ n) = ⊤ :=
    fun n ↦ LinearMap.range_eq_top.mpr (hpow_surj n)
  rw [isRightDrazin_iff]
  refine ⟨⟨0, (hasDescentAt_iff _ 0).mpr (by rw [hran 0, hran 1])⟩, ?_⟩
  rw [hran]
  exact isClosed_univ

/-- Example 5.9 (`main.tex:1522-1531`, right Drazin spectrum): $0 \notin \sigma_{rD}(A) \cup
\sigma_{rD}(B)$, $0 \in \sigma_{rD}(M_C)$, $\sigma_{rD}(M_C) \not\subseteq \sigma_{rD}(A) \cup
\sigma_{rD}(B)$, and $\sigma_{rD}$ fails the generalized filling-in-hole property. -/
theorem example5_9_rightDrazin :
    (0 : ℂ) ∉ rightDrazinSpec ex5_9_A ∪ rightDrazinSpec ex5_9_B ∧
      (0 : ℂ) ∈ rightDrazinSpec ex5_9_M ∧
      ¬ (rightDrazinSpec ex5_9_M ⊆ rightDrazinSpec ex5_9_A ∪ rightDrazinSpec ex5_9_B) ∧
      ¬ HasGeneralizedFillingInHole
          (rightDrazinSpec ex5_9_A) (rightDrazinSpec ex5_9_B) (rightDrazinSpec ex5_9_M) := by
  have h0A : (0 : ℂ) ∉ rightDrazinSpec ex5_9_A := by
    rw [mem_rightDrazinSpec_iff, zero_smul, sub_zero, ex5_9_A]
    exact fun h ↦ h isRightDrazin_zero
  have h0B : (0 : ℂ) ∉ rightDrazinSpec ex5_9_B := by
    rw [mem_rightDrazinSpec_iff, zero_smul, sub_zero, ex5_9_B]
    exact fun h ↦ h (isRightDrazin_of_surjective surjective_evenExtractShift)
  have h0AB : (0 : ℂ) ∉ rightDrazinSpec ex5_9_A ∪ rightDrazinSpec ex5_9_B := by
    rintro (hA | hB)
    · exact h0A hA
    · exact h0B hB
  have h0M : (0 : ℂ) ∈ rightDrazinSpec ex5_9_M := by
    rw [mem_rightDrazinSpec_iff, zero_smul, sub_zero, isRightDrazin_iff]
    rintro ⟨hdsc, hcl⟩
    rcases hdn : (descent ex5_9_M.toLinearMap).toNat with _ | n
    · have hdesc_eq : descent ex5_9_M.toLinearMap = (0 : ℕ) := by
        have h := (ENat.natCast_toNat ((descent_lt_top_iff _).mpr hdsc).ne).symm
        rwa [hdn] at h
      have h0at : HasDescentAt ex5_9_M.toLinearMap 0 :=
        ((descent_eq_natCast_iff _ 0).mp hdesc_eq).1
      have hran01 : LinearMap.range (ex5_9_M.toLinearMap ^ 0) =
          LinearMap.range (ex5_9_M.toLinearMap ^ 1) := (hasDescentAt_iff _ 0).mp h0at
      have htop : LinearMap.range (1 : Module.End ℂ (L2 × L2)) = ⊤ :=
        LinearMap.range_eq_top.mpr fun p ↦ ⟨p, rfl⟩
      rw [pow_zero, htop, ex5_9_M_pow_succ_range_eq 0] at hran01
      apply ex5_9_C_range_ne_top
      rw [eq_top_iff]
      intro u _
      have hu : (u, (0 : L2)) ∈ (⊤ : Submodule ℂ (L2 × L2)) := trivial
      rw [hran01] at hu
      exact hu.1
    · rw [hdn, ex5_9_M_pow_succ_range_eq n] at hcl
      apply not_isClosed_ex5_9_C_range
      have hpre : (ex5_9_C.range : Set L2) =
          (fun u : L2 ↦ (u, (0 : L2))) ⁻¹'
            ((ex5_9_C.range.prod ⊤ : Submodule ℂ (L2 × L2)) : Set (L2 × L2)) := by
        ext u; simp
      rw [hpre]
      exact hcl.preimage (continuous_id.prodMk continuous_const)
  refine ⟨h0AB, h0M, fun hsub ↦ h0AB (hsub h0M), fun hgen ↦ ?_⟩
  have hsub : rightDrazinSpec ex5_9_M ⊆ rightDrazinSpec ex5_9_A ∪ rightDrazinSpec ex5_9_B := by
    rw [(hasGeneralizedFillingInHole_iff.mp hgen).1]; exact Set.subset_union_left
  exact h0AB (hsub h0M)

/-- Dual upper-left block $A' = B^\dagger = \mathrm{oddSlotIsometry}$ on $\ell^2$ for the
left-Drazin part of Example 5.9 (`main.tex:1529-1531`). -/
def ex5_9_dual_A : L2 →L[ℂ] L2 := oddSlotIsometry

/-- Dual lower-right block $B' = 0$ on $\ell^2$ for the left-Drazin part of Example 5.9. -/
def ex5_9_dual_B : L2 →L[ℂ] L2 := 0

/-- Dual upper-right corner $C' = C^\dagger$ on $\ell^2$ for the left-Drazin part of Example 5.9. -/
def ex5_9_dual_C : L2 →L[ℂ] L2 := ex5_9_C†

/-- Dual $2 \times 2$ block operator $M_{C'}$ on $\ell^2 \oplus \ell^2$ for the left-Drazin part of
Example 5.9 (`main.tex:1529-1531`). -/
def ex5_9_dual_M : (L2 × L2) →L[ℂ] (L2 × L2) :=
  upperTriangularBlock ex5_9_dual_A ex5_9_dual_B ex5_9_dual_C

private lemma precomp_adjoint_pow_toDual {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (k : ℕ) (y : H) :
    (((precomp ℂ (T†) : StrongDual ℂ H →L[ℂ] StrongDual ℂ H).toLinearMap :
        Module.End ℂ (StrongDual ℂ H)) ^ k) (InnerProductSpace.toDual ℂ H y) =
      InnerProductSpace.toDual ℂ H (((T.toLinearMap : Module.End ℂ H) ^ k) y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih]
    have h0 := precomp_adjoint_toDual T 0 (((T.toLinearMap : Module.End ℂ H) ^ k) y)
    simpa using h0

private lemma isLeftDrazin_adjoint_iff_isRightDrazin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    IsLeftDrazin (T†) ↔ IsRightDrazin T := by
  rw [isLeftDrazin_iff_isRightDrazin_precomp]
  set S : StrongDual ℂ H →L[ℂ] StrongDual ℂ H := precomp ℂ (T†)
  let e := InnerProductSpace.toDual ℂ H
  have hran_img : ∀ k : ℕ,
      (LinearMap.range ((S.toLinearMap : Module.End ℂ (StrongDual ℂ H)) ^ k) :
          Set (StrongDual ℂ H)) =
        e '' (LinearMap.range ((T.toLinearMap : Module.End ℂ H) ^ k) : Set H) := by
    intro k
    ext φ
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_image]
    constructor
    · rintro ⟨ψ, rfl⟩
      refine ⟨(S.toLinearMap ^ k |> fun _ ↦ (T.toLinearMap ^ k) (e.symm ψ)),
        ⟨e.symm ψ, rfl⟩, ?_⟩
      have h := precomp_adjoint_pow_toDual T k (e.symm ψ)
      rw [e.apply_symm_apply] at h
      exact h.symm
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨e y, precomp_adjoint_pow_toDual T k y⟩
  have hdesc_at : ∀ k : ℕ, HasDescentAt S.toLinearMap k ↔ HasDescentAt T.toLinearMap k := fun k ↦ by
    rw [hasDescentAt_iff, hasDescentAt_iff]
    calc LinearMap.range (S.toLinearMap ^ k) = LinearMap.range (S.toLinearMap ^ (k + 1))
        ↔ (LinearMap.range (S.toLinearMap ^ k) : Set (StrongDual ℂ H)) =
            (LinearMap.range (S.toLinearMap ^ (k + 1)) : Set (StrongDual ℂ H)) :=
          SetLike.ext'_iff
      _ ↔ e '' (LinearMap.range (T.toLinearMap ^ k) : Set H) =
            e '' (LinearMap.range (T.toLinearMap ^ (k + 1)) : Set H) := by
          rw [hran_img k, hran_img (k + 1)]
      _ ↔ (LinearMap.range (T.toLinearMap ^ k) : Set H) =
            (LinearMap.range (T.toLinearMap ^ (k + 1)) : Set H) :=
          Set.image_eq_image e.injective
      _ ↔ LinearMap.range (T.toLinearMap ^ k) = LinearMap.range (T.toLinearMap ^ (k + 1)) :=
          SetLike.ext'_iff.symm
  have hfin_iff : HasFiniteDescent S.toLinearMap ↔ HasFiniteDescent T.toLinearMap :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, (hdesc_at k).mp hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, (hdesc_at k).mpr hk⟩⟩
  have hdesc_eq : descent S.toLinearMap = descent T.toLinearMap := by
    by_cases hf : HasFiniteDescent T.toLinearMap
    · have hfS : HasFiniteDescent S.toLinearMap := hfin_iff.mpr hf
      apply le_antisymm
      · set d := (descent T.toLinearMap).toNat
        have hd : descent T.toLinearMap = d :=
          (ENat.natCast_toNat ((descent_lt_top_iff _).mpr hf).ne).symm
        rw [hd, descent_le_natCast_iff]
        exact (hdesc_at d).mpr (((descent_eq_natCast_iff _ d).mp hd).1)
      · set d := (descent S.toLinearMap).toNat
        have hd : descent S.toLinearMap = d :=
          (ENat.natCast_toNat ((descent_lt_top_iff _).mpr hfS).ne).symm
        rw [hd, descent_le_natCast_iff]
        exact (hdesc_at d).mp (((descent_eq_natCast_iff _ d).mp hd).1)
    · have hfS : ¬ HasFiniteDescent S.toLinearMap := mt hfin_iff.mp hf
      rw [(descent_eq_top_iff _).mpr hfS, (descent_eq_top_iff _).mpr hf]
  have himg := e.toHomeomorph.isClosed_image
    (s := (LinearMap.range ((T.toLinearMap : Module.End ℂ H) ^ (descent T.toLinearMap).toNat) :
      Set H))
  change IsClosed (e '' _) ↔ _ at himg
  rw [isRightDrazin_iff, isRightDrazin_iff, hfin_iff, hdesc_eq,
    hran_img (descent T.toLinearMap).toNat, himg]

private lemma isRightDrazin_conjContinuousAlgEquiv_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (T : E →L[ℂ] E) :
    IsRightDrazin (e.conjContinuousAlgEquiv T) ↔ IsRightDrazin T := by
  have hpow : ∀ k : ℕ, (LinearMap.range (((e.conjContinuousAlgEquiv T).toLinearMap :
      Module.End ℂ F) ^ k) : Set F) =
      e '' (LinearMap.range ((T.toLinearMap : Module.End ℂ E) ^ k) : Set E) := by
    intro k
    have hconj_pow : ∀ x : F, (((e.conjContinuousAlgEquiv T).toLinearMap :
        Module.End ℂ F) ^ k) x = e (((T.toLinearMap : Module.End ℂ E) ^ k) (e.symm x)) := by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih]
        change e (T (e.symm (e (((T.toLinearMap : Module.End ℂ E) ^ k) (e.symm x))))) = _
        rw [e.symm_apply_apply]
        rfl
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨e.symm x, rfl⟩, (hconj_pow x).symm.trans hx⟩,
      fun ⟨_, ⟨u, rfl⟩, hy⟩ ↦ ⟨e u, by rw [hconj_pow, e.symm_apply_apply, hy]⟩⟩
  have hdesc_eq : descent (e.conjContinuousAlgEquiv T).toLinearMap = descent T.toLinearMap :=
    descent_conj e.toLinearEquiv T.toLinearMap
  have hfin_iff : HasFiniteDescent (e.conjContinuousAlgEquiv T).toLinearMap ↔
      HasFiniteDescent T.toLinearMap := by
    rw [← descent_lt_top_iff, ← descent_lt_top_iff, hdesc_eq]
  have himg := e.toHomeomorph.isClosed_image
    (s := (LinearMap.range ((T.toLinearMap : Module.End ℂ E) ^ (descent T.toLinearMap).toNat) :
      Set E))
  change IsClosed (e '' _) ↔ _ at himg
  rw [isRightDrazin_iff, isRightDrazin_iff, hfin_iff, hdesc_eq,
    hpow (descent T.toLinearMap).toNat, himg]

private lemma isLeftDrazin_conjContinuousAlgEquiv_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (e : E ≃L[ℂ] F) (T : E →L[ℂ] E) :
    IsLeftDrazin (e.conjContinuousAlgEquiv T) ↔ IsLeftDrazin T := by
  have hpow : ∀ k : ℕ, (LinearMap.range (((e.conjContinuousAlgEquiv T).toLinearMap :
      Module.End ℂ F) ^ k) : Set F) =
      e '' (LinearMap.range ((T.toLinearMap : Module.End ℂ E) ^ k) : Set E) := by
    intro k
    have hconj_pow : ∀ x : F, (((e.conjContinuousAlgEquiv T).toLinearMap :
        Module.End ℂ F) ^ k) x = e (((T.toLinearMap : Module.End ℂ E) ^ k) (e.symm x)) := by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp, ih]
        change e (T (e.symm (e (((T.toLinearMap : Module.End ℂ E) ^ k) (e.symm x))))) = _
        rw [e.symm_apply_apply]
        rfl
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨e.symm x, rfl⟩, (hconj_pow x).symm.trans hx⟩,
      fun ⟨_, ⟨u, rfl⟩, hy⟩ ↦ ⟨e u, by rw [hconj_pow, e.symm_apply_apply, hy]⟩⟩
  have hasc_eq : ascent (e.conjContinuousAlgEquiv T).toLinearMap = ascent T.toLinearMap :=
    ascent_conj e.toLinearEquiv T.toLinearMap
  have hfin_iff : HasFiniteAscent (e.conjContinuousAlgEquiv T).toLinearMap ↔
      HasFiniteAscent T.toLinearMap := by
    rw [← ascent_lt_top_iff, ← ascent_lt_top_iff, hasc_eq]
  have himg := e.toHomeomorph.isClosed_image
    (s := (LinearMap.range ((T.toLinearMap : Module.End ℂ E) ^
      ((ascent T.toLinearMap).toNat + 1)) : Set E))
  change IsClosed (e '' _) ↔ _ at himg
  rw [isLeftDrazin_iff, isLeftDrazin_iff, hfin_iff, hasc_eq,
    hpow ((ascent T.toLinearMap).toNat + 1), himg]

/-- Example 5.9 (`main.tex:1529-1531`, left Drazin spectrum by duality): $0 \notin
\sigma_{lD}(A') \cup \sigma_{lD}(B')$, $0 \in \sigma_{lD}(M_{C'})$, $\sigma_{lD}(M_{C'})
\not\subseteq \sigma_{lD}(A') \cup \sigma_{lD}(B')$, and $\sigma_{lD}$ fails the generalized
filling-in-hole property. -/
theorem example5_9_leftDrazin :
    (0 : ℂ) ∉ leftDrazinSpec ex5_9_dual_A ∪ leftDrazinSpec ex5_9_dual_B ∧
      (0 : ℂ) ∈ leftDrazinSpec ex5_9_dual_M ∧
      ¬ (leftDrazinSpec ex5_9_dual_M ⊆
          leftDrazinSpec ex5_9_dual_A ∪ leftDrazinSpec ex5_9_dual_B) ∧
      ¬ HasGeneralizedFillingInHole
          (leftDrazinSpec ex5_9_dual_A) (leftDrazinSpec ex5_9_dual_B)
          (leftDrazinSpec ex5_9_dual_M) := by
  obtain ⟨h0AB_r, h0M_r, _, _⟩ := example5_9_rightDrazin
  have h0A : (0 : ℂ) ∉ leftDrazinSpec ex5_9_dual_A := by
    rw [mem_leftDrazinSpec_iff, zero_smul, sub_zero, ex5_9_dual_A, ← adjoint_evenExtractShift,
      isLeftDrazin_adjoint_iff_isRightDrazin]
    intro hnot
    exact h0AB_r (Or.inr
      (by rw [mem_rightDrazinSpec_iff, zero_smul, sub_zero, ex5_9_B]; exact hnot))
  have h0B : (0 : ℂ) ∉ leftDrazinSpec ex5_9_dual_B := by
    rw [mem_leftDrazinSpec_iff, zero_smul, sub_zero, ex5_9_dual_B]
    have h0adj : (0 : L2 →L[ℂ] L2) = (0 : L2 →L[ℂ] L2)† := (map_zero _).symm
    rw [h0adj, isLeftDrazin_adjoint_iff_isRightDrazin]
    exact fun h ↦ h isRightDrazin_zero
  have h0AB : (0 : ℂ) ∉ leftDrazinSpec ex5_9_dual_A ∪ leftDrazinSpec ex5_9_dual_B := by
    rintro (hA | hB)
    · exact h0A hA
    · exact h0B hB
  let Mh : WithLp 2 (L2 × L2) →L[ℂ] WithLp 2 (L2 × L2) :=
    (prodWithLp2Equiv L2 L2).symm.conjContinuousAlgEquiv ex5_9_M
  have hadj_Mh : ∀ (u v : L2),
      (Mh†) (WithLp.toLp 2 (u, v)) =
        WithLp.toLp 2 (0, (ex5_9_C†) u + oddSlotIsometry v) := by
    intro u v
    apply ext_inner_left ℂ
    intro p
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hMh_p : Mh p =
        WithLp.toLp 2 (ex5_9_C (WithLp.ofLp p).2, evenExtractShift (WithLp.ofLp p).2) := by
      change (prodWithLp2Equiv L2 L2).symm (ex5_9_M (prodWithLp2Equiv L2 L2 p)) = _
      rw [prodWithLp2Equiv_apply, ex5_9_M, upperTriangularBlock_apply, ex5_9_A, ex5_9_B,
        zero_apply, zero_add, prodWithLp2Equiv_symm_apply]
    rw [hMh_p, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪ex5_9_C (WithLp.ofLp p).2, u⟫_ℂ + ⟪evenExtractShift (WithLp.ofLp p).2, v⟫_ℂ =
      ⟪(WithLp.ofLp p).1, (0 : L2)⟫_ℂ + ⟪(WithLp.ofLp p).2, (ex5_9_C†) u + oddSlotIsometry v⟫_ℂ
    rw [inner_zero_right, zero_add, inner_add_right, ← adjoint_evenExtractShift,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  have hdual_conj :
      ex5_9_dual_M = (prodSwapWithLp2Equiv L2 L2).conjContinuousAlgEquiv (Mh†) := by
    refine ContinuousLinearMap.ext fun ⟨v, u⟩ ↦ Prod.ext ?_ ?_
    · change ((upperTriangularBlock ex5_9_dual_A ex5_9_dual_B ex5_9_dual_C) (v, u)).1 =
        ((prodSwapWithLp2Equiv L2 L2) ((Mh†) ((prodSwapWithLp2Equiv L2 L2).symm (v, u)))).1
      rw [upperTriangularBlock_apply, prodSwapWithLp2Equiv_symm_apply, hadj_Mh u v,
        prodSwapWithLp2Equiv_apply]
      simp [ex5_9_dual_A, ex5_9_dual_C, add_comm]
    · change ((upperTriangularBlock ex5_9_dual_A ex5_9_dual_B ex5_9_dual_C) (v, u)).2 =
        ((prodSwapWithLp2Equiv L2 L2) ((Mh†) ((prodSwapWithLp2Equiv L2 L2).symm (v, u)))).2
      rw [upperTriangularBlock_apply, prodSwapWithLp2Equiv_symm_apply, hadj_Mh u v,
        prodSwapWithLp2Equiv_apply]
      simp [ex5_9_dual_B]
  have h0M : (0 : ℂ) ∈ leftDrazinSpec ex5_9_dual_M := by
    rw [mem_leftDrazinSpec_iff, zero_smul, sub_zero, hdual_conj,
      isLeftDrazin_conjContinuousAlgEquiv_iff, isLeftDrazin_adjoint_iff_isRightDrazin,
      isRightDrazin_conjContinuousAlgEquiv_iff]
    rwa [mem_rightDrazinSpec_iff, zero_smul, sub_zero] at h0M_r
  refine ⟨h0AB, h0M, fun hsub ↦ h0AB (hsub h0M), fun hgen ↦ ?_⟩
  have hsub :
      leftDrazinSpec ex5_9_dual_M ⊆
        leftDrazinSpec ex5_9_dual_A ∪ leftDrazinSpec ex5_9_dual_B := by
    rw [(hasGeneralizedFillingInHole_iff.mp hgen).1]; exact Set.subset_union_left
  exact h0AB (hsub h0M)

/-! ### 4. Example 5.10 (`main.tex:1535-1581`) -/

/-- Upper-left block $A$ on `L2Prod` in Example 5.10 (`main.tex:1553`), identical to Example 5.1. -/
def ex5_10_A : L2Prod →L[ℂ] L2Prod := ContinuousLinearMap.lpDoubleShift

/-- Lower-right block $B\{y_1, y_2, \dots\} = \{0, \frac{1}{2} y_1, \frac{1}{3} y_2, \dots\}$ on
`L2` in Example 5.10 (`main.tex:1554-1556`). -/
def ex5_10_B : L2 →L[ℂ] L2 := ex5_8_A

/-- Upper-right corner $C : \ell^2 \to \ell^2(\mathbb{N} \times \mathbb{N})$ in Example 5.10
(`main.tex:1553`), identical to Example 5.1. -/
def ex5_10_C : L2 →L[ℂ] L2Prod := ex5_1_C

/-- The $2 \times 2$ block operator $M_C$ on `L2Prod × L2` in Example 5.10 (`main.tex:1557`). -/
def ex5_10_M : (L2Prod × L2) →L[ℂ] (L2Prod × L2) :=
  upperTriangularBlock ex5_10_A ex5_10_B ex5_10_C

private lemma isSemiRegular_of_isBoundedBelowOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {T : E →L[ℂ] E} (hT : IsBoundedBelowOp T) : IsSemiRegular T := by
  obtain ⟨hinj, hcl⟩ := isBoundedBelowOp_iff.mp hT
  exact isSemiRegular_iff.mpr ⟨hcl, LinearMap.ker_eq_bot.mpr hinj ▸ bot_le⟩

private lemma semiRegularSpec_subset_approxPointSpec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) :
    semiRegularSpec T ⊆ approxPointSpec T :=
  fun _ hμ ↦ mem_approxPointSpec_iff.mpr fun hbb ↦
    (mem_semiRegularSpec_iff.mp hμ) (isSemiRegular_of_isBoundedBelowOp hbb)

private lemma semiRegularSpec_subset_spec {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) :
    semiRegularSpec T ⊆ spec T :=
  (semiRegularSpec_subset_approxPointSpec T).trans
    ((approxPointSpec_subset_leftSpec T).trans (leftSpec_subset_spec T))

private lemma isBoundedBelowOp_ex5_10_M : IsBoundedBelowOp ex5_10_M := by
  let Mh : WithLp 2 (L2Prod × L2) →L[ℂ] WithLp 2 (L2Prod × L2) :=
    (prodWithLp2Equiv L2Prod L2).symm.conjContinuousAlgEquiv ex5_10_M
  have hMh_bb : IsBoundedBelowOp Mh := by
    rw [isBoundedBelowOp_iff_exists_pos_norm_le]
    refine ⟨1, zero_lt_one, fun p ↦ ?_⟩
    rw [one_mul]
    have horth : ⟪ex5_10_A (WithLp.ofLp p).1, ex5_1_C (WithLp.ofLp p).2⟫_ℂ = 0 := by
      rw [lp.inner_eq_tsum]
      have hzero : (fun i : ℕ × ℕ ↦
          ⟪ex5_10_A (WithLp.ofLp p).1 i, ex5_1_C (WithLp.ofLp p).2 i⟫_ℂ) = 0 := by
        funext ⟨j, k⟩
        rw [Pi.zero_apply]
        cases k with
        | zero => simp [ex5_10_A, ContinuousLinearMap.lpDoubleShift_apply_zero]
        | succ k => simp [ex5_1_C_apply_succ]
      rw [hzero]; exact tsum_zero
    have hMh_p : Mh p = WithLp.toLp 2
        (ex5_10_A (WithLp.ofLp p).1 + ex5_1_C (WithLp.ofLp p).2, ex5_8_A (WithLp.ofLp p).2) := by
      change (prodWithLp2Equiv L2Prod L2).symm (ex5_10_M (prodWithLp2Equiv L2Prod L2 p)) = _
      rw [prodWithLp2Equiv_apply, ex5_10_M, upperTriangularBlock_apply, ex5_10_B,
        ex5_10_C, prodWithLp2Equiv_symm_apply]
    have hsq : ‖p‖ ^ 2 ≤ ‖Mh p‖ ^ 2 := by
      rw [hMh_p, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 ≤
        ‖ex5_10_A (WithLp.ofLp p).1 + ex5_1_C (WithLp.ofLp p).2‖ ^ 2 +
          ‖ex5_8_A (WithLp.ofLp p).2‖ ^ 2
      have hpyth : ‖ex5_10_A (WithLp.ofLp p).1 + ex5_1_C (WithLp.ofLp p).2‖ ^ 2 =
          ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
        simp_rw [sq]
        rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
          norm_ex5_1_C, ex5_10_A, ContinuousLinearMap.norm_lpDoubleShift_apply]
      linarith [sq_nonneg ‖ex5_8_A (WithLp.ofLp p).2‖]
    nlinarith [norm_nonneg p, norm_nonneg (Mh p)]
  have h0_not : (0 : ℂ) ∉ approxPointSpec Mh := by
    rw [mem_approxPointSpec_iff, zero_smul, sub_zero, not_not]; exact hMh_bb
  rw [approxPointSpec_conjContinuousAlgEquiv] at h0_not
  rw [mem_approxPointSpec_iff, zero_smul, sub_zero, not_not] at h0_not
  exact h0_not

/-- Example 5.10(i) (`main.tex:1563-1564`):
$\sigma_{se}(M_C) = \sigma_{se}(A) = \{\lambda \in \mathbb{C} : |\lambda| = 1\}$. -/
theorem example5_10_i :
    semiRegularSpec ex5_10_M = Metric.sphere (0 : ℂ) 1 ∧
      semiRegularSpec ex5_10_A = Metric.sphere (0 : ℂ) 1 := by
  have hA_iso : ∀ x : L2Prod, ‖ex5_10_A x‖ = ‖x‖ :=
    ContinuousLinearMap.norm_lpDoubleShift_apply
  have hA_def : ¬ ex5_10_A.range.CoFG :=
    (ContinuousLinearMap.deficiency_eq_top_iff ex5_10_A).mp
      ContinuousLinearMap.deficiency_lpDoubleShift
  have hspecA_sub : spec ex5_10_A ⊆ Metric.closedBall (0 : ℂ) 1 := fun μ hμ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    exact (mem_spec_iff.mp hμ)
      (isUnit_sub_of_norm_le_one (norm_le_one_of_isometry hA_iso) (not_le.mp hgt))
  have hball_specA : Metric.ball (0 : ℂ) 1 ⊆ spec ex5_10_A := by
    intro μ hμ
    rw [mem_spec_iff]
    intro hu
    have hstep := extendedIndex_sub_eq_of_isometry hA_iso (by simpa [Metric.mem_ball] using hμ)
    have hkerA : FiniteDimensional ℂ ex5_10_A.ker := by
      have hbb0 := isBoundedBelowOp_sub_of_isometry hA_iso (μ := 0) (by simp)
      rw [zero_smul, sub_zero, isBoundedBelowOp_iff] at hbb0
      rw [LinearMap.ker_eq_bot.mpr hbb0.1]; infer_instance
    have hbot : (ex5_10_A - μ • ContinuousLinearMap.id ℂ L2Prod).extendedIndex = ⊥ :=
      hstep.2.trans ((ContinuousLinearMap.extendedIndex_eq_bot_iff _).mpr ⟨hkerA, hA_def⟩)
    have hfred := hu.isBrowder.isFredholm
    rw [ContinuousLinearMap.extendedIndex_of_isFredholm hfred] at hbot
    exact EReal.coe_ne_bot _ hbot
  have hspecA : spec ex5_10_A = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm hspecA_sub ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (isClosed_spec ex5_10_A).closure_subset_iff.mpr hball_specA
  have hseA : semiRegularSpec ex5_10_A = Metric.sphere (0 : ℂ) 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · refine (semiRegularSpec_subset_approxPointSpec ex5_10_A).trans ?_
      rw [(isometry_left_spectra_eq_sphere hA_iso hA_def).1]
    · rw [← frontier_closedBall (0 : ℂ) one_ne_zero, ← hspecA]
      exact frontier_spec_subset_semiRegularSpec ex5_10_A
  have hspecB : spec ex5_10_B = {0} := example5_8_A_spectra.1
  have hspecM_sub : spec ex5_10_M ⊆ Metric.closedBall (0 : ℂ) 1 := by
    refine (spec_upperTriangularBlock_subset ex5_10_A ex5_10_B ex5_10_C).trans ?_
    rw [hspecA, hspecB]
    exact Set.union_subset Subset.rfl
      (Set.singleton_subset_iff.mpr (by simp [Metric.mem_closedBall]))
  have hball_specM : Metric.ball (0 : ℂ) 1 ⊆ spec ex5_10_M := by
    intro μ hμ
    by_cases hμ0 : μ = 0
    · subst hμ0
      rw [mem_spec_iff, zero_smul, sub_zero]
      intro hu
      have hsurj := (isUnit_iff_bijective.mp hu).2
      obtain ⟨⟨x, y⟩, hxy⟩ := hsurj (0, lp.single 2 0 (1 : ℂ))
      have h2 := congrArg (fun z : L2 ↦ z 0) (congrArg Prod.snd hxy)
      simp [ex5_10_M, ex5_10_B, upperTriangularBlock_apply] at h2
    · rw [mem_spec_iff]
      intro hu
      have hB_unit : IsUnit (ex5_10_B - μ • ContinuousLinearMap.id ℂ L2) := by
        by_contra hnu
        exact hμ0 (Set.mem_singleton_iff.mp (hspecB ▸ mem_spec_iff.mpr hnu))
      have hsurjM : Function.Surjective (ex5_10_M - μ • ContinuousLinearMap.id ℂ (L2Prod × L2)) :=
        (isUnit_iff_bijective.mp hu).2
      rw [ex5_10_M, upperTriangularBlock_sub_smul_id] at hsurjM
      have hsurjA : Function.Surjective (ex5_10_A - μ • ContinuousLinearMap.id ℂ L2Prod) :=
        (lemma2_7_xii _ hB_unit ex5_10_C).1.mp hsurjM
      have hinjA : Function.Injective (ex5_10_A - μ • ContinuousLinearMap.id ℂ L2Prod) :=
        (isBoundedBelowOp_iff.mp
          (isBoundedBelowOp_sub_of_isometry hA_iso (by simpa [Metric.mem_ball] using hμ))).1
      exact (mem_spec_iff.mp (hball_specA hμ)) (isUnit_iff_bijective.mpr ⟨hinjA, hsurjA⟩)
  have hspecM : spec ex5_10_M = Metric.closedBall (0 : ℂ) 1 := by
    refine Set.Subset.antisymm hspecM_sub ?_
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (isClosed_spec ex5_10_M).closure_subset_iff.mpr hball_specM
  have hseM_sub : semiRegularSpec ex5_10_M ⊆ Metric.sphere (0 : ℂ) 1 := by
    intro μ hμ
    rw [Metric.mem_sphere, dist_zero_right]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · by_cases hμ0 : μ = 0
      · subst hμ0
        rw [mem_semiRegularSpec_iff, zero_smul, sub_zero] at hμ
        exact hμ (isSemiRegular_of_isBoundedBelowOp isBoundedBelowOp_ex5_10_M)
      · have hB_unit : IsUnit (ex5_10_B - μ • ContinuousLinearMap.id ℂ L2) := by
          by_contra hnu
          exact hμ0 (Set.mem_singleton_iff.mp (hspecB ▸ mem_spec_iff.mpr hnu))
        have hbbA : IsBoundedBelowOp (ex5_10_A - μ • ContinuousLinearMap.id ℂ L2Prod) :=
          isBoundedBelowOp_sub_of_isometry hA_iso hlt
        have hbbM : IsBoundedBelowOp (ex5_10_M - μ • ContinuousLinearMap.id ℂ (L2Prod × L2)) := by
          rw [ex5_10_M, upperTriangularBlock_sub_smul_id]
          exact (lemma2_7_xii _ hB_unit ex5_10_C).2.mpr hbbA
        exact (mem_approxPointSpec_iff.mp (semiRegularSpec_subset_approxPointSpec ex5_10_M hμ)) hbbM
    · have hnot_spec : μ ∉ spec ex5_10_M := by
        rw [hspecM, Metric.mem_closedBall, dist_zero_right]; linarith
      exact hnot_spec (semiRegularSpec_subset_spec ex5_10_M hμ)
  have hseM : semiRegularSpec ex5_10_M = Metric.sphere (0 : ℂ) 1 := by
    refine Set.Subset.antisymm hseM_sub ?_
    rw [← frontier_closedBall (0 : ℂ) one_ne_zero, ← hspecM]
    exact frontier_spec_subset_semiRegularSpec ex5_10_M
  exact ⟨hseM, hseA⟩

/-- Example 5.10(ii) (`main.tex:1568-1569`):
$\sigma(B) = \sigma_{se}(B) = \{0\}$ and $\sigma_p(B) = \emptyset$. -/
theorem example5_10_ii :
    spec ex5_10_B = {0} ∧
      semiRegularSpec ex5_10_B = {0} ∧
      pointSpec ex5_10_B = ∅ := by
  have hspecB : spec ex5_10_B = {0} := example5_8_A_spectra.1
  have hseB : semiRegularSpec ex5_10_B = {0} := by
    refine Set.Subset.antisymm ((semiRegularSpec_subset_spec ex5_10_B).trans hspecB.subset) ?_
    have hfr : frontier ({0} : Set ℂ) = {0} := by
      rw [frontier, closure_singleton, interior_singleton, Set.sdiff_empty]
    rw [← hfr, ← hspecB]
    exact frontier_spec_subset_semiRegularSpec ex5_10_B
  have hpB : pointSpec ex5_10_B = ∅ := by
    ext μ
    simp only [Set.mem_empty_iff_false, iff_false]
    rw [mem_pointSpec_iff_exists_ne_zero]
    rintro ⟨x, hx_ne, hBx⟩
    by_cases hμ : μ = 0
    · subst hμ
      rw [zero_smul] at hBx
      exact hx_ne (injective_ex5_8_A (hBx.trans (map_zero _).symm))
    · have hu : IsUnit (ex5_10_B - μ • ContinuousLinearMap.id ℂ L2) := by
        by_contra hnu
        exact hμ (Set.mem_singleton_iff.mp (hspecB ▸ mem_spec_iff.mpr hnu))
      have h0 : (ex5_10_B - μ • ContinuousLinearMap.id ℂ L2) x = 0 := by
        change ex5_10_B x - μ • x = 0
        rw [hBx, sub_self]
      exact hx_ne ((isUnit_iff_bijective.mp hu).1 (h0.trans (map_zero _).symm))
  exact ⟨hspecB, hseB, hpB⟩

/-- Example 5.10(iii) (`main.tex:1573`): $\overline{\sigma_p(A^*)} \cap \sigma_p(B) = \emptyset$
(for both the Hilbert adjoint $A^\dagger$ and the Banach transpose $A^*$). -/
theorem example5_10_iii :
    closure (pointSpec (ex5_10_A†)) ∩ pointSpec ex5_10_B = ∅ ∧
      closure (pointSpec (precomp ℂ ex5_10_A : StrongDual ℂ L2Prod →L[ℂ] StrongDual ℂ L2Prod)) ∩
        pointSpec ex5_10_B = ∅ := by
  rw [example5_10_ii.2.2, Set.inter_empty, Set.inter_empty]
  exact ⟨rfl, rfl⟩

/-- Example 5.10 (`main.tex:1577-1581`): the residual set
$W = (\sigma_{se}(A) \cup \sigma_{se}(B) \cup (\overline{\sigma_p(A^*)} \cap \sigma_p(B)))
\setminus \sigma_{se}(M_C)$ equals $\{0\}$, which is neither open nor a union of holes in
$\sigma_{se}(M_C)$, refuting equation (14) (`main.tex:1541-1547`). -/
theorem example5_10 :
    let W :=
      (semiRegularSpec ex5_10_A ∪ semiRegularSpec ex5_10_B ∪
          (closure (pointSpec (ex5_10_A†)) ∩ pointSpec ex5_10_B)) \
        semiRegularSpec ex5_10_M
    W = {0} ∧
      ¬ IsOpen W ∧
      ¬ IsUnionOfHoles W (semiRegularSpec ex5_10_M) ∧
      ¬ ∃ W' : Set ℂ,
          IsUnionOfHoles W' (semiRegularSpec ex5_10_M) ∧
            semiRegularSpec ex5_10_A ∪ semiRegularSpec ex5_10_B ∪
                (closure (pointSpec (ex5_10_A†)) ∩ pointSpec ex5_10_B) =
              semiRegularSpec ex5_10_M ∪ W' := by
  dsimp only
  obtain ⟨hseM, hseA⟩ := example5_10_i
  have hseB : semiRegularSpec ex5_10_B = {0} := example5_10_ii.2.1
  have hinter : closure (pointSpec (ex5_10_A†)) ∩ pointSpec ex5_10_B = ∅ := example5_10_iii.1
  have h0ns : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) 1 := by simp
  have hW :
      (semiRegularSpec ex5_10_A ∪ semiRegularSpec ex5_10_B ∪
          (closure (pointSpec (ex5_10_A†)) ∩ pointSpec ex5_10_B)) \
        semiRegularSpec ex5_10_M = {0} := by
    rw [hseA, hseB, hinter, Set.union_empty, hseM]
    ext z
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz | rfl, hns⟩
      · exact (hns hz).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, h0ns⟩
  have hnot_holes_0 : ¬ IsUnionOfHoles ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
    intro hholes
    have hcomp_sub :
        connectedComponentIn (Metric.sphere (0 : ℂ) 1)ᶜ (0 : ℂ) ⊆ ({0} : Set ℂ) :=
      (isUnionOfHoles_iff.mp hholes).2 0 (Set.mem_singleton 0)
    have hball_compl : Metric.ball (0 : ℂ) 1 ⊆ (Metric.sphere (0 : ℂ) 1)ᶜ := fun z hz hs ↦
      ne_of_lt (by simpa [Metric.mem_ball] using hz) (by simpa [Metric.mem_sphere] using hs)
    have hball_sub :
        Metric.ball (0 : ℂ) 1 ⊆ connectedComponentIn (Metric.sphere (0 : ℂ) 1)ᶜ (0 : ℂ) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self zero_lt_one) hball_compl
    have hhalf : (2⁻¹ : ℂ) ∈ ({0} : Set ℂ) :=
      hcomp_sub (hball_sub (by simp [Metric.mem_ball]; norm_num))
    norm_num at hhalf
  refine ⟨hW, hW ▸ not_isOpen_singleton_zero, ?_, ?_⟩
  · rw [hW, hseM]; exact hnot_holes_0
  · rintro ⟨W', hW'_holes, hEq⟩
    rw [hseA, hseB, hinter, Set.union_empty, hseM] at hEq
    rw [hseM] at hW'_holes
    have h0W' : (0 : ℂ) ∈ W' := by
      have h0in : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ∪ W' := hEq ▸ Or.inr rfl
      exact h0in.resolve_left h0ns
    have hcomp_sub : connectedComponentIn (Metric.sphere (0 : ℂ) 1)ᶜ (0 : ℂ) ⊆ W' :=
      (isUnionOfHoles_iff.mp hW'_holes).2 0 h0W'
    have hball_compl : Metric.ball (0 : ℂ) 1 ⊆ (Metric.sphere (0 : ℂ) 1)ᶜ := fun z hz hs ↦
      ne_of_lt (by simpa [Metric.mem_ball] using hz) (by simpa [Metric.mem_sphere] using hs)
    have hball_sub :
        Metric.ball (0 : ℂ) 1 ⊆ connectedComponentIn (Metric.sphere (0 : ℂ) 1)ᶜ (0 : ℂ) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self zero_lt_one) hball_compl
    have hhalf_W' : (2⁻¹ : ℂ) ∈ W' :=
      hcomp_sub (hball_sub (by simp [Metric.mem_ball]; norm_num))
    have hhalf_U : (2⁻¹ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 ∪ {0} := hEq.symm ▸ Or.inr hhalf_W'
    rcases hhalf_U with hs | h0
    · simp at hs
    · norm_num at h0

end

end Papers.arxiv_0906_5055
