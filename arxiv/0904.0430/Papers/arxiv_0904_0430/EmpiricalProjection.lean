module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmar Diederichs, Anatoli Juditsky,
   Vladimir Spokoiny, Christof Schuette, "Sparse NonGaussian Component Analysis",
   arXiv:0904.0430 (v1), https://arxiv.org/abs/0904.0430. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0904_0430.EmpiricalProcess

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convex Projection Orthogonal Residual Bound, Test Families, and Counterexamples

This module formalizes Section 2.2 Theorem 2 of `arXiv:0904.0430v1` (the uniform high-probability
orthogonal residual bound over `feasibleCoeffSet`), uniform smoothness envelopes for the `tanh` and
asymmetric Gaussian-damped test families, a concrete Model (A) instantiation, and counterexamples
documenting the necessity of uniform envelope and positivity hypotheses under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0430».exists_badEvent_vecEmpiricalZeta` and
  `Papers.«arxiv-0904.0430».prob_sup_infNorm_vecEmpiricalZeta_ge_le` — measurable bad-event
  decomposition and vector `ℓ_∞` empirical process tail bound over `unitBall d`.
* `Papers.«arxiv-0904.0430».deltaN` and
  `Papers.«arxiv-0904.0430».exists_event_norm_orthogonalProjection_empiricalBeta_le` — empirical
  rate `δ_N` and uniform high-probability orthogonal residual bound over `feasibleCoeffSet`.
* `Papers.«arxiv-0904.0430».tanhTestFun_envelopes`,
  `Papers.«arxiv-0904.0430».asymmGaussTestFun_envelopes`, and
  `Papers.«arxiv-0904.0430».modelA_tanhTestFun_empirical_bound` — uniform derivative envelopes and
  concrete non-vacuous instantiation on the non-Gaussian Model (A) mixture density.

## Source correspondence

* Appendix B.1, vector `ℓ_∞` extension (Lemma 1): `exists_badEvent_vecEmpiricalZeta`,
  `prob_sup_infNorm_vecEmpiricalZeta_ge_le`.
* Section 2.2, Theorem 2 (Eqs. (2.5)–(2.7)) and Appendix B.1 proof: `deltaN`,
  `exists_event_norm_orthogonalProjection_empiricalBeta_le`, `tanhTestFun_envelopes`,
  `asymmGaussTestFun_envelopes`, `modelA_tanhTestFun_empirical_bound`.

## Formalization notes

* In Appendix B.1, Lemma 1 and Section 2.2, Theorem 2 of `arXiv:0904.0430v1`, second-moment
  `Var`/`Cov` bounds alone do not guarantee finite exponential moments or a uniform sub-Gaussian
  scale without a uniform boundedness / sub-exponential envelope, and the range `λ ≤ λ*_1 √N` in
  Lemma 1 and `δ_N` requires positivity `0 < λ ≤ λ*_1 √N`. Counterexamples are formalized in
  `Papers/arxiv-0904.0430/EmpiricalCounterexamples.lean` (see
  `Papers/arxiv-0904.0430/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Gradient Matrix

namespace Papers.arxiv_0904_0430

/-- Measurable bad-event construction for the vector `ℓ_∞` empirical process over `unitBall d`. -/
theorem exists_badEvent_vecEmpiricalZeta {d N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam eps : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hvar : ∀ w ∈ unitBall d, ∀ j : Fin d,
      ProbabilityTheory.variance (fun x ↦ q w x j) μ ≤ q_star)
    (hbdd : ∀ w ∈ unitBall d, ∀ x, ∀ j : Fin d, |q w x j| ≤ M)
    (hq_diff : ∀ x (j : Fin d), ContDiff ℝ 1 (fun w ↦ q w x j))
    (hgrad_cont : ∀ j : Fin d,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∇ (fun w ↦ q w p.2 j) p.1))
    (hcov : ∀ w ∈ unitBall d, ∀ j : Fin d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x j) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ∀ j : Fin d, ‖∇ (fun w' ↦ q w' x j) w‖ ≤ M)
    (hlam0 : 0 < lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) (heps : 0 < eps) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ eps ∧
      ∀ a ∉ B,
        (∀ w ∈ unitBall d, ‖(vecEmpiricalZeta μ q (fun i ↦ X i a) w).ofLp‖ <
          2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log ((d : ℝ) / eps))) ∧
        sSup ((fun w ↦ ‖(vecEmpiricalZeta μ q (fun i ↦ X i a) w).ofLp‖) '' unitBall d) <
          2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log ((d : ℝ) / eps)) := by
  by_cases heps1 : 1 ≤ eps
  · exact ⟨Set.univ, MeasurableSet.univ, probReal_univ.trans_le heps1,
      fun a ha ↦ (ha (Set.mem_univ a)).elim⟩
  push Not at heps1
  have hd_pos : (0 : ℝ) < d :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega)))
  have hq_int : ∀ w ∈ unitBall d, Integrable (q w) μ := fun w hw ↦ by
    have hM0 : 0 ≤ max M 1 := le_max_of_le_right zero_le_one
    refine (MemLp.of_bound (hq_meas w hw).aestronglyMeasurable ((Real.sqrt d) * max M 1)
      (ae_of_all _ fun x ↦ ?_)).integrable one_le_two
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hd_pos.le]
    calc ∑ j : Fin d, ‖q w x j‖ ^ 2
        ≤ ∑ _ : Fin d, (max M 1) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq₀ (abs_nonneg _) hM0]
          exact (hbdd w hw x j).trans (le_max_left M 1)
      _ = (d : ℝ) * (max M 1) ^ 2 := by simp
  set eps' := eps / (d : ℝ)
  have heps' : 0 < eps' := div_pos heps hd_pos
  have hexp_half : Real.exp (-empiricalZetaBound n₀ q_star d lam / 2) ≤ 1 / 2 := by
    have hzn : chainingEntropyConst d ≤ empiricalZetaBound n₀ q_star d lam := by
      rw [empiricalZetaBound_def]
      linarith [mul_nonneg (mul_nonneg (zero_lt_one.trans hn₀).le
        (by linarith : 0 ≤ q_star / 2 + 2 * q_star)) (sq_nonneg lam)]
    have hch : 2 * Real.log 2 ≤ empiricalZetaBound n₀ q_star d lam / 2 := by
      rw [chainingEntropyConst_def] at hzn; nlinarith [Real.log_nonneg one_le_two]
    calc Real.exp (-empiricalZetaBound n₀ q_star d lam / 2)
        ≤ Real.exp (-(2 * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by
          rw [show -(2 * Real.log 2) = -(Real.log 2 + Real.log 2) by ring, Real.exp_neg,
            Real.exp_add, Real.exp_log zero_lt_two]; norm_num
      _ ≤ 1 / 2 := by norm_num
  set θ := 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log ((d : ℝ) / eps))
  have hθ_pos : 0 < θ := by
    have hz_nn : 0 ≤ empiricalZetaBound n₀ q_star d lam := by
      rw [empiricalZetaBound_def]
      exact add_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hn₀).le (by linarith))
        (sq_nonneg lam)) (chainingEntropyConst_nonneg d)
    have hlog_pos : 0 < Real.log ((d : ℝ) / eps) :=
      Real.log_pos ((one_lt_div heps).mpr (heps1.trans_le hd1))
    exact mul_pos (by positivity) (by linarith)
  let q_sgn : ℝ → Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s j w x ↦ s * q w x j
  have hsgn_m : ∀ (s : ℝ) (j : Fin d), ∀ w ∈ unitBall d, Measurable (q_sgn s j w) :=
      fun s j w hw ↦ by
    change Measurable fun x ↦ s * (EuclideanSpace.proj j (q w x))
    exact ((EuclideanSpace.proj j).measurable.comp (hq_meas w hw)).const_mul s
  have hsgn : ∀ (s : ℝ), s ^ 2 = 1 → ∀ j : Fin d,
      Measurable (fun a ↦
        sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q_sgn s j w)) ''
          unitBall d)) ∧
      P.real {a | θ ≤
        sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q_sgn s j w)) ''
          unitBall d)} ≤ eps / (2 * (d : ℝ)) := fun s hs2 j ↦ by
    have habs_s : |s| = 1 :=
      (sq_eq_sq₀ (abs_nonneg s) zero_le_one).mp (by rw [sq_abs, hs2, one_pow])
    have hgrad_s : ∀ w x, ∇ (fun w' ↦ q_sgn s j w' x) w = s • ∇ (fun w' ↦ q w' x j) w :=
        fun w x ↦ by
      by_cases hd_at : DifferentiableAt ℝ (fun w' ↦ q w' x j) w
      · rw [gradient, gradient, (hd_at.hasFDerivAt.const_mul s).fderiv, map_smul]
      · have hd_s : ¬ DifferentiableAt ℝ (fun w' ↦ s * q w' x j) w := fun h ↦ by
          have hs_ne : s ≠ 0 := fun h0 ↦ by simp [h0] at hs2
          refine hd_at ((h.const_mul s⁻¹).congr_of_eventuallyEq (Filter.Eventually.of_forall ?_))
          intro y; dsimp only; exact (inv_mul_cancel_left₀ hs_ne _).symm
        rw [gradient_eq_zero_of_not_differentiableAt hd_s,
          gradient_eq_zero_of_not_differentiableAt hd_at, smul_zero]
    have hvar_s : ∀ w ∈ unitBall d, ProbabilityTheory.variance (q_sgn s j w) μ ≤ q_star :=
        fun w hw ↦ by
      change ProbabilityTheory.variance (fun x ↦ s * q w x j) μ ≤ q_star
      rw [ProbabilityTheory.variance_const_mul, hs2, one_mul]; exact hvar w hw j
    have hcov_s : ∀ w ∈ unitBall d, (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q_sgn s j w' x) w))).PosSemidef :=
        fun w hw ↦ by
      have hce : TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q_sgn s j w' x) w)) =
          TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x j) w)) := by
        have hm1 : AEMeasurable (fun x ↦ ∇ (fun w' ↦ q_sgn s j w' x) w) μ := by
          have h1 : (fun x ↦ ∇ (fun w' ↦ q_sgn s j w' x) w) =
              fun x ↦ s • ∇ (fun w' ↦ q w' x j) w := funext (hgrad_s w)
          rw [h1]
          exact (((continuous_const : Continuous fun _ ↦ s).smul ((hgrad_cont j).comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable).aemeasurable
        have hm2 : AEMeasurable (fun x ↦ ∇ (fun w' ↦ q w' x j) w) μ :=
          ((hgrad_cont j).comp
            (continuous_const.prodMk continuous_id)).aestronglyMeasurable.aemeasurable
        ext r c
        rw [TauCeti.covMatrix_apply, TauCeti.covMatrix_apply]
        change cov[EuclideanSpace.proj (𝕜 := ℝ) r, EuclideanSpace.proj (𝕜 := ℝ) c;
            μ.map (fun x ↦ ∇ (fun w' ↦ q_sgn s j w' x) w)] =
          cov[EuclideanSpace.proj (𝕜 := ℝ) r, EuclideanSpace.proj (𝕜 := ℝ) c;
            μ.map (fun x ↦ ∇ (fun w' ↦ q w' x j) w)]
        rw [ProbabilityTheory.covariance_map
            (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
            (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.aestronglyMeasurable hm1,
          ProbabilityTheory.covariance_map
            (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.aestronglyMeasurable
            (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.aestronglyMeasurable hm2]
        simp only [Function.comp_def, hgrad_s, map_smul, smul_eq_mul]
        rw [ProbabilityTheory.covariance_const_mul_left,
          ProbabilityTheory.covariance_const_mul_right, ← mul_assoc, ← sq, hs2, one_mul]
      rw [hce]; exact hcov w hw j
    have hgc_s : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∇ (fun w' ↦ q_sgn s j w' p.2) p.1) := by
      simp_rw [hgrad_s]; exact (continuous_const : Continuous fun _ ↦ s).smul (hgrad_cont j)
    obtain ⟨hmeas_j, hprob_j⟩ := prob_sup_empiricalZeta_ge_le_mul_exp hN hX_meas hX_indep hX_law
      hn₀ hq_star (hsgn_m s j) hvar_s
      (fun w hw x ↦ by rw [abs_mul, habs_s, one_mul]; exact hbdd w hw x j)
      (fun x ↦ contDiff_const.mul (hq_diff x j)) hgc_s hcov_s
      (fun w hw x ↦ by
        rw [hgrad_s, norm_smul, Real.norm_eq_abs, habs_s, one_mul]; exact hgrad_bdd w hw x j)
      hlam0 hlam heps'
    simp only [eps', inv_div] at hprob_j
    exact ⟨hmeas_j, hprob_j.trans ((mul_le_mul_of_nonneg_left hexp_half heps'.le).trans_eq
      (by simp only [eps']; ring))⟩
  have hpos_j := fun j ↦ hsgn 1 (by norm_num) j
  have hneg_j := fun j ↦ hsgn (-1) (by norm_num) j
  let sup_p : Fin d → Ω → ℝ := fun j a ↦
    sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q_sgn 1 j w)) '' unitBall d)
  let sup_n : Fin d → Ω → ℝ := fun j a ↦
    sSup ((fun w ↦ empiricalProcessOfFintype μ (fun i ↦ X i a) (q_sgn (-1) j w)) '' unitBall d)
  let B : Set Ω := ⋃ j : Fin d, ({a | θ ≤ sup_p j a} ∪ {a | θ ≤ sup_n j a})
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun j ↦
    (measurableSet_Ici.preimage (hpos_j j).1).union (measurableSet_Ici.preimage (hneg_j j).1)
  have hB_prob : P.real B ≤ eps := by
    calc P.real B ≤ ∑ j : Fin d, P.real ({a | θ ≤ sup_p j a} ∪ {a | θ ≤ sup_n j a}) :=
          measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : Fin d, (eps / (2 * (d : ℝ)) + eps / (2 * (d : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦ (measureReal_union_le _ _).trans
            (add_le_add (hpos_j j).2 (hneg_j j).2)
      _ = eps := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hd_pos.ne']; ring
  refine ⟨B, hB_meas, hB_prob, fun a haB ↦ ?_⟩
  simp only [B, Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_le] at haB
  set θ' := max 0 (Finset.univ.sup' hfin_ne (fun j : Fin d ↦ max (sup_p j a) (sup_n j a)))
  have hθ'_nn : 0 ≤ θ' := le_max_left _ _
  have hθ'_lt : θ' < θ := max_lt hθ_pos
    ((Finset.sup'_lt_iff hfin_ne).mpr fun j _ ↦ max_lt (haB j).1 (haB j).2)
  have hpt_le : ∀ w ∈ unitBall d, ‖(vecEmpiricalZeta μ q (fun i ↦ X i a) w).ofLp‖ ≤ θ' :=
      fun w hw ↦ by
    rw [pi_norm_le_iff_of_nonneg hθ'_nn]; intro j; rw [Real.norm_eq_abs]
    change |vecEmpiricalZeta μ q (fun i ↦ X i a) w j| ≤ θ'
    rw [vecEmpiricalZeta_apply _ (hq_int w hw) j, abs_eq_max_neg]
    have hc_p := continuousOn_empiricalZeta (μ := μ)
      (fun u hu ↦ (hsgn_m 1 j u hu).aestronglyMeasurable)
      (fun x ↦ (contDiff_const.mul (hq_diff x j)).continuous)
      (fun u hu x ↦ by dsimp only [q_sgn]; rw [one_mul]; exact hbdd u hu x j) (fun i ↦ X i a)
    have hc_n := continuousOn_empiricalZeta (μ := μ)
      (fun u hu ↦ (hsgn_m (-1) j u hu).aestronglyMeasurable)
      (fun x ↦ (contDiff_const.mul (hq_diff x j)).continuous)
      (fun u hu x ↦ by dsimp only [q_sgn]; rw [neg_one_mul, abs_neg]; exact hbdd u hu x j)
      (fun i ↦ X i a)
    have hp_le :
        empiricalProcessOfFintype μ (fun i ↦ X i a) (fun x ↦ q w x j) ≤ sup_p j a := by
      have heq1 : empiricalProcessOfFintype μ (fun i ↦ X i a) (fun x ↦ q w x j) =
          empiricalProcessOfFintype μ (fun i ↦ X i a) (q_sgn 1 j w) := by simp [q_sgn]
      rw [heq1]
      exact le_csSup ((isCompact_unitBall d).image_of_continuousOn hc_p).bddAbove ⟨w, hw, rfl⟩
    have hn_le :
        -empiricalProcessOfFintype μ (fun i ↦ X i a) (fun x ↦ q w x j) ≤ sup_n j a := by
      have heq2 : -empiricalProcessOfFintype μ (fun i ↦ X i a) (fun x ↦ q w x j) =
          empiricalProcessOfFintype μ (fun i ↦ X i a) (q_sgn (-1) j w) := by simp [q_sgn]
      rw [heq2]
      exact le_csSup ((isCompact_unitBall d).image_of_continuousOn hc_n).bddAbove ⟨w, hw, rfl⟩
    exact (max_le_max hp_le hn_le).trans
      ((Finset.le_sup' (fun k : Fin d ↦ max (sup_p k a) (sup_n k a))
        (Finset.mem_univ j)).trans (le_max_right _ _))
  refine ⟨fun w hw ↦ (hpt_le w hw).trans_lt hθ'_lt, ?_⟩
  have hsup_le : sSup ((fun w ↦ ‖(vecEmpiricalZeta μ q (fun i ↦ X i a) w).ofLp‖) '' unitBall d) ≤
      θ' := by
    refine csSup_le ⟨‖(vecEmpiricalZeta μ q (fun i ↦ X i a) 0).ofLp‖,
      ⟨0, zero_mem_unitBall d, rfl⟩⟩ ?_
    rintro _ ⟨w, hw, rfl⟩; exact hpt_le w hw
  exact hsup_le.trans_lt hθ'_lt

/-- Vector `ℓ_∞` empirical process tail bound over `unitBall d` (`1 ≤ d`):
`P(sup_{w ∈ ℬ_d} ‖ζ(w)‖_∞ ≥ 2 λ⁻¹ [𝔷(λ) + log(d / ε)]) ≤ ε`. -/
theorem prob_sup_infNorm_vecEmpiricalZeta_ge_le {d N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam eps : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq_meas : ∀ w ∈ unitBall d, Measurable (q w))
    (hvar : ∀ w ∈ unitBall d, ∀ j : Fin d,
      ProbabilityTheory.variance (fun x ↦ q w x j) μ ≤ q_star)
    (hbdd : ∀ w ∈ unitBall d, ∀ x, ∀ j : Fin d, |q w x j| ≤ M)
    (hq_diff : ∀ x (j : Fin d), ContDiff ℝ 1 (fun w ↦ q w x j))
    (hgrad_cont : ∀ j : Fin d,
      Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ∇ (fun w ↦ q w p.2 j) p.1))
    (hcov : ∀ w ∈ unitBall d, ∀ j : Fin d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x j) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x, ∀ j : Fin d, ‖∇ (fun w' ↦ q w' x j) w‖ ≤ M)
    (hlam0 : 0 < lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) (heps : 0 < eps) :
    P.real {a | 2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log ((d : ℝ) / eps)) ≤
      sSup ((fun w ↦ ‖(vecEmpiricalZeta μ q (fun i ↦ X i a) w).ofLp‖) '' unitBall d)} ≤ eps := by
  obtain ⟨B, _, hPB, hgood⟩ := exists_badEvent_vecEmpiricalZeta hd hN hX_meas hX_indep hX_law
    hn₀ hq_star hq_meas hvar hbdd hq_diff hgrad_cont hcov hgrad_bdd hlam0 hlam heps
  refine (measureReal_mono (fun a ha ↦ ?_) (measure_ne_top P B)).trans hPB
  by_contra haB; linarith [(hgood a haB).2, Set.mem_ofPred.mp ha]

/-! ### 4. Convex Projection Residual Bound, Test-Family Envelopes, and Model (A) Instantiation -/

/-- Empirical concentration rate `δ_N = N^{-1/2} inf_{0 < λ ≤ λ*_1 √N} {5 n₀ f*_1 λ +
2 λ⁻¹ [𝔢_d + log(2 d / ε)]}` governing uniform moment and gradient estimation over `unitBall d`. -/
def deltaN (n₀ f₁_star lam_star : ℝ) (d N : ℕ) (eps : ℝ) : ℝ :=
  (Real.sqrt N)⁻¹ * sInf ((fun lam ↦
    5 * n₀ * f₁_star * lam + 2 * lam⁻¹ * (chainingEntropyConst d + Real.log (2 * (d : ℝ) / eps))) ''
    Set.Ioc 0 (lam_star * Real.sqrt N))

theorem deltaN_def (n₀ f₁_star lam_star : ℝ) (d N : ℕ) (eps : ℝ) :
    deltaN n₀ f₁_star lam_star d N eps = (Real.sqrt N)⁻¹ * sInf ((fun lam ↦
      5 * n₀ * f₁_star * lam +
        2 * lam⁻¹ * (chainingEntropyConst d + Real.log (2 * (d : ℝ) / eps))) ''
      Set.Ioc 0 (lam_star * Real.sqrt N)) := (rfl)

private theorem exists_mem_Ioc_eq_deltaN {n₀ f₁_star lam_star eps : ℝ} {d N : ℕ}
    (hn₀ : 1 < n₀) (hf₁ : 0 < f₁_star) (hlam_star : 0 < lam_star)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (heps : 0 < eps) (heps1 : eps < 1) :
    ∃ lam_opt ∈ Set.Ioc 0 (lam_star * Real.sqrt N),
      (Real.sqrt N)⁻¹ * (2 * lam_opt⁻¹ *
        (empiricalZetaBound n₀ f₁_star d lam_opt + Real.log ((d : ℝ) / (eps / 2)))) =
        deltaN n₀ f₁_star lam_star d N eps := by
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set Λ := lam_star * Real.sqrt N
  have hΛ : 0 < Λ := mul_pos hlam_star (Real.sqrt_pos.mpr hN_pos)
  set A := 5 * n₀ * f₁_star
  have hA : 0 < A := by have := zero_lt_one.trans hn₀; positivity
  set C := chainingEntropyConst d + Real.log (2 * (d : ℝ) / eps)
  have hC : 0 < C := by
    have hlog : 0 < Real.log (2 * (d : ℝ) / eps) :=
      Real.log_pos ((one_lt_div heps).mpr (by linarith))
    linarith [chainingEntropyConst_nonneg d]
  set lam₀ := Real.sqrt (2 * C / A)
  have hlam₀ : 0 < lam₀ := Real.sqrt_pos.mpr (by positivity)
  have hlam₀_sq : A * lam₀ ^ 2 = 2 * C := by
    simp only [lam₀]; rw [Real.sq_sqrt (by positivity)]; field_simp [hA.ne']
  set lam_opt := min Λ lam₀
  have hopt_pos : 0 < lam_opt := lt_min hΛ hlam₀
  have hopt_mem : lam_opt ∈ Set.Ioc 0 Λ := ⟨hopt_pos, min_le_left _ _⟩
  have hmin : ∀ lam ∈ Set.Ioc 0 Λ, A * lam_opt + 2 * lam_opt⁻¹ * C ≤ A * lam + 2 * lam⁻¹ * C :=
      fun lam hlam ↦ by
    have hnum : 0 ≤ (lam - lam_opt) * (A * lam * lam_opt - 2 * C) := by
      rcases le_total lam₀ Λ with hle | hle
      · dsimp only [lam_opt]; rw [min_eq_right hle, ← hlam₀_sq]; nlinarith [sq_nonneg (lam - lam₀)]
      · dsimp only [lam_opt]; rw [min_eq_left hle]
        have hsq_le : Λ ^ 2 ≤ lam₀ ^ 2 := (sq_le_sq₀ hΛ.le hlam₀.le).mpr hle
        have hAΛ : A * Λ ^ 2 ≤ 2 * C := by nlinarith [hsq_le, hlam₀_sq, hA]
        have hAlam : A * lam * Λ ≤ A * Λ ^ 2 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam.2 hA.le)
            hΛ.le).trans_eq (by ring)
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hlam.2]) (by linarith)
    suffices hdiff : 0 ≤ (A * lam + 2 * lam⁻¹ * C) - (A * lam_opt + 2 * lam_opt⁻¹ * C) by linarith
    have hident : (A * lam + 2 * lam⁻¹ * C) - (A * lam_opt + 2 * lam_opt⁻¹ * C) =
        (lam - lam_opt) * (A * lam * lam_opt - 2 * C) / (lam * lam_opt) := by
      field_simp [hlam.1.ne', hopt_pos.ne']; ring
    rw [hident]; exact div_nonneg hnum (mul_pos hlam.1 hopt_pos).le
  have hsInf : sInf ((fun lam ↦ A * lam + 2 * lam⁻¹ * C) '' Set.Ioc 0 Λ) =
      A * lam_opt + 2 * lam_opt⁻¹ * C := by
    apply le_antisymm
    · exact csInf_le ⟨A * lam_opt + 2 * lam_opt⁻¹ * C, by
        rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam⟩ ⟨lam_opt, hopt_mem, rfl⟩
    · refine le_csInf ⟨_, ⟨lam_opt, hopt_mem, rfl⟩⟩ ?_
      rintro _ ⟨lam, hlam, rfl⟩; exact hmin lam hlam
  refine ⟨lam_opt, hopt_mem, ?_⟩
  rw [deltaN_def, hsInf]
  congr 1
  rw [empiricalZetaBound_def, show (d : ℝ) / (eps / 2) = 2 * (d : ℝ) / eps by ring]
  simp only [A, C]; field_simp [hopt_pos.ne']; ring

private theorem exists_badEvent_of_contDiff_one_uncurry {d N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X P) (hX_law : ∀ i, Measure.map (X i) P = μ)
    {n₀ q_star M lam eps : ℝ} (hn₀ : 1 < n₀) (hq_star : 0 < q_star)
    (hq : ContDiff ℝ 1 (Function.uncurry q))
    (hvar : ∀ w ∈ unitBall d, ∀ j : Fin d,
      ProbabilityTheory.variance (fun x ↦ q w x j) μ ≤ q_star)
    (hbdd : ∀ w ∈ unitBall d, ∀ x (j : Fin d), |q w x j| ≤ M)
    (hcov : ∀ w ∈ unitBall d, ∀ j : Fin d,
      (q_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ q w' x j) w))).PosSemidef)
    (hgrad_bdd : ∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ q w' x j) w‖ ≤ M)
    (hlam0 : 0 < lam) (hlam : lam ≤ bernsteinLambdaStar n₀ M * Real.sqrt N) (heps : 0 < eps) :
    ∃ B : Set Ω, MeasurableSet B ∧ P.real B ≤ eps ∧
      ∀ a ∉ B, ∀ w ∈ unitBall d, ‖(vecEmpiricalZeta μ q (fun i ↦ X i a) w).ofLp‖ ≤
        2 * lam⁻¹ * (empiricalZetaBound n₀ q_star d lam + Real.log ((d : ℝ) / eps)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hq_meas : ∀ w ∈ unitBall d, Measurable (q w) := fun w _ ↦
    (hq.comp (contDiff_const.prodMk contDiff_id)).continuous.measurable
  have hq_diff : ∀ x (j : Fin d), ContDiff ℝ 1 (fun w ↦ q w x j) := fun x j ↦ by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hq.comp (contDiff_id.prodMk contDiff_const))
  have hgrad_cont : ∀ j : Fin d, Continuous (fun p : E × E ↦ ∇ (fun w ↦ q w p.2 j) p.1) :=
      fun j ↦ by
    let F : (E × E) → E → ℝ := fun p w ↦ q w p.2 j
    have hF : ContDiff ℝ 1 (Function.uncurry F) := by
      change ContDiff ℝ 1 (fun x : (E × E) × E ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) (q x.2 x.1.2))
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (hq.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    exact (toDual ℝ E).symm.continuous.comp (Continuous.fderiv_one hF continuous_fst)
  obtain ⟨B, hBm, hBp, hBg⟩ := exists_badEvent_vecEmpiricalZeta hd hN hX_meas hX_indep hX_law
    hn₀ hq_star hq_meas hvar hbdd hq_diff hgrad_cont hcov hgrad_bdd hlam0 hlam heps
  exact ⟨B, hBm, hBp, fun a haB w hw ↦ ((hBg a haB).1 w hw).le⟩

private theorem norm_le_sqrt_mul_infNorm {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ Real.sqrt d * ‖v.ofLp‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  calc ∑ j : Fin d, ‖v j‖ ^ 2
      ≤ ∑ _ : Fin d, ‖v.ofLp‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm v.ofLp j)
    _ = (d : ℝ) * ‖v.ofLp‖ ^ 2 := by simp

private theorem exists_abs_bound_of_coord_mul_le {d : ℕ} (hd : 1 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) {M : ℝ}
    (hmul : ∀ x (j : Fin d), |x j * g x| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C := by
  have hd_pos : (0 : ℝ) < d :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hd))
  have hfin_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (by omega)))
  obtain ⟨x_max, _, hmax⟩ := (isCompact_unitBall d).exists_isMaxOn
    ⟨0, zero_mem_unitBall d⟩ hg.norm.continuousOn
  set C := max 0 (max ‖g x_max‖ (Real.sqrt d * max M 0))
  refine ⟨C, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · have h1 : |g x| ≤ ‖g x_max‖ := by
      rw [← Real.norm_eq_abs]; exact hmax (mem_unitBall_iff.mpr hx)
    exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hx
    have hinf_gt : (Real.sqrt d)⁻¹ < ‖x.ofLp‖ := by
      have hle := norm_le_sqrt_mul_infNorm x
      have h1 : 1 < Real.sqrt d * ‖x.ofLp‖ := hx.trans_le hle
      rwa [inv_eq_one_div, div_lt_iff₀' (Real.sqrt_pos.mpr hd_pos)]
    have hsup_eq : ‖x.ofLp‖ = Finset.univ.sup' hfin_ne (fun j : Fin d ↦ |x j|) := by
      apply le_antisymm
      · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun j ↦ ?_
        · obtain ⟨j0, hj0⟩ := hfin_ne
          exact (abs_nonneg _).trans (Finset.le_sup' (fun k : Fin d ↦ |x k|) hj0)
        · rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun k : Fin d ↦ |x k|) (Finset.mem_univ j)
      · refine Finset.sup'_le hfin_ne _ fun j _ ↦ ?_
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x.ofLp j
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup' hfin_ne (fun k : Fin d ↦ |x k|)
    have hj_pos : (Real.sqrt d)⁻¹ < |x j| := by rwa [hsup_eq, hj_eq] at hinf_gt
    have hj_nz : |x j| ≠ 0 := (lt_trans (inv_pos.mpr (Real.sqrt_pos.mpr hd_pos)) hj_pos).ne'
    have hgj : |g x| ≤ Real.sqrt d * max M 0 := by
      have hprod : |x j| * |g x| ≤ max M 0 := by
        rw [← abs_mul]; exact (hmul x j).trans (le_max_left M 0)
      calc |g x| = |x j|⁻¹ * (|x j| * |g x|) := (inv_mul_cancel_left₀ hj_nz _).symm
        _ ≤ (Real.sqrt d)⁻¹⁻¹ * max M 0 := mul_le_mul (inv_anti₀ (by positivity) hj_pos.le)
            hprod (by positivity) (by positivity)
        _ = Real.sqrt d * max M 0 := by rw [inv_inv]
    exact hgj.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- High-probability uniform orthogonal residual bound over `feasibleCoeffSet`: on an event `A` of
probability at least `1 - ε`, every `c ∈ feasibleCoeffSet X (fun l ↦ f (ω l))` satisfies
`‖(I - Π*) β̂(c)‖ ≤ √d δ_N (1 + ‖S⁻¹‖)`. -/
theorem exists_event_norm_orthogonalProjection_empiricalBeta_le {d m L N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Matrix (Fin d) (Fin d) ℝ} {T : Matrix (Fin m) (Fin d) ℝ}
    {q : EuclideanSpace ℝ (Fin m) → ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hngca : IsNGCADensity S T q)
    {X : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, Measure.map (X i) P = ngcaMeasure S T q)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_diff : ContDiff ℝ 2 (Function.uncurry f))
    {ws : Fin L → EuclideanSpace ℝ (Fin d)} (hws : ∀ l, ws l ∈ unitBall d)
    {n₀ f₁_star M eps : ℝ} (hn₀ : 1 < n₀) (hf₁ : 0 < f₁_star) (heps : 0 < eps)
    (hvar_xf : ∀ w ∈ unitBall d, ∀ j : Fin d,
      ProbabilityTheory.variance (fun x ↦ x j * f w x) (ngcaMeasure S T q) ≤ f₁_star)
    (hcov_xf : ∀ w ∈ unitBall d, ∀ j : Fin d,
      (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix ((ngcaMeasure S T q).map
          (fun x ↦ ∇ (fun w' ↦ x j * f w' x) w))).PosSemidef)
    (hvar_df : ∀ w ∈ unitBall d, ∀ j : Fin d,
      ProbabilityTheory.variance (fun x ↦ ∇ (f w) x j) (ngcaMeasure S T q) ≤ f₁_star)
    (hcov_df : ∀ w ∈ unitBall d, ∀ j : Fin d,
      (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix ((ngcaMeasure S T q).map
          (fun x ↦ ∇ (fun w' ↦ ∇ (f w') x j) w))).PosSemidef)
    (hbdd_xf : ∀ w ∈ unitBall d, ∀ x (j : Fin d), |x j * f w x| ≤ M)
    (hbdd_gxf : ∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ x j * f w' x) w‖ ≤ M)
    (hbdd_df : ∀ w ∈ unitBall d, ∀ x (j : Fin d), |∇ (f w) x j| ≤ M)
    (hbdd_gdf : ∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ ∇ (f w') x j) w‖ ≤ M) :
    ∃ A : Set Ω, MeasurableSet A ∧ 1 - eps ≤ P.real A ∧
      ∀ a ∈ A, ∀ c ∈ feasibleCoeffSet (fun i ↦ X i a) (fun l ↦ f (ws l)),
        ‖(targetSubspace T)ᗮ.starProjection
          (empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c)‖ ≤
          Real.sqrt d * deltaN n₀ f₁_star (bernsteinLambdaStar n₀ M) d N eps *
            (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖) := by
  by_cases heps1 : 1 ≤ eps
  · refine ⟨∅, MeasurableSet.empty, ?_, fun _ ha ↦ ha.elim⟩
    rw [measureReal_empty]; linarith
  push Not at heps1
  let E := EuclideanSpace ℝ (Fin d)
  let μ := ngcaMeasure S T q
  let _ : IsProbabilityMeasure μ := hngca.isProbabilityMeasure
  have hN_pos : (0 : ℝ) < N :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN))
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  obtain ⟨lam_opt, hopt_mem, hopt_eq⟩ := exists_mem_Ioc_eq_deltaN hn₀ hf₁
    (bernsteinLambdaStar_pos hn₀ M) hd hN heps heps1
  let q_γ : E → E → E := fun w x ↦ f w x • x
  let q_η : E → E → E := fun w x ↦ ∇ (f w) x
  have hq_γ_cd : ContDiff ℝ 1 (Function.uncurry q_γ) :=
    (hf_diff.of_le one_le_two).smul contDiff_snd
  have hq_η_cd : ContDiff ℝ 1 (Function.uncurry q_η) := by
    let F : (E × E) → E → ℝ := fun p x ↦ f p.1 x
    have hF : ContDiff ℝ 2 (Function.uncurry F) :=
      hf_diff.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (toDual ℝ E).symm.contDiff.comp (ContDiff.fderiv hF contDiff_snd le_rfl)
  have hq_γ_pt : ∀ w x (j : Fin d), q_γ w x j = x j * f w x := fun w x j ↦ by
    dsimp only [q_γ]; rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨B₁, hB₁m, hB₁p, hB₁g⟩ := exists_badEvent_of_contDiff_one_uncurry hd hN hX_meas
    hX_indep hX_law hn₀ hf₁ hq_γ_cd
    (fun w hw j ↦ by simp_rw [hq_γ_pt]; exact hvar_xf w hw j)
    (fun w hw x j ↦ by rw [hq_γ_pt]; exact hbdd_xf w hw x j)
    (fun w hw j ↦ by simp_rw [hq_γ_pt]; exact hcov_xf w hw j)
    (fun w hw x j ↦ by simp_rw [hq_γ_pt]; exact hbdd_gxf w hw x j)
    hopt_mem.1 hopt_mem.2 (half_pos heps)
  obtain ⟨B₂, hB₂m, hB₂p, hB₂g⟩ := exists_badEvent_of_contDiff_one_uncurry hd hN hX_meas
    hX_indep hX_law hn₀ hf₁ hq_η_cd hvar_df hbdd_df hcov_df hbdd_gdf
    hopt_mem.1 hopt_mem.2 (half_pos heps)
  refine ⟨(B₁ ∪ B₂)ᶜ, (hB₁m.union hB₂m).compl, ?_, fun a ha c hc ↦ ?_⟩
  · rw [probReal_compl_eq_one_sub (hB₁m.union hB₂m)]
    have hunion : P.real (B₁ ∪ B₂) ≤ eps :=
      (measureReal_union_le B₁ B₂).trans ((add_le_add hB₁p hB₂p).trans_eq (by ring))
    linarith
  have ha₁ : a ∉ B₁ := fun h ↦ ha ( Or.inl h )
  have ha₂ : a ∉ B₂ := fun h ↦ ha ( Or.inr h )
  set δ := deltaN n₀ f₁_star (bernsteinLambdaStar n₀ M) d N eps
  have hγ_dev : ∀ l : Fin L,
      ‖(empiricalGammaVec (fun i ↦ X i a) (f (ws l)) -
        populationGamma (ngcaDensity S T q) (f (ws l))).ofLp‖ ≤ δ := fun l ↦ by
    have hvec : empiricalGammaVec (fun i ↦ X i a) (f (ws l)) -
        populationGamma (ngcaDensity S T q) (f (ws l)) =
        (Real.sqrt N)⁻¹ • vecEmpiricalZeta μ q_γ (fun i ↦ X i a) (ws l) := by
      rw [vecEmpiricalZeta_def, empiricalGammaVec_def, hngca.populationGamma_eq_integral,
        inv_smul_smul₀ hsqrtN_pos.ne']
    rw [hvec, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsqrtN_pos), ← hopt_eq]
    exact mul_le_mul_of_nonneg_left (hB₁g a ha₁ (ws l) (hws l)) (by positivity)
  have hη_dev : ∀ l : Fin L,
      ‖(empiricalEtaVec (fun i ↦ X i a) (f (ws l)) -
        populationBeta (ngcaDensity S T q) (f (ws l))).ofLp‖ ≤ δ := fun l ↦ by
    have hvec : empiricalEtaVec (fun i ↦ X i a) (f (ws l)) -
        populationBeta (ngcaDensity S T q) (f (ws l)) =
        (Real.sqrt N)⁻¹ • vecEmpiricalZeta μ q_η (fun i ↦ X i a) (ws l) := by
      rw [vecEmpiricalZeta_def, empiricalEtaVec_def, hngca.populationBeta_eq_integral,
        inv_smul_smul₀ hsqrtN_pos.ne']
    rw [hvec, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsqrtN_pos), ← hopt_eq]
    exact mul_le_mul_of_nonneg_left (hB₂g a ha₂ (ws l) (hws l)) (by positivity)
  have hδ_nn : 0 ≤ δ := by
    rw [← hopt_eq]
    have hz_nn : 0 ≤ empiricalZetaBound n₀ f₁_star d lam_opt := by
      rw [empiricalZetaBound_def]
      exact add_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hn₀).le (by linarith))
        (sq_nonneg lam_opt)) (chainingEntropyConst_nonneg d)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog_pos : 0 < Real.log ((d : ℝ) / (eps / 2)) :=
      Real.log_pos ((one_lt_div (half_pos heps)).mpr (by linarith))
    exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hopt_mem.1.le)) (by linarith))
  obtain ⟨hc_l1, hc_gam0⟩ := mem_feasibleCoeffSet_iff.mp hc
  have hcg_inf : ‖(comboGamma (ngcaDensity S T q) (fun l ↦ f (ws l)) c).ofLp‖ ≤ δ := by
    have heq : comboGamma (ngcaDensity S T q) (fun l ↦ f (ws l)) c =
        ∑ l : Fin L, c l • (populationGamma (ngcaDensity S T q) (f (ws l)) -
          empiricalGammaVec (fun i ↦ X i a) (f (ws l))) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← comboGamma_def, ← empiricalGamma_def, hc_gam0,
        sub_zero]
    rw [heq, WithLp.ofLp_sum]
    calc ‖∑ l : Fin L, (c l • (populationGamma (ngcaDensity S T q) (f (ws l)) -
          empiricalGammaVec (fun i ↦ X i a) (f (ws l)))).ofLp‖
        ≤ ∑ l : Fin L, |c l| * δ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, WithLp.ofLp_sub, norm_sub_rev,
            ← WithLp.ofLp_sub]
          exact mul_le_mul_of_nonneg_left (hγ_dev l) (abs_nonneg _))
      _ = (∑ l : Fin L, |c l|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc_l1 hδ_nn
      _ = δ := one_mul δ
  have hcb_inf : ‖(empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c -
      comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c).ofLp‖ ≤ δ := by
    have heq : empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c -
        comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c =
        ∑ l : Fin L, c l • (empiricalEtaVec (fun i ↦ X i a) (f (ws l)) -
          populationBeta (ngcaDensity S T q) (f (ws l))) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← empiricalBeta_def, ← comboBeta_def]
    rw [heq, WithLp.ofLp_sum]
    calc ‖∑ l : Fin L, (c l • (empiricalEtaVec (fun i ↦ X i a) (f (ws l)) -
          populationBeta (ngcaDensity S T q) (f (ws l)))).ofLp‖
        ≤ ∑ l : Fin L, |c l| * δ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
          rw [WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hη_dev l) (abs_nonneg _))
      _ = (∑ l : Fin L, |c l|) * δ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hc_l1 hδ_nn
      _ = δ := one_mul δ
  have hcg_l2 : ‖comboGamma (ngcaDensity S T q) (fun l ↦ f (ws l)) c‖ ≤ Real.sqrt d * δ :=
    (norm_le_sqrt_mul_infNorm _).trans (mul_le_mul_of_nonneg_left hcg_inf (Real.sqrt_nonneg d))
  have hcb_l2 : ‖empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c -
      comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c‖ ≤ Real.sqrt d * δ :=
    (norm_le_sqrt_mul_infNorm _).trans (mul_le_mul_of_nonneg_left hcb_inf (Real.sqrt_nonneg d))
  have hfl_cd : ∀ l : Fin L, ContDiff ℝ 1 (f (ws l)) := fun l ↦
    (hf_diff.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
  have hfl_bdd : ∀ l : Fin L, ∃ C_l : ℝ, 0 ≤ C_l ∧ ∀ x, |f (ws l) x| ≤ C_l := fun l ↦
    exists_abs_bound_of_coord_mul_le hd (hfl_cd l).continuous (hbdd_xf (ws l) (hws l))
  have hgfl_bdd : ∀ l : Fin L, ∀ x, ‖∇ (f (ws l)) x‖ ≤ Real.sqrt d * max M 0 := fun l x ↦ by
    refine (norm_le_sqrt_mul_infNorm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg d))
    rw [pi_norm_le_iff_of_nonneg (le_max_right M 0)]; intro j; rw [Real.norm_eq_abs]
    exact (hbdd_df (ws l) (hws l) x j).trans (le_max_left M 0)
  have hρ_m : AEStronglyMeasurable (ngcaDensity S T q) volume :=
    hngca.continuous_ngcaDensity.aestronglyMeasurable
  have hint_gam_l : ∀ l : Fin L,
      Integrable (fun x ↦ (ngcaDensity S T q x * f (ws l) x) • x) volume := fun l ↦ by
    obtain ⟨C_l, _, hCl⟩ := hfl_bdd l
    refine (hngca.integrable_moment.norm.mul_const C_l).mono'
      ((hρ_m.mul (hfl_cd l).continuous.aestronglyMeasurable).smul
        measurable_id.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hngca.ngcaDensity_nonneg x)]
    calc ngcaDensity S T q x * |f (ws l) x| * ‖x‖
        ≤ ngcaDensity S T q x * C_l * ‖x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hCl x) (hngca.ngcaDensity_nonneg x)) (norm_nonneg x)
      _ = ‖ngcaDensity S T q x • x‖ * C_l := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hngca.ngcaDensity_nonneg x)]; ring
  have hint_bet_l : ∀ l : Fin L,
      Integrable (fun x ↦ ngcaDensity S T q x • ∇ (f (ws l)) x) volume := fun l ↦ by
    have hgm : Continuous (∇ (f (ws l))) :=
      (toDual ℝ E).symm.continuous.comp ((hfl_cd l).continuous_fderiv one_ne_zero)
    refine (hngca.integrable_density.mul_const (Real.sqrt d * max M 0)).mono'
      (hρ_m.smul hgm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hngca.ngcaDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_left (hgfl_bdd l x) (hngca.ngcaDensity_nonneg x)
  let ψ : E → ℝ := fun x ↦ ∑ l : Fin L, c l * f (ws l) x
  have hψ_cd : ContDiff ℝ 1 ψ := ContDiff.sum fun l _ ↦ contDiff_const.mul (hfl_cd l)
  have hψ_grad : ∀ x, ∇ ψ x = ∑ l : Fin L, c l • ∇ (f (ws l)) x := fun x ↦ by
    have hfd : HasFDerivAt ψ (∑ l : Fin L, c l • fderiv ℝ (f (ws l)) x) x := by
      convert HasFDerivAt.sum fun l _ ↦
        ((hfl_cd l).differentiable one_ne_zero x).hasFDerivAt.const_mul (c l)
      ext y; simp [ψ]
    rw [gradient, hfd.fderiv, map_sum]; simp_rw [map_smul]; rfl
  have hint_ψ_gam : Integrable (fun x ↦ (ngcaDensity S T q x * ψ x) • x) volume := by
    have heq : (fun x ↦ (ngcaDensity S T q x * ψ x) • x) =
        fun x ↦ ∑ l : Fin L, c l • ((ngcaDensity S T q x * f (ws l) x) • x) := by
      ext x j; simp only [ψ, Finset.mul_sum, Finset.sum_smul, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact integrable_finsetSum _ fun l _ ↦ (hint_gam_l l).smul (c l)
  have hint_ψ_bet : Integrable (fun x ↦ ngcaDensity S T q x • ∇ ψ x) volume := by
    have heq : (fun x ↦ ngcaDensity S T q x • ∇ ψ x) =
        fun x ↦ ∑ l : Fin L, c l • (ngcaDensity S T q x • ∇ (f (ws l)) x) := by
      funext x
      rw [hψ_grad x, Finset.smul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ smul_comm (ngcaDensity S T q x) (c l) (∇ (f (ws l)) x)
    rw [heq]; exact integrable_finsetSum _ fun l _ ↦ (hint_bet_l l).smul (c l)
  have hpop_proj : ‖(targetSubspace T)ᗮ.starProjection
      (comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ * (Real.sqrt d * δ) := by
    rw [comboBeta_eq_populationBeta_sum _ _ c (fun l ↦ (hfl_cd l).differentiable one_ne_zero)
      hint_bet_l]
    exact (norm_orthogonalProjection_populationBeta_le_opNorm_mul hngca hψ_cd
      hint_ψ_gam hint_ψ_bet).trans
      (mul_le_mul_of_nonneg_left
        (comboGamma_eq_populationGamma_sum _ _ c hint_gam_l ▸ hcg_l2) (norm_nonneg _))
  set P_orth := (targetSubspace T)ᗮ.starProjection
  have hsplit : P_orth (empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c) =
      P_orth (empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c -
        comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c) +
      P_orth (comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c) := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  calc ‖P_orth (empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c -
          comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c) +
        P_orth (comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c)‖
      ≤ ‖P_orth (empiricalBeta (fun i ↦ X i a) (fun l ↦ f (ws l)) c -
          comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c)‖ +
        ‖P_orth (comboBeta (ngcaDensity S T q) (fun l ↦ f (ws l)) c)‖ := norm_add_le _ _
    _ ≤ (Real.sqrt d * δ) + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ * (Real.sqrt d * δ) :=
        add_le_add (((targetSubspace T)ᗮ.norm_starProjection_apply_le _).trans hcb_l2) hpop_proj
    _ = Real.sqrt d * δ * (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖) := by ring

private theorem ridgeDamped_envelopes {d : ℕ} {α s B : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hB : 0 ≤ B)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hb0 : ∀ t, |φ t| ≤ B * Real.exp (s * |t|))
    (hb1 : ∀ t, |deriv φ t| ≤ B * Real.exp (s * |t|))
    (hb2 : ∀ t, |deriv (deriv φ) t| ≤ B * Real.exp (s * |t|))
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cd : ContDiff ℝ 2 (Function.uncurry G))
    (hG_eq : ∀ w x, G w x = φ ⟪w, x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2)) :
    ∃ (M f₁_star : ℝ), 0 < f₁_star ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), |x j * G w x| ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ x j * G w' x) w‖ ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), |∇ (G w) x j| ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ ∇ (G w') x j) w‖ ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        ProbabilityTheory.variance (fun x ↦ x j * G w x) μ ≤ f₁_star) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
          TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ x j * G w' x) w))).PosSemidef) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        ProbabilityTheory.variance (fun x ↦ ∇ (G w) x j) μ ≤ f₁_star) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
          TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ ∇ (G w') x j) w))).PosSemidef) := by
  let E := EuclideanSpace ℝ (Fin d)
  set M : ℝ := B * Real.exp (s ^ 2 / α) * (1 + (4 * α + 2) * (4 / α + 1))
  have hpt : ∀ w ∈ unitBall d, ∀ x (j : Fin d),
      |x j * G w x| ≤ M ∧ ‖∇ (fun w' ↦ x j * G w' x) w‖ ≤ M ∧
      |∇ (G w) x j| ≤ M ∧ ‖∇ (fun w' ↦ ∇ (G w') x j) w‖ ≤ M := fun w hw x j ↦ by
    have hw1 : ‖w‖ ≤ 1 := mem_unitBall_iff.mp hw
    have hφ_d1 : Differentiable ℝ φ := hφ.differentiable two_ne_zero
    have hφ_d2_cd : ContDiff ℝ 1 (deriv φ) :=
      (contDiff_succ_iff_deriv (n := (1 : ℕ∞)).mp hφ).2.2
    have hφ_d2 : Differentiable ℝ (deriv φ) := hφ_d2_cd.differentiable one_ne_zero
    have he_fd : ∀ z : EuclideanSpace ℝ (Fin d),
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-α * ‖y‖ ^ 2 / 2))
          ((-α * Real.exp (-α * ‖z‖ ^ 2 / 2)) •
            toDual ℝ (EuclideanSpace ℝ (Fin d)) z) z := fun z ↦ by
      have hnsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
          ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d)) z) z := by
        have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫ :=
          funext fun y ↦ (real_inner_self_eq_norm_sq y).symm
        rw [hfn]
        refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv ?_
        ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
          toDual_apply_apply, smul_eq_mul]; rw [real_inner_comm v z]; ring
      have harg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -α * ‖y‖ ^ 2 / 2)
          ((-α) • toDual ℝ (EuclideanSpace ℝ (Fin d)) z) z := by
        have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ -α * ‖y‖ ^ 2 / 2) =
            fun y ↦ (-α / 2) * ‖y‖ ^ 2 := by ext y; ring
        rw [hfn]
        refine (hnsq.const_mul (-α / 2)).congr_fderiv ?_
        ext v; simp only [smul_apply, smul_eq_mul]; ring
      refine harg.exp.congr_fderiv ?_
      ext v; simp only [smul_apply, smul_eq_mul]; ring
    have hin_w : ∀ u : EuclideanSpace ℝ (Fin d),
        HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ ⟪w', x⟫)
          (toDual ℝ (EuclideanSpace ℝ (Fin d)) x) u := fun u ↦ by
      have hfn : (fun w' : EuclideanSpace ℝ (Fin d) ↦ ⟪w', x⟫) =
          fun w' ↦ toDual ℝ (EuclideanSpace ℝ (Fin d)) x w' :=
        funext fun w' ↦ real_inner_comm x w'
      rw [hfn]; exact (toDual ℝ (EuclideanSpace ℝ (Fin d)) x).hasFDerivAt
    have hg_xf : HasGradientAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ x j * G w' x)
        ((x j * Real.exp (-α * ‖x‖ ^ 2 / 2) * deriv φ ⟪w, x⟫) • x) w := by
      have hfn : (fun w' : EuclideanSpace ℝ (Fin d) ↦ x j * G w' x) =
          fun w' ↦ x j * (φ ⟪w', x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2)) :=
        funext fun w' ↦ by rw [hG_eq]
      rw [hasGradientAt_iff_hasFDerivAt, hfn]
      have hf_w := ((hφ_d1 ⟪w, x⟫).hasDerivAt.comp_hasFDerivAt w (hin_w w)).mul_const
        (Real.exp (-α * ‖x‖ ^ 2 / 2)) |>.const_mul (x j)
      refine hf_w.congr_fderiv ?_
      ext v; simp only [smul_apply, map_smul, smul_eq_mul]; ring
    have hg_f : ∀ u : EuclideanSpace ℝ (Fin d), HasGradientAt (G u)
        ((deriv φ ⟪u, x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2)) • u -
          (α * φ ⟪u, x⟫ * Real.exp (-α * ‖x‖ ^ 2 / 2)) • x) x := fun u ↦ by
      have hfn : G u = fun y ↦ φ ⟪u, y⟫ * Real.exp (-α * ‖y‖ ^ 2 / 2) := funext (hG_eq u)
      rw [hasGradientAt_iff_hasFDerivAt, hfn]
      have hin_x : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪u, y⟫)
          (toDual ℝ (EuclideanSpace ℝ (Fin d)) u) x :=
        (toDual ℝ (EuclideanSpace ℝ (Fin d)) u).hasFDerivAt
      have hf1 := (hφ_d1 ⟪u, x⟫).hasDerivAt.comp_hasFDerivAt x hin_x
      refine (hf1.mul (he_fd x)).congr_fderiv ?_
      ext v
      simp only [Function.comp_apply, sub_apply, add_apply, smul_apply, map_sub, map_smul,
        toDual_apply_apply, smul_eq_mul]; ring
    have hdf_eq : ∀ u : EuclideanSpace ℝ (Fin d), ∇ (G u) x j = Real.exp (-α * ‖x‖ ^ 2 / 2) *
        (deriv φ ⟪u, x⟫ * u j - α * x j * φ ⟪u, x⟫) := fun u ↦ by
      rw [(hg_f u).gradient, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, WithLp.ofLp_smul]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hg_df : HasGradientAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ ∇ (G w') x j)
        (Real.exp (-α * ‖x‖ ^ 2 / 2) •
          ((deriv (deriv φ) ⟪w, x⟫ * w j - α * x j * deriv φ ⟪w, x⟫) • x +
            deriv φ ⟪w, x⟫ • EuclideanSpace.single j 1)) w := by
      rw [hasGradientAt_iff_hasFDerivAt, funext hdf_eq]
      have hd_wj : HasFDerivAt (fun w' : EuclideanSpace ℝ (Fin d) ↦ w' j)
          (toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j 1)) w := by
        refine (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.congr_fderiv ?_
        ext v; simp [toDual_apply_apply, EuclideanSpace.inner_single_left]
      have hd_d1 := (hφ_d2 ⟪w, x⟫).hasDerivAt.comp_hasFDerivAt w (hin_w w)
      have hd_d0 := (hφ_d1 ⟪w, x⟫).hasDerivAt.comp_hasFDerivAt w (hin_w w)
      refine (((hd_d1.mul hd_wj).sub (hd_d0.const_mul (α * x j))).const_mul
        (Real.exp (-α * ‖x‖ ^ 2 / 2))).congr_fderiv ?_
      ext v; simp only [Function.comp_apply, sub_apply, add_apply, smul_apply, map_add, map_smul,
        smul_eq_mul]; ring
    set β := α / 2
    have hβ : 0 < β := half_pos hα
    set eβ := Real.exp (-β * ‖x‖ ^ 2 / 2)
    have he_damp : Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2) ≤
        Real.exp (s ^ 2 / α) * eβ := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hcs : |⟪w, x⟫| ≤ ‖x‖ := (abs_real_inner_le_norm w x).trans
        ((mul_le_mul_of_nonneg_right hw1 (norm_nonneg x)).trans_eq (one_mul _))
      have hlin : s * |⟪w, x⟫| ≤ s * ‖x‖ := mul_le_mul_of_nonneg_left hcs hs
      have hsq : 0 ≤ (α * ‖x‖ / 2 - s) ^ 2 := sq_nonneg _
      have hquad : α * (s * ‖x‖ - α * ‖x‖ ^ 2 / 2) ≤ s ^ 2 - α * (β * ‖x‖ ^ 2 / 2) := by
        simp only [β]; nlinarith
      have hdiv : s * ‖x‖ - α * ‖x‖ ^ 2 / 2 ≤ s ^ 2 / α - β * ‖x‖ ^ 2 / 2 := by
        rw [← le_div_iff₀' hα] at hquad
        calc s * ‖x‖ - α * ‖x‖ ^ 2 / 2 ≤ (s ^ 2 - α * (β * ‖x‖ ^ 2 / 2)) / α := hquad
          _ = s ^ 2 / α - β * ‖x‖ ^ 2 / 2 := by field_simp [hα.ne']
      linarith
    have heβ_1 : eβ ≤ 1 := Real.exp_le_one_iff.mpr (by simp only [β]; nlinarith [sq_nonneg ‖x‖])
    have heβ_sq : ‖x‖ ^ 2 * eβ ≤ 4 / α := by
      have hexp_le : β * ‖x‖ ^ 2 / 2 ≤ Real.exp (β * ‖x‖ ^ 2 / 2) :=
        by linarith [Real.add_one_le_exp (β * ‖x‖ ^ 2 / 2)]
      have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-β * ‖x‖ ^ 2 / 2)).le
      rw [← Real.exp_add, show β * ‖x‖ ^ 2 / 2 + -β * ‖x‖ ^ 2 / 2 = 0 by ring,
        Real.exp_zero] at hmul
      simp only [eβ, β] at hmul ⊢
      calc ‖x‖ ^ 2 * Real.exp (-(α / 2) * ‖x‖ ^ 2 / 2)
          = (4 / α) * ((α / 2) * ‖x‖ ^ 2 / 2 * Real.exp (-(α / 2) * ‖x‖ ^ 2 / 2)) := by
            field_simp [hα.ne']; ring
        _ ≤ (4 / α) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 4 / α := mul_one _
    have heβ_r : ‖x‖ * eβ ≤ 4 / α + 1 := by
      have hr : ‖x‖ ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      calc ‖x‖ * eβ ≤ (‖x‖ ^ 2 + 1) * eβ := mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
        _ = ‖x‖ ^ 2 * eβ + eβ := by ring
        _ ≤ 4 / α + 1 := add_le_add heβ_sq heβ_1
    have hxj_le : |x j| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x j
    have hwj_le : |w j| ≤ 1 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le w j).trans hw1
    set K := B * Real.exp (s ^ 2 / α)
    have hK0 : 0 ≤ K := by positivity
    have hd0 : |φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2) ≤ K * eβ := by
      calc |φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)
          ≤ B * Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (hb0 _) (Real.exp_pos _).le
        _ = B * (Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2)) := mul_assoc _ _ _
        _ ≤ K * eβ := by simp only [K]; nlinarith
    have hd1 : |deriv φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2) ≤ K * eβ := by
      calc |deriv φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)
          ≤ B * Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (hb1 _) (Real.exp_pos _).le
        _ = B * (Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2)) := mul_assoc _ _ _
        _ ≤ K * eβ := by simp only [K]; nlinarith
    have hd2 : |deriv (deriv φ) ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2) ≤ K * eβ := by
      calc |deriv (deriv φ) ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)
          ≤ B * Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right (hb2 _) (Real.exp_pos _).le
        _ = B * (Real.exp (s * |⟪w, x⟫|) * Real.exp (-α * ‖x‖ ^ 2 / 2)) := mul_assoc _ _ _
        _ ≤ K * eβ := by simp only [K]; nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hG_eq, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |x j| * (|φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2))
          ≤ ‖x‖ * (K * eβ) := mul_le_mul hxj_le hd0 (by positivity) (norm_nonneg x)
        _ = K * (‖x‖ * eβ) := by ring
        _ ≤ K * (4 / α + 1) := mul_le_mul_of_nonneg_left heβ_r hK0
        _ ≤ M := by
            simp only [M, K]
            exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ 4 / α + 1 by positivity]) hK0
    · rw [hg_xf.gradient, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      calc |x j| * Real.exp (-α * ‖x‖ ^ 2 / 2) * |deriv φ ⟪w, x⟫| * ‖x‖
          = (|x j| * ‖x‖) * (|deriv φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)) := by ring
        _ ≤ ‖x‖ ^ 2 * (K * eβ) := mul_le_mul
            (by rw [sq]; exact mul_le_mul_of_nonneg_right hxj_le (norm_nonneg x))
            hd1 (by positivity) (sq_nonneg _)
        _ = K * (‖x‖ ^ 2 * eβ) := by ring
        _ ≤ K * (4 / α) := mul_le_mul_of_nonneg_left heβ_sq hK0
        _ ≤ M := by
            simp only [M, K]
            exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ 4 / α by positivity]) hK0
    · rw [hdf_eq w, abs_mul, abs_of_pos (Real.exp_pos _)]
      have htri : |deriv φ ⟪w, x⟫ * w j - α * x j * φ ⟪w, x⟫| ≤
          |deriv φ ⟪w, x⟫| + α * ‖x‖ * |φ ⟪w, x⟫| := by
        have h1 : |deriv φ ⟪w, x⟫ * w j| ≤ |deriv φ ⟪w, x⟫| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hwj_le
        have h2 : |α * x j * φ ⟪w, x⟫| ≤ α * ‖x‖ * |φ ⟪w, x⟫| := by
          rw [abs_mul, abs_mul, abs_of_pos hα]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxj_le hα.le) (abs_nonneg _)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      calc Real.exp (-α * ‖x‖ ^ 2 / 2) * |deriv φ ⟪w, x⟫ * w j - α * x j * φ ⟪w, x⟫|
          ≤ Real.exp (-α * ‖x‖ ^ 2 / 2) * (|deriv φ ⟪w, x⟫| + α * ‖x‖ * |φ ⟪w, x⟫|) :=
            mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
        _ = (|deriv φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)) +
              α * ‖x‖ * (|φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)) := by ring
        _ ≤ K * eβ + α * ‖x‖ * (K * eβ) :=
            add_le_add hd1 (mul_le_mul_of_nonneg_left hd0 (by positivity))
        _ = K * (eβ + α * (‖x‖ * eβ)) := by ring
        _ ≤ K * (1 + α * (4 / α + 1)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add heβ_1 (mul_le_mul_of_nonneg_left heβ_r hα.le)) hK0
        _ ≤ M := by
            simp only [M, K]
            exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ 4 / α + 1 by positivity]) hK0
    · rw [hg_df.gradient, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have htri1 : ‖(deriv (deriv φ) ⟪w, x⟫ * w j - α * x j * deriv φ ⟪w, x⟫) • x +
            deriv φ ⟪w, x⟫ • EuclideanSpace.single j 1‖ ≤
          |deriv (deriv φ) ⟪w, x⟫ * w j - α * x j * deriv φ ⟪w, x⟫| * ‖x‖ +
            |deriv φ ⟪w, x⟫| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      have htri2 : |deriv (deriv φ) ⟪w, x⟫ * w j - α * x j * deriv φ ⟪w, x⟫| ≤
          |deriv (deriv φ) ⟪w, x⟫| + α * ‖x‖ * |deriv φ ⟪w, x⟫| := by
        have h1 : |deriv (deriv φ) ⟪w, x⟫ * w j| ≤ |deriv (deriv φ) ⟪w, x⟫| := by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hwj_le
        have h2 : |α * x j * deriv φ ⟪w, x⟫| ≤ α * ‖x‖ * |deriv φ ⟪w, x⟫| := by
          rw [abs_mul, abs_mul, abs_of_pos hα]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxj_le hα.le) (abs_nonneg _)
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      have htri3 : ‖(deriv (deriv φ) ⟪w, x⟫ * w j - α * x j * deriv φ ⟪w, x⟫) • x +
            deriv φ ⟪w, x⟫ • EuclideanSpace.single j 1‖ ≤
          |deriv (deriv φ) ⟪w, x⟫| * ‖x‖ + α * ‖x‖ ^ 2 * |deriv φ ⟪w, x⟫| +
            |deriv φ ⟪w, x⟫| := by
        have := mul_le_mul_of_nonneg_right htri2 (norm_nonneg x)
        nlinarith
      calc Real.exp (-α * ‖x‖ ^ 2 / 2) *
            ‖(deriv (deriv φ) ⟪w, x⟫ * w j - α * x j * deriv φ ⟪w, x⟫) • x +
              deriv φ ⟪w, x⟫ • EuclideanSpace.single j 1‖
          ≤ Real.exp (-α * ‖x‖ ^ 2 / 2) * (|deriv (deriv φ) ⟪w, x⟫| * ‖x‖ +
              α * ‖x‖ ^ 2 * |deriv φ ⟪w, x⟫| + |deriv φ ⟪w, x⟫|) :=
            mul_le_mul_of_nonneg_left htri3 (Real.exp_pos _).le
        _ = (|deriv (deriv φ) ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)) * ‖x‖ +
              α * ‖x‖ ^ 2 * (|deriv φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)) +
              (|deriv φ ⟪w, x⟫| * Real.exp (-α * ‖x‖ ^ 2 / 2)) := by ring
        _ ≤ (K * eβ) * ‖x‖ + α * ‖x‖ ^ 2 * (K * eβ) + K * eβ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd2 (norm_nonneg x))
              (mul_le_mul_of_nonneg_left hd1 (by positivity))) hd1
        _ = K * (eβ + (‖x‖ * eβ) + α * (‖x‖ ^ 2 * eβ)) := by ring
        _ ≤ K * (1 + (4 / α + 1) + α * (4 / α)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add heβ_1 heβ_r) (mul_le_mul_of_nonneg_left heβ_sq hα.le)) hK0
        _ ≤ M := by
            simp only [M, K]
            have h1 : α * (4 / α) = 4 := by field_simp [hα.ne']
            have h2 : 4 * α * (4 / α) = 16 := by field_simp [hα.ne']; norm_num
            exact mul_le_mul_of_nonneg_left (by nlinarith [show 0 ≤ 4 / α + 1 by positivity]) hK0
  set f₁ := max (M ^ 2) 1
  have hf₁_pos : 0 < f₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hgx_cd : ContDiff ℝ 1 (fun p : E × E ↦ ∇ (G p.1) p.2) := by
    let F : (E × E) → E → ℝ := fun p x ↦ G p.1 x
    have hF : ContDiff ℝ 2 (Function.uncurry F) :=
      hG_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (toDual ℝ E).symm.contDiff.comp (ContDiff.fderiv hF contDiff_snd le_rfl)
  refine ⟨M, f₁, hf₁_pos,
    fun w hw x j ↦ (hpt w hw x j).1, fun w hw x j ↦ (hpt w hw x j).2.1,
    fun w hw x j ↦ (hpt w hw x j).2.2.1, fun w hw x j ↦ (hpt w hw x j).2.2.2,
    fun w hw j ↦ ?_, fun w hw j ↦ ?_, fun w hw j ↦ ?_, fun w hw j ↦ ?_⟩
  · have hm : Continuous (fun x : E ↦ x j * G w x) :=
      (EuclideanSpace.proj j).continuous.mul
        ((hG_cd.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)).continuous
    exact ((variance_le_sq_of_abs_le hm.aestronglyMeasurable
      fun x ↦ (hpt w hw x j).1).2).trans (le_max_left _ _)
  · have hF : ContDiff ℝ 1 (Function.uncurry
        (fun (p : E × E) (w' : E) ↦ p.2 j * G w' p.2)) :=
      ((EuclideanSpace.proj j).contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
        ((hG_cd.of_le one_le_two).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    have hcont : Continuous (fun x : E ↦ ∇ (fun w' ↦ x j * G w' x) w) :=
      ((toDual ℝ E).symm.continuous.comp (Continuous.fderiv_one hF continuous_fst)).comp
        (continuous_const.prodMk continuous_id)
    have hpsd := (posSemidef_sub_covMatrix_of_norm_le (μ := μ) hcont.aestronglyMeasurable
      fun x ↦ (hpt w hw x j).2.1).2
    have hdiff : f₁ • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ x j * G w' x) w)) =
        ((f₁ - M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ x j * G w' x) w))) := by
      rw [sub_smul]; abel
    rw [hdiff]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _))).add hpsd
  · have hm : Continuous (fun x : E ↦ ∇ (G w) x j) :=
      (EuclideanSpace.proj j).continuous.comp
        (hgx_cd.continuous.comp (continuous_const.prodMk continuous_id))
    exact ((variance_le_sq_of_abs_le hm.aestronglyMeasurable
      fun x ↦ (hpt w hw x j).2.2.1).2).trans (le_max_left _ _)
  · have hF : ContDiff ℝ 1 (fun x : (E × E) × E ↦ (EuclideanSpace.proj (𝕜 := ℝ) j)
        (∇ (G x.2) x.1.2)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (hgx_cd.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
    have hcont_fn : Continuous (fun p : E × E ↦ ∇ (fun w' ↦ ∇ (G w') p.2 j) p.1) := by
      have hfn : (fun p : E × E ↦ ∇ (fun w' ↦ ∇ (G w') p.2 j) p.1) =
          fun p : E × E ↦ (toDual ℝ E).symm
            (fderiv ℝ (fun w' ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) (∇ (G w') p.2)) p.1) := rfl
      rw [hfn]
      exact (toDual ℝ E).symm.continuous.comp (Continuous.fderiv_one hF continuous_fst)
    have hcont : Continuous (fun x : E ↦ ∇ (fun w' ↦ ∇ (G w') x j) w) :=
      hcont_fn.comp (continuous_const.prodMk continuous_id)
    have hpsd := (posSemidef_sub_covMatrix_of_norm_le (μ := μ) hcont.aestronglyMeasurable
      fun x ↦ (hpt w hw x j).2.2.2).2
    have hdiff : f₁ • (1 : Matrix (Fin d) (Fin d) ℝ) -
        TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ ∇ (G w') x j) w)) =
        ((f₁ - M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ((M ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) -
            TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ ∇ (G w') x j) w))) := by
      rw [sub_smul]; abel
    rw [hdiff]
    exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr (le_max_left _ _))).add hpsd

/-- Uniform moment, gradient, variance, and covariance envelopes for `tanhTestFun α` (`α > 0`) over
all directions `w ∈ unitBall d` and any probability measure `μ`. -/
theorem tanhTestFun_envelopes {d : ℕ} {α : ℝ} (hα : 0 < α)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (M f₁_star : ℝ), 0 < f₁_star ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), |x j * tanhTestFun α w x| ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ x j * tanhTestFun α w' x) w‖ ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), |∇ (tanhTestFun α w) x j| ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ ∇ (tanhTestFun α w') x j) w‖ ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        ProbabilityTheory.variance (fun x ↦ x j * tanhTestFun α w x) μ ≤ f₁_star) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
          TauCeti.covMatrix (μ.map (fun x ↦ ∇ (fun w' ↦ x j * tanhTestFun α w' x) w))).PosSemidef) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        ProbabilityTheory.variance (fun x ↦ ∇ (tanhTestFun α w) x j) μ ≤ f₁_star) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
          TauCeti.covMatrix
            (μ.map (fun x ↦ ∇ (fun w' ↦ ∇ (tanhTestFun α w') x j) w))).PosSemidef) := by
  have hd1_eq : deriv Real.tanh = fun t ↦ (Real.cosh t ^ 2)⁻¹ :=
    funext fun t ↦ by rw [(Real.hasDerivAt_tanh t).deriv, one_div]
  have hd2_eq : ∀ t, deriv (deriv Real.tanh) t =
      -(2 * Real.sinh t) / Real.cosh t ^ 3 := fun t ↦ by
    rw [hd1_eq]
    have h := (((Real.hasDerivAt_cosh t).pow 2).inv (pow_ne_zero 2 (Real.cosh_pos t).ne')).deriv
    rw [show (fun x ↦ (Real.cosh x ^ 2)⁻¹) = (Real.cosh ^ 2)⁻¹ from rfl, h]
    simp only [Pi.pow_apply]; field_simp [(Real.cosh_pos t).ne']; ring
  exact ridgeDamped_envelopes hα le_rfl (by norm_num : (0 : ℝ) ≤ 2) μ
    (Real.contDiff_tanh.of_le (by exact_mod_cast le_top))
    (fun t ↦ by
      simp only [zero_mul, Real.exp_zero, mul_one]
      exact (abs_le.mpr ⟨(Real.neg_one_lt_tanh t).le, (Real.tanh_lt_one t).le⟩).trans (by norm_num))
    (fun t ↦ by
      rw [hd1_eq, zero_mul, Real.exp_zero, mul_one, abs_of_pos (by positivity)]
      exact (inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh t])).trans (by norm_num))
    (fun t ↦ by
      rw [hd2_eq t, zero_mul, Real.exp_zero, mul_one, abs_div, abs_neg, abs_mul,
        abs_of_pos zero_lt_two, abs_of_pos (pow_pos (Real.cosh_pos t) 3), Real.abs_sinh,
        ← Real.cosh_abs, div_le_iff₀ (pow_pos (Real.cosh_pos |t|) 3)]
      have h1 := (Real.sinh_lt_cosh |t|).le
      have h2 := Real.one_le_cosh |t|
      have h23 : Real.cosh |t| ≤ Real.cosh |t| ^ 3 := by nlinarith [sq_nonneg (Real.cosh |t|)]
      linarith)
    ((contDiff_tanhTestFun α).of_le (by exact_mod_cast le_top))
    (fun w x ↦ tanhTestFun_def α w x)

/-- Uniform moment, gradient, variance, and covariance envelopes for `asymmGaussTestFun α`
(`α > 0`) over all directions `w ∈ unitBall d` and any probability measure `μ`. -/
theorem asymmGaussTestFun_envelopes {d : ℕ} {α : ℝ} (hα : 0 < α)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ (M f₁_star : ℝ), 0 < f₁_star ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), |x j * asymmGaussTestFun α w x| ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), ‖∇ (fun w' ↦ x j * asymmGaussTestFun α w' x) w‖ ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d), |∇ (asymmGaussTestFun α w) x j| ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ x (j : Fin d),
        ‖∇ (fun w' ↦ ∇ (asymmGaussTestFun α w') x j) w‖ ≤ M) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        ProbabilityTheory.variance (fun x ↦ x j * asymmGaussTestFun α w x) μ ≤ f₁_star) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
          TauCeti.covMatrix
            (μ.map (fun x ↦ ∇ (fun w' ↦ x j * asymmGaussTestFun α w' x) w))).PosSemidef) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        ProbabilityTheory.variance (fun x ↦ ∇ (asymmGaussTestFun α w) x j) μ ≤ f₁_star) ∧
      (∀ w ∈ unitBall d, ∀ j : Fin d,
        (f₁_star • (1 : Matrix (Fin d) (Fin d) ℝ) -
          TauCeti.covMatrix
            (μ.map (fun x ↦ ∇ (fun w' ↦ ∇ (asymmGaussTestFun α w') x j) w))).PosSemidef) := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t ^ 2)⁻¹ * Real.exp t
  have hφ_cd : ContDiff ℝ 2 φ :=
    ((contDiff_const.add (contDiff_id.pow 2)).inv fun t ↦ by positivity).mul Real.contDiff_exp
  have hu_le : ∀ t : ℝ, (1 + t ^ 2)⁻¹ ≤ 1 ∧ |t| * (1 + t ^ 2)⁻¹ ≤ 1 ∧
      t ^ 2 * (1 + t ^ 2)⁻¹ ≤ 1 := fun t ↦ by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    refine ⟨inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t]), ?_, ?_⟩
    · rw [← div_eq_mul_inv, div_le_one hpos]; nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    · rw [← div_eq_mul_inv, div_le_one hpos]; linarith
  have hdu : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (-2 * t * (1 + t ^ 2)⁻¹ ^ 2) t :=
      fun t ↦ by
    have hne : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    refine (((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).pow 2)).inv hne).congr_deriv ?_
    simp only [id_eq, Pi.add_apply, Pi.pow_apply]
    field_simp [hne]; ring
  have hd1_eq : deriv φ = fun t ↦ ((1 + t ^ 2)⁻¹ - 2 * t * (1 + t ^ 2)⁻¹ ^ 2) * Real.exp t :=
      funext fun t ↦ (((hdu t).mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)).deriv
  have hd2_eq : ∀ t : ℝ, deriv (deriv φ) t =
      ((1 + t ^ 2)⁻¹ - 4 * t * (1 + t ^ 2)⁻¹ ^ 2 - 2 * (1 + t ^ 2)⁻¹ ^ 2 +
        8 * t ^ 2 * (1 + t ^ 2)⁻¹ ^ 3) * Real.exp t := fun t ↦ by
    rw [hd1_eq]
    have hd_sq : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹ ^ 2)
        (2 * (1 + t ^ 2)⁻¹ * (-2 * t * (1 + t ^ 2)⁻¹ ^ 2)) t := by
      have hfn : (fun s : ℝ ↦ (1 + s ^ 2)⁻¹ ^ 2) =
          (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) * (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) := by
        ext s; simp [sq]
      rw [hfn]
      exact ((hdu t).mul (hdu t)).congr_deriv (by ring)
    have h2id : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hd_poly : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2)⁻¹ - 2 * s * (1 + s ^ 2)⁻¹ ^ 2)
        (-2 * t * (1 + t ^ 2)⁻¹ ^ 2 -
          (2 * (1 + t ^ 2)⁻¹ ^ 2 + 2 * t * (2 * (1 + t ^ 2)⁻¹ * (-2 * t * (1 + t ^ 2)⁻¹ ^ 2))))
        t := (hdu t).sub (h2id.mul hd_sq)
    exact ((hd_poly.mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)).deriv
  have hexp_le : ∀ t : ℝ, Real.exp t ≤ Real.exp (1 * |t|) := fun t ↦
    Real.exp_le_exp.mpr (by rw [one_mul]; exact le_abs_self t)
  exact ridgeDamped_envelopes hα zero_le_one (by norm_num : (0 : ℝ) ≤ 15) μ hφ_cd
    (fun t ↦ by
      dsimp only [φ]; rw [abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos t)]
      exact mul_le_mul ((hu_le t).1.trans (by norm_num)) (hexp_le t) (Real.exp_pos t).le
        (by norm_num))
    (fun t ↦ by
      rw [hd1_eq, abs_mul, abs_of_pos (Real.exp_pos t)]
      have h1 := (hu_le t).1; have h2 := (hu_le t).2.1
      have hu_pos : 0 < (1 + t ^ 2)⁻¹ := inv_pos.mpr (by positivity)
      have h2' : |2 * t * (1 + t ^ 2)⁻¹ ^ 2| ≤ 2 := by
        calc |2 * t * (1 + t ^ 2)⁻¹ ^ 2|
            = 2 * (|t| * (1 + t ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
              rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_of_pos hu_pos]; ring
          _ ≤ 2 * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h1
              hu_pos.le (by norm_num)
          _ = 2 := by norm_num
      have hpoly : |(1 + t ^ 2)⁻¹ - 2 * t * (1 + t ^ 2)⁻¹ ^ 2| ≤ 15 := by
        linarith [abs_sub ((1 + t ^ 2)⁻¹) (2 * t * (1 + t ^ 2)⁻¹ ^ 2), abs_of_pos hu_pos]
      exact mul_le_mul hpoly (hexp_le t) (Real.exp_pos t).le (by norm_num))
    (fun t ↦ by
      rw [hd2_eq t, abs_mul, abs_of_pos (Real.exp_pos t)]
      have h1 := (hu_le t).1; have h2 := (hu_le t).2.1; have h3 := (hu_le t).2.2
      have hu_nn : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      have ht1 : |4 * t * (1 + t ^ 2)⁻¹ ^ 2| ≤ 4 := by
        calc |4 * t * (1 + t ^ 2)⁻¹ ^ 2|
            = 4 * (|t| * (1 + t ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow,
                abs_of_nonneg hu_nn]; ring
          _ ≤ 4 * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h1 hu_nn
              (by norm_num)
          _ = 4 := by norm_num
      have ht2 : |2 * (1 + t ^ 2)⁻¹ ^ 2| ≤ 2 := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      have ht3 : |8 * t ^ 2 * (1 + t ^ 2)⁻¹ ^ 3| ≤ 8 := by
        rw [abs_of_nonneg (by positivity)]
        calc 8 * t ^ 2 * (1 + t ^ 2)⁻¹ ^ 3
            = 8 * (t ^ 2 * (1 + t ^ 2)⁻¹) * ((1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹) := by ring
          _ ≤ 8 * 1 * (1 * 1) := mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num))
              (mul_le_mul h1 h1 hu_nn zero_le_one) (by positivity) (by norm_num)
          _ = 8 := by norm_num
      have hpoly : |(1 + t ^ 2)⁻¹ - 4 * t * (1 + t ^ 2)⁻¹ ^ 2 - 2 * (1 + t ^ 2)⁻¹ ^ 2 +
          8 * t ^ 2 * (1 + t ^ 2)⁻¹ ^ 3| ≤ 15 := by
        linarith [abs_add_le ((1 + t ^ 2)⁻¹ - 4 * t * (1 + t ^ 2)⁻¹ ^ 2 - 2 * (1 + t ^ 2)⁻¹ ^ 2)
          (8 * t ^ 2 * (1 + t ^ 2)⁻¹ ^ 3),
          abs_sub ((1 + t ^ 2)⁻¹ - 4 * t * (1 + t ^ 2)⁻¹ ^ 2) (2 * (1 + t ^ 2)⁻¹ ^ 2),
          abs_sub ((1 + t ^ 2)⁻¹) (4 * t * (1 + t ^ 2)⁻¹ ^ 2), abs_of_nonneg hu_nn]
      exact mul_le_mul hpoly (hexp_le t) (Real.exp_pos t).le (by norm_num))
    ((contDiff_asymmGaussTestFun α).of_le (by exact_mod_cast le_top))
    (fun w x ↦ by
      dsimp only [φ]
      rw [asymmGaussTestFun_def, sub_eq_add_neg, Real.exp_add, ← mul_assoc]; ring_nf)

/-- Concrete non-vacuous instantiation of `exists_event_norm_orthogonalProjection_empiricalBeta_le`
on the two-dimensional symmetric Gaussian-mixture NGCA witness Model (A) (`d = 2, m = 1`) with
`tanhTestFun α` (`α > 0`). -/
theorem modelA_tanhTestFun_empirical_bound {L N : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hN : 1 ≤ N) {X : Fin N → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ i, Measure.map (X i) P =
      ngcaMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ)
    {α n₀ eps : ℝ} (hα : 0 < α) (hn₀ : 1 < n₀) (heps : 0 < eps)
    {ws : Fin L → EuclideanSpace ℝ (Fin 2)} (hws : ∀ l, ws l ∈ unitBall 2) :
    ∃ (M f₁_star : ℝ) (A : Set Ω), 0 < f₁_star ∧ MeasurableSet A ∧ 1 - eps ≤ P.real A ∧
      ∀ a ∈ A, ∀ c ∈ feasibleCoeffSet (fun i ↦ X i a) (fun l ↦ tanhTestFun α (ws l)),
        ‖(targetSubspace modelAT)ᗮ.starProjection
          (empiricalBeta (fun i ↦ X i a) (fun l ↦ tanhTestFun α (ws l)) c)‖ ≤
          Real.sqrt 2 * deltaN n₀ f₁_star (bernsteinLambdaStar n₀ M) 2 N eps *
            (1 + ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖) := by
  let hngca := isNGCADensity_modelA_fin2
  let μ := ngcaMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) modelAT modelAQ
  let _ : IsProbabilityMeasure μ := hngca.isProbabilityMeasure
  obtain ⟨M, f₁, hf₁, hb_xf, hb_gxf, hb_df, hb_gdf, hv_xf, hc_xf, hv_df, hc_df⟩ :=
    tanhTestFun_envelopes hα μ
  obtain ⟨A, hAm, hAp, hAg⟩ := exists_event_norm_orthogonalProjection_empiricalBeta_le
    (by decide : 1 ≤ 2) hN hngca hX_meas hX_indep hX_law
    ((contDiff_tanhTestFun α).of_le (by exact_mod_cast le_top)) hws hn₀ hf₁ heps
    hv_xf hc_xf hv_df hc_df hb_xf hb_gxf hb_df hb_gdf
  exact ⟨M, f₁, A, hf₁, hAm, hAp, hAg⟩

end Papers.arxiv_0904_0430
