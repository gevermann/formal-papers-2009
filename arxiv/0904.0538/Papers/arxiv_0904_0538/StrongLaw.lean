module

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_0904_0538.CesaroMeans
public import Papers.arxiv_0904_0538.StrongLawMoments

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Probability.Independence.HoffmannJorgensen
import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_0904_0538.MultiIndexSLLN
import Papers.arxiv_0904_0538.WeakLaw

/-!
# Strong Law of Large Numbers for Two-Parameter Cesàro Means

Formalization of Section 5 ("Almost sure convergence") of Allan Gut and Ulrich Stadtmüller,
*Cesàro summation for random fields* (`arXiv:0904.0538v1`), proved under standard Lean axioms,
building on the moment and tail-series equivalences in `StrongLawMoments.lean`:

- **Sufficiency (`cesaroMean2D_tendsto_ae_of_moment`)**: $(C, 1, 1)$ reduction when $\alpha = 1$,
  and truncation, von Bahr–Esseen $L^p$ bounds ($p = \min(1/\alpha, 2)$), iterated symmetric
  Hoffmann–Jørgensen inequalities, first Borel–Cantelli, and weak-law desymmetrization for
  $0 < \alpha < 1$, $\alpha \le \beta \le 1$.
- **Necessity and full characterization (`hasStrongLawMoment2D_of_ae_exists_cesaroMean2D`,
  `cesaroMean2D_tendsto_ae_iff`, `ae_exists_cesaroMean2D_iff`)**: symmetrization, quadrant
  sign-flipping (`infinitePi`), 2D Cesàro inversion (`cesaro_inversion_2D`), second
  Borel–Cantelli, weak-law mean identification, and almost-sure normalized term vanishing.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_ae_of_moment`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_of_ae_exists_cesaroMean2D`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_of_exists_cesaroMean2D_tendsto_ae`,
  `Papers.«arxiv-0904.0538».hasStrongLawMoment2D_and_integral_of_cesaroMean2D_tendsto_ae`,
  `Papers.«arxiv-0904.0538».cesaroMean2D_tendsto_ae_iff`,
  `Papers.«arxiv-0904.0538».ae_exists_cesaroMean2D_iff`,
  `Papers.«arxiv-0904.0538».tendsto_ae_div_rpow_2D_zero_of_hasStrongLawMoment2D`,
  `Papers.«arxiv-0904.0538».tendsto_ae_div_cesaroCoeff_2D_zero_of_hasStrongLawMoment2D`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 5, Theorem 5.1
`\label{thmas}`, lines 617–713, and Eq. `(5.1)` `\label{zbdd}`, lines 656–659).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Sufficiency of the Two-Parameter Cesàro Strong Law -/

section Sufficiency

private lemma prod_nat_atTop_le_cofinite : (atTop : Filter (ℕ × ℕ)) ≤ Filter.cofinite := by
  intro s hs
  have hfin : sᶜ.Finite := mem_cofinite.mp hs
  refine eventually_atTop.mpr ⟨(hfin.toFinset.sup Prod.fst + 1, 0), fun p hp ↦ ?_⟩
  by_contra hnot
  have hle := Finset.le_sup (f := Prod.fst) (hfin.mem_toFinset.mpr hnot)
  exact absurd hp.1 (by omega)

private lemma ae_eventually_cofinite_notMem_of_summable {ι Ω : Type*} [Countable ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {E : ι → Set Ω}
    (hsum : Summable (fun i : ι ↦ P.real (E i))) :
    ∀ᵐ ω ∂P, ∀ᶠ i in Filter.cofinite, ω ∉ E i := by
  by_cases hfin : Finite ι
  · exact .of_forall fun _ ↦ by simp
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
    have hsum_nat : (∑' n : ℕ, P (E (e n))) ≠ ∞ :=
      (tsum_measure_ne_top_iff_summable_measureReal (fun n ↦ E (e n))).mpr
        (e.summable_iff.mpr hsum)
    filter_upwards [ae_eventually_notMem hsum_nat] with ω hω
    rw [eventually_cofinite]
    have hfin_nat := mem_cofinite.mp (Nat.cofinite_eq_atTop ▸ hω)
    refine (hfin_nat.image e).subset fun i hi ↦ ?_
    simp only [mem_ofPred_eq, not_not] at hi
    exact ⟨e.symm i, by simp [hi], e.apply_symm_apply i⟩

private lemma tendsto_zero_of_forall_nat_eventually_abs_le {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : ∀ m₀ : ℕ, ∀ᶠ i in l, |f i| ≤ 1 / ((m₀ : ℝ) + 1)) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε)
  have hm₀_lt : 1 / ((m₀ : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity : 0 < (m₀ : ℝ) + 1)]
    nlinarith [(div_lt_iff₀ hε).mp hm₀]
  filter_upwards [h m₀] with i hi
  rw [Real.dist_eq, sub_zero]; exact hi.trans_lt hm₀_lt

private def rectIdx (m n : ℕ) (j : Fin ((m + 1) * (n + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm j).1.1, (finProdFinEquiv.symm j).2.1)

private lemma rectIdx_injective (m n : ℕ) : Function.Injective (rectIdx m n) := fun _ _ h ↦
  finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Fin.ext (congrArg Prod.snd h)))

private lemma sum_rectIdx (m n : ℕ) (g : ℕ × ℕ → ℝ) :
    (∑ j : Fin ((m + 1) * (n + 1)), g (rectIdx m n j)) =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), g (k, l) := by
  rw [← Equiv.sum_comp (finProdFinEquiv (m := m + 1) (n := n + 1)), Fintype.sum_prod_type]
  have hinner : ∀ k : Fin (m + 1),
      (∑ l : Fin (n + 1), g (rectIdx m n (finProdFinEquiv (k, l)))) =
        ∑ l ∈ Finset.range (n + 1), g (k.1, l) := fun k ↦ by
    simp only [rectIdx, Equiv.symm_apply_apply]
    exact (Finset.sum_range fun l ↦ g (k.1, l)).symm
  simp_rw [hinner]
  exact (Finset.sum_range fun k ↦ ∑ l ∈ Finset.range (n + 1), g (k, l)).symm

private lemma map_neg_eq_of_odd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    {g : ℝ → ℝ} (hY : Measurable Y) (hg : Measurable g) (hodd : ∀ x, g (-x) = -g x)
    (hsymm : P.map Y = P.map (-Y)) :
    P.map (fun ω ↦ g (Y ω)) = P.map (-(fun ω ↦ g (Y ω))) := by
  have hcomp : g ∘ Neg.neg = Neg.neg ∘ g := funext hodd
  calc P.map (g ∘ Y)
      = (P.map Y).map g := (Measure.map_map hg hY).symm
    _ = (P.map (-Y)).map g := by rw [hsymm]
    _ = P.map ((g ∘ Neg.neg) ∘ Y) := Measure.map_map hg hY.neg
    _ = P.map (-(g ∘ Y)) := by rw [hcomp]; rfl

private lemma cesaro_weight_rpow_sum_decay {γ p : ℝ} (hγ0 : 0 < γ) (hp1 : 1 < p) :
    ∃ C > 0, ∃ (q : ℝ), 0 < q ∧ ∀ m : ℕ,
      (∑ k ∈ Finset.range (m + 1), (cesaroCoeff (γ - 1) (m - k) / cesaroCoeff γ m) ^ p) ≤
        C * ((m : ℝ) + 1) ^ (-q) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨_, a₂, ha₁, ha₁₂, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hγ0
  have ha₂_pos : 0 < a₂ := ha₁.trans_le ha₁₂
  obtain ⟨b₁, _, hb₁_pos, _, hb⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < γ)
  let δ : ℝ := min ((p - 1) / 2) (γ * p / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  let θ : ℝ := max ((γ - 1) * p) (-1 + δ)
  have hθ1_pos : 0 < θ + 1 := by linarith [le_max_right ((γ - 1) * p) (-1 + δ)]
  let q : ℝ := γ * p - (θ + 1)
  have hq_pos : 0 < q := by
    dsimp [q, θ]; rw [sub_pos, ← max_add_add_right, max_lt_iff]
    exact ⟨by linarith, by linarith [min_le_right ((p - 1) / 2) (γ * p / 2), mul_pos hγ0 hp0]⟩
  obtain ⟨_, c₂, hc₁, hc₁₂, hsum_bd⟩ := exists_pos_sum_Icc_rpow_sub_one_bounds hθ1_pos
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  let C₀ : ℝ := (1 + a₂ ^ p * c₂) / b₁ ^ p
  let C : ℝ := max 1 (C₀ * (2 : ℝ) ^ q)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), q, hq_pos, fun m ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [C]
  · have hm1 : 1 ≤ m := hm_pos
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hden_pos : 0 < cesaroCoeff γ m := cesaroCoeff_pos (by linarith) m
    have hreflect : (∑ k ∈ Finset.range (m + 1),
        (cesaroCoeff (γ - 1) (m - k) / cesaroCoeff γ m) ^ p) =
        (1 + ∑ j ∈ Finset.Icc 1 m, (cesaroCoeff (γ - 1) j) ^ p) / (cesaroCoeff γ m) ^ p := by
      have hdiv : ∀ k, (cesaroCoeff (γ - 1) (m - k) / cesaroCoeff γ m) ^ p =
          (cesaroCoeff (γ - 1) (m - k)) ^ p / (cesaroCoeff γ m) ^ p := fun k ↦
        Real.div_rpow (cesaroCoeff_nonneg (by linarith) _) hden_pos.le p
      simp_rw [hdiv, ← Finset.sum_div]
      congr 1
      have h1 : (∑ k ∈ Finset.range (m + 1), (cesaroCoeff (γ - 1) (m - k)) ^ p) =
          ∑ j ∈ Finset.range (m + 1), (cesaroCoeff (γ - 1) j) ^ p := by
        rw [← Finset.sum_range_reflect (fun j ↦ (cesaroCoeff (γ - 1) j) ^ p) (m + 1)]
        exact Finset.sum_congr rfl fun k hk ↦ by
          have : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [show m + 1 - 1 - k = m - k by omega]
      have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h1, hset, Finset.sum_insert (by simp), cesaroCoeff_zero, Real.one_rpow]
    rw [hreflect]
    have hnum_le : 1 + ∑ j ∈ Finset.Icc 1 m, (cesaroCoeff (γ - 1) j) ^ p ≤
        (1 + a₂ ^ p * c₂) * (m : ℝ) ^ (θ + 1) := by
      have hj_le : ∀ j ∈ Finset.Icc 1 m,
          (cesaroCoeff (γ - 1) j) ^ p ≤ a₂ ^ p * (j : ℝ) ^ ((θ + 1) - 1) := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        rw [add_sub_cancel_right]
        calc (cesaroCoeff (γ - 1) j) ^ p
            ≤ (a₂ * (j : ℝ) ^ (γ - 1)) ^ p :=
              Real.rpow_le_rpow (cesaroCoeff_nonneg (by linarith) j) (ha j hj1).2 hp0.le
          _ = a₂ ^ p * (j : ℝ) ^ ((γ - 1) * p) := by
              rw [Real.mul_rpow ha₂_pos.le (by positivity), ← Real.rpow_mul (Nat.cast_nonneg j)]
          _ ≤ a₂ ^ p * (j : ℝ) ^ θ :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hj_r (le_max_left _ _)) (by positivity)
      have hsum_j : ∑ j ∈ Finset.Icc 1 m, (cesaroCoeff (γ - 1) j) ^ p ≤
          a₂ ^ p * (c₂ * (m : ℝ) ^ (θ + 1)) :=
        (Finset.sum_le_sum hj_le).trans <| by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hsum_bd m hm1).2 (by positivity)
      nlinarith [Real.one_le_rpow hm_r hθ1_pos.le, show 0 ≤ a₂ ^ p * c₂ by positivity]
    have hden_ge : b₁ ^ p * (m : ℝ) ^ (γ * p) ≤ (cesaroCoeff γ m) ^ p := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [Real.rpow_mul hm_nn γ p, ← Real.mul_rpow hb₁_pos.le (Real.rpow_nonneg hm_nn γ)]
      exact Real.rpow_le_rpow (by positivity) (hb m hm1).1 hp0.le
    have hpow_div : (m : ℝ) ^ (θ + 1) / (m : ℝ) ^ (γ * p) = (m : ℝ) ^ (-q) := by
      rw [← Real.rpow_sub (Nat.cast_pos.mpr hm1)]; congr 1; dsimp [q]; ring
    have hm_shift : (m : ℝ) ^ (-q) ≤ (2 : ℝ) ^ q * ((m : ℝ) + 1) ^ (-q) := by
      have hrp := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith : ((m : ℝ) + 1) / 2 ≤ (m : ℝ)) (neg_nonpos.mpr hq_pos.le)
      rwa [Real.div_rpow (by positivity) two_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg two_pos.le, neg_neg, mul_comm] at hrp
    calc (1 + ∑ j ∈ Finset.Icc 1 m, (cesaroCoeff (γ - 1) j) ^ p) / (cesaroCoeff γ m) ^ p
        ≤ ((1 + a₂ ^ p * c₂) * (m : ℝ) ^ (θ + 1)) / (b₁ ^ p * (m : ℝ) ^ (γ * p)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C₀ * (m : ℝ) ^ (-q) := by rw [← hpow_div]; dsimp [C₀]; ring
      _ ≤ (C₀ * (2 : ℝ) ^ q) * ((m : ℝ) + 1) ^ (-q) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm_shift (by positivity)
      _ ≤ C * ((m : ℝ) + 1) ^ (-q) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma exists_cesaro_weight_mul_rpow_bound_1D {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C_b > 0, ∀ {m k : ℕ}, k ≤ m →
      (cesaroCoeff (γ - 1) (m - k) / cesaroCoeff γ m) * ((k : ℝ) + 1) ^ γ ≤ C_b := by
  obtain ⟨b₁, _, hb₁_pos, _, hb⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < γ)
  let C_b : ℝ := max 1 ((2 : ℝ) ^ γ / b₁)
  refine ⟨C_b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {m k} hkm ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkm
    subst hk0; simp [C_b]
  · have hk_le : ((k : ℝ) + 1) ^ γ ≤ (2 : ℝ) ^ γ * (m : ℝ) ^ γ := by
      rw [← Real.mul_rpow two_pos.le (Nat.cast_nonneg m)]
      refine Real.rpow_le_rpow (by positivity) ?_ hγ0.le
      linarith [show (k : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr hkm,
        show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
    have hw_le : cesaroCoeff (γ - 1) (m - k) / cesaroCoeff γ m ≤ 1 / (b₁ * (m : ℝ) ^ γ) :=
      div_le_div₀ zero_le_one (cesaroCoeff_sub_one_le_one hγ0.le hγ1 _)
        (mul_pos hb₁_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) γ)) (hb m hm_pos).1
    have hm_ne : (m : ℝ) ^ γ ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) γ).ne'
    exact (mul_le_mul hw_le hk_le (by positivity) (by positivity)).trans
      ((by field_simp [hb₁_pos.ne', hm_ne] : _ = (2 : ℝ) ^ γ / b₁).le.trans (le_max_right _ _))

private lemma cesaroMean2D_tendsto_zero_of_eventually_zero_cofinite {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) {z : ℕ × ℕ → ℝ}
    (hz : ∀ᶠ q in Filter.cofinite, z q = 0) :
    Tendsto (fun p : ℕ × ℕ ↦ cesaroMean2D α β z p.1 p.2) atTop (𝓝 0) := by
  have hfin : {q : ℕ × ℕ | z q ≠ 0}.Finite := mem_cofinite.mp hz
  let B : ℝ := ∑ q ∈ hfin.toFinset, |z q|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (cesaroCoeff_prod_tendsto_atTop hα0 hβ0) :
        Tendsto (fun p : ℕ × ℕ ↦ B / (cesaroCoeff α p.1 * cesaroCoeff β p.2)) atTop (𝓝 0))
      (fun _ ↦ abs_nonneg _) fun p ↦ ?_
    rw [cesaroMean2D_def]
    have hden_pos : 0 < cesaroCoeff α p.1 * cesaroCoeff β p.2 :=
      mul_pos (cesaroCoeff_pos (by linarith) p.1) (cesaroCoeff_pos (by linarith) p.2)
    rw [abs_div, abs_of_pos hden_pos, ← Finset.sum_product']
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hsum1 : |∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1),
          cesaroCoeff (α - 1) (p.1 - q.1) * cesaroCoeff (β - 1) (p.2 - q.2) * z q| ≤
        ∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1), |z q| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (cesaroCoeff_nonneg (by linarith) _),
        abs_of_nonneg (cesaroCoeff_nonneg (by linarith) _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_mul_of_nonneg_right (cesaroCoeff_sub_one_le_one hα0.le hα1 _)
          (cesaroCoeff_nonneg (by linarith) _)).trans
          (by simpa using cesaroCoeff_sub_one_le_one hβ0.le hβ1 (p.2 - q.2)))
    have hsum2 : (∑ q ∈ Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1), |z q|) =
        ∑ q ∈ (Finset.range (p.1 + 1) ×ˢ Finset.range (p.2 + 1)).filter (fun q ↦ z q ≠ 0),
          |z q| := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ ↦ by by_cases h : z q = 0 <;> simp [h]
    refine hsum1.trans (hsum2.le.trans ?_)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun q hq ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp hq).2) fun _ _ _ ↦ abs_nonneg _

private def hjConst : ℕ → ℝ
  | 0 => 1
  | r + 1 => 8 * (hjConst r) ^ 2

private lemma hjConst_pos (r : ℕ) : 0 < hjConst r := by
  induction r with | zero => exact zero_lt_one | succ _ ih => dsimp [hjConst]; positivity

private lemma measureReal_abs_sum_gt_three_pow_mul_le_of_symm {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin N → Ω → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) P) (hind : iIndepFun Z P)
    (hsymm : ∀ i, P.map (Z i) = P.map (-Z i)) {t : ℝ} (ht : 0 ≤ t)
    (hbdd : ∀ i ω, |Z i ω| ≤ t) (r : ℕ) :
    P.real {ω | (3 : ℝ) ^ r * t < |∑ i : Fin N, Z i ω|} ≤
      hjConst r * (P.real {ω | t < |∑ i : Fin N, Z i ω|}) ^ (2 ^ r) := by
  induction r with
  | zero => simp [hjConst]
  | succ r ih =>
    let t' : ℝ := (3 : ℝ) ^ r * t
    have ht_le_t' : t ≤ t' := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      nlinarith
    have hstep := measureReal_norm_sum_gt_two_mul_add_le_of_symm hZ hind hsymm t' t'
    simp only [Real.norm_eq_abs] at hstep
    have hmax_empty : {ω : Ω | t' < maxSingleNorm Z ω} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, maxSingleNorm_le_iff]
      exact ⟨by positivity, fun i ↦ by rw [Real.norm_eq_abs]; exact (hbdd i ω).trans ht_le_t'⟩
    rw [hmax_empty, measureReal_empty, zero_add,
      show 2 * t' + t' = (3 : ℝ) ^ (r + 1) * t by dsimp [t']; ring] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ measureReal_nonneg ih 2)
      (by norm_num)).trans_eq (by dsimp [hjConst]; rw [mul_pow, ← pow_mul, ← pow_succ]; ring))

private lemma cesaroMean2D_tendsto_ae_zero_of_symm_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hα1_lt : α < 1) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {W : ℕ × ℕ → Ω → ℝ} {W₀ : Ω → ℝ}
    (hident : ∀ q, IdentDistrib (W q) W₀ P P) (hind : iIndepFun W P)
    (hsymm : ∀ q, P.map (W q) = P.map (-W q))
    (hmom : HasStrongLawMoment2D α β P W₀) :
    ∀ᵐ ω ∂P, Tendsto (fun p : ℕ × ℕ ↦ cesaroMean2D α β (fun q ↦ W q ω) p.1 p.2) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hW₀_aem : AEMeasurable W₀ P := (hident (0, 0)).aemeasurable_snd
  let W_m : ℕ × ℕ → Ω → ℝ := fun q ↦ (hident q).aemeasurable_fst.mk (W q)
  have hWm_meas : ∀ q, Measurable (W_m q) := fun q ↦ (hident q).aemeasurable_fst.measurable_mk
  have hWm_ae : ∀ q, W_m q =ᵐ[P] W q := fun q ↦ (hident q).aemeasurable_fst.ae_eq_mk.symm
  have hind_m : iIndepFun W_m P := hind.congr fun q ↦ (hident q).aemeasurable_fst.ae_eq_mk
  have hident_m : ∀ q, IdentDistrib (W_m q) W₀ P P := fun q ↦
    (IdentDistrib.of_ae_eq (hWm_meas q).aemeasurable (hWm_ae q)).trans (hident q)
  have hsymm_m : ∀ q, P.map (W_m q) = P.map (-W_m q) := fun q ↦ by
    rw [Measure.map_congr (hWm_ae q), Measure.map_congr (hWm_ae q).neg, hsymm q]
  let p_exp : ℝ := min (1 / α) 2
  have hp1 : 1 < p_exp := lt_min ((one_lt_div hα0).mpr hα1_lt) one_lt_two
  have hp2 : p_exp ≤ 2 := min_le_right _ _
  have hp_pos : 0 < p_exp := zero_lt_one.trans hp1
  have hint_p : Integrable (fun ω ↦ |W₀ ω| ^ p_exp) P := by
    refine ((integrable_const (1 : ℝ)).add
      (integrable_rpow_of_hasStrongLawMoment2D hα0 hW₀_aem hmom)).mono'
      (((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp_aemeasurable
        hW₀_aem).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p_exp)]; dsimp only [Pi.add_apply]
    by_cases hle : |W₀ ω| ≤ 1
    · linarith [Real.rpow_le_one (abs_nonneg _) hle hp_pos.le,
        Real.rpow_nonneg (abs_nonneg (W₀ ω)) (1 / α)]
    · push Not at hle
      linarith [Real.rpow_le_rpow_of_exponent_le hle.le (min_le_left (1 / α) 2)]
  obtain ⟨C_α, hCα_pos, q_α, hqα_pos, hdec_α⟩ := cesaro_weight_rpow_sum_decay hα0 hp1
  obtain ⟨C_β, hCβ_pos, q_β, hqβ_pos, hdec_β⟩ := cesaro_weight_rpow_sum_decay hβ0 hp1
  obtain ⟨Cb_α, hCbα_pos, hbnd_α⟩ := exists_cesaro_weight_mul_rpow_bound_1D hα0 hα1_lt.le
  obtain ⟨Cb_β, hCbβ_pos, hbnd_β⟩ := exists_cesaro_weight_mul_rpow_bound_1D hβ0 hβ1
  let C_b : ℝ := Cb_α * Cb_β
  have hCb_pos : 0 < C_b := mul_pos hCbα_pos hCbβ_pos
  obtain ⟨r₁, hr₁⟩ := pow_unbounded_of_one_lt (1 / q_α) one_lt_two
  obtain ⟨r₂, hr₂⟩ := pow_unbounded_of_one_lt (1 / q_β) one_lt_two
  let r : ℕ := max r₁ r₂
  have h2r_α : 1 < (2 : ℝ) ^ r * q_α :=
    (div_lt_iff₀ hqα_pos).mp (hr₁.trans_le (pow_le_pow_right₀ one_le_two (le_max_left r₁ r₂)))
  have h2r_β : 1 < (2 : ℝ) ^ r * q_β :=
    (div_lt_iff₀ hqβ_pos).mp (hr₂.trans_le (pow_le_pow_right₀ one_le_two (le_max_right r₁ r₂)))
  have hstep_eps : ∀ m₀ : ℕ, ∀ᵐ ω ∂P, ∀ᶠ p : ℕ × ℕ in atTop,
      |cesaroMean2D α β (fun q ↦ W_m q ω) p.1 p.2| ≤ 1 / ((m₀ : ℝ) + 1) := by
    intro m₀
    let ε : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    let t : ℝ := ε / (2 * (3 : ℝ) ^ r)
    have ht_pos : 0 < t := by positivity
    let δ : ℝ := t / C_b
    have hδ_pos : 0 < δ := div_pos ht_pos hCb_pos
    let truncFn : ℕ × ℕ → ℝ → ℝ := fun q x ↦
      if |x| ≤ δ * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β then x else 0
    have htrunc_meas : ∀ q, Measurable (truncFn q) := fun _ ↦
      Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_id measurable_const
    let W' : ℕ × ℕ → Ω → ℝ := fun q ω ↦ truncFn q (W_m q ω)
    have hW'_meas : ∀ q, Measurable (W' q) := fun q ↦ (htrunc_meas q).comp (hWm_meas q)
    have hW'_ind : iIndepFun W' P := hind_m.comp truncFn htrunc_meas
    have hW'_symm : ∀ q, P.map (W' q) = P.map (-W' q) := fun q ↦
      map_neg_eq_of_odd (hWm_meas q) (htrunc_meas q)
        (fun x ↦ by dsimp [truncFn]; rw [abs_neg]; split_ifs <;> simp) (hsymm_m q)
    have htail_sum : Summable (fun q : ℕ × ℕ ↦
        P.real {ω | δ * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |W_m q ω|}) :=
      ((summable_tail_rpow_2D_iff_hasStrongLawMoment2D hα0 hαβ hδ_pos hW₀_aem).mpr hmom).congr
        fun q ↦ (by
          have hid : P.real {ω | δ * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |W_m q ω|} =
              P.real {ω | δ * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |W₀ ω|} := by
            simpa [measureReal_def] using congrArg ENNReal.toReal <| (hident_m q).measure_mem_eq
              (measurableSet_lt measurable_const continuous_abs.measurable)
          exact hid.symm)
    have hae_diff : ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in Filter.cofinite, W_m q ω - W' q ω = 0 := by
      filter_upwards [ae_eventually_cofinite_notMem_of_summable htail_sum] with ω hω
      filter_upwards [hω] with q hq
      dsimp [W', truncFn]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (not_lt.mp hq)).elim, sub_self]
    let M_p : ℝ := ∫ ω, |W₀ ω| ^ p_exp ∂P
    let C_mk : ℝ := (2 : ℝ) ^ (2 - p_exp) * M_p * C_α * C_β / t ^ p_exp
    have hprob_bd : ∀ p : ℕ × ℕ,
        P.real {ω | ε / 2 < |cesaroMean2D α β (fun q ↦ W' q ω) p.1 p.2|} ≤
          (hjConst r * C_mk ^ (2 ^ r)) *
            (((p.1 : ℝ) + 1) ^ (-((2 : ℝ) ^ r * q_α)) *
              ((p.2 : ℝ) + 1) ^ (-((2 : ℝ) ^ r * q_β))) := by
      rintro ⟨m, n⟩
      let N : ℕ := (m + 1) * (n + 1)
      let idx := rectIdx m n
      let w : Fin N → ℝ := fun j ↦
        (cesaroCoeff (α - 1) (m - (idx j).1) / cesaroCoeff α m) *
          (cesaroCoeff (β - 1) (n - (idx j).2) / cesaroCoeff β n)
      let Z : Fin N → Ω → ℝ := fun j ω ↦ w j * W' (idx j) ω
      have hw_nn : ∀ j, 0 ≤ w j := fun j ↦
        mul_nonneg (div_nonneg (cesaroCoeff_nonneg (by linarith) _)
          (cesaroCoeff_pos (by linarith) m).le)
          (div_nonneg (cesaroCoeff_nonneg (by linarith) _) (cesaroCoeff_pos (by linarith) n).le)
      have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦ measurable_const.mul (hW'_meas (idx j))
      have hZ_ind : iIndepFun Z P :=
        (hW'_ind.precomp (rectIdx_injective m n)).comp (fun j x ↦ w j * x)
          fun _ ↦ measurable_const.mul measurable_id
      have hZ_symm : ∀ j, P.map (Z j) = P.map (-Z j) := fun j ↦
        map_neg_eq_of_odd (hW'_meas (idx j)) (measurable_const.mul measurable_id)
          (fun _ ↦ by ring) (hW'_symm (idx j))
      have hZ_bdd : ∀ j ω, |Z j ω| ≤ t := fun j ω ↦ by
        have hk_le : (idx j).1 ≤ m := Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2
        have hl_le : (idx j).2 ≤ n := Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).2.2
        rw [abs_mul, abs_of_nonneg (hw_nn j)]
        have hW'_le : |W' (idx j) ω| ≤
            δ * (((idx j).1 : ℝ) + 1) ^ α * (((idx j).2 : ℝ) + 1) ^ β := by
          dsimp [W', truncFn]; split_ifs with h
          · exact h
          · rw [abs_zero]
            exact mul_nonneg (mul_nonneg hδ_pos.le (by positivity)) (by positivity)
        refine (mul_le_mul_of_nonneg_left hW'_le (hw_nn j)).trans ?_
        calc w j * (δ * (((idx j).1 : ℝ) + 1) ^ α * (((idx j).2 : ℝ) + 1) ^ β)
            = δ * (((cesaroCoeff (α - 1) (m - (idx j).1) / cesaroCoeff α m) *
                (((idx j).1 : ℝ) + 1) ^ α) *
              ((cesaroCoeff (β - 1) (n - (idx j).2) / cesaroCoeff β n) *
                (((idx j).2 : ℝ) + 1) ^ β)) := by dsimp [w]; ring
          _ ≤ δ * (Cb_α * Cb_β) := mul_le_mul_of_nonneg_left
              (mul_le_mul (hbnd_α hk_le) (hbnd_β hl_le)
                (mul_nonneg (div_nonneg (cesaroCoeff_nonneg (by linarith) _)
                  (cesaroCoeff_pos (by linarith) n).le) (by positivity))
                hCbα_pos.le) hδ_pos.le
          _ = t := div_mul_cancel₀ t hCb_pos.ne'
      have hZ_int_p : ∀ j, Integrable (fun ω ↦ |Z j ω| ^ p_exp) P := fun j ↦
        Integrable.of_bound
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp
            (hZ_meas j)).aestronglyMeasurable (t ^ p_exp) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _) (hZ_bdd j ω) hp_pos.le)
      have hZ_mean : ∀ j, ∫ ω, Z j ω ∂P = 0 := fun j ↦ by
        have heq := (⟨(hZ_meas j).aemeasurable, (hZ_meas j).neg.aemeasurable, hZ_symm j⟩ :
          IdentDistrib (Z j) (-Z j) P P).integral_eq
        simp only [Pi.neg_apply, integral_neg] at heq; linarith
      have hZ_sum : ∀ ω, (∑ j : Fin N, Z j ω) = cesaroMean2D α β (fun q ↦ W' q ω) m n := fun ω ↦ by
        have h := sum_rectIdx m n fun q ↦
          (cesaroCoeff (α - 1) (m - q.1) / cesaroCoeff α m) *
            (cesaroCoeff (β - 1) (n - q.2) / cesaroCoeff β n) * W' q ω
        refine h.trans ?_
        rw [cesaroMean2D_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hvbe := hZ_ind.integral_abs_sum_rpow_le (s := Finset.univ) hp1 hp2
        (fun j _ ↦ (hZ_meas j).aemeasurable) (fun j _ ↦ hZ_int_p j) (fun j _ ↦ hZ_mean j)
      have hsum_int_le : (∑ j : Fin N, ∫ ω, |Z j ω| ^ p_exp ∂P) ≤
          M_p * (C_α * ((m : ℝ) + 1) ^ (-q_α)) * (C_β * ((n : ℝ) + 1) ^ (-q_β)) := by
        have hj_le : ∀ j : Fin N, ∫ ω, |Z j ω| ^ p_exp ∂P ≤ (w j) ^ p_exp * M_p := fun j ↦ by
          have hid_j := (hident_m (idx j)).comp
            (continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable
          refine (integral_mono (hZ_int_p j) ((hid_j.integrable_iff.mpr hint_p).const_mul _)
            fun ω ↦ ?_).trans_eq
              (by rw [integral_const_mul]; exact congrArg (w j ^ p_exp * ·) hid_j.integral_eq)
          dsimp [Z]
          rw [abs_mul, abs_of_nonneg (hw_nn j), Real.mul_rpow (hw_nn j) (abs_nonneg _)]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ hp_pos.le)
            (Real.rpow_nonneg (hw_nn j) _)
          dsimp [W', truncFn]; split_ifs <;> [exact le_rfl; simp]
        have hw_sum_eq : (∑ j : Fin N, (w j) ^ p_exp) =
            (∑ k ∈ Finset.range (m + 1),
              (cesaroCoeff (α - 1) (m - k) / cesaroCoeff α m) ^ p_exp) *
            (∑ l ∈ Finset.range (n + 1),
              (cesaroCoeff (β - 1) (n - l) / cesaroCoeff β n) ^ p_exp) := by
          have h := sum_rectIdx m n fun q ↦
            (cesaroCoeff (α - 1) (m - q.1) / cesaroCoeff α m) ^ p_exp *
              (cesaroCoeff (β - 1) (n - q.2) / cesaroCoeff β n) ^ p_exp
          have hterm : ∀ j : Fin N, (w j) ^ p_exp =
              (cesaroCoeff (α - 1) (m - (idx j).1) / cesaroCoeff α m) ^ p_exp *
                (cesaroCoeff (β - 1) (n - (idx j).2) / cesaroCoeff β n) ^ p_exp := fun j ↦
            Real.mul_rpow (div_nonneg (cesaroCoeff_nonneg (by linarith) _)
              (cesaroCoeff_pos (by linarith) m).le)
              (div_nonneg (cesaroCoeff_nonneg (by linarith) _) (cesaroCoeff_pos (by linarith) n).le)
          simp_rw [hterm]
          rw [h, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [← Finset.mul_sum]
        calc (∑ j : Fin N, ∫ ω, |Z j ω| ^ p_exp ∂P)
            ≤ (∑ j : Fin N, (w j) ^ p_exp) * M_p :=
              (Finset.sum_le_sum fun j _ ↦ hj_le j).trans_eq (Finset.sum_mul _ _ _).symm
          _ ≤ ((C_α * ((m : ℝ) + 1) ^ (-q_α)) * (C_β * ((n : ℝ) + 1) ^ (-q_β))) * M_p := by
              rw [hw_sum_eq]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hdec_α m) (hdec_β n)
                  (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
                    (div_nonneg (cesaroCoeff_nonneg (by linarith) _)
                      (cesaroCoeff_pos (by linarith) n).le) _)
                  (mul_nonneg hCα_pos.le (Real.rpow_nonneg (by positivity) _)))
                (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          _ = M_p * (C_α * ((m : ℝ) + 1) ^ (-q_α)) * (C_β * ((n : ℝ) + 1) ^ (-q_β)) := by ring
      have hsum_int_rpow : Integrable (fun ω ↦ |∑ j : Fin N, Z j ω| ^ p_exp) P :=
        Integrable.of_bound
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hp_pos.le).measurable.comp
            (Finset.measurable_sum _ fun j _ ↦ hZ_meas j)).aestronglyMeasurable
          (((N : ℝ) * t) ^ p_exp) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_rpow (abs_nonneg _)
              ((Finset.abs_sum_le_sum_abs _ _).trans
                ((Finset.sum_le_sum fun j _ ↦ hZ_bdd j ω).trans_eq (by simp [nsmul_eq_mul])))
              hp_pos.le)
      have hmarkov : P.real {ω | t < |∑ j : Fin N, Z j ω|} ≤
          C_mk * ((m : ℝ) + 1) ^ (-q_α) * ((n : ℝ) + 1) ^ (-q_β) := by
        have h1 : t ^ p_exp * P.real {ω | t < |∑ j : Fin N, Z j ω|} ≤
            ∫ ω, |∑ j : Fin N, Z j ω| ^ p_exp ∂P := by
          refine (mul_le_mul_of_nonneg_left
            (measureReal_mono (s₂ := {ω | t ^ p_exp ≤ |∑ j : Fin N, Z j ω| ^ p_exp})
              fun ω hω ↦ Real.rpow_le_rpow ht_pos.le (mem_ofPred_eq.mp hω).le hp_pos.le)
            (by positivity)).trans ?_
          exact mul_meas_ge_le_integral_of_nonneg (f := fun ω ↦ |∑ j : Fin N, Z j ω| ^ p_exp)
            (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum_int_rpow (t ^ p_exp)
        have h2 : ∫ ω, |∑ j : Fin N, Z j ω| ^ p_exp ∂P ≤
            ((2 : ℝ) ^ (2 - p_exp) * M_p * C_α * C_β) *
              ((m : ℝ) + 1) ^ (-q_α) * ((n : ℝ) + 1) ^ (-q_β) :=
          (hvbe.trans (mul_le_mul_of_nonneg_left hsum_int_le (by positivity))).trans_eq (by ring)
        rw [← le_div_iff₀' (Real.rpow_pos_of_pos ht_pos p_exp)] at h1
        exact h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans_eq
          (by dsimp [C_mk]; ring))
      have hhj := measureReal_abs_sum_gt_three_pow_mul_le_of_symm
        (fun j ↦ (hZ_meas j).aemeasurable) hZ_ind hZ_symm ht_pos.le hZ_bdd r
      rw [show (3 : ℝ) ^ r * t = ε / 2 by
        dsimp [t]; field_simp [show (3 : ℝ) ^ r ≠ 0 by positivity]]
        at hhj
      simp_rw [hZ_sum] at hhj hmarkov
      refine (hhj.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ measureReal_nonneg hmarkov _) (hjConst_pos r).le)).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (((m : ℝ) + 1) ^ (-q_α)),
        ← Real.rpow_natCast (((n : ℝ) + 1) ^ (-q_β)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      push_cast
      rw [show -q_α * (2 : ℝ) ^ r = -((2 : ℝ) ^ r * q_α) by ring,
        show -q_β * (2 : ℝ) ^ r = -((2 : ℝ) ^ r * q_β) by ring]
      ring
    have hsum_1 : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-((2 : ℝ) ^ r * q_α))) :=
      ((Real.summable_nat_rpow.mpr (by linarith : -((2 : ℝ) ^ r * q_α) < -1)).comp_injective
        (add_left_injective 1)).congr fun _ ↦ by simp
    have hsum_2 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-((2 : ℝ) ^ r * q_β))) :=
      ((Real.summable_nat_rpow.mpr (by linarith : -((2 : ℝ) ^ r * q_β) < -1)).comp_injective
        (add_left_injective 1)).congr fun _ ↦ by simp
    have hsum_2d : Summable (fun p : ℕ × ℕ ↦
        P.real {ω | ε / 2 < |cesaroMean2D α β (fun q ↦ W' q ω) p.1 p.2|}) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hprob_bd
        ((Summable.mul_of_nonneg hsum_1 hsum_2 (fun _ ↦ by positivity)
          (fun _ ↦ by positivity)).mul_left _)
    filter_upwards [hae_diff, ae_eventually_cofinite_notMem_of_summable hsum_2d] with ω hdiff hW'
    have hlim_diff := cesaroMean2D_tendsto_zero_of_eventually_zero_cofinite
      hα0 hα1_lt.le hβ0 hβ1 hdiff
    have hev_diff : ∀ᶠ p : ℕ × ℕ in atTop,
        |cesaroMean2D α β (fun q ↦ W_m q ω - W' q ω) p.1 p.2| < ε / 2 := by
      simpa [Real.dist_eq] using hlim_diff.eventually (Metric.ball_mem_nhds 0 (half_pos hε_pos))
    filter_upwards [hev_diff, hW'.filter_mono prod_nat_atTop_le_cofinite] with p hp1 hp2
    have hsplit : cesaroMean2D α β (fun q ↦ W_m q ω) p.1 p.2 =
        cesaroMean2D α β (fun q ↦ W_m q ω - W' q ω) p.1 p.2 +
          cesaroMean2D α β (fun q ↦ W' q ω) p.1 p.2 := by
      rw [← cesaroMean2D_add]
      exact congrArg (fun f ↦ cesaroMean2D α β f p.1 p.2) (funext fun _ ↦ (sub_add_cancel _ _).symm)
    rw [hsplit]
    exact (abs_add_le _ _).trans (by linarith [not_lt.mp hp2])
  filter_upwards [ae_all_iff.mpr hWm_ae, ae_all_iff.mpr hstep_eps] with ω hω_eq hω_eps
  refine (tendsto_zero_of_forall_nat_eventually_abs_le hω_eps).congr fun p ↦ ?_
  exact congrArg (fun f ↦ cesaroMean2D α β f p.1 p.2) (funext hω_eq)

/-- **Sufficiency of the two-parameter Cesàro strong law**: for `0 < α ≤ β ≤ 1` and an i.i.d.
random field `X : ℕ × ℕ → Ω → ℝ` distributed as `X₀` under `P`, if `HasStrongLawMoment2D α β P X₀`
and `∫ ω, X₀ ω ∂P = μ`, then `X` is `P`-almost surely `(C, α, β)`-summable to `μ`. -/
theorem cesaroMean2D_tendsto_ae_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} {μ : ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P) (hind : iIndepFun X P)
    (hmom : HasStrongLawMoment2D α β P X₀) (hmean : ∫ ω, X₀ ω ∂P = μ) :
    ∀ᵐ ω ∂P, IsCesaroSummable2D α β (fun q ↦ X q ω) μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  rcases hα1.eq_or_lt with rfl | hα1_lt
  · have hβ_eq : β = 1 := le_antisymm hβ1 hαβ
    subst hβ_eq
    exact (cesaroMean2D_one_one_tendsto_ae_iff hident hind μ).mpr
      ⟨by simpa using (hasStrongLawMoment2D_of_eq rfl P X₀).mp hmom, hmean⟩
  · have hβ0 : 0 < β := hα0.trans_le hαβ
    have hX₀_aem : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
    have hX₀_int : Integrable X₀ P := integrable_of_hasStrongLawMoment2D hα0 hα1_lt.le hX₀_aem hmom
    let Y : ℕ × ℕ → Ω → ℝ := fun q ω ↦ X q ω - μ
    let Y₀ : Ω → ℝ := fun ω ↦ X₀ ω - μ
    have hY_ident : ∀ q, IdentDistrib (Y q) Y₀ P P := fun q ↦
      (hident q).comp (measurable_id.sub_const μ)
    have hY_ind : iIndepFun Y P := hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ
    have hY₀_int : Integrable Y₀ P := hX₀_int.sub (integrable_const μ)
    have hY₀_mean : ∫ ω, Y₀ ω ∂P = 0 := by
      rw [integral_sub hX₀_int (integrable_const μ), integral_const, smul_eq_mul, probReal_univ,
        one_mul, hmean, sub_self]
    let W : ℕ × ℕ → Ω × Ω → ℝ := symmDiff Y
    have hae_symm := cesaroMean2D_tendsto_ae_zero_of_symm_of_lt_one hα0 hα1_lt hαβ hβ1
      (fun q ↦ identDistrib_symmDiff (i₀ := (0, 0))
        (fun r ↦ (hY_ident r).trans (hY_ident (0, 0)).symm) q)
      (iIndepFun_symmDiff (fun q ↦ (hY_ident q).aemeasurable_fst) hY_ind)
      (map_neg_symmDiff (fun q ↦ (hY_ident q).aemeasurable_fst))
      (hasStrongLawMoment2D_symmDiff hα0 (hY_ident (0, 0))
        ((hasStrongLawMoment2D_sub_const_iff hα0 hX₀_aem).mpr hmom))
    let U : ℕ × ℕ → Ω → ℝ := fun p ω ↦ cesaroMean2D α β (fun q ↦ Y q ω) p.1 p.2
    have hae_U_diff : ∀ᵐ p ∂(P.prod P), Tendsto (fun i : ℕ × ℕ ↦ U i p.1 - U i p.2)
        atTop (𝓝 0) := by
      filter_upwards [hae_symm] with ⟨ω₁, ω₂⟩ hω
      refine hω.congr fun i ↦ ?_
      simp only [U, symmDiff_apply]
      exact cesaroMean2D_sub α β (fun q ↦ Y q ω₁) (fun q ↦ Y q ω₂) i.1 i.2
    have hprob_real := cesaroMean2D_tendsto_prob_zero_of_integral_eq_zero
      hα0 hα1_lt.le hβ0 hβ1 hY₀_int hY₀_mean hY_ident hY_ind
    have hprob_enn : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i : ℕ × ℕ ↦ P {ω | ε < |U i ω|}) atTop (𝓝 0) := fun ε hε ↦ by
      have hcont := (ENNReal.continuous_ofReal.tendsto 0).comp (hprob_real ε hε)
      rw [ENNReal.ofReal_zero] at hcont
      exact hcont.congr fun _ ↦ ofReal_measureReal
    filter_upwards [ae_tendsto_zero_of_ae_tendsto_symm_of_tendsto_prob hae_U_diff hprob_enn]
      with ω hω
    rw [isCesaroSummable2D_iff]
    have hadd := hω.add_const μ
    rw [zero_add] at hadd
    refine hadd.congr fun p ↦ ?_
    dsimp [U, Y]; rw [cesaroMean2D_sub_const (by linarith) (by linarith), sub_add_cancel]

end Sufficiency

/-! ### 2. Necessity, Full Characterization, and Term Vanishing -/

section NecessityAndCharacterization

/-- **Necessity of `HasStrongLawMoment2D`** under almost-sure `(C, α, β)`-summability to a possibly
random limit: if `0 < α ≤ β ≤ 1`, `{X q}` is i.i.d. distributed as `X₀`, and `P`-almost surely
`cesaroMean2D α β (fun q ↦ X q ω)` converges along `atTop`, then `HasStrongLawMoment2D α β P X₀`
holds. -/
theorem hasStrongLawMoment2D_of_ae_exists_cesaroMean2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P) (hind : iIndepFun X P)
    (hconv : ∀ᵐ ω ∂P, ∃ μ : ℝ, IsCesaroSummable2D α β (fun q ↦ X q ω) μ) :
    HasStrongLawMoment2D α β P X₀ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hα1 : α ≤ 1 := hαβ.trans hβ1
  have hβ0 : 0 < β := hα0.trans_le hαβ
  let X' : ℕ × ℕ → Ω → ℝ := fun q ↦ (hident q).aemeasurable_fst.mk (X q)
  have hX'_meas : ∀ q, Measurable (X' q) := fun q ↦ (hident q).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ q, X' q =ᵐ[P] X q := fun q ↦ (hident q).aemeasurable_fst.ae_eq_mk.symm
  have hind' : iIndepFun X' P := hind.congr fun q ↦ (hident q).aemeasurable_fst.ae_eq_mk
  have hident' : ∀ q, IdentDistrib (X' q) X₀ P P := fun q ↦
    (IdentDistrib.of_ae_eq (hX'_meas q).aemeasurable (hX'_ae q)).trans (hident q)
  have hconv' : ∀ᵐ ω ∂P, ∃ μ : ℝ, IsCesaroSummable2D α β (fun q ↦ X' q ω) μ := by
    filter_upwards [ae_all_iff.mpr hX'_ae, hconv] with ω hω ⟨μ, hμ⟩
    exact ⟨μ, by rwa [show (fun q ↦ X' q ω) = fun q ↦ X q ω from funext hω]⟩
  let P' : Measure (Ω × Ω) := P.prod P
  let W : ℕ × ℕ → Ω × Ω → ℝ := symmDiff X'
  have hW_meas : ∀ q, Measurable (W q) := fun q ↦ by
    rw [show W q = fun p : Ω × Ω ↦ X' q p.1 - X' q p.2 from funext (symmDiff_apply X' q)]
    exact ((hX'_meas q).comp measurable_fst).sub ((hX'_meas q).comp measurable_snd)
  have hW_ind : iIndepFun W P' := iIndepFun_symmDiff (fun q ↦ (hX'_meas q).aemeasurable) hind'
  have hW_ident : ∀ q, IdentDistrib (W q) (W (0, 0)) P' P' := fun q ↦
    identDistrib_symmDiff (i₀ := (0, 0)) (fun r ↦ (hident' r).trans (hident' (0, 0)).symm) q
  have hW_symm : ∀ q, P'.map (W q) = P'.map (-W q) :=
    map_neg_symmDiff (fun q ↦ (hX'_meas q).aemeasurable)
  let E_seq : ℕ → Set (Ω × Ω) := fun M ↦
    {p | ∀ m ≥ M, ∀ n ≥ M, |cesaroMean2D α β (fun q ↦ W q p) m n| ≤ (M : ℝ)}
  have hE_meas : ∀ M, MeasurableSet (E_seq M) := fun M ↦ by
    have hset : E_seq M = ⋂ m : ℕ, ⋂ _ : M ≤ m, ⋂ n : ℕ, ⋂ _ : M ≤ n,
        {p : Ω × Ω | |cesaroMean2D α β (fun q ↦ W q p) m n| ≤ (M : ℝ)} := by ext p; simp [E_seq]
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (continuous_abs.measurable.comp (measurable_cesaroMean2D α β hW_meas m n))
          measurable_const
  have hE_mono : Monotone E_seq := fun M₁ M₂ hM p hp m hm n hn ↦
    (hp m (hM.trans hm) n (hM.trans hn)).trans (Nat.cast_le.mpr hM)
  have hae_union : ∀ᵐ p ∂P', p ∈ ⋃ M : ℕ, E_seq M := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hconv',
      Measure.quasiMeasurePreserving_snd.ae hconv'] with p ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩
    have hdiff : Tendsto (fun r : ℕ × ℕ ↦ cesaroMean2D α β (fun q ↦ W q p) r.1 r.2)
        atTop (𝓝 (μ₁ - μ₂)) := by
      refine (((isCesaroSummable2D_iff ..).mp h₁).sub
        ((isCesaroSummable2D_iff ..).mp h₂)).congr fun r ↦ ?_
      simp only [W, symmDiff_apply]
      exact (cesaroMean2D_sub α β (fun q ↦ X' q p.1) (fun q ↦ X' q p.2) r.1 r.2).symm
    obtain ⟨⟨m₁, n₁⟩, hmn⟩ := eventually_atTop.mp
      (hdiff.eventually (Metric.ball_mem_nhds (μ₁ - μ₂) zero_lt_one))
    let M : ℕ := max (max m₁ n₁) ⌈|μ₁ - μ₂| + 1⌉₊
    refine mem_iUnion.mpr ⟨M, fun m hm n hn ↦ ?_⟩
    have hlt := hmn (m, n) ⟨((le_max_left m₁ n₁).trans (le_max_left _ _)).trans hm,
      ((le_max_right m₁ n₁).trans (le_max_left _ _)).trans hn⟩
    rw [Real.dist_eq] at hlt
    have htri : |cesaroMean2D α β (fun q ↦ W q p) m n| ≤ |μ₁ - μ₂| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (cesaroMean2D α β (fun q ↦ W q p) m n) (μ₁ - μ₂)]
    exact htri.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))
  have hunion_eq : P' (⋃ M : ℕ, E_seq M) = 1 :=
    (prob_compl_eq_zero_iff (MeasurableSet.iUnion hE_meas)).mp (ae_iff.mp hae_union)
  have hlim_real : Tendsto (fun M ↦ P'.real (E_seq M)) atTop (𝓝 1) := by
    have hlim_enn : Tendsto (P' ∘ E_seq) atTop (𝓝 1) := by
      simpa only [hunion_eq] using tendsto_measure_iUnion_atTop (μ := P') hE_mono
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim_enn
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hlim_real.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  let M₀ : ℕ := max M₁ 1
  have hM₀_ge1 : 1 ≤ M₀ := le_max_right M₁ 1
  have hPM₀ : (3 / 4 : ℝ) < P'.real (E_seq M₀) := hM₁ M₀ (le_max_left M₁ 1)
  let S : Set (ℕ × ℕ → ℝ) :=
    {y | ∀ m ≥ M₀, ∀ n ≥ M₀, |cesaroMean2D α β y m n| ≤ (M₀ : ℝ)}
  have hS_meas : MeasurableSet S := by
    have hset : S = ⋂ m : ℕ, ⋂ _ : M₀ ≤ m, ⋂ n : ℕ, ⋂ _ : M₀ ≤ n,
        {y : ℕ × ℕ → ℝ | |cesaroMean2D α β y m n| ≤ (M₀ : ℝ)} := by ext y; simp [S]
    rw [hset]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le (continuous_abs.measurable.comp
          (measurable_cesaroMean2D α β (X := fun q (y : ℕ × ℕ → ℝ) ↦ y q)
            (fun q ↦ measurable_pi_apply q) m n)) measurable_const
  let W_hat : ℕ × ℕ → Ω × Ω → ℝ := fun q p ↦
    if M₀ ≤ q.1 ∧ M₀ ≤ q.2 then -W q p else W q p
  have hWhat_meas : ∀ q, Measurable (W_hat q) := fun q ↦ by
    dsimp [W_hat]; split_ifs <;> [exact (hW_meas q).neg; exact hW_meas q]
  have hWhat_ind : iIndepFun W_hat P' :=
    hW_ind.comp (fun q x ↦ if M₀ ≤ q.1 ∧ M₀ ≤ q.2 then -x else x) fun _ ↦ by
      split_ifs <;> [exact measurable_neg; exact measurable_id]
  have hWhat_map : ∀ q, P'.map (W_hat q) = P'.map (W q) := fun q ↦ by
    dsimp [W_hat]
    by_cases hq : M₀ ≤ q.1 ∧ M₀ ≤ q.2
    · simp only [hq, and_self, ↓reduceIte]; exact (hW_symm q).symm
    · simp [hq]
  let vecW : Ω × Ω → (ℕ × ℕ → ℝ) := fun p q ↦ W q p
  let vecWhat : Ω × Ω → (ℕ × ℕ → ℝ) := fun p q ↦ W_hat q p
  have hvec_law : P'.map vecWhat = P'.map vecW := by
    rw [hWhat_ind.map_fun_eq_infinitePi_map hWhat_meas, hW_ind.map_fun_eq_infinitePi_map hW_meas]
    simp_rw [hWhat_map]
  let E_hat : Set (Ω × Ω) := vecWhat ⁻¹' S
  have hPE_hat : P'.real E_hat = P'.real (E_seq M₀) := by
    change P'.real (vecWhat ⁻¹' S) = P'.real (vecW ⁻¹' S)
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_pi_iff.mpr hWhat_meas) hS_meas,
      ← Measure.map_apply (measurable_pi_iff.mpr hW_meas) hS_meas, hvec_law]
  have hinter_ne_zero : P' (E_seq M₀ ∩ E_hat) ≠ 0 := by
    intro h0
    have hadd := congrArg ENNReal.toReal
      (@measure_union_add_inter' (Ω × Ω) _ P' (E_seq M₀) (hE_meas M₀) E_hat)
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hadd
    simp only [← measureReal_def, h0] at hadd
    rw [ENNReal.toReal_zero, add_zero, hPE_hat] at hadd
    linarith [measureReal_le_one (μ := P') (s := E_seq M₀ ∪ E_hat)]
  have hinv_bd : ∀ p ∈ E_seq M₀ ∩ E_hat, ∀ m ≥ M₀, ∀ n ≥ M₀,
      |W (m, n) p| ≤ 4 * (M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n := by
    rintro p ⟨hpW, hpWhat⟩ m hm n hn
    let u : ℕ × ℕ → ℝ := fun q ↦ (1 / 2 : ℝ) * (W q p - W_hat q p)
    have hu_eq : ∀ q : ℕ × ℕ, u q = if M₀ ≤ q.1 ∧ M₀ ≤ q.2 then W q p else 0 := fun q ↦ by
      dsimp [u, W_hat]; by_cases hq : M₀ ≤ q.1 ∧ M₀ ≤ q.2 <;> simp [hq]; ring
    have hu_mean_le : ∀ m' n' : ℕ, |cesaroMean2D α β u m' n'| ≤ (M₀ : ℝ) := fun m' n' ↦ by
      by_cases hmn' : M₀ ≤ m' ∧ M₀ ≤ n'
      · have hlin : cesaroMean2D α β u m' n' =
            (1 / 2 : ℝ) * (cesaroMean2D α β (fun q ↦ W q p) m' n' -
              cesaroMean2D α β (fun q ↦ W_hat q p) m' n') := by
          dsimp [u]; rw [cesaroMean2D_smul, cesaroMean2D_sub]
        rw [hlin, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [hpW m' hmn'.1 n' hmn'.2, hpWhat m' hmn'.1 n' hmn'.2,
          abs_sub (cesaroMean2D α β (fun q ↦ W q p) m' n')
            (cesaroMean2D α β (fun q ↦ W_hat q p) m' n')]
      · have hzero : cesaroMean2D α β u m' n' = 0 := by
          rw [cesaroMean2D_def, div_eq_zero_iff]; left
          refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l hl ↦ ?_
          have hnot : ¬ (M₀ ≤ k ∧ M₀ ≤ l) := fun ⟨h1, h2⟩ ↦ hmn'
            ⟨h1.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
              h2.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))⟩
          rw [hu_eq (k, l), ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, mul_zero]
        rw [hzero, abs_zero]; exact Nat.cast_nonneg M₀
    have hu_sum_le : ∀ m' n' : ℕ,
        |∑ k ∈ Finset.range (m' + 1), ∑ l ∈ Finset.range (n' + 1),
          cesaroCoeff (α - 1) (m' - k) * cesaroCoeff (β - 1) (n' - l) * u (k, l)| ≤
          (M₀ : ℝ) * cesaroCoeff α m' * cesaroCoeff β n' := fun m' n' ↦ by
      have hden_pos : 0 < cesaroCoeff α m' * cesaroCoeff β n' :=
        mul_pos (cesaroCoeff_pos (by linarith) m') (cesaroCoeff_pos (by linarith) n')
      have hm_le := hu_mean_le m' n'
      rw [cesaroMean2D_def, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos] at hm_le
      linarith
    have humn : u (m, n) = W (m, n) p := by
      rw [hu_eq (m, n), ite_eq_left_iff.mpr fun h ↦ (h ⟨hm, hn⟩).elim]
    rw [← humn, ← cesaro_inversion_2D α β u m n]
    have hsum1 : (∑ i ∈ Finset.range (m + 1), |cesaroCoeff (-α - 1) i|) ≤ 2 :=
      ((summable_abs_cesaroCoeff_neg_sub_one hα0 hα1).sum_le_tsum _
        fun _ _ ↦ abs_nonneg _).trans_eq (tsum_abs_cesaroCoeff_neg_sub_one_eq_two hα0 hα1)
    have hsum2 : (∑ j ∈ Finset.range (n + 1), |cesaroCoeff (-β - 1) j|) ≤ 2 :=
      ((summable_abs_cesaroCoeff_neg_sub_one hβ0 hβ1).sum_le_tsum _
        fun _ _ ↦ abs_nonneg _).trans_eq (tsum_abs_cesaroCoeff_neg_sub_one_eq_two hβ0 hβ1)
    have hpull : ∀ i, (∑ j ∈ Finset.range (n + 1),
        |cesaroCoeff (-α - 1) i| * |cesaroCoeff (-β - 1) j| *
          ((M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n)) =
        |cesaroCoeff (-α - 1) i| *
          ((∑ j ∈ Finset.range (n + 1), |cesaroCoeff (-β - 1) j|) *
            ((M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n)) := fun _ ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    calc |∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
          cesaroCoeff (-α - 1) i * cesaroCoeff (-β - 1) j *
            ∑ k ∈ Finset.range (m - i + 1), ∑ l ∈ Finset.range (n - j + 1),
              cesaroCoeff (α - 1) (m - i - k) * cesaroCoeff (β - 1) (n - j - l) * u (k, l)|
        ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
            |cesaroCoeff (-α - 1) i| * |cesaroCoeff (-β - 1) j| *
              ((M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ((hu_sum_le (m - i) (n - j)).trans ?_)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          exact mul_le_mul (mul_le_mul_of_nonneg_left
            (cesaroCoeff_monotone hα0.le (Nat.sub_le m i)) (Nat.cast_nonneg M₀))
            (cesaroCoeff_monotone hβ0.le (Nat.sub_le n j))
            (cesaroCoeff_nonneg (by linarith) _)
            (mul_nonneg (Nat.cast_nonneg M₀) (cesaroCoeff_nonneg (by linarith) m))
      _ = ((M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n) *
            ((∑ i ∈ Finset.range (m + 1), |cesaroCoeff (-α - 1) i|) *
              ∑ j ∈ Finset.range (n + 1), |cesaroCoeff (-β - 1) j|) := by
          simp_rw [hpull, ← Finset.sum_mul]; ring
      _ ≤ ((M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n) * (2 * 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsum1 hsum2 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_two)
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg M₀) (cesaroCoeff_nonneg (by linarith) m))
              (cesaroCoeff_nonneg (by linarith) n))
      _ = 4 * (M₀ : ℝ) * cesaroCoeff α m * cesaroCoeff β n := by ring
  obtain ⟨_, c₂_α, hc₁_α, hc₁₂_α, hb_α⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  obtain ⟨_, c₂_β, hc₁_β, hc₁₂_β, hb_β⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < β)
  have hc₂α_pos : 0 < c₂_α := hc₁_α.trans_le hc₁₂_α
  have hc₂β_pos : 0 < c₂_β := hc₁_β.trans_le hc₁₂_β
  let C₁ : ℝ := 4 * (M₀ : ℝ) * c₂_α * c₂_β
  have hC₁_pos : 0 < C₁ := by have : (0 : ℝ) < M₀ := Nat.cast_pos.mpr hM₀_ge1; positivity
  let shift : ℕ × ℕ → ℕ × ℕ := fun q ↦ (q.1 + M₀, q.2 + M₀)
  have hshift_inj : Function.Injective shift := fun _ _ h ↦
    Prod.ext (Nat.add_right_cancel (congrArg Prod.fst h))
      (Nat.add_right_cancel (congrArg Prod.snd h))
  let A : ℕ × ℕ → Set (Ω × Ω) := fun q ↦
    {p | C₁ * ((q.1 + M₀ : ℕ) : ℝ) ^ α * ((q.2 + M₀ : ℕ) : ℝ) ^ β < |W (shift q) p|}
  have hA_meas : ∀ q, MeasurableSet (A q) := fun q ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hW_meas (shift q)))
  have hA_ind : iIndepSet A P' := by
    rw [iIndepSet_iff_meas_biInter hA_meas]
    exact fun u ↦ (hW_ind.precomp hshift_inj).meas_biInter fun q _ ↦
      ⟨{x : ℝ | C₁ * ((q.1 + M₀ : ℕ) : ℝ) ^ α * ((q.2 + M₀ : ℕ) : ℝ) ^ β < |x|},
        measurableSet_lt measurable_const continuous_abs.measurable, rfl⟩
  have hA_sum : Summable (fun q : ℕ × ℕ ↦ P'.real (A q)) := by
    by_contra hnot
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ℕ × ℕ)
    have hunion1 : P' (⋃ n : ℕ, A (e n)) = 1 :=
      (hA_ind.precomp e.injective).measure_iUnion_eq_one_of_not_summable
        (fun n ↦ hA_meas (e n)) ((e.summable_iff (f := fun q ↦ P'.real (A q))).not.mpr hnot)
    have hcompl0 : P' (⋃ n : ℕ, A (e n))ᶜ = 0 :=
      (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun n ↦ hA_meas (e n))).mpr hunion1
    refine hinter_ne_zero (measure_mono_null (fun p hp ↦ ?_) hcompl0)
    simp only [mem_compl_iff, mem_iUnion, not_exists]; intro n
    let q := e n
    change ¬ C₁ * ((q.1 + M₀ : ℕ) : ℝ) ^ α * ((q.2 + M₀ : ℕ) : ℝ) ^ β < |W (shift q) p|
    rw [not_lt]
    have h1 := hinv_bd p hp (q.1 + M₀) (Nat.le_add_left M₀ q.1) (q.2 + M₀) (Nat.le_add_left M₀ q.2)
    have h2 := (hb_α (q.1 + M₀) (hM₀_ge1.trans (Nat.le_add_left M₀ q.1))).2
    have h3 := (hb_β (q.2 + M₀) (hM₀_ge1.trans (Nat.le_add_left M₀ q.2))).2
    exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3
      (cesaroCoeff_nonneg (by linarith) _) (by positivity)).trans_eq (by dsimp [C₁]; ring))
  let C₂ : ℝ := C₁ * ((M₀ : ℝ) + 1) ^ α * ((M₀ : ℝ) + 1) ^ β
  have hC₂_pos : 0 < C₂ := by positivity
  have hW0_sum : Summable (fun q : ℕ × ℕ ↦
      P'.real {p | C₂ * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |W (0, 0) p|}) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun q ↦ ?_) hA_sum
    have hid_eq : P'.real (A q) =
        P'.real {p | C₁ * ((q.1 + M₀ : ℕ) : ℝ) ^ α * ((q.2 + M₀ : ℕ) : ℝ) ^ β < |W (0, 0) p|} := by
      simpa [A, measureReal_def] using
        congrArg ENNReal.toReal <| (hW_ident (shift q)).measure_mem_eq
        (measurableSet_lt measurable_const continuous_abs.measurable)
    rw [hid_eq]
    refine measureReal_mono fun p hp ↦ lt_of_le_of_lt ?_ (mem_ofPred_eq.mp hp)
    have hq1 : ((q.1 + M₀ : ℕ) : ℝ) ^ α ≤ ((M₀ : ℝ) + 1) ^ α * ((q.1 : ℝ) + 1) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hα0.le
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q.1, Nat.cast_nonneg (α := ℝ) M₀]
    have hq2 : ((q.2 + M₀ : ℕ) : ℝ) ^ β ≤ ((M₀ : ℝ) + 1) ^ β * ((q.2 : ℝ) + 1) ^ β := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hβ0.le
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) q.2, Nat.cast_nonneg (α := ℝ) M₀]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hq1 hC₁_pos.le) hq2
      (by positivity) (by positivity)).trans_eq (by dsimp [C₂]; ring)
  exact hasStrongLawMoment2D_of_symmDiff hα0 (hident' (0, 0))
    ((summable_tail_rpow_2D_iff_hasStrongLawMoment2D hα0 hαβ hC₂_pos
      (hW_meas (0, 0)).aemeasurable).mp hW0_sum)

/-- Specialization of `hasStrongLawMoment2D_of_ae_exists_cesaroMean2D` when the almost-sure Cesàro
limit `μ` is nonrandom. -/
theorem hasStrongLawMoment2D_of_exists_cesaroMean2D_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P) (hind : iIndepFun X P)
    (hconv : ∃ μ : ℝ, ∀ᵐ ω ∂P, IsCesaroSummable2D α β (fun q ↦ X q ω) μ) :
    HasStrongLawMoment2D α β P X₀ :=
  let ⟨μ, hμ⟩ := hconv
  hasStrongLawMoment2D_of_ae_exists_cesaroMean2D hα0 hαβ hβ1 hident hind (hμ.mono fun _ h ↦ ⟨μ, h⟩)

/-- **Necessity of both moment and mean conditions**: if `0 < α ≤ β ≤ 1`, `{X q}` is i.i.d.
distributed as `X₀`, and `X` is `P`-almost surely `(C, α, β)`-summable to `μ`, then
`HasStrongLawMoment2D α β P X₀` holds and `∫ ω, X₀ ω ∂P = μ`. -/
theorem hasStrongLawMoment2D_and_integral_of_cesaroMean2D_tendsto_ae {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} {μ : ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P) (hind : iIndepFun X P)
    (hconv : ∀ᵐ ω ∂P, IsCesaroSummable2D α β (fun q ↦ X q ω) μ) :
    HasStrongLawMoment2D α β P X₀ ∧ ∫ ω, X₀ ω ∂P = μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hmom := hasStrongLawMoment2D_of_exists_cesaroMean2D_tendsto_ae hα0 hαβ hβ1 hident hind
    ⟨μ, hconv⟩
  have hae_int := cesaroMean2D_tendsto_ae_of_moment hα0 hαβ hβ1 hident hind hmom
    (μ := ∫ ω', X₀ ω' ∂P) rfl
  obtain ⟨_, h₁, h₂⟩ := (hae_int.and hconv).exists
  exact ⟨hmom, tendsto_nhds_unique ((isCesaroSummable2D_iff ..).mp h₁)
    ((isCesaroSummable2D_iff ..).mp h₂)⟩

/-- **Two-parameter Cesàro strong law of large numbers (fixed limit `μ`)**: for `0 < α ≤ β ≤ 1`
and an i.i.d. random field `X : ℕ × ℕ → Ω → ℝ` distributed as `X₀`, `X` is `P`-almost surely
`(C, α, β)`-summable to `μ` if and only if `HasStrongLawMoment2D α β P X₀` and
`∫ ω, X₀ ω ∂P = μ`. -/
theorem cesaroMean2D_tendsto_ae_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hind : iIndepFun X P) (μ : ℝ) :
    (∀ᵐ ω ∂P, IsCesaroSummable2D α β (fun q ↦ X q ω) μ) ↔
      HasStrongLawMoment2D α β P X₀ ∧ ∫ ω, X₀ ω ∂P = μ :=
  ⟨hasStrongLawMoment2D_and_integral_of_cesaroMean2D_tendsto_ae hα0 hαβ hβ1 hident hind,
    fun ⟨hmom, hmean⟩ ↦ cesaroMean2D_tendsto_ae_of_moment hα0 hαβ hβ1 hident hind hmom hmean⟩

/-- **Two-parameter Cesàro strong law of large numbers (almost-sure summability form)**: for
`0 < α ≤ β ≤ 1` and an i.i.d. random field `X : ℕ × ℕ → Ω → ℝ` distributed as `X₀`, `X` is
`P`-almost surely `(C, α, β)`-summable if and only if `HasStrongLawMoment2D α β P X₀` holds. -/
theorem ae_exists_cesaroMean2D_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β ≤ 1)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hind : iIndepFun X P) :
    (∀ᵐ ω ∂P, ∃ μ : ℝ, IsCesaroSummable2D α β (fun q ↦ X q ω) μ) ↔
      HasStrongLawMoment2D α β P X₀ :=
  ⟨hasStrongLawMoment2D_of_ae_exists_cesaroMean2D hα0 hαβ hβ1 hident hind, fun hmom ↦
    (cesaroMean2D_tendsto_ae_of_moment hα0 hαβ hβ1 hident hind hmom
      (μ := ∫ ω', X₀ ω' ∂P) rfl).mono fun _ h ↦ ⟨∫ ω', X₀ ω' ∂P, h⟩⟩

/-- Under `HasStrongLawMoment2D α β P X₀` (`0 < α ≤ β`), the normalized entries
`X q ω / (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β)` converge to `0` `P`-almost surely along
both `Filter.cofinite` and `atTop`. -/
theorem tendsto_ae_div_rpow_2D_zero_of_hasStrongLawMoment2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ} (hα0 : 0 < α) (hαβ : α ≤ β)
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ} (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hmom : HasStrongLawMoment2D α β P X₀) :
    (∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦
      X q ω / (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β)) Filter.cofinite (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦
      X q ω / (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β)) atTop (𝓝 0)) := by
  have hX₀_aem : AEMeasurable X₀ P := (hident (0, 0)).aemeasurable_snd
  have hstep : ∀ m₀ : ℕ, ∀ᵐ ω ∂P, ∀ᶠ q : ℕ × ℕ in Filter.cofinite,
      |X q ω / (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β)| ≤ 1 / ((m₀ : ℝ) + 1) := fun m₀ ↦ by
    let ε : ℝ := 1 / ((m₀ : ℝ) + 1)
    have hsum0 := (summable_tail_rpow_2D_iff_hasStrongLawMoment2D hα0 hαβ
      (by positivity : 0 < ε) hX₀_aem).mpr hmom
    have hcongr : ∀ q : ℕ × ℕ,
        P.real {ω | ε * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X₀ ω|} =
          P.real {ω | ε * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X q ω|} := fun q ↦ by
      simpa [measureReal_def] using congrArg ENNReal.toReal <| (hident q).symm.measure_mem_eq
        (measurableSet_lt measurable_const continuous_abs.measurable)
    have hsum : Summable (fun q : ℕ × ℕ ↦
        P.real {ω | ε * ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β < |X q ω|}) :=
      hsum0.congr hcongr
    filter_upwards [ae_eventually_cofinite_notMem_of_summable hsum] with ω hω
    filter_upwards [hω] with q hq
    have hden : 0 < ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β := by positivity
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]; linarith [not_lt.mp hq]
  have hcof : ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦
      X q ω / (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β)) Filter.cofinite (𝓝 0) :=
    (ae_all_iff.mpr hstep).mono fun _ ↦ tendsto_zero_of_forall_nat_eventually_abs_le
  exact ⟨hcof, hcof.mono fun _ h ↦ h.mono_left prod_nat_atTop_le_cofinite⟩

/-- Under `HasStrongLawMoment2D α β P X₀` (`0 < α ≤ β`), the Cesàro-normalized entries
`X q ω / (cesaroCoeff α q.1 * cesaroCoeff β q.2)` converge to `0` `P`-almost surely along both
`Filter.cofinite` and `atTop`. -/
theorem tendsto_ae_div_cesaroCoeff_2D_zero_of_hasStrongLawMoment2D {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ}
    (hα0 : 0 < α) (hαβ : α ≤ β) {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P)
    (hmom : HasStrongLawMoment2D α β P X₀) :
    (∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦
      X q ω / (cesaroCoeff α q.1 * cesaroCoeff β q.2)) Filter.cofinite (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦
      X q ω / (cesaroCoeff α q.1 * cesaroCoeff β q.2)) atTop (𝓝 0)) := by
  have hβ0 : 0 < β := hα0.trans_le hαβ
  have hlb_1D : ∀ γ : ℝ, 0 < γ → ∃ c > 0, ∀ m : ℕ, c * ((m : ℝ) + 1) ^ γ ≤ cesaroCoeff γ m := by
    intro γ hγ
    obtain ⟨c₁, _, hc₁, _, hb⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < γ)
    refine ⟨min 1 (c₁ / (2 : ℝ) ^ γ), lt_min zero_lt_one (by positivity), fun m ↦ ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [min_le_left 1 (c₁ / (2 : ℝ) ^ γ)]
    · have h2m : ((m : ℝ) + 1) ^ γ ≤ (2 : ℝ) ^ γ * (m : ℝ) ^ γ := by
        rw [← Real.mul_rpow two_pos.le (Nat.cast_nonneg m)]
        exact Real.rpow_le_rpow (by positivity)
          (by linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]) hγ.le
      exact (mul_le_mul (min_le_right _ _) h2m (by positivity) (by positivity)).trans
        ((by field_simp [(Real.rpow_pos_of_pos two_pos γ).ne'] : _ = c₁ * (m : ℝ) ^ γ).le.trans
          (hb m hm).1)
  obtain ⟨c_α, hcα_pos, hlb_α⟩ := hlb_1D α hα0
  obtain ⟨c_β, hcβ_pos, hlb_β⟩ := hlb_1D β hβ0
  obtain ⟨hcof, _⟩ := tendsto_ae_div_rpow_2D_zero_of_hasStrongLawMoment2D hα0 hαβ hident hmom
  have hcof_ces : ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦
      X q ω / (cesaroCoeff α q.1 * cesaroCoeff β q.2)) Filter.cofinite (𝓝 0) := by
    filter_upwards [hcof] with ω hω
    have hmul : Tendsto (fun q : ℕ × ℕ ↦
        (1 / (c_α * c_β)) * |X q ω / (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β)|)
        Filter.cofinite (𝓝 0) := by
      have h := hω.abs.const_mul (1 / (c_α * c_β))
      rwa [abs_zero, mul_zero] at h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simp only [Real.norm_eq_abs]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
        (fun _ ↦ abs_nonneg _) fun q ↦ ?_
      have hden1 : 0 < ((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β := by positivity
      have hden2 : (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β) * (c_α * c_β) ≤
          cesaroCoeff α q.1 * cesaroCoeff β q.2 :=
        (by ring : (((q.1 : ℝ) + 1) ^ α * ((q.2 : ℝ) + 1) ^ β) * (c_α * c_β) =
          (c_α * ((q.1 : ℝ) + 1) ^ α) * (c_β * ((q.2 : ℝ) + 1) ^ β)).le.trans
          (mul_le_mul (hlb_α q.1) (hlb_β q.2) (by positivity)
            (cesaroCoeff_nonneg (by linarith) q.1))
      rw [abs_div, abs_div, abs_of_pos (mul_pos (cesaroCoeff_pos (by linarith) q.1)
        (cesaroCoeff_pos (by linarith) q.2)), abs_of_pos hden1, one_div_mul_eq_div, div_div]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden2
  exact ⟨hcof_ces, hcof_ces.mono fun _ h ↦ h.mono_left prod_nat_atTop_le_cofinite⟩

end NecessityAndCharacterization

end Papers.arxiv_0904_0538
