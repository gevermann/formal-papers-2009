module

public import Papers.arxiv_0904_0538.BoxMaximal
public import Papers.arxiv_0904_0538.CesaroMeans
public import Papers.arxiv_0904_0538.MultiIndexMoments

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Multi-Index Kolmogorov–Marcinkiewicz–Zygmund Strong Law of Large Numbers

Sufficiency and necessity of the $L^r (\log^+)^{d-1}$ moment and mean-zero conditions for the
Smythe (1973) / Gut (1978) multi-index Kolmogorov–Marcinkiewicz–Zygmund strong law on `Fin d → ℕ+`
(`0 < r < 2`, `1 ≤ d`), the general-mean `r = 1` Kolmogorov form, and the `d = 2, r = 1`
`(C, 1, 1)` Cesàro strong law bridge (`arXiv:0904.0538v1`, Section 1), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-0904.0538».multiIndex_slln_ae_of_integrable`,
  `Papers.«arxiv-0904.0538».integrable_rpow_mul_log_of_multiIndex_slln_ae`,
  `Papers.«arxiv-0904.0538».integral_eq_zero_of_multiIndex_slln_ae`,
  `Papers.«arxiv-0904.0538».multiIndex_slln_ae_iff`,
  `Papers.«arxiv-0904.0538».multiIndex_slln_ae_const_mean_iff`.
* `Papers.«arxiv-0904.0538».cesaroMean2D_one_one_tendsto_ae_iff`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538v1`, Section 1):
* Theorem 1.3 (`\label{thmzwei}`, lines 343–356, indexed over the positive orthant $\mathbb{Z}_+^d$
  as `Fin d → ℕ+` with $1 \le d$, matching lines 329 and 370):
  `multiIndex_slln_ae_of_integrable`, `integrable_rpow_mul_log_of_multiIndex_slln_ae`,
  `integral_eq_zero_of_multiIndex_slln_ae`, `multiIndex_slln_ae_iff`,
  `multiIndex_slln_ae_const_mean_iff`.
* Equation `(1.4)` (`\label{ces2}`, lines 369–372): `cesaroMean2D_one_one_tendsto_ae_iff`.

## Formalization notes

* **Index-set sign and logarithmic exponent parenthesization in Theorem 1.3 (`\label{thmzwei}`,
  `main.tex` lines 344, 346, and 350)**:
  1. Lines 344 and 346 print $\mathbf{k} \in \mathbb{Z}^d$ and $\mathbf{n} \in \mathbb{Z}^d$
     instead of the positive orthant $\mathbb{Z}_+^d$ (cf. line 329 and Smythe 1973), under which
     the downward orthant $\{\mathbf{k} \in \mathbb{Z}^d : \mathbf{k} \le \mathbf{n}\}$ in
     $S_{\mathbf{n}} = \sum_{\mathbf{k} \le \mathbf{n}} X_{\mathbf{k}}$ is infinite.
  2. Lines 346 and 350 print `(\log^+|X|^{d-1})` instead of `(\log^+|X|)^{d-1}` (parenthesis
     placement typo).
  We formalize the positive-orthant rectangular partial sums on `Fin d → ℕ+` with the outer power
  `(cesaroLogPlus |X₀ ω|) ^ (d - 1)` for all `1 ≤ d` and `0 < r < 2` (see
  `ErrataCounterexamples.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Sufficiency of the Moment and Mean-Zero Conditions (`\label{thmzwei}`) -/

section Sufficiency

private lemma finset_prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma summable_pi_geom (d : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : Fin d → ℕ ↦ ∏ i : Fin d, q ^ (m i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e : ℕ × (Fin d → ℕ) ≃ (Fin (d + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun ⟨_, _⟩ ↦ by dsimp; rw [Fin.cons_zero, Fin.tail_cons]
        right_inv := Fin.cons_self_tail }
    rw [← e.summable_iff]
    refine (Summable.mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1) ih
      (fun _ ↦ pow_nonneg hq0 _) fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _).congr
      fun ⟨a, m'⟩ ↦ by simp [e, Fin.prod_univ_succ]

private lemma measurable_finset_sup' {α Ω : Type*} [MeasurableSpace Ω] (s : Finset α)
    (hs : s.Nonempty) (f : α → Ω → ℝ) (hf : ∀ a ∈ s, Measurable (f a)) :
    Measurable (fun ω ↦ s.sup' hs fun a ↦ f a ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hf a (Finset.mem_insert_self a ∅)
    · have heq : (fun ω ↦ (insert a s).sup' hs fun b ↦ f b ω) =
          fun ω ↦ max (f a ω) (s.sup' hs_ne fun b ↦ f b ω) := by
        ext ω; exact Finset.sup'_insert hs_ne _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).max
        (ih hs_ne fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma tendsto_boxPartialSum_centered_trunc_ae_zero {d : ℕ} {r : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : (Fin d → ℕ+) → Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r) (hZ_meas : ∀ k, Measurable (Z k))
    (hind_Z : iIndepFun Z P) (hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0)
    (hZ_Lp : ∀ k, MemLp (Z k) 2 P)
    (hZ_sum : Summable (fun k ↦ (∫ ω, (Z k ω) ^ 2 ∂P) / (prodPosInt d k : ℝ) ^ (2 / r))) :
    ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
      boxPartialSum Z n ω / (prodPosInt d n : ℝ) ^ (1 / r)) atTop (𝓝 0) := by
  classical
  let N_j : (Fin d → ℕ) → (Fin d → ℕ) := fun j i ↦ 2 ^ (j i + 1) - 2
  have hN_j_succ : ∀ j i, N_j j i + 1 = 2 ^ (j i + 1) - 1 := fun j i ↦ by
    have h2 : 2 ≤ 2 ^ (j i + 1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 (j i))
    dsimp [N_j]; omega
  let topBox : (Fin d → ℕ) → (Fin d → ℕ+) := fun j i ↦ (N_j j i).succPNat
  let toPNat : (j : Fin d → ℕ) → BoxIndex (N_j j) → (Fin d → ℕ+) :=
    fun _ u i ↦ (u i).1.succPNat
  have htoPNat_inj : ∀ j, Function.Injective (toPNat j) := fun _ _ _ h ↦ funext fun i ↦
    Fin.ext (Nat.succPNat_injective (congrFun h i))
  have htoPNat_le : ∀ j (u : BoxIndex (N_j j)), toPNat j u ≤ topBox j := fun j u i ↦ by
    rw [← PNat.coe_le_coe]
    dsimp only [toPNat, topBox]
    rw [Nat.succPNat_coe, Nat.succPNat_coe]
    exact (u i).isLt
  have htoPNat_box : ∀ j (ν : BoxIndex (N_j j)) (ω : Ω),
      (∑ u : BoxIndex (N_j j) with u ≤ ν, Z (toPNat j u) ω) =
        boxPartialSum Z (toPNat j ν) ω := fun j ν ω ↦ by
    rw [boxPartialSum_apply]
    refine Finset.sum_bij (fun u _ ↦ toPNat j u) (fun u hu ↦ mem_boxPrefixFinset_iff.mpr fun i ↦ ?_)
      (fun _ _ _ _ h ↦ htoPNat_inj j h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · rw [← PNat.coe_le_coe]
      dsimp only [toPNat]
      rw [Nat.succPNat_coe, Nat.succPNat_coe]
      exact Nat.succ_le_succ ((Finset.mem_filter.mp hu).2 i)
    · rw [mem_boxPrefixFinset_iff] at hk
      refine ⟨fun i ↦ ⟨(k i : ℕ) - 1, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩,
        funext fun i ↦ PNat.eq (by dsimp [toPNat]; exact Nat.sub_add_cancel (k i).pos)⟩
      · have h1 : (k i : ℕ) ≤ (ν i).1 + 1 := by
          have := (PNat.coe_le_coe _ _).mpr (hk i)
          simpa [toPNat] using this
        have h2 := (ν i).isLt; have h3 := (k i).pos; omega
      · have h1 : (k i : ℕ) ≤ (ν i).1 + 1 := by
          have := (PNat.coe_le_coe _ _).mpr (hk i)
          simpa [toPNat] using this
        have h3 := (k i).pos; change (k i : ℕ) - 1 ≤ (ν i).1; omega
  let M : (Fin d → ℕ) → Ω → ℝ := fun j ω ↦
    (Finset.univ : Finset (BoxIndex (N_j j))).sup' Finset.univ_nonempty fun ν ↦
      |∑ u : BoxIndex (N_j j) with u ≤ ν, Z (toPNat j u) ω|
  have hM_meas : ∀ j, Measurable (M j) := fun j ↦
    measurable_finset_sup' Finset.univ Finset.univ_nonempty _ fun ν _ ↦
      continuous_abs.measurable.comp (Finset.measurable_sum _ fun u _ ↦ hZ_meas (toPNat j u))
  let D : (Fin d → ℕ) → ℝ := fun j ↦ ∏ i : Fin d, (2 : ℝ) ^ (j i)
  have hD_pos : ∀ j, 0 < D j := fun j ↦ Finset.prod_pos fun _ _ ↦ by positivity
  have hmax_bd : ∀ j, ∫ ω, (M j ω) ^ 2 ∂P ≤
      (4 : ℝ) ^ d * ∑ k ∈ boxPrefixFinset (topBox j), ∫ ω, (Z k ω) ^ 2 ∂P := fun j ↦ by
    have hdoob := integral_maxBoxPartialSum_sq_le (hind_Z.precomp (htoPNat_inj j))
      (fun u ↦ hZ_mean (toPNat j u)) (fun u ↦ hZ_Lp (toPNat j u))
    refine hdoob.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Finset.sum_image (f := fun k ↦ ∫ ω, (Z k ω) ^ 2 ∂P)
      (fun _ _ _ _ h ↦ htoPNat_inj j h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hk
    exact mem_boxPrefixFinset_iff.mpr (htoPNat_le j u)
  let q : ℝ := (2 : ℝ) ^ (-(2 / r))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [div_pos two_pos hr0])
  obtain ⟨S_geom, hS_geom⟩ := summable_pi_geom d hq0 hq1
  have hS_geom_nn : 0 ≤ S_geom := by
    rw [← hS_geom.tsum_eq]
    exact tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _
  let C_geom : ℝ := (2 : ℝ) ^ (2 * (d : ℝ) / r) * S_geom
  have htail_j : ∀ k : Fin d → ℕ+,
      (∑' j : Fin d → ℕ, if k ≤ topBox j then ENNReal.ofReal ((D j) ^ (-(2 / r))) else 0) ≤
        ENNReal.ofReal (C_geom * (prodPosInt d k : ℝ) ^ (-(2 / r))) := by
    intro k
    let j₀ : Fin d → ℕ := fun i ↦ Nat.log 2 (k i : ℕ)
    let shift : (Fin d → ℕ) → (Fin d → ℕ) := fun m i ↦ j₀ i + m i
    have hshift_inj : Function.Injective shift := fun m₁ m₂ h ↦ funext fun i ↦ by
      have hi := congrFun h i; dsimp [shift] at hi; omega
    have hrange : ∀ j : Fin d → ℕ, k ≤ topBox j → j ∈ Set.range shift := fun j hk ↦ by
      refine ⟨fun i ↦ j i - j₀ i, funext fun i ↦ ?_⟩
      have hki : (k i : ℕ) ≤ 2 ^ (j i + 1) - 1 := by
        have := (PNat.coe_le_coe _ _).mpr (hk i)
        dsimp only [topBox] at this
        rwa [Nat.succPNat_coe, Nat.succ_eq_add_one, hN_j_succ j i] at this
      have hpow : (k i : ℕ) < 2 ^ (j i + 1) := by
        have := pow_pos (by decide : 0 < 2) (j i + 1); omega
      have hlog := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (k i).pos.ne').mpr hpow
      dsimp [shift, j₀]; omega
    have htsum_shift :
        (∑' j : Fin d → ℕ, if k ≤ topBox j then ENNReal.ofReal ((D j) ^ (-(2 / r))) else 0) ≤
          ∑' m : Fin d → ℕ, ENNReal.ofReal ((D (shift m)) ^ (-(2 / r))) := by
      rw [← Function.Injective.tsum_eq hshift_inj fun j hj ↦
        hrange j (by by_contra hnot; exact hj (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim))]
      exact tsum_le_tsum fun m ↦ by split_ifs <;> simp
    have hterm_bd : ∀ m : Fin d → ℕ, (D (shift m)) ^ (-(2 / r)) ≤
        ((2 : ℝ) ^ (2 * (d : ℝ) / r) * (prodPosInt d k : ℝ) ^ (-(2 / r))) *
          ∏ i : Fin d, q ^ (m i) := fun m ↦ by
      have hD_shift : D (shift m) =
          (∏ i : Fin d, (2 : ℝ) ^ (j₀ i)) * (∏ i : Fin d, (2 : ℝ) ^ (m i)) := by
        dsimp [D, shift]; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ pow_add _ _ _
      have hk_le_pow : (prodPosInt d k : ℝ) ≤ (2 : ℝ) ^ d * ∏ i : Fin d, (2 : ℝ) ^ (j₀ i) := by
        rw [prodPosInt_def, Nat.cast_prod,
          show (2 : ℝ) ^ d = ∏ _ : Fin d, (2 : ℝ) by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
        have hcast : ((k i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j₀ i + 1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k i : ℕ)).le
        rwa [pow_succ'] at hcast
      have hD_lb : (2 : ℝ) ^ (-(d : ℝ)) * (prodPosInt d k : ℝ) *
          (∏ i : Fin d, (2 : ℝ) ^ (m i)) ≤ D (shift m) := by
        rw [hD_shift, Real.rpow_neg two_pos.le, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (by positivity)).mpr hk_le_pow)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
      have hpos_lb : 0 < (2 : ℝ) ^ (-(d : ℝ)) * (prodPosInt d k : ℝ) *
          (∏ i : Fin d, (2 : ℝ) ^ (m i)) :=
        mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (prodPosInt_pos d k)))
          (Finset.prod_pos fun _ _ ↦ by positivity)
      refine (Real.rpow_le_rpow_of_nonpos hpos_lb hD_lb
        (by linarith [div_pos two_pos hr0])).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity),
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_mul two_pos.le,
        finset_prod_rpow_of_nonneg Finset.univ (fun _ _ ↦ by positivity) (-(2 / r))]
      rw [show -(d : ℝ) * -(2 / r) = 2 * (d : ℝ) / r by ring]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [q]
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le,
        ← Real.rpow_mul two_pos.le, mul_comm]
    refine htsum_shift.trans
      ((tsum_le_tsum fun m ↦ ENNReal.ofReal_le_ofReal (hterm_bd m)).trans_eq ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦
        mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 _))
      (hS_geom.summable.mul_left _), tsum_mul_left, hS_geom.tsum_eq]
    congr 1; dsimp [C_geom]; ring
  have hsum_Z_enn : (∑' k : Fin d → ℕ+,
      ENNReal.ofReal ((∫ ω, (Z k ω) ^ 2 ∂P) / (prodPosInt d k : ℝ) ^ (2 / r))) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hZ_sum]
    exact ENNReal.ofReal_ne_top
  have hsum_M_enn :
      (∑' j : Fin d → ℕ, ENNReal.ofReal ((∫ ω, (M j ω) ^ 2 ∂P) / (D j) ^ (2 / r))) ≠ ∞ := by
    have h1 : (∑' j : Fin d → ℕ, ENNReal.ofReal ((∫ ω, (M j ω) ^ 2 ∂P) / (D j) ^ (2 / r))) ≤
        ENNReal.ofReal (4 : ℝ) ^ d * ∑' j : Fin d → ℕ, ∑ k ∈ boxPrefixFinset (topBox j),
          ENNReal.ofReal ((∫ ω, (Z k ω) ^ 2 ∂P) * (D j) ^ (-(2 / r))) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      have hle_j : (∫ ω, (M j ω) ^ 2 ∂P) / (D j) ^ (2 / r) ≤
          (4 : ℝ) ^ d * ∑ k ∈ boxPrefixFinset (topBox j),
            (∫ ω, (Z k ω) ^ 2 ∂P) * (D j) ^ (-(2 / r)) := by
        rw [← Finset.sum_mul, div_eq_mul_inv, ← Real.rpow_neg (hD_pos j).le]
        have := mul_le_mul_of_nonneg_right (hmax_bd j)
          (Real.rpow_nonneg (hD_pos j).le (-(2 / r)))
        linarith
      refine (ENNReal.ofReal_le_ofReal hle_j).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
    have h2 : (∑' j : Fin d → ℕ, ∑ k ∈ boxPrefixFinset (topBox j),
          ENNReal.ofReal ((∫ ω, (Z k ω) ^ 2 ∂P) * (D j) ^ (-(2 / r)))) =
        ∑' k : Fin d → ℕ+, ENNReal.ofReal (∫ ω, (Z k ω) ^ 2 ∂P) *
          (∑' j : Fin d → ℕ,
            if k ≤ topBox j then ENNReal.ofReal ((D j) ^ (-(2 / r))) else 0) := by
      have hite : ∀ j : Fin d → ℕ, (∑ k ∈ boxPrefixFinset (topBox j),
            ENNReal.ofReal ((∫ ω, (Z k ω) ^ 2 ∂P) * (D j) ^ (-(2 / r)))) =
          ∑' k : Fin d → ℕ+, if k ≤ topBox j then
            ENNReal.ofReal (∫ ω, (Z k ω) ^ 2 ∂P) * ENNReal.ofReal ((D j) ^ (-(2 / r)))
          else 0 := by
        intro j
        rw [tsum_eq_sum (s := boxPrefixFinset (topBox j)) fun k hk ↦
          ite_eq_right_iff.mpr fun h ↦ (hk (mem_boxPrefixFinset_iff.mpr h)).elim]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_boxPrefixFinset_iff.mp hk)).elim,
          ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      simp_rw [hite]; rw [tsum_comm]
      refine tsum_congr fun k ↦ ?_
      rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun j ↦ by split_ifs <;> simp
    have h3 : (∑' k : Fin d → ℕ+, ENNReal.ofReal (∫ ω, (Z k ω) ^ 2 ∂P) *
          (∑' j : Fin d → ℕ,
            if k ≤ topBox j then ENNReal.ofReal ((D j) ^ (-(2 / r))) else 0)) ≤
        ENNReal.ofReal C_geom * ∑' k : Fin d → ℕ+,
          ENNReal.ofReal ((∫ ω, (Z k ω) ^ 2 ∂P) / (prodPosInt d k : ℝ) ^ (2 / r)) := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      refine (mul_le_mul_of_nonneg_left (htail_j k) bot_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hS_geom_nn),
        Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
      congr 1; ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum_Z_enn))
      (h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 bot_le))
  have hlint_M : (∫⁻ ω, ∑' j : Fin d → ℕ,
      ENNReal.ofReal ((M j ω) ^ 2 / (D j) ^ (2 / r)) ∂P) ≠ ∞ := by
    rw [lintegral_tsum fun j ↦ (((hM_meas j).pow_const 2).div_const _).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top hsum_M_enn (tsum_le_tsum fun j ↦ ?_)
    have hM_sq_int : Integrable (fun ω ↦ (M j ω) ^ 2) P := by
      have hdom : Integrable (fun ω ↦ ∑ ν : BoxIndex (N_j j),
          (∑ u : BoxIndex (N_j j) with u ≤ ν, Z (toPNat j u) ω) ^ 2) P :=
        integrable_finsetSum _ fun ν _ ↦ (by
          have hmem : ∀ s : Finset (BoxIndex (N_j j)),
              MemLp (fun ω ↦ ∑ u ∈ s, Z (toPNat j u) ω) 2 P := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hZ_Lp (toPNat j a)).add ih
          exact (hmem _).integrable_sq)
      refine hdom.mono' ((hM_meas j).pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      obtain ⟨ν, _, hν⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun ν ↦ |∑ u : BoxIndex (N_j j) with u ≤ ν, Z (toPNat j u) ω|)
      rw [show M j ω = |∑ u : BoxIndex (N_j j) with u ≤ ν, Z (toPNat j u) ω| from hν, sq_abs]
      exact Finset.single_le_sum (f := fun ν' : BoxIndex (N_j j) ↦
          (∑ u : BoxIndex (N_j j) with u ≤ ν', Z (toPNat j u) ω) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ν)
    rw [← ofReal_integral_eq_lintegral_ofReal (hM_sq_int.div_const _)
      (.of_forall fun ω ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hD_pos j).le _)),
      integral_div]
  have hae_fin := ae_lt_top (Measurable.tsum fun j ↦
    (((hM_meas j).pow_const 2).div_const _).ennreal_ofReal) hlint_M
  have hlog_cof : Tendsto (fun n : Fin d → ℕ+ ↦ fun i : Fin d ↦ Nat.log 2 (n i : ℕ))
      atTop cofinite := by
    rw [tendsto_iff_forall_eventually_mem]
    intro u hu
    let S : Finset (Fin d → ℕ) := (mem_cofinite.mp hu).toFinset
    let i₀ : Fin d := ⟨0, hd⟩
    let B : ℕ := S.sup fun j ↦ j i₀
    refine eventually_atTop.mpr ⟨fun _ ↦ ⟨2 ^ (B + 1), pow_pos (by decide) _⟩, fun n hn ↦ ?_⟩
    by_contra hnot
    let j_n : Fin d → ℕ := fun i ↦ Nat.log 2 (n i : ℕ)
    have hmem_S : j_n ∈ S :=
      (Set.Finite.mem_toFinset (mem_cofinite.mp hu)).mpr (Set.mem_compl hnot)
    have h1 : j_n i₀ ≤ B := Finset.le_sup (f := fun j : Fin d → ℕ ↦ j i₀) hmem_S
    have h2 := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (n i₀).pos.ne').mpr
      ((PNat.coe_le_coe _ _).mpr (hn i₀))
    dsimp [j_n] at h1; omega
  filter_upwards [hae_fin] with ω hω_fin
  have h_comp := (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hω_fin.ne).comp hlog_cof
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [h_comp.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)))]
    with n hn
  let j : Fin d → ℕ := fun i ↦ Nat.log 2 (n i : ℕ)
  obtain ⟨ν, hν_eq⟩ : ∃ ν : BoxIndex (N_j j), toPNat j ν = n := by
    refine ⟨fun i ↦ ⟨(n i : ℕ) - 1, ?_⟩,
      funext fun i ↦ PNat.eq (by dsimp [toPNat]; exact Nat.sub_add_cancel (n i).pos)⟩
    rw [hN_j_succ j i]
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n i : ℕ)
    have hpos := (n i).pos; dsimp [j]; omega
  have hM_ge : |boxPartialSum Z n ω| ≤ M j ω := by
    rw [← hν_eq, ← htoPNat_box j ν ω]
    exact Finset.le_sup' (f := fun ν' ↦ |∑ u : BoxIndex (N_j j) with u ≤ ν', Z (toPNat j u) ω|)
      (Finset.mem_univ ν)
  have hD_le : D j ≤ (prodPosInt d n : ℝ) := by
    rw [prodPosInt_def, Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by
      exact_mod_cast Nat.pow_log_le_self 2 (n i).pos.ne'
  have hsq_lt : (M j ω) ^ 2 / (D j) ^ (2 / r) < ε ^ 2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hn
  have hD_sq : ((D j) ^ (1 / r)) ^ 2 = (D j) ^ (2 / r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hD_pos j).le, Nat.cast_ofNat]; congr 1; ring
  have hM_lt : M j ω / (D j) ^ (1 / r) < ε :=
    lt_of_pow_lt_pow_left₀ 2 hε.le (by rwa [div_pow, hD_sq])
  rw [Real.dist_eq, sub_zero, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (prodPosInt_pos d n)) _)]
  exact (div_le_div₀ ((abs_nonneg _).trans hM_ge) hM_ge (Real.rpow_pos_of_pos (hD_pos j) _)
    (Real.rpow_le_rpow (hD_pos j).le hD_le (one_div_nonneg.mpr hr0.le))).trans_lt hM_lt

private lemma tendsto_boxPartialSum_trunc_mean_zero {d : ℕ} {r : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r) (hX₀ : AEMeasurable X₀ P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P)
    (hmean : 1 ≤ r → ∫ ω, X₀ ω ∂P = 0) :
    Tendsto (fun n : Fin d → ℕ+ ↦
      (∑ k ∈ boxPrefixFinset n,
        ∫ ω, (if |X₀ ω| ≤ (prodPosInt d k : ℝ) ^ (1 / r) then X₀ ω else 0) ∂P) /
        (prodPosInt d n : ℝ) ^ (1 / r)) atTop (𝓝 0) := by
  let X₀' : Ω → ℝ := hX₀.mk X₀
  have hX₀'_meas : Measurable X₀' := hX₀.measurable_mk
  have hX₀'_ae : X₀' =ᵐ[P] X₀ := hX₀.ae_eq_mk.symm
  have hmom' : Integrable (fun ω ↦ |X₀' ω| ^ r * (cesaroLogPlus |X₀' ω|) ^ (d - 1)) P :=
    hmom.congr (by filter_upwards [hX₀'_ae.symm] with ω hω; rw [hω])
  have hint_r : Integrable (fun ω ↦ |X₀' ω| ^ r) P :=
    integrable_rpow_of_integrable_rpow_mul_log hr0 hX₀'_meas.aemeasurable hmom'
  let a : (Fin d → ℕ+) → ℝ := fun k ↦ (prodPosInt d k : ℝ) ^ (1 / r)
  let Y₀ : (Fin d → ℕ+) → Ω → ℝ := fun k ω ↦ if |X₀' ω| ≤ a k then X₀' ω else 0
  change Tendsto (fun n : Fin d → ℕ+ ↦
    (∑ k ∈ boxPrefixFinset n, ∫ ω, (if |X₀ ω| ≤ a k then X₀ ω else 0) ∂P) / a n) atTop (𝓝 0)
  have hint_eq : ∀ k, (∫ ω, (if |X₀ ω| ≤ a k then X₀ ω else 0) ∂P) = ∫ ω, Y₀ k ω ∂P := fun k ↦
    integral_congr_ae (by filter_upwards [hX₀'_ae.symm] with ω hω; dsimp only [Y₀]; rw [hω])
  simp_rw [hint_eq]
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (prodPosInt_pos d k)) _
  have hY₀_meas : ∀ k, Measurable (Y₀ k) := fun k ↦
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hX₀'_meas) measurable_const)
      hX₀'_meas (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))
  have hY₀_int : ∀ k, Integrable (Y₀ k) P := fun k ↦
    Integrable.of_bound (hY₀_meas k).aestronglyMeasurable (a k) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [Y₀]; split_ifs with h <;> simp [h, (ha_pos k).le])
  have htail_int : ∀ c : ℝ, Integrable (fun ω ↦ if c < |X₀' ω| then |X₀' ω| ^ r else 0) P :=
    fun c ↦ hint_r.mono' (Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hX₀'_meas))
      ((continuous_abs.measurable.comp hX₀'_meas).pow_const r)
      (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        have hnn : 0 ≤ if c < |X₀' ω| then |X₀' ω| ^ r else 0 := by
          split_ifs <;> [exact Real.rpow_nonneg (abs_nonneg _) r; exact le_rfl]
        rw [Real.norm_of_nonneg hnn]
        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (abs_nonneg _) r])
  have hmean_tail : 1 ≤ r → ∀ k,
      |∫ ω, Y₀ k ω ∂P| ≤ ∫ ω, (if a k < |X₀' ω| then |X₀' ω| else 0) ∂P := fun hr1 k ↦ by
    have hmean0 : ∫ ω, X₀' ω ∂P = 0 := by rw [integral_congr_ae hX₀'_ae]; exact hmean hr1
    have hint_1 := integrable_of_integrable_rpow hr1 hX₀'_meas.aemeasurable hint_r
    let T₀ : Ω → ℝ := fun ω ↦ if a k < |X₀' ω| then X₀' ω else 0
    have hT₀_int : Integrable T₀ P := hint_1.abs.mono' (Measurable.ite
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hX₀'_meas))
      hX₀'_meas (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; dsimp [T₀]; split_ifs <;> [exact le_rfl; simp])
    have hadd : ∫ ω, Y₀ k ω ∂P + ∫ ω, T₀ ω ∂P = 0 := by
      rw [← integral_add (hY₀_int k) hT₀_int]
      simpa [show (fun ω ↦ Y₀ k ω + T₀ ω) = X₀' from funext fun ω ↦ by
        dsimp [Y₀, T₀]; split_ifs <;> linarith] using hmean0
    rw [eq_neg_of_add_eq_zero_left hadd, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun ω ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs]; dsimp [T₀]; split_ifs <;> simp
  have ha_tendsto : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hr0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_prodPosInt_atTop hd))
  rw [Metric.tendsto_nhds]; intro ε hε
  rcases lt_trichotomy r 1 with hr_lt1 | rfl | hr_gt1
  · obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_integral_tail_rpow_zero hX₀'_meas hint_r).eventually
        (Iio_mem_nhds (half_pos hε)))
    have hR_lt : ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P < ε / 2 := hR R le_rfl
    have hpow_lim : Tendsto (fun n : Fin d → ℕ+ ↦ (R : ℝ) * (prodPosInt d n : ℝ) ^ (1 - 1 / r))
        atTop (𝓝 0) := by
      have hexp : 0 < 1 / r - 1 := by rw [sub_pos, one_lt_div hr0]; exact hr_lt1
      have h0 : Tendsto (fun n : Fin d → ℕ+ ↦ (prodPosInt d n : ℝ) ^ (1 - 1 / r)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop hexp).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_prodPosInt_atTop hd))).congr fun n ↦
            show ((prodPosInt d n : ℝ) ^ (-(1 / r - 1))) = (prodPosInt d n : ℝ) ^ (1 - 1 / r) by
              congr 1; ring
      simpa using h0.const_mul (R : ℝ)
    filter_upwards [hpow_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn
    have hterm_bd : ∀ k ∈ boxPrefixFinset n, |∫ ω, Y₀ k ω ∂P| ≤
        (R : ℝ) + (a n) ^ (1 - r) * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P := by
      intro k hk
      have hak_le : a k ≤ a n := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (prodPosInt_mono (mem_boxPrefixFinset_iff.mp hk)))
        (one_div_nonneg.mpr hr0.le)
      have hdom : Integrable (fun ω ↦
          (R : ℝ) + (a n) ^ (1 - r) * if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) P :=
        (integrable_const (R : ℝ)).add ((htail_int R).const_mul ((a n) ^ (1 - r)))
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        ((integral_mono (hY₀_int k).norm hdom fun ω ↦ ?_).trans_eq ?_)
      · rw [Real.norm_eq_abs]; dsimp [Y₀]
        by_cases hle : |X₀' ω| ≤ a k
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
          by_cases hRω : |X₀' ω| ≤ (R : ℝ)
          · linarith [mul_nonneg (Real.rpow_nonneg (ha_pos n).le (1 - r))
              (show 0 ≤ if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0 by split_ifs <;> positivity)]
          · push Not at hRω
            rw [ite_eq_left_iff.mpr fun h ↦ (h hRω).elim]
            have hx_pos : 0 < |X₀' ω| := (Nat.cast_nonneg R).trans_lt hRω
            have hmul : |X₀' ω| ≤ (a n) ^ (1 - r) * |X₀' ω| ^ r := by
              calc |X₀' ω|
                  = |X₀' ω| ^ (1 - r) * |X₀' ω| ^ r := by
                    rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
                _ ≤ (a n) ^ (1 - r) * |X₀' ω| ^ r :=
                    mul_le_mul_of_nonneg_right
                      (Real.rpow_le_rpow (abs_nonneg _) (hle.trans hak_le) (by linarith))
                      (Real.rpow_nonneg (abs_nonneg _) r)
            linarith [Nat.cast_nonneg (α := ℝ) R]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hle h).elim, abs_zero]
          exact add_nonneg (Nat.cast_nonneg R)
            (mul_nonneg (Real.rpow_nonneg (ha_pos n).le _) (by split_ifs <;> positivity))
      · rw [integral_add (integrable_const _) ((htail_int R).const_mul _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    have hprod_mul : (prodPosInt d n : ℝ) * (a n) ^ (1 - r) = a n := by
      have han_r : (a n) ^ r = (prodPosInt d n : ℝ) := by
        dsimp [a]; rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr0.ne',
          Real.rpow_one]
      rw [← han_r, ← Real.rpow_add (ha_pos n), add_sub_cancel, Real.rpow_one]
    have hsum_le : |∑ k ∈ boxPrefixFinset n, ∫ ω, Y₀ k ω ∂P| ≤ (prodPosInt d n : ℝ) * (R : ℝ) +
        a n * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P := by
      calc |∑ k ∈ boxPrefixFinset n, ∫ ω, Y₀ k ω ∂P|
          ≤ ∑ k ∈ boxPrefixFinset n, |∫ ω, Y₀ k ω ∂P| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ (prodPosInt d n : ℝ) * ((R : ℝ) + (a n) ^ (1 - r) *
              ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P) :=
            (Finset.sum_le_sum hterm_bd).trans_eq (by
              rw [Finset.sum_const, card_boxPrefixFinset, nsmul_eq_mul])
        _ = _ := by rw [mul_add, ← mul_assoc, hprod_mul]
    have hfirst_lt : (R : ℝ) * (prodPosInt d n : ℝ) / a n < ε / 2 := by
      have heq : (R : ℝ) * (prodPosInt d n : ℝ) / a n =
          (R : ℝ) * (prodPosInt d n : ℝ) ^ (1 - 1 / r) := by
        dsimp [a]; rw [mul_div_assoc]
        nth_rw 1 [← Real.rpow_one (prodPosInt d n : ℝ)]
        rw [← Real.rpow_sub (Nat.cast_pos.mpr (prodPosInt_pos d n))]
      rwa [heq]
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ha_pos n)]
    calc |∑ k ∈ boxPrefixFinset n, ∫ ω, Y₀ k ω ∂P| / a n
        ≤ ((prodPosInt d n : ℝ) * (R : ℝ) +
            a n * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P) / a n :=
          div_le_div_of_nonneg_right hsum_le (ha_pos n).le
      _ = (R : ℝ) * (prodPosInt d n : ℝ) / a n +
            ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P := by
          rw [add_div, mul_comm (prodPosInt d n : ℝ) (R : ℝ), mul_div_cancel_left₀ _ (ha_pos n).ne']
      _ < ε / 2 + ε / 2 := add_lt_add hfirst_lt hR_lt
      _ = ε := add_halves ε
  · have hint_1 := integrable_of_integrable_rpow le_rfl hX₀'_meas.aemeasurable hint_r
    obtain ⟨M, hM⟩ := eventually_atTop.mp
      ((tendsto_integral_tail_rpow_zero (r := 1) hX₀'_meas hint_r).eventually
        (Iio_mem_nhds (half_pos hε)))
    have hM_lt : ∫ ω, (if (M : ℝ) < |X₀' ω| then |X₀' ω| else 0) ∂P < ε / 2 := by
      simpa only [Real.rpow_one] using hM M le_rfl
    let C_int : ℝ := ∫ ω, |X₀' ω| ∂P
    have hconst_lim : Tendsto (fun n : Fin d → ℕ+ ↦
        ((boxLeFinset d M).card : ℝ) * C_int / (prodPosInt d n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_prodPosInt_atTop hd))
    filter_upwards [hconst_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn
    have ha_simp : ∀ k, a k = (prodPosInt d k : ℝ) := fun k ↦ by simp [a]
    let S₁ := (boxPrefixFinset n).filter fun k ↦ prodPosInt d k ≤ M
    let S₂ := (boxPrefixFinset n).filter fun k ↦ M < prodPosInt d k
    have hS₁_le : ∑ k ∈ S₁, |∫ ω, Y₀ k ω ∂P| ≤ ((boxLeFinset d M).card : ℝ) * C_int := by
      have hterm : ∀ k ∈ S₁, |∫ ω, Y₀ k ω ∂P| ≤ C_int := fun k _ ↦ by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans (integral_mono (hY₀_int k).norm hint_1.abs
          fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp [Y₀]; split_ifs <;> [exact le_rfl; simp])
      refine (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]) |>.trans ?_
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun k hk ↦
        mem_boxLeFinset_iff.mpr (Finset.mem_filter.mp hk).2)) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hS₂_le : ∑ k ∈ S₂, |∫ ω, Y₀ k ω ∂P| ≤
        (prodPosInt d n : ℝ) * ∫ ω, (if (M : ℝ) < |X₀' ω| then |X₀' ω| else 0) ∂P := by
      have hterm : ∀ k ∈ S₂, |∫ ω, Y₀ k ω ∂P| ≤
          ∫ ω, (if (M : ℝ) < |X₀' ω| then |X₀' ω| else 0) ∂P := fun k hk ↦ by
        have hMk : (M : ℝ) < (prodPosInt d k : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk).2
        refine (hmean_tail le_rfl k).trans (integral_mono
          (by simpa only [Real.rpow_one] using htail_int (a k))
          (by simpa only [Real.rpow_one] using htail_int M) fun ω ↦ ?_)
        rw [ha_simp k]
        by_cases h1 : (prodPosInt d k : ℝ) < |X₀' ω|
        · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
            ite_eq_left_iff.mpr fun h ↦ (h (hMk.trans h1)).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]; split_ifs <;> positivity
      have hcard : S₂.card ≤ prodPosInt d n := by
        rw [← card_boxPrefixFinset n]; exact Finset.card_filter_le _ _
      exact ((Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (integral_nonneg fun _ ↦ by split_ifs <;> positivity))
    have hsplit : ∑ k ∈ boxPrefixFinset n, |∫ ω, Y₀ k ω ∂P| ≤
        ((boxLeFinset d M).card : ℝ) * C_int +
          (prodPosInt d n : ℝ) * ∫ ω, (if (M : ℝ) < |X₀' ω| then |X₀' ω| else 0) ∂P := by
      have hsum_eq : ∑ k ∈ boxPrefixFinset n, |∫ ω, Y₀ k ω ∂P| =
          (∑ k ∈ S₁, |∫ ω, Y₀ k ω ∂P|) + ∑ k ∈ S₂, |∫ ω, Y₀ k ω ∂P| := by
        simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not (boxPrefixFinset n)
          (fun k ↦ prodPosInt d k ≤ M) (fun k ↦ |∫ ω, Y₀ k ω ∂P|)).symm
      rw [hsum_eq]; exact add_le_add hS₁_le hS₂_le
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ha_pos n), ha_simp n]
    have hpos : (0 : ℝ) < prodPosInt d n := Nat.cast_pos.mpr (prodPosInt_pos d n)
    calc |∑ k ∈ boxPrefixFinset n, ∫ ω, Y₀ k ω ∂P| / (prodPosInt d n : ℝ)
        ≤ (((boxLeFinset d M).card : ℝ) * C_int +
            (prodPosInt d n : ℝ) * ∫ ω, (if (M : ℝ) < |X₀' ω| then |X₀' ω| else 0) ∂P) /
            (prodPosInt d n : ℝ) :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsplit) hpos.le
      _ = ((boxLeFinset d M).card : ℝ) * C_int / (prodPosInt d n : ℝ) +
            ∫ ω, (if (M : ℝ) < |X₀' ω| then |X₀' ω| else 0) ∂P := by
          rw [add_div, mul_div_cancel_left₀ _ hpos.ne']
      _ < ε / 2 + ε / 2 := add_lt_add hn hM_lt
      _ = ε := add_halves ε
  · obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hsum_bd⟩ :=
      exists_pos_sum_Icc_rpow_sub_one_bounds (one_div_pos.mpr hr0)
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
    have hbox_sum_le : ∀ n : Fin d → ℕ+,
        ∑ k ∈ boxPrefixFinset n, (prodPosInt d k : ℝ) ^ (1 / r - 1) ≤ c₂ ^ d * a n := fun n ↦ by
      have hfac : ∀ k : Fin d → ℕ+, (prodPosInt d k : ℝ) ^ (1 / r - 1) =
          ∏ i : Fin d, ((k i : ℕ) : ℝ) ^ (1 / r - 1) := fun k ↦ by
        rw [prodPosInt_def, Nat.cast_prod]
        exact finset_prod_rpow_of_nonneg Finset.univ (fun _ _ ↦ Nat.cast_nonneg _) _
      simp_rw [hfac]
      rw [boxPrefixFinset_def,
        ← Finset.prod_univ_sum (f := fun _ (m : ℕ+) ↦ ((m : ℕ) : ℝ) ^ (1 / r - 1))]
      have hprod_le : (∏ i : Fin d, ∑ x ∈ (Finset.range (n i : ℕ)).map
            ⟨Nat.succPNat, Nat.succPNat_injective⟩, ((x : ℕ) : ℝ) ^ (1 / r - 1)) ≤
            ∏ i : Fin d, c₂ * ((n i : ℕ) : ℝ) ^ (1 / r) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
          fun i _ ↦ ?_
        have hIcc : Finset.Icc 1 (n i : ℕ) =
            (Finset.range (n i : ℕ)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨j, hj, hjm⟩ ↦ by omega⟩
        have hsum_eq := (hsum_bd (n i : ℕ) (n i).pos).2
        rw [hIcc, Finset.sum_map] at hsum_eq
        simpa [Finset.sum_map] using hsum_eq
      refine hprod_le.trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; dsimp [a]; rw [prodPosInt_def, Nat.cast_prod,
        finset_prod_rpow_of_nonneg Finset.univ (fun _ _ ↦ Nat.cast_nonneg _) _]
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      ((tendsto_integral_tail_rpow_zero hX₀'_meas hint_r).eventually
        (Iio_mem_nhds (div_pos (half_pos hε) (pow_pos hc₂_pos d))))
    have hR_lt : c₂ ^ d * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P < ε / 2 :=
      (mul_lt_mul_of_pos_left (hR R le_rfl) (pow_pos hc₂_pos d)).trans_eq
        (mul_div_cancel₀ _ (pow_pos hc₂_pos d).ne')
    have hconst_lim : Tendsto (fun n : Fin d → ℕ+ ↦
        ((boxLeFinset d ⌊(R : ℝ) ^ r⌋₊).card : ℝ) * (R : ℝ) / a n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ha_tendsto
    filter_upwards [hconst_lim.eventually (Iio_mem_nhds (half_pos hε))] with n hn
    have hterm_bd : ∀ k : Fin d → ℕ+, |∫ ω, Y₀ k ω ∂P| ≤
        (if prodPosInt d k ≤ ⌊(R : ℝ) ^ r⌋₊ then (R : ℝ) else 0) +
          (prodPosInt d k : ℝ) ^ (1 / r - 1) *
            ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P := fun k ↦ by
      have hint_1 := integrable_of_integrable_rpow hr_gt1.le hX₀'_meas.aemeasurable hint_r
      have hdom : Integrable (fun ω ↦
          (if prodPosInt d k ≤ ⌊(R : ℝ) ^ r⌋₊ then (R : ℝ) else 0) +
            (prodPosInt d k : ℝ) ^ (1 / r - 1) *
              (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0)) P :=
        (integrable_const _).add ((htail_int R).const_mul _)
      have htail_k : Integrable (fun ω ↦ if a k < |X₀' ω| then |X₀' ω| else 0) P :=
        hint_1.abs.mono' (Measurable.ite (measurableSet_lt measurable_const
          (continuous_abs.measurable.comp hX₀'_meas))
          (continuous_abs.measurable.comp hX₀'_meas)
          (measurable_const : Measurable fun _ : Ω ↦ (0 : ℝ))).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            have hnn : 0 ≤ if a k < |X₀' ω| then |X₀' ω| else 0 := by
              split_ifs <;> positivity
            rw [Real.norm_of_nonneg hnn]
            split_ifs <;> [exact le_rfl; exact abs_nonneg _])
      refine (hmean_tail hr_gt1.le k).trans ((integral_mono htail_k hdom fun ω ↦ ?_).trans_eq ?_)
      · by_cases hak : a k < |X₀' ω|
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hak).elim]
          by_cases hRω : |X₀' ω| ≤ (R : ℝ)
          · have hk_fl : prodPosInt d k ≤ ⌊(R : ℝ) ^ r⌋₊ := by
              refine Nat.le_floor ?_
              have hp := Real.rpow_le_rpow (ha_pos k).le (hak.le.trans hRω) hr0.le
              dsimp [a] at hp
              rwa [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hr0.ne',
                Real.rpow_one] at hp
            rw [ite_eq_left_iff.mpr fun h ↦ (h hk_fl).elim]
            linarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (prodPosInt d k)) (1 / r - 1))
              (show 0 ≤ if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0 by split_ifs <;> positivity)]
          · push Not at hRω
            rw [ite_eq_left_iff.mpr fun h ↦ (h hRω).elim]
            have hpow_anti : |X₀' ω| ^ (1 - r) ≤ (a k) ^ (1 - r) :=
              Real.rpow_le_rpow_of_nonpos (ha_pos k) hak.le (by linarith)
            have hak_pow : (a k) ^ (1 - r) = (prodPosInt d k : ℝ) ^ (1 / r - 1) := by
              dsimp [a]; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; field_simp [hr0.ne']
            have hmul : |X₀' ω| ≤ (prodPosInt d k : ℝ) ^ (1 / r - 1) * |X₀' ω| ^ r := by
              calc |X₀' ω|
                  = |X₀' ω| ^ (1 - r) * |X₀' ω| ^ r := by
                    rw [← Real.rpow_add ((ha_pos k).trans hak), sub_add_cancel, Real.rpow_one]
                _ ≤ (a k) ^ (1 - r) * |X₀' ω| ^ r :=
                    mul_le_mul_of_nonneg_right hpow_anti (Real.rpow_nonneg (abs_nonneg _) r)
                _ = (prodPosInt d k : ℝ) ^ (1 / r - 1) * |X₀' ω| ^ r := by rw [hak_pow]
            linarith [show (0 : ℝ) ≤ if prodPosInt d k ≤ ⌊(R : ℝ) ^ r⌋₊ then (R : ℝ) else 0 by
              split_ifs <;> positivity]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hak h).elim]
          exact add_nonneg (by split_ifs <;> positivity)
            (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by split_ifs <;> positivity))
      · rw [integral_add (integrable_const _) ((htail_int R).const_mul _),
          integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul]
    have hsum_le : ∑ k ∈ boxPrefixFinset n, |∫ ω, Y₀ k ω ∂P| ≤
        ((boxLeFinset d ⌊(R : ℝ) ^ r⌋₊).card : ℝ) * (R : ℝ) +
          (c₂ ^ d * a n) * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P := by
      refine (Finset.sum_le_sum fun k _ ↦ hterm_bd k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, Finset.sum_const,
        nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          fun k hk ↦ mem_boxLeFinset_iff.mpr (Finset.mem_filter.mp hk).2)) (Nat.cast_nonneg R))
        (mul_le_mul_of_nonneg_right (hbox_sum_le n)
          (integral_nonneg fun _ ↦ by split_ifs <;> positivity))
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ha_pos n)]
    calc |∑ k ∈ boxPrefixFinset n, ∫ ω, Y₀ k ω ∂P| / a n
        ≤ (((boxLeFinset d ⌊(R : ℝ) ^ r⌋₊).card : ℝ) * (R : ℝ) +
            (c₂ ^ d * a n) * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P) / a n :=
          div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le) (ha_pos n).le
      _ = ((boxLeFinset d ⌊(R : ℝ) ^ r⌋₊).card : ℝ) * (R : ℝ) / a n +
            c₂ ^ d * ∫ ω, (if (R : ℝ) < |X₀' ω| then |X₀' ω| ^ r else 0) ∂P := by
          have hne : a n ≠ 0 := (ha_pos n).ne'; field_simp [hne]
      _ < ε / 2 + ε / 2 := add_lt_add hn hR_lt
      _ = ε := add_halves ε

/-- Sufficiency of the multi-index Kolmogorov–Marcinkiewicz–Zygmund strong law: if `1 ≤ d`,
`0 < r < 2`, `{X k}` are i.i.d. with `IdentDistrib (X k) X₀ P P`,
`E[|X₀|^r (log⁺ |X₀|)^(d - 1)] < ∞`, and `E[X₀] = 0` when `1 ≤ r`, then
`boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r) → 0` `P`-almost surely. -/
theorem multiIndex_slln_ae_of_integrable {d : ℕ} {r : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : (Fin d → ℕ+) → Ω → ℝ} {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r) (hr2 : r < 2)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (hmom : Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P)
    (hmean : 1 ≤ r → ∫ ω, X₀ ω ∂P = 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
      boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident (fun _ ↦ 1)).aemeasurable_snd
  let X' : (Fin d → ℕ+) → Ω → ℝ := fun k ↦ (hident k).aemeasurable_fst.mk (X k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hident k).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ k, X' k =ᵐ[P] X k := fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk.symm
  have hall_X : ∀ᵐ ω ∂P, ∀ k, X' k ω = X k ω := ae_all_iff.mpr hX'_ae
  have hind' : iIndepFun X' P := hind.congr fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk
  have hident' : ∀ k, IdentDistrib (X' k) X₀ P P := fun k ↦
    (IdentDistrib.of_ae_eq (hX'_meas k).aemeasurable (hX'_ae k)).trans (hident k)
  let a : (Fin d → ℕ+) → ℝ := fun k ↦ (prodPosInt d k : ℝ) ^ (1 / r)
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (prodPosInt_pos d k)) _
  let truncFn : (Fin d → ℕ+) → ℝ → ℝ := fun k x ↦ if |x| ≤ a k then x else 0
  have htrunc_meas : ∀ k, Measurable (truncFn k) := fun k ↦
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_id (measurable_const : Measurable fun _ : ℝ ↦ (0 : ℝ))
  let Y : (Fin d → ℕ+) → Ω → ℝ := fun k ω ↦ truncFn k (X' k ω)
  have hY_meas : ∀ k, Measurable (Y k) := fun k ↦ (htrunc_meas k).comp (hX'_meas k)
  have hind_Y : iIndepFun Y P := hind'.comp truncFn htrunc_meas
  let Z : (Fin d → ℕ+) → Ω → ℝ := fun k ω ↦ Y k ω - ∫ ω', Y k ω' ∂P
  have hY_Lp : ∀ k, MemLp (Y k) 2 P := fun k ↦ MemLp.of_bound (hY_meas k).aestronglyMeasurable (a k)
    (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [Y, truncFn]; split_ifs with h <;> simp [h, (ha_pos k).le])
  have hZ_mean : ∀ k, ∫ ω, Z k ω ∂P = 0 := fun k ↦ by
    dsimp [Z]; rw [integral_sub ((hY_Lp k).integrable one_le_two) (integrable_const _),
      integral_const, smul_eq_mul, probReal_univ, one_mul, sub_self]
  have hY_ident : ∀ k, IdentDistrib (Y k) (fun ω ↦ if |X₀ ω| ≤ a k then X₀ ω else 0) P P :=
    fun k ↦ (hident' k).comp (htrunc_meas k)
  have hY_mean_eq : ∀ k, ∫ ω, Y k ω ∂P = ∫ ω, (if |X₀ ω| ≤ a k then X₀ ω else 0) ∂P :=
    fun k ↦ (hY_ident k).integral_eq
  have hZ_sum : Summable (fun k ↦ (∫ ω, (Z k ω) ^ 2 ∂P) / (prodPosInt d k : ℝ) ^ (2 / r)) := by
    refine (summable_variance_div_rpow_of_integrable hd hr0 hr2 hX₀_aem hmom).congr fun k ↦ ?_
    have hsq_id : IdentDistrib (fun ω ↦ (Z k ω) ^ 2)
        (fun ω ↦ ((if |X₀ ω| ≤ a k then X₀ ω else 0) -
          ∫ ω', (if |X₀ ω'| ≤ a k then X₀ ω' else 0) ∂P) ^ 2) P P := by
      have h1 : (fun ω ↦ ((if |X₀ ω| ≤ a k then X₀ ω else 0) -
          ∫ ω', (if |X₀ ω'| ≤ a k then X₀ ω' else 0) ∂P) ^ 2) =
          (fun y : ℝ ↦ (y - ∫ ω', Y k ω' ∂P) ^ 2) ∘ fun ω ↦ if |X₀ ω| ≤ a k then X₀ ω else 0 :=
        funext fun _ ↦ by simp [hY_mean_eq k]
      rw [h1]; exact (hY_ident k).comp ((measurable_id.sub_const _).pow_const 2)
    rw [hsq_id.integral_eq]
  have hZ_ae := tendsto_boxPartialSum_centered_trunc_ae_zero hd hr0
    (fun k ↦ (hY_meas k).sub_const _)
    (hind_Y.comp (fun k y ↦ y - ∫ ω', Y k ω' ∂P) fun _ ↦ measurable_id.sub_const _)
    hZ_mean (fun k ↦ (hY_Lp k).sub (memLp_const _)) hZ_sum
  have hmean_tendsto := tendsto_boxPartialSum_trunc_mean_zero hd hr0 hX₀_aem hmom hmean
  let enum := enumPNatBox hd
  have htail_sum : Summable (fun m : ℕ ↦ P.real {ω | a (enum m) < |X' (enum m) ω|}) :=
    enum.summable_iff.mpr <|
      ((summable_measureReal_prodPosInt_rpow_lt_iff_integrable hd hr0 hX₀_aem).mpr hmom).congr
        fun k ↦ congrArg ENNReal.toReal ((hident' k).measure_mem_eq
          (isOpen_lt continuous_const continuous_abs).measurableSet).symm
  have hbc : ∀ᵐ ω ∂P, ∃ s : Finset (Fin d → ℕ+), ∀ k ∉ s, |X' k ω| ≤ a k := by
    have hae_not_mem : ∀ᵐ ω ∂P,
        ω ∉ limsup (fun m : ℕ ↦ {ω | a (enum m) < |X' (enum m) ω|}) atTop :=
      compl_mem_ae_iff.mpr (measure_limsup_eq_zero_of_summable_measureReal htail_sum)
    filter_upwards [hae_not_mem] with ω hω
    rw [Filter.mem_limsup_iff_frequently_mem, not_frequently] at hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine ⟨(Finset.range N).image enum, fun k hk ↦ ?_⟩
    by_contra hlt; push Not at hlt
    have hk_eq := enum.apply_symm_apply k
    have hge : N ≤ enum.symm k := by
      by_contra hltN; push Not at hltN
      exact hk (Finset.mem_image.mpr ⟨enum.symm k, Finset.mem_range.mpr hltN, hk_eq⟩)
    exact hN (enum.symm k) hge (by rwa [hk_eq])
  have ha_tendsto : Tendsto a atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hr0)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_prodPosInt_atTop hd))
  filter_upwards [hall_X, hZ_ae, hbc] with ω hω_X hω_Z ⟨s, hs⟩
  have hX'_eq : (fun n : Fin d → ℕ+ ↦ boxPartialSum X n ω / a n) =
      fun n ↦ boxPartialSum X' n ω / a n := funext fun n ↦ by
    congr 1; rw [boxPartialSum_apply, boxPartialSum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ (hω_X k).symm
  rw [hX'_eq]
  have hdiff_lim : Tendsto (fun n : Fin d → ℕ+ ↦ (boxPartialSum X' n ω - boxPartialSum Y n ω) / a n)
      atTop (𝓝 0) := by
    let B : ℝ := ∑ k ∈ s, |X' k ω - Y k ω|
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop ha_tendsto : Tendsto (fun n ↦ B / a n) atTop (𝓝 0))
        (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (ha_pos n)]
    refine div_le_div_of_nonneg_right ?_ (ha_pos n).le
    rw [boxPartialSum_apply, boxPartialSum_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_of_ne (p := fun k ↦ k ∈ s) fun k _ hne ↦ by
        by_contra hks; exact hne (by
          dsimp [Y, truncFn]; rw [ite_eq_left_iff.mpr fun h ↦ (h (hs k hks)).elim, sub_self])]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk ↦ (Finset.mem_filter.mp hk).2)
        fun _ _ _ ↦ abs_nonneg _)
  have hmean_lim' : Tendsto (fun n : Fin d → ℕ+ ↦ (∑ k ∈ boxPrefixFinset n, ∫ ω', Y k ω' ∂P) / a n)
      atTop (𝓝 0) :=
    hmean_tendsto.congr fun n ↦
      congrArg (· / a n) (Finset.sum_congr rfl fun k _ ↦ (hY_mean_eq k).symm)
  have hsum_lim := (hdiff_lim.add hω_Z).add hmean_lim'
  simp only [add_zero] at hsum_lim
  refine hsum_lim.congr fun n ↦ ?_
  dsimp only [a]
  rw [← add_div, ← add_div]
  congr 1
  simp only [boxPartialSum_apply, Finset.sum_sub_distrib]
  ring

end Sufficiency

/-! ### 2. Necessity, Full Characterization, and Constant-Mean Form (`\label{thmzwei}`) -/

section NecessityAndCharacterization

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Necessity of the $L^r (\log^+)^{d-1}$ moment condition: if
`boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r) → 0` `P`-almost surely for an i.i.d.
array `{X k}` (`1 ≤ d`, `0 < r`), then `|X₀|^r * (cesaroLogPlus |X₀|)^(d - 1)` is integrable. -/
theorem integrable_rpow_mul_log_of_multiIndex_slln_ae {d : ℕ} {r : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : (Fin d → ℕ+) → Ω → ℝ} {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (hslln : ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
      boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r)) atTop (𝓝 0)) :
    Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident (fun _ ↦ 1)).aemeasurable_snd
  let X' : (Fin d → ℕ+) → Ω → ℝ := fun k ↦ (hident k).aemeasurable_fst.mk (X k)
  have hX'_meas : ∀ k, Measurable (X' k) := fun k ↦ (hident k).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ k, X' k =ᵐ[P] X k := fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk.symm
  have hind' : iIndepFun X' P := hind.congr fun k ↦ (hident k).aemeasurable_fst.ae_eq_mk
  have hident' : ∀ k, IdentDistrib (X' k) X₀ P P := fun k ↦
    (IdentDistrib.of_ae_eq (hX'_meas k).aemeasurable (hX'_ae k)).trans (hident k)
  let a : (Fin d → ℕ+) → ℝ := fun k ↦ (prodPosInt d k : ℝ) ^ (1 / r)
  have ha_pos : ∀ k, 0 < a k := fun k ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (prodPosInt_pos d k)) _
  have hX'_lim : ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦ X' n ω / a n) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hX'_ae, hslln] with ω hω_eq hω_lim
    have hlim' : Tendsto (fun n : Fin d → ℕ+ ↦ boxPartialSum X' n ω / a n) atTop (𝓝 0) :=
      hω_lim.congr fun n ↦ congrArg (· / a n) (by
        rw [boxPartialSum_apply, boxPartialSum_apply]
        exact Finset.sum_congr rfl fun k _ ↦ (hω_eq k).symm)
    have hcorner : ∀ s : Finset (Fin d),
        Tendsto (fun n : Fin d → ℕ+ ↦ cornerBoxSum (fun k ↦ X' k ω) n s / a n) atTop (𝓝 0) := by
      intro s
      let m : (Fin d → ℕ+) → (Fin d → ℕ+) :=
        fun n i ↦ if i ∈ s then ((n i : ℕ) - 2).succPNat else n i
      have hm_atTop : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
        ⟨fun i ↦ ((M i : ℕ) + 1).succPNat, fun n hn i ↦ by
          have hni : (M i : ℕ) + 2 ≤ (n i : ℕ) := by
            have := (PNat.coe_le_coe _ _).mpr (hn i)
            rw [Nat.succPNat_coe] at this; omega
          dsimp only [m]
          split_ifs with hi
          · rw [← PNat.coe_le_coe, Nat.succPNat_coe]; omega
          · exact (PNat.coe_le_coe _ _).mp (by omega)⟩
      have hm_le : ∀ n, m n ≤ n := fun n i ↦ by
        dsimp only [m]
        split_ifs with hi
        · rw [← PNat.coe_le_coe, Nat.succPNat_coe]
          have := (n i).pos; omega
        · exact le_rfl
      have hm_ev : ∀ᶠ n : Fin d → ℕ+ in atTop,
          ‖cornerBoxSum (fun k ↦ X' k ω) n s / a n‖ ≤ |boxPartialSum X' (m n) ω / a (m n)| := by
        filter_upwards [eventually_ge_atTop (fun _ : Fin d ↦ (2 : ℕ+))] with n hn
        have hge2 : ∀ i ∈ s, 2 ≤ (n i : ℕ) := fun i _ ↦ (PNat.coe_le_coe _ _).mpr (hn i)
        have hceq : cornerBoxSum (fun k ↦ X' k ω) n s = boxPartialSum X' (m n) ω := by
          rw [cornerBoxSum_of_two_le _ _ _ hge2, boxPartialSum_apply]
        have ha_mono : a (m n) ≤ a n := Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (prodPosInt_mono (hm_le n))) (one_div_nonneg.mpr hr0.le)
        rw [Real.norm_eq_abs, hceq, abs_div, abs_div, abs_of_pos (ha_pos n),
          abs_of_pos (ha_pos (m n))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (ha_pos (m n)) ha_mono
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa [abs_zero] using (hlim'.comp hm_atTop).abs)
          (.of_forall fun _ ↦ norm_nonneg _) hm_ev
    have hie : (fun n : Fin d → ℕ+ ↦ X' n ω / a n) = fun n ↦
        ∑ s : Finset (Fin d), (-1 : ℝ) ^ s.card * (cornerBoxSum (fun k ↦ X' k ω) n s / a n) :=
      funext fun n ↦ by
        simp_rw [← mul_div_assoc, ← Finset.sum_div, inclusion_exclusion_boxPartialSum]
    rw [hie]
    exact tendsto_finset_sum_zero Finset.univ fun s _ ↦
      by simpa using (tendsto_const_nhds.mul (hcorner s))
  let B : ℕ+ → Set Ω := fun K ↦
    ⋂ n : {n : Fin d → ℕ+ // (fun _ ↦ K) ≤ n}, {ω | |X' n.1 ω| ≤ a n.1}
  have hB_meas : ∀ K : ℕ+, MeasurableSet (B K) := fun K ↦
    MeasurableSet.iInter fun n ↦
      measurableSet_le (continuous_abs.measurable.comp (hX'_meas n.1)) measurable_const
  have hall_B : ∀ᵐ ω ∂P, ω ∈ ⋃ K : ℕ+, B K := by
    filter_upwards [hX'_lim] with ω hω
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let K : ℕ+ := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ M
    refine Set.mem_iUnion.mpr ⟨K, Set.mem_iInter.mpr fun n ↦ ?_⟩
    have hlt := hM n.1 fun i ↦ (Finset.le_sup' M (Finset.mem_univ i)).trans (n.2 i)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ha_pos n.1), div_lt_one (ha_pos n.1)] at hlt
    exact hlt.le
  obtain ⟨K, hK_pos⟩ : ∃ K : ℕ+, 0 < P (B K) := by
    by_contra hzero; push Not at hzero
    have hnot : ∀ᵐ ω ∂P, ω ∉ ⋃ K : ℕ+, B K :=
      compl_mem_ae_iff.mpr (measure_iUnion_null fun K ↦ nonpos_iff_eq_zero.mp (hzero K))
    obtain ⟨_, h1, h2⟩ := (hall_B.and hnot).exists; exact h2 h1
  let E : (Fin d → ℕ+) → Set Ω := fun n ↦ {ω | a n < |X' n ω|}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX'_meas n))
  let φ : (Fin d → ℕ+) → (Fin d → ℕ+) := fun n i ↦ K * n i
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ funext fun i ↦
    PNat.eq (mul_left_cancel₀ K.pos.ne' (congrArg PNat.val (congrFun h i)))
  have hP_union_lt : P (⋃ n : Fin d → ℕ+, E (φ n)) < 1 := by
    refine lt_of_le_of_lt (measure_mono (t := (B K)ᶜ) fun ω hω hBK ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
      have hgt : a (φ n) < |X' (φ n) ω| := hn
      have hle : |X' (φ n) ω| ≤ a (φ n) := Set.mem_iInter.mp hBK
        ⟨φ n, fun i ↦ (PNat.coe_le_coe _ _).mp (Nat.le_mul_of_pos_right _ (n i).pos)⟩
      exact (not_le_of_gt hgt) hle
    · rw [prob_compl_eq_one_sub (hB_meas K)]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hK_pos.ne'
  have hE_indep : iIndepSet (fun n ↦ E (φ n)) P :=
    (iIndepSet_iff_meas_biInter fun n ↦ hE_meas (φ n)).mpr fun s ↦ by
      simpa [E] using (hind'.precomp hφ_inj).measure_inter_preimage_eq_mul s
        (sets := fun n ↦ {y : ℝ | a (φ n) < |y|}) fun _ _ ↦
          measurableSet_lt measurable_const continuous_abs.measurable
  let enum := enumPNatBox hd
  have hsum_φ : Summable (fun n : Fin d → ℕ+ ↦ P.real (E (φ n))) := by
    refine enum.summable_iff.mp ?_
    by_contra hnot
    have h1 := ((iIndepSet_comp_equiv enum).mpr hE_indep).measure_iUnion_eq_one_of_not_summable
      (fun m ↦ hE_meas (φ (enum m))) hnot
    have heq : (⋃ m : ℕ, E (φ (enum m))) = ⋃ n : Fin d → ℕ+, E (φ n) := by
      ext ω; simp only [Set.mem_iUnion]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨enum m, hm⟩, fun ⟨n, hn⟩ ↦ ⟨enum.symm n, by simpa using hn⟩⟩
    exact hP_union_lt.ne (heq ▸ h1)
  let c : ℝ := ((K : ℕ) : ℝ) ^ ((d : ℝ) / r)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (Nat.cast_pos.mpr K.pos) _
  have hsum_scaled : Summable (fun n : Fin d → ℕ+ ↦ P.real {ω | a n < |c⁻¹ * X₀ ω|}) := by
    refine hsum_φ.congr fun n ↦ ?_
    have ha_φ : a (φ n) = c * a n := by
      dsimp [a, φ, c]
      rw [prodPosInt_const_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Nat.cast_pow, ← Real.rpow_natCast ((K : ℕ) : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2; ring
    have h1 : P.real (E (φ n)) = P.real {ω | a (φ n) < |X₀ ω|} := congrArg ENNReal.toReal
      ((hident' (φ n)).measure_mem_eq (isOpen_lt continuous_const continuous_abs).measurableSet)
    rw [h1, ha_φ]
    exact measureReal_congr (.of_forall fun ω ↦ by
      simp only [mem_ofPred_eq, abs_mul, abs_inv, abs_of_pos hc_pos, lt_inv_mul_iff₀ hc_pos])
  exact (integrable_rpow_mul_cesaroLogPlus_const_mul_iff hr0 (inv_ne_zero hc_pos.ne') hX₀_aem).mp
    ((summable_measureReal_prodPosInt_rpow_lt_iff_integrable hd hr0
      (hX₀_aem.const_mul c⁻¹)).mp hsum_scaled)

/-- Necessity of mean zero when `1 ≤ r < 2`: if
`boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r) → 0` `P`-almost surely for an i.i.d.
array `{X k}` (`1 ≤ d`, `1 ≤ r < 2`), then `∫ ω, X₀ ω ∂P = 0`. -/
theorem integral_eq_zero_of_multiIndex_slln_ae {d : ℕ} {r : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : (Fin d → ℕ+) → Ω → ℝ} {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (hslln : ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
      boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r)) atTop (𝓝 0)) :
    ∫ ω, X₀ ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hX₀_aem : AEMeasurable X₀ P := (hident (fun _ ↦ 1)).aemeasurable_snd
  have hmom := integrable_rpow_mul_log_of_multiIndex_slln_ae hd hr0 hident hind hslln
  have hint_1 := integrable_of_integrable_rpow hr1 hX₀_aem
    (integrable_rpow_of_integrable_rpow_mul_log hr0 hX₀_aem hmom)
  let μ : ℝ := ∫ ω, X₀ ω ∂P
  have hslln_sub := multiIndex_slln_ae_of_integrable hd hr0 hr2
    (fun k ↦ (hident k).comp (measurable_id.sub_const μ))
    (hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ)
    ((integrable_rpow_mul_cesaroLogPlus_sub_const_iff hr0 hX₀_aem).mpr hmom)
    fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [integral_sub hint_1 (integrable_const μ), integral_const, smul_eq_mul,
        probReal_univ, one_mul, sub_self]
  have hX_sub : (fun k : Fin d → ℕ+ ↦ (fun x : ℝ ↦ id x - μ) ∘ X k) = fun k ω' ↦ X k ω' - μ := rfl
  rw [hX_sub] at hslln_sub
  obtain ⟨ω, hω, hω_sub⟩ := (hslln.and hslln_sub).exists
  have hsub_lim : Tendsto (fun n : Fin d → ℕ+ ↦
      boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r) -
        boxPartialSum (fun k ω' ↦ X k ω' - μ) n ω / (prodPosInt d n : ℝ) ^ (1 / r))
      atTop (𝓝 0) := by
    simpa only [sub_zero] using hω.sub hω_sub
  have hdiff : Tendsto (fun n : Fin d → ℕ+ ↦ μ * (prodPosInt d n : ℝ) ^ (1 - 1 / r))
      atTop (𝓝 0) := by
    refine hsub_lim.congr fun n ↦ ?_
    rw [boxPartialSum_sub_const, sub_div, sub_sub_cancel, mul_div_assoc]
    nth_rw 1 [← Real.rpow_one (prodPosInt d n : ℝ)]
    rw [← Real.rpow_sub (Nat.cast_pos.mpr (prodPosInt_pos d n))]
  have habs_lim : Tendsto (fun n : Fin d → ℕ+ ↦ |μ * (prodPosInt d n : ℝ) ^ (1 - 1 / r)|)
      atTop (𝓝 0) := by
    simpa only [abs_zero] using hdiff.abs
  have habs_le : |μ| ≤ 0 := ge_of_tendsto habs_lim (.of_forall fun n ↦ by
    have hrpow_ge1 : 1 ≤ (prodPosInt d n : ℝ) ^ (1 - 1 / r) := Real.one_le_rpow
      (by exact_mod_cast one_le_prodPosInt d n)
      (sub_nonneg.mpr (div_le_one_of_le₀ hr1 hr0.le))
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hrpow_ge1)]
    exact le_mul_of_one_le_right (abs_nonneg μ) hrpow_ge1)
  exact abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg μ))

/-- Multi-index Kolmogorov–Marcinkiewicz–Zygmund strong law of large numbers: for `1 ≤ d`,
`0 < r < 2`, and an i.i.d. array `{X k}` with generic variable `X₀`,
`boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r) → 0` `P`-almost surely if and only if
`E[|X₀|^r (log⁺ |X₀|)^(d - 1)] < ∞` and `(1 ≤ r → E[X₀] = 0)`. -/
theorem multiIndex_slln_ae_iff {d : ℕ} {r : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : (Fin d → ℕ+) → Ω → ℝ} {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hr0 : 0 < r) (hr2 : r < 2)
    (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
        boxPartialSum X n ω / (prodPosInt d n : ℝ) ^ (1 / r)) atTop (𝓝 0)) ↔
      Integrable (fun ω ↦ |X₀ ω| ^ r * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P ∧
        (1 ≤ r → ∫ ω, X₀ ω ∂P = 0) :=
  ⟨fun h ↦ ⟨integrable_rpow_mul_log_of_multiIndex_slln_ae hd hr0 hident hind h,
      fun hr1 ↦ integral_eq_zero_of_multiIndex_slln_ae hd hr1 hr2 hident hind h⟩,
    fun ⟨hmom, hmean⟩ ↦ multiIndex_slln_ae_of_integrable hd hr0 hr2 hident hind hmom hmean⟩

/-- Multi-index Kolmogorov strong law with general mean `μ`: for `1 ≤ d` and an i.i.d. array
`{X k}` with generic variable `X₀`,
`boxPartialSum X n ω / (prodPosInt d n : ℝ) → μ` `P`-almost surely if and only if
`E[|X₀| (log⁺ |X₀|)^(d - 1)] < ∞` and `E[X₀] = μ`. -/
theorem multiIndex_slln_ae_const_mean_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : (Fin d → ℕ+) → Ω → ℝ} {X₀ : Ω → ℝ}
    (hd : 1 ≤ d) (hident : ∀ k, IdentDistrib (X k) X₀ P P) (hind : iIndepFun X P)
    (μ : ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
        boxPartialSum X n ω / (prodPosInt d n : ℝ)) atTop (𝓝 μ)) ↔
      Integrable (fun ω ↦ |X₀ ω| * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P ∧
        ∫ ω, X₀ ω ∂P = μ := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hX₀_aem : AEMeasurable X₀ P := (hident (fun _ ↦ 1)).aemeasurable_snd
  have hconv : (∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
        boxPartialSum X n ω / (prodPosInt d n : ℝ)) atTop (𝓝 μ)) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n : Fin d → ℕ+ ↦
        boxPartialSum (fun k ω' ↦ X k ω' - μ) n ω / (prodPosInt d n : ℝ) ^ (1 / (1 : ℝ)))
        atTop (𝓝 0) := by
    refine ⟨fun h ↦ h.mono fun ω hω ↦ ?_, fun h ↦ h.mono fun ω hω ↦ ?_⟩
    · have hsub : Tendsto (fun n : Fin d → ℕ+ ↦
          boxPartialSum X n ω / (prodPosInt d n : ℝ) - μ) atTop (𝓝 0) := by
        simpa only [sub_self] using hω.sub_const μ
      refine hsub.congr fun n ↦ ?_
      have hne : (prodPosInt d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prodPosInt_pos d n).ne'
      simp only [div_one, Real.rpow_one, boxPartialSum_sub_const, sub_div,
        mul_div_cancel_right₀ _ hne]
    · have hadd : Tendsto (fun n : Fin d → ℕ+ ↦
          boxPartialSum (fun k ω' ↦ X k ω' - μ) n ω / (prodPosInt d n : ℝ) ^ (1 / (1 : ℝ)) + μ)
          atTop (𝓝 μ) := by
        simpa only [zero_add] using hω.add_const μ
      refine hadd.congr fun n ↦ ?_
      have hne : (prodPosInt d n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (prodPosInt_pos d n).ne'
      simp only [div_one, Real.rpow_one, boxPartialSum_sub_const, sub_div,
        mul_div_cancel_right₀ _ hne, sub_add_cancel]
  have hiff := multiIndex_slln_ae_iff hd zero_lt_one one_lt_two
    (fun k ↦ (hident k).comp (measurable_id.sub_const μ))
    (hind.comp (fun _ x ↦ x - μ) fun _ ↦ measurable_id.sub_const μ)
  have hX_sub : (fun k : Fin d → ℕ+ ↦ (fun x : ℝ ↦ id x - μ) ∘ X k) = fun k ω' ↦ X k ω' - μ := rfl
  have hX₀_sub : (fun x : ℝ ↦ id x - μ) ∘ X₀ = fun ω ↦ X₀ ω - μ := rfl
  rw [hX_sub, hX₀_sub] at hiff
  rw [hconv, hiff]
  rw [show Integrable (fun ω ↦ |X₀ ω - μ| ^ (1 : ℝ) * (cesaroLogPlus |X₀ ω - μ|) ^ (d - 1)) P ↔
      Integrable (fun ω ↦ |X₀ ω| * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P by
    simpa only [Real.rpow_one] using
      integrable_rpow_mul_cesaroLogPlus_sub_const_iff (d := d) (μ := μ) zero_lt_one hX₀_aem]
  have hint_of : Integrable (fun ω ↦ |X₀ ω| * (cesaroLogPlus |X₀ ω|) ^ (d - 1)) P →
      Integrable X₀ P := fun hmom ↦ integrable_of_integrable_rpow le_rfl hX₀_aem
    (by simpa only [Real.rpow_one] using
      integrable_rpow_of_integrable_rpow_mul_log zero_lt_one hX₀_aem (by simpa using hmom))
  refine ⟨fun ⟨hmom, hm⟩ ↦ ⟨hmom, ?_⟩, fun ⟨hmom, hm⟩ ↦ ⟨hmom, fun _ ↦ ?_⟩⟩
  · have h0 := hm le_rfl
    rwa [integral_sub (hint_of hmom) (integrable_const μ), integral_const, smul_eq_mul,
      probReal_univ, one_mul, sub_eq_zero] at h0
  · rw [integral_sub (hint_of hmom) (integrable_const μ), integral_const, smul_eq_mul,
      probReal_univ, one_mul, hm, sub_self]

end NecessityAndCharacterization

/-! ### 3. Two-Dimensional `(C, 1, 1)` Cesàro Strong Law Bridge (`\label{ces2}`) -/

section CesaroBridge

private def box2OrderIsoProdNat : (Fin 2 → ℕ+) ≃o (ℕ × ℕ) where
  toFun n := ((n 0 : ℕ) - 1, (n 1 : ℕ) - 1)
  invFun p := ![p.1.succPNat, p.2.succPNat]
  left_inv n := by
    ext i; fin_cases i
    · exact PNat.eq (by simp [Nat.sub_add_cancel (n 0).pos])
    · exact PNat.eq (by simp [Nat.sub_add_cancel (n 1).pos])
  right_inv p := by simp
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, Prod.mk_le_mk, Pi.le_def, Fin.forall_fin_two, ← PNat.coe_le_coe]
    have := (a 0).pos; have := (a 1).pos; have := (b 0).pos; have := (b 1).pos
    omega

/-- Two-dimensional `(C, 1, 1)` Cesàro strong law: an i.i.d. random field `X : ℕ × ℕ → Ω → ℝ`
with generic variable `X₀` is almost surely `(C, 1, 1)`-summable to `μ` if and only if
`E[|X₀| log⁺ |X₀|] < ∞` and `E[X₀] = μ`. -/
theorem cesaroMean2D_one_one_tendsto_ae_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ × ℕ → Ω → ℝ} {X₀ : Ω → ℝ}
    (hident : ∀ q, IdentDistrib (X q) X₀ P P) (hind : iIndepFun X P) (μ : ℝ) :
    (∀ᵐ ω ∂P, IsCesaroSummable2D 1 1 (fun q ↦ X q ω) μ) ↔
      Integrable (fun ω ↦ |X₀ ω| * cesaroLogPlus |X₀ ω|) P ∧ ∫ ω, X₀ ω ∂P = μ := by
  let e := box2OrderIsoProdNat
  let X' : (Fin 2 → ℕ+) → Ω → ℝ := fun k ↦ X (e k)
  have hbridge : ∀ ω p, cesaroMean2D 1 1 (fun q ↦ X q ω) p.1 p.2 =
      boxPartialSum X' (e.symm p) ω / (prodPosInt 2 (e.symm p) : ℝ) := by
    intro ω ⟨m, n⟩
    rw [cesaroMean2D_one_param, boxPartialSum_apply]
    have hsum : (∑ k ∈ boxPrefixFinset (e.symm (m, n)), X' k ω) =
        ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (n + 1), X (k, l) ω := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun k _ ↦ e k) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun q hq ↦ ⟨e.symm q, ?_, e.apply_symm_apply q⟩) (fun _ _ ↦ rfl)
      · have hrel : e k ≤ (m, n) :=
          (e.map_rel_iff.mpr (mem_boxPrefixFinset_iff.mp hk)).trans_eq (e.apply_symm_apply (m, n))
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hrel.1),
          Finset.mem_range.mpr (Nat.lt_succ_of_le hrel.2)⟩
      · rw [mem_boxPrefixFinset_iff, ← e.map_rel_iff, e.apply_symm_apply, e.apply_symm_apply]
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
        exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1),
          Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)⟩
    have hprod : (prodPosInt 2 (e.symm (m, n)) : ℝ) = ((m : ℝ) + 1) * ((n : ℝ) + 1) := by
      rw [prodPosInt_def, Fin.prod_univ_two]; simp [e, box2OrderIsoProdNat]
    rw [hsum, hprod]
  have hae_iff : (∀ᵐ ω ∂P, IsCesaroSummable2D 1 1 (fun q ↦ X q ω) μ) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n : Fin 2 → ℕ+ ↦
        boxPartialSum X' n ω / (prodPosInt 2 n : ℝ)) atTop (𝓝 μ) :=
    ⟨fun h ↦ h.mono fun ω hω ↦ ((isCesaroSummable2D_iff ..).mp hω |>.comp e.tendsto_atTop).congr
        fun n ↦ by dsimp only [Function.comp_apply]; rw [hbridge ω (e n), e.symm_apply_apply],
      fun h ↦ h.mono fun ω hω ↦ (isCesaroSummable2D_iff ..).mpr
        ((hω.comp e.symm.tendsto_atTop).congr fun p ↦ (hbridge ω p).symm)⟩
  rw [hae_iff, multiIndex_slln_ae_const_mean_iff (by omega : 1 ≤ 2)
    (fun k ↦ hident (e k)) (hind.precomp e.injective) μ]
  simp only [Nat.add_one_sub_one, pow_one]

end CesaroBridge

end Papers.arxiv_0904_0538
