module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Hyperbolic Divisor-Box Counting and Tail Power Sums on `(Fin d → ℕ+)`

Finite hyperbolic divisor boxes `Papers.«arxiv-0904.0538».boxLeFinset` of positive integer tuples
with coordinate product `Papers.«arxiv-0904.0538».prodPosInt` at most `M`, matching upper and
lower bounds of order `M * (max (log M) 1) ^ (d - 1)`, and dyadic tail bounds of order
`u ^ (1 - p) * (max (log u) 1) ^ (d - 1)` for `∑_{∏ k_i ≥ u} (∏ k_i) ^ (-p)` (`p > 1`).

## Main declarations

* `Papers.«arxiv-0904.0538».prodPosInt`, `Papers.«arxiv-0904.0538».boxLeFinset`,
  `Papers.«arxiv-0904.0538».mem_boxLeFinset_iff`,
  `Papers.«arxiv-0904.0538».card_boxLeFinset_le`,
  `Papers.«arxiv-0904.0538».exists_pos_le_card_boxLeFinset`,
  `Papers.«arxiv-0904.0538».summable_prodPosInt_rpow_neg`,
  `Papers.«arxiv-0904.0538».tsum_prodPosInt_rpow_neg_ge_le`.

## Source correspondence

* Supports multi-index hyperbolic divisor counting in Section 1 (`\label{thmzwei}`) and Section 5
  (`\label{thmas}`) of `arXiv:0904.0538`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset Set
open scoped ENNReal NNReal Topology

/-! ### Divisor-Box Counting and Hyperbolic Tail Power Sums on `(Fin d → ℕ+)` -/

section DivisorBox

/-- Coordinate product `∏ i : Fin d, (k i : ℕ)` of a positive integer tuple `k : Fin d → ℕ+`. -/
def prodPosInt (d : ℕ) (k : Fin d → ℕ+) : ℕ :=
  ∏ i : Fin d, (k i : ℕ)

/-- Unfolding definition of `Papers.«arxiv-0904.0538».prodPosInt`. -/
theorem prodPosInt_def (d : ℕ) (k : Fin d → ℕ+) :
    prodPosInt d k = ∏ i : Fin d, (k i : ℕ) := by rfl

/-- The coordinate product of positive integers is strictly positive. -/
theorem prodPosInt_pos (d : ℕ) (k : Fin d → ℕ+) : 0 < prodPosInt d k :=
  Finset.prod_pos fun i _ ↦ (k i).pos

/-- The coordinate product of positive integers is at least `1`. -/
theorem one_le_prodPosInt (d : ℕ) (k : Fin d → ℕ+) : 1 ≤ prodPosInt d k :=
  prodPosInt_pos d k

/-- Finite hyperbolic divisor box `{k : Fin d → ℕ+ | prodPosInt d k ≤ M}`. -/
def boxLeFinset (d M : ℕ) : Finset (Fin d → ℕ+) :=
  (Fintype.piFinset fun _ : Fin d ↦
    ((Finset.Icc 1 M).subtype fun n : ℕ ↦ 0 < n).map
      ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩).filter
    fun k ↦ prodPosInt d k ≤ M

/-- Unfolding definition of `Papers.«arxiv-0904.0538».boxLeFinset`. -/
theorem boxLeFinset_def (d M : ℕ) :
    boxLeFinset d M =
      (Fintype.piFinset fun _ : Fin d ↦
        ((Finset.Icc 1 M).subtype fun n : ℕ ↦ 0 < n).map
          ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩).filter
        fun k ↦ prodPosInt d k ≤ M := by
  rfl

/-- Membership in `boxLeFinset d M` is equivalent to `prodPosInt d k ≤ M`. -/
@[simp, grind =]
theorem mem_boxLeFinset_iff {d M : ℕ} {k : Fin d → ℕ+} :
    k ∈ boxLeFinset d M ↔ prodPosInt d k ≤ M := by
  rw [boxLeFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hprod ↦ ⟨fun i ↦ ?_, hprod⟩⟩
  rw [Finset.mem_map]
  refine ⟨⟨(k i : ℕ), (k i).pos⟩, Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨(k i).pos, ?_⟩),
    PNat.eq rfl⟩
  exact (Finset.single_le_prod
    (fun j _ ↦ Nat.succ_le_of_lt (k j).pos) (Finset.mem_univ i)).trans hprod

private lemma card_boxLeFinset_one (M : ℕ) : (boxLeFinset 1 M).card = M := by
  let pnatIcc : Finset ℕ+ := ((Finset.Icc 1 M).subtype fun n : ℕ ↦ 0 < n).map
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun _ _ h ↦ Subtype.ext (congrArg PNat.val h)⟩
  have heq : boxLeFinset 1 M =
      pnatIcc.map ⟨fun m (_ : Fin 1) ↦ m, fun _ _ h ↦ congrFun h 0⟩ := by
    ext k
    simp only [mem_boxLeFinset_iff, prodPosInt_def, Fin.prod_univ_one, Finset.mem_map, pnatIcc,
      Finset.mem_subtype, Finset.mem_Icc]
    refine ⟨fun hk ↦ ⟨k 0, ⟨⟨(k 0 : ℕ), (k 0).pos⟩, ⟨(k 0).pos, hk⟩, PNat.eq rfl⟩,
        funext fun i ↦ congrArg k (Subsingleton.elim 0 i)⟩, ?_⟩
    rintro ⟨m, ⟨⟨n, _⟩, ⟨_, hnM⟩, hm_eq⟩, hkm⟩
    have hm_val : (m : ℕ) = n := congrArg PNat.val hm_eq.symm
    have hk0 : (k 0 : ℕ) = (m : ℕ) := congrArg PNat.val (congrFun hkm.symm 0)
    rw [hk0, hm_val]; exact hnM
  rw [heq, Finset.card_map, Finset.card_map]
  have hsub : ((Finset.Icc 1 M).subtype fun n : ℕ ↦ 0 < n).map
        ⟨Subtype.val, Subtype.val_injective⟩ = Finset.Icc 1 M := by
    ext n; simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_Icc,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨m, hm, hmn⟩ ↦ hmn ▸ hm, fun hn ↦ ⟨⟨n, hn.1⟩, hn, rfl⟩⟩
  simpa [Nat.card_Icc] using congrArg Finset.card hsub

private lemma card_boxLeFinset_succ (d M : ℕ) :
    (boxLeFinset (d + 1) M).card = ∑ m ∈ Finset.Icc 1 M, (boxLeFinset d (M / m)).card := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_boxLeFinset_iff, not_le]
    exact fun k ↦ prodPosInt_pos _ k
  · rw [← Finset.card_sigma]
    refine Finset.card_bij (fun k _ ↦ ⟨(k 0 : ℕ), fun i ↦ k i.succ⟩)
      (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_) (fun ⟨m, k'⟩ hmk' ↦ ?_)
    · rw [mem_boxLeFinset_iff, prodPosInt_def, Fin.prod_univ_succ] at hk
      rw [Finset.mem_sigma, Finset.mem_Icc, mem_boxLeFinset_iff, prodPosInt_def]
      refine ⟨⟨(k 0).pos, ?_⟩, (Nat.le_div_iff_mul_le (k 0).pos).mpr (by rwa [mul_comm])⟩
      exact le_trans (Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ ↦ (k i.succ).pos)) hk
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact funext fun i ↦ Fin.cases (PNat.eq h.1) (fun j ↦ congrFun h.2 j) i
    · rw [Finset.mem_sigma, Finset.mem_Icc, mem_boxLeFinset_iff, prodPosInt_def] at hmk'
      let m_pos : ℕ+ := ⟨m, hmk'.1.1⟩
      refine ⟨Fin.cons m_pos k', ?_, ?_⟩
      · rw [mem_boxLeFinset_iff, prodPosInt_def, Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [show (m_pos : ℕ) = m from rfl, mul_comm]
        exact (Nat.le_div_iff_mul_le hmk'.1.1).mp hmk'.2
      · rw [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨rfl, funext fun i ↦ @Fin.cons_succ d (fun _ ↦ ℕ+) m_pos k' i⟩

private lemma harmonic_Icc_le_two_mul_max_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤ 2 * max (Real.log (M : ℝ)) 1 := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hexp := Real.add_one_le_exp (-(1 / ((k : ℝ) + 1)))
    rw [show -((1 : ℝ) / ((k : ℝ) + 1)) + 1 = (k : ℝ) / ((k : ℝ) + 1) by
      field_simp [hk1_pos.ne']; ring] at hexp
    have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) hexp
    rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp] at hlog
    linarith
  have hsum_eq : (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) =
      1 + ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / ((k : ℝ) + 1) := by
    have hIcc : Finset.Icc 1 M =
        insert 1 ((Finset.Ico 1 M).map ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Finset.mem_Ico,
        Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hm1, hmM⟩
        rcases eq_or_lt_of_le hm1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨_, _⟩, rfl⟩)
        · exact ⟨le_rfl, hM⟩
        · omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_map]
    simp [Nat.cast_add, Nat.cast_one]
  have htele : (∑ k ∈ Finset.Ico 1 M, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))) =
      Real.log (M : ℝ) := by
    simpa using Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) hM
  calc (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ))
      = 1 + ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / ((k : ℝ) + 1) := hsum_eq
    _ ≤ 1 + ∑ k ∈ Finset.Ico 1 M, (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) :=
        add_le_add_right (Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1) _
    _ = 1 + Real.log (M : ℝ) := by rw [htele]
    _ ≤ 2 * max (Real.log (M : ℝ)) 1 := by
        linarith [le_max_left (Real.log (M : ℝ)) 1, le_max_right (Real.log (M : ℝ)) 1]

private lemma log_succ_le_harmonic_Icc (K : ℕ) :
    Real.log ((K : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hexp := Real.add_one_le_exp ((1 : ℝ) / (k : ℝ))
    rw [show (1 : ℝ) / (k : ℝ) + 1 = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne']; ring]
      at hexp
    have hlog := Real.log_le_log (by positivity) hexp
    rwa [Real.log_div (by positivity) hk_pos.ne', Real.log_exp] at hlog
  have hIcc : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by ext m; simp
  rw [hIcc, ← show (∑ k ∈ Finset.Ico 1 (K + 1), (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ))) =
      Real.log ((K : ℝ) + 1) by
    simpa [Nat.cast_add, Nat.cast_one] using
      Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (Nat.le_add_left 1 K)]
  exact Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Ico.mp hk).1

/-- **Upper bound on hyperbolic divisor boxes**: for every dimension `d ≥ 1`, there exists `C > 0`
such that `|(boxLeFinset d M)| ≤ C * M * (max (log M) 1) ^ (d - 1)` for all `M ≥ 1`. -/
theorem card_boxLeFinset_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∀ M : ℕ, 1 ≤ M →
      ((boxLeFinset d M).card : ℝ) ≤ C * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (d - 1) := by
  refine Nat.le_induction ?_ ?_ d hd
  · exact ⟨1, zero_lt_one, fun M _ ↦ by simp [card_boxLeFinset_one]⟩
  · intro k _ ⟨C, hC_pos, ih⟩
    refine ⟨2 * C, by positivity, fun M hM ↦ ?_⟩
    have hk_sub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [card_boxLeFinset_succ, Nat.cast_sum, hk_sub, pow_succ]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        ((boxLeFinset k (M / m)).card : ℝ) ≤
          (C * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (k - 1)) * ((1 : ℝ) / (m : ℝ)) := by
      intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      have hdiv_pos : 1 ≤ M / m := Nat.div_pos hmM hm1
      have hdiv_real : ((M / m : ℕ) : ℝ) ≤ (M : ℝ) / (m : ℝ) := Nat.cast_div_le
      have hlog_mono : max (Real.log ((M / m : ℕ) : ℝ)) 1 ≤ max (Real.log (M : ℝ)) 1 :=
        max_le_max_right 1 (Real.log_le_log (Nat.cast_pos.mpr hdiv_pos)
          (Nat.cast_le.mpr (Nat.div_le_self M m)))
      calc ((boxLeFinset k (M / m)).card : ℝ)
          ≤ C * ((M / m : ℕ) : ℝ) * (max (Real.log ((M / m : ℕ) : ℝ)) 1) ^ (k - 1) :=
            ih (M / m) hdiv_pos
        _ ≤ C * ((M : ℝ) / (m : ℝ)) * (max (Real.log (M : ℝ)) 1) ^ (k - 1) := by gcongr
        _ = (C * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (k - 1)) * ((1 : ℝ) / (m : ℝ)) := by
            ring
    calc (∑ m ∈ Finset.Icc 1 M, ((boxLeFinset k (M / m)).card : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 M,
            (C * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (k - 1)) * ((1 : ℝ) / (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (C * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (k - 1)) *
            ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (C * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (k - 1)) *
            (2 * max (Real.log (M : ℝ)) 1) :=
          mul_le_mul_of_nonneg_left (harmonic_Icc_le_two_mul_max_log hM) (by positivity)
      _ = 2 * C * (M : ℝ) * ((max (Real.log (M : ℝ)) 1) ^ (k - 1) *
            max (Real.log (M : ℝ)) 1) := by ring

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h2 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹) hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
    _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
    _ ≤ 2 * 2 := mul_le_mul hhalf hhalf (Real.exp_pos _).le (by norm_num)
    _ = 4 := by norm_num

/-- **Lower bound on hyperbolic divisor boxes**: for every dimension `d ≥ 1`, there exist `c > 0`
and `M₀ ≥ 1` such that `c * M * (max (log M) 1) ^ (d - 1) ≤ |(boxLeFinset d M)|` for all
`M ≥ M₀`. -/
theorem exists_pos_le_card_boxLeFinset {d : ℕ} (hd : 1 ≤ d) :
    ∃ c > 0, ∃ M₀ ≥ 1, ∀ M : ℕ, M₀ ≤ M →
      c * (M : ℝ) * (max (Real.log (M : ℝ)) 1) ^ (d - 1) ≤ ((boxLeFinset d M).card : ℝ) := by
  refine Nat.le_induction ?_ ?_ d hd
  · exact ⟨1, zero_lt_one, 1, le_rfl, fun M _ ↦ by simp [card_boxLeFinset_one]⟩
  · intro k _ ⟨c, hc_pos, M₀, _, ih⟩
    refine ⟨c / (4 * (3 : ℝ) ^ (k - 1)), by positivity,
      max ((M₀ + 4) ^ 2) 100, by omega, fun M hM ↦ ?_⟩
    have hM_100 : 100 ≤ M := (le_max_right _ _).trans hM
    have hM_sq : (M₀ + 4) * (M₀ + 4) ≤ M := by
      simpa only [sq] using (le_max_left _ _).trans hM
    have hsqrt_ge_M0 : M₀ + 4 ≤ Nat.sqrt M := by
      simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt hM_sq
    have hexp1_lt : Real.exp 1 < (M : ℝ) := by
      linarith [exp_one_le_four, show (100 : ℝ) ≤ (M : ℝ) from Nat.cast_le.mpr hM_100]
    have hlogM_gt1 : 1 < Real.log (M : ℝ) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1_lt
    rw [card_boxLeFinset_succ, Nat.cast_sum, show k + 1 - 1 = (k - 1) + 1 by omega,
      pow_succ, max_eq_left hlogM_gt1.le]
    have hsum_restrict : (∑ m ∈ Finset.Icc 1 (Nat.sqrt M), ((boxLeFinset k (M / m)).card : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 M, ((boxLeFinset k (M / m)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sqrt_le_self M))
        fun _ _ _ ↦ Nat.cast_nonneg _
    have hsucc_sqrt_sq : M < (Nat.sqrt M + 1) ^ 2 := by
      simpa only [sq, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt M
    have hterm : ∀ m ∈ Finset.Icc 1 (Nat.sqrt M),
        (c / (2 * (3 : ℝ) ^ (k - 1)) * (M : ℝ) * (Real.log (M : ℝ)) ^ (k - 1)) *
          ((1 : ℝ) / (m : ℝ)) ≤ ((boxLeFinset k (M / m)).card : ℝ) := by
      intro m hm
      obtain ⟨hm1, hm_sqrt⟩ := Finset.mem_Icc.mp hm
      set K : ℕ := M / m
      have hK_ge_sqrt : Nat.sqrt M ≤ K :=
        (Nat.le_div_iff_mul_le hm1).mpr ((Nat.mul_le_mul_left _ hm_sqrt).trans (Nat.sqrt_le M))
      have hK_real_lb : (M : ℝ) / (2 * (m : ℝ)) ≤ (K : ℝ) := by
        have hlt : M < (K + 1) * m := by rw [mul_comm]; exact Nat.lt_mul_div_succ M hm1
        have hcast : (M : ℝ) ≤ 2 * (K : ℝ) * (m : ℝ) := by
          exact_mod_cast hlt.le.trans (Nat.mul_le_mul_right m (by omega : K + 1 ≤ 2 * K))
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        rw [div_le_iff₀ (by positivity)]; linarith
      have hK_cube : (M : ℝ) ≤ (K : ℝ) ^ 3 := by
        have h3 : (Nat.sqrt M + 1) ^ 2 ≤ (2 * K) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h4 : (2 * K) ^ 2 ≤ K ^ 3 := by
          calc (2 * K) ^ 2 = 4 * K ^ 2 := by ring
            _ ≤ K * K ^ 2 := Nat.mul_le_mul_right (K ^ 2) (by omega : 4 ≤ K)
            _ = K ^ 3 := by ring
        exact_mod_cast hsucc_sqrt_sq.le.trans (h3.trans h4)
      have hlogK_lb : Real.log (M : ℝ) / 3 ≤ max (Real.log (K : ℝ)) 1 := by
        have hlog3 : Real.log (M : ℝ) ≤ Real.log ((K : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hK_cube
        rw [Real.log_pow, Nat.cast_ofNat] at hlog3
        exact (by linarith : Real.log (M : ℝ) / 3 ≤ Real.log (K : ℝ)).trans (le_max_left _ 1)
      calc (c / (2 * (3 : ℝ) ^ (k - 1)) * (M : ℝ) * (Real.log (M : ℝ)) ^ (k - 1)) *
            ((1 : ℝ) / (m : ℝ))
          = c * ((M : ℝ) / (2 * (m : ℝ))) * (Real.log (M : ℝ) / 3) ^ (k - 1) := by
              rw [div_pow]; ring
        _ ≤ c * (K : ℝ) * (max (Real.log (K : ℝ)) 1) ^ (k - 1) := by gcongr
        _ ≤ ((boxLeFinset k K).card : ℝ) := ih K (by omega)
    have hharm_lb :
        Real.log (M : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt M), (1 : ℝ) / (m : ℝ) := by
      have hsqrt_real : Real.sqrt (M : ℝ) ≤ (Nat.sqrt M : ℝ) + 1 :=
        (Real.sqrt_le_left (by positivity)).mpr (by exact_mod_cast hsucc_sqrt_sq.le)
      have hlog_sqrt : Real.log (M : ℝ) / 2 ≤ Real.log ((Nat.sqrt M : ℝ) + 1) := by
        rw [← Real.log_sqrt (Nat.cast_nonneg M)]
        exact Real.log_le_log (Real.sqrt_pos.mpr (by positivity)) hsqrt_real
      exact hlog_sqrt.trans (log_succ_le_harmonic_Icc (Nat.sqrt M))
    calc c / (4 * (3 : ℝ) ^ (k - 1)) * (M : ℝ) *
            ((Real.log (M : ℝ)) ^ (k - 1) * Real.log (M : ℝ))
        = (c / (2 * (3 : ℝ) ^ (k - 1)) * (M : ℝ) * (Real.log (M : ℝ)) ^ (k - 1)) *
            (Real.log (M : ℝ) / 2) := by ring
      _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt M),
            (c / (2 * (3 : ℝ) ^ (k - 1)) * (M : ℝ) * (Real.log (M : ℝ)) ^ (k - 1)) *
              ((1 : ℝ) / (m : ℝ)) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hharm_lb (by positivity)
      _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt M), ((boxLeFinset k (M / m)).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, ((boxLeFinset k (M / m)).card : ℝ) := hsum_restrict

/-- **Summability of `(prodPosInt d k) ^ (-p)`**: for every `d : ℕ` and `p > 1`, the
multidimensional Dirichlet-type series `k ↦ (prodPosInt d k : ℝ) ^ (-p)` on `Fin d → ℕ+` is
summable. -/
theorem summable_prodPosInt_rpow_neg {d : ℕ} {p : ℝ} (hp : 1 < p) :
    Summable (fun k : Fin d → ℕ+ ↦ (prodPosInt d k : ℝ) ^ (-p)) := by
  have h1d : Summable (fun m : ℕ+ ↦ ((m : ℕ) : ℝ) ^ (-p)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -p < -1)).comp_injective PNat.coe_injective
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let consEquiv : ℕ+ × (Fin d → ℕ+) ≃ (Fin (d + 1) → ℕ+) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun ⟨m, k'⟩ ↦ by dsimp; rw [Fin.cons_zero, Fin.tail_cons]
        right_inv := fun k ↦ Fin.cons_self_tail k }
    rw [← consEquiv.summable_iff]
    change Summable fun q : ℕ+ × (Fin d → ℕ+) ↦ (prodPosInt (d + 1) (consEquiv q) : ℝ) ^ (-p)
    have hprod_split :
        (fun q : ℕ+ × (Fin d → ℕ+) ↦ (prodPosInt (d + 1) (consEquiv q) : ℝ) ^ (-p)) =
          fun q ↦ ((q.1 : ℕ) : ℝ) ^ (-p) * (prodPosInt d q.2 : ℝ) ^ (-p) := by
      ext ⟨m, k'⟩
      simp only [consEquiv, Equiv.coe_fn_mk, prodPosInt_def, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [hprod_split]
    exact Summable.mul_of_nonneg h1d ih (fun _ ↦ by positivity) (fun _ ↦ by positivity)

/-- **Hyperbolic tail bound for `(prodPosInt d k) ^ (-p)`**: for every `d ≥ 1` and `p > 1`, there
exists `C > 0` such that for all `u ≥ 1`, the tail sum over `prodPosInt d k ≥ u` is bounded by
`C * u ^ (1 - p) * (max (log u) 1) ^ (d - 1)`. -/
theorem tsum_prodPosInt_rpow_neg_ge_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 1 < p) :
    ∃ C > 0, ∀ u : ℝ, 1 ≤ u →
      (∑' k : {k : Fin d → ℕ+ // u ≤ (prodPosInt d k : ℝ)}, (prodPosInt d k.1 : ℝ) ^ (-p)) ≤
        C * u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1) := by
  obtain ⟨C_box, hC_box_pos, hC_box⟩ := card_boxLeFinset_le hd
  let r : ℝ := (2 : ℝ) ^ (1 - p)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos (1 - p)
  have hr_lt_one : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hgeom_sum : Summable (fun j : ℕ ↦ ((j : ℝ) + 2) ^ (d - 1) * r ^ j) := by
    have hshift : Summable (fun m : ℕ ↦ (m : ℝ) ^ (d - 1) * r ^ m) :=
      summable_pow_mul_geometric_of_norm_lt_one (d - 1)
        (by rwa [Real.norm_of_nonneg hr_pos.le])
    refine ((hshift.comp_injective (add_left_injective 2)).mul_right (r ^ 2)⁻¹).congr fun j ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, pow_add]
    field_simp [hr_pos.ne']
  let S_dp : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ (d - 1) * r ^ j
  have hS_nn : 0 ≤ S_dp := tsum_nonneg fun j ↦ by positivity
  refine ⟨2 * C_box * S_dp + 1, by positivity, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  refine Real.tsum_le_of_sum_le (fun _ ↦ by positivity) fun F ↦ ?_
  classical
  have hex_shell : ∀ k : {k : Fin d → ℕ+ // u ≤ (prodPosInt d k : ℝ)},
      ∃ j : ℕ, (prodPosInt d k.1 : ℝ) < (2 : ℝ) ^ (j + 1) * u := fun k ↦ by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((prodPosInt d k.1 : ℝ) / u) one_lt_two
    have hj' : (prodPosInt d k.1 : ℝ) < (2 : ℝ) ^ j * u := (div_lt_iff₀ hu_pos).mp hj
    have h2 : (2 : ℝ) ^ j * u ≤ (2 : ℝ) ^ (j + 1) * u := by
      rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
    exact ⟨j, hj'.trans_le h2⟩
  let shellOf : {k : Fin d → ℕ+ // u ≤ (prodPosInt d k : ℝ)} → ℕ := fun k ↦ Nat.find (hex_shell k)
  have hshell_lt : ∀ k, (prodPosInt d k.1 : ℝ) < (2 : ℝ) ^ (shellOf k + 1) * u :=
    fun k ↦ Nat.find_spec (hex_shell k)
  have hshell_ge : ∀ k, (2 : ℝ) ^ (shellOf k) * u ≤ (prodPosInt d k.1 : ℝ) := fun k ↦ by
    rcases Nat.eq_zero_or_pos (shellOf k) with h0 | hpos
    · rw [h0, pow_zero, one_mul]; exact k.2
    · obtain ⟨j, hj_eq⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hmin := Nat.find_min (hex_shell k) (show j < shellOf k by omega)
      push Not at hmin; rwa [hj_eq]
  let J : ℕ := F.sup shellOf
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (J + 1)) (g := shellOf)
    (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hk)))]
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hshell_bound : ∀ j ∈ Finset.range (J + 1),
      (∑ k ∈ F with shellOf k = j, (prodPosInt d k.1 : ℝ) ^ (-p)) ≤
        (2 * C_box * u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1)) *
          (((j : ℝ) + 2) ^ (d - 1) * r ^ j) := by
    intro j _
    let M_j : ℕ := ⌊(2 : ℝ) ^ (j + 1) * u⌋₊
    have h2ju_ge2 : ((1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) * u := by
      have h2j : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 j)
      rw [Nat.cast_one]; nlinarith
    have hMj_ge1 : 1 ≤ M_j := Nat.le_floor h2ju_ge2
    have hMj_le : (M_j : ℝ) ≤ (2 : ℝ) ^ (j + 1) * u := Nat.floor_le (by positivity)
    have hterm_le : ∀ k ∈ F.filter (fun k ↦ shellOf k = j),
        (prodPosInt d k.1 : ℝ) ^ (-p) ≤ ((2 : ℝ) ^ (-p)) ^ j * u ^ (-p) := by
      intro k hk
      have hlb : (2 : ℝ) ^ j * u ≤ (prodPosInt d k.1 : ℝ) :=
        (Finset.mem_filter.mp hk).2 ▸ hshell_ge k
      have hpos_lhs : 0 < (2 : ℝ) ^ j * u := by positivity
      have hrpow_le : (prodPosInt d k.1 : ℝ) ^ (-p) ≤ ((2 : ℝ) ^ j * u) ^ (-p) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hpos_lhs.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hpos_lhs p)
          (Real.rpow_le_rpow hpos_lhs.le hlb (by linarith))
      rwa [Real.mul_rpow (by positivity) hu_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul two_pos.le, mul_comm (j : ℝ) (-p), Real.rpow_mul two_pos.le,
        Real.rpow_natCast] at hrpow_le
    have hcard_le : (F.filter (fun k ↦ shellOf k = j)).card ≤ (boxLeFinset d M_j).card := by
      refine Finset.card_le_card_of_injOn Subtype.val (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h)
      rw [Finset.mem_coe, mem_boxLeFinset_iff]
      exact Nat.le_floor ((Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2 ▸ (hshell_lt k).le)
    have hlog_Mj : max (Real.log (M_j : ℝ)) 1 ≤ ((j : ℝ) + 2) * max (Real.log u) 1 := by
      have h1 : Real.log (M_j : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1) * u) :=
        Real.log_le_log (Nat.cast_pos.mpr hMj_ge1) hMj_le
      rw [Real.log_mul (by positivity) hu_pos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one] at h1
      have hmax1 : 1 ≤ max (Real.log u) 1 := le_max_right _ _
      have hmaxu : Real.log u ≤ max (Real.log u) 1 := le_max_left _ _
      exact max_le (by nlinarith) (by nlinarith)
    have hr_pow : (2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (-p)) ^ j = 2 * r ^ j := by
      rw [pow_succ', mul_assoc]; congr 1; rw [← mul_pow]; congr 1; dsimp only [r]
      rw [Real.rpow_sub two_pos, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
    have hu_pow : u * u ^ (-p) = u ^ (1 - p) := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    calc (∑ k ∈ F with shellOf k = j, (prodPosInt d k.1 : ℝ) ^ (-p))
        ≤ ∑ _k ∈ F with shellOf _k = j, ((2 : ℝ) ^ (-p)) ^ j * u ^ (-p) :=
          Finset.sum_le_sum hterm_le
      _ = ((F.filter (fun k ↦ shellOf k = j)).card : ℝ) * (((2 : ℝ) ^ (-p)) ^ j * u ^ (-p)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((boxLeFinset d M_j).card : ℝ) * (((2 : ℝ) ^ (-p)) ^ j * u ^ (-p)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by positivity)
      _ ≤ (C_box * (M_j : ℝ) * (max (Real.log (M_j : ℝ)) 1) ^ (d - 1)) *
            (((2 : ℝ) ^ (-p)) ^ j * u ^ (-p)) :=
          mul_le_mul_of_nonneg_right (hC_box M_j hMj_ge1) (by positivity)
      _ ≤ (C_box * ((2 : ℝ) ^ (j + 1) * u) *
            (((j : ℝ) + 2) * max (Real.log u) 1) ^ (d - 1)) *
            (((2 : ℝ) ^ (-p)) ^ j * u ^ (-p)) := by gcongr
      _ = (2 * C_box * u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1)) *
            (((j : ℝ) + 2) ^ (d - 1) * r ^ j) := by
          rw [mul_pow, show C_box * ((2 : ℝ) ^ (j + 1) * u) *
              (((j : ℝ) + 2) ^ (d - 1) * (max (Real.log u) 1) ^ (d - 1)) *
              (((2 : ℝ) ^ (-p)) ^ j * u ^ (-p)) =
            C_box * ((2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (-p)) ^ j) * (u * u ^ (-p)) *
              (max (Real.log u) 1) ^ (d - 1) * ((j : ℝ) + 2) ^ (d - 1) by ring, hr_pow, hu_pow]
          ring
  calc (∑ j ∈ Finset.range (J + 1), ∑ k ∈ F with shellOf k = j, (prodPosInt d k.1 : ℝ) ^ (-p))
      ≤ (2 * C_box * u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1)) *
          ∑ j ∈ Finset.range (J + 1), ((j : ℝ) + 2) ^ (d - 1) * r ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hshell_bound
    _ ≤ (2 * C_box * u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1)) * S_dp :=
        mul_le_mul_of_nonneg_left
          (hgeom_sum.sum_le_tsum (Finset.range (J + 1)) fun j _ ↦ by positivity) (by positivity)
    _ ≤ (2 * C_box * S_dp + 1) * u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1) := by
        nlinarith [show 0 ≤ u ^ (1 - p) * (max (Real.log u) 1) ^ (d - 1) by positivity]

end DivisorBox

end Papers.arxiv_0904_0538
