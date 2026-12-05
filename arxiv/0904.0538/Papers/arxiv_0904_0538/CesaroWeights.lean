module

public import PaperLib.Analysis.DiscreteFractional.CesaroKernel
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Cesàro Coefficients and Truncated Positive Logarithm

Analytic and combinatorial foundations for Cesàro summation (`arXiv:0904.0538`, Sections 1 and 2):

- **Cesàro coefficients** (`Papers.«arxiv-0904.0538».cesaroCoeff`): defined directly from
  `DiscreteFractional.cesaroKernel (α + 1) n`
  (`PaperLib.Analysis.DiscreteFractional.CesaroKernel`),
  reusing its rising-factorial product formula, special values, recurrence, positivity/antitonicity,
  Chu–Vandermonde convolution, Gamma-quotient identity, and inverse cancellation, and extending it
  with asymptotics $A_n^\alpha \sim n^\alpha / \Gamma(\alpha + 1)$, explicit two-sided polynomial
  bounds for $\alpha > -1$, monotonicity of $k \mapsto A_{m - k}^{\alpha - 1} k^\alpha$, inversion
  coefficients $A_n^{-\alpha - 1}$ ($\ell^1$ norm $2$, zero sum), and 1D/2D inversion identities.
- **Truncated positive logarithm** (`Papers.«arxiv-0904.0538».cesaroLogPlus`):
  $\log^+ x = \max\{\log x, 1\}$, monotonicity, subadditivity/rescaling, continuity, measurability,
  and two-sided comparison with $1 + \mathrm{posLog}$.

## Main declarations

* `Papers.«arxiv-0904.0538».cesaroCoeff`,
  `Papers.«arxiv-0904.0538».cesaroCoeff_eq_prod_range`,
  `Papers.«arxiv-0904.0538».cesaroCoeff_eq_gamma_div`,
  `Papers.«arxiv-0904.0538».cesaroCoeff_isEquivalent`,
  `Papers.«arxiv-0904.0538».exists_pos_cesaroCoeff_bounds`,
  `Papers.«arxiv-0904.0538».exists_pos_cesaroCoeff_sub_one_bounds`,
  `Papers.«arxiv-0904.0538».cesaroCoeff_tendsto_atTop`,
  `Papers.«arxiv-0904.0538».cesaroCoeff_sub_one_antitone`,
  `Papers.«arxiv-0904.0538».cesaroCoeff_sub_one_mul_rpow_monotoneOn`,
  `Papers.«arxiv-0904.0538».sum_range_add_one_cesaroCoeff_sub_one`,
  `Papers.«arxiv-0904.0538».sum_cesaroCoeff_neg_sub_one_mul_sub_one`,
  `Papers.«arxiv-0904.0538».summable_abs_cesaroCoeff_neg_sub_one`,
  `Papers.«arxiv-0904.0538».tsum_cesaroCoeff_neg_sub_one_eq_zero`,
  `Papers.«arxiv-0904.0538».cesaro_inversion_1D`,
  `Papers.«arxiv-0904.0538».cesaro_inversion_2D`.
* `Papers.«arxiv-0904.0538».cesaroLogPlus`, `Papers.«arxiv-0904.0538».cesaroLogPlus_mono`,
  `Papers.«arxiv-0904.0538».cesaroLogPlus_mul_le`,
  `Papers.«arxiv-0904.0538».cesaroLogPlus_const_mul_le`,
  `Papers.«arxiv-0904.0538».measurable_cesaroLogPlus`,
  `Papers.«arxiv-0904.0538».cesaroLogPlus_le_one_add_posLog`,
  `Papers.«arxiv-0904.0538».one_add_posLog_le_two_mul_cesaroLogPlus`.

## Source correspondence

Cites `main.tex` (`arXiv:0904.0538`, Sections 1 and 2):
* `\label{ana}` (eq. 1.1) and `\label{ana2}` (eq. 2.2): `cesaroCoeff` and its asymptotics, bounds,
  and inversion identities.
* Section 1 (`\log^+ x = \max\{\log x, 1\}`, line 325): `cesaroLogPlus` and its properties.

## Formalization notes

None in the definitions and identities of this module (see `CesaroMeans.lean` for Definition 1.1).
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Asymptotics
open scoped Topology Nat

/-! ### 1. Cesàro coefficients -/

/-- The Cesàro coefficient $A_n^\alpha = \frac{(\alpha + 1)(\alpha + 2)\cdots(\alpha + n)}{n!}$
for $\alpha \in \mathbb{R}$ and $n \in \mathbb{N}$, with $A_0^\alpha = 1$, defined via
`DiscreteFractional.cesaroKernel (α + 1) n`. -/
noncomputable def cesaroCoeff (α : ℝ) (n : ℕ) : ℝ :=
  DiscreteFractional.cesaroKernel (α + 1) n

/-- Definitional unfolding of `cesaroCoeff` in terms of `DiscreteFractional.cesaroKernel`. -/
theorem cesaroCoeff_def (α : ℝ) (n : ℕ) :
    cesaroCoeff α n = DiscreteFractional.cesaroKernel (α + 1) n := by rfl

/-- Product-range evaluation $A_n^\alpha = \frac{\prod_{j=0}^{n-1} (\alpha + j + 1)}{n!}$. -/
theorem cesaroCoeff_eq_prod_range (α : ℝ) (n : ℕ) :
    cesaroCoeff α n = (∏ j ∈ Finset.range n, (α + (j + 1 : ℝ))) / (n ! : ℝ) := by
  rw [cesaroCoeff_def, DiscreteFractional.cesaroKernel_eq_prod_range]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by ring

@[simp, grind =]
theorem cesaroCoeff_zero (α : ℝ) : cesaroCoeff α 0 = 1 :=
  DiscreteFractional.cesaroKernel_zero_right (α + 1)

/-- Step recurrence $A_{n+1}^\alpha = A_n^\alpha \frac{\alpha + n + 1}{n + 1}$. -/
theorem cesaroCoeff_succ (α : ℝ) (n : ℕ) :
    cesaroCoeff α (n + 1) = cesaroCoeff α n * (α + (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  rw [cesaroCoeff_def, cesaroCoeff_def, DiscreteFractional.cesaroKernel_succ_right]; ring

/-- Value of `cesaroCoeff` at $n = 1$: $A_1^\alpha = \alpha + 1$. -/
theorem cesaroCoeff_one (α : ℝ) : cesaroCoeff α 1 = α + 1 :=
  DiscreteFractional.cesaroKernel_one_right (α + 1)

@[simp, grind =]
theorem cesaroCoeff_zero_param (n : ℕ) : cesaroCoeff 0 n = 1 := by
  simp [cesaroCoeff_def]

@[simp, grind =]
theorem cesaroCoeff_one_param (n : ℕ) : cesaroCoeff 1 n = (n : ℝ) + 1 := by
  simpa [cesaroCoeff_def, show (1 : ℝ) + 1 = 2 by norm_num] using
    DiscreteFractional.cesaroKernel_two_left n

@[simp, grind =]
theorem cesaroCoeff_neg_one_succ (n : ℕ) : cesaroCoeff (-1) (n + 1) = 0 := by
  simp [cesaroCoeff_def]

/-- Characterization of $A_n^{-1}$ as the Kronecker delta at $n = 0$. -/
theorem cesaroCoeff_neg_one (n : ℕ) : cesaroCoeff (-1) n = if n = 0 then 1 else 0 := by
  simp [cesaroCoeff_def]

/-- For $\alpha > -1$, every Cesàro coefficient $A_n^\alpha$ is strictly positive. -/
theorem cesaroCoeff_pos {α : ℝ} (hα : -1 < α) (n : ℕ) : 0 < cesaroCoeff α n :=
  DiscreteFractional.cesaroKernel_pos (by linarith) n

/-- For $\alpha \ge -1$, every Cesàro coefficient $A_n^\alpha$ is nonnegative. -/
theorem cesaroCoeff_nonneg {α : ℝ} (hα : -1 ≤ α) (n : ℕ) : 0 ≤ cesaroCoeff α n :=
  DiscreteFractional.cesaroKernel_nonneg (by linarith) n

/-- For $\alpha > -1$, the Cesàro coefficient $A_n^\alpha$ is nonzero. -/
theorem cesaroCoeff_ne_zero {α : ℝ} (hα : -1 < α) (n : ℕ) : cesaroCoeff α n ≠ 0 :=
  (cesaroCoeff_pos hα n).ne'

/-- For $\alpha \ge 0$, the sequence $n \mapsto A_n^\alpha$ is nondecreasing. -/
theorem cesaroCoeff_monotone {α : ℝ} (hα : 0 ≤ α) : Monotone (cesaroCoeff α) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [cesaroCoeff_succ, le_div_iff₀ (by positivity)]
  have hnn := cesaroCoeff_nonneg (by linarith) n; nlinarith

/-- For $\alpha \ge 0$, every Cesàro coefficient satisfies $1 \le A_n^\alpha$. -/
theorem one_le_cesaroCoeff {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 1 ≤ cesaroCoeff α n :=
  DiscreteFractional.one_le_cesaroKernel (by linarith) n

/-- For $0 \le \alpha \le 1$, the sequence $n \mapsto A_n^{\alpha - 1}$ is nonincreasing. -/
theorem cesaroCoeff_sub_one_antitone {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    Antitone (cesaroCoeff (α - 1)) :=
  antitone_nat_of_succ_le fun n ↦ by
    simpa [cesaroCoeff_def] using DiscreteFractional.cesaroKernel_succ_le_of_le_one hα0 hα1 n

/-- For $0 \le \alpha \le 1$, every weight $A_n^{\alpha - 1}$ satisfies $A_n^{\alpha - 1} \le 1$. -/
theorem cesaroCoeff_sub_one_le_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    cesaroCoeff (α - 1) n ≤ 1 :=
  (cesaroCoeff_sub_one_antitone hα0 hα1 (Nat.zero_le n)).trans_eq (cesaroCoeff_zero _)

/-- For $0 < \alpha \le 1$, the map $k \mapsto A_{m - k}^{\alpha - 1} k^\alpha$ is nondecreasing
on $\{k \in \mathbb{N} \mid k \le m\}$. -/
theorem cesaroCoeff_sub_one_mul_rpow_monotoneOn {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (m : ℕ) :
    MonotoneOn (fun k : ℕ ↦ cesaroCoeff (α - 1) (m - k) * (k : ℝ) ^ α) {k | k ≤ m} := by
  intro k₁ _ k₂ _ hk
  exact mul_le_mul (cesaroCoeff_sub_one_antitone hα0.le hα1 (Nat.sub_le_sub_left hk m))
    (Real.rpow_le_rpow (Nat.cast_nonneg k₁) (Nat.cast_le.mpr hk) hα0.le)
    (Real.rpow_nonneg (Nat.cast_nonneg k₁) α) (cesaroCoeff_nonneg (by linarith) (m - k₂))

/-- For $0 < \alpha \le 1$ and $k \le m$, $A_{m - k}^{\alpha - 1} k^\alpha \le m^\alpha$. -/
theorem cesaroCoeff_sub_one_mul_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {k m : ℕ}
    (hkm : k ≤ m) :
    cesaroCoeff (α - 1) (m - k) * (k : ℝ) ^ α ≤ (m : ℝ) ^ α := by
  simpa using cesaroCoeff_sub_one_mul_rpow_monotoneOn hα0 hα1 m hkm (le_rfl : m ≤ m) hkm

/-- Chu–Vandermonde convolution identity for Cesàro coefficients:
$\sum_{k=0}^n A_k^\alpha A_{n - k}^\beta = A_n^{\alpha + \beta + 1}$ for all
$\alpha, \beta \in \mathbb{R}$. -/
theorem sum_range_add_one_cesaroCoeff_mul (α β : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), cesaroCoeff α k * cesaroCoeff β (n - k)) =
      cesaroCoeff (α + β + 1) n := by
  have h := DiscreteFractional.sum_range_cesaroKernel_mul (β + 1) (α + 1) n
  rw [show (β + 1) + (α + 1) = (α + β + 1) + 1 by ring] at h
  simpa [cesaroCoeff_def, mul_comm] using h

/-- Partition-of-unity sum $\sum_{k=0}^n A_{n - k}^{\alpha - 1} = A_n^\alpha$. -/
theorem sum_range_add_one_cesaroCoeff_sub_one (α : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) (n - k)) = cesaroCoeff α n := by
  simpa [show 0 + (α - 1) + 1 = α by ring] using sum_range_add_one_cesaroCoeff_mul 0 (α - 1) n

/-- Forward-indexed sum $\sum_{k=0}^n A_k^{\alpha - 1} = A_n^\alpha$. -/
theorem sum_range_add_one_cesaroCoeff_sub_one' (α : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), cesaroCoeff (α - 1) k) = cesaroCoeff α n := by
  simpa [cesaroCoeff_def, show (α - 1) + 1 = α by ring] using
    (DiscreteFractional.cesaroKernel_succ_left α n).symm

/-! ### 2. Gamma representation, asymptotics, and inversion coefficients -/

/-- Gamma representation $A_n^\alpha = \frac{\Gamma(n + 1 + \alpha)}{\Gamma(\alpha + 1) n!}$
for $\alpha > -1$. -/
theorem cesaroCoeff_eq_gamma_div {α : ℝ} (hα : -1 < α) (n : ℕ) :
    cesaroCoeff α n = Real.Gamma ((n : ℝ) + 1 + α) / (Real.Gamma (α + 1) * (n ! : ℝ)) := by
  rw [cesaroCoeff_def,
    DiscreteFractional.cesaroKernel_eq_gamma_div_of_pos (by linarith : 0 < α + 1),
    Real.Gamma_nat_eq_factorial]
  congr 2; ring

/-- Asymptotic equivalence $A_n^\alpha \sim \frac{n^\alpha}{\Gamma(\alpha + 1)}$ as $n \to \infty$
for $\alpha > -1$. -/
theorem cesaroCoeff_isEquivalent {α : ℝ} (hα : -1 < α) :
    (fun n : ℕ ↦ cesaroCoeff α n) ~[atTop] fun n ↦ (n : ℝ) ^ α / Real.Gamma (α + 1) := by
  have h := (Real.isEquivalent_Gamma_natCast_add_one_add α).div
    (IsEquivalent.refl (u := fun n : ℕ ↦ Real.Gamma (α + 1) * (n ! : ℝ)) (l := atTop))
  refine (h.congr_left (Eventually.of_forall fun n ↦ (cesaroCoeff_eq_gamma_div hα n).symm))
    |>.congr_right (Eventually.of_forall fun n ↦ ?_)
  have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Pi.div_apply]; field_simp

/-- Explicit global positive polynomial bounds for Cesàro coefficients: for $\alpha > -1$, there
exist constants $0 < c_1 \le c_2$ such that $c_1 n^\alpha \le A_n^\alpha \le c_2 n^\alpha$ for all
$n \ge 1$. -/
theorem exists_pos_cesaroCoeff_bounds {α : ℝ} (hα : -1 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ α ≤ cesaroCoeff α n ∧
        cesaroCoeff α n ≤ c₂ * (n : ℝ) ^ α := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  let L : ℝ := (Real.Gamma (α + 1))⁻¹
  have hL : 0 < L := inv_pos.mpr hΓ
  let g : ℕ → ℝ := fun n ↦ cesaroCoeff α n / (n : ℝ) ^ α
  have hg_pos : ∀ n : ℕ, 1 ≤ n → 0 < g n := fun n hn ↦
    div_pos (cesaroCoeff_pos hα n) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α)
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ α / Real.Gamma (α + 1) ≠ 0 := by
    filter_upwards [Ici_mem_atTop 1] with n hn
    exact div_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α).ne' hΓ.ne'
  have hg_lim : Tendsto g atTop (𝓝 L) := by
    have hmul := ((isEquivalent_iff_tendsto_one hne).mp (cesaroCoeff_isEquivalent hα)).mul_const L
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with n _
    dsimp [g, L]; have hΓ' : Real.Gamma (α + 1) ≠ 0 := hΓ.ne'; field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hg_lim.eventually (Icc_mem_nhds (by linarith : L / 2 < L) (by linarith : L < 2 * L)))
  let S : Finset ℝ := insert (L / 2) ((Finset.Ico 1 N).image g)
  let T : Finset ℝ := insert (2 * L) ((Finset.Ico 1 N).image g)
  let c₁ : ℝ := S.min' (Finset.insert_nonempty _ _)
  let c₂ : ℝ := T.max' (Finset.insert_nonempty _ _)
  have hc₁_pos : 0 < c₁ := by
    rw [Finset.lt_min'_iff]; intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · linarith
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy; exact hg_pos k (Finset.mem_Ico.mp hk).1
  refine ⟨c₁, c₂, hc₁_pos, by
    linarith [Finset.min'_le S _ (Finset.mem_insert_self _ _),
      Finset.le_max' T _ (Finset.mem_insert_self _ _)], fun n hn ↦ ?_⟩
  have hn_rpow : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) α
  have hgn : c₁ ≤ g n ∧ g n ≤ c₂ := by
    rcases lt_or_ge n N with hlt | hge
    · have himg := Finset.mem_image_of_mem g (Finset.mem_Ico.mpr ⟨hn, hlt⟩)
      exact ⟨Finset.min'_le S _ (Finset.mem_insert_of_mem himg),
        Finset.le_max' T _ (Finset.mem_insert_of_mem himg)⟩
    · exact ⟨(Finset.min'_le S _ (Finset.mem_insert_self _ _)).trans (hN n hge).1,
        (hN n hge).2.trans (Finset.le_max' T _ (Finset.mem_insert_self _ _))⟩
  exact ⟨(le_div_iff₀ hn_rpow).mp hgn.1, (div_le_iff₀ hn_rpow).mp hgn.2⟩

/-- Explicit global positive polynomial bounds for $A_n^{\alpha - 1}$ when $\alpha > 0$: there exist
constants $0 < c_1 \le c_2$ with $c_1 n^{\alpha - 1} \le A_n^{\alpha - 1} \le c_2 n^{\alpha - 1}$
for all $n \ge 1$. -/
theorem exists_pos_cesaroCoeff_sub_one_bounds {α : ℝ} (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ (α - 1) ≤ cesaroCoeff (α - 1) n ∧
        cesaroCoeff (α - 1) n ≤ c₂ * (n : ℝ) ^ (α - 1) :=
  exists_pos_cesaroCoeff_bounds (by linarith)

/-- Divergence of $A_n^\alpha \to \infty$ as $n \to \infty$ for $\alpha > 0$. -/
theorem cesaroCoeff_tendsto_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (cesaroCoeff α) atTop atTop := by
  obtain ⟨c₁, _, hc₁, _, hb⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  refine tendsto_atTop_mono' atTop ?_
    (((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁)
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  exact (hb n hn).1

/-- Explicit global positive polynomial bounds for $\sum_{k=1}^n k^{\alpha - 1}$ when $\alpha > 0$:
there exist constants $0 < c_1 \le c_2$ such that
$c_1 n^\alpha \le \sum_{k=1}^n k^{\alpha - 1} \le c_2 n^\alpha$ for all $n \ge 1$. -/
theorem exists_pos_sum_Icc_rpow_sub_one_bounds {α : ℝ} (hα : 0 < α) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ n : ℕ, 1 ≤ n → c₁ * (n : ℝ) ^ α ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (α - 1) ∧
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (α - 1) ≤ c₂ * (n : ℝ) ^ α := by
  obtain ⟨a₁, a₂, ha₁, ha₁₂, ha⟩ := exists_pos_cesaroCoeff_sub_one_bounds hα
  obtain ⟨b₁, b₂, hb₁, _, hb⟩ := exists_pos_cesaroCoeff_bounds (by linarith : -1 < α)
  have ha₂_pos : 0 < 1 + a₂ := by linarith
  refine ⟨b₁ / (1 + a₂), b₂ / a₁, div_pos hb₁ ha₂_pos, ?_, fun n hn ↦ ?_⟩
  · have h1 := (hb 1 le_rfl).1
    have h2 := (hb 1 le_rfl).2
    have ha1 := (ha 1 le_rfl).1
    have ha2 := (ha 1 le_rfl).2
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1 h2 ha1 ha2
    have hces1 : cesaroCoeff α 1 = 1 + cesaroCoeff (α - 1) 1 := by
      rw [cesaroCoeff_one, cesaroCoeff_one]; ring
    rw [div_le_div_iff₀ ha₂_pos ha₁]; nlinarith
  · have hsum_ces : cesaroCoeff α n = 1 + ∑ k ∈ Finset.Icc 1 n, cesaroCoeff (α - 1) k := by
      have hset : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [← sum_range_add_one_cesaroCoeff_sub_one' α n, hset, Finset.sum_insert (by simp),
        cesaroCoeff_zero]
    have hone_le : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (α - 1) := by
      have h1 := Finset.single_le_sum (f := fun k : ℕ ↦ (k : ℝ) ^ (α - 1))
        (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
      simpa using h1
    have hup_ces : ∑ k ∈ Finset.Icc 1 n, cesaroCoeff (α - 1) k ≤
        a₂ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (α - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (ha k (Finset.mem_Icc.mp hk).1).2
    have hlo_ces : a₁ * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (α - 1) ≤
        ∑ k ∈ Finset.Icc 1 n, cesaroCoeff (α - 1) k := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk ↦ (ha k (Finset.mem_Icc.mp hk).1).1
    exact ⟨by rw [div_mul_eq_mul_div, div_le_iff₀ ha₂_pos]; linarith [(hb n hn).1],
      by rw [div_mul_eq_mul_div, le_div_iff₀ ha₁]; linarith [(hb n hn).2]⟩

/-- Binomial convolution identity for Cesàro inversion coefficients: for $k \le m$,
$\sum_{i=0}^{m - k} A_i^{-\alpha - 1} A_{m - k - i}^{\alpha - 1} = \delta_{k, m}$. -/
theorem sum_cesaroCoeff_neg_sub_one_mul_sub_one (α : ℝ) {k m : ℕ} (hkm : k ≤ m) :
    (∑ i ∈ Finset.range (m - k + 1), cesaroCoeff (-α - 1) i * cesaroCoeff (α - 1) (m - k - i)) =
      if k = m then 1 else 0 := by
  have h := DiscreteFractional.sum_range_cesaroKernel_neg_cancel α (m - k)
  simpa [cesaroCoeff_def, show (-α - 1) + 1 = -α by ring, show (α - 1) + 1 = α by ring,
    mul_comm, show m - k = 0 ↔ k = m by omega] using h

/-- For $0 < \alpha \le 1$ and $n \ge 1$, the inversion coefficient $A_n^{-\alpha - 1}$ is
nonpositive. -/
theorem cesaroCoeff_neg_sub_one_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    cesaroCoeff (-α - 1) n ≤ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cesaroCoeff_eq_prod_range, Finset.prod_range_succ']
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ?_ ?_) (Nat.cast_nonneg _)
  · refine Finset.prod_nonneg fun j _ ↦ ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j; push_cast; linarith
  · norm_num; linarith

/-- Partial sum identity for Cesàro inversion coefficients:
$\sum_{i=0}^n A_i^{-\alpha - 1} = A_n^{-\alpha}$. -/
theorem sum_cesaroCoeff_neg_sub_one_eq (α : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), cesaroCoeff (-α - 1) i) = cesaroCoeff (-α) n :=
  sum_range_add_one_cesaroCoeff_sub_one' (-α) n

/-- For $0 < \alpha \le 1$, $A_n^{-\alpha} \to 0$ as $n \to \infty$. -/
theorem tendsto_cesaroCoeff_neg_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Tendsto (cesaroCoeff (-α)) atTop (𝓝 0) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact (cesaroCoeff_neg_one_succ m).symm
  · exact (cesaroCoeff_isEquivalent (by linarith : -1 < -α)).symm.tendsto_nhds <| by
      simpa using ((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).div_const
        (Real.Gamma (-α + 1))

/-- For $0 < \alpha \le 1$, the inversion coefficients satisfy
$\sum_{n=0}^\infty |A_n^{-\alpha - 1}| = 2$. -/
theorem hasSum_abs_cesaroCoeff_neg_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HasSum (fun n ↦ |cesaroCoeff (-α - 1) n|) 2 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ abs_nonneg _), ← tendsto_add_atTop_iff_nat 1]
  have hpart : ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), |cesaroCoeff (-α - 1) i|) =
      2 - cesaroCoeff (-α) n := fun n ↦ by
    have hsum := sum_cesaroCoeff_neg_sub_one_eq α n
    rw [Finset.sum_range_succ', cesaroCoeff_zero] at hsum ⊢
    have habs : (∑ k ∈ Finset.range n, |cesaroCoeff (-α - 1) (k + 1)|) =
        -(∑ k ∈ Finset.range n, cesaroCoeff (-α - 1) (k + 1)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦
        abs_of_nonpos (cesaroCoeff_neg_sub_one_nonpos hα0 hα1 (Nat.succ_pos k))
    rw [abs_one, habs]; linarith
  simp_rw [hpart]
  simpa using tendsto_const_nhds.sub (tendsto_cesaroCoeff_neg_zero hα0 hα1)

/-- For $0 < \alpha \le 1$, the Cesàro inversion coefficients are absolutely summable. -/
theorem summable_abs_cesaroCoeff_neg_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable (fun n ↦ |cesaroCoeff (-α - 1) n|) :=
  (hasSum_abs_cesaroCoeff_neg_sub_one hα0 hα1).summable

/-- For $0 < \alpha \le 1$, the $\ell^1$ norm of the Cesàro inversion coefficients equals $2$. -/
theorem tsum_abs_cesaroCoeff_neg_sub_one_eq_two {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑' n, |cesaroCoeff (-α - 1) n|) = 2 :=
  (hasSum_abs_cesaroCoeff_neg_sub_one hα0 hα1).tsum_eq

/-- For $0 < \alpha \le 1$, the Cesàro inversion series $\sum_{n=0}^\infty A_n^{-\alpha - 1}$ is
summable. -/
theorem summable_cesaroCoeff_neg_sub_one {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Summable (cesaroCoeff (-α - 1)) :=
  (summable_abs_cesaroCoeff_neg_sub_one hα0 hα1).of_abs

/-- For $0 < \alpha \le 1$, the Cesàro inversion coefficients sum to zero:
$\sum_{n=0}^\infty A_n^{-\alpha - 1} = 0$. -/
theorem tsum_cesaroCoeff_neg_sub_one_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑' n, cesaroCoeff (-α - 1) n) = 0 := by
  have h1 : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), cesaroCoeff (-α - 1) i) atTop
      (𝓝 (∑' n, cesaroCoeff (-α - 1) n)) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (summable_cesaroCoeff_neg_sub_one hα0 hα1).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), cesaroCoeff (-α - 1) i) atTop (𝓝 0) := by
    simp_rw [sum_cesaroCoeff_neg_sub_one_eq]; exact tendsto_cesaroCoeff_neg_zero hα0 hα1
  exact tendsto_nhds_unique h1 h2

/-- Algebraic 1D Cesàro inversion: convolving the unnormalized order-$\alpha$ Cesàro sums with
$A_i^{-\alpha - 1}$ recovers $x_n$. -/
theorem cesaro_inversion_1D (α : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), cesaroCoeff (-α - 1) i *
      ∑ k ∈ Finset.range (n - i + 1), cesaroCoeff (α - 1) (n - i - k) * x k) = x n := by
  let term : ℕ → ℕ → ℝ := fun i k ↦ cesaroCoeff (-α - 1) i * cesaroCoeff (α - 1) (n - k - i) * x k
  have hrew : ∀ i ∈ Finset.range (n + 1),
      cesaroCoeff (-α - 1) i *
        (∑ k ∈ Finset.range (n - i + 1), cesaroCoeff (α - 1) (n - i - k) * x k) =
      ∑ k ∈ Finset.range (n + 1), if k ≤ n - i then term i k else 0 := fun i hi ↦ by
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : Finset.range (n - i + 1) = (Finset.range (n + 1)).filter (· ≤ n - i) := by
      ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [Finset.mul_sum, hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · dsimp [term]; rw [show n - i - k = n - k - i by omega, mul_assoc]
    · rfl
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range (n + 1),
      (∑ i ∈ Finset.range (n + 1), if k ≤ n - i then term i k else 0) =
      if k = n then x k else 0 := fun k hk ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcond : ∀ i ∈ Finset.range (n + 1),
        (if k ≤ n - i then term i k else 0) = if i ≤ n - k then term i k else 0 := fun i hi ↦ by
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show k ≤ n - i ↔ i ≤ n - k by omega]
    have hfilt : (Finset.range (n + 1)).filter (· ≤ n - k) = Finset.range (n - k + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter, hfilt]
    dsimp [term]
    rw [← Finset.sum_mul, sum_cesaroCoeff_neg_sub_one_mul_sub_one α hkn]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner]; simp

/-- Algebraic 2D Cesàro inversion: convolving the unnormalized order-$(\alpha, \beta)$ double
Cesàro sums with $A_i^{-\alpha - 1} A_j^{-\beta - 1}$ recovers $x_{m, n}$. -/
theorem cesaro_inversion_2D (α β : ℝ) (x : ℕ × ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1),
      cesaroCoeff (-α - 1) i * cesaroCoeff (-β - 1) j *
        ∑ k ∈ Finset.range (m - i + 1), ∑ l ∈ Finset.range (n - j + 1),
          cesaroCoeff (α - 1) (m - i - k) * cesaroCoeff (β - 1) (n - j - l) * x (k, l)) =
      x (m, n) := by
  let Y : ℕ → ℕ → ℝ := fun u l ↦
    ∑ k ∈ Finset.range (u + 1), cesaroCoeff (α - 1) (u - k) * x (k, l)
  have h1 : ∀ i, (∑ j ∈ Finset.range (n + 1),
      cesaroCoeff (-α - 1) i * cesaroCoeff (-β - 1) j *
        ∑ k ∈ Finset.range (m - i + 1), ∑ l ∈ Finset.range (n - j + 1),
          cesaroCoeff (α - 1) (m - i - k) * cesaroCoeff (β - 1) (n - j - l) * x (k, l)) =
      cesaroCoeff (-α - 1) i * Y (m - i) n := fun i ↦ by
    have hswap : ∀ j, (∑ k ∈ Finset.range (m - i + 1), ∑ l ∈ Finset.range (n - j + 1),
        cesaroCoeff (α - 1) (m - i - k) * cesaroCoeff (β - 1) (n - j - l) * x (k, l)) =
        ∑ l ∈ Finset.range (n - j + 1), cesaroCoeff (β - 1) (n - j - l) * Y (m - i) l := fun j ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hswap, mul_assoc, ← Finset.mul_sum]
    rw [cesaro_inversion_1D β (Y (m - i)) n]
  simp_rw [h1]; exact cesaro_inversion_1D α (fun k ↦ x (k, n)) m

/-! ### 3. Truncated positive logarithm `cesaroLogPlus` -/

/-- The truncated positive logarithm $\log^+ x = \max\{\log x, 1\}$. -/
noncomputable def cesaroLogPlus (x : ℝ) : ℝ := max (Real.log x) 1

/-- Definitional unfolding of `cesaroLogPlus`. -/
theorem cesaroLogPlus_def (x : ℝ) : cesaroLogPlus x = max (Real.log x) 1 := by rfl

@[simp, grind .]
theorem one_le_cesaroLogPlus (x : ℝ) : 1 ≤ cesaroLogPlus x := le_max_right _ _

/-- The truncated positive logarithm is strictly positive everywhere. -/
theorem cesaroLogPlus_pos (x : ℝ) : 0 < cesaroLogPlus x :=
  lt_of_lt_of_le zero_lt_one (one_le_cesaroLogPlus x)

/-- The truncated positive logarithm is nonnegative everywhere. -/
theorem cesaroLogPlus_nonneg (x : ℝ) : 0 ≤ cesaroLogPlus x := (cesaroLogPlus_pos x).le

@[simp, grind =] theorem cesaroLogPlus_zero : cesaroLogPlus 0 = 1 := by simp [cesaroLogPlus]
@[simp, grind =] theorem cesaroLogPlus_one : cesaroLogPlus 1 = 1 := by simp [cesaroLogPlus]
@[simp, grind =] theorem cesaroLogPlus_abs (x : ℝ) : cesaroLogPlus |x| = cesaroLogPlus x := by
  simp [cesaroLogPlus]

/-- For $0 \le x \le 1$, $\log^+ x = 1$. -/
theorem cesaroLogPlus_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : cesaroLogPlus x = 1 :=
  max_eq_right ((Real.log_nonpos hx0 hx1).trans zero_le_one)

/-- `cesaroLogPlus` is nondecreasing on $[0, \infty)$. -/
theorem cesaroLogPlus_mono : MonotoneOn cesaroLogPlus (Set.Ici 0) := by
  intro x hx y _ hxy
  rcases (Set.mem_Ici.mp hx).eq_or_lt with rfl | hx_pos
  · simp
  · exact max_le_max_right 1 (Real.log_le_log hx_pos hxy)

/-- `cesaroLogPlus` is nondecreasing on $(0, \infty)$. -/
theorem cesaroLogPlus_mono_Ioi : MonotoneOn cesaroLogPlus (Set.Ioi 0) :=
  cesaroLogPlus_mono.mono Set.Ioi_subset_Ici_self

@[gcongr]
theorem cesaroLogPlus_le_cesaroLogPlus {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    cesaroLogPlus x ≤ cesaroLogPlus y :=
  cesaroLogPlus_mono hx (hx.trans hxy) hxy

/-- Subadditivity of `cesaroLogPlus` on nonnegative products:
$\log^+(x y) \le \log^+ x + \log^+ y$ for $x, y \ge 0$. -/
theorem cesaroLogPlus_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cesaroLogPlus (x * y) ≤ cesaroLogPlus x + cesaroLogPlus y := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [cesaroLogPlus_nonneg y]
  · rcases hy.eq_or_lt with rfl | hy_pos
    · simp [cesaroLogPlus_nonneg x]
    · rw [cesaroLogPlus_def, Real.log_mul hx_pos.ne' hy_pos.ne']
      refine max_le (add_le_add (le_max_left _ _) (le_max_left _ _)) ?_
      linarith [one_le_cesaroLogPlus x, one_le_cesaroLogPlus y]

/-- Multiplicative constant rescaling bound for `cesaroLogPlus`: for $c, x \ge 0$,
$\log^+(c x) \le (\log^+ c + 1) \log^+ x$. -/
theorem cesaroLogPlus_const_mul_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    cesaroLogPlus (c * x) ≤ (cesaroLogPlus c + 1) * cesaroLogPlus x := by
  refine (cesaroLogPlus_mul_le hc hx).trans ?_
  nlinarith [cesaroLogPlus_nonneg c, one_le_cesaroLogPlus x]

/-- Real-power rescaling bound for `cesaroLogPlus`: for $x \ge 0$ and $r \ge 0$,
$\log^+(x^r) \le \max(r, 1) \log^+ x$. -/
theorem cesaroLogPlus_rpow_le {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) :
    cesaroLogPlus (x ^ r) ≤ max r 1 * cesaroLogPlus x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rcases hr.eq_or_lt with rfl | hr_pos
    · simp
    · rw [Real.zero_rpow hr_pos.ne', cesaroLogPlus_zero, mul_one]; exact le_max_right r 1
  · rw [cesaroLogPlus_def, Real.log_rpow hx_pos]
    refine max_le ((mul_le_mul_of_nonneg_left (le_max_left _ _) hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left r 1) (cesaroLogPlus_nonneg x))) ?_
    simpa using mul_le_mul (le_max_right r 1) (one_le_cesaroLogPlus x) zero_le_one
      (zero_le_one.trans (le_max_right r 1))

/-- `cesaroLogPlus` is continuous on all of $\mathbb{R}$. -/
@[fun_prop] theorem continuous_cesaroLogPlus : Continuous cesaroLogPlus := by
  have h : cesaroLogPlus = fun x ↦ max (Real.posLog x) 1 := by
    ext x; rw [cesaroLogPlus_def, Real.posLog_apply]; grind
  rw [h]; fun_prop

/-- `cesaroLogPlus` is Borel measurable on $\mathbb{R}$. -/
@[fun_prop] theorem measurable_cesaroLogPlus : Measurable cesaroLogPlus :=
  continuous_cesaroLogPlus.measurable

/-- Upper comparison $\max\{\log x, 1\} \le 1 + \max\{0, \log x\}$. -/
theorem cesaroLogPlus_le_one_add_posLog (x : ℝ) : cesaroLogPlus x ≤ 1 + Real.posLog x := by
  rw [cesaroLogPlus_def, Real.posLog_apply]
  exact max_le (by linarith [le_max_right (0 : ℝ) (Real.log x)])
    (by linarith [le_max_left (0 : ℝ) (Real.log x)])

/-- Lower comparison $1 + \max\{0, \log x\} \le 2 \max\{\log x, 1\}$. -/
theorem one_add_posLog_le_two_mul_cesaroLogPlus (x : ℝ) :
    1 + Real.posLog x ≤ 2 * cesaroLogPlus x := by
  have h2 : Real.posLog x ≤ cesaroLogPlus x := max_le (cesaroLogPlus_nonneg x) (le_max_left _ _)
  linarith [one_le_cesaroLogPlus x]


end Papers.arxiv_0904_0538
