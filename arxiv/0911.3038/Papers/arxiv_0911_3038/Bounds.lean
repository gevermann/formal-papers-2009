module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan van Berkel, "On a curious property of
   3435", arXiv:0911.3038 (v1), https://arxiv.org/abs/0911.3038. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_0911_3038.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Upper Bounds and Finiteness of Munchausen Numbers

This module formalizes the analytic inequalities and finiteness proposition from Daan van Berkel's
*On a curious property of 3435* (`arXiv:0911.3038v1`).

Specifically:
1. Monotonicity of $x \mapsto x^x$ on $[\exp(-1), \infty)$ via its derivative $x^x(\log x + 1)$,
   yielding `d ^ d ≤ (b - 1) ^ (b - 1)` for every base-`b` digit `0 ≤ d ≤ b - 1` (using `0^0 = 1`).
2. The upper bound `(Nat.digits b n).length ≤ Real.logb b n + 1` for `2 ≤ b` and `0 < n`, giving
   Lemma 1: `munchausenSum b n ≤ (Real.logb b n + 1) * (b - 1) ^ (b - 1)` for `2 ≤ b` and `0 < n`
   (together with the pure `ℕ`-valued bound `munchausenSum_zero_le_pow` at `n = 0`, where
   $\log_b 0$ is undefined).
3. Monotonicity of $x \mapsto x / \log_b x$ on $(\exp 1, \infty)$ via its derivative
   $\log b \cdot (\log x - 1) / (\log x)^2$, together with $\log_b 2 + 1 \le 2 \le b = b \log_b b$,
   yielding Lemma 2: `((b - 1 : ℕ) ^ (b - 1) : ℝ) < n / (Real.logb b n + 1)` for `2 ≤ b` and
   `2 * b ^ b < n`.
4. Combining Lemmas 1 and 2 gives the upper bound `n ≤ 2 * b ^ b` on all base-`b` Munchausen
   numbers, interval membership `IsMunchausen.mem_Icc`, and finiteness (`finite_isMunchausen`,
   `munchausenFinset`).

## Main declarations

* `Papers.«arxiv-0911.3038».munchausenSum_le`: Lemma 1 (`0 < n`, `2 ≤ b`) bounding
  $\theta_b(n) \le (\log_b n + 1)(b - 1)^{b - 1}$, paired with `munchausenSum_zero_le_pow` for
  `n = 0`.
* `Papers.«arxiv-0911.3038».gt_sub_one_pow_of_two_mul_pow_lt`: Lemma 2 (`2 ≤ b`, `2 * b ^ b < n`)
  showing $(b - 1)^{b - 1} < n / (\log_b n + 1)$.
* `Papers.«arxiv-0911.3038».munchausen_le_two_mul_pow`,
  `Papers.«arxiv-0911.3038».IsMunchausen.mem_Icc`: any base-`b` Munchausen number lies in
  `Set.Icc 1 (2 * b ^ b)`.
* `Papers.«arxiv-0911.3038».finite_isMunchausen`: for every `b : ℕ`, there are only finitely many
  Munchausen numbers in base `b`.
* `Papers.«arxiv-0911.3038».munchausenFinset`: explicit `Finset ℕ` of all Munchausen numbers in
  base `b`.

## Source correspondence

* `content/property.tex:36-58`: Lemma 1 (`munchausenSum_le`,
  `munchausenSum_zero_le_pow`, `strictMonoOn_rpow_self`, `selfPow_le_of_lt`).
* `content/property.tex:60-77`: Lemma 2
  (`gt_sub_one_pow_of_two_mul_pow_lt`, `strictMonoOn_div_logb`).
* `content/property.tex:82-94`: Proposition
  (`munchausen_le_two_mul_pow`, `finite_isMunchausen`).
* `content/search.tex:3-5`: interval $[1, 2b^b]$ containment
  (`IsMunchausen.mem_Icc`).
-/

public section

namespace Papers.arxiv_0911_3038

/-! ### Derivative & Monotonicity of `x ↦ x ^ x` -/

/-- The function `x ↦ x ^ x` has derivative `x ^ x * (Real.log x + 1)` for `0 < x`. -/
theorem hasDerivAt_rpow_self {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ t) (x ^ x * (Real.log x + 1)) x := by
  have h1 := (hasDerivAt_id x).rpow (hasDerivAt_id x) hx
  change HasDerivAt (fun t : ℝ ↦ t ^ t)
    (1 * x * x ^ (x - 1) + 1 * x ^ x * Real.log x) x at h1
  convert h1 using 1
  rw [Real.rpow_sub_one hx.ne']
  field_simp [hx.ne']
  ring

/-- The function `x ↦ x ^ x` is strictly increasing on `Set.Ici (Real.exp (-1))`. -/
theorem strictMonoOn_rpow_self :
    StrictMonoOn (fun t : ℝ ↦ t ^ t) (Set.Ici (Real.exp (-1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · refine continuousOn_id.rpow continuousOn_id fun x hx ↦ Or.inl ?_
    exact ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-1)) hx)
  · intro x hx
    rw [interior_Ici] at hx
    have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hx_pos : 0 < x := lt_trans hexp_pos hx
    rw [(hasDerivAt_rpow_self hx_pos).deriv]
    have hlog : -1 < Real.log x := by
      rw [← Real.log_exp (-1)]
      exact Real.log_lt_log hexp_pos hx
    have hrpow : 0 < x ^ x := Real.rpow_pos_of_pos hx_pos x
    nlinarith

/-- For natural numbers `0 ≤ d < b` (with `2 ≤ b`), `d ^ d ≤ (b - 1) ^ (b - 1)`. -/
theorem selfPow_le_of_lt {b d : ℕ} (hb : 2 ≤ b) (hdb : d < b) :
    d ^ d ≤ (b - 1) ^ (b - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [pow_zero]
    exact Nat.one_le_pow (b - 1) (b - 1) (by omega)
  · have h1le : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdb1 : (d : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_pred_of_lt hdb
    have hexp_lt : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hd_mem : (d : ℝ) ∈ Set.Ici (Real.exp (-1)) :=
      le_trans hexp_lt.le h1le
    have hb_mem : ((b - 1 : ℕ) : ℝ) ∈ Set.Ici (Real.exp (-1)) :=
      le_trans hd_mem hdb1
    have hreal : (d : ℝ) ^ (d : ℝ) ≤ ((b - 1 : ℕ) : ℝ) ^ ((b - 1 : ℕ) : ℝ) :=
      strictMonoOn_rpow_self.monotoneOn hd_mem hb_mem hdb1
    norm_cast at hreal

/-- The number of base-`b` digits of `n > 0` satisfies
`(Nat.digits b n).length ≤ Real.logb b n + 1`. -/
theorem digits_length_le_logb_add_one {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ((Nat.digits b n).length : ℝ) ≤ Real.logb b n + 1 := by
  have hb1 : 1 < b := by omega
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_le : b ^ Nat.log b n ≤ n := Nat.pow_log_le_self b hn.ne'
  have hpow_leR : (b : ℝ) ^ (Nat.log b n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hpow_le
  have hlog_le : (Nat.log b n : ℝ) ≤ Real.logb b n :=
    (Real.le_logb_iff_rpow_le hbR hnR).mpr hpow_leR
  have hlen : (Nat.digits b n).length = Nat.log b n + 1 :=
    Nat.length_digits b n hb1 hn.ne'
  rw [hlen]
  push_cast
  linarith

private theorem list_sum_map_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (hM : ∀ x ∈ l, f x ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha : f a ≤ M := hM a List.mem_cons_self
    have ht : (t.map f).sum ≤ t.length * M := ih fun x hx ↦ hM x (List.mem_cons_of_mem a hx)
    omega

/-- For `2 ≤ b` and `0 < n`, $\theta_b(n) \le (\log_b(n) + 1)(b - 1)^{b - 1}$. Here `0 < n` is
required for $\log_b n$ to be defined, while `munchausenSum b 0 = 1 ≤ (b - 1) ^ (b - 1)` is given
by `munchausenSum_zero_le_pow`. -/
theorem munchausenSum_le {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    (munchausenSum b n : ℝ) ≤ (Real.logb b n + 1) * ((b - 1) ^ (b - 1) : ℕ) := by
  have hsum_nat : munchausenSum b n ≤ (Nat.digits b n).length * (b - 1) ^ (b - 1) := by
    rw [munchausenSum_of_pos hn]
    exact list_sum_map_le_mul (Nat.digits b n) (fun d ↦ d ^ d) ((b - 1) ^ (b - 1)) fun d hd ↦
      selfPow_le_of_lt hb (Nat.digits_lt_base (by omega) hd)
  have hsum_real : (munchausenSum b n : ℝ) ≤
      ((Nat.digits b n).length : ℝ) * (((b - 1) ^ (b - 1) : ℕ) : ℝ) := by
    exact_mod_cast hsum_nat
  have hdig := digits_length_le_logb_add_one hb hn
  have hpow_nn : (0 : ℝ) ≤ (((b - 1) ^ (b - 1) : ℕ) : ℝ) := by positivity
  exact le_trans hsum_real (mul_le_mul_of_nonneg_right hdig hpow_nn)

/-- At `n = 0` and `2 ≤ b`, `munchausenSum b 0 = 1 ≤ (b - 1) ^ (b - 1)`. -/
theorem munchausenSum_zero_le_pow {b : ℕ} (hb : 2 ≤ b) :
    munchausenSum b 0 ≤ (b - 1) ^ (b - 1) := by
  rw [munchausenSum_zero]
  exact Nat.one_le_pow _ _ (by omega)

/-! ### Derivative & Monotonicity of `x ↦ x / log_b x` -/

/-- Derivative of `x ↦ x / Real.logb b x` on `(1, ∞)`. -/
theorem hasDerivAt_div_logb {b x : ℝ} (hb : 1 < b) (hx : 1 < x) :
    HasDerivAt (fun t : ℝ ↦ t / Real.logb b t)
      (Real.log b * ((Real.log x - 1) / (Real.log x) ^ 2)) x := by
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlogx_ne : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hlogb_ne : Real.log b ≠ 0 := ne_of_gt (Real.log_pos hb)
  have hfn : (fun t : ℝ ↦ t / Real.logb b t) = (fun t : ℝ ↦ Real.log b * (t / Real.log t)) := by
    ext t
    rw [Real.logb]
    field_simp
  rw [hfn]
  have hq : HasDerivAt (fun t : ℝ ↦ t / Real.log t)
      ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) x :=
    (hasDerivAt_id x).div (Real.hasDerivAt_log hx_pos.ne') hlogx_ne
  have hq' := hq.const_mul (Real.log b)
  convert hq' using 1
  field_simp [hx_pos.ne', hlogx_ne, hlogb_ne]

/-- For `1 < b`, the function `x ↦ x / Real.logb b x` is strictly increasing on `(exp 1, ∞)`. -/
theorem strictMonoOn_div_logb {b : ℝ} (hb : 1 < b) :
    StrictMonoOn (fun t : ℝ ↦ t / Real.logb b t) (Set.Ioi (Real.exp 1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · refine continuousOn_id.div ?_ ?_
    · refine continuousOn_id.logb ?_
      intro x hx
      exact ne_of_gt (lt_trans (Real.exp_pos 1) hx)
    · intro x hx
      have hx1 : 1 < x := lt_trans (lt_trans one_lt_two Real.exp_one_gt_two) hx
      exact ne_of_gt (Real.logb_pos hb hx1)
  · intro x hx
    rw [interior_Ioi] at hx
    have hx1 : 1 < x := lt_trans (lt_trans one_lt_two Real.exp_one_gt_two) hx
    rw [(hasDerivAt_div_logb hb hx1).deriv]
    have hlogb_pos : 0 < Real.log b := Real.log_pos hb
    have hlogx_sub : 0 < Real.log x - 1 := by
      have h1 : (1 : ℝ) < Real.log x := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hx
      linarith
    have hsq : 0 < (Real.log x) ^ 2 := sq_pos_of_pos (Real.log_pos hx1)
    exact mul_pos hlogb_pos (div_pos hlogx_sub hsq)

/-- Base-logarithm bound `Real.logb b 2 + 1 ≤ b` for `2 ≤ b`. -/
theorem logb_two_add_one_le_base {b : ℕ} (hb : 2 ≤ b) :
    Real.logb b 2 + 1 ≤ b := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : (1 : ℝ) < (b : ℝ) := by linarith
  have hlog2 : Real.logb b 2 ≤ Real.logb b b :=
    Real.logb_le_logb_of_le hb1 zero_lt_two hbR
  have hbb : Real.logb b b = 1 := Real.logb_self_eq_one hb1
  linarith

private theorem exp_one_lt_two_mul_pow {b : ℕ} (hb : 2 ≤ b) :
    Real.exp 1 < 2 * (b : ℝ) ^ b := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h2 : (8 : ℝ) ≤ 2 * (b : ℝ) ^ b := by
    have hp : (2 : ℕ) ^ 2 ≤ b ^ b :=
      (Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right (by omega) hb)
    have hpR : (4 : ℝ) ≤ (b : ℝ) ^ b := by exact_mod_cast hp
    linarith
  linarith

/-- For `2 ≤ b` and `2 * b ^ b < n`, `((b - 1) ^ (b - 1) : ℕ) < n / (Real.logb b n + 1)`. -/
theorem gt_sub_one_pow_of_two_mul_pow_lt {b n : ℕ} (hb : 2 ≤ b) (hn : 2 * b ^ b < n) :
    (((b - 1) ^ (b - 1) : ℕ) : ℝ) < (n : ℝ) / (Real.logb b n + 1) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by positivity
  have hb1 : (1 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hm : (2 * (b : ℝ) ^ b) < (n : ℝ) := by exact_mod_cast hn
  have hexp_m : Real.exp 1 < 2 * (b : ℝ) ^ b := exp_one_lt_two_mul_pow hb
  have hexp_n : Real.exp 1 < (n : ℝ) := lt_trans hexp_m hm
  have hmono := strictMonoOn_div_logb hb1 hexp_m hexp_n hm
  have hlogn_pos : 0 < Real.logb b n :=
    Real.logb_pos hb1 (lt_trans (lt_trans one_lt_two Real.exp_one_gt_two) hexp_n)
  have hlogm_pos : 0 < Real.logb b (2 * (b : ℝ) ^ b) :=
    Real.logb_pos hb1 (lt_trans (lt_trans one_lt_two Real.exp_one_gt_two) hexp_m)
  have hcross : (2 * (b : ℝ) ^ b) * Real.logb b n < (n : ℝ) * Real.logb b (2 * (b : ℝ) ^ b) := by
    exact (div_lt_div_iff₀ hlogm_pos hlogn_pos).mp hmono
  have hstep1 :
      (2 * (b : ℝ) ^ b) / (Real.logb b (2 * (b : ℝ) ^ b) + 1) <
        (n : ℝ) / (Real.logb b n + 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hlog_expand :
      Real.logb b (2 * (b : ℝ) ^ b) = (b : ℝ) * Real.logb b b + Real.logb b 2 := by
    have hpow_ne : ((b : ℝ) ^ b) ≠ 0 := pow_ne_zero b hb0.ne'
    rw [Real.logb_mul two_ne_zero hpow_ne, Real.logb_pow]
    ring
  have hbb : Real.logb b b = 1 := Real.logb_self_eq_one hb1
  have hden_le : Real.logb b (2 * (b : ℝ) ^ b) + 1 ≤ 2 * (b : ℝ) := by
    have h2 : Real.logb b 2 + 1 ≤ (b : ℝ) := logb_two_add_one_le_base hb
    rw [hlog_expand, hbb]
    linarith
  have hstep2 :
      (b : ℝ) ^ (b - 1) ≤ (2 * (b : ℝ) ^ b) / (Real.logb b (2 * (b : ℝ) ^ b) + 1) := by
    have hden_pos : 0 < Real.logb b (2 * (b : ℝ) ^ b) + 1 := by linarith
    have hpow_eq : 2 * (b : ℝ) * (b : ℝ) ^ (b - 1) = 2 * (b : ℝ) ^ b := by
      have hb_pos : 0 < b := by omega
      calc
        2 * (b : ℝ) * (b : ℝ) ^ (b - 1) = 2 * ((b : ℝ) * (b : ℝ) ^ (b - 1)) := by ring
        _ = 2 * (b : ℝ) ^ ((b - 1) + 1) := by rw [pow_succ']
        _ = 2 * (b : ℝ) ^ b := by rw [Nat.sub_add_cancel hb_pos]
    rw [le_div_iff₀ hden_pos]
    calc
      (b : ℝ) ^ (b - 1) * (Real.logb b (2 * (b : ℝ) ^ b) + 1)
          ≤ (b : ℝ) ^ (b - 1) * (2 * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 2 * (b : ℝ) * (b : ℝ) ^ (b - 1) := by ring
      _ = 2 * (b : ℝ) ^ b := hpow_eq
  have hstep3 : (((b - 1) ^ (b - 1) : ℕ) : ℝ) < (b : ℝ) ^ (b - 1) := by
    have hnat : (b - 1) ^ (b - 1) < b ^ (b - 1) := by
      exact Nat.pow_lt_pow_left (by omega) (by omega)
    exact_mod_cast hnat
  exact lt_trans (lt_of_lt_of_le hstep3 hstep2) hstep1

/-! ### Upper Bound and Finiteness Proposition -/

/-- Every Munchausen number `n` in base `b` satisfies `n ≤ 2 * b ^ b`. -/
theorem munchausen_le_two_mul_pow {b n : ℕ} (h : IsMunchausen b n) : n ≤ 2 * b ^ b := by
  by_contra hgt
  have hlt : 2 * b ^ b < n := Nat.lt_of_not_le hgt
  have hpos : 0 < n := h.pos
  have hb : 2 ≤ b := h.two_le
  have hb1 : (1 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  have hn1 : 1 < n := by
    have hp : 4 ≤ b ^ b := (Nat.pow_le_pow_left hb 2).trans (Nat.pow_le_pow_right (by omega) hb)
    omega
  have hlogn_pos : 0 < Real.logb b n := Real.logb_pos hb1 (by exact_mod_cast hn1)
  have hden_pos : 0 < Real.logb b n + 1 := by linarith
  have h1 := munchausenSum_le hb hpos
  rw [← h.eq_munchausenSum] at h1
  have h2 := gt_sub_one_pow_of_two_mul_pow_lt hb hlt
  have h2' : (Real.logb b n + 1) * (((b - 1) ^ (b - 1) : ℕ) : ℝ) < (n : ℝ) := by
    rwa [lt_div_iff₀' hden_pos] at h2
  linarith

/-- Every Munchausen number `n` in base `b` lies in the interval `Set.Icc 1 (2 * b ^ b)`. -/
theorem IsMunchausen.mem_Icc {b n : ℕ} (h : IsMunchausen b n) :
    n ∈ Set.Icc 1 (2 * b ^ b) :=
  ⟨h.pos, munchausen_le_two_mul_pow h⟩

/-- For every base `b`, there are only finitely many Munchausen numbers in base `b`. -/
theorem finite_isMunchausen (b : ℕ) : Set.Finite {n : ℕ | IsMunchausen b n} := by
  refine (Set.finite_le_nat (2 * b ^ b)).subset ?_
  intro n hn
  exact munchausen_le_two_mul_pow hn

/-- The finite set of all Munchausen numbers in base `b`. -/
def munchausenFinset (b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 * b ^ b)).filter (IsMunchausen b)

/-- Membership characterization for `munchausenFinset`. -/
@[simp]
theorem mem_munchausenFinset {b n : ℕ} :
    n ∈ munchausenFinset b ↔ IsMunchausen b n := by
  simp only [munchausenFinset, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨h.mem_Icc, h⟩

end Papers.arxiv_0911_3038
