module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan van Berkel, "On a curious property of
   3435", arXiv:0911.3038 (v1), https://arxiv.org/abs/0911.3038. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_3038.Basic
import Papers.arxiv_0911_3038.Bounds
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Exhaustive Search and Complete Classification for Bases 2 through 10

This module formalizes the exhaustive search section (`content/search.tex`) and Figure 1
(`figure:munchausen`) together with the GAP utility functions `next` and `munchausen` from
`code/OEIS.g` in Daan van Berkel's *On a curious property of 3435* (`arXiv:0911.3038v1`).

## Main declarations

* `Papers.«arxiv-0911.3038».nextDigits`: GAP's `next(coefficients, b)` incrementing a canonical
  little-endian base-`b` digit list by `1`, verified via `ofDigits_nextDigits` and
  `digits_succ_eq_nextDigits`.
* `Papers.«arxiv-0911.3038».munchausenDigits`: GAP's `munchausen(coefficients)` evaluating
  $\sum c_i^{c_i}$.
* `Papers.«arxiv-0911.3038».munchausen_base_two` through
  `Papers.«arxiv-0911.3038».munchausen_base_ten`: exact classifications of all Munchausen numbers in
  bases `2` through `10` (matching Figure 1 and showing `1` and `3435` are the sole decimal
  Munchausen numbers).
* `Papers.«arxiv-0911.3038».munchausen_base_four_symm`: the palindromic digit identity
  `29 = [1, 3, 1]_4` and `55 = [3, 1, 3]_4`.
* `Papers.«arxiv-0911.3038».figure_munchausen_representations`: exact big-endian base-`b` digit
  lists for all entries in Figure 1 (`bases 2..10`).
* `Papers.«arxiv-0911.3038».not_isMunchausen_20082009`: proof that `20082009` is not a decimal
  Munchausen number.

## Source correspondence

* `content/introduction.tex:21-23`: only `1` and `3435` are
  Munchausen numbers in base `10` (`munchausen_base_ten`).
* `content/search.tex:8-34` (`\label{figure:munchausen}`): exact
  list of all Munchausen numbers and base-`b` representations in bases `2` through `10`
  (`munchausen_base_two`..`munchausen_base_ten`, `munchausen_base_four_symm`,
  `figure_munchausen_representations`).
* `content/search.tex:40-44` and `code/OEIS.g`: `next`
  (`nextDigits`, `digits_succ_eq_nextDigits`) and `munchausen` (`munchausenDigits`).
* `content/search.tex:46-47`: concluding question on `20082009`
  (`not_isMunchausen_20082009`).
-/

public section

namespace Papers.arxiv_0911_3038

/-! ### GAP Search Utilities -/

/-- Successor operation on little-endian base-`b` digit lists incrementing the represented natural
number by `1`. -/
def nextDigits (b : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | d :: ds => if d + 1 = b then 0 :: nextDigits b ds else (d + 1) :: ds

/-- Sum of `d ^ d` over a base-`b` digit list (with `0 ^ 0 = 1`). -/
def munchausenDigits (ds : List ℕ) : ℕ :=
  (ds.map fun d ↦ d ^ d).sum

@[simp]
theorem nextDigits_nil (b : ℕ) : nextDigits b [] = [1] := by rw [nextDigits]

@[simp]
theorem nextDigits_cons (b d : ℕ) (ds : List ℕ) :
    nextDigits b (d :: ds) =
      if d + 1 = b then 0 :: nextDigits b ds else (d + 1) :: ds := by
  rw [nextDigits]

@[simp]
theorem munchausenDigits_nil : munchausenDigits [] = 0 := by rw [munchausenDigits]; simp

@[simp]
theorem munchausenDigits_cons (d : ℕ) (ds : List ℕ) :
    munchausenDigits (d :: ds) = d ^ d + munchausenDigits ds := by
  rw [munchausenDigits, List.map_cons, List.sum_cons, munchausenDigits]

/-- `nextDigits b L` preserves `Nat.ofDigits b · = Nat.ofDigits b L + 1`. -/
theorem ofDigits_nextDigits (b : ℕ) (L : List ℕ) :
    Nat.ofDigits b (nextDigits b L) = Nat.ofDigits b L + 1 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [nextDigits_cons]
    split_ifs with h
    · rw [Nat.ofDigits_cons, Nat.ofDigits_cons, ih]
      have hb : b = d + 1 := h.symm
      rw [hb]
      ring
    · rw [Nat.ofDigits_cons, Nat.ofDigits_cons]
      ring

private theorem nextDigits_lt_base {b : ℕ} (hb : 2 ≤ b) {L : List ℕ}
    (hL : ∀ d ∈ L, d < b) : ∀ d ∈ nextDigits b L, d < b := by
  induction L with
  | nil =>
    intro x hx
    simp only [nextDigits_nil, List.mem_singleton] at hx
    omega
  | cons d ds ih =>
    rw [nextDigits_cons]
    split_ifs with h
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem d hy)) x hx
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := hL d List.mem_cons_self
        omega
      · exact hL x (List.mem_cons_of_mem d hx)

private theorem nextDigits_ne_nil (b : ℕ) (L : List ℕ) : nextDigits b L ≠ [] := by
  cases L with
  | nil => simp
  | cons d ds =>
    rw [nextDigits_cons]
    split_ifs <;> simp

private theorem nextDigits_getLast_ne_zero {b : ℕ} {L : List ℕ}
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    (nextDigits b L).getLast (nextDigits_ne_nil b L) ≠ 0 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [nextDigits_cons]
    split_ifs with h
    · have htail : ∀ h' : ds ≠ [], ds.getLast h' ≠ 0 := by
        intro hds
        have h1 := hlast (List.cons_ne_nil d ds)
        simpa [List.getLast_cons hds] using h1
      have hne' : nextDigits b ds ≠ [] := nextDigits_ne_nil b ds
      rw [List.getLast_cons hne']
      exact ih htail
    · cases ds with
      | nil => simp
      | cons e es =>
        have h1 := hlast (List.cons_ne_nil d (e :: es))
        simpa [List.getLast_cons (List.cons_ne_nil e es)] using h1

/-- For every `b ≥ 2` and `n : ℕ`, `nextDigits b (Nat.digits b n) = Nat.digits b (n + 1)`. -/
theorem digits_succ_eq_nextDigits {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    nextDigits b (Nat.digits b n) = Nat.digits b (n + 1) := by
  have hb1 : 1 < b := by omega
  have hlt : ∀ d ∈ nextDigits b (Nat.digits b n), d < b :=
    nextDigits_lt_base hb fun d hd ↦ Nat.digits_lt_base hb1 hd
  have hlast : ∀ h : nextDigits b (Nat.digits b n) ≠ [],
      (nextDigits b (Nat.digits b n)).getLast h ≠ 0 := fun _ ↦
    nextDigits_getLast_ne_zero fun hn ↦ Nat.getLast_digit_ne_zero b
      (Nat.digits_ne_nil_iff_ne_zero.mp hn)
  have hdig := Nat.digits_ofDigits b hb1 (nextDigits b (Nat.digits b n)) hlt hlast
  rw [ofDigits_nextDigits, Nat.ofDigits_digits] at hdig
  exact hdig.symm

/-- For `0 < n`, `munchausenDigits (Nat.digits b n) = munchausenSum b n`. -/
theorem munchausenDigits_digits {b n : ℕ} (hn : 0 < n) :
    munchausenDigits (Nat.digits b n) = munchausenSum b n := by
  rw [munchausenSum_of_pos hn, munchausenDigits]

/-! ### Verified Boolean-Pruned Digit-Multiset Search for Bases 2 through 10 -/

/-- Fast lookup for `d ^ d` on digits `0..9`, reducing in one step in the kernel. -/
private def selfPowFast (d : ℕ) : ℕ :=
  match d with
  | 0 => 1
  | 1 => 1
  | 2 => 4
  | 3 => 27
  | 4 => 256
  | 5 => 3125
  | 6 => 46656
  | 7 => 823543
  | 8 => 16777216
  | 9 => 387420489
  | k => k ^ k

private theorem selfPowFast_eq (d : ℕ) : selfPowFast d = d ^ d := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

/-- Fuel-bounded tail-recursive helper computing `θ_b(n)` directly in `ℕ` for `2 ≤ b` and `n > 0`
(at `n = 0`, returns `0`; with `fuel ≥ n`, terminates structurally on `fuel`). -/
private def fastThetaAux (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, n + 1, acc =>
    let d := (n + 1) % b
    fastThetaAux b fuel ((n + 1) / b) (acc + selfPowFast d)

private theorem fastThetaAux_eq {b : ℕ} (hb : 2 ≤ b) :
    ∀ fuel n acc : ℕ, n ≤ fuel →
      fastThetaAux b fuel n acc = acc + (if n = 0 then 0 else munchausenSum b n)
  | 0, n, acc, hnf => by
    have hn : n = 0 := by omega
    subst hn
    simp [fastThetaAux]
  | fuel + 1, 0, acc, _ => by simp [fastThetaAux]
  | fuel + 1, n + 1, acc, hnf => by
    have hb1 : 1 < b := by omega
    have hdiv_lt : (n + 1) / b < n + 1 := Nat.div_lt_self (Nat.succ_pos n) hb1
    have hdiv_le : (n + 1) / b ≤ fuel := by omega
    rw [fastThetaAux, fastThetaAux_eq hb fuel ((n + 1) / b) _ hdiv_le, selfPowFast_eq]
    have hdig := Nat.digits_of_two_le_of_pos hb (Nat.succ_pos n)
    rcases Nat.eq_zero_or_pos ((n + 1) / b) with h0 | hpos
    · have hdig' : Nat.digits b (n + 1) = [(n + 1) % b] := by
        rw [hdig, h0, Nat.digits_zero]
      rw [h0]
      simp [munchausenSum_of_pos (Nat.succ_pos n), hdig']
    · simp only [Nat.succ_ne_zero, hpos.ne', ↓reduceIte, munchausenSum_of_pos (Nat.succ_pos n),
        munchausenSum_of_pos hpos, hdig, List.map_cons, List.sum_cons, Nat.add_assoc]

private def isMunchausenFast (b n : ℕ) : Bool :=
  0 < n && fastThetaAux b n n 0 == n

private theorem isMunchausenFast_eq_true_iff {b n : ℕ} (hb : 2 ≤ b) :
    isMunchausenFast b n = true ↔ IsMunchausen b n := by
  unfold isMunchausenFast
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨hn, hth⟩
    rw [fastThetaAux_eq hb n n 0 le_rfl, ite_eq_right hn.ne', Nat.zero_add] at hth
    exact isMunchausen_iff.mpr ⟨hb, hth.symm⟩
  · intro h
    refine ⟨h.pos, ?_⟩
    rw [fastThetaAux_eq hb n n 0 le_rfl, ite_eq_right h.pos.ne', Nat.zero_add]
    exact h.eq_munchausenSum.symm

/-- Casting-out-`(b - 1)` congruence: `n % (b - 1) = (Nat.digits b n).sum % (b - 1)`
for `2 ≤ b`. -/
private theorem mod_sub_one_eq_digits_sum_mod {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    n % (b - 1) = (Nat.digits b n).sum % (b - 1) := by
  rcases Nat.eq_or_lt_of_le hb with rfl | hb3
  · simp [Nat.mod_one]
  · have hmod : b % (b - 1) = 1 := by
      nth_rw 1 [show b = (b - 1) + 1 by omega]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    exact Nat.modEq_digits_sum (b - 1) b hmod n

private theorem mod_sub_one_of_add_le {b s dsum k1 rem : ℕ} (hb : 2 ≤ b)
    (hmodeq : s % (b - 1) = (dsum + k1) % (b - 1)) (hk : k1 ≤ rem) :
    (s + (b - 1) - dsum % (b - 1)) % (b - 1) ≤ rem := by
  rcases Nat.eq_or_lt_of_le hb with rfl | hb3
  · simp [Nat.mod_one]
  · have hpos : 0 < b - 1 := by omega
    have hr_lt : dsum % (b - 1) < b - 1 := Nat.mod_lt dsum hpos
    have hrem_eq : (s + (b - 1) - dsum % (b - 1)) % (b - 1) = k1 % (b - 1) := by
      rw [show s + (b - 1) - dsum % (b - 1) = s + (b - 1 - dsum % (b - 1)) by omega]
      rw [← Nat.mod_add_mod, hmodeq, Nat.mod_add_mod]
      have hdm := Nat.div_add_mod dsum (b - 1)
      have hmul : (b - 1) * (dsum / (b - 1) + 1) = (b - 1) * (dsum / (b - 1)) + (b - 1) :=
        Nat.mul_succ _ _
      rw [show dsum + k1 + (b - 1 - dsum % (b - 1)) =
        (b - 1) * (dsum / (b - 1) + 1) + k1 by omega, Nat.mul_add_mod]
    rw [hrem_eq]
    exact le_trans (Nat.mod_le k1 (b - 1)) hk

/-- Leaf check verifying that if `s ∈ [lo, hi]`, passes the `mod (b - 1)` congruence filter
for `rem` remaining digits in `{0, 1}`, and passes `isMunchausenFast b s`, then `s ∈ expected`. -/
private def checkLeaf (b lo hi rem s dsum : ℕ) (expected : List ℕ) : Bool :=
  if lo ≤ s ∧ s ≤ hi then
    if (s + (b - 1) - dsum % (b - 1)) % (b - 1) ≤ rem then
      if isMunchausenFast b s then decide (s ∈ expected) else true
    else true
  else true

/-- Zero-allocation boolean traversal over descending digit multisets of `rem` digits `≤ d`
accumulating `acc` (sum of `x^x`) and `dsum` (sum of `x`). -/
private def searchAtDigitOk (b lo hi d powD : ℕ) (expected : List ℕ)
    (goLower : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, acc, dsum =>
    if lo ≤ acc ∧ acc ≤ hi then
      if acc % (b - 1) == dsum % (b - 1) then
        if isMunchausenFast b acc then decide (acc ∈ expected) else true
      else true
    else true
  | rem + 1, acc, dsum =>
    if acc + (rem + 1) > hi ∨ acc + (rem + 1) * powD < lo then true
    else
      searchAtDigitOk b lo hi d powD expected goLower rem (acc + powD) (dsum + d) &&
        goLower (rem + 1) acc dsum

private def searchDigitsOk (b lo hi : ℕ) (expected : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, rem, acc, dsum => checkLeaf b lo hi rem (acc + rem) dsum expected
  | 1, rem, acc, dsum => checkLeaf b lo hi rem (acc + rem) dsum expected
  | d + 2, rem, acc, dsum =>
    searchAtDigitOk b lo hi (d + 2) (selfPowFast (d + 2)) expected
      (searchDigitsOk b lo hi expected (d + 1)) rem acc dsum

private theorem munchausenDigits_bounds_of_le {ds : List ℕ} {d : ℕ}
    (hle : ∀ x ∈ ds, x ≤ d) :
    ds.length ≤ munchausenDigits ds ∧ munchausenDigits ds ≤ ds.length * d ^ d := by
  induction ds with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ d := hle a List.mem_cons_self
    have iht := ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    have h1a : 1 ≤ a ^ a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · simp
      · exact Nat.one_le_pow _ _ ha0
    have ha_pow : a ^ a ≤ d ^ d := by
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · rcases Nat.eq_zero_or_pos d with rfl | hd0
        · simp
        · simp only [pow_zero]
          exact Nat.one_le_pow _ _ hd0
      · exact (Nat.pow_le_pow_left ha a).trans (Nat.pow_le_pow_right (by omega) ha)
    rw [munchausenDigits_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem munchausenDigits_eq_length_of_le_one {ds : List ℕ}
    (hle : ∀ x ∈ ds, x ≤ 1) : munchausenDigits ds = ds.length := by
  induction ds with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 1 := hle a List.mem_cons_self
    have iht := ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    have ha1 : a ^ a = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;> simp
    rw [munchausenDigits_cons, ha1, iht, List.length_cons]
    omega

private theorem sum_le_length_of_le_one {ds : List ℕ}
    (hle : ∀ x ∈ ds, x ≤ 1) : ds.sum ≤ ds.length := by
  induction ds with
  | nil => simp
  | cons a t ih =>
    have ha : a ≤ 1 := hle a List.mem_cons_self
    have iht := ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    rw [List.sum_cons, List.length_cons]
    omega

private theorem mem_expected_of_checkLeaf {b lo hi rem s dsum : ℕ} {expected : List ℕ}
    (hb : 2 ≤ b) (hchk : checkLeaf b lo hi rem s dsum expected = true)
    (hlo : lo ≤ s) (hhi : s ≤ hi)
    (hmod : ∃ k1 ≤ rem, s % (b - 1) = (dsum + k1) % (b - 1))
    (hm : IsMunchausen b s) :
    s ∈ expected := by
  rcases hmod with ⟨k1, hk1, hmodeq⟩
  have hmod_le := mod_sub_one_of_add_le hb hmodeq hk1
  have hfast := (isMunchausenFast_eq_true_iff hb).mpr hm
  unfold checkLeaf at hchk
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlo, hhi⟩ h)] at hchk
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod_le h)] at hchk
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfast h)] at hchk
  exact decide_eq_true_eq.mp hchk

private theorem mem_expected_of_searchAtDigitOk {b lo hi d : ℕ} (expected : List ℕ)
    (hb : 2 ≤ b) (hd : 2 ≤ d)
    (goLower : ℕ → ℕ → ℕ → Bool)
    (hLower : ∀ rem acc dsum (ds : List ℕ),
      goLower rem acc dsum = true →
      ds.length = rem → ds.Pairwise (· ≥ ·) → (∀ x ∈ ds, x ≤ d - 1) →
      lo ≤ acc + munchausenDigits ds → acc + munchausenDigits ds ≤ hi →
      (acc + munchausenDigits ds) % (b - 1) = (dsum + ds.sum) % (b - 1) →
      IsMunchausen b (acc + munchausenDigits ds) →
      acc + munchausenDigits ds ∈ expected) :
    ∀ rem acc dsum (ds : List ℕ),
      searchAtDigitOk b lo hi d (selfPowFast d) expected goLower rem acc dsum = true →
      ds.length = rem → ds.Pairwise (· ≥ ·) → (∀ x ∈ ds, x ≤ d) →
      lo ≤ acc + munchausenDigits ds → acc + munchausenDigits ds ≤ hi →
      (acc + munchausenDigits ds) % (b - 1) = (dsum + ds.sum) % (b - 1) →
      IsMunchausen b (acc + munchausenDigits ds) →
      acc + munchausenDigits ds ∈ expected
  | 0, acc, dsum, ds, hok, hlen, _, _, hlo, hhi, hmod, hm => by
    have hds : ds = [] := List.eq_nil_of_length_eq_zero hlen
    subst hds
    simp only [munchausenDigits_nil, Nat.add_zero, List.sum_nil] at hlo hhi hmod hm ⊢
    unfold searchAtDigitOk at hok
    have hfast : isMunchausenFast b acc = true := (isMunchausenFast_eq_true_iff hb).mpr hm
    have hbeq : (acc % (b - 1) == dsum % (b - 1)) = true := beq_iff_eq.mpr hmod
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hlo, hhi⟩ h)] at hok
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbeq h)] at hok
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hfast h)] at hok
    exact decide_eq_true_eq.mp hok
  | rem + 1, acc, dsum, ds, hok, hlen, hsort, hle, hlo, hhi, hmod, hm => by
    unfold searchAtDigitOk at hok
    have hbounds := munchausenDigits_bounds_of_le hle
    rw [hlen] at hbounds
    have hpow : selfPowFast d = d ^ d := selfPowFast_eq d
    have hnot_prune : ¬ (acc + (rem + 1) > hi ∨ acc + (rem + 1) * selfPowFast d < lo) := by
      rw [hpow]
      omega
    rw [ite_eq_right hnot_prune] at hok
    simp only [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_left, hok_right⟩
    by_cases hmem : d ∈ ds
    · have hhead : ∃ t, ds = d :: t := by
        cases ds with
        | nil => simp at hmem
        | cons a t =>
          have ha_le : a ≤ d := hle a List.mem_cons_self
          have hge : ∀ y ∈ t, a ≥ y := fun y hy ↦ (List.rel_of_pairwise_cons hsort) hy
          rcases List.mem_cons.mp hmem with rfl | ht
          · exact ⟨t, rfl⟩
          · have ha_eq : a = d := le_antisymm ha_le (hge d ht)
            subst ha_eq
            exact ⟨t, rfl⟩
      rcases hhead with ⟨t, rfl⟩
      have ht_len : t.length = rem := by simpa using hlen
      have ht_sort : t.Pairwise (· ≥ ·) := hsort.tail
      have ht_le : ∀ x ∈ t, x ≤ d := fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)
      have heq_acc : acc + munchausenDigits (d :: t) =
          (acc + selfPowFast d) + munchausenDigits t := by
        rw [munchausenDigits_cons, hpow]
        omega
      have heq_dsum : dsum + (d :: t).sum = (dsum + d) + t.sum := by
        rw [List.sum_cons]
        omega
      rw [heq_acc] at hlo hhi hmod hm ⊢
      rw [heq_dsum] at hmod
      exact mem_expected_of_searchAtDigitOk expected hb hd goLower hLower
        rem (acc + selfPowFast d) (dsum + d) t hok_left ht_len ht_sort ht_le hlo hhi hmod hm
    · have hle' : ∀ x ∈ ds, x ≤ d - 1 := by
        intro x hx
        have hxd := hle x hx
        have hne : x ≠ d := fun h ↦ hmem (h ▸ hx)
        omega
      exact hLower (rem + 1) acc dsum ds hok_right hlen hsort hle' hlo hhi hmod hm

private theorem mem_expected_of_searchDigitsOk {b lo hi : ℕ} (expected : List ℕ) (hb : 2 ≤ b) :
    ∀ d rem acc dsum (ds : List ℕ),
      searchDigitsOk b lo hi expected d rem acc dsum = true →
      ds.length = rem → ds.Pairwise (· ≥ ·) → (∀ x ∈ ds, x ≤ d) →
      lo ≤ acc + munchausenDigits ds → acc + munchausenDigits ds ≤ hi →
      (acc + munchausenDigits ds) % (b - 1) = (dsum + ds.sum) % (b - 1) →
      IsMunchausen b (acc + munchausenDigits ds) →
      acc + munchausenDigits ds ∈ expected
  | 0, rem, acc, dsum, ds, hok, hlen, _, hle, hlo, hhi, hmod, hm => by
    have hsum : munchausenDigits ds = rem := by
      rw [munchausenDigits_eq_length_of_le_one (fun x hx ↦ le_trans (hle x hx) (by decide)), hlen]
    have hdsum : ds.sum ≤ rem := by
      rw [← hlen]
      exact sum_le_length_of_le_one fun x hx ↦ le_trans (hle x hx) (by decide)
    rw [hsum] at hlo hhi hmod hm ⊢
    rw [searchDigitsOk] at hok
    exact mem_expected_of_checkLeaf hb hok hlo hhi ⟨ds.sum, hdsum, hmod⟩ hm
  | 1, rem, acc, dsum, ds, hok, hlen, _, hle, hlo, hhi, hmod, hm => by
    have hsum : munchausenDigits ds = rem := by
      rw [munchausenDigits_eq_length_of_le_one hle, hlen]
    have hdsum : ds.sum ≤ rem := by
      rw [← hlen]
      exact sum_le_length_of_le_one hle
    rw [hsum] at hlo hhi hmod hm ⊢
    rw [searchDigitsOk] at hok
    exact mem_expected_of_checkLeaf hb hok hlo hhi ⟨ds.sum, hdsum, hmod⟩ hm
  | d + 2, rem, acc, dsum, ds, hok, hlen, hsort, hle, hlo, hhi, hmod, hm => by
    rw [searchDigitsOk] at hok
    exact mem_expected_of_searchAtDigitOk expected hb (by omega)
      (searchDigitsOk b lo hi expected (d + 1))
      (fun r a s l h1 h2 h3 h4 ↦
        mem_expected_of_searchDigitsOk expected hb (d + 1) r a s l h1 h2 h3 h4)
      rem acc dsum ds hok hlen hsort hle hlo hhi hmod hm

private def searchLengthOk (b m : ℕ) (expected : List ℕ) : Bool :=
  let lo := b ^ (m - 1)
  let hi := min (b ^ m - 1) (min (2 * b ^ b) (m * (b - 1) ^ (b - 1)))
  searchDigitsOk b lo hi expected (b - 1) m 0 0

private def searchAllLengthsOk (b : ℕ) (expected : List ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 => searchLengthOk b (m + 1) expected && searchAllLengthsOk b expected m

private theorem searchLengthOk_of_searchAllLengthsOk {b : ℕ} {expected : List ℕ} :
    ∀ {mMax m : ℕ}, 1 ≤ m → m ≤ mMax →
      searchAllLengthsOk b expected mMax = true →
      searchLengthOk b m expected = true
  | 0, _, hm1, hmm, _ => by omega
  | mMax + 1, m, hm1, hmm, hok => by
    rw [searchAllLengthsOk, Bool.and_eq_true] at hok
    rcases Nat.eq_or_lt_of_le hmm with rfl | hlt
    · exact hok.1
    · exact searchLengthOk_of_searchAllLengthsOk hm1 (by omega) hok.2

private theorem sum_selfPow_le_length_mul {b : ℕ} (hb : 2 ≤ b) (L : List ℕ)
    (hL : ∀ d ∈ L, d < b) :
    (L.map fun d ↦ d ^ d).sum ≤ L.length * (b - 1) ^ (b - 1) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ^ a ≤ (b - 1) ^ (b - 1) := selfPow_le_of_lt hb (hL a List.mem_cons_self)
    have ht := ih fun x hx ↦ hL x (List.mem_cons_of_mem a hx)
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem mem_expected_of_searchLengthOk {b m n : ℕ} {expected : List ℕ}
    (hb : 2 ≤ b) (hlen : (Nat.digits b n).length = m)
    (hok : searchLengthOk b m expected = true) (hm : IsMunchausen b n) :
    n ∈ expected := by
  have hb1 : 1 < b := by omega
  have hn_pos : 0 < n := hm.pos
  have hdig_ne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn_pos.ne'
  have hm_pos : 0 < m := by
    rw [← hlen]
    exact List.length_pos_of_ne_nil hdig_ne
  have hlo : b ^ (m - 1) ≤ n := (Nat.lt_digits_length_iff hb1 n).mp (by omega)
  have hlt_pow : n < b ^ m := (Nat.digits_length_le_iff hb1 n).mp (by omega)
  have hbound : n ≤ 2 * b ^ b := munchausen_le_two_mul_pow hm
  have htheta_le : n ≤ m * (b - 1) ^ (b - 1) := by
    have hsum := sum_selfPow_le_length_mul hb (Nat.digits b n) fun d hd ↦
      Nat.digits_lt_base hb1 hd
    rw [← munchausenSum_of_pos hn_pos, ← hm.eq_munchausenSum, hlen] at hsum
    exact hsum
  have hhi : n ≤ min (b ^ m - 1) (min (2 * b ^ b) (m * (b - 1) ^ (b - 1))) := by omega
  let ds := (Nat.digits b n).mergeSort (· ≥ ·)
  have hperm : ds.Perm (Nat.digits b n) := List.mergeSort_perm (Nat.digits b n) (· ≥ ·)
  have hsort : ds.Pairwise (· ≥ ·) := List.sortedGE_mergeSort.pairwise
  have hds_len : ds.length = m := by
    rw [hperm.length_eq]
    exact hlen
  have hds_le : ∀ x ∈ ds, x ≤ b - 1 := by
    intro x hx
    have hx' : x ∈ Nat.digits b n := hperm.mem_iff.mp hx
    have := Nat.digits_lt_base hb1 hx'
    omega
  have hds_sum : 0 + munchausenDigits ds = n := by
    rw [Nat.zero_add, munchausenDigits, (hperm.map fun d ↦ d ^ d).sum_eq,
      ← munchausenSum_of_pos hn_pos]
    exact hm.eq_munchausenSum.symm
  have hds_dsum : 0 + ds.sum = (Nat.digits b n).sum := by
    rw [Nat.zero_add]
    exact hperm.sum_eq
  have hmod : (0 + munchausenDigits ds) % (b - 1) = (0 + ds.sum) % (b - 1) := by
    rw [hds_sum, hds_dsum]
    exact mod_sub_one_eq_digits_sum_mod hb n
  rw [← hds_sum]
  exact mem_expected_of_searchDigitsOk expected hb (b - 1) m 0 0 ds hok hds_len hsort hds_le
    (by simpa [hds_sum] using hlo) (by simpa [hds_sum] using hhi)
    hmod (by simpa [hds_sum] using hm)

private theorem isMunchausen_iff_mem_of_complete {b mMax : ℕ} (hb : 2 ≤ b)
    (hmax : 2 * b ^ b < b ^ mMax) (expected : List ℕ)
    (hcomplete : ∀ m, 1 ≤ m → m ≤ mMax → searchLengthOk b m expected = true)
    (hexp : ∀ x ∈ expected, IsMunchausen b x) :
    ∀ n : ℕ, IsMunchausen b n ↔ n ∈ expected := by
  intro n
  refine ⟨fun hm ↦ ?_, fun hx ↦ hexp n hx⟩
  have hn_pos : 0 < n := hm.pos
  have hdig_ne : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn_pos.ne'
  have hm1 : 1 ≤ (Nat.digits b n).length := List.length_pos_of_ne_nil hdig_ne
  have hlt : n < b ^ mMax := lt_of_le_of_lt (munchausen_le_two_mul_pow hm) hmax
  have hm_max : (Nat.digits b n).length ≤ mMax :=
    (Nat.digits_length_le_iff (by omega) n).mpr hlt
  exact mem_expected_of_searchLengthOk hb rfl
    (hcomplete (Nat.digits b n).length hm1 hm_max) hm

private theorem isMunchausen_forall_mem_of_digits {b : ℕ} (hb : 2 ≤ b)
    {expected : List ℕ} (hall : expected.all (isMunchausenFast b) = true) :
    ∀ x ∈ expected, IsMunchausen b x :=
  fun _ hx ↦ (isMunchausenFast_eq_true_iff hb).mp (List.all_eq_true.mp hall _ hx)

/-! ### Complete Classifications for Bases 2 through 10 -/

/-- Exact list of Munchausen numbers in base `2` (`[1, 2]`). -/
theorem munchausen_base_two (n : ℕ) : IsMunchausen 2 n ↔ n ∈ [1, 2] :=
  isMunchausen_iff_mem_of_complete (b := 2) (mMax := 4) (by decide) (by decide) [1, 2]
    (fun _ hm1 hm4 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm4 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

/-- Exact list of Munchausen numbers in base `3` (`[1, 5, 8]`). -/
theorem munchausen_base_three (n : ℕ) : IsMunchausen 3 n ↔ n ∈ [1, 5, 8] :=
  isMunchausen_iff_mem_of_complete (b := 3) (mMax := 4) (by decide) (by decide) [1, 5, 8]
    (fun _ hm1 hm4 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm4 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

/-- Exact list of Munchausen numbers in base `4` (`[1, 29, 55]`). -/
theorem munchausen_base_four (n : ℕ) : IsMunchausen 4 n ↔ n ∈ [1, 29, 55] :=
  isMunchausen_iff_mem_of_complete (b := 4) (mMax := 5) (by decide) (by decide) [1, 29, 55]
    (fun _ hm1 hm5 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm5 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

/-- Palindromic digit self-power identities in base `4`:
`29 = [1, 3, 1]_4 = 1^1 + 3^3 + 1^1` and `55 = [3, 1, 3]_4 = 3^3 + 1^1 + 3^3`. -/
theorem munchausen_base_four_symm :
    Nat.digits 4 29 = [1, 3, 1] ∧ Nat.digits 4 55 = [3, 1, 3] ∧
      29 = 1 ^ 1 + 3 ^ 3 + 1 ^ 1 ∧ 55 = 3 ^ 3 + 1 ^ 1 + 3 ^ 3 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> norm_num [Nat.digits_add_two_add_one]

/-- Exact list of Munchausen numbers in base `5` (`[1]`). -/
theorem munchausen_base_five (n : ℕ) : IsMunchausen 5 n ↔ n = 1 := by
  simpa using isMunchausen_iff_mem_of_complete (b := 5) (mMax := 6) (by decide) (by decide) [1]
    (fun _ hm1 hm6 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm6 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

/-- Exact list of Munchausen numbers in base `6` (`[1, 3164, 3416]`). -/
theorem munchausen_base_six (n : ℕ) : IsMunchausen 6 n ↔ n ∈ [1, 3164, 3416] :=
  isMunchausen_iff_mem_of_complete (b := 6) (mMax := 7) (by decide) (by decide)
    [1, 3164, 3416]
    (fun _ hm1 hm7 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm7 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

/-- Exact list of Munchausen numbers in base `7` (`[1, 3665]`). -/
theorem munchausen_base_seven (n : ℕ) : IsMunchausen 7 n ↔ n ∈ [1, 3665] :=
  isMunchausen_iff_mem_of_complete (b := 7) (mMax := 8) (by decide) (by decide)
    [1, 3665]
    (fun _ hm1 hm8 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm8 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

/-- Exact list of Munchausen numbers in base `8` (`[1]`). -/
theorem munchausen_base_eight (n : ℕ) : IsMunchausen 8 n ↔ n = 1 := by
  simpa using isMunchausen_iff_mem_of_complete (b := 8) (mMax := 9) (by decide) (by decide) [1]
    (fun _ hm1 hm9 ↦ searchLengthOk_of_searchAllLengthsOk hm1 hm9 (by decide))
    (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n

private theorem searchLengthOk_base_nine_1_to_7 :
    searchAllLengthsOk 9 [1, 28, 96446, 923362] 7 = true := by decide

private theorem searchLengthOk_base_nine_8 :
    searchLengthOk 9 8 [1, 28, 96446, 923362] = true := by decide

private theorem searchLengthOk_base_nine_9 :
    searchLengthOk 9 9 [1, 28, 96446, 923362] = true := by decide

private theorem searchLengthOk_base_nine_10 :
    searchLengthOk 9 10 [1, 28, 96446, 923362] = true := by decide

/-- Exact list of Munchausen numbers in base `9` (`[1, 28, 96446, 923362]`). -/
theorem munchausen_base_nine (n : ℕ) : IsMunchausen 9 n ↔ n ∈ [1, 28, 96446, 923362] := by
  refine isMunchausen_iff_mem_of_complete (b := 9) (mMax := 10) (by decide) (by decide)
    [1, 28, 96446, 923362] ?_ (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n
  intro m hm1 hm10
  have hcases : m ≤ 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
  rcases hcases with hm7 | rfl | rfl | rfl
  · exact searchLengthOk_of_searchAllLengthsOk hm1 hm7 searchLengthOk_base_nine_1_to_7
  · exact searchLengthOk_base_nine_8
  · exact searchLengthOk_base_nine_9
  · exact searchLengthOk_base_nine_10

private theorem searchLengthOk_base_ten_1_to_7 :
    searchAllLengthsOk 10 [1, 3435] 7 = true := by decide

private theorem searchLengthOk_base_ten_8 :
    searchLengthOk 10 8 [1, 3435] = true := by decide

private theorem searchLengthOk_base_ten_9 :
    searchLengthOk 10 9 [1, 3435] = true := by decide

private theorem searchLengthOk_base_ten_10 :
    searchLengthOk 10 10 [1, 3435] = true := by decide

private theorem searchLengthOk_base_ten_11 :
    searchLengthOk 10 11 [1, 3435] = true := by decide

/-- Exact list of Munchausen numbers in base `10` (`[1, 3435]`), proving that `1` and `3435` are
the sole decimal Munchausen numbers. -/
theorem munchausen_base_ten (n : ℕ) : IsMunchausen 10 n ↔ n = 1 ∨ n = 3435 := by
  have hiff := isMunchausen_iff_mem_of_complete (b := 10) (mMax := 11) (by decide) (by decide)
    [1, 3435] ?_ (isMunchausen_forall_mem_of_digits (by decide) (by decide)) n
  · simpa using hiff
  · intro m hm1 hm11
    have hcases : m ≤ 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
    rcases hcases with hm7 | rfl | rfl | rfl | rfl
    · exact searchLengthOk_of_searchAllLengthsOk hm1 hm7 searchLengthOk_base_ten_1_to_7
    · exact searchLengthOk_base_ten_8
    · exact searchLengthOk_base_ten_9
    · exact searchLengthOk_base_ten_10
    · exact searchLengthOk_base_ten_11

private theorem digits_reverse_eq_of_ofDigits {b n : ℕ} (hb : 2 ≤ b) (L : List ℕ)
    (hne : L ≠ []) (hlt : ∀ d ∈ L.reverse, d < b)
    (hlast : L.reverse.getLast (List.reverse_ne_nil_iff.mpr hne) ≠ 0)
    (hof : Nat.ofDigits b L.reverse = n) :
    (Nat.digits b n).reverse = L := by
  have hdig : Nat.digits b n = L.reverse := by
    rw [← hof]
    exact Nat.digits_ofDigits b (by omega) L.reverse hlt fun _ ↦ hlast
  rw [hdig, List.reverse_reverse]

/-- Exact big-endian base-`b` digit representations of all Munchausen numbers in bases `2`
through `10`. -/
theorem figure_munchausen_representations :
    (∀ b : ℕ, 2 ≤ b → (Nat.digits b 1).reverse = [1]) ∧
      (Nat.digits 2 2).reverse = [1, 0] ∧
      (Nat.digits 3 5).reverse = [1, 2] ∧
      (Nat.digits 3 8).reverse = [2, 2] ∧
      (Nat.digits 4 29).reverse = [1, 3, 1] ∧
      (Nat.digits 4 55).reverse = [3, 1, 3] ∧
      (Nat.digits 6 3164).reverse = [2, 2, 3, 5, 2] ∧
      (Nat.digits 6 3416).reverse = [2, 3, 4, 5, 2] ∧
      (Nat.digits 7 3665).reverse = [1, 3, 4, 5, 4] ∧
      (Nat.digits 9 28).reverse = [3, 1] ∧
      (Nat.digits 9 96446).reverse = [1, 5, 6, 2, 6, 2] ∧
      (Nat.digits 9 923362).reverse = [1, 6, 5, 6, 5, 4, 7] ∧
      (Nat.digits 10 3435).reverse = [3, 4, 3, 5] := by
  refine ⟨fun b hb ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.digits_of_lt b 1 one_ne_zero (by omega), List.reverse_singleton]
  all_goals
    exact digits_reverse_eq_of_ofDigits (by decide) _ (by decide) (by decide) (by decide)
      (by decide)

/-- `20082009` is not a Munchausen number in base `10`. -/
theorem not_isMunchausen_20082009 : ¬ IsMunchausen 10 20082009 := by
  rw [munchausen_base_ten]
  decide

end Papers.arxiv_0911_3038
