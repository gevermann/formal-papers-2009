module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, "Coefficients of cyclotomic
   polynomials", arXiv:0909.0995 (v1), https://arxiv.org/abs/0909.0995. Original paper
   copyright (c) 2009 Pingzhi Yuan, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6; see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.Analysis.SpecialFunctions.LogIntegral
import TauCeti.NumberTheory.Chebotarev.PrimeCounting.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Prime Counting in Arithmetic Progressions and Primes in Open Intervals

This module bridges the progression prime-counting function $\pi(x; m, a)$ (`Nat.primeCountingMod`)
to `TauCeti.primeCount` over $\mathbb{Q}$, derives the quantitative form of Dirichlet's theorem on
primes in coprime arithmetic progressions, and proves that for every $m, t \ge 1$ and real $r > 1$,
every sufficiently large open interval $(n, r n)$ contains at least $t$ primes congruent to $1$
modulo $m$.

## Main declarations

- `Papers.«arxiv-0909.0995».primeCountingMod_eq_ncard`,
  `Papers.«arxiv-0909.0995».primeCountingMod_of_nonneg`,
  `Papers.«arxiv-0909.0995».primeCountingMod_of_lt_two`,
  `Papers.«arxiv-0909.0995».primeCountingMod_ten_four_one`,
  `Papers.«arxiv-0909.0995».primeCountingMod_ten_four_three`,
  `Papers.«arxiv-0909.0995».primeCountingMod_sub_eq_ncard`: exact set-cardinality agreement for all
  $x \in \mathbb{R}$, cutoff evaluations, concrete benchmark checks, and half-open interval
  difference formulas for `Nat.primeCountingMod`.
- `Papers.«arxiv-0909.0995».cast_primeCountingMod_eq_primeCount`: exact identification of
  `(Nat.primeCountingMod x m a)` with `TauCeti.primeCount ℚ` on height-one primes of
  $\mathcal{O}_{\mathbb{Q}}$ of norm congruent to $a$ modulo $m$.
- `Papers.«arxiv-0909.0995».tendsto_primeCountingMod_div`,
  `Papers.«arxiv-0909.0995».primeCountingMod_isEquivalent`: quantitative form of Dirichlet's
  theorem $\pi(x; m, a) \sim x / (\varphi(m) \log x)$ for $m \ge 1$ and $\gcd(a, m) = 1$.
- `Papers.«arxiv-0909.0995».tendsto_primeCountingMod_atTop`,
  `Papers.«arxiv-0909.0995».exists_prime_gt_and_modEq`: divergence of $\pi(x; m, a)$ and existence
  of arbitrarily large primes $p \equiv a \pmod m$ for coprime $a, m$.
- `Papers.«arxiv-0909.0995».exists_ncard_primes_in_Ioo_modEq_one`,
  `Papers.«arxiv-0909.0995».exists_strictMono_primes_in_Ioo_modEq_one`: existence of a threshold
  $N_0$ beyond which $(n, r n)$ contains at least $t$ primes (respectively a strictly increasing
  $t$-tuple of primes) congruent to $1$ modulo $m$.

## Source correspondence

- `arXiv:0909.0995v1`, Section 2, Lemma 2.3 (`main.tex` lines 127–131):
  `Papers.«arxiv-0909.0995».primeCountingMod_eq_ncard`,
  `Papers.«arxiv-0909.0995».cast_primeCountingMod_eq_primeCount`,
  `Papers.«arxiv-0909.0995».tendsto_primeCountingMod_div`,
  `Papers.«arxiv-0909.0995».primeCountingMod_isEquivalent`,
  `Papers.«arxiv-0909.0995».tendsto_primeCountingMod_atTop`,
  `Papers.«arxiv-0909.0995».exists_prime_gt_and_modEq`.
- `arXiv:0909.0995v1`, Section 2, Lemma 2.4 (`main.tex` lines 139–142):
  `Papers.«arxiv-0909.0995».exists_ncard_primes_in_Ioo_modEq_one`,
  `Papers.«arxiv-0909.0995».exists_strictMono_primes_in_Ioo_modEq_one`.
-/

public section

open scoped Asymptotics NumberField

namespace Papers.arxiv_0909_0995

open Nat (primeCountingMod primeCountingMod_def primeCountingMod_mono)

/-! ### Prime counting in arithmetic progressions -/

private lemma finite_setOf_prime_le (x : ℝ) (m a : ℕ) :
    {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a [MOD m]}.Finite := by
  refine (Finset.finite_toSet (Nat.primesLE ⌊max x 0⌋₊)).subset fun p hp ↦ ?_
  rw [Finset.mem_coe, Nat.mem_primesLE]
  refine ⟨Nat.le_floor ?_, hp.1⟩
  exact hp.2.1.trans (le_max_left x 0)

/-- For every real cutoff $x$, `Nat.primeCountingMod x m a` agrees with the cardinality of the set
of primes $p$ satisfying $(p : \mathbb{R}) \le x$ and $p \equiv a \pmod m$. -/
theorem primeCountingMod_eq_ncard (x : ℝ) (m a : ℕ) :
    primeCountingMod x m a = {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a [MOD m]}.ncard := by
  rw [primeCountingMod_def]
  by_cases hx : x < 0
  · rw [Nat.floor_of_nonpos hx.le]
    have hemp : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a [MOD m]} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp hpx
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      linarith
    rw [hemp, Set.ncard_empty]
    simp
  · have hx0 : 0 ≤ x := not_lt.mp hx
    have hset : {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a [MOD m]} =
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ (a : ℤ) [ZMOD (m : ℤ)])) : Set ℕ) := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
        Nat.le_floor_iff hx0, Int.natCast_modEq_iff]
      exact ⟨fun ⟨hp, hpx, hmod⟩ ↦ ⟨⟨hp.one_le, hpx⟩, hp, hmod⟩,
        fun ⟨⟨_, hpx⟩, hp, hmod⟩ ↦ ⟨hp, hpx, hmod⟩⟩
    rw [hset, Set.ncard_coe_finset]

/-- For any real cutoff $x \ge 0$, `Nat.primeCountingMod x m a` counts the primes in
`Nat.primesLE ⌊x⌋₊` congruent to $a$ modulo $m$. -/
theorem primeCountingMod_of_nonneg {x : ℝ} (hx : 0 ≤ x) (m a : ℕ) :
    primeCountingMod x m a = ((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ a [MOD m])).card := by
  rw [primeCountingMod_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE,
    Nat.le_floor_iff hx]
  tauto

/-- Below the cutoff $2$, no prime is counted in any residue class modulo $m$. -/
theorem primeCountingMod_of_lt_two {x : ℝ} (hx : x < 2) (m : ℕ) (a : ℤ) :
    primeCountingMod x m a = 0 := by
  rw [primeCountingMod_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hpr
  have hp2 : 2 ≤ p := hpr.1.two_le
  have hp_le : p ≤ ⌊x⌋₊ := (Finset.mem_Icc.mp hp).2
  by_cases hx0 : 0 ≤ x
  · exact absurd (hp2.trans hp_le) (not_le_of_gt ((Nat.floor_lt hx0).mpr hx))
  · rw [Nat.floor_of_nonpos (not_le.mp hx0).le] at hp_le
    omega

/-- Concrete benchmark check: among primes $p \le 10$, only $5$ satisfies $p \equiv 1 \pmod 4$. -/
theorem primeCountingMod_ten_four_one : primeCountingMod 10 4 1 = 1 := by
  change primeCountingMod 10 4 (1 : ℕ) = 1
  rw [primeCountingMod_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  rw [hfl]
  decide

/-- Concrete benchmark check: among primes $p \le 10$, the primes $3$ and $7$ satisfy
$p \equiv 3 \pmod 4$. -/
theorem primeCountingMod_ten_four_three : primeCountingMod 10 4 3 = 2 := by
  change primeCountingMod 10 4 (3 : ℕ) = 2
  rw [primeCountingMod_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
  have hfl : ⌊(10 : ℝ)⌋₊ = 10 := by norm_num
  rw [hfl]
  decide

/-- For $x \le y$, the difference `Nat.primeCountingMod y m a - Nat.primeCountingMod x m a` counts
the primes $p \equiv a \pmod m$ in the half-open real interval $(x, y]$. -/
theorem primeCountingMod_sub_eq_ncard {x y : ℝ} (hxy : x ≤ y) (m a : ℕ) :
    primeCountingMod y m a - primeCountingMod x m a =
      {p : ℕ | p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y ∧ p ≡ a [MOD m]}.ncard := by
  set A : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ x ∧ p ≡ a [MOD m]}
  set B : Set ℕ := {p : ℕ | p.Prime ∧ (p : ℝ) ≤ y ∧ p ≡ a [MOD m]}
  have hAB : A ⊆ B := fun p hp ↦ ⟨hp.1, hp.2.1.trans hxy, hp.2.2⟩
  rw [primeCountingMod_eq_ncard, primeCountingMod_eq_ncard,
    ← Set.ncard_sdiff hAB (finite_setOf_prime_le x m a)]
  congr 1
  ext p
  simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hp, hpy, hmod⟩, hnot⟩
    exact ⟨hp, lt_of_not_ge fun hpx ↦ hnot ⟨hp, hpx, hmod⟩, hpy, hmod⟩
  · rintro ⟨hp, hxp, hpy, hmod⟩
    exact ⟨⟨hp, hpy, hmod⟩, fun ⟨_, hpx, _⟩ ↦ not_lt_of_ge hpx hxp⟩

/-- For every real cutoff $x$ and all $m, a \in \mathbb{N}$, `(Nat.primeCountingMod x m a : ℝ)`
agrees with `TauCeti.primeCount ℚ` on the set of height-one primes of $\mathcal{O}_{\mathbb{Q}}$
whose absolute norm is congruent to $a$ modulo $m$. -/
theorem cast_primeCountingMod_eq_primeCount (x : ℝ) (m a : ℕ) :
    (primeCountingMod x m a : ℝ) =
      TauCeti.primeCount ℚ
        {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal % m = a % m} x := by
  classical
  set S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm v.asIdeal % m = a % m}
  by_cases hx : x < 0
  · rw [primeCountingMod_of_lt_two (by linarith : x < 2), Nat.cast_zero,
      TauCeti.primeCount_eq_zero_of_lt_two S (by linarith : x < 2)]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    rw [primeCountingMod_of_nonneg hx0, TauCeti.primeCount_eq_card S x]
    congr 1
    symm
    refine Finset.card_bij (fun v _ ↦ Ideal.absNorm v.asIdeal) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter, TauCeti.mem_normLE] at hv
      rw [Finset.mem_filter, Nat.mem_primesLE]
      have hp : (Ideal.absNorm v.asIdeal).Prime := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator v
      exact ⟨⟨Nat.le_floor hv.1, hp⟩, hv.2⟩
    · intro v₁ _ v₂ _ hnorm
      rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at hnorm
      exact (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext hnorm)
    · intro p hp
      rw [Finset.mem_filter, Nat.mem_primesLE] at hp
      obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp.1.2
      refine ⟨v, ?_, hv⟩
      rw [Finset.mem_filter, TauCeti.mem_normLE]
      refine ⟨?_, ?_⟩
      · rw [hv]
        exact (Nat.le_floor_iff hx0).mp hp.1.1
      · change Ideal.absNorm v.asIdeal % m = a % m
        rw [hv]
        exact hp.2

/-! ### Quantitative form of Dirichlet's theorem -/

/-- For $m \ge 1$ and $a$ coprime to $m$, the ratio of $\pi(x; m, a)$ to
$x / (\varphi(m) \log x)$ tends to $1$ as $x \to \infty$. -/
theorem tendsto_primeCountingMod_div {m a : ℕ} (hm : 1 ≤ m) (hcop : a.Coprime m) :
    Filter.Tendsto
      (fun x : ℝ ↦ (primeCountingMod x m a : ℝ) / (x / ((Nat.totient m : ℝ) * Real.log x)))
      Filter.atTop (nhds 1) := by
  have : NeZero m := ⟨by omega⟩
  have ha : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
  have hφ : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  have hraw := (NumberField.Chebotarev.tendsto_primeCount_primesCongruent m a ha).const_mul
    (Nat.totient m : ℝ)
  rw [mul_one_div_cancel hφ] at hraw
  refine hraw.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlog : Real.log x ≠ 0 := (Real.log_pos (by linarith : (1 : ℝ) < x)).ne'
  rw [← cast_primeCountingMod_eq_primeCount x m a]
  field_simp

/-- For $m \ge 1$ and $a$ coprime to $m$, $\pi(x; m, a)$ is asymptotically equivalent to
$x / (\varphi(m) \log x)$ as $x \to \infty$. -/
theorem primeCountingMod_isEquivalent {m a : ℕ} (hm : 1 ≤ m) (hcop : a.Coprime m) :
    (fun x : ℝ ↦ (primeCountingMod x m a : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / ((Nat.totient m : ℝ) * Real.log x)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_primeCountingMod_div hm hcop)

private lemma tendsto_div_totient_mul_log_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun x : ℝ ↦ x / ((Nat.totient m : ℝ) * Real.log x))
      Filter.atTop Filter.atTop := by
  have hφ : 0 < (Nat.totient m : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  refine (TauCeti.Real.tendsto_div_log_atTop.atTop_div_const hφ).congr fun x ↦ ?_
  rw [div_div, mul_comm]

/-- For $m \ge 1$ and $a$ coprime to $m$, the prime-counting function $\pi(x; m, a)$ tends to
infinity as $x \to \infty$. -/
theorem tendsto_primeCountingMod_atTop {m a : ℕ} (hm : 1 ≤ m) (hcop : a.Coprime m) :
    Filter.Tendsto (fun x : ℝ ↦ primeCountingMod x m a) Filter.atTop Filter.atTop := by
  have hreal : Filter.Tendsto (fun x : ℝ ↦ (primeCountingMod x m a : ℝ))
      Filter.atTop Filter.atTop :=
    (primeCountingMod_isEquivalent hm hcop).symm.tendsto_atTop
      (tendsto_div_totient_mul_log_atTop hm)
  rw [Filter.tendsto_atTop]
  intro N
  filter_upwards [hreal.eventually_ge_atTop (N : ℝ)] with x hx
  exact Nat.cast_le.mp hx

/-- For $m \ge 1$, $a$ coprime to $m$, and any bound $B \in \mathbb{N}$, there exists a prime
$p > B$ satisfying $p \equiv a \pmod m$. -/
theorem exists_prime_gt_and_modEq {m a : ℕ} (hm : 1 ≤ m) (hcop : a.Coprime m) (B : ℕ) :
    ∃ p > B, p.Prime ∧ p ≡ a [MOD m] := by
  have hlim := tendsto_primeCountingMod_atTop hm hcop
  obtain ⟨x, hxB, hcard⟩ := ((Filter.eventually_ge_atTop (B : ℝ)).and
    (hlim.eventually_gt_atTop (primeCountingMod (B : ℝ) m a))).exists
  have hdiff : 0 < primeCountingMod x m a - primeCountingMod (B : ℝ) m a :=
    Nat.sub_pos_of_lt hcard
  rw [primeCountingMod_sub_eq_ncard hxB m a] at hdiff
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero hdiff.ne'
  rcases hp with ⟨hpr, hBp, -, hmod⟩
  exact ⟨p, by exact_mod_cast hBp, hpr, hmod⟩

/-! ### Primes congruent to $1 \pmod m$ in open intervals $(n, r n)$ -/

private lemma tendsto_primeCountingMod_mul_sub_atTop {m a : ℕ} (hm : 1 ≤ m)
    (hcop : a.Coprime m) {c : ℝ} (hc : 1 < c) :
    Filter.Tendsto
      (fun x : ℝ ↦ (primeCountingMod (c * x) m a : ℝ) - (primeCountingMod x m a : ℝ))
      Filter.atTop Filter.atTop := by
  set g : ℝ → ℝ := fun x ↦ x / ((Nat.totient m : ℝ) * Real.log x)
  have hc0 : 0 < c := by linarith
  have hφ : (Nat.totient m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm).ne'
  have hdiv : Filter.Tendsto (fun x : ℝ ↦ (primeCountingMod x m a : ℝ) / g x)
      Filter.atTop (nhds 1) :=
    tendsto_primeCountingMod_div hm hcop
  have hdiv_scale : Filter.Tendsto (fun x : ℝ ↦ (primeCountingMod (c * x) m a : ℝ) / g (c * x))
      Filter.atTop (nhds 1) :=
    hdiv.comp (Filter.tendsto_id.const_mul_atTop hc0)
  have hlog_ratio : Filter.Tendsto (fun x : ℝ ↦ Real.log (c * x) / Real.log x)
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ Real.log c / Real.log x + 1)
        Filter.atTop (nhds (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    rw [zero_add] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    rw [Real.log_mul hc0.ne' hx0.ne', add_div, div_self hlogx]
  have hg_ratio : Filter.Tendsto (fun x : ℝ ↦ g (c * x) / g x) Filter.atTop (nhds c) := by
    have hinv : Filter.Tendsto (fun x : ℝ ↦ c * (Real.log (c * x) / Real.log x)⁻¹)
        Filter.atTop (nhds (c * 1⁻¹)) :=
      (hlog_ratio.inv₀ one_ne_zero).const_mul c
    simp only [inv_one, mul_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hcx1 : 1 < c * x := by nlinarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos hcx1).ne'
    dsimp only [g]
    field_simp
  have hscaled : Filter.Tendsto (fun x : ℝ ↦ (primeCountingMod (c * x) m a : ℝ) / g x)
      Filter.atTop (nhds c) := by
    have hmul := hdiv_scale.mul hg_ratio
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hcx1 : 1 < c * x := by nlinarith
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos hcx1).ne'
    have hgcx : g (c * x) ≠ 0 := by
      dsimp only [g]
      exact div_ne_zero (by linarith) (mul_ne_zero hφ hlogcx)
    exact div_mul_div_cancel₀ hgcx
  have hdiff_div : Filter.Tendsto
      (fun x : ℝ ↦ ((primeCountingMod (c * x) m a : ℝ) - (primeCountingMod x m a : ℝ)) / g x)
      Filter.atTop (nhds (c - 1)) := by
    simpa only [sub_div] using hscaled.sub hdiv
  have hprod := Filter.Tendsto.pos_mul_atTop (by linarith : 0 < c - 1) hdiff_div
    (tendsto_div_totient_mul_log_atTop hm)
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  have hlogx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hgx : g x ≠ 0 := div_ne_zero (by linarith) (mul_ne_zero hφ hlogx)
  exact div_mul_cancel₀ _ hgx

/-- For any integers $m, t \ge 1$ and any real $r > 1$, there exists a constant $N_0$ such that
for every natural number $n$ with $N_0 < n$, the open interval $(n, r n)$ contains at least $t$
primes $p \equiv 1 \pmod m$. -/
theorem exists_ncard_primes_in_Ioo_modEq_one {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    {r : ℝ} (hr : 1 < r) :
    ∃ N₀ : ℝ, ∀ n : ℕ, N₀ < (n : ℝ) →
      t ≤ {p : ℕ | p.Prime ∧ (n : ℝ) < (p : ℝ) ∧ (p : ℝ) < r * (n : ℝ) ∧ p ≡ 1 [MOD m]}.ncard := by
  set r' : ℝ := (1 + r) / 2 with hr'_def
  have hr'1 : 1 < r' := by linarith [hr'_def]
  have hr'r : r' < r := by linarith [hr'_def]
  have hlim := tendsto_primeCountingMod_mul_sub_atTop hm (Nat.coprime_one_left m) hr'1
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop (t : ℝ))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hdiff_ge : (t : ℝ) ≤
      (primeCountingMod (r' * (n : ℝ)) m (1 : ℕ) : ℝ) -
        (primeCountingMod (n : ℝ) m (1 : ℕ) : ℝ) :=
    hN₀ (n : ℝ) hn.le
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpos_count : 0 < (primeCountingMod (r' * (n : ℝ)) m (1 : ℕ) : ℝ) := by
    have hnn : 0 ≤ (primeCountingMod (n : ℝ) m (1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hr'n2 : 2 ≤ r' * (n : ℝ) := by
    by_contra! hlt
    rw [primeCountingMod_of_lt_two hlt, Nat.cast_zero] at hpos_count
    exact lt_irrefl 0 hpos_count
  have hn_pos : 0 < (n : ℝ) := by nlinarith
  have hnr' : (n : ℝ) ≤ r' * (n : ℝ) := by nlinarith
  have hr'nr : r' * (n : ℝ) < r * (n : ℝ) := by nlinarith
  have hmono : primeCountingMod (n : ℝ) m (1 : ℕ) ≤ primeCountingMod (r' * (n : ℝ)) m (1 : ℕ) :=
    primeCountingMod_mono hnr' m (1 : ℕ)
  have hnat_le :
      t ≤ primeCountingMod (r' * (n : ℝ)) m (1 : ℕ) - primeCountingMod (n : ℝ) m (1 : ℕ) := by
    rw [← Nat.cast_sub hmono] at hdiff_ge
    exact_mod_cast hdiff_ge
  rw [primeCountingMod_sub_eq_ncard hnr' m 1] at hnat_le
  refine hnat_le.trans (Set.ncard_le_ncard ?_ ?_)
  · intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1.trans_lt hr'nr, hp.2.2.2⟩
  · exact (finite_setOf_prime_le (r * (n : ℝ)) m 1).subset fun p hp ↦
      ⟨hp.1, hp.2.2.1.le, hp.2.2.2⟩

/-- For any integers $m, t \ge 1$ and any real $r > 1$, there exists a constant $N_0$ such that
for every natural number $n$ with $N_0 < n$, there is a strictly increasing $t$-tuple of primes
$p_0 < p_1 < \dots < p_{t - 1}$ in $(n, r n)$ with $p_j \equiv 1 \pmod m$ for all $j$. -/
theorem exists_strictMono_primes_in_Ioo_modEq_one {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    {r : ℝ} (hr : 1 < r) :
    ∃ N₀ : ℝ, ∀ n : ℕ, N₀ < (n : ℝ) →
      ∃ p : Fin t → ℕ, StrictMono p ∧
        ∀ j : Fin t, (p j).Prime ∧ (n : ℝ) < (p j : ℝ) ∧ (p j : ℝ) < r * (n : ℝ) ∧
          p j ≡ 1 [MOD m] := by
  obtain ⟨N₀, hN₀⟩ := exists_ncard_primes_in_Ioo_modEq_one hm ht hr
  refine ⟨N₀, fun n hn ↦ ?_⟩
  set S : Set ℕ :=
    {p : ℕ | p.Prime ∧ (n : ℝ) < (p : ℝ) ∧ (p : ℝ) < r * (n : ℝ) ∧ p ≡ 1 [MOD m]}
  have hS_fin : S.Finite :=
    (finite_setOf_prime_le (r * (n : ℝ)) m 1).subset fun p hp ↦ ⟨hp.1, hp.2.2.1.le, hp.2.2.2⟩
  set F : Finset ℕ := hS_fin.toFinset
  have hcard : t ≤ F.card := by
    rw [← Set.ncard_eq_toFinset_card S hS_fin]
    exact hN₀ n hn
  let e := F.orderEmbOfFin rfl
  refine ⟨fun j ↦ e (Fin.castLE hcard j), fun i j hij ↦ e.strictMono hij, ?_⟩
  intro j
  exact (hS_fin.mem_toFinset).mp (Finset.orderEmbOfFin_mem F rfl (Fin.castLE hcard j))

end Papers.arxiv_0909_0995
