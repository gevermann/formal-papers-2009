module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pingzhi Yuan, Juan Li, "On the
   transcendence of some infinite sums", arXiv:0909.2387, https://arxiv.org/abs/0909.2387, DOI:
   https://doi.org/10.1112/jlms/jdp029. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.PeriodicSum.Okada
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.PartialFraction
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.RationalSeries
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.SmoothDirichlet

/-!
# One-to-One Recalls of Section 1 and Section 2 Background Theorems

Exact 1-to-1 instantiations inside `namespace Papers.arxiv_0909_2387` of the cited external
theorems and numbered lemmas recalled in Sections 1 and 2 of Pingzhi Yuan and Juan Li's paper
*On the transcendence of some infinite sums* (`arXiv:0909.2387`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `baker_birch_wirsing_ne_zero`, `baker_birch_wirsing_transcendental`: Baker–Birch–Wirsing
  theorem (1973) (`arXiv:0909.2387`, Section 1, lines 106–116).
- `deg2_transcendental_iff`: degree-two transcendence criterion (`arXiv:0909.2387`, Section 1,
  lines 137–143).
- `theoremA_okada`: Theorem A (Okada, 1982) (`arXiv:0909.2387`, Section 2, lines 255–264).
- `lemma2_1_decomposition`: Lemma 2.1 (Saradha–Tijdeman decomposition lemma, 2003)
  (`arXiv:0909.2387`, Section 2, lines 271–282).
- `lemma2_2_scaling`: Lemma 2.2 (Saradha–Tijdeman scaling invariance, 2003)
  (`arXiv:0909.2387`, Section 2, lines 287–292).
- `theoremB_adhikari_saradha_shorey_tijdeman`: Theorem B (Adhikari–Saradha–Shorey–Tijdeman, 2001)
  (`arXiv:0909.2387`, Section 2, lines 298–302).
- `theoremC_saradha_tijdeman_deg3`, `theoremC_saradha_tijdeman_deg3_iff`: Theorem C
  (Saradha–Tijdeman degree-three theorem, 2003) (`arXiv:0909.2387`, Section 2, lines 310–322).
- `lemma2_3_ko_sun`: Lemma 2.3 (Ko–Sun coprime arithmetic progression count, 2001)
  (`arXiv:0909.2387`, Section 2, lines 328–332).
-/

public section

namespace Papers.arxiv_0909_2387

open Polynomial PaperLib.NumberTheory

/-- **Baker–Birch–Wirsing non-vanishing theorem (1973)** (`arXiv:0909.2387`, Section 1,
lines 106–116): if `1 < q`, `f : ℕ → ℂ` is `q`-periodic, mean-zero, algebraic-valued, not
identically zero, vanishes on proper divisors `1 < gcd(r, q) < q`, and `Φ_q` is irreducible over
`ℚ(f(1), ..., f(q))`, then `∑_{n=1}^∞ f(n)/n ≠ 0`. -/
theorem baker_birch_wirsing_ne_zero {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ)))))
    (hne : ∃ n, f n ≠ 0) (hprop : ∀ r ∈ okadaProperDivisors q, f r = 0) :
    periodicHarmonicSum f ≠ 0 :=
  periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors_adjoin
    hq hper hsum halg hirr hne hprop

/-- **Baker–Birch–Wirsing transcendence theorem (1973)** (`arXiv:0909.2387`, Section 1,
lines 106–116): under the hypotheses of `baker_birch_wirsing_ne_zero`, `∑_{n=1}^∞ f(n)/n` is
transcendental over `ℚ`. -/
theorem baker_birch_wirsing_transcendental {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ)))))
    (hne : ∃ n, f n ≠ 0) (hprop : ∀ r ∈ okadaProperDivisors q, f r = 0) :
    Transcendental ℚ (periodicHarmonicSum f) :=
  transcendental_periodicHarmonicSum_of_vanishes_on_properDivisors_adjoin
    hq hper hsum halg hirr hne hprop

/-- **Degree-two transcendence remark** (`arXiv:0909.2387`, Section 1, lines 137–143):
`∑_{n=0}^∞ α / ((q n + s₁)(q n + s₂))` with `α ∈ ℚ̄ \ {0}` and distinct integers `s₁, s₂`
nonvanishing on `q ℕ + sᵢ` is transcendental over `ℚ` if and only if `s₁ ≢ s₂ (mod q)`. -/
theorem deg2_transcendental_iff {q : ℕ} (hq : 0 < q) {α : ℂ} (hα0 : α ≠ 0)
    (hα : IsAlgebraic ℚ α) {s₁ s₂ : ℤ} (hs : s₁ ≠ s₂)
    (hne₁ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₁ ≠ 0)
    (hne₂ : ∀ n : ℕ, (q : ℤ) * (n : ℤ) + s₂ ≠ 0) :
    Transcendental ℚ
      (∑' n : ℕ, α / (((q : ℂ) * (n : ℂ) + (s₁ : ℂ)) * ((q : ℂ) * (n : ℂ) + (s₂ : ℂ)))) ↔
      ¬ s₁ ≡ s₂ [ZMOD (q : ℤ)] :=
  transcendental_tsum_div_linear_mul_linear_iff hq hα0 hα hs hne₁ hne₂

/-- **Theorem A** (Okada, 1982) (`arXiv:0909.2387`, Section 2, lines 255–264): if `Φ_q` is
irreducible over `ℚ(f(1), ..., f(q))`, then `S = ∑_{n=1}^∞ f(n)/n = 0` if and only if Okada's
unit equations (4) and prime-factor equations (5) hold. -/
theorem theoremA_okada {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ))))) :
    periodicHarmonicSum f = 0 ↔
      (∀ a ∈ okadaUnits q,
        f a + ∑ r ∈ okadaProperDivisors q, f r * (okadaCoeff q r a : ℂ) +
          f q / (q.totient : ℂ) = 0) ∧
        ∀ p ∈ q.primeFactors, ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 :=
  periodicHarmonicSum_eq_zero_iff_okada_adjoin hq hper hsum halg hirr

/-- **Lemma 2.1** (Saradha–Tijdeman decomposition lemma, 2003) (`arXiv:0909.2387`, Section 2,
lines 271–282): if `Φ_q` is irreducible over `ℚ(f(1), ..., f(q))`, then `S = ∑_{n=1}^∞ f(n)/n = 0`
if and only if the `q`-smooth partial sums (6) vanish for all `a ∈ J` and the prime-factor
equations (5) hold for all `p ∈ P`. -/
theorem lemma2_1_decomposition {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ))))) :
    periodicHarmonicSum f = 0 ↔
      (∀ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = 0) ∧
        ∀ p ∈ q.primeFactors, ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 :=
  periodicHarmonicSum_eq_zero_iff_saradhaTijdeman_adjoin hq hper hsum halg hirr

/-- **Lemma 2.2** (Saradha–Tijdeman, 2003) (`arXiv:0909.2387`, Section 2, lines 287–292): if
`Φ_q` is irreducible over `ℚ(f(1), ..., f(q))` and `S = ∑_{n=1}^∞ f(n)/n = 0`, then
`∑_{n=1}^∞ f(k n)/n = 0` for every `k` with `gcd(k, q) = 1`. -/
theorem lemma2_2_scaling {q k : ℕ} (hq : 1 < q) (hk : k.Coprime q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ)))))
    (hzero : periodicHarmonicSum f = 0) :
    periodicHarmonicSum (fun n ↦ f (k * n)) = 0 :=
  periodicHarmonicSum_comp_mul_eq_zero_adjoin hq hk hper hsum halg hirr hzero

/-- **Theorem B** (Adhikari–Saradha–Shorey–Tijdeman, 2001) (`arXiv:0909.2387`, Section 2,
lines 298–302): if `P(x) ∈ ℚ̄[x]`, `Q(x) ∈ ℚ[x]` is reduced, and `T = ∑_{n=0}^∞ P(n)/Q(n)`
converges, then `T` is `0` or transcendental over `ℚ`. -/
theorem theoremB_adhikari_saradha_shorey_tijdeman {P : ℂ[X]}
    (hP : ∀ k, IsAlgebraic ℚ (P.coeff k)) {Q : ℚ[X]} (hQ : IsReducedRationalDenom Q)
    (hsum : Summable (fun n : ℕ ↦ P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ))) :
    (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) = 0 ∨
      Transcendental ℚ (∑' n : ℕ, P.eval (n : ℂ) / ((Q.eval (n : ℚ) : ℚ) : ℂ)) :=
  eq_zero_or_transcendental_tsum_div_of_isReducedRationalDenom hP hQ hsum

/-- **Theorem C** (Saradha–Tijdeman degree-three theorem, 2003) (`arXiv:0909.2387`, Section 2,
lines 310–322): sufficient conditions for the transcendence of
`T = ∑_{n=0}^∞ (α n + β) / ((q n + s₁)(q n + s₂)(q n + s₃))`. -/
theorem theoremC_saradha_tijdeman_deg3 {q : ℕ} (hq : 0 < q) {α β : ℂ}
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hirr : Irreducible (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))))
    {s : Fin 3 → ℤ} (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin 3), (q : ℤ) * (n : ℤ) + s i ≠ 0)
    (hnot_all : ¬ (s 0 ≡ s 1 [ZMOD (q : ℤ)] ∧ s 1 ≡ s 2 [ZMOD (q : ℤ)]))
    (hc2 : α * (s 2 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 1 [ZMOD (q : ℤ)])
    (hc1 : α * (s 1 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 2 [ZMOD (q : ℤ)])
    (hc0 : α * (s 0 : ℂ) = β * (q : ℂ) → ¬ s 1 ≡ s 2 [ZMOD (q : ℤ)]) :
    Transcendental ℚ (∑' n : ℕ,
      (α * (n : ℂ) + β) / ∏ i : Fin 3, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) :=
  transcendental_tsum_degThree hq hαβ hα hβ hirr hs hne hnot_all hc2 hc1 hc0

/-- Biconditional form of **Theorem C** (`arXiv:0909.2387`, Section 2, lines 310–322). -/
theorem theoremC_saradha_tijdeman_deg3_iff {q : ℕ} (hq : 0 < q) {α β : ℂ}
    (hαβ : α ≠ 0 ∨ β ≠ 0) (hα : IsAlgebraic ℚ α) (hβ : IsAlgebraic ℚ β)
    (hirr : Irreducible (Polynomial.cyclotomic q (IntermediateField.adjoin ℚ ({α, β} : Set ℂ))))
    {s : Fin 3 → ℤ} (hs : Function.Injective s)
    (hne : ∀ (n : ℕ) (i : Fin 3), (q : ℤ) * (n : ℤ) + s i ≠ 0) :
    Transcendental ℚ (∑' n : ℕ,
      (α * (n : ℂ) + β) / ∏ i : Fin 3, ((q : ℂ) * (n : ℂ) + (s i : ℂ))) ↔
      (¬ (s 0 ≡ s 1 [ZMOD (q : ℤ)] ∧ s 1 ≡ s 2 [ZMOD (q : ℤ)])) ∧
        (α * (s 2 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 1 [ZMOD (q : ℤ)]) ∧
        (α * (s 1 : ℂ) = β * (q : ℂ) → ¬ s 0 ≡ s 2 [ZMOD (q : ℤ)]) ∧
        (α * (s 0 : ℂ) = β * (q : ℂ) → ¬ s 1 ≡ s 2 [ZMOD (q : ℤ)]) :=
  transcendental_tsum_degThree_iff hq hαβ hα hβ hirr hs hne

/-- **Lemma 2.3** (Ko–Sun, 2001) (`arXiv:0909.2387`, Section 2, lines 328–332): for integers
`n > 1`, `d > 0`, `d ∣ n`, and `gcd(r, d) = 1`, there are precisely `φ(n) / φ(d) ≥ φ(n / d)`
integers coprime to `n` in `{r + t * d | t = 1, ..., n / d}`. -/
theorem lemma2_3_ko_sun {n d r : ℤ} (hn : 1 < n) (hd : 0 < d) (hdn : d ∣ n)
    (hrd : r.gcd d = 1) :
    ((Finset.Icc (1 : ℤ) (n / d)).filter fun t ↦ (r + t * d).gcd n = 1).card =
        n.natAbs.totient / d.natAbs.totient ∧
      (n / d).natAbs.totient ≤ n.natAbs.totient / d.natAbs.totient := by
  refine ⟨card_filter_coprime_add_mul_dvd (by omega) hd hdn hrd, ?_⟩
  have hdn_nat : d.natAbs ∣ n.natAbs := Int.natAbs_dvd_natAbs.mpr hdn
  have hdiv_nat : (n / d).natAbs = n.natAbs / d.natAbs :=
    Int.natAbs_ediv_of_nonneg (by omega : 0 ≤ n)
  rw [hdiv_nat]
  exact totient_div_ge_totient_div hdn_nat

end Papers.arxiv_0909_2387
