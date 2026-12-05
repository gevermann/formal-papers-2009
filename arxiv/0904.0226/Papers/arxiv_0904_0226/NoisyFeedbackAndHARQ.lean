module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wu, Nihar Jindal, "Coding versus ARQ
   in Fading Channels: How reliable should the PHY be?", arXiv:0904.0226v2 (submitted 2009-04-01,
   revised 2010-03-30), https://arxiv.org/abs/0904.0226. Original paper copyright (c) 2009-2010
   Peng Wu and Nihar Jindal, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0904_0226.IdealARQ

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.Compact

/-!
# Noisy ACK/NACK Feedback and Hybrid-ARQ (HARQ)

Formalizes Sections IV-D, V, and Appendix B of Peng Wu and Nihar Jindal,
*Coding versus ARQ in Fading Channels: How reliable should the PHY be?* (`arXiv:0904.0226v2`):

* **Section IV-D**: BPSK maximum-ratio combining (MRC) feedback error probability
  $\varepsilon_{\mathrm{fb}}$ over an $L_{\mathrm{fb}}$-branch Rayleigh fading reverse channel
  (Eq. (22)), its $L_{\mathrm{fb}} = 1$ inverse-linear decay $O(1/f)$, equivalence between the
  failure-branch and success-branch formulas for post-ARQ packet loss probability $\xi_d$
  (Eqs. (23)–(24)), and proof of the simplified reliability constraints
  $\varepsilon \cdot \varepsilon_{\mathrm{fb}} \le q$ and $\varepsilon \le q^{1/d}$ (Eq. (25)).
* **Appendix B**: Terminal-round probabilities of the $d$-round ARQ Markov chain with symmetric
  feedback error probability $\varepsilon_{\mathrm{fb}}$, proof that they sum to `1`, expected ARQ
  rounds $\mathbb{E}[X]$ (Eq. (37)), and noisy-feedback goodput (Eq. (26)).
* **Section V**: Two-layered incremental-redundancy HARQ with at most $M$ HARQ rounds per outer ARQ
  cycle, post-HARQ outage probability (Eq. (30)), expected HARQ rounds $\mathbb{E}[\mathcal{T}]$
  (Eq. (29)), strict monotonicity and continuity of $\mathbb{E}[\mathcal{T}]$ and HARQ goodput
  (Eq. (31)), existence of optimal HARQ initial rates, exact reduction to simple ARQ at $M = 1$,
  goodput factorization (Eq. (32)), the repaired **Theorem 1**:
  $R_{\mathrm{init}}^\star \le M \cdot R_{\mathrm{non\text{-}HARQ}}^\star(\snr, ML)$ directly from
  $\snr > 0$, $L \ge 1$, $M \ge 2$ (and unified for $M \ge 1$), and the paper's open conjecture
  (`HarqOptimalInitialRateConjecture`).

## Main declarations

* `Papers.«arxiv-0904.0226».feedbackNu` and `Papers.«arxiv-0904.0226».feedbackErrorProb`:
  reverse-channel BPSK MRC Rayleigh BER (Eq. (22)).
* `Papers.«arxiv-0904.0226».postArqLossProb` and
  `Papers.«arxiv-0904.0226».postArqLossProb_eq_one_sub`: post-ARQ loss probability $\xi_d$
  (Eq. (23) = Eq. (24)).
* `Papers.«arxiv-0904.0226».simplified_constraints_of_postArqLossProb_le`: necessary bounds
  (Eq. (25)).
* `Papers.«arxiv-0904.0226».roundTermProb`, `Papers.«arxiv-0904.0226».sum_roundTermProb_eq_one`,
  `Papers.«arxiv-0904.0226».expectedRoundsNoisyFb`, and
  `Papers.«arxiv-0904.0226».noisyFeedbackGoodput`: Appendix B (Eq. (37)) and Eq. (26).
* `Papers.«arxiv-0904.0226».harqPostOutageProb`, `Papers.«arxiv-0904.0226».harqExpectedRounds`,
  `Papers.«arxiv-0904.0226».strictMonoOn_harqExpectedRounds`,
  `Papers.«arxiv-0904.0226».harqGoodput`, `Papers.«arxiv-0904.0226».exists_isOptimalHarqRate`,
  `Papers.«arxiv-0904.0226».isOptimalHarqRate_one_iff`, and
  `Papers.«arxiv-0904.0226».harqGoodput_factorization`: HARQ metrics and Eq. (32).
* `Papers.«arxiv-0904.0226».theo1_harq_optimal_initial_rate_le_mul` and
  `Papers.«arxiv-0904.0226».theo1_harq_optimal_initial_rate_exists_le_mul`: repaired Theorem 1.
* `Papers.«arxiv-0904.0226».HarqOptimalInitialRateConjecture`: open conjecture from Section V.

## Source correspondence

* `draft_reliability_rev.tex`:
  - Section IV-D, Eqs. (22)–(26): `feedbackErrorProb`, `postArqLossProb`,
    `postArqLossProb_eq_one_sub`, `simplified_constraints_of_postArqLossProb_le`,
    `noisyFeedbackGoodput`.
  - Appendix B, Eq. (37): `roundTermProb`, `sum_roundTermProb_eq_one`, `expectedRoundsNoisyFb`.
  - Section V, Eqs. (28)–(32), Theorem 1, and open conjecture:
    `harqPostOutageProb`, `harqExpectedRounds`, `harqGoodput`, `harqGoodput_factorization`,
    `exists_isOptimalHarqRate`, `isOptimalHarqRate_one_iff`,
    `theo1_harq_optimal_initial_rate_le_mul`, `theo1_harq_optimal_initial_rate_exists_le_mul`,
    `HarqOptimalInitialRateConjecture`.

## Formalization notes

* Theorem 1 prints $1/M$ instead of $M$ in the upper bound
  $R_{\mathrm{init}}^\star \le M \cdot R_{\mathrm{non\text{-}HARQ}}^\star(\snr, ML)$ (whereas its
  proof in Eq. (32) bounds $R_{\mathrm{init}}^\star / M$); see `Errata.lean` and `README.md`.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped BigOperators Topology

namespace Papers.arxiv_0904_0226

/-! ### Section IV-D: Feedback channel error probability (Eq. (22)) -/

/-- Effective correlation parameter
$\nu = \sqrt{\frac{(f / L_{\mathrm{fb}})\snr}{1 + (f / L_{\mathrm{fb}})\snr}}$ for BPSK MRC over
$L_{\mathrm{fb}}$ Rayleigh fading branches (Eq. (22)). -/
def feedbackNu (snr f : ℝ) (L_fb : ℕ) : ℝ :=
  Real.sqrt (((f / (L_fb : ℝ)) * snr) / (1 + (f / (L_fb : ℝ)) * snr))

/-- Average ACK/NACK feedback bit error probability $\varepsilon_{\mathrm{fb}}$ under BPSK with
$L_{\mathrm{fb}}$-branch Rayleigh MRC (Eq. (22)):
$\varepsilon_{\mathrm{fb}} = ((1-\nu)/2)^{L_{\mathrm{fb}}}
\sum_{j=0}^{L_{\mathrm{fb}}-1} \binom{L_{\mathrm{fb}}-1+j}{j} ((1+\nu)/2)^j$. -/
def feedbackErrorProb (snr f : ℝ) (L_fb : ℕ) : ℝ :=
  ((1 - feedbackNu snr f L_fb) / 2) ^ L_fb *
    ∑ j ∈ Finset.range L_fb,
      (Nat.choose (L_fb - 1 + j) j : ℝ) * ((1 + feedbackNu snr f L_fb) / 2) ^ j

/-- For $\snr > 0$, $f > 0$, and $L_{\mathrm{fb}} \ge 1$, $\nu \in (0, 1)$. -/
theorem feedbackNu_mem_Ioo {snr f : ℝ} (hsnr : 0 < snr) (hf : 0 < f)
    {L_fb : ℕ} (hL : 1 ≤ L_fb) :
    feedbackNu snr f L_fb ∈ Ioo 0 1 := by
  have hLpos : (0 : ℝ) < L_fb := Nat.cast_pos.2 (by omega)
  set x : ℝ := (f / (L_fb : ℝ)) * snr
  have hx : 0 < x := mul_pos (div_pos hf hLpos) hsnr
  rw [feedbackNu]
  refine ⟨Real.sqrt_pos.2 (div_pos hx (by linarith)), ?_⟩
  rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (by linarith)]
  linarith

/-- For $\snr > 0$, $f > 0$, and $L_{\mathrm{fb}} \ge 1$, $\varepsilon_{\mathrm{fb}} > 0$. -/
theorem feedbackErrorProb_pos {snr f : ℝ} (hsnr : 0 < snr) (hf : 0 < f)
    {L_fb : ℕ} (hL : 1 ≤ L_fb) :
    0 < feedbackErrorProb snr f L_fb := by
  have hnu := feedbackNu_mem_Ioo hsnr hf hL
  unfold feedbackErrorProb
  refine mul_pos (pow_pos (by linarith [hnu.2]) L_fb) ?_
  have hmem : 0 ∈ Finset.range L_fb := Finset.mem_range.2 (by omega)
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨0, hmem, ?_⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hnu.1]) j)
  · simp

/-- Single-branch ($L_{\mathrm{fb}} = 1$) feedback error probability:
$\varepsilon_{\mathrm{fb}} = \frac{1 - \nu}{2}$. -/
theorem feedbackErrorProb_one_eq (snr f : ℝ) :
    feedbackErrorProb snr f 1 = (1 - feedbackNu snr f 1) / 2 := by
  simp [feedbackErrorProb]

/-- Without feedback diversity ($L_{\mathrm{fb}} = 1$), the feedback error probability decays
at rate $O(1/f)$ (`line 662`): $\varepsilon_{\mathrm{fb}}(\snr, f, 1) \le (2 f \cdot \snr)^{-1}$
for all $f > 0$ and $\snr > 0$. -/
theorem feedbackErrorProb_one_le_inv {snr f : ℝ} (hsnr : 0 < snr) (hf : 0 < f) :
    feedbackErrorProb snr f 1 ≤ (2 * f * snr)⁻¹ := by
  rw [feedbackErrorProb_one_eq]
  have hnu := feedbackNu_mem_Ioo hsnr hf le_rfl
  set x : ℝ := f * snr
  have hx : 0 < x := mul_pos hf hsnr
  have hnu_sq : feedbackNu snr f 1 ^ 2 = x / (1 + x) := by
    rw [feedbackNu, Nat.cast_one, div_one, Real.sq_sqrt (div_nonneg hx.le (by linarith))]
  have hprod : (1 - feedbackNu snr f 1) * (1 + feedbackNu snr f 1) = 1 / (1 + x) := by
    calc (1 - feedbackNu snr f 1) * (1 + feedbackNu snr f 1)
        = 1 - feedbackNu snr f 1 ^ 2 := by ring
      _ = 1 - x / (1 + x) := by rw [hnu_sq]
      _ = 1 / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
  have h1nu : 1 < 1 + feedbackNu snr f 1 := by linarith [hnu.1]
  have hsub : 1 - feedbackNu snr f 1 ≤ (1 + x)⁻¹ := by
    have hmul : (1 - feedbackNu snr f 1) * (1 + feedbackNu snr f 1) = (1 + x)⁻¹ := by
      simpa [one_div] using hprod
    nlinarith [show 0 < 1 - feedbackNu snr f 1 by linarith [hnu.2]]
  have hinv_le : (1 + x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (by linarith)
  calc (1 - feedbackNu snr f 1) / 2 ≤ (1 + x)⁻¹ / 2 := by linarith
    _ ≤ x⁻¹ / 2 := by linarith
    _ = (2 * f * snr)⁻¹ := by
      simp only [x]
      field_simp [hf.ne', hsnr.ne']

/-! ### Section IV-D: Post-ARQ packet loss probability $\xi_d$ (Eqs. (23)–(25)) -/

/-- Post-ARQ packet loss probability $\xi_d$ (Eq. (23)):
$\xi_d = \sum_{l=1}^{d-1} \varepsilon^l (1 - \varepsilon_{\mathrm{fb}})^{l-1}
\varepsilon_{\mathrm{fb}} + \varepsilon^d (1 - \varepsilon_{\mathrm{fb}})^{d-1}$. -/
def postArqLossProb (ε ε_fb : ℝ) (d : ℕ) : ℝ :=
  (∑ l ∈ Finset.range (d - 1), ε ^ (l + 1) * (1 - ε_fb) ^ l * ε_fb) +
    ε ^ d * (1 - ε_fb) ^ (d - 1)

/-- Equivalence of the failure-branch (Eq. (23)) and success-branch (Eq. (24))
expressions for $\xi_d$ for all $d \ge 1$:
$\xi_d = 1 - \sum_{i=1}^d (1 - \varepsilon)\varepsilon^{i-1}(1 - \varepsilon_{\mathrm{fb}})^{i-1}$.
-/
theorem postArqLossProb_eq_one_sub (ε ε_fb : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    postArqLossProb ε ε_fb d =
      1 - ∑ i ∈ Finset.range d, (1 - ε) * ε ^ i * (1 - ε_fb) ^ i := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp [postArqLossProb]
  | succ k hk ih =>
    have hksub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    have hsplit : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
      have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [this, Finset.range_add_one]
    have hnotmem : k - 1 ∉ Finset.range (k - 1) := Finset.notMem_range_self
    unfold postArqLossProb
    rw [hksub, hsplit, Finset.sum_insert hnotmem, Finset.range_add_one, Finset.sum_insert
      Finset.notMem_range_self]
    have ih' := ih
    unfold postArqLossProb at ih'
    have hpow_k : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [hpow_k]
    have hstep :
        ε ^ k * (1 - ε_fb) ^ (k - 1) * ε_fb + ε ^ (k + 1) * (1 - ε_fb) ^ k -
          ε ^ k * (1 - ε_fb) ^ (k - 1) =
        -((1 - ε) * ε ^ k * (1 - ε_fb) ^ k) := by
      have h1 : ε ^ (k + 1) = ε ^ k * ε := pow_succ ε k
      have h2 : (1 - ε_fb) ^ k = (1 - ε_fb) ^ (k - 1) * (1 - ε_fb) := by
        conv_lhs => rw [← hpow_k, pow_succ]
      rw [h1, h2]
      ring
    linarith

/-- Necessary simplified constraints (Eq. (25)):
if $\varepsilon, \varepsilon_{\mathrm{fb}} \in [0, 1]$, $d \ge 2$, and $\xi_d \le q$, then both
$\varepsilon \cdot \varepsilon_{\mathrm{fb}} \le q$ and $\varepsilon^d \le q$. -/
theorem simplified_constraints_of_postArqLossProb_le {ε ε_fb q : ℝ} {d : ℕ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hfb0 : 0 ≤ ε_fb) (hfb1 : ε_fb ≤ 1)
    (hd : 2 ≤ d) (hloss : postArqLossProb ε ε_fb d ≤ q) :
    ε * ε_fb ≤ q ∧ ε ^ d ≤ q := by
  have hmem0 : 0 ∈ Finset.range (d - 1) := Finset.mem_range.2 (by omega)
  have hterm0 : ε * ε_fb ≤ postArqLossProb ε ε_fb d := by
    unfold postArqLossProb
    have hsum_ge :
        (fun l : ℕ ↦ ε ^ (l + 1) * (1 - ε_fb) ^ l * ε_fb) 0 ≤
          ∑ l ∈ Finset.range (d - 1), ε ^ (l + 1) * (1 - ε_fb) ^ l * ε_fb :=
      Finset.single_le_sum
        (f := fun l : ℕ ↦ ε ^ (l + 1) * (1 - ε_fb) ^ l * ε_fb)
        (fun l _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hε0 (l + 1))
          (pow_nonneg (by linarith) l)) hfb0) hmem0
    have htail_nonneg : 0 ≤ ε ^ d * (1 - ε_fb) ^ (d - 1) :=
      mul_nonneg (pow_nonneg hε0 d) (pow_nonneg (by linarith) _)
    simp only [zero_add, pow_one, pow_zero, mul_one] at hsum_ge
    linarith
  have hpowd : ε ^ d ≤ postArqLossProb ε ε_fb d := by
    rw [postArqLossProb_eq_one_sub ε ε_fb (by omega)]
    have hsum_le : ∑ i ∈ Finset.range d, (1 - ε) * ε ^ i * (1 - ε_fb) ^ i ≤
        ∑ i ∈ Finset.range d, (1 - ε) * ε ^ i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hpow_le : (1 - ε_fb) ^ i ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hnonneg : 0 ≤ (1 - ε) * ε ^ i := mul_nonneg (by linarith) (pow_nonneg hε0 i)
      nlinarith
    have hgeom : ∑ i ∈ Finset.range d, (1 - ε) * ε ^ i = 1 - ε ^ d := by
      have h1 : ∑ i ∈ Finset.range d, (1 - ε) * ε ^ i =
          (∑ i ∈ Finset.range d, ε ^ i) * (1 - ε) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, geom_sum_mul_neg ε d]
    linarith
  exact ⟨le_trans hterm0 hloss, le_trans hpowd hloss⟩

/-! ### Appendix B: Expected ARQ rounds with acknowledgement errors (Eq. (37)) -/

/-- Terminal probability $\mathbb{P}(X = i)$ that the noisy-feedback ARQ process terminates in
round $i \in \{1, \dots, d\}$ (`Appendix B`, lines 865–884). -/
def roundTermProb (ε ε_fb : ℝ) (d i : ℕ) : ℝ :=
  if i < d then
    ε ^ i * (1 - ε_fb) ^ (i - 1) * ε_fb +
      ∑ j ∈ Finset.range i, ε ^ j * (1 - ε_fb) ^ (j + 1) * (1 - ε) * ε_fb ^ (i - 1 - j)
  else
    ε ^ (d - 1) * (1 - ε_fb) ^ (d - 1) +
      ∑ j ∈ Finset.range (d - 1), ε ^ j * (1 - ε_fb) ^ j * (1 - ε) * ε_fb ^ (d - 1 - j)

/-- The terminal round probabilities $\mathbb{P}(X = i)$ ($1 \le i \le d$) in Appendix B sum to
`1` for every $d \ge 1$. -/
theorem sum_roundTermProb_eq_one (ε ε_fb : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ Finset.Icc 1 d, roundTermProb ε ε_fb d i = 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hIcc : Finset.Icc 1 1 = {1} := rfl
    rw [hIcc, Finset.sum_singleton, roundTermProb, ite_eq_right (fun h ↦ absurd h (lt_irrefl 1))]
    simp
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.sum_insert hnotmem]
    have hIcc_k : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem_k : k ∉ Finset.Icc 1 (k - 1) := by simp; omega
    rw [hIcc_k, Finset.sum_insert hnotmem_k] at ih ⊢
    have h_eq_lt : ∀ i ∈ Finset.Icc 1 (k - 1),
        roundTermProb ε ε_fb (k + 1) i = roundTermProb ε ε_fb k i := by
      intro i hi
      simp only [Finset.mem_Icc] at hi
      rw [roundTermProb, roundTermProb, ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [Finset.sum_congr rfl h_eq_lt]
    have hcollapse : roundTermProb ε ε_fb (k + 1) (k + 1) + roundTermProb ε ε_fb (k + 1) k =
        roundTermProb ε ε_fb k k := by
      rw [roundTermProb, ite_eq_right (fun h ↦ absurd h (lt_irrefl (k + 1))),
        roundTermProb, ite_eq_left (Nat.lt_succ_self k),
        roundTermProb, ite_eq_right (fun h ↦ absurd h (lt_irrefl k))]
      have hksub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hpow_k : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [hksub]
      have hsum_comb :
          (∑ j ∈ Finset.range k, ε ^ j * (1 - ε_fb) ^ j * (1 - ε) * ε_fb ^ (k - j)) +
          (∑ j ∈ Finset.range k, ε ^ j * (1 - ε_fb) ^ (j + 1) * (1 - ε) * ε_fb ^ (k - 1 - j)) =
          ∑ j ∈ Finset.range k, ε ^ j * (1 - ε_fb) ^ j * (1 - ε) * ε_fb ^ (k - 1 - j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < k := Finset.mem_range.1 hj
        have hfb_pow : ε_fb ^ (k - j) = ε_fb ^ (k - 1 - j) * ε_fb := by
          have : k - j = (k - 1 - j) + 1 := by omega
          rw [this, pow_succ]
        rw [hfb_pow, pow_succ (1 - ε_fb) j]
        ring
      have hsplit_k : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
        conv_lhs => rw [← hpow_k, Finset.range_add_one]
      have hsum_split :
          (∑ j ∈ Finset.range k, ε ^ j * (1 - ε_fb) ^ j * (1 - ε) * ε_fb ^ (k - 1 - j)) =
          ε ^ (k - 1) * (1 - ε_fb) ^ (k - 1) * (1 - ε) +
          ∑ j ∈ Finset.range (k - 1), ε ^ j * (1 - ε_fb) ^ j * (1 - ε) * ε_fb ^ (k - 1 - j) := by
        rw [hsplit_k, Finset.sum_insert Finset.notMem_range_self]
        simp
      have hlead : ε ^ k * (1 - ε_fb) ^ k + ε ^ k * (1 - ε_fb) ^ (k - 1) * ε_fb =
          ε ^ k * (1 - ε_fb) ^ (k - 1) := by
        have : (1 - ε_fb) ^ k = (1 - ε_fb) ^ (k - 1) * (1 - ε_fb) := by
          conv_lhs => rw [← hpow_k, pow_succ]
        rw [this]
        ring
      have hlast : ε ^ k * (1 - ε_fb) ^ (k - 1) +
          ε ^ (k - 1) * (1 - ε_fb) ^ (k - 1) * (1 - ε) =
          ε ^ (k - 1) * (1 - ε_fb) ^ (k - 1) := by
        have : ε ^ k = ε ^ (k - 1) * ε := by
          conv_lhs => rw [← hpow_k, pow_succ]
        rw [this]
        ring
      linarith
    linarith

/-- Expected number of ARQ rounds $\mathbb{E}[X]$ with acknowledgement error probability
$\varepsilon_{\mathrm{fb}}$ and maximum attempts $d$ (Appendix B, Eq. (37)). -/
def expectedRoundsNoisyFb (ε ε_fb : ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 d, (i : ℝ) * roundTermProb ε ε_fb d i

/-- Long-term average goodput $\eta$ with noisy ACK/NACK feedback and feedback symbol overhead
$f$ (Eq. (26)). -/
def noisyFeedbackGoodput (R_eps ε ε_fb : ℝ) (n f d : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) + (f : ℝ)) *
    (R_eps * (1 - postArqLossProb ε ε_fb d) / expectedRoundsNoisyFb ε ε_fb d)

/-! ### Section V: Hybrid-ARQ (HARQ) and Theorem 1 (Eqs. (28)–(32)) -/

/-- Post-HARQ outage probability $\varepsilon(\snr, L, M, R_{\mathrm{init}}) =
\varepsilon(\snr, M L, R_{\mathrm{init}} / M)$ after $M$ incremental-redundancy HARQ rounds of
diversity order $L$ each (Eq. (30)). -/
def harqPostOutageProb (snr : ℝ) (L M : ℕ) (R_init : ℝ) : ℝ :=
  outageProb snr (M * L) (R_init / (M : ℝ))

/-- Unfolding lemma for `harqPostOutageProb`. -/
theorem harqPostOutageProb_def (snr : ℝ) (L M : ℕ) (R_init : ℝ) :
    harqPostOutageProb snr L M R_init = outageProb snr (M * L) (R_init / (M : ℝ)) := rfl

/-- Expected number of HARQ rounds
$\mathbb{E}[\mathcal{T}] = 1 + \sum_{t=1}^{M-1} \mathbb{P}[\mathcal{T} > t]$ per outer ARQ attempt
(Eqs. (29) and (31)). -/
def harqExpectedRounds (snr : ℝ) (L M : ℕ) (R_init : ℝ) : ℝ :=
  1 + ∑ t ∈ Finset.Icc 1 (M - 1), outageProb snr (t * L) (R_init / (t : ℝ))

/-- Unfolding lemma for `harqExpectedRounds`. -/
theorem harqExpectedRounds_def (snr : ℝ) (L M : ℕ) (R_init : ℝ) :
    harqExpectedRounds snr L M R_init =
      1 + ∑ t ∈ Finset.Icc 1 (M - 1), outageProb snr (t * L) (R_init / (t : ℝ)) := rfl

/-- Long-term average goodput
$\eta_{\mathrm{HARQ}} = \frac{R_{\mathrm{init}}(1 - \varepsilon)}{\mathbb{E}[\mathcal{T}]}$ with
incremental-redundancy HARQ (Eq. (31)). -/
def harqGoodput (snr : ℝ) (L M : ℕ) (R_init : ℝ) : ℝ :=
  R_init * (1 - harqPostOutageProb snr L M R_init) / harqExpectedRounds snr L M R_init

/-- Unfolding lemma for `harqGoodput`. -/
theorem harqGoodput_def (snr : ℝ) (L M : ℕ) (R_init : ℝ) :
    harqGoodput snr L M R_init =
      R_init * (1 - harqPostOutageProb snr L M R_init) / harqExpectedRounds snr L M R_init := rfl

/-- Optimal initial rate $R_{\mathrm{init}}^\star \ge 0$ maximizing `harqGoodput snr L M R` over
$R \ge 0$. -/
def IsOptimalHarqRate (snr : ℝ) (L M : ℕ) (R_star : ℝ) : Prop :=
  0 ≤ R_star ∧ ∀ R, 0 ≤ R → harqGoodput snr L M R ≤ harqGoodput snr L M R_star

/-- For every $M \ge 1$, $1 \le \mathbb{E}[\mathcal{T}] \le M$. -/
theorem harqExpectedRounds_bounds (snr : ℝ) (L : ℕ) {M : ℕ} (hM : 1 ≤ M) (R_init : ℝ) :
    1 ≤ harqExpectedRounds snr L M R_init ∧ harqExpectedRounds snr L M R_init ≤ M := by
  unfold harqExpectedRounds
  have hnonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 (M - 1), outageProb snr (t * L) (R_init / (t : ℝ)) :=
    Finset.sum_nonneg fun t _ ↦ outageProb_nonneg _ _ _
  have hle : ∑ t ∈ Finset.Icc 1 (M - 1), outageProb snr (t * L) (R_init / (t : ℝ)) ≤
      ((M - 1 : ℕ) : ℝ) := by
    calc ∑ t ∈ Finset.Icc 1 (M - 1), outageProb snr (t * L) (R_init / (t : ℝ))
        ≤ ∑ _ ∈ Finset.Icc 1 (M - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ outageProb_le_one _ _ _
      _ = ((M - 1 : ℕ) : ℝ) := by simp [Nat.card_Icc]
  have hMcast : (1 : ℝ) + ((M - 1 : ℕ) : ℝ) = (M : ℝ) := by
    have : 1 + (M - 1) = M := Nat.add_sub_of_le hM
    exact_mod_cast this
  exact ⟨by linarith, by linarith⟩

/-- $\mathbb{E}[\mathcal{T}]$ is monotonically nondecreasing in $R_{\mathrm{init}}$. -/
theorem harqExpectedRounds_mono_rate (snr : ℝ) (L M : ℕ) :
    Monotone (harqExpectedRounds snr L M) := by
  intro R₁ R₂ hR
  unfold harqExpectedRounds
  refine add_le_add le_rfl (Finset.sum_le_sum fun t ht ↦ ?_)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.2 (by simp only [Finset.mem_Icc] at ht; omega)
  exact outageProb_mono_rate snr (t * L) (div_le_div_of_nonneg_right hR htpos.le)

/-- For $\snr > 0$, $L \ge 1$, and $M \ge 2$, the expected number of HARQ rounds
$R_{\mathrm{init}} \mapsto \mathbb{E}[\mathcal{T}]$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_harqExpectedRounds {snr : ℝ} (hsnr : 0 < snr) {L M : ℕ} (hL : 1 ≤ L)
    (hM : 2 ≤ M) : StrictMonoOn (harqExpectedRounds snr L M) (Ici 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  unfold harqExpectedRounds
  have hne : (Finset.Icc 1 (M - 1)).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  refine add_lt_add_of_le_of_lt le_rfl (Finset.sum_lt_sum_of_nonempty hne fun t ht ↦ ?_)
  simp only [Finset.mem_Icc] at ht
  have htpos : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have htL : 1 ≤ t * L := Nat.mul_le_mul ht.1 hL
  exact strictMonoOn_outageProb hsnr htL (div_nonneg hR₁ htpos.le) (div_nonneg hR₂ htpos.le)
    (div_lt_div_of_pos_right hlt htpos)

/-- For $\snr > 0$ and $L \ge 1$, `harqExpectedRounds snr L M` is continuous on $\mathbb{R}$. -/
theorem continuous_harqExpectedRounds {snr : ℝ} (hsnr : 0 < snr) {L : ℕ} (hL : 1 ≤ L) (M : ℕ) :
    Continuous (harqExpectedRounds snr L M) := by
  unfold harqExpectedRounds
  have hsum : ∀ s : Finset ℕ, (∀ t ∈ s, 1 ≤ t) →
      Continuous fun R : ℝ ↦ ∑ t ∈ s, outageProb snr (t * L) (R / (t : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact continuous_const
    | insert a s ha ih =>
      intro hs
      have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ t ∈ s, 1 ≤ t := fun t ht ↦ hs t (Finset.mem_insert_of_mem ht)
      have h1 : Continuous fun R : ℝ ↦ outageProb snr (a * L) (R / (a : ℝ)) :=
        (continuous_outageProb hsnr (Nat.mul_le_mul ha1 hL)).comp (continuous_id.div_const (a : ℝ))
      simp_rw [Finset.sum_insert ha]
      exact h1.add (ih hs')
  exact continuous_const.add (hsum _ fun t ht ↦ (Finset.mem_Icc.1 ht).1)

/-- For $\snr > 0$, $L \ge 1$, and $M \ge 1$, `harqGoodput snr L M` is continuous on
$\mathbb{R}$. -/
theorem continuous_harqGoodput {snr : ℝ} (hsnr : 0 < snr) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) :
    Continuous (harqGoodput snr L M) := by
  unfold harqGoodput harqPostOutageProb
  have hML : 1 ≤ M * L := Nat.mul_le_mul hM hL
  have hnum : Continuous fun R : ℝ ↦ R * (1 - outageProb snr (M * L) (R / (M : ℝ))) :=
    continuous_id.mul (continuous_const.sub
      ((continuous_outageProb hsnr hML).comp (continuous_id.div_const (M : ℝ))))
  refine hnum.div (continuous_harqExpectedRounds hsnr hL M) fun R ↦ ?_
  linarith [(harqExpectedRounds_bounds snr L hM R).1]

/-- At $M = 1$, HARQ reverts identically to simple ARQ (Section V, line 716):
`harqGoodput snr L 1 R = rateGoodput snr L R`. -/
theorem harqGoodput_one_eq_rateGoodput (snr : ℝ) (L : ℕ) (R : ℝ) :
    harqGoodput snr L 1 R = rateGoodput snr L R := by
  rw [harqGoodput_def, harqPostOutageProb_def, harqExpectedRounds_def, rateGoodput_def]
  simp

/-- At $M = 1$, optimal HARQ initial rates coincide identically with optimal non-HARQ
transmission rates at diversity order $L$. -/
theorem isOptimalHarqRate_one_iff (snr : ℝ) (L : ℕ) (R : ℝ) :
    IsOptimalHarqRate snr L 1 R ↔ IsOptimalTxRate snr L R := by
  constructor
  · rintro ⟨h0, hmax⟩
    refine ⟨h0, fun R' hR' ↦ ?_⟩
    simpa [harqGoodput_one_eq_rateGoodput] using hmax R' hR'
  · rintro ⟨h0, hmax⟩
    refine ⟨h0, fun R' hR' ↦ ?_⟩
    simpa [harqGoodput_one_eq_rateGoodput] using hmax R' hR'

/-- Factorization of HARQ goodput (Eq. (32)):
$\eta_{\mathrm{HARQ}}(\snr, L, M, R_{\mathrm{init}}) =
\eta_{\mathrm{non\text{-}HARQ}}(\snr, ML, R_{\mathrm{init}}/M) \cdot
\frac{M}{\mathbb{E}[\mathcal{T}]}$. -/
theorem harqGoodput_factorization (snr : ℝ) (L : ℕ) {M : ℕ} (hM : 1 ≤ M) (R_init : ℝ) :
    harqGoodput snr L M R_init =
      rateGoodput snr (M * L) (R_init / (M : ℝ)) *
        ((M : ℝ) / harqExpectedRounds snr L M R_init) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  rw [harqGoodput_def, rateGoodput_def, harqPostOutageProb_def]
  field_simp [hMpos.ne']

/-- For $\snr > 0$, $L \ge 1$, and $M \ge 1$, HARQ goodput vanishes as
$R_{\mathrm{init}} \to \infty$. -/
theorem tendsto_harqGoodput_atTop {snr : ℝ} (hsnr : 0 < snr) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) :
    Tendsto (harqGoodput snr L M) atTop (𝓝 0) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hML : 1 ≤ M * L := Nat.mul_le_mul hM hL
  have hdiv : Tendsto (fun R : ℝ ↦ R / (M : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_div_const hMpos tendsto_id
  have hupper : Tendsto (fun R : ℝ ↦ (M : ℝ) * rateGoodput snr (M * L) (R / (M : ℝ)))
      atTop (𝓝 0) := by
    have h0 := ((tendsto_rateGoodput_atTop hsnr hML).comp hdiv).const_mul (M : ℝ)
    rwa [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [harqGoodput_def, harqPostOutageProb_def]
    have hT := (harqExpectedRounds_bounds snr L hM R).1
    exact div_nonneg (mul_nonneg hR (by linarith [outageProb_le_one snr (M * L) (R / (M : ℝ))]))
      (by linarith)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [harqGoodput_factorization snr L hM R]
    have hT := (harqExpectedRounds_bounds snr L hM R).1
    have hfac_le : (M : ℝ) / harqExpectedRounds snr L M R ≤ (M : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hrg_nonneg : 0 ≤ rateGoodput snr (M * L) (R / (M : ℝ)) := by
      rw [rateGoodput_def]
      exact mul_nonneg (div_nonneg hR hMpos.le)
        (by linarith [outageProb_le_one snr (M * L) (R / (M : ℝ))])
    calc rateGoodput snr (M * L) (R / (M : ℝ)) * ((M : ℝ) / harqExpectedRounds snr L M R)
        ≤ rateGoodput snr (M * L) (R / (M : ℝ)) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hfac_le hrg_nonneg
      _ = (M : ℝ) * rateGoodput snr (M * L) (R / (M : ℝ)) := mul_comm _ _

/-- For every $\snr > 0$, $L \ge 1$, and $M \ge 1$, there exists a goodput-maximizing HARQ initial
rate $R_{\mathrm{init}}^\star \ge 0$. -/
theorem exists_isOptimalHarqRate {snr : ℝ} (hsnr : 0 < snr) {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) :
    ∃ R_star : ℝ, IsOptimalHarqRate snr L M R_star := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hML : 1 ≤ M * L := Nat.mul_le_mul hM hL
  have hposM : 0 < harqGoodput snr L M (M : ℝ) := by
    rw [harqGoodput_factorization snr L hM (M : ℝ), div_self hMpos.ne']
    have hrg : 0 < rateGoodput snr (M * L) 1 := rateGoodput_pos_at_one hsnr hML
    have hT := (harqExpectedRounds_bounds snr L hM (M : ℝ)).1
    exact mul_pos hrg (div_pos hMpos (by linarith))
  have hev := (tendsto_order.1 (tendsto_harqGoodput_atTop hsnr hL hM)).2
    (harqGoodput snr L M (M : ℝ)) hposM
  rw [eventually_atTop] at hev
  obtain ⟨B, hB⟩ := hev
  set M_bound : ℝ := max (M : ℝ) B
  have hMle : (M : ℝ) ≤ M_bound := le_max_left (M : ℝ) B
  have hBle : B ≤ M_bound := le_max_right (M : ℝ) B
  have hne : (Icc (0 : ℝ) M_bound).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨R_star, hR_mem, hR_max⟩ :=
    isCompact_Icc.exists_isMaxOn hne (continuous_harqGoodput hsnr hL hM).continuousOn
  refine ⟨R_star, hR_mem.1, fun R hR ↦ ?_⟩
  rcases le_or_gt R M_bound with hle | hgt
  · exact hR_max ⟨hR, hle⟩
  · have hltM : harqGoodput snr L M R < harqGoodput snr L M (M : ℝ) :=
      hB R (le_trans hBle hgt.le)
    have hM_le_star : harqGoodput snr L M (M : ℝ) ≤ harqGoodput snr L M R_star :=
      hR_max ⟨hMpos.le, hMle⟩
    linarith

/-- **Theorem 1 (Section V, repaired)**:
For any $\snr > 0$, per-round diversity order $L \ge 1$, and maximum HARQ rounds $M \ge 2$,
if $R_{\mathrm{non\text{-}HARQ}}^\star$ maximizes non-HARQ goodput at diversity order $M L$ and
$R_{\mathrm{init}}^\star$ maximizes HARQ goodput, then
$R_{\mathrm{init}}^\star \le M \cdot R_{\mathrm{non\text{-}HARQ}}^\star(\snr, ML)$. -/
theorem theo1_harq_optimal_initial_rate_le_mul {snr R_nonharq R_harq : ℝ} {L M : ℕ}
    (hsnr : 0 < snr) (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hopt_nonharq : IsOptimalTxRate snr (M * L) R_nonharq)
    (hopt_harq : IsOptimalHarqRate snr L M R_harq) :
    R_harq ≤ (M : ℝ) * R_nonharq := by
  by_contra! hgt
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hML : 1 ≤ M * L := Nat.mul_le_mul hM1 hL
  have hpos_nonharq : 0 < rateGoodput snr (M * L) R_nonharq :=
    rateGoodput_pos_of_isOptimalTxRate hsnr hML hopt_nonharq
  have hr_nonneg : 0 ≤ R_harq / (M : ℝ) := div_nonneg hopt_harq.1 hMpos.le
  have hg_le : rateGoodput snr (M * L) (R_harq / (M : ℝ)) ≤
      rateGoodput snr (M * L) R_nonharq :=
    hopt_nonharq.2 (R_harq / (M : ℝ)) hr_nonneg
  have hT_bounds := harqExpectedRounds_bounds snr L hM1 ((M : ℝ) * R_nonharq)
  have hT_gt : harqExpectedRounds snr L M ((M : ℝ) * R_nonharq) <
      harqExpectedRounds snr L M R_harq :=
    strictMonoOn_harqExpectedRounds hsnr hL hM
      (mul_nonneg hMpos.le hopt_nonharq.1) hopt_harq.1 hgt
  have hfac_lt : (M : ℝ) / harqExpectedRounds snr L M R_harq <
      (M : ℝ) / harqExpectedRounds snr L M ((M : ℝ) * R_nonharq) :=
    div_lt_div_of_pos_left hMpos (by linarith [hT_bounds.1]) hT_gt
  have hharq_lt : harqGoodput snr L M R_harq < harqGoodput snr L M ((M : ℝ) * R_nonharq) := by
    rw [harqGoodput_factorization snr L hM1 R_harq,
      harqGoodput_factorization snr L hM1 ((M : ℝ) * R_nonharq),
      mul_div_cancel_left₀ _ hMpos.ne']
    have hfac_pos : 0 < (M : ℝ) / harqExpectedRounds snr L M R_harq :=
      div_pos hMpos (by linarith [hT_bounds.1, hT_gt])
    calc rateGoodput snr (M * L) (R_harq / (M : ℝ)) *
            ((M : ℝ) / harqExpectedRounds snr L M R_harq)
        ≤ rateGoodput snr (M * L) R_nonharq *
            ((M : ℝ) / harqExpectedRounds snr L M R_harq) :=
          mul_le_mul_of_nonneg_right hg_le hfac_pos.le
      _ < rateGoodput snr (M * L) R_nonharq *
            ((M : ℝ) / harqExpectedRounds snr L M ((M : ℝ) * R_nonharq)) :=
          mul_lt_mul_of_pos_left hfac_lt hpos_nonharq
  have hmax := hopt_harq.2 ((M : ℝ) * R_nonharq) (mul_nonneg hMpos.le hopt_nonharq.1)
  linarith

/-- Unified Theorem 1 covering all $M \ge 1$ (including the degenerate simple-ARQ case $M = 1$):
for any $\snr > 0$, $L \ge 1$, $M \ge 1$, and any optimal non-HARQ rate
$R_{\mathrm{non\text{-}HARQ}}^\star$ at diversity order $M L$, there exists an optimal HARQ initial
rate $R_{\mathrm{init}}^\star \le M \cdot R_{\mathrm{non\text{-}HARQ}}^\star$. -/
theorem theo1_harq_optimal_initial_rate_exists_le_mul {snr R_nonharq : ℝ} {L M : ℕ}
    (hsnr : 0 < snr) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hopt_nonharq : IsOptimalTxRate snr (M * L) R_nonharq) :
    ∃ R_harq : ℝ, IsOptimalHarqRate snr L M R_harq ∧ R_harq ≤ (M : ℝ) * R_nonharq := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · refine ⟨R_nonharq, ?_, by simp⟩
    rw [isOptimalHarqRate_one_iff]
    simpa [one_mul] using hopt_nonharq
  · obtain ⟨R_harq, hopt_harq⟩ := exists_isOptimalHarqRate hsnr hL hM
    exact ⟨R_harq, hopt_harq,
      theo1_harq_optimal_initial_rate_le_mul hsnr hL hM2 hopt_nonharq hopt_harq⟩

/-- Open conjecture from Section V of Wu and Jindal (`arXiv:0904.0226v2`):
for every $\snr > 0$, per-round diversity order $L \ge 1$, and maximum HARQ rounds $M \ge 2$,
the goodput-maximizing initial rate with HARQ is strictly larger than the goodput-maximizing
rate without HARQ for equal per-round diversity order $L$. -/
def HarqOptimalInitialRateConjecture : Prop :=
  ∀ (snr : ℝ) (L M : ℕ), 0 < snr → 1 ≤ L → 2 ≤ M →
    ∀ R_single R_harq : ℝ,
      IsOptimalTxRate snr L R_single →
      IsOptimalHarqRate snr L M R_harq →
      R_single < R_harq

end Papers.arxiv_0904_0226
