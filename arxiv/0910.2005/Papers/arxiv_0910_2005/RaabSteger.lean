module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Papers.arxiv_0910_2005.RandomLoading

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Raab–Steger Maximum-Load Asymptotics: Logarithmic Regime Upper Bound & Second-Moment Tools

Formalizes the Raab–Steger (1998) Theorem 1 logarithmic-regime ($m = c n \ln n$) upper bound,
exact single-bin and pair-bin load counts, second-moment lower bound on
$\Pr\{\mathrm{maxBinLoad}\,\omega \ge k\}$, and the exact Lambert-$W$ implicit identity from
Theorem 3 (`thm:gamma1`, line 589) of Fan Zhang and Henry D. Pfister,
*Modulation Codes for Flash Memory Based on Load-Balancing Theory* (`arXiv:0910.2005v1`).
The two-sided concentration bounds and end-to-end Theorem 3 (`thm:gamma1`) storage-efficiency
results are formalized in `Papers.«arxiv-0910.2005».RaabStegerLinear`.

## Main declarations

* `raabStegerRoot_lambertW_eq`: exact Lambert-$W$ identity
  $c = -d(c)\, W_0\!\left(-e^{-1 - 1/d(c)}\right)$ (Theorem 3 proof, line 589).
* `binLoadEqEvent`, `binLoadPairEqEvent`, `card_binLoadEqEvent`,
  `uniformBallsProb_binLoadEqEvent`, `card_binLoadPairEqEvent`,
  `uniformBallsProb_binLoadPairEqEvent_le`, `inv_add_le_uniformBallsProb_le_maxBinLoad`:
  exact single-bin and pair-bin load counts and second-moment lower bound on
  $\Pr\{\mathrm{maxBinLoad}\,\omega \ge k\}$.
* `factorial_le_exp_mul_self_div_exp_pow`: elementary factorial upper bound
  $k! \le e k (k / e)^k$ for $k \ge 1$.
* `singleBinEqProb`, `singleBinEqProb_eq_of_pos`, `uniformBallsProb_le_one`,
  `uniformBallsProb_filter_mono`, `tendsto_uniformBallsProb_inter_one`,
  `tendsto_log_natCast_atTop`, `tendsto_inv_natCast_atTop`, `tendsto_natCast_div_pred_atTop`,
  `tendsto_log_div_self`, `tendsto_log_div_natCast_atTop`, `tendsto_exp_mul_div_self_atTop`,
  `log_raabSteger_eq`: shared probability and asymptotic helper lemmas reused across regimes.
* `tendsto_uniformBallsProb_maxBinLoad_le_raabStegerRoot`:
  Raab–Steger (1998) Theorem 1 upper bound in the logarithmic regime $m = c n \ln n$.
-/

public section

namespace Papers.arxiv_0910_2005

open Filter Topology
open scoped BigOperators

/-! ### Part 1: Exact Lambert-$W$ Identity (Theorem 3, line 589) -/

/-- Exact Lambert-$W$ implicit identity from the proof of Theorem 3 (`thm:gamma1`, line 589):
for every $c > 0$, $c = -d(c)\, W_0\!\left(-e^{-1 - 1/d(c)}\right)$, where
$d(c) = \mathrm{raabStegerRoot}\,c$. -/
theorem raabStegerRoot_lambertW_eq {c : ℝ} (hc : 0 < c) :
    c = -raabStegerRoot c * Real.lambertW (-Real.exp (-1 - 1 / raabStegerRoot c)) := by
  set d : ℝ := raabStegerRoot c
  have hcd : c < d := lt_raabStegerRoot hc
  have hd : 0 < d := hc.trans hcd
  have hdiv : c / d < 1 := (div_lt_one hd).mpr hcd
  have hw : (-1 : ℝ) ≤ -c / d := by rw [neg_div]; linarith
  have heq : (-c / d) * Real.exp (-c / d) = -Real.exp (-1 - 1 / d) :=
    (raabStegerFunc_eq_zero_iff_lambertW hc hd).mp (raabStegerFunc_raabStegerRoot hc)
  have hW : Real.lambertW (-Real.exp (-1 - 1 / d)) = -c / d := by
    rw [← heq, Real.lambertW_mul_exp_self hw]
  rw [hW]
  have hd_ne : d ≠ 0 := hd.ne'
  field_simp

/-! ### Part 2: Exact Single-Bin / Pair-Bin Counts and Second-Moment Lower Bound -/

/-- The event $\{\omega \mid \mathrm{binLoad}\,\omega\,j = k\}$ that bin $j$ receives
exactly $k$ balls. -/
def binLoadEqEvent (m n : ℕ) (j : Fin n) (k : ℕ) : Finset (BallsConfig m n) :=
  Finset.univ.filter fun ω ↦ binLoad ω j = k

@[simp]
theorem mem_binLoadEqEvent_iff {m n k : ℕ} {j : Fin n} {ω : BallsConfig m n} :
    ω ∈ binLoadEqEvent m n j k ↔ binLoad ω j = k := by
  simp [binLoadEqEvent]

/-- The event
$\{\omega \mid \mathrm{binLoad}\,\omega\,j_1 = k \wedge \mathrm{binLoad}\,\omega\,j_2 = k\}$
that bins $j_1$ and $j_2$ both receive exactly $k$ balls. -/
def binLoadPairEqEvent (m n : ℕ) (j₁ j₂ : Fin n) (k : ℕ) : Finset (BallsConfig m n) :=
  Finset.univ.filter fun ω ↦ binLoad ω j₁ = k ∧ binLoad ω j₂ = k

@[simp]
theorem mem_binLoadPairEqEvent_iff {m n k : ℕ} {j₁ j₂ : Fin n} {ω : BallsConfig m n} :
    ω ∈ binLoadPairEqEvent m n j₁ j₂ k ↔ binLoad ω j₁ = k ∧ binLoad ω j₂ = k := by
  simp [binLoadPairEqEvent]

private lemma card_ne_fin {n : ℕ} (j : Fin n) : Fintype.card {b : Fin n // b ≠ j} = n - 1 := by
  let e : {b : Fin n // b ≠ j} ≃ ↥(Finset.univ.erase j) :=
    Equiv.subtypeEquivRight fun b ↦ by simp
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_univ, Fintype.card_fin]

private lemma card_ne_two_fin {n : ℕ} {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    Fintype.card {b : Fin n // b ≠ j₁ ∧ b ≠ j₂} = n - 2 := by
  let e : {b : Fin n // b ≠ j₁ ∧ b ≠ j₂} ≃ ↥((Finset.univ.erase j₁).erase j₂) :=
    Equiv.subtypeEquivRight fun b ↦ by simp [and_comm]
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]

private def exactSubsetInBinEvent (m n : ℕ) (j : Fin n) (S : Finset (Fin m)) :
    Finset (BallsConfig m n) :=
  Finset.univ.filter fun ω ↦ ∀ i : Fin m, ω i = j ↔ i ∈ S

private lemma card_exactSubsetInBinEvent (m n : ℕ) (j : Fin n) (S : Finset (Fin m)) :
    (exactSubsetInBinEvent m n j S).card = (n - 1) ^ (m - S.card) := by
  classical
  let e : (↥(Sᶜ : Finset (Fin m)) → {b : Fin n // b ≠ j}) ≃
      ↥(exactSubsetInBinEvent m n j S) :=
    { toFun := fun g ↦
        ⟨fun i ↦ if hi : i ∈ S then j else (g ⟨i, Finset.mem_compl.mpr hi⟩).1, by
          simp only [exactSubsetInBinEvent, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i; by_cases hi : i ∈ S <;> simp [hi, fun h ↦ (g ⟨i, Finset.mem_compl.mpr h⟩).2]⟩
      invFun := fun ω i ↦
        ⟨ω.1 i.1, fun h ↦ Finset.mem_compl.mp i.2 ((Finset.mem_filter.mp ω.2).2 i.1 |>.mp h)⟩
      left_inv := fun g ↦ by ext ⟨i, hi⟩; simp [Finset.mem_compl.mp hi]
      right_inv := fun ω ↦ by
        ext i; have hmem := (Finset.mem_filter.mp ω.2).2 i
        by_cases hi : i ∈ S <;> simp [hi, hmem.mpr] }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, card_ne_fin j]

/-- Exact combinatorial count of configurations in which bin $j$ receives $k$ balls:
$|\{\omega \mid \mathrm{binLoad}\,\omega\,j = k\}| = \binom{m}{k} (n - 1)^{m - k}$. -/
theorem card_binLoadEqEvent {m n k : ℕ} (j : Fin n) :
    (binLoadEqEvent m n j k).card = m.choose k * (n - 1) ^ (m - k) := by
  classical
  let P := Finset.powersetCard k (Finset.univ : Finset (Fin m))
  have hbi : binLoadEqEvent m n j k = P.biUnion (exactSubsetInBinEvent m n j) := by
    ext ω; simp only [mem_binLoadEqEvent_iff, Finset.mem_biUnion, P, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exactSubsetInBinEvent, Finset.mem_filter, Finset.mem_univ]
    constructor
    · intro hcard; exact ⟨Finset.univ.filter (fun i : Fin m ↦ ω i = j), hcard, fun i ↦ by simp⟩
    · rintro ⟨S, hScard, hS⟩
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ ω i = j) = S := by ext i; simp [hS i]
      rw [binLoad_def, hfilt, hScard]
  have hdisj : Set.PairwiseDisjoint (P : Set (Finset (Fin m))) (exactSubsetInBinEvent m n j) := by
    intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ω h₁ h₂
    simp only [exactSubsetInBinEvent, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    apply hne; ext i; rw [← h₁ i, ← h₂ i]
  rw [hbi, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl (fun S hS ↦ by
      rw [card_exactSubsetInBinEvent, (Finset.mem_powersetCard.mp hS).2]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Exact binomial probability that bin $j$ receives $k$ balls ($k \le m$):
$\Pr\{\mathrm{binLoad}\,\omega\,j = k\} = \binom{m}{k} (1/n)^k (1 - 1/n)^{m - k}$. -/
theorem uniformBallsProb_binLoadEqEvent {m n k : ℕ} (j : Fin n) (hk : k ≤ m) :
    uniformBallsProb (binLoadEqEvent m n j k) =
      (m.choose k : ℝ) * (1 / (n : ℝ)) ^ k * (1 - 1 / (n : ℝ)) ^ (m - k) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr j.pos).ne'
  rw [uniformBallsProb_def, card_binLoadEqEvent j, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_pred j.pos]
  have hpow : (n : ℝ) ^ m = (n : ℝ) ^ k * (n : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have hsub : (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
  rw [hpow, hsub, div_pow, div_pow, one_pow]; field_simp

private def exactPairInBinEvent (m n : ℕ) (j₁ j₂ : Fin n) (S₁ S₂ : Finset (Fin m)) :
    Finset (BallsConfig m n) :=
  Finset.univ.filter fun ω ↦
    (∀ i : Fin m, ω i = j₁ ↔ i ∈ S₁) ∧ (∀ i : Fin m, ω i = j₂ ↔ i ∈ S₂)

private lemma card_exactPairInBinEvent {m n : ℕ} {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂)
    {S₁ S₂ : Finset (Fin m)} (hdisj : Disjoint S₁ S₂) :
    (exactPairInBinEvent m n j₁ j₂ S₁ S₂).card = (n - 2) ^ (m - (S₁.card + S₂.card)) := by
  classical
  let e : (↥((S₁ ∪ S₂)ᶜ : Finset (Fin m)) → {b : Fin n // b ≠ j₁ ∧ b ≠ j₂}) ≃
      ↥(exactPairInBinEvent m n j₁ j₂ S₁ S₂) :=
    { toFun := fun g ↦
        ⟨fun i ↦ if hi₁ : i ∈ S₁ then j₁ else if hi₂ : i ∈ S₂ then j₂
          else (g ⟨i, by simp [Finset.mem_compl, hi₁, hi₂]⟩).1, by
          simp only [exactPairInBinEvent, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
          · by_cases hi₁ : i ∈ S₁
            · simp [hi₁]
            · by_cases hi₂ : i ∈ S₂ <;> simp [hi₁, hi₂, hj.symm, fun h ↦ (g _).2.1 h]
          · by_cases hi₁ : i ∈ S₁
            · have hi₂ : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi₁; simp [hi₁, hi₂, hj]
            · by_cases hi₂ : i ∈ S₂ <;> simp [hi₁, hi₂, fun h ↦ (g _).2.2 h]⟩
      invFun := fun ω i ↦
        ⟨ω.1 i.1, by
          have hmem := (Finset.mem_filter.mp ω.2).2
          have hic : i.1 ∉ S₁ ∪ S₂ := Finset.mem_compl.mp i.2; rw [Finset.mem_union, not_or] at hic
          exact ⟨fun h1 ↦ hic.1 ((hmem.1 i.1).mp h1), fun h2 ↦ hic.2 ((hmem.2 i.1).mp h2)⟩⟩
      left_inv := fun g ↦ by
        ext ⟨i, hi⟩; have hic : i ∉ S₁ ∪ S₂ := Finset.mem_compl.mp hi
        rw [Finset.mem_union, not_or] at hic; simp [hic.1, hic.2]
      right_inv := fun ω ↦ by
        ext i; have hmem := (Finset.mem_filter.mp ω.2).2
        by_cases hi₁ : i ∈ S₁
        · simp [hi₁, (hmem.1 i).mpr hi₁]
        · by_cases hi₂ : i ∈ S₂ <;> simp [hi₁, hi₂, (hmem.2 i).mpr] }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, card_ne_two_fin hj]

/-- Exact combinatorial count of configurations in which distinct bins $j_1 \ne j_2$ each
receive $k$ balls:
$|\{\omega \mid \mathrm{binLoad}\,\omega\,j_1 = k \wedge \mathrm{binLoad}\,\omega\,j_2 = k\}| =
\binom{m}{k} \binom{m - k}{k} (n - 2)^{m - 2k}$. -/
theorem card_binLoadPairEqEvent {m n k : ℕ} {j₁ j₂ : Fin n} (hj : j₁ ≠ j₂) :
    (binLoadPairEqEvent m n j₁ j₂ k).card =
      m.choose k * (m - k).choose k * (n - 2) ^ (m - 2 * k) := by
  classical
  let P₁ := Finset.powersetCard k (Finset.univ : Finset (Fin m))
  let P₂ : Finset (Fin m) → Finset (Finset (Fin m)) := fun S₁ ↦
    Finset.powersetCard k (S₁ᶜ : Finset (Fin m))
  have hbi : binLoadPairEqEvent m n j₁ j₂ k =
      P₁.biUnion fun S₁ ↦ (P₂ S₁).biUnion (exactPairInBinEvent m n j₁ j₂ S₁) := by
    ext ω; simp only [mem_binLoadPairEqEvent_iff, Finset.mem_biUnion, P₁, P₂,
      Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exactPairInBinEvent, Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨h1, h2⟩
      let S₁ := Finset.univ.filter fun i : Fin m ↦ ω i = j₁
      let S₂ := Finset.univ.filter fun i : Fin m ↦ ω i = j₂
      have hsub : S₂ ⊆ S₁ᶜ := fun i hi ↦ by
        simp only [S₁, S₂, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [hi]; exact hj.symm
      exact ⟨S₁, h1, S₂, ⟨hsub, h2⟩, fun i ↦ by simp [S₁], fun i ↦ by simp [S₂]⟩
    · rintro ⟨S₁, hS₁, S₂, ⟨_, hS₂⟩, h1, h2⟩
      have hf₁ : Finset.univ.filter (fun i : Fin m ↦ ω i = j₁) = S₁ := by ext i; simp [h1 i]
      have hf₂ : Finset.univ.filter (fun i : Fin m ↦ ω i = j₂) = S₂ := by ext i; simp [h2 i]
      simp only [binLoad_def]; rw [hf₁, hf₂, hS₁, hS₂]; exact ⟨rfl, rfl⟩
  have hdisj₁ : Set.PairwiseDisjoint (P₁ : Set (Finset (Fin m)))
      (fun S₁ ↦ (P₂ S₁).biUnion (exactPairInBinEvent m n j₁ j₂ S₁)) := by
    intro S₁ _ S₁' _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ω h₁ h₂
    simp only [Finset.mem_biUnion, exactPairInBinEvent, Finset.mem_filter, Finset.mem_univ,
      true_and] at h₁ h₂
    rcases h₁ with ⟨_, _, h1a, _⟩; rcases h₂ with ⟨_, _, h2a, _⟩; apply hne; ext i; rw [← h1a i,
      ← h2a i]
  have hdisj₂ : ∀ S₁ : Finset (Fin m),
      Set.PairwiseDisjoint (P₂ S₁ : Set (Finset (Fin m))) (exactPairInBinEvent m n j₁ j₂ S₁) := by
    intro S₁ S₂ _ S₂' _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ω h₁ h₂
    simp only [exactPairInBinEvent, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    apply hne; ext i; rw [← h₁.2 i, ← h₂.2 i]
  rw [hbi, Finset.card_biUnion hdisj₁,
    Finset.sum_congr rfl (fun S₁ hS₁ ↦ by
      have hS₁c : S₁.card = k := (Finset.mem_powersetCard.mp hS₁).2
      rw [Finset.card_biUnion (hdisj₂ S₁),
        Finset.sum_congr rfl (fun S₂ hS₂ ↦ by
          have hmem := Finset.mem_powersetCard.mp hS₂
          have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
            Finset.mem_compl.mp (hmem.1 hx₂) hx₁
          rw [card_exactPairInBinEvent hj hdisj, hS₁c, hmem.2, ← two_mul]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hS₁c,
        smul_eq_mul]),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_assoc]

/-- Pairwise second-moment probability ratio inequality for distinct bins $j_1 \ne j_2$,
$n \ge 2$, and $2k \le m$:
$\Pr\{\mathrm{binLoad}\,\omega\,j_1 = k \wedge \mathrm{binLoad}\,\omega\,j_2 = k\} \le
\Pr\{\mathrm{binLoad}\,\omega\,j_1 = k\}^2 \left(1 + \frac{1}{n - 1}\right)^{2k}$. -/
theorem uniformBallsProb_binLoadPairEqEvent_le {m n k : ℕ} {j₁ j₂ : Fin n}
    (hj : j₁ ≠ j₂) (hn : 2 ≤ n) (h2k : 2 * k ≤ m) :
    uniformBallsProb (binLoadPairEqEvent m n j₁ j₂ k) ≤
      uniformBallsProb (binLoadEqEvent m n j₁ k) ^ 2 *
        (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k) := by
  have hk : k ≤ m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_sub1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn_sub2_nonneg : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  rw [uniformBallsProb_binLoadEqEvent j₁ hk, uniformBallsProb_def]
  rw [card_binLoadPairEqEvent hj, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn]
  have hbase_le : (n : ℝ) - 2 ≤ ((n : ℝ) - 1) ^ 2 / (n : ℝ) := by rw [le_div_iff₀ hn_pos]; nlinarith
  have hpow_le := pow_le_pow_left₀ hn_sub2_nonneg hbase_le (m - 2 * k)
  have hchoose_le : ((m - k).choose k : ℝ) ≤ (m.choose k : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k (Nat.sub_le m k)
  have hnum_le : (m.choose k : ℝ) * ((m - k).choose k : ℝ) * ((n : ℝ) - 2) ^ (m - 2 * k) ≤
      (m.choose k : ℝ) ^ 2 * (((n : ℝ) - 1) ^ 2 / (n : ℝ)) ^ (m - 2 * k) := by
    rw [sq]; exact mul_le_mul (mul_le_mul_of_nonneg_left hchoose_le (Nat.cast_nonneg _)) hpow_le
      (pow_nonneg hn_sub2_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  refine (div_le_div_of_nonneg_right hnum_le (pow_nonneg hn_pos.le m)).trans_eq ?_
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'; have hn1_ne : (n : ℝ) - 1 ≠ 0 := hn_sub1_pos.ne'
  have h1sub : (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
  have h1add : (1 : ℝ) + 1 / ((n : ℝ) - 1) = (n : ℝ) / ((n : ℝ) - 1) := by field_simp; ring
  have hpow_n : (n : ℝ) ^ ((m - k) * 2) = (n : ℝ) ^ (m - 2 * k) * (n : ℝ) ^ m := by
    rw [← pow_add]; congr 1; omega
  have hpow_n1 : ((n : ℝ) - 1) ^ ((m - k) * 2) =
      ((n : ℝ) - 1) ^ (2 * (m - 2 * k)) * ((n : ℝ) - 1) ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  rw [h1sub, h1add]; simp only [div_pow, mul_pow, one_pow, ← pow_mul]
  rw [hpow_n1, hpow_n, mul_comm k 2]; field_simp

private lemma sum_binLoad_indicator_eq {m n k : ℕ} (hn : 2 ≤ n) :
    let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
    let Z : BallsConfig m n → ℝ := fun ω ↦
      ((Finset.univ.filter fun j : Fin n ↦ binLoad ω j = k).card : ℝ)
    (∑ ω : BallsConfig m n, Z ω = (n : ℝ) * ((binLoadEqEvent m n j₀ k).card : ℝ)) ∧
    (∑ ω : BallsConfig m n, Z ω ^ 2 =
      (n : ℝ) * ((binLoadEqEvent m n j₀ k).card : ℝ) +
        (n : ℝ) * ((n : ℝ) - 1) * ((binLoadPairEqEvent m n j₀ j₁ k).card : ℝ)) := by
  classical
  intro j₀ j₁ Z; have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  have hZ_bin : ∀ ω : BallsConfig m n,
      Z ω = ∑ j : Fin n, if binLoad ω j = k then (1 : ℝ) else 0 := fun ω ↦ by simp [Z]
  refine ⟨?_, ?_⟩
  · simp_rw [hZ_bin]; rw [Finset.sum_comm]
    have hcol : ∀ j : Fin n, (∑ ω : BallsConfig m n, if binLoad ω j = k then (1 : ℝ) else 0) =
        ((binLoadEqEvent m n j₀ k).card : ℝ) := fun j ↦ by
      have hf : (∑ ω : BallsConfig m n, if binLoad ω j = k then (1 : ℝ) else 0) =
          ((binLoadEqEvent m n j k).card : ℝ) := by simp [binLoadEqEvent]
      rw [hf, card_binLoadEqEvent j, card_binLoadEqEvent j₀]
    simp [hcol]
  · have hZ_sq : ∀ ω : BallsConfig m n, Z ω ^ 2 = ∑ i₁ : Fin n, ∑ i₂ : Fin n,
        if binLoad ω i₁ = k ∧ binLoad ω i₂ = k then (1 : ℝ) else 0 := fun ω ↦ by
      rw [sq, hZ_bin, Finset.sum_mul]; refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      by_cases h1 : binLoad ω i₁ = k <;> by_cases h2 : binLoad ω i₂ = k <;> simp [h1, h2]
    simp_rw [hZ_sq]; rw [Finset.sum_comm]
    have hinner : ∀ i₁ : Fin n,
        (∑ ω : BallsConfig m n, ∑ i₂ : Fin n,
          if binLoad ω i₁ = k ∧ binLoad ω i₂ = k then (1 : ℝ) else 0) =
        ∑ i₂ : Fin n, ((binLoadPairEqEvent m n i₁ i₂ k).card : ℝ) := fun i₁ ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i₂ _ ↦ by simp [binLoadPairEqEvent]
    simp_rw [hinner]
    have hrow : ∀ i₁ : Fin n, (∑ i₂ : Fin n, ((binLoadPairEqEvent m n i₁ i₂ k).card : ℝ)) =
        ((binLoadEqEvent m n j₀ k).card : ℝ) +
          ((n : ℝ) - 1) * ((binLoadPairEqEvent m n j₀ j₁ k).card : ℝ) := fun i₁ ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
      have hdiag : binLoadPairEqEvent m n i₁ i₁ k = binLoadEqEvent m n i₁ k := by ext ω; simp
      rw [hdiag, card_binLoadEqEvent i₁, card_binLoadEqEvent j₀]; congr 1
      have hoff : ∀ i₂ ∈ Finset.univ.erase i₁,
          ((binLoadPairEqEvent m n i₁ i₂ k).card : ℝ) =
          ((binLoadPairEqEvent m n j₀ j₁ k).card : ℝ) := fun i₂ hi₂ ↦ by
        rw [card_binLoadPairEqEvent (Finset.ne_of_mem_erase hi₂).symm,
          card_binLoadPairEqEvent hj01]
      rw [Finset.sum_congr rfl hoff,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred (by omega)]
    simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring

private lemma second_moment_algebra {n : ℝ} {m : ℕ} {p q r S : ℝ}
    (hn : 0 < n) (hn1 : 1 ≤ n) (hp : 0 < p) (hq0 : 0 ≤ q) (hr : 0 < r)
    (hcs : (n * (p * n ^ m)) ^ 2 ≤ S * (n * (p * n ^ m) + n * (n - 1) * (q * n ^ m)))
    (hq : n * (n - 1) * q ≤ (n * p) ^ 2 * r) :
    1 / (1 / (n * p) + r) ≤ S / n ^ m := by
  have hnm : 0 < n ^ m := pow_pos hn m
  have hden : 0 < n * p + (n * p) ^ 2 * r := by positivity
  have hS : 0 ≤ S := by
    have hpos1 : 0 < (n * (p * n ^ m)) ^ 2 := by positivity
    have hpos2 : 0 < n * (p * n ^ m) + n * (n - 1) * (q * n ^ m) := by
      have : 0 ≤ n * (n - 1) * (q * n ^ m) :=
        mul_nonneg (mul_nonneg hn.le (by linarith)) (mul_nonneg hq0 hnm.le)
      linarith [mul_pos hn (mul_pos hp hnm)]
    by_contra hlt; push Not at hlt
    nlinarith [mul_neg_of_neg_of_pos hlt hpos2]
  have hcs' : (n * p) ^ 2 * n ^ m ≤ S * (n * p + (n * p) ^ 2 * r) := by
    refine le_of_mul_le_mul_right ?_ hnm
    calc (n * p) ^ 2 * n ^ m * n ^ m = (n * (p * n ^ m)) ^ 2 := by ring
      _ ≤ S * (n * (p * n ^ m) + n * (n - 1) * (q * n ^ m)) := hcs
      _ = S * (n * p + n * (n - 1) * q) * n ^ m := by ring
      _ ≤ S * (n * p + (n * p) ^ 2 * r) * n ^ m := by gcongr
  have hdiv := (div_le_iff₀ hden).mpr hcs'
  have hrew : (n * p) ^ 2 * n ^ m / (n * p + (n * p) ^ 2 * r) =
      (1 / (1 / (n * p) + r)) * n ^ m := by
    have hnp : n * p ≠ 0 := (mul_pos hn hp).ne'; field_simp
  rw [hrew] at hdiv; exact (le_div_iff₀ hnm).mpr hdiv

/-- Second-moment lower bound on $\Pr\{\mathrm{maxBinLoad}\,\omega \ge k\}$:
for $n \ge 2$, $2k \le m$, and $p_k = \Pr\{\mathrm{binLoad}\,\omega\,0 = k\} > 0$,
$\frac{1}{1 / (n p_k) + (1 + 1/(n - 1))^{2k}} \le \Pr\{k \le \mathrm{maxBinLoad}\,\omega\}$. -/
theorem inv_add_le_uniformBallsProb_le_maxBinLoad {m n k : ℕ}
    (hn : 2 ≤ n) (h2k : 2 * k ≤ m)
    (hp : 0 < uniformBallsProb (binLoadEqEvent m n ⟨0, by omega⟩ k)) :
    1 / (1 / ((n : ℝ) * uniformBallsProb (binLoadEqEvent m n ⟨0, by omega⟩ k)) +
        (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k)) ≤
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig m n ↦ k ≤ maxBinLoad ω) := by
  classical
  let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨1, by omega⟩
  have hj01 : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let Z : BallsConfig m n → ℝ := fun ω ↦
    ((Finset.univ.filter fun j : Fin n ↦ binLoad ω j = k).card : ℝ)
  let S : Finset (BallsConfig m n) := Finset.univ.filter fun ω : BallsConfig m n ↦
    0 < (Finset.univ.filter fun j : Fin n ↦ binLoad ω j = k).card
  have hS_sub : S ⊆ Finset.univ.filter fun ω : BallsConfig m n ↦ k ≤ maxBinLoad ω := by
    intro ω hω; rw [Finset.mem_filter] at hω ⊢
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hω.2
    exact ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hj).2 ▸ binLoad_le_maxBinLoad ω j⟩
  have hZ_zero : ∀ ω : BallsConfig m n, ω ∉ S → Z ω = 0 := fun ω hω ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hω
    simp [Z, hω]
  have hcs : (∑ ω : BallsConfig m n, Z ω) ^ 2 ≤ (S.card : ℝ) * ∑ ω : BallsConfig m n, Z ω ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun ω _ hω ↦ hZ_zero ω hω,
      ← Finset.sum_subset (Finset.subset_univ S) fun ω _ hω ↦ by simp [hZ_zero ω hω]]
    simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq S Z (fun _ ↦ (1 : ℝ))
  obtain ⟨hZ_sum, hZ_sq_sum⟩ := sum_binLoad_indicator_eq (m := m) (k := k) hn
  set p : ℝ := uniformBallsProb (binLoadEqEvent m n j₀ k)
  set q : ℝ := uniformBallsProb (binLoadPairEqEvent m n j₀ j₁ k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  have hcard_p : ((binLoadEqEvent m n j₀ k).card : ℝ) = p * (n : ℝ) ^ m := by
    dsimp [p]; rw [uniformBallsProb_def]; field_simp
  have hcard_q : ((binLoadPairEqEvent m n j₀ j₁ k).card : ℝ) = q * (n : ℝ) ^ m := by
    dsimp [q]; rw [uniformBallsProb_def]; field_simp
  rw [hZ_sum, hZ_sq_sum, hcard_p, hcard_q] at hcs
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hq_le := uniformBallsProb_binLoadPairEqEvent_le hj01 hn h2k
  have hq_term : (n : ℝ) * ((n : ℝ) - 1) * q ≤
      ((n : ℝ) * p) ^ 2 * (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k) := by
    have h1 : (n : ℝ) * ((n : ℝ) - 1) * q ≤
        ((n : ℝ) * ((n : ℝ) - 1) * p ^ 2) * (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k) := by
      calc (n : ℝ) * ((n : ℝ) - 1) * q
          ≤ (n : ℝ) * ((n : ℝ) - 1) * (p ^ 2 * (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hq_le (mul_nonneg hn_pos.le (by linarith))
        _ = _ := by ring
    exact h1.trans (by
      have hnn : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hpow_nonneg : 0 ≤ (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k) := by
        have : 0 < (n : ℝ) - 1 := by linarith
        positivity
      calc _ ≤ ((n : ℝ) ^ 2 * p ^ 2) * (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k) := by gcongr
        _ = _ := by ring)
  have hq0 : 0 ≤ q := by dsimp [q]; rw [uniformBallsProb_def]; positivity
  have hr_pos : 0 < (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k) := by
    have : 0 < (n : ℝ) - 1 := by linarith
    positivity
  have hprob_S : 1 / (1 / ((n : ℝ) * p) + (1 + 1 / ((n : ℝ) - 1)) ^ (2 * k)) ≤
      uniformBallsProb S :=
    second_moment_algebra hn_pos (by linarith) hp hq0 hr_pos hcs hq_term
  refine hprob_S.trans ?_; rw [uniformBallsProb_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS_sub)) hnm_pos.le

private lemma exp_one_le_one_add_inv_pow_succ {k : ℕ} (hk : 1 ≤ k) :
    Real.exp 1 ≤ (1 + 1 / (k : ℝ)) ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
  have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
  have hdiv_eq : ((k : ℝ) + 1) / (k : ℝ) = 1 + 1 / (k : ℝ) := by field_simp
  have hlog_inv : Real.log (1 + 1 / (k : ℝ)) = -Real.log ((k : ℝ) / ((k : ℝ) + 1)) := by
    rw [← hdiv_eq, Real.log_div hk1_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' hk1_pos.ne']; ring
  have h1 : 1 ≤ ((k : ℝ) + 1) * Real.log (1 + 1 / (k : ℝ)) := by
    have hle : 1 / ((k : ℝ) + 1) ≤ Real.log (1 + 1 / (k : ℝ)) := by linarith
    calc (1 : ℝ) = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := (mul_one_div_cancel hk1_pos.ne').symm
      _ ≤ ((k : ℝ) + 1) * Real.log (1 + 1 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hk1_pos.le
  have hpow_log : Real.log ((1 + 1 / (k : ℝ)) ^ (k + 1)) =
      ((k : ℝ) + 1) * Real.log (1 + 1 / (k : ℝ)) := by
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
  rwa [← hpow_log, ← Real.exp_le_exp, Real.exp_log (pow_pos (by positivity) (k + 1))] at h1

/-- Elementary factorial upper bound $k! \le e k (k / e)^k$ for all $k \ge 1$. -/
theorem factorial_le_exp_mul_self_div_exp_pow {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp [(Real.exp_pos 1).ne']
  | @succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hexp_pow : Real.exp 1 * (k : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) ^ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_right (exp_one_le_one_add_inv_pow_succ hk)
        (pow_nonneg hk_pos.le (k + 1))
      have h2 : (1 + 1 / (k : ℝ)) ^ (k + 1) * (k : ℝ) ^ (k + 1) = ((k : ℝ) + 1) ^ (k + 1) := by
        rw [← mul_pow]; congr 1; field_simp
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) :=
          mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) ^ (k + 1)) / Real.exp 1 ^ k := by rw [div_pow]; ring
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (k + 1) / Real.exp 1 ^ k := by gcongr
      _ = Real.exp 1 * ((k : ℝ) + 1) * (((k : ℝ) + 1) / Real.exp 1) ^ (k + 1) := by
          rw [div_pow, pow_succ (Real.exp 1) k]; field_simp

/-! ### Part 3: Raab–Steger (1998) Theorem 1 — Logarithmic Regime ($m = c n \ln n$) -/

/-- Exact probability that bin $0$ receives $k$ balls ($0$ when $n = 0$). -/
noncomputable def singleBinEqProb (m n k : ℕ) : ℝ :=
  if hn : 0 < n then uniformBallsProb (binLoadEqEvent m n ⟨0, hn⟩ k) else 0

lemma singleBinEqProb_eq_of_pos {m n k : ℕ} (hn : 0 < n) :
    singleBinEqProb m n k = uniformBallsProb (binLoadEqEvent m n ⟨0, hn⟩ k) := by
  unfold singleBinEqProb; split_ifs; rfl

private noncomputable def singleBinAtLeastProb (m n k : ℕ) : ℝ :=
  if hn : 0 < n then uniformBallsProb (binLoadAtLeastEvent m n ⟨0, hn⟩ k) else 0

private lemma singleBinAtLeastProb_eq_of_pos {m n k : ℕ} (hn : 0 < n) :
    singleBinAtLeastProb m n k = uniformBallsProb (binLoadAtLeastEvent m n ⟨0, hn⟩ k) := by
  unfold singleBinAtLeastProb; split_ifs; rfl

lemma uniformBallsProb_le_one {m n : ℕ} (hn : 1 ≤ n) (A : Finset (BallsConfig m n)) :
    uniformBallsProb A ≤ 1 := by
  rw [uniformBallsProb_def, div_le_one (pow_pos (Nat.cast_pos.mpr hn) m)]
  exact_mod_cast (Finset.card_le_univ A).trans_eq (by simp)

lemma uniformBallsProb_filter_mono {m n : ℕ} {p q : BallsConfig m n → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ ω, p ω → q ω) :
    uniformBallsProb (Finset.univ.filter p) ≤ uniformBallsProb (Finset.univ.filter q) := by
  rw [uniformBallsProb_def, uniformBallsProb_def]; gcongr; apply h

lemma tendsto_uniformBallsProb_inter_one {m : ℕ → ℕ}
    {A B : ∀ n : ℕ, Finset (BallsConfig (m n) n)}
    (hA : Tendsto (fun n : ℕ ↦ uniformBallsProb (A n)) atTop (nhds 1))
    (hB : Tendsto (fun n : ℕ ↦ uniformBallsProb (B n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦ uniformBallsProb (A n ∩ B n)) atTop (nhds 1) := by
  have hlow : Tendsto (fun n : ℕ ↦ uniformBallsProb (A n) + uniformBallsProb (B n) - 1)
      atTop (nhds 1) := by
    simpa using (hA.add hB).sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one hn _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ (m n) := pow_pos (Nat.cast_pos.mpr hn) (m n)
  have hunion : ((A n ∪ B n).card : ℝ) ≤ (n : ℝ) ^ (m n) := by
    exact_mod_cast (Finset.card_le_univ (A n ∪ B n)).trans_eq (by simp)
  have hcard : ((A n ∪ B n).card : ℝ) + ((A n ∩ B n).card : ℝ) =
      ((A n).card : ℝ) + ((B n).card : ℝ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A n) (B n)
  rw [uniformBallsProb_def, uniformBallsProb_def, uniformBallsProb_def]
  rw [sub_le_iff_le_add, div_add_one hnm_pos.ne', ← add_div, div_le_div_iff_of_pos_right hnm_pos]
  linarith

lemma tendsto_log_natCast_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_inv_natCast_atTop : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

lemma tendsto_natCast_div_pred_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) - 1)) atTop (nhds 1) := by
    simpa [sub_eq_add_neg] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))
  refine hsub.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr (Nat.one_lt_cast.mpr hn)).ne'
  field_simp; ring

lemma tendsto_log_div_self : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

lemma tendsto_log_div_natCast_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    tendsto_log_natCast_atTop).congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  simp [Function.comp, Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr hn), div_eq_mul_inv]

lemma tendsto_exp_mul_div_self_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ Real.exp (a * y) / y) atTop atTop := by
  have h0 : Tendsto (fun y : ℝ ↦ y / Real.exp (a * y)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
    · have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop ha tendsto_id)).const_mul (1 / a)
      rw [mul_zero] at h1; refine h1.congr' (Eventually.of_forall fun y ↦ ?_)
      simp only [Function.comp, id_eq, pow_one, Real.exp_neg]; field_simp
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy; exact div_pos hy (Real.exp_pos _)
  exact (tendsto_inv_nhdsGT_zero.comp h0).congr'
    (Eventually.of_forall fun y ↦ by simp [Function.comp, inv_div])

private lemma geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ t ∈ Finset.range N, ρ ^ t ≤ 1 / (1 - ρ) := by
  have hid : (1 - ρ) * ∑ t ∈ Finset.range N, ρ ^ t = 1 - ρ ^ N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [le_div_iff₀ (sub_pos.mpr hρ1), mul_comm, hid]; linarith [pow_nonneg hρ0 N]

private lemma uniformBallsProb_binLoadAtLeastEvent_eq_sum (m n k : ℕ) (j : Fin n) :
    uniformBallsProb (binLoadAtLeastEvent m n j k) =
      ∑ r ∈ Finset.Icc k m, uniformBallsProb (binLoadEqEvent m n j r) := by
  classical
  have hbi : binLoadAtLeastEvent m n j k = (Finset.Icc k m).biUnion (binLoadEqEvent m n j) := by
    ext ω
    simp only [mem_binLoadAtLeastEvent_iff, Finset.mem_biUnion, Finset.mem_Icc,
      mem_binLoadEqEvent_iff]
    exact ⟨fun hk ↦ ⟨binLoad ω j, ⟨hk, binLoad_le_numBalls ω j⟩, rfl⟩,
      fun ⟨r, hr, hreq⟩ ↦ hreq ▸ hr.1⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc k m : Set ℕ) (binLoadEqEvent m n j) := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro ω h₁ h₂
    simp only [mem_binLoadEqEvent_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)
  rw [uniformBallsProb_def]; simp_rw [uniformBallsProb_def]
  rw [hbi, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]

private lemma card_binLoadEqEvent_succ_le {m n k r : ℕ} {ρ : ℝ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hkr : k ≤ r) (hρ : 0 ≤ ρ)
    (hratio : (m : ℝ) / ((k : ℝ) * ((n : ℝ) - 1)) ≤ ρ) :
    ((binLoadEqEvent m n ⟨0, by omega⟩ (r + 1)).card : ℝ) ≤
      ρ * ((binLoadEqEvent m n ⟨0, by omega⟩ r).card : ℝ) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  by_cases hrm : r + 1 ≤ m
  · have hch : (r + 1) * m.choose (r + 1) = m.choose r * (m - r) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose m (r + 1)
      rw [Nat.descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose m r,
        Nat.factorial_succ] at h1
      have hpos : 0 < r.factorial := Nat.factorial_pos r; nlinarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hpow_sub : (n - 1) ^ (m - r) = (n - 1) ^ (m - (r + 1)) * (n - 1) := by
      rw [← pow_succ]; congr 1; omega
    have hmul_eq : ((binLoadEqEvent m n j₀ (r + 1)).card : ℝ) * (((r : ℝ) + 1) * ((n : ℝ) - 1)) =
        ((m - r : ℕ) : ℝ) * ((binLoadEqEvent m n j₀ r).card : ℝ) := by
      rw [card_binLoadEqEvent j₀, card_binLoadEqEvent j₀, hpow_sub]
      push_cast; rw [Nat.cast_pred (by omega)]
      have hch_real : ((r : ℝ) + 1) * (m.choose (r + 1) : ℝ) =
          (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by exact_mod_cast hch
      calc (m.choose (r + 1) : ℝ) * ((n : ℝ) - 1) ^ (m - (r + 1)) * (((r : ℝ) + 1) * ((n : ℝ) - 1))
          = (((r : ℝ) + 1) * (m.choose (r + 1) : ℝ)) *
              ((n : ℝ) - 1) ^ (m - (r + 1)) * ((n : ℝ) - 1) := by ring
        _ = ((m - r : ℕ) : ℝ) *
              ((m.choose r : ℝ) * (((n : ℝ) - 1) ^ (m - (r + 1)) * ((n : ℝ) - 1))) := by
            rw [hch_real]; ring
    have hle1 : ((binLoadEqEvent m n j₀ (r + 1)).card : ℝ) ≤
        ((m : ℝ) / (((r : ℝ) + 1) * ((n : ℝ) - 1))) * ((binLoadEqEvent m n j₀ r).card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (by positivity) hn1_pos), hmul_eq]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le m r)) (Nat.cast_nonneg _)
    have hle2 : (m : ℝ) / (((r : ℝ) + 1) * ((n : ℝ) - 1)) ≤
        (m : ℝ) / ((k : ℝ) * ((n : ℝ) - 1)) := by
      rcases Nat.eq_zero_or_pos m with rfl | _
      · simp
      · have hkr_real : (k : ℝ) ≤ (r : ℝ) + 1 := by
          have : (k : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hkr; linarith
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg m) (mul_pos hk_pos hn1_pos)
          (mul_le_mul_of_nonneg_right hkr_real hn1_pos.le)
    exact hle1.trans (mul_le_mul_of_nonneg_right (hle2.trans hratio) (Nat.cast_nonneg _))
  · rw [card_binLoadEqEvent j₀, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrm), zero_mul,
      Nat.cast_zero]
    exact mul_nonneg hρ (Nat.cast_nonneg _)

private lemma uniformBallsProb_binLoadAtLeastEvent_le_geom {m n k : ℕ} {ρ : ℝ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hratio : (m : ℝ) / ((k : ℝ) * ((n : ℝ) - 1)) ≤ ρ) :
    uniformBallsProb (binLoadAtLeastEvent m n ⟨0, by omega⟩ k) ≤
      (1 / (1 - ρ)) * uniformBallsProb (binLoadEqEvent m n ⟨0, by omega⟩ k) := by
  let j₀ : Fin n := ⟨0, by omega⟩
  have hstep : ∀ t : ℕ, ((binLoadEqEvent m n j₀ (k + t)).card : ℝ) ≤
      ρ ^ t * ((binLoadEqEvent m n j₀ k).card : ℝ) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [← add_assoc, pow_succ']
      calc ((binLoadEqEvent m n j₀ (k + t + 1)).card : ℝ)
          ≤ ρ * ((binLoadEqEvent m n j₀ (k + t)).card : ℝ) :=
            card_binLoadEqEvent_succ_le hn hk (Nat.le_add_right k t) hρ0 hratio
        _ ≤ ρ * (ρ ^ t * ((binLoadEqEvent m n j₀ k).card : ℝ)) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = (ρ * ρ ^ t) * ((binLoadEqEvent m n j₀ k).card : ℝ) := by ring
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (by omega)) m
  have hprob_step : ∀ t : ℕ, uniformBallsProb (binLoadEqEvent m n j₀ (k + t)) ≤
      ρ ^ t * uniformBallsProb (binLoadEqEvent m n j₀ k) := fun t ↦ by
    rw [uniformBallsProb_def, uniformBallsProb_def, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hstep t) hnm_pos.le
  rw [uniformBallsProb_binLoadAtLeastEvent_eq_sum]
  by_cases hkm : k ≤ m
  · have hIcc : Finset.Icc k m = (Finset.range (m + 1 - k)).image (fun t ↦ k + t) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hkr, hrm⟩ ↦ ⟨r - k, by omega, Nat.add_sub_cancel' hkr⟩, fun ⟨t, _, h⟩ ↦ by omega⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
    calc ∑ t ∈ Finset.range (m + 1 - k), uniformBallsProb (binLoadEqEvent m n j₀ (k + t))
        ≤ ∑ t ∈ Finset.range (m + 1 - k), ρ ^ t * uniformBallsProb (binLoadEqEvent m n j₀ k) :=
          Finset.sum_le_sum fun t _ ↦ hprob_step t
      _ = (∑ t ∈ Finset.range (m + 1 - k), ρ ^ t) *
            uniformBallsProb (binLoadEqEvent m n j₀ k) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - ρ)) * uniformBallsProb (binLoadEqEvent m n j₀ k) :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv_one_sub hρ0 hρ1 (m + 1 - k))
            (by rw [uniformBallsProb_def]; positivity)
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [uniformBallsProb_def]; have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1; positivity

lemma log_raabSteger_eq {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) :
    y + (x * y) * Real.log ((c / x) * Real.exp 1) - c * y = raabStegerFunc c x * y := by
  rw [Real.log_mul (div_pos hc hx).ne' (Real.exp_pos 1).ne', Real.log_div hc.ne' hx.ne',
    Real.log_exp, raabStegerFunc_def]
  ring

private lemma mul_singleBinEqProb_logRegime_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    let d := raabStegerRoot c
    let m := ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊
    let k := ⌊d * Real.log (n : ℝ)⌋₊ + 1
    (n : ℝ) * singleBinEqProb m n k ≤
      (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) * Real.exp (((k : ℝ) + 1) / (n : ℝ)) := by
  intro d m k; have hn_pos_nat : 0 < n := by omega
  rw [singleBinEqProb_eq_of_pos hn_pos_nat]; let j₀ : Fin n := ⟨0, hn_pos_nat⟩
  have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn_gt
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
  have hcd : c < d := lt_raabStegerRoot hc; have hd_pos : 0 < d := hc.trans hcd
  have hk_ge : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge
  by_cases hkm : k ≤ m
  · rw [uniformBallsProb_binLoadEqEvent j₀ hkm]
    have hdesc : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by
      exact_mod_cast (by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m k)
    have hstirl := Stirling.le_factorial_stirling k
    have hstirl_pos : 0 < Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
      positivity
    have hchoose_le : (m.choose k : ℝ) ≤
        (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) * ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
      have h1 : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (k.factorial : ℝ) :=
        (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr hdesc
      have h2 : (m : ℝ) ^ k / (k.factorial : ℝ) ≤
          (m : ℝ) ^ k / (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) :=
        div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg m) k) hstirl_pos hstirl
      refine h1.trans (h2.trans_eq ?_); rw [div_pow, div_pow]; field_simp; ring
    have h1sub_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; exact hn_gt
    have h1sub_exp : 1 - 1 / (n : ℝ) ≤ Real.exp (-1 / (n : ℝ)) := by
      rw [sub_eq_add_neg, ← neg_div, add_comm]; exact Real.add_one_le_exp (-1 / (n : ℝ))
    have hpow_1sub : (1 - 1 / (n : ℝ)) ^ (m - k) ≤
        Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ)) := by
      calc (1 - 1 / (n : ℝ)) ^ (m - k) ≤ (Real.exp (-1 / (n : ℝ))) ^ (m - k) :=
            pow_le_pow_left₀ h1sub_pos.le h1sub_exp (m - k)
        _ = Real.exp (((m - k : ℕ) : ℝ) * (-1 / (n : ℝ))) :=
            (Real.exp_nat_mul (-1 / (n : ℝ)) (m - k)).symm
        _ = Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ)) := by congr 1; ring
    have hm_le : (m : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hm_gt : c * (n : ℝ) * Real.log (n : ℝ) < (m : ℝ) + 1 :=
      Nat.lt_floor_add_one (c * (n : ℝ) * Real.log (n : ℝ))
    have hexp_tail : Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.exp (-c * Real.log (n : ℝ)) * Real.exp (((k : ℝ) + 1) / (n : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hkm]
      have hnum : -((m : ℝ) - (k : ℝ)) ≤ -c * (n : ℝ) * Real.log (n : ℝ) + ((k : ℝ) + 1) := by
        linarith
      calc -((m : ℝ) - (k : ℝ)) / (n : ℝ)
          ≤ (-c * (n : ℝ) * Real.log (n : ℝ) + ((k : ℝ) + 1)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hnum hn_pos.le
        _ = -c * Real.log (n : ℝ) + ((k : ℝ) + 1) / (n : ℝ) := by have := hn_pos.ne'; field_simp
    have hk_gt : d * Real.log (n : ℝ) < (k : ℝ) := by
      simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (d * Real.log (n : ℝ))
    set x : ℝ := (k : ℝ) / Real.log (n : ℝ)
    have hdx : d < x := (lt_div_iff₀ hln_pos).mpr hk_gt
    have hx_pos : 0 < x := hd_pos.trans hdx
    have hfx_neg : raabStegerFunc c x ≤ 0 := by
      have hanti := strictAntiOn_raabStegerFunc hc hcd.le (hcd.trans hdx).le hdx
      rw [raabStegerFunc_raabStegerRoot hc] at hanti; exact hanti.le
    have hmain_eq : (n : ℝ) * ((c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) *
        Real.exp (-c * Real.log (n : ℝ)) = Real.exp (raabStegerFunc c x * Real.log (n : ℝ)) := by
      have hbase_pos : 0 < c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ) := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
      nth_rw 1 [(Real.exp_log hn_pos).symm]; rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hbase_rew : c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ) = (c / x) * Real.exp 1 := by
        dsimp [x]; have := hln_pos.ne'; have := hk_pos.ne'; field_simp
      have hk_eq : (k : ℝ) = x * Real.log (n : ℝ) := by dsimp [x]; have := hln_pos.ne'; field_simp
      rw [hbase_rew, hk_eq, ← log_raabSteger_eq hc hx_pos]; ring
    have hmain_le_one : (n : ℝ) * ((c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) *
        Real.exp (-c * Real.log (n : ℝ)) ≤ 1 := by
      rw [hmain_eq, ← Real.exp_zero, Real.exp_le_exp]
      exact mul_nonpos_of_nonpos_of_nonneg hfx_neg hln_pos.le
    have hm_pow : ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k ≤
        (c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      calc (m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))
          ≤ (c * (n : ℝ) * Real.log (n : ℝ)) * Real.exp 1 / ((n : ℝ) * (k : ℝ)) := by gcongr
        _ = c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ) := by have := hn_pos.ne'; field_simp
    have hrew_prod : (n : ℝ) * ((1 / Real.sqrt (2 * Real.pi * (k : ℝ))) *
        ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k * (1 / (n : ℝ)) ^ k *
        Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ))) =
        (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) *
          ((n : ℝ) * ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k *
            Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ))) := by
      simp only [div_pow, one_pow, mul_pow]; field_simp
    calc (n : ℝ) * ((m.choose k : ℝ) * (1 / (n : ℝ)) ^ k * (1 - 1 / (n : ℝ)) ^ (m - k))
        ≤ (n : ℝ) * (((1 / Real.sqrt (2 * Real.pi * (k : ℝ))) *
            ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) * (1 / (n : ℝ)) ^ k *
            Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ))) := by gcongr
      _ = (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) *
            ((n : ℝ) * ((m : ℝ) * Real.exp 1 / ((n : ℝ) * (k : ℝ))) ^ k *
              Real.exp (-((m - k : ℕ) : ℝ) / (n : ℝ))) := hrew_prod
      _ ≤ (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) *
            ((n : ℝ) * ((c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) *
              (Real.exp (-c * Real.log (n : ℝ)) * Real.exp (((k : ℝ) + 1) / (n : ℝ)))) := by
          gcongr
      _ = (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) *
            (((n : ℝ) * ((c * Real.log (n : ℝ) * Real.exp 1 / (k : ℝ)) ^ k) *
              Real.exp (-c * Real.log (n : ℝ))) * Real.exp (((k : ℝ) + 1) / (n : ℝ))) := by ring
      _ ≤ (1 / Real.sqrt (2 * Real.pi * (k : ℝ))) * Real.exp (((k : ℝ) + 1) / (n : ℝ)) := by
          simpa using mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hmain_le_one (Real.exp_pos _).le) (by positivity)
  · rw [uniformBallsProb_def]
    rw [card_binLoadEqEvent j₀, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)]
    simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero]; positivity

/-- Raab–Steger (1998) Theorem 1 upper bound in the logarithmic regime $m = c n \ln n$:
for every $c > 0$,
$\lim_{n \to \infty} \Pr\{\mathrm{maxBinLoad}\,\omega \le d(c)\ln n\} = 1$. -/
theorem tendsto_uniformBallsProb_maxBinLoad_le_raabStegerRoot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      uniformBallsProb (Finset.univ.filter fun ω : BallsConfig
        ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊ n ↦
        (maxBinLoad ω : ℝ) ≤ raabStegerRoot c * Real.log (n : ℝ)))
      atTop (nhds 1) := by
  set d : ℝ := raabStegerRoot c; have hcd : c < d := lt_raabStegerRoot hc
  have hd_pos : 0 < d := hc.trans hcd
  set ρ : ℝ := (c + d) / (2 * d); have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; rw [div_lt_one (by positivity)]; linarith
  have hcd_lt_ρ : c / d < ρ := by dsimp [ρ]; rw [div_lt_div_iff₀ hd_pos (by positivity)]; nlinarith
  let m : ℕ → ℕ := fun n ↦ ⌊c * (n : ℝ) * Real.log (n : ℝ)⌋₊
  let k : ℕ → ℕ := fun n ↦ ⌊d * Real.log (n : ℝ)⌋₊ + 1
  have hk_atTop : Tendsto (fun n : ℕ ↦ (k n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by
      simp only [k, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le)
      (Tendsto.const_mul_atTop hd_pos tendsto_log_natCast_atTop)
  have hsqrt_zero : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt (2 * Real.pi * (k n : ℝ)))
      atTop (nhds 0) := tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop (by positivity) hk_atTop))
  have hexp_one : Tendsto (fun n : ℕ ↦ Real.exp (((k n : ℝ) + 1) / (n : ℝ)))
      atTop (nhds 1) := by
    have harg : Tendsto (fun n : ℕ ↦ ((k n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
      have hup : Tendsto (fun n : ℕ ↦ d * (Real.log (n : ℝ) / (n : ℝ)) + 2 * ((1 : ℝ) / (n : ℝ)))
          atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul tendsto_log_div_natCast_atTop).add
          (tendsto_const_nhds.mul tendsto_inv_natCast_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hln_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_lt_cast.mpr hn).le
      have hk_le : (k n : ℝ) ≤ d * Real.log (n : ℝ) + 1 := by
        simp only [k, Nat.cast_add, Nat.cast_one]
        linarith [Nat.floor_le (mul_nonneg hd_pos.le hln_nonneg)]
      calc ((k n : ℝ) + 1) / (n : ℝ) = (k n : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by ring
        _ ≤ (d * Real.log (n : ℝ) + 1) / (n : ℝ) + 1 / (n : ℝ) := by gcongr
        _ = d * (Real.log (n : ℝ) / (n : ℝ)) + 2 * ((1 : ℝ) / (n : ℝ)) := by ring
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  have hsingle_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * singleBinEqProb (m n) n (k n))
      atTop (nhds 0) := by
    have hprod := hsqrt_zero.mul hexp_one; rw [zero_mul] at hprod
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod
      (Eventually.of_forall fun n ↦ ?_)
      (eventually_ge_atTop 2 |>.mono fun n hn ↦ mul_singleBinEqProb_logRegime_le hc hn)
    by_cases hn0 : 0 < n
    · rw [singleBinEqProb_eq_of_pos hn0, uniformBallsProb_def]; positivity
    · simp [singleBinEqProb, hn0]
  have hratio_ev : ∀ᶠ n : ℕ in atTop, (m n : ℝ) / ((k n : ℝ) * ((n : ℝ) - 1)) ≤ ρ := by
    have hlim : Tendsto (fun n : ℕ ↦ (c / d) * ((n : ℝ) / ((n : ℝ) - 1)))
        atTop (nhds (c / d)) := by
      simpa using tendsto_const_nhds.mul tendsto_natCast_div_pred_atTop
    filter_upwards [eventually_ge_atTop 2, hlim.eventually (gt_mem_nhds hcd_lt_ρ)] with n hn hlt
    have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr hn_gt
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt
    have hm_le : (m n : ℝ) ≤ c * (n : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
    have hk_gt : d * Real.log (n : ℝ) < (k n : ℝ) := by
      simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (d * Real.log (n : ℝ))
    have hk_pos : (0 : ℝ) < (k n : ℝ) := (mul_pos hd_pos hln_pos).trans hk_gt
    calc (m n : ℝ) / ((k n : ℝ) * ((n : ℝ) - 1))
        ≤ (c * (n : ℝ) * Real.log (n : ℝ)) / ((d * Real.log (n : ℝ)) * ((n : ℝ) - 1)) := by gcongr
      _ = (c / d) * ((n : ℝ) / ((n : ℝ) - 1)) := by
          have := hd_pos.ne'; have := hln_pos.ne'; field_simp
      _ ≤ ρ := hlt.le
  have hunion_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) * singleBinAtLeastProb (m n) n (k n))
      atTop (nhds 0) := by
    have hmul_zero := tendsto_const_nhds.mul hsingle_zero (a := 1 / (1 - ρ))
    rw [mul_zero] at hmul_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_zero
      (Eventually.of_forall fun n ↦ ?_) ?_
    · by_cases hn0 : 0 < n
      · rw [singleBinAtLeastProb_eq_of_pos hn0, uniformBallsProb_def]; positivity
      · simp [singleBinAtLeastProb, hn0]
    · filter_upwards [eventually_ge_atTop 2, hratio_ev] with n hn hrat
      have hn_pos : 0 < n := by omega
      rw [singleBinAtLeastProb_eq_of_pos hn_pos, singleBinEqProb_eq_of_pos hn_pos]
      have hgeom := uniformBallsProb_binLoadAtLeastEvent_le_geom hn
        (Nat.succ_le_succ (Nat.zero_le _)) hρ0 hρ1 hrat
      calc (n : ℝ) * uniformBallsProb (binLoadAtLeastEvent (m n) n ⟨0, hn_pos⟩ (k n))
          ≤ (n : ℝ) * ((1 / (1 - ρ)) *
              uniformBallsProb (binLoadEqEvent (m n) n ⟨0, hn_pos⟩ (k n))) :=
            mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg n)
        _ = (1 / (1 - ρ)) *
              ((n : ℝ) * uniformBallsProb (binLoadEqEvent (m n) n ⟨0, hn_pos⟩ (k n))) := by ring
  have hlow_one : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) * singleBinAtLeastProb (m n) n (k n))
      atTop (nhds 1) := by simpa using tendsto_const_nhds.sub hunion_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_one tendsto_const_nhds ?_
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ uniformBallsProb_le_one hn _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hK_nonneg : 0 ≤ d * Real.log (n : ℝ) :=
    mul_nonneg hd_pos.le (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  rw [← allBinsBelowEvent_succ_floor_eq (m n) n hK_nonneg]
  have hnm_pos : (0 : ℝ) < (n : ℝ) ^ (m n) := pow_pos (Nat.cast_pos.mpr hn) (m n)
  have hcard : ((n : ℝ) ^ (m n)) ≤ ((allBinsBelowEvent (m n) n (k n)).card : ℝ) +
      ∑ j : Fin n, ((binLoadAtLeastEvent (m n) n j (k n)).card : ℝ) := by
    exact_mod_cast card_univ_le_card_allBinsBelow_add_sum (m n) n (k n)
  have hsum_eq : ∑ j : Fin n, uniformBallsProb (binLoadAtLeastEvent (m n) n j (k n)) =
      (n : ℝ) * singleBinAtLeastProb (m n) n (k n) := by
    rw [singleBinAtLeastProb_eq_of_pos hn]
    have hterm : ∀ j : Fin n, uniformBallsProb (binLoadAtLeastEvent (m n) n j (k n)) =
        uniformBallsProb (binLoadAtLeastEvent (m n) n ⟨0, hn⟩ (k n)) := fun j ↦ by
      rw [uniformBallsProb_binLoadAtLeastEvent_eq_sum, uniformBallsProb_binLoadAtLeastEvent_eq_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [uniformBallsProb_def, uniformBallsProb_def, card_binLoadEqEvent j,
        card_binLoadEqEvent ⟨0, hn⟩]
    simp [hterm]
  have hdiv : 1 ≤ uniformBallsProb (allBinsBelowEvent (m n) n (k n)) +
      ∑ j : Fin n, uniformBallsProb (binLoadAtLeastEvent (m n) n j (k n)) := by
    rw [uniformBallsProb_def]; simp_rw [uniformBallsProb_def]
    rw [← Finset.sum_div, ← add_div, le_div_iff₀ hnm_pos, one_mul]
    exact hcard
  linarith

end Papers.arxiv_0910_2005
