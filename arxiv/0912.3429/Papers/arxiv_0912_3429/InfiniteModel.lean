module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Montanari, G. Puppis, P. Sala, G.
   Sciavicco, "Decidability of the interval temporal logic ABBar over the natural numbers",
   arXiv:0912.3429, https://arxiv.org/abs/0912.3429. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0912_3429.ShadingRun
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Periodic Infinite Compass Structures and Small-Model Theorem for Infinite `ABB` Structures

This module formalizes Section 3.2 of Montanari, Puppis, Sala, and Sciavicco (`arXiv:0912.3429`):
Definition `def:periodiccompassstructure` and Theorem `th:contraction_infinite`, together with the
exact functional-shading-lasso characterization of infinite and general `ABB` satisfiability.

## Main definitions

* `Papers.arxiv_0912_3429.PeriodicWitness`: witness certifying that an infinite compass structure
  is periodic with threshold `y₀`, period `per`, and binding `g : Fin (y₀ + per) → Fin y₀`
  (Definition `def:periodiccompassstructure`).

## Main results

* `Papers.arxiv_0912_3429.small_model_infinite`: Theorem `th:contraction_infinite`
  (`SatisfiableInfinite φ ↔ ∃ G P, P.threshold < 2 ^ 2 ^ (7 * |φ|) ∧
  P.period < 2 * |φ| * 2 ^ 2 ^ (7 * |φ|) * 2 ^ 2 ^ (7 * |φ|) ∧ G.Features φ`).
* `Papers.arxiv_0912_3429.small_model_infinite_size`: syntax-tree size version.
* `Papers.arxiv_0912_3429.satisfiableInfinite_iff_exists_infiniteShadingLasso`,
  `Papers.arxiv_0912_3429.satisfiable_iff_shadingRun_or_lasso`: exact functional shading
  characterizations of satisfiability.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

variable {α : Type*} [DecidableEq α]

/-- **Definition `def:periodiccompassstructure`** (Section 3.2):
A witness that an infinite compass structure `𝒢 = (ℙ_ω, ℒ)` is periodic with threshold `y₀ > 0`,
period `per > 0`, and binding `g : Fin (y₀ + per) → Fin y₀`. -/
@[ext]
structure PeriodicWitness {φ : Formula α} (G : CompassStructure φ (⊤ : ℕ∞)) where
  /-- Threshold `y₀` (`> 0`). -/
  threshold : ℕ
  /-- Period `per` (`> 0`). -/
  period : ℕ
  /-- `y₀ > 0` so `{0, …, y₀ - 1}` is nonempty. -/
  threshold_pos : 0 < threshold
  /-- `per > 0` so the period is non-degenerate. -/
  period_pos : 0 < period
  /-- Binding function `g : {0, …, y₀ + per - 1} → {0, …, y₀ - 1}`. -/
  binding : Fin (threshold + period) → Fin threshold
  /-- Shift periodicity for `y₀ + per ≤ x < y`: `ℒ(x, y) = ℒ(x - per, y - per)`. -/
  shift_eq : ∀ (x y : ℕ) (hx : threshold + period ≤ x) (hxy : x < y),
    G.label (Interval.mkInf x y hxy) =
    G.label (Interval.mkInf (x - period) (y - period) (by omega))
  /-- Binding periodicity for `0 ≤ x < y₀ + per ≤ y`: `ℒ(x, y) = ℒ(g(x), y - per)`. -/
  bind_eq : ∀ (x y : ℕ) (hx : x < threshold + period) (hy : threshold + period ≤ y),
    G.label (Interval.mkInf x y (lt_of_lt_of_le hx hy)) =
    G.label (Interval.mkInf (binding ⟨x, hx⟩).1 (y - period)
      (by have := (binding ⟨x, hx⟩).2; omega))

namespace InfiniteShadingLasso

/-- Periodic extension of a lasso `L` to an infinite `LiveShadingRun`. -/
def toLiveShadingRun {φ : Formula α} (L : InfiniteShadingLasso φ) : LiveShadingRun φ := by
  let idx : ℕ → ℕ := fun y =>
    if y < L.threshold then y else L.threshold + (y - L.threshold) % L.period
  have hidx_lt : ∀ y, idx y < L.threshold + L.period := by
    intro y
    by_cases hy : y < L.threshold
    · simp only [idx, hy, ↓reduceIte]; have := L.period_pos; omega
    · simp only [idx, hy, ↓reduceIte]
      have hmod := Nat.mod_lt (y - L.threshold) L.period_pos
      omega
  have hidx_ge : ∀ y, 1 ≤ y → 1 ≤ idx y := by
    intro y hy
    by_cases h : y < L.threshold
    · simp [idx, h, hy]
    · simp only [idx, h, ↓reduceIte]; have := L.threshold_pos; omega
  have hidx_small : ∀ y < L.threshold + L.period, idx y = y := by
    intro y hy
    by_cases h : y < L.threshold
    · simp [idx, h]
    · simp only [idx, h, ↓reduceIte]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hidx_succ : ∀ y, 1 ≤ y → L.S (idx (y + 1)) = L.S (idx y + 1) := by
    intro y hy
    by_cases h1 : y + 1 < L.threshold
    · have h2 : y < L.threshold := by omega
      simp [idx, h1, h2]
    · by_cases h2 : y < L.threshold
      · have hyeq : y + 1 = L.threshold := by omega
        simp [idx, h2, hyeq]
      · simp only [idx, h1, h2, ↓reduceIte]
        have hsub : y + 1 - L.threshold = (y - L.threshold) + 1 := by omega
        rw [hsub]
        let r := (y - L.threshold) % L.period
        have hrlt : r < L.period := Nat.mod_lt _ L.period_pos
        by_cases hlast : r + 1 = L.period
        · have hmod0 : ((y - L.threshold) + 1) % L.period = 0 := by
            have h1' : ((y - L.threshold) + 1) % L.period = (r + 1) % L.period := by
              simp only [r, Nat.add_mod, Nat.mod_mod]
            rw [h1', hlast, Nat.mod_self]
          rw [hmod0, Nat.add_zero]
          have heq : L.threshold + r + 1 = L.threshold + L.period := by omega
          rw [heq, L.loop_eq]
        · have hmod1 : ((y - L.threshold) + 1) % L.period = r + 1 := by
            have h1' : ((y - L.threshold) + 1) % L.period = (r + 1) % L.period := by
              simp only [r, Nat.add_mod, Nat.mod_mod]
            rw [h1', Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, Nat.add_assoc]
  exact {
    initAtom := L.initAtom
    initAtom_reqB := L.initAtom_reqB
    S := fun y => L.S (idx y)
    S_one := by
      have h1 : idx 1 = 1 :=
        hidx_small 1 (by have := L.threshold_pos; have := L.period_pos; omega)
      rw [h1, L.S_one]
    fNew := fun y => L.fNew (idx y)
    g := fun y => L.g (idx y)
    step := fun y hy => by
      rw [hidx_succ y hy]
      exact L.step (idx y) (hidx_ge y hy) (hidx_lt y)
  }

/-- The periodic extension of a lasso is live, periodic, and features `φ`. -/
theorem toPeriodicCompassStructure {φ : Formula α} (L : InfiniteShadingLasso φ) :
    ∃ (G : CompassStructure φ (⊤ : ℕ∞)) (P : PeriodicWitness G),
      P.threshold = L.threshold ∧ P.period = L.period ∧ G.Features φ := by
  classical
  let R := L.toLiveShadingRun
  have hidx_small : ∀ y < L.threshold + L.period,
      (if y < L.threshold then y else L.threshold + (y - L.threshold) % L.period) = y := by
    intro y hy
    by_cases h : y < L.threshold
    · simp [h]
    · simp only [h, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hidx_period : ∀ y, L.threshold ≤ y →
      (if y + L.period < L.threshold then y + L.period
        else L.threshold + (y + L.period - L.threshold) % L.period) =
      (if y < L.threshold then y else L.threshold + (y - L.threshold) % L.period) := by
    intro y hy
    have h1 : ¬ y + L.period < L.threshold := by omega
    have h2 : ¬ y < L.threshold := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub : y + L.period - L.threshold = (y - L.threshold) + L.period := by omega
    rw [hsub, Nat.add_mod_right]
  have hfNew_per : ∀ y, L.threshold ≤ y → R.fNew (y + L.period) = R.fNew y := fun y hy =>
    congrArg L.fNew (hidx_period y hy)
  have hg_per : ∀ y, L.threshold ≤ y → R.g (y + L.period) = R.g y := fun y hy =>
    congrArg L.g (hidx_period y hy)
  have hS_small : ∀ y < L.threshold + L.period, R.S y = L.S y := fun y hy =>
    congrArg L.S (hidx_small y hy)
  have hS_per : ∀ y, L.threshold ≤ y → R.S (y + L.period) = R.S y := fun y hy =>
    congrArg L.S (hidx_period y hy)
  have horb_period : ∀ (m : ℕ) (F : Atom φ) (k : ℕ), k ≤ L.period →
      R.orbit (L.threshold + m * L.period) k F = iterateAlign L.g L.threshold k F := by
    intro m F k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [LiveShadingRun.orbit_succ, iterateAlign_succ, ih (by omega)]
      change L.g _ _ = L.g (L.threshold + k) _
      have hnotlt : ¬ L.threshold + m * L.period + k < L.threshold := by omega
      simp only [hnotlt, ↓reduceIte]
      have hsub : L.threshold + m * L.period + k - L.threshold = k + m * L.period := by omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hlive : R.IsLive := by
    rw [LiveShadingRun.isLive_iff]
    intro y hy F hF ψ hψ
    let m := if y ≤ L.threshold then 0 else (y - L.threshold) / L.period + 1
    have htarget : y ≤ L.threshold + m * L.period := by
      by_cases hle : y ≤ L.threshold
      · simp [m, hle]
      · simp only [m, hle, ↓reduceIte]
        have hdiv := Nat.lt_mul_div_succ (y - L.threshold) L.period_pos
        rw [Nat.mul_comm] at hdiv
        omega
    let d := L.threshold + m * L.period - y
    rcases R.reqBBar_orbit_or_obs hy hF hψ d with ⟨j, hj1, _, hobs⟩ | hreq
    · exact ⟨j, hj1, hobs⟩
    · have hmem_t : R.orbit y d F ∈ L.S L.threshold := by
        have h1 := R.orbit_mem_S hy hF d
        have h2 : y + d = L.threshold + m * L.period := by omega
        rw [h2] at h1
        change _ ∈ L.S _ at h1
        have hnotlt : ¬ L.threshold + m * L.period < L.threshold := by omega
        simp only [hnotlt, ↓reduceIte, Nat.add_sub_cancel_left, Nat.mul_mod_left,
          Nat.add_zero] at h1
        exact h1
      obtain ⟨k, hk1, hkper, hobs⟩ := L.loop_fulfilling _ hmem_t ψ hreq
      refine ⟨d + k, by omega, ?_⟩
      rw [LiveShadingRun.orbit_add]
      have h2 : y + d = L.threshold + m * L.period := by omega
      rw [h2, horb_period m _ k hkper]
      exact hobs
  let G := R.toCompassStructure hlive
  have hbind_ex : ∀ x : Fin (L.threshold + L.period),
      ∃ x' : Fin L.threshold,
        R.labelAt x.1 (L.threshold + L.period) = R.labelAt x'.1 L.threshold := by
    intro x
    have hmem : R.labelAt x.1 (L.threshold + L.period) ∈ R.S L.threshold := by
      have h1 := R.labelAt_mem_S x.2
      rwa [hS_per L.threshold le_rfl] at h1
    obtain ⟨x', hx', hlab⟩ := R.exists_labelAt_eq_of_mem_S L.threshold_pos _ hmem
    exact ⟨⟨x', hx'⟩, hlab.symm⟩
  choose gbind hgbind using hbind_ex
  let P : PeriodicWitness G := {
    threshold := L.threshold
    period := L.period
    threshold_pos := L.threshold_pos
    period_pos := L.period_pos
    binding := gbind
    shift_eq := by
      intro x y hx hxy
      rw [R.label_toCompassStructure hlive, R.label_toCompassStructure hlive,
        Interval.mkInf_left, Interval.mkInf_right, Interval.mkInf_left, Interval.mkInf_right]
      obtain ⟨d, rfl⟩ : ∃ d, y = x + 1 + d := ⟨y - x - 1, by omega⟩
      induction d with
      | zero =>
        rw [Nat.add_zero, R.labelAt_corner (by have := L.threshold_pos; omega)]
        have h1 : x + 1 - L.period = (x - L.period) + 1 := by omega
        rw [h1, R.labelAt_corner (by have := L.threshold_pos; omega)]
        have h2 : x = (x - L.period) + L.period := by omega
        conv_lhs => rw [h2]
        exact hfNew_per (x - L.period) (by omega)
      | succ d ih =>
        have h1 : x + 1 + (d + 1) = (x + 1 + d) + 1 := by omega
        have h2 : (x + 1 + d) + 1 - L.period = (x + 1 + d - L.period) + 1 := by omega
        rw [h1, R.labelAt_succ (by omega), h2, R.labelAt_succ (by omega), ih (by omega)]
        have h3 : x + 1 + d = (x + 1 + d - L.period) + L.period := by omega
        have hgeq : R.g (x + 1 + d) = R.g (x + 1 + d - L.period) := by
          conv_lhs => rw [h3]
          exact hg_per (x + 1 + d - L.period) (by omega)
        rw [hgeq]
    bind_eq := by
      intro x y hx hy
      rw [R.label_toCompassStructure hlive, R.label_toCompassStructure hlive,
        Interval.mkInf_left, Interval.mkInf_right, Interval.mkInf_left, Interval.mkInf_right]
      obtain ⟨d, rfl⟩ : ∃ d, y = L.threshold + L.period + d :=
        ⟨y - (L.threshold + L.period), by omega⟩
      induction d with
      | zero =>
        rw [Nat.add_zero, Nat.add_sub_cancel]
        exact hgbind ⟨x, hx⟩
      | succ d ih =>
        have h1 : L.threshold + L.period + (d + 1) = (L.threshold + L.period + d) + 1 := by omega
        have h2 : (L.threshold + L.period + d) + 1 - L.period =
            (L.threshold + L.period + d - L.period) + 1 := by omega
        rw [h1, R.labelAt_succ (by omega), h2,
          R.labelAt_succ (by have := (gbind ⟨x, hx⟩).2; omega), ih (by omega)]
        have h3 : L.threshold + L.period + d =
            (L.threshold + L.period + d - L.period) + L.period := by omega
        have hgeq : R.g (L.threshold + L.period + d) =
            R.g (L.threshold + L.period + d - L.period) := by
          conv_lhs => rw [h3]
          exact hg_per (L.threshold + L.period + d - L.period) (by omega)
        rw [hgeq]
  }
  refine ⟨G, P, rfl, rfl, ?_⟩
  obtain ⟨y, hy1, hyle, F, hF, hmem⟩ := L.features
  have hFR : F ∈ R.S y := by
    rcases lt_or_eq_of_le hyle with hlt | rfl
    · rw [hS_small y hlt]; exact hF
    · rw [hS_per L.threshold le_rfl, hS_small L.threshold (by have := L.period_pos; omega),
        ← L.loop_eq]
      exact hF
  obtain ⟨x, hxy, hlab⟩ := R.exists_labelAt_eq_of_mem_S hy1 F hFR
  refine (G.features_iff φ).mpr ⟨Interval.mkInf x y hxy, ?_⟩
  rw [R.label_toCompassStructure hlive, Interval.mkInf_left, Interval.mkInf_right]
  rw [hlab]
  exact hmem

end InfiniteShadingLasso

/-- Helper: contracting a single `unfulSet` phase to length `≤ (2^M - 1)^2`. -/
private theorem shrink_single_phase {φ : Formula α}
    (R₀ : LiveShadingRun φ) (hlive₀ : R₀.IsLive) (hfeat₀ : R₀.FeaturesZero)
    (r : ℕ) (hr : 1 ≤ r) (S₀ : Finset (Atom φ)) (hinf₀ : R₀.InfOften S₀)
    (ψ : Formula α) :
    ∃ (R : LiveShadingRun φ),
      R.IsLive ∧ R.FeaturesZero ∧ R.InfOften S₀ ∧
      (∀ y ≤ r, R.S y = R₀.S y) ∧
      (∀ y < r, R.fNew y = R₀.fNew y ∧ R.g y = R₀.g y) ∧
      ∃ d ≤ (2 ^ Fintype.card (Atom φ) - 1) ^ 2, R.unfulSet r ψ d = ∅ := by
  classical
  let Good (d : ℕ) : Prop :=
    ∃ R : LiveShadingRun φ,
      R.IsLive ∧ R.FeaturesZero ∧ R.InfOften S₀ ∧
      (∀ y ≤ r, R.S y = R₀.S y) ∧
      (∀ y < r, R.fNew y = R₀.fNew y ∧ R.g y = R₀.g y) ∧
      R.unfulSet r ψ d = ∅
  have hex : ∃ d, Good d := by
    obtain ⟨d, hd⟩ := R₀.exists_unfulSet_eq_empty hlive₀ hr ψ
    exact ⟨d, R₀, hlive₀, hfeat₀, hinf₀, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, hd⟩
  let d := Nat.find hex
  obtain ⟨R, hlive, hfeat, hinf, hSagree, hfgagree, hunf⟩ := Nat.find_spec hex
  refine ⟨R, hlive, hfeat, hinf, hSagree, hfgagree, d, ?_, hunf⟩
  by_contra hgt
  push Not at hgt
  have hne : ∀ j < d, (R.unfulSet r ψ j).Nonempty := by
    intro j hj
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact Nat.find_min hex hj ⟨R, hlive, hfeat, hinf, hSagree, hfgagree, hemp⟩
  let nonEmpty : Finset (Finset (Atom φ)) :=
    (Finset.univ : Finset (Atom φ)).powerset.erase ∅
  have hcard_ne : nonEmpty.card = 2 ^ Fintype.card (Atom φ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset, Finset.card_univ]
  let pairFn : Fin d → { s // s ∈ nonEmpty } × { s // s ∈ nonEmpty } := fun j =>
    (⟨R.S (r + j.1), by
        rw [Finset.mem_erase, Finset.mem_powerset]
        exact ⟨(R.S_nonempty (by omega)).ne_empty, Finset.subset_univ _⟩⟩,
     ⟨R.unfulSet r ψ j.1, by
        rw [Finset.mem_erase, Finset.mem_powerset]
        exact ⟨(hne j.1 j.2).ne_empty, Finset.subset_univ _⟩⟩)
  have hcard_lt : Fintype.card ({ s // s ∈ nonEmpty } × { s // s ∈ nonEmpty }) <
      Fintype.card (Fin d) := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, hcard_ne, ← sq]
    exact hgt
  obtain ⟨i, j, hij, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt pairFn hcard_lt
  have hS_eq : R.S (r + i.1) = R.S (r + j.1) := congrArg (fun p => p.1.1) hpeq
  have hU_eq : R.unfulSet r ψ i.1 = R.unfulSet r ψ j.1 := congrArg (fun p => p.2.1) hpeq
  have hcontra : ∀ (i j : Fin d), i.1 < j.1 →
      R.S (r + i.1) = R.S (r + j.1) → R.unfulSet r ψ i.1 = R.unfulSet r ψ j.1 → False := by
    intro i j hlt hSeq hUeq
    let a := r + i.1
    let b := r + j.1
    have hab : a < b := by omega
    let R' := R.splice a b (by omega) hab hSeq
    have hd' : d - (b - a) < d := by have := j.2; omega
    refine Nat.find_min hex hd' ⟨R', R.splice_isLive hlive (by omega) hab hSeq,
      R.splice_featuresZero hlive hfeat (by omega) hab hSeq,
      R.splice_infOften hinf (by omega) hab hSeq, ?_, ?_, ?_⟩
    · intro y hy
      by_cases hya : y < a
      · rw [R.splice_S_of_lt (by omega) hab hSeq hya, hSagree y hy]
      · have hyeq : y = a := by omega
        subst hyeq
        rw [R.splice_S_at_a (by omega) hab hSeq, hSagree a hy]
    · intro y hy
      have hya : y < a := by omega
      exact ⟨(R.splice_fNew_of_lt (by omega) hab hSeq hya).trans (hfgagree y hy).1,
        (R.splice_g_of_lt (by omega) hab hSeq hya).trans (hfgagree y hy).2⟩
    · have hUab : R.unfulSet r ψ (a - r) = R.unfulSet r ψ (b - r) := by
        simpa [a, b] using hUeq
      have h1 : d - (b - a) = (a - r) + (d - j.1) := by have := j.2; omega
      have h2 : (b - r) + (d - j.1) = d := by have := j.2; omega
      rw [h1, R.splice_unfulSet_of_le hr (by omega) hab hSeq ψ hUab (d - j.1), h2]
      exact hunf
  rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij) with hlt | hlt
  · exact hcontra i j hlt hS_eq hU_eq
  · exact hcontra j i hlt hS_eq.symm hU_eq.symm

/-- Chaining `shrink_single_phase` across a list of formulas `l`. -/
private theorem shrink_phases {φ : Formula α} :
    ∀ (l : List (Formula α)) (R₀ : LiveShadingRun φ),
      R₀.IsLive → R₀.FeaturesZero →
      ∀ (y₀ r : ℕ), 1 ≤ y₀ → y₀ ≤ r →
      ∀ (S₀ : Finset (Atom φ)), R₀.S y₀ = S₀ → R₀.InfOften S₀ →
      ∃ (R : LiveShadingRun φ),
        R.IsLive ∧ R.FeaturesZero ∧ R.InfOften S₀ ∧
        (∀ y ≤ r, R.S y = R₀.S y) ∧
        (∀ y < r, R.fNew y = R₀.fNew y ∧ R.g y = R₀.g y) ∧
        ∃ r', r ≤ r' ∧ r' - r ≤ l.length * (2 ^ Fintype.card (Atom φ) - 1) ^ 2 ∧
          ∀ ψ ∈ l, ∀ F ∈ S₀, ψ ∈ F.req .BBar →
            ∃ k, 1 ≤ k ∧ k ≤ r' - y₀ ∧ ψ ∈ (R.orbit y₀ k F).obs
  | [], R₀, hlive₀, hfeat₀, _, r, _, _, _, _, hinf₀ =>
    ⟨R₀, hlive₀, hfeat₀, hinf₀, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
      r, le_rfl, by simp, fun _ h => by simp at h⟩
  | ψ :: rest, R₀, hlive₀, hfeat₀, y₀, r, hy₀, hy₀r, S₀, hSy₀, hinf₀ => by
    obtain ⟨R₁, hlive₁, hfeat₁, hinf₁, hS₁, hfg₁, d₁, hd₁, hunf₁⟩ :=
      shrink_single_phase R₀ hlive₀ hfeat₀ r (by omega) S₀ hinf₀ ψ
    have hS₁y₀ : R₁.S y₀ = S₀ := (hS₁ y₀ hy₀r).trans hSy₀
    obtain ⟨R₂, hlive₂, hfeat₂, hinf₂, hS₂, hfg₂, r₂, hr₂ge, hr₂bd, hrest⟩ :=
      shrink_phases rest R₁ hlive₁ hfeat₁ y₀ (r + d₁) hy₀ (by omega) S₀ hS₁y₀ hinf₁
    refine ⟨R₂, hlive₂, hfeat₂, hinf₂,
      fun y hy => (hS₂ y (by omega)).trans (hS₁ y hy),
      fun y hy => ⟨(hfg₂ y (by omega)).1.trans (hfg₁ y hy).1,
        (hfg₂ y (by omega)).2.trans (hfg₁ y hy).2⟩,
      r₂, by omega, ?_, ?_⟩
    · simp only [List.length_cons]
      have : (rest.length + 1) * (2 ^ Fintype.card (Atom φ) - 1) ^ 2 =
          rest.length * (2 ^ Fintype.card (Atom φ) - 1) ^ 2 +
            (2 ^ Fintype.card (Atom φ) - 1) ^ 2 := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    · intro χ hχ F hF hreq
      rcases List.mem_cons.mp hχ with rfl | hmem
      · have horb_agree : ∀ k ≤ r + d₁ - y₀, R₂.orbit y₀ k F = R₁.orbit y₀ k F := by
          intro k hk
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [LiveShadingRun.orbit_succ, LiveShadingRun.orbit_succ, ihk (by omega),
              (hfg₂ (y₀ + k) (by omega)).2]
        have hF_R₁ : F ∈ R₁.S y₀ := hS₁y₀.symm ▸ hF
        rcases R₁.reqBBar_orbit_or_obs hy₀ hF_R₁ hreq (r - y₀) with ⟨j, hj1, hjle, hobs⟩ | hreq_r
        · refine ⟨j, hj1, by omega, ?_⟩
          rw [horb_agree j (by omega)]
          exact hobs
        · have hmem_r : R₁.orbit y₀ (r - y₀) F ∈ R₁.S r := by
            have := R₁.orbit_mem_S hy₀ hF_R₁ (r - y₀)
            have heq : y₀ + (r - y₀) = r := by omega
            simpa [heq] using this
          by_contra hnone
          push Not at hnone
          have hno_d₁ : ∀ j, 1 ≤ j → j ≤ d₁ →
              χ ∉ (R₁.orbit r j (R₁.orbit y₀ (r - y₀) F)).obs := by
            intro j hj1 hjd hobs
            have h1 := hnone ((r - y₀) + j) (by omega) (by omega)
            rw [horb_agree ((r - y₀) + j) (by omega), LiveShadingRun.orbit_add] at h1
            have heq : y₀ + (r - y₀) = r := by omega
            rw [heq] at h1
            exact h1 hobs
          have hin := R₁.orbit_mem_unfulSet r χ hmem_r hreq_r d₁ hno_d₁
          rw [hunf₁] at hin
          simp at hin
      · exact hrest χ hmem F hF hreq

/-- Every infinite compass structure featuring `φ` yields a small `InfiniteShadingLasso`
satisfying the exact bounds of Theorem `th:contraction_infinite`. -/
theorem exists_small_lasso_of_satisfiableInfinite (φ : Formula α)
    (hsat : SatisfiableInfinite φ) :
    ∃ L : InfiniteShadingLasso φ,
      L.threshold < 2 ^ (2 ^ (7 * φ.subformulaCount)) ∧
      L.period < 2 * φ.subformulaCount *
        2 ^ (2 ^ (7 * φ.subformulaCount)) * 2 ^ (2 ^ (7 * φ.subformulaCount)) := by
  classical
  obtain ⟨G₀, hG₀⟩ := (CompassStructure.compassStructure_iff_satisfiableInfinite φ).mp hsat
  obtain ⟨G₁, hG₁⟩ := CompassStructure.exists_featuresAtZero_of_features_inf G₀ hG₀
  let R₀ := LiveShadingRun.ofCompassStructure G₁
  obtain ⟨hlive₀, hfeat₀⟩ := LiveShadingRun.ofCompassStructure_isLive_and_featuresZero G₁ hG₁
  let nonEmpty : Finset (Finset (Atom φ)) :=
    (Finset.univ : Finset (Atom φ)).powerset.erase ∅
  have hcard_ne : nonEmpty.card = 2 ^ Fintype.card (Atom φ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      Finset.card_powerset, Finset.card_univ]
  have hex_inf : ∃ S₀, R₀.InfOften S₀ := by
    by_contra hno
    push Not at hno
    choose bound hbound using fun S₀ : { s // s ∈ nonEmpty } =>
      show ∃ n, ∀ y ≥ n, R₀.S y ≠ S₀.1 by
        have h := hno S₀.1
        rw [LiveShadingRun.infOften_iff] at h
        push Not at h
        exact h
    let B := (Finset.univ : Finset { s // s ∈ nonEmpty }).sup bound + 1
    have hBne : R₀.S B ∈ nonEmpty := by
      rw [Finset.mem_erase, Finset.mem_powerset]
      exact ⟨(R₀.S_nonempty (by omega)).ne_empty, Finset.subset_univ _⟩
    have hle : bound ⟨R₀.S B, hBne⟩ ≤ B :=
      le_trans (Finset.le_sup (Finset.mem_univ (⟨R₀.S B, hBne⟩ : { s // s ∈ nonEmpty })))
        (Nat.le_succ _)
    exact hbound ⟨R₀.S B, hBne⟩ B hle rfl
  let GoodY₀ (y₀ : ℕ) : Prop :=
    1 ≤ y₀ ∧ ∃ R : LiveShadingRun φ, R.IsLive ∧ R.FeaturesZero ∧ R.InfOften (R.S y₀)
  have hex_y₀ : ∃ y₀, GoodY₀ y₀ := by
    obtain ⟨S₀, hinf⟩ := hex_inf
    obtain ⟨y₀, hy₀, hSy₀⟩ := (R₀.infOften_iff S₀).mp hinf 1
    exact ⟨y₀, hy₀, R₀, hlive₀, hfeat₀, hSy₀.symm ▸ hinf⟩
  let y₀ := Nat.find hex_y₀
  obtain ⟨hy₀1, R₁, hlive₁, hfeat₁, hinf₁⟩ := Nat.find_spec hex_y₀
  have hy₀_bd : y₀ ≤ 2 ^ Fintype.card (Atom φ) - 1 := by
    by_contra hgt
    push Not at hgt
    let shFn : Fin y₀ → { s // s ∈ nonEmpty } := fun i =>
      ⟨R₁.S (i.1 + 1), by
        rw [Finset.mem_erase, Finset.mem_powerset]
        exact ⟨(R₁.S_nonempty (by omega)).ne_empty, Finset.subset_univ _⟩⟩
    have hcard_lt : Fintype.card { s // s ∈ nonEmpty } < Fintype.card (Fin y₀) := by
      rw [Fintype.card_coe, Fintype.card_fin, hcard_ne]
      exact hgt
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt shFn hcard_lt
    have hSeq : R₁.S (i.1 + 1) = R₁.S (j.1 + 1) := congrArg Subtype.val heq
    have hcontra : ∀ (i j : Fin y₀), i.1 < j.1 → R₁.S (i.1 + 1) = R₁.S (j.1 + 1) → False := by
      intro i j hlt hEq
      let a := i.1 + 1
      let b := j.1 + 1
      have hab : a < b := by omega
      let R' := R₁.splice a b (by omega) hab hEq
      have hy₀' : y₀ - (b - a) < y₀ := by have := j.2; omega
      refine Nat.find_min hex_y₀ hy₀' ⟨by have := j.2; omega, R',
        R₁.splice_isLive hlive₁ (by omega) hab hEq,
        R₁.splice_featuresZero hlive₁ hfeat₁ (by omega) hab hEq, ?_⟩
      have hS' : R'.S (y₀ - (b - a)) = R₁.S y₀ := by
        rw [R₁.splice_S_of_le (by omega) hab hEq (by have := j.2; omega)]
        have : y₀ - (b - a) + (b - a) = y₀ := by have := j.2; omega
        rw [this]
      rw [hS']
      exact R₁.splice_infOften hinf₁ (by omega) hab hEq
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hcontra i j hlt hSeq
    · exact hcontra j i hlt hSeq.symm
  let S₀ := R₁.S y₀
  obtain ⟨R₂, hlive₂, hfeat₂, hinf₂, hS₂, _, r_m, hrm_ge, hrm_bd, hful_m⟩ :=
    shrink_phases (closure φ).toList R₁ hlive₁ hfeat₁ y₀ y₀ hy₀1 le_rfl S₀ rfl hinf₁
  have hR₂y₀ : R₂.S y₀ = S₀ := hS₂ y₀ le_rfl
  let GoodClose (d : ℕ) : Prop :=
    ∃ R : LiveShadingRun φ,
      R.IsLive ∧ R.FeaturesZero ∧
      (∀ y ≤ r_m, R.S y = R₂.S y) ∧
      (∀ y < r_m, R.fNew y = R₂.fNew y ∧ R.g y = R₂.g y) ∧
      y₀ < r_m + d ∧ R.S (r_m + d) = S₀
  have hex_close : ∃ d, GoodClose d := by
    obtain ⟨y₁, hy₁, hSy₁⟩ := (R₂.infOften_iff S₀).mp hinf₂ (r_m + 1)
    exact ⟨y₁ - r_m, R₂, hlive₂, hfeat₂, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, by omega,
      by have h : r_m + (y₁ - r_m) = y₁ := (by omega); rw [h]; exact hSy₁⟩
  let d_close := Nat.find hex_close
  obtain ⟨R₃, hlive₃, hfeat₃, hS₃, hfg₃, hy₁_gt, hSy₁⟩ := Nat.find_spec hex_close
  have hd_close_bd : d_close ≤ 2 ^ Fintype.card (Atom φ) - 1 := by
    by_contra hgt
    push Not at hgt
    let shFn : Fin d_close → { s // s ∈ nonEmpty } := fun i =>
      ⟨R₃.S (r_m + i.1), by
        rw [Finset.mem_erase, Finset.mem_powerset]
        exact ⟨(R₃.S_nonempty (by omega)).ne_empty, Finset.subset_univ _⟩⟩
    have hcard_lt : Fintype.card { s // s ∈ nonEmpty } < Fintype.card (Fin d_close) := by
      rw [Fintype.card_coe, Fintype.card_fin, hcard_ne]
      exact hgt
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt shFn hcard_lt
    have hSeq : R₃.S (r_m + i.1) = R₃.S (r_m + j.1) := congrArg Subtype.val heq
    have hcontra : ∀ (i j : Fin d_close), i.1 < j.1 →
        R₃.S (r_m + i.1) = R₃.S (r_m + j.1) → False := by
      intro i j hlt hEq
      let a := r_m + i.1
      let b := r_m + j.1
      have hab : a < b := by omega
      let R' := R₃.splice a b (by omega) hab hEq
      have hd' : d_close - (b - a) < d_close := by have := j.2; omega
      have hy₁'_gt : y₀ < r_m + (d_close - (b - a)) := by have := j.2; omega
      refine Nat.find_min hex_close hd' ⟨R', R₃.splice_isLive hlive₃ (by omega) hab hEq,
        R₃.splice_featuresZero hlive₃ hfeat₃ (by omega) hab hEq, ?_, ?_, hy₁'_gt, ?_⟩
      · intro y hy
        by_cases hya : y < a
        · rw [R₃.splice_S_of_lt (by omega) hab hEq hya, hS₃ y hy]
        · have hyeq : y = a := by omega
          subst hyeq
          rw [R₃.splice_S_at_a (by omega) hab hEq, hS₃ a hy]
      · intro y hy
        have hya : y < a := by omega
        exact ⟨(R₃.splice_fNew_of_lt (by omega) hab hEq hya).trans (hfg₃ y hy).1,
          (R₃.splice_g_of_lt (by omega) hab hEq hya).trans (hfg₃ y hy).2⟩
      · rw [R₃.splice_S_of_le (by omega) hab hEq (by have := j.2; omega)]
        have : r_m + (d_close - (b - a)) + (b - a) = r_m + d_close := by have := j.2; omega
        rw [this]
        exact hSy₁
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij) with hlt | hlt
    · exact hcontra i j hlt hSeq
    · exact hcontra j i hlt hSeq.symm
  let per := r_m + d_close - y₀
  have hper_pos : 0 < per := by omega
  have hR₃y₀ : R₃.S y₀ = S₀ := (hS₃ y₀ hrm_ge).trans hR₂y₀
  have horb3_agree : ∀ (F : Atom φ) (k : ℕ), k ≤ r_m - y₀ →
      R₃.orbit y₀ k F = R₂.orbit y₀ k F := by
    intro F k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [LiveShadingRun.orbit_succ, LiveShadingRun.orbit_succ, ih (by omega),
        (hfg₃ (y₀ + k) (by omega)).2]
  have hloop_ful : ∀ F ∈ R₃.S y₀, ∀ ψ ∈ F.req .BBar,
      ∃ k, 1 ≤ k ∧ k ≤ per ∧ ψ ∈ (iterateAlign R₃.g y₀ k F).obs := by
    intro F hF ψ hψ
    have hFS₀ : F ∈ S₀ := hR₃y₀ ▸ hF
    have hψcl : ψ ∈ (closure φ).toList := Finset.mem_toList.mpr (Atom.mem_req.mp hψ).1
    obtain ⟨k, hk1, hkle, hobs⟩ := hful_m ψ hψcl F hFS₀ hψ
    refine ⟨k, hk1, by omega, ?_⟩
    change ψ ∈ (R₃.orbit y₀ k F).obs
    rw [horb3_agree F k hkle]
    exact hobs
  have hfeat_lasso : ∃ y, 1 ≤ y ∧ y ≤ y₀ + per ∧ ∃ F ∈ R₃.S y, φ.normNeg ∈ F.formulas := by
    obtain ⟨k, hk⟩ := (R₃.featuresZero_iff).mp hfeat₃
    have hinit : R₃.initAtom ∈ R₃.S 1 := by rw [R₃.S_one]; exact Finset.mem_singleton_self _
    by_cases hkle : 1 + k ≤ y₀
    · refine ⟨1 + k, by omega, by omega, R₃.orbit 1 k R₃.initAtom, ?_, hk⟩
      exact R₃.orbit_mem_S le_rfl hinit k
    · push Not at hkle
      have hdep := R₃.depB_orbit le_rfl hinit (k₁ := y₀ - 1) (k₂ := k) (by omega)
      have hobs : φ.normNeg ∈ (R₃.orbit 1 k R₃.initAtom).obs :=
        Atom.mem_obs.mpr ⟨normNeg_mem_closure φ, hk⟩
      have hreq := Atom.depB_obs_subset_reqBBar hdep hobs
      have hmem_y₀ : R₃.orbit 1 (y₀ - 1) R₃.initAtom ∈ R₃.S y₀ := by
        have := R₃.orbit_mem_S le_rfl hinit (y₀ - 1)
        have heq : 1 + (y₀ - 1) = y₀ := by omega
        simpa [heq] using this
      obtain ⟨j, hj1, hjle, hobs'⟩ := hloop_ful _ hmem_y₀ φ.normNeg hreq
      refine ⟨y₀ + j, by omega, by omega, R₃.orbit y₀ j (R₃.orbit 1 (y₀ - 1) R₃.initAtom),
        R₃.orbit_mem_S hy₀1 hmem_y₀ j, (Atom.mem_obs.mp hobs').2⟩
  let L : InfiniteShadingLasso φ := {
    threshold := y₀
    period := per
    threshold_pos := hy₀1
    period_pos := hper_pos
    initAtom := R₃.initAtom
    initAtom_reqB := R₃.initAtom_reqB
    S := R₃.S
    S_one := R₃.S_one
    fNew := R₃.fNew
    g := R₃.g
    step := fun y hy _ => R₃.step y hy
    loop_eq := by
      have heq : y₀ + per = r_m + d_close := by omega
      rw [heq, hSy₁, hR₃y₀]
    loop_fulfilling := hloop_ful
    features := hfeat_lasso
  }
  let K := 2 ^ (2 ^ (7 * φ.subformulaCount))
  have hM_le : 2 ^ Fintype.card (Atom φ) ≤ K :=
    Nat.pow_le_pow_right (by omega) (Atom.card_atom_le φ)
  have hK_ge : 4 ≤ K := by
    have hsf := Formula.subformulaCount_pos φ
    have h7 : 2 ≤ 7 * φ.subformulaCount := by omega
    have h2 : 2 ≤ 2 ^ (7 * φ.subformulaCount) :=
      le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) h7)
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) h2)
  refine ⟨L, by change y₀ < K; omega, ?_⟩
  change per < 2 * φ.subformulaCount * K * K
  have hcl_len : (closure φ).toList.length ≤ 2 * φ.subformulaCount := by
    rw [Finset.length_toList]
    exact card_closure_le_two_mul φ
  have hcl_pos : 1 ≤ 2 * φ.subformulaCount := by
    have := Formula.subformulaCount_pos φ; omega
  have hsq_le : (2 ^ Fintype.card (Atom φ) - 1) ^ 2 ≤ (K - 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hper_le : per ≤ (2 * φ.subformulaCount) * (K - 1) ^ 2 + (K - 1) := by
    have h1 : r_m - y₀ ≤ (2 * φ.subformulaCount) * (K - 1) ^ 2 :=
      hrm_bd.trans (Nat.mul_le_mul hcl_len hsq_le)
    omega
  have hstrict : (2 * φ.subformulaCount) * (K - 1) ^ 2 + (K - 1) <
      2 * φ.subformulaCount * K * K := by
    let m := 2 * φ.subformulaCount
    have hm : 1 ≤ m := hcl_pos
    have hsq_lt : (K - 1) ^ 2 + (K - 1) < K * K := by
      rw [sq]
      have h1 : (K - 1) * (K - 1) + (K - 1) = (K - 1) * K := by
        calc (K - 1) * (K - 1) + (K - 1)
            = (K - 1) * (K - 1) + (K - 1) * 1 := by rw [Nat.mul_one]
          _ = (K - 1) * ((K - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = (K - 1) * K := by rw [Nat.sub_add_cancel (by omega)]
      rw [h1]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hmul : m * (K - 1) ^ 2 + (K - 1) ≤ m * ((K - 1) ^ 2 + (K - 1)) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _
    have hmul2 : m * ((K - 1) ^ 2 + (K - 1)) < m * (K * K) :=
      Nat.mul_lt_mul_of_pos_left hsq_lt (by omega)
    have hassoc : m * (K * K) = m * K * K := (Nat.mul_assoc m K K).symm
    exact lt_of_le_of_lt hmul (hassoc ▸ hmul2)
  exact lt_of_le_of_lt hper_le hstrict

/-- **Theorem `th:contraction_infinite`** (Section 3.2):
An `ABB`-formula `φ` is satisfied by an infinite interval structure iff it is featured by a
periodic compass structure with threshold `y₀ < 2 ^ 2 ^ (7 * |φ|)` and period
`per < 2 * |φ| * 2 ^ 2 ^ (7 * |φ|) * 2 ^ 2 ^ (7 * |φ|)` (where `|φ| = φ.subformulaCount`). -/
theorem small_model_infinite (φ : Formula α) :
    SatisfiableInfinite φ ↔
    ∃ (G : CompassStructure φ (⊤ : ℕ∞)) (P : PeriodicWitness G),
      P.threshold < 2 ^ (2 ^ (7 * φ.subformulaCount)) ∧
      P.period < 2 * φ.subformulaCount *
        2 ^ (2 ^ (7 * φ.subformulaCount)) * 2 ^ (2 ^ (7 * φ.subformulaCount)) ∧
      G.Features φ := by
  constructor
  · intro hsat
    obtain ⟨L, hth, hper⟩ := exists_small_lasso_of_satisfiableInfinite φ hsat
    obtain ⟨G, P, hPth, hPper, hfeat⟩ := L.toPeriodicCompassStructure
    exact ⟨G, P, hPth ▸ hth, hPper ▸ hper, hfeat⟩
  · rintro ⟨G, _, _, _, hfeat⟩
    exact (CompassStructure.compassStructure_iff_satisfiableInfinite φ).mpr ⟨G, hfeat⟩

/-- Syntax-tree size version of Theorem `th:contraction_infinite`. -/
theorem small_model_infinite_size (φ : Formula α) :
    SatisfiableInfinite φ ↔
    ∃ (G : CompassStructure φ (⊤ : ℕ∞)) (P : PeriodicWitness G),
      P.threshold < 2 ^ (2 ^ (7 * φ.size)) ∧
      P.period < 2 * φ.size *
        2 ^ (2 ^ (7 * φ.size)) * 2 ^ (2 ^ (7 * φ.size)) ∧
      G.Features φ := by
  rw [small_model_infinite]
  constructor
  · rintro ⟨G, P, hth, hper, hfeat⟩
    have hle := Formula.subformulaCount_le_size φ
    have hK : 2 ^ (2 ^ (7 * φ.subformulaCount)) ≤ 2 ^ (2 ^ (7 * φ.size)) :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 7 hle))
    refine ⟨G, P, lt_of_lt_of_le hth hK, lt_of_lt_of_le hper ?_, hfeat⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hle) hK) hK
  · rintro ⟨G, _, _, _, hfeat⟩
    exact (small_model_infinite φ).mp
      ((CompassStructure.compassStructure_iff_satisfiableInfinite φ).mpr ⟨G, hfeat⟩)

/-- Exact characterization of infinite satisfiability via `InfiniteShadingLasso`. -/
theorem satisfiableInfinite_iff_exists_infiniteShadingLasso (φ : Formula α) :
    SatisfiableInfinite φ ↔ Nonempty (InfiniteShadingLasso φ) := by
  constructor
  · intro hsat
    obtain ⟨L, _, _⟩ := exists_small_lasso_of_satisfiableInfinite φ hsat
    exact ⟨L⟩
  · rintro ⟨L⟩
    obtain ⟨G, _, _, _, hfeat⟩ := L.toPeriodicCompassStructure
    exact (CompassStructure.compassStructure_iff_satisfiableInfinite φ).mpr ⟨G, hfeat⟩

/-- Exact characterization of general `ABB` satisfiability (over finite or infinite prefixes of
`ℕ`) via functional shading runs and lassos. -/
theorem satisfiable_iff_shadingRun_or_lasso (φ : Formula α) :
    Satisfiable φ ↔ Nonempty (FiniteShadingRun φ) ∨ Nonempty (InfiniteShadingLasso φ) := by
  rw [satisfiable_iff_finite_or_infinite,
    satisfiableFinite_iff_exists_finiteShadingRun,
    satisfiableInfinite_iff_exists_infiniteShadingLasso]

end Papers.arxiv_0912_3429
