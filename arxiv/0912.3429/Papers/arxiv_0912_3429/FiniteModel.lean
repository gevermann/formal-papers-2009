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

public import Papers.arxiv_0912_3429.Compass
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Contraction and Small-Model Theorem for Finite `ABB` Structures

This module formalizes Section 3.1 of Montanari, Puppis, Sala, and Sciavicco (`arXiv:0912.3429`):
left-shifting, the contraction construction on compass structures (uniformly over finite and
infinite lengths `N ≤ ω`), Lemma `lemma:contraction_finite`, and Theorem `th:contraction_finite`.

## Main definitions

* `Papers.arxiv_0912_3429.subLength`: subtracting a finite offset from `N : ℕ∞`.
* `Papers.arxiv_0912_3429.CompassStructure.shiftLeft`: shifting a compass structure left by `d`.
* `Papers.arxiv_0912_3429.CompassStructure.contract`: contracting rows `y₀ < y₁` when
  `𝒮hading_𝒢(y₀) ⊆ 𝒮hading_𝒢(y₁)`.

## Main results

* `Papers.arxiv_0912_3429.CompassStructure.contraction_finite`: Lemma
  `lemma:contraction_finite` (contracting two rows `0 < y₀ < y₁ < N` with
  `𝒮hading_𝒢(y₀) ⊆ 𝒮hading_𝒢(y₁)` yields a strictly shorter compass structure featuring `φ`).
* `Papers.arxiv_0912_3429.small_model_finite`: Theorem `th:contraction_finite`
  (`SatisfiableFinite φ ↔ ∃ N ≤ 2 ^ (2 ^ (7 * φ.subformulaCount)), ∃ G, G.Features φ`).
* `Papers.arxiv_0912_3429.small_model_finite_size`: size-bounded corollary with `φ.size`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

variable {α : Type*} [DecidableEq α]

/-- Subtract a finite shift `k` from a length `N : ℕ∞` (`⊤` remains `⊤`). -/
@[expose]
def subLength (N : ℕ∞) (k : ℕ) : ℕ∞ :=
  WithTop.map (· - k) N

@[simp]
theorem subLength_top (k : ℕ) : subLength (⊤ : ℕ∞) k = ⊤ := rfl

@[simp]
theorem subLength_coe (n k : ℕ) : subLength (n : ℕ∞) k = ((n - k : ℕ) : ℕ∞) := rfl

theorem lt_subLength_iff {N : ℕ∞} {k y : ℕ} (hk : (k : ℕ∞) ≤ N) :
    (y : ℕ∞) < subLength N k ↔ ((y + k : ℕ) : ℕ∞) < N := by
  cases N with
  | top => simp [ENat.natCast_lt_top]
  | coe n =>
    simp only [subLength_coe]
    have hkn : k ≤ n := WithTop.coe_le_coe.mp hk
    constructor <;> intro h
    · exact WithTop.coe_lt_coe.mpr (by have := WithTop.coe_lt_coe.mp h; omega)
    · exact WithTop.coe_lt_coe.mpr (by have := WithTop.coe_lt_coe.mp h; omega)

theorem lt_N_of_lt_subLength {N : ℕ∞} {k y : ℕ} (hy : (y : ℕ∞) < subLength N k) :
    (y : ℕ∞) < N := by
  cases N with
  | top => exact ENat.natCast_lt_top y
  | coe n =>
    simp only [subLength_coe] at hy
    exact WithTop.coe_lt_coe.mpr (by have := WithTop.coe_lt_coe.mp hy; omega)

namespace CompassStructure

/-- Shift a compass structure left by `d`: `ℒ'(x, y) = ℒ(x + d, y + d)`. -/
def shiftLeft {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) (d : ℕ)
    (hd : (d : ℕ∞) ≤ N) : CompassStructure φ (subLength N d) where
  label p := G.label ⟨p.left + d, p.right + d, Nat.add_lt_add_right p.lt d,
    (lt_subLength_iff hd).mp p.right_lt⟩
  consistentA p q hA := G.consistentA _ _ (congrArg (· + d) hA)
  consistentB p q hB := G.consistentB _ _ ⟨congrArg (· + d) hB.1, Nat.add_lt_add_right hB.2 d⟩
  fulfilling p R ψ hψ := by
    obtain ⟨q, hpq, hqobs⟩ := G.fulfilling _ R ψ hψ
    cases R with
    | A =>
      simp only [Interval.rel_A, Interval.relA_iff] at hpq
      have hqd : d ≤ q.left := by omega
      have hqr : d < q.right := by have := q.lt; omega
      have hqlt : ((q.right - d : ℕ) : ℕ∞) < subLength N d := by
        rw [lt_subLength_iff hd]
        have heq : q.right - d + d = q.right := by omega
        simpa [heq] using q.right_lt
      refine ⟨⟨q.left - d, q.right - d, by have := q.lt; omega, hqlt⟩, ?_, ?_⟩
      · simp only [Interval.rel_A, Interval.relA_iff]
        omega
      · convert hqobs using 3
        ext <;> dsimp <;> omega
    | B =>
      simp only [Interval.rel_B, Interval.relB_iff] at hpq
      have hqd : d ≤ q.left := by omega
      have hqr : d < q.right := by have := q.lt; omega
      have hqlt : ((q.right - d : ℕ) : ℕ∞) < subLength N d := by
        rw [lt_subLength_iff hd]
        have heq : q.right - d + d = q.right := by omega
        simpa [heq] using q.right_lt
      refine ⟨⟨q.left - d, q.right - d, by have := q.lt; omega, hqlt⟩, ?_, ?_⟩
      · simp only [Interval.rel_B, Interval.relB_iff]
        exact ⟨by omega, by omega⟩
      · convert hqobs using 3
        ext <;> dsimp <;> omega
    | BBar =>
      simp only [Interval.rel_BBar, Interval.relBBar_iff] at hpq
      have hqd : d ≤ q.left := by omega
      have hqr : d < q.right := by have := q.lt; omega
      have hqlt : ((q.right - d : ℕ) : ℕ∞) < subLength N d := by
        rw [lt_subLength_iff hd]
        have heq : q.right - d + d = q.right := by omega
        simpa [heq] using q.right_lt
      refine ⟨⟨q.left - d, q.right - d, by have := q.lt; omega, hqlt⟩, ?_, ?_⟩
      · simp only [Interval.rel_BBar, Interval.relBBar_iff]
        exact ⟨by omega, by omega⟩
      · convert hqobs using 3
        ext <;> dsimp <;> omega

theorem label_shiftLeft {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) (d : ℕ)
    (hd : (d : ℕ∞) ≤ N) (p : Interval (subLength N d)) :
    (G.shiftLeft d hd).label p =
      G.label ⟨p.left + d, p.right + d, Nat.add_lt_add_right p.lt d,
        (lt_subLength_iff hd).mp p.right_lt⟩ := by
  rfl

/-- A compass structure features `φ` at the left column `x = 0` if `φ.normNeg ∈ ℒ(0, y)` for
some `0 < y < N`. -/
def FeaturesAtZero {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) (ψ : Formula α) : Prop :=
  ∃ (y : ℕ) (hy0 : 0 < y) (hyN : (y : ℕ∞) < N),
    ψ.normNeg ∈ (G.label ⟨0, y, hy0, hyN⟩).formulas

theorem featuresAtZero_iff {φ ψ : Formula α} {N : ℕ∞} (G : CompassStructure φ N) :
    G.FeaturesAtZero ψ ↔
      ∃ (y : ℕ) (hy0 : 0 < y) (hyN : (y : ℕ∞) < N),
        ψ.normNeg ∈ (G.label ⟨0, y, hy0, hyN⟩).formulas := Iff.rfl

theorem features_of_featuresAtZero {φ ψ : Formula α} {N : ℕ∞} {G : CompassStructure φ N}
    (h : G.FeaturesAtZero ψ) : G.Features ψ := by
  obtain ⟨y, hy0, hyN, hmem⟩ := h
  exact (G.features_iff ψ).mpr ⟨⟨0, y, hy0, hyN⟩, hmem⟩

/-- Shifting an infinite compass structure left so that `φ` is featured on column `0`. -/
theorem exists_featuresAtZero_of_features_inf {φ : Formula α}
    (G : CompassStructure φ (⊤ : ℕ∞)) (hG : G.Features φ) :
    ∃ G' : CompassStructure φ (⊤ : ℕ∞), G'.FeaturesAtZero φ := by
  obtain ⟨p, hp⟩ := (G.features_iff φ).mp hG
  refine ⟨G.shiftLeft p.left le_top, p.right - p.left, Nat.sub_pos_of_lt p.lt,
    ENat.natCast_lt_top _, ?_⟩
  have heq : (⟨0 + p.left, p.right - p.left + p.left,
      Nat.add_lt_add_right (Nat.sub_pos_of_lt p.lt) p.left, ENat.natCast_lt_top _⟩ :
      Interval (⊤ : ℕ∞)) = p := by
    ext <;> dsimp <;> have := p.lt <;> omega
  change φ.normNeg ∈ (G.label ⟨0 + p.left, p.right - p.left + p.left,
    Nat.add_lt_add_right (Nat.sub_pos_of_lt p.lt) p.left, ENat.natCast_lt_top _⟩).formulas
  rw [heq]
  exact hp

/-- The point-mapping `f : ℙ_{N'} → ℙ_N` used in the contraction construction (Lemma
`lemma:contraction_finite`, lines 717–722). -/
def contractMap {N : ℕ∞} (y₀ y₁ : ℕ) (hy₀₁ : y₀ < y₁) (hy₁ : (y₁ : ℕ∞) < N)
    (f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ })
    (p : Interval (subLength N (y₁ - y₀))) : Interval N :=
  if h1 : p.right < y₀ then
    ⟨p.left, p.right, p.lt, lt_N_of_lt_subLength p.right_lt⟩
  else if h2 : p.left < y₀ then
    have hk : ((y₁ - y₀ : ℕ) : ℕ∞) ≤ N :=
      le_trans (WithTop.coe_le_coe.mpr (by omega)) (le_of_lt hy₁)
    ⟨(f₀ p.left h2).1, p.right + (y₁ - y₀), by have := (f₀ p.left h2).2; omega,
      (lt_subLength_iff hk).mp p.right_lt⟩
  else
    have hk : ((y₁ - y₀ : ℕ) : ℕ∞) ≤ N :=
      le_trans (WithTop.coe_le_coe.mpr (by omega)) (le_of_lt hy₁)
    ⟨p.left + (y₁ - y₀), p.right + (y₁ - y₀), Nat.add_lt_add_right p.lt _,
      (lt_subLength_iff hk).mp p.right_lt⟩

theorem contractMap_of_right_lt {N : ℕ∞} {y₀ y₁ : ℕ} {hy₀₁ : y₀ < y₁} {hy₁ : (y₁ : ℕ∞) < N}
    {f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ }}
    {p : Interval (subLength N (y₁ - y₀))} (h : p.right < y₀) :
    contractMap y₀ y₁ hy₀₁ hy₁ f₀ p =
      ⟨p.left, p.right, p.lt, lt_N_of_lt_subLength p.right_lt⟩ := by
  simp [contractMap, h]

theorem contractMap_of_left_lt_le_right {N : ℕ∞} {y₀ y₁ : ℕ} {hy₀₁ : y₀ < y₁}
    {hy₁ : (y₁ : ℕ∞) < N} {f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ }}
    {p : Interval (subLength N (y₁ - y₀))} (hl : p.left < y₀) (hr : y₀ ≤ p.right) :
    (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).left = (f₀ p.left hl).1 ∧
    (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).right = p.right + (y₁ - y₀) := by
  have h1 : ¬ p.right < y₀ := by omega
  simp [contractMap, h1, hl]

theorem contractMap_of_le_left {N : ℕ∞} {y₀ y₁ : ℕ} {hy₀₁ : y₀ < y₁} {hy₁ : (y₁ : ℕ∞) < N}
    {f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ }}
    {p : Interval (subLength N (y₁ - y₀))} (hl : y₀ ≤ p.left) :
    (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).left = p.left + (y₁ - y₀) ∧
    (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).right = p.right + (y₁ - y₀) := by
  have h1 : ¬ p.right < y₀ := by have := p.lt; omega
  have h2 : ¬ p.left < y₀ := by omega
  simp [contractMap, h1, h2]

/-- Contraction `𝒢' = (ℙ_{N'}, ℒ')` of a compass structure `𝒢` along rows `y₀ < y₁`
given a witness map `f₀ : {0, …, y₀ - 1} → {0, …, y₁ - 1}` with `ℒ(x, y₀) = ℒ(f₀(x), y₁)`. -/
def contract {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N)
    (y₀ y₁ : ℕ) (hy₀₁ : y₀ < y₁) (hy₁ : (y₁ : ℕ∞) < N)
    (f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ })
    (hf₀ : ∀ (x : ℕ) (hx : x < y₀),
      G.label ⟨x, y₀, hx, lt_trans (WithTop.coe_lt_coe.mpr hy₀₁) hy₁⟩ =
      G.label ⟨(f₀ x hx).1, y₁, (f₀ x hx).2, hy₁⟩) :
    CompassStructure φ (subLength N (y₁ - y₀)) := by
  have hk : ((y₁ - y₀ : ℕ) : ℕ∞) ≤ N :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) (le_of_lt hy₁)
  have hy₀_lt_N' : (y₀ : ℕ∞) < subLength N (y₁ - y₀) := by
    rw [lt_subLength_iff hk]
    have heq : y₀ + (y₁ - y₀) = y₁ := by omega
    simpa [heq] using hy₁
  have hy₀_lt_N : (y₀ : ℕ∞) < N := lt_trans (WithTop.coe_lt_coe.mpr hy₀₁) hy₁
  let f := contractMap y₀ y₁ hy₀₁ hy₁ f₀
  let L' : Interval (subLength N (y₁ - y₀)) → Atom φ := fun p => G.label (f p)
  -- Helper: at row `y₀`, `L'(x, y₀) = G.label (x, y₀)`
  have hrow_y₀ : ∀ (x : ℕ) (hx : x < y₀),
      L' ⟨x, y₀, hx, hy₀_lt_N'⟩ = G.label ⟨x, y₀, hx, hy₀_lt_N⟩ := by
    intro x hx
    have hfm := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
      (p := ⟨x, y₀, hx, hy₀_lt_N'⟩) hx le_rfl
    have hpeq : f ⟨x, y₀, hx, hy₀_lt_N'⟩ = ⟨(f₀ x hx).1, y₁, (f₀ x hx).2, hy₁⟩ := by
      ext
      · exact hfm.1
      · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ ⟨x, y₀, hx, hy₀_lt_N'⟩).right = y₁
        rw [hfm.2]; dsimp; omega
    simp only [L', hpeq]
    exact (hf₀ x hx).symm
  -- Step 1: Consistency with B
  have hconsB : ∀ p p' : Interval (subLength N (y₁ - y₀)),
      Interval.RelB p p' → Atom.DepB (L' p) (L' p') := by
    intro p p' ⟨hL, hR⟩
    by_cases hy : p.right < y₀
    · have hy' : p'.right < y₀ := lt_trans hR hy
      have hfp : f p = ⟨p.left, p.right, p.lt, lt_N_of_lt_subLength p.right_lt⟩ :=
        contractMap_of_right_lt hy
      have hfp' : f p' = ⟨p'.left, p'.right, p'.lt, lt_N_of_lt_subLength p'.right_lt⟩ :=
        contractMap_of_right_lt hy'
      simp only [L', hfp, hfp']
      exact G.consistentB _ _ ⟨hL, hR⟩
    · push Not at hy
      by_cases hy' : y₀ ≤ p'.right
      · by_cases hx : p.left < y₀
        · have hx' : p'.left < y₀ := hL ▸ hx
          have hfp := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy
          have hfp' := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
            hx' hy'
          refine G.consistentB (f p) (f p') ⟨?_, ?_⟩
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).left =
              (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left
            rw [hfp.1, hfp'.1]
            have hfeq : f₀ p.left hx = f₀ p'.left hx' := by
              congr 1
            exact congrArg Subtype.val hfeq
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right <
              (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).right
            rw [hfp.2, hfp'.2]
            omega
        · push Not at hx
          have hx' : y₀ ≤ p'.left := hL ▸ hx
          have hfp := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx
          have hfp' := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx'
          refine G.consistentB (f p) (f p') ⟨?_, ?_⟩
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).left =
              (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left
            rw [hfp.1, hfp'.1, hL]
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right <
              (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).right
            rw [hfp.2, hfp'.2]
            omega
      · push Not at hy'
        have hx : p.left < y₀ := lt_trans (hL ▸ p'.lt) hy'
        have hfp := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy
        have hfp' : f p' = ⟨p'.left, p'.right, p'.lt, lt_N_of_lt_subLength p'.right_lt⟩ :=
          contractMap_of_right_lt hy'
        let p''G : Interval N := ⟨p.left, y₀, hx, hy₀_lt_N⟩
        let fp''G : Interval N := ⟨(f₀ p.left hx).1, y₁, (f₀ p.left hx).2, hy₁⟩
        have hstep2 : Atom.DepB (G.label p''G) (L' p') := by
          simp only [L', hfp']
          exact G.consistentB p''G _ ⟨hL, hy'⟩
        by_cases hyEq : p.right = y₀
        · have hfpeq : f p = fp''G := by
            ext
            · exact hfp.1
            · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).right = y₁
              rw [hfp.2, hyEq]; omega
          simp only [L', hfpeq]
          rw [← hf₀ p.left hx]
          exact hstep2
        · have hyGt : y₀ < p.right := lt_of_le_of_ne hy (Ne.symm hyEq)
          have hstep1 : Atom.DepB (L' p) (G.label fp''G) := by
            refine G.consistentB (f p) fp''G ⟨hfp.1, ?_⟩
            change y₁ < (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p).right
            rw [hfp.2]
            omega
          rw [← hf₀ p.left hx] at hstep1
          exact Atom.depB_trans hstep1 hstep2
  -- Helper: `L'(y, y+1)` satisfies `A`-consistency from any `(x, y)`
  have hconsA_succ : ∀ (p : Interval (subLength N (y₁ - y₀)))
      (hy1 : ((p.right + 1 : ℕ) : ℕ∞) < subLength N (y₁ - y₀)),
      Atom.DepA (L' p) (L' ⟨p.right, p.right + 1, Nat.lt_succ_self _, hy1⟩) := by
    intro p hy1
    let p'' : Interval (subLength N (y₁ - y₀)) := ⟨p.right, p.right + 1, Nat.lt_succ_self _, hy1⟩
    by_cases hy : y₀ ≤ p.right
    · have hfp'' := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) (p := p'') hy
      have hfp_right : (f p).right = p.right + (y₁ - y₀) := by
        by_cases hx : p.left < y₀
        · exact (contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy).2
        · push Not at hx
          exact (contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx).2
      exact G.consistentA (f p) (f p'') (hfp_right.trans hfp''.1.symm)
    · push Not at hy
      have hfp : f p = ⟨p.left, p.right, p.lt, lt_N_of_lt_subLength p.right_lt⟩ :=
        contractMap_of_right_lt hy
      have hLp'' : L' p'' = G.label ⟨p.right, p.right + 1, Nat.lt_succ_self _,
          lt_N_of_lt_subLength hy1⟩ := by
        by_cases hy1lt : p.right + 1 < y₀
        · have hfp'' : f p'' = ⟨p.right, p.right + 1, Nat.lt_succ_self _,
              lt_N_of_lt_subLength hy1⟩ :=
            contractMap_of_right_lt (p := p'') hy1lt
          exact congrArg G.label hfp''
        · have hy1eq : p.right + 1 = y₀ := by omega
          have heq1 : p'' = ⟨p.right, y₀, hy, hy₀_lt_N'⟩ := by
            ext
            · rfl
            · exact hy1eq
          have heq2 : (⟨p.right, p.right + 1, Nat.lt_succ_self _, lt_N_of_lt_subLength hy1⟩ :
              Interval N) = ⟨p.right, y₀, hy, hy₀_lt_N⟩ := by
            ext
            · rfl
            · exact hy1eq
          rw [heq1, heq2]
          exact hrow_y₀ p.right hy
      change Atom.DepA (L' p) (L' p'')
      rw [hLp'']
      simp only [L', hfp]
      exact G.consistentA _ _ rfl
  -- Step 2: Consistency with A
  have hconsA : ∀ p p' : Interval (subLength N (y₁ - y₀)),
      Interval.RelA p p' → Atom.DepA (L' p) (L' p') := by
    intro p p' hA
    have hy1 : ((p.right + 1 : ℕ) : ℕ∞) < subLength N (y₁ - y₀) := by
      have hle : p.right + 1 ≤ p'.right := by have := p'.lt; rw [← hA] at this; omega
      exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) p'.right_lt
    let p'' : Interval (subLength N (y₁ - y₀)) := ⟨p.right, p.right + 1, Nat.lt_succ_self _, hy1⟩
    have hAp'' := hconsA_succ p hy1
    by_cases heq : p'.right = p.right + 1
    · have hp'eq : p' = p'' := by ext <;> dsimp [p''] <;> [exact hA.symm; exact heq]
      exact hp'eq ▸ hAp''
    · have hBp'p'' : Interval.RelB p' p'' :=
        ⟨hA.symm, by dsimp [p'']; have := p'.lt; rw [← hA] at this; omega⟩
      exact Atom.entanglement hAp'' (hconsB p' p'' hBp'p'')
  -- Step 3: Fulfillment of B-requests
  have hfulB : ∀ (p : Interval (subLength N (y₁ - y₀))) (ψ : Formula α),
      ψ ∈ (L' p).req .B →
      ∃ p' : Interval (subLength N (y₁ - y₀)), Interval.RelB p p' ∧ ψ ∈ (L' p').obs := by
    intro p ψ hψ
    obtain ⟨q', ⟨hqL, hqR⟩, hqobs⟩ := G.fulfilling (f p) .B ψ hψ
    by_cases hy : p.right < y₀
    · have hfp : f p = ⟨p.left, p.right, p.lt, lt_N_of_lt_subLength p.right_lt⟩ :=
        contractMap_of_right_lt hy
      rw [hfp] at hqL hqR
      dsimp at hqL hqR
      have hq'lt : q'.right < y₀ := lt_trans hqR hy
      have hq'N' : (q'.right : ℕ∞) < subLength N (y₁ - y₀) :=
        lt_trans (WithTop.coe_lt_coe.mpr hqR) p.right_lt
      let p' : Interval (subLength N (y₁ - y₀)) := ⟨q'.left, q'.right, q'.lt, hq'N'⟩
      have hfp' : f p' = q' := contractMap_of_right_lt (p := p') hq'lt
      exact ⟨p', ⟨hqL, hqR⟩, by simpa [L', hfp'] using hqobs⟩
    · push Not at hy
      by_cases hqy' : y₁ ≤ q'.right
      · have hfp_right : (f p).right = p.right + (y₁ - y₀) := by
          by_cases hx : p.left < y₀
          · exact (contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy).2
          · push Not at hx
            exact (contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx).2
        rw [hfp_right] at hqR
        have hy'lt : p.left < q'.right - (y₁ - y₀) := by
          by_cases hx : p.left < y₀
          · omega
          · push Not at hx
            have hfp := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx
            rw [hfp.1] at hqL
            have := q'.lt
            omega
        have hy'N' : ((q'.right - (y₁ - y₀) : ℕ) : ℕ∞) < subLength N (y₁ - y₀) :=
          lt_trans (WithTop.coe_lt_coe.mpr (by omega)) p.right_lt
        let p' : Interval (subLength N (y₁ - y₀)) :=
          ⟨p.left, q'.right - (y₁ - y₀), hy'lt, hy'N'⟩
        have hfp' : f p' = q' := by
          by_cases hx : p.left < y₀
          · have hfp := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
              hx hy
            have hfp'm := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
              (p := p') hx (by dsimp [p']; omega)
            ext
            · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left = q'.left
              rw [hfp'm.1, ← hfp.1, hqL]
            · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right = q'.right
              rw [hfp'm.2]; dsimp [p']; omega
          · push Not at hx
            have hfp := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx
            have hfp'm := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
              (p := p') hx
            ext
            · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left = q'.left
              rw [hfp'm.1, ← hfp.1, hqL]
            · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right = q'.right
              rw [hfp'm.2]; dsimp [p']; omega
        exact ⟨p', ⟨rfl, by dsimp [p']; omega⟩, by simpa [L', hfp'] using hqobs⟩
      · push Not at hqy'
        have hx : p.left < y₀ := by
          by_contra hge
          push Not at hge
          have hfp := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hge
          rw [hfp.1] at hqL
          have := q'.lt
          omega
        have hfp := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy
        rw [hfp.1] at hqL
        let qbar : Interval N := ⟨(f₀ p.left hx).1, y₁, (f₀ p.left hx).2, hy₁⟩
        let pbar : Interval N := ⟨p.left, y₀, hx, hy₀_lt_N⟩
        have hBqq : Interval.RelB qbar q' := ⟨hqL, hqy'⟩
        have hreq_qbar : ψ ∈ (G.label qbar).req .B :=
          Atom.depB_obs_subset_reqB (G.consistentB qbar q' hBqq) hqobs
        have hreq_pbar : ψ ∈ (G.label pbar).req .B := by
          rw [hf₀ p.left hx]
          exact hreq_qbar
        obtain ⟨r, ⟨hrL, hrR⟩, hrobs⟩ := G.fulfilling pbar .B ψ hreq_pbar
        dsimp [pbar] at hrL hrR
        have hrN' : (r.right : ℕ∞) < subLength N (y₁ - y₀) :=
          lt_trans (WithTop.coe_lt_coe.mpr hrR) hy₀_lt_N'
        let p' : Interval (subLength N (y₁ - y₀)) := ⟨r.left, r.right, r.lt, hrN'⟩
        have hfp' : f p' = r := contractMap_of_right_lt (p := p') hrR
        exact ⟨p', ⟨hrL, lt_of_lt_of_le hrR hy⟩, by simpa [L', hfp'] using hrobs⟩
  -- Step 4: Fulfillment of BBar-requests
  have hfulBBar : ∀ (p : Interval (subLength N (y₁ - y₀))) (ψ : Formula α),
      ψ ∈ (L' p).req .BBar →
      ∃ p' : Interval (subLength N (y₁ - y₀)), Interval.RelBBar p p' ∧ ψ ∈ (L' p').obs := by
    intro p ψ hψ
    obtain ⟨q', ⟨hqL, hqR⟩, hqobs⟩ := G.fulfilling (f p) .BBar ψ hψ
    by_cases hy : y₀ ≤ p.right
    · have hfp_right : (f p).right = p.right + (y₁ - y₀) := by
        by_cases hx : p.left < y₀
        · exact (contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy).2
        · push Not at hx
          exact (contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx).2
      rw [hfp_right] at hqR
      have hq'N' : ((q'.right - (y₁ - y₀) : ℕ) : ℕ∞) < subLength N (y₁ - y₀) := by
        rw [lt_subLength_iff hk]
        have heq : q'.right - (y₁ - y₀) + (y₁ - y₀) = q'.right := by omega
        simpa [heq] using q'.right_lt
      let p' : Interval (subLength N (y₁ - y₀)) :=
        ⟨p.left, q'.right - (y₁ - y₀), by have := p.lt; omega, hq'N'⟩
      have hfp' : f p' = q' := by
        by_cases hx : p.left < y₀
        · have hfp := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
            hx hy
          have hfp'm := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
            (p := p') hx (by dsimp [p']; omega)
          ext
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left = q'.left
            rw [hfp'm.1, ← hfp.1, hqL]
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right = q'.right
            rw [hfp'm.2]; dsimp [p']; omega
        · push Not at hx
          have hfp := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx
          have hfp'm := contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
            (p := p') hx
          ext
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left = q'.left
            rw [hfp'm.1, ← hfp.1, hqL]
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right = q'.right
            rw [hfp'm.2]; dsimp [p']; omega
      exact ⟨p', ⟨rfl, by dsimp [p']; omega⟩, by simpa [L', hfp'] using hqobs⟩
    · push Not at hy
      have hfp : f p = ⟨p.left, p.right, p.lt, lt_N_of_lt_subLength p.right_lt⟩ :=
        contractMap_of_right_lt hy
      rw [hfp] at hqL hqR
      dsimp at hqL hqR
      have hx : p.left < y₀ := lt_trans p.lt hy
      rcases lt_trichotomy q'.right y₀ with hlt | heq | hgt
      · have hq'N' : (q'.right : ℕ∞) < subLength N (y₁ - y₀) :=
          lt_trans (WithTop.coe_lt_coe.mpr hlt) hy₀_lt_N'
        let p' : Interval (subLength N (y₁ - y₀)) := ⟨q'.left, q'.right, q'.lt, hq'N'⟩
        have hfp' : f p' = q' := contractMap_of_right_lt (p := p') hlt
        exact ⟨p', ⟨hqL, hqR⟩, by simpa [L', hfp'] using hqobs⟩
      · let p' : Interval (subLength N (y₁ - y₀)) := ⟨p.left, y₀, hx, hy₀_lt_N'⟩
        have hq'eq : q' = ⟨p.left, y₀, hx, hy₀_lt_N⟩ := by
          ext
          · exact hqL.symm
          · exact heq
        refine ⟨p', ⟨rfl, hy⟩, ?_⟩
        rw [hrow_y₀ p.left hx]
        simpa [hq'eq] using hqobs
      · let pbar : Interval N := ⟨p.left, y₀, hx, hy₀_lt_N⟩
        let qbar : Interval N := ⟨(f₀ p.left hx).1, y₁, (f₀ p.left hx).2, hy₁⟩
        have hBqp : Interval.RelB q' pbar := ⟨hqL.symm, hgt⟩
        have hreq_pbar : ψ ∈ (G.label pbar).req .BBar :=
          Atom.depB_obs_subset_reqBBar (G.consistentB q' pbar hBqp) hqobs
        have hreq_qbar : ψ ∈ (G.label qbar).req .BBar := by
          rw [← hf₀ p.left hx]
          exact hreq_pbar
        obtain ⟨r, ⟨hrL, hrR⟩, hrobs⟩ := G.fulfilling qbar .BBar ψ hreq_qbar
        dsimp [qbar] at hrL hrR
        have hrN' : ((r.right - (y₁ - y₀) : ℕ) : ℕ∞) < subLength N (y₁ - y₀) := by
          rw [lt_subLength_iff hk]
          have heq : r.right - (y₁ - y₀) + (y₁ - y₀) = r.right := by omega
          simpa [heq] using r.right_lt
        let p' : Interval (subLength N (y₁ - y₀)) :=
          ⟨p.left, r.right - (y₁ - y₀), by omega, hrN'⟩
        have hfp' : f p' = r := by
          have hfp'm := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
            (p := p') hx (by dsimp [p']; omega)
          ext
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').left = r.left
            rw [hfp'm.1, hrL]
          · change (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p').right = r.right
            rw [hfp'm.2]; dsimp [p']; omega
        exact ⟨p', ⟨rfl, by dsimp [p']; omega⟩, by simpa [L', hfp'] using hrobs⟩
  -- Step 5: Fulfillment of A-requests
  have hfulA : ∀ (p : Interval (subLength N (y₁ - y₀))) (ψ : Formula α),
      ψ ∈ (L' p).req .A →
      ∃ p' : Interval (subLength N (y₁ - y₀)), Interval.RelA p p' ∧ ψ ∈ (L' p').obs := by
    intro p ψ hψ
    obtain ⟨q', hqA, _⟩ := G.fulfilling (f p) .A ψ hψ
    simp only [Interval.rel_A, Interval.relA_iff] at hqA
    have hy1 : ((p.right + 1 : ℕ) : ℕ∞) < subLength N (y₁ - y₀) := by
      by_cases hy : p.right < y₀
      · exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by omega)) hy₀_lt_N'
      · push Not at hy
        have hfp_right : (f p).right = p.right + (y₁ - y₀) := by
          by_cases hx : p.left < y₀
          · exact (contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx hy).2
          · push Not at hx
            exact (contractMap_of_le_left (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁) hx).2
        rw [lt_subLength_iff hk]
        have hle : p.right + 1 + (y₁ - y₀) ≤ q'.right := by
          have := q'.lt; omega
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) q'.right_lt
    let p'' : Interval (subLength N (y₁ - y₀)) := ⟨p.right, p.right + 1, Nat.lt_succ_self _, hy1⟩
    have hAp'' : (L' p).req .A = (L' p'').obs ∪ (L' p'').req .B ∪ (L' p'').req .BBar :=
      Atom.depA_iff.mp (hconsA_succ p hy1)
    rw [hAp''] at hψ
    have hnoB : (L' p'').req .B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro χ hχ
      obtain ⟨r, ⟨hrL, hrR⟩, _⟩ := hfulB p'' χ hχ
      have := r.lt
      dsimp [p''] at hrL hrR
      omega
    rw [hnoB, Finset.union_empty] at hψ
    rcases Finset.mem_union.mp hψ with hobs | hbb
    · exact ⟨p'', rfl, hobs⟩
    · obtain ⟨r, ⟨hrL, _⟩, hrobs⟩ := hfulBBar p'' ψ hbb
      exact ⟨r, hrL, hrobs⟩
  exact {
    label := L'
    consistentA := hconsA
    consistentB := hconsB
    fulfilling := fun p R ψ hψ => by
      cases R with
      | A => exact hfulA p ψ hψ
      | B => exact hfulB p ψ hψ
      | BBar => exact hfulBBar p ψ hψ
  }

/-- Evaluation of `contract`'s label at any interval `p`. -/
theorem label_contract {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N)
    (y₀ y₁ : ℕ) (hy₀₁ : y₀ < y₁) (hy₁ : (y₁ : ℕ∞) < N)
    (f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ })
    (hf₀ : ∀ (x : ℕ) (hx : x < y₀),
      G.label ⟨x, y₀, hx, lt_trans (WithTop.coe_lt_coe.mpr hy₀₁) hy₁⟩ =
      G.label ⟨(f₀ x hx).1, y₁, (f₀ x hx).2, hy₁⟩)
    (p : Interval (subLength N (y₁ - y₀))) :
    (G.contract y₀ y₁ hy₀₁ hy₁ f₀ hf₀).label p = G.label (contractMap y₀ y₁ hy₀₁ hy₁ f₀ p) := by
  rfl

/-- Contraction preserves featuring `φ` at the left column `x = 0`. -/
theorem featuresAtZero_contract {φ : Formula α} {N : ℕ∞} (G : CompassStructure φ N)
    (y₀ y₁ : ℕ) (hy₀ : 0 < y₀) (hy₀₁ : y₀ < y₁) (hy₁ : (y₁ : ℕ∞) < N)
    (f₀ : (x : ℕ) → x < y₀ → { x' : ℕ // x' < y₁ })
    (hf₀ : ∀ (x : ℕ) (hx : x < y₀),
      G.label ⟨x, y₀, hx, lt_trans (WithTop.coe_lt_coe.mpr hy₀₁) hy₁⟩ =
      G.label ⟨(f₀ x hx).1, y₁, (f₀ x hx).2, hy₁⟩)
    (hfeat : G.FeaturesAtZero φ) :
    (G.contract y₀ y₁ hy₀₁ hy₁ f₀ hf₀).FeaturesAtZero φ := by
  have hk : ((y₁ - y₀ : ℕ) : ℕ∞) ≤ N :=
    le_trans (WithTop.coe_le_coe.mpr (by omega)) (le_of_lt hy₁)
  have hy₀_lt_N' : (y₀ : ℕ∞) < subLength N (y₁ - y₀) := by
    rw [lt_subLength_iff hk]
    have heq : y₀ + (y₁ - y₀) = y₁ := by omega
    simpa [heq] using hy₁
  have hy₀_lt_N : (y₀ : ℕ∞) < N := lt_trans (WithTop.coe_lt_coe.mpr hy₀₁) hy₁
  obtain ⟨y, hypos, hyN, hmem⟩ := hfeat
  rcases lt_trichotomy y y₀ with hlt | hyEq | hgt
  · have hyN' : (y : ℕ∞) < subLength N (y₁ - y₀) :=
      lt_trans (WithTop.coe_lt_coe.mpr hlt) hy₀_lt_N'
    refine ⟨y, hypos, hyN', ?_⟩
    rw [label_contract, contractMap_of_right_lt hlt]
    exact hmem
  · subst hyEq
    refine ⟨y, hypos, hy₀_lt_N', ?_⟩
    rw [label_contract]
    have hfm := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
      (p := ⟨0, y, hypos, hy₀_lt_N'⟩) hypos le_rfl
    have heq : contractMap y y₁ hy₀₁ hy₁ f₀ ⟨0, y, hypos, hy₀_lt_N'⟩ =
        ⟨(f₀ 0 hypos).1, y₁, (f₀ 0 hypos).2, hy₁⟩ := by
      ext
      · exact hfm.1
      · rw [hfm.2]; dsimp; omega
    rw [heq, ← hf₀ 0 hypos]
    exact hmem
  · let p : Interval N := ⟨0, y, hypos, hyN⟩
    let q : Interval N := ⟨0, y₀, hy₀, hy₀_lt_N⟩
    have hBpq : Interval.RelB p q := ⟨rfl, hgt⟩
    have hobs : φ.normNeg ∈ (G.label p).obs := Atom.mem_obs.mpr ⟨normNeg_mem_closure φ, hmem⟩
    have hreq : φ.normNeg ∈ (G.label q).req .BBar :=
      Atom.depB_obs_subset_reqBBar (G.consistentB p q hBpq) hobs
    let q' : Interval (subLength N (y₁ - y₀)) := ⟨0, y₀, hy₀, hy₀_lt_N'⟩
    have hfm := contractMap_of_left_lt_le_right (f₀ := f₀) (hy₀₁ := hy₀₁) (hy₁ := hy₁)
      (p := q') hy₀ le_rfl
    have heq : contractMap y₀ y₁ hy₀₁ hy₁ f₀ q' = ⟨(f₀ 0 hy₀).1, y₁, (f₀ 0 hy₀).2, hy₁⟩ := by
      ext
      · exact hfm.1
      · rw [hfm.2]; dsimp [q']; omega
    have hL'q' : (G.contract y₀ y₁ hy₀₁ hy₁ f₀ hf₀).label q' = G.label q := by
      rw [label_contract, heq, ← hf₀ 0 hy₀]
    have hreq' : φ.normNeg ∈ ((G.contract y₀ y₁ hy₀₁ hy₁ f₀ hf₀).label q').req .BBar := by
      rw [hL'q']
      exact hreq
    obtain ⟨r, ⟨hrL, hrR⟩, hrobs⟩ :=
      (G.contract y₀ y₁ hy₀₁ hy₁ f₀ hf₀).fulfilling q' .BBar φ.normNeg hreq'
    dsimp [q'] at hrL hrR
    refine ⟨r.right, by omega, r.right_lt, ?_⟩
    have hreq_int :
        (⟨0, r.right, by omega, r.right_lt⟩ : Interval (subLength N (y₁ - y₀))) = r := by
      ext
      · exact hrL
      · rfl
    rw [hreq_int]
    exact (Atom.mem_obs.mp hrobs).2

/-- **Lemma `lemma:contraction_finite`** (Section 3.1):
Let `𝒢` be a finite compass structure of length `N` featuring `φ`. If there exist two rows
`0 < y₀ < y₁ < N` in `𝒢` such that `𝒮hading_𝒢(y₀) ⊆ 𝒮hading_𝒢(y₁)`, then there exists a compass
structure `𝒢'` of length `N' < N` that features `φ`. -/
theorem contraction_finite {φ : Formula α} {N : ℕ} (G : CompassStructure φ (N : ℕ∞))
    (hfeat : G.Features φ) {y₀ y₁ : ℕ} (hy₀ : 0 < y₀) (hy₀₁ : y₀ < y₁) (hy₁ : y₁ < N)
    (hsub : G.shading y₀ (WithTop.coe_lt_coe.mpr (lt_trans hy₀₁ hy₁)) ⊆
      G.shading y₁ (WithTop.coe_lt_coe.mpr hy₁)) :
    ∃ (N' : ℕ), N' < N ∧ ∃ G' : CompassStructure φ (N' : ℕ∞), G'.Features φ := by
  obtain ⟨p, hp⟩ := (G.features_iff φ).mp hfeat
  by_cases hpx : 0 < p.left
  · have hpL : p.left ≤ N := le_of_lt (WithTop.coe_lt_coe.mp p.left_lt)
    let G' := G.shiftLeft p.left (WithTop.coe_le_coe.mpr hpL)
    refine ⟨N - p.left, by omega, G', ?_⟩
    have hrN' : p.right - p.left < N - p.left := by
      have := WithTop.coe_lt_coe.mp p.right_lt
      have := p.lt
      omega
    refine (G'.features_iff φ).mpr
      ⟨⟨0, p.right - p.left, Nat.sub_pos_of_lt p.lt, WithTop.coe_lt_coe.mpr hrN'⟩, ?_⟩
    have heq : (⟨0 + p.left, p.right - p.left + p.left,
        Nat.add_lt_add_right (Nat.sub_pos_of_lt p.lt) p.left,
        (lt_subLength_iff (WithTop.coe_le_coe.mpr hpL)).mp (WithTop.coe_lt_coe.mpr hrN')⟩ :
        Interval (N : ℕ∞)) = p := by
      ext <;> dsimp <;> have := p.lt <;> omega
    change φ.normNeg ∈ (G.label ⟨0 + p.left, p.right - p.left + p.left,
      Nat.add_lt_add_right (Nat.sub_pos_of_lt p.lt) p.left,
      (lt_subLength_iff (WithTop.coe_le_coe.mpr hpL)).mp (WithTop.coe_lt_coe.mpr hrN')⟩).formulas
    rw [heq]
    exact hp
  · have hpx0 : p.left = 0 := by omega
    have hfeat0 : G.FeaturesAtZero φ := by
      refine ⟨p.right, by have := p.lt; omega, p.right_lt, ?_⟩
      have heq : (⟨0, p.right, by have := p.lt; omega, p.right_lt⟩ : Interval (N : ℕ∞)) = p := by
        ext <;> [exact hpx0.symm; rfl]
      simpa [heq] using hp
    have hex : ∀ (x : ℕ) (hx : x < y₀),
        ∃ x' : { x' : ℕ // x' < y₁ },
          G.label ⟨x, y₀, hx, WithTop.coe_lt_coe.mpr (lt_trans hy₀₁ hy₁)⟩ =
          G.label ⟨x'.1, y₁, x'.2, WithTop.coe_lt_coe.mpr hy₁⟩ := by
      intro x hx
      have hmem : G.label ⟨x, y₀, hx, WithTop.coe_lt_coe.mpr (lt_trans hy₀₁ hy₁)⟩ ∈
          G.shading y₀ (WithTop.coe_lt_coe.mpr (lt_trans hy₀₁ hy₁)) :=
        (mem_shading_iff G _).mpr ⟨x, hx, rfl⟩
      obtain ⟨x', hx', hlab⟩ := (mem_shading_iff G _).mp (hsub hmem)
      exact ⟨⟨x', hx'⟩, hlab.symm⟩
    choose f₀ hf₀ using hex
    let G' := G.contract y₀ y₁ hy₀₁ (WithTop.coe_lt_coe.mpr hy₁) f₀ hf₀
    refine ⟨N - (y₁ - y₀), by omega, G', ?_⟩
    exact features_of_featuresAtZero
      (featuresAtZero_contract G y₀ y₁ hy₀ hy₀₁ (WithTop.coe_lt_coe.mpr hy₁) f₀ hf₀ hfeat0)

end CompassStructure

/-- **Theorem `th:contraction_finite`** (Section 3.1):
An `ABB`-formula `φ` is satisfied by some finite interval structure if and only if it is featured
by some compass structure of length `N ≤ 2 ^ (2 ^ (7 * |φ|))` (where `|φ| = φ.subformulaCount`). -/
theorem small_model_finite (φ : Formula α) :
    SatisfiableFinite φ ↔
    ∃ (N : ℕ), N ≤ 2 ^ (2 ^ (7 * φ.subformulaCount)) ∧
      ∃ G : CompassStructure φ (N : ℕ∞), G.Features φ := by
  classical
  constructor
  · intro hsat
    have hex : ∃ N : ℕ, ∃ G : CompassStructure φ (N : ℕ∞), G.Features φ :=
      (CompassStructure.compassStructure_iff_satisfiableFinite φ).mp hsat
    let N := Nat.find hex
    have hN : ∃ G : CompassStructure φ (N : ℕ∞), G.Features φ := Nat.find_spec hex
    obtain ⟨G, hG⟩ := hN
    refine ⟨N, ?_, G, hG⟩
    by_contra hgt
    push Not at hgt
    let nonEmptyShadings : Finset (Finset (Atom φ)) :=
      (Finset.univ : Finset (Atom φ)).powerset.erase ∅
    have hcard_sh : nonEmptyShadings.card < N - 1 := by
      have hcard_eq : nonEmptyShadings.card = 2 ^ Fintype.card (Atom φ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
          Finset.card_powerset, Finset.card_univ]
      have h2 := Atom.card_atom_le φ
      have h3 : 2 ^ Fintype.card (Atom φ) ≤ 2 ^ (2 ^ (7 * φ.subformulaCount)) :=
        Nat.pow_le_pow_right (by omega) h2
      have hpos : 1 ≤ 2 ^ (2 ^ (7 * φ.subformulaCount)) := Nat.one_le_two_pow
      omega
    let sh : Fin (N - 1) → { s : Finset (Atom φ) // s ∈ nonEmptyShadings } := fun i =>
      ⟨G.shading (i.1 + 1) (WithTop.coe_lt_coe.mpr (by omega)), by
        rw [Finset.mem_erase, Finset.mem_powerset]
        exact ⟨Finset.Nonempty.ne_empty
          (G.shading_nonempty (by omega) (WithTop.coe_lt_coe.mpr (by omega))),
          Finset.subset_univ _⟩⟩
    have hlt_card :
        Fintype.card { s : Finset (Atom φ) // s ∈ nonEmptyShadings } <
          Fintype.card (Fin (N - 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hcard_sh
    obtain ⟨i, j, hij, hsheq⟩ := Fintype.exists_ne_map_eq_of_card_lt sh hlt_card
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hij)
    have hcontr : ∃ N' < N, ∃ G' : CompassStructure φ (N' : ℕ∞), G'.Features φ := by
      have hval : G.shading (i.1 + 1) (WithTop.coe_lt_coe.mpr (by omega)) =
          G.shading (j.1 + 1) (WithTop.coe_lt_coe.mpr (by omega)) :=
        congrArg Subtype.val hsheq
      rcases hlt_or with hlt | hlt
      · exact G.contraction_finite hG (by omega) (by omega) (by omega) hval.subset
      · exact G.contraction_finite hG (by omega) (by omega) (by omega) hval.symm.subset
    obtain ⟨N', hN'lt, G', hG'⟩ := hcontr
    exact Nat.find_min hex hN'lt ⟨G', hG'⟩
  · rintro ⟨N, _, G, hG⟩
    exact (CompassStructure.compassStructure_iff_satisfiableFinite φ).mpr ⟨N, G, hG⟩

/-- Syntax-tree size version of Theorem `th:contraction_finite`. -/
theorem small_model_finite_size (φ : Formula α) :
    SatisfiableFinite φ ↔
    ∃ (N : ℕ), N ≤ 2 ^ (2 ^ (7 * φ.size)) ∧
      ∃ G : CompassStructure φ (N : ℕ∞), G.Features φ := by
  rw [small_model_finite]
  constructor
  · rintro ⟨N, hN, G, hG⟩
    refine ⟨N, hN.trans ?_, G, hG⟩
    exact Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 7 (Formula.subformulaCount_le_size φ)))
  · rintro ⟨N, _, G, hG⟩
    exact (small_model_finite φ).mp
      ((CompassStructure.compassStructure_iff_satisfiableFinite φ).mpr ⟨N, G, hG⟩)

end Papers.arxiv_0912_3429
