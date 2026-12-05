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

public import Papers.arxiv_0912_3429.FiniteModel

/-!
# Functional Shading Runs for `ABB` Compass Structures

This module defines the functional row-by-row shading transition system underlying both the
periodic small-model theorem (Section 3.2) and the EXPSPACE decision procedure (Section 4) of
Montanari, Puppis, Sala, and Sciavicco (`arXiv:0912.3429`).

## Main definitions

* `Papers.arxiv_0912_3429.ShadingStep`: local consistency and one-step fulfillment between two
  contiguous row shadings `S` and `S'` via a corner atom `fNew` and alignment map `g`.
* `Papers.arxiv_0912_3429.iterateAlign`: iterating vertical alignment maps `g y` along a column.
* `Papers.arxiv_0912_3429.LiveShadingRun`: infinite functional shading runs, with reconstruction
  `toCompassStructure`, extraction `ofCompassStructure`, and splicing `splice`.
* `Papers.arxiv_0912_3429.FiniteShadingRun`: finite functional shading runs.
* `Papers.arxiv_0912_3429.InfiniteShadingLasso`: finite periodic functional shading lassos.

## Main results

* `Papers.arxiv_0912_3429.LiveShadingRun.ofCompassStructure_isLive_and_featuresZero`: every
  infinite compass structure featuring `φ` at column `0` yields a live functional shading run
  featuring `φ` on column `0`.
* `Papers.arxiv_0912_3429.satisfiableFinite_iff_exists_finiteShadingRun`: exact finite
  functional shading characterization of `SatisfiableFinite`.

## References

* A. Montanari, G. Puppis, P. Sala, G. Sciavicco, *Decidability of the interval temporal logic
  `ABBar` over the natural numbers*, STACS 2010, pp. 597–608 (`arXiv:0912.3429`).
-/

public section

namespace Papers.arxiv_0912_3429

variable {α : Type*} [DecidableEq α]

/-- Iterating row-to-row alignment functions `g y` for `k` steps starting at row `y`. -/
@[expose]
def iterateAlign {φ : Formula α} (g : ℕ → Atom φ → Atom φ) (y : ℕ) :
    ℕ → Atom φ → Atom φ
  | 0, F => F
  | k + 1, F => g (y + k) (iterateAlign g y k F)

@[simp]
theorem iterateAlign_zero {φ : Formula α} (g : ℕ → Atom φ → Atom φ) (y : ℕ) (F : Atom φ) :
    iterateAlign g y 0 F = F := rfl

@[simp]
theorem iterateAlign_succ {φ : Formula α} (g : ℕ → Atom φ → Atom φ) (y k : ℕ) (F : Atom φ) :
    iterateAlign g y (k + 1) F = g (y + k) (iterateAlign g y k F) := rfl

theorem iterateAlign_add {φ : Formula α} (g : ℕ → Atom φ → Atom φ) (y k₁ k₂ : ℕ) (F : Atom φ) :
    iterateAlign g y (k₁ + k₂) F = iterateAlign g (y + k₁) k₂ (iterateAlign g y k₁ F) := by
  induction k₂ with
  | zero => rfl
  | succ k₂ ih =>
    rw [← Nat.add_assoc, iterateAlign_succ, ih, iterateAlign_succ, Nat.add_assoc]

/-- Local consistency and one-step fulfillment between contiguous row shadings `S` and `S'`
via a new corner atom `fNew` and alignment function `g : Atom φ → Atom φ` (Section 4). -/
def ShadingStep {φ : Formula α} (S S' : Finset (Atom φ)) (fNew : Atom φ)
    (g : Atom φ → Atom φ) : Prop :=
  fNew.req .B = ∅ ∧
  S' = insert fNew (S.image g) ∧
  ∀ F ∈ S,
    Atom.DepB (g F) F ∧
    Atom.DepA F fNew ∧
    (g F).req .B ⊆ F.obs ∪ F.req .B ∧
    F.req .BBar ⊆ (g F).obs ∪ (g F).req .BBar

theorem shadingStep_iff {φ : Formula α} {S S' : Finset (Atom φ)} {fNew : Atom φ}
    {g : Atom φ → Atom φ} :
    ShadingStep S S' fNew g ↔
      fNew.req .B = ∅ ∧
      S' = insert fNew (S.image g) ∧
      ∀ F ∈ S,
        Atom.DepB (g F) F ∧
        Atom.DepA F fNew ∧
        (g F).req .B ⊆ F.obs ∪ F.req .B ∧
        F.req .BBar ⊆ (g F).obs ∪ (g F).req .BBar := Iff.rfl

/-- An infinite functional shading run with row shadings `S y` (for `y ≥ 1`), corner atoms
`fNew y` (`(y, y + 1)`), and vertical alignment maps `g y : S y → S (y + 1)`. -/
structure LiveShadingRun (φ : Formula α) where
  /-- Initial atom `ℒ(0, 1)`. -/
  initAtom : Atom φ
  /-- Initial atom has no `B`-requests. -/
  initAtom_reqB : initAtom.req .B = ∅
  /-- Shading of row `y` (meaningful for `y ≥ 1`). -/
  S : ℕ → Finset (Atom φ)
  /-- Row 1 shading is `{initAtom}`. -/
  S_one : S 1 = {initAtom}
  /-- Corner atom `ℒ(y, y + 1)` for `y ≥ 1`. -/
  fNew : ℕ → Atom φ
  /-- Vertical alignment function `g y` from row `y` to row `y + 1` (`y ≥ 1`). -/
  g : ℕ → Atom φ → Atom φ
  /-- Every contiguous row transition `y → y + 1` (`y ≥ 1`) is a valid `ShadingStep`. -/
  step : ∀ y, 1 ≤ y → ShadingStep (S y) (S (y + 1)) (fNew y) (g y)

namespace LiveShadingRun

/-- Orbit of an atom `F` starting at row `y` after `k` steps (landing at row `y + k`). -/
@[expose]
def orbit {φ : Formula α} (R : LiveShadingRun φ) (y k : ℕ) (F : Atom φ) : Atom φ :=
  iterateAlign R.g y k F

@[simp]
theorem orbit_zero {φ : Formula α} (R : LiveShadingRun φ) (y : ℕ) (F : Atom φ) :
    R.orbit y 0 F = F := rfl

@[simp]
theorem orbit_succ {φ : Formula α} (R : LiveShadingRun φ) (y k : ℕ) (F : Atom φ) :
    R.orbit y (k + 1) F = R.g (y + k) (R.orbit y k F) := rfl

theorem orbit_add {φ : Formula α} (R : LiveShadingRun φ) (y k₁ k₂ : ℕ) (F : Atom φ) :
    R.orbit y (k₁ + k₂) F = R.orbit (y + k₁) k₂ (R.orbit y k₁ F) :=
  iterateAlign_add R.g y k₁ k₂ F

theorem orbit_mem_S {φ : Formula α} (R : LiveShadingRun φ) {y : ℕ} (hy : 1 ≤ y)
    {F : Atom φ} (hF : F ∈ R.S y) : ∀ k, R.orbit y k F ∈ R.S (y + k)
  | 0 => hF
  | k + 1 => by
    have hprev := R.orbit_mem_S hy hF k
    have hst := (shadingStep_iff.mp (R.step (y + k) (by omega))).2.1
    rw [← Nat.add_assoc, hst]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hprev)

theorem S_nonempty {φ : Formula α} (R : LiveShadingRun φ) {y : ℕ} (hy : 1 ≤ y) :
    (R.S y).Nonempty := by
  obtain ⟨k, rfl⟩ : ∃ k, y = 1 + k := ⟨y - 1, by omega⟩
  exact ⟨R.orbit 1 k R.initAtom, R.orbit_mem_S le_rfl (by rw [R.S_one]; simp) k⟩

theorem depB_orbit_succ {φ : Formula α} (R : LiveShadingRun φ) {y : ℕ} (hy : 1 ≤ y)
    {F : Atom φ} (hF : F ∈ R.S y) (k : ℕ) :
    Atom.DepB (R.orbit y (k + 1) F) (R.orbit y k F) := by
  have hmem := R.orbit_mem_S hy hF k
  exact ((shadingStep_iff.mp (R.step (y + k) (by omega))).2.2 _ hmem).1

theorem depB_orbit {φ : Formula α} (R : LiveShadingRun φ) {y : ℕ} (hy : 1 ≤ y)
    {F : Atom φ} (hF : F ∈ R.S y) :
    ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → Atom.DepB (R.orbit y k₂ F) (R.orbit y k₁ F) := by
  intro k₁ k₂ hlt
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
  induction d with
  | zero => exact R.depB_orbit_succ hy hF k₁
  | succ d ih =>
    have hstep := R.depB_orbit_succ hy hF (k₁ + d + 1)
    have heq : k₁ + (d + 1 + 1) = (k₁ + d + 1) + 1 := by omega
    rw [heq]
    exact Atom.depB_trans hstep (ih (by omega))

theorem reqBBar_orbit_or_obs {φ : Formula α} (R : LiveShadingRun φ) {y : ℕ} (hy : 1 ≤ y)
    {F : Atom φ} (hF : F ∈ R.S y) {ψ : Formula α} (hψ : ψ ∈ F.req .BBar) :
    ∀ k, (∃ j, 1 ≤ j ∧ j ≤ k ∧ ψ ∈ (R.orbit y j F).obs) ∨
      ψ ∈ (R.orbit y k F).req .BBar
  | 0 => Or.inr hψ
  | k + 1 => by
    rcases R.reqBBar_orbit_or_obs hy hF hψ k with ⟨j, hj1, hjk, hobs⟩ | hreq
    · exact Or.inl ⟨j, hj1, by omega, hobs⟩
    · have hmem := R.orbit_mem_S hy hF k
      have hpres := ((shadingStep_iff.mp (R.step (y + k) (by omega))).2.2 _ hmem).2.2.2 hreq
      rcases Finset.mem_union.mp hpres with hobs | hreq'
      · exact Or.inl ⟨k + 1, by omega, le_rfl, hobs⟩
      · exact Or.inr hreq'

/-- Liveness of an infinite functional shading run: every `B̄`-request on every atom in `S y`
(`y ≥ 1`) is fulfilled strictly later along its orbit. -/
def IsLive {φ : Formula α} (R : LiveShadingRun φ) : Prop :=
  ∀ (y : ℕ), 1 ≤ y → ∀ F ∈ R.S y, ∀ ψ ∈ F.req .BBar,
    ∃ k ≥ 1, ψ ∈ (R.orbit y k F).obs

theorem isLive_iff {φ : Formula α} (R : LiveShadingRun φ) :
    R.IsLive ↔ ∀ (y : ℕ), 1 ≤ y → ∀ F ∈ R.S y, ∀ ψ ∈ F.req .BBar,
      ∃ k ≥ 1, ψ ∈ (R.orbit y k F).obs := Iff.rfl

/-- `R` features `φ` on column `0` if `φ.normNeg` belongs to the orbit of `initAtom`. -/
def FeaturesZero {φ : Formula α} (R : LiveShadingRun φ) : Prop :=
  ∃ k : ℕ, φ.normNeg ∈ (R.orbit 1 k R.initAtom).formulas

theorem featuresZero_iff {φ : Formula α} (R : LiveShadingRun φ) :
    R.FeaturesZero ↔ ∃ k : ℕ, φ.normNeg ∈ (R.orbit 1 k R.initAtom).formulas := Iff.rfl

/-- Reconstructed label `ℒ_R(x, y)` for `x < y` from a functional shading run `R`. -/
def labelAt {φ : Formula α} (R : LiveShadingRun φ) (x y : ℕ) : Atom φ :=
  if x = 0 then
    R.orbit 1 (y - 1) R.initAtom
  else
    R.orbit (x + 1) (y - (x + 1)) (R.fNew x)

theorem labelAt_zero_one {φ : Formula α} (R : LiveShadingRun φ) :
    R.labelAt 0 1 = R.initAtom := by
  simp [labelAt]

theorem labelAt_corner {φ : Formula α} (R : LiveShadingRun φ) {x : ℕ} (hx : 1 ≤ x) :
    R.labelAt x (x + 1) = R.fNew x := by
  have hx0 : x ≠ 0 := by omega
  simp [labelAt, hx0]

theorem labelAt_succ {φ : Formula α} (R : LiveShadingRun φ) {x y : ℕ} (hxy : x < y) :
    R.labelAt x (y + 1) = R.g y (R.labelAt x y) := by
  by_cases hx : x = 0
  · subst hx
    have h1 : y + 1 - 1 = (y - 1) + 1 := by omega
    have h2 : 1 + (y - 1) = y := by omega
    simp only [labelAt, ↓reduceIte, h1, orbit_succ, h2]
  · have h1 : y + 1 - (x + 1) = (y - (x + 1)) + 1 := by omega
    have h2 : (x + 1) + (y - (x + 1)) = y := by omega
    simp only [labelAt, hx, ↓reduceIte, h1, orbit_succ, h2]

theorem labelAt_mem_S {φ : Formula α} (R : LiveShadingRun φ) {x y : ℕ} (hxy : x < y) :
    R.labelAt x y ∈ R.S y := by
  by_cases hx : x = 0
  · subst hx
    have h1 : 1 + (y - 1) = y := by omega
    have hinit : R.initAtom ∈ R.S 1 := by rw [R.S_one]; exact Finset.mem_singleton_self _
    have hmem := R.orbit_mem_S le_rfl hinit (y - 1)
    simpa [labelAt, h1] using hmem
  · have h1 : (x + 1) + (y - (x + 1)) = y := by omega
    have hst := (shadingStep_iff.mp (R.step x (by omega))).2.1
    have hfmem : R.fNew x ∈ R.S (x + 1) := by rw [hst]; exact Finset.mem_insert_self _ _
    have hmem := R.orbit_mem_S (by omega) hfmem (y - (x + 1))
    simpa [labelAt, hx, h1] using hmem

theorem labelAt_add {φ : Formula α} (R : LiveShadingRun φ) {x y : ℕ} (hxy : x < y) (k : ℕ) :
    R.labelAt x (y + k) = R.orbit y k (R.labelAt x y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, R.labelAt_succ (by omega), ih, orbit_succ]

/-- Every atom in `R.S y` (`y ≥ 1`) appears as `R.labelAt x y` for some `x < y`. -/
theorem exists_labelAt_eq_of_mem_S {φ : Formula α} (R : LiveShadingRun φ) :
    ∀ {y : ℕ}, 1 ≤ y → ∀ F ∈ R.S y, ∃ x < y, R.labelAt x y = F := by
  intro y hy
  obtain ⟨k, rfl⟩ : ∃ k, y = 1 + k := ⟨y - 1, by omega⟩
  induction k with
  | zero =>
    intro F hF
    rw [Nat.add_zero, R.S_one, Finset.mem_singleton] at hF
    exact ⟨0, by omega, by rw [R.labelAt_zero_one, hF]⟩
  | succ k ih =>
    intro F hF
    have hst := (shadingStep_iff.mp (R.step (1 + k) (by omega))).2.1
    rw [← Nat.add_assoc, hst, Finset.mem_insert, Finset.mem_image] at hF
    rcases hF with rfl | ⟨F₀, hF₀, rfl⟩
    · exact ⟨1 + k, by omega, R.labelAt_corner (by omega)⟩
    · obtain ⟨x, hx, rfl⟩ := ih (by omega) F₀ hF₀
      exact ⟨x, by omega, R.labelAt_succ hx⟩

/-- Reconstruct a genuine infinite `φ`-compass structure from any live functional shading run. -/
def toCompassStructure {φ : Formula α} (R : LiveShadingRun φ) (hlive : R.IsLive) :
    CompassStructure φ (⊤ : ℕ∞) := by
  have hconsB : ∀ p q : Interval (⊤ : ℕ∞), Interval.RelB p q →
      Atom.DepB (R.labelAt p.left p.right) (R.labelAt q.left q.right) := by
    intro p q ⟨hL, hR⟩
    have hmem : R.labelAt q.left q.right ∈ R.S q.right := R.labelAt_mem_S q.lt
    have hpy : p.right = q.right + (p.right - q.right) := by omega
    rw [hL, hpy, R.labelAt_add q.lt (p.right - q.right)]
    exact R.depB_orbit (by have := q.lt; omega) hmem (k₁ := 0) (k₂ := p.right - q.right)
      (by omega)
  have hconsA : ∀ p q : Interval (⊤ : ℕ∞), Interval.RelA p q →
      Atom.DepA (R.labelAt p.left p.right) (R.labelAt q.left q.right) := by
    intro p q hA
    have hmem : R.labelAt p.left p.right ∈ R.S p.right := R.labelAt_mem_S p.lt
    have hcorner : Atom.DepA (R.labelAt p.left p.right) (R.labelAt p.right (p.right + 1)) := by
      rw [R.labelAt_corner (by have := p.lt; omega)]
      exact ((shadingStep_iff.mp (R.step p.right (by have := p.lt; omega))).2.2 _ hmem).2.1
    by_cases hq : q.right = p.right + 1
    · rw [← hA, hq]; exact hcorner
    · have hBq : Interval.RelB q (Interval.mkInf p.right (p.right + 1) (Nat.lt_succ_self _)) :=
        ⟨hA.symm, by have := q.lt; rw [← hA] at this; simp only [Interval.mkInf_right]; omega⟩
      exact Atom.entanglement hcorner (hconsB q _ hBq)
  have hfulB : ∀ (p : Interval (⊤ : ℕ∞)) (ψ : Formula α),
      ψ ∈ (R.labelAt p.left p.right).req .B →
      ∃ q : Interval (⊤ : ℕ∞), Interval.RelB p q ∧ ψ ∈ (R.labelAt q.left q.right).obs := by
    intro p ψ hψ
    suffices ∀ d (x : ℕ), ψ ∈ (R.labelAt x (x + 1 + d)).req .B →
        ∃ z, x < z ∧ z < x + 1 + d ∧ ψ ∈ (R.labelAt x z).obs by
      have heq : p.left + 1 + (p.right - p.left - 1) = p.right := by have := p.lt; omega
      obtain ⟨z, hxz, hzlt, hobs⟩ := this (p.right - p.left - 1) p.left (by simpa [heq] using hψ)
      exact ⟨Interval.mkInf p.left z hxz, ⟨rfl, by simp only [Interval.mkInf_right]; omega⟩, hobs⟩
    intro d
    induction d with
    | zero =>
      intro x hreq
      by_cases hx : x = 0
      · subst hx
        rw [Nat.zero_add, Nat.add_zero, R.labelAt_zero_one, R.initAtom_reqB] at hreq
        simp at hreq
      · rw [Nat.add_zero, R.labelAt_corner (by omega),
          (shadingStep_iff.mp (R.step x (by omega))).1] at hreq
        simp at hreq
    | succ d ih =>
      intro x hreq
      have hheq : x + 1 + (d + 1) = (x + 1 + d) + 1 := by omega
      rw [hheq, R.labelAt_succ (by omega)] at hreq
      have hmem := R.labelAt_mem_S (x := x) (y := x + 1 + d) (by omega)
      have hsub := ((shadingStep_iff.mp (R.step (x + 1 + d) (by omega))).2.2 _ hmem).2.2.1 hreq
      rcases Finset.mem_union.mp hsub with hobs | hreq'
      · exact ⟨x + 1 + d, by omega, by omega, hobs⟩
      · obtain ⟨z, hxz, hzlt, hobs⟩ := ih x hreq'
        exact ⟨z, hxz, by omega, hobs⟩
  have hfulBBar : ∀ (p : Interval (⊤ : ℕ∞)) (ψ : Formula α),
      ψ ∈ (R.labelAt p.left p.right).req .BBar →
      ∃ q : Interval (⊤ : ℕ∞), Interval.RelBBar p q ∧ ψ ∈ (R.labelAt q.left q.right).obs := by
    intro p ψ hψ
    have hmem := R.labelAt_mem_S p.lt
    obtain ⟨k, hk1, hobs⟩ := hlive p.right (by have := p.lt; omega) _ hmem ψ hψ
    rw [← R.labelAt_add p.lt k] at hobs
    exact ⟨Interval.mkInf p.left (p.right + k) (by have := p.lt; omega),
      ⟨rfl, by simp only [Interval.mkInf_right]; omega⟩, hobs⟩
  have hfulA : ∀ (p : Interval (⊤ : ℕ∞)) (ψ : Formula α),
      ψ ∈ (R.labelAt p.left p.right).req .A →
      ∃ q : Interval (⊤ : ℕ∞), Interval.RelA p q ∧ ψ ∈ (R.labelAt q.left q.right).obs := by
    intro p ψ hψ
    let p'' : Interval (⊤ : ℕ∞) := Interval.mkInf p.right (p.right + 1) (Nat.lt_succ_self _)
    have hA : (R.labelAt p.left p.right).req .A =
        (R.labelAt p''.left p''.right).obs ∪ (R.labelAt p''.left p''.right).req .B ∪
        (R.labelAt p''.left p''.right).req .BBar :=
      Atom.depA_iff.mp (hconsA p p'' rfl)
    have hnoB : (R.labelAt p''.left p''.right).req .B = ∅ := by
      simp only [p'', Interval.mkInf_left, Interval.mkInf_right]
      rw [R.labelAt_corner (by have := p.lt; omega)]
      exact (shadingStep_iff.mp (R.step p.right (by have := p.lt; omega))).1
    rw [hA, hnoB, Finset.union_empty] at hψ
    rcases Finset.mem_union.mp hψ with hobs | hbb
    · exact ⟨p'', rfl, hobs⟩
    · obtain ⟨q, ⟨hqL, _⟩, hqobs⟩ := hfulBBar p'' ψ hbb
      exact ⟨q, hqL, hqobs⟩
  exact {
    label := fun p => R.labelAt p.left p.right
    consistentA := hconsA
    consistentB := hconsB
    fulfilling := fun p Rrel ψ hψ => by
      cases Rrel with
      | A => exact hfulA p ψ hψ
      | B => exact hfulB p ψ hψ
      | BBar => exact hfulBBar p ψ hψ
  }

theorem label_toCompassStructure {φ : Formula α} (R : LiveShadingRun φ) (hlive : R.IsLive)
    (p : Interval (⊤ : ℕ∞)) :
    (R.toCompassStructure hlive).label p = R.labelAt p.left p.right := by
  rfl

/-- Extract a live functional shading run from an infinite compass structure `G` via `x_min`. -/
noncomputable def ofCompassStructure {φ : Formula α}
    (G : CompassStructure φ (⊤ : ℕ∞)) : LiveShadingRun φ := by
  classical
  let gFun : ℕ → Atom φ → Atom φ := fun y F =>
    if h : ∃ x, ∃ hxy : x < y, G.label (Interval.mkInf x y hxy) = F then
      G.label (Interval.mkInf (Nat.find h) (y + 1) (Nat.lt_succ_of_lt (Nat.find_spec h).1))
    else
      G.label (Interval.mkInf 0 (y + 1) (Nat.succ_pos y))
  let fNewFun : ℕ → Atom φ := fun y =>
    G.label (Interval.mkInf y (y + 1) (Nat.lt_succ_self y))
  let SFun : ℕ → Finset (Atom φ) :=
    Nat.rec ∅ fun n prev =>
      if n = 0 then {G.label (Interval.mkInf 0 1 Nat.zero_lt_one)}
      else insert (fNewFun n) (prev.image (gFun n))
  have hS_one : SFun 1 = {G.label (Interval.mkInf 0 1 Nat.zero_lt_one)} := rfl
  have hS_succ : ∀ y, 1 ≤ y → SFun (y + 1) = insert (fNewFun y) ((SFun y).image (gFun y)) := by
    intro y hy
    have hy0 : y ≠ 0 := by omega
    change (if y = 0 then _ else insert (fNewFun y) ((SFun y).image (gFun y))) = _
    simp [hy0]
  have hS_sub : ∀ y, 1 ≤ y → SFun y ⊆ G.shading y (ENat.natCast_lt_top y) := by
    intro y hy
    obtain ⟨k, rfl⟩ : ∃ k, y = 1 + k := ⟨y - 1, by omega⟩
    induction k with
    | zero =>
      intro F hF
      rw [Nat.add_zero, hS_one, Finset.mem_singleton] at hF
      subst hF
      exact (CompassStructure.mem_shading_iff G _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
    | succ k ih =>
      intro F hF
      rw [← Nat.add_assoc, hS_succ (1 + k) (by omega), Finset.mem_insert, Finset.mem_image] at hF
      rcases hF with rfl | ⟨F₀, hF₀, rfl⟩
      · exact (CompassStructure.mem_shading_iff G _).mpr ⟨1 + k, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨x₀, hx₀, hlab₀⟩ := (CompassStructure.mem_shading_iff G _).mp (ih (by omega) hF₀)
        have hex : ∃ x, ∃ hxy : x < 1 + k, G.label (Interval.mkInf x (1 + k) hxy) = F₀ :=
          ⟨x₀, hx₀, hlab₀⟩
        have hgeq : gFun (1 + k) F₀ =
            G.label (Interval.mkInf (Nat.find hex) (1 + k + 1)
              (Nat.lt_succ_of_lt (Nat.find_spec hex).1)) := by
          simp only [gFun, hex, ↓reduceDIte]
        rw [hgeq]
        exact (CompassStructure.mem_shading_iff G _).mpr
          ⟨Nat.find hex, Nat.lt_succ_of_lt (Nat.find_spec hex).1, rfl⟩
  exact {
    initAtom := G.label (Interval.mkInf 0 1 Nat.zero_lt_one)
    initAtom_reqB := G.reqB_eq_empty_of_succ (ENat.natCast_lt_top 1)
    S := SFun
    S_one := hS_one
    fNew := fNewFun
    g := gFun
    step := by
      intro y hy
      refine (shadingStep_iff).mpr ⟨G.reqB_eq_empty_of_succ (ENat.natCast_lt_top (y + 1)),
        hS_succ y hy, fun F hF => ?_⟩
      obtain ⟨x₀, hx₀, hlab₀⟩ := (CompassStructure.mem_shading_iff G _).mp (hS_sub y hy hF)
      have hex : ∃ x, ∃ hxy : x < y, G.label (Interval.mkInf x y hxy) = F := ⟨x₀, hx₀, hlab₀⟩
      let xm := Nat.find hex
      have hxm_lt : xm < y := (Nat.find_spec hex).1
      have hxm_lab : G.label (Interval.mkInf xm y hxm_lt) = F := (Nat.find_spec hex).2
      have hg_eq : gFun y F =
          G.label (Interval.mkInf xm (y + 1) (Nat.lt_succ_of_lt hxm_lt)) := by
        simp only [gFun, hex, ↓reduceDIte, xm]
      rw [hg_eq, ← hxm_lab]
      refine ⟨G.consistentB _ _ ⟨rfl, Nat.lt_succ_self y⟩,
        G.consistentA _ _ rfl, ?_, ?_⟩
      · intro ψ hψ
        obtain ⟨q, ⟨hqL, hqR⟩, hqobs⟩ := G.fulfilling _ .B ψ hψ
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hqL hqR
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hqR) with hlt | heq
        · refine Finset.mem_union_right _ ?_
          exact Atom.depB_obs_subset_reqB (G.consistentB (Interval.mkInf xm y hxm_lt) q
            ⟨hqL, hlt⟩) hqobs
        · refine Finset.mem_union_left _ ?_
          have hqeq : q = Interval.mkInf xm y hxm_lt := by
            ext <;> simp only [Interval.mkInf_left, Interval.mkInf_right] <;>
              [exact hqL.symm; exact heq]
          exact hqeq ▸ hqobs
      · intro ψ hψ
        obtain ⟨q, ⟨hqL, hqR⟩, hqobs⟩ := G.fulfilling _ .BBar ψ hψ
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hqL hqR
        rcases lt_or_eq_of_le (Nat.succ_le_of_lt hqR) with hgt | heq
        · refine Finset.mem_union_right _ ?_
          exact Atom.depB_obs_subset_reqBBar
            (G.consistentB q (Interval.mkInf xm (y + 1) (Nat.lt_succ_of_lt hxm_lt))
              ⟨hqL.symm, hgt⟩) hqobs
        · refine Finset.mem_union_left _ ?_
          have hqeq : q = Interval.mkInf xm (y + 1) (Nat.lt_succ_of_lt hxm_lt) := by
            ext <;> simp only [Interval.mkInf_left, Interval.mkInf_right] <;>
              [exact hqL.symm; exact heq.symm]
          exact hqeq ▸ hqobs
  }

/-- `ofCompassStructure G` is live (via descending `x_min` stabilization) and preserves
column `0`. -/
theorem ofCompassStructure_isLive_and_featuresZero {φ : Formula α}
    (G : CompassStructure φ (⊤ : ℕ∞)) (hfeat : G.FeaturesAtZero φ) :
    (ofCompassStructure G).IsLive ∧ (ofCompassStructure G).FeaturesZero := by
  classical
  let R := ofCompassStructure G
  have hstep_min : ∀ y (hy : 1 ≤ y) (F : Atom φ) (hF : F ∈ R.S y),
      ∃ x, ∃ hxy : x < y, G.label (Interval.mkInf x y hxy) = F ∧
        (∀ x', ∀ hx' : x' < x, G.label (Interval.mkInf x' y (lt_trans hx' hxy)) ≠ F) ∧
        R.g y F = G.label (Interval.mkInf x (y + 1) (Nat.lt_succ_of_lt hxy)) := by
    intro y hy F hF
    have hS_sub : ∀ y, 1 ≤ y → R.S y ⊆ G.shading y (ENat.natCast_lt_top y) := by
      intro y hy
      obtain ⟨k, rfl⟩ : ∃ k, y = 1 + k := ⟨y - 1, by omega⟩
      induction k with
      | zero =>
        intro A hA
        have hS1 : R.S 1 = {G.label (Interval.mkInf 0 1 Nat.zero_lt_one)} := R.S_one
        rw [Nat.add_zero, hS1, Finset.mem_singleton] at hA
        subst hA
        exact (CompassStructure.mem_shading_iff G _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
      | succ k ih =>
        intro A hA
        have hst := (shadingStep_iff.mp (R.step (1 + k) (by omega))).2.1
        rw [← Nat.add_assoc, hst, Finset.mem_insert, Finset.mem_image] at hA
        rcases hA with rfl | ⟨A₀, hA₀, rfl⟩
        · exact (CompassStructure.mem_shading_iff G _).mpr ⟨1 + k, Nat.lt_succ_self _, rfl⟩
        · obtain ⟨x₀, hx₀, hlab₀⟩ := (CompassStructure.mem_shading_iff G _).mp (ih (by omega) hA₀)
          have hex : ∃ x, ∃ hxy : x < 1 + k, G.label (Interval.mkInf x (1 + k) hxy) = A₀ :=
            ⟨x₀, hx₀, hlab₀⟩
          have hg : R.g (1 + k) A₀ =
              G.label (Interval.mkInf (Nat.find hex) (1 + k + 1)
                (Nat.lt_succ_of_lt (Nat.find_spec hex).1)) := by
            change (if h : ∃ x, ∃ hxy : x < 1 + k, G.label (Interval.mkInf x (1 + k) hxy) = A₀ then
              G.label (Interval.mkInf (Nat.find h) (1 + k + 1)
                (Nat.lt_succ_of_lt (Nat.find_spec h).1)) else _) = _
            simp only [hex, ↓reduceDIte]
          rw [hg]
          exact (CompassStructure.mem_shading_iff G _).mpr
            ⟨Nat.find hex, Nat.lt_succ_of_lt (Nat.find_spec hex).1, rfl⟩
    obtain ⟨x₀, hx₀, hlab₀⟩ := (CompassStructure.mem_shading_iff G _).mp (hS_sub y hy hF)
    have hex : ∃ x, ∃ hxy : x < y, G.label (Interval.mkInf x y hxy) = F := ⟨x₀, hx₀, hlab₀⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun x' hx' hEq => ?_, ?_⟩
    · exact Nat.find_min hex hx' ⟨lt_trans hx' (Nat.find_spec hex).1, hEq⟩
    · change (if h : ∃ x, ∃ hxy : x < y, G.label (Interval.mkInf x y hxy) = F then
        G.label (Interval.mkInf (Nat.find h) (y + 1)
          (Nat.lt_succ_of_lt (Nat.find_spec h).1)) else _) = _
      simp only [hex, ↓reduceDIte]
  constructor
  · intro y hy F hF ψ hψ
    have hdesc : ∀ (bound : ℕ) (y : ℕ) (hy : 1 ≤ y) (F : Atom φ) (hF : F ∈ R.S y)
        (x : ℕ) (hxy : x < y) (hlab : G.label (Interval.mkInf x y hxy) = F)
        (hxle : x ≤ bound) (hreq : ψ ∈ F.req .BBar),
        ∃ k ≥ 1, ψ ∈ (R.orbit y k F).obs := by
      intro bound
      induction bound with
      | zero =>
        intro y hy F hF x hxy hlab hx0 hreq
        have hx : x = 0 := by omega
        subst hx
        have horb0 : ∀ k, R.orbit y k F = G.label (Interval.mkInf 0 (y + k) (by omega)) := by
          intro k
          induction k with
          | zero => simpa using hlab.symm
          | succ k ih =>
            rw [orbit_succ, ih]
            have hmem := R.orbit_mem_S hy hF k
            rw [ih] at hmem
            obtain ⟨xm, hxm, _, hxmin, hgeq⟩ := hstep_min (y + k) (by omega) _ hmem
            have hxm0 : xm = 0 := by
              by_contra hne
              exact hxmin 0 (Nat.pos_of_ne_zero hne) rfl
            subst hxm0
            rw [hgeq]
            rfl
        rw [← hlab] at hreq
        obtain ⟨q, ⟨hqL, hqR⟩, hqobs⟩ := G.fulfilling (Interval.mkInf 0 y hxy) .BBar ψ hreq
        simp only [Interval.mkInf_left, Interval.mkInf_right] at hqL hqR
        refine ⟨q.right - y, by omega, ?_⟩
        rw [horb0 (q.right - y)]
        have hqeq : Interval.mkInf 0 (y + (q.right - y)) (by omega) = q := by
          ext <;> simp only [Interval.mkInf_left, Interval.mkInf_right] <;> [exact hqL; omega]
        rw [hqeq]
        exact hqobs
      | succ b ih =>
        intro y hy F hF x hxy hlab hxle hreq
        by_cases hxb : x ≤ b
        · exact ih y hy F hF x hxy hlab hxb hreq
        · have hx_eq : x = b + 1 := by omega
          subst hx_eq
          by_cases hdrop : ∃ k, ∃ x', ∃ _hx' : x' ≤ b,
              G.label (Interval.mkInf x' (y + k) (by omega)) = R.orbit y k F
          · let k₀ := Nat.find hdrop
            obtain ⟨x', hx'le, hx'lab⟩ := Nat.find_spec hdrop
            rcases R.reqBBar_orbit_or_obs hy hF hreq k₀ with ⟨j, hj1, _, hobs⟩ | hreq'
            · exact ⟨j, hj1, hobs⟩
            · obtain ⟨k₁, hk₁, hobs⟩ :=
                ih (y + k₀) (by omega) (R.orbit y k₀ F) (R.orbit_mem_S hy hF k₀)
                  x' (by omega) hx'lab hx'le hreq'
              refine ⟨k₀ + k₁, by omega, ?_⟩
              rw [orbit_add]
              exact hobs
          · have horb : ∀ k, R.orbit y k F =
                G.label (Interval.mkInf (b + 1) (y + k) (by omega)) := by
              intro k
              induction k with
              | zero => simpa using hlab.symm
              | succ k ihk =>
                rw [orbit_succ, ihk]
                have hmem := R.orbit_mem_S hy hF k
                rw [ihk] at hmem
                obtain ⟨xm, hxm, hxmlab, hxmin, hgeq⟩ := hstep_min (y + k) (by omega) _ hmem
                have hxm_ge : b + 1 ≤ xm := by
                  by_contra hlt
                  exact hdrop ⟨k, xm, by omega, hxmlab.trans ihk.symm⟩
                have hxm_le : xm ≤ b + 1 := by
                  by_contra hgt
                  exact hxmin (b + 1) (by omega) rfl
                have hxm_eq : xm = b + 1 := by omega
                subst hxm_eq
                rw [hgeq]
                rfl
            rw [← hlab] at hreq
            obtain ⟨q, ⟨hqL, hqR⟩, hqobs⟩ :=
              G.fulfilling (Interval.mkInf (b + 1) y hxy) .BBar ψ hreq
            simp only [Interval.mkInf_left, Interval.mkInf_right] at hqL hqR
            refine ⟨q.right - y, by omega, ?_⟩
            rw [horb (q.right - y)]
            have hqeq : Interval.mkInf (b + 1) (y + (q.right - y)) (by omega) = q := by
              ext <;> simp only [Interval.mkInf_left, Interval.mkInf_right] <;> [exact hqL; omega]
            rw [hqeq]
            exact hqobs
    obtain ⟨x, hxy, hlab, _, _⟩ := hstep_min y hy F hF
    exact hdesc x y hy F hF x hxy hlab le_rfl hψ
  · have horb0 : ∀ k, R.orbit 1 k R.initAtom = G.label (Interval.mkInf 0 (1 + k) (by omega)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [orbit_succ, ih]
        have hinit : R.initAtom ∈ R.S 1 := by rw [R.S_one]; exact Finset.mem_singleton_self _
        have hmem := R.orbit_mem_S le_rfl hinit k
        rw [ih] at hmem
        obtain ⟨xm, hxm, _, hxmin, hgeq⟩ := hstep_min (1 + k) (by omega) _ hmem
        have hxm0 : xm = 0 := by
          by_contra hne
          exact hxmin 0 (Nat.pos_of_ne_zero hne) rfl
        subst hxm0
        rw [hgeq]
        rfl
    obtain ⟨y, hy0, _, hmem⟩ := (G.featuresAtZero_iff (ψ := φ)).mp hfeat
    refine ⟨y - 1, ?_⟩
    rw [horb0 (y - 1)]
    have heq : (Interval.mkInf 0 (1 + (y - 1)) (by omega)) =
        ⟨0, y, hy0, ENat.natCast_lt_top y⟩ := by
      ext
      · rfl
      · simp only [Interval.mkInf_right]; omega
    rw [heq]
    exact hmem

/-- Splice out rows `[a, b)` (`1 ≤ a < b`) from a functional shading run when `R.S a = R.S b`. -/
def splice {φ : Formula α} (R : LiveShadingRun φ) (a b : ℕ)
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) : LiveShadingRun φ where
  initAtom := R.initAtom
  initAtom_reqB := R.initAtom_reqB
  S y := if y < a then R.S y else R.S (y + (b - a))
  S_one := by
    by_cases h1 : 1 < a
    · simp [h1, R.S_one]
    · have ha1 : a = 1 := by omega
      subst ha1
      have heq : 1 + (b - 1) = b := by omega
      simp [heq, ← hSab, R.S_one]
  fNew y := if y < a then R.fNew y else R.fNew (y + (b - a))
  g y := if y < a then R.g y else R.g (y + (b - a))
  step := by
    intro y hy
    by_cases hy1 : y + 1 < a
    · have hylt : y < a := by omega
      simp only [hylt, hy1, ↓reduceIte]
      exact R.step y hy
    · by_cases hylt : y < a
      · have hya : y + 1 = a := by omega
        have h1 : ¬ y + 1 < a := by omega
        have heq : y + 1 + (b - a) = b := by omega
        simp only [hylt, h1, ↓reduceIte, heq]
        rw [← hSab, ← hya]
        exact R.step y hy
      · have h1 : ¬ y + 1 < a := by omega
        have heq : y + 1 + (b - a) = y + (b - a) + 1 := by omega
        simp only [hylt, h1, ↓reduceIte, heq]
        exact R.step (y + (b - a)) (by omega)

theorem splice_S_of_lt {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (hy : y < a) :
    (R.splice a b ha hab hSab).S y = R.S y := by
  simp [splice, hy]

theorem splice_S_of_le {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (hy : a ≤ y) :
    (R.splice a b ha hab hSab).S y = R.S (y + (b - a)) := by
  have h : ¬ y < a := by omega
  simp [splice, h]

theorem splice_S_at_a {φ : Formula α} (R : LiveShadingRun φ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) :
    (R.splice a b ha hab hSab).S a = R.S a := by
  rw [splice_S_of_le R ha hab hSab le_rfl]
  have heq : a + (b - a) = b := by omega
  rw [heq, hSab]

theorem splice_fNew_of_lt {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (hy : y < a) :
    (R.splice a b ha hab hSab).fNew y = R.fNew y := by
  simp [splice, hy]

theorem splice_g_of_lt {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (hy : y < a) :
    (R.splice a b ha hab hSab).g y = R.g y := by
  simp [splice, hy]

theorem splice_g_of_le {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (hy : a ≤ y) :
    (R.splice a b ha hab hSab).g y = R.g (y + (b - a)) := by
  have h : ¬ y < a := by omega
  simp [splice, h]

theorem splice_orbit_of_le {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (hy : a ≤ y) (k : ℕ) (F : Atom φ) :
    (R.splice a b ha hab hSab).orbit y k F = R.orbit (y + (b - a)) k F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit_succ, orbit_succ, ih, splice_g_of_le R ha hab hSab (by omega)]
    have heq : y + k + (b - a) = y + (b - a) + k := by omega
    rw [heq]

theorem splice_orbit_of_add_le {φ : Formula α} (R : LiveShadingRun φ) {a b y : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (k : ℕ) (h : y + k ≤ a) (F : Atom φ) :
    (R.splice a b ha hab hSab).orbit y k F = R.orbit y k F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [orbit_succ, orbit_succ, ih (by omega), splice_g_of_lt R ha hab hSab (by omega)]

/-- Splicing preserves liveness. -/
theorem splice_isLive {φ : Formula α} (R : LiveShadingRun φ) (hlive : R.IsLive)
    {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) :
    (R.splice a b ha hab hSab).IsLive := by
  let R' := R.splice a b ha hab hSab
  intro y hy F hF ψ hψ
  by_cases hya : a ≤ y
  · have hF' : F ∈ R.S (y + (b - a)) := by simpa [R', splice_S_of_le R ha hab hSab hya] using hF
    obtain ⟨k, hk1, hobs⟩ := hlive (y + (b - a)) (by omega) F hF' ψ hψ
    exact ⟨k, hk1, by rw [splice_orbit_of_le R ha hab hSab hya]; exact hobs⟩
  · push Not at hya
    rcases R'.reqBBar_orbit_or_obs hy hF hψ (a - y) with ⟨j, hj1, _, hobs⟩ | hreq
    · exact ⟨j, hj1, hobs⟩
    · have hFa_mem : R'.orbit y (a - y) F ∈ R.S b := by
        have h1 := R'.orbit_mem_S hy hF (a - y)
        have h2 : y + (a - y) = a := by omega
        rw [h2, splice_S_of_le R ha hab hSab le_rfl] at h1
        have h3 : a + (b - a) = b := by omega
        simpa [h3] using h1
      obtain ⟨k, hk1, hobs⟩ := hlive b (by omega) _ hFa_mem ψ hreq
      refine ⟨(a - y) + k, by omega, ?_⟩
      rw [orbit_add]
      have h2 : y + (a - y) = a := by omega
      rw [h2, splice_orbit_of_le R ha hab hSab le_rfl]
      have h3 : a + (b - a) = b := by omega
      simpa [h3] using hobs

/-- Splicing preserves featuring `φ` on column `0`. -/
theorem splice_featuresZero {φ : Formula α} (R : LiveShadingRun φ) (hlive : R.IsLive)
    (hfeat : R.FeaturesZero) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) :
    (R.splice a b ha hab hSab).FeaturesZero := by
  let R' := R.splice a b ha hab hSab
  obtain ⟨k, hk⟩ := hfeat
  by_cases hka : 1 + k ≤ a
  · refine ⟨k, ?_⟩
    change φ.normNeg ∈ (R'.orbit 1 k R.initAtom).formulas
    rw [splice_orbit_of_add_le R ha hab hSab k hka]
    exact hk
  · push Not at hka
    have hinit : R.initAtom ∈ R.S 1 := by rw [R.S_one]; simp
    have hdep : Atom.DepB (R.orbit 1 k R.initAtom) (R.orbit 1 (a - 1) R.initAtom) :=
      R.depB_orbit le_rfl hinit (by omega)
    have hobs : φ.normNeg ∈ (R.orbit 1 k R.initAtom).obs :=
      Atom.mem_obs.mpr ⟨normNeg_mem_closure φ, hk⟩
    have hreq : φ.normNeg ∈ (R.orbit 1 (a - 1) R.initAtom).req .BBar :=
      Atom.depB_obs_subset_reqBBar hdep hobs
    have hinit' : R'.initAtom = R.initAtom := rfl
    have hinit'_mem : R.initAtom ∈ R'.S 1 := by
      rw [R'.S_one, hinit']; exact Finset.mem_singleton_self _
    have hmem_a : R'.orbit 1 (a - 1) R.initAtom ∈ R'.S a := by
      have h1 := R'.orbit_mem_S le_rfl hinit'_mem (a - 1)
      have h2 : 1 + (a - 1) = a := by omega
      simpa [h2] using h1
    have horb_eq : R'.orbit 1 (a - 1) R.initAtom = R.orbit 1 (a - 1) R.initAtom :=
      splice_orbit_of_add_le R ha hab hSab (a - 1) (by omega) R.initAtom
    rw [← horb_eq] at hreq
    obtain ⟨m, _, hobs'⟩ := (R.splice_isLive hlive ha hab hSab) a ha _ hmem_a φ.normNeg hreq
    refine ⟨(a - 1) + m, ?_⟩
    change φ.normNeg ∈ (R'.orbit 1 ((a - 1) + m) R.initAtom).formulas
    rw [orbit_add]
    have h2 : 1 + (a - 1) = a := by omega
    rw [h2]
    exact (Atom.mem_obs.mp hobs').2

/-- Infinitely-often shading predicate. -/
def InfOften {φ : Formula α} (R : LiveShadingRun φ) (S₀ : Finset (Atom φ)) : Prop :=
  ∀ n : ℕ, ∃ y ≥ n, R.S y = S₀

theorem infOften_iff {φ : Formula α} (R : LiveShadingRun φ) (S₀ : Finset (Atom φ)) :
    R.InfOften S₀ ↔ ∀ n : ℕ, ∃ y ≥ n, R.S y = S₀ := Iff.rfl

theorem splice_infOften {φ : Formula α} (R : LiveShadingRun φ) {S₀ : Finset (Atom φ)}
    (hinf : R.InfOften S₀) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hSab : R.S a = R.S b) :
    (R.splice a b ha hab hSab).InfOften S₀ := by
  intro n
  obtain ⟨y, hy, hSy⟩ := hinf (max b (n + (b - a)))
  refine ⟨y - (b - a), by omega, ?_⟩
  rw [splice_S_of_le R ha hab hSab (by omega)]
  have heq : y - (b - a) + (b - a) = y := by omega
  rw [heq]
  exact hSy

/-- Tracking the unfulfilled atoms for a single formula `ψ` starting from row `r`. -/
def unfulSet {φ : Formula α} (R : LiveShadingRun φ) (r : ℕ) (ψ : Formula α) :
    ℕ → Finset (Atom φ)
  | 0 => (R.S r).filter fun F => ψ ∈ F.req .BBar
  | d + 1 => ((R.unfulSet r ψ d).image (R.g (r + d))).filter fun F' => ψ ∉ F'.obs

/-- If `F ∈ R.S r` has `ψ ∈ F.req .BBar` and has not observed `ψ` in `(r, r + d]`, then
`R.orbit r d F ∈ R.unfulSet r ψ d`. -/
theorem orbit_mem_unfulSet {φ : Formula α} (R : LiveShadingRun φ) (r : ℕ) (ψ : Formula α)
    {F : Atom φ} (hF : F ∈ R.S r) (hreq : ψ ∈ F.req .BBar) :
    ∀ d, (∀ j, 1 ≤ j → j ≤ d → ψ ∉ (R.orbit r j F).obs) →
      R.orbit r d F ∈ R.unfulSet r ψ d
  | 0, _ => Finset.mem_filter.mpr ⟨hF, hreq⟩
  | d + 1, hno => by
    have hprev := R.orbit_mem_unfulSet r ψ hF hreq d (fun j hj1 hjd => hno j hj1 (by omega))
    simp only [unfulSet, Finset.mem_filter, Finset.mem_image, orbit_succ]
    exact ⟨⟨R.orbit r d F, hprev, rfl⟩, hno (d + 1) (by omega) le_rfl⟩

/-- Every element of `R.unfulSet r ψ d` comes from some `F ∈ R.S r` with `ψ ∈ F.req .BBar`
that has not observed `ψ` in `(r, r + d]`. -/
theorem exists_origin_of_mem_unfulSet {φ : Formula α} (R : LiveShadingRun φ) (r : ℕ)
    (ψ : Formula α) :
    ∀ d {F' : Atom φ}, F' ∈ R.unfulSet r ψ d →
      ∃ F ∈ R.S r, ψ ∈ F.req .BBar ∧ R.orbit r d F = F' ∧
        ∀ j, 1 ≤ j → j ≤ d → ψ ∉ (R.orbit r j F).obs
  | 0, F', hF' => by
    rw [unfulSet, Finset.mem_filter] at hF'
    exact ⟨F', hF'.1, hF'.2, rfl, fun j hj1 hj0 => by omega⟩
  | d + 1, F', hF' => by
    simp only [unfulSet, Finset.mem_filter, Finset.mem_image] at hF'
    obtain ⟨⟨G, hG, rfl⟩, hnotobs⟩ := hF'
    obtain ⟨F, hF, hreq, horb, hno⟩ := R.exists_origin_of_mem_unfulSet r ψ d hG
    refine ⟨F, hF, hreq, by rw [orbit_succ, horb], fun j hj1 hjd => ?_⟩
    rcases lt_or_eq_of_le hjd with hlt | rfl
    · exact hno j hj1 (by omega)
    · rw [orbit_succ, horb]
      exact hnotobs

/-- In a live shading run, `R.unfulSet r ψ d` eventually becomes empty. -/
theorem exists_unfulSet_eq_empty {φ : Formula α} (R : LiveShadingRun φ) (hlive : R.IsLive)
    {r : ℕ} (hr : 1 ≤ r) (ψ : Formula α) :
    ∃ d, R.unfulSet r ψ d = ∅ := by
  classical
  have hex : ∀ F : { F : Atom φ // F ∈ R.S r ∧ ψ ∈ F.req .BBar },
      ∃ k ≥ 1, ψ ∈ (R.orbit r k F.1).obs := fun F => hlive r hr F.1 F.2.1 ψ F.2.2
  choose kfun hk1 hobs using hex
  let D := (Finset.univ : Finset { F : Atom φ // F ∈ R.S r ∧ ψ ∈ F.req .BBar }).sup kfun
  refine ⟨D, ?_⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro F' hF'
  obtain ⟨F, hF, hreq, _, hno⟩ := R.exists_origin_of_mem_unfulSet r ψ D hF'
  let x : { F : Atom φ // F ∈ R.S r ∧ ψ ∈ F.req .BBar } := ⟨F, hF, hreq⟩
  have hle : kfun x ≤ D := Finset.le_sup (Finset.mem_univ x)
  exact hno (kfun x) (hk1 x) hle (hobs x)

/-- Splicing inside `[r, ∞)` at `r ≤ a < b` when `R.S a = R.S b` and
`R.unfulSet r ψ (a - r) = R.unfulSet r ψ (b - r)` shifts `unfulSet` exactly. -/
theorem splice_unfulSet_of_le {φ : Formula α} (R : LiveShadingRun φ) {r a b : ℕ}
    (hr : 1 ≤ r) (hra : r ≤ a) (hab : a < b) (hSab : R.S a = R.S b) (ψ : Formula α)
    (hUab : R.unfulSet r ψ (a - r) = R.unfulSet r ψ (b - r)) :
    ∀ t, (R.splice a b (by omega) hab hSab).unfulSet r ψ ((a - r) + t) =
      R.unfulSet r ψ ((b - r) + t) := by
  intro t
  induction t with
  | zero =>
    have hpre : ∀ d ≤ a - r,
        (R.splice a b (by omega) hab hSab).unfulSet r ψ d = R.unfulSet r ψ d := by
      intro d hd
      induction d with
      | zero =>
        by_cases hreq : r = a
        · subst hreq
          simp [unfulSet, splice_S_at_a R (by omega) hab hSab]
        · have hS := splice_S_of_lt R (ha := by omega) hab hSab (y := r) (by omega)
          simp [unfulSet, hS]
      | succ d ihd =>
        have hg := splice_g_of_lt R (ha := by omega) hab hSab (y := r + d) (by omega)
        simp only [unfulSet, ihd (by omega), hg]
    rw [Nat.add_zero, Nat.add_zero, hpre (a - r) le_rfl, hUab]
  | succ t iht =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, unfulSet, unfulSet, iht]
    have h1 : a ≤ r + (a - r + t) := by omega
    rw [splice_g_of_le R (by omega) hab hSab h1]
    have h2 : r + (a - r + t) + (b - a) = r + (b - r + t) := by omega
    rw [h2]

end LiveShadingRun

/-- A finite functional shading run witnessing finite satisfiability (Section 4). -/
structure FiniteShadingRun (φ : Formula α) where
  /-- Number of steps `L ≥ 0` (rows `1, …, L + 1`; length of compass structure is `L + 2`). -/
  steps : ℕ
  /-- Initial atom `ℒ(0, 1)`. -/
  initAtom : Atom φ
  /-- Initial atom has no `B`-requests. -/
  initAtom_reqB : initAtom.req .B = ∅
  /-- Row shadings `S y` for `1 ≤ y ≤ steps + 1`. -/
  S : ℕ → Finset (Atom φ)
  /-- Row 1 shading is `{initAtom}`. -/
  S_one : S 1 = {initAtom}
  /-- Corner atoms `fNew y` (`1 ≤ y ≤ steps`). -/
  fNew : ℕ → Atom φ
  /-- Vertical alignment functions `g y` (`1 ≤ y ≤ steps`). -/
  g : ℕ → Atom φ → Atom φ
  /-- Local consistency and one-step fulfillment for `1 ≤ y ≤ steps`. -/
  step : ∀ y, 1 ≤ y → y ≤ steps → ShadingStep (S y) (S (y + 1)) (fNew y) (g y)
  /-- Terminal row `steps + 1` has no `A`- or `B̄`-requests. -/
  terminal : ∀ F ∈ S (steps + 1), F.req .A = ∅ ∧ F.req .BBar = ∅
  /-- `φ` is featured at some row `1 ≤ y ≤ steps + 1`. -/
  features : ∃ y, 1 ≤ y ∧ y ≤ steps + 1 ∧ ∃ F ∈ S y, φ.normNeg ∈ F.formulas

/-- A periodic functional shading lasso witnessing infinite satisfiability (Section 3.2 & 4). -/
structure InfiniteShadingLasso (φ : Formula α) where
  /-- Threshold `y₀ ≥ 1`. -/
  threshold : ℕ
  /-- Period `per ≥ 1`. -/
  period : ℕ
  /-- `y₀ ≥ 1`. -/
  threshold_pos : 0 < threshold
  /-- `per ≥ 1`. -/
  period_pos : 0 < period
  /-- Initial atom `ℒ(0, 1)`. -/
  initAtom : Atom φ
  /-- Initial atom has no `B`-requests. -/
  initAtom_reqB : initAtom.req .B = ∅
  /-- Row shadings `S y` for `1 ≤ y ≤ threshold + period`. -/
  S : ℕ → Finset (Atom φ)
  /-- Row 1 shading is `{initAtom}`. -/
  S_one : S 1 = {initAtom}
  /-- Corner atoms `fNew y` (`1 ≤ y < threshold + period`). -/
  fNew : ℕ → Atom φ
  /-- Vertical alignment functions `g y` (`1 ≤ y < threshold + period`). -/
  g : ℕ → Atom φ → Atom φ
  /-- Local transitions for `1 ≤ y < threshold + period`. -/
  step : ∀ y, 1 ≤ y → y < threshold + period → ShadingStep (S y) (S (y + 1)) (fNew y) (g y)
  /-- Loop closure: `S (threshold + period) = S threshold`. -/
  loop_eq : S (threshold + period) = S threshold
  /-- All `B̄`-requests of every `F ∈ S threshold` are fulfilled within `(y₀, y₀ + per]`. -/
  loop_fulfilling : ∀ F ∈ S threshold, ∀ ψ ∈ F.req .BBar,
    ∃ k, 1 ≤ k ∧ k ≤ period ∧ ψ ∈ (iterateAlign g threshold k F).obs
  /-- `φ` is featured at some row `1 ≤ y ≤ threshold + period`. -/
  features : ∃ y, 1 ≤ y ∧ y ≤ threshold + period ∧ ∃ F ∈ S y, φ.normNeg ∈ F.formulas

/-- Reconstruct a finite compass structure of length `R.steps + 2` from a `FiniteShadingRun`. -/
def FiniteShadingRun.toCompassStructure {φ : Formula α} (R : FiniteShadingRun φ) :
    CompassStructure φ ((R.steps + 2 : ℕ) : ℕ∞) := by
  have horb_mem : ∀ {y : ℕ}, 1 ≤ y → ∀ {A : Atom φ}, A ∈ R.S y →
      ∀ k, y + k ≤ R.steps + 1 → iterateAlign R.g y k A ∈ R.S (y + k) := by
    intro y hy A hA k hle
    induction k with
    | zero => simpa using hA
    | succ k ih =>
      have hprev := ih (by omega)
      have hst := (shadingStep_iff.mp (R.step (y + k) (by omega) (by omega))).2.1
      rw [← Nat.add_assoc, hst]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hprev)
  have hdepB_orb : ∀ {y : ℕ}, 1 ≤ y → ∀ {A : Atom φ}, A ∈ R.S y →
      ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → y + k₂ ≤ R.steps + 1 →
        Atom.DepB (iterateAlign R.g y k₂ A) (iterateAlign R.g y k₁ A) := by
    intro y hy A hA k₁ k₂ hlt hle
    obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
    induction d with
    | zero =>
      exact ((shadingStep_iff.mp (R.step (y + k₁) (by omega) (by omega))).2.2 _
        (horb_mem hy hA k₁ (by omega))).1
    | succ d ih =>
      have heq : k₁ + (d + 1 + 1) = (k₁ + d + 1) + 1 := by omega
      rw [heq]
      exact Atom.depB_trans
        (((shadingStep_iff.mp (R.step (y + (k₁ + d + 1)) (by omega) (by omega))).2.2 _
          (horb_mem hy hA (k₁ + d + 1) (by omega))).1)
        (ih (by omega) (by omega))
  let lab (x y : ℕ) : Atom φ :=
    if x = 0 then iterateAlign R.g 1 (y - 1) R.initAtom
    else iterateAlign R.g (x + 1) (y - (x + 1)) (R.fNew x)
  have hlab_succ : ∀ {x y : ℕ}, x < y → lab x (y + 1) = R.g y (lab x y) := by
    intro x y hxy
    by_cases hx : x = 0
    · subst hx
      have h1 : y + 1 - 1 = (y - 1) + 1 := by omega
      have h2 : 1 + (y - 1) = y := by omega
      simp only [lab, ↓reduceIte, h1, iterateAlign_succ, h2]
    · have h1 : y + 1 - (x + 1) = (y - (x + 1)) + 1 := by omega
      have h2 : (x + 1) + (y - (x + 1)) = y := by omega
      simp only [lab, hx, ↓reduceIte, h1, iterateAlign_succ, h2]
  have hlab_add : ∀ {x y : ℕ}, x < y → ∀ k, lab x (y + k) = iterateAlign R.g y k (lab x y) := by
    intro x y hxy k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, hlab_succ (by omega), ih, iterateAlign_succ]
  have hlab_mem : ∀ {x y : ℕ}, x < y → y ≤ R.steps + 1 → lab x y ∈ R.S y := by
    intro x y hxy hyle
    by_cases hx : x = 0
    · subst hx
      have h1 : 1 + (y - 1) = y := by omega
      simpa [lab, h1] using horb_mem le_rfl (by rw [R.S_one]; simp) (y - 1) (by omega)
    · have h1 : (x + 1) + (y - (x + 1)) = y := by omega
      have hst := (shadingStep_iff.mp (R.step x (by omega) (by omega))).2.1
      have hfmem : R.fNew x ∈ R.S (x + 1) := by rw [hst]; exact Finset.mem_insert_self _ _
      simpa [lab, hx, h1] using horb_mem (by omega) hfmem (y - (x + 1)) (by omega)
  have hconsB : ∀ p q : Interval ((R.steps + 2 : ℕ) : ℕ∞), Interval.RelB p q →
      Atom.DepB (lab p.left p.right) (lab q.left q.right) := by
    intro p q ⟨hL, hR⟩
    have hpr : p.right ≤ R.steps + 1 := Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp p.right_lt)
    have hqr : q.right ≤ R.steps + 1 := by omega
    have hpy : p.right = q.right + (p.right - q.right) := by omega
    rw [hL, hpy, hlab_add q.lt (p.right - q.right)]
    exact hdepB_orb (by have := q.lt; omega) (hlab_mem q.lt hqr) (k₁ := 0) (k₂ := p.right - q.right)
      (by omega) (by omega)
  have hconsA : ∀ p q : Interval ((R.steps + 2 : ℕ) : ℕ∞), Interval.RelA p q →
      Atom.DepA (lab p.left p.right) (lab q.left q.right) := by
    intro p q hA
    have hqr : q.right ≤ R.steps + 1 := Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp q.right_lt)
    have hpr_le : p.right ≤ R.steps := by have := q.lt; rw [← hA] at this; omega
    have hcorner : Atom.DepA (lab p.left p.right) (lab p.right (p.right + 1)) := by
      have hp0 : p.right ≠ 0 := by have := p.lt; omega
      have heq : lab p.right (p.right + 1) = R.fNew p.right := by simp [lab, hp0]
      rw [heq]
      exact ((shadingStep_iff.mp (R.step p.right (by omega) hpr_le)).2.2 _
        (hlab_mem p.lt (by omega))).2.1
    by_cases hq : q.right = p.right + 1
    · rw [← hA, hq]; exact hcorner
    · have hBq : Interval.RelB q
          (Interval.mkFin p.right (p.right + 1) (Nat.lt_succ_self _) (by omega)) :=
        ⟨hA.symm, by have := q.lt; rw [← hA] at this; simp only [Interval.mkFin_right]; omega⟩
      exact Atom.entanglement hcorner (hconsB q _ hBq)
  have hfulB : ∀ (p : Interval ((R.steps + 2 : ℕ) : ℕ∞)) (ψ : Formula α),
      ψ ∈ (lab p.left p.right).req .B →
      ∃ q : Interval ((R.steps + 2 : ℕ) : ℕ∞), Interval.RelB p q ∧
        ψ ∈ (lab q.left q.right).obs := by
    intro p ψ hψ
    have hpr : p.right ≤ R.steps + 1 := Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp p.right_lt)
    suffices ∀ d (x : ℕ), x + 1 + d ≤ R.steps + 1 → ψ ∈ (lab x (x + 1 + d)).req .B →
        ∃ z, x < z ∧ z < x + 1 + d ∧ ψ ∈ (lab x z).obs by
      have heq : p.left + 1 + (p.right - p.left - 1) = p.right := by have := p.lt; omega
      obtain ⟨z, hxz, hzlt, hobs⟩ :=
        this (p.right - p.left - 1) p.left (by omega) (by simpa [heq] using hψ)
      exact ⟨Interval.mkFin p.left z hxz (by omega),
        ⟨rfl, by simp only [Interval.mkFin_right]; omega⟩, hobs⟩
    intro d
    induction d with
    | zero =>
      intro x hle hreq
      by_cases hx : x = 0
      · subst hx
        have h1 : lab 0 (0 + 1 + 0) = R.initAtom := by simp [lab]
        rw [h1, R.initAtom_reqB] at hreq; simp at hreq
      · have h1 : lab x (x + 1 + 0) = R.fNew x := by simp [lab, hx]
        rw [h1, (shadingStep_iff.mp (R.step x (by omega) (by omega))).1] at hreq
        simp at hreq
    | succ d ih =>
      intro x hle hreq
      have hheq : x + 1 + (d + 1) = (x + 1 + d) + 1 := by omega
      rw [hheq, hlab_succ (by omega)] at hreq
      have hmem := hlab_mem (x := x) (y := x + 1 + d) (by omega) (by omega)
      have hsub :=
        ((shadingStep_iff.mp (R.step (x + 1 + d) (by omega) (by omega))).2.2 _ hmem).2.2.1 hreq
      rcases Finset.mem_union.mp hsub with hobs | hreq'
      · exact ⟨x + 1 + d, by omega, by omega, hobs⟩
      · obtain ⟨z, hxz, hzlt, hobs⟩ := ih x (by omega) hreq'
        exact ⟨z, hxz, by omega, hobs⟩
  have hfulBBar : ∀ (p : Interval ((R.steps + 2 : ℕ) : ℕ∞)) (ψ : Formula α),
      ψ ∈ (lab p.left p.right).req .BBar →
      ∃ q : Interval ((R.steps + 2 : ℕ) : ℕ∞), Interval.RelBBar p q ∧
        ψ ∈ (lab q.left q.right).obs := by
    intro p ψ hψ
    have hpr : p.right ≤ R.steps + 1 := Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp p.right_lt)
    suffices ∀ rem (x y : ℕ), x < y → y + rem = R.steps + 1 → ψ ∈ (lab x y).req .BBar →
        ∃ z, y < z ∧ z ≤ R.steps + 1 ∧ ψ ∈ (lab x z).obs by
      obtain ⟨z, hyz, hzle, hobs⟩ :=
        this (R.steps + 1 - p.right) p.left p.right p.lt (by omega) hψ
      exact ⟨Interval.mkFin p.left z (by have := p.lt; omega) (by omega),
        ⟨rfl, by simp only [Interval.mkFin_right]; omega⟩, hobs⟩
    intro rem
    induction rem with
    | zero =>
      intro x y hxy htop hreq
      have hytop : y = R.steps + 1 := by omega
      subst hytop
      have hmem := hlab_mem hxy le_rfl
      rw [(R.terminal _ hmem).2] at hreq
      simp at hreq
    | succ rem ih =>
      intro x y hxy htop hreq
      have hmem := hlab_mem hxy (by omega)
      have hpres := ((shadingStep_iff.mp (R.step y (by omega) (by omega))).2.2 _ hmem).2.2.2 hreq
      rw [← hlab_succ hxy] at hpres
      rcases Finset.mem_union.mp hpres with hobs | hreq'
      · exact ⟨y + 1, Nat.lt_succ_self y, by omega, hobs⟩
      · obtain ⟨z, hyz, hzle, hobs⟩ := ih x (y + 1) (by omega) (by omega) hreq'
        exact ⟨z, by omega, hzle, hobs⟩
  have hfulA : ∀ (p : Interval ((R.steps + 2 : ℕ) : ℕ∞)) (ψ : Formula α),
      ψ ∈ (lab p.left p.right).req .A →
      ∃ q : Interval ((R.steps + 2 : ℕ) : ℕ∞), Interval.RelA p q ∧
        ψ ∈ (lab q.left q.right).obs := by
    intro p ψ hψ
    have hpr : p.right ≤ R.steps + 1 := Nat.le_of_lt_succ (WithTop.coe_lt_coe.mp p.right_lt)
    by_cases htop : p.right = R.steps + 1
    · have hmem := hlab_mem p.lt hpr
      have hmem' : lab p.left p.right ∈ R.S (R.steps + 1) := by simpa [htop] using hmem
      rw [(R.terminal _ hmem').1] at hψ
      simp at hψ
    · let p'' : Interval ((R.steps + 2 : ℕ) : ℕ∞) :=
        Interval.mkFin p.right (p.right + 1) (Nat.lt_succ_self _) (by omega)
      have hA : (lab p.left p.right).req .A =
          (lab p''.left p''.right).obs ∪ (lab p''.left p''.right).req .B ∪
          (lab p''.left p''.right).req .BBar := Atom.depA_iff.mp (hconsA p p'' rfl)
      have hnoB : (lab p''.left p''.right).req .B = ∅ := by
        simp only [p'', Interval.mkFin_left, Interval.mkFin_right]
        have hp0 : p.right ≠ 0 := by have := p.lt; omega
        have heq : lab p.right (p.right + 1) = R.fNew p.right := by simp [lab, hp0]
        rw [heq]
        exact (shadingStep_iff.mp (R.step p.right (by omega) (by omega))).1
      rw [hA, hnoB, Finset.union_empty] at hψ
      rcases Finset.mem_union.mp hψ with hobs | hbb
      · exact ⟨p'', rfl, hobs⟩
      · obtain ⟨q, ⟨hqL, _⟩, hqobs⟩ := hfulBBar p'' ψ hbb
        exact ⟨q, hqL, hqobs⟩
  exact {
    label := fun p => lab p.left p.right
    consistentA := hconsA
    consistentB := hconsB
    fulfilling := fun p Rrel ψ hψ => by
      cases Rrel with
      | A => exact hfulA p ψ hψ
      | B => exact hfulB p ψ hψ
      | BBar => exact hfulBBar p ψ hψ
  }

/-- Every `FiniteShadingRun` yields a finite compass structure featuring `φ`. -/
theorem FiniteShadingRun.toCompassStructure_features {φ : Formula α} (R : FiniteShadingRun φ) :
    R.toCompassStructure.Features φ := by
  have hlab_def : ∀ p : Interval ((R.steps + 2 : ℕ) : ℕ∞),
      R.toCompassStructure.label p =
        if p.left = 0 then iterateAlign R.g 1 (p.right - 1) R.initAtom
        else iterateAlign R.g (p.left + 1) (p.right - (p.left + 1)) (R.fNew p.left) := fun _ => rfl
  have hex : ∀ y, 1 ≤ y → (hyle : y ≤ R.steps + 1) → ∀ F ∈ R.S y,
      ∃ (x : ℕ) (hxy : x < y),
        R.toCompassStructure.label (Interval.mkFin x y hxy (by omega)) = F := by
    intro y hy1 hyle
    obtain ⟨k, rfl⟩ : ∃ k, y = 1 + k := ⟨y - 1, by omega⟩
    induction k with
    | zero =>
      intro F hF
      rw [Nat.add_zero, R.S_one, Finset.mem_singleton] at hF
      subst hF
      exact ⟨0, Nat.zero_lt_one, by rfl⟩
    | succ k ih =>
      intro F hF
      have hst := (shadingStep_iff.mp (R.step (1 + k) (by omega) (by omega))).2.1
      rw [← Nat.add_assoc, hst, Finset.mem_insert, Finset.mem_image] at hF
      rcases hF with rfl | ⟨F₀, hF₀, rfl⟩
      · refine ⟨1 + k, Nat.lt_succ_self _, ?_⟩
        rw [hlab_def]
        simp only [Interval.mkFin_left, Interval.mkFin_right]
        have hne : 1 + k ≠ 0 := by omega
        have hsub : 1 + (k + 1) - (1 + k + 1) = 0 := by omega
        simp only [hne, ↓reduceIte, hsub, iterateAlign]
      · obtain ⟨x, hx, hlab⟩ := ih (by omega) (by omega) F₀ hF₀
        refine ⟨x, by omega, ?_⟩
        rw [← hlab, hlab_def, hlab_def]
        simp only [Interval.mkFin_left, Interval.mkFin_right]
        by_cases hx0 : x = 0
        · subst hx0
          have h1 : 1 + (k + 1) - 1 = (1 + k - 1) + 1 := by omega
          have h2 : 1 + (1 + k - 1) = 1 + k := by omega
          simp only [↓reduceIte, h1, iterateAlign_succ, h2]
        · have h1 : 1 + (k + 1) - (x + 1) = (1 + k - (x + 1)) + 1 := by omega
          have h2 : (x + 1) + (1 + k - (x + 1)) = 1 + k := by omega
          simp only [hx0, ↓reduceIte, h1, iterateAlign_succ, h2]
  obtain ⟨y, hy1, hyle, F, hF, hmem⟩ := R.features
  obtain ⟨x, hxy, hlab⟩ := hex y hy1 hyle F hF
  exact (R.toCompassStructure.features_iff φ).mpr
    ⟨Interval.mkFin x y hxy (by omega), hlab.symm ▸ hmem⟩

/-- Exact characterization of finite satisfiability via `FiniteShadingRun`. -/
theorem satisfiableFinite_iff_exists_finiteShadingRun (φ : Formula α) :
    SatisfiableFinite φ ↔ Nonempty (FiniteShadingRun φ) := by
  classical
  constructor
  · intro hsat
    obtain ⟨N, G, hfeat⟩ := (CompassStructure.compassStructure_iff_satisfiableFinite φ).mp hsat
    obtain ⟨p₀, hp₀⟩ := (G.features_iff φ).mp hfeat
    have hpL : p₀.left ≤ N := le_of_lt (WithTop.coe_lt_coe.mp p₀.left_lt)
    let N' := N - p₀.left
    let G' : CompassStructure φ (N' : ℕ∞) := G.shiftLeft p₀.left (WithTop.coe_le_coe.mpr hpL)
    have hN'ge2 : 2 ≤ N' := by
      have := WithTop.coe_lt_coe.mp p₀.right_lt; have := p₀.lt; omega
    have hfeat0 : ∃ y, ∃ hy0 : 0 < y, ∃ hyN : y < N',
        φ.normNeg ∈ (G'.label (Interval.mkFin 0 y hy0 hyN)).formulas := by
      have hrN' : p₀.right - p₀.left < N' := by
        have := WithTop.coe_lt_coe.mp p₀.right_lt; have := p₀.lt; omega
      refine ⟨p₀.right - p₀.left, Nat.sub_pos_of_lt p₀.lt, hrN', ?_⟩
      have hlab := G.label_shiftLeft p₀.left (WithTop.coe_le_coe.mpr hpL)
        (Interval.mkFin 0 (p₀.right - p₀.left) (Nat.sub_pos_of_lt p₀.lt) hrN')
      rw [show G' = G.shiftLeft p₀.left (WithTop.coe_le_coe.mpr hpL) from rfl, hlab]
      have heq : (⟨(Interval.mkFin 0 (p₀.right - p₀.left) (Nat.sub_pos_of_lt p₀.lt) hrN').left +
            p₀.left,
          (Interval.mkFin 0 (p₀.right - p₀.left) (Nat.sub_pos_of_lt p₀.lt) hrN').right + p₀.left,
          Nat.add_lt_add_right
            (Interval.mkFin 0 (p₀.right - p₀.left) (Nat.sub_pos_of_lt p₀.lt) hrN').lt p₀.left,
          (lt_subLength_iff (WithTop.coe_le_coe.mpr hpL)).mp
            (Interval.mkFin 0 (p₀.right - p₀.left) (Nat.sub_pos_of_lt p₀.lt) hrN').right_lt⟩ :
          Interval (N : ℕ∞)) = p₀ := by
        ext <;> simp only [Interval.mkFin_left, Interval.mkFin_right] <;> have := p₀.lt <;> omega
      rw [heq]
      exact hp₀
    let steps := N' - 2
    let fNewFun : ℕ → Atom φ := fun y =>
      if hy : y + 1 < N' then G'.label (Interval.mkFin y (y + 1) (Nat.lt_succ_self y) hy)
      else G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega))
    let gFun : ℕ → Atom φ → Atom φ := fun y F =>
      if hy : y + 1 < N' then
        if h : ∃ x, ∃ hxy : x < y, G'.label (Interval.mkFin x y hxy (by omega)) = F then
          G'.label (Interval.mkFin (Nat.find h) (y + 1) (Nat.lt_succ_of_lt (Nat.find_spec h).1) hy)
        else G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega))
      else G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega))
    let SFun : ℕ → Finset (Atom φ) :=
      Nat.rec ∅ fun n prev =>
        if n = 0 then {G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega))}
        else insert (fNewFun n) (prev.image (gFun n))
    have hS_one : SFun 1 = {G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega))} := rfl
    have hS_succ : ∀ y, 1 ≤ y → SFun (y + 1) = insert (fNewFun y) ((SFun y).image (gFun y)) := by
      intro y hy
      have hy0 : y ≠ 0 := by omega
      change (if y = 0 then _ else insert (fNewFun y) ((SFun y).image (gFun y))) = _
      simp [hy0]
    have hS_sub : ∀ y, 1 ≤ y → ∀ hyN' : y < N',
        SFun y ⊆ G'.shading y (WithTop.coe_lt_coe.mpr hyN') := by
      intro y hy1 hyN'
      obtain ⟨k, rfl⟩ : ∃ k, y = 1 + k := ⟨y - 1, by omega⟩
      induction k with
      | zero =>
        intro F hF
        rw [Nat.add_zero, hS_one, Finset.mem_singleton] at hF
        subst hF
        exact (CompassStructure.mem_shading_iff G' _).mpr ⟨0, Nat.zero_lt_one, rfl⟩
      | succ k ih =>
        intro F hF
        rw [← Nat.add_assoc, hS_succ (1 + k) (by omega), Finset.mem_insert,
          Finset.mem_image] at hF
        have hlt : 1 + k + 1 < N' := by omega
        rcases hF with rfl | ⟨F₀, hF₀, rfl⟩
        · simp only [fNewFun, hlt, ↓reduceDIte]
          exact (CompassStructure.mem_shading_iff G' _).mpr ⟨1 + k, Nat.lt_succ_self _, rfl⟩
        · obtain ⟨x₀, hx₀, hlab₀⟩ :=
            (CompassStructure.mem_shading_iff G' _).mp (ih (by omega) (by omega) hF₀)
          have hex : ∃ x, ∃ hxy : x < 1 + k,
              G'.label (Interval.mkFin x (1 + k) hxy (by omega)) = F₀ := ⟨x₀, hx₀, hlab₀⟩
          simp only [gFun, hlt, hex, ↓reduceDIte]
          exact (CompassStructure.mem_shading_iff G' _).mpr
            ⟨Nat.find hex, Nat.lt_succ_of_lt (Nat.find_spec hex).1, rfl⟩
    have hcol0 : ∀ y (hy1 : 1 ≤ y) (hyN' : y < N'),
        G'.label (Interval.mkFin 0 y hy1 hyN') ∈ SFun y := by
      intro y
      induction y with
      | zero => intro hy1; omega
      | succ y ih =>
        intro hy1 hyN'
        cases y with
        | zero =>
          change G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega)) ∈ SFun 1
          rw [hS_one, Finset.mem_singleton]
        | succ y =>
          have hprev := ih (by omega) (by omega)
          have hex : ∃ x, ∃ hxy : x < y + 1,
              G'.label (Interval.mkFin x (y + 1) hxy (by omega)) =
              G'.label (Interval.mkFin 0 (y + 1) (by omega) (by omega)) :=
            ⟨0, by omega, rfl⟩
          have hfind0 : Nat.find hex = 0 := by
            by_contra hne
            exact Nat.find_min hex (Nat.pos_of_ne_zero hne) ⟨by omega, rfl⟩
          have hgeq : gFun (y + 1) (G'.label (Interval.mkFin 0 (y + 1) (by omega) (by omega))) =
              G'.label (Interval.mkFin 0 (y + 1 + 1) (by omega) hyN') := by
            simp only [gFun, hyN', hex, ↓reduceDIte, hfind0]
          rw [hS_succ (y + 1) (by omega)]
          exact Finset.mem_insert_of_mem (hgeq ▸ Finset.mem_image_of_mem _ hprev)
    refine ⟨{
      steps := steps
      initAtom := G'.label (Interval.mkFin 0 1 Nat.zero_lt_one (by omega))
      initAtom_reqB := G'.reqB_eq_empty_of_succ (WithTop.coe_lt_coe.mpr (by omega))
      S := SFun
      S_one := hS_one
      fNew := fNewFun
      g := gFun
      step := by
        intro y hy1 hyle
        have hyN' : y + 1 < N' := by omega
        refine (shadingStep_iff).mpr ⟨?_, hS_succ y hy1, fun F hF => ?_⟩
        · simp only [fNewFun, hyN', ↓reduceDIte]
          exact G'.reqB_eq_empty_of_succ (WithTop.coe_lt_coe.mpr hyN')
        · obtain ⟨x₀, hx₀, hlab₀⟩ :=
            (CompassStructure.mem_shading_iff G' _).mp (hS_sub y hy1 (by omega) hF)
          have hex : ∃ x, ∃ hxy : x < y, G'.label (Interval.mkFin x y hxy (by omega)) = F :=
            ⟨x₀, hx₀, hlab₀⟩
          let xm := Nat.find hex
          have hxm_lt : xm < y := (Nat.find_spec hex).1
          have hxm_lab : G'.label (Interval.mkFin xm y hxm_lt (by omega)) = F :=
            (Nat.find_spec hex).2
          have hg_eq : gFun y F =
              G'.label (Interval.mkFin xm (y + 1) (Nat.lt_succ_of_lt hxm_lt) hyN') := by
            simp only [gFun, hyN', hex, ↓reduceDIte, xm]
          have hf_eq : fNewFun y =
              G'.label (Interval.mkFin y (y + 1) (Nat.lt_succ_self y) hyN') := by
            simp only [fNewFun, hyN', ↓reduceDIte]
          rw [hg_eq, hf_eq, ← hxm_lab]
          refine ⟨G'.consistentB _ _ ⟨rfl, Nat.lt_succ_self y⟩,
            G'.consistentA _ _ rfl, ?_, ?_⟩
          · intro ψ hψ
            obtain ⟨q, ⟨hqL, hqR⟩, hqobs⟩ := G'.fulfilling _ .B ψ hψ
            simp only [Interval.mkFin_left, Interval.mkFin_right] at hqL hqR
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ hqR) with hlt | heq
            · refine Finset.mem_union_right _ ?_
              exact Atom.depB_obs_subset_reqB
                (G'.consistentB (Interval.mkFin xm y hxm_lt (by omega)) q ⟨hqL, hlt⟩) hqobs
            · refine Finset.mem_union_left _ ?_
              have hqeq : q = Interval.mkFin xm y hxm_lt (by omega) := by
                ext <;> simp only [Interval.mkFin_left, Interval.mkFin_right] <;>
                  [exact hqL.symm; exact heq]
              exact hqeq ▸ hqobs
          · intro ψ hψ
            obtain ⟨q, ⟨hqL, hqR⟩, hqobs⟩ := G'.fulfilling _ .BBar ψ hψ
            simp only [Interval.mkFin_left, Interval.mkFin_right] at hqL hqR
            rcases lt_or_eq_of_le (Nat.succ_le_of_lt hqR) with hgt | heq
            · refine Finset.mem_union_right _ ?_
              exact Atom.depB_obs_subset_reqBBar
                (G'.consistentB q (Interval.mkFin xm (y + 1) (Nat.lt_succ_of_lt hxm_lt) hyN')
                  ⟨hqL.symm, hgt⟩) hqobs
            · refine Finset.mem_union_left _ ?_
              have hqeq : q = Interval.mkFin xm (y + 1) (Nat.lt_succ_of_lt hxm_lt) hyN' := by
                ext <;> simp only [Interval.mkFin_left, Interval.mkFin_right] <;>
                  [exact hqL.symm; exact heq.symm]
              exact hqeq ▸ hqobs
      terminal := by
        intro F hF
        obtain ⟨x, hx, rfl⟩ :=
          (CompassStructure.mem_shading_iff G' _).mp (hS_sub (steps + 1) (by omega) (by omega) hF)
        have heq : (⟨x, steps + 1, hx, WithTop.coe_lt_coe.mpr (by omega)⟩ : Interval (N' : ℕ∞)) =
            ⟨x, N' - 1, by omega, WithTop.coe_lt_coe.mpr (by omega)⟩ := by
          ext
          · rfl
          · dsimp; omega
        rw [heq]
        exact ⟨G'.reqA_eq_empty_of_top (by omega) (by omega),
          G'.reqBBar_eq_empty_of_top (by omega) (by omega)⟩
      features := by
        obtain ⟨y, hy0, hyN', hmem⟩ := hfeat0
        exact ⟨y, hy0, by omega, G'.label (Interval.mkFin 0 y hy0 hyN'), hcol0 y hy0 hyN', hmem⟩
    }⟩
  · rintro ⟨R⟩
    exact (CompassStructure.compassStructure_iff_satisfiableFinite φ).mpr
      ⟨R.steps + 2, R.toCompassStructure, R.toCompassStructure_features⟩

end Papers.arxiv_0912_3429
