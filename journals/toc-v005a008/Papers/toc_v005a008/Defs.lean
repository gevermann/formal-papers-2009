module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Holenstein, "Parallel Repetition:
   Simplifications and the No-Signaling Case", toc-v005a008, DOI:
   https://doi.org/10.4086/toc.2009.v005a008. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.TwoProverGame
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.CorrelatedSampling.Embeddability
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product

/-!
# Core Definitions for Parallel Repetition and the No-Signaling Case

Core definitions for Thomas Holenstein's *Parallel Repetition: Simplifications and the
No-Signaling Case* (Theory of Computing, 2009; `doi:10.4086/toc.2009.v005a008`).

## Main definitions

* `Papers.«toc-v005a008».Game`, `gameValue`, `parallelRep`, `queryAnswerDist`, `winsOn`,
  `winProbOn`: two-prover one-round games, their `n`-fold parallel repetition, and coordinate
  winning events (Definitions 2.2, 2.3, and 2.4), recalling `Cslib.PCP.TwoProverGame`.
* `Papers.«toc-v005a008».IsEmbeddable`: local embeddability with shared randomness
  (Definition 5.1), recalling `Cslib.Probability.CorrelatedSampling.IsEmbeddable`.
* `Papers.«toc-v005a008».IsMarkovChain`: the three-variable Markov chain relation `S ↔ T ↔ U`
  (Section 5).
* `Papers.«toc-v005a008».ExactFractionalProductCover`: exact fractional product covers of size
  `α` for a binary acceptance predicate (Definition 8.1).
* `Papers.«toc-v005a008».NoSignalingStrategy`, `IsNoSignalingPair`, `noSignalingWinProb`,
  `noSignalingValue`: no-signaling strategies and the no-signaling game value
  (Definitions 9.1 and 9.2).
* `Papers.«toc-v005a008».fortnowGame`: the Fortnow / Feige–Lovász 2-bit game showing
  `v(G²) > v(G)²` and `v_ns(G²) > v_ns(G)²` (Section 10.1).
-/

public section

namespace Papers.toc_v005a008

open Finset
open Cslib.PCP
open Cslib.Probability.PMF (conditionalSnd uniformOfFinset)

/-! ### Section 2.2: Games and Parallel Repetition (Definitions 2.2–2.4) -/

/-- A two-player refereed game `G = (P_{XY}, Q)` (Definition 2.2), recalling
`Cslib.PCP.TwoProverGame`. -/
abbrev Game := Cslib.PCP.TwoProverGame

/-- The value `v(G)` of a two-player game (Definition 2.2). -/
noncomputable abbrev gameValue {X Y A B : Type*} (G : Game X Y A B) : ℝ :=
  G.value

/-- The `n`-fold parallel repetition `G^n` of a game `G` (Definition 2.3). -/
noncomputable abbrev parallelRep {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) (n : ℕ) : Game (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) :=
  G.pow n

/-- The joint distribution `P_{X^n Y^n A^n B^n}` induced by a deterministic strategy `(ha, hb)`
for the `n`-fold parallel repetition `G^n` (Definition 2.4). -/
noncomputable def queryAnswerDist {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) (n : ℕ)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B) :
    PMF (((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B))) :=
  (G.pow n).questions.map fun q ↦ (q, (ha q.1, hb q.2))

/-- Pointwise evaluation of `queryAnswerDist` matching Definition 2.4. -/
theorem queryAnswerDist_apply {X Y A B : Type*} [Finite X] [Finite Y]
    [DecidableEq A] [DecidableEq B] (G : Game X Y A B) (n : ℕ)
    (ha : (Fin n → X) → Fin n → A) (hb : (Fin n → Y) → Fin n → B)
    (x : Fin n → X) (y : Fin n → Y) (a : Fin n → A) (b : Fin n → B) :
    queryAnswerDist G n ha hb ((x, y), (a, b)) =
      if ha x = a ∧ hb y = b then (G.pow n).questions (x, y) else 0 := by
  classical
  rw [queryAnswerDist, PMF.map_apply]
  by_cases h : ha x = a ∧ hb y = b
  · rw [ite_eq_left h, tsum_eq_single (x, y)]
    · simp [h]
    · intro q hq
      rw [ite_eq_right]
      intro heq
      exact hq (Prod.ext (congrArg (·.1.1) heq).symm (congrArg (·.1.2) heq).symm)
  · rw [ite_eq_right h, tsum_eq_zero_iff.mpr]
    intro q
    rw [ite_eq_right]
    intro heq
    have hq : q = (x, y) :=
      Prod.ext (congrArg (·.1.1) heq).symm (congrArg (·.1.2) heq).symm
    subst hq
    exact h ⟨(congrArg (·.2.1) heq).symm, (congrArg (·.2.2) heq).symm⟩

/-! ### Section 5: Local Embeddability and Markov Chains -/

/-- Local embeddability of `P₀` in `P₁` with statistical distance at most `ε`
(Definition 5.1: `(1 - ε)`-embeddability), recalling
`Cslib.Probability.CorrelatedSampling.IsEmbeddable`. -/
abbrev IsEmbeddable {X Y S T : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (P₀ : PMF (X × Y)) (P₁ : PMF ((X × Y) × (S × T))) (ε : ℝ) : Prop :=
  Cslib.Probability.CorrelatedSampling.IsEmbeddable P₀ P₁ ε

/-- The Markov chain condition `S ↔ T ↔ U` for a joint distribution `P` on `S × T × U`
(Section 5): `P_{STU} = P_T P_{S | T} P_{U | T}`. -/
def IsMarkovChain {S T U : Type*} (P : PMF (S × T × U)) : Prop :=
  P = (P.map fun z ↦ z.2.1).bind fun t ↦
    (conditionalSnd (P.map fun z ↦ (z.2.1, z.1)) t).bind fun s ↦
      (conditionalSnd (P.map fun z ↦ (z.2.1, z.2.2)) t).map fun u ↦ (s, t, u)

/-- Helper computing the pointwise mass of the factorized distribution in `IsMarkovChain`. -/
private theorem markov_rhs_apply {S T U : Type*} (P : PMF (S × T × U)) (s : S) (t : T) (u : U) :
    ((P.map fun z ↦ z.2.1).bind fun t' ↦
      (conditionalSnd (P.map fun z ↦ (z.2.1, z.1)) t').bind fun s' ↦
        (conditionalSnd (P.map fun z ↦ (z.2.1, z.2.2)) t').map fun u' ↦ (s', t', u'))
      (s, t, u) =
      (P.map fun z ↦ z.2.1) t *
        conditionalSnd (P.map fun z ↦ (z.2.1, z.1)) t s *
        conditionalSnd (P.map fun z ↦ (z.2.1, z.2.2)) t u := by
  classical
  rw [PMF.bind_apply, tsum_eq_single t]
  · rw [PMF.bind_apply, tsum_eq_single s]
    · rw [Cslib.Probability.PMF.map_apply_of_injective _
        (fun _ _ h ↦ congrArg (·.2.2) h), mul_assoc]
    · intro s' hs'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro u'
      simp [Ne.symm hs']
  · intro t' ht'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro s'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro u'
    simp [Ne.symm ht']

/-- Equivalence between `IsMarkovChain P` and the division-free factorization identity
`P(s, t, u) * P_T(t) = P_{ST}(s, t) * P_{TU}(t, u)`. -/
theorem isMarkovChain_iff_mul {S T U : Type*} (P : PMF (S × T × U)) :
    IsMarkovChain P ↔
      ∀ s t u, P (s, t, u) * (P.map fun z ↦ z.2.1) t =
        (P.map fun z ↦ (z.2.1, z.1)) (t, s) * (P.map fun z ↦ (z.2.1, z.2.2)) (t, u) := by
  have hfst₁ : (P.map fun z ↦ (z.2.1, z.1)).map Prod.fst = P.map fun z ↦ z.2.1 := by
    rw [PMF.map_comp]; rfl
  have hfst₂ : (P.map fun z ↦ (z.2.1, z.2.2)).map Prod.fst = P.map fun z ↦ z.2.1 := by
    rw [PMF.map_comp]; rfl
  constructor
  · intro h s t u
    have hpt : P (s, t, u) =
        (P.map fun z ↦ z.2.1) t *
          conditionalSnd (P.map fun z ↦ (z.2.1, z.1)) t s *
          conditionalSnd (P.map fun z ↦ (z.2.1, z.2.2)) t u := by
      have := congrArg (fun q : PMF (S × T × U) ↦ q (s, t, u)) h
      simpa only [markov_rhs_apply] using this
    have hm₁ := Cslib.Probability.PMF.marginal_mul_conditionalSnd
      (P.map fun z ↦ (z.2.1, z.1)) t s
    have hm₂ := Cslib.Probability.PMF.marginal_mul_conditionalSnd
      (P.map fun z ↦ (z.2.1, z.2.2)) t u
    rw [hfst₁] at hm₁
    rw [hfst₂] at hm₂
    calc P (s, t, u) * (P.map fun z ↦ z.2.1) t
        = ((P.map fun z ↦ z.2.1) t * conditionalSnd (P.map fun z ↦ (z.2.1, z.1)) t s) *
            ((P.map fun z ↦ z.2.1) t * conditionalSnd (P.map fun z ↦ (z.2.1, z.2.2)) t u) := by
          rw [hpt]; ring
      _ = _ := by rw [hm₁, hm₂]
  · intro h
    ext ⟨s, t, u⟩
    rw [markov_rhs_apply]
    by_cases ht : (P.map fun z ↦ z.2.1) t = 0
    · have hle : P (s, t, u) ≤ (P.map fun z ↦ z.2.1) t :=
        Cslib.Probability.PMF.le_map_apply P (fun z ↦ z.2.1) (s, t, u)
      rw [ht, nonpos_iff_eq_zero] at hle
      simp [hle, ht]
    · have hne_top : (P.map fun z ↦ z.2.1) t ≠ ⊤ := PMF.apply_ne_top _ _
      have ht₁ : t ∈ ((P.map fun z ↦ (z.2.1, z.1)).map Prod.fst).support := by
        rw [hfst₁, PMF.mem_support_iff]; exact ht
      have ht₂ : t ∈ ((P.map fun z ↦ (z.2.1, z.2.2)).map Prod.fst).support := by
        rw [hfst₂, PMF.mem_support_iff]; exact ht
      rw [Cslib.Probability.PMF.conditionalSnd_apply _ _ ht₁ s,
        Cslib.Probability.PMF.conditionalSnd_apply _ _ ht₂ u, hfst₁, hfst₂]
      calc P (s, t, u)
          = P (s, t, u) * (P.map fun z ↦ z.2.1) t / (P.map fun z ↦ z.2.1) t :=
            (ENNReal.mul_div_cancel_right ht hne_top).symm
        _ = ((P.map fun z ↦ (z.2.1, z.1)) (t, s) *
              (P.map fun z ↦ (z.2.1, z.2.2)) (t, u)) / (P.map fun z ↦ z.2.1) t := by
            rw [h s t u]
        _ = (P.map fun z ↦ z.2.1) t *
              ((P.map fun z ↦ (z.2.1, z.1)) (t, s) / (P.map fun z ↦ z.2.1) t) *
              ((P.map fun z ↦ (z.2.1, z.2.2)) (t, u) / (P.map fun z ↦ z.2.1) t) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
            calc (P.map fun z ↦ (z.2.1, z.1)) (t, s) * (P.map fun z ↦ (z.2.1, z.2.2)) (t, u) *
                  ((P.map fun z ↦ z.2.1) t)⁻¹
                = ((P.map fun z ↦ z.2.1) t * ((P.map fun z ↦ z.2.1) t)⁻¹) *
                    (P.map fun z ↦ (z.2.1, z.1)) (t, s) *
                    (P.map fun z ↦ (z.2.1, z.2.2)) (t, u) * ((P.map fun z ↦ z.2.1) t)⁻¹ := by
                  rw [ENNReal.mul_inv_cancel ht hne_top, one_mul]
              _ = _ := by ring

/-- Symmetry of the Markov chain condition: `S ↔ T ↔ U` implies `U ↔ T ↔ S`. -/
theorem IsMarkovChain.symm {S T U : Type*} {P : PMF (S × T × U)} (h : IsMarkovChain P) :
    IsMarkovChain (P.map fun (s, t, u) ↦ (u, t, s)) := by
  rw [isMarkovChain_iff_mul] at h ⊢
  intro u t s
  have h1 : (P.map fun (s, t, u) ↦ (u, t, s)) (u, t, s) = P (s, t, u) := by
    classical
    rw [PMF.map_apply, tsum_eq_single (s, t, u)]
    · simp
    · intro z hz
      rw [ite_eq_right]
      intro heq
      exact hz (Prod.ext (congrArg (·.2.2) heq).symm
        (Prod.ext (congrArg (·.2.1) heq).symm (congrArg (·.1) heq).symm))
  have h2 : ((P.map fun (s, t, u) ↦ (u, t, s)).map fun z ↦ z.2.1) =
      P.map fun z ↦ z.2.1 := by
    rw [PMF.map_comp]; rfl
  have h3 : ((P.map fun (s, t, u) ↦ (u, t, s)).map fun z ↦ (z.2.1, z.1)) =
      P.map fun z ↦ (z.2.1, z.2.2) := by
    rw [PMF.map_comp]; rfl
  have h4 : ((P.map fun (s, t, u) ↦ (u, t, s)).map fun z ↦ (z.2.1, z.2.2)) =
      P.map fun z ↦ (z.2.1, z.1) := by
    rw [PMF.map_comp]; rfl
  rw [h1, h2, h3, h4, mul_comm ((P.map fun z ↦ (z.2.1, z.2.2)) (t, u))]
  exact h s t u

/-! ### Section 8: Exact Fractional Product Covers (Definition 8.1) -/

/-- An **exact fractional product cover** of size `α` for a predicate `Q : A → B → Prop`
(Definition 8.1): functions `f : A × Fin α → [0, 1]` and `g : B × Fin α → [0, 1]` such that
`∑ i, f a i * g b i` equals `1` when `Q a b` holds and `0` otherwise. -/
@[ext]
structure ExactFractionalProductCover {A B : Type*} (Q : A → B → Prop) (α : ℕ) where
  /-- Alice's fractional weights `f(a, i) ∈ [0, 1]`. -/
  f : A → Fin α → ℝ
  /-- Bob's fractional weights `g(b, i) ∈ [0, 1]`. -/
  g : B → Fin α → ℝ
  /-- Nonnegativity of `f`. -/
  f_nonneg : ∀ a i, 0 ≤ f a i
  /-- Upper bound `f ≤ 1`. -/
  f_le_one : ∀ a i, f a i ≤ 1
  /-- Nonnegativity of `g`. -/
  g_nonneg : ∀ b i, 0 ≤ g b i
  /-- Upper bound `g ≤ 1`. -/
  g_le_one : ∀ b i, g b i ≤ 1
  /-- On accepting pairs, the inner product sums to `1`. -/
  sum_eq_one : ∀ a b, Q a b → ∑ i : Fin α, f a i * g b i = 1
  /-- On rejecting pairs, the inner product sums to `0`. -/
  sum_eq_zero : ∀ a b, ¬ Q a b → ∑ i : Fin α, f a i * g b i = 0

/-- Every term `f a i * g b i` of an exact fractional product cover is nonnegative. -/
theorem ExactFractionalProductCover.mul_nonneg {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) (a : A) (b : B) (i : Fin α) :
    0 ≤ C.f a i * C.g b i :=
  _root_.mul_nonneg (C.f_nonneg a i) (C.g_nonneg b i)

/-- On rejecting pairs, every individual product term `f a i * g b i` vanishes. -/
theorem ExactFractionalProductCover.mul_eq_zero_of_not {A B : Type*} {Q : A → B → Prop} {α : ℕ}
    (C : ExactFractionalProductCover Q α) {a : A} {b : B} (h : ¬ Q a b) (i : Fin α) :
    C.f a i * C.g b i = 0 := by
  have hsum := C.sum_eq_zero a b h
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ C.mul_nonneg a b j).mp hsum i (mem_univ i)

/-! ### Section 9: No-Signaling Strategies and Value (Definitions 9.1–9.2) -/

/-- A **no-signaling strategy** for a two-prover game with question sets `X`, `Y` and answer sets
`A`, `B` (Definition 9.1, kernel form): a conditional joint answer distribution
`answers x y : PMF (A × B)` whose Alice marginal depends only on `x` and whose Bob marginal
depends only on `y`. -/
@[ext]
structure NoSignalingStrategy (X Y A B : Type*) where
  /-- Conditional distribution of the answer pair `(a, b)` given questions `(x, y)`. -/
  answers : X → Y → PMF (A × B)
  /-- Alice's marginal distribution does not depend on Bob's question `y`. -/
  alice_indep : ∀ x y y', (answers x y).map Prod.fst = (answers x y').map Prod.fst
  /-- Bob's marginal distribution does not depend on Alice's question `x`. -/
  bob_indep : ∀ x x' y, (answers x y).map Prod.snd = (answers x' y).map Prod.snd

/-- A pair of randomized functions `(ha, hb)` driven by shared randomness `ρ : PMF R` is
**no-signaling** (Definition 9.1) if the distribution of `ha x y R` does not depend on `y` and the
distribution of `hb x y R` does not depend on `x`. -/
def IsNoSignalingPair {X Y A B R : Type*} (ρ : PMF R)
    (ha : X → Y → R → A) (hb : X → Y → R → B) : Prop :=
  (∀ x y y', ρ.map (fun r ↦ ha x y r) = ρ.map (fun r ↦ ha x y' r)) ∧
  (∀ x x' y, ρ.map (fun r ↦ hb x y r) = ρ.map (fun r ↦ hb x' y r))

/-- Every deterministic strategy `(ha, hb)` is a no-signaling strategy. -/
noncomputable def NoSignalingStrategy.ofDeterministic {X Y A B : Type*}
    (ha : X → A) (hb : Y → B) : NoSignalingStrategy X Y A B where
  answers x y := PMF.pure (ha x, hb y)
  alice_indep x y y' := by simp only [PMF.pure_map]
  bob_indep x x' y := by simp only [PMF.pure_map]

/-- Every no-signaling pair `(ρ, ha, hb)` induces a `NoSignalingStrategy`. -/
noncomputable def NoSignalingStrategy.ofPair {X Y A B R : Type*} {ρ : PMF R}
    {ha : X → Y → R → A} {hb : X → Y → R → B} (h : IsNoSignalingPair ρ ha hb) :
    NoSignalingStrategy X Y A B where
  answers x y := ρ.map fun r ↦ (ha x y r, hb x y r)
  alice_indep x y y' := by
    simp only [PMF.map_comp, Function.comp_def]
    exact h.1 x y y'
  bob_indep x x' y := by
    simp only [PMF.map_comp, Function.comp_def]
    exact h.2 x x' y

/-- Every `NoSignalingStrategy` is realized by a no-signaling pair `(ρ, ha, hb)` on a finite
randomness space (when `X`, `Y`, `A`, `B` are finite), proving equivalence with Definition 9.1. -/
theorem NoSignalingStrategy.exists_pair.{u₁, u₂, u₃, u₄}
    {X : Type u₁} {Y : Type u₂} {A : Type u₃} {B : Type u₄}
    [Finite X] [Finite Y] [Finite A] [Finite B]
    (S : NoSignalingStrategy X Y A B) :
    ∃ (R : Type (max u₁ u₂ u₃ u₄)) (ρ : PMF R) (ha : X → Y → R → A) (hb : X → Y → R → B),
      IsNoSignalingPair ρ ha hb ∧
      ∀ x y, ρ.map (fun r ↦ (ha x y r, hb x y r)) = S.answers x y := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let ρ : PMF (X × Y → A × B) := Cslib.Probability.PMF.pi (Function.uncurry S.answers)
  let ha : X → Y → (X × Y → A × B) → A := fun x y r ↦ (r (x, y)).1
  let hb : X → Y → (X × Y → A × B) → B := fun x y r ↦ (r (x, y)).2
  have hlaw : ∀ x y, ρ.map (fun r ↦ (ha x y r, hb x y r)) = S.answers x y := fun x y ↦ by
    simpa only [ρ, ha, hb, Prod.mk.eta, Function.uncurry] using
      Cslib.Probability.PMF.pi_map_eval (Function.uncurry S.answers) (x, y)
  refine ⟨X × Y → A × B, ρ, ha, hb, ⟨fun x y y' ↦ ?_, fun x x' y ↦ ?_⟩, hlaw⟩
  · have h1 := congrArg (PMF.map Prod.fst) (hlaw x y)
    have h2 := congrArg (PMF.map Prod.fst) (hlaw x y')
    simp only [PMF.map_comp, Function.comp_def] at h1 h2
    exact h1.trans ((S.alice_indep x y y').trans h2.symm)
  · have h1 := congrArg (PMF.map Prod.snd) (hlaw x y)
    have h2 := congrArg (PMF.map Prod.snd) (hlaw x' y)
    simp only [PMF.map_comp, Function.comp_def] at h1 h2
    exact h1.trans ((S.bob_indep x x' y).trans h2.symm)

/-- The joint distribution of questions and answers under a no-signaling strategy `S`. -/
noncomputable def nsRoundDist {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) : PMF ((X × Y) × (A × B)) :=
  G.questions.bind fun q ↦ (S.answers q.1 q.2).map fun ab ↦ (q, ab)

/-- Characterization of `nsRoundDist` as a `PMF.bind` over questions and answers. -/
theorem nsRoundDist_eq_bind {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) :
    nsRoundDist G S = G.questions.bind fun q ↦ (S.answers q.1 q.2).map fun ab ↦ (q, ab) := by
  rw [nsRoundDist]

/-- Pointwise mass of `nsRoundDist`. -/
theorem nsRoundDist_apply {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    nsRoundDist G S ((x, y), (a, b)) = G.questions (x, y) * S.answers x y (a, b) :=
  Cslib.Probability.PMF.bind_map_prodMk_apply G.questions (fun q ↦ S.answers q.1 q.2) ((x, y), (a,
    b))

/-- The winning probability of a no-signaling strategy `S` on a game `G`. -/
noncomputable def noSignalingWinProb {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) : ℝ :=
  ((nsRoundDist G S).toOuterMeasure {z | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal

/-- Characterization of `noSignalingWinProb` via `nsRoundDist`. -/
theorem noSignalingWinProb_eq {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) :
    noSignalingWinProb G S =
      ((nsRoundDist G S).toOuterMeasure {z | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}).toReal := by
  rw [noSignalingWinProb]

/-- Nonnegativity of the no-signaling winning probability. -/
theorem noSignalingWinProb_nonneg {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) : 0 ≤ noSignalingWinProb G S :=
  ENNReal.toReal_nonneg

/-- Upper bound `≤ 1` on the no-signaling winning probability. -/
theorem noSignalingWinProb_le_one {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) : noSignalingWinProb G S ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _

/-- Deterministic strategies win with their ordinary winning probability when viewed as
no-signaling strategies. -/
@[simp]
theorem noSignalingWinProb_ofDeterministic {X Y A B : Type*} (G : Game X Y A B)
    (ha : X → A) (hb : Y → B) :
    noSignalingWinProb G (NoSignalingStrategy.ofDeterministic ha hb) = G.winProb ha hb := by
  rw [noSignalingWinProb, nsRoundDist, NoSignalingStrategy.ofDeterministic, TwoProverGame.winProb]
  simp only [PMF.pure_map]
  rw [show (fun q : X × Y ↦ PMF.pure (q, ha q.1, hb q.2)) =
      PMF.pure ∘ fun q : X × Y ↦ (q, ha q.1, hb q.2) from rfl,
    PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
  rfl

/-- The **no-signaling value** `v_ns(G)` of a game `G` (Definition 9.2): the supremum of the
winning probability over all no-signaling strategies. -/
noncomputable def noSignalingValue {X Y A B : Type*} (G : Game X Y A B) : ℝ :=
  ⨆ S : NoSignalingStrategy X Y A B, noSignalingWinProb G S

/-- Every no-signaling strategy wins with probability at most `noSignalingValue G`. -/
theorem noSignalingWinProb_le_noSignalingValue {X Y A B : Type*} (G : Game X Y A B)
    (S : NoSignalingStrategy X Y A B) : noSignalingWinProb G S ≤ noSignalingValue G :=
  le_ciSup ⟨1, by rintro _ ⟨T, rfl⟩; exact noSignalingWinProb_le_one G T⟩ S

/-- Upper bound on `noSignalingValue G` from a uniform upper bound on all no-signaling
strategies. -/
theorem noSignalingValue_le {X Y A B : Type*} [Nonempty A] [Nonempty B] {G : Game X Y A B} {r : ℝ}
    (h : ∀ S : NoSignalingStrategy X Y A B, noSignalingWinProb G S ≤ r) :
    noSignalingValue G ≤ r := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have : Nonempty (NoSignalingStrategy X Y A B) :=
    ⟨NoSignalingStrategy.ofDeterministic (fun _ ↦ a₀) (fun _ ↦ b₀)⟩
  exact ciSup_le h

/-- Nonnegativity of `noSignalingValue G` when answer sets are nonempty. -/
theorem noSignalingValue_nonneg {X Y A B : Type*} [Nonempty A] [Nonempty B] (G : Game X Y A B) :
    0 ≤ noSignalingValue G := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  exact (noSignalingWinProb_nonneg G _).trans
    (noSignalingWinProb_le_noSignalingValue G
      (NoSignalingStrategy.ofDeterministic (fun _ ↦ a₀) (fun _ ↦ b₀)))

/-- Upper bound `noSignalingValue G ≤ 1` when answer sets are nonempty. -/
theorem noSignalingValue_le_one {X Y A B : Type*} [Nonempty A] [Nonempty B] (G : Game X Y A B) :
    noSignalingValue G ≤ 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  have : Nonempty (NoSignalingStrategy X Y A B) :=
    ⟨NoSignalingStrategy.ofDeterministic (fun _ ↦ a₀) (fun _ ↦ b₀)⟩
  exact ciSup_le fun S ↦ noSignalingWinProb_le_one G S

/-- The local value of any game is at most its no-signaling value: `v(G) ≤ v_ns(G)`
(Section 9, remark after Definition 9.2). -/
theorem gameValue_le_noSignalingValue {X Y A B : Type*} [Nonempty A] [Nonempty B]
    (G : Game X Y A B) : gameValue G ≤ noSignalingValue G := by
  refine ciSup_le fun ha ↦ ciSup_le fun hb ↦ ?_
  rw [← noSignalingWinProb_ofDeterministic G ha hb]
  exact noSignalingWinProb_le_noSignalingValue G _

/-- Winning event on a set `C` of coordinates for a no-signaling strategy on `G^n`. -/
def nsWinsOn {X Y A B : Type*} (G : Game X Y A B) {n : ℕ} (C : Finset (Fin n)) :
    Set (((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B))) :=
  {z | ∀ i ∈ C, G.accepts (z.1.1 i) (z.1.2 i) (z.2.1 i) (z.2.2 i)}

/-- Membership characterization for `nsWinsOn`. -/
theorem mem_nsWinsOn_iff {X Y A B : Type*} (G : Game X Y A B) {n : ℕ} (C : Finset (Fin n))
    (z : ((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B))) :
    z ∈ nsWinsOn G C ↔ ∀ i ∈ C, G.accepts (z.1.1 i) (z.1.2 i) (z.2.1 i) (z.2.2 i) := by
  rfl

/-- Probability that a no-signaling strategy `S` for `G^n` wins all coordinates in `C`. -/
noncomputable def nsWinProbOn {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (C : Finset (Fin n)) : ℝ :=
  ((nsRoundDist (G.pow n) S).toOuterMeasure (nsWinsOn G C)).toReal

/-- Characterization of `nsWinProbOn` via `nsRoundDist` and `nsWinsOn`. -/
theorem nsWinProbOn_eq {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (C : Finset (Fin n)) :
    nsWinProbOn G S C = ((nsRoundDist (G.pow n) S).toOuterMeasure (nsWinsOn G C)).toReal := by
  rw [nsWinProbOn]

/-- Winning the empty set of coordinates has probability `1`. -/
@[simp]
theorem nsWinProbOn_empty {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    nsWinProbOn G S ∅ = 1 := by
  have h : nsWinsOn G (∅ : Finset (Fin n)) = Set.univ := by
    ext z; simp [nsWinsOn]
  rw [nsWinProbOn, h, (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _),
    ENNReal.toReal_one]

/-- Winning all coordinates equals the no-signaling winning probability on `G^n`. -/
theorem nsWinProbOn_univ {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    nsWinProbOn G S univ = noSignalingWinProb (G.pow n) S := by
  have h : nsWinsOn G (univ : Finset (Fin n)) =
      {z | (G.pow n).accepts z.1.1 z.1.2 z.2.1 z.2.2} := by
    ext z; simp [nsWinsOn, TwoProverGame.pow]
  rw [nsWinProbOn, noSignalingWinProb, h]

/-- Nonnegativity of `nsWinProbOn`. -/
theorem nsWinProbOn_nonneg {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (C : Finset (Fin n)) : 0 ≤ nsWinProbOn G S C :=
  ENNReal.toReal_nonneg

/-- Winning more coordinates is less likely under any no-signaling strategy. -/
theorem nsWinProbOn_anti {X Y A B : Type*} [Finite X] [Finite Y]
    (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B)) :
    Antitone (nsWinProbOn G S) := fun _ _ hCD ↦
  Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun _ hz i hi ↦ hz i (hCD hi)

/-- Winning `C ∪ D` is the intersection of winning `C` and winning `D`. -/
theorem nsWinsOn_union {X Y A B : Type*} (G : Game X Y A B) {n : ℕ} (C D : Finset (Fin n)) :
    nsWinsOn G (C ∪ D) = nsWinsOn G C ∩ nsWinsOn G D := by
  ext z
  simp only [nsWinsOn, Finset.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr hi)⟩,
    fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩

/-! ### Section 10.1: The Fortnow / Feige–Lovász Non-Triviality Game -/

/-- Support of the query distribution for the Fortnow / Feige–Lovász game:
`{(false, false), (false, true), (true, false)}`. -/
def fortnowSupport : Finset (Bool × Bool) :=
  {(false, false), (false, true), (true, false)}

/-- The query support `fortnowSupport` is nonempty. -/
theorem fortnowSupport_nonempty : fortnowSupport.Nonempty :=
  ⟨(false, false), by simp [fortnowSupport]⟩

/-- The query support `fortnowSupport` has cardinality `3`. -/
theorem card_fortnowSupport : fortnowSupport.card = 3 := by decide

/-- Membership characterization for `fortnowSupport`. -/
theorem mem_fortnowSupport_iff (q : Bool × Bool) :
    q ∈ fortnowSupport ↔ q = (false, false) ∨ q = (false, true) ∨ q = (true, false) := by
  simp [fortnowSupport]

/-- The Fortnow / Feige–Lovász 2-bit game (Section 10.1, Equation (10.1)):
`P_{XY}` is uniform over `{(0, 0), (0, 1), (1, 0)}` and `Q(x, y, a, b) := ((x ∨ a) ≠ (y ∨ b))`. -/
noncomputable def fortnowGame : Game Bool Bool Bool Bool where
  questions := uniformOfFinset fortnowSupport fortnowSupport_nonempty
  accepts x y a b := (x || a) ≠ (y || b)

/-- Pointwise evaluation of `fortnowGame.questions`. -/
theorem fortnowGame_questions_apply (q : Bool × Bool) :
    fortnowGame.questions q = if q ∈ fortnowSupport then (3 : ENNReal)⁻¹ else 0 := by
  rw [fortnowGame, Cslib.Probability.PMF.uniformOfFinset_apply, card_fortnowSupport]
  norm_num

/-- Acceptance predicate of `fortnowGame`. -/
@[simp]
theorem fortnowGame_accepts (x y a b : Bool) :
    fortnowGame.accepts x y a b ↔ (x || a) ≠ (y || b) := by
  rfl

end Papers.toc_v005a008
