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

public import Papers.toc_v005a008.Defs
public import Papers.toc_v005a008.Preliminaries
public import Papers.toc_v005a008.FractionalCover
import CslibFrontier.Computability.PCP.ParallelRepetition.CoordinateModel
import CslibFrontier.Probability.CorrelatedSampling.Embeddability
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.ProductConditioning
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Coupling
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.OptimalCoupling
import Mathlib.Algebra.Order.Chebyshev

/-!
# No-Signaling Parallel Repetition and Non-Triviality Counterexample (Sections 9 & 10.1)

Formalizes Section 9 and Section 10.1 of Thomas Holenstein's *Parallel Repetition:
Simplifications and the No-Signaling Case* (Theory of Computing, 2009;
`doi:10.4086/toc.2009.v005a008`), together with concrete non-vacuity witnesses on intended-domain
games.

## Main results

* `lemma_9_4`: marginal-preserving coupling moving `P_{S₁ T}` to match marginal `P_{S₂}` while
  keeping `P_T` fixed and moving by at most `‖P_{S₁} - P_{S₂}‖` (Lemma 9.4).
* `lemma_9_5`: rounding an approximately no-signaling joint distribution `P_{XYST}` to an exact
  no-signaling conditional distribution `P_{S' T' | X Y}` within distance `3 ε₁ + 2 ε₂`
  (Lemma 9.5).
* `lemma_9_6`, `lemma_9_6_tuple`: no-signaling coordinate-selection bound with exact constant
  `10` and base-2 logarithms (Lemma 9.6, Equation (9.9)).
* `theorem_9_3`: the **No-Signaling Parallel Repetition Theorem**:
  `v_ns(G^n) ≤ (1 - (1 - v_ns(G))² / 1000)^n` (Theorem 9.3, Equation (9.1)).
* `noSignalingValue_pow_le_self`: `v_ns(G^n) ≤ v_ns(G)` for `n ≥ 1`.
* `fortnowGame_value_eq`, `fortnowGame_pow_two_value_eq`, `fortnowGame_noSignalingValue_eq`,
  `fortnowGame_pow_two_noSignalingValue_eq`, `fortnowGame_non_triviality`: the Fortnow /
  Feige–Lovász game satisfies `v(G) = v(G²) = v_ns(G) = v_ns(G²) = 2 / 3 > 4 / 9`
  (Section 10.1, Equation (10.2)).
* Concrete non-vacuity witnesses for Theorem 2.5, Theorem 8.2 (`α = 2` and `α = 1`), and
  Theorem 9.3.
-/

public section

namespace Papers.toc_v005a008

open Finset
open Cslib.PCP
open Cslib.PCP.ParallelRepetition
open Cslib.Probability.PMF
  (pi conditionalSnd dist_bind_pair dist_bind_le dist_map_le dist_map_map_le
   exists_coupling_toReal_eq_dist toOuterMeasure_toReal_pos_iff toOuterMeasure_toReal_le_one
   abs_toOuterMeasure_toReal_sub_le_dist sum_sq_dist_map_filter_le)
open Cslib.Probability.CorrelatedSampling
  (condX condY withKernel dist_withKernel_condX_le dist_withKernel_condY_le)
open scoped ENNReal Cslib.Probability.PMF

/-! ### Section 9: Marginal-Preserving Coupling and No-Signaling Rounding (Lemmas 9.4–9.5) -/

/-- **Lemma 9.4**: given finite distributions `P₁` on `S × T` and `P₂` on `S`, there exists a
distribution `Q` on `S × T` with `‖Q - P₁‖ ≤ ‖P₁.map Prod.fst - P₂‖`, `Q.map Prod.fst = P₂`,
and `Q.map Prod.snd = P₁.map Prod.snd`. -/
theorem lemma_9_4 {S T : Type*} [Fintype S] [Fintype T] (P₁ : PMF (S × T)) (P₂ : PMF S) :
    ∃ Q : PMF (S × T),
      dist Q P₁ ≤ dist (P₁.map Prod.fst) P₂ ∧
      Q.map Prod.fst = P₂ ∧
      Q.map Prod.snd = P₁.map Prod.snd := by
  classical
  obtain ⟨ω, hfst, hsnd, hdis⟩ := exists_coupling_toReal_eq_dist (P₁.map Prod.fst) P₂
  set J : PMF ((S × S) × T) := ω.bind fun ss ↦ (conditionalSnd P₁ ss.1).map (ss, ·)
  set Q : PMF (S × T) := J.map fun z ↦ (z.1.2, z.2)
  have hJ1 : J.map (fun z ↦ (z.1.1, z.2)) = P₁ := by
    have h1 : J.map (fun z ↦ (z.1.1, z.2)) =
        (ω.map Prod.fst).bind fun s₁ ↦ (conditionalSnd P₁ s₁).map (s₁, ·) := by
      rw [PMF.map_bind, PMF.bind_map]
      congr 1; funext ss; rw [PMF.map_comp]; rfl
    rw [h1, hfst, Cslib.Probability.PMF.bind_conditionalSnd]
  refine ⟨Q, ?_, ?_, ?_⟩
  · nth_rewrite 1 [← hJ1]
    refine (dist_map_map_le J (fun z ↦ (z.1.2, z.2)) (fun z ↦ (z.1.1, z.2))).trans ?_
    have hpre : {z : (S × S) × T | (z.1.2, z.2) ≠ (z.1.1, z.2)} =
        Prod.fst ⁻¹' {ss : S × S | ss.1 ≠ ss.2} := by
      ext ⟨⟨s₁, s₂⟩, t⟩
      simp [ne_comm]
    rw [hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.map_fst_bind_pair, hdis]
  · calc Q.map Prod.fst = (J.map Prod.fst).map Prod.snd := by
          rw [PMF.map_comp, PMF.map_comp]; rfl
      _ = ω.map Prod.snd := by rw [Cslib.Probability.PMF.map_fst_bind_pair]
      _ = P₂ := hsnd
  · calc Q.map Prod.snd = (J.map fun z ↦ (z.1.1, z.2)).map Prod.snd := by
          rw [PMF.map_comp, PMF.map_comp]; rfl
      _ = P₁.map Prod.snd := by rw [hJ1]

/-- **Lemma 9.5**: given `P₀` on `X × Y` and `P` on `(X × Y) × (S × T)` satisfying
`‖P₀ P_{S | X} - P_{XYS}‖ ≤ ε₁` and `‖P₀ P_{T | Y} - P_{XYT}‖ ≤ ε₂`, there exists a
no-signaling strategy `ns : NoSignalingStrategy X Y S T` such that
`‖P₀ ⊗ ns - P‖ ≤ 3 ε₁ + 2 ε₂`. -/
theorem lemma_9_5 {X Y S T : Type*} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    (P₀ : PMF (X × Y)) (P : PMF ((X × Y) × (S × T))) {ε₁ ε₂ : ℝ}
    (h₁ : dist (withKernel P₀ fun xy ↦ condX (P.map fun z ↦ (z.1, z.2.1)) xy.1)
      (P.map fun z ↦ (z.1, z.2.1)) ≤ ε₁)
    (h₂ : dist (withKernel P₀ fun xy ↦ condY (P.map fun z ↦ (z.1, z.2.2)) xy.2)
      (P.map fun z ↦ (z.1, z.2.2)) ≤ ε₂) :
    ∃ ns : NoSignalingStrategy X Y S T,
      dist (P₀.bind fun xy ↦ (ns.answers xy.1 xy.2).map (xy, ·)) P ≤ 3 * ε₁ + 2 * ε₂ := by
  classical
  set PS := P.map fun z ↦ (z.1, z.2.1)
  set PT := P.map fun z ↦ (z.1, z.2.2)
  set KS : X → PMF S := condX PS
  set KT : Y → PMF T := condY PT
  -- Step 1: adjust Alice's marginal to `KS x` for each `(x, y)` via Lemma 9.4.
  have hstep1 : ∀ x y, ∃ Q₀ : PMF (S × T),
      dist Q₀ (conditionalSnd P (x, y)) ≤ dist ((conditionalSnd P (x, y)).map Prod.fst) (KS x) ∧
      Q₀.map Prod.fst = KS x ∧
      Q₀.map Prod.snd = (conditionalSnd P (x, y)).map Prod.snd := fun x y ↦
    lemma_9_4 (conditionalSnd P (x, y)) (KS x)
  choose Q₀ hQ₀_dist hQ₀_fst hQ₀_snd using hstep1
  -- Step 2: adjust Bob's marginal to `KT y` while preserving Alice's marginal `KS x`.
  have hstep2 : ∀ x y, ∃ Q₁ : PMF (S × T),
      dist Q₁ (Q₀ x y) ≤ dist ((Q₀ x y).map Prod.snd) (KT y) ∧
      Q₁.map Prod.snd = KT y ∧
      Q₁.map Prod.fst = (Q₀ x y).map Prod.fst := by
    intro x y
    obtain ⟨Q₁', hd, hfst, hsnd⟩ := lemma_9_4 ((Q₀ x y).map Prod.swap) (KT y)
    refine ⟨Q₁'.map Prod.swap, ?_, ?_, ?_⟩
    · have hswap_back : ((Q₀ x y).map Prod.swap).map Prod.swap = Q₀ x y := by
        rw [PMF.map_comp, Prod.swap_swap_eq, PMF.map_id]
      have hfst_swap : ((Q₀ x y).map Prod.swap).map Prod.fst = (Q₀ x y).map Prod.snd := by
        rw [PMF.map_comp]; rfl
      calc dist (Q₁'.map Prod.swap) (Q₀ x y)
          = dist (Q₁'.map Prod.swap) (((Q₀ x y).map Prod.swap).map Prod.swap) := by rw [hswap_back]
        _ ≤ dist Q₁' ((Q₀ x y).map Prod.swap) := dist_map_le _ _ Prod.swap
        _ ≤ dist (((Q₀ x y).map Prod.swap).map Prod.fst) (KT y) := hd
        _ = dist ((Q₀ x y).map Prod.snd) (KT y) := by rw [hfst_swap]
    · calc (Q₁'.map Prod.swap).map Prod.snd = Q₁'.map Prod.fst := by rw [PMF.map_comp]; rfl
        _ = KT y := hfst
    · calc (Q₁'.map Prod.swap).map Prod.fst = Q₁'.map Prod.snd := by rw [PMF.map_comp]; rfl
        _ = ((Q₀ x y).map Prod.swap).map Prod.snd := hsnd
        _ = (Q₀ x y).map Prod.fst := by rw [PMF.map_comp]; rfl
  choose Q₁ hQ₁_dist hQ₁_snd hQ₁_fst using hstep2
  let ns : NoSignalingStrategy X Y S T :=
    { answers := Q₁
      alice_indep := fun x y y' ↦ by rw [hQ₁_fst, hQ₁_fst, hQ₀_fst, hQ₀_fst]
      bob_indep := fun x x' y ↦ by rw [hQ₁_snd, hQ₁_snd] }
  refine ⟨ns, ?_⟩
  -- Marginals of `P₀` and `P` are within both `ε₁` and `ε₂`.
  have hP_le₁ : dist P₀ (P.map Prod.fst) ≤ ε₁ := by
    have hL : (withKernel P₀ fun xy ↦ KS xy.1).map Prod.fst = P₀ :=
      Cslib.Probability.PMF.map_fst_bind_pair _ _
    have hR : PS.map Prod.fst = P.map Prod.fst := by rw [PMF.map_comp]; rfl
    rw [← hR, ← hL]
    exact (dist_map_le _ _ Prod.fst).trans h₁
  have hP_le₂ : dist P₀ (P.map Prod.fst) ≤ ε₂ := by
    have hL : (withKernel P₀ fun xy ↦ KT xy.2).map Prod.fst = P₀ :=
      Cslib.Probability.PMF.map_fst_bind_pair _ _
    have hR : PT.map Prod.fst = P.map Prod.fst := by rw [PMF.map_comp]; rfl
    rw [← hR, ← hL]
    exact (dist_map_le _ _ Prod.fst).trans h₂
  -- Decompose `PS` and `PT` via `bind_conditionalSnd P`.
  have hPS_eq : PS = (P.map Prod.fst).bind fun xy ↦
      ((conditionalSnd P xy).map Prod.fst).map (xy, ·) := by
    have h := congrArg (PMF.map fun z : (X × Y) × (S × T) ↦ (z.1, z.2.1))
      (Cslib.Probability.PMF.bind_conditionalSnd P)
    simpa only [PS, PMF.map_bind, PMF.map_comp, Function.comp_def] using h.symm
  have hPT_eq : PT = (P.map Prod.fst).bind fun xy ↦
      ((conditionalSnd P xy).map Prod.snd).map (xy, ·) := by
    have h := congrArg (PMF.map fun z : (X × Y) × (S × T) ↦ (z.1, z.2.2))
      (Cslib.Probability.PMF.bind_conditionalSnd P)
    simpa only [PT, PMF.map_bind, PMF.map_comp, Function.comp_def] using h.symm
  have hS_bound : dist (withKernel (P.map Prod.fst) fun xy ↦ KS xy.1) PS ≤ 2 * ε₁ := by
    calc dist (withKernel (P.map Prod.fst) fun xy ↦ KS xy.1) PS
        ≤ dist (withKernel (P.map Prod.fst) fun xy ↦ KS xy.1) (withKernel P₀ fun xy ↦ KS xy.1) +
          dist (withKernel P₀ fun xy ↦ KS xy.1) PS := dist_triangle _ _ _
      _ ≤ dist (P.map Prod.fst) P₀ + ε₁ := add_le_add (dist_bind_le _ _ _) h₁
      _ ≤ ε₁ + ε₁ := by rw [dist_comm]; linarith
      _ = 2 * ε₁ := by ring
  have hT_bound : dist (withKernel (P.map Prod.fst) fun xy ↦ KT xy.2) PT ≤ 2 * ε₂ := by
    calc dist (withKernel (P.map Prod.fst) fun xy ↦ KT xy.2) PT
        ≤ dist (withKernel (P.map Prod.fst) fun xy ↦ KT xy.2) (withKernel P₀ fun xy ↦ KT xy.2) +
          dist (withKernel P₀ fun xy ↦ KT xy.2) PT := dist_triangle _ _ _
      _ ≤ dist (P.map Prod.fst) P₀ + ε₂ := add_le_add (dist_bind_le _ _ _) h₂
      _ ≤ ε₂ + ε₂ := by rw [dist_comm]; linarith
      _ = 2 * ε₂ := by ring
  have hmid : dist ((P.map Prod.fst).bind fun xy ↦ (Q₁ xy.1 xy.2).map (xy, ·)) P ≤
      2 * ε₁ + 2 * ε₂ := by
    nth_rewrite 2 [← Cslib.Probability.PMF.bind_conditionalSnd P]
    rw [dist_bind_pair]
    calc ∑ xy, ((P.map Prod.fst) xy).toReal * dist (Q₁ xy.1 xy.2) (conditionalSnd P xy)
        ≤ ∑ xy, ((P.map Prod.fst) xy).toReal *
            (dist ((conditionalSnd P xy).map Prod.fst) (KS xy.1) +
             dist ((conditionalSnd P xy).map Prod.snd) (KT xy.2)) := by
          refine Finset.sum_le_sum fun xy _ ↦
            mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          calc dist (Q₁ xy.1 xy.2) (conditionalSnd P xy)
              ≤ dist (Q₁ xy.1 xy.2) (Q₀ xy.1 xy.2) + dist (Q₀ xy.1 xy.2) (conditionalSnd P xy) :=
                dist_triangle _ _ _
            _ ≤ dist ((Q₀ xy.1 xy.2).map Prod.snd) (KT xy.2) +
                dist ((conditionalSnd P xy).map Prod.fst) (KS xy.1) :=
                add_le_add (hQ₁_dist xy.1 xy.2) (hQ₀_dist xy.1 xy.2)
            _ = _ := by rw [hQ₀_snd]; ring
      _ = (∑ xy, ((P.map Prod.fst) xy).toReal *
            dist (KS xy.1) ((conditionalSnd P xy).map Prod.fst)) +
          (∑ xy, ((P.map Prod.fst) xy).toReal *
            dist (KT xy.2) ((conditionalSnd P xy).map Prod.snd)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, dist_comm (KS _) _, dist_comm (KT _) _]
      _ = dist (withKernel (P.map Prod.fst) fun xy ↦ KS xy.1) PS +
          dist (withKernel (P.map Prod.fst) fun xy ↦ KT xy.2) PT := by
          rw [hPS_eq, hPT_eq, withKernel, withKernel, dist_bind_pair, dist_bind_pair]
      _ ≤ 2 * ε₁ + 2 * ε₂ := add_le_add hS_bound hT_bound
  calc dist (P₀.bind fun xy ↦ (Q₁ xy.1 xy.2).map (xy, ·)) P
      ≤ dist (P₀.bind fun xy ↦ (Q₁ xy.1 xy.2).map (xy, ·))
          ((P.map Prod.fst).bind fun xy ↦ (Q₁ xy.1 xy.2).map (xy, ·)) +
        dist ((P.map Prod.fst).bind fun xy ↦ (Q₁ xy.1 xy.2).map (xy, ·)) P :=
        dist_triangle _ _ _
    _ ≤ dist P₀ (P.map Prod.fst) + (2 * ε₁ + 2 * ε₂) := add_le_add (dist_bind_le _ _ _) hmid
    _ ≤ 3 * ε₁ + 2 * ε₂ := by linarith

/-! ### Section 9: No-Signaling Coordinate Selection and Parallel Repetition (Lemma 9.6, Thm 9.3) -/

/-- Swap the two players of a game. -/
private noncomputable def Game.swap {X Y A B : Type*} (G : Game X Y A B) : Game Y X B A where
  questions := G.questions.map Prod.swap
  accepts y x b a := G.accepts x y a b

/-- Swap the two players of a no-signaling strategy. -/
private noncomputable def NoSignalingStrategy.swap {X Y A B : Type*}
    (S : NoSignalingStrategy X Y A B) : NoSignalingStrategy Y X B A where
  answers y x := (S.answers x y).map Prod.swap
  alice_indep y x x' := by
    simp only [PMF.map_comp, Function.comp_def]
    exact S.bob_indep x x' y
  bob_indep y y' x := by
    simp only [PMF.map_comp, Function.comp_def]
    exact S.alice_indep x y y'

/-- Helper: under a no-signaling strategy `S` for `G^n` conditioned on `W_C`, Alice's marginals
satisfy Equation (9.10):
`∑_{j ∉ C} ‖P_{X_j Y_j A_j | W} - P_{XY} P_{A_j | X_j, W}‖ ≤ 2 √(#Cᶜ ln (1 / Pr[W]) / 2)`. -/
private theorem sum_dist_ns_alice_le {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Finite B] [Nonempty B] (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {C : Finset (Fin n)}
    (hC : ∃ z ∈ nsWinsOn G C, z ∈ (nsRoundDist (G.pow n) S).support) :
    let Q := (nsRoundDist (G.pow n) S).filter (nsWinsOn G C) hC
    ∑ j : {i // i ∉ C},
        dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j))
          (withKernel G.questions fun xy ↦
            condX (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)) xy.1) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / nsWinProbOn G S C) / 2) := by
  classical
  have := Fintype.ofFinite B
  intro Q
  set R := nsRoundDist (G.pow n) S
  -- Obtain a witness `y₀` for the dummy `Y`-coordinate (from `hC`).
  obtain ⟨z₀, -, -⟩ := hC
  let y₀ : Fin n → Y := z₀.1.2
  let aliceMarg : (Fin n → X) → PMF (Fin n → A) := fun x ↦ (S.answers x y₀).map Prod.fst
  have halice : ∀ x y, (S.answers x y).map Prod.fst = aliceMarg x := fun x y ↦
    S.alice_indep x y y₀
  -- Step 1: Apply `sum_dist_filter_hidden_le` with `T = (X^n, A^n)`, `U = (Y_j)_{j ∉ C}`,
  -- hidden `E = ((Y_i)_{i ∈ C}, B^n)`.
  let Ψ : ((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B)) →
      ((Fin n → X) × (Fin n → A)) × (({i // i ∉ C} → Y) × ((C → Y) × (Fin n → B))) :=
    fun ((x, y), (a, b)) ↦ ((x, a), (fun j ↦ y j, (fun i ↦ y i, b)))
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨⟨x₁, y₁⟩, ⟨a₁, b₁⟩⟩ ⟨⟨x₂, y₂⟩, ⟨a₂, b₂⟩⟩ h
    simp only [Ψ, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨hy_out, hy_in, rfl⟩⟩ := h
    have hy : y₁ = y₂ := funext fun i ↦ by
      by_cases hi : i ∈ C
      · exact congrFun hy_in ⟨i, hi⟩
      · exact congrFun hy_out ⟨i, hi⟩
    rw [hy]
  let RΨ := R.map Ψ
  let μ : PMF ((Fin n → X) × (Fin n → A)) := RΨ.map Prod.fst
  let K : ∀ _ : {i // i ∉ C}, ((Fin n → X) × (Fin n → A)) → PMF Y :=
    fun j t ↦ conditionalSnd G.questions (t.1 j)
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let defaultE : (C → Y) × (Fin n → B) := (fun i ↦ y₀ i, fun _ ↦ b₀)
  let J : ((Fin n → X) × (Fin n → A)) → PMF (({i // i ∉ C} → Y) × ((C → Y) × (Fin n → B))) :=
    fun t ↦ if t ∈ μ.support then conditionalSnd RΨ t
            else (pi fun j ↦ K j t).map (·, defaultE)
  -- Key property of `R` (no-signaling): given `(x, a)`, the free `y_j`'s are independent with
  -- marginal `K j (x, a) = P_{Y | X = x_j}`.
  have hR_apply : ∀ x y a b, R ((x, y), (a, b)) =
      (∏ i : Fin n, G.questions (x i, y i)) * S.answers x y (a, b) := fun x y a b ↦ by
    dsimp only [R]
    rw [nsRoundDist_apply]
    congr 1
    rw [TwoProverGame.pow, PMF.map_apply, tsum_eq_single (fun i ↦ (x i, y i))]
    · simp [Cslib.Probability.PMF.pi_apply]
    · intro q hq
      rw [ite_eq_right]; intro heq
      exact hq (funext fun i ↦ Prod.ext (congrFun (congrArg Prod.fst heq) i).symm
        (congrFun (congrArg Prod.snd heq) i).symm)
  have hμ_apply : ∀ x a, μ (x, a) =
      (∏ i : Fin n, (G.questions.map Prod.fst) (x i)) * aliceMarg x a := fun x a ↦ by
    have hμ_eq : μ = R.map fun z ↦ (z.1.1, z.2.1) := by
      dsimp only [μ, RΨ]; rw [PMF.map_comp]; rfl
    rw [hμ_eq, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans ∑ xy : (Fin n → X) × (Fin n → Y),
        if x = xy.1 then (∏ i : Fin n, G.questions (x i, xy.2 i)) * aliceMarg x a else 0
    · refine Finset.sum_congr rfl fun ⟨x', y⟩ _ ↦ ?_
      by_cases hx : x = x'
      · subst hx
        rw [ite_eq_left rfl, Fintype.sum_prod_type, Finset.sum_eq_single a]
        · simp only [↓reduceIte, hR_apply, ← Finset.mul_sum]
          congr 1
          rw [← halice x y, Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
        · intro a' _ ha'
          exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm ha']
        · intro h; exact absurd (mem_univ a) h
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp [hx]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte, ← Finset.sum_mul]
        congr 1
        rw [← Fintype.prod_sum (fun i y ↦ G.questions (x i, y))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx']
      · intro h; exact absurd (mem_univ x) h
  have hJ_fst : ∀ t, (J t).map Prod.fst = pi fun j ↦ K j t := by
    rintro ⟨x, a⟩
    dsimp only [J]
    by_cases ht : (x, a) ∈ μ.support
    · rw [ite_eq_left ht]
      ext u
      rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype,
        Cslib.Probability.PMF.pi_apply]
      -- Compute `∑ e, conditionalSnd RΨ (x, a) (u, e)` via `marginal_mul_conditionalSnd`.
      have hμ0 : μ (x, a) ≠ 0 := (PMF.mem_support_iff _ _).mp ht
      have hμtop : μ (x, a) ≠ ⊤ := PMF.apply_ne_top _ _
      refine (ENNReal.mul_right_inj hμ0 hμtop).mp ?_
      rw [Finset.mul_sum]
      have hterm : ∀ e, μ (x, a) * conditionalSnd RΨ (x, a) (u, e) = RΨ ((x, a), (u, e)) :=
        fun e ↦ Cslib.Probability.PMF.marginal_mul_conditionalSnd RΨ (x, a) (u, e)
      simp_rw [hterm]
      -- Sum `RΨ ((x, a), (u, (yC, b)))` over `(yC, b)`.
      rw [Fintype.sum_prod_type]
      have hsum_b : ∀ yC : C → Y,
          let y : Fin n → Y := (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ ↦ Y).symm (yC, u)
          ∑ b : Fin n → B, RΨ ((x, a), (u, (yC, b))) =
            (∏ i : Fin n, G.questions (x i, y i)) * aliceMarg x a := by
        intro yC y
        have hpt : ∀ b : Fin n → B, RΨ ((x, a), (u, (yC, b))) = R ((x, y), (a, b)) := fun b ↦ by
          dsimp only [RΨ]
          rw [PMF.map_apply, tsum_eq_single ((x, y), (a, b))]
          · have hψ : Ψ ((x, y), (a, b)) = ((x, a), (u, (yC, b))) := by
              simp only [Ψ, Prod.mk.injEq, true_and, and_true]
              refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
              · change (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ ↦ Y).symm (yC, u) j = u j
                simp [Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
              · change (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ ↦ Y).symm (yC, u) i = yC i
                simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
            rw [ite_eq_left hψ.symm]
          · intro z hz
            rw [ite_eq_right]; intro heq
            apply hz
            apply hΨ_inj
            rw [← heq]
            simp only [Ψ, Prod.mk.injEq, true_and, and_true]
            refine ⟨funext fun j ↦ ?_, funext fun i ↦ ?_⟩
            · change u j = (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ ↦ Y).symm (yC, u) j
              simp [Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
            · change yC i = (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ ↦ Y).symm (yC, u) i
              simp [Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
        simp_rw [hpt, hR_apply, ← Finset.mul_sum]
        congr 1
        rw [← halice x y, Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
      simp_rw [hsum_b]
      rw [← Finset.sum_mul]
      have hfactor_y : ∀ yC : C → Y,
          let y : Fin n → Y := (Equiv.piEquivPiSubtypeProd (· ∈ C) fun _ ↦ Y).symm (yC, u)
          ∏ i : Fin n, G.questions (x i, y i) =
            (∏ i : C, G.questions (x i, yC i)) *
              ∏ j : {i // i ∉ C}, G.questions (x j, u j) := by
        intro yC y
        have hsub := Finset.prod_subtype Cᶜ (p := (· ∉ C)) (F := inferInstance)
          (fun _ ↦ Finset.mem_compl) (fun i ↦ G.questions (x i, y i))
        rw [← Finset.prod_mul_prod_compl C, ← Finset.prod_coe_sort C, hsub]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [y, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp [y, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
      simp_rw [hfactor_y, ← Finset.sum_mul]
      rw [← Fintype.prod_sum (fun (i : C) (y : Y) ↦ G.questions (x i, y))]
      have hC_sum : (∏ i : C, ∑ y : Y, G.questions (x i, y)) =
          ∏ i : C, (G.questions.map Prod.fst) (x i) :=
        Finset.prod_congr rfl fun i _ ↦ by
          rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype]
      rw [hC_sum, hμ_apply]
      have hsplitX : (∏ i : Fin n, (G.questions.map Prod.fst) (x i)) =
          (∏ i : C, (G.questions.map Prod.fst) (x i)) *
            ∏ j : {i // i ∉ C}, (G.questions.map Prod.fst) (x j) := by
        rw [← Finset.prod_mul_prod_compl C, ← Finset.prod_coe_sort C,
          Finset.prod_subtype Cᶜ (fun _ ↦ Finset.mem_compl) _]
      rw [hsplitX]
      have hK_mul : (∏ j : {i // i ∉ C}, (G.questions.map Prod.fst) (x j)) *
          (∏ j : {i // i ∉ C}, K j (x, a) (u j)) =
          ∏ j : {i // i ∉ C}, G.questions (x j, u j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦
          Cslib.Probability.PMF.marginal_mul_conditionalSnd G.questions (x j) (u j)
      calc (∏ i : C, (G.questions.map Prod.fst) (x i)) *
              (∏ j : {i // i ∉ C}, G.questions (x j, u j)) * aliceMarg x a
          = (∏ i : C, (G.questions.map Prod.fst) (x i)) *
              ((∏ j : {i // i ∉ C}, (G.questions.map Prod.fst) (x j)) *
                (∏ j : {i // i ∉ C}, K j (x, a) (u j))) * aliceMarg x a := by rw [hK_mul]
        _ = _ := by ring
    · rw [ite_eq_right ht, PMF.map_comp]
      exact PMF.map_id _
  have hP_eq : (μ.bind fun t ↦ (J t).map (t, ·)) = RΨ := by
    ext ⟨t, v⟩
    conv_rhs => rw [← Cslib.Probability.PMF.bind_conditionalSnd RΨ]
    rw [Cslib.Probability.PMF.bind_map_prodMk_apply,
      Cslib.Probability.PMF.bind_map_prodMk_apply]
    by_cases ht : t ∈ μ.support
    · simp only [J, ite_eq_left ht]; rfl
    · have h0 : μ t = 0 := (PMF.apply_eq_zero_iff _ _).mpr ht
      simp [μ, h0]
  let WΨ : Set (((Fin n → X) × (Fin n → A)) × (({i // i ∉ C} → Y) × ((C → Y) × (Fin n → B)))) :=
    Ψ '' nsWinsOn G C
  have hΨ_pre : Ψ ⁻¹' WΨ = nsWinsOn G C := Set.preimage_image_eq _ hΨ_inj
  have hWΨ : ∃ z ∈ WΨ, z ∈ (μ.bind fun t ↦ (J t).map (t, ·)).support := by
    rw [hP_eq]
    obtain ⟨z, hzW, hzS⟩ := hC
    exact ⟨Ψ z, ⟨z, hzW, rfl⟩, (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hzS, rfl⟩⟩
  have hfilΨ : (μ.bind fun t ↦ (J t).map (t, ·)).filter WΨ hWΨ = Q.map Ψ := by
    simp_rw [hP_eq]
    dsimp only [RΨ]
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hΨ_pre ▸ hC)]
    simp only [Q, R, hΨ_pre]
  have hprobΨ : ((μ.bind fun t ↦ (J t).map (t, ·)).toOuterMeasure WΨ).toReal =
      nsWinProbOn G S C := by
    rw [hP_eq]
    dsimp only [RΨ, R]
    rw [PMF.toOuterMeasure_map_apply, hΨ_pre, nsWinProbOn_eq]
  have hhidden := sum_dist_filter_hidden_le μ K J hJ_fst WΨ hWΨ
  dsimp only at hhidden
  rw [hfilΨ, hprobΨ] at hhidden
  have hfree_card : Fintype.card {i // i ∉ C} = #Cᶜ := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  rw [hfree_card] at hhidden
  -- Marginalize each coordinate `j` from `((X^n, A^n), Y_j)` to `((X_j, Y_j), A_j)`.
  have hstep_A : ∑ j : {i // i ∉ C},
      dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j))
        (((Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)).map (Prod.map Prod.fst id)).bind
          fun (x, a) ↦ (conditionalSnd G.questions x).map fun y ↦ ((x, y), a)) ≤
      Real.sqrt (#Cᶜ * Real.log (1 / nsWinProbOn G S C) / 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hhidden
    let proj : ((Fin n → X) × (Fin n → A)) × Y → (X × Y) × A :=
      fun ((x, a), y) ↦ ((x j, y), a j)
    have hL : ((Q.map Ψ).map fun z ↦ (z.1, z.2.1 j)).map proj =
        Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j) := by
      simp only [PMF.map_comp]; rfl
    have hR : (((Q.map Ψ).map Prod.fst).bind fun t ↦ (K j t).map (t, ·)).map proj =
        ((Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)).map (Prod.map Prod.fst id)).bind
          fun (x, a) ↦ (conditionalSnd G.questions x).map fun y ↦ ((x, y), a) := by
      simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def, K, proj, Ψ]
      rfl
    rw [← hR, ← hL]
    exact dist_map_le _ _ proj
  -- Step 2: Bound `∑ j, dist (P_{X_j Y_j | W}) G.questions` via `sum_sq_dist_map_filter_le`.
  have hpair : ∑ j : {i // i ∉ C}, dist (Q.map fun z ↦ (z.1.1 j, z.1.2 j)) G.questions ≤
      Real.sqrt (#Cᶜ * Real.log (1 / nsWinProbOn G S C) / 2) := by
    let Φ : ((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B)) →
        (Fin n → X × Y) × ((Fin n → A) × (Fin n → B)) :=
      fun ((x, y), ab) ↦ (fun i ↦ (x i, y i), ab)
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨⟨x₁, y₁⟩, ab₁⟩ ⟨⟨x₂, y₂⟩, ab₂⟩ h
      simp only [Φ, Prod.mk.injEq] at h
      obtain ⟨hxy, rfl⟩ := h
      exact Prod.ext (Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun hxy i))
        (funext fun i ↦ congrArg Prod.snd (congrFun hxy i))) rfl
    have hRΦ_fst : (R.map Φ).map Prod.fst = pi fun _ : Fin n ↦ G.questions := by
      have h1 : (R.map Φ).map Prod.fst = (G.pow n).questions.map fun (x, y) i ↦ (x i, y i) := by
        dsimp only [R]
        rw [PMF.map_comp, nsRoundDist_eq_bind, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def, Φ]
        trans (G.pow n).questions.bind fun a ↦ PMF.pure (fun i ↦ (a.1 i, a.2 i))
        · congr 1; funext a; exact PMF.bind_const (S.answers a.1 a.2) _
        · rfl
      rw [h1, TwoProverGame.pow, PMF.map_comp]
      exact PMF.map_id _
    let WΦ := Φ '' nsWinsOn G C
    have hΦ_pre : Φ ⁻¹' WΦ = nsWinsOn G C := Set.preimage_image_eq _ hΦ_inj
    have hWΦ : ∃ z ∈ WΦ, z ∈ (R.map Φ).support := by
      obtain ⟨z, hzW, hzS⟩ := hC
      exact ⟨Φ z, ⟨z, hzW, rfl⟩, (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hzS, rfl⟩⟩
    have hfilΦ : (R.map Φ).filter WΦ hWΦ = Q.map Φ := by
      rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hΦ_pre ▸ hC)]
      simp only [Q, R, hΦ_pre]
    have hprobΦ : ((R.map Φ).toOuterMeasure WΦ).toReal = nsWinProbOn G S C := by
      rw [PMF.toOuterMeasure_map_apply, hΦ_pre, nsWinProbOn_eq]
    have hsq := sum_sq_dist_map_filter_le (fun _ : Fin n ↦ G.questions) (R.map Φ) hRΦ_fst WΦ hWΦ
    rw [hfilΦ, hprobΦ] at hsq
    have hsub : ∑ j : {i // i ∉ C}, dist (Q.map fun z ↦ (z.1.1 j, z.1.2 j)) G.questions ^ 2 ≤
        Real.log (1 / nsWinProbOn G S C) / 2 := by
      have hsum_sub : ∑ j : {i // i ∉ C}, dist (Q.map fun z ↦ (z.1.1 j, z.1.2 j)) G.questions ^ 2 =
          ∑ i ∈ Cᶜ, dist ((Q.map Φ).map fun z ↦ z.1 i) G.questions ^ 2 := by
        rw [Finset.sum_subtype Cᶜ (fun _ ↦ Finset.mem_compl) _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [PMF.map_comp]; rfl
      rw [hsum_sub]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hsq
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset {i // i ∉ C}))
      (f := fun j ↦ dist (Q.map fun z ↦ (z.1.1 j, z.1.2 j)) G.questions)
    rw [card_univ, hfree_card] at hcs
    refine Real.le_sqrt_of_sq_le (hcs.trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
  -- Step 3: Combine via `dist_withKernel_condX_le` and sum over `j ∉ C`.
  have hcomb : ∀ j : {i // i ∉ C},
      dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j))
          (withKernel G.questions fun xy ↦
            condX (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)) xy.1) ≤
        dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j))
          (((Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)).map (Prod.map Prod.fst id)).bind
            fun (x, a) ↦ (conditionalSnd G.questions x).map fun y ↦ ((x, y), a)) +
        dist (Q.map fun z ↦ (z.1.1 j, z.1.2 j)) G.questions := fun j ↦ by
    set Jj := Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)
    have h := dist_withKernel_condX_le Jj G.questions (conditionalSnd G.questions)
      (Cslib.Probability.PMF.bind_conditionalSnd G.questions)
    have hfst : Jj.map Prod.fst = Q.map fun z ↦ (z.1.1 j, z.1.2 j) := PMF.map_comp _ _ _
    rw [hfst] at h
    exact h.trans (add_le_add_right (dist_map_le _ _ Prod.fst) _)
  refine (Finset.sum_le_sum fun j _ ↦ hcomb j).trans ?_
  rw [Finset.sum_add_distrib]
  linarith [hstep_A, hpair]

/-- Symmetric Bob bound (Equation (9.11)), obtained by applying `sum_dist_ns_alice_le` to
`(G.swap, S.swap)`. -/
private theorem sum_dist_ns_bob_le {X Y A B : Type*} [Fintype X] [Fintype Y] [Finite A]
    [Fintype B] [Nonempty A] (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {C : Finset (Fin n)}
    (hC : ∃ z ∈ nsWinsOn G C, z ∈ (nsRoundDist (G.pow n) S).support) :
    let Q := (nsRoundDist (G.pow n) S).filter (nsWinsOn G C) hC
    ∑ j : {i // i ∉ C},
        dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.2 j))
          (withKernel G.questions fun xy ↦
            condY (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.2 j)) xy.2) ≤
      2 * Real.sqrt (#Cᶜ * Real.log (1 / nsWinProbOn G S C) / 2) := by
  classical
  have := Fintype.ofFinite A
  intro Q
  let sw : ((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B)) →
      ((Fin n → Y) × (Fin n → X)) × ((Fin n → B) × (Fin n → A)) :=
    fun ((x, y), (a, b)) ↦ ((y, x), (b, a))
  have hsw_round : nsRoundDist ((G.swap).pow n) S.swap = (nsRoundDist (G.pow n) S).map sw := by
    have hq : ((G.swap).pow n).questions = (G.pow n).questions.map Prod.swap := by
      simp only [TwoProverGame.pow, Game.swap, PMF.map_comp]
      rw [Cslib.Probability.PMF.pi_map (fun _ : Fin n ↦ G.questions) (fun _ ↦ Prod.swap),
        PMF.map_comp]
      rfl
    rw [nsRoundDist_eq_bind, nsRoundDist_eq_bind, hq, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨x, y⟩
    simp only [NoSignalingStrategy.swap, PMF.map_comp, Function.comp_def, sw, Prod.swap]
  have hsw_pre : sw ⁻¹' nsWinsOn G.swap C = nsWinsOn G C := by
    ext ⟨⟨x, y⟩, ⟨a, b⟩⟩
    simp only [Set.mem_preimage, mem_nsWinsOn_iff, sw, Game.swap]
  have hC' : ∃ z ∈ nsWinsOn G.swap C, z ∈ (nsRoundDist ((G.swap).pow n) S.swap).support := by
    rw [hsw_round]
    obtain ⟨z, hzW, hzS⟩ := hC
    exact ⟨sw z, (Set.ext_iff.mp hsw_pre z).mpr hzW,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hzS, rfl⟩⟩
  have hfil : (nsRoundDist ((G.swap).pow n) S.swap).filter (nsWinsOn G.swap C) hC' = Q.map sw := by
    simp_rw [hsw_round]
    rw [Cslib.Probability.PMF.filter_map _ _ _ _ (hsw_pre ▸ hC)]
    simp only [Q, hsw_pre]
  have hprob : nsWinProbOn G.swap S.swap C = nsWinProbOn G S C := by
    rw [nsWinProbOn_eq, nsWinProbOn_eq, hsw_round, PMF.toOuterMeasure_map_apply, hsw_pre]
  have hmain := sum_dist_ns_alice_le G.swap S.swap hC'
  rw [hfil, hprob] at hmain
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hmain
  set Jj := Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.2 j)
  set Jj' := (Q.map sw).map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)
  have hJj_eq : Jj = Jj'.map fun ((y, x), b) ↦ ((x, y), b) := by
    simp only [Jj, Jj', PMF.map_comp, Function.comp_def, sw]
  have hcond_eq : condY Jj = condX Jj' := by
    dsimp only [condY, condX]
    congr 1
    simp only [Jj, Jj', PMF.map_comp, Function.comp_def, sw, Prod.map]
  have hwk_eq : (withKernel G.questions fun xy ↦ condY Jj xy.2) =
      (withKernel G.swap.questions fun yx ↦ condX Jj' yx.1).map fun ((y, x), b) ↦ ((x, y), b) := by
    rw [hcond_eq, withKernel, withKernel, Game.swap, PMF.bind_map, PMF.map_bind]
    congr 1; funext ⟨x, y⟩
    simp only [PMF.map_comp, Function.comp_def, Prod.swap]
  rw [hwk_eq, hJj_eq]
  exact dist_map_le _ _ _

/-- **Lemma 9.6** (arbitrary coordinate set `C ≠ univ`, multiplied out to avoid division by zero):
for any no-signaling strategy `S` on `G^n` and `C ≠ univ`, there exists `j ∉ C` such that
`Pr[W_{insert j C}] ≤ Pr[W_C] * (v_ns(G) + 10 √(1 / (n - #C)) √(log₂ (1 / Pr[W_C])))`. -/
theorem lemma_9_6 {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) {n : ℕ}
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {C : Finset (Fin n)} (hCu : C ≠ univ) :
    ∃ j ∉ C, nsWinProbOn G S (insert j C) ≤ nsWinProbOn G S C *
      (noSignalingValue G + 10 * Real.sqrt (1 / (n - #C)) *
        Real.sqrt (Real.logb 2 (1 / nsWinProbOn G S C))) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hne : Cᶜ.Nonempty := (Finset.compl_ne_univ_iff_nonempty Cᶜ).mp (by rwa [compl_compl])
  rcases (nsWinProbOn_nonneg G S C).eq_or_lt with hp | hp
  · obtain ⟨j, hj⟩ := hne
    refine ⟨j, Finset.mem_compl.mp hj, ?_⟩
    rw [← hp, zero_mul]
    exact hp ▸ nsWinProbOn_anti G S (Finset.subset_insert j C)
  have hC : ∃ z ∈ nsWinsOn G C, z ∈ (nsRoundDist (G.pow n) S).support :=
    (toOuterMeasure_toReal_pos_iff _ _).mp (nsWinProbOn_eq G S C ▸ hp)
  set Q := (nsRoundDist (G.pow n) S).filter (nsWinsOn G C) hC
  have hA := sum_dist_ns_alice_le G S hC
  have hB := sum_dist_ns_bob_le G S hC
  -- Apply Lemma 9.5 at each free coordinate `j ∉ C`.
  set J : {i // i ∉ C} → PMF ((X × Y) × (A × B)) := fun j ↦
    Q.map fun z ↦ ((z.1.1 j, z.1.2 j), (z.2.1 j, z.2.2 j))
  have hJ_A : ∀ j, (J j).map (fun z ↦ (z.1, z.2.1)) = Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j) :=
    fun _ ↦ PMF.map_comp _ _ _
  have hJ_B : ∀ j, (J j).map (fun z ↦ (z.1, z.2.2)) = Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.2 j) :=
    fun _ ↦ PMF.map_comp _ _ _
  have hns_j : ∀ j : {i // i ∉ C}, ∃ ns : NoSignalingStrategy X Y A B,
      dist (nsRoundDist G ns) (J j) ≤
        3 * dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j))
          (withKernel G.questions fun xy ↦
            condX (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.1 j)) xy.1) +
        2 * dist (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.2 j))
          (withKernel G.questions fun xy ↦
            condY (Q.map fun z ↦ ((z.1.1 j, z.1.2 j), z.2.2 j)) xy.2) := fun j ↦ by
    have h := lemma_9_5 G.questions (J j) le_rfl le_rfl
    simpa only [nsRoundDist_eq_bind, hJ_A, hJ_B, dist_comm (withKernel _ _) _] using h
  choose ns_j hns_dist using hns_j
  have hp1 : nsWinProbOn G S C ≤ 1 := by
    rw [nsWinProbOn_eq]; exact toOuterMeasure_toReal_le_one _ _
  have hlog_le : Real.log (1 / nsWinProbOn G S C) / 2 ≤ Real.logb 2 (1 / nsWinProbOn G S C) :=
    log_div_two_le_logb_two ((one_le_div hp).mpr hp1)
  have hsum_dist : ∑ j : {i // i ∉ C}, dist (nsRoundDist G (ns_j j)) (J j) ≤
      10 * Real.sqrt (#Cᶜ) * Real.sqrt (Real.logb 2 (1 / nsWinProbOn G S C)) := by
    have h1 : ∑ j : {i // i ∉ C}, dist (nsRoundDist G (ns_j j)) (J j) ≤
        10 * Real.sqrt (#Cᶜ * Real.log (1 / nsWinProbOn G S C) / 2) := by
      refine (Finset.sum_le_sum fun j _ ↦ hns_dist j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [hA, hB]
    refine h1.trans ?_
    rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le
      (Nat.cast_nonneg _))) (by norm_num)
  have hcompl : (#Cᶜ : ℝ) = n - #C := by
    rw [Finset.card_compl, Fintype.card_fin,
      Nat.cast_sub (by simpa using Finset.card_le_univ C)]
  have hk : (0 : ℝ) < #Cᶜ := by exact_mod_cast Finset.card_pos.mpr hne
  have hcard : Fintype.card {i // i ∉ C} = #Cᶜ := by
    simp only [← Finset.mem_compl, Fintype.card_coe]
  have hfree : (univ : Finset {i // i ∉ C}).Nonempty :=
    Finset.univ_nonempty_iff.2 (Fintype.card_pos_iff.1 (hcard ▸ Finset.card_pos.mpr hne))
  have hsqrt : (#Cᶜ : ℝ) * Real.sqrt (1 / #Cᶜ) = Real.sqrt (#Cᶜ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div,
      div_eq_iff (Real.sqrt_pos.mpr hk).ne', Real.mul_self_sqrt hk.le]
  set Z := Real.logb 2 (1 / nsWinProbOn G S C)
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hfree
    (f := fun j ↦ dist (nsRoundDist G (ns_j j)) (J j))
    (g := fun _ ↦ 10 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z) (by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      calc ∑ j : {i // i ∉ C}, dist (nsRoundDist G (ns_j j)) (J j)
          ≤ 10 * Real.sqrt (#Cᶜ) * Real.sqrt Z := hsum_dist
        _ = #Cᶜ * (10 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z) := by rw [← hsqrt]; ring)
  refine ⟨j, j.2, ?_⟩
  -- Extract the winning probability bound at coordinate `j`.
  set E : Set ((X × Y) × (A × B)) := {z | G.accepts z.1.1 z.1.2 z.2.1 z.2.2}
  have habs := abs_toOuterMeasure_toReal_sub_le_dist (J j) (nsRoundDist G (ns_j j)) E
  have hJ_le : ((J j).toOuterMeasure E).toReal ≤
      noSignalingValue G + 10 * Real.sqrt (1 / #Cᶜ) * Real.sqrt Z := by
    have hns_val : ((nsRoundDist G (ns_j j)).toOuterMeasure E).toReal ≤ noSignalingValue G := by
      rw [← noSignalingWinProb_eq]; exact noSignalingWinProb_le_noSignalingValue G (ns_j j)
    rw [dist_comm] at habs
    linarith [le_abs_self (((J j).toOuterMeasure E).toReal -
      ((nsRoundDist G (ns_j j)).toOuterMeasure E).toReal)]
  have hpre : (fun z : ((Fin n → X) × (Fin n → Y)) × ((Fin n → A) × (Fin n → B)) ↦
      ((z.1.1 j, z.1.2 j), (z.2.1 j, z.2.2 j))) ⁻¹' E = nsWinsOn G {j.1} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, E, mem_nsWinsOn_iff, Finset.mem_singleton,
      forall_eq]
  rw [PMF.toOuterMeasure_map_apply, hpre] at hJ_le
  rw [← hcompl, nsWinProbOn_eq, nsWinProbOn_eq, Finset.insert_eq, nsWinsOn_union, Set.inter_comm,
    ← Cslib.Probability.PMF.toOuterMeasure_filter_mul_eq_inter _ _ _ hC, ENNReal.toReal_mul,
    mul_comm]
  exact mul_le_mul_of_nonneg_left hJ_le ENNReal.toReal_nonneg

/-- **Lemma 9.6 (Equation (9.9), arbitrary index tuple `i₁, …, i_m`)**:
for any `m < n`, no-signaling strategy `S` on `G^n`, and `idx : Fin m → Fin n` with
`Pr[W_{i_1} ∧ ⋯ ∧ W_{i_m}] > 0`, there exists `j ∉ image idx` such that
`Pr[W_j | W_{i_1} ∧ ⋯ ∧ W_{i_m}] ≤ v_ns(G) + 10 √(1 / (n - m)) √(log₂ (1 / Pr[W]))`. -/
theorem lemma_9_6_tuple {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) {n m : ℕ} (hm : m < n)
    (S : NoSignalingStrategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (idx : Fin m → Fin n) (hpos : 0 < nsWinProbOn G S (univ.image idx)) :
    let C := univ.image idx
    ∃ j ∉ C, nsWinProbOn G S (insert j C) / nsWinProbOn G S C ≤
      noSignalingValue G + 10 * Real.sqrt (1 / (n - m)) *
        Real.sqrt (Real.logb 2 (1 / nsWinProbOn G S C)) := by
  intro C
  have hC_le : #C ≤ m := by
    calc #C = #(univ.image idx) := rfl
      _ ≤ #(univ : Finset (Fin m)) := Finset.card_image_le
      _ = m := by simp
  have hCu : C ≠ univ := by
    intro h
    have hc : #C = n := by rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, hj, hle⟩ := lemma_9_6 G S hCu
  refine ⟨j, hj, ?_⟩
  rw [div_le_iff₀ hpos, mul_comm]
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ hpos.le)
  have hnm : (0 : ℝ) < n - m := sub_pos.mpr (by exact_mod_cast hm)
  have hC_le_R : (#C : ℝ) ≤ m := by exact_mod_cast hC_le
  have hsub : (n : ℝ) - m ≤ n - #C := by linarith
  gcongr

/-- **Theorem 9.3 (No-Signaling Parallel Repetition Theorem, Equation (9.1))**:
for any game `G` with no-signaling value `v_ns := noSignalingValue G` and any `n : ℕ`,
`v_ns(G^n) ≤ (1 - (1 - v_ns)² / 1000)^n`. -/
theorem theorem_9_3 {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) (n : ℕ) :
    noSignalingValue (parallelRep G n) ≤ (1 - (1 - noSignalingValue G) ^ 2 / 1000) ^ n := by
  classical
  refine noSignalingValue_le fun S ↦ ?_
  -- Build the greedy coordinate chain using Lemma 9.6.
  let next : Finset (Fin n) → Finset (Fin n) := fun C ↦
    if hC : C = univ then C else insert (lemma_9_6 G S hC).choose C
  have hnext : ∀ (C : Finset (Fin n)) (hC : C ≠ univ),
      ∃ j ∉ C, next C = insert j C ∧ nsWinProbOn G S (insert j C) ≤ nsWinProbOn G S C *
        (noSignalingValue G + 10 * Real.sqrt (1 / (n - #C)) *
          Real.sqrt (Real.logb 2 (1 / nsWinProbOn G S C))) := fun C hC ↦ by
    obtain ⟨hj, hle⟩ := (lemma_9_6 G S hC).choose_spec
    exact ⟨_, hj, dite_eq_right hC, hle⟩
  have hsub : ∀ C, C ⊆ next C := fun C ↦ by
    by_cases hC : C = univ
    · rw [show next C = C from dite_eq_left hC]
    · obtain ⟨j, -, he, -⟩ := hnext C hC
      exact he ▸ Finset.subset_insert j C
  let Cs : ℕ → Finset (Fin n) := fun m ↦ next^[m] ∅
  have hCs : ∀ m, Cs (m + 1) = next (Cs m) := fun m ↦ Function.iterate_succ_apply' next m ∅
  have hcard : ∀ m ≤ n, #(Cs m) = m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      obtain ⟨j, hj, he, -⟩ := hnext (Cs m) ((Finset.card_lt_iff_ne_univ _).mp
        (by rw [ih (by omega), Fintype.card_fin]; omega))
      rw [hCs, he, Finset.card_insert_of_notMem hj, ih (by omega)]
  set p : ℕ → ℝ := fun m ↦ nsWinProbOn G S (Cs m)
  have hp0 : p 0 = 1 := by simp [p, Cs]
  have hnn : ∀ m, 0 ≤ p m := fun m ↦ nsWinProbOn_nonneg G S _
  have hmono : ∀ m, p (m + 1) ≤ p m := fun m ↦ by
    change nsWinProbOn G S (Cs (m + 1)) ≤ nsWinProbOn G S (Cs m)
    rw [hCs]
    exact nsWinProbOn_anti G S (hsub (Cs m))
  have hpn : p n = noSignalingWinProb (parallelRep G n) S := by
    have hn : Cs n = univ := Finset.eq_univ_of_card _ (by rw [hcard n le_rfl, Fintype.card_fin])
    rw [show p n = nsWinProbOn G S (Cs n) from rfl, hn, nsWinProbOn_univ]
  rw [← hpn]
  rcases (noSignalingValue_le_one G).eq_or_lt with hv1 | hv1
  · rw [hv1]
    have hle1 : p n ≤ 1 := by
      simpa only [hp0] using antitone_nat_of_succ_le hmono (Nat.zero_le n)
    simpa only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, one_pow] using hle1
  have hstep : ∀ m < n, p (m + 1) ≤ p m *
      (noSignalingValue G + Real.sqrt (100 / (n - m)) * Real.sqrt (Real.logb 2 (1 / p m))) := by
    intro m hm
    obtain ⟨j, -, he, hle⟩ := hnext (Cs m) ((Finset.card_lt_iff_ne_univ _).mp
      (by rwa [hcard m hm.le, Fintype.card_fin]))
    have h10 : 10 * Real.sqrt (1 / ((n : ℝ) - m)) = Real.sqrt (100 / ((n : ℝ) - m)) := by
      have hs : (10 : ℝ) = Real.sqrt 100 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hs, ← Real.sqrt_mul (by norm_num)]
      congr 1; ring
    change nsWinProbOn G S (Cs (m + 1)) ≤ _
    rw [hCs, he]
    simpa only [p, hcard m hm.le, h10] using hle
  have h86 := lemma_8_6 hv1 (by norm_num : (5 : ℝ) < 100) hp0 hnn hmono hstep
  simpa only [show (10 : ℝ) * 100 = 1000 by norm_num] using h86

/-- Monotonicity of the no-signaling value under parallel repetition:
`v_ns(G^n) ≤ v_ns(G)` for every `n ≥ 1`. -/
theorem noSignalingValue_pow_le_self {X Y A B : Type*} [Finite X] [Finite Y]
    [Nonempty A] [Nonempty B] (G : Game X Y A B) {n : ℕ} (hn : 0 < n) :
    noSignalingValue (parallelRep G n) ≤ noSignalingValue G := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let j₀ : Fin n := ⟨0, hn⟩
  refine noSignalingValue_le fun S ↦ ?_
  -- Build a single-round no-signaling strategy `S₀` by sampling the other `n - 1` question pairs
  -- independently from `G.questions` and projecting coordinate `j₀`.
  let rest : PMF ({i : Fin n // i ≠ j₀} → X × Y) := pi fun _ ↦ G.questions
  let mergeX : X → ({i : Fin n // i ≠ j₀} → X × Y) → (Fin n → X) := fun x q ↦
    (Equiv.piSplitAt j₀ fun _ : Fin n ↦ X).symm (x, fun i ↦ (q i).1)
  let mergeY : Y → ({i : Fin n // i ≠ j₀} → X × Y) → (Fin n → Y) := fun y q ↦
    (Equiv.piSplitAt j₀ fun _ : Fin n ↦ Y).symm (y, fun i ↦ (q i).2)
  let S₀ : NoSignalingStrategy X Y A B :=
    { answers := fun x y ↦ rest.bind fun q ↦
        (S.answers (mergeX x q) (mergeY y q)).map fun ab ↦ (ab.1 j₀, ab.2 j₀)
      alice_indep := fun x y y' ↦ by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        congr 1; funext q
        have h := congrArg (PMF.map (· j₀)) (S.alice_indep (mergeX x q) (mergeY y q) (mergeY y' q))
        simpa only [PMF.map_comp, Function.comp_def] using h
      bob_indep := fun x x' y ↦ by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
        congr 1; funext q
        have h := congrArg (PMF.map (· j₀)) (S.bob_indep (mergeX x q) (mergeX x' q) (mergeY y q))
        simpa only [PMF.map_comp, Function.comp_def] using h }
  have hlaw : nsRoundDist G S₀ =
      (nsRoundDist (G.pow n) S).map fun z ↦ ((z.1.1 j₀, z.1.2 j₀), (z.2.1 j₀, z.2.2 j₀)) := by
    have hsplit : (G.pow n).questions = G.questions.bind fun xy ↦
        rest.map fun q ↦ (mergeX xy.1 q, mergeY xy.2 q) := by
      have h1 : (pi fun _ : Fin n ↦ G.questions).map (Equiv.piSplitAt j₀ fun _ ↦ X × Y) =
          G.questions.bind fun xy ↦ rest.map (xy, ·) := by
        ext ⟨xy, q⟩
        rw [Cslib.Probability.PMF.bind_map_prodMk_apply, PMF.map_apply,
          tsum_eq_single ((Equiv.piSplitAt j₀ fun _ ↦ X × Y).symm (xy, q))]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, Cslib.Probability.PMF.pi_apply, rest]
          rw [Fintype.prod_eq_mul_prod_subtype_ne _ j₀]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ by
            simp [Equiv.piSplitAt_symm_apply, i.2]
        · intro r hr
          rw [ite_eq_right]; intro heq
          exact hr ((Equiv.piSplitAt j₀ fun _ ↦ X × Y).injective
            (by simpa [Equiv.apply_symm_apply] using heq.symm))
      have h2 := congrArg (PMF.map fun (xy, q) ↦ (mergeX xy.1 q, mergeY xy.2 q)) h1
      rw [PMF.map_comp, PMF.map_bind] at h2
      simp only [PMF.map_comp, Function.comp_def] at h2
      rw [TwoProverGame.pow]
      convert h2 using 2
      funext r
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · by_cases hi : i = j₀
        · subst hi; simp [mergeX, Equiv.piSplitAt]
        · simp [mergeX, Equiv.piSplitAt, hi]
      · by_cases hi : i = j₀
        · subst hi; simp [mergeY, Equiv.piSplitAt]
        · simp [mergeY, Equiv.piSplitAt, hi]
    rw [nsRoundDist_eq_bind, nsRoundDist_eq_bind, hsplit, PMF.map_bind, PMF.bind_bind]
    congr 1; funext ⟨x, y⟩
    simp only [S₀, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    congr 1
  have hle : noSignalingWinProb (parallelRep G n) S ≤ noSignalingWinProb G S₀ := by
    rw [noSignalingWinProb_eq, noSignalingWinProb_eq, hlaw, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun z hz ↦ hz j₀
  exact hle.trans (noSignalingWinProb_le_noSignalingValue G S₀)

/-! ### Section 10.1: Non-Triviality Counterexample (`fortnowGame`) -/

/-- The all-`false` strategy wins `fortnowGame` with probability `2 / 3`. -/
theorem fortnowGame_winProb_const_false :
    fortnowGame.winProb (fun _ ↦ false) (fun _ ↦ false) = 2 / 3 := by
  classical
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
    Fintype.sum_prod_type]
  simp [fortnowGame_questions_apply, mem_fortnowSupport_iff]
  norm_num

/-- **Section 10.1 (no-signaling upper bound)**: every no-signaling strategy wins `fortnowGame`
with probability at most `2 / 3`, hence `v_ns(fortnowGame) ≤ 2 / 3`. -/
theorem fortnowGame_noSignalingValue_le : noSignalingValue fortnowGame ≤ 2 / 3 := by
  classical
  refine noSignalingValue_le fun S ↦ ?_
  -- Let `p = Pr[A = false | X = false]` and `q = Pr[B = false | Y = false]`.
  set p := (((S.answers false false).map Prod.fst) false).toReal
  set q := (((S.answers false false).map Prod.snd) false).toReal
  have hp_01 : (((S.answers false true).map Prod.fst) false).toReal = p := by
    rw [S.alice_indep false true false]
  have hq_10 : (((S.answers true false).map Prod.snd) false).toReal = q := by
    rw [S.bob_indep true false false]
  -- Expand `noSignalingWinProb fortnowGame S` as a sum over `x, y, a, b : Bool`.
  have hwin : noSignalingWinProb fortnowGame S =
      ∑ xy : Bool × Bool, (fortnowGame.questions xy).toReal *
        ∑ ab : Bool × Bool,
          if fortnowGame.accepts xy.1 xy.2 ab.1 ab.2 then
            (S.answers xy.1 xy.2 ab).toReal
          else 0 := by
    rw [noSignalingWinProb_eq, nsRoundDist_eq_bind,
      Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    refine Finset.sum_congr rfl fun xy _ ↦ ?_
    rw [PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rfl
  -- Helper: marginal sum identities on `Bool × Bool`.
  have hmarg_A : ∀ x y a, (((S.answers x y).map Prod.fst) a).toReal =
      (S.answers x y (a, false)).toReal + (S.answers x y (a, true)).toReal := fun x y a ↦ by
    rw [Cslib.Probability.PMF.map_fst_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    ring
  have hmarg_B : ∀ x y b, (((S.answers x y).map Prod.snd) b).toReal =
      (S.answers x y (false, b)).toReal + (S.answers x y (true, b)).toReal := fun x y b ↦ by
    have hmap : ((S.answers x y).map Prod.snd) b = ∑ a : Bool, S.answers x y (a, b) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro h; exact absurd (mem_univ b) h
    rw [hmap, Fintype.sum_bool, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    ring
  have hsum_00 : (S.answers false false (false, false)).toReal +
      (S.answers false false (false, true)).toReal +
      (S.answers false false (true, false)).toReal +
      (S.answers false false (true, true)).toReal = 1 := by
    have h := Cslib.Probability.PMF.sum_toReal (S.answers false false)
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
    linarith
  have hnn : ∀ x y a b, 0 ≤ (S.answers x y (a, b)).toReal := fun _ _ _ _ ↦ ENNReal.toReal_nonneg
  have h01 : (S.answers false true (false, false)).toReal +
      (S.answers false true (false, true)).toReal = p := by
    rw [← hmarg_A false true false, hp_01]
  have h10 : (S.answers true false (false, false)).toReal +
      (S.answers true false (true, false)).toReal = q := by
    rw [← hmarg_B true false false, hq_10]
  have hp_def : (S.answers false false (false, false)).toReal +
      (S.answers false false (false, true)).toReal = p := (hmarg_A false false false).symm
  have hq_def : (S.answers false false (false, false)).toReal +
      (S.answers false false (true, false)).toReal = q := (hmarg_B false false false).symm
  have h00_le : (S.answers false false (false, true)).toReal +
      (S.answers false false (true, false)).toReal ≤ (1 - p) + (1 - q) := by
    linarith [hnn false false true true]
  rw [hwin, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [fortnowGame_questions_apply, mem_fortnowSupport_iff,
    Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, or_true, true_or,
    ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat, add_zero,
    Fintype.sum_prod_type, Fintype.sum_bool, fortnowGame_accepts, Bool.false_or, Bool.true_or,
    ne_eq, not_true_eq_false, not_false_eq_true, zero_add]
  linarith [h01, h10, h00_le]

/-- **Section 10.1 (2-fold parallel repetition strategy)**: swapping queries
`(a₁, a₂) = (x₂, x₁)`, `(b₁, b₂) = (y₂, y₁)` wins `fortnowGame²` with probability `2 / 3`. -/
theorem fortnowGame_pow_two_winProb_swap :
    (parallelRep fortnowGame 2).winProb
      (fun x i ↦ x ⟨1 - i.1, by omega⟩) (fun y i ↦ y ⟨1 - i.1, by omega⟩) = 2 / 3 := by
  classical
  let ha : (Fin 2 → Bool) → Fin 2 → Bool := fun x i ↦ x ⟨1 - i.1, by omega⟩
  let hb : (Fin 2 → Bool) → Fin 2 → Bool := fun y i ↦ y ⟨1 - i.1, by omega⟩
  change (fortnowGame.pow 2).winProb ha hb = 2 / 3
  rw [TwoProverGame.winProb, TwoProverGame.pow, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  -- Evaluate the finite sum over `q : Fin 2 → Bool × Bool` via equivalence with
  -- `(Bool×Bool)×(Bool×Bool)`.
  let e : (Fin 2 → Bool × Bool) ≃ (Bool × Bool) × (Bool × Bool) :=
    { toFun := fun q ↦ (q 0, q 1)
      invFun := fun p i ↦ if i.1 = 0 then p.1 else p.2
      left_inv := fun q ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Cslib.Probability.PMF.pi_apply, Fin.prod_univ_two, e, Equiv.coe_fn_symm_mk,
    Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, ENNReal.toReal_mul,
    Fintype.sum_prod_type, Fintype.sum_bool, Set.mem_preimage, Set.mem_ofPred_eq,
    Fin.forall_fin_two, ha, hb, fortnowGame_accepts, fortnowGame_questions_apply,
    mem_fortnowSupport_iff, Prod.mk.injEq, Bool.true_eq_false,
    Bool.false_eq_true, and_self, or_true, true_or, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  norm_num

/-- `v(fortnowGame) = 2 / 3` (Section 10.1). -/
theorem fortnowGame_value_eq : gameValue fortnowGame = 2 / 3 := by
  have hge : 2 / 3 ≤ gameValue fortnowGame := by
    rw [← fortnowGame_winProb_const_false]
    exact fortnowGame.winProb_le_value _ _
  have hle : gameValue fortnowGame ≤ 2 / 3 :=
    (gameValue_le_noSignalingValue fortnowGame).trans fortnowGame_noSignalingValue_le
  linarith

/-- `v(fortnowGame²) = 2 / 3` (Section 10.1). -/
theorem fortnowGame_pow_two_value_eq : gameValue (parallelRep fortnowGame 2) = 2 / 3 := by
  have hge : 2 / 3 ≤ gameValue (parallelRep fortnowGame 2) := by
    rw [← fortnowGame_pow_two_winProb_swap]
    exact (parallelRep fortnowGame 2).winProb_le_value _ _
  have hle : gameValue (parallelRep fortnowGame 2) ≤ 2 / 3 :=
    (gameValue_le_noSignalingValue (parallelRep fortnowGame 2)).trans
      ((noSignalingValue_pow_le_self fortnowGame (by norm_num)).trans
        fortnowGame_noSignalingValue_le)
  linarith

/-- `v_ns(fortnowGame) = 2 / 3` (Section 10.1). -/
theorem fortnowGame_noSignalingValue_eq : noSignalingValue fortnowGame = 2 / 3 := by
  have hge : 2 / 3 ≤ noSignalingValue fortnowGame :=
    fortnowGame_value_eq ▸ gameValue_le_noSignalingValue fortnowGame
  linarith [fortnowGame_noSignalingValue_le]

/-- `v_ns(fortnowGame²) = 2 / 3` (Section 10.1). -/
theorem fortnowGame_pow_two_noSignalingValue_eq :
    noSignalingValue (parallelRep fortnowGame 2) = 2 / 3 := by
  have hge : 2 / 3 ≤ noSignalingValue (parallelRep fortnowGame 2) :=
    fortnowGame_pow_two_value_eq ▸ gameValue_le_noSignalingValue (parallelRep fortnowGame 2)
  have hle : noSignalingValue (parallelRep fortnowGame 2) ≤ 2 / 3 :=
    (noSignalingValue_pow_le_self fortnowGame (by norm_num)).trans fortnowGame_noSignalingValue_le
  linarith

/-- **Section 10.1, Equation (10.2) (Non-triviality in both local and no-signaling cases)**:
`v(G) = v(G²) = v_ns(G) = v_ns(G²) = 2 / 3`, and in particular
`v(G²) > v(G)²` and `v_ns(G²) > v_ns(G)²`. -/
theorem fortnowGame_non_triviality :
    gameValue fortnowGame = 2 / 3 ∧
    gameValue (parallelRep fortnowGame 2) = 2 / 3 ∧
    noSignalingValue fortnowGame = 2 / 3 ∧
    noSignalingValue (parallelRep fortnowGame 2) = 2 / 3 ∧
    gameValue fortnowGame ^ 2 < gameValue (parallelRep fortnowGame 2) ∧
    noSignalingValue fortnowGame ^ 2 < noSignalingValue (parallelRep fortnowGame 2) := by
  refine ⟨fortnowGame_value_eq, fortnowGame_pow_two_value_eq,
    fortnowGame_noSignalingValue_eq, fortnowGame_pow_two_noSignalingValue_eq, ?_, ?_⟩
  · rw [fortnowGame_value_eq, fortnowGame_pow_two_value_eq]; norm_num
  · rw [fortnowGame_noSignalingValue_eq, fortnowGame_pow_two_noSignalingValue_eq]; norm_num

/-! ### Non-Degenerate Intended-Domain Joint-Hypothesis Witnesses -/

/-- Exact fractional product cover of size `2` for every question pair of `fortnowGame`. -/
noncomputable def fortnowGame_cover (x y : Bool) :
    ExactFractionalProductCover (fortnowGame.accepts x y) 2 where
  f a i := if i = 0 then (if (x || a) = true then 1 else 0)
           else (if (x || a) = false then 1 else 0)
  g b i := if i = 0 then (if (y || b) = false then 1 else 0)
           else (if (y || b) = true then 1 else 0)
  f_nonneg a i := by fin_cases i <;> cases x <;> cases a <;> norm_num
  f_le_one a i := by fin_cases i <;> cases x <;> cases a <;> norm_num
  g_nonneg b i := by fin_cases i <;> cases y <;> cases b <;> norm_num
  g_le_one b i := by fin_cases i <;> cases y <;> cases b <;> norm_num
  sum_eq_one a b h := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    cases x <;> cases y <;> cases a <;> cases b <;> simp_all [fortnowGame_accepts]
  sum_eq_zero a b h := by
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    cases x <;> cases y <;> cases a <;> cases b <;> simp_all [fortnowGame_accepts]

/-- Joint non-vacuity witness for Theorems 2.5, 8.2 (`α = 2`), and 9.3 on `fortnowGame`:
`fortnowGame` has `|A| |B| = 4 ≥ 2`, `0 < v = v_ns = 2 / 3 < 1`, and an exact fractional product
cover of size `α = 2` for every `(x, y)`. -/
theorem nonvacuity_fortnowGame :
    2 ≤ Fintype.card Bool * Fintype.card Bool ∧
    0 < gameValue fortnowGame ∧ gameValue fortnowGame < 1 ∧
    0 < noSignalingValue fortnowGame ∧ noSignalingValue fortnowGame < 1 ∧
    (∀ x y, Nonempty (ExactFractionalProductCover (fortnowGame.accepts x y) 2)) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, fun x y ↦ ⟨fortnowGame_cover x y⟩⟩ <;>
  · try rw [fortnowGame_value_eq]
    try rw [fortnowGame_noSignalingValue_eq]
    norm_num

/-- A non-degenerate 2-bit game with an exact fractional product cover of size `α = 1`
(a single rectangle on every `(x, y)`): uniform `(x, y) ∈ Bool × Bool`, accepted iff
`a = y ∧ b = x`. Its value is `1 / 2` (attained by `ha := id`, `hb := id`). -/
noncomputable def crossGuessGame : Game Bool Bool Bool Bool where
  questions := Cslib.Probability.PMF.uniformOfFintype (Bool × Bool)
  accepts x y a b := a = y ∧ b = x

/-- Exact fractional product cover of size `1` for every `(x, y)` of `crossGuessGame`. -/
noncomputable def crossGuessGame_cover (x y : Bool) :
    ExactFractionalProductCover (crossGuessGame.accepts x y) 1 where
  f a _ := if a = y then 1 else 0
  g b _ := if b = x then 1 else 0
  f_nonneg a _ := by cases a <;> cases y <;> norm_num
  f_le_one a _ := by cases a <;> cases y <;> norm_num
  g_nonneg b _ := by cases b <;> cases x <;> norm_num
  g_le_one b _ := by cases b <;> cases x <;> norm_num
  sum_eq_one a b h := by
    simp only [Fin.sum_univ_one]
    cases x <;> cases y <;> cases a <;> cases b <;> simp_all [crossGuessGame]
  sum_eq_zero a b h := by
    simp only [Fin.sum_univ_one]
    cases x <;> cases y <;> cases a <;> cases b <;> simp_all [crossGuessGame]

/-- Joint non-vacuity witness for Theorem 8.2 (`α = 1`) on `crossGuessGame`:
every `(x, y)` admits an exact fractional product cover of size `1` and `0 < v < 1`. -/
theorem nonvacuity_alpha_one :
    0 < gameValue crossGuessGame ∧ gameValue crossGuessGame < 1 ∧
    (∀ x y, Nonempty (ExactFractionalProductCover (crossGuessGame.accepts x y) 1)) := by
  classical
  have hge : 1 / 4 ≤ gameValue crossGuessGame := by
    have hw : crossGuessGame.winProb (fun _ ↦ false) (fun _ ↦ false) = 1 / 4 := by
      rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Fintype.sum_prod_type]
      simp [crossGuessGame, Cslib.Probability.PMF.uniformOfFintype_apply]
    rw [← hw]
    exact crossGuessGame.winProb_le_value _ _
  have hle : gameValue crossGuessGame ≤ 1 / 2 := by
    refine ciSup_le fun ha ↦ ciSup_le fun hb ↦ ?_
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Fintype.sum_prod_type]
    simp only [crossGuessGame, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod,
      Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, Fintype.sum_bool, Set.mem_ofPred_eq]
    cases ha false <;> cases ha true <;> cases hb false <;> cases hb true <;> norm_num
  exact ⟨by linarith, by linarith, fun x y ↦ ⟨crossGuessGame_cover x y⟩⟩

end Papers.toc_v005a008
