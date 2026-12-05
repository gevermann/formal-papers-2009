module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Harremoës, "Maximum Entropy on
   Compact Groups", arXiv:0901.0015 (2009-03-29 revision), https://arxiv.org/abs/0901.0015, DOI:
   https://doi.org/10.3390/e11020222. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Probability.Kernel.Composition.Power

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Topsøe Identity (Proposition 16) and Counterexamples to Theorem 15

This module formalizes Proposition 16 (`compgr6.tex:699-706`, Topsøe's divergence identity) and
provides complete refutations of Theorem 15 (`compgr6.tex:688-694`) of Peter Harremoës, "Maximum
Entropy on Compact Groups" (`arXiv:0901.0015`, staged 2009-03-29 revision).

## Main declarations

- `topsoe_identity`, `topsoe_identity_self`: Topsøe's divergence decomposition (Proposition 16,
  `compgr6.tex:699-706`) in general channel form and single-space form `α = β = X, μ = ν = Q`.
- `main_literal_disproof`: refutation of the literal statement of Theorem 15 (`compgr6.tex:688-694`)
  on `Bool` with `Φ = Kernel.id`.
- `bernQuarter`, `bitSeqMeasure`, `shiftRegisterKernel`, `shiftRegisterInvariant`,
  `shiftRegisterSource`: explicit Markov shift-register counterexample on the compact Polish
  Borel space `Bool × (ℕ → Bool)`.
- `main_repaired_disproof`: refutation of the typo-repaired Theorem 15 (replacing `Q` by `P*` and
  `D(S ‖ Q) < ∞` by `D(S ‖ Q_in) < ∞`), even restricted to compact Hausdorff Polish Borel spaces.
- `main_standing_hypotheses_nonvacuous`: joint non-vacuity certificate verifying all standing
  hypotheses for both counterexample systems.

## Source correspondence

- `compgr6.tex:699-706` (Proposition 16): `topsoe_identity`, `topsoe_identity_self`.
- `compgr6.tex:688-694` (Theorem 15): `main_literal_disproof`,
  `main_repaired_disproof`, `main_standing_hypotheses_nonvacuous`.

## Formalization notes

- `compgr6.tex:688-694` (Theorem 15): both the literal claim (in which `P*` is unbound in the
  conclusions and `D(Φ^n S ‖ Φ^n Q) → 0` fails on `Bool` under `Kernel.id`) and the typo-repaired
  form (replacing `Q` by `P*` under `D(S ‖ Q_in) < ∞`) do not hold unconditionally, even on compact
  Hausdorff Polish Borel spaces (see `main_literal_disproof` and `main_repaired_disproof`).
-/

public section

namespace Papers.arxiv_0901_0015

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Topsøe's divergence identity (`compgr6.tex:699-706`) -/

section TopsoeIdentity

/-- **Topsøe's divergence identity (`compgr6.tex:699-706`)**: for an input probability measure `μ`
on `α`, a Markov kernel `κ : Kernel α β`, and a reference probability measure `ν` on `β`, the
channel mutual information plus output divergence equals the averaged pointwise divergence, and the
averaged divergence splits into output divergence plus divergence to the output mixture. -/
theorem topsoe_identity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) (κ : Kernel α β) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsMarkovKernel κ] [IsProbabilityMeasure ν] :
    channelMutualInfo μ κ + klDiv (κ ∘ₘ μ) ν = ∫⁻ x, klDiv (κ x) ν ∂μ ∧
      ∫⁻ x, klDiv (κ x) ν ∂μ =
        klDiv (κ ∘ₘ μ) ν + ∫⁻ x, klDiv (κ x) (κ ∘ₘ μ) ∂μ := by
  have h1 := channelMutualInfo_add_klDiv_comp μ κ ν
  have h2 := channelMutualInfo_eq_lintegral_klDiv μ κ
  refine ⟨h1, ?_⟩
  rw [← h1, h2, add_comm]

/-- Specialization of `topsoe_identity` to `α = β = X` and `μ = ν = Q`, matching the literal
equation in `compgr6.tex:699-706`. -/
theorem topsoe_identity_self {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated X X]
    (P : Kernel X X) (Q : Measure X) [IsMarkovKernel P] [IsProbabilityMeasure Q] :
    ∫⁻ x, klDiv (P x) Q ∂Q =
      klDiv (P ∘ₘ Q) Q + ∫⁻ x, klDiv (P x) (P ∘ₘ Q) ∂Q :=
  (topsoe_identity Q P Q).2

end TopsoeIdentity

/-! ### 2. Literal refutation of Theorem 15 (`compgr6.tex:688-694`) -/

section LiteralDisproof

/-- **Literal refutation of Theorem 15 (`compgr6.tex:688-694`)**: on `Bool` with
`Φ = Kernel.id`, `Q_in = uniformBoolMeasure`, `S = Measure.dirac false`, and
`Q = uniformBoolMeasure`, the invariant-measure and finite-KL hypotheses hold while
`klDiv ((Φ ^ n) ∘ₘ S) ((Φ ^ n) ∘ₘ Q) = ENNReal.ofReal (Real.log 2) > 0` for all `n`. -/
theorem main_literal_disproof :
    ¬ ∀ (A : Type) [MeasurableSpace A] (Φ : Kernel A A) [IsMarkovKernel Φ]
      (Q_in : Measure A) [IsProbabilityMeasure Q_in], Φ.Invariant Q_in →
      ∀ (S Q : Measure A) [IsProbabilityMeasure S] [IsProbabilityMeasure Q],
        klDiv S Q ≠ ∞ →
        ∃ (Pstar : Measure A), IsProbabilityMeasure Pstar ∧
          Tendsto (fun n : ℕ ↦
            klDiv ((Φ ^ n : Kernel A A) ∘ₘ S) ((Φ ^ n : Kernel A A) ∘ₘ Q)) atTop (𝓝 0) ∧
          ∀ n : ℕ, klDiv ((Φ ^ n : Kernel A A) ∘ₘ Q) Q_in = klDiv Q Q_in := by
  intro h
  have hinv : (Kernel.id : Kernel Bool Bool).Invariant uniformBoolMeasure := Measure.id_comp
  have hs_inv : (Kernel.id : Kernel Bool Bool).Invariant (Measure.dirac false) := Measure.id_comp
  have hfin : klDiv (Measure.dirac false) uniformBoolMeasure ≠ ∞ := by
    rw [klDiv_dirac_uniformBoolMeasure]
    exact ENNReal.ofReal_ne_top
  obtain ⟨Pstar, _, htend, -⟩ :=
    h Bool Kernel.id uniformBoolMeasure hinv (Measure.dirac false) uniformBoolMeasure hfin
  have hconst : (fun n : ℕ ↦
      klDiv (((Kernel.id : Kernel Bool Bool) ^ n : Kernel Bool Bool) ∘ₘ Measure.dirac false)
        (((Kernel.id : Kernel Bool Bool) ^ n : Kernel Bool Bool) ∘ₘ uniformBoolMeasure)) =
      fun _ : ℕ ↦ ENNReal.ofReal (Real.log 2) := by
    funext n
    rw [hs_inv.pow_comp n, hinv.pow_comp n, klDiv_dirac_uniformBoolMeasure]
  rw [hconst, tendsto_const_nhds_iff] at htend
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.log 2) :=
    ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  exact hpos.ne' htend

end LiteralDisproof

/-! ### 3. Shift-register counterexample for the typo-repaired Theorem 15 -/

section RepairedDisproof

/-- Biased Bernoulli probability measure on `Bool` giving mass `3 / 4` to `false` and `1 / 4` to
`true`. -/
noncomputable def bernQuarter : Measure Bool :=
  ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

/-- Definitional unfolding of `bernQuarter`. -/
theorem bernQuarter_def :
    bernQuarter = ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true := by
  rfl

@[simp]
theorem bernQuarter_false : bernQuarter {false} = (3 / 4 : ℝ≥0∞) := by
  rw [bernQuarter_def]
  simp

@[simp]
theorem bernQuarter_true : bernQuarter {true} = (1 / 4 : ℝ≥0∞) := by
  rw [bernQuarter_def]
  simp

/-- `bernQuarter` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBernQuarter : IsProbabilityMeasure bernQuarter where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by
      ext b
      cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton true),
      bernQuarter_false, bernQuarter_true]
    simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (3 / 4 : ℝ≥0) + 1 / 4 = 1)

private noncomputable def bernThreeQuarters : Measure Bool :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false +
    ((3 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

private lemma bernThreeQuarters_false : bernThreeQuarters {false} = (1 / 4 : ℝ≥0∞) := by
  simp [bernThreeQuarters]

private lemma bernThreeQuarters_true : bernThreeQuarters {true} = (3 / 4 : ℝ≥0∞) := by
  simp [bernThreeQuarters]

private instance instIsProbabilityMeasureBernThreeQuarters :
    IsProbabilityMeasure bernThreeQuarters where
  measure_univ := by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by
      ext b
      cases b <;> simp
    rw [huniv, measure_union (by simp) (measurableSet_singleton true),
      bernThreeQuarters_false, bernThreeQuarters_true]
    simpa using congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (by norm_num : (1 / 4 : ℝ≥0) + 3 / 4 = 1)

/-- Fair i.i.d. product measure on `ℕ → Bool`. -/
noncomputable def bitSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure

/-- Definitional unfolding of `bitSeqMeasure`. -/
theorem bitSeqMeasure_def :
    bitSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ uniformBoolMeasure := by
  rfl

/-- `bitSeqMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureBitSeqMeasure : IsProbabilityMeasure bitSeqMeasure := by
  rw [bitSeqMeasure_def]
  infer_instance

/-- Invariant product measure `uniformBoolMeasure.prod bitSeqMeasure` on `Bool × (ℕ → Bool)`. -/
noncomputable def shiftRegisterInvariant : Measure (Bool × (ℕ → Bool)) :=
  uniformBoolMeasure.prod bitSeqMeasure

/-- Definitional unfolding of `shiftRegisterInvariant`. -/
theorem shiftRegisterInvariant_def :
    shiftRegisterInvariant = uniformBoolMeasure.prod bitSeqMeasure := by
  rfl

/-- `shiftRegisterInvariant` is a probability measure on `Bool × (ℕ → Bool)`. -/
instance instIsProbabilityMeasureShiftRegisterInvariant :
    IsProbabilityMeasure shiftRegisterInvariant := by
  rw [shiftRegisterInvariant_def]
  infer_instance

/-- Initial source measure `(Measure.dirac true).prod bitSeqMeasure` on `Bool × (ℕ → Bool)`. -/
noncomputable def shiftRegisterSource : Measure (Bool × (ℕ → Bool)) :=
  (Measure.dirac true).prod bitSeqMeasure

/-- Definitional unfolding of `shiftRegisterSource`. -/
theorem shiftRegisterSource_def :
    shiftRegisterSource = (Measure.dirac true).prod bitSeqMeasure := by
  rfl

/-- `shiftRegisterSource` is a probability measure on `Bool × (ℕ → Bool)`. -/
instance instIsProbabilityMeasureShiftRegisterSource :
    IsProbabilityMeasure shiftRegisterSource := by
  rw [shiftRegisterSource_def]
  infer_instance

private def consSeq (p : Bool × (ℕ → Bool)) (k : ℕ) : Bool :=
  Nat.casesOn k p.1 p.2

private def splitSeq (y : ℕ → Bool) : Bool × (ℕ → Bool) :=
  (y 0, fun k ↦ y (k + 1))

private lemma measurable_consSeq : Measurable consSeq := by
  rw [measurable_pi_iff]
  intro k
  cases k with
  | zero => exact measurable_fst
  | succ k => exact (measurable_pi_apply k).comp measurable_snd

private lemma measurable_splitSeq : Measurable splitSeq :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1))

private def consMeasEquiv : Bool × (ℕ → Bool) ≃ᵐ (ℕ → Bool) where
  toFun := consSeq
  invFun := splitSeq
  left_inv p := by ext <;> rfl
  right_inv y := by
    funext k
    cases k <;> rfl
  measurable_toFun := measurable_consSeq
  measurable_invFun := measurable_splitSeq

private def shiftRegisterStep (q : (Bool × (ℕ → Bool)) × (Bool × Bool)) :
    Bool × (ℕ → Bool) :=
  (q.2.1, consSeq (xor q.1.1 q.2.2, q.1.2))

private lemma measurable_xor_bool : Measurable (fun p : Bool × Bool ↦ xor p.1 p.2) :=
  measurable_of_countable _

private lemma measurable_shiftRegisterStep : Measurable shiftRegisterStep :=
  (measurable_fst.comp measurable_snd).prodMk
    (measurable_consSeq.comp
      ((measurable_xor_bool.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_fst)))

/-- The Markov shift-register kernel on `Bool × (ℕ → Bool)`: given `(z, y)`, it samples
independent `z' ~ uniformBoolMeasure` and `w ~ bernQuarter` and transitions to
`(z', fun k ↦ Nat.casesOn k (xor z w) y)`. -/
noncomputable def shiftRegisterKernel :
    Kernel (Bool × (ℕ → Bool)) (Bool × (ℕ → Bool)) :=
  ((Kernel.id : Kernel (Bool × (ℕ → Bool)) (Bool × (ℕ → Bool))) ×ₖ
    Kernel.const (Bool × (ℕ → Bool)) (uniformBoolMeasure.prod bernQuarter)).map
    fun q : (Bool × (ℕ → Bool)) × (Bool × Bool) ↦
      (q.2.1, fun k ↦ Nat.casesOn k (xor q.1.1 q.2.2) q.1.2)

/-- Definitional unfolding of `shiftRegisterKernel`. -/
theorem shiftRegisterKernel_def :
    shiftRegisterKernel =
      ((Kernel.id : Kernel (Bool × (ℕ → Bool)) (Bool × (ℕ → Bool))) ×ₖ
        Kernel.const (Bool × (ℕ → Bool)) (uniformBoolMeasure.prod bernQuarter)).map
        fun q : (Bool × (ℕ → Bool)) × (Bool × Bool) ↦
          (q.2.1, fun k ↦ Nat.casesOn k (xor q.1.1 q.2.2) q.1.2) := by
  rfl

private lemma shiftRegisterStep_eq_fun :
    shiftRegisterStep = fun q : (Bool × (ℕ → Bool)) × (Bool × Bool) ↦
      (q.2.1, fun k ↦ Nat.casesOn k (xor q.1.1 q.2.2) q.1.2) :=
  rfl

/-- `shiftRegisterKernel` is a Markov kernel on `Bool × (ℕ → Bool)`. -/
instance instIsMarkovKernelShiftRegisterKernel : IsMarkovKernel shiftRegisterKernel := by
  rw [shiftRegisterKernel_def, ← shiftRegisterStep_eq_fun]
  exact Kernel.IsMarkovKernel.map _ measurable_shiftRegisterStep

private lemma shiftRegisterKernel_comp (μ : Measure (Bool × (ℕ → Bool))) [SFinite μ] :
    shiftRegisterKernel ∘ₘ μ =
      (μ.prod (uniformBoolMeasure.prod bernQuarter)).map shiftRegisterStep := by
  rw [shiftRegisterKernel_def, ← shiftRegisterStep_eq_fun,
    ← Measure.map_comp _ _ measurable_shiftRegisterStep,
    ← Measure.compProd_eq_comp_prod, Measure.compProd_const]

private lemma map_consMeasEquiv_uniform_prod_bitSeq :
    (uniformBoolMeasure.prod bitSeqMeasure).map consMeasEquiv = bitSeqMeasure := by
  rw [bitSeqMeasure_def]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ uniformBoolMeasure) fun s t ht ↦ ?_
  rw [Measure.map_apply consMeasEquiv.measurable
    (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let s' : Finset ℕ := s.preimage Nat.succ Nat.succ_injective.injOn
  have hpre : consMeasEquiv ⁻¹' (Set.pi (s : Set ℕ) t) =
      (if (0 : ℕ) ∈ s then t 0 else Set.univ) ×ˢ Set.pi (s' : Set ℕ) (fun k ↦ t (k + 1)) := by
    classical
    ext ⟨b, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s',
      Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun k hk ↦ ?_⟩
      · split_ifs with h0
        · exact h 0 h0
        · trivial
      · exact h (k + 1) hk
    · rintro ⟨hb, hy⟩ k hk
      cases k with
      | zero =>
        rw [ite_eq_left hk] at hb
        exact hb
      | succ k => exact hy k hk
  have hs'_img : s'.image Nat.succ = s.erase 0 := by
    ext n
    simp only [Finset.mem_image, Finset.mem_preimage, s', Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Nat.succ_ne_zero k, hk⟩
    · rintro ⟨hn0, hns⟩
      rcases Nat.exists_eq_succ_of_ne_zero hn0 with ⟨k, rfl⟩
      exact ⟨k, hns, rfl⟩
  have hprod_s' : (∏ k ∈ s', uniformBoolMeasure (t (k + 1))) =
      ∏ n ∈ s.erase 0, uniformBoolMeasure (t n) := by
    rw [← hs'_img, Finset.prod_image (fun a _ b _ hab ↦ Nat.succ_injective hab)]
  rw [hpre, Measure.prod_prod,
    Measure.infinitePi_pi (fun _ : ℕ ↦ uniformBoolMeasure) (fun k _ ↦ ht (k + 1)), hprod_s']
  by_cases h0 : (0 : ℕ) ∈ s
  · rw [ite_eq_left h0, Finset.mul_prod_erase s (fun n ↦ uniformBoolMeasure (t n)) h0]
  · rw [ite_eq_right h0, measure_univ, one_mul, Finset.erase_eq_of_notMem h0]

private lemma map_not_uniformBoolMeasure :
    uniformBoolMeasure.map Bool.not = uniformBoolMeasure := by
  classical
  ext s _
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hs_split : ∀ (m : Measure Bool) (u : Set Bool),
      m u = (if false ∈ u then m {false} else 0) + (if true ∈ u then m {true} else 0) := by
    intro m u
    by_cases hf : false ∈ u <;> by_cases ht : true ∈ u
    · have hu : u = {false} ∪ {true} := by ext b; cases b <;> simp [hf, ht]
      rw [ite_eq_left hf, ite_eq_left ht, hu,
        measure_union (by simp) (measurableSet_singleton true)]
    · have hu : u = {false} := by ext b; cases b <;> simp [hf, ht]
      rw [ite_eq_left hf, ite_eq_right ht, hu, add_zero]
    · have hu : u = {true} := by ext b; cases b <;> simp [hf, ht]
      rw [ite_eq_right hf, ite_eq_left ht, hu, zero_add]
    · have hu : u = ∅ := by ext b; cases b <;> simp [hf, ht]
      rw [ite_eq_right hf, ite_eq_right ht, hu, measure_empty, add_zero]
  rw [hs_split uniformBoolMeasure (Bool.not ⁻¹' s), hs_split uniformBoolMeasure s]
  simp only [Set.mem_preimage, Bool.not_false, Bool.not_true, uniformBoolMeasure_singleton]
  ring

private lemma map_xor_uniform_prod_bernQuarter :
    (uniformBoolMeasure.prod bernQuarter).map (fun p : Bool × Bool ↦ xor p.1 p.2) =
      uniformBoolMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_xor_bool hs, Measure.prod_apply_symm (measurable_xor_bool hs)]
  have hfiber : ∀ w : Bool, uniformBoolMeasure {z : Bool | (z, w) ∈
      (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' s} = uniformBoolMeasure s := by
    intro w
    cases w
    · have hpre : {z : Bool | (z, false) ∈ (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' s} = s := by
        ext z; simp
      rw [hpre]
    · have hpre : {z : Bool | (z, true) ∈ (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' s} =
          Bool.not ⁻¹' s := by
        ext z; cases z <;> simp
      rw [hpre, ← Measure.map_apply (measurable_of_countable _) hs, map_not_uniformBoolMeasure]
  simp_rw [show ∀ w : Bool,
      (fun x : Bool ↦ (x, w)) ⁻¹' ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' s) =
        {z : Bool | (z, w) ∈ (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' s} from fun _ ↦ rfl,
    hfiber, lintegral_const, measure_univ, mul_one]

private lemma map_xor_dirac_true_prod_bernQuarter :
    ((Measure.dirac true).prod bernQuarter).map (fun p : Bool × Bool ↦ xor p.1 p.2) =
      bernThreeQuarters := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_xor_bool hs, Measure.prod_apply (measurable_xor_bool hs),
    lintegral_dirac' true (measurable_measure_prodMk_left (measurable_xor_bool hs))]
  have hpre : Prod.mk true ⁻¹' ((fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' s) = Bool.not ⁻¹' s := by
    ext w
    cases w <;> simp
  rw [hpre]
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · have hs_eq : s = {false} ∪ {true} := by ext b; cases b <;> simp [hf, ht]
    have hpre_eq : Bool.not ⁻¹' s = {false} ∪ {true} := by ext b; cases b <;> simp [hf, ht]
    rw [hpre_eq, hs_eq, measure_union (by simp) (measurableSet_singleton true),
      measure_union (by simp) (measurableSet_singleton true),
      bernQuarter_false, bernQuarter_true, bernThreeQuarters_false, bernThreeQuarters_true]
    ring
  · have hs_eq : s = {false} := by ext b; cases b <;> simp [hf, ht]
    have hpre_eq : Bool.not ⁻¹' s = {true} := by ext b; cases b <;> simp [hf, ht]
    rw [hpre_eq, hs_eq, bernQuarter_true, bernThreeQuarters_false]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp [hf, ht]
    have hpre_eq : Bool.not ⁻¹' s = {false} := by ext b; cases b <;> simp [hf, ht]
    rw [hpre_eq, hs_eq, bernQuarter_false, bernThreeQuarters_true]
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp [hf, ht]
    have hpre_eq : Bool.not ⁻¹' s = ∅ := by ext b; cases b <;> simp [hf, ht]
    rw [hpre_eq, hs_eq, measure_empty, measure_empty]

private lemma map_rearrange_prod {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ₁ : Measure α) (μ₂ : Measure β) (μ₃ : Measure γ) (μ₄ : Measure δ)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] [IsProbabilityMeasure μ₄] :
    ((μ₁.prod μ₂).prod (μ₃.prod μ₄)).map
      (fun q : (α × β) × (γ × δ) ↦ (q.2.1, ((q.1.1, q.2.2), q.1.2))) =
      μ₃.prod ((μ₁.prod μ₄).prod μ₂) := by
  classical
  have hm : Measurable (fun q : (α × β) × (γ × δ) ↦ (q.2.1, ((q.1.1, q.2.2), q.1.2))) :=
    (measurable_fst.comp measurable_snd).prodMk
      (((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
  refine (Measure.ext_prod₃ (fun {s t u} hs ht hu ↦ ?_)).symm
  rw [Measure.prod_prod, Measure.prod_prod, Measure.map_apply hm (hs.prod (ht.prod hu))]
  rw [← lintegral_indicator_one ((hs.prod (ht.prod hu)).preimage hm)]
  have hind : ∀ q : (α × β) × (γ × δ),
      ((fun q : (α × β) × (γ × δ) ↦ (q.2.1, ((q.1.1, q.2.2), q.1.2))) ⁻¹'
        (s ×ˢ (t ×ˢ u))).indicator (1 : ((α × β) × (γ × δ)) → ℝ≥0∞) q =
      s.indicator 1 q.2.1 * (t.indicator 1 (q.1.1, q.2.2) * u.indicator 1 q.1.2) := by
    intro ⟨⟨z, y⟩, ⟨z', w⟩⟩
    by_cases hz' : z' ∈ s <;> by_cases hzw : (z, w) ∈ t <;> by_cases hy : y ∈ u <;>
      simp [hz', hzw, hy]
  simp_rw [hind]
  rw [lintegral_prod _ (by fun_prop)]
  have ht_meas : Measurable fun z : α ↦ ∫⁻ w : δ, t.indicator (1 : α × δ → ℝ≥0∞) (z, w) ∂μ₄ :=
    (measurable_one.indicator ht).lintegral_prod_right'
  have hinner : ∀ p : α × β,
      (∫⁻ r : γ × δ, s.indicator 1 r.1 * (t.indicator 1 (p.1, r.2) * u.indicator 1 p.2)
        ∂(μ₃.prod μ₄)) =
      μ₃ s * (u.indicator 1 p.2 * ∫⁻ w : δ, t.indicator (1 : α × δ → ℝ≥0∞) (p.1, w) ∂μ₄) := by
    intro ⟨z, y⟩
    rw [lintegral_prod _ (by fun_prop)]
    have hmul : ∀ z' : γ,
        (∫⁻ w : δ, s.indicator 1 z' * (t.indicator 1 (z, w) * u.indicator 1 y) ∂μ₄) =
        s.indicator 1 z' * (u.indicator 1 y *
          ∫⁻ w : δ, t.indicator (1 : α × δ → ℝ≥0∞) (z, w) ∂μ₄) := by
      intro z'
      rw [lintegral_const_mul _ (by fun_prop)]
      have hcomm : (fun w : δ ↦ t.indicator (1 : α × δ → ℝ≥0∞) (z, w) * u.indicator 1 y) =
          fun w : δ ↦ u.indicator 1 y * t.indicator (1 : α × δ → ℝ≥0∞) (z, w) := by
        funext w; exact mul_comm _ _
      rw [hcomm, lintegral_const_mul _ (by fun_prop)]
    simp_rw [hmul, lintegral_mul_const _ (measurable_one.indicator hs), lintegral_indicator_one hs]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_prod _ (by fun_prop)]
  have houter : ∀ z : α,
      (∫⁻ y : β, u.indicator 1 y * ∫⁻ w : δ, t.indicator (1 : α × δ → ℝ≥0∞) (z, w) ∂μ₄ ∂μ₂) =
      μ₂ u * ∫⁻ w : δ, t.indicator (1 : α × δ → ℝ≥0∞) (z, w) ∂μ₄ := by
    intro z
    rw [lintegral_mul_const _ (measurable_one.indicator hu), lintegral_indicator_one hu]
  simp_rw [houter]
  rw [lintegral_const_mul _ ht_meas, ← lintegral_indicator_one ht,
    lintegral_prod _ (measurable_one.indicator ht).aemeasurable]
  ring

private lemma shiftRegisterKernel_comp_prod (μ₁ : Measure Bool) (μ₂ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    shiftRegisterKernel ∘ₘ (μ₁.prod μ₂) =
      uniformBoolMeasure.prod
        ((((μ₁.prod bernQuarter).map (fun p : Bool × Bool ↦ xor p.1 p.2)).prod μ₂).map
          consMeasEquiv) := by
  rw [shiftRegisterKernel_comp]
  let f₁ : (Bool × (ℕ → Bool)) × (Bool × Bool) → Bool × ((Bool × Bool) × (ℕ → Bool)) :=
    fun q ↦ (q.2.1, ((q.1.1, q.2.2), q.1.2))
  let f₂ : Bool × ((Bool × Bool) × (ℕ → Bool)) → Bool × (Bool × (ℕ → Bool)) :=
    Prod.map id (Prod.map (fun p : Bool × Bool ↦ xor p.1 p.2) id)
  let f₃ : Bool × (Bool × (ℕ → Bool)) → Bool × (ℕ → Bool) :=
    Prod.map id consMeasEquiv
  have hf₁ : Measurable f₁ :=
    (measurable_fst.comp measurable_snd).prodMk
      (((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst))
  have hf₂ : Measurable f₂ := measurable_id.prodMap (measurable_xor_bool.prodMap measurable_id)
  have hf₃ : Measurable f₃ := measurable_id.prodMap consMeasEquiv.measurable
  have hcomp : shiftRegisterStep = f₃ ∘ (f₂ ∘ f₁) := by
    funext ⟨⟨z, y⟩, ⟨z', w⟩⟩
    rfl
  rw [hcomp, ← Measure.map_map hf₃ (hf₂.comp hf₁), ← Measure.map_map hf₂ hf₁,
    map_rearrange_prod μ₁ μ₂ uniformBoolMeasure bernQuarter]
  dsimp only [f₂, f₃]
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_xor_bool.prodMap measurable_id),
    Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_xor_bool measurable_id,
    Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_id consMeasEquiv.measurable,
    Measure.map_id]

/-- `shiftRegisterInvariant` is invariant under `shiftRegisterKernel`. -/
theorem shiftRegisterKernel_invariant :
    shiftRegisterKernel.Invariant shiftRegisterInvariant := by
  change shiftRegisterKernel ∘ₘ shiftRegisterInvariant = shiftRegisterInvariant
  rw [shiftRegisterInvariant_def, shiftRegisterKernel_comp_prod,
    map_xor_uniform_prod_bernQuarter, map_consMeasEquiv_uniform_prod_bitSeq]

private lemma klDiv_shiftRegisterSource_invariant :
    klDiv shiftRegisterSource shiftRegisterInvariant = ENNReal.ofReal (Real.log 2) := by
  rw [shiftRegisterSource_def, shiftRegisterInvariant_def, Measure.klDiv_prod_left,
    measure_univ, one_mul, klDiv_dirac_uniformBoolMeasure]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private lemma klDiv_shiftRegisterKernel_comp_source :
    klDiv (shiftRegisterKernel ∘ₘ shiftRegisterSource) shiftRegisterInvariant =
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (1 / 2) + (3 / 4 : ℝ) * Real.log (3 / 2)) := by
  rw [shiftRegisterSource_def, shiftRegisterInvariant_def, shiftRegisterKernel_comp_prod,
    map_xor_dirac_true_prod_bernQuarter]
  have h1 : uniformBoolMeasure.prod
      ((bernThreeQuarters.prod bitSeqMeasure).map consMeasEquiv) =
      (uniformBoolMeasure.prod (bernThreeQuarters.prod bitSeqMeasure)).map
        (Prod.map id consMeasEquiv) := by
    rw [← Measure.map_prod_map _ _ measurable_id consMeasEquiv.measurable, Measure.map_id]
  have h2 : uniformBoolMeasure.prod bitSeqMeasure =
      (uniformBoolMeasure.prod (uniformBoolMeasure.prod bitSeqMeasure)).map
        (Prod.map id consMeasEquiv) := by
    rw [← Measure.map_prod_map _ _ measurable_id consMeasEquiv.measurable, Measure.map_id,
      map_consMeasEquiv_uniform_prod_bitSeq]
  let e : Bool × (Bool × (ℕ → Bool)) ≃ᵐ Bool × (ℕ → Bool) :=
    (MeasurableEquiv.refl Bool).prodCongr consMeasEquiv
  have he : (e : Bool × (Bool × (ℕ → Bool)) → Bool × (ℕ → Bool)) =
      Prod.map id consMeasEquiv := rfl
  rw [h1, h2, ← he, klDiv_map_measurableEquiv, Measure.klDiv_prod_right,
    measure_univ, one_mul, Measure.klDiv_prod_left, measure_univ, one_mul]
  have hne : ∀ x : Bool, uniformBoolMeasure {x} ≠ 0 := fun x ↦ by
    rw [uniformBoolMeasure_singleton]; simp
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hne]
  simp only [Fintype.sum_bool, Measure.real, bernThreeQuarters_false, bernThreeQuarters_true,
    uniformBoolMeasure_singleton, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
  norm_num [add_comm]

private lemma klDiv_shiftRegisterKernel_comp_source_lt :
    klDiv (shiftRegisterKernel ∘ₘ shiftRegisterSource) shiftRegisterInvariant <
      klDiv shiftRegisterSource shiftRegisterInvariant := by
  rw [klDiv_shiftRegisterKernel_comp_source, klDiv_shiftRegisterSource_invariant,
    ENNReal.ofReal_lt_ofReal_iff (Real.log_pos one_lt_two)]
  have hlog : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h12, h32]
  linarith

private def shiftProj (n : ℕ) (p : Bool × (ℕ → Bool)) : Bool × (ℕ → Bool) :=
  (p.2 (n - 1), fun k ↦ p.2 (n + k))

private lemma measurable_shiftProj (n : ℕ) : Measurable (shiftProj n) :=
  ((measurable_pi_apply (n - 1)).comp measurable_snd).prodMk
    (Measurable.of_eval fun k ↦ (measurable_pi_apply (n + k)).comp measurable_snd)

private noncomputable def xorTail (μ : Measure (Bool × (ℕ → Bool))) :
    Measure (Bool × (ℕ → Bool)) :=
  (μ.prod bernQuarter).map fun q : (Bool × (ℕ → Bool)) × Bool ↦ (xor q.1.1 q.2, q.1.2)

private lemma measurable_xorTailMap :
    Measurable (fun q : (Bool × (ℕ → Bool)) × Bool ↦ (xor q.1.1 q.2, q.1.2)) :=
  (measurable_xor_bool.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst)

private instance instIsProbabilityMeasureXorTail (μ : Measure (Bool × (ℕ → Bool)))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (xorTail μ) where
  measure_univ := by
    rw [xorTail, Measure.map_apply measurable_xorTailMap .univ, Set.preimage_univ, measure_univ]

private lemma map_shiftProj_one_shiftRegisterKernel (μ : Measure (Bool × (ℕ → Bool)))
    [IsProbabilityMeasure μ] :
    (shiftRegisterKernel ∘ₘ μ).map (shiftProj 1) = xorTail μ := by
  rw [shiftRegisterKernel_comp,
    Measure.map_map (measurable_shiftProj 1) measurable_shiftRegisterStep]
  have hcomp : shiftProj 1 ∘ shiftRegisterStep =
      (fun q : (Bool × (ℕ → Bool)) × Bool ↦ (xor q.1.1 q.2, q.1.2)) ∘
        Prod.map id Prod.snd := by
    funext ⟨⟨z, y⟩, ⟨z', w⟩⟩
    simp only [Function.comp_apply, shiftProj, shiftRegisterStep, Nat.sub_self, Prod.map_apply,
      id_eq]
    refine Prod.ext rfl (funext fun k ↦ ?_)
    dsimp only
    rw [Nat.add_comm 1 k]
    rfl
  rw [hcomp, ← Measure.map_map measurable_xorTailMap (measurable_id.prodMap measurable_snd),
    ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
    Measure.map_snd_prod, measure_univ, one_smul]
  rfl

private lemma map_shiftProj_succ_shiftRegisterKernel (m : ℕ)
    (ν : Measure (Bool × (ℕ → Bool))) [IsProbabilityMeasure ν] :
    (shiftRegisterKernel ∘ₘ ν).map (shiftProj (m + 2)) = ν.map (shiftProj (m + 1)) := by
  rw [shiftRegisterKernel_comp,
    Measure.map_map (measurable_shiftProj (m + 2)) measurable_shiftRegisterStep]
  have hcomp : shiftProj (m + 2) ∘ shiftRegisterStep = shiftProj (m + 1) ∘ Prod.fst := by
    funext ⟨⟨z, y⟩, ⟨z', w⟩⟩
    simp only [Function.comp_apply, shiftProj, shiftRegisterStep, Nat.add_sub_cancel]
    refine Prod.ext rfl (funext fun k ↦ ?_)
    dsimp only
    rw [show m + 2 + k = (m + 1 + k) + 1 by omega]
    rfl
  rw [hcomp, ← Measure.map_map (measurable_shiftProj (m + 1)) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_shiftProj_pow_shiftRegisterKernel (μ : Measure (Bool × (ℕ → Bool)))
    [IsProbabilityMeasure μ] (m : ℕ) :
    ((shiftRegisterKernel ^ (m + 1) : Kernel (Bool × (ℕ → Bool)) (Bool × (ℕ → Bool))) ∘ₘ μ).map
      (shiftProj (m + 1)) = xorTail μ := by
  induction m with
  | zero =>
    rw [pow_one]
    exact map_shiftProj_one_shiftRegisterKernel μ
  | succ m ih =>
    have hpow : shiftRegisterKernel ^ (m + 1 + 1) =
        shiftRegisterKernel ∘ₖ (shiftRegisterKernel ^ (m + 1)) := by
      rw [Nat.add_comm (m + 1) 1, Kernel.pow_add, pow_one]
    rw [hpow, ← Measure.comp_assoc, map_shiftProj_succ_shiftRegisterKernel m, ih]

private lemma xorTail_injective {μ₁ μ₂ : Measure (Bool × (ℕ → Bool))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : xorTail μ₁ = xorTail μ₂) : μ₁ = μ₂ := by
  refine Measure.ext_prod fun {s t} _ ht ↦ ?_
  have hfib : ∀ (μ : Measure (Bool × (ℕ → Bool))) (b : Bool),
      xorTail μ ({b} ×ˢ t) =
        μ ({b} ×ˢ t) * (3 / 4 : ℝ≥0∞) + μ ({!b} ×ˢ t) * (1 / 4 : ℝ≥0∞) := by
    intro μ b
    rw [xorTail, Measure.map_apply measurable_xorTailMap ((measurableSet_singleton b).prod ht)]
    have hpre : (fun q : (Bool × (ℕ → Bool)) × Bool ↦ (xor q.1.1 q.2, q.1.2)) ⁻¹'
        ({b} ×ˢ t) = (({b} ×ˢ t) ×ˢ {false}) ∪ (({!b} ×ˢ t) ×ˢ {true}) := by
      ext ⟨⟨z, y⟩, w⟩
      cases b <;> cases z <;> cases w <;> simp
    have hdisj : Disjoint (({b} ×ˢ t) ×ˢ ({false} : Set Bool)) (({!b} ×ˢ t) ×ˢ {true}) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ by simp_all
    rw [hpre, measure_union hdisj
        (((MeasurableSet.of_discrete).prod ht).prod MeasurableSet.of_discrete),
      Measure.prod_prod, Measure.prod_prod, bernQuarter_false, bernQuarter_true]
  have hfalse : (xorTail μ₁).real ({false} ×ˢ t) = (xorTail μ₂).real ({false} ×ˢ t) := by rw [h]
  have htrue : (xorTail μ₁).real ({true} ×ˢ t) = (xorTail μ₂).real ({true} ×ˢ t) := by rw [h]
  have hreal_fib : ∀ (μ : Measure (Bool × (ℕ → Bool))) [IsProbabilityMeasure μ] (b : Bool),
      (xorTail μ).real ({b} ×ˢ t) =
        (3 / 4 : ℝ) * μ.real ({b} ×ˢ t) + (1 / 4 : ℝ) * μ.real ({!b} ×ˢ t) := by
    intro μ _ b
    rw [Measure.real_def, hfib μ b, ENNReal.toReal_add
        (ENNReal.mul_ne_top (measure_ne_top _ _) (by finiteness))
        (ENNReal.mul_ne_top (measure_ne_top _ _) (by finiteness)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num [Measure.real_def, mul_comm]
  have hf1 := hreal_fib μ₁ false
  have hf2 := hreal_fib μ₂ false
  have ht1 := hreal_fib μ₁ true
  have ht2 := hreal_fib μ₂ true
  simp only [Bool.not_false, Bool.not_true] at hf1 hf2 ht1 ht2
  have hmf : μ₁.real ({false} ×ˢ t) = μ₂.real ({false} ×ˢ t) := by linarith
  have hmt : μ₁.real ({true} ×ˢ t) = μ₂.real ({true} ×ˢ t) := by linarith
  have heqf : μ₁ ({false} ×ˢ t) = μ₂ ({false} ×ˢ t) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmf
  have heqt : μ₁ ({true} ×ˢ t) = μ₂ ({true} ×ˢ t) :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hmt
  by_cases hf : false ∈ s <;> by_cases ht_mem : true ∈ s
  · have hs_eq : s = {false} ∪ {true} := by ext b; cases b <;> simp [hf, ht_mem]
    have hdisj : Disjoint ({false} ×ˢ t) ({true} ×ˢ t) :=
      Set.disjoint_left.2 fun p h1 h2 ↦ by simp_all
    rw [hs_eq, Set.union_prod,
      measure_union hdisj ((measurableSet_singleton true).prod ht),
      measure_union hdisj ((measurableSet_singleton true).prod ht), heqf, heqt]
  · have hs_eq : s = {false} := by ext b; cases b <;> simp [hf, ht_mem]
    rw [hs_eq, heqf]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp [hf, ht_mem]
    rw [hs_eq, heqt]
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp [hf, ht_mem]
    rw [hs_eq, Set.empty_prod, measure_empty, measure_empty]

/-- **Refutation of the typo-repaired Theorem 15 (`compgr6.tex:688-694`)**: even after
repairing the `Q`/`P*` typo to `klDiv S Q_in ≠ ∞ → ∃ P*, Tendsto (fun n ↦ klDiv ((Φ ^ n) ∘ₘ S)
((Φ ^ n) ∘ₘ P*)) atTop (𝓝 0) ∧ ∀ n, klDiv ((Φ ^ n) ∘ₘ P*) Q_in = klDiv P* Q_in`, and even
restricting to compact Hausdorff Polish Borel spaces, the statement fails on
`Bool × (ℕ → Bool)` with `shiftRegisterKernel`, `shiftRegisterInvariant`, and
`shiftRegisterSource`. -/
theorem main_repaired_disproof :
    ¬ ∀ (A : Type) [TopologicalSpace A] [CompactSpace A] [T2Space A] [PolishSpace A]
      [MeasurableSpace A] [BorelSpace A]
      (Φ : Kernel A A) [IsMarkovKernel Φ] (Q_in : Measure A) [IsProbabilityMeasure Q_in],
      Φ.Invariant Q_in →
      ∀ (S : Measure A) [IsProbabilityMeasure S],
        klDiv S Q_in ≠ ∞ →
        ∃ (Pstar : Measure A), IsProbabilityMeasure Pstar ∧
          Tendsto (fun n : ℕ ↦
            klDiv ((Φ ^ n : Kernel A A) ∘ₘ S) ((Φ ^ n : Kernel A A) ∘ₘ Pstar)) atTop (𝓝 0) ∧
          ∀ n : ℕ, klDiv ((Φ ^ n : Kernel A A) ∘ₘ Pstar) Q_in = klDiv Pstar Q_in := by
  intro h
  have hfin : klDiv shiftRegisterSource shiftRegisterInvariant ≠ ∞ := by
    rw [klDiv_shiftRegisterSource_invariant]
    exact ENNReal.ofReal_ne_top
  obtain ⟨Pstar, hPprob, htend, hconst⟩ :=
    h (Bool × (ℕ → Bool)) shiftRegisterKernel shiftRegisterInvariant
      shiftRegisterKernel_invariant shiftRegisterSource hfin
  have hd_le : ∀ m : ℕ, klDiv (xorTail shiftRegisterSource) (xorTail Pstar) ≤
      klDiv ((shiftRegisterKernel ^ (m + 1) : Kernel _ _) ∘ₘ shiftRegisterSource)
        ((shiftRegisterKernel ^ (m + 1) : Kernel _ _) ∘ₘ Pstar) := by
    intro m
    rw [← map_shiftProj_pow_shiftRegisterKernel shiftRegisterSource m,
      ← map_shiftProj_pow_shiftRegisterKernel Pstar m]
    exact klDiv_map_le _ _ (measurable_shiftProj (m + 1))
  have htend_shift : Tendsto (fun m : ℕ ↦
      klDiv ((shiftRegisterKernel ^ (m + 1) : Kernel _ _) ∘ₘ shiftRegisterSource)
        ((shiftRegisterKernel ^ (m + 1) : Kernel _ _) ∘ₘ Pstar)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hkl0 : klDiv (xorTail shiftRegisterSource) (xorTail Pstar) = 0 :=
    le_antisymm (ge_of_tendsto htend_shift (Eventually.of_forall hd_le)) zero_le
  have hPeq : Pstar = shiftRegisterSource :=
    (xorTail_injective (klDiv_eq_zero_iff.mp hkl0)).symm
  have hstep1 := hconst 1
  rw [pow_one, hPeq] at hstep1
  exact klDiv_shiftRegisterKernel_comp_source_lt.ne hstep1

end RepairedDisproof

/-! ### 4. Joint standing-hypothesis non-vacuity certificate -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity certificate**: both `(Bool, Kernel.id, uniformBoolMeasure,
Measure.dirac false, uniformBoolMeasure)` and `(Bool × (ℕ → Bool), shiftRegisterKernel,
shiftRegisterInvariant, shiftRegisterSource)` satisfy all standing hypotheses of Theorem `main`
(compact Hausdorff Polish Borel spaces, Markov kernels, invariant probability measure, positive
finite source divergence). -/
theorem main_standing_hypotheses_nonvacuous :
    (CompactSpace Bool ∧ T2Space Bool ∧ PolishSpace Bool ∧ BorelSpace Bool ∧
      IsMarkovKernel (Kernel.id : Kernel Bool Bool) ∧
      IsProbabilityMeasure uniformBoolMeasure ∧
      (Kernel.id : Kernel Bool Bool).Invariant uniformBoolMeasure ∧
      IsProbabilityMeasure (Measure.dirac false) ∧
      0 < klDiv (Measure.dirac false) uniformBoolMeasure ∧
      klDiv (Measure.dirac false) uniformBoolMeasure ≠ ∞) ∧
    (CompactSpace (Bool × (ℕ → Bool)) ∧ T2Space (Bool × (ℕ → Bool)) ∧
      PolishSpace (Bool × (ℕ → Bool)) ∧ BorelSpace (Bool × (ℕ → Bool)) ∧
      IsMarkovKernel shiftRegisterKernel ∧
      IsProbabilityMeasure shiftRegisterInvariant ∧
      shiftRegisterKernel.Invariant shiftRegisterInvariant ∧
      IsProbabilityMeasure shiftRegisterSource ∧
      0 < klDiv shiftRegisterSource shiftRegisterInvariant ∧
      klDiv shiftRegisterSource shiftRegisterInvariant ≠ ∞) := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Measure.id_comp, inferInstance, ?_, ?_⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, shiftRegisterKernel_invariant, inferInstance, ?_, ?_⟩⟩
  · rw [klDiv_dirac_uniformBoolMeasure, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [klDiv_dirac_uniformBoolMeasure]
    exact ENNReal.ofReal_ne_top
  · rw [klDiv_shiftRegisterSource_invariant, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  · rw [klDiv_shiftRegisterSource_invariant]
    exact ENNReal.ofReal_ne_top

end NonVacuity

end Papers.arxiv_0901_0015
