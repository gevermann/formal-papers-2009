module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Computation and
   Dynamics: Classical and Quantum", arXiv:0909.1594, https://arxiv.org/abs/0909.1594, DOI:
   https://doi.org/10.1063/1.3431506. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Algebra.Polynomial.BinomialType
public import Papers.arxiv_0909_1594.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Section 3: Polynomial Sequences of Binomial Type, Propagators, and Path Integrals

Formalization of Section 3 of Vladimir V. Kisil's *"Computation and Dynamics: Classical and
Quantum"* (`arXiv:0909.1594`, `comput-dynamics.tex:389-462`):

- Recalls of tokens (`IsToken`), polynomial sequences of binomial type (`IsBinomialType`), their
  equivalence `p_n(x) = n! q_n(x)`, and all five classical families (power monomials, falling
  factorials, rising factorials, Abel polynomials, and binomial-type Laguerre polynomials).
- **Proposition 3.1** (`comput-dynamics.tex:443-447`): any unitary quantum system evaluates its
  own propagator `K(q₂, t₂; q₁, t₁)` simultaneously along all discrete paths across any time
  partition, with probability conservation `∑_{q₂} ‖K(q₂, t₂; q₁, t₁)‖² = 1` and a concrete
  non-diagonal qubit witness (`quantumEvolution_nonvacuity`).
- **Path computation formula for tokens (`comput-dynamics.tex:450-457`)**:
  for any token `q` over `ℝ` whose Hamiltonian series `h(p) = ∑_{k=0}^∞ q_k'(0) e^{i p k}` is
  absolutely summable, we prove both the exact Fourier / phase-space integral formula
  `q_n(x) = (1 / 2π) ∫_0^{2π} exp(-i p n + x h(p)) dp` and the `N`-slice discrete phase-space
  path integral over all paths `k_0 = 0, ..., k_N = n`.
-/

public section

namespace Papers.arxiv_0909_1594

open PaperLib.Algebra
open Polynomial
open MeasureTheory
open scoped Matrix

/-! ### Tokens and polynomial sequences of binomial type (`comput-dynamics.tex:398-407`) -/

/-- A *token* from `ℕ` to `ℝ` (`comput-dynamics.tex:398-403`). -/
public abbrev RealToken (q : Polynomial.Sequence ℝ) : Prop :=
  IsToken q

/-- A real polynomial sequence of *binomial type* (`comput-dynamics.tex:404-405`). -/
public abbrev RealBinomialType (p : Polynomial.Sequence ℝ) : Prop :=
  IsBinomialType p

/-- Equivalence between tokens `q_n(x)` and binomial-type sequences `p_n(x) = n! q_n(x)`
(`comput-dynamics.tex:404-405`). -/
theorem real_token_iff_binomialType (q : Polynomial.Sequence ℝ) :
    RealToken q ↔ RealBinomialType (factorialScale q) :=
  isToken_iff_factorialScale_isBinomialType q

/-- All five classical families cited in Section 3 (`comput-dynamics.tex:405-407`) are polynomial
sequences of binomial type: power monomials, falling factorials, rising factorials, Abel
polynomials, and binomial-type Laguerre polynomials. -/
theorem classical_binomialType_families (a : ℝ) :
    RealBinomialType (monomialBinomialSeq ℝ) ∧
    RealBinomialType (fallingFactorialBinomialSeq ℝ) ∧
    RealBinomialType (risingFactorialBinomialSeq ℝ) ∧
    RealBinomialType (abelBinomialSeq a) ∧
    RealBinomialType (laguerreBinomialSeq ℝ) :=
  ⟨isBinomialType_monomial ℝ,
   isBinomialType_fallingFactorial ℝ,
   isBinomialType_risingFactorial ℝ,
   isBinomialType_abel a,
   isBinomialType_laguerre ℝ⟩

/-! ### Propagators and Proposition 3.1 (`comput-dynamics.tex:409-447`) -/

/-- Every unitary quantum evolution yields a quantum propagator satisfying the Feynman
path-composition laws (`comput-dynamics.tex:409-447`). -/
theorem QuantumEvolution.isQuantumPropagator {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : QuantumEvolution Q) : IsQuantumPropagator S.propagator := by
  rw [isQuantumPropagator_iff]
  constructor
  · intro q₂ q₁ t
    simp only [QuantumEvolution.propagator_apply, S.unitary_self, OneMemClass.coe_one,
      Matrix.one_apply]
  · intro q₂ q₁ t₂ tₘ t₁
    simp only [QuantumEvolution.propagator_apply]
    rw [← S.unitary_comp t₂ tₘ t₁, Submonoid.coe_mul, Matrix.mul_apply]

/-- Unitarity implies conservation of total transition probability
`∑_{q₂} ‖K(q₂, t₂; q₁, t₁)‖² = 1` (`comput-dynamics.tex:412-419`). -/
theorem QuantumEvolution.sum_normSq_propagator {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : QuantumEvolution Q) (q₁ : Q) (t₂ t₁ : ℝ) :
    ∑ q₂ : Q, ‖S.propagator q₂ t₂ q₁ t₁‖ ^ 2 = 1 := by
  have hunit : (S.U t₂ t₁ : Matrix Q Q ℂ)ᴴ * (S.U t₂ t₁ : Matrix Q Q ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (S.U t₂ t₁).property
  have hdiag := congrFun (congrFun hunit q₁) q₁
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
  have hre := congrArg Complex.re hdiag
  simp only [Complex.re_sum, Complex.one_re] at hre
  rw [← hre]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [QuantumEvolution.propagator_apply]
  have hmul : (star ((S.U t₂ t₁ : Matrix Q Q ℂ) q₂ q₁) * (S.U t₂ t₁ : Matrix Q Q ℂ) q₂ q₁).re =
      ‖(S.U t₂ t₁ : Matrix Q Q ℂ) q₂ q₁‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
    norm_cast
  exact hmul.symm

/-- **Path-sum evaluation theorem (basis for Proposition 3.1, `comput-dynamics.tex:425-447`)**:
for any quantum propagator `K` on a finite configuration space `Q` and any `N`-step time
partition `t : Fin (N + 1) → ℝ`, the transition amplitude `K(q_f, t_N; q_i, t_0)` equals the
sum of `pathAmplitude K t γ` over all paths `γ : Fin (N + 1) → Q` with `γ 0 = q_i` and
`γ N = q_f`. -/
theorem propagator_eq_sum_paths {Q : Type*} [Fintype Q] [DecidableEq Q] {K : Propagator Q}
    (hK : IsQuantumPropagator K) :
    ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (qᵢ q_f : Q),
      K q_f (t (Fin.last N)) qᵢ (t 0) =
        ∑ γ ∈ Finset.univ.filter (fun γ : Fin (N + 1) → Q ↦ γ 0 = qᵢ ∧ γ (Fin.last N) = q_f),
          pathAmplitude K t γ := by
  have ⟨hself, hcomp⟩ := (isQuantumPropagator_iff K).mp hK
  intro N
  induction N with
  | zero =>
    intro t qᵢ q_f
    rw [Fin.last_zero, hself q_f qᵢ (t 0)]
    by_cases h : q_f = qᵢ
    · subst h
      simp only [↓reduceIte]
      have hfilt :
          Finset.univ.filter (fun γ : Fin 1 → Q ↦ γ 0 = q_f ∧ γ 0 = q_f) =
            {fun _ ↦ q_f} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro ⟨h0, _⟩
          funext i
          rw [Fin.eq_zero i, h0]
        · rintro rfl
          exact ⟨rfl, rfl⟩
      rw [hfilt, Finset.sum_singleton, pathAmplitude_zero]
    · simp only [h, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      exact absurd (hγ.2.symm.trans hγ.1) h
  | succ N ih =>
    intro t qᵢ q_f
    rw [hcomp q_f qᵢ (t (Fin.last (N + 1))) (t (Fin.last N).castSucc) (t 0)]
    have hih :
        ∀ qₘ : Q,
          K q_f (t (Fin.last (N + 1))) qₘ (t (Fin.last N).castSucc) *
            K qₘ (t (Fin.last N).castSucc) qᵢ (t 0) =
          ∑ γ ∈ Finset.univ.filter (fun γ : Fin (N + 1) → Q ↦ γ 0 = qᵢ ∧ γ (Fin.last N) = qₘ),
            K q_f (t (Fin.last (N + 1))) qₘ (t (Fin.last N).castSucc) *
              pathAmplitude K (fun j ↦ t j.castSucc) γ := by
      intro qₘ
      have h0 : (0 : Fin (N + 2)) = (0 : Fin (N + 1)).castSucc := rfl
      rw [h0, ih (fun j ↦ t j.castSucc) qᵢ qₘ, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun qₘ _ ↦ hih qₘ), Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 q_f) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
      refine ⟨?_, ?_⟩
      · simpa [Fin.snoc_castSucc] using hx.1
      · simp
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx₁ hx₂
      have hpath : x₁.2 = x₂.2 := by
        funext j
        have := congrFun heq j.castSucc
        simpa [Fin.snoc_castSucc] using this
      have hmid : x₁.1 = x₂.1 := by
        rw [← hx₁.2, ← hx₂.2, hpath]
      exact Sigma.ext hmid (heq_of_eq hpath)
    · intro γ hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      refine ⟨⟨γ (Fin.last N).castSucc, fun j ↦ γ j.castSucc⟩, ?_, ?_⟩
      · simp [hγ.1]
      · funext j
        refine Fin.lastCases ?_ ?_ j
        · simp [hγ.2]
        · intro i
          simp [Fin.snoc_castSucc]
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hx
      rw [pathAmplitude_eq_prod, pathAmplitude_eq_prod, Fin.prod_univ_castSucc, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hcast : j.castSucc.succ = j.succ.castSucc := rfl
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
      · have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
        rw [hlast, Fin.snoc_last, Fin.snoc_castSucc, hx.2]

/-- **Proposition 3.1 (`comput-dynamics.tex:443-447`)**:
Any unitary quantum system evaluates its own propagator `K` simultaneously along all possible
discrete paths across every time partition `t : Fin (N + 1) → ℝ`. -/
theorem proposition_3_1 {Q : Type*} [Fintype Q] [DecidableEq Q] (S : QuantumEvolution Q)
    {N : ℕ} (t : Fin (N + 1) → ℝ) (qᵢ q_f : Q) :
    S.propagator q_f (t (Fin.last N)) qᵢ (t 0) =
      ∑ γ ∈ Finset.univ.filter (fun γ : Fin (N + 1) → Q ↦ γ 0 = qᵢ ∧ γ (Fin.last N) = q_f),
        pathAmplitude S.propagator t γ :=
  propagator_eq_sum_paths S.isQuantumPropagator N t qᵢ q_f

/-- Non-degenerate qubit witness for Proposition 3.1: the Pauli-X rotation
`U(t₂, t₁) = cos(t₂ - t₁) I - i sin(t₂ - t₁) σ_x` on `Fin 2` is a `QuantumEvolution` with
strictly non-diagonal transition amplitude `K(1, π/2; 0, 0) = -i ≠ 0`. -/
theorem quantumEvolution_nonvacuity :
    ∃ S : QuantumEvolution (Fin 2),
      S.propagator 1 (Real.pi / 2) 0 0 = -Complex.I ∧
      S.propagator 1 (Real.pi / 2) 0 0 ≠ 0 := by
  let M : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ ↦
    Matrix.of fun i j ↦
      if i = j then Complex.ofReal (Real.cos θ) else -Complex.I * Complex.ofReal (Real.sin θ)
  have hM_unitary : ∀ θ : ℝ, M θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    intro θ
    rw [Matrix.mem_unitaryGroup_iff']
    have hcs : Complex.ofReal (Real.cos θ) ^ 2 + Complex.ofReal (Real.sin θ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · ring_nf; rw [Complex.I_sq]; linear_combination hcs
    · ring
    · ring
    · ring_nf; rw [Complex.I_sq]; linear_combination hcs
  let S : QuantumEvolution (Fin 2) :=
    { U := fun t₂ t₁ ↦ ⟨M (t₂ - t₁), hM_unitary (t₂ - t₁)⟩
      unitary_self := fun t ↦ by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [M]
      unitary_comp := fun t₃ t₂ t₁ ↦ by
        have hc : Complex.ofReal (Real.cos (t₃ - t₁)) =
            Complex.ofReal (Real.cos (t₃ - t₂)) * Complex.ofReal (Real.cos (t₂ - t₁)) -
              Complex.ofReal (Real.sin (t₃ - t₂)) * Complex.ofReal (Real.sin (t₂ - t₁)) := by
          have := Real.cos_add (t₃ - t₂) (t₂ - t₁)
          rw [show t₃ - t₂ + (t₂ - t₁) = t₃ - t₁ by ring] at this
          exact_mod_cast this
        have hs : Complex.ofReal (Real.sin (t₃ - t₁)) =
            Complex.ofReal (Real.sin (t₃ - t₂)) * Complex.ofReal (Real.cos (t₂ - t₁)) +
              Complex.ofReal (Real.cos (t₃ - t₂)) * Complex.ofReal (Real.sin (t₂ - t₁)) := by
          have := Real.sin_add (t₃ - t₂) (t₂ - t₁)
          rw [show t₃ - t₂ + (t₂ - t₁) = t₃ - t₁ by ring] at this
          exact_mod_cast this
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [Submonoid.mk_mul_mk, M, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
            Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
        · rw [hc]; ring_nf; rw [Complex.I_sq]; ring
        · rw [hs]; ring
        · rw [hs]; ring
        · rw [hc]; ring_nf; rw [Complex.I_sq]; ring }
  refine ⟨S, ?_, ?_⟩
  · simp [S, QuantumEvolution.propagator_apply, M]
  · simp [S, QuantumEvolution.propagator_apply, M, Complex.I_ne_zero]

/-! ### Token propagator and analytic path computation formula (`comput-dynamics.tex:450-457`) -/

/-- The propagator on `ℕ` induced by a real token `q`: `K(k₂, t₂; k₁, t₁) = q_{k₂ - k₁}(t₂ - t₁)`
for `k₁ ≤ k₂` and `0` otherwise (`comput-dynamics.tex:450-457`). -/
def tokenPropagator (q : Polynomial.Sequence ℝ) : Propagator ℕ :=
  fun k₂ t₂ k₁ t₁ ↦ if k₁ ≤ k₂ then Complex.ofReal ((q (k₂ - k₁)).eval (t₂ - t₁)) else 0

/-- The token propagator satisfies the Chapman–Kolmogorov / path-composition law on `ℕ`. -/
theorem tokenPropagator_comp {q : Polynomial.Sequence ℝ} (hq : IsToken q) (k₂ k₁ : ℕ)
    (t₂ tₘ t₁ : ℝ) :
    tokenPropagator q k₂ t₂ k₁ t₁ =
      ∑ kₘ ∈ Finset.Icc k₁ k₂,
        tokenPropagator q k₂ t₂ kₘ tₘ * tokenPropagator q kₘ tₘ k₁ t₁ := by
  by_cases hle : k₁ ≤ k₂
  · simp only [tokenPropagator, hle, ↓reduceIte]
    have hsplit : t₂ - t₁ = (t₂ - tₘ) + (tₘ - t₁) := by ring
    rw [hsplit, hq.eval_add (k₂ - k₁) (t₂ - tₘ) (tₘ - t₁)]
    push_cast
    refine Finset.sum_bij (fun j _ ↦ k₁ + j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjle : j ≤ k₂ - k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by omega⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro kₘ hkₘ
      rcases Finset.mem_Icc.mp hkₘ with ⟨h1, h2⟩
      refine ⟨kₘ - k₁, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjle : j ≤ k₂ - k₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : k₁ ≤ k₁ + j := Nat.le_add_right _ _
      have h2 : k₁ + j ≤ k₂ := by omega
      simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [show k₂ - (k₁ + j) = k₂ - k₁ - j by omega, mul_comm]
  · simp only [tokenPropagator, hle, ↓reduceIte]
    rw [Finset.Icc_eq_empty hle, Finset.sum_empty]

/-- The complex Hamiltonian `h(p) = ∑_{k=0}^∞ q_k'(0) e^{i p k}` associated to a real token `q`
(`comput-dynamics.tex:455-456`). -/
noncomputable def tokenHamiltonian (q : Polynomial.Sequence ℝ) (p : ℝ) : ℂ :=
  ∑' k : ℕ, Complex.ofReal ((Polynomial.derivative (q k)).eval 0) *
    Complex.exp (Complex.I * (p : ℂ) * (k : ℂ))

private theorem norm_exp_I_mul_real (p : ℝ) (k : ℕ) :
    ‖Complex.exp (Complex.I * (p : ℂ) * (k : ℂ))‖ = 1 := by
  rw [show Complex.I * (p : ℂ) * (k : ℂ) = ((p * (k : ℝ) : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (p * (k : ℝ))

private theorem coeff_pow_eq_zero_of_lt_real {h : PowerSeries ℝ}
    (hc0 : PowerSeries.constantCoeff h = 0) {m n : ℕ} (hmn : n < m) :
    PowerSeries.coeff n (h ^ m) = 0 := by
  induction m generalizing n with
  | zero => omega
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    rw [Finset.mem_antidiagonal] at hij
    by_cases h1 : ij.1 < m
    · rw [ih h1, zero_mul]
    · have h2 : ij.2 = 0 := by omega
      rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hc0, mul_zero]

private def antidiagSigmaEquiv :
    (Σ n : ℕ, ↥(Finset.antidiagonal n)) ≃ ℕ × ℕ where
  toFun x := x.2.val
  invFun z := ⟨z.1 + z.2, ⟨z, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨z, hz⟩⟩
    have hn : z.1 + z.2 = n := Finset.mem_antidiagonal.mp hz
    subst hn
    rfl
  right_inv _ := rfl

private theorem summable_abs_pow_coeff {c : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ |c k|)) :
    ∀ m : ℕ,
      Summable (fun n : ℕ ↦ PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m)) ∧
      (∑' n : ℕ, PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m)) =
        (∑' k : ℕ, |c k|) ^ m := by
  set h : PowerSeries ℝ := PowerSeries.mk (fun k ↦ |c k|)
  intro m
  induction m with
  | zero =>
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
    · rw [tsum_eq_single 0]
      · simp [PowerSeries.coeff_one]
      · intro n hn
        simp [PowerSeries.coeff_one, hn]
  | succ m ih =>
    rcases ih with ⟨hs_m, ht_m⟩
    have hnonneg_m : ∀ n, 0 ≤ PowerSeries.coeff n (h ^ m) := by
      clear hs_m ht_m
      induction m with
      | zero => intro n; by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
      | succ r ihr =>
        intro n
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_nonneg fun ij _ ↦ mul_nonneg (ihr ij.1) (by simp [h, abs_nonneg])
    have hnorm_m : Summable (fun n ↦ ‖PowerSeries.coeff n (h ^ m)‖) := by
      simpa only [Real.norm_of_nonneg (hnonneg_m _)] using hs_m
    have hnorm_c : Summable (fun k ↦ ‖|c k|‖) := by
      simpa only [Real.norm_of_nonneg (abs_nonneg _)] using hsum
    have hprod := tsum_mul_tsum_of_summable_norm hnorm_m hnorm_c
    have hpair_sum : Summable (fun z : ℕ × ℕ ↦ PowerSeries.coeff z.1 (h ^ m) * |c z.2|) :=
      Summable.of_norm (by
        have := hnorm_m.mul_of_nonneg hnorm_c (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
        simpa [norm_mul] using this)
    have hsigma : Summable (fun x : Σ n : ℕ, ↥(Finset.antidiagonal n) ↦
        PowerSeries.coeff x.2.val.1 (h ^ m) * |c x.2.val.2|) :=
      (antidiagSigmaEquiv.summable_iff).mpr hpair_sum
    have hfiber_hasSum : ∀ n : ℕ,
        HasSum (fun y : ↥(Finset.antidiagonal n) ↦ PowerSeries.coeff y.val.1 (h ^ m) * |c y.val.2|)
          (PowerSeries.coeff n (h ^ (m + 1))) := by
      intro n
      have hfin := hasSum_fintype
        (fun y : ↥(Finset.antidiagonal n) ↦ PowerSeries.coeff y.val.1 (h ^ m) * |c y.val.2|)
      convert hfin using 1
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.sum_coe_sort (Finset.antidiagonal n)
          (fun p ↦ PowerSeries.coeff p.1 (h ^ m) * |c p.2|)]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      simp [h]
    have hHasSum :
        HasSum (fun n : ℕ ↦ PowerSeries.coeff n (h ^ (m + 1)))
          (∑' z : ℕ × ℕ, PowerSeries.coeff z.1 (h ^ m) * |c z.2|) := by
      have h1 : HasSum (fun x : Σ n : ℕ, ↥(Finset.antidiagonal n) ↦
          PowerSeries.coeff x.2.val.1 (h ^ m) * |c x.2.val.2|)
          (∑' z : ℕ × ℕ, PowerSeries.coeff z.1 (h ^ m) * |c z.2|) := by
        rw [← antidiagSigmaEquiv.tsum_eq]
        exact hsigma.hasSum
      exact h1.sigma hfiber_hasSum
    refine ⟨hHasSum.summable, ?_⟩
    rw [hHasSum.tsum_eq, ← hprod, ht_m, pow_succ]

private theorem norm_coeff_pow_le_abs {c : ℕ → ℝ} (m n : ℕ) :
    |PowerSeries.coeff n ((PowerSeries.mk c) ^ m)| ≤
      PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) := by
  induction m generalizing n with
  | zero =>
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  | succ m ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun ij _ ↦ ?_
    rw [abs_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    exact mul_le_mul (ih ij.1) (le_refl _) (abs_nonneg _) (le_trans (abs_nonneg _) (ih ij.1))

private theorem hasSum_pow_tokenHamiltonian {c : ℕ → ℝ} (hsum : Summable (fun k : ℕ ↦ |c k|))
    (p : ℝ) :
    ∀ m : ℕ,
      HasSum
        (fun n : ℕ ↦
          Complex.ofReal (PowerSeries.coeff n ((PowerSeries.mk c) ^ m)) *
            Complex.exp (Complex.I * (p : ℂ) * (n : ℂ)))
        ((∑' k : ℕ, Complex.ofReal (c k) * Complex.exp (Complex.I * (p : ℂ) * (k : ℂ))) ^ m) := by
  intro m
  induction m with
  | zero =>
    have h0 :
        (fun n : ℕ ↦ Complex.ofReal (PowerSeries.coeff n (1 : PowerSeries ℝ)) *
          Complex.exp (Complex.I * (p : ℂ) * (n : ℂ))) =
        fun n ↦ if n = 0 then (1 : ℂ) else 0 := by
      funext n
      by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
    rw [pow_zero, pow_zero, h0]
    exact hasSum_ite_eq 0 (1 : ℂ)
  | succ m ih =>
    have hnorm_c : Summable (fun k : ℕ ↦
        ‖Complex.ofReal (c k) * Complex.exp (Complex.I * (p : ℂ) * (k : ℂ))‖) := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real, mul_one]
        using hsum
    have hnorm_m : Summable (fun n : ℕ ↦
        ‖Complex.ofReal (PowerSeries.coeff n ((PowerSeries.mk c) ^ m)) *
          Complex.exp (Complex.I * (p : ℂ) * (n : ℂ))‖) := by
      have hbd : ∀ n,
          ‖Complex.ofReal (PowerSeries.coeff n ((PowerSeries.mk c) ^ m)) *
            Complex.exp (Complex.I * (p : ℂ) * (n : ℂ))‖ ≤
          PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) := by
        intro n
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real, mul_one]
        exact norm_coeff_pow_le_abs m n
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (summable_abs_pow_coeff hsum m).1
    have hrhs :
        (∑' k : ℕ, Complex.ofReal (c k) * Complex.exp (Complex.I * (p : ℂ) * (k : ℂ))) ^ (m + 1) =
          ∑' z : ℕ × ℕ,
            (Complex.ofReal (PowerSeries.coeff z.1 ((PowerSeries.mk c) ^ m)) *
              Complex.exp (Complex.I * (p : ℂ) * (z.1 : ℂ))) *
            (Complex.ofReal (c z.2) * Complex.exp (Complex.I * (p : ℂ) * (z.2 : ℂ))) := by
      rw [pow_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm hnorm_m hnorm_c]
    rw [hrhs]
    have hpair : Summable (fun z : ℕ × ℕ ↦
        (Complex.ofReal (PowerSeries.coeff z.1 ((PowerSeries.mk c) ^ m)) *
          Complex.exp (Complex.I * (p : ℂ) * (z.1 : ℂ))) *
        (Complex.ofReal (c z.2) * Complex.exp (Complex.I * (p : ℂ) * (z.2 : ℂ)))) :=
      Summable.of_norm (by
        simpa [norm_mul] using
          (hnorm_m.mul_of_nonneg hnorm_c (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)))
    have hsigma : Summable (fun x : Σ n : ℕ, ↥(Finset.antidiagonal n) ↦
        (Complex.ofReal (PowerSeries.coeff x.2.val.1 ((PowerSeries.mk c) ^ m)) *
          Complex.exp (Complex.I * (p : ℂ) * (x.2.val.1 : ℂ))) *
        (Complex.ofReal (c x.2.val.2) * Complex.exp (Complex.I * (p : ℂ) * (x.2.val.2 : ℂ)))) :=
      (antidiagSigmaEquiv.summable_iff).mpr hpair
    have hfiber : ∀ n : ℕ,
        HasSum
          (fun y : ↥(Finset.antidiagonal n) ↦
            (Complex.ofReal (PowerSeries.coeff y.val.1 ((PowerSeries.mk c) ^ m)) *
              Complex.exp (Complex.I * (p : ℂ) * (y.val.1 : ℂ))) *
            (Complex.ofReal (c y.val.2) * Complex.exp (Complex.I * (p : ℂ) * (y.val.2 : ℂ))))
          (Complex.ofReal (PowerSeries.coeff n ((PowerSeries.mk c) ^ (m + 1))) *
            Complex.exp (Complex.I * (p : ℂ) * (n : ℂ))) := by
      intro n
      have hfin := hasSum_fintype
        (fun y : ↥(Finset.antidiagonal n) ↦
          (Complex.ofReal (PowerSeries.coeff y.val.1 ((PowerSeries.mk c) ^ m)) *
            Complex.exp (Complex.I * (p : ℂ) * (y.val.1 : ℂ))) *
          (Complex.ofReal (c y.val.2) * Complex.exp (Complex.I * (p : ℂ) * (y.val.2 : ℂ))))
      convert hfin using 1
      rw [pow_succ, PowerSeries.coeff_mul,
        Finset.sum_coe_sort (Finset.antidiagonal n)
          (fun ij ↦
            (Complex.ofReal (PowerSeries.coeff ij.1 ((PowerSeries.mk c) ^ m)) *
              Complex.exp (Complex.I * (p : ℂ) * (ij.1 : ℂ))) *
            (Complex.ofReal (c ij.2) * Complex.exp (Complex.I * (p : ℂ) * (ij.2 : ℂ))))]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hsum_ij : (ij.1 : ℂ) + (ij.2 : ℂ) = (n : ℂ) := by
        exact_mod_cast Finset.mem_antidiagonal.mp hij
      have hexp : Complex.exp (Complex.I * (p : ℂ) * (ij.1 : ℂ)) *
          Complex.exp (Complex.I * (p : ℂ) * (ij.2 : ℂ)) =
          Complex.exp (Complex.I * (p : ℂ) * (n : ℂ)) := by
        rw [← Complex.exp_add, ← mul_add, hsum_ij]
      rw [PowerSeries.coeff_mk, ← hexp]
      ring
    have h1 : HasSum
        (fun x : Σ n : ℕ, ↥(Finset.antidiagonal n) ↦
          (Complex.ofReal (PowerSeries.coeff x.2.val.1 ((PowerSeries.mk c) ^ m)) *
            Complex.exp (Complex.I * (p : ℂ) * (x.2.val.1 : ℂ))) *
          (Complex.ofReal (c x.2.val.2) * Complex.exp (Complex.I * (p : ℂ) * (x.2.val.2 : ℂ))))
        (∑' z : ℕ × ℕ,
          (Complex.ofReal (PowerSeries.coeff z.1 ((PowerSeries.mk c) ^ m)) *
            Complex.exp (Complex.I * (p : ℂ) * (z.1 : ℂ))) *
          (Complex.ofReal (c z.2) * Complex.exp (Complex.I * (p : ℂ) * (z.2 : ℂ)))) := by
      rw [← antidiagSigmaEquiv.tsum_eq]
      exact hsigma.hasSum
    exact h1.sigma hfiber

/-- **Analytic Fourier generating function of a token (`comput-dynamics.tex:450-457`)**:
if `∑_k |q_k'(0)| < ∞`, then for every `x, p : ℝ`, the series `∑_n q_n(x) e^{i p n}` converges
absolutely to `exp(x · h(p))` where `h(p) = ∑_k q_k'(0) e^{i p k}`. -/
theorem hasSum_token_fourier {q : Polynomial.Sequence ℝ} (hq : IsToken q)
    (hsum : Summable (fun k : ℕ ↦ |(Polynomial.derivative (q k)).eval 0|)) (x p : ℝ) :
    HasSum
      (fun n : ℕ ↦ Complex.ofReal ((q n).eval x) * Complex.exp (Complex.I * (p : ℂ) * (n : ℂ)))
      (Complex.exp ((x : ℂ) * tokenHamiltonian q p)) ∧
    Summable (fun n : ℕ ↦ |(q n).eval x|) := by
  set c : ℕ → ℝ := fun k ↦ (Polynomial.derivative (q k)).eval 0
  have hc0 : c 0 = 0 := by
    simp [c, isToken_zero_eq_one hq]
  have hconst : PowerSeries.constantCoeff (PowerSeries.mk c) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hc0]
  have hconst_abs : PowerSeries.constantCoeff (PowerSeries.mk (fun k ↦ |c k|)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, hc0, abs_zero]
  have hq_abs_sum : Summable (fun n : ℕ ↦ |(q n).eval x|) := by
    have hbd_n : ∀ n : ℕ,
        |(q n).eval x| ≤
          ∑' m : ℕ, (|x| ^ m / (m.factorial : ℝ)) *
            PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) := by
      intro n
      rw [isToken_eq_expTokenSequence hq n, eval_expTokenPoly]
      have hfin_eq :
          ∑ m ∈ Finset.range (n + 1),
              (|x| ^ m / (m.factorial : ℝ)) *
                PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) =
            ∑' m : ℕ,
              (|x| ^ m / (m.factorial : ℝ)) *
                PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) := by
        symm
        apply tsum_eq_sum
        intro m hm
        have hlt : n < m := by have := Finset.mem_range.not.mp hm; omega
        rw [coeff_pow_eq_zero_of_lt_real hconst_abs hlt, mul_zero]
      rw [← hfin_eq]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, div_eq_inv_mul]
      have := norm_coeff_pow_le_abs (c := c) m n
      have hmul : (m.factorial : ℝ)⁻¹ * |PowerSeries.coeff n ((PowerSeries.mk c) ^ m)| * |x| ^ m ≤
          (m.factorial : ℝ)⁻¹ *
            PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) * |x| ^ m := by
        gcongr
      linarith
    have hM_sum : ∀ m : ℕ,
        (∑' n : ℕ, ENNReal.ofReal
          ((|x| ^ m / (m.factorial : ℝ)) *
            PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m))) =
        ENNReal.ofReal ((|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m) := by
      intro m
      rcases summable_abs_pow_coeff hsum m with ⟨hsm, htm⟩
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by positivity)
        (le_trans (abs_nonneg _) (norm_coeff_pow_le_abs m n))) (hsm.mul_left _),
        tsum_mul_left, htm]
    have htotal : (∑' n : ℕ, ENNReal.ofReal |(q n).eval x|) ≠ ⊤ := by
      have hle1 :
          (∑' n : ℕ, ENNReal.ofReal |(q n).eval x|) ≤
          ∑' n : ℕ, ∑' m : ℕ, ENNReal.ofReal
            ((|x| ^ m / (m.factorial : ℝ)) *
              PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m)) := by
        refine tsum_le_tsum fun n ↦ ?_
        have hfin_nn : ∀ m, 0 ≤ (|x| ^ m / (m.factorial : ℝ)) *
            PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) := fun m ↦
          mul_nonneg (by positivity) (le_trans (abs_nonneg _) (norm_coeff_pow_le_abs m n))
        have hsm_n : Summable (fun m ↦ (|x| ^ m / (m.factorial : ℝ)) *
            PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m)) := by
          refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun m hm ↦ ?_
          have hlt : n < m := by have := Finset.mem_range.not.mp hm; omega
          rw [coeff_pow_eq_zero_of_lt_real hconst_abs hlt, mul_zero]
        rw [← ENNReal.ofReal_tsum_of_nonneg hfin_nn hsm_n]
        exact ENNReal.ofReal_le_ofReal (hbd_n n)
      rw [tsum_comm] at hle1
      simp only [hM_sum] at hle1
      have hexp_sum : Summable (fun m : ℕ ↦
          (|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m) := by
        have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (|x| * ∑' k : ℕ, |c k|)).summable
        have heq : (fun m : ℕ ↦ (|x| * ∑' k : ℕ, |c k|) ^ m / (m.factorial : ℝ)) =
            (fun m : ℕ ↦ (|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m) := by
          funext m; rw [mul_pow]; ring
        rwa [heq] at h
      have hne_top :
          (∑' m : ℕ, ENNReal.ofReal ((|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m)) ≠
            ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hexp_sum]
        exact ENNReal.ofReal_ne_top
      exact ne_of_lt (lt_of_le_of_lt hle1 (lt_top_iff_ne_top.mpr hne_top))
    exact ENNReal.summable_toReal htotal |> fun hs ↦ by
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using hs
  refine ⟨?_, hq_abs_sum⟩
  let F : ℕ × ℕ → ℂ := fun mn ↦
    ((mn.1.factorial : ℂ)⁻¹ * (x : ℂ) ^ mn.1) *
      (Complex.ofReal (PowerSeries.coeff mn.2 ((PowerSeries.mk c) ^ mn.1)) *
        Complex.exp (Complex.I * (p : ℂ) * (mn.2 : ℂ)))
  have hF_sum : Summable F := by
    refine Summable.of_norm ?_
    have hbdF : ∀ mn : ℕ × ℕ,
        ‖F mn‖ ≤ (|x| ^ mn.1 / (mn.1.factorial : ℝ)) *
          PowerSeries.coeff mn.2 ((PowerSeries.mk (fun k ↦ |c k|)) ^ mn.1) := by
      intro ⟨m, n⟩
      simp only [F, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, norm_exp_I_mul_real, mul_one, div_eq_inv_mul]
      have := norm_coeff_pow_le_abs (c := c) m n
      have h1 : (m.factorial : ℝ)⁻¹ * |x| ^ m * |PowerSeries.coeff n ((PowerSeries.mk c) ^ m)| ≤
          (m.factorial : ℝ)⁻¹ * |x| ^ m *
            PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m) := by
        gcongr
      linarith
    have hpair_nn : Summable (fun mn : ℕ × ℕ ↦
        (|x| ^ mn.1 / (mn.1.factorial : ℝ)) *
          PowerSeries.coeff mn.2 ((PowerSeries.mk (fun k ↦ |c k|)) ^ mn.1)) := by
      let g : ℕ → ℕ → ENNReal := fun m n ↦
        ENNReal.ofReal ((|x| ^ m / (m.factorial : ℝ)) *
          PowerSeries.coeff n ((PowerSeries.mk (fun k ↦ |c k|)) ^ m))
      have hne_top : (∑' mn : ℕ × ℕ, g mn.1 mn.2) ≠ ⊤ := by
        rw [tsum_prod]
        have hM_sum : ∀ m : ℕ,
            (∑' n : ℕ, g m n) =
            ENNReal.ofReal ((|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m) := by
          intro m
          rcases summable_abs_pow_coeff hsum m with ⟨hsm, htm⟩
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (by positivity)
            (le_trans (abs_nonneg _) (norm_coeff_pow_le_abs m n))) (hsm.mul_left _),
            tsum_mul_left, htm]
        simp only [hM_sum]
        have hexp_sum : Summable (fun m : ℕ ↦
            (|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m) := by
          have h := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (|x| * ∑' k : ℕ, |c k|)).summable
          have heq : (fun m : ℕ ↦ (|x| * ∑' k : ℕ, |c k|) ^ m / (m.factorial : ℝ)) =
              (fun m : ℕ ↦ (|x| ^ m / (m.factorial : ℝ)) * (∑' k : ℕ, |c k|) ^ m) := by
            funext m; rw [mul_pow]; ring
          rwa [heq] at h
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hexp_sum]
        exact ENNReal.ofReal_ne_top
      have h := ENNReal.summable_toReal hne_top
      have hnn : ∀ mn : ℕ × ℕ, 0 ≤ (|x| ^ mn.1 / (mn.1.factorial : ℝ)) *
          PowerSeries.coeff mn.2 ((PowerSeries.mk (fun k ↦ |c k|)) ^ mn.1) := fun mn ↦
        mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg x) mn.1) (Nat.cast_nonneg _))
          (le_trans (abs_nonneg _) (norm_coeff_pow_le_abs mn.1 mn.2))
      simpa only [g, ENNReal.toReal_ofReal (hnn _)] using h
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbdF hpair_nn
  have hcol : ∀ n : ℕ,
      (∑' m : ℕ, F (m, n)) =
        Complex.ofReal ((q n).eval x) * Complex.exp (Complex.I * (p : ℂ) * (n : ℂ)) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [isToken_eq_expTokenSequence hq n, eval_expTokenPoly]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [F]
      ring
    · intro m hm
      have hlt : n < m := by have := Finset.mem_range.not.mp hm; omega
      simp [F, coeff_pow_eq_zero_of_lt_real hconst hlt]
  have hrow : ∀ m : ℕ,
      (∑' n : ℕ, F (m, n)) = ((x : ℂ) * tokenHamiltonian q p) ^ m / (m.factorial : ℂ) := by
    intro m
    simp only [F, tsum_mul_left]
    rw [(hasSum_pow_tokenHamiltonian hsum p m).tsum_eq]
    change ((m.factorial : ℂ)⁻¹ * (x : ℂ) ^ m) * (tokenHamiltonian q p) ^ m = _
    rw [mul_pow, div_eq_inv_mul]
    ring
  have hrow_sum : ∀ m : ℕ, Summable (fun n : ℕ ↦ F (m, n)) := fun m ↦
    hF_sum.comp_injective (Prod.mk_right_injective m)
  have hcol_sum : ∀ n : ℕ, Summable (fun m : ℕ ↦ F (m, n)) := fun n ↦
    hF_sum.comp_injective (Prod.mk_left_injective n)
  have hsum_eq :
      (∑' n : ℕ, Complex.ofReal ((q n).eval x) * Complex.exp (Complex.I * (p : ℂ) * (n : ℂ))) =
        Complex.exp ((x : ℂ) * tokenHamiltonian q p) := by
    simp only [← hcol]
    rw [Summable.tsum_comm' hF_sum hrow_sum hcol_sum]
    simp only [hrow]
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp ((x : ℂ) * tokenHamiltonian q p)).tsum_eq
  rw [← hsum_eq]
  refine (Summable.of_norm ?_).hasSum
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real, mul_one]
    using hq_abs_sum

private theorem fourier_orthogonality (m : ℕ) (n : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ p in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (p : ℂ) * ((m : ℤ) - n : ℤ)) =
      if (m : ℤ) = n then 1 else 0 := by
  by_cases h : (m : ℤ) = n
  · simp only [h, ↓reduceIte, sub_self, Int.cast_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi]
  · simp only [h, ↓reduceIte]
    have hc : (Complex.I * (((m : ℤ) - n : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr h))
    have hrew : (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - n : ℤ) : ℂ))) =
        fun p : ℝ ↦ Complex.exp ((Complex.I * (((m : ℤ) - n : ℤ) : ℂ)) * (p : ℂ)) := by
      funext p; congr 1; ring
    rw [hrew, integral_exp_mul_complex hc]
    have h2pi :
        Complex.exp (Complex.I * (((m : ℤ) - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (((m : ℤ) - n : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (((m : ℤ) - n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - n)
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, h2pi, sub_self, zero_div, mul_zero]

/-- **Single-slice Fourier / phase-space computation formula (`comput-dynamics.tex:450-457`)**:
for any real token `q` with absolutely summable `q_k'(0)`, any integer shift `d : ℤ`, and any
`x : ℝ`,
`(1 / 2π) ∫_0^{2π} exp(-i p d + x h(p)) dp` equals `q_d(x)` for `d ≥ 0` and `0` for `d < 0`. -/
theorem token_phase_space_integral {q : Polynomial.Sequence ℝ} (hq : IsToken q)
    (hsum : Summable (fun k : ℕ ↦ |(Polynomial.derivative (q k)).eval 0|)) (d : ℤ) (x : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ p in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (p : ℂ) * (d : ℂ) + (x : ℂ) * tokenHamiltonian q p) =
      if 0 ≤ d then Complex.ofReal ((q d.toNat).eval x) else 0 := by
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hmeas : ∀ m : ℕ,
      IntegrableOn
        (fun p : ℝ ↦ Complex.ofReal ((q m).eval x) *
          Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ)))
        (Set.Ioc 0 (2 * Real.pi)) volume := by
    intro m
    refine Continuous.integrableOn_Ioc ?_
    fun_prop
  have hnorm_sum : Summable fun m : ℕ ↦
      ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖Complex.ofReal ((q m).eval x) *
          Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ))‖ := by
    have hconst : ∀ m : ℕ,
        (∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ‖Complex.ofReal ((q m).eval x) *
            Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ))‖) =
        (2 * Real.pi) * |(q m).eval x| := by
      intro m
      have hpt : ∀ p : ℝ,
          ‖Complex.ofReal ((q m).eval x) *
            Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ))‖ =
          |(q m).eval x| := by
        intro p
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ) =
            ((p * (((m : ℤ) - d : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      simp only [hpt, MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h2pi_nonneg, smul_eq_mul]
    simp only [hconst]
    exact (hasSum_token_fourier hq hsum x 0).2.mul_left (2 * Real.pi)
  have hfun_eq :
      (fun p : ℝ ↦ Complex.exp (-Complex.I * (p : ℂ) * (d : ℂ) + (x : ℂ) * tokenHamiltonian q p)) =
      (fun p : ℝ ↦ ∑' m : ℕ, Complex.ofReal ((q m).eval x) *
        Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ))) := by
    funext p
    rw [Complex.exp_add, ← (hasSum_token_fourier hq hsum x p).1.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfun_eq, intervalIntegral.integral_of_le h2pi_nonneg]
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hmeas hnorm_sum]
  rw [← tsum_mul_left]
  have hterm : ∀ m : ℕ,
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p in Set.Ioc (0 : ℝ) (2 * Real.pi),
          Complex.ofReal ((q m).eval x) *
            Complex.exp (Complex.I * (p : ℂ) * (((m : ℤ) - d : ℤ) : ℂ)) =
      if (m : ℤ) = d then Complex.ofReal ((q m).eval x) else 0 := by
    intro m
    rw [← intervalIntegral.integral_of_le h2pi_nonneg, intervalIntegral.integral_const_mul,
      mul_left_comm, fourier_orthogonality m d]
    split_ifs <;> simp
  simp only [hterm]
  by_cases hd : 0 ≤ d
  · simp only [hd, ↓reduceIte]
    rw [tsum_eq_single d.toNat]
    · simp [Int.toNat_of_nonneg hd]
    · intro m hm
      have hne : (m : ℤ) ≠ d := by
        intro heq
        apply hm
        omega
      simp [hne]
  · simp only [hd, ↓reduceIte]
    have hzero : (fun m : ℕ ↦ if (m : ℤ) = d then Complex.ofReal ((q m).eval x) else 0) =
        fun _ ↦ 0 := by
      funext m
      have hne : (m : ℤ) ≠ d := by omega
      simp [hne]
    rw [hzero, tsum_zero]

/-- **Theorem (Path computation formula for tokens, single-slice form,
`comput-dynamics.tex:450-457`)**:
`q_n(x) = (1 / 2π) ∫_0^{2π} exp(-i p n + x h(p)) dp`. -/
theorem token_eq_fourier_integral {q : Polynomial.Sequence ℝ} (hq : IsToken q)
    (hsum : Summable (fun k : ℕ ↦ |(Polynomial.derivative (q k)).eval 0|)) (n : ℕ) (x : ℝ) :
    Complex.ofReal ((q n).eval x) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ p in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (p : ℂ) * (n : ℂ) + (x : ℂ) * tokenHamiltonian q p) := by
  have h := token_phase_space_integral hq hsum (n : ℤ) x
  simpa using h.symm

/-- **Theorem (Discrete phase-space path integral formula for tokens,
`comput-dynamics.tex:450-457`)**:
for any `N ≥ 1` and any time partition `t : Fin (N + 1) → ℝ` with `t 0 = 0` and
`t (Fin.last N) = x`, summing over ALL discrete paths `k : Fin (N + 1) → Fin (n + 1)` with
`k 0 = 0` and `k N = n` of the product of single-step phase-space momentum integrals
`(1 / 2π) ∫_0^{2π} exp(-i p (k_{j+1} - k_j) + (t_{j+1} - t_j) h(p)) dp` equals `q_n(x)`. -/
theorem token_eq_discrete_path_integral {q : Polynomial.Sequence ℝ} (hq : IsToken q)
    (hsum : Summable (fun k : ℕ ↦ |(Polynomial.derivative (q k)).eval 0|))
    {N : ℕ} (t : Fin (N + 1) → ℝ) (n : ℕ) (x : ℝ)
    (ht0 : t 0 = 0) (htN : t (Fin.last N) = x) :
    Complex.ofReal ((q n).eval x) =
      ∑ k ∈ Finset.univ.filter
          (fun k : Fin (N + 1) → Fin (n + 1) ↦ k 0 = 0 ∧ k (Fin.last N) = ⟨n, Nat.lt_succ_self n⟩),
        ∏ j : Fin N,
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ p in (0 : ℝ)..(2 * Real.pi),
              Complex.exp
                (-Complex.I * (p : ℂ) * (((k j.succ).val : ℤ) - ((k j.castSucc).val : ℤ) : ℤ) +
                  ((t j.succ - t j.castSucc : ℝ) : ℂ) * tokenHamiltonian q p)) := by
  let K : Propagator (Fin (n + 1)) :=
    fun a t₂ b t₁ ↦ tokenPropagator q a.val t₂ b.val t₁
  have hK : IsQuantumPropagator K := by
    rw [isQuantumPropagator_iff]
    constructor
    · intro a b s
      simp only [K, tokenPropagator, sub_self]
      by_cases hab : a = b
      · subst hab; simp [isToken_eval_zero_eq_one hq]
      · by_cases hle : b.val ≤ a.val
        · have hpos : 0 < a.val - b.val := by
            have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
            omega
          simp [hab, hle, isToken_eval_zero_of_pos hq hpos]
        · simp [hab, hle]
    · intro a b t₂ tₘ t₁
      simp only [K]
      rw [tokenPropagator_comp hq a.val b.val t₂ tₘ t₁]
      by_cases hle : b.val ≤ a.val
      · have hsub :
            (∑ kₘ ∈ Finset.Icc b.val a.val,
              tokenPropagator q a.val t₂ kₘ tₘ * tokenPropagator q kₘ tₘ b.val t₁) =
            ∑ c : Fin (n + 1),
              tokenPropagator q a.val t₂ c.val tₘ * tokenPropagator q c.val tₘ b.val t₁ := by
          symm
          refine Finset.sum_bij_ne_zero (fun c _ _ ↦ c.val) ?_ ?_ ?_ ?_
          · intro c _ hne
            have h1 : b.val ≤ c.val := by
              by_contra hlt
              simp [tokenPropagator, hlt] at hne
            have h2 : c.val ≤ a.val := by
              by_contra hlt
              simp [tokenPropagator, hlt] at hne
            exact Finset.mem_Icc.mpr ⟨h1, h2⟩
          · intro c₁ _ _ c₂ _ _ h; exact Fin.ext h
          · intro kₘ hkₘ _
            have hlt : kₘ < n + 1 := Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hkₘ).2 a.isLt
            exact ⟨⟨kₘ, hlt⟩, Finset.mem_univ _, by assumption, rfl⟩
          · intro _ _ _; rfl
        exact hsub
      · simp only [Finset.Icc_eq_empty hle, Finset.sum_empty]
        symm
        apply Finset.sum_eq_zero
        intro c _
        by_cases h1 : b.val ≤ c.val
        · have h2 : ¬ c.val ≤ a.val := by omega
          simp [tokenPropagator, h2]
        · simp [tokenPropagator, h1]
  have hpath := propagator_eq_sum_paths hK N t 0 ⟨n, Nat.lt_succ_self n⟩
  have hlhs : K ⟨n, Nat.lt_succ_self n⟩ (t (Fin.last N)) 0 (t 0) =
      Complex.ofReal ((q n).eval x) := by
    simp [K, tokenPropagator, ht0, htN]
  rw [← hlhs, hpath]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pathAmplitude_eq_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [token_phase_space_integral hq hsum (((k j.succ).val : ℤ) - ((k j.castSucc).val : ℤ))
    (t j.succ - t j.castSucc)]
  simp only [K, tokenPropagator]
  by_cases hle : (k j.castSucc).val ≤ (k j.succ).val
  · have h0 : (0 : ℤ) ≤ ((k j.succ).val : ℤ) - ((k j.castSucc).val : ℤ) := by omega
    have htoNat : (((k j.succ).val : ℤ) - ((k j.castSucc).val : ℤ)).toNat =
        (k j.succ).val - (k j.castSucc).val := by omega
    simp only [hle, h0, ↓reduceIte, htoNat]
  · have h0 : ¬ (0 : ℤ) ≤ ((k j.succ).val : ℤ) - ((k j.castSucc).val : ℤ) := by omega
    simp only [hle, h0, ↓reduceIte]

end Papers.arxiv_0909_1594
