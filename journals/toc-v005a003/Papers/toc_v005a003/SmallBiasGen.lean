module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett, "Unconditional Pseudorandom
   Generators for Low-Degree Polynomials", toc-v005a003, DOI:
   https://doi.org/10.4086/toc.2009.v005a003. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v005a003.Prelims
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Small-Bias Generators over Arbitrary Finite Fields

This module constructs small-bias generators `G : {0, 1}ʳ → Fⁿ` over an arbitrary finite
field `F` with seed length `O(log(|F| n / δ))` using the finite-field powering construction
of Alon, Goldreich, Håstad, and Peralta (1992) combined with modulo rounding from uniform
bit strings. This supplies the explicit small-bias base generator referenced in Section 2
and used in the seed-length bound of Theorem 1.1 of Shachar Lovett,
"Unconditional Pseudorandom Generators for Low-Degree Polynomials"
(Theory of Computing, 2009, `doi:10.4086/toc.2009.v005a003`).

## Main definitions

* `Papers.«toc-v005a003».fieldPoweringGen`: the powering map `(x, y) ↦ (φ(xⁱ y))_{i < n}` from
  `K × K` to `Fⁿ` for a finite extension `K / F` and a surjective `F`-linear functional
  `φ : K →ₗ[F] F`.

## Main results

* `Papers.«toc-v005a003».exists_extension_card_eq_pow`: every finite field `F` admits a finite
  field extension `K / F` of cardinality `|F|ᵗ` for every `t > 0`.
* `Papers.«toc-v005a003».isSmallBiasDist_fieldPoweringGen`: the powering distribution over `K × K`
  has bias at most `(n - 1) / |K|` against every non-trivial linear polynomial over `F`.
* `Papers.«toc-v005a003».exists_smallBiasGen`: for any finite field `F`, `n ≥ 1`, and `0 < δ ≤ 1`,
  there exists a bit-string small-bias generator `G : {0, 1}ʳ → Fⁿ` with error `δ` and
  `2ʳ ≤ 90 * |F|² * n² / δ³`.
-/

public section

namespace Papers.toc_v005a003

open Finset Cslib.Probability.PMF
open scoped BigOperators

section ExtensionField

/-- Every finite field `F` admits a finite field extension `K / F` of cardinality `|F|ᵗ` for
every positive integer `t`. -/
theorem exists_extension_card_eq_pow (F : Type*) [Field F] [Fintype F] {t : ℕ} (ht : 0 < t) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K),
      Fintype.card K = Fintype.card F ^ t := by
  let p : ℕ := ringChar F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hAlgF : Algebra (ZMod p) F := ZMod.algebra F p
  let k : ℕ := Module.finrank (ZMod p) F
  have hk_card : p ^ k = Fintype.card F := FiniteField.pow_finrank_eq_card p F
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk_card
    have hgt : 1 < Fintype.card F := Fintype.one_lt_card
    omega
  have hkt : k * t ≠ 0 := Nat.mul_ne_zero hk_pos.ne' ht.ne'
  let K : Type := GaloisField p (k * t)
  have hK_fin : Finite K :=
    Nat.finite_of_card_ne_zero (by
      rw [GaloisField.card p (k * t) hkt]
      exact pow_ne_zero _ hp_prime.out.ne_zero)
  let hK_fintype : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = Fintype.card F ^ t := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (k * t) hkt, pow_mul, hk_card]
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) K := by
    change k ∣ Module.finrank (ZMod p) (GaloisField p (k * t))
    rw [GaloisField.finrank p hkt]
    exact dvd_mul_right k t
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := K) hdvd
  let hAlgFK : Algebra F K := φ.toRingHom.toAlgebra
  exact ⟨K, inferInstance, hK_fintype, hAlgFK, hK_card⟩

/-- Every finite field extension `K / F` admits a surjective `F`-linear functional `K →ₗ[F] F`. -/
theorem exists_surjective_linearMap_of_algebra (F K : Type*) [Field F] [Field K] [Algebra F K] :
    ∃ φ : K →ₗ[F] F, Function.Surjective φ := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex F K) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : b.repr (1 : K) = 0 := Finsupp.ext fun i ↦ hempty.elim i
    exact one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i₀⟩ := hne
  refine ⟨b.coord i₀, fun c ↦ ⟨c • b i₀, ?_⟩⟩
  simp

end ExtensionField

section FieldPowering

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

/-- The finite-field powering generator `(x, y) ↦ (φ(xⁱ y))_{i < n}` mapping `K × K` into `Fⁿ`. -/
def fieldPoweringGen (φ : K →ₗ[F] F) (n : ℕ) (s : K × K) : Fin n → F :=
  fun i ↦ φ (s.1 ^ (i : ℕ) * s.2)

omit [Fintype F] in
private theorem sum_addChar_comp_surjective_linearMap {e : AddChar F ℂ} (he : e ≠ 1)
    {φ : K →ₗ[F] F} (hφ : Function.Surjective φ) :
    ∑ y : K, e (φ y) = 0 := by
  let ψ : AddChar K ℂ := e.compAddMonoidHom φ.toAddMonoidHom
  have hψ_ne : ψ ≠ 1 := by
    intro h
    apply he
    ext c
    obtain ⟨y, rfl⟩ := hφ c
    have hy := congrArg (fun χ : AddChar K ℂ ↦ χ y) h
    simpa [ψ] using hy
  simpa [ψ] using sum_addChar_eq_zero_of_ne_one hψ_ne

omit [Fintype F] in
/-- Linear bias bound for the finite-field powering generator: for every nonzero `a ∈ Fⁿ`,
`‖𝔼_{s ∈ K × K}[e(⟨a, fieldPoweringGen φ n s⟩)]‖ ≤ (n - 1) / |K|`. -/
theorem norm_pmfExpect_fieldPoweringGen_le {e : AddChar F ℂ} (he : e ≠ 1)
    {φ : K →ₗ[F] F} (hφ : Function.Surjective φ) {n : ℕ} {a : Fin n → F} (ha : a ≠ 0) :
    ‖pmfExpect (uniformOfFintype (K × K))
        (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ ≤
      ((n - 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  classical
  let P : Polynomial K :=
    ∑ i : Fin n, Polynomial.C (algebraMap F K (a i)) * Polynomial.X ^ (i : ℕ)
  have hP_ne : P ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact ha (funext hall)
    intro hP0
    have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff (i₀ : ℕ)) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    have hsum : ∑ i : Fin n, (if (i₀ : ℕ) = (i : ℕ) then algebraMap F K (a i) else 0) =
        algebraMap F K (a i₀) := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hii₀
        have hne : (i₀ : ℕ) ≠ (i : ℕ) := fun h ↦ hii₀ (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum] at hcoeff
    exact hi₀ ((injective_iff_map_eq_zero (algebraMap F K)).mp (algebraMap F K).injective _ hcoeff)
  have hP_deg : P.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le (algebraMap F K (a i)) (i : ℕ)).trans (by omega)
  have hroots_card : #{x : K | P.eval x = 0} ≤ n - 1 := by
    refine le_trans (Polynomial.card_le_degree_of_subset_roots fun x hx ↦ ?_) hP_deg
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hx).2
  have hdot : ∀ x y : K,
      MvPolynomial.eval (fieldPoweringGen φ n (x, y)) (linearPoly a) = φ (P.eval x * y) := by
    intro x y
    rw [eval_linearPoly, dotProduct]
    dsimp only [fieldPoweringGen]
    have hlin : ∑ i : Fin n, a i * φ (x ^ (i : ℕ) * y) =
        φ (∑ i : Fin n, a i • (x ^ (i : ℕ) * y)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.map_smul, smul_eq_mul]
    rw [hlin]
    congr 1
    have heval : P.eval x = ∑ i : Fin n, algebraMap F K (a i) * x ^ (i : ℕ) := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [heval, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_assoc]
  have hinner : ∀ x : K, ∑ y : K, e (φ (P.eval x * y)) =
      if P.eval x = 0 then (Fintype.card K : ℂ) else 0 := by
    intro x
    split_ifs with hx
    · simp [hx]
    · have hbij : Function.Bijective (fun y : K ↦ P.eval x * y) :=
        (Equiv.mulLeft₀ (P.eval x) hx).bijective
      rw [Fintype.sum_bijective (fun y : K ↦ P.eval x * y) hbij _ (fun z ↦ e (φ z)) (fun _ ↦ rfl)]
      exact sum_addChar_comp_surjective_linearMap he hφ
  have hexp : pmfExpect (uniformOfFintype (K × K))
      (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a))) =
      ((((#{x : K | P.eval x = 0} : ℕ) : ℝ) / (Fintype.card K : ℝ) : ℝ) : ℂ) := by
    rw [pmfExpect_uniformOfFintype, Fintype.sum_prod_type]
    simp_rw [hdot, hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, Fintype.card_prod]
    have hK0 : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := K)).ne'
    push_cast
    field_simp [hK0]
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

/-- If `(n - 1) / |K| < δ`, then the finite-field powering distribution over `K × K` is a
small-bias distribution with error `δ`. -/
theorem isSmallBiasDist_fieldPoweringGen {e : AddChar F ℂ} (he : e ≠ 1)
    {φ : K →ₗ[F] F} (hφ : Function.Surjective φ) {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hbound : ((n - 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) < δ) :
    IsSmallBiasDist e ((uniformOfFintype (K × K)).map (fieldPoweringGen φ n)) δ := by
  classical
  rw [isSmallBiasDist_iff]
  intro a
  rw [isPseudorandomAgainst_iff, pmfExpect_map]
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ x : Fin n → F, MvPolynomial.eval x (linearPoly (0 : Fin n → F)) = 0 := fun x ↦ by
      simp [eval_linearPoly]
    simp_rw [h0, AddChar.map_zero_eq_one, pmfExpect_const, sub_self, norm_zero]
    exact hδ
  · have hU : pmfExpect (uniformOfFintype (Fin n → F))
        (fun x ↦ e (MvPolynomial.eval x (linearPoly a))) = 0 := by
      simp_rw [eval_linearPoly]
      rw [expect_addChar_dotProduct he, ite_eq_right ha]
    rw [hU, sub_zero]
    exact (norm_pmfExpect_fieldPoweringGen_le he hφ ha).trans_lt hbound

end FieldPowering

section BitRounding

private theorem norm_mod_round_expect_sub_le {S : Type*} [Fintype S] [Nonempty S]
    (r : ℕ) (eS : Fin (Fintype.card S) ≃ S) (eB : (Fin r → Bool) ≃ Fin (2 ^ r))
    (h : S → ℂ) (hh : ∀ s, ‖h s‖ ≤ 1) :
    ‖pmfExpect (uniformOfFintype (Fin r → Bool))
          (fun b ↦ h (eS ⟨(eB b).val % Fintype.card S, Nat.mod_lt _ Fintype.card_pos⟩)) -
        pmfExpect (uniformOfFintype S) h‖ ≤
      2 * (Fintype.card S : ℝ) / (2 ^ r : ℝ) := by
  classical
  let M : ℕ := Fintype.card S
  have hM_pos : 0 < M := Fintype.card_pos
  let N : ℕ := 2 ^ r
  have hN_pos : 0 < N := pow_pos (by norm_num) r
  let Q : ℕ := N / M
  let R : ℕ := N % M
  have hdiv : Q * M + R = N := by
    dsimp only [Q, R]
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hR_lt : R < M := Nat.mod_lt N hM_pos
  have hB_exp :
      pmfExpect (uniformOfFintype (Fin r → Bool))
          (fun b ↦ h (eS ⟨(eB b).val % M, Nat.mod_lt _ hM_pos⟩)) =
        (((N : ℝ) : ℂ)⁻¹) * ∑ j : Fin N, h (eS ⟨j.val % M, Nat.mod_lt _ hM_pos⟩) := by
    rw [pmfExpect_uniformOfFintype_equiv eB
      (fun j : Fin N ↦ h (eS ⟨j.val % M, Nat.mod_lt _ hM_pos⟩)),
      pmfExpect_uniformOfFintype, Fintype.card_fin]
  have hS_exp : pmfExpect (uniformOfFintype S) h =
      (((M : ℝ) : ℂ)⁻¹) * ∑ m : Fin M, h (eS m) := by
    rw [← pmfExpect_uniformOfFintype_equiv eS h, pmfExpect_uniformOfFintype, Fintype.card_fin]
  have hsplit_sum :
      ∑ j : Fin N, h (eS ⟨j.val % M, Nat.mod_lt _ hM_pos⟩) =
        (Q : ℂ) * (∑ m : Fin M, h (eS m)) +
          ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩) := by
    let eN : Fin (Q * M) ⊕ Fin R ≃ Fin N :=
      finSumFinEquiv.trans (finCongr hdiv)
    rw [← Equiv.sum_comp eN]
    rw [Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · let eQM : Fin Q × Fin M ≃ Fin (Q * M) := finProdFinEquiv
      rw [← Equiv.sum_comp eQM, Fintype.sum_prod_type]
      have hterm : ∀ (q : Fin Q) (m : Fin M),
          h (eS ⟨(eN (Sum.inl (eQM (q, m)))).val % M, Nat.mod_lt _ hM_pos⟩) = h (eS m) := by
        intro q m
        congr 1
        apply congrArg eS
        apply Fin.ext
        have hval : (eN (Sum.inl (eQM (q, m)))).val = m.val + M * q.val := by
          simp [eN, eQM, finProdFinEquiv, Nat.mul_comm]
        change (eN (Sum.inl (eQM (q, m)))).val % M = m.val
        rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · exact Finset.sum_congr rfl fun t _ ↦ by congr 1
  have hM_ne : ((M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hN_ne : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  have hdiff :
      pmfExpect (uniformOfFintype (Fin r → Bool))
          (fun b ↦ h (eS ⟨(eB b).val % M, Nat.mod_lt _ hM_pos⟩)) -
        pmfExpect (uniformOfFintype S) h =
      (((N : ℝ) : ℂ)⁻¹) * ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩) -
        ((R : ℂ) / ((M : ℂ) * (N : ℂ))) * ∑ m : Fin M, h (eS m) := by
    rw [hB_exp, hS_exp, hsplit_sum]
    have hdivC : (Q : ℂ) * (M : ℂ) + (R : ℂ) = (N : ℂ) := by exact_mod_cast hdiv
    have hM_neC : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    have hN_neC : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    push_cast
    field_simp [hM_neC, hN_neC]
    linear_combination (∑ m : Fin M, h (eS m)) * hdivC
  change ‖pmfExpect (uniformOfFintype (Fin r → Bool))
      (fun b ↦ h (eS ⟨(eB b).val % M, Nat.mod_lt _ hM_pos⟩)) -
      pmfExpect (uniformOfFintype S) h‖ ≤ 2 * (M : ℝ) / (2 ^ r : ℝ)
  rw [hdiff]
  have h1 : ‖(((N : ℝ) : ℂ)⁻¹) *
      ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖ ≤ (R : ℝ) / (N : ℝ) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg N),
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    calc ‖∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖
        ≤ ∑ t : Fin R, ‖h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖ := norm_sum_le _ _
      _ ≤ ∑ _t : Fin R, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hh _
      _ = (R : ℝ) := by simp
  have h2 : ‖((R : ℂ) / ((M : ℂ) * (N : ℂ))) * ∑ m : Fin M, h (eS m)‖ ≤
      (R : ℝ) / (N : ℝ) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast]
    have hsum : ‖∑ m : Fin M, h (eS m)‖ ≤ (M : ℝ) := by
      calc ‖∑ m : Fin M, h (eS m)‖
          ≤ ∑ m : Fin M, ‖h (eS m)‖ := norm_sum_le _ _
        _ ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hh _
        _ = (M : ℝ) := by simp
    have hdiv_nonneg : 0 ≤ (R : ℝ) / ((M : ℝ) * (N : ℝ)) := by positivity
    calc (R : ℝ) / ((M : ℝ) * (N : ℝ)) * ‖∑ m : Fin M, h (eS m)‖
        ≤ (R : ℝ) / ((M : ℝ) * (N : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum hdiv_nonneg
      _ = (R : ℝ) / (N : ℝ) := by
          have hM_r : (M : ℝ) ≠ 0 := by exact_mod_cast hM_pos.ne'
          field_simp [hM_r]
  have hR_le : (R : ℝ) ≤ (M : ℝ) := by exact_mod_cast hR_lt.le
  calc ‖_ - _‖
      ≤ ‖(((N : ℝ) : ℂ)⁻¹) *
          ∑ t : Fin R, h (eS ⟨(Q * M + t.val) % M, Nat.mod_lt _ hM_pos⟩)‖ +
        ‖((R : ℂ) / ((M : ℂ) * (N : ℂ))) * ∑ m : Fin M, h (eS m)‖ := norm_sub_le _ _
    _ ≤ (R : ℝ) / (N : ℝ) + (R : ℝ) / (N : ℝ) := add_le_add h1 h2
    _ = 2 * (R : ℝ) / (N : ℝ) := by ring
    _ ≤ 2 * (M : ℝ) / (2 ^ r : ℝ) := by
        push_cast [N]
        gcongr

/-- Existence of an explicit bit-string small-bias generator over any finite field `F`:
for `n ≥ 1` and `0 < δ ≤ 1`, there exists `r : ℕ` with `(2 : ℝ) ^ r ≤ 90 * |F|² * n² / δ³`
and a generator `G : {0, 1}ʳ → Fⁿ` that is small-bias with error `δ`. -/
theorem exists_smallBiasGen {F : Type*} [Field F] [Fintype F] {e : AddChar F ℂ} (he : e ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (r : ℕ) (G : (Fin r → Bool) → (Fin n → F)),
      (2 : ℝ) ^ r ≤ 90 * (Fintype.card F : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 ∧
      IsSmallBiasGen e G δ := by
  classical
  set q : ℕ := Fintype.card F
  have hq_ge2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set B : ℕ := Nat.ceil (2 * (n : ℝ) / δ)
  have hB_ge2 : 2 ≤ B := by
    have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2B : (2 : ℝ) ≤ (B : ℝ) := h2.trans (Nat.le_ceil _)
    exact_mod_cast h2B
  set t : ℕ := Nat.clog q (B + 1)
  have ht_pos : 0 < t := Nat.clog_pos (by omega) (by omega)
  have hqt_gt : 2 * (n : ℝ) / δ < (q ^ t : ℕ) := by
    have h1 : B + 1 ≤ q ^ t := Nat.le_pow_clog (by omega) (B + 1)
    have h2 : 2 * (n : ℝ) / δ ≤ (B : ℝ) := Nat.le_ceil _
    have h3 : (B : ℝ) + 1 ≤ ((q ^ t : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hqt_le : ((q ^ t : ℕ) : ℝ) ≤ 3 * (q : ℝ) * (n : ℝ) / δ := by
    have hprev : q ^ (t - 1) < B + 1 :=
      Nat.pow_pred_clog_lt_self q (by omega)
    have hprev_le : q ^ (t - 1) ≤ B := by omega
    have hmul : q ^ t ≤ q * B := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq, pow_succ']
      exact Nat.mul_le_mul_left q hprev_le
    have hB_lt : (B : ℝ) < 2 * (n : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hB_le : (B : ℝ) ≤ 3 * (n : ℝ) / δ := by
      linarith [show 2 * (n : ℝ) / δ + (n : ℝ) / δ = 3 * (n : ℝ) / δ by ring]
    have hmulR : ((q ^ t : ℕ) : ℝ) ≤ (q : ℝ) * (B : ℝ) := by exact_mod_cast hmul
    calc ((q ^ t : ℕ) : ℝ)
        ≤ (q : ℝ) * (B : ℝ) := hmulR
      _ ≤ (q : ℝ) * (3 * (n : ℝ) / δ) := mul_le_mul_of_nonneg_left hB_le hq_pos.le
      _ = 3 * (q : ℝ) * (n : ℝ) / δ := by ring
  obtain ⟨K, _, _, _, hK_card⟩ := exists_extension_card_eq_pow F ht_pos
  obtain ⟨φ, hφ⟩ := exists_surjective_linearMap_of_algebra F K
  set M : ℕ := Fintype.card (K × K)
  have hM_eq : M = q ^ (2 * t) := by
    simp only [M, Fintype.card_prod, hK_card, q, two_mul, pow_add]
  have hM_ge4 : 4 ≤ M := by
    rw [hM_eq]
    have h2 : 2 ≤ 2 * t := by omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge2 2
      _ ≤ q ^ (2 * t) := Nat.pow_le_pow_right (by omega) h2
  have hM_le : (M : ℝ) ≤ 9 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 2 := by
    have hM_sq : (M : ℝ) = ((q ^ t : ℕ) : ℝ) ^ 2 := by
      rw [hM_eq, two_mul, pow_add]
      push_cast
      ring
    rw [hM_sq]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hqt_le 2
    linarith [show (3 * (q : ℝ) * (n : ℝ) / δ) ^ 2 = 9 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 2 by ring]
  set C : ℕ := Nat.ceil (4 * (M : ℝ) / δ)
  have hC_ge2 : 2 ≤ C := by
    have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
    have h16 : (16 : ℝ) ≤ 4 * (M : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hC16 : (16 : ℝ) ≤ (C : ℝ) := h16.trans (Nat.le_ceil _)
    have hC_nat : 16 ≤ C := by exact_mod_cast hC16
    omega
  set r : ℕ := Nat.clog 2 (C + 1)
  have hr_pos : 0 < r := Nat.clog_pos (by norm_num) (by omega)
  have h2r_gt : 4 * (M : ℝ) / δ < (2 : ℝ) ^ r := by
    have h1 : C + 1 ≤ 2 ^ r := Nat.le_pow_clog (by norm_num) (C + 1)
    have h2 : 4 * (M : ℝ) / δ ≤ (C : ℝ) := Nat.le_ceil _
    have h3 : (C : ℝ) + 1 ≤ (2 : ℝ) ^ r := by exact_mod_cast h1
    linarith
  have h2r_le : (2 : ℝ) ^ r ≤ 90 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 := by
    have hprev : 2 ^ (r - 1) < C + 1 :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hprev_le : 2 ^ (r - 1) ≤ C := by omega
    have hmul : 2 ^ r ≤ 2 * C := by
      have hr_eq : r = (r - 1) + 1 := by omega
      conv_lhs => rw [hr_eq, pow_succ']
      exact Nat.mul_le_mul_left 2 hprev_le
    have hC_lt : (C : ℝ) < 4 * (M : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : (1 : ℝ) ≤ (M : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hM4 : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
      nlinarith
    have hC_le : (C : ℝ) ≤ 5 * (M : ℝ) / δ := by
      linarith [show 4 * (M : ℝ) / δ + (M : ℝ) / δ = 5 * (M : ℝ) / δ by ring]
    have hmulR : (2 : ℝ) ^ r ≤ 2 * (C : ℝ) := by exact_mod_cast hmul
    have h10 : (2 : ℝ) ^ r ≤ 10 * (M : ℝ) / δ := by
      linarith [show 2 * (5 * (M : ℝ) / δ) = 10 * (M : ℝ) / δ by ring]
    have h10M : 10 * (M : ℝ) / δ ≤ 90 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 := by
      calc 10 * (M : ℝ) / δ
          ≤ 10 * (9 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 2) / δ := by gcongr
        _ = 90 * (q : ℝ) ^ 2 * (n : ℝ) ^ 2 / δ ^ 3 := by ring
    exact h10.trans h10M
  let eS : Fin M ≃ K × K := (Fintype.equivFin (K × K)).symm
  let eB : (Fin r → Bool) ≃ Fin (2 ^ r) :=
    (Fintype.equivFin (Fin r → Bool)).trans
      (finCongr (by simp [Fintype.card_bool]))
  let G : (Fin r → Bool) → (Fin n → F) :=
    fun b ↦ fieldPoweringGen φ n (eS ⟨(eB b).val % M, Nat.mod_lt _ Fintype.card_pos⟩)
  refine ⟨r, G, h2r_le, ?_⟩
  rw [isSmallBiasGen_iff, isSmallBiasDist_iff]
  intro a
  rw [isPseudorandomAgainst_iff, pmfExpect_map]
  have hround :
      ‖pmfExpect (uniformOfFintype (Fin r → Bool))
            (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
          pmfExpect (uniformOfFintype (K × K))
            (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ ≤
        2 * (M : ℝ) / (2 ^ r : ℝ) :=
    norm_mod_round_expect_sub_le r eS eB
      (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))
      (fun s ↦ (norm_addChar_eq_one e _).le)
  have hround_lt : 2 * (M : ℝ) / (2 ^ r : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : 4 * (M : ℝ) < (2 : ℝ) ^ r * δ := by
      rwa [div_lt_iff₀ hδ0] at h2r_gt
    linarith
  by_cases ha : a = 0
  · subst ha
    have h0 : ∀ x : Fin n → F, MvPolynomial.eval x (linearPoly (0 : Fin n → F)) = 0 := fun x ↦ by
      simp [eval_linearPoly]
    simp_rw [h0, AddChar.map_zero_eq_one, pmfExpect_const, sub_self, norm_zero]
    exact hδ0
  · have hU : pmfExpect (uniformOfFintype (Fin n → F))
        (fun x ↦ e (MvPolynomial.eval x (linearPoly a))) = 0 := by
      simp_rw [eval_linearPoly]
      rw [expect_addChar_dotProduct he, ite_eq_right ha]
    rw [hU, sub_zero]
    have hpow_le := norm_pmfExpect_fieldPoweringGen_le (K := K) he hφ (n := n) ha
    have hpow_lt : ((n - 1 : ℕ) : ℝ) / (Fintype.card K : ℝ) < δ / 2 := by
      rw [hK_card, div_lt_iff₀ (by positivity)]
      have hqt_mul : 2 * (n : ℝ) < ((q ^ t : ℕ) : ℝ) * δ := by
        rwa [div_lt_iff₀ hδ0] at hqt_gt
      have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hcast : ((q ^ t : ℕ) : ℝ) = (Fintype.card F : ℝ) ^ t := by push_cast [q]; rfl
      linarith
    have htri :
        ‖pmfExpect (uniformOfFintype (Fin r → Bool))
            (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a)))‖ ≤
          ‖pmfExpect (uniformOfFintype (Fin r → Bool))
              (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
            pmfExpect (uniformOfFintype (K × K))
              (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ +
          ‖pmfExpect (uniformOfFintype (K × K))
              (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ := by
      calc ‖pmfExpect (uniformOfFintype (Fin r → Bool))
              (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a)))‖
          = ‖(pmfExpect (uniformOfFintype (Fin r → Bool))
                (fun b ↦ e (MvPolynomial.eval (G b) (linearPoly a))) -
              pmfExpect (uniformOfFintype (K × K))
                (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))) +
              pmfExpect (uniformOfFintype (K × K))
                (fun s ↦ e (MvPolynomial.eval (fieldPoweringGen φ n s) (linearPoly a)))‖ := by
            ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith

end BitRounding

end Papers.toc_v005a003
