module

/- Source paper attribution (adapted work):
   Adapted from: Konstantine Zelator, "A family of diophantine equations of the form
   x^4 + 2nx^2y^2 + my^4 = z^2 with no solutions in (Z+)^3", arXiv:0905.3346 (v1),
   https://arxiv.org/abs/0905.3346. Copyright (c) 2009 Konstantine Zelator, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (see Sections 5-6 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.NumberTheory.Diophantine.LocalObstruction
import PaperLib.NumberTheory.QuadraticForm.Meyer
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Quadratic Hasse Principle, Aitken–Lemmermeyer Reduction, and Quartic Reciprocity Obstructions

This module formalizes under standard Lean axioms the local-global and quadratic-reciprocity
results for homogeneous quadratic polynomials and quartic Diophantine equations of the form
$ax^4 + bx^2y^2 + cy^4 = dz^2$:

1. **Hasse principle for homogeneous quadratic polynomials over $\mathbb{Z}$**: a homogeneous
   degree-$2$ polynomial $F \in \mathbb{Z}[x_1, \ldots, x_n]$ has a nontrivial zero in
   $\mathbb{Z}^n$ if and only if it has a nontrivial zero in $\mathbb{R}^n$ and a primitive
   congruence zero modulo $p^k$ for every prime $p$ and exponent $k \ge 1$.
2. **Aitken–Lemmermeyer quadric-system reduction**: nontrivial solvability of
   $ax^4 + bx^2y^2 + cy^4 = dz^2$ in $R^3$ is equivalent to nontrivial solvability of the system
   $au^2 + bv^2 + cw^2 = dz^2$, $uw = v^2$ in $R^4$ over any commutative ring $R$ (in particular
   $\mathbb{Z}$ and $\mathbb{R}$), and primitive modular solvability modulo $p^k$ coincides for
   $k \ge 2$ when $d$ is squarefree and for $k = 1$ when $p \nmid d$.
3. **Aitken–Lemmermeyer quadratic-reciprocity family and Lind–Reichardt counterexample**: global
   insolvability in $\mathbb{Z}^3 \setminus \{(0, 0, 0)\}$ of $x^4 - qy^4 = dz^2$ for primes
   $q \equiv 1 \pmod{16}$ and squarefree $d$ that are nonzero squares but not fourth powers modulo
   $q$ with $q$ a fourth power modulo every odd prime dividing $d$, together with the Lind–Reichardt
   instance $x^4 - 17y^4 = 2z^2$ and its real solvability.

## Main declarations

* `Papers.«arxiv-0905.3346».hasse_principle_homogeneous_deg_two`: integral local-global Hasse
  principle for homogeneous degree-$2$ multivariate polynomials over $\mathbb{Z}$.
* `Papers.«arxiv-0905.3346».exists_ne_zero_quartic_eq_sq_iff_quadric_system`,
  `Papers.«arxiv-0905.3346».exists_int_ne_zero_quartic_eq_sq_iff_quadric_system`,
  `Papers.«arxiv-0905.3346».exists_real_ne_zero_quartic_eq_sq_iff_quadric_system`:
  Aitken–Lemmermeyer equivalence between $ax^4 + bx^2y^2 + cy^4 = dz^2$ and the quadric system
  $au^2 + bv^2 + cw^2 = dz^2$, $uw = v^2$ over arbitrary commutative rings, $\mathbb{Z}$, and
  $\mathbb{R}$.
* `Papers.«arxiv-0905.3346».exists_prim_mod_pow_quartic_iff_quadric_system`,
  `Papers.«arxiv-0905.3346».exists_prim_mod_quartic_iff_quadric_system_of_not_dvd`: primitive
  modular equivalence modulo $p^k$ ($k \ge 2$, $d$ squarefree) and modulo $p$ ($p \nmid d$).
* `Papers.«arxiv-0905.3346».not_exists_int_ne_zero_aitken_lemmermeyer`,
  `Papers.«arxiv-0905.3346».not_exists_int_ne_zero_lind_reichardt`,
  `Papers.«arxiv-0905.3346».exists_real_ne_zero_lind_reichardt`: quadratic-reciprocity global
  obstruction for the Aitken–Lemmermeyer family and the Lind–Reichardt equation
  $x^4 - 17y^4 = 2z^2$.

## Source correspondence

* `main.tex` (`arXiv:0905.3346v1`, Section 5):
  * Lines 596–608 (quadratic Hasse principle):
    `Papers.«arxiv-0905.3346».hasse_principle_homogeneous_deg_two`.
  * Lines 616–633 (Equations `(13)` and `(14)`, Aitken–Lemmermeyer global and modular
    equivalences):
    `Papers.«arxiv-0905.3346».exists_ne_zero_quartic_eq_sq_iff_quadric_system`,
    `Papers.«arxiv-0905.3346».exists_int_ne_zero_quartic_eq_sq_iff_quadric_system`,
    `Papers.«arxiv-0905.3346».exists_real_ne_zero_quartic_eq_sq_iff_quadric_system`,
    `Papers.«arxiv-0905.3346».exists_prim_mod_pow_quartic_iff_quadric_system`,
    `Papers.«arxiv-0905.3346».exists_prim_mod_quartic_iff_quadric_system_of_not_dvd`.
  * Lines 635–647 (Lind–Reichardt counterexample and Aitken–Lemmermeyer quadratic-reciprocity
    family):
    `Papers.«arxiv-0905.3346».not_exists_int_ne_zero_aitken_lemmermeyer`,
    `Papers.«arxiv-0905.3346».not_exists_int_ne_zero_lind_reichardt`,
    `Papers.«arxiv-0905.3346».exists_real_ne_zero_lind_reichardt`.
-/

@[expose] public section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped TensorProduct

namespace Papers.arxiv_0905_3346

/-! ### 1. Hasse principle for homogeneous degree-2 polynomials over `ℤ` -/

section HassePrinciple

private noncomputable def homTwoCoeff {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (i j : Fin n) : ℤ :=
  if i ≤ j then F.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0

private lemma single_add_single_inj_of_le {n : ℕ} {i j i' j' : Fin n}
    (hij : i ≤ j) (hi'j' : i' ≤ j')
    (heq : Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
      Finsupp.single i' (1 : ℕ) + Finsupp.single j' (1 : ℕ)) :
    i = i' ∧ j = j' := by
  have hmem : ∀ (a b k : Fin n),
      ((Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) : Fin n →₀ ℕ) k ≠ 0) ↔
        k = a ∨ k = b := by
    intro a b k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hiff : ∀ k : Fin n, k = i ∨ k = j ↔ k = i' ∨ k = j' := fun k ↦ by
    rw [← hmem i j k, heq, hmem i' j' k]
  have hi_in : i = i' ∨ i = j' := (hiff i).mp (Or.inl rfl)
  have hj_in : j = i' ∨ j = j' := (hiff j).mp (Or.inr rfl)
  have hi'_in : i' = i ∨ i' = j := (hiff i').mpr (Or.inl rfl)
  have hj'_in : j' = i ∨ j' = j := (hiff j').mpr (Or.inr rfl)
  omega

private lemma exists_le_eq_single_add_single_of_sum_eq_two {n : ℕ} {s : Fin n →₀ ℕ}
    (hs : ∑ k ∈ s.support, s k = 2) :
    ∃ i j : Fin n, i ≤ j ∧ s = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hne : s.support.Nonempty := by
    refine Finset.nonempty_of_ne_empty fun he ↦ ?_
    simp [he] at hs
  let i := s.support.min' hne
  let j := s.support.max' hne
  have hi_mem : i ∈ s.support := Finset.min'_mem s.support hne
  have hj_mem : j ∈ s.support := Finset.max'_mem s.support hne
  have hij : i ≤ j := Finset.min'_le s.support j hj_mem
  refine ⟨i, j, hij, ?_⟩
  rcases eq_or_lt_of_le hij with heq | hlt
  · have hsub : s.support = {i} := by
      ext k
      refine ⟨fun hk ↦ Finset.mem_singleton.mpr ?_, fun hk ↦ ?_⟩
      · have h1 : i ≤ k := Finset.min'_le s.support k hk
        have h2 : k ≤ j := Finset.le_max' s.support k hk
        omega
      · exact Finset.mem_singleton.mp hk ▸ hi_mem
    have hsi : s i = 2 := by simpa [hsub] using hs
    ext k
    rw [← heq]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hk : k = i
    · subst hk; simp [hsi]
    · have hzero : s k = 0 := Finsupp.notMem_support_iff.mp (by simp [hsub, hk])
      rw [hzero]
      split_ifs <;> omega
  · have hne_ij : i ≠ j := ne_of_lt hlt
    have hpair_sub : ({i, j} : Finset (Fin n)) ⊆ s.support := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi_mem
      · exact Finset.mem_singleton.mp hk' ▸ hj_mem
    have hsi_pos : 0 < s i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_mem)
    have hsj_pos : 0 < s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_mem)
    have hsum_pair : s i + s j ≤ 2 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k ↦ s k) hpair_sub
        (fun _ _ _ ↦ Nat.zero_le _)
      rwa [Finset.sum_pair hne_ij, hs] at hle
    have hsi1 : s i = 1 := by omega
    have hsj1 : s j = 1 := by omega
    have hsdiff : ∑ k ∈ s.support \ {i, j}, s k = 0 := by
      have hsplit := Finset.sum_sdiff hpair_sub (f := fun k ↦ s k)
      rw [Finset.sum_pair hne_ij, hsi1, hsj1, hs] at hsplit
      omega
    ext k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hki : k = i
    · subst hki
      rw [hsi1]
      split_ifs <;> omega
    · by_cases hkj : k = j
      · subst hkj
        rw [hsj1]
        split_ifs <;> omega
      · have hzero : s k = 0 := by
          by_contra hsk
          have hk_sdiff : k ∈ s.support \ {i, j} := by
            simp [Finsupp.mem_support_iff.mpr hsk, hki, hkj]
          have hle := Finset.single_le_sum (f := fun m ↦ s m) (fun _ _ ↦ Nat.zero_le _) hk_sdiff
          omega
        rw [hzero]
        split_ifs <;> omega

private lemma eq_sum_homTwoCoeff_of_isHomogeneous_two {n : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (hF : F.IsHomogeneous 2) :
    F = ∑ i : Fin n, ∑ j : Fin n,
      MvPolynomial.C (homTwoCoeff F i j) * (MvPolynomial.X i * MvPolynomial.X j) := by
  have hterm : ∀ (i j : Fin n),
      MvPolynomial.C (homTwoCoeff F i j) * (MvPolynomial.X i * MvPolynomial.X j) =
        MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) (homTwoCoeff F i j) := by
    intro i j
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.C_mul_monomial, mul_one]
  simp_rw [hterm]
  ext s
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs2 : ∑ k ∈ s.support, s k = 2
  · obtain ⟨i₀, j₀, hij₀, rfl⟩ := exists_le_eq_single_add_single_of_sum_eq_two hs2
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [homTwoCoeff, hij₀]
      · intro j _ hj
        split_ifs with heq
        · simp only [homTwoCoeff]
          split_ifs with hij
          · exact absurd (single_add_single_inj_of_le hij hij₀ heq).2 hj
          · rfl
        · rfl
      · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with heq
      · simp only [homTwoCoeff]
        split_ifs with hij
        · exact absurd (single_add_single_inj_of_le hij hij₀ heq).1 hi
        · rfl
      · rfl
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  · have hcoeff0 : F.coeff s = 0 := by
      by_contra hne
      have hw := hF hne
      simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact hs2 hw
    rw [hcoeff0]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with heq
    · subst heq
      exfalso
      apply hs2
      change ((Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)).sum fun _ c ↦ c) = 2
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    · rfl

private lemma eval₂_eq_sum_homTwoCoeff {n : ℕ} {R : Type*} [CommRing R]
    {F : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous 2) (a : Fin n → R) :
    MvPolynomial.eval₂ (Int.castRingHom R) a F =
      ∑ i : Fin n, ∑ j : Fin n, (homTwoCoeff F i j : R) * (a i * a j) := by
  conv_lhs => rw [eq_sum_homTwoCoeff_of_isHomogeneous_two hF]
  simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
    MvPolynomial.eval₂_X, Int.coe_castRingHom]

private lemma eval₂_intCast_eq_cast_eval {n : ℕ} {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin n) ℤ) (a : Fin n → ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom R) (fun i ↦ (a i : R)) F =
      ((MvPolynomial.eval a F : ℤ) : R) := by
  simpa [MvPolynomial.eval₂_id, Function.comp_def] using
    (MvPolynomial.eval₂_comp_left (Int.castRingHom R) (RingHom.id ℤ) a F).symm

private noncomputable def homTwoBilin {n : ℕ} (F : MvPolynomial (Fin n) ℤ) :
    LinearMap.BilinForm ℚ (Fin n → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ ∑ i : Fin n, ∑ j : Fin n, (homTwoCoeff F i j : ℚ) * (x i * y j))
    (fun x₁ x₂ y ↦ by
      simp_rw [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)
    (fun x y₁ y₂ ↦ by
      simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring)

private lemma homTwoBilin_single {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (i j : Fin n) :
    homTwoBilin F (Pi.single i 1) (Pi.single j 1) = (homTwoCoeff F i j : ℚ) := by
  simp only [homTwoBilin, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Pi.single_eq_of_ne hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    simp [Pi.single_eq_of_ne hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def basisVecSum {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : Fin n → A) : A ⊗[ℚ] (Fin n → ℚ) :=
  ∑ i : Fin n, a i • ((1 : A) ⊗ₜ[ℚ] Pi.single i (1 : ℚ))

private noncomputable def baseChangeForm {n : ℕ} (A : Type*) [CommRing A] [Algebra ℚ A]
    (Q : QuadraticForm ℚ (Fin n → ℚ)) : QuadraticForm A (A ⊗[ℚ] (Fin n → ℚ)) :=
  Q.baseChange A

private lemma baseChangeForm_toQuadraticMap_basisVecSum {n : ℕ} {A : Type*} [CommRing A]
    [Algebra ℚ A] {F : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous 2) (a : Fin n → A) :
    baseChangeForm A (homTwoBilin F).toQuadraticMap (basisVecSum a) =
      MvPolynomial.eval₂ (Int.castRingHom A) a F := by
  have hbc : baseChangeForm A (homTwoBilin F).toQuadraticMap =
      ((homTwoBilin F).baseChange A).toQuadraticMap := by
    ext m
    simp [baseChangeForm, Algebra.smul_def]
  rw [hbc, LinearMap.BilinMap.toQuadraticMap_apply, basisVecSum, eval₂_eq_sum_homTwoCoeff hF a]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.baseChange_tmul, smul_eq_mul, mul_one, homTwoBilin_single, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, map_intCast, mul_one]
  ring

private lemma basisVecSum_ne_zero {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    {a : Fin n → A} (ha : ∃ i, a i ≠ 0) :
    basisVecSum a ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := ha
  intro hzero
  have hproj := congr_fun
    (congrArg (TensorProduct.piScalarRightHom ℚ A A (Fin n)) hzero) i₀
  simp only [basisVecSum, map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, TensorProduct.piScalarRightHom_tmul] at hproj
  rw [Finset.sum_eq_single i₀] at hproj
  · simp only [Pi.single_eq_same, one_smul, smul_eq_mul, mul_one] at hproj
    exact hi₀ hproj
  · intro i _ hi
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

private lemma exists_padicInt_ne_zero_eval₂_eq_zero {n : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (p : ℕ) [hp : Fact p.Prime]
    (hmod : ∀ k : ℕ, 1 ≤ k → ∃ a : Fin n → ℤ, (∃ i, ¬ (p : ℤ) ∣ a i) ∧
      MvPolynomial.eval a F ≡ 0 [ZMOD (p : ℤ) ^ k]) :
    ∃ x : Fin n → ℤ_[p], (∃ i, x i ≠ 0) ∧
      MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) x F = 0 := by
  let S : ℕ → Set (Fin n → ℤ_[p]) := fun k ↦
    { x | (∃ i, ‖x i‖ = 1) ∧
      ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) x F‖ ≤ (p : ℝ) ^ (-(k + 1 : ℕ) : ℤ) }
  have hcont_eval : Continuous (fun x : Fin n → ℤ_[p] ↦
      MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) x F) := by
    classical
    have heq : (fun x : Fin n → ℤ_[p] ↦ MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) x F) =
        fun x ↦ ∑ s ∈ F.support, (F.coeff s : ℤ_[p]) * ∏ i ∈ s.support, x i ^ s i := by
      ext x
      simp [MvPolynomial.eval₂_eq]
    rw [heq]
    fun_prop
  have hcl : ∀ k, IsClosed (S k) := fun k ↦ by
    have hcl1 : IsClosed { x : Fin n → ℤ_[p] | ∃ i, ‖x i‖ = 1 } := by
      have hunion : { x : Fin n → ℤ_[p] | ∃ i, ‖x i‖ = 1 } =
          ⋃ i : Fin n, { x : Fin n → ℤ_[p] | ‖x i‖ = 1 } := by
        ext x; simp
      rw [hunion]
      exact isClosed_iUnion_of_finite fun i ↦
        isClosed_eq (by fun_prop) continuous_const
    have hcl2 : IsClosed { x : Fin n → ℤ_[p] |
        ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) x F‖ ≤ (p : ℝ) ^ (-(k + 1 : ℕ) : ℤ) } :=
      isClosed_le (continuous_norm.comp hcont_eval) continuous_const
    exact hcl1.inter hcl2
  have hanti : ∀ k, S (k + 1) ⊆ S k := fun k x hx ↦ by
    refine ⟨hx.1, hx.2.trans ?_⟩
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_lt.le
    exact zpow_le_zpow_right₀ hp1 (by omega)
  have hne : ∀ k, (S k).Nonempty := fun k ↦ by
    obtain ⟨a, ⟨i₀, hi₀⟩, haF⟩ := hmod (k + 1) (by omega)
    refine ⟨fun i ↦ (a i : ℤ_[p]), ⟨i₀, ?_⟩, ?_⟩
    · have hnotlt : ¬ ‖(a i₀ : ℤ_[p])‖ < 1 :=
        fun hlt ↦ hi₀ ((PadicInt.norm_int_lt_one_iff_dvd (a i₀)).mp hlt)
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnotlt)
    · rw [eval₂_intCast_eq_cast_eval]
      exact PadicInt.norm_int_le_pow_iff_dvd.mpr (Int.modEq_zero_iff_dvd.mp haF)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hanti hne (hcl 0).isCompact hcl
  have hx0 : x ∈ S 0 := Set.mem_iInter.mp hx 0
  obtain ⟨⟨i₀, hi₀⟩, _⟩ := hx0
  refine ⟨x, ⟨i₀, fun h0 ↦ by simp [h0] at hi₀⟩, ?_⟩
  by_contra hne0
  have hpos : 0 < ‖MvPolynomial.eval₂ (Int.castRingHom ℤ_[p]) x F‖ := norm_pos_iff.mpr hne0
  obtain ⟨m, hm⟩ := PadicInt.exists_pow_neg_lt p hpos
  have hxm : x ∈ S m := Set.mem_iInter.mp hx m
  have hle : (p : ℝ) ^ (-(m + 1 : ℕ) : ℤ) ≤ (p : ℝ) ^ (-(m : ℤ)) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1.one_lt.le
    exact zpow_le_zpow_right₀ hp1 (by omega)
  linarith [hxm.2]

/-- **Hasse principle for homogeneous quadratic polynomials over `ℤ`**: a homogeneous polynomial
`F ∈ ℤ[x₁, ..., xₙ]` of degree `2` has a nontrivial solution in `ℤⁿ` if and only if it has a
nontrivial solution in `ℝⁿ` and a primitive congruence solution modulo `p ^ k` for every prime `p`
and exponent `k ≥ 1`. -/
theorem hasse_principle_homogeneous_deg_two {n : ℕ} {F : MvPolynomial (Fin n) ℤ}
    (hF : F.IsHomogeneous 2) :
    (∃ a : Fin n → ℤ, (∃ i, a i ≠ 0) ∧ MvPolynomial.eval a F = 0) ↔
      (∃ r : Fin n → ℝ, (∃ i, r i ≠ 0) ∧ MvPolynomial.eval₂ (Int.castRingHom ℝ) r F = 0) ∧
      ∀ p k : ℕ, p.Prime → 1 ≤ k →
        ∃ a : Fin n → ℤ, (∃ i, ¬ (p : ℤ) ∣ a i) ∧
          MvPolynomial.eval a F ≡ 0 [ZMOD (p : ℤ) ^ k] := by
  have hset : ∀ G ∈ ({F} : Set (MvPolynomial (Fin n) ℤ)), ∃ d : ℕ, G.IsHomogeneous d := by
    intro G hG
    rw [Set.mem_singleton_iff.mp hG]
    exact ⟨2, hF⟩
  constructor
  · rintro ⟨a, ⟨i₀, hai₀⟩, haF⟩
    have hrat : ∃ q : Fin n → ℚ, q ≠ 0 ∧
        ∀ G ∈ ({F} : Set (MvPolynomial (Fin n) ℤ)),
          MvPolynomial.eval₂ (Int.castRingHom ℚ) q G = 0 := by
      refine ⟨fun i ↦ (a i : ℚ), fun h0 ↦ hai₀ (Int.cast_injective (congr_fun h0 i₀)), ?_⟩
      intro G hG
      rw [Set.mem_singleton_iff.mp hG, eval₂_intCast_eq_cast_eval, haF, Int.cast_zero]
    obtain ⟨x, hprim, hxF_set⟩ :=
      (PaperLib.MvPolynomial.exists_rat_ne_zero_eval₂_eq_zero_iff_exists_unitPrimitive_int
        hset).mp hrat
    have hxF : MvPolynomial.eval x F = 0 := hxF_set F (Set.mem_singleton F)
    obtain ⟨c, hc⟩ := PaperLib.MvPolynomial.isUnitPrimitiveTuple_iff_exists_sum_eq_one.mp hprim
    refine ⟨?_, fun p k hp _ ↦ ?_⟩
    · have hx_nz : ∃ i, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hc
      obtain ⟨j, hxj⟩ := hx_nz
      refine ⟨fun i ↦ (x i : ℝ), ⟨j, Int.cast_ne_zero.mpr hxj⟩, ?_⟩
      rw [eval₂_intCast_eq_cast_eval, hxF, Int.cast_zero]
    · refine ⟨x, ?_, by rw [hxF]⟩
      by_contra hall
      push Not at hall
      have hdvd : (p : ℤ) ∣ ∑ i : Fin n, c i * x i :=
        Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hall i) (c i)
      rw [hc] at hdvd
      exact hp.not_dvd_one (Int.ofNat_dvd.mp hdvd)
  · rintro ⟨⟨r, hr_nz, hrF⟩, hmod⟩
    let Q : QuadraticForm ℚ (Fin n → ℚ) := (homTwoBilin F).toQuadraticMap
    have hloc : Q.IsLocallyIsotropic := by
      refine (QuadraticForm.isLocallyIsotropic_iff Q).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩
      · let p := Rat.HeightOneSpectrum.primesEquiv v
        let _ : Fact p.1.Prime := ⟨p.2⟩
        obtain ⟨x, ⟨i₀, hxi₀⟩, hxF⟩ :=
          exists_padicInt_ne_zero_eval₂_eq_zero p.1 (fun k hk ↦ hmod p.1 k p.2 hk)
        let e : ℚ_[p.1] ≃+* v.adicCompletion ℚ :=
          (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toAlgEquiv.toRingEquiv
        let φ : ℤ_[p.1] →+* v.adicCompletion ℚ := e.toRingHom.comp PadicInt.Coe.ringHom
        let a : Fin n → v.adicCompletion ℚ := fun i ↦ φ (x i)
        have ha_nz : ∃ i, a i ≠ 0 :=
          ⟨i₀, fun h0 ↦ hxi₀ (PadicInt.coe_eq_zero.mp (e.injective (by simpa [a, φ] using h0)))⟩
        have haF : MvPolynomial.eval₂ (Int.castRingHom (v.adicCompletion ℚ)) a F = 0 := by
          have hcomp : MvPolynomial.eval₂ (Int.castRingHom (v.adicCompletion ℚ)) a F =
              φ (MvPolynomial.eval₂ (Int.castRingHom ℤ_[p.1]) x F) := by
            symm
            exact (MvPolynomial.eval₂_comp_left φ (Int.castRingHom ℤ_[p.1]) x F).trans
              (congrArg (fun ψ ↦ MvPolynomial.eval₂ ψ a F) (RingHom.ext_int _ _))
          rw [hcomp, hxF, map_zero]
        rw [QuadraticForm.atFinitePlace_def]
        exact (QuadraticMap.not_anisotropic_iff_exists _).mpr
          ⟨basisVecSum a, basisVecSum_ne_zero ha_nz,
            (baseChangeForm_toQuadraticMap_basisVecSum hF a).trans haF⟩
      · let instAlg : Algebra ℚ ℝ := (embedding_of_isReal w.2).toAlgebra
        have hdef : Q.atRealPlace w = @baseChangeForm n ℝ _ instAlg Q := by
          have h := QuadraticForm.atRealPlace_def Q w
          dsimp only at h
          rw [h]
          dsimp only [baseChangeForm]
        rw [hdef]
        exact (QuadraticMap.not_anisotropic_iff_exists _).mpr
          ⟨@basisVecSum n ℝ _ instAlg r,
            @basisVecSum_ne_zero n ℝ _ instAlg r hr_nz,
            (@baseChangeForm_toQuadraticMap_basisVecSum n ℝ _ instAlg F hF r).trans hrF⟩
    have hiso : ¬ Q.Anisotropic := QuadraticForm.not_anisotropic_of_isLocallyIsotropic_rat Q hloc
    obtain ⟨q, hq0, hqQ⟩ := (QuadraticMap.not_anisotropic_iff_exists Q).mp hiso
    have hqF : MvPolynomial.eval₂ (Int.castRingHom ℚ) q F = 0 := by
      rw [eval₂_eq_sum_homTwoCoeff hF q]
      exact hqQ
    obtain ⟨x, hprim, hxF_set⟩ :=
      (PaperLib.MvPolynomial.exists_rat_ne_zero_eval₂_eq_zero_iff_exists_unitPrimitive_int
        hset).mp
        ⟨q, hq0, fun G hG ↦ Set.mem_singleton_iff.mp hG ▸ hqF⟩
    obtain ⟨c, hc⟩ := PaperLib.MvPolynomial.isUnitPrimitiveTuple_iff_exists_sum_eq_one.mp hprim
    have hx_nz : ∃ i, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hc
    exact ⟨x, hx_nz, hxF_set F (Set.mem_singleton F)⟩

end HassePrinciple

/-! ### 2. Aitken–Lemmermeyer equivalence (global and modular) -/

section AitkenLemmermeyerReduction

/-- **Aitken–Lemmermeyer reduction over a commutative ring**: for integer coefficients `a, b, c, d`
and any commutative ring `R`, the quartic equation `a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 =
d * z ^ 2` admits a nontrivial solution in `R³` if and only if the quadric system
`a * u ^ 2 + b * v ^ 2 + c * w ^ 2 = d * z ^ 2`, `u * w = v ^ 2` admits a nontrivial solution in
`R⁴`. -/
theorem exists_ne_zero_quartic_eq_sq_iff_quadric_system {R : Type*} [CommRing R]
    {a b c d : ℤ} :
    (∃ x y z : R, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : R) * x ^ 4 + (b : R) * x ^ 2 * y ^ 2 + (c : R) * y ^ 4 = (d : R) * z ^ 2) ↔
    (∃ u v w z : R, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      (a : R) * u ^ 2 + (b : R) * v ^ 2 + (c : R) * w ^ 2 = (d : R) * z ^ 2 ∧
      u * w = v ^ 2) := by
  constructor
  · rintro ⟨x, y, z, hnz, heq⟩
    by_cases hsq : x ^ 2 ≠ 0 ∨ y ^ 2 ≠ 0 ∨ z ≠ 0
    · refine ⟨x ^ 2, x * y, y ^ 2, z, ?_, by linear_combination heq, by ring⟩
      rcases hsq with hx2 | hy2 | hz
      · exact Or.inl hx2
      · exact Or.inr (Or.inr (Or.inl hy2))
      · exact Or.inr (Or.inr (Or.inr hz))
    · push Not at hsq
      rcases hsq with ⟨hx2, hy2, rfl⟩
      rcases hnz with hx | hy | hz
      · exact ⟨x, 0, 0, 0, Or.inl hx, by simp [hx2], by ring⟩
      · exact ⟨0, 0, y, 0, Or.inr (Or.inr (Or.inl hy)), by simp [hy2], by ring⟩
      · exact absurd rfl hz
  · rintro ⟨u, v, w, z, hnz, heq, huw⟩
    have hu_eq : (a : R) * u ^ 4 + (b : R) * u ^ 2 * v ^ 2 + (c : R) * v ^ 4 =
        (d : R) * (u * z) ^ 2 := by
      linear_combination u ^ 2 * heq - (c : R) * (u * w + v ^ 2) * huw
    have hw_eq : (a : R) * v ^ 4 + (b : R) * v ^ 2 * w ^ 2 + (c : R) * w ^ 4 =
        (d : R) * (w * z) ^ 2 := by
      linear_combination w ^ 2 * heq - (a : R) * (u * w + v ^ 2) * huw
    by_cases hu : u ≠ 0
    · exact ⟨u, v, u * z, Or.inl hu, hu_eq⟩
    · push Not at hu
      by_cases hv : v ≠ 0
      · exact ⟨u, v, u * z, Or.inr (Or.inl hv), hu_eq⟩
      · push Not at hv
        by_cases hw : w ≠ 0
        · exact ⟨v, w, w * z, Or.inr (Or.inl hw), hw_eq⟩
        · push Not at hw
          have hz : z ≠ 0 := by
            rcases hnz with h | h | h | h
            · exact absurd hu h
            · exact absurd hv h
            · exact absurd hw h
            · exact h
          refine ⟨0, 0, z, Or.inr (Or.inr hz), ?_⟩
          simpa [hu, hv, hw] using heq

/-- **Aitken–Lemmermeyer reduction over `ℤ`**: the quartic Diophantine equation
`a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 = d * z ^ 2` has a nontrivial solution in `ℤ³` if and
only if the quadric system `a * u ^ 2 + b * v ^ 2 + c * w ^ 2 = d * z ^ 2`, `u * w = v ^ 2` has a
nontrivial solution in `ℤ⁴`. -/
theorem exists_int_ne_zero_quartic_eq_sq_iff_quadric_system {a b c d : ℤ} :
    (∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 = d * z ^ 2) ↔
    (∃ u v w z : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      a * u ^ 2 + b * v ^ 2 + c * w ^ 2 = d * z ^ 2 ∧
      u * w = v ^ 2) := by
  simpa using exists_ne_zero_quartic_eq_sq_iff_quadric_system (R := ℤ) (a := a) (b := b) (c := c)
    (d := d)

/-- **Aitken–Lemmermeyer reduction over `ℝ`**: the quartic equation
`a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 = d * z ^ 2` has a nontrivial solution in `ℝ³` if and
only if the quadric system `a * u ^ 2 + b * v ^ 2 + c * w ^ 2 = d * z ^ 2`, `u * w = v ^ 2` has a
nontrivial solution in `ℝ⁴`. -/
theorem exists_real_ne_zero_quartic_eq_sq_iff_quadric_system {a b c d : ℤ} :
    (∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℝ) * x ^ 4 + (b : ℝ) * x ^ 2 * y ^ 2 + (c : ℝ) * y ^ 4 = (d : ℝ) * z ^ 2) ↔
    (∃ u v w z : ℝ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 ∨ z ≠ 0) ∧
      (a : ℝ) * u ^ 2 + (b : ℝ) * v ^ 2 + (c : ℝ) * w ^ 2 = (d : ℝ) * z ^ 2 ∧
      u * w = v ^ 2) :=
  exists_ne_zero_quartic_eq_sq_iff_quadric_system (R := ℝ)

private lemma modEq_quartic_of_quadric_left {a b c d M u v w z : ℤ}
    (heq : a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z ^ 2 [ZMOD M])
    (huw : u * w ≡ v ^ 2 [ZMOD M]) :
    a * u ^ 4 + b * u ^ 2 * v ^ 2 + c * v ^ 4 ≡ d * (u * z) ^ 2 [ZMOD M] := by
  rw [Int.modEq_iff_dvd] at heq huw ⊢
  obtain ⟨r, hr⟩ := heq
  obtain ⟨s, hs⟩ := huw
  refine ⟨u ^ 2 * r - c * (u * w + v ^ 2) * s, ?_⟩
  linear_combination u ^ 2 * hr - c * (u * w + v ^ 2) * hs

private lemma modEq_quartic_of_quadric_right {a b c d M u v w z : ℤ}
    (heq : a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z ^ 2 [ZMOD M])
    (huw : u * w ≡ v ^ 2 [ZMOD M]) :
    a * v ^ 4 + b * v ^ 2 * w ^ 2 + c * w ^ 4 ≡ d * (w * z) ^ 2 [ZMOD M] := by
  rw [Int.modEq_iff_dvd] at heq huw ⊢
  obtain ⟨r, hr⟩ := heq
  obtain ⟨s, hs⟩ := huw
  refine ⟨w ^ 2 * r - a * (u * w + v ^ 2) * s, ?_⟩
  linear_combination w ^ 2 * hr - a * (u * w + v ^ 2) * hs

private lemma exists_prim_mod_quadric_of_quartic {a b c d : ℤ} {p : ℕ} (hp : p.Prime) (M : ℤ) :
    ∀ {x y z : ℤ}, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) →
      a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 ≡ d * z ^ 2 [ZMOD M] →
      ∃ u v w z' : ℤ, (¬ (p : ℤ) ∣ u ∨ ¬ (p : ℤ) ∣ v ∨ ¬ (p : ℤ) ∣ w ∨ ¬ (p : ℤ) ∣ z') ∧
        a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z' ^ 2 [ZMOD M] ∧
        u * w ≡ v ^ 2 [ZMOD M] := by
  intro x y z hprim heq
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨x ^ 2, x * y, y ^ 2, z, ?_, ?_, ?_⟩
  · rcases hprim with hx | hy | hz
    · exact Or.inl fun hdvd ↦ hx (hp_int.dvd_of_dvd_pow hdvd)
    · exact Or.inr (Or.inr (Or.inl fun hdvd ↦ hy (hp_int.dvd_of_dvd_pow hdvd)))
    · exact Or.inr (Or.inr (Or.inr hz))
  · convert heq using 1; ring
  · exact (by ring : x ^ 2 * y ^ 2 = (x * y) ^ 2) ▸ Int.ModEq.refl _

/-- **Aitken–Lemmermeyer primitive modular equivalence modulo `p ^ k` (`k ≥ 2`)**: for squarefree
`d`, a prime `p`, and an exponent `k ≥ 2`, the quadric system
`a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z ^ 2 (mod p ^ k)`, `u * w ≡ v ^ 2 (mod p ^ k)` has a
`p`-primitive integer solution if and only if the quartic congruence
`a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 ≡ d * z ^ 2 (mod p ^ k)` has a `p`-primitive integer
solution. -/
theorem exists_prim_mod_pow_quartic_iff_quadric_system {a b c d : ℤ} {p k : ℕ}
    (hd : Squarefree d) (hp : p.Prime) (hk : 2 ≤ k) :
    (∃ u v w z : ℤ, (¬ (p : ℤ) ∣ u ∨ ¬ (p : ℤ) ∣ v ∨ ¬ (p : ℤ) ∣ w ∨ ¬ (p : ℤ) ∣ z) ∧
      a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z ^ 2 [ZMOD (p : ℤ) ^ k] ∧
      u * w ≡ v ^ 2 [ZMOD (p : ℤ) ^ k]) ↔
    (∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
      a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 ≡ d * z ^ 2 [ZMOD (p : ℤ) ^ k]) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · rintro ⟨u, v, w, z, hprim, heq, huw⟩
    by_cases hu : ¬ (p : ℤ) ∣ u
    · exact ⟨u, v, u * z, Or.inl hu, modEq_quartic_of_quadric_left heq huw⟩
    · push Not at hu
      by_cases hw : ¬ (p : ℤ) ∣ w
      · exact ⟨v, w, w * z, Or.inr (Or.inl hw), modEq_quartic_of_quadric_right heq huw⟩
      · push Not at hw
        exfalso
        have hp2_dvd_pk : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ k := pow_dvd_pow (p : ℤ) hk
        have hp_dvd_pk : (p : ℤ) ∣ (p : ℤ) ^ k :=
          dvd_trans (by simp [pow_two]) hp2_dvd_pk
        have hv : (p : ℤ) ∣ v := by
          have h1 : u * w ≡ v ^ 2 [ZMOD (p : ℤ)] := huw.of_dvd hp_dvd_pk
          have h2 : (p : ℤ) ∣ v ^ 2 - u * w := Int.modEq_iff_dvd.mp h1
          have h3 : (p : ℤ) ∣ v ^ 2 := (dvd_sub_left (dvd_mul_of_dvd_left hu w)).mp h2
          exact hp_int.dvd_of_dvd_pow h3
        have hz_not : ¬ (p : ℤ) ∣ z := by
          rcases hprim with h | h | h | h
          · exact absurd hu h
          · exact absurd hv h
          · exact absurd hw h
          · exact h
        have hp2_lhs : (p : ℤ) ^ 2 ∣ a * u ^ 2 + b * v ^ 2 + c * w ^ 2 := by
          refine dvd_add (dvd_add ?_ ?_) ?_
          · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu 2) a
          · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) b
          · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hw 2) c
        have hp2_sub : (p : ℤ) ^ 2 ∣ d * z ^ 2 - (a * u ^ 2 + b * v ^ 2 + c * w ^ 2) :=
          dvd_trans hp2_dvd_pk (Int.modEq_iff_dvd.mp heq)
        have hp2_dz2 : (p : ℤ) ^ 2 ∣ d * z ^ 2 := (dvd_sub_left hp2_lhs).mp hp2_sub
        have hcop : IsCoprime ((p : ℤ) ^ 2) (z ^ 2) :=
          (hp_int.coprime_iff_not_dvd.mpr hz_not).pow
        have hp2_d : (p : ℤ) * (p : ℤ) ∣ d := by
          rw [← pow_two]
          exact hcop.dvd_of_dvd_mul_right hp2_dz2
        exact hp_int.not_isUnit (hd (p : ℤ) hp2_d)
  · rintro ⟨x, y, z, hprim, heq⟩
    exact exists_prim_mod_quadric_of_quartic hp ((p : ℤ) ^ k) hprim heq

/-- **Aitken–Lemmermeyer primitive modular equivalence modulo `p` when `p ∤ d`**: for a prime `p`
not dividing `d`, the quadric system `a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z ^ 2 (mod p)`,
`u * w ≡ v ^ 2 (mod p)` has a `p`-primitive integer solution if and only if the quartic congruence
`a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 ≡ d * z ^ 2 (mod p)` has a `p`-primitive integer
solution. -/
theorem exists_prim_mod_quartic_iff_quadric_system_of_not_dvd {a b c d : ℤ} {p : ℕ}
    (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ d) :
    (∃ u v w z : ℤ, (¬ (p : ℤ) ∣ u ∨ ¬ (p : ℤ) ∣ v ∨ ¬ (p : ℤ) ∣ w ∨ ¬ (p : ℤ) ∣ z) ∧
      a * u ^ 2 + b * v ^ 2 + c * w ^ 2 ≡ d * z ^ 2 [ZMOD (p : ℤ)] ∧
      u * w ≡ v ^ 2 [ZMOD (p : ℤ)]) ↔
    (∃ x y z : ℤ, (¬ (p : ℤ) ∣ x ∨ ¬ (p : ℤ) ∣ y ∨ ¬ (p : ℤ) ∣ z) ∧
      a * x ^ 4 + b * x ^ 2 * y ^ 2 + c * y ^ 4 ≡ d * z ^ 2 [ZMOD (p : ℤ)]) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · rintro ⟨u, v, w, z, hprim, heq, huw⟩
    by_cases hu : ¬ (p : ℤ) ∣ u
    · exact ⟨u, v, u * z, Or.inl hu, modEq_quartic_of_quadric_left heq huw⟩
    · push Not at hu
      by_cases hw : ¬ (p : ℤ) ∣ w
      · exact ⟨v, w, w * z, Or.inr (Or.inl hw), modEq_quartic_of_quadric_right heq huw⟩
      · push Not at hw
        exfalso
        have hv : (p : ℤ) ∣ v := by
          have h2 : (p : ℤ) ∣ v ^ 2 - u * w := Int.modEq_iff_dvd.mp huw
          have h3 : (p : ℤ) ∣ v ^ 2 := (dvd_sub_left (dvd_mul_of_dvd_left hu w)).mp h2
          exact hp_int.dvd_of_dvd_pow h3
        have hz_not : ¬ (p : ℤ) ∣ z := by
          rcases hprim with h | h | h | h
          · exact absurd hu h
          · exact absurd hv h
          · exact absurd hw h
          · exact h
        have hp_lhs : (p : ℤ) ∣ a * u ^ 2 + b * v ^ 2 + c * w ^ 2 := by
          refine dvd_add (dvd_add ?_ ?_) ?_
          · exact dvd_mul_of_dvd_right (dvd_pow hu (by omega)) a
          · exact dvd_mul_of_dvd_right (dvd_pow hv (by omega)) b
          · exact dvd_mul_of_dvd_right (dvd_pow hw (by omega)) c
        have hp_sub : (p : ℤ) ∣ d * z ^ 2 - (a * u ^ 2 + b * v ^ 2 + c * w ^ 2) :=
          Int.modEq_iff_dvd.mp heq
        have hp_dz2 : (p : ℤ) ∣ d * z ^ 2 := (dvd_sub_left hp_lhs).mp hp_sub
        rcases hp_int.dvd_or_dvd hp_dz2 with hd_dvd | hz2_dvd
        · exact hpd hd_dvd
        · exact hz_not (hp_int.dvd_of_dvd_pow hz2_dvd)
  · rintro ⟨x, y, z, hprim, heq⟩
    exact exists_prim_mod_quadric_of_quartic hp (p : ℤ) hprim heq

end AitkenLemmermeyerReduction

/-! ### 3. Aitken–Lemmermeyer quadratic-reciprocity family and Lind–Reichardt counterexample -/

section QuadraticReciprocityFamily

private lemma exists_coprime_quartic_of_squarefree {q : ℕ} {d : ℤ} (hd : Squarefree d)
    {x₀ y₀ z₀ : ℤ} (hnz : x₀ ≠ 0 ∨ y₀ ≠ 0 ∨ z₀ ≠ 0)
    (heq₀ : x₀ ^ 4 - (q : ℤ) * y₀ ^ 4 = d * z₀ ^ 2) :
    ∃ x y z : ℤ, Int.gcd x y = 1 ∧ x ^ 4 - (q : ℤ) * y ^ 4 = d * z ^ 2 := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hxy_nz : x₀ ≠ 0 ∨ y₀ ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    have hz0 : z₀ = 0 := by
      have h0 : d * z₀ ^ 2 = 0 := by simpa using heq₀.symm
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hd0)
    rcases hnz with hx | hy | hz
    · exact hx rfl
    · exact hy rfl
    · exact hz hz0
  set g : ℕ := Int.gcd x₀ y₀
  have hg_pos : 0 < g := by
    rcases hxy_nz with hx | hy
    · exact Int.gcd_pos_of_ne_zero_left y₀ hx
    · exact Int.gcd_pos_of_ne_zero_right x₀ hy
  have hg_int_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hgx : (g : ℤ) ∣ x₀ := Int.gcd_dvd_left x₀ y₀
  have hgy : (g : ℤ) ∣ y₀ := Int.gcd_dvd_right x₀ y₀
  let x : ℤ := x₀ / (g : ℤ)
  let y : ℤ := y₀ / (g : ℤ)
  have hx₀ : x₀ = (g : ℤ) * x := (Int.mul_ediv_cancel' hgx).symm
  have hy₀ : y₀ = (g : ℤ) * y := (Int.mul_ediv_cancel' hgy).symm
  have hgcd : Int.gcd x y = 1 := by
    have hmul : g * Int.gcd x y = g * 1 := by
      calc g * Int.gcd x y = Int.gcd ((g : ℤ) * x) ((g : ℤ) * y) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = g := by rw [← hx₀, ← hy₀]
        _ = g * 1 := (mul_one g).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hg4_eq : (g : ℤ) ^ 4 * (x ^ 4 - (q : ℤ) * y ^ 4) = d * z₀ ^ 2 := by
    have heq₀' := heq₀
    rw [hx₀, hy₀] at heq₀'
    linear_combination heq₀'
  set u : ℕ := Int.gcd ((g ^ 2 : ℕ) : ℤ) z₀
  have hu_pos : 0 < u :=
    Int.gcd_pos_of_ne_zero_left z₀ (Nat.cast_ne_zero.mpr (pow_ne_zero 2 hg_pos.ne'))
  have hug : u ∣ g ^ 2 := Int.ofNat_dvd.mp (Int.gcd_dvd_left ((g ^ 2 : ℕ) : ℤ) z₀)
  have huz : (u : ℤ) ∣ z₀ := Int.gcd_dvd_right ((g ^ 2 : ℕ) : ℤ) z₀
  let a : ℕ := g ^ 2 / u
  let z : ℤ := z₀ / (u : ℤ)
  have hg2_eq : g ^ 2 = u * a := (Nat.mul_div_cancel' hug).symm
  have hz₀_eq : z₀ = (u : ℤ) * z := (Int.mul_ediv_cancel' huz).symm
  have hcop_az : IsCoprime (a : ℤ) z := by
    refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
    have hmul : u * Int.gcd (a : ℤ) z = u * 1 := by
      calc u * Int.gcd (a : ℤ) z = Int.gcd ((u : ℤ) * (a : ℤ)) ((u : ℤ) * z) := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
        _ = u := by
            have hcast : (u : ℤ) * (a : ℤ) = ((g ^ 2 : ℕ) : ℤ) := by exact_mod_cast hg2_eq.symm
            rw [hcast, ← hz₀_eq]
        _ = u * 1 := (mul_one u).symm
    exact Nat.eq_of_mul_eq_mul_left hu_pos hmul
  have ha_eq_one : a = 1 := by
    have hdvd1 : (u : ℤ) ^ 2 * (a : ℤ) ^ 2 ∣ (u : ℤ) ^ 2 * (d * z ^ 2) := by
      refine ⟨x ^ 4 - (q : ℤ) * y ^ 4, ?_⟩
      have hcast : (u : ℤ) * (a : ℤ) = (g : ℤ) ^ 2 := by exact_mod_cast hg2_eq.symm
      have hcast2 : (u : ℤ) ^ 2 * (a : ℤ) ^ 2 = (g : ℤ) ^ 4 := by
        calc (u : ℤ) ^ 2 * (a : ℤ) ^ 2 = ((u : ℤ) * (a : ℤ)) ^ 2 := by ring
          _ = ((g : ℤ) ^ 2) ^ 2 := by rw [hcast]
          _ = (g : ℤ) ^ 4 := by ring
      rw [hcast2]
      have hg4_eq' := hg4_eq
      rw [hz₀_eq] at hg4_eq'
      linear_combination -hg4_eq'
    have hu2_ne : (u : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hu_pos.ne')
    have hdvd2 : (a : ℤ) ^ 2 ∣ z ^ 2 * d := by
      rw [mul_comm]
      exact (mul_dvd_mul_iff_left hu2_ne).mp hdvd1
    have hdvd_d : (a : ℤ) * (a : ℤ) ∣ d := by
      rw [← pow_two]
      exact hcop_az.pow.dvd_of_dvd_mul_left hdvd2
    have hunit : IsUnit (a : ℤ) := hd (a : ℤ) hdvd_d
    exact Int.natAbs_natCast a ▸ Int.isUnit_iff_natAbs_eq.mp hunit
  have hg2_dvd_z₀ : (g : ℤ) ^ 2 = (u : ℤ) := by
    have : g ^ 2 = u := by rw [hg2_eq, ha_eq_one, mul_one]
    exact_mod_cast this
  refine ⟨x, y, z, hgcd, ?_⟩
  have hg4_ne : (g : ℤ) ^ 4 ≠ 0 := pow_ne_zero 4 hg_int_ne
  apply mul_left_cancel₀ hg4_ne
  rw [hg4_eq, hz₀_eq, ← hg2_dvd_z₀]
  ring

private lemma isSquare_natCast_of_forall_prime_dvd {R : Type*} [CommSemiring R] :
    ∀ {m : ℕ}, 0 < m → (∀ r : ℕ, r.Prime → r ∣ m → IsSquare (r : R)) → IsSquare (m : R) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hprime
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hgt1
    · exact Nat.cast_one (R := R) ▸ IsSquare.one
    · let r := m.minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hrm : r ∣ m := Nat.minFac_dvd m
      have hdiv_pos : 0 < m / r := Nat.div_pos (Nat.le_of_dvd hm hrm) hr.pos
      have hdiv_lt : m / r < m := Nat.div_lt_self hm hr.one_lt
      have hsq_r : IsSquare (r : R) := hprime r hr hrm
      have hsq_q : IsSquare ((m / r : ℕ) : R) :=
        ih (m / r) hdiv_lt hdiv_pos fun p hp hpd ↦
          hprime p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hrm))
      have hmul : (m : R) = (r : R) * ((m / r : ℕ) : R) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hrm]
      rw [hmul]
      exact hsq_r.mul hsq_q

/-- **Aitken–Lemmermeyer quadratic-reciprocity obstruction**: let `q` be a prime with
`q ≡ 1 (mod 16)` and let `d` be a squarefree integer such that `d` is a nonzero square modulo `q`,
`d` is not a fourth power modulo `q`, and `q` is a fourth power modulo every odd prime `p` dividing
`d`. Then the quartic Diophantine equation `x ^ 4 - q * y ^ 4 = d * z ^ 2` has no nontrivial
solution in `ℤ³`. -/
theorem not_exists_int_ne_zero_aitken_lemmermeyer {q : ℕ} {d : ℤ}
    (hq : q.Prime) (hq16 : q % 16 = 1) (hd : Squarefree d)
    (hd_sq : (d : ZMod q) ≠ 0 ∧ IsSquare (d : ZMod q))
    (hd_not_fourth : ¬ ∃ t : ZMod q, t ^ 4 = (d : ZMod q))
    (hodd_div : ∀ p : ℕ, p.Prime → Odd p → (p : ℤ) ∣ d → ∃ t : ZMod p, t ^ 4 = (q : ZMod p)) :
    ¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - (q : ℤ) * y ^ 4 = d * z ^ 2 := by
  let _ : Fact q.Prime := ⟨hq⟩
  rintro ⟨x₀, y₀, z₀, hnz₀, heq₀⟩
  obtain ⟨x, y, z, hgcd, heq⟩ := exists_coprime_quartic_of_squarefree hd hnz₀ heq₀
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqz : ¬ (q : ℤ) ∣ z := by
    intro hqz
    have hq2_rhs : (q : ℤ) ^ 2 ∣ d * z ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hqz 2) d
    rw [← heq] at hq2_rhs
    have hq_x4 : (q : ℤ) ∣ x ^ 4 := by
      have hq_lhs : (q : ℤ) ∣ x ^ 4 - (q : ℤ) * y ^ 4 :=
        dvd_trans (by simp [pow_two]) hq2_rhs
      exact (dvd_sub_left (dvd_mul_right (q : ℤ) (y ^ 4))).mp hq_lhs
    have hqx : (q : ℤ) ∣ x := hq_int.dvd_of_dvd_pow hq_x4
    have hq2_x4 : (q : ℤ) ^ 2 ∣ x ^ 4 :=
      dvd_trans (pow_dvd_pow (q : ℤ) (by omega : 2 ≤ 4)) (pow_dvd_pow_of_dvd hqx 4)
    have hq2_qy4 : (q : ℤ) ^ 2 ∣ (q : ℤ) * y ^ 4 :=
      (dvd_sub_right hq2_x4).mp hq2_rhs
    have hq_y4 : (q : ℤ) ∣ y ^ 4 := by
      rw [pow_two] at hq2_qy4
      exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hq.ne_zero)).mp hq2_qy4
    have hqy : (q : ℤ) ∣ y := hq_int.dvd_of_dvd_pow hq_y4
    have hq_gcd : q ∣ Int.gcd x y := Int.dvd_gcd hqx hqy
    rw [hgcd] at hq_gcd
    exact hq.not_dvd_one hq_gcd
  obtain ⟨hd_ne0, ⟨s, hs⟩⟩ := hd_sq
  have hs0 : s ≠ 0 := fun h0 ↦ hd_ne0 (by simp [hs, h0])
  set m : ℕ := z.natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (fun hz0 ↦ hqz (hz0 ▸ dvd_zero _))
  have hm_ne0 : (m : ZMod q) ≠ 0 := by
    intro hm0
    have hqm : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp hm0
    exact hqz (Int.natAbs_dvd_natAbs.mp (by simpa using hqm))
  have hmod_q : (x : ZMod q) ^ 4 = (d : ZMod q) * (m : ZMod q) ^ 2 := by
    have hz2 : z ^ 2 = (m : ℤ) ^ 2 := (Int.natAbs_sq z).symm
    have hcast : (((x ^ 4 - (q : ℤ) * y ^ 4 : ℤ) : ZMod q)) =
        (((d * (m : ℤ) ^ 2 : ℤ) : ZMod q)) := congrArg Int.cast (hz2 ▸ heq)
    push_cast at hcast
    simpa [ZMod.natCast_self] using hcast
  have hx_ne0 : (x : ZMod q) ≠ 0 := by
    intro hx0
    have h0 : (d : ZMod q) * (m : ZMod q) ^ 2 = 0 := by simpa [hx0] using hmod_q.symm
    exact (mul_eq_zero.mp h0).elim hd_ne0 (fun hm2 ↦ hm_ne0 (sq_eq_zero_iff.mp hm2))
  have hm_sq : IsSquare (m : ZMod q) := by
    refine isSquare_natCast_of_forall_prime_dvd hm_pos fun r hr hrm ↦ ?_
    have hrz : (r : ℤ) ∣ z := Int.ofNat_dvd_left.mpr hrm
    rcases hr.eq_two_or_odd with rfl | hr_odd_mod
    · exact (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inl (by omega))
    · let _ : Fact r.Prime := ⟨hr⟩
      have hr2 : r ≠ 2 := fun h2 ↦ by subst h2; omega
      have hr_odd : Odd r := Nat.odd_iff.mpr hr_odd_mod
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := r) (by omega) hr2]
      by_cases hrd : (r : ℤ) ∣ d
      · obtain ⟨t, ht⟩ := hodd_div r hr hr_odd hrd
        exact ⟨t ^ 2, by rw [← ht]; ring⟩
      · have hr_lhs : (r : ℤ) ∣ x ^ 4 - (q : ℤ) * y ^ 4 := by
          rw [heq]
          exact dvd_mul_of_dvd_right (dvd_pow hrz (by omega)) d
        have hmod_r : (x : ZMod r) ^ 4 = (q : ZMod r) * (y : ZMod r) ^ 4 := by
          have h0 : (((x ^ 4 - (q : ℤ) * y ^ 4 : ℤ) : ZMod r)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hr_lhs
          push_cast at h0
          exact sub_eq_zero.mp h0
        have hy_r_ne : (y : ZMod r) ≠ 0 := by
          intro hy0
          have hry : (r : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y r).mp hy0
          have hx4_0 : (x : ZMod r) ^ 4 = 0 := by simpa [hy0] using hmod_r
          have hx0_r : (x : ZMod r) = 0 := eq_zero_of_pow_eq_zero hx4_0
          have hrx : (r : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x r).mp hx0_r
          have hrgcd : r ∣ Int.gcd x y := Int.dvd_gcd hrx hry
          rw [hgcd] at hrgcd
          exact hr.not_dvd_one hrgcd
        have hy2_ne : (y : ZMod r) ^ 2 ≠ 0 := pow_ne_zero 2 hy_r_ne
        refine ⟨(x : ZMod r) ^ 2 * ((y : ZMod r) ^ 2)⁻¹, ?_⟩
        field_simp [hy2_ne]
        linear_combination -hmod_r
  have hm_euler : (m : ZMod q) ^ (q / 2) = 1 := (ZMod.euler_criterion q hm_ne0).mp hm_sq
  have hpow4 : ((x : ZMod q) ^ 4) ^ ((q - 1) / 4) = 1 := by
    rw [← pow_mul, show 4 * ((q - 1) / 4) = q - 1 by omega]
    simpa [ZMod.card q] using ZMod.pow_card_sub_one_eq_one hx_ne0
  have hs_euler : s ^ (q / 2) = 1 := by
    rw [hmod_q, hs, mul_pow, ← pow_two s, ← pow_mul, ← pow_mul,
      show 2 * ((q - 1) / 4) = q / 2 by omega, hm_euler, mul_one] at hpow4
    exact hpow4
  obtain ⟨t, ht⟩ := (ZMod.euler_criterion q hs0).mpr hs_euler
  exact hd_not_fourth ⟨t, by rw [hs, ht]; ring⟩

/-- **Lind–Reichardt global obstruction**: the quartic Diophantine equation
`x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2` has no nontrivial solution in `ℤ³`. -/
theorem not_exists_int_ne_zero_lind_reichardt :
    ¬ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2 := by
  refine not_exists_int_ne_zero_aitken_lemmermeyer (q := 17) (d := 2)
    (by norm_num) (by norm_num) Int.prime_two.squarefree ⟨by decide, ⟨6, by decide⟩⟩
    (by decide) ?_
  intro p hp hodd hpd
  have hp2 : p ∣ 2 := Int.ofNat_dvd.mp hpd
  have heq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst heq
  exact absurd hodd (by decide)

/-- **Real solvability of the Lind–Reichardt equation**: the quartic equation
`x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2` admits a nontrivial solution in `ℝ³`. -/
theorem exists_real_ne_zero_lind_reichardt :
    ∃ x y z : ℝ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ x ^ 4 - 17 * y ^ 4 = 2 * z ^ 2 := by
  refine ⟨2, 0, 2 * Real.sqrt 2, Or.inl (by norm_num), ?_⟩
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -8 * hsq

end QuadraticReciprocityFamily

end Papers.arxiv_0905_3346
