module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gekhtman, Michael Shapiro,
   Alexander Stolin, Alek Vainshtein, "Poisson structures compatible with the cluster algebra
   structure in Grassmannians", arXiv:0909.0361 (arXiv:0909.0361v1),
   https://arxiv.org/abs/0909.0361, DOI: https://doi.org/10.1007/s11005-012-0547-8. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_0909_0361.ClusterPoisson
public import PaperLib.RingTheory.Poisson.Basic.Product
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Toric Actions and Classification of Compatible Poisson Brackets

Formalizes Section 2.2 of Gekhtman, Shapiro, Stolin, and Vainshtein, `arXiv:0909.0361v1`
(`poisongrass2.tex`, lines 383–442), under standard Lean axioms.

## Main declarations
* `Papers.«arxiv-0909.0361».toricActCluster`, `toricActPolyEquiv`, `toricActFieldEquiv`,
  `mutWeightMatrix`, `wordWeightMatrix`, `ExtendsToToricClusterAction`
* `Papers.«arxiv-0909.0361».extendsToToricClusterAction_iff_mul_eq_zero`,
  `tauCluster_toricActCluster_row_eq_iff`,
  `kernel_extMatrixOfExchange_iff_exists_inv_submatrix_mul`, `canonicalKernelMatrix`
* `Papers.«arxiv-0909.0361».TorusCoord`, `torusCoordUnit`, `torusPoissonBracket`,
  `toricCoactionPoly`, `toricDeformedMatrix`, `toricDeformedBracket`
* `Papers.«arxiv-0909.0361».isPoissonAlgHom_toricCoactionPoly`,
  `eq_toricDeformedBracket_of_isPoissonAlgHom_coaction`,
  `isClusterCompatible_toricDeformedBracket`, `tauMatrix_toricDeformed_submatrix_frozen`,
  `isClusterCompatible_iff_exists_smul_add_toric`, `exists_smul_toricDeformedBracket_iff`,
  `exists_smul_toricDeformedBracket_of_isEmpty`
* `Papers.«arxiv-0909.0361».exists_toricBlock_inv_ne_transpose`,
  `exists_compatible_not_smul_toricDeformedBracket`

## Source correspondence
* `poisongrass2.tex`, lines 385–397 (Eq. (2.2)): toric action,
  `[GSV1, Lemma 2.3]` characterization $\widetilde{B} C = 0$, $\tau$-invariance, and kernel.
* `poisongrass2.tex`, lines 399–442 (Proposition 2.2): torus bracket $\{d_i, d_j\}_V$ and
  Proposition 2.2 (Poisson toric coaction, compatibility, $\tau$-block formula, classification).

## Formalization notes
* Line 436 prints $Z = Z_0 + U V U^{-1}$; conjugating by $B_\varkappa$ gives $Z = Z_0 + U V U^T$
  (`tauMatrix_toricDeformed_submatrix_frozen`), while $U V U^{-1}$ need not be skew-symmetric
  (`exists_toricBlock_inv_ne_transpose`).
* Lines 411–412 and 440–442 state every compatible bracket is $c \{\cdot, \cdot\}_V^{\mathcal{A}}$;
  for $n \ge 1$, $m \ge 2$, $\lambda_0 \ne 0$, pure-toric brackets ($\lambda = 0$, $Z \ne 0$) refute
  this (`exists_compatible_not_smul_toricDeformedBracket`). All compatible brackets have matrix
  $c \Omega_0 + C V C^T$ (`isClusterCompatible_iff_exists_smul_add_toric`), and equal
  $c \{\cdot, \cdot\}_V^{\mathcal{A}}$ iff $B = 0$ or $\lambda \ne 0$
  (`exists_smul_toricDeformedBracket_iff`).
-/

public section

namespace Papers.arxiv_0909_0361

open Matrix TensorProduct

section ToricActionAndLemma23

private lemma prod_zpow_sum_int {F I : Type*} [Field F] [Fintype I] {u : F} (hu : u ≠ 0)
    (f : I → ℤ) : (∏ i : I, u ^ f i) = u ^ (∑ i : I, f i) := by
  classical
  suffices ∀ s : Finset I, (∏ i ∈ s, u ^ f i) = u ^ (∑ i ∈ s, f i) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ s hi₀ ih => rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, ih, zpow_add₀ hu]

/-- Monomial scaling $(\mathbf{d}.\widetilde{\mathbf{x}})_i$ of `d : T → Fˣ` on `x : I → F`. -/
def toricActCluster {I T F : Type*} [Fintype T] [CommGroupWithZero F] (C : Matrix I T ℤ)
    (d : T → Fˣ) (x : I → F) (i : I) : F := x i * ∏ α : T, (d α : F) ^ C i α
theorem toricActCluster_def {I T F : Type*} [Fintype T] [CommGroupWithZero F] (C : Matrix I T ℤ)
    (d : T → Fˣ) (x : I → F) :
    toricActCluster C d x = fun i ↦ x i * ∏ α : T, (d α : F) ^ C i α := by rfl
@[simp, grind =] theorem toricActCluster_apply {I T F : Type*} [Fintype T] [CommGroupWithZero F]
    (C : Matrix I T ℤ) (d : T → Fˣ) (x : I → F) (i : I) :
    toricActCluster C d x i = x i * ∏ α : T, (d α : F) ^ C i α := by rfl

/-- Transformation of $\tau$-coordinates under `toricActCluster`. -/
theorem tauCluster_toricActCluster_apply {I T F : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    [Field F] (C : Matrix I T ℤ) (d : T → Fˣ) (x : I → F) (Bhat : Matrix I I ℤ) (κ : I → ℤ)
    (j : I) : tauCluster (toricActCluster C d x) Bhat κ j =
      tauCluster x Bhat κ j * ∏ α : T, (d α : F) ^ ((tauExponentMatrix Bhat κ * C) j α) := by
  let A := tauExponentMatrix Bhat κ
  have heach : ∀ i : I, (toricActCluster C d x i) ^ A j i =
      x i ^ A j i * ∏ α : T, (d α : F) ^ (A j i * C i α) := fun i ↦ by
    rw [toricActCluster_apply, mul_zpow, ← Finset.prod_zpow]
    exact congrArg (x i ^ A j i * ·) (Finset.prod_congr rfl fun α _ ↦ by rw [← zpow_mul, mul_comm])
  rw [tauCluster_apply, tauCluster_apply]; change (∏ i : I, (toricActCluster C d x i) ^ A j i) = _
  simp_rw [heach, Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ (α := I))]
  exact congrArg ((∏ i : I, x i ^ A j i) * ·) (Finset.prod_congr rfl fun α _ ↦ by
    rw [prod_zpow_sum_int (Units.ne_zero (d α)), Matrix.mul_apply])

private lemma tauExponent_mul_row_eq {M I T : Type*} [Fintype I] [DecidableEq I] {row : M ↪ I}
    {E : TauCeti.ExchangeMatrix row} {Bhat : Matrix I I ℤ}
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (C : Matrix I T ℤ) (k : M) (α : T) :
    (tauExponentMatrix Bhat κ * C) (row k) α = (extMatrixOfExchange E * C) k α := by
  simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : Matrix.diagonal κ (row k) i = 0 := by
    by_cases hi : row k = i; · subst hi; simp [hκ k]
    · exact Matrix.diagonal_apply_ne _ hi
  rw [tauExponentMatrix_apply, hd, add_zero, hExt k i]

/-- If $\widetilde{B} C = 0$, mutable $\tau$-coordinates are invariant under `toricActCluster`. -/
theorem tauCluster_toricActCluster_row_eq {M I T F : Type*} [Fintype I] [DecidableEq I]
    [Fintype T] [Field F] {row : M ↪ I} {E : TauCeti.ExchangeMatrix row} {C : Matrix I T ℤ}
    (hC : extMatrixOfExchange E * C = 0) {Bhat : Matrix I I ℤ}
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (d : T → Fˣ) (x : I → F) (k : M) :
    tauCluster (toricActCluster C d x) Bhat κ (row k) = tauCluster x Bhat κ (row k) := by
  rw [tauCluster_toricActCluster_apply]; simp [tauExponent_mul_row_eq hExt hκ C k, hC]

private lemma zpow_two_eq_one_imp_zero {K : Type*} [Field K] [CharZero K] {n : ℤ}
    (h : (2 : K) ^ n = 1) : n = 0 := by
  have hq : (2 : ℚ) ^ n = 1 := (RingHom.injective (Rat.castHom K)) <| by
    have hm := map_zpow₀ (Rat.castHom K) 2 n; simp only [map_ofNat] at hm
    exact hm.trans (by simpa using h)
  exact (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℚ) ≤ 2) (by norm_num)).mp hq

/-- Over a characteristic-zero field and nowhere-vanishing `x`, mutable $\tau$-coordinates are
torus-invariant iff $\widetilde{B} C = 0$. -/
theorem tauCluster_toricActCluster_row_eq_iff {K M I T : Type*} [Field K] [CharZero K]
    [Fintype I] [DecidableEq I] [Fintype T] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row)
    (C : Matrix I T ℤ) {Bhat : Matrix I I ℤ}
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) {x : I → K} (hx : ∀ i, x i ≠ 0) :
    (∀ (k : M) (d : T → Kˣ),
      tauCluster (toricActCluster C d x) Bhat κ (row k) = tauCluster x Bhat κ (row k)) ↔
      extMatrixOfExchange E * C = 0 := by
  refine ⟨fun hInv ↦ ?_, fun hC k d ↦ tauCluster_toricActCluster_row_eq hC hExt hκ d x k⟩
  classical
  ext k α₀; rw [Matrix.zero_apply]
  let d₀ : T → Kˣ := fun α ↦ if α = α₀ then Units.mk0 2 two_ne_zero else 1
  have htau := hInv k d₀
  rw [tauCluster_toricActCluster_apply, Finset.prod_eq_single α₀
    (fun α _ hα ↦ by simp [d₀, hα]) (by simp)] at htau
  simp only [d₀, ↓reduceIte, Units.val_mk0, tauExponent_mul_row_eq hExt hκ C k α₀] at htau
  exact zpow_two_eq_one_imp_zero
    (mul_left_cancel₀ (tauCluster_ne_zero hx Bhat κ (row k)) (htau.trans (mul_one _).symm))

section PolyAndFieldAct
variable {K I T : Type*} [Fintype T]

private def toricScale [CommRing K] (C : Matrix I T ℤ) (d : T → Kˣ) (i : I) : K :=
  Units.val (∏ α : T, d α ^ C i α)

private lemma toricScale_mul_inv [CommRing K] (C : Matrix I T ℤ) (d : T → Kˣ) (i : I) :
    toricScale C d i * toricScale C (fun α ↦ (d α)⁻¹) i = 1 := by
  dsimp [toricScale]; rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  rw [Finset.prod_eq_one fun α _ ↦ by rw [inv_zpow, mul_inv_cancel], Units.val_one]

/-- Polynomial algebra automorphism scaling each variable $X_i$ by its torus monomial weight. -/
noncomputable def toricActPolyEquiv [CommRing K] (C : Matrix I T ℤ) (d : T → Kˣ) :
    MvPolynomial I K ≃ₐ[K] MvPolynomial I K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i ↦ MvPolynomial.C (toricScale C d i) * MvPolynomial.X i)
    (MvPolynomial.aeval fun i ↦
      MvPolynomial.C (toricScale C (fun α ↦ (d α)⁻¹) i) * MvPolynomial.X i)
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_comm (toricScale C _ i), toricScale_mul_inv, map_one, one_mul])
    (MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul,
        toricScale_mul_inv, map_one, one_mul])
@[simp, grind =] theorem toricActPolyEquiv_X [CommRing K] (C : Matrix I T ℤ) (d : T → Kˣ) (i : I) :
    toricActPolyEquiv C d (MvPolynomial.X i) =
      MvPolynomial.C (Units.val (∏ α : T, d α ^ C i α)) * MvPolynomial.X i := by
  simp [toricActPolyEquiv, toricScale]

/-- Ambient-field `K`-algebra automorphism extending `toricActPolyEquiv C d`. -/
noncomputable def toricActFieldEquiv [Field K] (C : Matrix I T ℤ) (d : T → Kˣ) :
    AmbientField K I ≃ₐ[K] AmbientField K I :=
  IsFractionRing.algEquivOfAlgEquiv (toricActPolyEquiv C d)
theorem toricActFieldEquiv_def [Field K] (C : Matrix I T ℤ) (d : T → Kˣ) :
    toricActFieldEquiv C d = IsFractionRing.algEquivOfAlgEquiv (toricActPolyEquiv C d) := by rfl
@[simp, grind =] theorem toricActFieldEquiv_algebraMap [Field K] (C : Matrix I T ℤ) (d : T → Kˣ)
    (p : MvPolynomial I K) :
    toricActFieldEquiv C d (algebraMap (MvPolynomial I K) (AmbientField K I) p) =
      algebraMap (MvPolynomial I K) (AmbientField K I) (toricActPolyEquiv C d p) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap (toricActPolyEquiv C d) p
@[grind =] theorem toricActFieldEquiv_stdExtendedCluster [Field K] (C : Matrix I T ℤ)
    (d : T → Kˣ) (i : I) : toricActFieldEquiv C d (stdExtendedCluster K I i) =
      stdExtendedCluster K I i * algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ C i α) := by
  rw [stdExtendedCluster_apply, toricActFieldEquiv_algebraMap, toricActPolyEquiv_X, map_mul,
    ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
    show Units.val (∏ α : T, d α ^ C i α) = ∏ α : T, ((d α ^ C i α : Kˣ) : K) from
      map_prod (Units.coeHom K) _ Finset.univ, mul_comm]
  simp only [Units.val_zpow_eq_zpow_val]

end PolyAndFieldAct

/-- Mutated toric weight matrix $C' = E_{k,+} C$ in mutable direction `k`. -/
def mutWeightMatrix {M I T : Type*} [Fintype I] [DecidableEq I] (wB : Matrix M I ℤ)
    (row : M ↪ I) (k : M) (C : Matrix I T ℤ) : Matrix I T ℤ := mutColMatrix wB row k * C
theorem mutWeightMatrix_def {M I T : Type*} [Fintype I] [DecidableEq I] (wB : Matrix M I ℤ)
    (row : M ↪ I) (k : M) (C : Matrix I T ℤ) :
    mutWeightMatrix wB row k C = mutColMatrix wB row k * C := by rfl
@[simp, grind =] theorem mutWeightMatrix_apply {M I T : Type*} [Fintype I] [DecidableEq I]
    (wB : Matrix M I ℤ) (row : M ↪ I) (k : M) (C : Matrix I T ℤ) (i : I) (α : T) :
    mutWeightMatrix wB row k C i α = (mutColMatrix wB row k * C) i α := by rfl

/-- Iterated toric weight matrix along a mutation word `w : List M`. -/
def wordWeightMatrix {M I T : Type*} [Fintype I] [DecidableEq M] [DecidableEq I] {row : M ↪ I}
    (E : TauCeti.ExchangeMatrix row) : List M → Matrix I T ℤ → Matrix I T ℤ
  | [], C => C
  | k :: w, C => wordWeightMatrix (E.mutation k) w (mutWeightMatrix (extMatrixOfExchange E) row k C)
@[simp, grind =] theorem wordWeightMatrix_nil {M I T : Type*} [Fintype I] [DecidableEq M]
    [DecidableEq I] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row) (C : Matrix I T ℤ) :
    wordWeightMatrix E [] C = C := by rfl
@[simp, grind =] theorem wordWeightMatrix_cons {M I T : Type*} [Fintype I] [DecidableEq M]
    [DecidableEq I] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row) (k : M) (w : List M)
    (C : Matrix I T ℤ) : wordWeightMatrix E (k :: w) C =
      wordWeightMatrix (E.mutation k) w (mutWeightMatrix (extMatrixOfExchange E) row k C) := by rfl

/-- Extension property of Eq. (2.2): `toricActFieldEquiv C` scales every mutated extended cluster
by integer torus-monomials. -/
def ExtendsToToricClusterAction (K : Type*) [Field K] {M I T : Type*} [Fintype I] [Fintype T]
    [DecidableEq M] [DecidableEq I] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row)
    (C : Matrix I T ℤ) : Prop :=
  ∀ w : List M, ∃ C' : Matrix I T ℤ, ∀ (d : T → Kˣ) (i : I),
    toricActFieldEquiv C d (((stdExtendedSeed K row E).mutateWord w).x i) =
      ((stdExtendedSeed K row E).mutateWord w).x i *
        algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ C' i α)
theorem extendsToToricClusterAction_def (K : Type*) [Field K] {M I T : Type*} [Fintype I]
    [Fintype T] [DecidableEq M] [DecidableEq I] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row)
    (C : Matrix I T ℤ) : ExtendsToToricClusterAction K E C =
      ∀ w : List M, ∃ C' : Matrix I T ℤ, ∀ (d : T → Kˣ) (i : I),
        toricActFieldEquiv C d (((stdExtendedSeed K row E).mutateWord w).x i) =
          ((stdExtendedSeed K row E).mutateWord w).x i *
            algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ C' i α) := by rfl
@[simp, grind =] theorem extendsToToricClusterAction_iff (K : Type*) [Field K] {M I T : Type*}
    [Fintype I] [Fintype T] [DecidableEq M] [DecidableEq I] {row : M ↪ I}
    (E : TauCeti.ExchangeMatrix row) (C : Matrix I T ℤ) : ExtendsToToricClusterAction K E C ↔
      ∀ w : List M, ∃ C' : Matrix I T ℤ, ∀ (d : T → Kˣ) (i : I),
        toricActFieldEquiv C d (((stdExtendedSeed K row E).mutateWord w).x i) =
          ((stdExtendedSeed K row E).mutateWord w).x i *
            algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ C' i α) := by rfl

private lemma map_prod_pow_toric {K F I T : Type*} [Field K] [Field F] [Algebra K F] [Fintype I]
    [Fintype T] (φ : F →+* F) {u : I → F} (C : Matrix I T ℤ) (d : T → Kˣ)
    (hu : ∀ i, φ (u i) = u i * algebraMap K F (∏ α : T, (d α : K) ^ C i α)) (e : I → ℕ) :
    φ (∏ i : I, u i ^ e i) = (∏ i : I, u i ^ e i) *
      algebraMap K F (∏ α : T, (d α : K) ^ (∑ i : I, (e i : ℤ) * C i α)) := by
  rw [map_prod]; simp_rw [map_pow, hu, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
  refine congrArg ((∏ i : I, u i ^ e i) * algebraMap K F ·) ?_
  have heach : ∀ i : I, (∏ α : T, (d α : K) ^ C i α) ^ e i =
      ∏ α : T, (d α : K) ^ ((e i : ℤ) * C i α) := fun i ↦ by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun α _ ↦ by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
  simp_rw [heach]; rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun α _ ↦ prod_zpow_sum_int (Units.ne_zero (d α)) _

private lemma step_toricAct_mutate {K F M I T : Type*} [Field K] [Field F] [Algebra K F]
    [Finite M] [DecidableEq M] [Fintype I] [DecidableEq I] [Fintype T] {row : M ↪ I}
    (φ : F ≃ₐ[K] F) (s : ExtendedSeed row F) {C : Matrix I T ℤ} (d : T → Kˣ)
    (hC : extMatrixOfExchange s.E * C = 0)
    (hx : ∀ i : I, φ (s.x i) = s.x i * algebraMap K F (∏ α : T, (d α : K) ^ C i α)) (k : M) :
    let C' := mutWeightMatrix (extMatrixOfExchange s.E) row k C
    extMatrixOfExchange (s.E.mutation k) * C' = 0 ∧ ∀ i : I, φ ((s.mutate k).x i) =
      (s.mutate k).x i * algebraMap K F (∏ α : T, (d α : K) ^ C' i α) := by
  let _ := Fintype.ofFinite M; intro C'; let wB := extMatrixOfExchange s.E
  have hker' : extMatrixOfExchange (s.E.mutation k) * C' = 0 := by
    change extMatrixOfExchange (s.E.mutation k) * (mutColMatrix wB row k * C) = 0
    rw [extMatrixOfExchange_mutation_eq_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (mutColMatrix wB row k), mutColMatrix_mul_self, Matrix.one_mul]
    change mutRowMatrix wB row k * (extMatrixOfExchange s.E * C) = 0; rw [hC, Matrix.mul_zero]
  refine ⟨hker', fun i ↦ ?_⟩; by_cases hi : i = row k
  · subst hi; rw [ExtendedSeed.mutate_x_row_same, map_mul, map_inv₀, extExchangeBinomial_def,
      map_add]
    have hPos : φ (extPosMonomial s.x wB k) = extPosMonomial s.x wB k *
        algebraMap K F (∏ α : T, (d α : K) ^ (∑ j : I, (wB k j)⁺ * C j α)) := by
      simpa [extPosMonomial_def, Int.toNat_of_nonneg (posPart_nonneg _)] using
        map_prod_pow_toric φ.toAlgHom.toRingHom C d hx fun j ↦ (wB k j)⁺.toNat
    have hNeg : φ (extNegMonomial s.x wB k) = extNegMonomial s.x wB k *
        algebraMap K F (∏ α : T, (d α : K) ^ (∑ j : I, (wB k j)⁻ * C j α)) := by
      simpa [extNegMonomial_def, Int.toNat_of_nonneg (negPart_nonneg _)] using
        map_prod_pow_toric φ.toAlgHom.toRingHom C d hx fun j ↦ (wB k j)⁻.toNat
    have hexp_eq : ∀ α : T, (∑ j : I, (wB k j)⁻ * C j α) = ∑ j : I, (wB k j)⁺ * C j α := fun α ↦ by
      have h0 := congrFun (congrFun hC k) α; simp only [Matrix.zero_apply, Matrix.mul_apply] at h0
      have hd : (∑ j : I, (wB k j)⁺ * C j α) - ∑ j : I, (wB k j)⁻ * C j α =
          ∑ j : I, extMatrixOfExchange s.E k j * C j α := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [← sub_mul, posPart_sub_negPart]
      linarith
    simp_rw [hexp_eq] at hNeg
    have hrowC' : ∀ α : T, C' (row k) α = -C (row k) α + ∑ j : I, (wB k j)⁺ * C j α := fun α ↦ by
      change (mutColMatrix wB row k * C) (row k) α = _
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (row k)),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ (wB k j)⁺ * C j α) (Finset.mem_univ (row k))]
      have hkk : wB k (row k) = 0 := extMatrixOfExchange_row_self s.E k
      simp only [mutColMatrix_apply, ↓reduceIte, neg_one_mul, hkk, posPart_zero, zero_mul, zero_add]
      exact congrArg (-C (row k) α + ·) (Finset.sum_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hj).1 h).elim])
    have hsplit : (∏ α : T, (d α : K) ^ C' (row k) α) =
        (∏ α : T, (d α : K) ^ C (row k) α)⁻¹ * ∏ α : T, (d α : K) ^ (∑ j : I, (wB k j)⁺ * C j α) :=
      by
        rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl
          fun α _ ↦ by rw [hrowC' α, zpow_add₀ (Units.ne_zero (d α)), zpow_neg]
    change (φ (s.x (row k)))⁻¹ * (φ (extPosMonomial s.x wB k) + φ (extNegMonomial s.x wB k)) =
      (s.x (row k))⁻¹ * (extPosMonomial s.x wB k + extNegMonomial s.x wB k) * _
    rw [hx (row k), mul_inv, hPos, hNeg, hsplit, map_mul, map_inv₀]; ring
  · rw [ExtendedSeed.mutate_x_of_ne _ _ hi, hx i]
    have hC' : ∀ α : T, C' i α = C i α := fun α ↦ by
      change (mutColMatrix wB row k * C) i α = C i α
      rw [Matrix.mul_apply, Finset.sum_eq_single i (fun r _ hri ↦ by simp [hi, Ne.symm hri])
        (by simp)]; simp [hi]
    simp_rw [hC']

section WordAction
variable {K M I T : Type*} [Field K] [Finite M] [DecidableEq M] [Fintype I] [DecidableEq I]
  [Fintype T] {row : M ↪ I}

/-- Explicit monomial scaling formula along any mutation word when $\widetilde{B} C = 0$. -/
theorem toricActFieldEquiv_mutateWord_x {E : TauCeti.ExchangeMatrix row} {C : Matrix I T ℤ}
    (hC : extMatrixOfExchange E * C = 0) (w : List M) (d : T → Kˣ) (i : I) :
    toricActFieldEquiv C d (((stdExtendedSeed K row E).mutateWord w).x i) =
      ((stdExtendedSeed K row E).mutateWord w).x i *
        algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ wordWeightMatrix E w C i α) := by
  suffices ∀ (s : ExtendedSeed row (AmbientField K I)) (C₁ : Matrix I T ℤ),
      extMatrixOfExchange s.E * C₁ = 0 →
      (∀ j : I, toricActFieldEquiv C d (s.x j) =
        s.x j * algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ C₁ j α)) →
      ∀ (w : List M) (j : I), toricActFieldEquiv C d ((s.mutateWord w).x j) = (s.mutateWord w).x j *
        algebraMap K (AmbientField K I) (∏ α : T, (d α : K) ^ wordWeightMatrix s.E w C₁ j α) by
    simpa using this (stdExtendedSeed K row E) C (by simpa using hC)
      (fun j ↦ by simpa using toricActFieldEquiv_stdExtendedCluster C d j) w i
  intro s C₁ hC₁ hs w; induction w generalizing s C₁ with
  | nil => intro j; simpa using hs j
  | cons k w ih =>
    obtain ⟨hker', hs'⟩ := step_toricAct_mutate (toricActFieldEquiv C d) s d hC₁ hs k
    intro j; rw [ExtendedSeed.mutateWord_cons, wordWeightMatrix_cons]
    simpa using ih (s.mutate k) _ (by simpa using hker') hs' j

/-- When $\widetilde{B} C = 0$, `toricActFieldEquiv C d` preserves `clusterAlgebra`. -/
theorem clusterAlgebra_map_toricActFieldEquiv {E : TauCeti.ExchangeMatrix row} {C : Matrix I T ℤ}
    (hC : extMatrixOfExchange E * C = 0) (d : T → Kˣ) :
    ((stdExtendedSeed K row E).clusterAlgebra K).map (toricActFieldEquiv C d).toAlgHom =
      (stdExtendedSeed K row E).clusterAlgebra K := by
  have hle : ∀ d₀ : T → Kˣ,
      ((stdExtendedSeed K row E).clusterAlgebra K).map (toricActFieldEquiv C d₀).toAlgHom ≤
        (stdExtendedSeed K row E).clusterAlgebra K := fun d₀ ↦ by
    conv_lhs => rw [ExtendedSeed.clusterAlgebra_def]
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨z, hz, rfl⟩; rcases (ExtendedSeed.mem_clusterGenerators_iff _).mp hz with
      ⟨w, i, rfl⟩ | ⟨j, hj, rfl⟩
    · change toricActFieldEquiv C d₀ (((stdExtendedSeed K row E).mutateWord w).x i) ∈ _
      rw [toricActFieldEquiv_mutateWord_x hC w d₀ i]
      exact Subalgebra.mul_mem _ (ExtendedSeed.mutateWord_x_mem_clusterAlgebra K _ w i)
        (Subalgebra.algebraMap_mem _ _)
    · change toricActFieldEquiv C d₀ (((stdExtendedSeed K row E).x j)⁻¹) ∈ _
      have hinv := ExtendedSeed.inv_frozen_mem_clusterAlgebra K (stdExtendedSeed K row E) hj
      rw [stdExtendedSeed_x] at hinv ⊢
      rw [map_inv₀, toricActFieldEquiv_stdExtendedCluster, mul_inv, ← map_inv₀]
      exact Subalgebra.mul_mem _ hinv (Subalgebra.algebraMap_mem _ _)
  refine le_antisymm (hle d) fun z hz ↦ ?_
  have hsymm : (toricActFieldEquiv C d).symm = toricActFieldEquiv C (fun α ↦ (d α)⁻¹) := by
    rw [toricActFieldEquiv_def, IsFractionRing.algEquivOfAlgEquiv_symm]; rfl
  refine ⟨(toricActFieldEquiv C d).symm z, ?_, (toricActFieldEquiv C d).apply_symm_apply z⟩
  simpa [hsymm] using hle (fun α ↦ (d α)⁻¹) ⟨z, hz, rfl⟩

/-- Characterization of cluster-compatible toric actions: Eq. (2.2) extends to monomial actions on
all mutated clusters iff $\widetilde{B} C = 0$. -/
theorem extendsToToricClusterAction_iff_mul_eq_zero [CharZero K] (E : TauCeti.ExchangeMatrix row)
    (C : Matrix I T ℤ) : ExtendsToToricClusterAction K E C ↔ extMatrixOfExchange E * C = 0 := by
  refine ⟨fun hExt ↦ ?_, fun hC w ↦ ⟨wordWeightMatrix E w C, toricActFieldEquiv_mutateWord_x hC w⟩⟩
  classical
  by_contra hne
  obtain ⟨k, α₀, hkα₀⟩ : ∃ (k : M) (α₀ : T), (extMatrixOfExchange E * C) k α₀ ≠ 0 := by
    by_contra h; exact hne (Matrix.ext fun k α ↦ by push Not at h; exact h k α)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, extMatrixOfExchange E k i₀ ≠ 0 := by
    by_contra hAll; push Not at hAll; apply hkα₀
    rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hAll i, zero_mul]
  let wB := extMatrixOfExchange E; let x₀ := stdExtendedCluster K I
  obtain ⟨C', hC'⟩ := (extendsToToricClusterAction_iff K E C).mp hExt [k]
  let d₀ : T → Kˣ := fun α ↦ if α = α₀ then Units.mk0 2 two_ne_zero else 1
  have hd_prod : ∀ m : T → ℤ, (∏ α : T, (d₀ α : K) ^ m α) = (2 : K) ^ m α₀ := fun m ↦ by
    rw [Finset.prod_eq_single α₀ (fun α _ hα ↦ by simp [d₀, hα]) (by simp)]; simp [d₀]
  let ePos : ℤ := ∑ i : I, (wB k i)⁺ * C i α₀; let eNeg : ℤ := ∑ i : I, (wB k i)⁻ * C i α₀
  have hMonAct : ∀ f : I → ℤ, (∀ j, 0 ≤ f j) →
      toricActFieldEquiv C d₀ (∏ j : I, x₀ j ^ (f j).toNat) =
        (∏ j : I, x₀ j ^ (f j).toNat) * algebraMap K _ ((2 : K) ^ ∑ j : I, f j * C j α₀) :=
    fun f hf ↦ by
      have hm := map_prod_pow_toric (toricActFieldEquiv C d₀).toAlgHom.toRingHom C d₀
        (toricActFieldEquiv_stdExtendedCluster C d₀) fun j ↦ (f j).toNat
      change toricActFieldEquiv C d₀ _ = _ at hm
      simpa only [Int.toNat_of_nonneg (hf _), hd_prod] using hm
  have hStep := hC' d₀ (row k)
  rw [ExtendedSeed.mutateWord_singleton, ExtendedSeed.mutate_x_row_same, stdExtendedSeed_x,
    stdExtendedSeed_E, hd_prod, map_mul, map_inv₀, toricActFieldEquiv_stdExtendedCluster, hd_prod,
    extExchangeBinomial_def, extPosMonomial_def, extNegMonomial_def, map_add] at hStep
  change (x₀ (row k) * algebraMap K _ ((2 : K) ^ C (row k) α₀))⁻¹ *
      (toricActFieldEquiv C d₀ (∏ j, x₀ j ^ (wB k j)⁺.toNat) +
        toricActFieldEquiv C d₀ (∏ j, x₀ j ^ (wB k j)⁻.toNat)) =
      (x₀ (row k))⁻¹ * ((∏ j, x₀ j ^ (wB k j)⁺.toNat) + ∏ j, x₀ j ^ (wB k j)⁻.toNat) *
        algebraMap K _ ((2 : K) ^ C' (row k) α₀) at hStep
  rw [hMonAct _ fun _ ↦ posPart_nonneg _, hMonAct _ fun _ ↦ negPart_nonneg _, mul_inv] at hStep
  let c₁ : K := ((2 : K) ^ C (row k) α₀)⁻¹ * (2 : K) ^ ePos
  let c₂ : K := ((2 : K) ^ C (row k) α₀)⁻¹ * (2 : K) ^ eNeg
  let c₃ : K := (2 : K) ^ C' (row k) α₀
  have hPoly :
      MvPolynomial.C c₁ * (∏ j : I, (MvPolynomial.X j : MvPolynomial I K) ^ (wB k j)⁺.toNat) +
        MvPolynomial.C c₂ * (∏ j : I, (MvPolynomial.X j : MvPolynomial I K) ^ (wB k j)⁻.toNat) =
      MvPolynomial.C c₃ * ((∏ j : I, (MvPolynomial.X j : MvPolynomial I K) ^ (wB k j)⁺.toNat) +
        ∏ j : I, (MvPolynomial.X j : MvPolynomial I K) ^ (wB k j)⁻.toNat) := by
    apply IsFractionRing.injective (MvPolynomial I K) (AmbientField K I)
    have hCancel : algebraMap K _ c₁ * (∏ j, x₀ j ^ (wB k j)⁺.toNat) +
        algebraMap K _ c₂ * (∏ j, x₀ j ^ (wB k j)⁻.toNat) =
        algebraMap K _ c₃ * ((∏ j, x₀ j ^ (wB k j)⁺.toNat) + ∏ j, x₀ j ^ (wB k j)⁻.toNat) := by
      apply mul_left_cancel₀ (inv_ne_zero (stdExtendedCluster_ne_zero (K := K) (row k)))
      simp only [c₁, c₂, c₃, ePos, eNeg, map_mul, map_inv₀]; linear_combination hStep
    have hsc : ∀ r : K, algebraMap K (AmbientField K I) r =
        algebraMap (MvPolynomial I K) (AmbientField K I) (MvPolynomial.C r) := fun r ↦ by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simpa [x₀, stdExtendedCluster_apply, ← hsc, map_add, map_mul, map_prod, map_pow] using hCancel
  let ev (t : K) : MvPolynomial I K →ₐ[K] K := MvPolynomial.aeval fun i ↦ if i = i₀ then t else 1
  have hev : ∀ (t : K) (g : I → ℕ), ev t (∏ j : I, MvPolynomial.X j ^ g j) = t ^ g i₀ :=
    fun t g ↦ by
      rw [map_prod, Finset.prod_eq_single i₀ (fun j _ hj ↦ by simp [ev, hj]) (by simp)]; simp [ev]
  have h1 := congrArg (ev 1) hPoly; have h2 := congrArg (ev 2) hPoly
  simp only [map_add, map_mul, ev, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    hev, one_pow, mul_one] at h1 h2
  have hfac : (c₁ - c₃) * ((2 : K) ^ (wB k i₀)⁺.toNat - (2 : K) ^ (wB k i₀)⁻.toNat) = 0 := by
    linear_combination h2 - (2 : K) ^ (wB k i₀)⁻.toNat * h1
  have hpow_ne : (2 : K) ^ (wB k i₀)⁺.toNat - (2 : K) ^ (wB k i₀)⁻.toNat ≠ 0 := fun hp0 ↦ hi₀ <| by
    have hz : (2 : K) ^ (wB k i₀) = 1 := by
      rw [← posPart_sub_negPart (wB k i₀), zpow_sub₀ two_ne_zero,
        ← Int.toNat_of_nonneg (posPart_nonneg _), ← Int.toNat_of_nonneg (negPart_nonneg _),
        zpow_natCast, zpow_natCast, sub_eq_zero.mp hp0, div_self (pow_ne_zero _ two_ne_zero)]
    exact zpow_two_eq_one_imp_zero hz
  have hc₁ : c₁ = c₃ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpow_ne)
  have hc₁₂ : c₁ = c₂ := by linear_combination 2 * hc₁ - h1
  have h2eq : (2 : K) ^ (ePos - eNeg) = 1 := by
    have heqPow := mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ two_ne_zero)) hc₁₂
    rw [zpow_sub₀ two_ne_zero, heqPow, div_self (zpow_ne_zero _ two_ne_zero)]
  have hmul_eq : (extMatrixOfExchange E * C) k α₀ = ePos - eNeg := by
    simp only [ePos, eNeg, wB, ← Finset.sum_sub_distrib, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_mul, posPart_sub_negPart]
  exact hkα₀ (hmul_eq.trans (zpow_two_eq_one_imp_zero h2eq))

end WordAction

/-- Decidable subtype of frozen (stable) indices `{i : I // i ∉ Finset.univ.image row}`. -/
abbrev FrozenIndex {M I : Type*} [Fintype M] [DecidableEq I] (row : M ↪ I) : Type _ :=
  {i : I // i ∉ Finset.univ.image row}

/-- Canonical embedding of `FrozenIndex row` into `I`. -/
def frozenEmb {M I : Type*} [Fintype M] [DecidableEq I] (row : M ↪ I) : FrozenIndex row ↪ I :=
  Function.Embedding.subtype _
@[simp, grind =] theorem frozenEmb_apply {M I : Type*} [Fintype M] [DecidableEq I] (row : M ↪ I)
    (s : FrozenIndex row) : frozenEmb row s = s.1 := by rfl

private lemma mul_inv_submatrix_eq {K I S : Type*} [Field K] [Fintype I] [DecidableEq I]
    [Fintype S] {A : Matrix I I K} (hA : IsUnit A.det) (stEmb : S ↪ I) (U : Matrix S S K) :
    A * (A⁻¹.submatrix id stEmb * U) =
      (Matrix.of fun i s' ↦ if i = stEmb s' then (1 : K) else 0) * U := by
  let P : Matrix I S K := Matrix.of fun i s' ↦ if i = stEmb s' then 1 else 0
  have hP : A⁻¹ * P = A⁻¹.submatrix id stEmb := by
    ext j s; rw [Matrix.mul_apply, Finset.sum_eq_single (stEmb s) (fun i _ hi ↦ by simp [P, hi])
      (by simp)]; simp [P]
  rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]

/-- Full-rank kernel parametrization: for invertible $B_\varkappa$ and complementary frozen
embedding `stEmb : S ↪ I`, `CK : Matrix I S K` satisfies $\widetilde{B} C_K = 0$ with linearly
independent columns iff $C_K = B_\varkappa^{-1}(I, S) U$ for an invertible $U$. -/
theorem kernel_extMatrixOfExchange_iff_exists_inv_submatrix_mul {K M I S : Type*} [Field K]
    [CharZero K] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] {row : M ↪ I}
    (stEmb : S ↪ I) (hDisj : Disjoint (Set.range row) (Set.range stEmb))
    (hCover : ∀ i : I, i ∈ Set.range row ∨ i ∈ Set.range stEmb)
    (E : TauCeti.ExchangeMatrix row) {Bhat : Matrix I I ℤ}
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0)
    (CK : Matrix I S K) :
    let BK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
    let wBK := (extMatrixOfExchange E).map (Int.cast : ℤ → K)
    (wBK * CK = 0 ∧ LinearIndependent K (fun s : S ↦ fun i : I ↦ CK i s)) ↔
      ∃ U : Matrix S S K, IsUnit U.det ∧ CK = BK⁻¹.submatrix id stEmb * U := by
  intro BK wBK
  have hBK_det : IsUnit BK.det := IsUnit.mk0 _ (by
    rw [show BK.det = ((tauExponentMatrix Bhat κ).det : K) from
      (RingHom.map_det (Int.castRingHom K) _).symm]
    exact Int.cast_ne_zero.mpr hDet)
  have hBK_row : ∀ (k : M) (i : I), BK (row k) i = wBK k i := fun k i ↦ by
    have hd : Matrix.diagonal κ (row k) i = 0 := by
      by_cases hi : row k = i; · subst hi; simp [hκ k]
      · exact Matrix.diagonal_apply_ne _ hi
    simp [BK, wBK, tauExponentMatrix_apply, hd, hExt k i]
  let P : Matrix I S K := Matrix.of fun i s ↦ if i = stEmb s then 1 else 0
  constructor
  · rintro ⟨hker, hli⟩
    let U : Matrix S S K := (BK * CK).submatrix stEmb id
    have hBKC : BK * CK = P * U := by
      ext i s₀; rcases hCover i with ⟨k, rfl⟩ | ⟨s₁, rfl⟩
      · have hL : (BK * CK) (row k) s₀ = 0 := by
          simpa [Matrix.mul_apply, hBK_row] using congrFun (congrFun hker k) s₀
        have hR : (P * U) (row k) s₀ = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun s _ ↦ by
            simp [P, show row k ≠ stEmb s from
              fun h ↦ Set.disjoint_left.mp hDisj ⟨k, rfl⟩ ⟨s, h.symm⟩]
        rw [hL, hR]
      · symm; rw [Matrix.mul_apply, Finset.sum_eq_single s₁
          (fun s _ hs ↦ by simp [P, stEmb.injective.ne hs.symm]) (by simp)]; simp [P, U]
    have hCK_eq : CK = BK⁻¹.submatrix id stEmb * U := by
      have hm := mul_inv_submatrix_eq hBK_det stEmb U
      calc CK = BK⁻¹ * (BK * CK) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBK_det,
              Matrix.one_mul]
        _ = BK⁻¹ * (BK * (BK⁻¹.submatrix id stEmb * U)) := by rw [hBKC, hm]
        _ = BK⁻¹.submatrix id stEmb * U := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hBK_det, Matrix.one_mul]
    refine ⟨U, ?_, hCK_eq⟩
    by_contra hnu
    have hUdet0 : U.det = 0 := by by_contra h0; exact hnu (IsUnit.mk0 _ h0)
    obtain ⟨v, hv_ne, hUv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := U)).mpr hUdet0
    have hCKv : CK *ᵥ v = 0 := by rw [hCK_eq, ← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero]
    have hrel : ∑ s : S, v s • (fun i : I ↦ CK i s) = 0 := funext fun i ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.mulVec,
        dotProduct] using congrFun hCKv i
    exact hv_ne (funext fun s ↦ Fintype.linearIndependent_iff.mp hli v hrel s)
  · rintro ⟨U, hU_det, rfl⟩
    have hBKC : BK * (BK⁻¹.submatrix id stEmb * U) = P * U := mul_inv_submatrix_eq hBK_det stEmb U
    refine ⟨Matrix.ext fun k s ↦ ?_, Fintype.linearIndependent_iff.mpr fun v hv s₀ ↦ ?_⟩
    · have hrow : (BK * (BK⁻¹.submatrix id stEmb * U)) (row k) s =
          (wBK * (BK⁻¹.submatrix id stEmb * U)) k s := by simp [Matrix.mul_apply, hBK_row]
      rw [← hrow, hBKC, Matrix.mul_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun s' _ ↦ by
        simp [P, show row k ≠ stEmb s' from
          fun h ↦ Set.disjoint_left.mp hDisj ⟨k, rfl⟩ ⟨s', h.symm⟩]
    · have hPUv : (P * U) *ᵥ v = 0 := by
        rw [← hBKC, ← Matrix.mulVec_mulVec]
        have hCKv : (BK⁻¹.submatrix id stEmb * U) *ᵥ v = 0 := by
          ext i; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Matrix.mulVec,
            dotProduct] using congrFun hv i
        rw [hCKv, Matrix.mulVec_zero]
      have hUv : U *ᵥ v = 0 := by
        ext s; have hs := congrFun hPUv (stEmb s); rw [← Matrix.mulVec_mulVec] at hs
        simpa [Matrix.mulVec, dotProduct, P, stEmb.injective.eq_iff] using hs
      have h0 : v = 0 := by
        calc v = (U⁻¹ * U) *ᵥ v := by rw [Matrix.nonsing_inv_mul _ hU_det, Matrix.one_mulVec]
          _ = 0 := by rw [← Matrix.mulVec_mulVec, hUv, Matrix.mulVec_zero]
      exact congrFun h0 s₀

/-- Canonical integral kernel matrix $C = \mathrm{adj}(B_\varkappa)(I, I \setminus M)$. -/
def canonicalKernelMatrix {M I : Type*} [Fintype M] [Fintype I] [DecidableEq I]
    (Bhat : Matrix I I ℤ) (κ : I → ℤ) (row : M ↪ I) : Matrix I (FrozenIndex row) ℤ :=
  (tauExponentMatrix Bhat κ).adjugate.submatrix id (frozenEmb row)

/-- When $\det B_\varkappa \ne 0$, `canonicalKernelMatrix Bhat κ row` annihilates $\widetilde{B}$
and has linearly independent columns over `K`. -/
theorem extMatrixOfExchange_mul_canonicalKernelMatrix {K M I : Type*} [Field K] [CharZero K]
    [Fintype M] [Fintype I] [DecidableEq I] {row : M ↪ I} (E : TauCeti.ExchangeMatrix row)
    {Bhat : Matrix I I ℤ} (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j)
    {κ : I → ℤ} (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0) :
    extMatrixOfExchange E * canonicalKernelMatrix Bhat κ row = 0 ∧
      LinearIndependent K (fun s : FrozenIndex row ↦ fun i : I ↦
        (canonicalKernelMatrix Bhat κ row i s : K)) := by
  have hprod : ∀ (i : I) (s : FrozenIndex row),
      (tauExponentMatrix Bhat κ * canonicalKernelMatrix Bhat κ row) i s =
        if i = s.1 then (tauExponentMatrix Bhat κ).det else 0 := fun i s ↦ by
    simpa [canonicalKernelMatrix, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.mul_adjugate (tauExponentMatrix Bhat κ)) i) s.1
  refine ⟨Matrix.ext fun k s ↦ ?_, Fintype.linearIndependent_iff.mpr fun v hv s₀ ↦ ?_⟩
  · rw [Matrix.zero_apply, ← tauExponent_mul_row_eq hExt hκ _ k s, hprod]
    exact ite_eq_right_iff.mpr fun h ↦ (s.2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩)).elim
  · have hmul : ∑ s : FrozenIndex row, v s *
        (((tauExponentMatrix Bhat κ * canonicalKernelMatrix Bhat κ row) s₀.1 s : ℤ) : K) = 0 := by
      simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := congrFun hv j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      have hpull : (∑ x : FrozenIndex row, v x * ((tauExponentMatrix Bhat κ s₀.1 j : K) *
          (canonicalKernelMatrix Bhat κ row j x : K))) = (tauExponentMatrix Bhat κ s₀.1 j : K) *
            ∑ x : FrozenIndex row, v x * (canonicalKernelMatrix Bhat κ row j x : K) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull, hj, mul_zero]
    rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ by
        simp [hprod s₀.1 s, show s₀.1 ≠ s.1 from fun h ↦ hs (Subtype.ext h.symm)])
      (by simp)] at hmul
    simp only [hprod s₀.1 s₀, ↓reduceIte] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (Int.cast_ne_zero.mpr hDet)

end ToricActionAndLemma23

section TorusPoissonAndCoaction

/-- Product $\prod_{\alpha \in T} X_\alpha$ inverted to form the algebraic torus coordinate ring. -/
noncomputable def torusProdX (K T : Type*) [CommSemiring K] [Fintype T] : MvPolynomial T K :=
  ∏ α : T, MvPolynomial.X α

/-- Coordinate ring $K[d_\alpha^{\pm 1} : \alpha \in T]$ of the algebraic torus $(K^\times)^T$. -/
abbrev TorusCoord (K T : Type*) [CommRing K] [Fintype T] : Type _ :=
  Localization.Away (torusProdX K T)

/-- Coordinate unit $d_\alpha \in \mathrm{TorusCoord}(K, T)^\times$ for $\alpha \in T$. -/
noncomputable def torusCoordUnit (K T : Type*) [CommRing K] [Fintype T] (α : T) :
    (TorusCoord K T)ˣ := by
  classical
  let rest : TorusCoord K T := algebraMap (MvPolynomial T K) (TorusCoord K T)
    (∏ β ∈ Finset.univ.erase α, MvPolynomial.X β) *
    IsLocalization.Away.invSelf (torusProdX K T) (S := TorusCoord K T)
  have hmul : algebraMap (MvPolynomial T K) (TorusCoord K T) (MvPolynomial.X α) * rest = 1 := by
    dsimp [rest]; rw [← mul_assoc, ← map_mul,
      Finset.mul_prod_erase Finset.univ MvPolynomial.X (Finset.mem_univ α)]
    exact IsLocalization.Away.mul_invSelf (torusProdX K T)
  exact ⟨algebraMap (MvPolynomial T K) (TorusCoord K T) (MvPolynomial.X α), rest, hmul,
    by rw [mul_comm]; exact hmul⟩
@[simp, grind =] theorem val_torusCoordUnit (K T : Type*) [CommRing K] [Fintype T] (α : T) :
    ((torusCoordUnit K T α : (TorusCoord K T)ˣ) : TorusCoord K T) =
      algebraMap (MvPolynomial T K) (TorusCoord K T) (MvPolynomial.X α) := by rfl

/-- Laurent torus monomial $\prod_\alpha d_\alpha^{C_{i\alpha}}$ in `(TorusCoord K T)ˣ`. -/
noncomputable def torusMonomial (K : Type*) [CommRing K] {I T : Type*} [Fintype T]
    (C : Matrix I T ℤ) (i : I) : (TorusCoord K T)ˣ := ∏ α : T, torusCoordUnit K T α ^ C i α

section TorusBracketDefs
variable {K I T : Type*} [Fintype T]

/-- Localized log-canonical Poisson bracket $\{d_\alpha, d_\beta\}_V$ on `TorusCoord K T`. -/
noncomputable def torusPoissonBracket [Field K] [CharZero K] (V : Matrix T T K) (hV : Vᵀ = -V) :
    TorusCoord K T →ₗ[K] TorusCoord K T →ₗ[K] TorusCoord K T :=
  ((isPoissonBracket_logCanonicalPolyBracket_iff V).mpr hV).localization
    (Submonoid.powers (torusProdX K T)) (TorusCoord K T)
theorem torusPoissonBracket_def [Field K] [CharZero K] (V : Matrix T T K) (hV : Vᵀ = -V) :
    torusPoissonBracket V hV =
      ((isPoissonBracket_logCanonicalPolyBracket_iff V).mpr hV).localization
        (Submonoid.powers (torusProdX K T)) (TorusCoord K T) := by rfl

theorem isPoissonBracket_torusPoissonBracket [Field K] [CharZero K] (V : Matrix T T K)
    (hV : Vᵀ = -V) : (torusPoissonBracket V hV).IsPoissonBracket := by
  rw [torusPoissonBracket_def]; exact LinearMap.IsPoissonBracket.isPoissonBracket_localization _ _ _

theorem isLogCanonicalOn_torusPoissonBracket [Field K] [CharZero K] (V : Matrix T T K)
    (hV : Vᵀ = -V) : IsLogCanonicalOn (torusPoissonBracket V hV)
      (fun α : T ↦ (torusCoordUnit K T α : TorusCoord K T)) V :=
  (isLogCanonicalOn_iff _ _ _).mpr fun α β ↦ by
    rw [val_torusCoordUnit, val_torusCoordUnit, torusPoissonBracket_def,
      LinearMap.IsPoissonBracket.localization_algebraMap, logCanonicalPolyBracket_X_X,
      map_mul, map_mul, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

/-- Algebraic coaction `MvPolynomial I K →ₐ[K] TorusCoord K T ⊗[K] MvPolynomial I K`. -/
noncomputable def toricCoactionPoly [CommRing K] (C : Matrix I T ℤ) :
    MvPolynomial I K →ₐ[K] TorusCoord K T ⊗[K] MvPolynomial I K :=
  MvPolynomial.aeval fun i ↦ (torusMonomial K C i : TorusCoord K T) ⊗ₜ[K] MvPolynomial.X i
theorem toricCoactionPoly_def [CommRing K] (C : Matrix I T ℤ) : toricCoactionPoly C =
    MvPolynomial.aeval fun i ↦ (torusMonomial K C i : TorusCoord K T) ⊗ₜ[K] MvPolynomial.X i := by
  rfl
@[simp, grind =] theorem toricCoactionPoly_X [CommRing K] (C : Matrix I T ℤ) (i : I) :
    toricCoactionPoly C (MvPolynomial.X i) =
      (torusMonomial K C i : TorusCoord K T) ⊗ₜ[K] MvPolynomial.X i := MvPolynomial.aeval_X _ i

/-- Deformed log-canonical coefficient matrix $\Omega_0 + C V C^T$. -/
def toricDeformedMatrix [CommRing K] (Ω₀ : Matrix I I K) (C : Matrix I T ℤ) (V : Matrix T T K) :
    Matrix I I K := Ω₀ + C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ
theorem toricDeformedMatrix_def [CommRing K] (Ω₀ : Matrix I I K) (C : Matrix I T ℤ)
    (V : Matrix T T K) : toricDeformedMatrix Ω₀ C V =
      Ω₀ + C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ := by rfl
@[simp, grind =] theorem toricDeformedMatrix_apply [CommRing K] (Ω₀ : Matrix I I K)
    (C : Matrix I T ℤ) (V : Matrix T T K) (i j : I) : toricDeformedMatrix Ω₀ C V i j =
      Ω₀ i j + (C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ) i j := by rfl

theorem toricDeformedMatrix_transpose_eq_neg [CommRing K] {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀)
    (C : Matrix I T ℤ) {V : Matrix T T K} (hV : Vᵀ = -V) :
    (toricDeformedMatrix Ω₀ C V)ᵀ = -toricDeformedMatrix Ω₀ C V := by
  rw [toricDeformedMatrix_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_mul, hΩ₀, hV]
  simp [Matrix.mul_assoc, neg_add_rev, add_comm]

/-- Torus-deformed Poisson bracket $\{\cdot, \cdot\}_V^{\mathcal{A}}$ on `AmbientField K I`. -/
noncomputable def toricDeformedBracket [Field K] [CharZero K] (Ω₀ : Matrix I I K)
    (hΩ₀ : Ω₀ᵀ = -Ω₀) (C : Matrix I T ℤ) (V : Matrix T T K) (hV : Vᵀ = -V) :
    AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I :=
  logCanonicalRatBracket (toricDeformedMatrix Ω₀ C V)
    (toricDeformedMatrix_transpose_eq_neg hΩ₀ C hV)
theorem toricDeformedBracket_def [Field K] [CharZero K] (Ω₀ : Matrix I I K) (hΩ₀ : Ω₀ᵀ = -Ω₀)
    (C : Matrix I T ℤ) (V : Matrix T T K) (hV : Vᵀ = -V) : toricDeformedBracket Ω₀ hΩ₀ C V hV =
      logCanonicalRatBracket (toricDeformedMatrix Ω₀ C V)
        (toricDeformedMatrix_transpose_eq_neg hΩ₀ C hV) := by rfl

end TorusBracketDefs

private lemma derivation_unit_zpow {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (u : Rˣ) (m : ℤ) :
    D ((u ^ m : Rˣ) : R) = (m : R) * ((u ^ m : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * D u := by
  have hnat : ∀ n : ℕ, D ((u ^ n : Rˣ) : R) =
      (n : R) * ((u ^ n : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * D u := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hleib := D.leibniz ((u ^ n : Rˣ) : R) u; simp only [smul_eq_mul] at hleib
      rw [pow_succ, Units.val_mul, hleib, ih, Nat.cast_succ]
      linear_combination -((u ^ n : Rˣ) : R) * D u * Units.mul_inv u
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]; set w : Rˣ := u ^ (n + 1)
    have hleib := D.leibniz (w : R) ((w⁻¹ : Rˣ) : R); simp only [smul_eq_mul] at hleib
    have h0 : (w : R) * D ((w⁻¹ : Rˣ) : R) + ((w⁻¹ : Rˣ) : R) * D w = 0 :=
      hleib.symm.trans (by rw [Units.mul_inv, D.map_one_eq_zero])
    have hinv : D ((w⁻¹ : Rˣ) : R) = -(((w⁻¹ : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) * D w) := by
      linear_combination ((w⁻¹ : Rˣ) : R) * h0 - D ((w⁻¹ : Rˣ) : R) * Units.inv_mul w
    rw [hinv, hnat (n + 1), Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    linear_combination -(((n : R) + 1) * ((w⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * D u) *
      Units.inv_mul w

private lemma derivation_prod_unit_zpow {K R T : Type*} [CommRing K] [CommRing R] [Algebra K R]
    [Fintype T] (D : Derivation K R R) (u : T → Rˣ) (a : T → ℤ) :
    D ((∏ α : T, u α ^ a α : Rˣ) : R) = ((∏ α : T, u α ^ a α : Rˣ) : R) *
      ∑ α : T, (a α : R) * (((u α)⁻¹ : Rˣ) : R) * D (u α) := by
  classical
  suffices ∀ s : Finset T, D ((∏ α ∈ s, u α ^ a α : Rˣ) : R) = ((∏ α ∈ s, u α ^ a α : Rˣ) : R) *
      ∑ α ∈ s, (a α : R) * (((u α)⁻¹ : Rˣ) : R) * D (u α) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert α₀ s hα₀ ih =>
    have hleib := D.leibniz ((u α₀ ^ a α₀ : Rˣ) : R) ((∏ α ∈ s, u α ^ a α : Rˣ) : R)
    simp only [smul_eq_mul] at hleib
    rw [Finset.prod_insert hα₀, Finset.sum_insert hα₀, Units.val_mul, hleib,
      derivation_unit_zpow, ih]; ring

private lemma torusPoissonBracket_monomials {K I T : Type*} [Field K] [CharZero K] [Fintype T]
    (C : Matrix I T ℤ) {V : Matrix T T K} (hV : Vᵀ = -V) (i j : I) :
    torusPoissonBracket V hV (torusMonomial K C i) (torusMonomial K C j) =
      algebraMap K (TorusCoord K T)
        ((C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ) i j) *
        (torusMonomial K C i : TorusCoord K T) * (torusMonomial K C j : TorusCoord K T) := by
  let B := torusPoissonBracket V hV; have hB := isPoissonBracket_torusPoissonBracket V hV
  let u := torusCoordUnit K T
  let m₁ : TorusCoord K T := torusMonomial K C i; let m₂ : TorusCoord K T := torusMonomial K C j
  let leftDer : Derivation K (TorusCoord K T) (TorusCoord K T) :=
    ⟨B.flip m₂, hB.apply_one_left m₂, fun a b ↦ by
      change B (a * b) m₂ = a * B b m₂ + b * B a m₂; rw [hB.leibniz_left]; ring⟩
  have h1 : B m₁ m₂ = m₁ * ∑ α : T, (C i α : TorusCoord K T) * (((u α)⁻¹ : _) : _) * B (u α) m₂ :=
    derivation_prod_unit_zpow leftDer u (C i)
  have h2 : ∀ α : T, B (u α) m₂ =
      m₂ * ∑ β : T, (C j β : TorusCoord K T) * (((u β)⁻¹ : _) : _) * B (u α) (u β) := fun α ↦ by
    simpa only [B, m₂, torusMonomial, hB.hamiltonianDerivation_apply] using
      derivation_prod_unit_zpow (hB.hamiltonianDerivation (u α)) u (C j)
  have hgen := (isLogCanonicalOn_iff _ _ _).mp (isLogCanonicalOn_torusPoissonBracket V hV)
  change B m₁ m₂ = _ * m₁ * m₂; rw [h1, Matrix.mul_assoc]
  have hsum : (∑ α : T, (C i α : TorusCoord K T) * (((u α)⁻¹ : _) : _) * B (u α) m₂) =
      m₂ * algebraMap K (TorusCoord K T)
        ((C.map (Int.cast : ℤ → K) * (V * (C.map (Int.cast : ℤ → K))ᵀ)) i j) := by
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, map_sum, map_mul,
      map_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [h2 α, show (C i α : TorusCoord K T) * (((u α)⁻¹ : _) : _) *
        (m₂ * ∑ β : T, (C j β : TorusCoord K T) * (((u β)⁻¹ : _) : _) * B (u α) (u β)) =
        ∑ β : T, m₂ * (C i α : TorusCoord K T) * (C j β : TorusCoord K T) *
          (((u α)⁻¹ : _) : _) * (((u β)⁻¹ : _) : _) * B (u α) (u β) by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [show B (u α) (u β) = algebraMap K _ (V α β) * u α * u β from hgen α β]
    linear_combination m₂ * (C i α : TorusCoord K T) * (C j β : TorusCoord K T) *
      algebraMap K (TorusCoord K T) (V α β) *
      ((((u α)⁻¹ : _) : TorusCoord K T) * (u α : TorusCoord K T) * Units.inv_mul (u β) +
        Units.inv_mul (u α))
  rw [hsum]; ring

/-- The toric coaction `toricCoactionPoly C` is a Poisson algebra homomorphism from
$\Omega_0 + C V C^T$ to $\{\cdot, \cdot\}_V \times \{\cdot, \cdot\}_0^{\mathcal{A}}$. -/
theorem isPoissonAlgHom_toricCoactionPoly {K I T : Type*} [Field K] [CharZero K] [Fintype T]
    {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀) (C : Matrix I T ℤ) {V : Matrix T T K} (hV : Vᵀ = -V) :
    LinearMap.IsPoissonAlgHom (logCanonicalPolyBracket (toricDeformedMatrix Ω₀ C V))
      (LinearMap.tensorPoisson (torusPoissonBracket V hV) (logCanonicalPolyBracket Ω₀))
      (toricCoactionPoly C) := by
  have hB₁ := (isPoissonBracket_logCanonicalPolyBracket_iff (toricDeformedMatrix Ω₀ C V)).mpr
    (toricDeformedMatrix_transpose_eq_neg hΩ₀ C hV)
  have hB₂ := (isPoissonBracket_torusPoissonBracket V hV).tensorPoisson
    ((isPoissonBracket_logCanonicalPolyBracket_iff Ω₀).mpr hΩ₀)
  refine hB₁.isPoissonAlgHom_of_eq_on_generators hB₂ MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [logCanonicalPolyBracket_X_X, mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul, map_mul,
    toricCoactionPoly_X, toricCoactionPoly_X, LinearMap.tensorPoisson_tmul,
    logCanonicalPolyBracket_X_X, torusPoissonBracket_monomials C hV i j,
    Algebra.TensorProduct.tmul_mul_tmul, mul_assoc (algebraMap K _ _), ← Algebra.smul_def,
    TensorProduct.smul_tmul', mul_assoc (MvPolynomial.C (Ω₀ i j)), ← MvPolynomial.smul_eq_C_mul,
    TensorProduct.tmul_smul, toricDeformedMatrix_apply, add_smul, add_comm,
    TensorProduct.add_tmul, TensorProduct.smul_tmul' (Ω₀ i j)]

/-- Uniqueness of $\{\cdot, \cdot\}_V^{\mathcal{A}}$ from the Poisson coaction property. -/
theorem eq_toricDeformedBracket_of_isPoissonAlgHom_coaction {K I T : Type*} [Field K] [CharZero K]
    [Fintype T] {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀) (C : Matrix I T ℤ) {V : Matrix T T K}
    (hV : Vᵀ = -V) {B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I}
    (hB : B.IsPoissonBracket)
    {BP : MvPolynomial I K →ₗ[K] MvPolynomial I K →ₗ[K] MvPolynomial I K}
    (hSub : LinearMap.IsPoissonAlgHom BP B
      (IsScalarTower.toAlgHom K (MvPolynomial I K) (AmbientField K I)))
    (hCoact : LinearMap.IsPoissonAlgHom BP
      (LinearMap.tensorPoisson (torusPoissonBracket V hV) (logCanonicalPolyBracket Ω₀))
      (toricCoactionPoly C)) : B = toricDeformedBracket Ω₀ hΩ₀ C V hV := by
  let εPoly : MvPolynomial T K →ₐ[K] K := MvPolynomial.aeval fun _ ↦ (1 : K)
  have hε_unit : IsUnit (εPoly (torusProdX K T)) := by
    rw [torusProdX, map_prod]; simp [εPoly]
  let ε : TorusCoord K T →ₐ[K] K := IsLocalization.Away.liftAlgHom (torusProdX K T) (P := K)
    hε_unit
  have hε_m : ∀ r : I, ε (torusMonomial K C r) = 1 := fun r ↦ by
    change ((Units.map ε.toMonoidHom (torusMonomial K C r) : Kˣ) : K) = 1
    rw [torusMonomial, map_prod, show ∀ g : T → Kˣ, ((∏ α : T, g α : Kˣ) : K) =
      ∏ α : T, (g α : K) from fun g ↦ map_prod (Units.coeHom K) g Finset.univ]
    refine Finset.prod_eq_one fun α _ ↦ ?_
    rw [MonoidHom.map_zpow, Units.val_zpow_eq_zpow_val]
    have hu : ((Units.map ε.toMonoidHom (torusCoordUnit K T α) : Kˣ) : K) = 1 := by
      change ε (algebraMap _ _ (MvPolynomial.X α)) = 1
      rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; simp [εPoly]
    rw [hu, one_zpow]
  let ret : TorusCoord K T ⊗[K] MvPolynomial I K →ₐ[K] MvPolynomial I K :=
    (Algebra.TensorProduct.lid K (MvPolynomial I K)).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id K (MvPolynomial I K)))
  have hret_tmul : ∀ (a : TorusCoord K T) (p : MvPolynomial I K),
      ret (a ⊗ₜ[K] p) = MvPolynomial.C (ε a) * p := fun a p ↦ by
    simp [ret, MvPolynomial.smul_eq_C_mul]
  have hret_comp : ret.comp (toricCoactionPoly C) = AlgHom.id K (MvPolynomial I K) :=
    MvPolynomial.algHom_ext fun i ↦ by simp [hret_tmul, hε_m]
  have hLog : IsLogCanonicalOn B (stdExtendedCluster K I) (toricDeformedMatrix Ω₀ C V) :=
    (isLogCanonicalOn_iff _ _ _).mpr fun i j ↦ by
      have hret := congrArg ret ((LinearMap.isPoissonAlgHom_iff _ _ _).mp hCoact
        (MvPolynomial.X i) (MvPolynomial.X j))
      have hL : ret (toricCoactionPoly C (BP (MvPolynomial.X i) (MvPolynomial.X j))) =
          BP (MvPolynomial.X i) (MvPolynomial.X j) := AlgHom.congr_fun hret_comp _
      rw [hL, toricCoactionPoly_X, toricCoactionPoly_X, LinearMap.tensorPoisson_tmul,
        logCanonicalPolyBracket_X_X, torusPoissonBracket_monomials C hV i j, map_add,
        hret_tmul, hret_tmul] at hret
      simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hε_m,
        map_one, mul_one, one_mul] at hret
      have hBP_X : BP (MvPolynomial.X i) (MvPolynomial.X j) =
          MvPolynomial.C (toricDeformedMatrix Ω₀ C V i j) *
            MvPolynomial.X i * MvPolynomial.X j := by
        rw [hret, toricDeformedMatrix_apply, map_add]; ring
      have hs := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hSub (MvPolynomial.X i) (MvPolynomial.X j)
      simp only [IsScalarTower.coe_toAlgHom', hBP_X, map_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply, ← stdExtendedCluster_apply] at hs
      exact hs.symm
  exact (eq_logCanonicalRatBracket_of_isLogCanonicalOn hB hLog).2

end TorusPoissonAndCoaction

section CompatibleClassification

private lemma conj_transpose_eq_neg {K I J : Type*} [CommRing K] [Fintype I] (A : Matrix J I K)
    {M : Matrix I I K} (hM : Mᵀ = -M) : (A * M * Aᵀ)ᵀ = -(A * M * Aᵀ) := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hM, Matrix.neg_mul,
    Matrix.mul_neg, ← Matrix.mul_assoc]

/-- Explicit $\tau$-coordinate block formula: $\Omega_V^\tau$ agrees with $\Omega_0^\tau$ on
mutable rows and restricts on frozen indices `stEmb : S ↪ I` to $Z_0 + U V U^T$. -/
theorem tauMatrix_toricDeformed_submatrix_frozen {K M I S T : Type*} [CommRing K] [Fintype I]
    [DecidableEq I] [Fintype T] {row : M ↪ I} (stEmb : S ↪ I) (E : TauCeti.ExchangeMatrix row)
    {Bhat : Matrix I I ℤ} (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j)
    {κ : I → ℤ} (hκ : ∀ k : M, κ (row k) = 0) {C : Matrix I T ℤ}
    (hC : extMatrixOfExchange E * C = 0) (Ω₀ : Matrix I I K) (V : Matrix T T K) :
    let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
    let CK := C.map (Int.cast : ℤ → K)
    let Ω₀_τ := AK * Ω₀ * AKᵀ
    let Ω_V_τ := AK * toricDeformedMatrix Ω₀ C V * AKᵀ
    let U := (AK * CK).submatrix stEmb id
    Ω_V_τ.submatrix row id = Ω₀_τ.submatrix row id ∧
      Ω_V_τ.submatrix stEmb stEmb = Ω₀_τ.submatrix stEmb stEmb + U * V * Uᵀ := by
  intro AK CK Ω₀_τ Ω_V_τ U
  have hSplit : Ω_V_τ = Ω₀_τ + (AK * CK) * V * (AK * CK)ᵀ := by
    dsimp [Ω_V_τ, Ω₀_τ]; rw [toricDeformedMatrix_def, Matrix.mul_add, Matrix.add_mul]
    simp [CK, Matrix.mul_assoc]
  have hAK_C_row : ∀ (k : M) (α : T), (AK * CK) (row k) α = 0 := fun k α ↦ by
    have h0 : (((tauExponentMatrix Bhat κ * C) (row k) α : ℤ) : K) = 0 := by
      rw [tauExponent_mul_row_eq hExt hκ C k α, hC, Matrix.zero_apply, Int.cast_zero]
    simpa [AK, CK, Matrix.mul_apply] using h0
  exact ⟨by ext k j; simp [hSplit, Matrix.mul_apply, hAK_C_row],
    by ext s₁ s₂; simp [hSplit, U, Matrix.mul_apply]⟩

/-- When `U : Matrix S S K` is invertible, $V \mapsto Z_0 + U V U^T$ surjects onto all
skew-symmetric matrices on `S`. -/
theorem exists_skew_toricBlock_eq {K S : Type*} [CommRing K] [Fintype S] [DecidableEq S]
    {Z₀ : Matrix S S K} (hZ₀ : Z₀ᵀ = -Z₀) {U : Matrix S S K} (hU : IsUnit U.det)
    {Z : Matrix S S K} (hZ : Zᵀ = -Z) :
    ∃ V : Matrix S S K, Vᵀ = -V ∧ Z₀ + U * V * Uᵀ = Z := by
  refine ⟨U⁻¹ * (Z - Z₀) * (U⁻¹)ᵀ,
    conj_transpose_eq_neg U⁻¹ (by rw [Matrix.transpose_sub, hZ, hZ₀]; abel), ?_⟩
  calc Z₀ + U * (U⁻¹ * (Z - Z₀) * (U⁻¹)ᵀ) * Uᵀ
      = Z₀ + (U * U⁻¹) * (Z - Z₀) * (U * U⁻¹)ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Z := by rw [Matrix.mul_nonsing_inv _ hU, Matrix.one_mul, Matrix.transpose_one,
          Matrix.mul_one, add_sub_cancel]

private lemma smul_logCanonicalRatBracket {K I : Type*} [Field K] [CharZero K] (c : K)
    {Ω : Matrix I I K} (hΩ : Ωᵀ = -Ω) : c • logCanonicalRatBracket Ω hΩ =
      logCanonicalRatBracket (c • Ω) (by rw [Matrix.transpose_smul, hΩ, smul_neg]) := by
  have h₀ := isPoissonBracket_logCanonicalRatBracket Ω hΩ
  have hB : (c • logCanonicalRatBracket Ω hΩ).IsPoissonBracket :=
    (LinearMap.isPoissonBracket_iff _).mpr ⟨fun f ↦ by simp [h₀.apply_self],
      fun f g h ↦ by simp [← smul_add, h₀.jacobi], fun f g h ↦ by simp [h₀.leibniz_right, smul_add]⟩
  refine (eq_logCanonicalRatBracket_of_isLogCanonicalOn hB ((isLogCanonicalOn_iff _ _ _).mpr
    fun i j ↦ ?_)).2
  rw [LinearMap.smul_apply, LinearMap.smul_apply,
    (isLogCanonicalOn_iff _ _ _).mp (isLogCanonicalOn_logCanonicalRatBracket Ω hΩ) i j,
    Matrix.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]; ring

private lemma tauMatrix_eq_of_isLogCanonicalOn {K I : Type*} [Field K] [Fintype I]
    [DecidableEq I] {B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I}
    (hB : B.IsPoissonBracket) {Bhat : Matrix I I ℤ} {κ : I → ℤ} {Ω Ω_τ : Matrix I I K}
    (hΩ : IsLogCanonicalOn B (stdExtendedCluster K I) Ω)
    (hΩ_τ : IsLogCanonicalOn B (tauCluster (stdExtendedCluster K I) Bhat κ) Ω_τ) :
    Ω_τ = (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K) * Ω *
      ((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K))ᵀ := by
  have htau := tauCluster_ne_zero (stdExtendedCluster_ne_zero (K := K)) Bhat κ
  have h1 := (isLogCanonicalOn_iff_logRatioMatrix_eq B htau Ω_τ).mp hΩ_τ
  have h2 := (isLogCanonicalOn_iff_logRatioMatrix_eq B htau _).mp
    (isLogCanonicalOn_tauCluster_of_isLogCanonicalOn hB stdExtendedCluster_ne_zero Bhat κ hΩ)
  ext i j; exact (RingHom.injective (algebraMap K (AmbientField K I)))
    (by simpa using congrFun (congrFun (h1.symm.trans h2) i) j)

/-- If `logCanonicalRatBracket Ω₀ hΩ₀` is compatible with `stdExtendedSeed K row E` and
$\widetilde{B} C = 0$, then `toricDeformedBracket Ω₀ hΩ₀ C V hV` is also compatible. -/
theorem isClusterCompatible_toricDeformedBracket {K M I T : Type*} [Field K] [CharZero K]
    [Finite M] [DecidableEq M] [Fintype I] [DecidableEq I] [Fintype T] {row : M ↪ I}
    (E : TauCeti.ExchangeMatrix row) (hSkew : IsSkewPrincipal E)
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    (hIrred : IsIrreducibleMatrix (E.matrix.submatrix row id)) {Bhat : Matrix I I ℤ}
    (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0)
    {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀)
    (hCompat₀ : IsClusterCompatible (logCanonicalRatBracket Ω₀ hΩ₀) (stdExtendedSeed K row E))
    {C : Matrix I T ℤ} (hC : extMatrixOfExchange E * C = 0) {V : Matrix T T K} (hV : Vᵀ = -V) :
    IsClusterCompatible (toricDeformedBracket Ω₀ hΩ₀ C V hV) (stdExtendedSeed K row E) := by
  let _ := Fintype.ofFinite M; let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
  obtain ⟨Ω₀_τ, hΩ₀_τ, c, hc⟩ := (isClusterCompatible_iff_tauSubmatrix_smul E hSkew hRank hIrred
    hBhat hExt hκ hDet (isPoissonBracket_logCanonicalRatBracket Ω₀ hΩ₀)).mp hCompat₀
  have hΩ₀_eq := tauMatrix_eq_of_isLogCanonicalOn (isPoissonBracket_logCanonicalRatBracket Ω₀ hΩ₀)
    (isLogCanonicalOn_logCanonicalRatBracket Ω₀ hΩ₀) hΩ₀_τ
  rw [toricDeformedBracket_def, isClusterCompatible_iff_tauSubmatrix_smul E hSkew hRank hIrred
    hBhat hExt hκ hDet (isPoissonBracket_logCanonicalRatBracket _ _)]
  refine ⟨AK * toricDeformedMatrix Ω₀ C V * AKᵀ, isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
    (isPoissonBracket_logCanonicalRatBracket _ _) stdExtendedCluster_ne_zero Bhat κ
    (isLogCanonicalOn_logCanonicalRatBracket _ _), c, ?_⟩
  rw [(tauMatrix_toricDeformed_submatrix_frozen row E hExt hκ hC Ω₀ V).1, ← hΩ₀_eq, hc]

section SeedClassification
variable {K M I : Type*} [Field K] [CharZero K] [Fintype M] [DecidableEq M] [Fintype I]
  [DecidableEq I] {row : M ↪ I}

/-- Unconditional two-parameter classification: every bracket compatible with
`stdExtendedSeed K row E` has initial log-canonical matrix $c \Omega_0 + C_K V C_K^T$. -/
theorem isClusterCompatible_iff_exists_smul_add_toric (E : TauCeti.ExchangeMatrix row)
    (hSkew : IsSkewPrincipal E)
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    (hIrred : IsIrreducibleMatrix (E.matrix.submatrix row id)) {Bhat : Matrix I I ℤ}
    (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0)
    {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀) {c₀ : K}
    (hc₀_tau : (((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)) * Ω₀ *
      ((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K))ᵀ).submatrix row id =
        c₀ • (extMatrixOfExchange E).map (Int.cast : ℤ → K))
    (hc₀_nz : Nonempty M → c₀ ≠ 0) {C : Matrix I (FrozenIndex row) ℤ}
    (hC : extMatrixOfExchange E * C = 0)
    (hC_li : LinearIndependent K (fun s : FrozenIndex row ↦ fun i : I ↦ (C i s : K)))
    (B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I) :
    IsClusterCompatible B (stdExtendedSeed K row E) ↔
      ∃ (c : K) (V : Matrix (FrozenIndex row) (FrozenIndex row) K), ∃ hV : Vᵀ = -V,
        B = logCanonicalRatBracket
          (c • Ω₀ + C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ)
          (by rw [Matrix.transpose_add, Matrix.transpose_smul, hΩ₀, smul_neg,
                conj_transpose_eq_neg _ hV, neg_add]) := by
  classical
  let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K); let CK := C.map (Int.cast : ℤ → K)
  have hAK_det : IsUnit AK.det := IsUnit.mk0 _ (by
    rw [show AK.det = ((tauExponentMatrix Bhat κ).det : K) from
      (RingHom.map_det (Int.castRingHom K) _).symm]; exact Int.cast_ne_zero.mpr hDet)
  have hDisj : Disjoint (Set.range row) (Set.range (frozenEmb row)) :=
    Set.disjoint_left.mpr fun _ ⟨k, hk⟩ ⟨s, hs⟩ ↦
      s.2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.trans hs.symm⟩)
  have hCover : ∀ i : I, i ∈ Set.range row ∨ i ∈ Set.range (frozenEmb row) := fun i ↦
    if hi : i ∈ Finset.univ.image row then
      let ⟨k, _, hk⟩ := Finset.mem_image.mp hi; Or.inl ⟨k, hk⟩
    else Or.inr ⟨⟨i, hi⟩, rfl⟩
  have hCK_ker : (extMatrixOfExchange E).map (Int.cast : ℤ → K) * CK = 0 := by
    ext k s; simpa [CK, Matrix.mul_apply] using
      congrArg (Int.cast : ℤ → K) (congrFun (congrFun hC k) s)
  obtain ⟨U, hU_det, hCK_eq⟩ := (kernel_extMatrixOfExchange_iff_exists_inv_submatrix_mul
    (frozenEmb row) hDisj hCover E hExt hκ hDet CK).mp ⟨hCK_ker, hC_li⟩
  constructor
  · intro hCompat
    have hB : B.IsPoissonBracket := ((isClusterCompatible_iff B _).mp hCompat).1
    obtain ⟨Ω_τ, hΩ_τ, c₁, hc₁⟩ := (isClusterCompatible_iff_tauSubmatrix_smul E hSkew hRank
      hIrred hBhat hExt hκ hDet hB).mp hCompat
    have hLog₀ : IsLogCanonicalOn B (stdExtendedCluster K I) (AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ) :=
      isLogCanonicalOn_of_isLogCanonicalOn_tauCluster hB stdExtendedCluster_ne_zero hDet hΩ_τ
    have hΩ_τ_skew : Ω_τᵀ = -Ω_τ := by
      have hconj : AK * (AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ) * AKᵀ = Ω_τ := by
        calc AK * (AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ) * AKᵀ = (AK * AK⁻¹) * Ω_τ * (AK * AK⁻¹)ᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Ω_τ := by rw [Matrix.mul_nonsing_inv _ hAK_det, Matrix.one_mul,
              Matrix.transpose_one, Matrix.mul_one]
      rw [← hconj]; exact conj_transpose_eq_neg AK
        (eq_logCanonicalRatBracket_of_isLogCanonicalOn hB hLog₀).1
    let c : K := if Nonempty M then c₁ / c₀ else 0
    let Δ_τ := Ω_τ - c • (AK * Ω₀ * AKᵀ)
    have hΔ_skew : Δ_τᵀ = -Δ_τ := by
      dsimp [Δ_τ]; rw [Matrix.transpose_sub, Matrix.transpose_smul, hΩ_τ_skew,
        conj_transpose_eq_neg AK hΩ₀, smul_neg]; abel
    have hΔ_row : ∀ (k : M) (j : I), Δ_τ (row k) j = 0 := fun k j ↦ by
      have hm : Nonempty M := ⟨k⟩
      have h1 := congrFun (congrFun hc₁ k) j; have h2 := congrFun (congrFun hc₀_tau k) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul] at h1 h2
      dsimp only [Δ_τ]; rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1,
        show (AK * Ω₀ * AKᵀ) (row k) j = c₀ * (extMatrixOfExchange E).map Int.cast k j from h2,
        show c = c₁ / c₀ from ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
      field_simp [hc₀_nz hm]; ring
    have hU_eq : (AK * CK).submatrix (frozenEmb row) id = U := by
      have hm : AK * CK =
          (Matrix.of fun i s' ↦ if i = (frozenEmb row) s' then (1 : K) else 0) * U := by
        dsimp [AK]; rw [hCK_eq]; exact mul_inv_submatrix_eq hAK_det (frozenEmb row) U
      ext s₀ s; rw [Matrix.submatrix_apply, frozenEmb_apply, id_eq, hm, Matrix.mul_apply,
        Finset.sum_eq_single s₀ (fun s' _ hs' ↦
          by simp [show s₀.1 ≠ s'.1 from fun h ↦ hs' (Subtype.ext h.symm)]) (by simp)]; simp
    obtain ⟨V, hV, hUVU⟩ := exists_skew_toricBlock_eq (Z₀ := 0) (by simp) hU_det
      (Z := Δ_τ.submatrix (frozenEmb row) (frozenEmb row))
      (Matrix.ext fun s₁ s₂ ↦ by simpa using congrFun (congrFun hΔ_skew s₁.1) s₂.1)
    let M_V := AK * toricDeformedMatrix 0 C V * AKᵀ
    have hBlock : M_V.submatrix row id = 0 ∧
        M_V.submatrix (frozenEmb row) (frozenEmb row) = U * V * Uᵀ := by
      have hb := tauMatrix_toricDeformed_submatrix_frozen (frozenEmb row) E hExt hκ hC
        (0 : Matrix I I K) V
      simpa [M_V, AK, CK, hU_eq] using hb
    have hM_skew : M_Vᵀ = -M_V := conj_transpose_eq_neg AK
      (toricDeformedMatrix_transpose_eq_neg (by simp) C hV)
    have hΔ_eq : Δ_τ = AK * (CK * V * CKᵀ) * AKᵀ := by
      have h0eq : toricDeformedMatrix (0 : Matrix I I K) C V = CK * V * CKᵀ := by
        simp [CK, toricDeformedMatrix_def]
      change Δ_τ = AK * (CK * V * CKᵀ) * AKᵀ; rw [← h0eq]
      change Δ_τ = M_V; ext i j; rcases hCover i with ⟨k, rfl⟩ | ⟨s₁, rfl⟩
      · rw [hΔ_row k j, show M_V (row k) j = 0 from congrFun (congrFun hBlock.1 k) j]
      · rcases hCover j with ⟨k, rfl⟩ | ⟨s₂, rfl⟩
        · have hr : M_V (row k) s₁.1 = 0 := congrFun (congrFun hBlock.1 k) s₁.1
          have hc1 : Δ_τ (row k) s₁.1 = -Δ_τ s₁.1 (row k) :=
            congrFun (congrFun hΔ_skew s₁.1) (row k)
          have hc2 : M_V (row k) s₁.1 = -M_V s₁.1 (row k) :=
            congrFun (congrFun hM_skew s₁.1) (row k)
          rw [frozenEmb_apply]; linear_combination hc1 - hc2 - hΔ_row k s₁.1 + hr
        · have hf : M_V s₁.1 s₂.1 = (U * V * Uᵀ) s₁ s₂ := congrFun (congrFun hBlock.2 s₁) s₂
          have hz : (U * V * Uᵀ) s₁ s₂ = Δ_τ s₁.1 s₂.1 := by
            simpa using congrFun (congrFun hUVU s₁) s₂
          rw [frozenEmb_apply, frozenEmb_apply, hf, hz]
    have hInvConj : AK⁻¹ * Ω_τ * (AK⁻¹)ᵀ = c • Ω₀ + CK * V * CKᵀ := by
      have hdecomp : Ω_τ = AK * (c • Ω₀ + CK * V * CKᵀ) * AKᵀ := by
        calc Ω_τ = c • (AK * Ω₀ * AKᵀ) + Δ_τ := by simp [Δ_τ]
          _ = AK * (c • Ω₀ + CK * V * CKᵀ) * AKᵀ := by
              rw [hΔ_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hdecomp]
      calc AK⁻¹ * (AK * (c • Ω₀ + CK * V * CKᵀ) * AKᵀ) * (AK⁻¹)ᵀ
          = (AK⁻¹ * AK) * (c • Ω₀ + CK * V * CKᵀ) * (AK⁻¹ * AK)ᵀ := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = c • Ω₀ + CK * V * CKᵀ := by
              rw [Matrix.nonsing_inv_mul _ hAK_det, Matrix.one_mul, Matrix.transpose_one,
                Matrix.mul_one]
    rw [hInvConj] at hLog₀
    exact ⟨c, V, hV, (eq_logCanonicalRatBracket_of_isLogCanonicalOn hB hLog₀).2⟩
  · rintro ⟨c, V, hV, rfl⟩
    have hc_skew : (c • Ω₀)ᵀ = -(c • Ω₀) := by rw [Matrix.transpose_smul, hΩ₀, smul_neg]
    have hc_compat : IsClusterCompatible (logCanonicalRatBracket (c • Ω₀) hc_skew)
        (stdExtendedSeed K row E) := by
      rw [isClusterCompatible_iff_tauSubmatrix_smul E hSkew hRank hIrred hBhat hExt hκ hDet
        (isPoissonBracket_logCanonicalRatBracket _ _)]
      refine ⟨AK * (c • Ω₀) * AKᵀ, isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
        (isPoissonBracket_logCanonicalRatBracket _ _) stdExtendedCluster_ne_zero Bhat κ
        (isLogCanonicalOn_logCanonicalRatBracket _ _), c * c₀, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul]; ext k j
      have hc0 := congrFun (congrFun hc₀_tau k) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul] at hc0 ⊢
      rw [hc0, mul_assoc]
    exact isClusterCompatible_toricDeformedBracket E hSkew hRank hIrred hBhat hExt hκ hDet hc_skew
      hc_compat hC hV

/-- Sharp scalar-multiple classification: when $M$ is nonempty and $c_0 \ne 0$, a compatible
bracket `B` equals `c • toricDeformedBracket Ω₀ hΩ₀ C V hV` iff $B = 0$ or its $\tau$-matrix has
non-zero mutable block. -/
theorem exists_smul_toricDeformedBracket_iff [Nonempty M] (E : TauCeti.ExchangeMatrix row)
    (hSkew : IsSkewPrincipal E)
    (hRank : LinearIndependent ℚ (fun k : M ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k))
    (hIrred : IsIrreducibleMatrix (E.matrix.submatrix row id)) {Bhat : Matrix I I ℤ}
    (hBhat : Bhatᵀ = -Bhat)
    (hExt : ∀ (k : M) (j : I), Bhat (row k) j = extMatrixOfExchange E k j) {κ : I → ℤ}
    (hκ : ∀ k : M, κ (row k) = 0) (hDet : (tauExponentMatrix Bhat κ).det ≠ 0)
    {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀) {c₀ : K} (hc₀ : c₀ ≠ 0)
    (hc₀_tau : (((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)) * Ω₀ *
      ((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K))ᵀ).submatrix row id =
        c₀ • (extMatrixOfExchange E).map (Int.cast : ℤ → K))
    {C : Matrix I (FrozenIndex row) ℤ} (hC : extMatrixOfExchange E * C = 0)
    (hC_li : LinearIndependent K (fun s : FrozenIndex row ↦ fun i : I ↦ (C i s : K)))
    {B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I}
    (hCompat : IsClusterCompatible B (stdExtendedSeed K row E)) :
    (∃ (c : K) (V : Matrix (FrozenIndex row) (FrozenIndex row) K), ∃ hV : Vᵀ = -V,
      B = c • toricDeformedBracket Ω₀ hΩ₀ C V hV) ↔
      (B = 0 ∨ ∀ Ω_τ : Matrix I I K,
        IsLogCanonicalOn B (tauCluster (stdExtendedCluster K I) Bhat κ) Ω_τ →
          Ω_τ.submatrix row id ≠ 0) := by
  let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K); let CK := C.map (Int.cast : ℤ → K)
  let wBK := (extMatrixOfExchange E).map (Int.cast : ℤ → K)
  have hwBK_ne : wBK ≠ 0 := by
    obtain ⟨k₀⟩ := ‹Nonempty M›; intro hw0; refine hRank.ne_zero k₀ (funext fun j ↦ ?_)
    exact Int.cast_eq_zero.mpr (Int.cast_eq_zero.mp (congrFun (congrFun hw0 k₀) j : (_ : K) = 0))
  constructor
  · rintro ⟨c, V, hV, rfl⟩
    by_cases hc : c = 0; · subst hc; exact Or.inl (zero_smul _ _)
    refine Or.inr fun Ω_τ hΩ_τ ↦ ?_
    rw [toricDeformedBracket_def, smul_logCanonicalRatBracket] at hΩ_τ
    have hΩ_τ_eq := tauMatrix_eq_of_isLogCanonicalOn (isPoissonBracket_logCanonicalRatBracket _ _)
      (isLogCanonicalOn_logCanonicalRatBracket (c • toricDeformedMatrix Ω₀ C V) _) hΩ_τ
    have hsub := (tauMatrix_toricDeformed_submatrix_frozen (frozenEmb row) E hExt hκ hC Ω₀ V).1
    have hsmul : (AK * (c • toricDeformedMatrix Ω₀ C V) * AKᵀ).submatrix row id =
        (c * c₀) • wBK := by
      rw [Matrix.mul_smul, Matrix.smul_mul]; ext k j
      have hs := congrFun (congrFun hsub k) j; have hc0 := congrFun (congrFun hc₀_tau k) j
      simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul] at hs hc0 ⊢
      rw [hs, hc0, mul_assoc]
    rw [hΩ_τ_eq, hsmul]; intro h0; apply hwBK_ne; ext k j
    exact (mul_eq_zero.mp (congrFun (congrFun h0 k) j)).resolve_left (mul_ne_zero hc hc₀)
  · rintro (rfl | hNonzero); · exact ⟨0, 0, by simp, (zero_smul _ _).symm⟩
    obtain ⟨c, V, hV, rfl⟩ := (isClusterCompatible_iff_exists_smul_add_toric E hSkew hRank hIrred
      hBhat hExt hκ hDet hΩ₀ hc₀_tau (fun _ ↦ hc₀) hC hC_li B).mp hCompat
    by_cases hc : c = 0
    · subst hc; let M0 := (0 : K) • Ω₀ + CK * V * CKᵀ
      have hM0_sk : M0ᵀ = -M0 := by
        dsimp [M0]; rw [zero_smul, zero_add]; exact conj_transpose_eq_neg CK hV
      exfalso; apply hNonzero _ (isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
        (isPoissonBracket_logCanonicalRatBracket M0 hM0_sk) stdExtendedCluster_ne_zero Bhat κ
        (isLogCanonicalOn_logCanonicalRatBracket M0 hM0_sk))
      have hsub := (tauMatrix_toricDeformed_submatrix_frozen (frozenEmb row) E hExt hκ hC 0 V).1
      simpa [show M0 = toricDeformedMatrix 0 C V by simp [M0, CK, toricDeformedMatrix_def]]
        using hsub
    · refine ⟨c, c⁻¹ • V, by rw [Matrix.transpose_smul, hV, smul_neg], ?_⟩
      rw [toricDeformedBracket_def, smul_logCanonicalRatBracket]; congr 1
      rw [toricDeformedMatrix_def, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        mul_inv_cancel₀ hc, one_smul]

/-- When `M` is empty, every Poisson bracket compatible with `stdExtendedSeed K row E` already
equals `1 • toricDeformedBracket Ω₀ hΩ₀ C V hV` for some skew-symmetric `V`. -/
theorem exists_smul_toricDeformedBracket_of_isEmpty [IsEmpty M] (E : TauCeti.ExchangeMatrix row)
    {Bhat : Matrix I I ℤ} (hBhat : Bhatᵀ = -Bhat) {κ : I → ℤ}
    (hDet : (tauExponentMatrix Bhat κ).det ≠ 0) {Ω₀ : Matrix I I K} (hΩ₀ : Ω₀ᵀ = -Ω₀)
    {C : Matrix I (FrozenIndex row) ℤ}
    (hC_li : LinearIndependent K (fun s : FrozenIndex row ↦ fun i : I ↦ (C i s : K)))
    {B : AmbientField K I →ₗ[K] AmbientField K I →ₗ[K] AmbientField K I}
    (hCompat : IsClusterCompatible B (stdExtendedSeed K row E)) :
    ∃ V : Matrix (FrozenIndex row) (FrozenIndex row) K, ∃ hV : Vᵀ = -V,
      B = (1 : K) • toricDeformedBracket Ω₀ hΩ₀ C V hV := by
  have hSkew : IsSkewPrincipal E := (isSkewPrincipal_iff E).mpr fun a ↦ isEmptyElim a
  have hIrred : IsIrreducibleMatrix (E.matrix.submatrix row id) := (isIrreducibleMatrix_iff _).mpr
    fun hRed ↦ let ⟨_, ⟨a, _⟩, _⟩ := (isReducibleMatrix_iff _).mp hRed; isEmptyElim a
  have hc₀_tau : (((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)) * (0 : Matrix I I K) *
      ((tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K))ᵀ).submatrix row id =
      (0 : K) • (extMatrixOfExchange E).map (Int.cast : ℤ → K) := Matrix.ext fun k ↦ isEmptyElim k
  have hB := ((isClusterCompatible_iff B _).mp hCompat).1
  obtain ⟨ΩB, hΩB⟩ := ((isClusterCompatible_iff B _).mp hCompat).2 []
  rw [ExtendedSeed.mutateWord_nil, stdExtendedSeed_x] at hΩB
  obtain ⟨hΩB_sk, rfl⟩ := eq_logCanonicalRatBracket_of_isLogCanonicalOn hB hΩB
  have hΔ_sk : (ΩB - Ω₀)ᵀ = -(ΩB - Ω₀) := by rw [Matrix.transpose_sub, hΩB_sk, hΩ₀]; abel
  have hCompatΔ : IsClusterCompatible (logCanonicalRatBracket (ΩB - Ω₀) hΔ_sk)
      (stdExtendedSeed K row E) := (isClusterCompatible_iff _ _).mpr
    ⟨isPoissonBracket_logCanonicalRatBracket _ _, fun w ↦ by
      cases w with
      | nil => rw [ExtendedSeed.mutateWord_nil, stdExtendedSeed_x]
               exact ⟨ΩB - Ω₀, isLogCanonicalOn_logCanonicalRatBracket _ _⟩
      | cons k _ => exact isEmptyElim k⟩
  obtain ⟨c, V, hV, hEq⟩ := (isClusterCompatible_iff_exists_smul_add_toric E hSkew
    linearIndependent_empty_type hIrred hBhat (fun k ↦ isEmptyElim k) (fun k ↦ isEmptyElim k) hDet
    (by simp : (0 : Matrix I I K)ᵀ = -0) hc₀_tau (fun ⟨k⟩ ↦ isEmptyElim k)
    (Matrix.ext fun k ↦ isEmptyElim k) hC_li _).mp hCompatΔ
  have hLogR : IsLogCanonicalOn (logCanonicalRatBracket (ΩB - Ω₀) hΔ_sk) (stdExtendedCluster K I)
      (c • (0 : Matrix I I K) + C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ) := by
    rw [hEq]; exact isLogCanonicalOn_logCanonicalRatBracket _ _
  have hMatEq : ΩB - Ω₀ = C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ := by
    have hx := stdExtendedCluster_ne_zero (K := K) (I := I)
    have hL := (isLogCanonicalOn_iff_logRatioMatrix_eq _ hx _).mp
      (isLogCanonicalOn_logCanonicalRatBracket (ΩB - Ω₀) hΔ_sk)
    have hR := (isLogCanonicalOn_iff_logRatioMatrix_eq _ hx _).mp hLogR
    ext i j; exact (RingHom.injective (algebraMap K (AmbientField K I)))
      (by simpa using congrFun (congrFun (hL.symm.trans hR) i) j)
  refine ⟨V, hV, ?_⟩; rw [one_smul, toricDeformedBracket_def]; congr 1
  rw [toricDeformedMatrix_def, ← hMatEq, add_sub_cancel]

end SeedClassification

/-- Counterexample to `poisongrass2.tex` line 436: over `ℚ`, there exist an invertible $2 \times 2$
matrix $U$ and skew-symmetric $V$, $Z_0$ such that $U V U^{-1}$ is not skew-symmetric and
$Z_0 + U V U^{-1} \ne Z_0 + U V U^T$. -/
theorem exists_toricBlock_inv_ne_transpose :
    ∃ (Z₀ U V : Matrix (Fin 2) (Fin 2) ℚ), Z₀ᵀ = -Z₀ ∧ IsUnit U.det ∧ Vᵀ = -V ∧
      (U * V * U⁻¹)ᵀ ≠ -(U * V * U⁻¹) ∧ Z₀ + U * V * U⁻¹ ≠ Z₀ + U * V * Uᵀ := by
  let U : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0
  let Uinv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 / 2 else 1) else 0
  let V : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j ↦ if i = j then 0 else (if i = 0 then 1 else -1)
  have hU_unit : IsUnit U.det := IsUnit.mk0 _ (by rw [Matrix.det_fin_two]; simp [U])
  have hU_inv : U⁻¹ = Uinv := by
    have hmul : U * Uinv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [U, Uinv, Matrix.mul_apply]
    calc U⁻¹ = U⁻¹ * (U * Uinv) := by rw [hmul, Matrix.mul_one]
      _ = Uinv := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU_unit, Matrix.one_mul]
  refine ⟨0, U, V, by simp, hU_unit, by ext i j; fin_cases i <;> fin_cases j <;> simp [V],
    fun hsk ↦ ?_, fun heq ↦ ?_⟩
  · rw [hU_inv] at hsk; have h01 := congrFun (congrFun hsk 0) 1
    simp [U, V, Uinv, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  · rw [hU_inv] at heq; have h10 := congrFun (congrFun heq 1) 0
    simp [U, V, Uinv, Matrix.mul_apply, Fin.sum_univ_two] at h10
    norm_num at h10

private def errataRow3 : Fin 1 ↪ Fin 3 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
private lemma errataRow3_apply (k : Fin 1) : errataRow3 k = 0 := rfl

private def errataExchange3 : TauCeti.ExchangeMatrix errataRow3 :=
  ⟨Matrix.of ![![0], ![1], ![0]], fun _ ↦ 1, ⟨fun _ ↦ Int.one_pos, fun a b ↦ by
    fin_cases a; fin_cases b; rfl⟩⟩

/-- Counterexample to the unrestricted scalar-multiple claim in `poisongrass2.tex` lines 411–412:
on a seed with $n = 1$ mutable and $m = 2$ frozen variables satisfying all hypotheses of Section 2,
there exists a non-zero pure-toric compatible bracket `B_pure` not equal to
`c • toricDeformedBracket Ω₀ hΩ₀ C V hV` for any `(c, V)`. -/
theorem exists_compatible_not_smul_toricDeformedBracket :
    ∃ (row : Fin 1 ↪ Fin 3) (E : TauCeti.ExchangeMatrix row) (Bhat : Matrix (Fin 3) (Fin 3) ℤ)
      (κ : Fin 3 → ℤ) (Ω₀ : Matrix (Fin 3) (Fin 3) ℚ) (hΩ₀ : Ω₀ᵀ = -Ω₀)
      (C : Matrix (Fin 3) (FrozenIndex row) ℤ)
      (B_pure : AmbientField ℚ (Fin 3) →ₗ[ℚ] AmbientField ℚ (Fin 3) →ₗ[ℚ] AmbientField ℚ (Fin 3)),
      IsSkewPrincipal E ∧
      LinearIndependent ℚ (fun k : Fin 1 ↦ (extMatrixOfExchange E).map (Int.cast : ℤ → ℚ) k) ∧
      IsIrreducibleMatrix (E.matrix.submatrix row id) ∧ Bhatᵀ = -Bhat ∧
      (∀ k j, Bhat (row k) j = extMatrixOfExchange E k j) ∧ (∀ k, κ (row k) = 0) ∧
      (tauExponentMatrix Bhat κ).det ≠ 0 ∧ extMatrixOfExchange E * C = 0 ∧
      LinearIndependent ℚ (fun s : FrozenIndex row ↦ fun i : Fin 3 ↦ (C i s : ℚ)) ∧
      IsClusterCompatible (logCanonicalRatBracket Ω₀ hΩ₀) (stdExtendedSeed ℚ row E) ∧
      IsClusterCompatible B_pure (stdExtendedSeed ℚ row E) ∧ B_pure ≠ 0 ∧
      ∀ (c : ℚ) (V : Matrix (FrozenIndex row) (FrozenIndex row) ℚ) (hV : Vᵀ = -V),
        B_pure ≠ c • toricDeformedBracket Ω₀ hΩ₀ C V hV := by
  let Bhat : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  let κ := defaultTauDiag errataRow3
  have hSkew : IsSkewPrincipal errataExchange3 :=
    (isSkewPrincipal_iff _).mpr fun a b ↦ by fin_cases a; fin_cases b; rfl
  have hRank : LinearIndependent ℚ
      (fun k : Fin 1 ↦ (extMatrixOfExchange errataExchange3).map (Int.cast : ℤ → ℚ) k) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg k ↦ ?_; fin_cases k
    simpa [Fin.sum_univ_one, errataExchange3, extMatrixOfExchange_apply] using congrFun hg 1
  have hIrred : IsIrreducibleMatrix (errataExchange3.matrix.submatrix errataRow3 id) :=
    (isIrreducibleMatrix_iff _).mpr fun hRed ↦
      let ⟨_, ⟨a, ha⟩, ⟨b, hb⟩, _⟩ := (isReducibleMatrix_iff _).mp hRed
      hb (Subsingleton.elim b a ▸ ha)
  have hBhat : Bhatᵀ = -Bhat := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Bhat]
  have hExt : ∀ (k : Fin 1) (j : Fin 3), Bhat (errataRow3 k) j =
      extMatrixOfExchange errataExchange3 k j := fun k j ↦ by
    fin_cases k; fin_cases j <;> simp [Bhat, errataRow3_apply, errataExchange3,
      extMatrixOfExchange_apply]
  have hκ : ∀ k : Fin 1, κ (errataRow3 k) = 0 := defaultTauDiag_row errataRow3
  have hDet : (tauExponentMatrix Bhat κ).det ≠ 0 :=
    det_tauExponentMatrix_default_ne_zero hRank hBhat hExt
  let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → ℚ)
  have mkCompat : ∀ (Ω : Matrix (Fin 3) (Fin 3) ℚ) (hΩ : Ωᵀ = -Ω) (c : ℚ),
      (AK * Ω * AKᵀ).submatrix errataRow3 id =
        c • (extMatrixOfExchange errataExchange3).map (Int.cast : ℤ → ℚ) →
      IsClusterCompatible (logCanonicalRatBracket Ω hΩ)
        (stdExtendedSeed ℚ errataRow3 errataExchange3) := fun Ω hΩ c hc ↦
    (isClusterCompatible_iff_tauSubmatrix_smul errataExchange3 hSkew hRank hIrred hBhat hExt hκ
      hDet (isPoissonBracket_logCanonicalRatBracket Ω hΩ)).mpr
      ⟨AK * Ω * AKᵀ, isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
        (isPoissonBracket_logCanonicalRatBracket Ω hΩ) stdExtendedCluster_ne_zero Bhat κ
        (isLogCanonicalOn_logCanonicalRatBracket Ω hΩ), c, hc⟩
  let Ω₀ : Matrix (Fin 3) (Fin 3) ℚ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
  have hΩ₀ : Ω₀ᵀ = -Ω₀ := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ω₀]
  let Ω_pure : Matrix (Fin 3) (Fin 3) ℚ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
  have hΩ_pure : Ω_pureᵀ = -Ω_pure := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Ω_pure]
  obtain ⟨hC, hC_li⟩ := extMatrixOfExchange_mul_canonicalKernelMatrix (K := ℚ) errataExchange3
    hExt hκ hDet
  have hc₀_tau : (AK * Ω₀ * AKᵀ).submatrix errataRow3 id =
      (1 : ℚ) • (extMatrixOfExchange errataExchange3).map (Int.cast : ℤ → ℚ) := by
    ext k j; fin_cases k; fin_cases j <;> simp [AK, Bhat, κ, defaultTauDiag_def, errataRow3_apply,
      errataExchange3, Ω₀, extMatrixOfExchange_apply, tauExponentMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
  have hpure_tau : (AK * Ω_pure * AKᵀ).submatrix errataRow3 id =
      (0 : ℚ) • (extMatrixOfExchange errataExchange3).map (Int.cast : ℤ → ℚ) := by
    ext k j; fin_cases k; fin_cases j <;> simp [AK, Bhat, κ, defaultTauDiag_def, errataRow3_apply,
      errataExchange3, Ω_pure, extMatrixOfExchange_apply, tauExponentMatrix_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
  let B_pure := logCanonicalRatBracket Ω_pure hΩ_pure
  have hB_pure_ne : B_pure ≠ 0 := fun h0 ↦ by
    have h02 := (isLogCanonicalOn_iff _ _ _).mp
      (isLogCanonicalOn_logCanonicalRatBracket Ω_pure hΩ_pure) 0 2
    change B_pure (stdExtendedCluster ℚ (Fin 3) 0) (stdExtendedCluster ℚ (Fin 3) 2) = _ at h02
    rw [h0] at h02; simp [Ω_pure] at h02
  refine ⟨errataRow3, errataExchange3, Bhat, κ, Ω₀, hΩ₀, canonicalKernelMatrix Bhat κ errataRow3,
    B_pure, hSkew, hRank, hIrred, hBhat, hExt, hκ, hDet, hC, hC_li, mkCompat Ω₀ hΩ₀ 1 hc₀_tau,
    mkCompat Ω_pure hΩ_pure 0 hpure_tau, hB_pure_ne, fun c V hV hEq ↦ ?_⟩
  rcases (exists_smul_toricDeformedBracket_iff errataExchange3 hSkew hRank hIrred hBhat hExt hκ
    hDet hΩ₀ one_ne_zero hc₀_tau hC hC_li (mkCompat Ω_pure hΩ_pure 0 hpure_tau)).mp ⟨c, V, hV, hEq⟩
    with h0 | hnz
  · exact hB_pure_ne h0
  · refine hnz (AK * Ω_pure * AKᵀ) (isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
      (isPoissonBracket_logCanonicalRatBracket Ω_pure hΩ_pure) stdExtendedCluster_ne_zero Bhat κ
      (isLogCanonicalOn_logCanonicalRatBracket Ω_pure hΩ_pure)) ?_
    simpa using hpure_tau

end CompatibleClassification

end Papers.arxiv_0909_0361
