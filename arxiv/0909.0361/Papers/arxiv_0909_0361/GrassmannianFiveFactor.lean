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

public import Papers.arxiv_0909_0361.GrassmannianChartAction

/-!
# Five-Factor Factorization for the Right $\mathrm{SL}_n$-Action on $G_k^0(n)$

This module formalizes the five-factor decomposition
$(X, D_1, D_2, A, D_3) \mapsto X D_1 D_2 A D_3$ from `poisongrass2.tex` lines 691–704 (used in the
second proof / factorization of Proposition 4.1(ii)): it constructs the five-factor tensor
coordinate ring `FiveFactorCoord K k n`, its product Poisson bracket `fiveFactorProdBracket`, the
injective action pullback `fiveFactorPullbackAlgHom`, the Hopf-algebraic reduction map
`fiveFactorReductionAlgHom`, proves both are Poisson algebra morphisms, and establishes the matrix
identity `fiveFactorReduction_eq` matching `(openCellTorusCoaction ⊗ doubleTorusActionAlgHom)` with
the five-factor matrix product $W_{I_0}(Y) D_1 D_2 A D_3$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».FiveFactorCoord`,
  `Papers.«arxiv-0909.0361».fiveFactorProdBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_fiveFactorProdBracket`: five-factor tensor coordinate
  ring and product Poisson bracket.
- `Papers.«arxiv-0909.0361».fiveFactorPullbackAlgHom`,
  `Papers.«arxiv-0909.0361».fiveFactorPullbackAlgHom_injective`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_fiveFactorPullbackAlgHom`: injective Poisson pullback
  along $(X, D_1) \times (D_2, A, D_3) \mapsto (X D_1, D_2 A D_3)$.
- `Papers.«arxiv-0909.0361».fiveFactorReductionAlgHom`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_fiveFactorReductionAlgHom`,
  `Papers.«arxiv-0909.0361».fiveFactorReduction_eq`,
  `Papers.«arxiv-0909.0361».fiveFactorPullback_eq_fiveFactorReduction`: explicit five-factor
  reduction as a composition of Poisson morphisms and matching matrix identity.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1, Proposition 4.1(ii) (lines 691–704):
    `Papers.«arxiv-0909.0361».FiveFactorCoord`,
    `Papers.«arxiv-0909.0361».fiveFactorProdBracket`,
    `Papers.«arxiv-0909.0361».fiveFactorPullbackAlgHom`,
    `Papers.«arxiv-0909.0361».fiveFactorReductionAlgHom`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_fiveFactorReductionAlgHom`,
    `Papers.«arxiv-0909.0361».fiveFactorReduction_eq`,
    `Papers.«arxiv-0909.0361».fiveFactorPullback_eq_fiveFactorReduction`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix TensorProduct
universe u

/-! ### Five-Factor Factorization $(X, D_1, D_2, A, D_3) \mapsto X D_1 D_2 A D_3$ -/

section FiveFactorReduction

/-- Five-factor tensor coordinate ring
$\mathcal{O}(G_k^0(n)) \otimes \mathcal{O}(\mathcal{H}) \otimes \mathcal{O}(\mathcal{H})
\otimes \mathcal{O}(\mathrm{SL}_n) \otimes \mathcal{O}(\mathcal{H})$ from `poisongrass2.tex`
lines 692–695. -/
noncomputable abbrev FiveFactorCoord (K : Type u) [CommRing K] (k n : ℕ) : Type u :=
  (OpenCellPoly K k n ⊗[K] CartanTorusCoord K n) ⊗[K]
    (CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n))

private noncomputable def assocK (K A B C : Type*) [CommRing K] [CommRing A]
    [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] :
    (A ⊗[K] B) ⊗[K] C ≃ₐ[K] A ⊗[K] (B ⊗[K] C) :=
  Algebra.TensorProduct.assoc K K K A B C

private lemma algebraTensor_map_eq_productMap {R P₁ P₂ Q₁ Q₂ : Type*} [CommRing R] [CommRing P₁]
    [CommRing P₂] [CommRing Q₁] [CommRing Q₂] [Algebra R P₁] [Algebra R P₂] [Algebra R Q₁]
    [Algebra R Q₂] (φ₁ : P₁ →ₐ[R] Q₁) (φ₂ : P₂ →ₐ[R] Q₂) :
    Algebra.TensorProduct.map φ₁ φ₂ =
      Algebra.TensorProduct.productMap
        ((Algebra.TensorProduct.includeLeft : Q₁ →ₐ[R] Q₁ ⊗[R] Q₂).comp φ₁)
        ((Algebra.TensorProduct.includeRight : Q₂ →ₐ[R] Q₁ ⊗[R] Q₂).comp φ₂) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Product Poisson bracket on `FiveFactorCoord K k n`:
`(c • std) ⊗ (-1/2 S) ⊗ (1/2 S) ⊗ (c R_0) ⊗ (-1/2 S)`. -/
noncomputable def fiveFactorProdBracket {K : Type u} [Field K] [CharZero K] (k n : ℕ)
    (c : K) (S : CartanSkewMatrix K n) :
    FiveFactorCoord K k n →ₗ[K] FiveFactorCoord K k n →ₗ[K] FiveFactorCoord K k n :=
  LinearMap.tensorPoisson
    (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
      (cartanTorusBracket (-((2 : K)⁻¹ • S))))
    (LinearMap.tensorPoisson (cartanTorusBracket ((2 : K)⁻¹ • S))
      (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
        (cartanTorusBracket (-((2 : K)⁻¹ • S)))))

/-- Definitional formula for `fiveFactorProdBracket`. -/
theorem fiveFactorProdBracket_def {K : Type u} [Field K] [CharZero K] (k n : ℕ)
    (c : K) (S : CartanSkewMatrix K n) :
    fiveFactorProdBracket k n c S =
      LinearMap.tensorPoisson
        (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S))))
        (LinearMap.tensorPoisson (cartanTorusBracket ((2 : K)⁻¹ • S))
          (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
            (cartanTorusBracket (-((2 : K)⁻¹ • S))))) := by
  rfl

/-- `fiveFactorProdBracket k n c S` is a Poisson bracket on `FiveFactorCoord K k n`. -/
theorem isPoissonBracket_fiveFactorProdBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    LinearMap.IsPoissonBracket (R := K) (P := FiveFactorCoord K k n)
      (fiveFactorProdBracket k n c S) := by
  rw [fiveFactorProdBracket_def]
  exact (((isPoissonBracket_grassmannianStdPolyBracket K hkn).smul c).tensorPoisson
    (isPoissonBracket_cartanTorusBracket (-((2 : K)⁻¹ • S)))).tensorPoisson
    ((isPoissonBracket_cartanTorusBracket ((2 : K)⁻¹ • S)).tensorPoisson
      (((isPoissonBracket_slStdSklyaninBracket K n).smul c).tensorPoisson
        (isPoissonBracket_cartanTorusBracket (-((2 : K)⁻¹ • S)))))

/-- Tensor pullback `openCellTorusCoaction ⊗ doubleTorusActionAlgHom` into `FiveFactorCoord`. -/
noncomputable def fiveFactorPullbackAlgHom (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    OpenCellPoly K k n ⊗[K] SLCoord K n →ₐ[K] FiveFactorCoord K k n :=
  Algebra.TensorProduct.map (openCellTorusCoaction K hkn) (doubleTorusActionAlgHom K n)

/-- Definitional formula for `fiveFactorPullbackAlgHom`. -/
theorem fiveFactorPullbackAlgHom_def (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    fiveFactorPullbackAlgHom K hkn =
      Algebra.TensorProduct.map (openCellTorusCoaction K hkn) (doubleTorusActionAlgHom K n) := by
  rfl

/-- `fiveFactorPullbackAlgHom K hkn` is injective. -/
theorem fiveFactorPullbackAlgHom_injective (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    Function.Injective (fiveFactorPullbackAlgHom K hkn) := by
  let ret := Algebra.TensorProduct.map (openCellTorusRetraction K k n)
    (doubleTorusActionRetraction K n)
  refine Function.LeftInverse.injective (g := ret) fun z ↦ ?_
  have hcomp : ret.comp (fiveFactorPullbackAlgHom K hkn) = AlgHom.id K _ := by
    apply Algebra.TensorProduct.ext'
    intro f g
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ret, fiveFactorPullbackAlgHom_def,
      Algebra.TensorProduct.map_tmul]
    rw [show (openCellTorusRetraction K k n) ((openCellTorusCoaction K hkn) f) = f from
        AlgHom.congr_fun (openCellTorusRetraction_comp K hkn) f,
      show (doubleTorusActionRetraction K n) ((doubleTorusActionAlgHom K n) g) = g from
        AlgHom.congr_fun (doubleTorusActionRetraction_comp K n) g]
  exact AlgHom.congr_fun hcomp z

/-- `fiveFactorPullbackAlgHom K hkn` is a Poisson morphism from `(OpenCellPoly ⊗ SLCoord,
grassmannianScaledPolyBracket c S hkn ⊗ slScaledSklyaninBracket c S)` to
`(FiveFactorCoord, fiveFactorProdBracket k n c S)`. -/
theorem isPoissonAlgHom_fiveFactorPullbackAlgHom {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    LinearMap.IsPoissonAlgHom (P₂ := FiveFactorCoord K k n)
      (LinearMap.tensorPoisson (grassmannianScaledPolyBracket c S hkn)
        (slScaledSklyaninBracket c S))
      (fiveFactorProdBracket k n c S)
      (fiveFactorPullbackAlgHom K hkn) := by
  have h1 := isPoissonBracket_grassmannianScaledPolyBracket (K := K) c S hkn
  have h2 := isPoissonBracket_slScaledSklyaninBracket (K := K) (n := n) c S
  have h5 := isPoissonBracket_fiveFactorProdBracket (K := K) c S hkn
  have h5L := ((isPoissonBracket_grassmannianStdPolyBracket K hkn).smul c).tensorPoisson
    (isPoissonBracket_cartanTorusBracket (-((2 : K)⁻¹ • S)))
  have h5R := (isPoissonBracket_cartanTorusBracket ((2 : K)⁻¹ • S)).tensorPoisson
    (((isPoissonBracket_slStdSklyaninBracket K n).smul c).tensorPoisson
      (isPoissonBracket_cartanTorusBracket (-((2 : K)⁻¹ • S))))
  rw [fiveFactorPullbackAlgHom_def, algebraTensor_map_eq_productMap,
    h1.isPoissonAlgHom_productMap_iff h2 h5]
  refine ⟨?_, ?_, ?_⟩
  · exact (LinearMap.isPoissonAlgHom_includeLeft _ h5R).comp
      (isPoissonAlgHom_openCellTorusCoaction c S hkn)
  · exact (LinearMap.isPoissonAlgHom_includeRight h5L _).comp
      (isPoissonAlgHom_doubleTorusAction c S)
  · intro f g
    rw [fiveFactorProdBracket_def]
    exact LinearMap.tensorPoisson_includeLeft_includeRight h5L h5R _ _

private noncomputable def fiveFactorMergeSL (K : Type u) [CommRing K] (n : ℕ) :
    SLCoord K n →ₐ[K] CartanTorusCoord K n ⊗[K] SLCoord K n :=
  (Algebra.TensorProduct.map (cartanSubgroupRestr K n) (AlgHom.id K (SLCoord K n))).comp
    (Bialgebra.comulAlgHom K (SLCoord K n))

private noncomputable def fiveFactorStep0 (K : Type u) [CommRing K] (k n : ℕ) :
    OpenCellPoly K k n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) →ₐ[K]
      (OpenCellPoly K k n ⊗[K] CartanTorusCoord K n) ⊗[K]
        (SLCoord K n ⊗[K] CartanTorusCoord K n) :=
  (assocK K (OpenCellPoly K k n) (CartanTorusCoord K n)
    (SLCoord K n ⊗[K] CartanTorusCoord K n)).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (OpenCellPoly K k n))
      ((assocK K (CartanTorusCoord K n) (SLCoord K n)
        (CartanTorusCoord K n)).toAlgHom.comp
        (Algebra.TensorProduct.map (fiveFactorMergeSL K n) (AlgHom.id K (CartanTorusCoord K n)))))

private noncomputable def fiveFactorStep1b (K : Type u) [CommRing K] (k n : ℕ) :
    (OpenCellPoly K k n ⊗[K] CartanTorusCoord K n) ⊗[K]
      (SLCoord K n ⊗[K] CartanTorusCoord K n) →ₐ[K]
      OpenCellPoly K k n ⊗[K] (CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n)) :=
  (assocK K (OpenCellPoly K k n) (CartanTorusCoord K n)
    (SLCoord K n ⊗[K] CartanTorusCoord K n)).toAlgHom

private noncomputable def fiveFactorStep2b (K : Type u) [CommRing K] (k n : ℕ) :
    OpenCellPoly K k n ⊗[K] (CartanTorusCoord K n ⊗[K]
      (SLCoord K n ⊗[K] CartanTorusCoord K n)) →ₐ[K]
      FiveFactorCoord K k n :=
  (assocK K (OpenCellPoly K k n) (CartanTorusCoord K n)
    (CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n))).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (OpenCellPoly K k n))
      ((assocK K (CartanTorusCoord K n) (CartanTorusCoord K n)
        (SLCoord K n ⊗[K] CartanTorusCoord K n)).toAlgHom.comp
        (Algebra.TensorProduct.map (cartanTorusComul K n)
          (AlgHom.id K (SLCoord K n ⊗[K] CartanTorusCoord K n)))))

/-- Intermediate reduction map $(X, D_1, D_2, A, D_3) \mapsto (X, D_1 D_2 A, D_3)$ as a
composition of Poisson morphisms (`cartanTorusComul`, `cartanSubgroupRestr`, `SLCoord` comul). -/
noncomputable def fiveFactorReductionAlgHom (K : Type u) [CommRing K] (k n : ℕ) :
    OpenCellPoly K k n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) →ₐ[K]
      FiveFactorCoord K k n :=
  (fiveFactorStep2b K k n).comp ((fiveFactorStep1b K k n).comp (fiveFactorStep0 K k n))

private lemma isPoissonAlgHom_tensorMap {R P₁ P₂ Q₁ Q₂ : Type*} [CommRing R] [CommRing P₁]
    [CommRing P₂] [CommRing Q₁] [CommRing Q₂] [Algebra R P₁] [Algebra R P₂] [Algebra R Q₁]
    [Algebra R Q₂] {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂}
    {C₁ : Q₁ →ₗ[R] Q₁ →ₗ[R] Q₁} {C₂ : Q₂ →ₗ[R] Q₂ →ₗ[R] Q₂}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket)
    (hC₁ : C₁.IsPoissonBracket) (hC₂ : C₂.IsPoissonBracket)
    {φ₁ : P₁ →ₐ[R] Q₁} {φ₂ : P₂ →ₐ[R] Q₂}
    (h₁ : LinearMap.IsPoissonAlgHom B₁ C₁ φ₁) (h₂ : LinearMap.IsPoissonAlgHom B₂ C₂ φ₂) :
    LinearMap.IsPoissonAlgHom (B₁.tensorPoisson B₂) (C₁.tensorPoisson C₂)
      (Algebra.TensorProduct.map φ₁ φ₂) := by
  rw [algebraTensor_map_eq_productMap,
    hB₁.isPoissonAlgHom_productMap_iff hB₂ (hC₁.tensorPoisson hC₂)]
  exact ⟨(LinearMap.isPoissonAlgHom_includeLeft C₁ hC₂).comp h₁,
    (LinearMap.isPoissonAlgHom_includeRight hC₁ C₂).comp h₂,
    fun _ _ ↦ LinearMap.tensorPoisson_includeLeft_includeRight hC₁ hC₂ _ _⟩

private lemma isPoissonAlgHom_tensorAssoc {R P₁ P₂ P₃ : Type*} [CommRing R] [CommRing P₁]
    [CommRing P₂] [CommRing P₃] [Algebra R P₁] [Algebra R P₂] [Algebra R P₃]
    {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {B₃ : P₃ →ₗ[R] P₃ →ₗ[R] P₃}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) (hB₃ : B₃.IsPoissonBracket) :
    LinearMap.IsPoissonAlgHom (B₁.tensorPoisson (B₂.tensorPoisson B₃))
      ((B₁.tensorPoisson B₂).tensorPoisson B₃)
      (assocK R P₁ P₂ P₃).symm.toAlgHom := by
  have hAlg : (assocK R P₁ P₂ P₃).symm.toAlgHom =
      Algebra.TensorProduct.productMap
        (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
        (Algebra.TensorProduct.productMap
          (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
          Algebra.TensorProduct.includeRight) := by
    apply Algebra.TensorProduct.ext'; intro a bc
    induction bc using TensorProduct.inductionOn with
    | tmul b c =>
      simp [assocK, Algebra.TensorProduct.assoc_symm_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply]
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  rw [hAlg, hB₁.isPoissonAlgHom_productMap_iff (hB₂.tensorPoisson hB₃)
    ((hB₁.tensorPoisson hB₂).tensorPoisson hB₃)]
  refine ⟨?_, ?_, ?_⟩
  · exact (LinearMap.isPoissonAlgHom_includeLeft _ hB₃).comp
      (LinearMap.isPoissonAlgHom_includeLeft B₁ hB₂)
  · rw [hB₂.isPoissonAlgHom_productMap_iff hB₃ ((hB₁.tensorPoisson hB₂).tensorPoisson hB₃)]
    exact ⟨(LinearMap.isPoissonAlgHom_includeLeft _ hB₃).comp
        (LinearMap.isPoissonAlgHom_includeRight hB₁ B₂),
      LinearMap.isPoissonAlgHom_includeRight (hB₁.tensorPoisson hB₂) B₃,
      fun _ _ ↦ LinearMap.tensorPoisson_includeLeft_includeRight (hB₁.tensorPoisson hB₂) hB₃
        _ _⟩
  · intro a bc
    induction bc using TensorProduct.inductionOn with
    | tmul b c =>
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      change ((B₁.tensorPoisson B₂).tensorPoisson B₃) ((a ⊗ₜ[R] (1 : P₂)) ⊗ₜ[R] (1 : P₃))
        (((1 : P₁) ⊗ₜ[R] b) ⊗ₜ[R] c) = 0
      simp [LinearMap.tensorPoisson_tmul, hB₁.apply_one_right, hB₂.apply_one_left,
        hB₃.apply_one_left]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]

private lemma isPoissonAlgHom_tensorAssocSymm {R P₁ P₂ P₃ : Type*} [CommRing R] [CommRing P₁]
    [CommRing P₂] [CommRing P₃] [Algebra R P₁] [Algebra R P₂] [Algebra R P₃]
    {B₁ : P₁ →ₗ[R] P₁ →ₗ[R] P₁} {B₂ : P₂ →ₗ[R] P₂ →ₗ[R] P₂} {B₃ : P₃ →ₗ[R] P₃ →ₗ[R] P₃}
    (hB₁ : B₁.IsPoissonBracket) (hB₂ : B₂.IsPoissonBracket) (hB₃ : B₃.IsPoissonBracket) :
    LinearMap.IsPoissonAlgHom ((B₁.tensorPoisson B₂).tensorPoisson B₃)
      (B₁.tensorPoisson (B₂.tensorPoisson B₃))
      (assocK R P₁ P₂ P₃).toAlgHom := by
  have hAlg : (assocK R P₁ P₂ P₃).toAlgHom =
      Algebra.TensorProduct.productMap
        (Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft
          (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft))
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight) := by
    apply Algebra.TensorProduct.ext'; intro ab c
    induction ab using TensorProduct.inductionOn with
    | tmul a b =>
      simp [assocK, Algebra.TensorProduct.assoc_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply]
    | add x y hx hy =>
      rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
  rw [hAlg]
  refine ((hB₁.tensorPoisson hB₂).isPoissonAlgHom_productMap_iff hB₃
    (hB₁.tensorPoisson (hB₂.tensorPoisson hB₃))).mpr ⟨?_, ?_, ?_⟩
  · rw [hB₁.isPoissonAlgHom_productMap_iff hB₂ (hB₁.tensorPoisson (hB₂.tensorPoisson hB₃))]
    exact ⟨LinearMap.isPoissonAlgHom_includeLeft B₁ (hB₂.tensorPoisson hB₃),
      (LinearMap.isPoissonAlgHom_includeRight hB₁ (B₂.tensorPoisson B₃)).comp
        (LinearMap.isPoissonAlgHom_includeLeft B₂ hB₃),
      fun _ _ ↦ LinearMap.tensorPoisson_includeLeft_includeRight hB₁ (hB₂.tensorPoisson hB₃)
        _ _⟩
  · exact (LinearMap.isPoissonAlgHom_includeRight hB₁ (B₂.tensorPoisson B₃)).comp
      (LinearMap.isPoissonAlgHom_includeRight hB₂ B₃)
  · intro ab c
    induction ab using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      change (B₁.tensorPoisson (B₂.tensorPoisson B₃)) (a ⊗ₜ[R] (b ⊗ₜ[R] (1 : P₃)))
        ((1 : P₁) ⊗ₜ[R] ((1 : P₂) ⊗ₜ[R] c)) = 0
      simp [LinearMap.tensorPoisson_tmul, hB₁.apply_one_right, hB₂.apply_one_right,
        hB₃.apply_one_left]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]

/-- `fiveFactorReductionAlgHom K k n` is a Poisson morphism from
$(G_k^0(n), c \Poi_0^{Gr}) \times (\mathrm{SL}_n, c \Poi_{R_0}) \times \mathcal{H}^{\{-S/2\}}$
to `FiveFactorCoord K k n` equipped with `fiveFactorProdBracket k n c S`. -/
theorem isPoissonAlgHom_fiveFactorReductionAlgHom {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    LinearMap.IsPoissonAlgHom (P₂ := FiveFactorCoord K k n)
      (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
        (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S)))))
      (fiveFactorProdBracket k n c S)
      (fiveFactorReductionAlgHom K k n) := by
  have hGr := (isPoissonBracket_grassmannianStdPolyBracket K hkn).smul c
  have hSL := (isPoissonBracket_slStdSklyaninBracket K n).smul c
  have hHn := isPoissonBracket_cartanTorusBracket (K := K) (n := n) (-((2 : K)⁻¹ • S))
  have hHp := isPoissonBracket_cartanTorusBracket (K := K) (n := n) ((2 : K)⁻¹ • S)
  have h0 : (0 : CartanTorusCoord K n →ₗ[K] CartanTorusCoord K n →ₗ[K]
      CartanTorusCoord K n).IsPoissonBracket := LinearMap.isPoissonBracket_zero
  have hmerge : LinearMap.IsPoissonAlgHom (c • slStdSklyaninBracket K n)
      (LinearMap.tensorPoisson (0 : CartanTorusCoord K n →ₗ[K] _) (c • slStdSklyaninBracket K n))
      (fiveFactorMergeSL K n) := by
    rw [fiveFactorMergeSL]
    refine (isPoissonAlgHom_tensorMap hSL hSL h0 hSL ?_
      (LinearMap.isPoissonAlgHom_id (c • slStdSklyaninBracket K n))).comp ?_
    · simpa [slScaledSklyaninBracket_zero_right] using
        isPoissonAlgHom_cartanSubgroupRestr_scaled (K := K) (n := n) c 0
    · simpa [slScaledSklyaninBracket_zero_right] using
        (isPoissonHopfAlgebra_slScaledSklyaninBracket (K := K) (n := n) c 0).isPoissonAlgHom_comul
  have hstep0 : LinearMap.IsPoissonAlgHom
      (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
        (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S)))))
      (LinearMap.tensorPoisson
        (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
          (0 : CartanTorusCoord K n →ₗ[K] _))
        (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S)))))
      (fiveFactorStep0 K k n) := by
    rw [fiveFactorStep0]
    exact (isPoissonAlgHom_tensorAssoc hGr h0 (hSL.tensorPoisson hHn)).comp
      (isPoissonAlgHom_tensorMap hGr (hSL.tensorPoisson hHn) hGr
        (h0.tensorPoisson (hSL.tensorPoisson hHn)) (LinearMap.isPoissonAlgHom_id _)
        ((isPoissonAlgHom_tensorAssocSymm h0 hSL hHn).comp
          (isPoissonAlgHom_tensorMap hSL hHn (h0.tensorPoisson hSL) hHn hmerge
            (LinearMap.isPoissonAlgHom_id _))))
  have hstep1b : LinearMap.IsPoissonAlgHom
      (LinearMap.tensorPoisson
        (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
          (0 : CartanTorusCoord K n →ₗ[K] _))
        (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S)))))
      (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
        (LinearMap.tensorPoisson (0 : CartanTorusCoord K n →ₗ[K] _)
          (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
            (cartanTorusBracket (-((2 : K)⁻¹ • S))))))
      (fiveFactorStep1b K k n) :=
    isPoissonAlgHom_tensorAssocSymm hGr h0 (hSL.tensorPoisson hHn)
  have hcomul : LinearMap.IsPoissonAlgHom
      (0 : CartanTorusCoord K n →ₗ[K] CartanTorusCoord K n →ₗ[K] CartanTorusCoord K n)
      (LinearMap.tensorPoisson (cartanTorusBracket (-((2 : K)⁻¹ • S)))
        (cartanTorusBracket ((2 : K)⁻¹ • S)))
      (cartanTorusComul K n) := by
    simpa [neg_add_cancel, cartanTorusBracket_zero] using
      isPoissonAlgHom_cartanTorusComul (-((2 : K)⁻¹ • S)) ((2 : K)⁻¹ • S)
  have hstep2b : LinearMap.IsPoissonAlgHom (P₂ := FiveFactorCoord K k n)
      (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
        (LinearMap.tensorPoisson (0 : CartanTorusCoord K n →ₗ[K] _)
          (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
            (cartanTorusBracket (-((2 : K)⁻¹ • S))))))
      (fiveFactorProdBracket k n c S)
      (fiveFactorStep2b K k n) := by
    rw [fiveFactorProdBracket_def, fiveFactorStep2b]
    exact (isPoissonAlgHom_tensorAssoc hGr hHn (hHp.tensorPoisson (hSL.tensorPoisson hHn))).comp
      (isPoissonAlgHom_tensorMap hGr (h0.tensorPoisson (hSL.tensorPoisson hHn)) hGr
        (hHn.tensorPoisson (hHp.tensorPoisson (hSL.tensorPoisson hHn)))
        (LinearMap.isPoissonAlgHom_id _)
        ((isPoissonAlgHom_tensorAssocSymm hHn hHp (hSL.tensorPoisson hHn)).comp
          (isPoissonAlgHom_tensorMap h0 (hSL.tensorPoisson hHn) (hHn.tensorPoisson hHp)
            (hSL.tensorPoisson hHn) hcomul (LinearMap.isPoissonAlgHom_id _))))
  rw [fiveFactorReductionAlgHom]
  exact (hstep2b.comp hstep1b).comp hstep0

private lemma abs_includeLeft_tmul {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (a : A) :
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) a = a ⊗ₜ[R] (1 : B) := rfl

private lemma abs_includeRight_tmul {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (b : B) :
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) b = (1 : A) ⊗ₜ[R] b := rfl

private noncomputable def ffInclX {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] :
    A →ₐ[K] (A ⊗[K] B) ⊗[K] (B ⊗[K] (C ⊗[K] B)) :=
  Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft

private noncomputable def ffIncl1 {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] :
    B →ₐ[K] (A ⊗[K] B) ⊗[K] (B ⊗[K] (C ⊗[K] B)) :=
  Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight

private noncomputable def ffIncl2 {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] :
    B →ₐ[K] (A ⊗[K] B) ⊗[K] (B ⊗[K] (C ⊗[K] B)) :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft

private noncomputable def ffInclA {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] :
    C →ₐ[K] (A ⊗[K] B) ⊗[K] (B ⊗[K] (C ⊗[K] B)) :=
  Algebra.TensorProduct.includeRight.comp
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)

private noncomputable def ffIncl3 {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] :
    B →ₐ[K] (A ⊗[K] B) ⊗[K] (B ⊗[K] (C ⊗[K] B)) :=
  Algebra.TensorProduct.includeRight.comp
    (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)

private lemma abs_fiveFactor_split_tmul {K A B C : Type*} [CommRing K] [CommRing A]
    [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (x : A) (d₁ d₂ : B) (a : C) (d₃ : B) :
    (x ⊗ₜ[K] d₁) ⊗ₜ[K] (d₂ ⊗ₜ[K] (a ⊗ₜ[K] d₃)) =
      ffInclX x * (ffIncl1 d₁ * ffIncl2 d₂ * ffInclA a * ffIncl3 d₃) := by
  have h12 : ffIncl1 (K := K) (A := A) (C := C) d₁ * ffIncl2 d₂ =
      ((1 : A) ⊗ₜ[K] d₁) ⊗ₜ[K] (d₂ ⊗ₜ[K] (1 : C ⊗[K] B)) := by
    dsimp only [ffIncl1, ffIncl2, AlgHom.comp_apply]
    rw [abs_includeRight_tmul, abs_includeLeft_tmul, abs_includeLeft_tmul, abs_includeRight_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h12A : ffIncl1 (K := K) (A := A) (C := C) d₁ * ffIncl2 d₂ * ffInclA a =
      ((1 : A) ⊗ₜ[K] d₁) ⊗ₜ[K] (d₂ ⊗ₜ[K] (a ⊗ₜ[K] (1 : B))) := by
    rw [h12]
    dsimp only [ffInclA, AlgHom.comp_apply]
    rw [abs_includeLeft_tmul, abs_includeRight_tmul, abs_includeRight_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h12A3 : ffIncl1 (K := K) (A := A) (C := C) d₁ * ffIncl2 d₂ * ffInclA a * ffIncl3 d₃ =
      ((1 : A) ⊗ₜ[K] d₁) ⊗ₜ[K] (d₂ ⊗ₜ[K] (a ⊗ₜ[K] d₃)) := by
    rw [h12A]
    dsimp only [ffIncl3, AlgHom.comp_apply]
    rw [abs_includeRight_tmul, abs_includeRight_tmul, abs_includeRight_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h12A3]
  dsimp only [ffInclX, AlgHom.comp_apply]
  rw [abs_includeLeft_tmul, abs_includeLeft_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, one_mul]

private lemma abs_fiveFactor_sum_eq {K A B C ι : Type*} [CommRing K] [CommRing A]
    [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C] [Fintype ι]
    (φ₁ : A →ₐ[K] A ⊗[K] B) (φ₂ : C →ₐ[K] B ⊗[K] (C ⊗[K] B))
    (d₀ : B) (x : ι → A) (a : ι → C) (d₁ : ι → B) (d₃ : B)
    (hφ₁ : ∀ l : ι, ((1 : A) ⊗ₜ[K] d₀) * φ₁ (x l) = x l ⊗ₜ[K] d₁ l)
    (hφ₂ : ∀ l : ι, φ₂ (a l) = d₁ l ⊗ₜ[K] (a l ⊗ₜ[K] d₃)) :
    ffIncl1 (K := K) (A := A) (C := C) d₀ * Algebra.TensorProduct.map φ₁ φ₂
        (∑ l : ι,
          (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] C) (x l) *
            (Algebra.TensorProduct.includeRight : C →ₐ[K] A ⊗[K] C) (a l)) =
      ∑ l : ι, ffInclX (x l) * (ffIncl1 (d₁ l) * ffIncl2 (d₁ l) * ffInclA (a l) * ffIncl3 d₃) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [abs_includeLeft_tmul, abs_includeRight_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, Algebra.TensorProduct.map_tmul, hφ₂ l]
  have hclear : ffIncl1 (K := K) (A := A) (C := C) d₀ *
        (φ₁ (x l) ⊗ₜ[K] (d₁ l ⊗ₜ[K] (a l ⊗ₜ[K] d₃))) =
      (((1 : A) ⊗ₜ[K] d₀) * φ₁ (x l)) ⊗ₜ[K] (d₁ l ⊗ₜ[K] (a l ⊗ₜ[K] d₃)) := by
    dsimp only [ffIncl1, AlgHom.comp_apply]
    rw [abs_includeRight_tmul, abs_includeLeft_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [hclear, hφ₁ l]
  exact abs_fiveFactor_split_tmul (x l) (d₁ l) (d₁ l) (a l) d₃

private lemma abs_fiveFactorReduction_terms {K A B C : Type*} [CommRing K] [CommRing A]
    [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (merge : C →ₐ[K] B ⊗[K] C) (comul : B →ₐ[K] B ⊗[K] B) (x : A) (a : C) (d₁ d₃ : B)
    (hmerge : merge a = d₁ ⊗ₜ[K] a) (hcomul : comul d₁ = d₁ ⊗ₜ[K] d₁) :
    let F := (A ⊗[K] B) ⊗[K] (B ⊗[K] (C ⊗[K] B))
    let step0 : A ⊗[K] (C ⊗[K] B) →ₐ[K] (A ⊗[K] B) ⊗[K] (C ⊗[K] B) :=
      (assocK K A B (C ⊗[K] B)).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K A)
          ((assocK K B C B).toAlgHom.comp
            (Algebra.TensorProduct.map merge (AlgHom.id K B))))
    let step1b : (A ⊗[K] B) ⊗[K] (C ⊗[K] B) →ₐ[K] A ⊗[K] (B ⊗[K] (C ⊗[K] B)) :=
      (assocK K A B (C ⊗[K] B)).toAlgHom
    let step2b : A ⊗[K] (B ⊗[K] (C ⊗[K] B)) →ₐ[K] F :=
      (assocK K A B (B ⊗[K] (C ⊗[K] B))).symm.toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id K A)
          ((assocK K B B (C ⊗[K] B)).toAlgHom.comp
            (Algebra.TensorProduct.map comul (AlgHom.id K (C ⊗[K] B)))))
    step2b (step1b (step0
      ((Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] (C ⊗[K] B)) x *
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft :
          C →ₐ[K] A ⊗[K] (C ⊗[K] B)) a *
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight :
          B →ₐ[K] A ⊗[K] (C ⊗[K] B)) d₃))) =
      ffInclX x * (ffIncl1 d₁ * ffIncl2 d₁ * ffInclA a * ffIncl3 d₃) := by
  intro F step0 step1b step2b
  have harg : (Algebra.TensorProduct.includeLeft : A →ₐ[K] A ⊗[K] (C ⊗[K] B)) x *
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft :
          C →ₐ[K] A ⊗[K] (C ⊗[K] B)) a *
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight :
          B →ₐ[K] A ⊗[K] (C ⊗[K] B)) d₃ =
      x ⊗ₜ[K] (a ⊗ₜ[K] d₃) := by
    simp only [AlgHom.comp_apply, abs_includeLeft_tmul, abs_includeRight_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [harg]
  dsimp only [step0, step1b, step2b, assocK]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, hmerge, hcomul, Algebra.TensorProduct.assoc_tmul,
    Algebra.TensorProduct.assoc_symm_tmul]
  exact abs_fiveFactor_split_tmul x d₁ d₁ a d₃

private lemma clear_openCellTorusCoaction_chartFrame (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (r : Fin k) (l : Fin n) :
    let I₀ := stdPluckerEmb hkn
    ((1 : OpenCellPoly K k n) ⊗ₜ[K] cartanDiagCoord K n ⟨r.1, by omega⟩) *
        openCellTorusCoaction K hkn (chartFrameMatrix K I₀ r l) =
      chartFrameMatrix K I₀ r l ⊗ₜ[K] cartanDiagCoord K n l := by
  intro I₀
  by_cases hlk : l.1 < k
  · have hl_eq : l = I₀ ⟨l.1, hlk⟩ := Fin.ext (coe_stdPluckerEmb_val hkn ⟨l.1, hlk⟩).symm
    rw [hl_eq, chartFrameMatrix_apply_emb]
    split_ifs with hrl
    · rw [hrl, map_one,
        show (⟨(⟨l.1, hlk⟩ : Fin k).1, by omega⟩ : Fin n) = I₀ ⟨l.1, hlk⟩ from
          Fin.ext (coe_stdPluckerEmb_val hkn ⟨l.1, hlk⟩).symm,
        mul_one]
    · rw [map_zero, mul_zero, TensorProduct.zero_tmul]
  · let j : Fin (n - k) := ⟨l.1 - k, by omega⟩
    have hl_eq : l = compPluckerEmb I₀ j := Fin.ext (by
      have hcomp := compPluckerEmb_stdPluckerEmb hkn j
      dsimp [I₀, j] at hcomp ⊢; omega)
    have hl_fin : (⟨j.1 + k, by omega⟩ : Fin n) = l := Fin.ext (by dsimp [j]; omega)
    have hchart : chartFrameMatrix K I₀ r l = MvPolynomial.X (r, j) := by
      conv_lhs => rw [hl_eq, chartFrameMatrix_apply_comp]
    rw [hchart, openCellTorusCoaction_X, hl_fin, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      ← mul_assoc, cartanDiagCoord_mul_inv, one_mul]

private lemma fiveFactorMergeSL_slGenericMatrix (K : Type u) [CommRing K] (n : ℕ) (l c : Fin n) :
    fiveFactorMergeSL K n (slGenericMatrix K n l c) =
      cartanDiagCoord K n l ⊗ₜ[K] slGenericMatrix K n l c := by
  rw [fiveFactorMergeSL, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_slGenericMatrix,
    map_sum, Finset.sum_eq_single l]
  · rw [Algebra.TensorProduct.map_tmul, cartanSubgroupRestr_slGenericMatrix,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), AlgHom.id_apply]
  · intro m _ hm
    rw [Algebra.TensorProduct.map_tmul, cartanSubgroupRestr_slGenericMatrix,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm), TensorProduct.zero_tmul]
  · simp

private lemma actionFrameMatrix_eq_sum (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (r : Fin k) (c : Fin n) :
    let I₀ := stdPluckerEmb hkn
    actionFrameMatrix K I₀ r c =
      ∑ l : Fin n,
        (Algebra.TensorProduct.includeLeft :
          OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n)
          (chartFrameMatrix K I₀ r l) *
        (Algebra.TensorProduct.includeRight :
          SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n)
          (slGenericMatrix K n l c) := by
  intro I₀
  rw [actionFrameMatrix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ rfl

/-- Matrix entry identity confirming the five-factor reduction $(X, D_1, D_2, A, D_3) \mapsto
(X, D_1 D_2 A, D_3)$ agrees with `(openCellTorusCoaction ⊗ doubleTorusActionAlgHom)` on
`actionFrameMatrix K (stdPluckerEmb hkn)` after clearing the left Cartan factor. -/
theorem fiveFactorReduction_eq (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (r : Fin k) (c : Fin n) :
    let I₀ := stdPluckerEmb hkn
    let ιX : OpenCellPoly K k n →ₐ[K] FiveFactorCoord K k n :=
      Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft
    let ι₁ : CartanTorusCoord K n →ₐ[K] FiveFactorCoord K k n :=
      Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
    let ι₂ : CartanTorusCoord K n →ₐ[K] FiveFactorCoord K k n :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
    let ιA : SLCoord K n →ₐ[K] FiveFactorCoord K k n :=
      Algebra.TensorProduct.includeRight.comp
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft)
    let ι₃ : CartanTorusCoord K n →ₐ[K] FiveFactorCoord K k n :=
      Algebra.TensorProduct.includeRight.comp
        (Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight)
    ι₁ (cartanDiagCoord K n ⟨r.1, by omega⟩) *
        fiveFactorPullbackAlgHom K hkn (actionFrameMatrix K I₀ r c) =
      ∑ l : Fin n,
        ιX (chartFrameMatrix K I₀ r l) *
          (ι₁ (cartanDiagCoord K n l) * ι₂ (cartanDiagCoord K n l) *
            ιA (slGenericMatrix K n l c) * ι₃ (cartanDiagCoord K n c)) := by
  intro I₀ ιX ι₁ ι₂ ιA ι₃
  rw [actionFrameMatrix_eq_sum K hkn r c, fiveFactorPullbackAlgHom_def]
  exact abs_fiveFactor_sum_eq (openCellTorusCoaction K hkn) (doubleTorusActionAlgHom K n)
    (cartanDiagCoord K n ⟨r.1, by omega⟩) (fun l ↦ chartFrameMatrix K I₀ r l)
    (fun l ↦ slGenericMatrix K n l c) (cartanDiagCoord K n) (cartanDiagCoord K n c)
    (clear_openCellTorusCoaction_chartFrame K hkn r)
    (fun l ↦ doubleTorusActionAlgHom_slGenericMatrix K n l c)

/-- Exact equality between the cleared five-factor pullback and `fiveFactorReductionAlgHom` on
the three-factor matrix product $(X, \widetilde{A}, D_3) \mapsto (X \widetilde{A} D_3)_{rc}$. -/
theorem fiveFactorPullback_eq_fiveFactorReduction (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (r : Fin k) (c : Fin n) :
    let I₀ := stdPluckerEmb hkn
    let ι₁ : CartanTorusCoord K n →ₐ[K] FiveFactorCoord K k n :=
      Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight
    let jX : OpenCellPoly K k n →ₐ[K]
        OpenCellPoly K k n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) :=
      Algebra.TensorProduct.includeLeft
    let jA : SLCoord K n →ₐ[K]
        OpenCellPoly K k n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
    let jD : CartanTorusCoord K n →ₐ[K]
        OpenCellPoly K k n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
    ι₁ (cartanDiagCoord K n ⟨r.1, by omega⟩) *
        fiveFactorPullbackAlgHom K hkn (actionFrameMatrix K I₀ r c) =
      fiveFactorReductionAlgHom K k n
        (∑ l : Fin n,
          jX (chartFrameMatrix K I₀ r l) * jA (slGenericMatrix K n l c) *
            jD (cartanDiagCoord K n c)) := by
  intro I₀ ι₁ jX jA jD
  rw [fiveFactorReduction_eq K hkn r c, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  symm
  exact abs_fiveFactorReduction_terms (fiveFactorMergeSL K n) (cartanTorusComul K n)
    (chartFrameMatrix K I₀ r l) (slGenericMatrix K n l c) (cartanDiagCoord K n l)
    (cartanDiagCoord K n c) (fiveFactorMergeSL_slGenericMatrix K n l c)
    (cartanTorusComul_diagCoord K n l)

end FiveFactorReduction

end Papers.arxiv_0909_0361
