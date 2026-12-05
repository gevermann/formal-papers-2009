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

public import Papers.arxiv_0909_0361.SklyaninBracket
import TauCeti.RingTheory.Derivation.Basic

/-!
# Diagonal Cartan Torus $\mathcal{H}$ and Double Torus Action on $\mathrm{SL}_n$

Formalization of the diagonal Cartan torus $\mathcal{H} \subseteq \mathrm{SL}_n$ with coordinate
ring $\mathcal{O}(\mathcal{H}) = K[d_1, \dots, d_n] / (\prod_i d_i - 1)$, its point evaluations
and algebraic inverses, its log-canonical Poisson brackets $\{d_i, d_j\}_V^{\mathcal{H}} =
v_{ij} d_i d_j$, the Poisson subgroup restriction $\mathcal{O}(\mathrm{SL}_n) \to
\mathcal{O}(\mathcal{H})$, and the Poisson property of the double torus action
$(D_1, X, D_2) \mapsto D_1 X D_2$ from Section 3 of Gekhtman, Shapiro, Stolin, and Vainshtein
(`arXiv:0909.0361v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».CartanTorusIdeal`, `Papers.«arxiv-0909.0361».CartanTorusCoord`,
  `Papers.«arxiv-0909.0361».cartanDiagCoord`, `Papers.«arxiv-0909.0361».cartanDiagInv`,
  `Papers.«arxiv-0909.0361».cartanPointEval`, `Papers.«arxiv-0909.0361».cartanTorusCounit`,
  `Papers.«arxiv-0909.0361».cartanTorusComul`.
- `Papers.«arxiv-0909.0361».cartanTorusBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_cartanTorusBracket`,
  `Papers.«arxiv-0909.0361».cartanTorusBracket_diagCoord`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_cartanTorusComul`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_cartanTorusComul_neg_zero`.
- `Papers.«arxiv-0909.0361».cartanSubgroupRestr`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_cartanSubgroupRestr_scaled`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_cartanSubgroupRestr`.
- `Papers.«arxiv-0909.0361».doubleTorusActionAlgHom`,
  `Papers.«arxiv-0909.0361».doubleTorusActionRetraction`,
  `Papers.«arxiv-0909.0361».doubleTorusActionAlgHom_injective`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_doubleTorusAction`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_doubleTorusAction_one`.

## Source correspondence

- `poisongrass2.tex`:
  - Section 3, Eq. (3.9) (lines 561–574):
    `Papers.«arxiv-0909.0361».CartanTorusCoord`, `Papers.«arxiv-0909.0361».cartanDiagCoord`,
    `Papers.«arxiv-0909.0361».cartanTorusBracket`,
    `Papers.«arxiv-0909.0361».isPoissonBracket_cartanTorusBracket`,
    `Papers.«arxiv-0909.0361».cartanTorusBracket_diagCoord`.
  - Section 3, Lemma 3.1 (lines 576–600):
    `Papers.«arxiv-0909.0361».doubleTorusActionAlgHom`,
    `Papers.«arxiv-0909.0361».doubleTorusActionAlgHom_injective`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_doubleTorusAction`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_doubleTorusAction_one`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped TensorProduct Matrix

universe u

/-! ### 1. Coordinate Ring $\mathcal{O}(\mathcal{H})$, Inverses, and Point Evaluations -/

/-- Defining ideal $(\prod_{i=1}^n d_i - 1)$ of the diagonal Cartan torus $\mathcal{H}$. -/
noncomputable def CartanTorusIdeal (K : Type u) [CommRing K] (n : ℕ) :
    Ideal (MvPolynomial (Fin n) K) := Ideal.span {(∏ i : Fin n, MvPolynomial.X i) - 1}

/-- Definitional formula for `CartanTorusIdeal`. -/
theorem CartanTorusIdeal_def (K : Type u) [CommRing K] (n : ℕ) :
    CartanTorusIdeal K n = Ideal.span {(∏ i : Fin n, MvPolynomial.X i) - 1} := by rfl

/-- Coordinate ring $\mathcal{O}(\mathcal{H}) = K[d_1, \dots, d_n] / (\prod_i d_i - 1)$. -/
noncomputable abbrev CartanTorusCoord (K : Type u) [CommRing K] (n : ℕ) : Type u :=
  MvPolynomial (Fin n) K ⧸ CartanTorusIdeal K n

/-- Coordinate generator $d_i \in \mathcal{O}(\mathcal{H})$ of the $i$-th diagonal entry. -/
noncomputable def cartanDiagCoord (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    CartanTorusCoord K n := Ideal.Quotient.mk (CartanTorusIdeal K n) (MvPolynomial.X i)

/-- Definitional formula for `cartanDiagCoord`. -/
theorem cartanDiagCoord_def (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    cartanDiagCoord K n i = Ideal.Quotient.mk (CartanTorusIdeal K n) (MvPolynomial.X i) := by rfl

/-- Product relation $\prod_i d_i = 1$ in `CartanTorusCoord K n`. -/
@[simp] theorem prod_cartanDiagCoord (K : Type u) [CommRing K] (n : ℕ) :
    ∏ i : Fin n, cartanDiagCoord K n i = 1 := by
  simp_rw [cartanDiagCoord_def]
  rw [← map_prod, Ideal.Quotient.mk_eq_one_iff_sub_mem]
  rw [CartanTorusIdeal_def]
  exact Ideal.mem_span_singleton_self _

/-- Algebraic inverse $\prod_{j \neq i} d_j$ of `cartanDiagCoord K n i` in `CartanTorusCoord K n`.
-/
noncomputable def cartanDiagInv (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    CartanTorusCoord K n :=
  ∏ j ∈ Finset.univ.erase i, cartanDiagCoord K n j

/-- Definitional formula for `cartanDiagInv`. -/
theorem cartanDiagInv_def (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    cartanDiagInv K n i = ∏ j ∈ Finset.univ.erase i, cartanDiagCoord K n j := by rfl

/-- Multiplication identity $d_i \cdot d_i^{-1} = 1$ in `CartanTorusCoord K n`. -/
@[simp, grind =] theorem cartanDiagCoord_mul_inv (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    cartanDiagCoord K n i * cartanDiagInv K n i = 1 := by
  rw [cartanDiagInv_def, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    prod_cartanDiagCoord]

/-- Commuted multiplication identity $d_i^{-1} \cdot d_i = 1$ in `CartanTorusCoord K n`. -/
@[simp, grind =] theorem cartanDiagInv_mul_coord (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    cartanDiagInv K n i * cartanDiagCoord K n i = 1 := by
  rw [mul_comm, cartanDiagCoord_mul_inv]

/-- Each diagonal coordinate `cartanDiagCoord K n i` is a unit in `CartanTorusCoord K n`. -/
theorem isUnit_cartanDiagCoord (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    IsUnit (cartanDiagCoord K n i) :=
  IsUnit.of_mul_eq_one (cartanDiagInv K n i) (cartanDiagCoord_mul_inv K n i)

/-- The diagonal coordinates `cartanDiagCoord K n i` generate `CartanTorusCoord K n`. -/
theorem adjoin_range_cartanDiagCoord (K : Type u) [CommRing K] (n : ℕ) :
    Algebra.adjoin K (Set.range (cartanDiagCoord K n)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ K (CartanTorusIdeal K n)
  have himg := congrArg (Subalgebra.map q) (MvPolynomial.adjoin_range_X (R := K) (σ := Fin n))
  rw [Algebra.map_top, (AlgHom.range_eq_top q).mpr (Ideal.Quotient.mkₐ_surjective K _),
    ← Algebra.adjoin_image, ← Set.range_comp] at himg
  have hfun : cartanDiagCoord K n = q ∘ MvPolynomial.X :=
    funext fun i ↦ (congrFun (Ideal.Quotient.mkₐ_eq_mk K (CartanTorusIdeal K n))
      (MvPolynomial.X i)).symm
  rw [hfun, himg]

/-- Evaluation $K$-algebra homomorphism $\mathcal{O}(\mathcal{H}) \to K$ at a unimodular diagonal
tuple `d : Fin n → K` satisfying `∏ i, d i = 1`. -/
noncomputable def cartanPointEval {K : Type u} [CommRing K] {n : ℕ} (d : Fin n → K)
    (hd : ∏ i : Fin n, d i = 1) : CartanTorusCoord K n →ₐ[K] K :=
  Ideal.Quotient.liftₐ (CartanTorusIdeal K n) (MvPolynomial.aeval d) fun f hf ↦ by
    rw [CartanTorusIdeal_def, Ideal.mem_span_singleton] at hf
    rcases hf with ⟨g, rfl⟩
    simp [hd]

/-- Evaluation of `cartanPointEval d hd` on `cartanDiagCoord K n i`. -/
@[simp, grind =] theorem cartanPointEval_diagCoord {K : Type u} [CommRing K] {n : ℕ}
    (d : Fin n → K) (hd : ∏ i : Fin n, d i = 1) (i : Fin n) :
    cartanPointEval d hd (cartanDiagCoord K n i) = d i := by
  simp [cartanPointEval, cartanDiagCoord_def]

/-- Evaluation of `cartanPointEval d hd` on `cartanDiagInv K n i`. -/
@[simp, grind =] theorem cartanPointEval_diagInv {K : Type u} [CommRing K] {n : ℕ}
    (d : Fin n → K) (hd : ∏ i : Fin n, d i = 1) (i : Fin n) :
    cartanPointEval d hd (cartanDiagInv K n i) = ∏ j ∈ Finset.univ.erase i, d j := by
  simp [cartanDiagInv_def, map_prod]

/-- Counit $\varepsilon_{\mathcal{H}} : \mathcal{O}(\mathcal{H}) \to K$ sending $d_i \mapsto 1$. -/
noncomputable def cartanTorusCounit (K : Type u) [CommRing K] (n : ℕ) :
    CartanTorusCoord K n →ₐ[K] K :=
  cartanPointEval (fun _ : Fin n ↦ (1 : K)) (by simp)

/-- Evaluation of `cartanTorusCounit` on `cartanDiagCoord`. -/
@[simp, grind =] theorem cartanTorusCounit_diagCoord (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin n) : cartanTorusCounit K n (cartanDiagCoord K n i) = 1 := by
  simp [cartanTorusCounit]

/-- Comultiplication $\Delta_{\mathcal{H}} : \mathcal{O}(\mathcal{H}) \to
\mathcal{O}(\mathcal{H}) \otimes_K \mathcal{O}(\mathcal{H})$ sending $d_i \mapsto d_i \otimes d_i$.
-/
noncomputable def cartanTorusComul (K : Type u) [CommRing K] (n : ℕ) :
    CartanTorusCoord K n →ₐ[K] CartanTorusCoord K n ⊗[K] CartanTorusCoord K n :=
  Ideal.Quotient.liftₐ (CartanTorusIdeal K n)
    (MvPolynomial.aeval fun i : Fin n ↦ cartanDiagCoord K n i ⊗ₜ[K] cartanDiagCoord K n i)
    fun f hf ↦ by
      rw [CartanTorusIdeal_def, Ideal.mem_span_singleton] at hf
      rcases hf with ⟨g, rfl⟩
      have htmul (s : Finset (Fin n)) :
          (∏ i ∈ s, cartanDiagCoord K n i ⊗ₜ[K] cartanDiagCoord K n i) =
            (∏ i ∈ s, cartanDiagCoord K n i) ⊗ₜ[K] (∏ i ∈ s, cartanDiagCoord K n i) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp [Algebra.TensorProduct.one_def]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
            Algebra.TensorProduct.tmul_mul_tmul]
      have hprod : (∏ i : Fin n, cartanDiagCoord K n i ⊗ₜ[K] cartanDiagCoord K n i) = 1 := by
        rw [htmul Finset.univ, prod_cartanDiagCoord, Algebra.TensorProduct.one_def]
      simp [hprod]

/-- Evaluation of `cartanTorusComul` on `cartanDiagCoord`. -/
@[simp, grind =] theorem cartanTorusComul_diagCoord (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin n) : cartanTorusComul K n (cartanDiagCoord K n i) =
      cartanDiagCoord K n i ⊗ₜ[K] cartanDiagCoord K n i := by
  nth_rw 1 [cartanTorusComul, cartanDiagCoord_def, ← Ideal.Quotient.mkₐ_eq_mk K]
  rw [← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp, MvPolynomial.aeval_X]

/-! ### 2. Log-Canonical Poisson Brackets $\{-, -\}_V^{\mathcal{H}}$ on $\mathcal{H}$ -/

section CartanTorusPoisson

variable {K : Type u} [CommRing K] [IsAddTorsionFree K] {n : ℕ}

private noncomputable def cartanTorusPolyBracket (V : CartanSkewMatrix K n) :
    MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K →ₗ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.polyBiderivation fun i j ↦
    MvPolynomial.C (V.matrix i j) * MvPolynomial.X i * MvPolynomial.X j

private lemma isPoissonBracket_cartanTorusPolyBracket (V : CartanSkewMatrix K n) :
    (cartanTorusPolyBracket V).IsPoissonBracket := by
  rw [cartanTorusPolyBracket, MvPolynomial.isPoissonBracket_polyBiderivation_iff]
  refine ⟨fun i ↦ by simp, fun i j ↦ by rw [V.apply_swap j i, map_neg]; ring, fun i j k ↦ ?_⟩
  have hstep (a b c : Fin n) :
      MvPolynomial.polyBiderivation
        (fun p q ↦ MvPolynomial.C (V.matrix p q) * MvPolynomial.X p * MvPolynomial.X q)
        (MvPolynomial.X a)
        (MvPolynomial.C (V.matrix b c) * MvPolynomial.X b * MvPolynomial.X c) =
      MvPolynomial.C (V.matrix b c * (V.matrix a b + V.matrix a c)) *
        MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c := by
    rw [mul_assoc, MvPolynomial.polyBiderivation_mul_right, MvPolynomial.polyBiderivation_C_right,
      zero_mul, zero_add, MvPolynomial.polyBiderivation_mul_right,
      MvPolynomial.polyBiderivation_X_X, MvPolynomial.polyBiderivation_X_X]
    simp only [map_mul, map_add]; ring
  rw [hstep, hstep, hstep, V.apply_swap k i, V.apply_swap j i, V.apply_swap k j]
  simp only [map_mul, map_add, map_neg]; ring

private lemma isPoissonIdeal_cartanTorusIdeal (V : CartanSkewMatrix K n) :
    (cartanTorusPolyBracket V).IsPoissonIdeal (CartanTorusIdeal K n) := by
  have hB := isPoissonBracket_cartanTorusPolyBracket V
  rw [CartanTorusIdeal_def]
  refine hB.isPoissonIdeal_span_singleton_of_mem_poissonCenter
    (Subalgebra.sub_mem _ ?_ (Subalgebra.one_mem _))
  rw [hB.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero]
  refine MvPolynomial.derivation_ext fun j ↦ ?_
  rw [zero_apply, hB.hamiltonianDerivation_apply, hB.skew, neg_eq_zero,
    ← hB.hamiltonianDerivation_apply,
    (hB.hamiltonianDerivation (MvPolynomial.X j)).leibniz_prod]
  have hterm (i : Fin n) :
      (∏ k ∈ Finset.univ.erase i, (MvPolynomial.X k : MvPolynomial (Fin n) K)) •
        hB.hamiltonianDerivation (MvPolynomial.X j) (MvPolynomial.X i) =
      MvPolynomial.C (V.matrix j i) * MvPolynomial.X j * ∏ k : Fin n, MvPolynomial.X k := by
    rw [hB.hamiltonianDerivation_apply, smul_eq_mul, cartanTorusPolyBracket,
      MvPolynomial.polyBiderivation_X_X,
      ← Finset.prod_erase_mul Finset.univ (fun k ↦ (MvPolynomial.X k : MvPolynomial (Fin n) K))
        (Finset.mem_univ i)]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← map_sum, V.sum_row_eq_zero j, map_zero, zero_mul]

/-- Log-canonical Poisson bracket $\{d_i, d_j\}_V^{\mathcal{H}} = v_{ij} d_i d_j$ on
`CartanTorusCoord K n` associated with `V : CartanSkewMatrix K n`. -/
noncomputable def cartanTorusBracket (V : CartanSkewMatrix K n) :
    CartanTorusCoord K n →ₗ[K] CartanTorusCoord K n →ₗ[K] CartanTorusCoord K n :=
  (isPoissonBracket_cartanTorusPolyBracket V).quotient (CartanTorusIdeal K n)
    (isPoissonIdeal_cartanTorusIdeal V)

/-- `cartanTorusBracket V` is an algebraic Poisson bracket on `CartanTorusCoord K n`. -/
theorem isPoissonBracket_cartanTorusBracket (V : CartanSkewMatrix K n) :
    (cartanTorusBracket V).IsPoissonBracket :=
  (isPoissonBracket_cartanTorusPolyBracket V).isPoissonBracket_quotient _
    (isPoissonIdeal_cartanTorusIdeal V)

/-- Coordinate formula $\{d_i, d_j\}_V^{\mathcal{H}} = v_{ij} d_i d_j$ on `CartanTorusCoord K n`. -/
@[simp, grind =] theorem cartanTorusBracket_diagCoord (V : CartanSkewMatrix K n) (i j : Fin n) :
    cartanTorusBracket V (cartanDiagCoord K n i) (cartanDiagCoord K n j) =
      V.matrix i j • (cartanDiagCoord K n i * cartanDiagCoord K n j) := by
  rw [cartanDiagCoord_def, cartanDiagCoord_def, cartanTorusBracket,
    LinearMap.IsPoissonBracket.quotient_mk_mk, cartanTorusPolyBracket,
    MvPolynomial.polyBiderivation_X_X, mul_assoc, map_mul, map_mul,
    ← Ideal.Quotient.mkₐ_eq_mk K, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    Algebra.smul_def, Ideal.Quotient.mkₐ_eq_mk]

/-- At `V = 0`, `cartanTorusBracket 0` is the zero bracket. -/
@[simp] theorem cartanTorusBracket_zero : cartanTorusBracket (0 : CartanSkewMatrix K n) = 0 := by
  refine (isPoissonBracket_cartanTorusBracket 0).eq_of_eq_on_generators
    LinearMap.isPoissonBracket_zero (adjoin_range_cartanDiagCoord K n) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; simp

/-- Multiplication on $\mathcal{H}$ (`cartanTorusComul`) is a Poisson morphism from
`cartanTorusBracket (V₁ + V₂)` to `tensorPoisson (cartanTorusBracket V₁) (cartanTorusBracket V₂)`.
-/
theorem isPoissonAlgHom_cartanTorusComul (V₁ V₂ : CartanSkewMatrix K n) :
    LinearMap.IsPoissonAlgHom (cartanTorusBracket (V₁ + V₂))
      (LinearMap.tensorPoisson (cartanTorusBracket V₁) (cartanTorusBracket V₂))
      (cartanTorusComul K n) := by
  refine (isPoissonBracket_cartanTorusBracket (V₁ + V₂)).isPoissonAlgHom_of_eq_on_generators
    ((isPoissonBracket_cartanTorusBracket V₁).tensorPoisson
      (isPoissonBracket_cartanTorusBracket V₂)) (adjoin_range_cartanDiagCoord K n) ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  simp [cartanTorusBracket_diagCoord, LinearMap.tensorPoisson_tmul, add_smul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, Algebra.TensorProduct.tmul_mul_tmul]

/-- Multiplication $(D_1, D_2) \mapsto D_1 D_2$ on $\mathcal{H}$ is a Poisson morphism from
$\mathcal{H}^{\{-V\}} \times \mathcal{H}^{\{V\}}$ to $\mathcal{H}^{\{0\}}$. -/
theorem isPoissonAlgHom_cartanTorusComul_neg_zero (V : CartanSkewMatrix K n) :
    LinearMap.IsPoissonAlgHom (0 : CartanTorusCoord K n →ₗ[K] _)
      (LinearMap.tensorPoisson (cartanTorusBracket (-V)) (cartanTorusBracket V))
      (cartanTorusComul K n) := by
  simpa using isPoissonAlgHom_cartanTorusComul (-V) V

end CartanTorusPoisson

/-! ### 3. Subgroup Restriction and Double Torus Action on $\mathrm{SL}_n$ -/

section DoubleTorusAction

private noncomputable def cartanDiagSLMatrix (K : Type u) [CommRing K] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (CartanTorusCoord K n) :=
  ⟨Matrix.diagonal (cartanDiagCoord K n), by rw [Matrix.det_diagonal, prod_cartanDiagCoord]⟩

/-- Subgroup restriction morphism $\mathcal{O}(\mathrm{SL}_n) \to \mathcal{O}(\mathcal{H})$
corresponding to the diagonal inclusion $\mathcal{H} \hookrightarrow \mathrm{SL}_n$. -/
noncomputable def cartanSubgroupRestr (K : Type u) [CommRing K] (n : ℕ) :
    SLCoord K n →ₐ[K] CartanTorusCoord K n :=
  ((TauCeti.SpecialLinear.pointsMulEquiv (R := K) (A := CartanTorusCoord K n) n).symm
    (cartanDiagSLMatrix K n)).ofConv

/-- Evaluation of `cartanSubgroupRestr` on `slGenericMatrix`. -/
@[simp, grind =] theorem cartanSubgroupRestr_slGenericMatrix (K : Type u) [CommRing K] (n : ℕ)
    (i j : Fin n) : cartanSubgroupRestr K n (slGenericMatrix K n i j) =
      if i = j then cartanDiagCoord K n i else 0 := by
  rw [cartanSubgroupRestr, slGenericMatrix_def,
    TauCeti.SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix]
  exact Matrix.diagonal_apply (cartanDiagCoord K n) i j

private noncomputable def doubleTorusActionSLMatrix (K : Type u) [CommRing K] (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n)
      (CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n)) := by
  let A := CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n)
  let ι₁ : CartanTorusCoord K n →ₐ[K] A := Algebra.TensorProduct.includeLeft
  let ιM : SLCoord K n →ₐ[K] A :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
  let ι₂ : CartanTorusCoord K n →ₐ[K] A :=
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
  refine ⟨Matrix.diagonal (fun i ↦ ι₁ (cartanDiagCoord K n i)) *
    (slGenericMatrix K n).map ιM *
    Matrix.diagonal (fun j ↦ ι₂ (cartanDiagCoord K n j)), ?_⟩
  have hX : ((slGenericMatrix K n).map ιM).det = 1 := by
    change (ιM.mapMatrix (slGenericMatrix K n)).det = 1
    rw [← AlgHom.map_det, det_slGenericMatrix, map_one]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    ← map_prod, ← map_prod, prod_cartanDiagCoord, map_one, map_one, hX, mul_one, mul_one]

/-- Coordinate pullback $\mathcal{O}(\mathrm{SL}_n) \to \mathcal{O}(\mathcal{H}) \otimes_K
(\mathcal{O}(\mathrm{SL}_n) \otimes_K \mathcal{O}(\mathcal{H}))$ of
$(D_1, X, D_2) \mapsto D_1 X D_2$. -/
noncomputable def doubleTorusActionAlgHom (K : Type u) [CommRing K] (n : ℕ) :
    SLCoord K n →ₐ[K] CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) :=
  ((TauCeti.SpecialLinear.pointsMulEquiv (R := K)
    (A := CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n)) n).symm
    (doubleTorusActionSLMatrix K n)).ofConv

/-- Evaluation of `doubleTorusActionAlgHom` on `slGenericMatrix`:
$x_{ij} \mapsto d_{1,i} \otimes (x_{ij} \otimes d_{2,j})$. -/
@[simp, grind =] theorem doubleTorusActionAlgHom_slGenericMatrix (K : Type u) [CommRing K] (n : ℕ)
    (i j : Fin n) : doubleTorusActionAlgHom K n (slGenericMatrix K n i j) =
      cartanDiagCoord K n i ⊗ₜ[K] (slGenericMatrix K n i j ⊗ₜ[K] cartanDiagCoord K n j) := by
  have hLHS : doubleTorusActionAlgHom K n (slGenericMatrix K n i j) =
      (doubleTorusActionSLMatrix K n).1 i j := by
    rw [doubleTorusActionAlgHom, slGenericMatrix_def]
    exact TauCeti.SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix K n _ i j
  dsimp only [doubleTorusActionSLMatrix] at hLHS
  rw [hLHS, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  simp [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul]

/-- Retraction $(\varepsilon_{\mathcal{H}} \otimes \mathrm{id} \otimes \varepsilon_{\mathcal{H}})$
corresponding to the identity section $X \mapsto (I_n, X, I_n)$. -/
noncomputable def doubleTorusActionRetraction (K : Type u) [CommRing K] (n : ℕ) :
    CartanTorusCoord K n ⊗[K] (SLCoord K n ⊗[K] CartanTorusCoord K n) →ₐ[K] SLCoord K n :=
  Algebra.TensorProduct.productMap
    ((Algebra.ofId K (SLCoord K n)).comp (cartanTorusCounit K n))
    (Algebra.TensorProduct.productMap (AlgHom.id K (SLCoord K n))
      ((Algebra.ofId K (SLCoord K n)).comp (cartanTorusCounit K n)))

/-- `doubleTorusActionRetraction K n` is a left inverse to `doubleTorusActionAlgHom K n`. -/
@[simp] theorem doubleTorusActionRetraction_comp (K : Type u) [CommRing K] (n : ℕ) :
    (doubleTorusActionRetraction K n).comp (doubleTorusActionAlgHom K n) =
      AlgHom.id K (SLCoord K n) := by
  refine AlgHom.ext fun f ↦ ?_
  have hf : f ∈ Algebra.adjoin K
      (Set.range fun ij : Fin n × Fin n ↦ slGenericMatrix K n ij.1 ij.2) :=
    adjoin_range_slGenericMatrix K n ▸ Algebra.mem_top
  change doubleTorusActionRetraction K n (doubleTorusActionAlgHom K n f) = f
  refine Algebra.adjoin_induction ?_ (fun r ↦ by simp [doubleTorusActionRetraction])
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) hf
  rintro _ ⟨⟨i, j⟩, rfl⟩; simp [doubleTorusActionRetraction]

/-- `doubleTorusActionAlgHom K n` is injective (contravariant dual to the surjectivity of
$(D_1, X, D_2) \mapsto D_1 X D_2$). -/
theorem doubleTorusActionAlgHom_injective (K : Type u) [CommRing K] (n : ℕ) :
    Function.Injective (doubleTorusActionAlgHom K n) :=
  Function.LeftInverse.injective fun f ↦
    AlgHom.congr_fun (doubleTorusActionRetraction_comp K n) f

section FieldCharZero

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}

/-- The diagonal Cartan subgroup $\mathcal{H}^{\{0\}}$ is a Poisson subgroup of
$(\mathrm{SL}_n, \{-, -\}_{c R_0 + S \pi_0})$ for any `c` and `S`. -/
theorem isPoissonAlgHom_cartanSubgroupRestr_scaled (c : K) (S : CartanSkewMatrix K n) :
    LinearMap.IsPoissonAlgHom (slScaledSklyaninBracket c S)
      (0 : CartanTorusCoord K n →ₗ[K] _) (cartanSubgroupRestr K n) := by
  refine (isPoissonBracket_slScaledSklyaninBracket c S).isPoissonAlgHom_of_eq_on_generators
    LinearMap.isPoissonBracket_zero (adjoin_range_slGenericMatrix K n) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  rw [slScaledSklyaninBracket_entry, map_add, map_smul, map_smul, map_mul, map_mul,
    cartanSubgroupRestr_slGenericMatrix, cartanSubgroupRestr_slGenericMatrix,
    cartanSubgroupRestr_slGenericMatrix, cartanSubgroupRestr_slGenericMatrix,
    LinearMap.zero_apply, LinearMap.zero_apply]
  have hr1 : (c / 2 * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) •
      ((if i = j' then cartanDiagCoord K n i else 0) *
        (if i' = j then cartanDiagCoord K n i' else 0)) = 0 := by
    by_cases h1 : i = j' <;> by_cases h2 : i' = j
    · subst h1; subst h2
      rw [show (i' : ℤ) - (i : ℤ) = -((i : ℤ) - (i' : ℤ)) by ring, intSign_neg,
        neg_add_cancel, mul_zero, zero_smul]
    all_goals simp [h1, h2]
  have hr2 : ((S.matrix i i' - S.matrix j j') / 2) •
      ((if i = j then cartanDiagCoord K n i else 0) *
        (if i' = j' then cartanDiagCoord K n i' else 0)) = 0 := by
    by_cases h1 : i = j <;> by_cases h2 : i' = j' <;> simp [h1, h2]
  rw [hr1, hr2, add_zero]

/-- Scaled double torus action Poisson theorem: $(D_1, X, D_2) \mapsto D_1 X D_2$ is a Poisson
morphism from $\mathcal{H}^{\{\frac{1}{2} S\}} \times (\mathrm{SL}_n, c\,\{-, -\}_{R_0}) \times
\mathcal{H}^{\{-\frac{1}{2} S\}}$ to $(\mathrm{SL}_n, \{-, -\}_{c R_0 + S \pi_0})$. -/
theorem isPoissonAlgHom_doubleTorusAction (c : K) (S : CartanSkewMatrix K n) :
    LinearMap.IsPoissonAlgHom (slScaledSklyaninBracket c S)
      (LinearMap.tensorPoisson (cartanTorusBracket ((2 : K)⁻¹ • S))
        (LinearMap.tensorPoisson (c • slStdSklyaninBracket K n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S)))))
      (doubleTorusActionAlgHom K n) := by
  have hB₁ := isPoissonBracket_cartanTorusBracket ((2 : K)⁻¹ • S)
  have hB₀ := (isPoissonBracket_slStdSklyaninBracket K n).smul c
  have hB₂ := isPoissonBracket_cartanTorusBracket (-((2 : K)⁻¹ • S))
  refine (isPoissonBracket_slScaledSklyaninBracket c S).isPoissonAlgHom_of_eq_on_generators
    (hB₁.tensorPoisson (hB₀.tensorPoisson hB₂)) (adjoin_range_slGenericMatrix K n) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  rw [slScaledSklyaninBracket_entry, map_add, map_smul, map_smul, map_mul, map_mul,
    doubleTorusActionAlgHom_slGenericMatrix, doubleTorusActionAlgHom_slGenericMatrix,
    doubleTorusActionAlgHom_slGenericMatrix, doubleTorusActionAlgHom_slGenericMatrix,
    LinearMap.tensorPoisson_tmul, LinearMap.tensorPoisson_tmul,
    cartanTorusBracket_diagCoord, LinearMap.smul_apply, LinearMap.smul_apply,
    slStdSklyaninBracket_entry, cartanTorusBracket_diagCoord]
  simp only [CartanSkewMatrix.neg_matrix, CartanSkewMatrix.smul_matrix, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp_rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    Algebra.TensorProduct.tmul_mul_tmul]
  rw [mul_comm (cartanDiagCoord K n j') (cartanDiagCoord K n j), smul_smul,
    show c / 2 * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ))) =
      c * ((2 : K)⁻¹ * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) by
      rw [div_eq_mul_inv]; ring]
  let T := (cartanDiagCoord K n i * cartanDiagCoord K n i') ⊗ₜ[K]
    ((slGenericMatrix K n i j * slGenericMatrix K n i' j') ⊗ₜ[K]
      (cartanDiagCoord K n j * cartanDiagCoord K n j'))
  have hS : ((S.matrix i i' - S.matrix j j') / 2) • T =
      ((2 : K)⁻¹ * S.matrix i i') • T + (-(2⁻¹ * S.matrix j j')) • T := by
    rw [← add_smul]; congr 1; rw [div_eq_mul_inv]; ring
  dsimp only [T] at hS
  rw [hS, ← add_assoc, add_comm _ (((2 : K)⁻¹ * S.matrix i i') • _), add_assoc]

/-- Double torus action Poisson theorem: $(D_1, X, D_2) \mapsto D_1 X D_2$ is a Poisson morphism
from $\mathcal{H}^{\{\frac{1}{2} S\}} \times \mathrm{SL}_n^{\{0\}} \times
\mathcal{H}^{\{-\frac{1}{2} S\}}$ to $\mathrm{SL}_n^{\{S\}}$. -/
theorem isPoissonAlgHom_doubleTorusAction_one (S : CartanSkewMatrix K n) :
    LinearMap.IsPoissonAlgHom (slSklyaninBracket S)
      (LinearMap.tensorPoisson (cartanTorusBracket ((2 : K)⁻¹ • S))
        (LinearMap.tensorPoisson (slStdSklyaninBracket K n)
          (cartanTorusBracket (-((2 : K)⁻¹ • S)))))
      (doubleTorusActionAlgHom K n) := by
  simpa [slSklyaninBracket_def] using isPoissonAlgHom_doubleTorusAction (1 : K) S

end FieldCharZero

/-- The diagonal Cartan torus $\mathcal{H}^{\{0\}}$ is a Poisson subgroup of
$\mathrm{SL}_n^{\{0\}}$ (`slStdSklyaninBracket K n`). -/
theorem isPoissonAlgHom_cartanSubgroupRestr (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    LinearMap.IsPoissonAlgHom (slStdSklyaninBracket K n)
      (0 : CartanTorusCoord K n →ₗ[K] _) (cartanSubgroupRestr K n) := by
  rw [slStdSklyaninBracket_def, slSklyaninBracket_def]
  exact isPoissonAlgHom_cartanSubgroupRestr_scaled (1 : K) (0 : CartanSkewMatrix K n)

end DoubleTorusAction

end Papers.arxiv_0909_0361
