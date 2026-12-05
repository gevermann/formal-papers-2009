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

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.Poisson.Localization
public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
public import Papers.arxiv_0909_0361.CartanRMatrix
import TauCeti.RingTheory.Derivation.Basic

/-!
# Sklyanin Poisson-Lie Brackets on $\mathrm{SL}_n$

Formalization of polynomial matrix gradients, the Sklyanin Poisson-Lie brackets $\{-, -\}_{R_0}$
and $\{-, -\}_{R_S}$ on `TauCeti.SpecialLinear.coordinateHopfAlgebra K n`, their entrywise
coordinate formulas, Casimir centrality of $\det X$, and Poisson-Hopf compatibility with matrix
comultiplication from Section 3 of Gekhtman, Shapiro, Stolin, and Vainshtein
(`arXiv:0909.0361v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».MatPoly`, `Papers.«arxiv-0909.0361».matPolyX`,
  `Papers.«arxiv-0909.0361».polyMatrixGrad`, `Papers.«arxiv-0909.0361».rightMatrixGrad`,
  `Papers.«arxiv-0909.0361».leftMatrixGrad`, `Papers.«arxiv-0909.0361».sklyaninPolyFormula`,
  `Papers.«arxiv-0909.0361».sklyaninPolyBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_sklyaninPolyBracket`,
  `Papers.«arxiv-0909.0361».sklyaninPolyBracket_det_left`.
- `Papers.«arxiv-0909.0361».SLCoord`, `Papers.«arxiv-0909.0361».slGenericMatrix`,
  `Papers.«arxiv-0909.0361».glScaledSklyaninBracket`,
  `Papers.«arxiv-0909.0361».slScaledSklyaninBracket`, `Papers.«arxiv-0909.0361».slSklyaninBracket`,
  `Papers.«arxiv-0909.0361».slStdSklyaninBracket`,
  `Papers.«arxiv-0909.0361».slScaledSklyaninBracket_entry`,
  `Papers.«arxiv-0909.0361».slSklyaninBracket_entry`,
  `Papers.«arxiv-0909.0361».slStdSklyaninBracket_entry`,
  `Papers.«arxiv-0909.0361».isPoissonHopfAlgebra_slScaledSklyaninBracket`,
  `Papers.«arxiv-0909.0361».isPoissonHopfAlgebra_slSklyaninBracket`,
  `Papers.«arxiv-0909.0361».isPoissonHopfAlgebra_slStdSklyaninBracket`.

## Source correspondence

- `poisongrass2.tex`:
  - Section 3, Eqs. (3.2)–(3.4) (lines 470–504):
    `Papers.«arxiv-0909.0361».polyMatrixGrad`, `Papers.«arxiv-0909.0361».rightMatrixGrad`,
    `Papers.«arxiv-0909.0361».leftMatrixGrad`, `Papers.«arxiv-0909.0361».sklyaninPolyFormula`,
    `Papers.«arxiv-0909.0361».sklyaninPolyBracket_eq_formula`.
  - Section 3, Eqs. (3.6) and (3.8) (lines 528–559):
    `Papers.«arxiv-0909.0361».slStdSklyaninBracket_entry`,
    `Papers.«arxiv-0909.0361».slSklyaninBracket_entry`,
    `Papers.«arxiv-0909.0361».isPoissonHopfAlgebra_slSklyaninBracket`,
    `Papers.«arxiv-0909.0361».isPoissonHopfAlgebra_slStdSklyaninBracket`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped TensorProduct Matrix

universe u

/-! ### 1. Polynomial Matrix Gradients and the Sklyanin Bracket Formula -/

/-- Polynomial ring in $n^2$ matrix entries $x_{ij}$ over `K`. -/
abbrev MatPoly (K : Type*) [CommRing K] (n : ℕ) : Type _ := MvPolynomial (Fin n × Fin n) K

/-- Generic $n \times n$ matrix $X = (x_{ij})$ over `MatPoly K n`. -/
noncomputable def matPolyX (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MatPoly K n) := Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Matrix formula for `matPolyX`. -/
theorem matPolyX_def (K : Type*) [CommRing K] (n : ℕ) :
    matPolyX K n = Matrix.of fun i j ↦ MvPolynomial.X (i, j) := by rfl

/-- Entrywise evaluation of `matPolyX`. -/
@[simp, grind =] theorem matPolyX_apply (K : Type*) [CommRing K] (n : ℕ) (i j : Fin n) :
    matPolyX K n i j = MvPolynomial.X (i, j) := by rfl

section PolyGradients

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Transposed matrix gradient $\mathrm{grad}\, f(x) = (\partial f / \partial x_{ji})_{i,j}$. -/
noncomputable def polyMatrixGrad (f : MatPoly K n) : Matrix (Fin n) (Fin n) (MatPoly K n) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (j, i) f

/-- Matrix formula for `polyMatrixGrad`. -/
theorem polyMatrixGrad_def (f : MatPoly K n) :
    polyMatrixGrad f = Matrix.of fun i j ↦ MvPolynomial.pderiv (j, i) f := by rfl

/-- Entrywise evaluation of `polyMatrixGrad`. -/
@[simp, grind =] theorem polyMatrixGrad_apply (f : MatPoly K n) (i j : Fin n) :
    polyMatrixGrad f i j = MvPolynomial.pderiv (j, i) f := by rfl

/-- Right-invariant matrix gradient $\nabla f(x) = x \,\mathrm{grad}\, f(x)$ on `MatPoly K n`. -/
noncomputable def rightMatrixGrad (f : MatPoly K n) : Matrix (Fin n) (Fin n) (MatPoly K n) :=
  matPolyX K n * polyMatrixGrad f

/-- Unapplied definitional equality for `rightMatrixGrad`. -/
theorem rightMatrixGrad_def :
    rightMatrixGrad (K := K) (n := n) = fun f ↦ matPolyX K n * polyMatrixGrad f := by rfl

/-- Evaluation of `rightMatrixGrad`. -/
@[simp, grind =] theorem rightMatrixGrad_apply (f : MatPoly K n) :
    rightMatrixGrad f = matPolyX K n * polyMatrixGrad f := by rfl

/-- Left-invariant matrix gradient $\nabla' f(x) = \mathrm{grad}\, f(x)\, x$ on `MatPoly K n`. -/
noncomputable def leftMatrixGrad (f : MatPoly K n) : Matrix (Fin n) (Fin n) (MatPoly K n) :=
  polyMatrixGrad f * matPolyX K n

/-- Unapplied definitional equality for `leftMatrixGrad`. -/
theorem leftMatrixGrad_def :
    leftMatrixGrad (K := K) (n := n) = fun f ↦ polyMatrixGrad f * matPolyX K n := by rfl

/-- Evaluation of `leftMatrixGrad`. -/
@[simp, grind =] theorem leftMatrixGrad_apply (f : MatPoly K n) :
    leftMatrixGrad f = polyMatrixGrad f * matPolyX K n := by rfl

/-- Base-changed operator $c R_0 + S \pi_0$ on `Matrix (Fin n) (Fin n) (MatPoly K n)`. -/
noncomputable def glScaledBdEndPoly (c : K) (S : CartanSkewMatrix K n) :
    Module.End (MatPoly K n) (Matrix (Fin n) (Fin n) (MatPoly K n)) :=
  glScaledBdEnd (MvPolynomial.C c) (S.map MvPolynomial.C)

/-- Definitional formula for `glScaledBdEndPoly`. -/
theorem glScaledBdEndPoly_def (c : K) (S : CartanSkewMatrix K n) :
    glScaledBdEndPoly c S = glScaledBdEnd (MvPolynomial.C c) (S.map MvPolynomial.C) := by rfl

/-- Entrywise formula for `glScaledBdEndPoly`. -/
@[simp, grind =] theorem glScaledBdEndPoly_apply (c : K) (S : CartanSkewMatrix K n)
    (M : Matrix (Fin n) (Fin n) (MatPoly K n)) (i j : Fin n) :
    glScaledBdEndPoly c S M i j =
      MvPolynomial.C c * (intSign ((j : ℤ) - (i : ℤ)) * M i j) +
        if i = j then ∑ k : Fin n, MvPolynomial.C (S.matrix i k) * M k k else 0 := by
  rw [glScaledBdEndPoly_def, glScaledBdEnd_apply]; simp [CartanSkewMatrix.map_matrix]

/-- Jacobi determinant derivative identity: $\mathrm{grad}(\det X) = \mathrm{adj}(X)$. -/
theorem polyMatrixGrad_det : polyMatrixGrad (matPolyX K n).det = (matPolyX K n).adjugate := by
  refine Matrix.ext fun i j ↦ ?_
  rw [polyMatrixGrad_apply, Matrix.adjugate_apply, Matrix.det_apply', Matrix.det_apply',
    map_sum (MvPolynomial.pderiv (j, i))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← zsmul_eq_mul, map_zsmul (MvPolynomial.pderiv (R := K) (j, i)), zsmul_eq_mul]; congr 1
  rw [(MvPolynomial.pderiv (R := K) (j, i)).leibniz_prod,
    Finset.sum_eq_single (σ.symm j) (fun m _ hm ↦ ?_) (by simp)]
  · rw [smul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm j)),
      show (∏ k ∈ Finset.univ.erase (σ.symm j), matPolyX K n (σ k) k) =
        ∏ k ∈ Finset.univ.erase (σ.symm j), (matPolyX K n).updateRow j (Pi.single i 1) (σ k) k from
        Finset.prod_congr rfl fun k hk ↦ (congrFun (Matrix.updateRow_ne fun h : σ k = j ↦
          Finset.ne_of_mem_erase hk (by rw [← h, Equiv.symm_apply_apply])) k).symm,
      Equiv.apply_symm_apply, Matrix.updateRow_self, matPolyX_apply, MvPolynomial.pderiv_X,
      mul_comm]; congr 1; simp [Pi.single_apply]
  · rw [smul_eq_mul, matPolyX_apply, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne' (fun h ↦ hm (by rw [(Prod.mk.inj h).1, Equiv.symm_apply_apply])),
      mul_zero]

/-- Right-invariant gradient of $\det X$ equals $(\det X) I_n$. -/
theorem rightMatrixGrad_det :
    rightMatrixGrad (matPolyX K n).det = (matPolyX K n).det • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [rightMatrixGrad_apply, polyMatrixGrad_det, Matrix.mul_adjugate]

/-- Left-invariant gradient of $\det X$ equals $(\det X) I_n$. -/
theorem leftMatrixGrad_det :
    leftMatrixGrad (matPolyX K n).det = (matPolyX K n).det • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [leftMatrixGrad_apply, polyMatrixGrad_det, Matrix.adjugate_mul]

private lemma leftMatrixGrad_X (i j a b : Fin n) :
    leftMatrixGrad (MvPolynomial.X (i, j) : MatPoly K n) a b =
      if a = j then MvPolynomial.X (i, b) else 0 := by
  rw [leftMatrixGrad_apply, Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hki ↦ ?_) (by simp)]
  · simp [polyMatrixGrad_apply, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  · rw [polyMatrixGrad_apply, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne (fun h ↦ hki (Prod.mk.inj h).1.symm), zero_mul]

private lemma rightMatrixGrad_X (i j a b : Fin n) :
    rightMatrixGrad (MvPolynomial.X (i, j) : MatPoly K n) a b =
      if b = i then MvPolynomial.X (a, j) else 0 := by
  rw [rightMatrixGrad_apply, Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)]
  · simp [polyMatrixGrad_apply, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
  · rw [polyMatrixGrad_apply, MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne (fun h ↦ hkj (Prod.mk.inj h).2.symm), mul_zero]

end PolyGradients

private lemma intSign_intCast {R : Type*} [Ring R] (z : ℤ) : ((intSign z : ℤ) : R) = intSign z := by
  rw [intSign_def, intSign_def]; split_ifs <;> simp

section PolySklyanin
section FieldDefs
variable {K : Type*} [Field K] {n : ℕ}

/-- Matrix-gradient trace formula for the Sklyanin bracket on `MatPoly K n`. -/
noncomputable def sklyaninPolyFormula (c : K) (S : CartanSkewMatrix K n)
    (f₁ f₂ : MatPoly K n) : MatPoly K n :=
  (2 : K)⁻¹ • Matrix.trace (glScaledBdEndPoly c S (leftMatrixGrad f₁) * leftMatrixGrad f₂) -
    (2 : K)⁻¹ • Matrix.trace (glScaledBdEndPoly c S (rightMatrixGrad f₁) * rightMatrixGrad f₂)

/-- Definitional unfolding of `sklyaninPolyFormula`. -/
theorem sklyaninPolyFormula_def (c : K) (S : CartanSkewMatrix K n) (f₁ f₂ : MatPoly K n) :
    sklyaninPolyFormula c S f₁ f₂ =
      (2 : K)⁻¹ • Matrix.trace (glScaledBdEndPoly c S (leftMatrixGrad f₁) * leftMatrixGrad f₂) -
        (2 : K)⁻¹ •
          Matrix.trace (glScaledBdEndPoly c S (rightMatrixGrad f₁) * rightMatrixGrad f₂) := by rfl

/-- Coordinate structure polynomials of the scaled Sklyanin bracket on `MatPoly K n`. -/
noncomputable def sklyaninStructurePoly (c : K) (S : CartanSkewMatrix K n)
    (u v : Fin n × Fin n) : MatPoly K n :=
  MvPolynomial.C (c / 2 * (intSign ((v.1 : ℤ) - (u.1 : ℤ)) + intSign ((v.2 : ℤ) - (u.2 : ℤ)))) *
      MvPolynomial.X (u.1, v.2) * MvPolynomial.X (v.1, u.2) +
    MvPolynomial.C ((S.matrix u.1 v.1 - S.matrix u.2 v.2) / 2) * MvPolynomial.X u * MvPolynomial.X v

/-- Entrywise evaluation of `sklyaninStructurePoly`. -/
@[simp, grind =] theorem sklyaninStructurePoly_apply (c : K) (S : CartanSkewMatrix K n)
    (i j i' j' : Fin n) :
    sklyaninStructurePoly c S (i, j) (i', j') =
      MvPolynomial.C (c / 2 * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) *
          MvPolynomial.X (i, j') * MvPolynomial.X (i', j) +
        MvPolynomial.C ((S.matrix i i' - S.matrix j j') / 2) *
          MvPolynomial.X (i, j) * MvPolynomial.X (i', j') := by rfl

/-- Polynomial Sklyanin biderivation on `MatPoly K n` associated with `c` and `S`. -/
noncomputable def sklyaninPolyBracket (c : K) (S : CartanSkewMatrix K n) :
    MatPoly K n →ₗ[K] MatPoly K n →ₗ[K] MatPoly K n :=
  MvPolynomial.polyBiderivation (sklyaninStructurePoly c S)

/-- Definitional formula for `sklyaninPolyBracket`. -/
theorem sklyaninPolyBracket_def (c : K) (S : CartanSkewMatrix K n) :
    sklyaninPolyBracket c S = MvPolynomial.polyBiderivation (sklyaninStructurePoly c S) := by rfl

/-- Value of `sklyaninPolyBracket c S` on coordinate generators `X (i, j)` and `X (i', j')`. -/
@[simp, grind =] theorem sklyaninPolyBracket_X_X (c : K) (S : CartanSkewMatrix K n)
    (i j i' j' : Fin n) :
    sklyaninPolyBracket c S (MvPolynomial.X (i, j)) (MvPolynomial.X (i', j')) =
      MvPolynomial.C (c / 2 * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) *
          MvPolynomial.X (i, j') * MvPolynomial.X (i', j) +
        MvPolynomial.C ((S.matrix i i' - S.matrix j j') / 2) *
          MvPolynomial.X (i, j) * MvPolynomial.X (i', j') := by
  rw [sklyaninPolyBracket_def, MvPolynomial.polyBiderivation_X_X, sklyaninStructurePoly_apply]

/-- The matrix-gradient trace formula `sklyaninPolyFormula c S` coincides with the polynomial
biderivation `sklyaninPolyBracket c S` on all polynomials `f₁, f₂ : MatPoly K n`. -/
theorem sklyaninPolyBracket_eq_formula (c : K) (S : CartanSkewMatrix K n) (f₁ f₂ : MatPoly K n) :
    sklyaninPolyBracket c S f₁ f₂ = sklyaninPolyFormula c S f₁ f₂ := by
  have hp_add (f g : MatPoly K n) : polyMatrixGrad (f + g) = polyMatrixGrad f + polyMatrixGrad g :=
    Matrix.ext fun a b ↦ by simp [polyMatrixGrad_apply]
  have hp_smul (r : K) (f : MatPoly K n) : polyMatrixGrad (r • f) = r • polyMatrixGrad f :=
    Matrix.ext fun a b ↦ by simp [polyMatrixGrad_apply]
  have hp_mul (f g : MatPoly K n) :
      polyMatrixGrad (f * g) = f • polyMatrixGrad g + g • polyMatrixGrad f :=
    Matrix.ext fun a b ↦ by simp [polyMatrixGrad_apply, Derivation.leibniz]
  have hL_add (f g : MatPoly K n) : leftMatrixGrad (f + g) = leftMatrixGrad f + leftMatrixGrad g :=
    by rw [leftMatrixGrad_apply, hp_add, add_mul, ← leftMatrixGrad_apply, ← leftMatrixGrad_apply]
  have hR_add (f g : MatPoly K n) :
      rightMatrixGrad (f + g) = rightMatrixGrad f + rightMatrixGrad g := by
    rw [rightMatrixGrad_apply, hp_add, mul_add, ← rightMatrixGrad_apply, ← rightMatrixGrad_apply]
  have hL_smul (r : K) (f : MatPoly K n) : leftMatrixGrad (r • f) = r • leftMatrixGrad f := by
    rw [leftMatrixGrad_apply, hp_smul, smul_mul_assoc, ← leftMatrixGrad_apply]
  have hR_smul (r : K) (f : MatPoly K n) : rightMatrixGrad (r • f) = r • rightMatrixGrad f := by
    rw [rightMatrixGrad_apply, hp_smul, mul_smul_comm, ← rightMatrixGrad_apply]
  have hKsmul (r : K) (M : Matrix (Fin n) (Fin n) (MatPoly K n)) :
      glScaledBdEndPoly c S (r • M) = r • glScaledBdEndPoly c S M := by
    rw [show r • M = (MvPolynomial.C r : MatPoly K n) • M from
      Matrix.ext fun a b ↦ by simp [Algebra.smul_def], map_smul]
    exact Matrix.ext fun a b ↦ by simp [Algebra.smul_def]
  let B : MatPoly K n →ₗ[K] MatPoly K n →ₗ[K] MatPoly K n :=
    LinearMap.mk₂ K (sklyaninPolyFormula c S)
      (fun f g h ↦ by simp only [sklyaninPolyFormula_def, hL_add, hR_add, map_add, add_mul,
        Matrix.trace_add, smul_add]; abel)
      (fun r f h ↦ by simp only [sklyaninPolyFormula_def, hL_smul, hR_smul, hKsmul, smul_mul_assoc,
        Matrix.trace_smul]; rw [smul_comm, smul_comm (2 : K)⁻¹, smul_sub])
      (fun f g h ↦ by simp only [sklyaninPolyFormula_def, hL_add, hR_add, mul_add,
        Matrix.trace_add, smul_add]; abel)
      (fun r f h ↦ by simp only [sklyaninPolyFormula_def, hL_smul, hR_smul, mul_smul_comm,
        Matrix.trace_smul]; rw [smul_comm, smul_comm (2 : K)⁻¹, smul_sub])
  have hL_mul (f g : MatPoly K n) :
      leftMatrixGrad (f * g) = f • leftMatrixGrad g + g • leftMatrixGrad f := by
    rw [leftMatrixGrad_apply, hp_mul, add_mul, smul_mul_assoc, smul_mul_assoc,
      leftMatrixGrad_apply, leftMatrixGrad_apply]
  have hR_mul (f g : MatPoly K n) :
      rightMatrixGrad (f * g) = f • rightMatrixGrad g + g • rightMatrixGrad f := by
    rw [rightMatrixGrad_apply, hp_mul, mul_add, mul_smul_comm, mul_smul_comm,
      rightMatrixGrad_apply, rightMatrixGrad_apply]
  suffices hEq : B = sklyaninPolyBracket c S from
    (congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hEq) f₁)) f₂).symm
  refine MvPolynomial.eq_polyBiderivation_of_biderivation (sklyaninStructurePoly c S)
    (fun f g h ↦ ?_) (fun f g h ↦ ?_) (fun ⟨i, j⟩ ⟨i', j'⟩ ↦ ?_)
  · change sklyaninPolyFormula c S (f * g) h =
      sklyaninPolyFormula c S f h * g + f * sklyaninPolyFormula c S g h
    simp only [sklyaninPolyFormula_def, hL_mul, hR_mul, map_add, map_smul, add_mul, smul_mul_assoc,
      Matrix.trace_add, Matrix.trace_smul]; simp only [smul_eq_mul, Algebra.smul_def]; ring
  · change sklyaninPolyFormula c S f (g * h) =
      sklyaninPolyFormula c S f g * h + g * sklyaninPolyFormula c S f h
    simp only [sklyaninPolyFormula_def, hL_mul, hR_mul, mul_add, mul_smul_comm, Matrix.trace_add,
      Matrix.trace_smul]; simp only [smul_eq_mul, Algebra.smul_def]; ring
  · change sklyaninPolyFormula c S (MvPolynomial.X (i, j)) (MvPolynomial.X (i', j')) = _
    rw [sklyaninPolyFormula_def, sklyaninStructurePoly_apply]
    have hL : Matrix.trace (glScaledBdEndPoly c S (leftMatrixGrad (MvPolynomial.X (i, j))) *
        leftMatrixGrad (MvPolynomial.X (i', j'))) =
        MvPolynomial.C c * intSign ((j' : ℤ) - (j : ℤ)) *
          MvPolynomial.X (i, j') * MvPolynomial.X (i', j) -
          MvPolynomial.C (S.matrix j j') * MvPolynomial.X (i, j) * MvPolynomial.X (i', j') := by
      rw [Matrix.trace, Finset.sum_congr rfl fun a _ ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single j'
          (fun b _ hbj ↦ by rw [leftMatrixGrad_X, ite_eq_right_iff.mpr fun h ↦ absurd h hbj,
            mul_zero]) (by simp), leftMatrixGrad_X,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, glScaledBdEndPoly_apply]]
      simp only [leftMatrixGrad_X, mul_ite, ite_mul, mul_zero, zero_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [S.apply_swap j j', map_neg]; ring
    have hR : Matrix.trace (glScaledBdEndPoly c S (rightMatrixGrad (MvPolynomial.X (i, j))) *
        rightMatrixGrad (MvPolynomial.X (i', j'))) =
        -(MvPolynomial.C c * intSign ((i' : ℤ) - (i : ℤ)) *
          MvPolynomial.X (i, j') * MvPolynomial.X (i', j)) -
          MvPolynomial.C (S.matrix i i') * MvPolynomial.X (i, j) * MvPolynomial.X (i', j') := by
      rw [Matrix.trace, Finset.sum_eq_single i' (fun a _ hai ↦ by
          rw [Matrix.diag_apply, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun b _ ↦ by
            rw [rightMatrixGrad_X, ite_eq_right_iff.mpr fun h ↦ absurd h hai, mul_zero])
        (by simp), Matrix.diag_apply, Matrix.mul_apply,
        Finset.sum_congr rfl fun b _ ↦ by
          rw [rightMatrixGrad_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, glScaledBdEndPoly_apply]]
      simp only [rightMatrixGrad_X, mul_ite, ite_mul, mul_zero, zero_mul, add_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show (i : ℤ) - (i' : ℤ) = -((i' : ℤ) - (i : ℤ)) by ring, intSign_neg,
        S.apply_swap i i', map_neg]; ring
    have hint (z : ℤ) : (intSign z : MatPoly K n) = MvPolynomial.C (intSign z : K) := by
      rw [intSign_def, intSign_def]; split_ifs <;> simp
    rw [hL, hR, hint, hint, Algebra.smul_def, Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
    simp only [map_add, map_sub, map_mul, div_eq_mul_inv]; ring

end FieldDefs

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

private lemma intSign_triple_cyc (x y z : ℤ) :
    (intSign (z - y) * intSign (x - z) + intSign (x - z) * intSign (y - x) +
      intSign (y - x) * intSign (z - y) : ℤ) = if x = y ∧ y = z then 0 else -1 := by
  simp only [intSign_def]; split_ifs <;> omega

omit [CharZero K] in
private lemma jacobi_sklyanin_aux (F : (Fin n × Fin n) → (Fin n × Fin n) → MatPoly K n)
    (a b : Fin n → Fin n → K) (ha : ∀ i j, a j i = -a i j) (hb : ∀ i j, b j i = -b i j)
    (hF : ∀ u v, F u v =
      MvPolynomial.C (a u.1 v.1 + a u.2 v.2) * MvPolynomial.X (u.1, v.2) *
        MvPolynomial.X (v.1, u.2) +
        MvPolynomial.C (b u.1 v.1 - b u.2 v.2) * MvPolynomial.X u * MvPolynomial.X v)
    (i₁ j₁ i₂ j₂ i₃ j₃ : Fin n) :
    MvPolynomial.polyBiderivation F (MvPolynomial.X (i₁, j₁)) (F (i₂, j₂) (i₃, j₃)) +
      MvPolynomial.polyBiderivation F (MvPolynomial.X (i₂, j₂)) (F (i₃, j₃) (i₁, j₁)) +
      MvPolynomial.polyBiderivation F (MvPolynomial.X (i₃, j₃)) (F (i₁, j₁) (i₂, j₂)) =
      MvPolynomial.C ((a j₂ j₃ * a j₃ j₁ + a j₃ j₁ * a j₁ j₂ + a j₁ j₂ * a j₂ j₃) -
          (a i₂ i₃ * a i₃ i₁ + a i₃ i₁ * a i₁ i₂ + a i₁ i₂ * a i₂ i₃)) *
        (MvPolynomial.X (i₁, j₂) * MvPolynomial.X (i₂, j₃) * MvPolynomial.X (i₃, j₁) -
          MvPolynomial.X (i₁, j₃) * MvPolynomial.X (i₂, j₁) * MvPolynomial.X (i₃, j₂)) := by
  let α : (Fin n × Fin n) → (Fin n × Fin n) → K := fun u v ↦ a u.1 v.1 + a u.2 v.2
  let β : (Fin n × Fin n) → (Fin n × Fin n) → K := fun u v ↦ b u.1 v.1 - b u.2 v.2
  have hstep (p₁ q₁ p₂ q₂ p₃ q₃ : Fin n) :
      MvPolynomial.polyBiderivation F (MvPolynomial.X (p₁, q₁)) (F (p₂, q₂) (p₃, q₃)) =
        MvPolynomial.C (β (p₂, q₂) (p₃, q₃) * (β (p₁, q₁) (p₂, q₂) + β (p₁, q₁) (p₃, q₃))) *
          (MvPolynomial.X (p₁, q₁) * MvPolynomial.X (p₂, q₂) * MvPolynomial.X (p₃, q₃)) +
        MvPolynomial.C (α (p₂, q₂) (p₃, q₃) * (β (p₁, q₁) (p₂, q₃) + β (p₁, q₁) (p₃, q₂))) *
          (MvPolynomial.X (p₁, q₁) * MvPolynomial.X (p₂, q₃) * MvPolynomial.X (p₃, q₂)) +
        MvPolynomial.C (β (p₂, q₂) (p₃, q₃) * α (p₁, q₁) (p₂, q₂)) *
          (MvPolynomial.X (p₁, q₂) * MvPolynomial.X (p₂, q₁) * MvPolynomial.X (p₃, q₃)) +
        MvPolynomial.C (β (p₂, q₂) (p₃, q₃) * α (p₁, q₁) (p₃, q₃)) *
          (MvPolynomial.X (p₁, q₃) * MvPolynomial.X (p₂, q₂) * MvPolynomial.X (p₃, q₁)) +
        MvPolynomial.C (α (p₂, q₂) (p₃, q₃) * α (p₁, q₁) (p₃, q₂)) *
          (MvPolynomial.X (p₁, q₂) * MvPolynomial.X (p₂, q₃) * MvPolynomial.X (p₃, q₁)) +
        MvPolynomial.C (α (p₂, q₂) (p₃, q₃) * α (p₁, q₁) (p₂, q₃)) *
          (MvPolynomial.X (p₁, q₃) * MvPolynomial.X (p₂, q₁) * MvPolynomial.X (p₃, q₂)) := by
    have hF' : F (p₂, q₂) (p₃, q₃) =
        MvPolynomial.C (α (p₂, q₂) (p₃, q₃)) * (MvPolynomial.X (p₂, q₃) * MvPolynomial.X (p₃, q₂)) +
          MvPolynomial.C (β (p₂, q₂) (p₃, q₃)) *
            (MvPolynomial.X (p₂, q₂) * MvPolynomial.X (p₃, q₃)) := by rw [hF]; ring
    dsimp only [α, β] at hF' ⊢
    simp only [hF', map_add, map_sub, MvPolynomial.polyBiderivation_mul_right,
      MvPolynomial.polyBiderivation_C_right, MvPolynomial.polyBiderivation_X_X, hF, map_mul,
      zero_mul, zero_add]; ring
  rw [hstep, hstep, hstep]
  have hcollect (c₁ c₂ c₃ c₄ c₅ c₆ d₁ d₂ d₃ d₄ d₅ d₆ e₁ e₂ e₃ e₄ e₅ e₆ : K)
      (x₁₁ x₁₂ x₁₃ x₂₁ x₂₂ x₂₃ x₃₁ x₃₂ x₃₃ : MatPoly K n) :
      (MvPolynomial.C c₁ * (x₁₁ * x₂₂ * x₃₃) + MvPolynomial.C c₂ * (x₁₁ * x₂₃ * x₃₂) +
        MvPolynomial.C c₃ * (x₁₂ * x₂₁ * x₃₃) + MvPolynomial.C c₄ * (x₁₃ * x₂₂ * x₃₁) +
        MvPolynomial.C c₅ * (x₁₂ * x₂₃ * x₃₁) + MvPolynomial.C c₆ * (x₁₃ * x₂₁ * x₃₂)) +
      (MvPolynomial.C d₁ * (x₂₂ * x₃₃ * x₁₁) + MvPolynomial.C d₂ * (x₂₂ * x₃₁ * x₁₃) +
        MvPolynomial.C d₃ * (x₂₃ * x₃₂ * x₁₁) + MvPolynomial.C d₄ * (x₂₁ * x₃₃ * x₁₂) +
        MvPolynomial.C d₅ * (x₂₃ * x₃₁ * x₁₂) + MvPolynomial.C d₆ * (x₂₁ * x₃₂ * x₁₃)) +
      (MvPolynomial.C e₁ * (x₃₃ * x₁₁ * x₂₂) + MvPolynomial.C e₂ * (x₃₃ * x₁₂ * x₂₁) +
        MvPolynomial.C e₃ * (x₃₁ * x₁₃ * x₂₂) + MvPolynomial.C e₄ * (x₃₂ * x₁₁ * x₂₃) +
        MvPolynomial.C e₅ * (x₃₁ * x₁₂ * x₂₃) + MvPolynomial.C e₆ * (x₃₂ * x₁₃ * x₂₁)) =
      MvPolynomial.C (c₁ + d₁ + e₁) * (x₁₁ * x₂₂ * x₃₃) +
        MvPolynomial.C (c₂ + d₃ + e₄) * (x₁₁ * x₂₃ * x₃₂) +
        MvPolynomial.C (c₃ + d₄ + e₂) * (x₁₂ * x₂₁ * x₃₃) +
        MvPolynomial.C (c₄ + d₂ + e₃) * (x₁₃ * x₂₂ * x₃₁) +
        MvPolynomial.C (c₅ + d₅ + e₅) * (x₁₂ * x₂₃ * x₃₁) +
        MvPolynomial.C (c₆ + d₆ + e₆) * (x₁₃ * x₂₁ * x₃₂) := by simp only [map_add]; ring
  rw [hcollect,
    show β (i₂, j₂) (i₃, j₃) * (β (i₁, j₁) (i₂, j₂) + β (i₁, j₁) (i₃, j₃)) +
        β (i₃, j₃) (i₁, j₁) * (β (i₂, j₂) (i₃, j₃) + β (i₂, j₂) (i₁, j₁)) +
        β (i₁, j₁) (i₂, j₂) * (β (i₃, j₃) (i₁, j₁) + β (i₃, j₃) (i₂, j₂)) = 0 by
      dsimp only [β]; rw [hb i₁ i₃, hb i₁ i₂, hb i₂ i₃, hb j₁ j₃, hb j₁ j₂, hb j₂ j₃]; ring,
    show α (i₂, j₂) (i₃, j₃) * (β (i₁, j₁) (i₂, j₃) + β (i₁, j₁) (i₃, j₂)) +
        β (i₃, j₃) (i₁, j₁) * α (i₂, j₂) (i₃, j₃) +
        β (i₁, j₁) (i₂, j₂) * α (i₃, j₃) (i₂, j₂) = 0 by
      dsimp only [α, β]; rw [ha i₂ i₃, ha j₂ j₃, hb i₁ i₃, hb j₁ j₃]; ring,
    show β (i₂, j₂) (i₃, j₃) * α (i₁, j₁) (i₂, j₂) + β (i₃, j₃) (i₁, j₁) * α (i₂, j₂) (i₁, j₁) +
        α (i₁, j₁) (i₂, j₂) * (β (i₃, j₃) (i₁, j₂) + β (i₃, j₃) (i₂, j₁)) = 0 by
      dsimp only [α, β]; rw [ha i₁ i₂, ha j₁ j₂, hb i₁ i₃, hb i₂ i₃, hb j₁ j₃, hb j₂ j₃]; ring,
    show β (i₂, j₂) (i₃, j₃) * α (i₁, j₁) (i₃, j₃) +
        α (i₃, j₃) (i₁, j₁) * (β (i₂, j₂) (i₃, j₁) + β (i₂, j₂) (i₁, j₃)) +
        β (i₁, j₁) (i₂, j₂) * α (i₃, j₃) (i₁, j₁) = 0 by
      dsimp only [α, β]; rw [ha i₃ i₁, ha j₃ j₁, hb i₂ i₁, hb j₂ j₁]; ring,
    show α (i₂, j₂) (i₃, j₃) * α (i₁, j₁) (i₃, j₂) + α (i₃, j₃) (i₁, j₁) * α (i₂, j₂) (i₁, j₃) +
        α (i₁, j₁) (i₂, j₂) * α (i₃, j₃) (i₂, j₁) =
        (a j₂ j₃ * a j₃ j₁ + a j₃ j₁ * a j₁ j₂ + a j₁ j₂ * a j₂ j₃) -
          (a i₂ i₃ * a i₃ i₁ + a i₃ i₁ * a i₁ i₂ + a i₁ i₂ * a i₂ i₃) by
      dsimp only [α]; rw [ha i₃ i₁, ha i₁ i₂, ha i₂ i₃]; ring,
    show α (i₂, j₂) (i₃, j₃) * α (i₁, j₁) (i₂, j₃) + α (i₃, j₃) (i₁, j₁) * α (i₂, j₂) (i₃, j₁) +
        α (i₁, j₁) (i₂, j₂) * α (i₃, j₃) (i₁, j₂) =
        -((a j₂ j₃ * a j₃ j₁ + a j₃ j₁ * a j₁ j₂ + a j₁ j₂ * a j₂ j₃) -
          (a i₂ i₃ * a i₃ i₁ + a i₃ i₁ * a i₁ i₂ + a i₁ i₂ * a i₂ i₃)) by
      dsimp only [α]; rw [ha j₃ j₁, ha j₁ j₂, ha j₂ j₃]; ring,
    map_zero, map_neg]
  ring

/-- For every `c : K` and `S : CartanSkewMatrix K n`, `sklyaninPolyBracket c S` is an algebraic
Poisson bracket on `MatPoly K n`. -/
theorem isPoissonBracket_sklyaninPolyBracket (c : K) (S : CartanSkewMatrix K n) :
    (sklyaninPolyBracket c S).IsPoissonBracket := by
  rw [sklyaninPolyBracket_def, MvPolynomial.isPoissonBracket_polyBiderivation_iff]
  let a : Fin n → Fin n → K := fun i j ↦ c / 2 * intSign ((j : ℤ) - (i : ℤ))
  let b : Fin n → Fin n → K := fun i j ↦ S.matrix i j / 2
  have ha (i j : Fin n) : a j i = -a i j := by
    dsimp only [a]; rw [show (i : ℤ) - (j : ℤ) = -((j : ℤ) - (i : ℤ)) by ring, intSign_neg]; ring
  have hb (i j : Fin n) : b j i = -b i j := by dsimp only [b]; rw [S.apply_swap j i]; ring
  have hF (u v : Fin n × Fin n) : sklyaninStructurePoly c S u v =
      MvPolynomial.C (a u.1 v.1 + a u.2 v.2) * MvPolynomial.X (u.1, v.2) *
          MvPolynomial.X (v.1, u.2) +
        MvPolynomial.C (b u.1 v.1 - b u.2 v.2) * MvPolynomial.X u * MvPolynomial.X v := by
    rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩
    rw [sklyaninStructurePoly_apply]; dsimp only [a, b]; rw [← mul_add, sub_div]
  refine ⟨fun ⟨i, j⟩ ↦ by simp [sklyaninStructurePoly_apply], fun u v ↦ ?_,
    fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨i₃, j₃⟩ ↦ ?_⟩
  · rw [hF u v, hF v u, ha u.1 v.1, ha u.2 v.2, hb u.1 v.1, hb u.2 v.2]
    simp only [map_add, map_sub, map_neg]; ring
  · rw [jacobi_sklyanin_aux (sklyaninStructurePoly c S) a b ha hb hF]
    have hΦ (x y z : Fin n) : a y z * a z x + a z x * a x y + a x y * a y z =
        (c / 2) ^ 2 * if (x : ℤ) = y ∧ (y : ℤ) = z then 0 else -1 := by
      have hint : (intSign ((z : ℤ) - y) * intSign ((x : ℤ) - z) +
          intSign ((x : ℤ) - z) * intSign ((y : ℤ) - x) +
          intSign ((y : ℤ) - x) * intSign ((z : ℤ) - y) : K) =
          if (x : ℤ) = y ∧ (y : ℤ) = z then 0 else -1 := by
        have hZ := congrArg (Int.cast (R := K)) (intSign_triple_cyc x y z)
        simp only [Int.cast_add, Int.cast_mul, intSign_intCast] at hZ
        split_ifs at hZ ⊢ <;> simpa using hZ
      rw [← hint]; dsimp only [a]; ring
    rw [hΦ, hΦ]
    by_cases hi : i₁ = i₂ ∧ i₂ = i₃
    · obtain ⟨rfl, rfl⟩ := hi; ring
    · by_cases hj : j₁ = j₂ ∧ j₂ = j₃
      · obtain ⟨rfl, rfl⟩ := hj; ring
      · have hi' : ¬ ((i₁ : ℤ) = i₂ ∧ (i₂ : ℤ) = i₃) := fun ⟨h1, h2⟩ ↦
          hi ⟨Fin.ext (Nat.cast_injective h1), Fin.ext (Nat.cast_injective h2)⟩
        have hj' : ¬ ((j₁ : ℤ) = j₂ ∧ (j₂ : ℤ) = j₃) := fun ⟨h1, h2⟩ ↦
          hj ⟨Fin.ext (Nat.cast_injective h1), Fin.ext (Nat.cast_injective h2)⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi',
          ite_eq_right_iff.mpr fun h ↦ absurd h hj', sub_self, map_zero, zero_mul]

omit [CharZero K] in
/-- The determinant $\det X$ of `matPolyX K n` brackets to `0` on the left with every polynomial. -/
@[simp] theorem sklyaninPolyBracket_det_left (c : K) (S : CartanSkewMatrix K n) (g : MatPoly K n) :
    sklyaninPolyBracket c S (matPolyX K n).det g = 0 := by
  rw [sklyaninPolyBracket_eq_formula, sklyaninPolyFormula_def, leftMatrixGrad_det,
    rightMatrixGrad_det]
  simp only [glScaledBdEndPoly_def, map_smul, glScaledBdEnd_one, smul_zero, zero_mul,
    Matrix.trace_zero, sub_self]

/-- The determinant $\det X$ of `matPolyX K n` lies in the Poisson center of
`sklyaninPolyBracket c S`. -/
theorem det_mem_poissonCenter_sklyaninPolyBracket (c : K) (S : CartanSkewMatrix K n) :
    (matPolyX K n).det ∈ (isPoissonBracket_sklyaninPolyBracket c S).poissonCenter := by
  rw [LinearMap.IsPoissonBracket.mem_poissonCenter_iff]
  exact sklyaninPolyBracket_det_left c S

end PolySklyanin

/-! ### 2. Descent to `TauCeti.SpecialLinear.coordinateHopfAlgebra K n` and Hopf Compatibility -/

/-- Canonical coordinate Hopf algebra $\mathcal{O}(\mathrm{SL}_n)$ over `K` from `TauCeti`. -/
noncomputable abbrev SLCoord (K : Type u) [CommRing K] (n : ℕ) : Type u :=
  (TauCeti.SpecialLinear.coordinateHopfAlgebra K n : Type u)

/-- Canonical $n \times n$ matrix of coordinate generators $(x_{ij})$ on `SLCoord K n`. -/
noncomputable def slGenericMatrix (K : Type u) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (SLCoord K n) :=
  (TauCeti.GeneralLinear.genericMatrix K n).map (TauCeti.SpecialLinear.coordinateMap K n).hom

/-- Definitional formula for `slGenericMatrix`. -/
theorem slGenericMatrix_def (K : Type u) [CommRing K] (n : ℕ) :
    slGenericMatrix K n =
      (TauCeti.GeneralLinear.genericMatrix K n).map (TauCeti.SpecialLinear.coordinateMap K n).hom :=
  by rfl

/-- Entrywise formula for `slGenericMatrix` via `TauCeti.SpecialLinear.coordinateMap`. -/
theorem slGenericMatrix_apply (K : Type u) [CommRing K] (n : ℕ) (i j : Fin n) :
    slGenericMatrix K n i j =
      (TauCeti.SpecialLinear.coordinateMap K n).hom
        (TauCeti.GeneralLinear.genericMatrix K n i j) := by rfl

/-- The canonical matrix `slGenericMatrix K n` has determinant `1` in `SLCoord K n`. -/
@[simp] theorem det_slGenericMatrix (K : Type u) [CommRing K] (n : ℕ) :
    (slGenericMatrix K n).det = 1 := TauCeti.SpecialLinear.det_map_genericMatrix_coordinateMap K n

/-- The entries of `slGenericMatrix K n` generate `SLCoord K n` as a `K`-algebra. -/
theorem adjoin_range_slGenericMatrix (K : Type u) [CommRing K] (n : ℕ) :
    Algebra.adjoin K (Set.range fun ij : Fin n × Fin n ↦ slGenericMatrix K n ij.1 ij.2) = ⊤ :=
  TauCeti.SpecialLinear.adjoin_range_map_genericMatrix K n

/-- Comultiplication formula $\Delta(x_{ij}) = \sum_k x_{ik} \otimes x_{kj}$ on `SLCoord K n`. -/
@[simp, grind =] theorem comul_slGenericMatrix (K : Type u) [CommRing K] (n : ℕ) (i j : Fin n) :
    CoalgebraStruct.comul (R := K) (slGenericMatrix K n i j) =
      ∑ k : Fin n, slGenericMatrix K n i k ⊗ₜ[K] slGenericMatrix K n k j := by
  rw [slGenericMatrix_def, Matrix.map_apply]
  have h := LinearMap.congr_fun
    (CoalgHomClass.map_comp_comul (TauCeti.SpecialLinear.coordinateMap K n).hom)
    (TauCeti.GeneralLinear.genericMatrix K n i j)
  simp only [LinearMap.comp_apply, LinearMap.coe_ofClass] at h
  rw [← h, TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [TensorProduct.map_tmul, TauCeti.GeneralLinear.genericMatrix_apply]

private noncomputable def transportPoisson {R P Q : Type*} [CommRing R] [CommRing P] [Algebra R P]
    [CommRing Q] [Algebra R Q] (e : P ≃ₐ[R] Q) (B : P →ₗ[R] P →ₗ[R] P) : Q →ₗ[R] Q →ₗ[R] Q :=
  LinearMap.mk₂ R (fun x y ↦ e (B (e.symm x) (e.symm y)))
    (fun x y z ↦ by simp [map_add]) (fun r x y ↦ by simp [map_smul])
    (fun x y z ↦ by simp [map_add]) (fun r x y ↦ by simp [map_smul])

private lemma isPoissonBracket_transportPoisson {R P Q : Type*} [CommRing R] [CommRing P]
    [Algebra R P] [CommRing Q] [Algebra R Q] (e : P ≃ₐ[R] Q) {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsPoissonBracket) : (transportPoisson e B).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun x ↦ by simp [transportPoisson, hB.apply_self],
    fun x y z ↦ by simp [transportPoisson, AlgEquiv.symm_apply_apply, ← map_add, hB.jacobi],
    fun x y z ↦ by simp [transportPoisson, map_mul, hB.leibniz_right, AlgEquiv.apply_symm_apply]⟩

section SLSklyaninDefs

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}

/-- Scaled Sklyanin Poisson bracket on `TauCeti.GeneralLinear.coordinateHopfAlgebra K n`. -/
noncomputable def glScaledSklyaninBracket (c : K) (S : CartanSkewMatrix K n) :
    (TauCeti.GeneralLinear.coordinateHopfAlgebra K n : Type u) →ₗ[K]
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K n : Type u) →ₗ[K]
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K n : Type u) :=
  transportPoisson (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n)
    ((isPoissonBracket_sklyaninPolyBracket c S).localization
      (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) K)))
      (TauCeti.GeneralLinear.CoordinateRing K n))

/-- `glScaledSklyaninBracket c S` is a Poisson bracket on $\mathcal{O}(\mathrm{GL}_n)$. -/
theorem isPoissonBracket_glScaledSklyaninBracket (c : K) (S : CartanSkewMatrix K n) :
    (glScaledSklyaninBracket c S).IsPoissonBracket :=
  isPoissonBracket_transportPoisson _
    ((isPoissonBracket_sklyaninPolyBracket c S).isPoissonBracket_localization _ _)

/-- The defining ideal $(\det - 1)$ of $\mathrm{SL}_n$ inside $\mathcal{O}(\mathrm{GL}_n)$ is a
Poisson ideal for `glScaledSklyaninBracket c S`. -/
theorem isPoissonIdeal_definingHopfIdeal (c : K) (S : CartanSkewMatrix K n) :
    (glScaledSklyaninBracket c S).IsPoissonIdeal
      (TauCeti.SpecialLinear.definingHopfIdeal K n).toIdeal := by
  have hdet0 (f : MatPoly K n) :
      sklyaninPolyBracket c S (Matrix.mvPolynomialX (Fin n) (Fin n) K).det f = 0 := by
    rw [show Matrix.mvPolynomialX (Fin n) (Fin n) K = matPolyX K n from
      Matrix.ext fun i j ↦ by simp [Matrix.mvPolynomialX, matPolyX_apply]]
    exact sklyaninPolyBracket_det_left c S f
  rw [TauCeti.SpecialLinear.definingHopfIdeal_toIdeal]
  refine (isPoissonBracket_glScaledSklyaninBracket
    c S).isPoissonIdeal_span_singleton_of_mem_poissonCenter
      (Subalgebra.sub_mem _ ?_ (Subalgebra.one_mem _))
  rw [LinearMap.IsPoissonBracket.mem_poissonCenter_iff]; intro g
  rw [TauCeti.GeneralLinear.determinantGroupLike_val,
    TauCeti.GeneralLinear.det_localizedGenericMatrix, TauCeti.GeneralLinear.coordinateRingMap_apply,
    glScaledSklyaninBracket, transportPoisson, LinearMap.mk₂_apply, AlgEquiv.symm_apply_apply]
  obtain ⟨⟨f, s⟩, hs⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (Matrix.det (Matrix.mvPolynomialX (Fin n) (Fin n) K)))
    ((TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).symm g)
  rw [← hs, (isPoissonBracket_sklyaninPolyBracket c S).localization_algebraMap_mk',
    hdet0, hdet0, mul_zero, mul_zero, sub_self, IsLocalization.mk'_zero, map_zero]

/-- Scaled Sklyanin Poisson bracket on `SLCoord K n` associated with $c R_0 + S \pi_0$. -/
noncomputable def slScaledSklyaninBracket (c : K) (S : CartanSkewMatrix K n) :
    SLCoord K n →ₗ[K] SLCoord K n →ₗ[K] SLCoord K n :=
  (isPoissonBracket_glScaledSklyaninBracket c S).quotient
    (TauCeti.SpecialLinear.definingHopfIdeal K n).toIdeal (isPoissonIdeal_definingHopfIdeal c S)

/-- Definitional formula for `slScaledSklyaninBracket`. -/
theorem slScaledSklyaninBracket_def (c : K) (S : CartanSkewMatrix K n) :
    slScaledSklyaninBracket c S = (isPoissonBracket_glScaledSklyaninBracket c S).quotient
      (TauCeti.SpecialLinear.definingHopfIdeal K n).toIdeal
      (isPoissonIdeal_definingHopfIdeal c S) := by rfl

/-- Sklyanin Poisson bracket $\{-, -\}_{R_S}$ on `SLCoord K n` ($R_S = R_0 + S \pi_0$). -/
noncomputable def slSklyaninBracket (S : CartanSkewMatrix K n) :
    SLCoord K n →ₗ[K] SLCoord K n →ₗ[K] SLCoord K n := slScaledSklyaninBracket 1 S

/-- Definitional formula `slSklyaninBracket S = slScaledSklyaninBracket 1 S`. -/
theorem slSklyaninBracket_def (S : CartanSkewMatrix K n) :
    slSklyaninBracket S = slScaledSklyaninBracket 1 S := by rfl

/-- `slScaledSklyaninBracket c S` is an algebraic Poisson bracket on `SLCoord K n`. -/
theorem isPoissonBracket_slScaledSklyaninBracket (c : K) (S : CartanSkewMatrix K n) :
    (slScaledSklyaninBracket c S).IsPoissonBracket :=
  (isPoissonBracket_glScaledSklyaninBracket c S).isPoissonBracket_quotient _
    (isPoissonIdeal_definingHopfIdeal c S)

/-- `slSklyaninBracket S` is an algebraic Poisson bracket on `SLCoord K n`. -/
theorem isPoissonBracket_slSklyaninBracket (S : CartanSkewMatrix K n) :
    (slSklyaninBracket S).IsPoissonBracket := isPoissonBracket_slScaledSklyaninBracket 1 S

end SLSklyaninDefs

/-- Standard Sklyanin Poisson bracket $\{-, -\}_{R_0}$ on `SLCoord K n` (`c = 1`, `S = 0`). -/
noncomputable def slStdSklyaninBracket (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    SLCoord K n →ₗ[K] SLCoord K n →ₗ[K] SLCoord K n := slSklyaninBracket (0 : CartanSkewMatrix K n)

/-- Definitional formula `slStdSklyaninBracket K n = slSklyaninBracket 0`. -/
theorem slStdSklyaninBracket_def (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    slStdSklyaninBracket K n = slSklyaninBracket (0 : CartanSkewMatrix K n) := by rfl

/-- `slStdSklyaninBracket K n` is an algebraic Poisson bracket on `SLCoord K n`. -/
theorem isPoissonBracket_slStdSklyaninBracket (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    (slStdSklyaninBracket K n).IsPoissonBracket := isPoissonBracket_slSklyaninBracket 0

section SLSklyaninProps

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}

/-- The quotient morphism `coordinateMap K n : O(GL_n) → O(SL_n)` is a Poisson algebra morphism. -/
theorem isPoissonAlgHom_coordinateMap (c : K) (S : CartanSkewMatrix K n) :
    LinearMap.IsPoissonAlgHom (glScaledSklyaninBracket c S) (slScaledSklyaninBracket c S)
      (TauCeti.SpecialLinear.coordinateMap K n).hom.toAlgHom := by
  rw [show (TauCeti.SpecialLinear.coordinateMap K n).hom.toAlgHom =
      Ideal.Quotient.mkₐ K (TauCeti.SpecialLinear.definingHopfIdeal K n).toIdeal from
    AlgHom.ext fun x ↦ CommHopfAlgCat.mkQuotient_apply _ _ x]
  exact (isPoissonBracket_glScaledSklyaninBracket c S).isPoissonAlgHom_mkₐ _
    (isPoissonIdeal_definingHopfIdeal c S)

/-- Coordinate formula for `slScaledSklyaninBracket c S` on matrix entries of `slGenericMatrix`. -/
@[simp, grind =] theorem slScaledSklyaninBracket_entry (c : K) (S : CartanSkewMatrix K n)
    (i j i' j' : Fin n) :
    slScaledSklyaninBracket c S (slGenericMatrix K n i j) (slGenericMatrix K n i' j') =
      (c / 2 * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) •
          (slGenericMatrix K n i j' * slGenericMatrix K n i' j) +
        ((S.matrix i i' - S.matrix j j') / 2) •
          (slGenericMatrix K n i j * slGenericMatrix K n i' j') := by
  let φ : MatPoly K n →ₐ[K] SLCoord K n :=
    ((TauCeti.SpecialLinear.coordinateMap K n).hom.toAlgHom.comp
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K n).toAlgHom).comp
      (TauCeti.GeneralLinear.coordinateRingMap K n)
  have hφX (a b : Fin n) : φ (MvPolynomial.X (a, b)) = slGenericMatrix K n a b := by
    simp [φ, slGenericMatrix_def, TauCeti.GeneralLinear.genericMatrix_apply]
  have hφC (r : K) : φ (MvPolynomial.C r) = algebraMap K (SLCoord K n) r := by
    rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
  nth_rw 1 [← hφX i j, ← hφX i' j']
  simp only [φ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  rw [← (LinearMap.isPoissonAlgHom_iff _ _ _).mp (isPoissonAlgHom_coordinateMap c S),
    glScaledSklyaninBracket, transportPoisson, LinearMap.mk₂_apply, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply, TauCeti.GeneralLinear.coordinateRingMap_apply,
    TauCeti.GeneralLinear.coordinateRingMap_apply,
    (isPoissonBracket_sklyaninPolyBracket c S).localization_algebraMap,
    ← TauCeti.GeneralLinear.coordinateRingMap_apply]
  change φ (sklyaninPolyBracket c S (MvPolynomial.X (i, j)) (MvPolynomial.X (i', j'))) = _
  rw [sklyaninPolyBracket_X_X]; simp only [map_add, map_mul, hφC, hφX, Algebra.smul_def, mul_assoc]

/-- Entrywise coordinate formula for $\{x_{ij}, x_{i'j'}\}_{R_S}$ on `SLCoord K n`. -/
@[simp, grind =] theorem slSklyaninBracket_entry (S : CartanSkewMatrix K n) (i j i' j' : Fin n) :
    slSklyaninBracket S (slGenericMatrix K n i j) (slGenericMatrix K n i' j') =
      ((2 : K)⁻¹ * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) •
          (slGenericMatrix K n i j' * slGenericMatrix K n i' j) +
        ((S.matrix i i' - S.matrix j j') / 2) •
          (slGenericMatrix K n i j * slGenericMatrix K n i' j') := by
  rw [slSklyaninBracket_def, slScaledSklyaninBracket_entry, one_div]

/-- Entrywise coordinate formula for $\{x_{ij}, x_{i'j'}\}_{R_0}$ on `SLCoord K n`. -/
@[simp, grind =] theorem slStdSklyaninBracket_entry (i j i' j' : Fin n) :
    slStdSklyaninBracket K n (slGenericMatrix K n i j) (slGenericMatrix K n i' j') =
      ((2 : K)⁻¹ * (intSign ((i' : ℤ) - (i : ℤ)) + intSign ((j' : ℤ) - (j : ℤ)))) •
        (slGenericMatrix K n i j' * slGenericMatrix K n i' j) := by
  simp [slStdSklyaninBracket_def, slSklyaninBracket_entry]

/-- At `S = 0`, `slScaledSklyaninBracket c 0` equals `c • slStdSklyaninBracket K n`. -/
@[simp] theorem slScaledSklyaninBracket_zero_right (c : K) :
    slScaledSklyaninBracket c (0 : CartanSkewMatrix K n) = c • slStdSklyaninBracket K n := by
  refine (isPoissonBracket_slScaledSklyaninBracket c 0).eq_of_eq_on_generators
    ((isPoissonBracket_slStdSklyaninBracket K n).smul c) (adjoin_range_slGenericMatrix K n) ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  simp [slScaledSklyaninBracket_entry, slStdSklyaninBracket_entry, div_eq_mul_inv, mul_assoc,
    smul_smul]

/-- `slScaledSklyaninBracket c S` makes `SLCoord K n` a Poisson-Hopf algebra. -/
theorem isPoissonHopfAlgebra_slScaledSklyaninBracket (c : K) (S : CartanSkewMatrix K n) :
    IsPoissonHopfAlgebra (slScaledSklyaninBracket c S) := by
  have hB := isPoissonBracket_slScaledSklyaninBracket c S
  rw [isPoissonHopfAlgebra_iff]
  refine ⟨hB, hB.isPoissonAlgHom_of_eq_on_generators (hB.tensorPoisson hB)
    (adjoin_range_slGenericMatrix K n) ?_⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩
  change Bialgebra.comulAlgHom K (SLCoord K n)
      (slScaledSklyaninBracket c S (slGenericMatrix K n i j) (slGenericMatrix K n i' j')) =
    LinearMap.tensorPoisson (slScaledSklyaninBracket c S) (slScaledSklyaninBracket c S)
      (Bialgebra.comulAlgHom K (SLCoord K n) (slGenericMatrix K n i j))
      (Bialgebra.comulAlgHom K (SLCoord K n) (slGenericMatrix K n i' j'))
  rw [slScaledSklyaninBracket_entry, map_add, map_smul, map_smul, map_mul, map_mul]
  simp_rw [Bialgebra.comulAlgHom_apply, comul_slGenericMatrix, map_sum, LinearMap.sum_apply,
    LinearMap.tensorPoisson_tmul, slScaledSklyaninBracket_entry, TensorProduct.add_tmul,
    TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    Finset.sum_add_distrib]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.smul_sum, Finset.smul_sum, add_add_add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul,
      mul_comm (slGenericMatrix K n l j) (slGenericMatrix K n k j'), ← add_smul,
      show (l : ℤ) - (k : ℤ) = -((k : ℤ) - (l : ℤ)) by ring, intSign_neg]
    congr 1; ring
  · nth_rw 1 [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← add_smul]; congr 1; ring

/-- `slSklyaninBracket S` makes `SLCoord K n` a Poisson-Hopf algebra. -/
theorem isPoissonHopfAlgebra_slSklyaninBracket (S : CartanSkewMatrix K n) :
    IsPoissonHopfAlgebra (slSklyaninBracket S) := isPoissonHopfAlgebra_slScaledSklyaninBracket 1 S

end SLSklyaninProps

/-- `slStdSklyaninBracket K n` makes `SLCoord K n` a Poisson-Hopf algebra. -/
theorem isPoissonHopfAlgebra_slStdSklyaninBracket (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    IsPoissonHopfAlgebra (slStdSklyaninBracket K n) := isPoissonHopfAlgebra_slSklyaninBracket 0

end Papers.arxiv_0909_0361
