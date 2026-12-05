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

public import Papers.arxiv_0909_0361.CartanTorusAction
public import Papers.arxiv_0909_0361.GrassmannianClusterCompat
public import Papers.arxiv_0909_0361.GrassmannianPluckerAtlas

/-!
# Poisson Homogeneous Brackets and Cartan Torus Coaction on $G_k^0(n)$

This module formalizes the $S$-deformed Poisson homogeneous brackets $\Poi_S^{Gr}$ (and scaled
variants $\Poi_{c, S}^{Gr}$) on the open Schubert cell $G_k^0(n)$ and its rational function field
$K(G_k(n))$, and proves Section 4.1 **Proposition 4.1(i)** for the right Cartan
torus action $(X, D) \mapsto X D$ from $G_k(n)^{\{0\}} \times \mathcal{H}^{\{-\frac{1}{2} S\}}$
to $G_k(n)^{\{S\}}$, including injectivity and uniqueness of the target bracket, under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».grassmannianScaledPolyBracket`,
  `Papers.«arxiv-0909.0361».grassmannianOpenCellBracket`,
  `Papers.«arxiv-0909.0361».grassmannianScaledPolyBracket_eq_grassmannianChartBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_grassmannianScaledPolyBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_grassmannianStdPolyBracket`: polynomial open-cell
  Poisson homogeneous brackets and Jacobi identity.
- `Papers.«arxiv-0909.0361».grassmannianScaledRatBracket`,
  `Papers.«arxiv-0909.0361».grassmannianRatBracket`,
  `Papers.«arxiv-0909.0361».grassmannianStdRatBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_grassmannianScaledRatBracket`: rational-field lifts
  to `GrassmannianRatField K k n`.
- `Papers.«arxiv-0909.0361».cartanDiagUnit`, `Papers.«arxiv-0909.0361».cartanMonomial`,
  `Papers.«arxiv-0909.0361».cartanTorusBracket_cartanMonomial`,
  `Papers.«arxiv-0909.0361».openCellTorusCoaction`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_openCellTorusCoaction`,
  `Papers.«arxiv-0909.0361».openCellTorusRetraction`,
  `Papers.«arxiv-0909.0361».openCellTorusCoaction_injective`,
  `Papers.«arxiv-0909.0361».eq_grassmannianScaledPolyBracket_of_isPoissonAlgHom`: Section 4.1
  Proposition 4.1(i) (Poisson property, injectivity, and uniqueness).

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1, Proposition 4.1(i) (lines 650–680):
    `Papers.«arxiv-0909.0361».grassmannianScaledPolyBracket`,
    `Papers.«arxiv-0909.0361».openCellTorusCoaction`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_openCellTorusCoaction`,
    `Papers.«arxiv-0909.0361».eq_grassmannianScaledPolyBracket_of_isPoissonAlgHom`.

## Implementation notes

Uses the Section 3 Sklyanin sign convention consistently.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix TensorProduct
universe u

/-! ### 1. Scaled and $S$-Deformed Grassmannian Poisson Brackets -/

section OpenCellAndRatBrackets

/-- Scaled $S$-deformed Poisson homogeneous biderivation on `OpenCellPoly K k n` with formula
`c / 2 * (sign(β - j) - sign(α - i)) * y_{iβ} y_{αj} + (s_{i,β+k} + s_{j+k,α} - s_{i,α} -
s_{j+k,β+k}) / 2 * y_{ij} y_{αβ}`. -/
noncomputable def grassmannianScaledPolyBracket {K : Type u} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n :=
  MvPolynomial.polyBiderivation fun p q ↦
    MvPolynomial.C
        (c / 2 * (intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ)))) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
      MvPolynomial.C ((S.matrix ⟨p.1.1, by omega⟩ ⟨q.2.1 + k, by omega⟩ +
        S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.1.1, by omega⟩ -
        S.matrix ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ -
        S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.2.1 + k, by omega⟩) / 2) *
        MvPolynomial.X p * MvPolynomial.X q

/-- Definitional formula for `grassmannianScaledPolyBracket`. -/
theorem grassmannianScaledPolyBracket_def {K : Type u} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    grassmannianScaledPolyBracket c S hkn = MvPolynomial.polyBiderivation fun p q ↦
      MvPolynomial.C
          (c / 2 * (intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ)))) *
          MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
        MvPolynomial.C ((S.matrix ⟨p.1.1, by omega⟩ ⟨q.2.1 + k, by omega⟩ +
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.2.1 + k, by omega⟩) / 2) *
          MvPolynomial.X p * MvPolynomial.X q := by rfl

/-- Evaluation of `grassmannianScaledPolyBracket` on coordinate generators `X p, X q`. -/
@[simp, grind =] theorem grassmannianScaledPolyBracket_X_X {K : Type u} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (p q : Fin k × Fin (n - k)) :
    grassmannianScaledPolyBracket c S hkn (MvPolynomial.X p) (MvPolynomial.X q) =
      MvPolynomial.C
          (c / 2 * (intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ)))) *
          MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
        MvPolynomial.C ((S.matrix ⟨p.1.1, by omega⟩ ⟨q.2.1 + k, by omega⟩ +
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.2.1 + k, by omega⟩) / 2) *
          MvPolynomial.X p * MvPolynomial.X q := by
  rw [grassmannianScaledPolyBracket_def, MvPolynomial.polyBiderivation_X_X]

/-- Unscaled $S$-deformed Grassmannian Poisson homogeneous bracket $\Poi_S^{Gr}$ (`c = 1`) on
`OpenCellPoly K k n`. -/
noncomputable def grassmannianOpenCellBracket {K : Type u} [Field K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n :=
  grassmannianScaledPolyBracket 1 S hkn

/-- Definitional formula `grassmannianOpenCellBracket S hkn =
grassmannianScaledPolyBracket 1 S hkn`. -/
theorem grassmannianOpenCellBracket_def {K : Type u} [Field K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    grassmannianOpenCellBracket S hkn = grassmannianScaledPolyBracket 1 S hkn := by rfl

/-- Evaluation of `grassmannianOpenCellBracket` on coordinate generators `X p, X q`. -/
@[simp, grind =] theorem grassmannianOpenCellBracket_X_X {K : Type u} [Field K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) (p q : Fin k × Fin (n - k)) :
    grassmannianOpenCellBracket S hkn (MvPolynomial.X p) (MvPolynomial.X q) =
      MvPolynomial.C
          ((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2) *
          MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
        MvPolynomial.C ((S.matrix ⟨p.1.1, by omega⟩ ⟨q.2.1 + k, by omega⟩ +
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.2.1 + k, by omega⟩) / 2) *
          MvPolynomial.X p * MvPolynomial.X q := by
  rw [grassmannianOpenCellBracket_def, grassmannianScaledPolyBracket_X_X, one_div, inv_mul_eq_div]

/-- `grassmannianScaledPolyBracket c S hkn` coincides with the standard Plücker chart bracket
`grassmannianChartBracket c S (stdPluckerEmb hkn)`. -/
theorem grassmannianScaledPolyBracket_eq_grassmannianChartBracket {K : Type u} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    grassmannianScaledPolyBracket c S hkn = grassmannianChartBracket c S (stdPluckerEmb hkn) := by
  rw [grassmannianScaledPolyBracket_def, grassmannianChartBracket_def]
  refine congrArg MvPolynomial.polyBiderivation (funext fun p ↦ funext fun q ↦ ?_)
  have hc (x : Fin (n - k)) :
      compPluckerEmb (stdPluckerEmb hkn) x = ⟨x.1 + k, by omega⟩ :=
    Fin.ext ((compPluckerEmb_stdPluckerEmb hkn x).trans (Nat.add_comm _ _))
  have hi (r : Fin k) : stdPluckerEmb hkn r = ⟨r.1, by omega⟩ :=
    Fin.ext (coe_stdPluckerEmb_val hkn r)
  dsimp only
  rw [hc p.2, hc q.2, hi p.1, hi q.1]
  dsimp only
  simp only [Nat.cast_add]
  have h1 : ((q.2 : ℤ) + k) - ((p.2 : ℤ) + k) = (q.2 : ℤ) - (p.2 : ℤ) := by ring
  have h2 : (intSign (((q.2 : ℤ) + k) - (q.1 : ℤ)) : K) = 1 :=
    intSign_of_pos (by have := q.1.2; omega)
  have h3 : (intSign ((p.1 : ℤ) - ((p.2 : ℤ) + k)) : K) = -1 :=
    intSign_of_neg (by have := p.1.2; omega)
  have h4 : (intSign ((p.1 : ℤ) - (q.1 : ℤ)) : K) = -(intSign ((q.1 : ℤ) - (p.1 : ℤ)) : K) := by
    rw [show (p.1 : ℤ) - (q.1 : ℤ) = -((q.1 : ℤ) - (p.1 : ℤ)) by ring, intSign_neg]
  rw [h1, h2, h3, h4]
  congr 2; congr 1; ring_nf

/-- `grassmannianScaledPolyBracket c S hkn` is a Poisson bracket on `OpenCellPoly K k n`. -/
theorem isPoissonBracket_grassmannianScaledPolyBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    (grassmannianScaledPolyBracket c S hkn).IsPoissonBracket := by
  rw [grassmannianScaledPolyBracket_eq_grassmannianChartBracket]
  exact isPoissonBracket_grassmannianChartBracket c S hkn (stdPluckerEmb hkn)

/-- `grassmannianOpenCellBracket S hkn` is a Poisson bracket on `OpenCellPoly K k n`. -/
theorem isPoissonBracket_grassmannianOpenCellBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    (grassmannianOpenCellBracket S hkn).IsPoissonBracket :=
  isPoissonBracket_grassmannianScaledPolyBracket 1 S hkn

/-- At `c = 1, S = 0`, `grassmannianScaledPolyBracket 1 0 hkn` equals `grassmannianStdPolyBracket`.
-/
@[simp] theorem grassmannianScaledPolyBracket_one_zero {K : Type u} [Field K] {k n : ℕ}
    (hkn : k ≤ n) :
    grassmannianScaledPolyBracket (1 : K) 0 hkn = grassmannianStdPolyBracket K k n := by
  rw [grassmannianScaledPolyBracket_def, grassmannianStdPolyBracket_def]
  refine congrArg MvPolynomial.polyBiderivation (funext fun p ↦ funext fun q ↦ ?_)
  simp [div_eq_mul_inv, mul_comm]

/-- The standard Grassmannian polynomial bracket `grassmannianStdPolyBracket K k n` satisfies the
Poisson axioms (including Jacobi) for every `k ≤ n`. -/
theorem isPoissonBracket_grassmannianStdPolyBracket (K : Type u) [Field K] [CharZero K] {k n : ℕ}
    (hkn : k ≤ n) : (grassmannianStdPolyBracket K k n).IsPoissonBracket := by
  rw [← grassmannianScaledPolyBracket_one_zero hkn]
  exact isPoissonBracket_grassmannianScaledPolyBracket 1 0 hkn

/-- At `S = 0`, `grassmannianScaledPolyBracket c 0 hkn` equals `c • grassmannianStdPolyBracket`. -/
@[simp] theorem grassmannianScaledPolyBracket_zero_right {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (hkn : k ≤ n) :
    grassmannianScaledPolyBracket c (0 : CartanSkewMatrix K n) hkn =
      c • grassmannianStdPolyBracket K k n := by
  refine (isPoissonBracket_grassmannianScaledPolyBracket c 0 hkn).eq_of_eq_on_generators
    ((isPoissonBracket_grassmannianStdPolyBracket K hkn).smul c) MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp only [LinearMap.smul_apply, grassmannianScaledPolyBracket_X_X,
    grassmannianStdPolyBracket_X_X, CartanSkewMatrix.zero_matrix, Matrix.zero_apply,
    add_zero, sub_zero, zero_div, MvPolynomial.C_0, zero_mul, MvPolynomial.smul_eq_C_mul]
  rw [show c / 2 * (intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) =
      c * ((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2) by ring,
    map_mul]
  ring

/-- Scaling identity `r • grassmannianScaledPolyBracket c S hkn =
grassmannianScaledPolyBracket (r * c) (r • S) hkn`. -/
theorem smul_grassmannianScaledPolyBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (r c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    r • grassmannianScaledPolyBracket c S hkn = grassmannianScaledPolyBracket (r * c) (r • S) hkn :=
  ((isPoissonBracket_grassmannianScaledPolyBracket c S hkn).smul r).eq_of_eq_on_generators
    (isPoissonBracket_grassmannianScaledPolyBracket (r * c) (r • S) hkn)
    MvPolynomial.adjoin_range_X (by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      simp only [LinearMap.smul_apply, grassmannianScaledPolyBracket_X_X,
        CartanSkewMatrix.smul_matrix, Matrix.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
      simp only [← MvPolynomial.C_mul, mul_add, ← mul_assoc]
      congr 2
      · congr 2; ring
      · congr 2; ring)

/-- Scaled $S$-deformed Poisson homogeneous bracket on `GrassmannianRatField K k n`, obtained by
localizing `grassmannianScaledPolyBracket c S hkn`. -/
noncomputable def grassmannianScaledRatBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n :=
  (isPoissonBracket_grassmannianScaledPolyBracket c S hkn).localization
    (nonZeroDivisors (OpenCellPoly K k n)) (GrassmannianRatField K k n)

/-- Definitional formula for `grassmannianScaledRatBracket`. -/
theorem grassmannianScaledRatBracket_def {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    grassmannianScaledRatBracket c S hkn =
      (isPoissonBracket_grassmannianScaledPolyBracket c S hkn).localization
        (nonZeroDivisors (OpenCellPoly K k n)) (GrassmannianRatField K k n) := by rfl

/-- Evaluation of `grassmannianScaledRatBracket` on embedded open-cell polynomials. -/
@[simp, grind =] theorem grassmannianScaledRatBracket_algebraMap {K : Type u} [Field K]
    [CharZero K] {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    (f g : OpenCellPoly K k n) :
    grassmannianScaledRatBracket c S hkn
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) f)
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) g) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (grassmannianScaledPolyBracket c S hkn f g) := by
  rw [grassmannianScaledRatBracket_def]
  exact LinearMap.IsPoissonBracket.localization_algebraMap _ _ _ f g

/-- `grassmannianScaledRatBracket c S hkn` is a Poisson bracket on `GrassmannianRatField K k n`. -/
theorem isPoissonBracket_grassmannianScaledRatBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    (grassmannianScaledRatBracket c S hkn).IsPoissonBracket := by
  rw [grassmannianScaledRatBracket_def]
  exact LinearMap.IsPoissonBracket.isPoissonBracket_localization _ _ _

/-- Unscaled $S$-deformed Poisson homogeneous bracket $\Poi_S^{Gr}$ (`c = 1`) on
`GrassmannianRatField K k n`. -/
noncomputable def grassmannianRatBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n :=
  grassmannianScaledRatBracket 1 S hkn

/-- Definitional formula `grassmannianRatBracket S hkn = grassmannianScaledRatBracket 1 S hkn`. -/
theorem grassmannianRatBracket_def {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    grassmannianRatBracket S hkn = grassmannianScaledRatBracket 1 S hkn := by rfl

/-- `grassmannianRatBracket S hkn` is a Poisson bracket on `GrassmannianRatField K k n`. -/
theorem isPoissonBracket_grassmannianRatBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    (grassmannianRatBracket S hkn).IsPoissonBracket :=
  isPoissonBracket_grassmannianScaledRatBracket 1 S hkn

/-- Standard Grassmannian Poisson homogeneous bracket $\Poi_0^{Gr}$ (`S = 0`) on
`GrassmannianRatField K k n`. -/
noncomputable def grassmannianStdRatBracket (K : Type u) [Field K] [CharZero K] {k n : ℕ}
    (hkn : k ≤ n) :
    GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n :=
  grassmannianRatBracket (0 : CartanSkewMatrix K n) hkn

/-- Definitional formula `grassmannianStdRatBracket K hkn = grassmannianRatBracket 0 hkn`. -/
theorem grassmannianStdRatBracket_def (K : Type u) [Field K] [CharZero K] {k n : ℕ}
    (hkn : k ≤ n) :
    grassmannianStdRatBracket K hkn = grassmannianRatBracket (0 : CartanSkewMatrix K n) hkn := by
  rfl

/-- `grassmannianStdRatBracket K hkn` is a Poisson bracket on `GrassmannianRatField K k n`. -/
theorem isPoissonBracket_grassmannianStdRatBracket (K : Type u) [Field K] [CharZero K] {k n : ℕ}
    (hkn : k ≤ n) : (grassmannianStdRatBracket K hkn).IsPoissonBracket :=
  isPoissonBracket_grassmannianRatBracket 0 hkn

/-- Scaling identity on `GrassmannianRatField`:
`r • grassmannianScaledRatBracket c S hkn = grassmannianScaledRatBracket (r * c) (r • S) hkn`. -/
theorem smul_grassmannianScaledRatBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (r c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    r • grassmannianScaledRatBracket c S hkn =
      grassmannianScaledRatBracket (r * c) (r • S) hkn := by
  rw [grassmannianScaledRatBracket_def (r * c) (r • S) hkn]
  refine (isPoissonBracket_grassmannianScaledPolyBracket (r * c) (r • S)
    hkn).eq_localization_of_isPoissonAlgHom
    (nonZeroDivisors (OpenCellPoly K k n)) (GrassmannianRatField K k n)
    ((isPoissonBracket_grassmannianScaledRatBracket c S hkn).smul r) ?_
  refine (isPoissonBracket_grassmannianScaledPolyBracket (r * c) (r • S)
    hkn).isPoissonAlgHom_of_eq_on_generators
    ((isPoissonBracket_grassmannianScaledRatBracket c S hkn).smul r) MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp only [IsScalarTower.coe_toAlgHom', LinearMap.smul_apply,
    grassmannianScaledRatBracket_algebraMap, ← smul_grassmannianScaledPolyBracket, map_smul]

/-- At `S = 0`, `grassmannianScaledRatBracket c 0 hkn = c • grassmannianStdRatBracket K hkn`. -/
@[simp] theorem grassmannianScaledRatBracket_zero_right {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (hkn : k ≤ n) :
    grassmannianScaledRatBracket c (0 : CartanSkewMatrix K n) hkn =
      c • grassmannianStdRatBracket K hkn := by
  simpa [grassmannianStdRatBracket_def, grassmannianRatBracket_def] using
    (smul_grassmannianScaledRatBracket c 1 (0 : CartanSkewMatrix K n) hkn).symm

/-- For nonzero scalar `c`, `grassmannianScaledRatBracket c S hkn` equals
`c • grassmannianRatBracket (c⁻¹ • S) hkn`. -/
theorem grassmannianScaledRatBracket_eq_smul_ratBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} {c : K} (hc : c ≠ 0) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    grassmannianScaledRatBracket c S hkn = c • grassmannianRatBracket (c⁻¹ • S) hkn := by
  rw [grassmannianRatBracket_def, smul_grassmannianScaledRatBracket, mul_one, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

end OpenCellAndRatBrackets

/-! ### 2. Proposition 4.1(i): Cartan Torus Coaction on $G_k^0(n)$ -/

section OpenCellTorusCoaction

/-- Unit packaging of `cartanDiagCoord K n i` with inverse `cartanDiagInv K n i`. -/
noncomputable def cartanDiagUnit (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    (CartanTorusCoord K n)ˣ :=
  ⟨cartanDiagCoord K n i, cartanDiagInv K n i,
    cartanDiagCoord_mul_inv K n i, cartanDiagInv_mul_coord K n i⟩

@[simp, grind =] theorem coe_cartanDiagUnit (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    ((cartanDiagUnit K n i : (CartanTorusCoord K n)ˣ) : CartanTorusCoord K n) =
      cartanDiagCoord K n i := by rfl

@[simp, grind =] theorem coe_inv_cartanDiagUnit (K : Type u) [CommRing K] (n : ℕ) (i : Fin n) :
    (((cartanDiagUnit K n i)⁻¹ : (CartanTorusCoord K n)ˣ) : CartanTorusCoord K n) =
      cartanDiagInv K n i := by rfl

/-- Laurent monomial $\prod_{i < n} d_i^{e_i}$ in `(CartanTorusCoord K n)ˣ`. -/
noncomputable def cartanMonomial (K : Type u) [CommRing K] {n : ℕ} (e : Fin n → ℤ) :
    (CartanTorusCoord K n)ˣ :=
  ∏ i : Fin n, cartanDiagUnit K n i ^ e i

theorem cartanMonomial_def (K : Type u) [CommRing K] {n : ℕ} (e : Fin n → ℤ) :
    cartanMonomial K e = ∏ i : Fin n, cartanDiagUnit K n i ^ e i := by rfl

private lemma derivation_unit_zpow {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) (u : Rˣ) (m : ℤ) :
    D ((u ^ m : Rˣ) : R) = (m : R) * ((u ^ m : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * D (u : R) := by
  have hnat : ∀ k : ℕ, D ((u ^ k : Rˣ) : R) =
      (k : R) * ((u ^ k : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * D (u : R) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hleib := D.leibniz ((u ^ k : Rˣ) : R) (u : R)
      rw [smul_eq_mul, smul_eq_mul] at hleib
      have hval : ((u ^ (k + 1) : Rˣ) : R) = ((u ^ k : Rˣ) : R) * (u : R) := by
        rw [pow_succ, Units.val_mul]
      rw [hval, hleib, ih, Nat.cast_succ]
      have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
      linear_combination -((u ^ k : Rˣ) : R) * D (u : R) * hu
  cases m with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    let w : Rˣ := u ^ (k + 1)
    have hw_mul : (w : R) * ((w⁻¹ : Rˣ) : R) = 1 := w.mul_inv
    have h0 : (w : R) * D ((w⁻¹ : Rˣ) : R) + ((w⁻¹ : Rˣ) : R) * D (w : R) = 0 := by
      have h := (D.leibniz (w : R) ((w⁻¹ : Rˣ) : R)).symm
      rw [smul_eq_mul, smul_eq_mul, hw_mul, D.map_one_eq_zero] at h
      exact h
    have hw_inv : D ((w⁻¹ : Rˣ) : R) = -(((w⁻¹ : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) * D (w : R)) := by
      have h1 : (w : R) * (D ((w⁻¹ : Rˣ) : R) +
          ((w⁻¹ : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) * D (w : R)) = 0 := by
        linear_combination h0 + (((w⁻¹ : Rˣ) : R) * D (w : R)) * hw_mul
      have h2 := congrArg (((w⁻¹ : Rˣ) : R) * ·) h1
      rw [mul_zero, ← mul_assoc, w.inv_mul, one_mul] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have hzm : ((u ^ Int.negSucc k : Rˣ) : R) = ((w⁻¹ : Rˣ) : R) := rfl
    rw [hzm, hw_inv, hnat (k + 1), Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    have hw_mul' : ((u ^ (k + 1) : Rˣ) : R) * ((w⁻¹ : Rˣ) : R) = 1 := hw_mul
    linear_combination -(((k : R) + 1) * ((w⁻¹ : Rˣ) : R) * ((u⁻¹ : Rˣ) : R) * D (u : R)) *
      hw_mul'

private lemma derivation_prod_cartanUnit {K : Type u} [CommRing K] {n : ℕ}
    (D : Derivation K (CartanTorusCoord K n) (CartanTorusCoord K n)) (e : Fin n → ℤ) :
    D (cartanMonomial K e : CartanTorusCoord K n) =
      (cartanMonomial K e : CartanTorusCoord K n) *
        ∑ i : Fin n,
          (e i : CartanTorusCoord K n) * cartanDiagInv K n i * D (cartanDiagCoord K n i) := by
  classical
  have hprod : ∀ s : Finset (Fin n),
      D ((∏ i ∈ s, cartanDiagUnit K n i ^ e i : (CartanTorusCoord K n)ˣ) :
          CartanTorusCoord K n) =
        ((∏ i ∈ s, cartanDiagUnit K n i ^ e i : (CartanTorusCoord K n)ˣ) :
            CartanTorusCoord K n) *
          ∑ i ∈ s,
            (e i : CartanTorusCoord K n) * cartanDiagInv K n i * D (cartanDiagCoord K n i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i₀ s hi₀ ih =>
      rw [Finset.prod_insert hi₀, Finset.sum_insert hi₀, Units.val_mul, D.leibniz,
        smul_eq_mul, smul_eq_mul, ih, derivation_unit_zpow D (cartanDiagUnit K n i₀) (e i₀)]
      simp only [coe_cartanDiagUnit, coe_inv_cartanDiagUnit]
      ring
  exact hprod Finset.univ

/-- Log-canonical bracket of two Cartan torus monomials under `cartanTorusBracket V`. -/
theorem cartanTorusBracket_cartanMonomial {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (V : CartanSkewMatrix K n) (e₁ e₂ : Fin n → ℤ) :
    cartanTorusBracket V (cartanMonomial K e₁ : CartanTorusCoord K n)
        (cartanMonomial K e₂ : CartanTorusCoord K n) =
      (∑ i : Fin n, ∑ j : Fin n, (e₁ i : K) * V.matrix i j * (e₂ j : K)) •
        ((cartanMonomial K e₁ : CartanTorusCoord K n) *
          (cartanMonomial K e₂ : CartanTorusCoord K n)) := by
  have hB := isPoissonBracket_cartanTorusBracket (K := K) (n := n) V
  let leftD (y : CartanTorusCoord K n) :
      Derivation K (CartanTorusCoord K n) (CartanTorusCoord K n) :=
    Derivation.mk' ((cartanTorusBracket V).flip y) fun a b ↦ by
      simp only [LinearMap.flip_apply, smul_eq_mul, hB.leibniz_left]; ring
  have hL : ∀ (e : Fin n → ℤ) (j : Fin n),
      cartanTorusBracket V (cartanMonomial K e : CartanTorusCoord K n) (cartanDiagCoord K n j) =
        (cartanMonomial K e : CartanTorusCoord K n) * cartanDiagCoord K n j *
          ∑ i : Fin n, (e i : CartanTorusCoord K n) * algebraMap K _ (V.matrix i j) := by
    intro e j
    change leftD (cartanDiagCoord K n j) (cartanMonomial K e : CartanTorusCoord K n) = _
    rw [derivation_prod_cartanUnit, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (cartanMonomial K e : CartanTorusCoord K n) *
        ((e i : CartanTorusCoord K n) * cartanDiagInv K n i *
          cartanTorusBracket V (cartanDiagCoord K n i) (cartanDiagCoord K n j)) = _
    rw [cartanTorusBracket_diagCoord, Algebra.smul_def]
    linear_combination ((cartanMonomial K e : CartanTorusCoord K n) * cartanDiagCoord K n j *
      (e i : CartanTorusCoord K n) * algebraMap K _ (V.matrix i j)) *
      (cartanDiagInv_mul_coord K n i)
  have hR := derivation_prod_cartanUnit (hB.hamiltonianDerivation (cartanMonomial K e₁ : _)) e₂
  simp only [hB.hamiltonianDerivation_apply] at hR
  rw [hR]
  have hterm : ∀ j : Fin n,
      (e₂ j : CartanTorusCoord K n) * cartanDiagInv K n j *
        cartanTorusBracket V (cartanMonomial K e₁ : _) (cartanDiagCoord K n j) =
      (cartanMonomial K e₁ : CartanTorusCoord K n) *
        ∑ i : Fin n, (e₁ i : CartanTorusCoord K n) * algebraMap K _ (V.matrix i j) *
          (e₂ j : CartanTorusCoord K n) := fun j ↦ by
    rw [hL e₁ j]
    calc (e₂ j : CartanTorusCoord K n) * cartanDiagInv K n j *
          ((cartanMonomial K e₁ : _) * cartanDiagCoord K n j *
            ∑ i : Fin n, (e₁ i : CartanTorusCoord K n) * algebraMap K _ (V.matrix i j))
        = (cartanDiagInv K n j * cartanDiagCoord K n j) * (cartanMonomial K e₁ : _) *
            ((e₂ j : CartanTorusCoord K n) *
              ∑ i : Fin n, (e₁ i : CartanTorusCoord K n) * algebraMap K _ (V.matrix i j)) := by ring
      _ = (cartanMonomial K e₁ : _) *
            ∑ i : Fin n, (e₁ i : CartanTorusCoord K n) * algebraMap K _ (V.matrix i j) *
              (e₂ j : CartanTorusCoord K n) := by
          rw [cartanDiagInv_mul_coord, one_mul, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n)), Algebra.smul_def, map_sum]
  simp only [map_sum, map_mul, map_intCast]
  ring

/-- Coaction $K$-algebra morphism `OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K]
CartanTorusCoord K n` dual to $(X, D) \mapsto X D$, sending $y_{ij}$ to
$y_{ij} \otimes d_i^{-1} d_{j + k}$. -/
noncomputable def openCellTorusCoaction (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] CartanTorusCoord K n :=
  MvPolynomial.aeval fun p : Fin k × Fin (n - k) ↦
    MvPolynomial.X p ⊗ₜ[K]
      (cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩)

/-- Definitional formula for `openCellTorusCoaction`. -/
theorem openCellTorusCoaction_def (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    openCellTorusCoaction K hkn = MvPolynomial.aeval fun p : Fin k × Fin (n - k) ↦
      MvPolynomial.X p ⊗ₜ[K]
        (cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩) := by rfl

/-- Evaluation of `openCellTorusCoaction` on `MvPolynomial.X p`. -/
@[simp, grind =] theorem openCellTorusCoaction_X (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (p : Fin k × Fin (n - k)) :
    openCellTorusCoaction K hkn (MvPolynomial.X p) =
      MvPolynomial.X p ⊗ₜ[K]
        (cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩) := by
  rw [openCellTorusCoaction_def, MvPolynomial.aeval_X]

private def cellTorusExp {k n : ℕ} (_hkn : k ≤ n) (p : Fin k × Fin (n - k)) (r : Fin n) : ℤ :=
  (if r.1 = p.2.1 + k then 1 else 0) - (if r.1 = p.1.1 then 1 else 0)

private lemma coe_cartanMonomial_cellTorusExp (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (p : Fin k × Fin (n - k)) :
    (cartanMonomial K (cellTorusExp hkn p) : CartanTorusCoord K n) =
      cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩ := by
  rw [cartanMonomial_def, Units.coe_prod]
  let i₀ : Fin n := ⟨p.1.1, by omega⟩
  let j₀ : Fin n := ⟨p.2.1 + k, by omega⟩
  have hne : i₀ ≠ j₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, j₀] at this; omega
  have hval : ∀ r : Fin n, ((cartanDiagUnit K n r ^ cellTorusExp hkn p r : _) :
        CartanTorusCoord K n) =
      if r = i₀ then cartanDiagInv K n i₀
      else if r = j₀ then cartanDiagCoord K n j₀ else 1 := fun r ↦ by
    dsimp [cellTorusExp]
    by_cases hr1 : r = i₀
    · have hne' : p.1.1 ≠ p.2.1 + k := ne_of_lt (by have := p.1.2; omega)
      simp [hr1, i₀, hne']
    · by_cases hr2 : r = j₀
      · have hne' : p.2.1 + k ≠ p.1.1 := ne_of_gt (by have := p.1.2; omega)
        subst hr2
        simp [hne.symm, j₀, hne']
      · have ha : r.1 ≠ p.2.1 + k := fun h ↦ hr2 (Fin.ext h)
        have hb : r.1 ≠ p.1.1 := fun h ↦ hr1 (Fin.ext h)
        simp [hr1, hr2, ha, hb]
  have hi₀ := Finset.mem_univ i₀
  have hj₀ : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₀⟩
  rw [← Finset.mul_prod_erase Finset.univ _ hi₀, hval i₀,
    ← Finset.mul_prod_erase (Finset.univ.erase i₀) _ hj₀, hval j₀,
    Finset.prod_eq_one (fun r hr ↦ by
      have hrj := (Finset.mem_erase.mp hr).1
      have hri := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      simp [hval r, hri, hrj]),
    mul_one]
  simp [hne.symm]
  rfl

/-- **Proposition 4.1(i)**: the Cartan torus coaction `openCellTorusCoaction K hkn`
is a Poisson algebra morphism from `(OpenCellPoly K k n, grassmannianScaledPolyBracket c S hkn)`
into `(OpenCellPoly K k n ⊗[K] CartanTorusCoord K n, tensorPoisson (c • grassmannianStdPolyBracket
K k n) (cartanTorusBracket (-((2 : K)⁻¹ • S))))`. -/
theorem isPoissonAlgHom_openCellTorusCoaction {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    LinearMap.IsPoissonAlgHom (grassmannianScaledPolyBracket c S hkn)
      (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
        (cartanTorusBracket (-((2 : K)⁻¹ • S))))
      (openCellTorusCoaction K hkn) := by
  have hB₁ := isPoissonBracket_grassmannianScaledPolyBracket c S hkn
  have hB₀ := (isPoissonBracket_grassmannianStdPolyBracket K hkn).smul c
  have hB₂ := isPoissonBracket_cartanTorusBracket (K := K) (n := n) (-((2 : K)⁻¹ • S))
  refine hB₁.isPoissonAlgHom_of_eq_on_generators (hB₀.tensorPoisson hB₂)
    MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  rw [grassmannianScaledPolyBracket_X_X]
  simp only [map_add, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    openCellTorusCoaction_X, LinearMap.tensorPoisson_tmul, LinearMap.smul_apply,
    grassmannianStdPolyBracket_X_X]
  have hm : (cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨q.2.1 + k, by omega⟩) *
        (cartanDiagInv K n ⟨q.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩) =
      (cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩) *
        (cartanDiagInv K n ⟨q.1.1, by omega⟩ * cartanDiagCoord K n ⟨q.2.1 + k, by omega⟩) := by ring
  have hbr : cartanTorusBracket (-((2 : K)⁻¹ • S))
        (cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩)
        (cartanDiagInv K n ⟨q.1.1, by omega⟩ * cartanDiagCoord K n ⟨q.2.1 + k, by omega⟩) =
      ((S.matrix ⟨p.1.1, by omega⟩ ⟨q.2.1 + k, by omega⟩ +
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.1.1, by omega⟩ ⟨q.1.1, by omega⟩ -
          S.matrix ⟨p.2.1 + k, by omega⟩ ⟨q.2.1 + k, by omega⟩) / 2) •
        ((cartanDiagInv K n ⟨p.1.1, by omega⟩ * cartanDiagCoord K n ⟨p.2.1 + k, by omega⟩) *
          (cartanDiagInv K n ⟨q.1.1, by omega⟩ * cartanDiagCoord K n ⟨q.2.1 + k, by omega⟩)) := by
    rw [← coe_cartanMonomial_cellTorusExp K hkn p, ← coe_cartanMonomial_cellTorusExp K hkn q,
      cartanTorusBracket_cartanMonomial]
    congr 1
    let ip : Fin n := ⟨p.1.1, by omega⟩; let jp : Fin n := ⟨p.2.1 + k, by omega⟩
    let iq : Fin n := ⟨q.1.1, by omega⟩; let jq : Fin n := ⟨q.2.1 + k, by omega⟩
    have hexp : ∀ (x : Fin k × Fin (n - k)) (f : Fin n → K),
        (∑ r : Fin n, (cellTorusExp hkn x r : K) * f r) =
          f ⟨x.2.1 + k, by omega⟩ - f ⟨x.1.1, by omega⟩ := fun x f ↦ by
      simp_rw [cellTorusExp, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
        Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single ⟨x.2.1 + k, by omega⟩
          (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hr) (by simp),
        Finset.sum_eq_single ⟨x.1.1, by omega⟩
          (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hr) (by simp)]
      simp
    have hsum : (∑ r : Fin n, ∑ s : Fin n,
          (cellTorusExp hkn p r : K) * (-((2 : K)⁻¹ • S)).matrix r s *
            (cellTorusExp hkn q s : K)) =
        (S.matrix ip jq + S.matrix jp iq - S.matrix ip iq - S.matrix jp jq) / 2 := by
      simp_rw [CartanSkewMatrix.neg_matrix, CartanSkewMatrix.smul_matrix, Matrix.neg_apply,
        Matrix.smul_apply, smul_eq_mul]
      have hin : ∀ r : Fin n,
          (∑ s : Fin n, (cellTorusExp hkn p r : K) * -((2 : K)⁻¹ * S.matrix r s) *
            (cellTorusExp hkn q s : K)) =
          (cellTorusExp hkn p r : K) *
            (-(2⁻¹ * S.matrix r jq) + 2⁻¹ * S.matrix r iq) := fun r ↦ by
        rw [show (∑ s : Fin n, (cellTorusExp hkn p r : K) * -((2 : K)⁻¹ * S.matrix r s) *
              (cellTorusExp hkn q s : K)) =
            (cellTorusExp hkn p r : K) *
              ∑ s : Fin n, (cellTorusExp hkn q s : K) * -((2 : K)⁻¹ * S.matrix r s) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        rw [hexp q (fun s ↦ -((2 : K)⁻¹ * S.matrix r s))]; congr 1; ring
      simp_rw [hin]
      rw [hexp p (fun r ↦ -(2⁻¹ * S.matrix r jq) + 2⁻¹ * S.matrix r iq)]
      ring
    exact hsum
  rw [hbr, ← map_mul (algebraMap K _)]
  simp only [← Algebra.smul_def, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [hm, show c / 2 * (intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) =
      c * ((intSign ((q.2 : ℤ) - (p.2 : ℤ)) - intSign ((q.1 : ℤ) - (p.1 : ℤ))) / 2) by ring]

/-- Specialization of Proposition 4.1(i) (`c = 1`): `(X, D) ↦ X D` is Poisson from
$G_k^0(n)^{\{0\}} \times \mathcal{H}^{\{-\frac{1}{2} S\}}$ to $G_k^0(n)^{\{S\}}$. -/
theorem isPoissonAlgHom_openCellTorusCoaction_one {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    LinearMap.IsPoissonAlgHom (grassmannianOpenCellBracket S hkn)
      (LinearMap.tensorPoisson (grassmannianStdPolyBracket K k n)
        (cartanTorusBracket (-((2 : K)⁻¹ • S))))
      (openCellTorusCoaction K hkn) := by
  simpa [grassmannianOpenCellBracket_def] using
    isPoissonAlgHom_openCellTorusCoaction (1 : K) S hkn

/-- Left-inverse retraction `OpenCellPoly K k n ⊗[K] CartanTorusCoord K n →ₐ[K] OpenCellPoly K k n`
corresponding to the identity section $X \mapsto (X, I_n)$. -/
noncomputable def openCellTorusRetraction (K : Type u) [CommRing K] (k n : ℕ) :
    OpenCellPoly K k n ⊗[K] CartanTorusCoord K n →ₐ[K] OpenCellPoly K k n :=
  (Algebra.TensorProduct.rid K K (OpenCellPoly K k n)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K (OpenCellPoly K k n)) (cartanTorusCounit K n))

/-- `openCellTorusRetraction K k n` is a left inverse to `openCellTorusCoaction K hkn`. -/
@[simp] theorem openCellTorusRetraction_comp (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    (openCellTorusRetraction K k n).comp (openCellTorusCoaction K hkn) =
      AlgHom.id K (OpenCellPoly K k n) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  have hcounit_inv : ∀ i : Fin n, cartanTorusCounit K n (cartanDiagInv K n i) = 1 := fun i ↦ by
    simp [cartanDiagInv_def, map_prod]
  simp [openCellTorusRetraction, hcounit_inv]

/-- `openCellTorusCoaction K hkn` is injective over any commutative ring `K`. -/
theorem openCellTorusCoaction_injective (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    Function.Injective (openCellTorusCoaction K hkn) :=
  Function.LeftInverse.injective (g := openCellTorusRetraction K k n) fun f ↦
    AlgHom.congr_fun (openCellTorusRetraction_comp K hkn) f

/-- Uniqueness part of Proposition 4.1(i): any bracket `B` on `OpenCellPoly K k n` making
`openCellTorusCoaction K hkn` a Poisson morphism into
`(c • grassmannianStdPolyBracket K k n) ⊗ cartanTorusBracket (-((2 : K)⁻¹ • S))` equals
`grassmannianScaledPolyBracket c S hkn`. -/
theorem eq_grassmannianScaledPolyBracket_of_isPoissonAlgHom {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    {B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n}
    (hB : LinearMap.IsPoissonAlgHom B
      (LinearMap.tensorPoisson (c • grassmannianStdPolyBracket K k n)
        (cartanTorusBracket (-((2 : K)⁻¹ • S))))
      (openCellTorusCoaction K hkn)) :
    B = grassmannianScaledPolyBracket c S hkn := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
  apply openCellTorusCoaction_injective K hkn
  have h1 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hB f g
  have h2 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (isPoissonAlgHom_openCellTorusCoaction c S hkn) f g
  exact h1.trans h2.symm

/-- Unscaled (`c = 1`) uniqueness in Proposition 4.1(i). -/
theorem eq_grassmannianOpenCellBracket_of_isPoissonAlgHom {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (S : CartanSkewMatrix K n) (hkn : k ≤ n)
    {B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n}
    (hB : LinearMap.IsPoissonAlgHom B
      (LinearMap.tensorPoisson (grassmannianStdPolyBracket K k n)
        (cartanTorusBracket (-((2 : K)⁻¹ • S))))
      (openCellTorusCoaction K hkn)) :
    B = grassmannianOpenCellBracket S hkn :=
  eq_grassmannianScaledPolyBracket_of_isPoissonAlgHom 1 S hkn (by simpa using hB)

end OpenCellTorusCoaction

end Papers.arxiv_0909_0361
