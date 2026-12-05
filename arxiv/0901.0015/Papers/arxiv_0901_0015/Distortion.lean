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

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import PaperLib.Topology.Metrizable.Submetrizable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling

import PaperLib.Probability.Coupling.MaximalCoupling
import PaperLib.Topology.Cardinal.CompactSneider
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Cost.WeakConvergence
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.Gluing

/-!
# Distortion Functions on Compact Sets and Compact Groups

This module formalizes Section 2 of Peter Harremoës, "Maximum Entropy on Compact Groups"
(`arXiv:0901.0015`, staged 2009-03-29 revision).

## Main declarations

- `IsContinuousDistortion`: predicate for a continuous nonnegative distortion `d : C × C → ℝ`
  vanishing exclusively on the diagonal.
- `so2Distortion`: squared Euclidean distance on the unit circle transferred to `SO(2)`,
  satisfying `4 * sin²((x - y)/2) = 2 - 2 cos(x - y)` and the normalized Hilbert–Schmidt formula.
- `t2Space_of_isContinuousDistortion`, `isOpen_iff_distortionBall`,
  `topologicalSpace_eq_generateFrom_distortionBall`,
  `secondCountableTopology_of_isContinuousDistortion`,
  `metrizableSpace_of_isContinuousDistortion`, `polishSpace_of_isContinuousDistortion`,
  `standardBorelSpace_of_isContinuousDistortion`: compact distortion topology and induced Polish
  and standard Borel structure.
- `boolDiscreteDistortion`, `lemmaUnif_literal_counterexample`, `lemmaUnif_repaired`:
  counterexample to the literal Eq. (1) typo (`f₁(d(z, y))`) and the repaired monotone
  continuous modulus `|d(x, y) - d(z, y)| ≤ f₁(d(z, x))` (and symmetric forms).
- `dMax`, `distortionOT`, `exists_optimal_coupling_distortionOT`,
  `exists_distortionOT_triangle_substitute`, `isOpen_probabilityMeasure_iff_distortionOT`,
  `distortionOT_le_dMax_mul_half_tvDist`: optimal-transport extension to `ProbabilityMeasure C`,
  weak-topology ball generation, triangle substitute `f₂`, and total-variation bound.
- `IsRightInvariantDistortion`, `eq_mul_inv_one_of_isRightInvariant`, `dMax_eq_iSup_one`:
  right-invariant group distortions.

## Source correspondence

- `compgr6.tex:166-191` (Example 3, Figure 1): `IsContinuousDistortion`,
  `so2Distortion`, `so2Distortion_so2Rotation`, `so2Distortion_so2Rotation_eq_two_sub_two_cos`.
- `compgr6.tex:199-205` (Theorem 4): `isOpen_iff_distortionBall`,
  `topologicalSpace_eq_generateFrom_distortionBall`.
- `compgr6.tex:225-234` (Lemma 5, Eq. (1)): `lemmaUnif_literal_counterexample`,
  `lemmaUnif_repaired`.
- `compgr6.tex:261-312` (Theorem 6): `dMax`, `distortionOT`,
  `exists_distortionOT_triangle_substitute`, `isOpen_probabilityMeasure_iff_distortionOT`.
- `compgr6.tex:314-323`: `IsRightInvariantDistortion`, `eq_mul_inv_one_of_isRightInvariant`.

## Formalization notes

- `compgr6.tex:225-234` (Lemma 5, Eq. (1)): literal right-hand side writes
  `f₁(d(z, y))` instead of `f₁(d(z, x))` (see `lemmaUnif_literal_counterexample` and
  `lemmaUnif_repaired`).
-/

public section

namespace Papers.arxiv_0901_0015

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Continuous distortion functions and the SO(2) unit-circle distortion -/

/-- A continuous distortion function `d : C × C → ℝ` is continuous, nonnegative, and vanishes
exclusively on the diagonal `x = y`. -/
@[mk_iff]
structure IsContinuousDistortion {C : Type*} [TopologicalSpace C] (d : C × C → ℝ) : Prop where
  continuous_d : Continuous d
  nonneg : ∀ x y : C, 0 ≤ d (x, y)
  eq_zero_iff : ∀ x y : C, d (x, y) = 0 ↔ x = y

/-- A distortion `d : G × G → ℝ` on a group `G` is right-invariant when
`d (x * z, y * z) = d (x, y)` for all `x, y, z : G`. -/
def IsRightInvariantDistortion {G : Type*} [Group G] (d : G × G → ℝ) : Prop :=
  ∀ x y z : G, d (x * z, y * z) = d (x, y)

theorem isRightInvariantDistortion_def {G : Type*} [Group G] (d : G × G → ℝ) :
    IsRightInvariantDistortion d = ∀ x y z : G, d (x * z, y * z) = d (x, y) := by
  rfl

@[simp]
theorem isRightInvariantDistortion_iff {G : Type*} [Group G] (d : G × G → ℝ) :
    IsRightInvariantDistortion d ↔ ∀ x y z : G, d (x * z, y * z) = d (x, y) :=
  Iff.rfl

/-- Right-invariant distortion satisfies `d (x, y) = d (x * y⁻¹, 1)`. -/
theorem eq_mul_inv_one_of_isRightInvariant {G : Type*} [Group G] {d : G × G → ℝ}
    (hd : IsRightInvariantDistortion d) (x y : G) : d (x, y) = d (x * y⁻¹, 1) := by
  simpa using (hd x y y⁻¹).symm

/-- Constructing a right-invariant continuous distortion on a topological group `G` from a
continuous nonnegative function `φ : G → ℝ` vanishing only at `1`. -/
theorem isContinuousDistortion_of_mul_inv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {φ : G → ℝ} (hφc : Continuous φ) (hφnn : ∀ g : G, 0 ≤ φ g)
    (hφ0 : ∀ g : G, φ g = 0 ↔ g = 1) :
    IsContinuousDistortion (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) where
  continuous_d := hφc.comp (continuous_fst.mul continuous_snd.inv)
  nonneg x y := hφnn (x * y⁻¹)
  eq_zero_iff x y := by rw [hφ0, mul_inv_eq_one]

/-- Any distortion of the form `(x, y) ↦ φ (x * y⁻¹)` is right-invariant. -/
theorem isRightInvariantDistortion_of_mul_inv {G : Type*} [Group G] (φ : G → ℝ) :
    IsRightInvariantDistortion (fun p : G × G ↦ φ (p.1 * p.2⁻¹)) := fun x y z ↦ by
  simp [mul_assoc]

/-- The canonical distortion on `SO(2)` given by squared Euclidean distance between the images of
the first standard unit basis vector `e₀` on the unit circle. -/
noncomputable def so2Distortion :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ → ℝ :=
  fun p ↦
    ‖Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv p.1 (EuclideanSpace.single 0 1) -
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv p.2 (EuclideanSpace.single 0 1)‖ ^ 2

theorem so2Distortion_def :
    so2Distortion = fun p :
        Matrix.specialOrthogonalGroup (Fin 2) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
      ‖Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv p.1
          (EuclideanSpace.single 0 1) -
        Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv p.2
          (EuclideanSpace.single 0 1)‖ ^ 2 := by
  rfl

@[simp]
theorem so2Distortion_apply
    (g h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2Distortion (g, h) =
      ‖Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv g (EuclideanSpace.single 0 1) -
        Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv h (EuclideanSpace.single 0 1)‖ ^ 2 := by
  rfl

/-- Explicit entry formula `2 - 2 * (g₀₀ h₀₀ + g₁₀ h₁₀)` for `so2Distortion`. -/
theorem so2Distortion_eq_two_sub_two_dot
    (g h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2Distortion (g, h) =
      2 - 2 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0) := by
  have hg : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 =
      1 := by
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
    linarith [show (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 =
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 by rw [h01]; ring]
  have hh : (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 + (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 =
      1 := by
    obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.2
    linarith [show (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 =
        (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 by rw [h01]; ring]
  rw [so2Distortion_apply, EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_single,
    Matrix.col_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  linarith

/-- On planar rotations, `so2Distortion (so2Rotation x, so2Rotation y) = 2 - 2 * cos (x - y)`. -/
theorem so2Distortion_so2Rotation_eq_two_sub_two_cos (x y : ℝ) :
    so2Distortion (Matrix.SpecialOrthogonalGroup.so2Rotation x,
      Matrix.SpecialOrthogonalGroup.so2Rotation y) = 2 - 2 * Real.cos (x - y) := by
  rw [so2Distortion_eq_two_sub_two_dot]
  simp [Real.cos_sub]

/-- On planar rotations, `so2Distortion (so2Rotation x, so2Rotation y) = 4 * sin²((x - y) / 2)`. -/
theorem so2Distortion_so2Rotation (x y : ℝ) :
    so2Distortion (Matrix.SpecialOrthogonalGroup.so2Rotation x,
      Matrix.SpecialOrthogonalGroup.so2Rotation y) = 4 * Real.sin ((x - y) / 2) ^ 2 := by
  rw [so2Distortion_so2Rotation_eq_two_sub_two_cos]
  have hcos : Real.cos (x - y) = 1 - 2 * Real.sin ((x - y) / 2) ^ 2 := by
    have h := Real.cos_two_mul ((x - y) / 2)
    have h2 : 2 * ((x - y) / 2) = x - y := by ring
    rw [h2] at h
    linarith [Real.cos_sq_add_sin_sq ((x - y) / 2)]
  rw [hcos]
  ring

/-- Half the squared Frobenius (Hilbert–Schmidt) distance agrees with `so2Distortion`. -/
theorem so2Distortion_eq_half_frobenius (g h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2Distortion (g, h) =
      (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ j : Fin 2,
        ((g : Matrix (Fin 2) (Fin 2) ℝ) i j - (h : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 := by
  obtain ⟨hg00, hg01, hgsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp g.2
  obtain ⟨hh00, hh01, hhsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp h.2
  rw [so2Distortion_eq_two_sub_two_dot]
  simp only [Fin.sum_univ_two]
  have hg10 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
    linarith
  have hh10 : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -(h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
    linarith
  rw [hg00, hg10, hh00, hh10]
  linarith [show ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2 +
      (-(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 - -(h : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 +
      (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 - (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 +
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2) =
      2 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 +
      ((h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 + (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) -
      2 * ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 +
      -(g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * -(h : Matrix (Fin 2) (Fin 2) ℝ) 0 1)) by ring,
    show (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 + (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 = 1 by
      rw [← hg00]; exact hgsq,
    show (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 + (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 = 1 by
      rw [← hh00]; exact hhsq]

/-- `so2Distortion` is a continuous distortion function on `SO(2)`. -/
theorem isContinuousDistortion_so2Distortion : IsContinuousDistortion so2Distortion where
  continuous_d := by
    have heq : so2Distortion = fun p :
        Matrix.specialOrthogonalGroup (Fin 2) ℝ × Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦
        2 - 2 * ((p.1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (p.2 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
          (p.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (p.2 : Matrix (Fin 2) (Fin 2) ℝ) 1 0) :=
      funext fun p ↦ so2Distortion_eq_two_sub_two_dot p.1 p.2
    rw [heq]
    have h1 : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin 2) ℝ ×
        Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦ (p.1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin 2) ℝ ×
        Matrix.specialOrthogonalGroup (Fin 2) ℝ ↦ (p.2 : Matrix (Fin 2) (Fin 2) ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.sub (continuous_const.mul
      (((h1.matrix_elem 0 0).mul (h2.matrix_elem 0 0)).add
        ((h1.matrix_elem 1 0).mul (h2.matrix_elem 1 0))))
  nonneg g h := sq_nonneg _
  eq_zero_iff g h := by
    constructor
    · intro hd
      obtain ⟨x, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g
      obtain ⟨y, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
      rw [so2Distortion_so2Rotation_eq_two_sub_two_cos] at hd
      have hcos : Real.cos (x - y) = 1 := by linarith
      have hsin : Real.sin (x - y) = 0 := by
        have h1 := Real.cos_sq_add_sin_sq (x - y)
        rw [hcos, one_pow] at h1
        nlinarith [sq_nonneg (Real.sin (x - y))]
      have hrot : Matrix.SpecialOrthogonalGroup.so2Rotation (x - y) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin]
      rw [Matrix.SpecialOrthogonalGroup.so2Rotation_sub] at hrot
      exact mul_inv_eq_one.mp hrot
    · rintro rfl
      simp

/-- `so2Distortion` is right-invariant on `SO(2)`. -/
theorem isRightInvariantDistortion_so2Distortion :
    IsRightInvariantDistortion so2Distortion := by
  intro g h k
  obtain ⟨x, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g
  obtain ⟨y, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
  obtain ⟨z, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective k
  simp only [← Matrix.SpecialOrthogonalGroup.so2Rotation_add,
    so2Distortion_so2Rotation_eq_two_sub_two_cos]
  ring_nf

theorem so2Distortion_le_four (g h : Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2Distortion (g, h) ≤ 4 := by
  obtain ⟨x, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective g
  obtain ⟨y, rfl⟩ := Matrix.SpecialOrthogonalGroup.so2Rotation_surjective h
  rw [so2Distortion_so2Rotation_eq_two_sub_two_cos]
  linarith [Real.neg_one_le_cos (x - y)]

theorem so2Distortion_so2Rotation_pi_one :
    so2Distortion (Matrix.SpecialOrthogonalGroup.so2Rotation Real.pi, 1) = 4 := by
  rw [← Matrix.SpecialOrthogonalGroup.so2Rotation_zero,
    so2Distortion_so2Rotation_eq_two_sub_two_cos]
  simp
  norm_num

/-! ### 2. Compact distortion ball topology and induced Polish / standard Borel structure -/

section DistortionTopology

variable {C : Type*} [TopologicalSpace C] {d : C × C → ℝ}

/-- Any space admitting a continuous distortion `d` is Hausdorff (`T2Space`), since
the diagonal equals `d ⁻¹' {0}`. -/
theorem t2Space_of_isContinuousDistortion (hd : IsContinuousDistortion d) : T2Space C := by
  rw [t2_iff_isClosed_diagonal]
  have hdiag : Set.diagonal C = d ⁻¹' {(0 : ℝ)} := by
    ext ⟨x, y⟩
    simp [Set.mem_diagonal_iff, hd.eq_zero_iff]
  rw [hdiag]
  exact isClosed_singleton.preimage hd.continuous_d

/-- Openness of every distortion ball `{x : C | d (x, y) < r}`. -/
theorem isOpen_distortionBall (hd : IsContinuousDistortion d) (y : C) (r : ℝ) :
    IsOpen {x : C | d (x, y) < r} :=
  isOpen_Iio.preimage (hd.continuous_d.comp (continuous_id.prodMk continuous_const))

/-- A space with a continuous distortion has a zero-set diagonal. -/
theorem hasZeroSetDiagonal_of_isContinuousDistortion (hd : IsContinuousDistortion d) :
    HasZeroSetDiagonal C :=
  ⟨⟨d, hd.continuous_d⟩, hd.eq_zero_iff⟩

/-- A space with a continuous distortion has a `G_δ`-diagonal. -/
theorem hasGDeltaDiagonal_of_isContinuousDistortion (hd : IsContinuousDistortion d) :
    HasGDeltaDiagonal C :=
  (hasZeroSetDiagonal_of_isContinuousDistortion hd).hasRegularGDeltaDiagonal.hasGDeltaDiagonal

variable [CompactSpace C]

/-- A compact space with a continuous distortion is second-countable (via Šneider's theorem). -/
theorem secondCountableTopology_of_isContinuousDistortion (hd : IsContinuousDistortion d) :
    SecondCountableTopology C := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  exact secondCountableTopology_of_hasGDeltaDiagonal
    (hasGDeltaDiagonal_of_isContinuousDistortion hd)

/-- A compact space with a continuous distortion is metrizable. -/
theorem metrizableSpace_of_isContinuousDistortion (hd : IsContinuousDistortion d) :
    MetrizableSpace C := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  exact metrizableSpace_of_hasGDeltaDiagonal (hasGDeltaDiagonal_of_isContinuousDistortion hd)

/-- A compact space with a continuous distortion is a Polish space. -/
theorem polishSpace_of_isContinuousDistortion (hd : IsContinuousDistortion d) :
    PolishSpace C := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  exact polishSpace_of_compact_t2_secondCountable C

/-- A compact Borel space with a continuous distortion is standard Borel. -/
theorem standardBorelSpace_of_isContinuousDistortion [MeasurableSpace C] [BorelSpace C]
    (hd : IsContinuousDistortion d) : StandardBorelSpace C := by
  have : PolishSpace C := polishSpace_of_isContinuousDistortion hd
  infer_instance

/-- **Topology theorem (`compgr6.tex:199-205`)**: on a compact space `C`, a subset `B` is open if
and only if every `y ∈ B` is the center of a positive-radius distortion ball contained in `B`. -/
theorem isOpen_iff_distortionBall (hd : IsContinuousDistortion d) (B : Set C) :
    IsOpen B ↔ ∀ y ∈ B, ∃ r > 0, {x : C | d (x, y) < r} ⊆ B := by
  constructor
  · intro hB y hyB
    by_cases hcompl : Bᶜ.Nonempty
    · have hc : IsCompact Bᶜ := hB.isClosed_compl.isCompact
      have hcont : Continuous (fun x : C ↦ d (x, y)) :=
        hd.continuous_d.comp (continuous_id.prodMk continuous_const)
      obtain ⟨x₀, hx₀, hmin⟩ := hc.exists_isMinOn hcompl hcont.continuousOn
      have hpos : 0 < d (x₀, y) := by
        have hne : x₀ ≠ y := fun heq ↦ hx₀ (heq ▸ hyB)
        exact lt_of_le_of_ne (hd.nonneg x₀ y) (Ne.symm ((hd.eq_zero_iff x₀ y).not.mpr hne))
      refine ⟨d (x₀, y), hpos, fun x hx ↦ ?_⟩
      by_contra hxB
      exact not_lt_of_ge (hmin hxB) hx
    · rw [Set.not_nonempty_iff_eq_empty] at hcompl
      have hBuniv : B = Set.univ := compl_empty_iff.mp hcompl
      subst hBuniv
      exact ⟨1, zero_lt_one, Set.subset_univ _⟩
  · intro hball
    rw [isOpen_iff_forall_mem_open]
    intro y hyB
    obtain ⟨r, hr, hsub⟩ := hball y hyB
    refine ⟨{x : C | d (x, y) < r}, hsub, isOpen_distortionBall hd y r, ?_⟩
    simpa [(hd.eq_zero_iff y y).mpr rfl] using hr

/-- The ambient topology on `C` coincides with the topology generated by positive-radius
distortion balls. -/
theorem topologicalSpace_eq_generateFrom_distortionBall (hd : IsContinuousDistortion d) :
    (‹TopologicalSpace C›) =
      TopologicalSpace.generateFrom
        {U : Set C | ∃ (y : C) (r : ℝ), 0 < r ∧ U = {x : C | d (x, y) < r}} := by
  refine TopologicalSpace.ext_iff.mpr fun B ↦ ?_
  rw [isOpen_iff_distortionBall hd B]
  constructor
  · intro hB
    have hBun : B = ⋃ y : C, ⋃ _ : y ∈ B, ⋃ r : ℝ,
        ⋃ _ : 0 < r ∧ {x : C | d (x, y) < r} ⊆ B, {x : C | d (x, y) < r} := by
      ext z
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · intro hzB
        obtain ⟨r, hr, hsub⟩ := hB z hzB
        refine ⟨z, hzB, r, ⟨hr, hsub⟩, ?_⟩
        simpa [(hd.eq_zero_iff z z).mpr rfl] using hr
      · rintro ⟨y, -, r, ⟨-, hsub⟩, hz⟩
        exact hsub hz
    rw [hBun]
    refine @isOpen_iUnion C C (TopologicalSpace.generateFrom _) _ fun y ↦
      @isOpen_iUnion C (y ∈ B) (TopologicalSpace.generateFrom _) _ fun _ ↦
      @isOpen_iUnion C ℝ (TopologicalSpace.generateFrom _) _ fun r ↦
      @isOpen_iUnion C (0 < r ∧ {x : C | d (x, y) < r} ⊆ B)
        (TopologicalSpace.generateFrom _) _ fun hr ↦ ?_
    exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨y, r, hr.1, rfl⟩
  · intro hgen
    rw [← isOpen_iff_distortionBall hd B]
    induction hgen with
    | basic U hU =>
      rcases hU with ⟨y, r, -, rfl⟩
      exact isOpen_distortionBall hd y r
    | univ => exact isOpen_univ
    | inter s₁ s₂ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
    | sUnion S _ ih => exact isOpen_sUnion ih

end DistortionTopology

/-! ### 3. Counterexample and repaired Lemma 5 (Eq. (1), `compgr6.tex:225-234`) -/

/-- Discrete `0`-`1` distortion on `Bool`, satisfying all standing assumptions of Section 2. -/
def boolDiscreteDistortion (p : Bool × Bool) : ℝ :=
  if p.1 = p.2 then 0 else 1

theorem boolDiscreteDistortion_def (p : Bool × Bool) :
    boolDiscreteDistortion p = if p.1 = p.2 then 0 else 1 := by
  rfl

@[simp]
theorem boolDiscreteDistortion_apply (x y : Bool) :
    boolDiscreteDistortion (x, y) = if x = y then 0 else 1 := by
  rfl

theorem isContinuousDistortion_boolDiscreteDistortion :
    IsContinuousDistortion boolDiscreteDistortion where
  continuous_d := continuous_of_discreteTopology
  nonneg x y := by by_cases h : x = y <;> simp [h]
  eq_zero_iff x y := by by_cases h : x = y <;> simp [h]

/-- **Literal counterexample to Lemma 5 (Eq. (1), `compgr6.tex:225-234`)**: under the literal
inequality `|d(x, y) - d(z, y)| ≤ f₁(d(z, y))` with `f₁(0) = 0`, setting `z = y` forces
`d(x, y) ≤ 0`, which fails on `Bool` with `boolDiscreteDistortion`. -/
theorem lemmaUnif_literal_counterexample :
    ¬ ∃ f₁ : ℝ → ℝ, f₁ 0 = 0 ∧
      ∀ x y z : Bool,
        |boolDiscreteDistortion (x, y) - boolDiscreteDistortion (z, y)| ≤
          f₁ (boolDiscreteDistortion (z, y)) := by
  rintro ⟨f₁, hf0, hineq⟩
  have h := hineq true false false
  simp [hf0] at h
  norm_num at h

section LemmaUnifRepair

variable {C : Type*} [TopologicalSpace C] [CompactSpace C] {d : C × C → ℝ}

private noncomputable def distSym (d : C × C → ℝ) (x z : C) : ℝ :=
  min (d (x, z)) (d (z, x))

private noncomputable def distOsc (d : C × C → ℝ) (x y z : C) : ℝ :=
  max |d (x, y) - d (z, y)| |d (y, x) - d (y, z)|

private lemma exists_delta_distOsc_lt (hd : IsContinuousDistortion d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y z : C, distSym d x z < δ → distOsc d x y z < ε := by
  by_contra hno
  push Not at hno
  have hchoice : ∀ n : ℕ, ∃ p : C × C × C,
      distSym d p.1 p.2.2 < (1 : ℝ) / (n + 1) ∧ ε ≤ distOsc d p.1 p.2.1 p.2.2 := fun n ↦ by
    obtain ⟨x, y, z, h⟩ := hno ((1 : ℝ) / (n + 1)) (by positivity)
    exact ⟨(x, y, z), h⟩
  choose p hp1 hp2 using hchoice
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_clusterPt (f := Filter.map p atTop)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  have hnebot : (𝓝 q ⊓ Filter.map p atTop).NeBot := hq
  have hsym_cont : Continuous (fun q : C × C × C ↦ distSym d q.1 q.2.2) :=
    (hd.continuous_d.comp (continuous_fst.prodMk continuous_snd.snd)).min
      (hd.continuous_d.comp (continuous_snd.snd.prodMk continuous_fst))
  have hosc_cont : Continuous (fun q : C × C × C ↦ distOsc d q.1 q.2.1 q.2.2) :=
    ((hd.continuous_d.comp (continuous_fst.prodMk continuous_snd.fst)).sub
      (hd.continuous_d.comp (continuous_snd.snd.prodMk continuous_snd.fst))).abs.max
      ((hd.continuous_d.comp (continuous_snd.fst.prodMk continuous_fst)).sub
        (hd.continuous_d.comp (continuous_snd.fst.prodMk continuous_snd.snd))).abs
  have hsym_le : ∀ r > 0, distSym d q.1 q.2.2 ≤ r := by
    intro r hr
    have hev : ∀ᶠ n in atTop, distSym d (p n).1 (p n).2.2 ≤ r := by
      have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn
      exact (hp1 n).le.trans hn.le
    have hmem : {q' : C × C × C | distSym d q'.1 q'.2.2 ≤ r} ∈ 𝓝 q ⊓ Filter.map p atTop :=
      Filter.mem_inf_of_right hev
    have hlim : Tendsto (fun q' : C × C × C ↦ distSym d q'.1 q'.2.2)
        (𝓝 q ⊓ Filter.map p atTop) (𝓝 (distSym d q.1 q.2.2)) :=
      hsym_cont.continuousAt.tendsto.mono_left inf_le_left
    exact le_of_tendsto hlim hmem
  have hsym0 : distSym d q.1 q.2.2 = 0 := by
    refine le_antisymm ?_ (le_min (hd.nonneg q.1 q.2.2) (hd.nonneg q.2.2 q.1))
    by_contra hgt
    push Not at hgt
    exact absurd (hsym_le _ (half_pos hgt)) (not_le_of_gt (half_lt_self hgt))
  have hxz : q.1 = q.2.2 := by
    rcases min_eq_iff.mp hsym0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact (hd.eq_zero_iff q.1 q.2.2).mp h1
    · exact ((hd.eq_zero_iff q.2.2 q.1).mp h2).symm
  have hosc_ge : ε ≤ distOsc d q.1 q.2.1 q.2.2 := by
    have hlim : Tendsto (fun q' : C × C × C ↦ distOsc d q'.1 q'.2.1 q'.2.2)
        (𝓝 q ⊓ Filter.map p atTop) (𝓝 (distOsc d q.1 q.2.1 q.2.2)) :=
      hosc_cont.continuousAt.tendsto.mono_left inf_le_left
    have hev : ∀ᶠ n in atTop, ε ≤ distOsc d (p n).1 (p n).2.1 (p n).2.2 :=
      Eventually.of_forall hp2
    exact ge_of_tendsto hlim (Filter.mem_inf_of_right hev)
  have hosc0 : distOsc d q.1 q.2.1 q.2.2 = 0 := by
    simp [distOsc, hxz]
  linarith

/-- **Maximum distortion `d_max` (`compgr6.tex:271`)** on a compact space `C`. -/
noncomputable def dMax (d : C × C → ℝ) : ℝ :=
  ⨆ p : C × C, d p

omit [TopologicalSpace C] [CompactSpace C] in
theorem dMax_def (d : C × C → ℝ) : dMax d = ⨆ p : C × C, d p := by
  rfl

theorem bddAbove_range_dist (hd : IsContinuousDistortion d) :
    BddAbove (Set.range d) := by
  rw [← Set.image_univ]
  exact (isCompact_univ.image hd.continuous_d).bddAbove

theorem le_dMax (hd : IsContinuousDistortion d) (x y : C) : d (x, y) ≤ dMax d :=
  le_ciSup (bddAbove_range_dist hd) (x, y)

theorem dMax_nonneg (hd : IsContinuousDistortion d) [Nonempty C] : 0 ≤ dMax d := by
  obtain ⟨x⟩ := ‹Nonempty C›
  exact (hd.nonneg x x).trans (le_dMax hd x x)

theorem exists_eq_dMax (hd : IsContinuousDistortion d) [Nonempty C] :
    ∃ p : C × C, d p = dMax d := by
  have hne : (Set.univ : Set (C × C)).Nonempty := Set.univ_nonempty
  obtain ⟨p, -, hpmax⟩ := isCompact_univ.exists_isMaxOn hne hd.continuous_d.continuousOn
  have hp : d p = dMax d := by
    refine le_antisymm (le_dMax hd p.1 p.2) ?_
    exact ciSup_le fun q ↦ hpmax (Set.mem_univ q)
  exact ⟨p, hp⟩

/-- **Sharp Repaired Lemma `LemmaUnif` (`compgr6.tex:225-234`)**: on any compact space `C` with
continuous distortion `d`, there exists a continuous, monotone increasing modulus `f₁ : ℝ → ℝ` with
`f₁ 0 = 0` and `0 ≤ f₁` bounding `│d(x, y) - d(z, y)│` and `│d(x, y) - d(x, z)│` in terms of
both `d(z, x)` / `d(x, z)` and `d(y, z)` / `d(z, y)`. -/
theorem lemmaUnif_repaired (hd : IsContinuousDistortion d) :
    ∃ f₁ : ℝ → ℝ, Continuous f₁ ∧ Monotone f₁ ∧ f₁ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ f₁ t) ∧
      ∀ x y z : C,
        |d (x, y) - d (z, y)| ≤ f₁ (d (z, x)) ∧
        |d (x, y) - d (z, y)| ≤ f₁ (d (x, z)) ∧
        |d (x, y) - d (x, z)| ≤ f₁ (d (y, z)) ∧
        |d (x, y) - d (x, z)| ≤ f₁ (d (z, y)) := by
  by_cases hne : IsEmpty C
  · refine ⟨fun _ ↦ 0, continuous_const, monotone_const, rfl, fun _ ↦ le_rfl, fun x ↦ ?_⟩
    exact (hne.false x).elim
  rw [not_isEmpty_iff] at hne
  set M : ℝ := dMax d + 1
  have hMpos : 0 < M := by linarith [dMax_nonneg hd]
  have hMbound : ∀ x y z : C, distOsc d x y z ≤ M := fun x y z ↦ by
    have h1 : |d (x, y) - d (z, y)| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [hd.nonneg x y, hd.nonneg z y, le_dMax hd x y, le_dMax hd z y]
    have h2 : |d (y, x) - d (y, z)| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [hd.nonneg y x, hd.nonneg y z, le_dMax hd y x, le_dMax hd y z]
    exact max_le h1 h2
  have hstep : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ (1 : ℝ) / (n + 1) ∧
      ∀ x y z : C, distSym d x z < δ → distOsc d x y z ≤ M / (2 : ℝ) ^ (n + 1) := by
    intro n
    have hε : 0 < M / (2 : ℝ) ^ (n + 1) := by positivity
    obtain ⟨δ₀, hδ₀, hprop⟩ := exists_delta_distOsc_lt hd hε
    refine ⟨min δ₀ ((1 : ℝ) / (n + 1)), lt_min hδ₀ (by positivity), min_le_right _ _,
      fun x y z hlt ↦ (hprop x y z (lt_of_lt_of_le hlt (min_le_left _ _))).le⟩
  choose δ hδpos hδle hδbound using hstep
  let g : ℕ → ℝ → ℝ := fun n t ↦ (M / (2 : ℝ) ^ n) * min 1 (max t 0 / δ n)
  let f₁ : ℝ → ℝ := fun t ↦ ∑' n : ℕ, g n t
  have hg_nn : ∀ n t, 0 ≤ g n t := fun n t ↦ by
    refine mul_nonneg (by positivity) (le_min zero_le_one (div_nonneg (le_max_right _ _) ?_))
    exact (hδpos n).le
  have hg_le : ∀ n t, ‖g n t‖ ≤ M * ((1 / 2 : ℝ) ^ n) := fun n t ↦ by
    rw [Real.norm_of_nonneg (hg_nn n t)]
    dsimp only [g]
    have hmin : min 1 (max t 0 / δ n) ≤ 1 := min_le_left _ _
    calc (M / (2 : ℝ) ^ n) * min 1 (max t 0 / δ n)
        ≤ (M / (2 : ℝ) ^ n) * 1 := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = M * ((1 / 2 : ℝ) ^ n) := by rw [mul_one, div_eq_mul_inv, one_div, inv_pow]
  have hsum_bound : Summable (fun n : ℕ ↦ M * ((1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left M
  have hg_sum : ∀ t, Summable (fun n ↦ g n t) := fun t ↦
    Summable.of_norm_bounded hsum_bound (fun n ↦ hg_le n t)
  have hf_cont : Continuous f₁ := by
    refine continuous_tsum (fun n ↦ ?_) hsum_bound hg_le
    refine continuous_const.mul (continuous_const.min ?_)
    exact ((continuous_id.max continuous_const).div_const (δ n))
  have hf_mono : Monotone f₁ := by
    intro a b hab
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (hg_sum a) (hg_sum b)
    refine mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) (by positivity)
    exact div_le_div_of_nonneg_right (max_le_max_right 0 hab) (hδpos n).le
  have hf0 : f₁ 0 = 0 := by
    simp [f₁, g]
  have hf_nn : ∀ t, 0 ≤ f₁ t := fun t ↦ tsum_nonneg (fun n ↦ hg_nn n t)
  have hmain : ∀ x y z : C, distOsc d x y z ≤ f₁ (distSym d x z) := by
    intro x y z
    set t : ℝ := distSym d x z
    by_cases ht0 : t ≤ 0
    · have ht_zero : t = 0 := le_antisymm ht0 (le_min (hd.nonneg x z) (hd.nonneg z x))
      have hxz : x = z := by
        rcases min_eq_iff.mp ht_zero with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact (hd.eq_zero_iff x z).mp h1
        · exact ((hd.eq_zero_iff z x).mp h2).symm
      rw [ht_zero, hf0]
      simp [distOsc, hxz]
    · push Not at ht0
      have hex : ∃ n : ℕ, δ n ≤ t := by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht0
        exact ⟨n, (hδle n).trans hn.le⟩
      classical
      let k := Nat.find hex
      have hk : δ k ≤ t := Nat.find_spec hex
      have hterm : g k t = M / (2 : ℝ) ^ k := by
        have h1 : 1 ≤ t / δ k := (one_le_div (hδpos k)).mpr hk
        simp only [g, max_eq_left ht0.le, min_eq_left h1, mul_one]
      have hle_tsum : M / (2 : ℝ) ^ k ≤ f₁ t := by
        rw [← hterm]
        exact (hg_sum t).le_tsum k (fun m _ ↦ hg_nn m t)
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero, div_one] at hle_tsum
        exact (hMbound x y z).trans hle_tsum
      · let m := k - 1
        have hm : m + 1 = k := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)
        have hlt_k : m < k := by omega
        have hm_lt : t < δ m :=
          lt_of_not_ge fun hle ↦ Nat.lt_le_asymm hlt_k (Nat.find_min' hex hle)
        rw [← hm] at hle_tsum
        exact (hδbound m x y z hm_lt).trans hle_tsum
  refine ⟨f₁, hf_cont, hf_mono, hf0, hf_nn, fun x y z ↦ ?_⟩
  have h1 : |d (x, y) - d (z, y)| ≤ distOsc d x y z := le_max_left _ _
  have h2 : |d (x, y) - d (x, z)| ≤ distOsc d y x z := le_max_right _ _
  have hs1 : f₁ (distSym d x z) ≤ f₁ (d (z, x)) := hf_mono (min_le_right _ _)
  have hs2 : f₁ (distSym d x z) ≤ f₁ (d (x, z)) := hf_mono (min_le_left _ _)
  have hs3 : f₁ (distSym d y z) ≤ f₁ (d (y, z)) := hf_mono (min_le_left _ _)
  have hs4 : f₁ (distSym d y z) ≤ f₁ (d (z, y)) := hf_mono (min_le_right _ _)
  exact ⟨h1.trans ((hmain x y z).trans hs1), h1.trans ((hmain x y z).trans hs2),
    h2.trans ((hmain y x z).trans hs3), h2.trans ((hmain y x z).trans hs4)⟩

end LemmaUnifRepair

/-! ### 4. Optimal-transport extension of `d` to `ProbabilityMeasure C` (`compgr6.tex:261-312`) -/

section OptimalTransportDistortion

variable {C : Type*} [TopologicalSpace C] [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
  {d : C × C → ℝ}

/-- The optimal-transport extension of a distortion function `d` to probability measures
`P, Q : ProbabilityMeasure C`: `d(P, Q) = inf E_π[d(X, Y)]` over couplings `π` of `(P, Q)`. -/
noncomputable def distortionOT (d : C × C → ℝ) (P Q : ProbabilityMeasure C) : ℝ :=
  (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (d z)) P.toMeasure Q.toMeasure).toReal

omit [TopologicalSpace C] [CompactSpace C] [BorelSpace C] in
theorem distortionOT_def (d : C × C → ℝ) (P Q : ProbabilityMeasure C) :
    distortionOT d P Q =
      (TauCeti.transportCost (fun z ↦ ENNReal.ofReal (d z)) P.toMeasure Q.toMeasure).toReal := by
  rfl

omit [TopologicalSpace C] [CompactSpace C] [BorelSpace C] in
theorem distortionOT_nonneg (P Q : ProbabilityMeasure C) : 0 ≤ distortionOT d P Q :=
  ENNReal.toReal_nonneg

private lemma integrable_of_isContinuousDistortion (hd : IsContinuousDistortion d)
    (π : Measure (C × C)) [IsFiniteMeasure π] : Integrable d π := by
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  exact hd.continuous_d.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma lintegral_ofReal_d_eq (hd : IsContinuousDistortion d) (π : Measure (C × C))
    [IsFiniteMeasure π] :
    (∫⁻ z, ENNReal.ofReal (d z) ∂π) = ENNReal.ofReal (∫ z, d z ∂π) := by
  have hnn : ∀ᵐ p ∂π, 0 ≤ d p := Eventually.of_forall fun p ↦ hd.nonneg p.1 p.2
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_of_isContinuousDistortion hd π) hnn).symm

theorem transportCost_ne_top_of_isContinuousDistortion (hd : IsContinuousDistortion d)
    (P Q : ProbabilityMeasure C) :
    TauCeti.transportCost (fun z ↦ ENNReal.ofReal (d z)) P.toMeasure Q.toMeasure ≠ ⊤ := by
  have hprod : TauCeti.IsCoupling (P.toMeasure.prod Q.toMeasure) P.toMeasure Q.toMeasure :=
    TauCeti.isCoupling_prod P.toMeasure Q.toMeasure
  have hle := TauCeti.transportCost_le_lintegral hprod (fun z ↦ ENNReal.ofReal (d z))
  have hl : (∫⁻ z, ENNReal.ofReal (d z) ∂(P.toMeasure.prod Q.toMeasure)) ≠ ⊤ := by
    rw [lintegral_ofReal_d_eq hd]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hl hle

theorem distortionOT_le_integral (hd : IsContinuousDistortion d) {P Q : ProbabilityMeasure C}
    {π : Measure (C × C)} [IsProbabilityMeasure π]
    (hπ : TauCeti.IsCoupling π P.toMeasure Q.toMeasure) :
    distortionOT d P Q ≤ ∫ z, d z ∂π := by
  rw [distortionOT_def]
  have hle := TauCeti.transportCost_le_lintegral hπ (fun z ↦ ENNReal.ofReal (d z))
  rw [lintegral_ofReal_d_eq hd] at hle
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hnn : 0 ≤ ∫ z, d z ∂π := integral_nonneg fun z ↦ hd.nonneg z.1 z.2
  rwa [ENNReal.toReal_ofReal hnn] at h1

theorem distortionOT_le_dMax (hd : IsContinuousDistortion d) (P Q : ProbabilityMeasure C) :
    distortionOT d P Q ≤ dMax d := by
  have hprod : TauCeti.IsCoupling (P.toMeasure.prod Q.toMeasure) P.toMeasure Q.toMeasure :=
    TauCeti.isCoupling_prod P.toMeasure Q.toMeasure
  refine (distortionOT_le_integral hd hprod).trans ?_
  calc ∫ z, d z ∂(P.toMeasure.prod Q.toMeasure)
      ≤ ∫ _, dMax d ∂(P.toMeasure.prod Q.toMeasure) :=
        integral_mono (integrable_of_isContinuousDistortion hd _) (integrable_const _)
          fun z ↦ le_dMax hd z.1 z.2
    _ = dMax d := by simp

@[simp]
theorem distortionOT_self (hd : IsContinuousDistortion d) (P : ProbabilityMeasure C) :
    distortionOT d P P = 0 := by
  refine le_antisymm ?_ (distortionOT_nonneg P P)
  have hdiag : TauCeti.IsCoupling P.toMeasure.diagonalCoupling P.toMeasure P.toMeasure :=
    P.toMeasure.isCoupling_diagonalCoupling
  refine (distortionOT_le_integral hd hdiag).trans_eq ?_
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  have hm : Measurable (fun x : C ↦ (x, x)) := by fun_prop
  rw [← P.toMeasure.measurePreserving_diagonal.map_eq,
    integral_map hm.aemeasurable hd.continuous_d.aestronglyMeasurable]
  have h0 : (fun x : C ↦ d (x, x)) = fun _ ↦ 0 := funext fun x ↦ (hd.eq_zero_iff x x).mpr rfl
  simp [h0]

/-- Existence of an optimal coupling achieving `distortionOT d P Q`. -/
theorem exists_optimal_coupling_distortionOT (hd : IsContinuousDistortion d)
    (P Q : ProbabilityMeasure C) :
    ∃ π : TauCeti.Coupling P Q,
      TauCeti.IsOptimalCoupling (fun z ↦ ENNReal.ofReal (d z))
        (π : ProbabilityMeasure (C × C)).toMeasure P.toMeasure Q.toMeasure ∧
      ∫ z, d z ∂(π : ProbabilityMeasure (C × C)).toMeasure = distortionOT d P Q := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : PolishSpace C := polishSpace_of_isContinuousDistortion hd
  have hc : LowerSemicontinuous (fun z : C × C ↦ ENNReal.ofReal (d z)) :=
    (ENNReal.continuous_ofReal.comp hd.continuous_d).lowerSemicontinuous
  obtain ⟨π, hopt⟩ := TauCeti.exists_coupling_isOptimalCoupling P Q hc
  refine ⟨π, hopt, ?_⟩
  have heq := hopt.lintegral_eq
  rw [lintegral_ofReal_d_eq hd] at heq
  have hnn : 0 ≤ ∫ z, d z ∂(π : ProbabilityMeasure (C × C)).toMeasure :=
    integral_nonneg fun z ↦ hd.nonneg z.1 z.2
  rw [distortionOT_def, ← heq, ENNReal.toReal_ofReal hnn]

theorem distortionOT_eq_zero_iff (hd : IsContinuousDistortion d)
    (P Q : ProbabilityMeasure C) :
    distortionOT d P Q = 0 ↔ P = Q := by
  constructor
  · intro h0
    obtain ⟨π, -, hint⟩ := exists_optimal_coupling_distortionOT hd P Q
    rw [h0] at hint
    have hae0 : ∀ᵐ z ∂(π : ProbabilityMeasure (C × C)).toMeasure, d z = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun z : C × C ↦ hd.nonneg z.1 z.2)
        (integrable_of_isContinuousDistortion hd _)).mp hint
    have hae_eq : ∀ᵐ z ∂(π : ProbabilityMeasure (C × C)).toMeasure, z.1 = z.2 := by
      filter_upwards [hae0] with z hz
      exact (hd.eq_zero_iff z.1 z.2).mp hz
    have hfst : (π : ProbabilityMeasure (C × C)).toMeasure.fst = P.toMeasure := π.2.fst_eq
    have hsnd : (π : ProbabilityMeasure (C × C)).toMeasure.snd = Q.toMeasure := π.2.snd_eq
    apply ProbabilityMeasure.toMeasure_injective
    calc P.toMeasure = (π : ProbabilityMeasure (C × C)).toMeasure.map Prod.fst := hfst.symm
      _ = (π : ProbabilityMeasure (C × C)).toMeasure.map Prod.snd := Measure.map_congr hae_eq
      _ = Q.toMeasure := hsnd
  · rintro rfl
    exact distortionOT_self hd P

private lemma distortionOT_swap (hd : IsContinuousDistortion d) (P Q : ProbabilityMeasure C) :
    distortionOT (d ∘ Prod.swap) P Q = distortionOT d Q P := by
  have hd_rev : IsContinuousDistortion (d ∘ Prod.swap) :=
    ⟨hd.continuous_d.comp continuous_swap, fun x y ↦ hd.nonneg y x,
      fun x y ↦ (hd.eq_zero_iff y x).trans eq_comm⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hopt, hint⟩ := exists_optimal_coupling_distortionOT hd Q P
    have hswap : TauCeti.IsCoupling
        ((π : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) P.toMeasure Q.toMeasure :=
      hopt.toIsCoupling.swap
    have : IsProbabilityMeasure ((π : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) :=
      hswap.isProbabilityMeasure
    refine (distortionOT_le_integral hd_rev hswap).trans_eq ?_
    have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
    rw [integral_map measurable_swap.aemeasurable hd_rev.continuous_d.aestronglyMeasurable]
    exact hint
  · obtain ⟨π, hopt, hint⟩ := exists_optimal_coupling_distortionOT hd_rev P Q
    have hswap : TauCeti.IsCoupling
        ((π : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) Q.toMeasure P.toMeasure :=
      hopt.toIsCoupling.swap
    have : IsProbabilityMeasure ((π : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) :=
      hswap.isProbabilityMeasure
    refine (distortionOT_le_integral hd hswap).trans_eq ?_
    have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
    rw [integral_map measurable_swap.aemeasurable hd.continuous_d.aestronglyMeasurable]
    exact hint

private lemma integral_f1_le_f2 {d' : C × C → ℝ}
    (hd' : IsContinuousDistortion d') {f₁ : ℝ → ℝ} (hf1c : Continuous f₁)
    (hf1m : Monotone f₁) (hf10 : f₁ 0 = 0) (hf1nn : ∀ t, 0 ≤ f₁ t)
    {M₁ : ℝ} (hM₁ : M₁ = f₁ (dMax d'))
    (γ : Measure (C × C × C)) [IsProbabilityMeasure γ]
    {ψ : C × C × C → ℝ} (hψc : Continuous ψ)
    (hψnn : ∀ q, 0 ≤ ψ q) (hψle : ∀ q, ψ q ≤ dMax d') :
    ∫ q, f₁ (ψ q) ∂γ ≤ f₁ (Real.sqrt (max 0 (∫ q, ψ q ∂γ))) +
      M₁ * Real.sqrt (max 0 (∫ q, ψ q ∂γ)) := by
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd'
  have hψint : Integrable ψ γ :=
    hψc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfψint : Integrable (fun q ↦ f₁ (ψ q)) γ :=
    (hf1c.comp hψc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set u : ℝ := ∫ q, ψ q ∂γ
  have hu_nn : 0 ≤ u := integral_nonneg hψnn
  rw [max_eq_right hu_nn]
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · have hae : ψ =ᵐ[γ] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hψnn) hψint).mp hu0.symm
    have hae_f : (fun q ↦ f₁ (ψ q)) =ᵐ[γ] (fun _ ↦ 0) := by
      filter_upwards [hae] with q hq
      simp [hq, hf10]
    rw [integral_congr_ae hae_f, integral_zero, ← hu0, Real.sqrt_zero, hf10, mul_zero, add_zero]
  · set δ : ℝ := Real.sqrt u
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hu_pos
    have hM₁_nn : 0 ≤ M₁ := hM₁ ▸ hf1nn _
    have hpt : ∀ q : C × C × C, f₁ (ψ q) ≤ f₁ δ + (M₁ / δ) * ψ q := by
      intro q
      by_cases hq : ψ q ≤ δ
      · exact (hf1m hq).trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg hM₁_nn hδ_pos.le)
          (hψnn q)))
      · push Not at hq
        have h1 : 1 ≤ ψ q / δ := (one_le_div hδ_pos).mpr hq.le
        have hle1 : f₁ (ψ q) ≤ M₁ := hM₁ ▸ hf1m (hψle q)
        have hle2 : M₁ ≤ (M₁ / δ) * ψ q := by
          calc M₁ = M₁ * 1 := (mul_one M₁).symm
            _ ≤ M₁ * (ψ q / δ) := mul_le_mul_of_nonneg_left h1 hM₁_nn
            _ = (M₁ / δ) * ψ q := by ring
        exact (hle1.trans hle2).trans (le_add_of_nonneg_left (hf1nn δ))
    calc ∫ q, f₁ (ψ q) ∂γ
        ≤ ∫ q, (f₁ δ + (M₁ / δ) * ψ q) ∂γ :=
          integral_mono hfψint ((integrable_const _).add (hψint.const_mul _)) hpt
      _ = f₁ δ + (M₁ / δ) * u := by
          rw [integral_add (integrable_const _) (hψint.const_mul _), integral_const,
            smul_eq_mul, integral_const_mul]
          simp [u]
      _ = f₁ δ + M₁ * δ := by
          have hsq : δ * δ = u := Real.mul_self_sqrt hu_nn
          have hne : δ ≠ 0 := hδ_pos.ne'
          calc f₁ δ + (M₁ / δ) * u = f₁ δ + (M₁ / δ) * (δ * δ) := by rw [hsq]
            _ = f₁ δ + M₁ * δ := by field_simp [hne]

private lemma distortionOT_left_sub_le {d₁ d₂ : C × C → ℝ}
    (hd₁ : IsContinuousDistortion d₁) (hd₂ : IsContinuousDistortion d₂)
    (hdMax : dMax d₂ = dMax d₁)
    {f₁ : ℝ → ℝ} (hf1c : Continuous f₁) (hf1m : Monotone f₁) (hf10 : f₁ 0 = 0)
    (hf1nn : ∀ t, 0 ≤ f₁ t)
    (hbound : ∀ x y z : C,
      |d₁ (x, y) - d₁ (z, y)| ≤ f₁ (d₂ (z, x)) ∧ |d₁ (x, y) - d₁ (z, y)| ≤ f₁ (d₂ (x, z)))
    (P Q S : ProbabilityMeasure C) :
    let f₂ : ℝ → ℝ := fun t ↦
      f₁ (Real.sqrt (max 0 t)) + f₁ (dMax d₁) * Real.sqrt (max 0 t)
    distortionOT d₁ P Q - distortionOT d₁ S Q ≤ f₂ (distortionOT d₂ S P) ∧
      distortionOT d₁ P Q - distortionOT d₁ S Q ≤ f₂ (distortionOT d₂ P S) := by
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd₁
  have : StandardBorelSpace C := standardBorelSpace_of_isContinuousDistortion hd₁
  obtain ⟨πSQ, hoptSQ, hintSQ⟩ := exists_optimal_coupling_distortionOT hd₁ S Q
  have hstep : ∀ (π : Measure (C × C)) [IsProbabilityMeasure π],
      TauCeti.IsCoupling π S.toMeasure P.toMeasure →
      ∀ (ψ : C × C × C → ℝ), Continuous ψ → (∀ q, 0 ≤ ψ q) → (∀ q, ψ q ≤ dMax d₂) →
      (∀ q : C × C × C, |d₁ (q.2.1, q.2.2) - d₁ (q.1, q.2.2)| ≤ f₁ (ψ q)) →
      ∀ (u : ℝ), (∀ γ : Measure (C × C × C), [IsProbabilityMeasure γ] →
        γ.map (Prod.map id Prod.fst) = π → γ.map (Prod.map id Prod.snd) =
        (πSQ : ProbabilityMeasure (C × C)).toMeasure → ∫ q, ψ q ∂γ = u) →
      distortionOT d₁ P Q - distortionOT d₁ S Q ≤
        f₁ (Real.sqrt (max 0 u)) + f₁ (dMax d₁) * Real.sqrt (max 0 u) := by
    intro π _ hπ ψ hψc hψnn hψle hψb u hu
    obtain ⟨γ, hγ12, hγ13⟩ := Measure.exists_glue_of_fst_eq π
      (hπ.fst_eq.trans hoptSQ.toIsCoupling.fst_eq.symm)
    have hγprob : IsProbabilityMeasure γ := ⟨by
      have hm : (γ.map (Prod.map id Prod.fst)) Set.univ = 1 := by
        rw [hγ12]; exact measure_univ
      rwa [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
        Set.preimage_univ] at hm⟩
    have hγ23 : TauCeti.IsCoupling γ.snd P.toMeasure Q.toMeasure := by
      constructor
      · have h1 : (Prod.fst : C × C → C) ∘ (Prod.snd : C × C × C → C × C) =
            Prod.snd ∘ Prod.map (id : C → C) (Prod.fst : C × C → C) := rfl
        rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_snd, h1,
          ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst), hγ12]
        exact hπ.snd_eq
      · have h2 : (Prod.snd : C × C → C) ∘ (Prod.snd : C × C × C → C × C) =
            Prod.snd ∘ Prod.map (id : C → C) (Prod.snd : C × C → C) := rfl
        rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd, h2,
          ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_snd), hγ13]
        exact hoptSQ.toIsCoupling.snd_eq
    have hγ23_prob : IsProbabilityMeasure γ.snd := hγ23.isProbabilityMeasure
    have hdPQ : distortionOT d₁ P Q ≤ ∫ q : C × C × C, d₁ (q.2.1, q.2.2) ∂γ := by
      refine (distortionOT_le_integral hd₁ hγ23).trans_eq ?_
      rw [Measure.snd, integral_map measurable_snd.aemeasurable
        hd₁.continuous_d.aestronglyMeasurable]
    have hdSQ : ∫ q : C × C × C, d₁ (q.1, q.2.2) ∂γ = distortionOT d₁ S Q := by
      have hm : (fun q : C × C × C ↦ d₁ (q.1, q.2.2)) =
          fun q ↦ d₁ (Prod.map id Prod.snd q) := rfl
      rw [hm, ← integral_map (measurable_id.prodMap measurable_snd).aemeasurable
        hd₁.continuous_d.aestronglyMeasurable, hγ13]
      exact hintSQ
    have hint1 : Integrable (fun q : C × C × C ↦ d₁ (q.2.1, q.2.2)) γ :=
      (hd₁.continuous_d.comp (continuous_snd.fst.prodMk
        continuous_snd.snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun q : C × C × C ↦ d₁ (q.1, q.2.2)) γ :=
      (hd₁.continuous_d.comp (continuous_fst.prodMk
        continuous_snd.snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintf : Integrable (fun q : C × C × C ↦ f₁ (ψ q)) γ :=
      (hf1c.comp hψc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff_le : ∫ q : C × C × C, d₁ (q.2.1, q.2.2) ∂γ -
        ∫ q : C × C × C, d₁ (q.1, q.2.2) ∂γ ≤ ∫ q : C × C × C, f₁ (ψ q) ∂γ := by
      rw [← integral_sub hint1 hint2]
      refine integral_mono (hint1.sub hint2) hintf fun q ↦ ?_
      exact (le_abs_self _).trans (hψb q)
    have hfint_le := integral_f1_le_f2 hd₂ hf1c hf1m hf10 hf1nn rfl γ hψc hψnn hψle
    rw [hdMax, hu γ hγ12 hγ13] at hfint_le
    linarith [hdPQ, hdSQ, hdiff_le, hfint_le]
  obtain ⟨πSP, hoptSP, hintSP⟩ := exists_optimal_coupling_distortionOT hd₂ S P
  obtain ⟨πPS, hoptPS, hintPS⟩ := exists_optimal_coupling_distortionOT hd₂ P S
  constructor
  · refine hstep (πSP : ProbabilityMeasure (C × C)).toMeasure hoptSP.toIsCoupling
      (fun q ↦ d₂ (q.1, q.2.1))
      (hd₂.continuous_d.comp (continuous_fst.prodMk continuous_snd.fst))
      (fun q ↦ hd₂.nonneg q.1 q.2.1) (fun q ↦ le_dMax hd₂ q.1 q.2.1)
      (fun q ↦ (hbound q.2.1 q.2.2 q.1).1) (distortionOT d₂ S P) fun γ _ hγ12 _ ↦ ?_
    have hm : (fun q : C × C × C ↦ d₂ (q.1, q.2.1)) =
        fun q ↦ d₂ (Prod.map id Prod.fst q) := rfl
    rw [hm, ← integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      hd₂.continuous_d.aestronglyMeasurable, hγ12]
    exact hintSP
  · have hswapC : TauCeti.IsCoupling
        ((πPS : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) S.toMeasure P.toMeasure :=
      hoptPS.toIsCoupling.swap
    have : IsProbabilityMeasure ((πPS : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) :=
      hswapC.isProbabilityMeasure
    refine hstep ((πPS : ProbabilityMeasure (C × C)).toMeasure.map Prod.swap) hswapC
      (fun q ↦ d₂ (q.2.1, q.1))
      (hd₂.continuous_d.comp (continuous_snd.fst.prodMk continuous_fst))
      (fun q ↦ hd₂.nonneg q.2.1 q.1) (fun q ↦ le_dMax hd₂ q.2.1 q.1)
      (fun q ↦ (hbound q.2.1 q.2.2 q.1).2) (distortionOT d₂ P S) fun γ _ hγ12 _ ↦ ?_
    have hm : (fun q : C × C × C ↦ d₂ (q.2.1, q.1)) =
        fun q ↦ (d₂ ∘ Prod.swap) (Prod.map id Prod.fst q) := rfl
    rw [hm, ← integral_map (measurable_id.prodMap measurable_fst).aemeasurable
      (hd₂.continuous_d.comp continuous_swap).aestronglyMeasurable, hγ12,
      integral_map measurable_swap.aemeasurable
        (hd₂.continuous_d.comp continuous_swap).aestronglyMeasurable]
    exact hintPS

/-- **Theorem (`compgr6.tex:273-302`)**: optimal-transport triangle substitute on
`ProbabilityMeasure C`. There exists a continuous monotone increasing function `f₂ : ℝ → ℝ` with
`f₂ 0 = 0` and `0 ≤ f₂` such that for all `P, Q, S : ProbabilityMeasure C`,
`│distortionOT d P Q - distortionOT d S Q│ ≤ f₂ (distortionOT d S P)` (and symmetrically in
order and argument position). -/
theorem exists_distortionOT_triangle_substitute (hd : IsContinuousDistortion d) :
    ∃ f₂ : ℝ → ℝ, Continuous f₂ ∧ Monotone f₂ ∧ f₂ 0 = 0 ∧ (∀ t : ℝ, 0 ≤ f₂ t) ∧
      ∀ P Q S : ProbabilityMeasure C,
        |distortionOT d P Q - distortionOT d S Q| ≤ f₂ (distortionOT d S P) ∧
        |distortionOT d P Q - distortionOT d S Q| ≤ f₂ (distortionOT d P S) ∧
        |distortionOT d Q P - distortionOT d Q S| ≤ f₂ (distortionOT d P S) ∧
        |distortionOT d Q P - distortionOT d Q S| ≤ f₂ (distortionOT d S P) := by
  obtain ⟨f₁, hf1c, hf1m, hf10, hf1nn, hbound⟩ := lemmaUnif_repaired hd
  set M₁ : ℝ := f₁ (dMax d)
  let f₂ : ℝ → ℝ := fun t ↦ f₁ (Real.sqrt (max 0 t)) + M₁ * Real.sqrt (max 0 t)
  have hf2c : Continuous f₂ :=
    (hf1c.comp (Real.continuous_sqrt.comp (continuous_const.max continuous_id))).add
      (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.max continuous_id)))
  have hf2m : Monotone f₂ := fun a b hab ↦ by
    have hsqrt : Real.sqrt (max 0 a) ≤ Real.sqrt (max 0 b) :=
      Real.sqrt_le_sqrt (max_le_max_left 0 hab)
    exact add_le_add (hf1m hsqrt) (mul_le_mul_of_nonneg_left hsqrt (hf1nn _))
  have hf20 : f₂ 0 = 0 := by simp [f₂, hf10]
  have hf2nn : ∀ t, 0 ≤ f₂ t := fun t ↦
    add_nonneg (hf1nn _) (mul_nonneg (hf1nn _) (Real.sqrt_nonneg _))
  have hd_rev : IsContinuousDistortion (d ∘ Prod.swap) :=
    ⟨hd.continuous_d.comp continuous_swap, fun x y ↦ hd.nonneg y x,
      fun x y ↦ (hd.eq_zero_iff y x).trans eq_comm⟩
  have hdMax_rev : dMax (d ∘ Prod.swap) = dMax d := by
    simp only [dMax_def]
    exact Equiv.iSup_congr (Equiv.prodComm C C) fun _ ↦ rfl
  refine ⟨f₂, hf2c, hf2m, hf20, hf2nn, fun P Q S ↦ ?_⟩
  have hL1 := distortionOT_left_sub_le hd hd rfl hf1c hf1m hf10 hf1nn
    (fun x y z ↦ ⟨(hbound x y z).1, (hbound x y z).2.1⟩) P Q S
  have hL2 := distortionOT_left_sub_le hd hd rfl hf1c hf1m hf10 hf1nn
    (fun x y z ↦ ⟨(hbound x y z).1, (hbound x y z).2.1⟩) S Q P
  have hR1 := distortionOT_left_sub_le hd_rev hd hdMax_rev.symm hf1c hf1m hf10 hf1nn
    (fun x y z ↦ ⟨(hbound y x z).2.2.2, (hbound y x z).2.2.1⟩) P Q S
  have hR2 := distortionOT_left_sub_le hd_rev hd hdMax_rev.symm hf1c hf1m hf10 hf1nn
    (fun x y z ↦ ⟨(hbound y x z).2.2.2, (hbound y x z).2.2.1⟩) S Q P
  dsimp only at hL1 hL2 hR1 hR2
  rw [distortionOT_swap hd P Q, distortionOT_swap hd S Q, hdMax_rev] at hR1 hR2
  refine ⟨abs_sub_le_iff.mpr ⟨hL1.1, hL2.2⟩, abs_sub_le_iff.mpr ⟨hL1.2, hL2.1⟩,
    abs_sub_le_iff.mpr ⟨hR1.2, hR2.1⟩, abs_sub_le_iff.mpr ⟨hR1.1, hR2.2⟩⟩

/-- Weak convergence `Ps i → P` in `ProbabilityMeasure C` implies `distortionOT d (Ps i) P → 0`. -/
theorem tendsto_distortionOT_of_tendsto (hd : IsContinuousDistortion d)
    {γ : Type*} {L : Filter γ} {Ps : γ → ProbabilityMeasure C} {P : ProbabilityMeasure C}
    (h : Tendsto Ps L (𝓝 P)) :
    Tendsto (fun i ↦ distortionOT d (Ps i) P) L (𝓝 0) := by
  by_cases hC : IsEmpty C
  · have : IsEmpty (ProbabilityMeasure C) := ⟨fun μ ↦ by
      have h01 : (0 : ℝ≥0∞) = 1 := by
        simpa [Set.univ_eq_empty_iff.mpr hC] using (measure_univ (μ := μ.toMeasure)).symm
      norm_num at h01⟩
    exact (this.false P).elim
  rw [not_isEmpty_iff] at hC
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  have : MetrizableSpace C := metrizableSpace_of_isContinuousDistortion hd
  let _ : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  have hsep : SeparableSpace C := inferInstance
  have hc_unif : ∀ ε > (0 : ℝ≥0∞), ∃ δ > (0 : ℝ≥0∞), ∀ x y : C,
      edist x y < δ → ENNReal.ofReal (d (x, y)) ≤ ε := by
    intro ε hε
    obtain ⟨r, -, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    rw [ENNReal.ofReal_pos] at hr_pos
    have hu : UniformContinuous d := CompactSpace.uniformContinuous_of_continuous hd.continuous_d
    rw [Metric.uniformContinuous_iff] at hu
    obtain ⟨δr, hδr_pos, hδr⟩ := hu r hr_pos
    refine ⟨ENNReal.ofReal δr, ENNReal.ofReal_pos.mpr hδr_pos, fun x y hxy ↦ ?_⟩
    have hxy_lt : dist (x, y) (y, y) < δr := by
      have hdist : dist (x, y) (y, y) = dist x y := by simp [Prod.dist_eq]
      rw [hdist, ← ENNReal.ofReal_lt_ofReal_iff hδr_pos, ← edist_dist]
      exact hxy
    have hd_lt : d (x, y) < r := by
      have := hδr hxy_lt
      rw [Real.dist_eq, (hd.eq_zero_iff y y).mpr rfl, sub_zero, abs_of_nonneg (hd.nonneg x y)]
        at this
      exact this
    exact (ENNReal.ofReal_le_ofReal hd_lt.le).trans hr_lt.le
  have htc : Tendsto (fun i ↦
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (d z)) (Ps i : Measure C) (P : Measure C))
      L (𝓝 0) :=
    TauCeti.tendsto_transportCost_of_tendsto_probabilityMeasure
      (M := ENNReal.ofReal (dMax d)) ENNReal.ofReal_ne_top
      (fun z ↦ ENNReal.ofReal_le_ofReal (le_dMax hd z.1 z.2)) hc_unif h
  have htoReal : Tendsto ENNReal.toReal (𝓝 (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa using (ENNReal.continuousAt_toReal (x := (0 : ℝ≥0∞)) ENNReal.zero_ne_top).tendsto
  simp only [distortionOT_def]
  exact htoReal.comp htc

/-- Joint continuity of `(P, Q) ↦ distortionOT d P Q` on
`ProbabilityMeasure C × ProbabilityMeasure C`. -/
theorem continuous_distortionOT (hd : IsContinuousDistortion d) :
    Continuous (fun p : ProbabilityMeasure C × ProbabilityMeasure C ↦ distortionOT d p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨P, Q⟩
  obtain ⟨f₂, hf2c, -, hf20, hf2nn, htri⟩ := exists_distortionOT_triangle_substitute hd
  have h1 : Tendsto (fun p : ProbabilityMeasure C × ProbabilityMeasure C ↦
      distortionOT d p.1 P) (𝓝 (P, Q)) (𝓝 0) :=
    tendsto_distortionOT_of_tendsto hd continuous_fst.continuousAt.tendsto
  have h2 : Tendsto (fun p : ProbabilityMeasure C × ProbabilityMeasure C ↦
      distortionOT d p.2 Q) (𝓝 (P, Q)) (𝓝 0) :=
    tendsto_distortionOT_of_tendsto hd continuous_snd.continuousAt.tendsto
  have hsum : Tendsto (fun p : ProbabilityMeasure C × ProbabilityMeasure C ↦
      f₂ (distortionOT d p.1 P) + f₂ (distortionOT d p.2 Q)) (𝓝 (P, Q)) (𝓝 0) := by
    have h0 : f₂ 0 + f₂ 0 = 0 := by simp [hf20]
    rw [← h0]
    exact ((hf2c.continuousAt.tendsto.comp h1).add (hf2c.continuousAt.tendsto.comp h2))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun p ↦ norm_nonneg _) (fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hA : |distortionOT d p.1 p.2 - distortionOT d P p.2| ≤ f₂ (distortionOT d p.1 P) :=
    (htri p.1 p.2 P).2.1
  have hB : |distortionOT d P p.2 - distortionOT d P Q| ≤ f₂ (distortionOT d p.2 Q) :=
    (htri p.2 P Q).2.2.1
  calc |distortionOT d p.1 p.2 - distortionOT d P Q|
      ≤ |distortionOT d p.1 p.2 - distortionOT d P p.2| +
          |distortionOT d P p.2 - distortionOT d P Q| := abs_sub_le _ _ _
    _ ≤ f₂ (distortionOT d p.1 P) + f₂ (distortionOT d p.2 Q) := add_le_add hA hB

/-- The optimal-transport extension `(P, Q) ↦ distortionOT d P Q` is itself a continuous
distortion on the compact space `ProbabilityMeasure C`. -/
theorem isContinuousDistortion_distortionOT (hd : IsContinuousDistortion d) :
    IsContinuousDistortion (fun p : ProbabilityMeasure C × ProbabilityMeasure C ↦
      distortionOT d p.1 p.2) where
  continuous_d := continuous_distortionOT hd
  nonneg P Q := distortionOT_nonneg P Q
  eq_zero_iff P Q := distortionOT_eq_zero_iff hd P Q

/-- **Weak-topology ball characterization (`compgr6.tex:304-312`)**: on `ProbabilityMeasure C`,
a set `B` is open in the weak topology if and only if every `Q ∈ B` admits `r > 0` with
`{P | distortionOT d P Q < r} ⊆ B`. -/
theorem isOpen_probabilityMeasure_iff_distortionOT (hd : IsContinuousDistortion d)
    (B : Set (ProbabilityMeasure C)) :
    IsOpen B ↔ ∀ Q ∈ B, ∃ r > 0, {P : ProbabilityMeasure C | distortionOT d P Q < r} ⊆ B := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  exact isOpen_iff_distortionBall (isContinuousDistortion_distortionOT hd) B

/-- The weak topology on `ProbabilityMeasure C` coincides with the topology generated by
`distortionOT` balls. -/
theorem probabilityMeasure_topologicalSpace_eq_generateFrom_distortionBall
    (hd : IsContinuousDistortion d) :
    (inferInstance : TopologicalSpace (ProbabilityMeasure C)) =
      TopologicalSpace.generateFrom
        {U : Set (ProbabilityMeasure C) |
          ∃ (Q : ProbabilityMeasure C) (r : ℝ), 0 < r ∧
            U = {P : ProbabilityMeasure C | distortionOT d P Q < r}} := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  exact topologicalSpace_eq_generateFrom_distortionBall (isContinuousDistortion_distortionOT hd)

/-- **Dobrushin total-variation bound (`compgr6.tex:787-788`)**:
`distortionOT d P Q ≤ (dMax d / 2) * tvDist P.toMeasure Q.toMeasure`. -/
theorem distortionOT_le_dMax_mul_half_tvDist (hd : IsContinuousDistortion d)
    (P Q : ProbabilityMeasure C) :
    distortionOT d P Q ≤ (dMax d / 2) * tvDist P.toMeasure Q.toMeasure := by
  have : T2Space C := t2Space_of_isContinuousDistortion hd
  have : SecondCountableTopology C := secondCountableTopology_of_isContinuousDistortion hd
  let π := ProbabilityTheory.dobrushinCoupling P.toMeasure Q.toMeasure
  have hπ : TauCeti.IsCoupling π P.toMeasure Q.toMeasure :=
    ProbabilityTheory.isCoupling_dobrushinCoupling (by simp)
  have htv : 2 * π.real (Set.diagonal C)ᶜ = tvDist P.toMeasure Q.toMeasure :=
    ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal (by simp)
  have hind : ∫ z : C × C, d z ∂π ≤
      ∫ z : C × C, (Set.diagonal C)ᶜ.indicator (fun _ ↦ dMax d) z ∂π := by
    refine integral_mono (integrable_of_isContinuousDistortion hd π)
      ((integrable_const (dMax d)).indicator measurableSet_diagonal.compl) fun z ↦ ?_
    by_cases hz : z ∈ Set.diagonal C
    · have hz' : z.1 = z.2 := Set.mem_diagonal_iff.mp hz
      simp [hz, (hd.eq_zero_iff z.1 z.2).mpr hz']
    · simp [hz, le_dMax hd z.1 z.2]
  have hint_eq : ∫ z : C × C, (Set.diagonal C)ᶜ.indicator (fun _ ↦ dMax d) z ∂π =
      (dMax d / 2) * tvDist P.toMeasure Q.toMeasure := by
    rw [integral_indicator measurableSet_diagonal.compl, setIntegral_const, smul_eq_mul,
      mul_comm (π.real (Set.diagonal C)ᶜ) (dMax d), ← htv]
    ring
  exact (distortionOT_le_integral hd hπ).trans (hind.trans_eq hint_eq)

end OptimalTransportDistortion

/-! ### 5. Right-invariant group distortion properties (`compgr6.tex:314-323`) -/

section RightInvariantGroupDistortion

theorem dMax_eq_iSup_one {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {d : G × G → ℝ} (hd : IsContinuousDistortion d) (hr : IsRightInvariantDistortion d) :
    dMax d = ⨆ x : G, d (x, 1) := by
  by_cases hG : IsEmpty G
  · exact (hG.false 1).elim
  rw [not_isEmpty_iff] at hG
  rw [dMax_def]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun p ↦ ?_
    rw [eq_mul_inv_one_of_isRightInvariant hr p.1 p.2]
    refine le_ciSup (f := fun x : G ↦ d (x, 1)) ?_ (p.1 * p.2⁻¹)
    exact (bddAbove_range_dist hd).mono
      (Set.range_comp_subset_range (fun x : G ↦ (x, (1 : G))) d)
  · refine ciSup_le fun x ↦ le_ciSup (f := fun p : G × G ↦ d p) (bddAbove_range_dist hd) (x, 1)

end RightInvariantGroupDistortion

end Papers.arxiv_0901_0015
