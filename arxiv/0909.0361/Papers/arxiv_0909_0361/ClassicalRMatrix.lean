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

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import PaperLib.Algebra.Lie.YangBaxter
public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.Poisson.Basic.Product

import TauCeti.Algebra.Lie.GeneralLinear.Basic

/-!
# Poisson-Hopf Algebras, Classical R-Matrices, and Standard $R_0$ on $\mathfrak{sl}_n$

Formalization of the general Poisson-Lie / classical $R$-matrix framework, the trace bilinear
form, triangular decomposition, and standard $R$-matrix $R_0 = \pi_+ - \pi_-$ on
$\mathfrak{sl}_n(K)$ from Section 3 of Gekhtman, Shapiro, Stolin, and Vainshtein, *Poisson
structures compatible with the cluster algebra structure in Grassmannians* (`arXiv:0909.0361v1`),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».IsPoissonHopfAlgebra`: algebraic Poisson-Hopf algebra predicate on a
  commutative Hopf algebra.
- `Papers.«arxiv-0909.0361».IsScaledClassicalRMatrix`,
  `Papers.«arxiv-0909.0361».IsClassicalRMatrix`: scaled and unit-parameter classical $R$-matrices
  with respect to a bilinear form on a Lie algebra, plus `isMYBE_of_triangular`.
- `Papers.«arxiv-0909.0361».slTraceForm`: trace bilinear form $(\xi, \eta) = \mathrm{Tr}(\xi\eta)$
  on $\mathfrak{sl}_n(K)$, with symmetry, Lie-invariance, and characteristic-zero nondegeneracy.
- `Papers.«arxiv-0909.0361».strictUpperPart`, `Papers.«arxiv-0909.0361».strictLowerPart`,
  `Papers.«arxiv-0909.0361».intSign`, `Papers.«arxiv-0909.0361».stdRMatrix`: triangular
  projections $\pi_\pm$, integer sign function, and $R_0 = \pi_+ - \pi_-$.

## Source correspondence

- `poisongrass2.tex`:
  - Section 3, Eqs. (3.1) and (3.5) (lines 453–518):
    `Papers.«arxiv-0909.0361».IsPoissonHopfAlgebra`,
    `Papers.«arxiv-0909.0361».IsScaledClassicalRMatrix`,
    `Papers.«arxiv-0909.0361».IsClassicalRMatrix`, `Papers.«arxiv-0909.0361».slTraceForm`,
    `Papers.«arxiv-0909.0361».strictUpperPart`, `Papers.«arxiv-0909.0361».strictLowerPart`,
    `Papers.«arxiv-0909.0361».intSign`, `Papers.«arxiv-0909.0361».stdRMatrix`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped TensorProduct Matrix
open LieAlgebra.SpecialLinear

/-! ### 1. Poisson-Hopf Algebras -/

section PoissonHopf

variable {K H : Type*} [CommRing K] [CommRing H] [HopfAlgebra K H]

/-- A commutative Hopf algebra `H` over `K` equipped with `B : H →ₗ[K] H →ₗ[K] H` is a
*Poisson-Hopf algebra* (the coordinate-ring dual of an affine Poisson-Lie group) if `B` is an
algebraic Poisson bracket and the comultiplication `Bialgebra.comulAlgHom K H : H →ₐ[K] H ⊗[K] H`
is a Poisson algebra homomorphism into `LinearMap.tensorPoisson B B`. -/
def IsPoissonHopfAlgebra (B : H →ₗ[K] H →ₗ[K] H) : Prop :=
  B.IsPoissonBracket ∧
    LinearMap.IsPoissonAlgHom B (LinearMap.tensorPoisson B B) (Bialgebra.comulAlgHom K H)

/-- Unapplied definitional equality for `IsPoissonHopfAlgebra`. -/
theorem isPoissonHopfAlgebra_def :
    IsPoissonHopfAlgebra (K := K) (H := H) =
      fun B ↦ B.IsPoissonBracket ∧
        LinearMap.IsPoissonAlgHom B (LinearMap.tensorPoisson B B) (Bialgebra.comulAlgHom K H) := by
  rfl

/-- Characterization of `IsPoissonHopfAlgebra`. -/
@[simp, grind =]
theorem isPoissonHopfAlgebra_iff (B : H →ₗ[K] H →ₗ[K] H) :
    IsPoissonHopfAlgebra B ↔
      B.IsPoissonBracket ∧
        LinearMap.IsPoissonAlgHom B (LinearMap.tensorPoisson B B) (Bialgebra.comulAlgHom K H) := by
  rfl

/-- Underlying `IsPoissonBracket` of a Poisson-Hopf algebra bracket. -/
theorem IsPoissonHopfAlgebra.isPoissonBracket {B : H →ₗ[K] H →ₗ[K] H}
    (hB : IsPoissonHopfAlgebra B) : B.IsPoissonBracket :=
  hB.1

/-- Comultiplication is a Poisson algebra morphism for any Poisson-Hopf algebra bracket. -/
theorem IsPoissonHopfAlgebra.isPoissonAlgHom_comul {B : H →ₗ[K] H →ₗ[K] H}
    (hB : IsPoissonHopfAlgebra B) :
    LinearMap.IsPoissonAlgHom B (LinearMap.tensorPoisson B B) (Bialgebra.comulAlgHom K H) :=
  hB.2

/-- The zero bilinear map makes any commutative Hopf algebra a Poisson-Hopf algebra. -/
theorem isPoissonHopfAlgebra_zero : IsPoissonHopfAlgebra (0 : H →ₗ[K] H →ₗ[K] H) := by
  refine ⟨LinearMap.isPoissonBracket_zero (R := K) (P := H),
    (LinearMap.isPoissonAlgHom_iff _ _ _).mpr fun f g ↦ ?_⟩
  simp only [LinearMap.zero_apply, map_zero]
  have h0 : LinearMap.tensorPoisson (R := K) (P₁ := H) (P₂ := H) 0 0 = 0 :=
    (LinearMap.eq_tensorPoisson_of_tmul (R := K) (P₁ := H) (P₂ := H) 0 0 0
      fun _ _ _ _ ↦ by simp).symm
  rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]

end PoissonHopf

/-! ### 2. Classical $R$-Matrices and Triangular MYBE Criterion -/

section ClassicalRMatrix

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- An endomorphism `R : Module.End K L` is a *scaled classical $R$-matrix* with parameter `t : K`
with respect to `form : LinearMap.BilinForm K L` if `R` is skew-symmetric with respect to `form`
and solves the operator modified classical Yang-Baxter equation with parameter `t`. -/
def IsScaledClassicalRMatrix (form : LinearMap.BilinForm K L) (t : K) (R : Module.End K L) : Prop :=
  (∀ ξ η : L, form (R ξ) η = -form ξ (R η)) ∧ LinearMap.IsMYBE (LieAlgebra.lieBracket K L) t R

/-- Unapplied definitional equality for `IsScaledClassicalRMatrix`. -/
theorem isScaledClassicalRMatrix_def :
    IsScaledClassicalRMatrix (K := K) (L := L) =
      fun form t R ↦ (∀ ξ η : L, form (R ξ) η = -form ξ (R η)) ∧
        LinearMap.IsMYBE (LieAlgebra.lieBracket K L) t R := by
  rfl

/-- Characterization of `IsScaledClassicalRMatrix`. -/
@[simp, grind =]
theorem isScaledClassicalRMatrix_iff (form : LinearMap.BilinForm K L) (t : K)
    (R : Module.End K L) :
    IsScaledClassicalRMatrix form t R ↔
      (∀ ξ η : L, form (R ξ) η = -form ξ (R η)) ∧
        LinearMap.IsMYBE (LieAlgebra.lieBracket K L) t R := by
  rfl

/-- Skew-symmetry of a scaled classical $R$-matrix with respect to `form`. -/
theorem IsScaledClassicalRMatrix.skew {form : LinearMap.BilinForm K L} {t : K}
    {R : Module.End K L} (hR : IsScaledClassicalRMatrix form t R) (ξ η : L) :
    form (R ξ) η = -form ξ (R η) :=
  hR.1 ξ η

/-- Operator modified Yang-Baxter property of a scaled classical $R$-matrix. -/
theorem IsScaledClassicalRMatrix.isMYBE {form : LinearMap.BilinForm K L} {t : K}
    {R : Module.End K L} (hR : IsScaledClassicalRMatrix form t R) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket K L) t R :=
  hR.2

/-- Bracket identity `⁅R ξ, R η⁆ - R (⁅R ξ, η⁆ + ⁅ξ, R η⁆) = -(t • ⁅ξ, η⁆)` for a scaled classical
$R$-matrix. -/
theorem IsScaledClassicalRMatrix.mcybe_eq {form : LinearMap.BilinForm K L} {t : K}
    {R : Module.End K L} (hR : IsScaledClassicalRMatrix form t R) (ξ η : L) :
    ⁅R ξ, R η⁆ - R (⁅R ξ, η⁆ + ⁅ξ, R η⁆) = -(t • ⁅ξ, η⁆) := by
  have h := (LinearMap.isMYBE_iff (LieAlgebra.lieBracket K L) t R).mp hR.2 ξ η
  simp only [LieAlgebra.lieBracket_apply] at h
  rw [map_add]
  calc
    ⁅R ξ, R η⁆ - (R ⁅R ξ, η⁆ + R ⁅ξ, R η⁆) = -(R ⁅R ξ, η⁆ + R ⁅ξ, R η⁆ - ⁅R ξ, R η⁆) := by abel
    _ = -(t • ⁅ξ, η⁆) := by rw [h]

/-- Scalar multiple `c • R` of a scaled classical $R$-matrix with parameter `t` is a scaled
classical $R$-matrix with parameter `c ^ 2 * t`. -/
theorem IsScaledClassicalRMatrix.smul {form : LinearMap.BilinForm K L} {t : K}
    {R : Module.End K L} (hR : IsScaledClassicalRMatrix form t R) (c : K) :
    IsScaledClassicalRMatrix form (c ^ 2 * t) (c • R) := by
  refine ⟨fun ξ η ↦ by simp [hR.1 ξ η], ?_⟩
  rw [LinearMap.isMYBE_iff]
  intro ξ η
  have h := (LinearMap.isMYBE_iff (LieAlgebra.lieBracket K L) t R).mp hR.2 ξ η
  simp only [LieAlgebra.lieBracket_apply] at h ⊢
  simp only [LinearMap.smul_apply, smul_lie, lie_smul, map_smul]
  rw [← mul_smul, ← mul_smul, ← mul_smul, ← smul_add, ← smul_sub, h, ← mul_smul, sq]

/-- An endomorphism `R : Module.End K L` is a *classical $R$-matrix* with respect to
`form : LinearMap.BilinForm K L` if `R` is skew-symmetric with respect to `form` and satisfies the
modified classical Yang-Baxter equation
`⁅R ξ, R η⁆ - R (⁅R ξ, η⁆ + ⁅ξ, R η⁆) = -⁅ξ, η⁆` (`t = 1`). -/
def IsClassicalRMatrix (form : LinearMap.BilinForm K L) (R : Module.End K L) : Prop :=
  (∀ ξ η : L, form (R ξ) η = -form ξ (R η)) ∧ LinearMap.IsMYBE (LieAlgebra.lieBracket K L) 1 R

/-- Unapplied definitional equality for `IsClassicalRMatrix`. -/
theorem isClassicalRMatrix_def :
    IsClassicalRMatrix (K := K) (L := L) =
      fun form R ↦ (∀ ξ η : L, form (R ξ) η = -form ξ (R η)) ∧
        LinearMap.IsMYBE (LieAlgebra.lieBracket K L) 1 R := by
  rfl

/-- Characterization of `IsClassicalRMatrix`. -/
@[simp, grind =]
theorem isClassicalRMatrix_iff (form : LinearMap.BilinForm K L) (R : Module.End K L) :
    IsClassicalRMatrix form R ↔
      (∀ ξ η : L, form (R ξ) η = -form ξ (R η)) ∧
        LinearMap.IsMYBE (LieAlgebra.lieBracket K L) 1 R := by
  rfl

/-- `IsClassicalRMatrix` coincides with `IsScaledClassicalRMatrix` at parameter `t = 1`. -/
theorem isClassicalRMatrix_iff_isScaledClassicalRMatrix_one (form : LinearMap.BilinForm K L)
    (R : Module.End K L) :
    IsClassicalRMatrix form R ↔ IsScaledClassicalRMatrix form 1 R := by
  rfl

/-- Every classical $R$-matrix is a scaled classical $R$-matrix with parameter `1`. -/
theorem IsClassicalRMatrix.isScaledClassicalRMatrix {form : LinearMap.BilinForm K L}
    {R : Module.End K L} (hR : IsClassicalRMatrix form R) :
    IsScaledClassicalRMatrix form 1 R :=
  hR

/-- Skew-symmetry of a classical $R$-matrix with respect to `form`. -/
theorem IsClassicalRMatrix.skew {form : LinearMap.BilinForm K L} {R : Module.End K L}
    (hR : IsClassicalRMatrix form R) (ξ η : L) :
    form (R ξ) η = -form ξ (R η) :=
  hR.1 ξ η

/-- Operator modified Yang-Baxter property (`t = 1`) of a classical $R$-matrix. -/
theorem IsClassicalRMatrix.isMYBE {form : LinearMap.BilinForm K L} {R : Module.End K L}
    (hR : IsClassicalRMatrix form R) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket K L) 1 R :=
  hR.2

/-- Modified classical Yang-Baxter equation `⁅R ξ, R η⁆ - R (⁅R ξ, η⁆ + ⁅ξ, R η⁆) = -⁅ξ, η⁆` for
a classical $R$-matrix. -/
theorem IsClassicalRMatrix.mcybe_eq {form : LinearMap.BilinForm K L} {R : Module.End K L}
    (hR : IsClassicalRMatrix form R) (ξ η : L) :
    ⁅R ξ, R η⁆ - R (⁅R ξ, η⁆ + ⁅ξ, R η⁆) = -⁅ξ, η⁆ := by
  simpa using hR.isScaledClassicalRMatrix.mcybe_eq ξ η

/-- Triangular decomposition criterion for the operator modified classical Yang-Baxter equation:
if `L = L_neg + L_zero + L_pos` with `L_zero` abelian normalizing `L_neg` and `L_pos`, `L_neg` and
`L_pos` closed under the Lie bracket, `R = -c • id` on `L_neg`, `R(L_zero) ⊆ L_zero`, and
`R = c • id` on `L_pos`, then `R` satisfies `IsMYBE` with parameter `c ^ 2`. -/
theorem isMYBE_of_triangular {L_neg L_zero L_pos : Submodule K L} (c : K)
    (R : Module.End K L)
    (hdecomp : ∀ x : L, ∃ xn ∈ L_neg, ∃ xz ∈ L_zero, ∃ xp ∈ L_pos, xn + xz + xp = x)
    (hneg_lie : ∀ u ∈ L_neg, ∀ v ∈ L_neg, ⁅u, v⁆ ∈ L_neg)
    (hpos_lie : ∀ u ∈ L_pos, ∀ v ∈ L_pos, ⁅u, v⁆ ∈ L_pos)
    (hzero_lie : ∀ u ∈ L_zero, ∀ v ∈ L_zero, ⁅u, v⁆ = 0)
    (hzero_neg : ∀ u ∈ L_zero, ∀ v ∈ L_neg, ⁅u, v⁆ ∈ L_neg)
    (hzero_pos : ∀ u ∈ L_zero, ∀ v ∈ L_pos, ⁅u, v⁆ ∈ L_pos)
    (hR_neg : ∀ u ∈ L_neg, R u = -(c • u))
    (hR_zero : ∀ u ∈ L_zero, R u ∈ L_zero)
    (hR_pos : ∀ u ∈ L_pos, R u = c • u) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket K L) (c ^ 2) R := by
  let B : L →ₗ[K] L →ₗ[K] L :=
    LinearMap.yangBaxterOp (LieAlgebra.lieBracket K L) R - c ^ 2 • LieAlgebra.lieBracket K L
  have hB_apply : ∀ u v : L, B u v = R ⁅R u, v⁆ + R ⁅u, R v⁆ - ⁅R u, R v⁆ - c ^ 2 • ⁅u, v⁆ :=
    fun _ _ ↦ rfl
  have hswap : ∀ u v : L, B u v = -B v u := fun u v ↦ by
    rw [hB_apply, hB_apply, ← lie_skew (R v) u, ← lie_skew v (R u), ← lie_skew (R v) (R u),
      ← lie_skew v u, map_neg, map_neg, smul_neg]
    abel
  have hpp : ∀ u ∈ L_pos, ∀ v ∈ L_pos, B u v = 0 := fun u hu v hv ↦ by
    simp only [hB_apply, hR_pos u hu, hR_pos v hv, smul_lie, lie_smul, map_smul,
      hR_pos _ (hpos_lie u hu v hv), ← mul_smul, sq]
    abel
  have hnn : ∀ u ∈ L_neg, ∀ v ∈ L_neg, B u v = 0 := fun u hu v hv ↦ by
    simp only [hB_apply, hR_neg u hu, hR_neg v hv, neg_lie, lie_neg, smul_lie, lie_smul, map_neg,
      map_smul, neg_neg, hR_neg _ (hneg_lie u hu v hv), smul_neg, ← mul_smul, sq]
    abel
  have hzz : ∀ u ∈ L_zero, ∀ v ∈ L_zero, B u v = 0 := fun u hu v hv ↦ by
    rw [hB_apply, hzero_lie (R u) (hR_zero u hu) v hv, hzero_lie u hu (R v) (hR_zero v hv),
      hzero_lie (R u) (hR_zero u hu) (R v) (hR_zero v hv), hzero_lie u hu v hv, map_zero,
      smul_zero, add_zero, sub_self, sub_self]
  have hpn : ∀ u ∈ L_pos, ∀ v ∈ L_neg, B u v = 0 := fun u hu v hv ↦ by
    simp only [hB_apply, hR_pos u hu, hR_neg v hv, smul_lie, lie_neg, lie_smul, map_neg, map_smul,
      ← mul_smul, sq]
    abel
  have hzp : ∀ u ∈ L_zero, ∀ v ∈ L_pos, B u v = 0 := fun u hu v hv ↦ by
    simp only [hB_apply, hR_pos v hv, lie_smul, map_smul,
      hR_pos _ (hzero_pos (R u) (hR_zero u hu) v hv), hR_pos _ (hzero_pos u hu v hv),
      ← mul_smul, sq]
    abel
  have hzn : ∀ u ∈ L_zero, ∀ v ∈ L_neg, B u v = 0 := fun u hu v hv ↦ by
    simp only [hB_apply, hR_neg v hv, lie_neg, lie_smul, map_neg, map_smul,
      hR_neg _ (hzero_neg (R u) (hR_zero u hu) v hv), hR_neg _ (hzero_neg u hu v hv), smul_neg,
      ← mul_smul, sq]
    abel
  have hright_neg : ∀ u ∈ L_neg, ∀ y : L, B u y = 0 := fun u hu y ↦ by
    obtain ⟨yn, hyn, yz, hyz, yp, hyp, rfl⟩ := hdecomp y
    rw [map_add, map_add, hnn u hu yn hyn, hswap u yz, hzn yz hyz u hu, hswap u yp,
      hpn yp hyp u hu, neg_zero, add_zero, add_zero]
  have hright_zero : ∀ u ∈ L_zero, ∀ y : L, B u y = 0 := fun u hu y ↦ by
    obtain ⟨yn, hyn, yz, hyz, yp, hyp, rfl⟩ := hdecomp y
    rw [map_add, map_add, hzn u hu yn hyn, hzz u hu yz hyz, hzp u hu yp hyp, add_zero, add_zero]
  have hright_pos : ∀ u ∈ L_pos, ∀ y : L, B u y = 0 := fun u hu y ↦ by
    obtain ⟨yn, hyn, yz, hyz, yp, hyp, rfl⟩ := hdecomp y
    rw [map_add, map_add, hpn u hu yn hyn, hswap u yz, hzp yz hyz u hu, hpp u hu yp hyp,
      neg_zero, add_zero, add_zero]
  rw [LinearMap.isMYBE_iff]
  intro x y
  obtain ⟨xn, hxn, xz, hxz, xp, hxp, rfl⟩ := hdecomp x
  have hxy : B (xn + xz + xp) y = 0 := by
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hright_neg xn hxn y,
      hright_zero xz hxz y, hright_pos xp hxp y, add_zero, add_zero]
  exact sub_eq_zero.mp hxy

end ClassicalRMatrix

/-! ### 3. Trace Form, Triangular Decomposition, and Standard $R_0$ on $\mathfrak{sl}_n(K)$ -/

section TraceForm

/-- The trace bilinear form $(\xi, \eta) = \mathrm{Tr}(\xi \eta)$ on `sl (Fin n) K`. -/
def slTraceForm (K : Type*) [CommRing K] (n : ℕ) : LinearMap.BilinForm K (sl (Fin n) K) :=
  LinearMap.mk₂ K (fun ξ η ↦ Matrix.trace (ξ.val * η.val))
    (fun x y z ↦ by change ((x.val + y.val) * z.val).trace = _; rw [add_mul, Matrix.trace_add])
    (fun c x y ↦ by
      change ((c • x.val) * y.val).trace = _; rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul])
    (fun x y z ↦ by change (x.val * (y.val + z.val)).trace = _; rw [mul_add, Matrix.trace_add])
    (fun c x y ↦ by
      change (x.val * (c • y.val)).trace = _; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul])

/-- Definitional formula for `slTraceForm`. -/
theorem slTraceForm_def (K : Type*) [CommRing K] (n : ℕ) (ξ η : sl (Fin n) K) :
    slTraceForm K n ξ η = Matrix.trace (ξ.val * η.val) := by
  rfl

/-- Evaluation of `slTraceForm` as a matrix trace. -/
@[simp, grind =]
theorem slTraceForm_apply (K : Type*) [CommRing K] (n : ℕ) (ξ η : sl (Fin n) K) :
    slTraceForm K n ξ η = Matrix.trace (ξ.val * η.val) := by
  rfl

/-- The trace bilinear form on `sl (Fin n) K` is symmetric. -/
theorem isSymm_slTraceForm (K : Type*) [CommRing K] (n : ℕ) :
    (slTraceForm K n).IsSymm :=
  ⟨fun ξ η ↦ Matrix.trace_mul_comm ξ.val η.val⟩

/-- The trace bilinear form on `sl (Fin n) K` is Lie-invariant. -/
theorem lieInvariant_slTraceForm (K : Type*) [CommRing K] (n : ℕ) :
    (slTraceForm K n).lieInvariant (sl (Fin n) K) := by
  intro x y z
  simp only [slTraceForm_apply, sl_bracket, sub_mul, mul_sub, Matrix.trace_sub]
  rw [← mul_assoc y.val x.val z.val, ← mul_assoc y.val z.val x.val,
    Matrix.trace_mul_cycle y.val z.val x.val]
  abel

/-- Over a field of characteristic zero, `slTraceForm K n` is nondegenerate for every `n : ℕ`. -/
theorem nondegenerate_slTraceForm (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (slTraceForm K n).Nondegenerate := by
  have hsingle_trace : ∀ (M : Matrix (Fin n) (Fin n) K) (a b : Fin n),
      Matrix.trace (M * Matrix.single a b (1 : K)) = M b a := fun M a b ↦ by
    rw [Matrix.trace, Finset.sum_eq_single b]
    · simp [Matrix.mul_apply, Matrix.single_apply]
    · intro k _ hkb
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hkb]
    · simp
  have hleft : ∀ ξ : sl (Fin n) K, (∀ η : sl (Fin n) K, slTraceForm K n ξ η = 0) → ξ = 0 := by
    intro ξ hξ
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    by_cases hij : i = j
    · subst hij
      have hdiag : ∀ k : Fin n, ξ.val i i = ξ.val k k := fun k ↦ by
        have hk := hξ (singleSubSingle i k 1)
        rw [slTraceForm_apply, val_singleSubSingle, mul_sub, Matrix.trace_sub,
          hsingle_trace ξ.val i i, hsingle_trace ξ.val k k] at hk
        exact sub_eq_zero.mp hk
      have htr : ∑ k : Fin n, ξ.val k k = 0 := mem_sl_iff.mp ξ.2
      have hsum : (n : K) * ξ.val i i = 0 := by
        calc
          (n : K) * ξ.val i i = ∑ _k : Fin n, ξ.val i i := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ k : Fin n, ξ.val k k := Finset.sum_congr rfl fun k _ ↦ hdiag k
          _ = 0 := htr
      have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.2))
      exact (mul_eq_zero.mp hsum).resolve_left hn0
    · have hoff := hξ (single j i (Ne.symm hij) 1)
      rwa [slTraceForm_apply, val_single, hsingle_trace] at hoff
  refine ⟨hleft, fun η hη ↦ hleft η fun ξ ↦ ?_⟩
  rw [(isSymm_slTraceForm K n).eq]
  exact hη ξ

end TraceForm

section TriangularAndStdRMatrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Projection $\pi_+$ onto strictly upper triangular matrices in `sl (Fin n) K`. -/
def strictUpperPart : Module.End K (sl (Fin n) K) where
  toFun ξ := ⟨Matrix.of fun i j ↦ if i < j then ξ.val i j else 0, by
    rw [mem_sl_iff, Matrix.trace]
    exact Finset.sum_eq_zero fun i _ ↦ by simp⟩
  map_add' ξ η := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if i < j then (ξ.val + η.val) i j else 0) =
      (if i < j then ξ.val i j else 0) + (if i < j then η.val i j else 0)
    split_ifs <;> simp
  map_smul' c ξ := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if i < j then (c • ξ.val) i j else 0) = c * (if i < j then ξ.val i j else 0)
    split_ifs <;> simp

/-- Underlying matrix of `strictUpperPart`. -/
theorem strictUpperPart_def (ξ : sl (Fin n) K) :
    (strictUpperPart ξ).val = Matrix.of fun i j ↦ if i < j then ξ.val i j else 0 := by
  rfl

/-- Matrix entries of `strictUpperPart`. -/
@[simp, grind =]
theorem strictUpperPart_val_apply (ξ : sl (Fin n) K) (i j : Fin n) :
    (strictUpperPart ξ).val i j = if i < j then ξ.val i j else 0 := by
  rfl

/-- Projection $\pi_-$ onto strictly lower triangular matrices in `sl (Fin n) K`. -/
def strictLowerPart : Module.End K (sl (Fin n) K) where
  toFun ξ := ⟨Matrix.of fun i j ↦ if j < i then ξ.val i j else 0, by
    rw [mem_sl_iff, Matrix.trace]
    exact Finset.sum_eq_zero fun i _ ↦ by simp⟩
  map_add' ξ η := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if j < i then (ξ.val + η.val) i j else 0) =
      (if j < i then ξ.val i j else 0) + (if j < i then η.val i j else 0)
    split_ifs <;> simp
  map_smul' c ξ := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (if j < i then (c • ξ.val) i j else 0) = c * (if j < i then ξ.val i j else 0)
    split_ifs <;> simp

/-- Underlying matrix of `strictLowerPart`. -/
theorem strictLowerPart_def (ξ : sl (Fin n) K) :
    (strictLowerPart ξ).val = Matrix.of fun i j ↦ if j < i then ξ.val i j else 0 := by
  rfl

/-- Matrix entries of `strictLowerPart`. -/
@[simp, grind =]
theorem strictLowerPart_val_apply (ξ : sl (Fin n) K) (i j : Fin n) :
    (strictLowerPart ξ).val i j = if j < i then ξ.val i j else 0 := by
  rfl

/-- Triangular decomposition $\xi = \pi_-(\xi) + \pi_0(\xi) + \pi_+(\xi)$ on `sl (Fin n) K`. -/
theorem strictLowerPart_add_diagPart_add_strictUpperPart (ξ : sl (Fin n) K) :
    strictLowerPart ξ + diagPart ξ + strictUpperPart ξ = ξ := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change (strictLowerPart ξ).val i j + (diagPart ξ).val i j + (strictUpperPart ξ).val i j =
    ξ.val i j
  rw [strictLowerPart_val_apply, diagPart_val, Matrix.diagonal_apply, Matrix.diag_apply,
    strictUpperPart_val_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij, ne_of_lt hij]
  · simp
  · simp [hji, not_lt_of_gt hji, ne_of_gt hji]

/-- Integer sign function valued in any ring `L`, sending positive integers to `1`, negative
integers to `-1`, and `0` to `0`. -/
def intSign {L : Type*} [Ring L] (m : ℤ) : L :=
  if 0 < m then 1 else if m < 0 then -1 else 0

/-- Definitional formula for `intSign`. -/
theorem intSign_def {L : Type*} [Ring L] (m : ℤ) :
    (intSign m : L) = if 0 < m then 1 else if m < 0 then -1 else 0 := by
  rfl

/-- `intSign` vanishes at `0`. -/
@[simp, grind =]
theorem intSign_zero {L : Type*} [Ring L] : (intSign 0 : L) = 0 := by
  simp [intSign]

/-- `intSign` evaluates to `1` on positive integers. -/
@[simp]
theorem intSign_of_pos {L : Type*} [Ring L] {m : ℤ} (hm : 0 < m) :
    (intSign m : L) = 1 := by
  simp [intSign, hm]

/-- `intSign` evaluates to `-1` on negative integers. -/
@[simp]
theorem intSign_of_neg {L : Type*} [Ring L] {m : ℤ} (hm : m < 0) :
    (intSign m : L) = -1 := by
  simp [intSign, not_lt_of_gt hm, hm]

/-- `intSign` is odd: `intSign (-m) = -intSign m`. -/
@[simp, grind =]
theorem intSign_neg {L : Type*} [Ring L] (m : ℤ) :
    (intSign (-m) : L) = -(intSign m : L) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [intSign_of_pos (neg_pos.mpr hm), intSign_of_neg hm, neg_neg]
  · simp
  · rw [intSign_of_neg (neg_neg_of_pos hm), intSign_of_pos hm]

end TriangularAndStdRMatrix

/-- The standard classical $R$-matrix $R_0 = \pi_+ - \pi_-$ on `sl (Fin n) K`. -/
def stdRMatrix (K : Type*) [CommRing K] (n : ℕ) : Module.End K (sl (Fin n) K) :=
  strictUpperPart - strictLowerPart

/-- Definitional formula `stdRMatrix K n = strictUpperPart - strictLowerPart`. -/
theorem stdRMatrix_def (K : Type*) [CommRing K] (n : ℕ) :
    stdRMatrix K n = strictUpperPart - strictLowerPart := by
  rfl

/-- Entrywise formula $(R_0(\xi))_{ij} = \mathrm{sign}(j - i) \xi_{ij}$ for `stdRMatrix`. -/
@[simp, grind =]
theorem stdRMatrix_val_apply {K : Type*} [CommRing K] {n : ℕ} (ξ : sl (Fin n) K) (i j : Fin n) :
    (stdRMatrix K n ξ).val i j = intSign ((j : ℤ) - (i : ℤ)) * ξ.val i j := by
  change (strictUpperPart ξ).val i j - (strictLowerPart ξ).val i j = _
  rw [strictUpperPart_val_apply, strictLowerPart_val_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hpos : (0 : ℤ) < (j : ℤ) - (i : ℤ) :=
      sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hij))
    rw [intSign_of_pos hpos, one_mul]
    simp [hij, not_lt_of_gt hij]
  · simp
  · have hneg : (j : ℤ) - (i : ℤ) < 0 :=
      sub_neg.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp hji))
    rw [intSign_of_neg hneg, neg_one_mul]
    simp [hji, not_lt_of_gt hji]

end Papers.arxiv_0909_0361
