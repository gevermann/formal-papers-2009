module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Algebra.DualBasis
public import PaperLib.Algebra.Cellular.Semisimple

/-!
# Preliminaries on Symmetric Algebras, Dual Bases, and Goodman Cellular Algebras

This module formalizes Section 2 of Yanbo Li, *Radicals of symmetric cellular
algebras* (`arXiv:0911.3524v1`), together with the transposed dual-basis indexing convention used
throughout Sections 3–5, all proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (`LinearMap.BilinForm`, `LinearMap.IsSymmetricPerfTrace`, and
`Algebra.WeakCellularBasis`).

## Main declarations

* `Papers.«arxiv-0911.3524».IsNondegenerateBilinForm`,
  `Papers.«arxiv-0911.3524».IsAssociativeBilinForm`,
  `Papers.«arxiv-0911.3524».IsSymmetricAlgebraForm`,
  `Papers.«arxiv-0911.3524».IsSymmetricAlgebraOnBasis`,
  `Papers.«arxiv-0911.3524».symmetrizingTrace`,
  `Papers.«arxiv-0911.3524».isSymmetricAlgebraForm_iff`: symmetric algebras via non-degenerate
  associative symmetric bilinear forms and symmetrizing traces.
* `Papers.«arxiv-0911.3524».symmDualBasis`, `Papers.«arxiv-0911.3524».structConst`,
  `Papers.«arxiv-0911.3524».basis_mul_symmDualBasis_eq`,
  `Papers.«arxiv-0911.3524».symmDualBasis_mul_basis_eq`,
  `Papers.«arxiv-0911.3524».symmDualBasis_eq_sum_symmDualBasis`: dual-basis multiplication via
  structure constants and change of symmetrizing trace.
* `Papers.«arxiv-0911.3524».right_cellular_congruence`,
  `Papers.«arxiv-0911.3524».goodman_equiv_strict_of_isUnit_two`,
  `Papers.«arxiv-0911.3524».basis_mul_elem_mul_basis_congruence`,
  `Papers.«arxiv-0911.3524».cellLayer_tensorEquiv`,
  `Papers.«arxiv-0911.3524».cellForm_symm`,
  `Papers.«arxiv-0911.3524».cellRadical_eq_moduleJacobson`,
  `Papers.«arxiv-0911.3524».cellRadical_maximal_eq_bot`,
  `Papers.«arxiv-0911.3524».simpleQuotient_absolutely_simple`,
  `Papers.«arxiv-0911.3524».simpleQuotient_classification`,
  `Papers.«arxiv-0911.3524».cellular_semisimple_tfae`,
  `Papers.«arxiv-0911.3524».det_gramMatrix_indep_equiv`,
  `Papers.«arxiv-0911.3524».finrank_simpleQuotient_eq_rank`: Goodman cellular algebra preliminaries.
* `Papers.«arxiv-0911.3524».dualCellBasis`, `Papers.«arxiv-0911.3524».dualCellElem`,
  `Papers.«arxiv-0911.3524».upperDualSpan`, `Papers.«arxiv-0911.3524».geDualSpan`: transposed dual
  cellular basis family $D_{U, V}^\mu$ and upward cell spans $A_D(> \mu)$, $A_D(\ge \mu)$.

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 2):
  * Definition 2.1 (`main.tex:124-128`): `IsNondegenerateBilinForm`,
    `IsAssociativeBilinForm`, `IsSymmetricAlgebraForm`, `IsSymmetricAlgebraOnBasis`,
    `symmetrizingTrace`, `isSymmetricAlgebraForm_iff`,
    `isSymmetricAlgebraOnBasis_iff_exists_isSymmetricPerfTrace`.
  * Lemma 2.2 (`main.tex:137-151`): `basis_mul_symmDualBasis_eq`,
    `symmDualBasis_mul_basis_eq`.
  * Lemma 2.3 (`main.tex:155-167`): `symmDualBasis_eq_sum_symmDualBasis`.
  * Definition 2.4 (`main.tex:173-200`) and Remark 2.5 (`main.tex:202-204`):
    `Algebra.WeakCellularBasis`, `right_cellular_congruence`,
    `goodman_equiv_strict_of_isUnit_two`.
  * Lemma 2.6 (`main.tex:209-214`): `basis_mul_elem_mul_basis_congruence`.
  * Definition 2.7 (`main.tex:221-233`) and Lemma 2.8 (`main.tex:235-239`):
    `Algebra.WeakCellularBasis.CellModule`, `Algebra.WeakCellularBasis.OpCellModule`,
    `cellLayer_tensorEquiv`.
  * Cell-form prose (`main.tex:241-250, 272-279`), Theorem 2.9 (`main.tex:253-260`), and
    Theorem 2.10 (`main.tex:262-270`): `cellForm_symm`,
    `cellRadical_eq_moduleJacobson`, `cellRadical_maximal_eq_bot`,
    `simpleQuotient_absolutely_simple`, `simpleQuotient_classification`,
    `cellular_semisimple_tfae`, `det_gramMatrix_indep_equiv`, `finrank_simpleQuotient_eq_rank`.
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule TensorProduct Algebra
open scoped Matrix

section SymmetricAlgebras

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Non-degeneracy of an `R`-bilinear form `f : A × A → R` relative to a finite `R`-basis `b` of
`A`: the determinant of `(f (b i) (b j))_{i, j}` is a unit in `R`. -/
def IsNondegenerateBilinForm [Fintype ι] [DecidableEq ι] (f : LinearMap.BilinForm R A)
    (b : Basis ι R A) : Prop :=
  IsUnit (LinearMap.BilinForm.toMatrix b f).det

@[simp, grind =]
theorem isNondegenerateBilinForm_iff [Fintype ι] [DecidableEq ι] (f : LinearMap.BilinForm R A)
    (b : Basis ι R A) :
    IsNondegenerateBilinForm f b ↔ IsUnit (LinearMap.BilinForm.toMatrix b f).det := by
  rfl

/-- Associativity of an `R`-bilinear form `f` on an `R`-algebra `A`: `f (a * b) c = f a (b * c)`
for all `a, b, c ∈ A`. -/
def IsAssociativeBilinForm (f : LinearMap.BilinForm R A) : Prop :=
  ∀ a b c : A, f (a * b) c = f a (b * c)

@[simp, grind =]
theorem isAssociativeBilinForm_iff (f : LinearMap.BilinForm R A) :
    IsAssociativeBilinForm f ↔ ∀ a b c : A, f (a * b) c = f a (b * c) := by
  rfl

/-- A bilinear form `f` on a finite free `R`-algebra `A` with basis `b` witnesses that `A` is a
symmetric `R`-algebra if `f` is non-degenerate on `b`, associative, and symmetric. -/
def IsSymmetricAlgebraForm [Fintype ι] [DecidableEq ι] (f : LinearMap.BilinForm R A)
    (b : Basis ι R A) : Prop :=
  IsNondegenerateBilinForm f b ∧ IsAssociativeBilinForm f ∧ f.IsSymm

@[simp, grind =]
theorem isSymmetricAlgebraForm_iff_def [Fintype ι] [DecidableEq ι] (f : LinearMap.BilinForm R A)
    (b : Basis ι R A) :
    IsSymmetricAlgebraForm f b ↔
      IsNondegenerateBilinForm f b ∧ IsAssociativeBilinForm f ∧ f.IsSymm := by
  rfl

/-- An `R`-algebra `A` with finite `R`-basis `b` is symmetric if it admits a non-degenerate
associative symmetric `R`-bilinear form. -/
def IsSymmetricAlgebraOnBasis [Fintype ι] [DecidableEq ι] (b : Basis ι R A) : Prop :=
  ∃ f : LinearMap.BilinForm R A, IsSymmetricAlgebraForm f b

@[simp, grind =]
theorem isSymmetricAlgebraOnBasis_iff [Fintype ι] [DecidableEq ι] (b : Basis ι R A) :
    IsSymmetricAlgebraOnBasis b ↔ ∃ f : LinearMap.BilinForm R A, IsSymmetricAlgebraForm f b := by
  rfl

/-- The symmetrizing trace `τ : A →ₗ[R] R` associated with an `R`-bilinear form `f` on `A`, given
by `τ(a) = f(a, 1)`. -/
def symmetrizingTrace (f : LinearMap.BilinForm R A) : A →ₗ[R] R :=
  f.flip 1

theorem symmetrizingTrace_def (f : LinearMap.BilinForm R A) :
    symmetrizingTrace f = f.flip 1 := by
  rfl

@[simp, grind =]
theorem symmetrizingTrace_apply (f : LinearMap.BilinForm R A) (a : A) :
    symmetrizingTrace f a = f a 1 := by
  rfl

@[simp]
theorem symmetrizingTrace_mulBilinForm (τ : A →ₗ[R] R) :
    symmetrizingTrace τ.mulBilinForm = τ := by
  ext a
  simp

/-- Equivalence between non-degenerate associative symmetric bilinear forms `f` on `(A, b)` and
symmetric perfect traces `τ = symmetrizingTrace f` satisfying `f(a, b) = τ(a * b)`. -/
theorem isSymmetricAlgebraForm_iff [Fintype ι] [DecidableEq ι] (f : LinearMap.BilinForm R A)
    (b : Basis ι R A) :
    IsSymmetricAlgebraForm f b ↔
      (symmetrizingTrace f).IsSymmetricPerfTrace ∧ f = (symmetrizingTrace f).mulBilinForm := by
  constructor
  · rintro ⟨hnd, hassoc, hsymm⟩
    have hf_eq : f = (symmetrizingTrace f).mulBilinForm := by
      ext x y
      change f x y = f (x * y) 1
      rw [hassoc x y 1, mul_one]
    refine ⟨?_, hf_eq⟩
    rw [LinearMap.isSymmetricPerfTrace_iff_isUnit_det _ b]
    refine ⟨?_, fun x y ↦ ?_⟩
    · rw [← LinearMap.mulBilinForm_toMatrix, ← hf_eq]
      exact hnd
    · change f (x * y) 1 = f (y * x) 1
      rw [hassoc x y 1, mul_one, hassoc y x 1, mul_one]
      exact hsymm.eq x y
  · rintro ⟨hτ, hf_eq⟩
    have hτ' : IsUnit ((symmetrizingTrace f).mulGramMatrix b).det :=
      (LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair _ b).mpr hτ.isPerfPair
    refine ⟨?_, ?_, ?_⟩
    · rw [isNondegenerateBilinForm_iff, hf_eq, LinearMap.mulBilinForm_toMatrix]
      exact hτ'
    · intro x y z
      rw [hf_eq]
      simp [mul_assoc]
    · refine ⟨fun x y ↦ ?_⟩
      rw [hf_eq]
      exact hτ.apply_mul_comm x y

/-- A finite free `R`-algebra `(A, b)` is symmetric if and only if it admits a symmetric perfect
trace `τ : A →ₗ[R] R`. -/
theorem isSymmetricAlgebraOnBasis_iff_exists_isSymmetricPerfTrace [Fintype ι] [DecidableEq ι]
    (b : Basis ι R A) :
    IsSymmetricAlgebraOnBasis b ↔ ∃ τ : A →ₗ[R] R, τ.IsSymmetricPerfTrace := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨symmetrizingTrace f, ((isSymmetricAlgebraForm_iff f b).mp hf).1⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨τ.mulBilinForm, (isSymmetricAlgebraForm_iff τ.mulBilinForm b).mpr ?_⟩
    simpa using hτ

/-- Multiplication structure constants `r_{i, j, k}` of a basis `b = {a_i}` defined by
`a_i * a_j = ∑ k, r_{i, j, k} • a_k`. -/
noncomputable def structConst (b : Basis ι R A) (i j k : ι) : R :=
  b.repr (b i * b j) k

theorem structConst_def (b : Basis ι R A) (i j k : ι) :
    structConst b i j k = b.repr (b i * b j) k := by
  rfl

@[simp]
theorem basis_mul_basis_eq_sum_structConst [Fintype ι] (b : Basis ι R A) (i j : ι) :
    b i * b j = ∑ k : ι, structConst b i j k • b k :=
  (b.sum_repr (b i * b j)).symm

end SymmetricAlgebras

section DualBasisIdentities

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι] [DecidableEq ι]

/-- Dual `R`-basis `D = {D_i}` of a finite `R`-basis `b = {a_i}` of `A` with respect to a
symmetrizing trace `τ`, characterized by `τ(D_j * a_i) = δ_{i, j}`. -/
noncomputable def symmDualBasis (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Basis ι R A :=
  τ.dualBasis b ((LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair τ b).mpr hτ.isPerfPair)

theorem symmDualBasis_def (b : Basis ι R A) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) :
    symmDualBasis b hτ =
      τ.dualBasis b
        ((LinearMap.isUnit_det_mulGramMatrix_iff_isPerfPair τ b).mpr hτ.isPerfPair) := by
  rfl

@[simp, grind =]
theorem apply_symmDualBasis_mul_basis (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (j i : ι) :
    τ (symmDualBasis b hτ j * b i) = if i = j then 1 else 0 :=
  LinearMap.dualBasis_mul_basis τ b _ j i

@[simp, grind =]
theorem apply_basis_mul_symmDualBasis (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (i j : ι) :
    τ (b i * symmDualBasis b hτ j) = if i = j then 1 else 0 :=
  LinearMap.basis_mul_dualBasis hτ.apply_mul_comm b _ i j

@[simp, grind =]
theorem symmDualBasis_repr_apply (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (x : A) (i : ι) :
    (symmDualBasis b hτ).repr x i = τ (x * b i) :=
  LinearMap.dualBasis_repr_apply τ b _ x i

theorem basis_repr_eq_apply_symmDualBasis_mul (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (x : A) (i : ι) :
    b.repr x i = τ (symmDualBasis b hτ i * x) :=
  LinearMap.basis_repr_eq_apply_dualBasis_mul τ b _ x i

theorem eq_symmDualBasis_of_forall_apply_mul (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {d : ι → A}
    (hd : ∀ i j : ι, τ (d j * b i) = if i = j then 1 else 0) (j : ι) :
    d j = symmDualBasis b hτ j :=
  LinearMap.eq_dualBasis_of_forall_apply_mul b _ hd j

/-- Left multiplication of a basis vector on a dual basis vector via structure constants:
`a_i * D_j = ∑ k, r_{k, i, j} • D_k`. -/
theorem basis_mul_symmDualBasis_eq (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (i j : ι) :
    b i * symmDualBasis b hτ j = ∑ k : ι, structConst b k i j • symmDualBasis b hτ k :=
  LinearMap.basis_mul_dualBasis_eq hτ.apply_mul_comm b _ i j

/-- Right multiplication of a basis vector on a dual basis vector via structure constants:
`D_i * a_j = ∑ k, r_{j, k, i} • D_k`. -/
theorem symmDualBasis_mul_basis_eq (b : Basis ι R A) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (i j : ι) :
    symmDualBasis b hτ i * b j = ∑ k : ι, structConst b j k i • symmDualBasis b hτ k :=
  LinearMap.dualBasis_mul_basis_eq τ b _ i j

/-- Change-of-trace expansion between two dual bases `D` (for `τ`) and `D'` (for `τ'`):
`D'_i = ∑ j, τ(a_j * D'_i) • D_j`. -/
theorem symmDualBasis_eq_sum_symmDualBasis (b : Basis ι R A) {τ τ' : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (hτ' : τ'.IsSymmetricPerfTrace) (i : ι) :
    symmDualBasis b hτ' i = ∑ j : ι, τ (b j * symmDualBasis b hτ' i) • symmDualBasis b hτ j :=
  LinearMap.dualBasis_eq_sum_dualBasis hτ.apply_mul_comm b _ _ i

end DualBasisIdentities

section CellularPreliminaries

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Equivalence between Goodman cellular bases and strict Graham–Lehrer cellular bases when `2` is
invertible in `R` over a finite (hence well-founded) poset `Λ`. -/
theorem goodman_equiv_strict_of_isUnit_two [Finite Λ] (h2 : IsUnit (2 : R)) :
    Nonempty (WeakCellularBasis R A M) ↔ Nonempty (TauCeti.CellularBasis R A M) :=
  ⟨fun ⟨c⟩ ↦ ⟨c.toCellularBasis h2⟩, fun ⟨d⟩ ↦ ⟨WeakCellularBasis.ofCellularBasis d⟩⟩

/-- Natural `R`-module isomorphism `C^λ : W(λ) ⊗_R i(W(λ)) ≃ₗ[R] R-span{C_{S, T}^λ | S, T ∈ M(λ)}`
sending `C_S ⊗ C_T` to `C_{S, T}^λ`. -/
noncomputable def cellLayer_tensorEquiv (c : WeakCellularBasis R A M) (μ : Λ) :
    (c.CellModule μ ⊗[R] c.OpCellModule μ) ≃ₗ[R] c.cellLayerSpan μ :=
  c.cellLayerEquivTensor μ

/-- Evaluation of `cellLayer_tensorEquiv` on pure basis tensors `C_S ⊗ C_T`. -/
@[simp]
theorem coe_cellLayer_tensorEquiv_tmul (c : WeakCellularBasis R A M) (μ : Λ) (s t : M μ) :
    ((cellLayer_tensorEquiv c μ (c.cellBasis μ s ⊗ₜ[R] c.opCellBasis μ t) :
        c.cellLayerSpan μ) : A) = c.basis ⟨μ, s, t⟩ :=
  c.coe_cellLayerEquivTensor_tmul μ s t

variable [∀ μ, DecidableEq (M μ)]

/-- Right cellular congruence `(C3')`:
`C_{T, S}^λ * i(a) ≡ ∑_{S'} r_a(S', S) • C_{T, S'}^λ (mod A(< λ))`. -/
theorem right_cellular_congruence (c : WeakCellularBasis R A M) (a : A) (μ : Λ) (s t : M μ) :
    c.basis ⟨μ, t, s⟩ * (c.antiInvolution a).unop -
      ∑ s' : M μ, c.cellRep μ a s' s • c.basis ⟨μ, t, s'⟩ ∈ c.lowerSpan μ := by
  simpa using c.basis_mul_sub_sum_mem (c.antiInvolution a).unop μ t s

/-- Bilinear product congruence `C_{S, T}^λ * a * C_{U, V}^λ ≡ Φ_a(T, U) • C_{S, V}^λ (mod A(< λ))`
with `Φ_1(T, U) = Φ(T, U)`. -/
theorem basis_mul_elem_mul_basis_congruence (c : WeakCellularBasis R A M) (μ : Λ) (a : A)
    (s t u v : M μ) :
    c.basis ⟨μ, s, t⟩ * a * c.basis ⟨μ, u, v⟩ -
        c.bilinearScalar μ a t u • c.basis ⟨μ, s, v⟩ ∈ c.lowerSpan μ ∧
      c.bilinearScalar μ 1 t u = c.gramMatrix μ t u :=
  ⟨c.basis_mul_mul_basis_sub_mem μ a s t u v, c.bilinearScalar_one μ t u⟩

/-- Symmetry of the cell Gram scalar `Φ(T, U) = Φ(U, T)` and bilinear form `Φ_λ`. -/
theorem cellForm_symm (c : WeakCellularBasis R A M) (μ : Λ) (t u : M μ) :
    c.gramMatrix μ t u = c.gramMatrix μ u t ∧ (c.cellForm μ).IsSymm :=
  ⟨c.gramMatrix_symm μ t u, c.isSymm_cellForm μ⟩

/-- When `R = K` is a field and `Φ_λ ≠ 0`, `rad λ` equals the module radical
`Module.jacobson A W(λ)`. -/
theorem cellRadical_eq_moduleJacobson {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (d : WeakCellularBasis K B M) {μ : Λ} (h : d.cellForm μ ≠ 0) :
    d.cellRadical μ = Module.jacobson B (d.CellModule μ) :=
  d.cellRadical_eq_jacobson h

/-- If `λ` is maximal in `Λ`, then `rad λ = 0`. -/
theorem cellRadical_maximal_eq_bot (c : WeakCellularBasis R A M) {μ : Λ} (hμ : IsMax μ) :
    c.cellRadical μ = ⊥ :=
  c.cellRadical_eq_bot_of_isMax hμ

/-- Over a field `K`, for every `λ` with `Φ_λ ≠ 0`, `L_λ = W(λ) / rad λ` is simple and absolutely
simple (`End_A(L_λ) ≃ₐ[K] K`). -/
noncomputable def simpleQuotient_absolutely_simple {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (d : WeakCellularBasis K B M) {μ : Λ} (hμ : d.cellForm μ ≠ 0) :
    Module.End B (d.SimpleQuotient μ) ≃ₐ[K] K :=
  d.endAlgEquivSelf hμ

/-- Over a field `K` and finite poset `Λ`, `{L_λ | Φ_λ ≠ 0}` is a complete irredundant set of
representatives of isomorphism classes of simple `A`-modules. -/
theorem simpleQuotient_classification {K B : Type*} [Field K] [Ring B] [Algebra K B] [Finite Λ]
    (d : WeakCellularBasis K B M) (S : Type*) [AddCommGroup S] [Module B S] [IsSimpleModule B S] :
    ∃! μ : Λ, d.cellForm μ ≠ 0 ∧ Nonempty (S ≃ₗ[B] d.SimpleQuotient μ) :=
  d.existsUnique_linearEquiv_simpleQuotient S

/-- Graham–Lehrer semisimplicity criterion for a cellular algebra over a field `K`. -/
theorem cellular_semisimple_tfae {K B : Type*} [Field K] [Ring B] [Algebra K B] [Finite Λ]
    (d : WeakCellularBasis K B M) :
    List.TFAE
      [ IsSemisimpleRing B,
        (∀ μ : Λ, Nonempty (M μ) → IsSimpleModule B (d.CellModule μ)) ∧
          (∀ μ ν : Λ, Nonempty (M μ) → Nonempty (M ν) →
            Nonempty (d.CellModule μ ≃ₗ[B] d.CellModule ν) → μ = ν),
        ∀ μ : Λ, d.cellRadical μ = ⊥ ] :=
  d.isSemisimpleRing_tfae

/-- Independence of the Gram determinant `det G(λ)` from the ordering chosen on `M(λ)`. -/
theorem det_gramMatrix_indep_equiv (c : WeakCellularBasis R A M) (μ : Λ) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (e : M μ ≃ κ) :
    ((c.gramMatrix μ).reindex e e).det = (c.gramMatrix μ).det :=
  c.det_gramMatrix_reindex_self μ e

/-- Over a field `K`, `dim_K L_λ = rank G(λ)` (in particular whenever `Φ_λ ≠ 0`). -/
theorem finrank_simpleQuotient_eq_rank {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (d : WeakCellularBasis K B M) (μ : Λ) :
    Module.finrank K (d.SimpleQuotient μ) = (d.gramMatrix μ).rank :=
  d.finrank_simpleQuotient_eq_rank_gramMatrix μ

end CellularPreliminaries

section DualCellSwap

/-- Canonical index swap `(μ, v, u) ↦ (toDual μ, u, v)` matching the transposed dual cellular basis
convention `τ(C_{S, T}^λ * D_{U, V}^μ) = δ_{λ, μ} δ_{S, V} δ_{T, U}`. -/
def dualCellSwapEquiv {Λ : Type*} (M : Λ → Type*) :
    (Σ μ : Λ, M μ × M μ) ≃ (Σ μ : Λᵒᵈ, M (OrderDual.ofDual μ) × M (OrderDual.ofDual μ)) where
  toFun p := ⟨OrderDual.toDual p.1, p.2.2, p.2.1⟩
  invFun q := ⟨OrderDual.ofDual q.1, q.2.2, q.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem dualCellSwapEquiv_apply {Λ : Type*} (M : Λ → Type*) (μ : Λ) (v u : M μ) :
    dualCellSwapEquiv M ⟨μ, v, u⟩ = ⟨OrderDual.toDual μ, u, v⟩ := by
  rfl

@[simp]
theorem dualCellSwapEquiv_symm_apply {Λ : Type*} (M : Λ → Type*) (μ : Λᵒᵈ)
    (u v : M (OrderDual.ofDual μ)) :
    (dualCellSwapEquiv M).symm ⟨μ, u, v⟩ = ⟨OrderDual.ofDual μ, v, u⟩ := by
  rfl

end DualCellSwap

section DualCellIndexing

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- The transposed dual `R`-basis `D = {D_{U, V}^μ}` of `A`, indexed over `Λᵒᵈ` so that
`D ⟨toDual μ, U, V⟩ = (symmDualBasis c.basis hτ) ⟨μ, V, U⟩`. -/
noncomputable def dualCellBasis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    Basis (Σ μ : Λᵒᵈ, M (OrderDual.ofDual μ) × M (OrderDual.ofDual μ)) R A :=
  (symmDualBasis c.basis hτ).reindex (dualCellSwapEquiv M)

theorem dualCellBasis_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) :
    dualCellBasis c hτ = (symmDualBasis c.basis hτ).reindex (dualCellSwapEquiv M) := by
  rfl

/-- The individual dual cellular basis element `D_{U, V}^μ` satisfying
`τ(C_{S, T}^λ * D_{U, V}^μ) = δ_{λ, μ} δ_{S, V} δ_{T, U}`. -/
noncomputable def dualCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (u v : M μ) : A :=
  symmDualBasis c.basis hτ ⟨μ, v, u⟩

theorem dualCellElem_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (u v : M μ) :
    dualCellElem c hτ μ u v = symmDualBasis c.basis hτ ⟨μ, v, u⟩ := by
  rfl

@[simp]
theorem dualCellBasis_apply (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (u v : M μ) :
    dualCellBasis c hτ ⟨OrderDual.toDual μ, u, v⟩ = dualCellElem c hτ μ u v := by
  rw [dualCellBasis_def, Basis.reindex_apply]
  rfl

@[simp]
theorem dualCellBasis_repr_apply (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (x : A) (μ : Λ) (u v : M μ) :
    (dualCellBasis c hτ).repr x ⟨OrderDual.toDual μ, u, v⟩ = τ (x * c.basis ⟨μ, v, u⟩) := by
  rw [dualCellBasis_def, Basis.repr_reindex_apply]
  exact symmDualBasis_repr_apply c.basis hτ x ⟨μ, v, u⟩

/-- The strict upward `D`-span `A_D(> μ) = span_R {D_{S, T}^η | μ < η}`, equal to the open lower
span at `toDual μ` in `Λᵒᵈ`. -/
noncomputable def upperDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) : Submodule R A :=
  span R ((dualCellBasis c hτ) '' {i | i.1 < OrderDual.toDual μ})

theorem upperDualSpan_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    upperDualSpan c hτ μ = span R ((dualCellBasis c hτ) '' {i | i.1 < OrderDual.toDual μ}) := by
  rfl

theorem mem_upperDualSpan_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ : Λ} {x : A} :
    x ∈ upperDualSpan c hτ μ ↔
      ∀ (η : Λ) (u v : M η), ¬ μ < η →
        (dualCellBasis c hτ).repr x ⟨OrderDual.toDual η, u, v⟩ = 0 := by
  rw [upperDualSpan_def, (dualCellBasis c hτ).mem_span_image]
  constructor
  · intro h η u v hnotlt
    by_contra hnz
    exact hnotlt (h (Finsupp.mem_support_iff.mpr hnz))
  · intro h i hi
    rcases i with ⟨η, u, v⟩
    by_contra hnotlt
    exact Finsupp.mem_support_iff.mp hi (h (OrderDual.ofDual η) u v hnotlt)

theorem dualCellElem_mem_upperDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ η : Λ} (h : μ < η) (u v : M η) :
    dualCellElem c hτ η u v ∈ upperDualSpan c hτ μ := by
  rw [upperDualSpan_def, ← dualCellBasis_apply]
  exact subset_span ⟨⟨OrderDual.toDual η, u, v⟩, h, rfl⟩

/-- The closed upward `D`-span `A_D(≥ μ) = span_R {D_{S, T}^η | μ ≤ η}`. -/
noncomputable def geDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) : Submodule R A :=
  span R ((dualCellBasis c hτ) '' {i | i.1 ≤ OrderDual.toDual μ})

theorem geDualSpan_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    geDualSpan c hτ μ = span R ((dualCellBasis c hτ) '' {i | i.1 ≤ OrderDual.toDual μ}) := by
  rfl

theorem mem_geDualSpan_iff (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ : Λ} {x : A} :
    x ∈ geDualSpan c hτ μ ↔
      ∀ (η : Λ) (u v : M η), ¬ μ ≤ η →
        (dualCellBasis c hτ).repr x ⟨OrderDual.toDual η, u, v⟩ = 0 := by
  rw [geDualSpan_def, (dualCellBasis c hτ).mem_span_image]
  constructor
  · intro h η u v hnotle
    by_contra hnz
    exact hnotle (h (Finsupp.mem_support_iff.mpr hnz))
  · intro h i hi
    rcases i with ⟨η, u, v⟩
    by_contra hnotle
    exact Finsupp.mem_support_iff.mp hi (h (OrderDual.ofDual η) u v hnotle)

theorem dualCellElem_mem_geDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ η : Λ} (h : μ ≤ η) (u v : M η) :
    dualCellElem c hτ η u v ∈ geDualSpan c hτ μ := by
  rw [geDualSpan_def, ← dualCellBasis_apply]
  exact subset_span ⟨⟨OrderDual.toDual η, u, v⟩, h, rfl⟩

theorem upperDualSpan_le_geDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    upperDualSpan c hτ μ ≤ geDualSpan c hτ μ :=
  span_mono <| Set.image_mono fun _ hi ↦ le_of_lt hi

end DualCellIndexing

end Papers.arxiv_0911_3524
