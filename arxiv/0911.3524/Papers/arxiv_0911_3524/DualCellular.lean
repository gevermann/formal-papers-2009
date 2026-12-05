module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Radicals of symmetric cellular
   algebras", arXiv:0911.3524v1, https://arxiv.org/abs/0911.3524. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_3524.Defs

/-!
# Dual Cellular Identities, Gram Matrices, and Cell Scalars

Formalizes the ring-general results of Section 3 of Yanbo Li, *Radicals of
symmetric cellular algebras* (`arXiv:0911.3524v1`) up to Corollary 3.7, proved under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Algebra.WeakCellularBasis`, `LinearMap.IsSymmetricPerfTrace`, `Matrix`).

## Main declarations

* `Papers.«arxiv-0911.3524».cellRep_center_apply`,
  `Papers.«arxiv-0911.3524».cellRep_center_diag_eq`,
  `Papers.«arxiv-0911.3524».cellRep_center_mul_diag`: diagonal action of central elements in cell
  representations.
* `Papers.«arxiv-0911.3524».dualCellBasis_apply_dual`,
  `Papers.«arxiv-0911.3524».apply_basis_mul_dualCellElem`,
  `Papers.«arxiv-0911.3524».apply_dualCellElem_mul_basis`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_basis`,
  `Papers.«arxiv-0911.3524».basis_mul_dualCellElem`,
  `Papers.«arxiv-0911.3524».basis_mul_dualCellElem_indep`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_basis_indep`,
  `Papers.«arxiv-0911.3524».basis_mul_dualCellElem_eq_zero_of_ne`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_basis_eq_zero_of_ne`,
  `Papers.«arxiv-0911.3524».basis_mul_dualCellElem_eq_zero_of_not_le`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_basis_eq_zero_of_not_le`: biorthogonality, structure
  constant expansions, index independence, and orthogonality identities (Lemma 3.1).
* `Papers.«arxiv-0911.3524».mul_dualCellElem_sub_sum_mem`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_sub_sum_mem`,
  `Papers.«arxiv-0911.3524».mul_mem_upperDualSpan`,
  `Papers.«arxiv-0911.3524».mem_upperDualSpan_mul`,
  `Papers.«arxiv-0911.3524».mul_mem_geDualSpan`,
  `Papers.«arxiv-0911.3524».mem_geDualSpan_mul`,
  `Papers.«arxiv-0911.3524».unop_antiInvolution_dualCellElem_sub_mem`,
  `Papers.«arxiv-0911.3524».dualCellularBasisOfScalarEqOne`,
  `Papers.«arxiv-0911.3524».dualCellularBasisOfInv`: Step 2 of Lemma 3.2, two-sided
  ideal stability of `A_D(> μ)` and `A_D(≥ μ)`, anti-involution congruence up to the diagonal trace
  scalar, and Graham's dual cellular basis when `∀ a, τ(i(a)) = τ(a)` (Remark 3.3).
* `Papers.«arxiv-0911.3524».dualGramMatrix`,
  `Papers.«arxiv-0911.3524».dualCellElem_mul_dualCellElem_sub_mem`,
  `Papers.«arxiv-0911.3524».basis_mul_dualCellElem_mul_basis_mul_dualCellElem`,
  `Papers.«arxiv-0911.3524».cellScalar`, `Papers.«arxiv-0911.3524».cellScalar_eq_sum`,
  `Papers.«arxiv-0911.3524».gramMatrix_mul_dualGramMatrix`,
  `Papers.«arxiv-0911.3524».cellScalar_eq_zero_of_cellRadical_ne_bot`: dual Gram matrix `G'(λ)`,
  alternating four-fold product (Lemma 3.4), cell scalar `k_{λ, τ}` (Definition 3.5),
  matrix product `G(λ) * G'(λ) = k_{λ, τ} • 1` (Lemma 3.6), and
  vanishing of `k_{λ, τ}` when `rad λ ≠ 0` over an integral domain (Corollary 3.7).

## Source correspondence

* `main.tex` (`arXiv:0911.3524v1`, Section 3, lines 282–462):
  * Lemma 3.1 (`main.tex:297-330`)
  * Lemma 3.2 Step 2 (`main.tex:332-364`) and Remark 3.3 (`main.tex:366-368`)
  * Dual Gram matrix (`main.tex:370-374`) and Lemma 3.4 (`main.tex:376-410`)
  * Definition 3.5 (`main.tex:416-419`)
  * Lemma 3.6 (`main.tex:424-451`)
  * Corollary 3.7 (`main.tex:453-462`)

## Formalization notes

* In Lemma 3.2 (`main.tex:332-343`), Step 1 leaves implicit why
  $\tau(i(D_{S, T}^\lambda) C_{S, T}^\lambda) = 1$ when $\tau \circ i \neq \tau$. Over a general
  commutative ring $R$, this scalar satisfies $\gamma^2 = 1$ and $\gamma - 1 \in \mathrm{nil}(R)$,
  and can fail to equal $1$ over a non-reduced ring (refuted in
  `Papers.«arxiv-0911.3524».Counterexample`); it equals $1$ whenever $R$ is reduced,
  $2 \in R^\times$, or $\tau \circ i = \tau$. Step 2, Lemma 3.1, Lemma 3.4,
  and Lemma 3.6 hold over every commutative ring.
-/

public section

namespace Papers.arxiv_0911_3524

open Module Submodule Algebra
open scoped Matrix

section PreorderIdentities

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

private theorem repr_basis_mul (c : WeakCellularBasis R A M) (a : A) (μ : Λ) (s t u v : M μ) :
    c.basis.repr (c.basis ⟨μ, s, t⟩ * a) ⟨μ, u, v⟩ =
      if u = s then c.cellRep μ (c.antiInvolution a).unop v t else 0 := by
  classical
  rw [c.repr_eq_of_sub_mem_lowerSpan (c.basis_mul_sub_sum_mem a μ s t)]
  simp only [map_sum, map_smul, Basis.repr_self, Finset.sum_apply', Finsupp.smul_single,
    smul_eq_mul, mul_one, Finsupp.single_apply, Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq,
    true_and]
  by_cases hus : u = s
  · subst hus; simp
  · simp [hus, Ne.symm hus]

/-- A central element `u` acts on each cell module by a scalar multiple of the identity matrix:
`r_u(a, b) = δ_{a, b} r_{i(u)}(b, b)`. -/
theorem cellRep_center_apply (c : WeakCellularBasis R A M) {u : A}
    (hu : u ∈ Subalgebra.center R A) (ν : Λ) (a b : M ν) :
    c.cellRep ν u a b = if a = b then c.cellRep ν (c.antiInvolution u).unop b b else 0 := by
  have h := congr_arg (fun x ↦ c.basis.repr x ⟨ν, a, b⟩)
    (Subalgebra.mem_center_iff.mp hu (c.basis ⟨ν, b, b⟩)).symm
  rw [c.repr_mul_basis, ite_eq_left rfl, repr_basis_mul] at h
  simpa [eq_comm] using h

/-- All diagonal entries of `c.cellRep ν u` coincide when `u` is central in `A`. -/
theorem cellRep_center_diag_eq (c : WeakCellularBasis R A M) {u : A}
    (hu : u ∈ Subalgebra.center R A) (ν : Λ) (a b : M ν) :
    c.cellRep ν u a a = c.cellRep ν u b b := by
  have h1 := congr_arg (fun x ↦ c.basis.repr x ⟨ν, a, b⟩)
    (Subalgebra.mem_center_iff.mp hu (c.basis ⟨ν, a, b⟩)).symm
  rw [c.repr_mul_basis, ite_eq_left rfl, repr_basis_mul, ite_eq_left rfl] at h1
  have h2 := cellRep_center_apply c hu ν b b
  rw [ite_eq_left rfl] at h2; exact h1.trans h2.symm

/-- Multiplicativity of the diagonal scalar `t ↦ c.cellRep ν u t t` when `u` is central in `A`. -/
theorem cellRep_center_mul_diag (c : WeakCellularBasis R A M) {u w : A}
    (hu : u ∈ Subalgebra.center R A) (ν : Λ) (t : M ν) :
    c.cellRep ν (u * w) t t = c.cellRep ν u t t * c.cellRep ν w t t := by
  have hm := congr_fun (congr_fun (map_mul (c.cellRep ν) u w) t) t
  rw [hm, Matrix.mul_apply, Finset.sum_eq_single t]
  · intro x _ hxt; rw [cellRep_center_apply c hu ν t x, ite_eq_right hxt.symm, zero_mul]
  · exact fun ht ↦ absurd (Finset.mem_univ t) ht

variable [Fintype Λ] [DecidableEq Λ]

/-- Evaluation of `dualCellBasis c hτ` at an index `⟨η, u, v⟩` with `η : Λᵒᵈ`. -/
@[simp]
theorem dualCellBasis_apply_dual (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (η : Λᵒᵈ) (u v : M (OrderDual.ofDual η)) :
    dualCellBasis c hτ ⟨η, u, v⟩ = dualCellElem c hτ (OrderDual.ofDual η) u v :=
  dualCellBasis_apply c hτ (OrderDual.ofDual η) u v

/-- Biorthogonality `τ(C_{S, T}^λ * D_{U, V}^μ) = δ_{λ, μ} δ_{S, V} δ_{T, U}`. -/
@[simp]
theorem apply_basis_mul_dualCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam μ : Λ) (s t : M lam) (u v : M μ) :
    τ (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ μ u v) =
      if h : lam = μ then (if h ▸ s = v ∧ h ▸ t = u then 1 else 0) else 0 := by
  rw [dualCellElem_def, apply_basis_mul_symmDualBasis]
  by_cases h : lam = μ
  · subst h; simp
  · simp [h]

/-- Same-cell biorthogonality `τ(C_{S, T}^μ * D_{U, V}^μ) = δ_{S, V} δ_{T, U}`. -/
theorem apply_basis_mul_dualCellElem_same (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (s t u v : M μ) :
    τ (c.basis ⟨μ, s, t⟩ * dualCellElem c hτ μ u v) = if s = v ∧ t = u then 1 else 0 := by
  simp

/-- Symmetric biorthogonality `τ(D_{U, V}^μ * C_{S, T}^λ) = δ_{λ, μ} δ_{S, V} δ_{T, U}`. -/
@[simp]
theorem apply_dualCellElem_mul_basis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ lam : Λ) (u v : M μ) (s t : M lam) :
    τ (dualCellElem c hτ μ u v * c.basis ⟨lam, s, t⟩) =
      if h : lam = μ then (if h ▸ s = v ∧ h ▸ t = u then 1 else 0) else 0 := by
  rw [hτ.apply_mul_comm, apply_basis_mul_dualCellElem]

/-- Same-cell symmetric biorthogonality `τ(D_{U, V}^μ * C_{S, T}^μ) = δ_{S, V} δ_{T, U}`. -/
theorem apply_dualCellElem_mul_basis_same (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (u v s t : M μ) :
    τ (dualCellElem c hτ μ u v * c.basis ⟨μ, s, t⟩) = if s = v ∧ t = u then 1 else 0 := by
  simp

private theorem expand_dual_prod_sum (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (f : (Σ ν, M ν × M ν) → R) :
    ∑ i, f i • symmDualBasis c.basis hτ i =
      ∑ eps : Λ, ∑ x : M eps, ∑ y : M eps, f ⟨eps, y, x⟩ • dualCellElem c hτ eps x y := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun eps _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [dualCellElem_def]

/-- Structure-constant expansion of `D_{U, V}^μ * C_{S, T}^λ`. -/
theorem dualCellElem_mul_basis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ lam : Λ) (u v : M μ) (s t : M lam) :
    dualCellElem c hτ μ u v * c.basis ⟨lam, s, t⟩ =
      ∑ eps : Λ, ∑ x : M eps, ∑ y : M eps,
        structConst c.basis ⟨lam, s, t⟩ ⟨eps, y, x⟩ ⟨μ, v, u⟩ • dualCellElem c hτ eps x y := by
  rw [dualCellElem_def, symmDualBasis_mul_basis_eq]; exact expand_dual_prod_sum c hτ _

/-- Structure-constant expansion of `C_{S, T}^λ * D_{U, V}^μ`. -/
theorem basis_mul_dualCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam μ : Λ) (s t : M lam) (u v : M μ) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ μ u v =
      ∑ eps : Λ, ∑ x : M eps, ∑ y : M eps,
        structConst c.basis ⟨eps, y, x⟩ ⟨lam, s, t⟩ ⟨μ, v, u⟩ • dualCellElem c hτ eps x y := by
  rw [dualCellElem_def, basis_mul_symmDualBasis_eq]; exact expand_dual_prod_sum c hτ _

/-- Independence of `C_{S, T}^λ * D_{T, Q}^λ` from the contracted index `T ∈ M(λ)`. -/
theorem basis_mul_dualCellElem_indep (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t p q : M lam) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t q =
      c.basis ⟨lam, s, p⟩ * dualCellElem c hτ lam p q := by
  rw [basis_mul_dualCellElem, basis_mul_dualCellElem]; simp only [structConst_def, c.repr_mul_basis]

/-- Independence of `D_{T, S}^λ * C_{S, Q}^λ` from the contracted index `S ∈ M(λ)`. -/
theorem dualCellElem_mul_basis_indep (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (t s p q : M lam) :
    dualCellElem c hτ lam t s * c.basis ⟨lam, s, q⟩ =
      dualCellElem c hτ lam t p * c.basis ⟨lam, p, q⟩ := by
  rw [dualCellElem_mul_basis, dualCellElem_mul_basis]; simp only [structConst_def, repr_basis_mul]

/-- Orthogonality within a cell: `C_{S, T}^λ * D_{P, Q}^λ = 0` whenever `T ≠ P`. -/
theorem basis_mul_dualCellElem_eq_zero_of_ne (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} {s t p q : M lam} (h : t ≠ p) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam p q = 0 := by
  rw [basis_mul_dualCellElem]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [structConst_def, c.repr_mul_basis, ite_eq_right h.symm, zero_smul]

/-- Orthogonality within a cell: `D_{P, Q}^λ * C_{S, T}^λ = 0` whenever `Q ≠ S`. -/
theorem dualCellElem_mul_basis_eq_zero_of_ne (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} {p q s t : M lam} (h : q ≠ s) :
    dualCellElem c hτ lam p q * c.basis ⟨lam, s, t⟩ = 0 := by
  rw [dualCellElem_mul_basis]
  refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
  rw [structConst_def, repr_basis_mul, ite_eq_right h, zero_smul]

/-- Cell-poset annihilation: `C_{S, T}^λ * D_{U, V}^μ = 0` whenever `¬ μ ≤ λ`. -/
theorem basis_mul_dualCellElem_eq_zero_of_not_le (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam μ : Λ} (s t : M lam) (u v : M μ) (h : ¬ μ ≤ lam) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ μ u v = 0 := by
  rw [basis_mul_dualCellElem]
  refine Finset.sum_eq_zero fun eps _ ↦ Finset.sum_eq_zero fun x _ ↦
    Finset.sum_eq_zero fun y _ ↦ ?_
  have hm := c.mul_mem_upperSpan (c.basis ⟨eps, y, x⟩) (c.basis_mem_upperSpan_self lam s t)
  rw [structConst_def, c.mem_upperSpan_iff.mp hm ⟨μ, v, u⟩ h, zero_smul]

/-- Cell-poset annihilation: `D_{U, V}^μ * C_{S, T}^λ = 0` whenever `¬ μ ≤ λ`. -/
theorem dualCellElem_mul_basis_eq_zero_of_not_le (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ lam : Λ} (u v : M μ) (s t : M lam) (h : ¬ μ ≤ lam) :
    dualCellElem c hτ μ u v * c.basis ⟨lam, s, t⟩ = 0 := by
  rw [dualCellElem_mul_basis]
  refine Finset.sum_eq_zero fun eps _ ↦ Finset.sum_eq_zero fun x _ ↦
    Finset.sum_eq_zero fun y _ ↦ ?_
  have hm := c.mem_upperSpan_mul (c.basis ⟨eps, y, x⟩) (c.basis_mem_upperSpan_self lam s t)
  rw [structConst_def, c.mem_upperSpan_iff.mp hm ⟨μ, v, u⟩ h, zero_smul]

private theorem span_mul_eq_zero {S : Set A} {z x : A} (hx : x ∈ span R S)
    (h : ∀ y ∈ S, y * z = 0) : x * z = 0 :=
  Submodule.span_induction h (zero_mul z) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [smul_mul_assoc, h₁, smul_zero]) hx

private theorem mul_span_eq_zero {S : Set A} {z x : A} (hx : x ∈ span R S)
    (h : ∀ y ∈ S, z * y = 0) : z * x = 0 :=
  Submodule.span_induction h (mul_zero z) (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, h₁, h₂, add_zero])
    (fun r _ _ h₁ ↦ by rw [mul_smul_comm, h₁, smul_zero]) hx

/-- Left annihilation of `D_{U, V}^μ` by `c.upperSpan η` when `¬ μ ≤ η`. -/
theorem mul_dualCellElem_eq_zero_of_mem_upperSpan_of_not_le (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {η μ : Λ} (h : ¬ μ ≤ η) {x : A}
    (hx : x ∈ c.upperSpan η) (u v : M μ) : x * dualCellElem c hτ μ u v = 0 := by
  rw [c.upperSpan_def] at hx
  exact span_mul_eq_zero hx fun _ ⟨⟨_, s, t⟩, hν, hEq⟩ ↦
    hEq ▸ basis_mul_dualCellElem_eq_zero_of_not_le c hτ s t u v fun hμν ↦ h (hμν.trans hν)

/-- Right annihilation of `D_{U, V}^μ` by `c.upperSpan η` when `¬ μ ≤ η`. -/
theorem dualCellElem_mul_eq_zero_of_mem_upperSpan_of_not_le (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {η μ : Λ} (h : ¬ μ ≤ η) {x : A}
    (hx : x ∈ c.upperSpan η) (u v : M μ) : dualCellElem c hτ μ u v * x = 0 := by
  rw [c.upperSpan_def] at hx
  exact mul_span_eq_zero hx fun _ ⟨⟨_, s, t⟩, hν, hEq⟩ ↦
    hEq ▸ dualCellElem_mul_basis_eq_zero_of_not_le c hτ u v s t fun hμν ↦ h (hμν.trans hν)

/-- Antitonicity of `upperDualSpan` with respect to the cell preorder on `Λ`. -/
theorem upperDualSpan_anti (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Antitone (upperDualSpan c hτ) := fun _ _ h ↦ by
  rw [upperDualSpan_def, upperDualSpan_def]
  exact span_mono <| Set.image_mono fun i (hi : _ < OrderDual.ofDual i.1) ↦ lt_of_le_of_lt h hi

/-- Antitonicity of `geDualSpan` with respect to the cell preorder on `Λ`. -/
theorem geDualSpan_anti (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) : Antitone (geDualSpan c hτ) := fun _ _ h ↦ by
  rw [geDualSpan_def, geDualSpan_def]
  exact span_mono <| Set.image_mono fun i (hi : _ ≤ OrderDual.ofDual i.1) ↦ le_trans h hi

/-- Elements congruent modulo `upperDualSpan c hτ μ` have equal `D`-coordinates in cell `μ`. -/
theorem repr_eq_of_sub_mem_upperDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ : Λ} {x y : A} (h : x - y ∈ upperDualSpan c hτ μ)
    (u v : M μ) :
    (dualCellBasis c hτ).repr x ⟨OrderDual.toDual μ, u, v⟩ =
      (dualCellBasis c hτ).repr y ⟨OrderDual.toDual μ, u, v⟩ := by
  rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub]
  exact (mem_upperDualSpan_iff c hτ).mp h μ u v (lt_irrefl μ)

end PreorderIdentities

section DualCellularity

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- Left annihilation of `dualCellElem c hτ μ u v` by `c.lowerSpan μ`. -/
theorem mul_dualCellElem_eq_zero_of_mem_lowerSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) (u v : M μ) :
    x * dualCellElem c hτ μ u v = 0 := by
  rw [c.lowerSpan_def] at hx
  exact span_mul_eq_zero hx fun _ ⟨⟨_, s, t⟩, hν, hEq⟩ ↦
    hEq ▸ basis_mul_dualCellElem_eq_zero_of_not_le c hτ s t u v (not_le_of_gt hν)

/-- Right annihilation of `dualCellElem c hτ μ u v` by `c.lowerSpan μ`. -/
theorem dualCellElem_mul_eq_zero_of_mem_lowerSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {μ : Λ} {x : A} (hx : x ∈ c.lowerSpan μ) (u v : M μ) :
    dualCellElem c hτ μ u v * x = 0 := by
  rw [c.lowerSpan_def] at hx
  exact mul_span_eq_zero hx fun _ ⟨⟨_, s, t⟩, hν, hEq⟩ ↦
    hEq ▸ dualCellElem_mul_basis_eq_zero_of_not_le c hτ u v s t (not_le_of_gt hν)

/-- Right annihilation of `c.basis ⟨lam, s, t⟩` by `upperDualSpan c hτ lam`. -/
theorem basis_mul_eq_zero_of_mem_upperDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (s t : M lam) {y : A}
    (hy : y ∈ upperDualSpan c hτ lam) : c.basis ⟨lam, s, t⟩ * y = 0 := by
  rw [upperDualSpan_def] at hy
  exact mul_span_eq_zero hy fun _ ⟨⟨η, u, v⟩, hη, hEq⟩ ↦ hEq ▸ by
    rw [dualCellBasis_apply_dual c hτ η u v]
    exact basis_mul_dualCellElem_eq_zero_of_not_le c hτ s t u v (not_le_of_gt hη)

/-- Left annihilation of `c.basis ⟨lam, s, t⟩` by `upperDualSpan c hτ lam`. -/
theorem mul_basis_eq_zero_of_mem_upperDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (s t : M lam) {y : A}
    (hy : y ∈ upperDualSpan c hτ lam) : y * c.basis ⟨lam, s, t⟩ = 0 := by
  rw [upperDualSpan_def] at hy
  exact span_mul_eq_zero hy fun _ ⟨⟨η, u, v⟩, hη, hEq⟩ ↦ hEq ▸ by
    rw [dualCellBasis_apply_dual c hτ η u v]
    exact dualCellElem_mul_basis_eq_zero_of_not_le c hτ u v s t (not_le_of_gt hη)

/-- Left cellular multiplication congruence for the dual cellular basis over any commutative ring:
`a * D_{U, V}^μ - ∑_{U'} r_{i(a)}(U, U') • D_{U', V}^μ ∈ A_D(> μ)`. -/
theorem mul_dualCellElem_sub_sum_mem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (a : A) (μ : Λ) (u v : M μ) :
    a * dualCellElem c hτ μ u v -
        ∑ u' : M μ, c.cellRep μ (c.antiInvolution a).unop u u' • dualCellElem c hτ μ u' v ∈
      upperDualSpan c hτ μ := by
  rw [mem_upperDualSpan_iff]; intro η x' y' hnotlt
  rw [map_sub, Finsupp.sub_apply, dualCellBasis_repr_apply, dualCellBasis_repr_apply,
    mul_assoc, hτ.apply_mul_comm a, mul_assoc]
  by_cases hη : η = μ
  · subst hη
    have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
      (c.basis_mul_sub_sum_mem a η y' x') u v
    rw [mul_sub, sub_eq_zero] at hkill; rw [hkill]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul, apply_dualCellElem_mul_basis_same]
    by_cases hyv : y' = v <;> simp [hyv]
  · have hnotle : ¬ μ ≤ η := fun hle ↦ hnotlt (lt_of_le_of_ne hle (Ne.symm hη))
    rw [dualCellElem_mul_eq_zero_of_mem_upperSpan_of_not_le c hτ hnotle
      (c.mem_upperSpan_mul a (c.basis_mem_upperSpan_self η y' x')) u v, map_zero, zero_sub,
      neg_eq_zero]
    simp [Finset.sum_mul, hη]

/-- Right cellular multiplication congruence for the dual cellular basis over any commutative ring:
`D_{U, V}^μ * a - ∑_{V'} r_a(V, V') • D_{U, V'}^μ ∈ A_D(> μ)`. -/
theorem dualCellElem_mul_sub_sum_mem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (a : A) (μ : Λ) (u v : M μ) :
    dualCellElem c hτ μ u v * a -
        ∑ v' : M μ, c.cellRep μ a v v' • dualCellElem c hτ μ u v' ∈
      upperDualSpan c hτ μ := by
  rw [mem_upperDualSpan_iff]; intro η x' y' hnotlt
  rw [map_sub, Finsupp.sub_apply, dualCellBasis_repr_apply, dualCellBasis_repr_apply, mul_assoc]
  by_cases hη : η = μ
  · subst hη
    have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
      (c.mul_basis_sub_sum_mem a η y' x') u v
    rw [mul_sub, sub_eq_zero] at hkill; rw [hkill]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      smul_eq_mul, apply_dualCellElem_mul_basis_same]
    by_cases hxu : x' = u <;> simp [hxu, eq_comm]
  · have hnotle : ¬ μ ≤ η := fun hle ↦ hnotlt (lt_of_le_of_ne hle (Ne.symm hη))
    rw [dualCellElem_mul_eq_zero_of_mem_upperSpan_of_not_le c hτ hnotle
      (c.mul_mem_upperSpan a (c.basis_mem_upperSpan_self η y' x')) u v, map_zero, zero_sub,
      neg_eq_zero]
    simp [Finset.sum_mul, hη]

/-- Left ideal stability of `upperDualSpan c hτ μ`. -/
theorem mul_mem_upperDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (a : A) {μ : Λ} {x : A} (hx : x ∈ upperDualSpan c hτ μ) :
    a * x ∈ upperDualSpan c hτ μ := by
  rw [upperDualSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨η, u, v⟩, hη, rfl⟩ := hm
    have hlt : μ < OrderDual.ofDual η := hη
    rw [dualCellBasis_apply_dual c hτ η u v]
    have h1 := upperDualSpan_anti c hτ hlt.le (mul_dualCellElem_sub_sum_mem c hτ a _ u v)
    have h2 : (∑ u' : M (OrderDual.ofDual η),
        c.cellRep (OrderDual.ofDual η) (c.antiInvolution a).unop u u' •
          dualCellElem c hτ (OrderDual.ofDual η) u' v) ∈ upperDualSpan c hτ μ :=
      sum_mem fun u' _ ↦ smul_mem _ _ (dualCellElem_mem_upperDualSpan c hτ hlt u' v)
    have hsum := add_mem h1 h2; rwa [sub_add_cancel] at hsum
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h₁ => rw [mul_smul_comm]; exact smul_mem _ r h₁

/-- Right ideal stability of `upperDualSpan c hτ μ`. -/
theorem mem_upperDualSpan_mul (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (a : A) {μ : Λ} {x : A} (hx : x ∈ upperDualSpan c hτ μ) :
    x * a ∈ upperDualSpan c hτ μ := by
  rw [upperDualSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨η, u, v⟩, hη, rfl⟩ := hm
    have hlt : μ < OrderDual.ofDual η := hη
    rw [dualCellBasis_apply_dual c hτ η u v]
    have h1 := upperDualSpan_anti c hτ hlt.le (dualCellElem_mul_sub_sum_mem c hτ a _ u v)
    have h2 : (∑ v' : M (OrderDual.ofDual η), c.cellRep (OrderDual.ofDual η) a v v' •
        dualCellElem c hτ (OrderDual.ofDual η) u v') ∈ upperDualSpan c hτ μ :=
      sum_mem fun v' _ ↦ smul_mem _ _ (dualCellElem_mem_upperDualSpan c hτ hlt u v')
    have hsum := add_mem h1 h2; rwa [sub_add_cancel] at hsum
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul r _ _ h₁ => rw [smul_mul_assoc]; exact smul_mem _ r h₁

/-- Left ideal stability of `geDualSpan c hτ μ`. -/
theorem mul_mem_geDualSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (a : A) {μ : Λ} {x : A} (hx : x ∈ geDualSpan c hτ μ) :
    a * x ∈ geDualSpan c hτ μ := by
  rw [geDualSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨η, u, v⟩, hη, rfl⟩ := hm
    have hle : μ ≤ OrderDual.ofDual η := hη
    rw [dualCellBasis_apply_dual c hτ η u v]
    have h1 := geDualSpan_anti c hτ hle
      (upperDualSpan_le_geDualSpan c hτ _ (mul_dualCellElem_sub_sum_mem c hτ a _ u v))
    have h2 : (∑ u' : M (OrderDual.ofDual η),
        c.cellRep (OrderDual.ofDual η) (c.antiInvolution a).unop u u' •
          dualCellElem c hτ (OrderDual.ofDual η) u' v) ∈ geDualSpan c hτ μ :=
      sum_mem fun u' _ ↦ smul_mem _ _ (dualCellElem_mem_geDualSpan c hτ hle u' v)
    have hsum := add_mem h1 h2; rwa [sub_add_cancel] at hsum
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul r _ _ h₁ => rw [mul_smul_comm]; exact smul_mem _ r h₁

/-- Right ideal stability of `geDualSpan c hτ μ`. -/
theorem mem_geDualSpan_mul (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (a : A) {μ : Λ} {x : A} (hx : x ∈ geDualSpan c hτ μ) :
    x * a ∈ geDualSpan c hτ μ := by
  rw [geDualSpan_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨⟨η, u, v⟩, hη, rfl⟩ := hm
    have hle : μ ≤ OrderDual.ofDual η := hη
    rw [dualCellBasis_apply_dual c hτ η u v]
    have h1 := geDualSpan_anti c hτ hle
      (upperDualSpan_le_geDualSpan c hτ _ (dualCellElem_mul_sub_sum_mem c hτ a _ u v))
    have h2 : (∑ v' : M (OrderDual.ofDual η), c.cellRep (OrderDual.ofDual η) a v v' •
        dualCellElem c hτ (OrderDual.ofDual η) u v') ∈ geDualSpan c hτ μ :=
      sum_mem fun v' _ ↦ smul_mem _ _ (dualCellElem_mem_geDualSpan c hτ hle u v')
    have hsum := add_mem h1 h2; rwa [sub_add_cancel] at hsum
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul r _ _ h₁ => rw [smul_mul_assoc]; exact smul_mem _ r h₁

/-- Anti-involution swap identity `i(D_{S, T}^μ) * C_{V, U}^μ = i(C_{U, V}^μ * D_{S, T}^μ)`. -/
theorem unop_antiInvolution_dualCellElem_mul_basis (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (s t u v : M μ) :
    (c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, v, u⟩ =
      (c.antiInvolution (c.basis ⟨μ, u, v⟩ * dualCellElem c hτ μ s t)).unop := by
  have hkill := mul_dualCellElem_eq_zero_of_mem_lowerSpan c hτ
    (c.unop_antiInvolution_basis_sub_mem_lowerSpan μ v u) s t
  rw [sub_mul, sub_eq_zero] at hkill
  calc (c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, v, u⟩
      = (c.antiInvolution ((c.antiInvolution (c.basis ⟨μ, v, u⟩)).unop *
          dualCellElem c hτ μ s t)).unop := by simp
    _ = (c.antiInvolution (c.basis ⟨μ, u, v⟩ * dualCellElem c hτ μ s t)).unop := by rw [hkill]

/-- Anti-involution congruence for `dualCellElem` over any commutative ring:
`i(D_{S, T}^μ) - τ(i(D_{S, T}^μ) * C_{S, T}^μ) • D_{T, S}^μ ∈ A_D(> μ)`. -/
theorem unop_antiInvolution_dualCellElem_sub_mem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (s t : M μ) :
    (c.antiInvolution (dualCellElem c hτ μ s t)).unop -
        τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩) •
          dualCellElem c hτ μ t s ∈ upperDualSpan c hτ μ := by
  rw [mem_upperDualSpan_iff]; intro η u v hnotlt
  rw [map_sub, Finsupp.sub_apply, dualCellBasis_repr_apply, dualCellBasis_repr_apply,
    smul_mul_assoc, map_smul, smul_eq_mul]
  by_cases hη : η = μ
  · subst hη; rw [apply_dualCellElem_mul_basis_same]
    by_cases huv : v = s ∧ u = t
    · rcases huv with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right huv, mul_zero, sub_zero]
      by_cases hvs : v = s
      · subst hvs
        have hut : t ≠ u := fun htu ↦ huv ⟨rfl, htu.symm⟩
        rw [hτ.apply_mul_comm]
        have hkill := dualCellElem_mul_eq_zero_of_mem_lowerSpan c hτ
          (c.unop_antiInvolution_basis_sub_mem_lowerSpan η v u) v t
        rw [mul_sub, sub_eq_zero] at hkill
        have hprod : c.basis ⟨η, v, u⟩ * (c.antiInvolution (dualCellElem c hτ η v t)).unop =
            (c.antiInvolution (dualCellElem c hτ η v t * c.basis ⟨η, u, v⟩)).unop := by
          calc c.basis ⟨η, v, u⟩ * (c.antiInvolution (dualCellElem c hτ η v t)).unop
              = (c.antiInvolution (dualCellElem c hτ η v t *
                  (c.antiInvolution (c.basis ⟨η, v, u⟩)).unop)).unop := by simp
            _ = (c.antiInvolution (dualCellElem c hτ η v t * c.basis ⟨η, u, v⟩)).unop := by
              rw [hkill]
        rw [hprod, dualCellElem_mul_basis_eq_zero_of_ne c hτ hut, map_zero, MulOpposite.unop_zero,
          map_zero]
      · rw [unop_antiInvolution_dualCellElem_mul_basis,
          basis_mul_dualCellElem_eq_zero_of_ne c hτ hvs, map_zero, MulOpposite.unop_zero, map_zero]
  · have hnotle : ¬ μ ≤ η := fun hle ↦ hnotlt (lt_of_le_of_ne hle (Ne.symm hη))
    have hinj := mul_dualCellElem_eq_zero_of_mem_upperSpan_of_not_le c hτ hnotle
      (c.unop_antiInvolution_mem_upperSpan (c.basis_mem_upperSpan_self η v u)) s t
    have hzero : (c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨η, v, u⟩ = 0 := by
      calc (c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨η, v, u⟩
          = (c.antiInvolution ((c.antiInvolution (c.basis ⟨η, v, u⟩)).unop *
              dualCellElem c hτ μ s t)).unop := by simp
        _ = 0 := by rw [hinj, map_zero, MulOpposite.unop_zero]
    rw [hzero, map_zero, apply_dualCellElem_mul_basis]; simp [hη]

/-- Dual cellular basis on `Λᵒᵈ` constructed from the diagonal trace condition
`τ(i(D_{S, T}^μ) * C_{S, T}^μ) = 1` for all `μ ∈ Λ` and `S, T ∈ M(μ)`. -/
noncomputable def dualCellularBasisOfScalarEqOne (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace)
    (hγ : ∀ (μ : Λ) (s t : M μ),
      τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩) = 1) :
    WeakCellularBasis R A (fun μ : Λᵒᵈ ↦ M (OrderDual.ofDual μ)) where
  basis := dualCellBasis c hτ
  antiInvolution := c.antiInvolution
  antiInvolution_involutive := c.antiInvolution_involutive
  unop_antiInvolution_basis_sub_mem μ s t := by
    have hspan : span R (dualCellBasis c hτ '' {i | i.1 < μ}) =
        upperDualSpan c hτ (OrderDual.ofDual μ) := by
      rw [upperDualSpan_def, OrderDual.toDual_ofDual]
    rw [hspan, dualCellBasis_apply_dual, dualCellBasis_apply_dual]
    have h := unop_antiInvolution_dualCellElem_sub_mem c hτ (OrderDual.ofDual μ) s t
    rwa [hγ (OrderDual.ofDual μ) s t, one_smul] at h
  exists_mul_basis a μ u :=
    ⟨fun u' ↦ c.cellRep (OrderDual.ofDual μ) (c.antiInvolution a).unop u u', fun v ↦ by
      have hspan : span R (dualCellBasis c hτ '' {i | i.1 < μ}) =
          upperDualSpan c hτ (OrderDual.ofDual μ) := by
        rw [upperDualSpan_def, OrderDual.toDual_ofDual]
      rw [hspan]
      simp only [dualCellBasis_apply_dual]
      exact mul_dualCellElem_sub_sum_mem c hτ a (OrderDual.ofDual μ) u v⟩

@[simp]
theorem dualCellularBasisOfScalarEqOne_basis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace)
    (hγ : ∀ (μ : Λ) (s t : M μ),
      τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩) = 1) :
    (dualCellularBasisOfScalarEqOne c hτ hγ).basis = dualCellBasis c hτ := by
  rfl

@[simp]
theorem dualCellularBasisOfScalarEqOne_antiInvolution (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace)
    (hγ : ∀ (μ : Λ) (s t : M μ),
      τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩) = 1) :
    (dualCellularBasisOfScalarEqOne c hτ hγ).antiInvolution = c.antiInvolution := by
  rfl

@[simp]
theorem dualCellularBasisOfScalarEqOne_lowerSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace)
    (hγ : ∀ (μ : Λ) (s t : M μ),
      τ ((c.antiInvolution (dualCellElem c hτ μ s t)).unop * c.basis ⟨μ, s, t⟩) = 1) (μ : Λ) :
    (dualCellularBasisOfScalarEqOne c hτ hγ).lowerSpan (OrderDual.toDual μ) =
      upperDualSpan c hτ μ := by
  rw [WeakCellularBasis.lowerSpan_def, dualCellularBasisOfScalarEqOne_basis, upperDualSpan_def]

/-- Graham's dual cellular basis over an arbitrary commutative ring when `∀ a, τ (i a) = τ a`. -/
noncomputable def dualCellularBasisOfInv (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (hinv : ∀ a : A, τ (c.antiInvolution a).unop = τ a) :
    WeakCellularBasis R A (fun μ : Λᵒᵈ ↦ M (OrderDual.ofDual μ)) :=
  dualCellularBasisOfScalarEqOne c hτ fun μ s t ↦ by
    rw [unop_antiInvolution_dualCellElem_mul_basis, hinv, apply_basis_mul_dualCellElem_same]; simp

@[simp]
theorem dualCellularBasisOfInv_basis (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (hinv : ∀ a : A, τ (c.antiInvolution a).unop = τ a) :
    (dualCellularBasisOfInv c hτ hinv).basis = dualCellBasis c hτ := by
  rfl

@[simp]
theorem dualCellularBasisOfInv_antiInvolution (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (hinv : ∀ a : A, τ (c.antiInvolution a).unop = τ a) :
    (dualCellularBasisOfInv c hτ hinv).antiInvolution = c.antiInvolution := by
  rfl

@[simp]
theorem dualCellularBasisOfInv_lowerSpan (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (hinv : ∀ a : A, τ (c.antiInvolution a).unop = τ a) (μ : Λ) :
    (dualCellularBasisOfInv c hτ hinv).lowerSpan (OrderDual.toDual μ) =
      upperDualSpan c hτ μ := by
  rw [WeakCellularBasis.lowerSpan_def, dualCellularBasisOfInv_basis, upperDualSpan_def]

end DualCellularity

section DualGramAndScalar

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [PartialOrder Λ] [Fintype Λ]
  [DecidableEq Λ] {M : Λ → Type*} [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]

/-- The dual Gram matrix `G'(μ) = (Ψ(T, U))_{T, U ∈ M(μ)}` defined over any commutative ring. -/
noncomputable def dualGramMatrix (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) : Matrix (M μ) (M μ) R :=
  Matrix.of fun t u ↦
    (dualCellBasis c hτ).repr (dualCellElem c hτ μ t t * dualCellElem c hτ μ u u)
      ⟨OrderDual.toDual μ, t, u⟩

theorem dualGramMatrix_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) :
    dualGramMatrix c hτ μ = Matrix.of fun t u ↦
      (dualCellBasis c hτ).repr (dualCellElem c hτ μ t t * dualCellElem c hτ μ u u)
        ⟨OrderDual.toDual μ, t, u⟩ := by
  rfl

@[simp, grind =]
theorem dualGramMatrix_apply (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (t u : M μ) :
    dualGramMatrix c hτ μ t u =
      (dualCellBasis c hτ).repr (dualCellElem c hτ μ t t * dualCellElem c hτ μ u u)
        ⟨OrderDual.toDual μ, t, u⟩ := by
  rfl

private theorem repr_sum_smul_dualCellElem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (f : M μ → R) (v x y : M μ) :
    (dualCellBasis c hτ).repr (∑ u' : M μ, f u' • dualCellElem c hτ μ u' v)
      ⟨OrderDual.toDual μ, x, y⟩ = if y = v then f x else 0 := by
  rw [dualCellBasis_repr_apply, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul, apply_dualCellElem_mul_basis_same]
  by_cases hyv : y = v <;> simp [hyv]

private theorem repr_sum_smul_dualCellElem_right (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (f : M μ → R) (u x y : M μ) :
    (dualCellBasis c hτ).repr (∑ v' : M μ, f v' • dualCellElem c hτ μ u v')
      ⟨OrderDual.toDual μ, x, y⟩ = if x = u then f y else 0 := by
  rw [dualCellBasis_repr_apply, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul, apply_dualCellElem_mul_basis_same]
  by_cases hxu : x = u <;> simp [hxu]

/-- Same-cell multiplication congruence `D_{S, T}^μ * D_{U, V}^μ - Ψ(T, U) • D_{S, V}^μ ∈ A_D(> μ)`
over any commutative ring. -/
theorem dualCellElem_mul_dualCellElem_sub_mem (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (μ : Λ) (s t u v : M μ) :
    dualCellElem c hτ μ s t * dualCellElem c hτ μ u v -
      dualGramMatrix c hτ μ t u • dualCellElem c hτ μ s v ∈ upperDualSpan c hτ μ := by
  have hL (s' t' u' v' x y : M μ) :
      (dualCellBasis c hτ).repr (dualCellElem c hτ μ s' t' * dualCellElem c hτ μ u' v')
        ⟨OrderDual.toDual μ, x, y⟩ =
        if y = v' then c.cellRep μ (c.antiInvolution (dualCellElem c hτ μ s' t')).unop u' x
        else 0 := by
    rw [repr_eq_of_sub_mem_upperDualSpan c hτ
      (mul_dualCellElem_sub_sum_mem c hτ (dualCellElem c hτ μ s' t') μ u' v') x y,
      repr_sum_smul_dualCellElem]
  have hR (s' t' u' v' x y : M μ) :
      (dualCellBasis c hτ).repr (dualCellElem c hτ μ s' t' * dualCellElem c hτ μ u' v')
        ⟨OrderDual.toDual μ, x, y⟩ =
        if x = s' then c.cellRep μ (dualCellElem c hτ μ u' v') t' y else 0 := by
    rw [repr_eq_of_sub_mem_upperDualSpan c hτ
      (dualCellElem_mul_sub_sum_mem c hτ (dualCellElem c hτ μ u' v') μ s' t') x y,
      repr_sum_smul_dualCellElem_right]
  have hcoeff (x : M μ) :
      c.cellRep μ (c.antiInvolution (dualCellElem c hτ μ s t)).unop u x =
        if x = s then dualGramMatrix c hτ μ t u else 0 := by
    have h1 := (hL s t u v x v).symm.trans (hR s t u v x v); rw [ite_eq_left rfl] at h1; rw [h1]
    by_cases hxs : x = s
    · subst hxs
      have h2 := (hL x t u v x v).symm.trans (hR x t u v x v)
      have h3 := (hL x t u u x u).symm.trans (hR x t u u x u)
      rw [ite_eq_left rfl, ite_eq_left rfl] at h2 h3
      rw [ite_eq_left rfl, ite_eq_left rfl, dualGramMatrix_apply, hR t t u u t u,
        ite_eq_left rfl, ← h3, h2]
    · simp [hxs]
  simpa [hcoeff] using mul_dualCellElem_sub_sum_mem c hτ (dualCellElem c hτ μ s t) μ u v

/-- General alternating four-fold product formula over any commutative ring:
`C_{S, T}^λ D_{T, U}^λ C_{U, W}^λ D_{V, P}^λ =
  (∑_Y Φ(Y, W) Ψ(Y, V)) • (C_{S, T}^λ D_{T, P}^λ)`. -/
theorem basis_mul_dualCellElem_mul_basis_mul_dualCellElem_gen (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t u w v p : M lam) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t u * c.basis ⟨lam, u, w⟩ *
        dualCellElem c hτ lam v p =
      (∑ y : M lam, c.gramMatrix lam y w * dualGramMatrix c hτ lam y v) •
        (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t p) := by
  have htriple : c.basis ⟨lam, s, t⟩ * (dualCellElem c hτ lam t u * c.basis ⟨lam, u, w⟩) =
      ∑ y : M lam, c.gramMatrix lam y w • (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t y) := by
    rw [dualCellElem_mul_basis, Finset.mul_sum, Finset.sum_eq_single lam]
    · rw [Finset.mul_sum, Finset.sum_eq_single t]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_smul_comm, structConst_def, c.repr_mul_basis, ite_eq_left rfl, c.cellRep_basis,
          ite_eq_left rfl, c.gramMatrix_symm lam w y]
      · intro x _ hxt; rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun y _ ↦ by
          rw [mul_smul_comm, basis_mul_dualCellElem_eq_zero_of_ne c hτ hxt.symm, smul_zero]
      · exact fun ht ↦ absurd (Finset.mem_univ t) ht
    · intro eps _ heps; rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hle : eps ≤ lam
      · have hnotle : ¬ lam ≤ eps := not_le_of_gt (lt_of_le_of_ne hle heps)
        have hmem := c.mul_mem_upperSpan (c.basis ⟨lam, u, w⟩) (c.basis_mem_upperSpan_self eps y x)
        rw [structConst_def, c.mem_upperSpan_iff.mp hmem ⟨lam, u, t⟩ hnotle, zero_smul, mul_zero]
      · rw [mul_smul_comm, basis_mul_dualCellElem_eq_zero_of_not_le c hτ s t x y hle, smul_zero]
    · exact fun hlam ↦ absurd (Finset.mem_univ lam) hlam
  rw [mul_assoc (c.basis ⟨lam, s, t⟩), htriple, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  have hkill := basis_mul_eq_zero_of_mem_upperDualSpan c hτ s t
    (dualCellElem_mul_dualCellElem_sub_mem c hτ lam t y v p)
  rw [mul_sub, sub_eq_zero, mul_smul_comm] at hkill; rw [hkill, smul_smul]

/-- Alternating four-fold product formula over any commutative ring:
`C_{S, T}^λ D_{T, U}^λ C_{U, V}^λ D_{V, P}^λ =
  (∑_Y Φ(Y, V) Ψ(Y, V)) • (C_{S, T}^λ D_{T, P}^λ)`. -/
theorem basis_mul_dualCellElem_mul_basis_mul_dualCellElem (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) (s t u v p : M lam) :
    c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t u * c.basis ⟨lam, u, v⟩ *
        dualCellElem c hτ lam v p =
      (∑ y : M lam, c.gramMatrix lam y v * dualGramMatrix c hτ lam y v) •
        (c.basis ⟨lam, s, t⟩ * dualCellElem c hτ lam t p) :=
  basis_mul_dualCellElem_mul_basis_mul_dualCellElem_gen c hτ lam s t u v v p

/-- The cell scalar `k_{λ, τ} = ∑_{X ∈ M(λ)} Φ(X, V) Ψ(X, V)` for `V ∈ M(λ)` (`0` if empty). -/
noncomputable def cellScalar (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) : R :=
  @dite _ (Nonempty (M lam)) (Classical.propDecidable _)
    (fun h ↦ ∑ x : M lam, c.gramMatrix lam x h.some * dualGramMatrix c hτ lam x h.some)
    (fun _ ↦ 0)

theorem cellScalar_def (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    cellScalar c hτ lam =
      @dite _ (Nonempty (M lam)) (Classical.propDecidable _)
        (fun h ↦ ∑ x : M lam, c.gramMatrix lam x h.some * dualGramMatrix c hτ lam x h.some)
        (fun _ ↦ 0) := by
  rfl

/-- Independence of `cellScalar c hτ lam` from the chosen index `v ∈ M(λ)`. -/
theorem cellScalar_eq_sum (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (v : M lam) :
    cellScalar c hτ lam = ∑ x : M lam, c.gramMatrix lam x v * dualGramMatrix c hτ lam x v := by
  have hne : Nonempty (M lam) := ⟨v⟩
  rw [cellScalar_def]
  split_ifs
  have hprod : c.basis ⟨lam, v, v⟩ * dualCellElem c hτ lam v v * c.basis ⟨lam, v, hne.some⟩ *
        dualCellElem c hτ lam hne.some v =
      c.basis ⟨lam, v, v⟩ * dualCellElem c hτ lam v v * c.basis ⟨lam, v, v⟩ *
        dualCellElem c hτ lam v v := by
    rw [mul_assoc (_ * _), mul_assoc (_ * _),
      basis_mul_dualCellElem_indep c hτ lam v hne.some v v]
  rw [basis_mul_dualCellElem_mul_basis_mul_dualCellElem,
    basis_mul_dualCellElem_mul_basis_mul_dualCellElem] at hprod
  have ht := congr_arg τ hprod
  simp only [map_smul, smul_eq_mul, apply_basis_mul_dualCellElem_same, and_self, ite_true,
    mul_one] at ht
  exact ht

/-- Matrix product relation `G(λ) * G'(λ) = k_{λ, τ} • 1` over any commutative ring. -/
theorem gramMatrix_mul_dualGramMatrix (c : WeakCellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetricPerfTrace) (lam : Λ) :
    c.gramMatrix lam * dualGramMatrix c hτ lam =
      cellScalar c hτ lam • (1 : Matrix (M lam) (M lam) R) := by
  ext u v
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    show (∑ y : M lam, c.gramMatrix lam u y * dualGramMatrix c hτ lam y v) =
      ∑ y : M lam, c.gramMatrix lam y u * dualGramMatrix c hτ lam y v from
      Finset.sum_congr rfl fun y _ ↦ by rw [c.gramMatrix_symm lam u y]]
  by_cases huv : u = v
  · subst huv; rw [Matrix.one_apply_eq, mul_one, ← cellScalar_eq_sum c hτ u]
  · rw [Matrix.one_apply_ne huv, mul_zero]
    have h0 : c.basis ⟨lam, u, u⟩ * dualCellElem c hτ lam u u * c.basis ⟨lam, u, u⟩ *
        dualCellElem c hτ lam v u = 0 := by
      rw [mul_assoc (_ * _), basis_mul_dualCellElem_eq_zero_of_ne c hτ huv, mul_zero]
    rw [basis_mul_dualCellElem_mul_basis_mul_dualCellElem_gen] at h0
    simpa using congr_arg τ h0

/-- Over an integral domain `R`, if `rad λ ≠ 0`, then `k_{λ, τ} = 0`. -/
theorem cellScalar_eq_zero_of_cellRadical_ne_bot [IsDomain R] (c : WeakCellularBasis R A M)
    {τ : A →ₗ[R] R} (hτ : τ.IsSymmetricPerfTrace) {lam : Λ} (h : c.cellRadical lam ≠ ⊥) :
    cellScalar c hτ lam = 0 := by
  have hex : ∃ x ∈ c.cellRadical lam, x ≠ 0 := by
    by_contra hall; push Not at hall; exact h (eq_bot_iff.mpr fun x hx ↦ hall x hx)
  obtain ⟨x, hx_rad, hx_ne⟩ := hex
  let w : M lam → R := c.cellModuleEquiv lam x
  obtain ⟨u, hu⟩ : ∃ u : M lam, w u ≠ 0 :=
    Function.ne_iff.mp fun hw0 ↦
      hx_ne ((c.cellModuleEquiv lam).injective (hw0.trans (map_zero _).symm))
  have hwG : w ᵥ* c.gramMatrix lam = 0 := by
    ext y
    have hy0 := (c.mem_cellRadical lam x).mp hx_rad (c.cellBasis lam y)
    rw [c.cellForm_apply, c.cellModuleEquiv_cellBasis, Matrix.mulVec_single_one] at hy0
    simpa [Matrix.vecMul, dotProduct, w] using hy0
  have hsc : cellScalar c hτ lam * w u = 0 := by
    calc cellScalar c hτ lam * w u
        = (w ᵥ* (cellScalar c hτ lam • (1 : Matrix (M lam) (M lam) R))) u := by
          rw [Matrix.vecMul_smul, Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul]
      _ = ((w ᵥ* c.gramMatrix lam) ᵥ* dualGramMatrix c hτ lam) u := by
        rw [← gramMatrix_mul_dualGramMatrix, Matrix.vecMul_vecMul]
      _ = 0 := by rw [hwG, Matrix.zero_vecMul, Pi.zero_apply]
  exact (mul_eq_zero.mp hsc).resolve_right hu

end DualGramAndScalar

end Papers.arxiv_0911_3524
