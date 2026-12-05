module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Cellular.Graded
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SymmetrizingTrace

/-!
# Symmetric Cellular Algebras, Dual Cellular Bases, and Cell Central Generators

Core definitions, bilinear-form bridge, cellular structure constants, the eight dual-cellular
multiplication identities of Lemma 3.1 (`\label{corc1}`), and the cellular central elements
$x_\lambda$, $x_\lambda'$ and spans $L(A)$, $L(A)'$ for Yanbo Li, *Centers of symmetric cellular
algebras* (`arXiv:0911.4576v1`).

## Main declarations

* `Papers.«arxiv-0911.4576».isSymmetrizingTrace_flip_one_iff_isUnit_det`: Section 2 equivalence
  between associative symmetric bilinear forms with invertible Gram matrix and symmetrizing traces.
* `Papers.«arxiv-0911.4576».higmanLinearMap_mem_center`,
  `Papers.«arxiv-0911.4576».mem_higmanIdeal_iff_exists`: Proposition 2.3 (lines 168–182),
  centrality of $\sum_i D_i a a_i$ and membership in the Higman ideal
  $H(A) \trianglelefteq Z(A)$.
* `Papers.«arxiv-0911.4576».cellularDualBasis`,
  `Papers.«arxiv-0911.4576».cellularStructConst`: dual basis $D_{S,T}^\lambda$ of a cellular basis
  under a symmetrizing trace $\tau$, and cellular multiplication structure constants.
* `Papers.«arxiv-0911.4576».cellularDualBasis_mul_basis_eq_sum`,
  `Papers.«arxiv-0911.4576».basis_mul_cellularDualBasis_eq_sum`,
  `Papers.«arxiv-0911.4576».basis_mul_cellularDualBasis_eq_of_left`,
  `Papers.«arxiv-0911.4576».cellularDualBasis_mul_basis_eq_of_right`,
  `Papers.«arxiv-0911.4576».basis_mul_cellularDualBasis_eq_zero_of_ne`,
  `Papers.«arxiv-0911.4576».cellularDualBasis_mul_basis_eq_zero_of_ne`,
  `Papers.«arxiv-0911.4576».basis_mul_cellularDualBasis_eq_zero_of_not_le`,
  `Papers.«arxiv-0911.4576».cellularDualBasis_mul_basis_eq_zero_of_not_le`: Lemma 3.1 (1)–(8).
* `Papers.«arxiv-0911.4576».cellCenterElem`, `Papers.«arxiv-0911.4576».cellCenterSubmodule`,
  `Papers.«arxiv-0911.4576».dualCellCenterElem`, `Papers.«arxiv-0911.4576».dualCellCenterSubmodule`:
  the elements $x_\lambda = \sum_{S \in M(\lambda)} C_{S,T}^\lambda D_{S,T}^\lambda$,
  $x_\lambda' = \sum_{T \in M(\lambda)} D_{S,T}^\lambda C_{S,T}^\lambda$, and $R$-submodules
  $L(A), L(A)' \le A$.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 2, Definition 2.1 (lines 136–148): `isSymmetrizingTrace_flip_one_iff_isUnit_det`
    (together with `LinearMap.IsSymmetrizingTrace` in
    `PaperLib.RepresentationTheory.AlgebraRepresentation.SymmetrizingTrace`).
  * Section 2, Proposition 2.3 (lines 168–182): `higmanLinearMap_mem_center`,
    `mem_higmanIdeal_iff_exists`, `higmanIdeal_eq_of_isSymmetrizingTrace` (recalled from
    `PaperLib.RepresentationTheory.AlgebraRepresentation.SymmetrizingTrace`).
  * Section 2, Lemma 2.2 (`\label{lmp1}`, lines 157–161), Proposition 2.4 (`\label{propp}`,
    lines 185–192), Definitions 2.5–2.6 (`\label{dfgl1}`, `\label{dfgl2}`, lines 198–246),
    Theorem 2.7 (lines 249–257): reused directly from
    `TauCeti.Algebra.Cellular.{Basic,CellModule}`,
    `PaperLib.Algebra.Cellular.SimpleClassification`, and
    `PaperLib.RepresentationTheory.AlgebraRepresentation.SymmetrizingTrace`.
  * Section 3, dual basis and structure constants (lines 266–277): `cellularDualBasis`,
    `apply_basis_mul_cellularDualBasis`, `cellularStructConst`,
    `basis_mul_basis_eq_sum_cellularStructConst`.
  * Section 3, Lemma 3.1 (`\label{corc1}`, lines 280–296):
    `cellularDualBasis_mul_basis_eq_sum` through `cellularDualBasis_mul_basis_eq_zero_of_not_le`.
  * Section 3, definitions of $x_\lambda, L(A), x_\lambda', L(A)'$ (lines 303–306, 480–484):
    `cellCenterElem`, `cellCenterSubmodule`, `dualCellCenterElem`, `dualCellCenterSubmodule`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti

/-! ### 1. Section 2 Bilinear-Form Bridge -/

section BilinBridge

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]

/-- For a finite $R$-basis $b$ of an $R$-algebra $A$ and an associative $R$-bilinear form
$f : A \times A \to R$ ($f(x y, z) = f(x, y z)$), the induced trace functional
$\tau(a) = f(a, 1)$ (`f.flip 1`) is a symmetrizing trace if and only if $f$ is symmetric and the
Gram matrix $(f(b_i, b_j))$ has invertible determinant in $R$. -/
theorem isSymmetrizingTrace_flip_one_iff_isUnit_det [DecidableEq ι] (b : Basis ι R A)
    (f : LinearMap.BilinForm R A) (hassoc : ∀ x y z : A, f (x * y) z = f x (y * z)) :
    (f.flip 1).IsSymmetrizingTrace ↔
      f.IsSymm ∧ IsUnit (LinearMap.BilinForm.toMatrix b f).det := by
  rw [LinearMap.isSymmetrizingTrace_iff_isUnit_det b (f.flip 1),
    ← LinearMap.BilinForm.eq_mul_compr₂_flip_one hassoc,
    LinearMap.BilinForm.isSymm_iff_flip_one_mul_comm hassoc]

/-- **Lemma 2.2 (`\label{lmp1}`)**: Structure-constant expansion $a_i D_j = \sum_k r_{kij} D_k$. -/
theorem basis_mul_dualBasis_eq_sum {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (b : Basis ι R A) (i j : ι) :
    b i * hτ.dualBasis b j = ∑ k : ι, b.repr (b k * b i) j • hτ.dualBasis b k :=
  hτ.self_mul_dualBasis_eq_sum b i j

/-- **Lemma 2.2 (`\label{lmp1}`)**: Structure-constant expansion $D_i a_j = \sum_k r_{jki} D_k$. -/
theorem dualBasis_mul_basis_eq_sum {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (b : Basis ι R A) (i j : ι) :
    hτ.dualBasis b i * b j = ∑ k : ι, b.repr (b j * b k) i • hτ.dualBasis b k :=
  hτ.dualBasis_mul_self_eq_sum b i j

/-- **Proposition 2.3**: The Higman ideal $H(A) \trianglelefteq Z(A)$ is independent of the choice
of basis and symmetrizing trace. -/
theorem higmanIdeal_eq_of_isSymmetrizingTrace {κ : Type*} [Fintype κ]
    {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace) (hτ' : τ'.IsSymmetrizingTrace)
    (b : Basis ι R A) (b' : Basis κ R A) :
    hτ.higmanIdeal b = hτ'.higmanIdeal b' :=
  hτ.higmanIdeal_eq_of_basis_of_trace hτ' b b'

/-- **Proposition 2.3**: For any $a \in A$, the Higman sum $\sum_i D_i a a_i$ lies in the
center $Z(A)$. -/
theorem higmanLinearMap_mem_center {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (b : Basis ι R A) (a : A) :
    hτ.higmanLinearMap b a ∈ Subalgebra.center R A :=
  hτ.higmanLinearMap_mem_center b a

/-- **Proposition 2.3**: The Higman ideal $H(A) = \{\sum_i D_i a a_i \mid a \in A\}$ is an ideal
of $Z(A)$ characterizing elements of the form $\sum_i D_i a a_i$. -/
theorem mem_higmanIdeal_iff_exists {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (b : Basis ι R A) {z : Subalgebra.center R A} :
    z ∈ hτ.higmanIdeal b ↔ ∃ a : A, ∑ i : ι, hτ.dualBasis b i * a * b i = (z : A) :=
  hτ.mem_higmanIdeal_iff b

/-- **Proposition 2.4 (`\label{propp}`)**: Change-of-trace dual basis formula
$D_i' = \sum_j \tau(a_j D_i') D_j$. -/
theorem dualBasis_eq_sum_apply_mul {τ τ' : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (hτ' : τ'.IsSymmetrizingTrace) (b : Basis ι R A) (i : ι) :
    hτ'.dualBasis b i = ∑ j : ι, τ (b j * hτ'.dualBasis b i) • hτ.dualBasis b j :=
  hτ.dualBasis_eq_sum_apply_mul hτ' b i

end BilinBridge

/-! ### 2. Cellular Structure Constants and Dual Cellular Basis -/

section CellularStructConst

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Structure constants $r_{(S,T,\mu),(U,V,\nu),(X,Y,\varepsilon)}$ of a cellular basis
`c : CellularBasis R A M`, defined as the $(\varepsilon, X, Y)$-coordinate of
$C_{S,T}^\mu C_{U,V}^\nu$. -/
noncomputable def cellularStructConst (c : CellularBasis R A M)
    (μ : Λ) (S T : M μ) (ν : Λ) (U V : M ν) (ε : Λ) (X Y : M ε) : R :=
  c.basis.repr (c.basis ⟨μ, S, T⟩ * c.basis ⟨ν, U, V⟩) ⟨ε, X, Y⟩

theorem cellularStructConst_def (c : CellularBasis R A M)
    (μ : Λ) (S T : M μ) (ν : Λ) (U V : M ν) (ε : Λ) (X Y : M ε) :
    cellularStructConst c μ S T ν U V ε X Y =
      c.basis.repr (c.basis ⟨μ, S, T⟩ * c.basis ⟨ν, U, V⟩) ⟨ε, X, Y⟩ := (rfl)

/-- Expansion of the product $C_{S,T}^\mu C_{U,V}^\nu$ in the cellular basis over a finite cell
poset $\Lambda$. -/
theorem basis_mul_basis_eq_sum_cellularStructConst [Fintype Λ] (c : CellularBasis R A M)
    (μ : Λ) (S T : M μ) (ν : Λ) (U V : M ν) :
    c.basis ⟨μ, S, T⟩ * c.basis ⟨ν, U, V⟩ =
      ∑ ε : Λ, ∑ X : M ε, ∑ Y : M ε,
        cellularStructConst c μ S T ν U V ε X Y • c.basis ⟨ε, X, Y⟩ := by
  conv_lhs => rw [← c.basis.sum_repr (c.basis ⟨μ, S, T⟩ * c.basis ⟨ν, U, V⟩)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Right-ideal vanishing of cellular structure constants: if $\varepsilon \not\le \mu$, then
$r_{(S,T,\mu),(U,V,\nu),(X,Y,\varepsilon)} = 0$. -/
theorem cellularStructConst_eq_zero_of_not_le_left (c : CellularBasis R A M)
    {μ ν ε : Λ} (h : ¬ ε ≤ μ) (S T : M μ) (U V : M ν) (X Y : M ε) :
    cellularStructConst c μ S T ν U V ε X Y = 0 :=
  (c.mem_upperSpan_iff.mp
    (c.mem_upperSpan_mul (c.basis ⟨ν, U, V⟩) (c.basis_mem_upperSpan_self μ S T))) ⟨ε, X, Y⟩ h

/-- Left-ideal vanishing of cellular structure constants: if $\varepsilon \not\le \nu$, then
$r_{(S,T,\mu),(U,V,\nu),(X,Y,\varepsilon)} = 0$. -/
theorem cellularStructConst_eq_zero_of_not_le_right (c : CellularBasis R A M)
    {μ ν ε : Λ} (h : ¬ ε ≤ ν) (S T : M μ) (U V : M ν) (X Y : M ε) :
    cellularStructConst c μ S T ν U V ε X Y = 0 :=
  (c.mem_upperSpan_iff.mp
    (c.mul_mem_upperSpan (c.basis ⟨μ, S, T⟩) (c.basis_mem_upperSpan_self ν U V))) ⟨ε, X, Y⟩ h

/-- Top-cell left-multiplication rule for cellular structure constants at $\varepsilon = \nu$:
$r_{(S,T,\mu),(U,V,\nu),(X,Y,\nu)}$ equals $\rho_\nu(C_{S,T}^\mu)_{X, U}$ when $Y = V$ and $0$
otherwise. -/
theorem cellularStructConst_same_right [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)
    (μ : Λ) (S T : M μ) (ν : Λ) (U V X Y : M ν) :
    cellularStructConst c μ S T ν U V ν X Y =
      if Y = V then c.cellRep ν (c.basis ⟨μ, S, T⟩) X U else 0 :=
  c.repr_mul_basis (c.basis ⟨μ, S, T⟩) ν U V X Y

private lemma repr_unop_antiInvolution (c : CellularBasis R A M) (x : A) (μ : Λ) (S T : M μ) :
    c.basis.repr (c.antiInvolution x).unop ⟨μ, S, T⟩ = c.basis.repr x ⟨μ, T, S⟩ := by
  classical
  let e : (Σ ν, M ν × M ν) ≃ (Σ ν, M ν × M ν) :=
    { toFun := fun i ↦ ⟨i.1, i.2.2, i.2.1⟩
      invFun := fun i ↦ ⟨i.1, i.2.2, i.2.1⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hx : x = ∑ i ∈ (c.basis.repr x).support, c.basis.repr x i • c.basis i := by
    have h1 := (c.basis.linearCombination_repr x).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at h1
  have hanti : (c.antiInvolution x).unop =
      ∑ i ∈ (c.basis.repr x).support, c.basis.repr x i • c.basis (e i) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    change (MulOpposite.opLinearEquiv R).symm
      (∑ x_1 ∈ (c.basis.repr x).support, c.antiInvolution (c.basis.repr x x_1 • c.basis x_1)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun ⟨ν, u, v⟩ _ ↦ ?_
    change (c.antiInvolution (c.basis.repr x ⟨ν, u, v⟩ • c.basis ⟨ν, u, v⟩)).unop = _
    rw [map_smul, MulOpposite.unop_smul, c.unop_antiInvolution_basis]
    rfl
  rw [hanti, map_sum, Finset.sum_apply']
  simp only [map_smul, c.basis.repr_self, Finsupp.coe_smul, Pi.smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_boole]
  by_cases hmem : (⟨μ, T, S⟩ : Σ ν, M ν × M ν) ∈ (c.basis.repr x).support
  · rw [Finset.sum_eq_single ⟨μ, T, S⟩]
    · simp [e]
    · intro i _ hi
      rw [ite_eq_right_iff]
      intro heq
      exact absurd (e.injective heq) hi
    · exact fun hnot ↦ absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
    intro i hi
    rw [ite_eq_right_iff]
    intro heq
    have : i = ⟨μ, T, S⟩ := e.injective heq
    subst this
    exact absurd hi hmem

/-- Top-cell right-multiplication rule for cellular structure constants at $\varepsilon = \mu$:
$r_{(S,T,\mu),(U,V,\nu),(X,Y,\mu)}$ equals $\rho_\mu((C_{U,V}^\nu)^*)_{Y, T}$ when $X = S$ and $0$
otherwise. -/
theorem cellularStructConst_same_left [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)
    (μ : Λ) (S T X Y : M μ) (ν : Λ) (U V : M ν) :
    cellularStructConst c μ S T ν U V μ X Y =
      if X = S then c.cellRep μ (c.antiInvolution (c.basis ⟨ν, U, V⟩)).unop Y T else 0 := by
  rw [cellularStructConst_def, ← repr_unop_antiInvolution]
  have hmul : (c.antiInvolution (c.basis ⟨μ, S, T⟩ * c.basis ⟨ν, U, V⟩)).unop =
      (c.antiInvolution (c.basis ⟨ν, U, V⟩)).unop * c.basis ⟨μ, T, S⟩ := by
    rw [map_mul, MulOpposite.unop_mul, c.unop_antiInvolution_basis μ S T]
  rw [hmul, c.repr_mul_basis]

/-- Same-cell Gram-matrix formula for cellular structure constants at $\mu = \nu = \varepsilon$:
$r_{(S,T,\mu),(U,V,\mu),(X,Y,\mu)}$ equals $\Phi_\mu(T, U)$ when $X = S$ and $Y = V$, and $0$
otherwise. -/
theorem cellularStructConst_diag [∀ μ, DecidableEq (M μ)] (c : CellularBasis R A M)
    (μ : Λ) (S T U V X Y : M μ) :
    cellularStructConst c μ S T μ U V μ X Y =
      if X = S ∧ Y = V then c.gramMatrix μ T U else 0 := by
  rw [cellularStructConst_same_right, c.cellRep_basis]
  by_cases hX : X = S <;> by_cases hY : Y = V <;> simp [hX, hY]

end CellularStructConst

/-! ### 3. Dual Cellular Basis and Lemma 3.1 (`\label{corc1}`) -/

section DualCellularBasis

variable {R A Λ : Type*} [CommRing R] [Ring A] [Algebra R A] [Preorder Λ] [Fintype Λ]
  {M : Λ → Type*} [∀ μ, Fintype (M μ)]

/-- Dual basis $\{D_{S,T}^\mu \mid \mu \in \Lambda,\, S, T \in M(\mu)\}$ of a cellular basis `c`
determined by a symmetrizing trace $\tau$. -/
noncomputable def cellularDualBasis (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) : Basis (Σ μ, M μ × M μ) R A :=
  hτ.dualBasis c.basis

theorem cellularDualBasis_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    cellularDualBasis c hτ = hτ.dualBasis c.basis := (rfl)

@[simp, grind =]
theorem apply_basis_mul_cellularDualBasis [DecidableEq Λ] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (i j : Σ μ, M μ × M μ) :
    τ (c.basis i * cellularDualBasis c hτ j) = if i = j then 1 else 0 :=
  hτ.apply_self_mul_dualBasis c.basis i j

@[simp, grind =]
theorem apply_cellularDualBasis_mul_basis [DecidableEq Λ] [∀ μ, DecidableEq (M μ)]
    (c : CellularBasis R A M) {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)
    (j i : Σ μ, M μ × M μ) :
    τ (cellularDualBasis c hτ j * c.basis i) = if i = j then 1 else 0 :=
  hτ.apply_dualBasis_mul_self c.basis j i

@[simp, grind =]
theorem cellularDualBasis_repr_apply (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (x : A) (i : Σ μ, M μ × M μ) :
    (cellularDualBasis c hτ).repr x i = τ (x * c.basis i) :=
  hτ.dualBasis_repr c.basis x i

/-- Lemma 3.1(1) (`\label{corc1}`): expansion of $D_{U,V}^\nu C_{S,T}^\mu$ in the dual cellular
basis. -/
theorem cellularDualBasis_mul_basis_eq_sum (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S T : M μ) (ν : Λ) (U V : M ν) :
    cellularDualBasis c hτ ⟨ν, U, V⟩ * c.basis ⟨μ, S, T⟩ =
      ∑ ε : Λ, ∑ X : M ε, ∑ Y : M ε,
        cellularStructConst c μ S T ε X Y ν U V • cellularDualBasis c hτ ⟨ε, X, Y⟩ := by
  rw [cellularDualBasis_def, hτ.dualBasis_mul_self_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Lemma 3.1(2) (`\label{corc1}`): expansion of $C_{S,T}^\mu D_{U,V}^\nu$ in the dual cellular
basis. -/
theorem basis_mul_cellularDualBasis_eq_sum (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S T : M μ) (ν : Λ) (U V : M ν) :
    c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨ν, U, V⟩ =
      ∑ ε : Λ, ∑ X : M ε, ∑ Y : M ε,
        cellularStructConst c ε X Y μ S T ν U V • cellularDualBasis c hτ ⟨ε, X, Y⟩ := by
  rw [cellularDualBasis_def, hτ.self_mul_dualBasis_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Lemma 3.1(3) (`\label{corc1}`): $C_{S,T}^\mu D_{S,T}^\mu = C_{S,P}^\mu D_{S,P}^\mu$ is
independent of the right index $T \in M(\mu)$. -/
theorem basis_mul_cellularDualBasis_eq_of_left (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S T P : M μ) :
    c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩ =
      c.basis ⟨μ, S, P⟩ * cellularDualBasis c hτ ⟨μ, S, P⟩ := by
  classical
  rw [basis_mul_cellularDualBasis_eq_sum, basis_mul_cellularDualBasis_eq_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun X _ ↦
    Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [cellularStructConst_same_right, cellularStructConst_same_right, ite_eq_left rfl,
    ite_eq_left rfl]

/-- Lemma 3.1(4) (`\label{corc1}`): $D_{S,T}^\mu C_{S,T}^\mu = D_{P,T}^\mu C_{P,T}^\mu$ is
independent of the left index $S \in M(\mu)$. -/
theorem cellularDualBasis_mul_basis_eq_of_right (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S T P : M μ) :
    cellularDualBasis c hτ ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩ =
      cellularDualBasis c hτ ⟨μ, P, T⟩ * c.basis ⟨μ, P, T⟩ := by
  classical
  rw [cellularDualBasis_mul_basis_eq_sum, cellularDualBasis_mul_basis_eq_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun X _ ↦
    Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [cellularStructConst_same_left, cellularStructConst_same_left, ite_eq_left rfl,
    ite_eq_left rfl]

/-- Lemma 3.1(5) (`\label{corc1}`): $C_{S,T}^\mu D_{P,Q}^\mu = 0$ whenever $T \ne Q$. -/
theorem basis_mul_cellularDualBasis_eq_zero_of_ne (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S T P Q : M μ) (hTQ : T ≠ Q) :
    c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, P, Q⟩ = 0 := by
  classical
  rw [basis_mul_cellularDualBasis_eq_sum]
  refine Finset.sum_eq_zero fun ε _ ↦ Finset.sum_eq_zero fun X _ ↦
    Finset.sum_eq_zero fun Y _ ↦ ?_
  rw [cellularStructConst_same_right, ite_eq_right hTQ.symm, zero_smul]

/-- Lemma 3.1(6) (`\label{corc1}`): $D_{P,Q}^\mu C_{S,T}^\mu = 0$ whenever $P \ne S$. -/
theorem cellularDualBasis_mul_basis_eq_zero_of_ne (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S T P Q : M μ) (hPS : P ≠ S) :
    cellularDualBasis c hτ ⟨μ, P, Q⟩ * c.basis ⟨μ, S, T⟩ = 0 := by
  classical
  rw [cellularDualBasis_mul_basis_eq_sum]
  refine Finset.sum_eq_zero fun ε _ ↦ Finset.sum_eq_zero fun X _ ↦
    Finset.sum_eq_zero fun Y _ ↦ ?_
  rw [cellularStructConst_same_left, ite_eq_right hPS, zero_smul]

/-- Lemma 3.1(7) (`\label{corc1}`): $C_{S,T}^\mu D_{U,V}^\nu = 0$ whenever $\nu \not\le \mu$. -/
theorem basis_mul_cellularDualBasis_eq_zero_of_not_le (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {μ ν : Λ} (S T : M μ) (U V : M ν) (h : ¬ ν ≤ μ) :
    c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨ν, U, V⟩ = 0 := by
  rw [basis_mul_cellularDualBasis_eq_sum]
  refine Finset.sum_eq_zero fun ε _ ↦ Finset.sum_eq_zero fun X _ ↦
    Finset.sum_eq_zero fun Y _ ↦ ?_
  rw [cellularStructConst_eq_zero_of_not_le_right c h, zero_smul]

/-- Lemma 3.1(8) (`\label{corc1}`): $D_{U,V}^\nu C_{S,T}^\mu = 0$ whenever $\nu \not\le \mu$. -/
theorem cellularDualBasis_mul_basis_eq_zero_of_not_le (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {μ ν : Λ} (S T : M μ) (U V : M ν) (h : ¬ ν ≤ μ) :
    cellularDualBasis c hτ ⟨ν, U, V⟩ * c.basis ⟨μ, S, T⟩ = 0 := by
  rw [cellularDualBasis_mul_basis_eq_sum]
  refine Finset.sum_eq_zero fun ε _ ↦ Finset.sum_eq_zero fun X _ ↦
    Finset.sum_eq_zero fun Y _ ↦ ?_
  rw [cellularStructConst_eq_zero_of_not_le_left c h, zero_smul]

/-! ### 4. Cellular Central Elements $x_\lambda$, $x_\lambda'$ and Spans $L(A)$, $L(A)'$ -/

/-- The cellular central element $x_\mu = \sum_{S \in M(\mu)} C_{S,T}^\mu D_{S,T}^\mu$ associated
to a cell $\mu \in \Lambda$ (independent of $T \in M(\mu)$ by Lemma 3.1(3), and $0$ if $M(\mu)$ is
empty). -/
noncomputable def cellCenterElem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) : A := by
  classical
  exact if h : Nonempty (M μ) then
    ∑ S : M μ, c.basis ⟨μ, S, h.some⟩ * cellularDualBasis c hτ ⟨μ, S, h.some⟩
  else 0

theorem cellCenterElem_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    cellCenterElem c hτ μ = by
      classical
      exact if h : Nonempty (M μ) then
        ∑ S : M μ, c.basis ⟨μ, S, h.some⟩ * cellularDualBasis c hτ ⟨μ, S, h.some⟩
      else 0 := (rfl)

/-- For any choice of $T \in M(\mu)$, $x_\mu = \sum_{S \in M(\mu)} C_{S,T}^\mu D_{S,T}^\mu$. -/
theorem cellCenterElem_eq_sum (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (T : M μ) :
    cellCenterElem c hτ μ =
      ∑ S : M μ, c.basis ⟨μ, S, T⟩ * cellularDualBasis c hτ ⟨μ, S, T⟩ := by
  rw [cellCenterElem_def, dite_eq_left ⟨T⟩]
  exact Finset.sum_congr rfl fun S _ ↦ basis_mul_cellularDualBasis_eq_of_left c hτ μ S _ T

@[simp, grind =]
theorem cellCenterElem_eq_zero_of_isEmpty (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) [IsEmpty (M μ)] :
    cellCenterElem c hτ μ = 0 := by
  rw [cellCenterElem_def, dite_eq_right (not_nonempty_iff.mpr inferInstance)]

/-- Evaluating the symmetrizing trace $\tau$ on $x_\mu$ yields $|M(\mu)|$ in $R$. -/
@[simp, grind =]
theorem apply_trace_cellCenterElem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    τ (cellCenterElem c hτ μ) = (Fintype.card (M μ) : R) := by
  classical
  by_cases h : Nonempty (M μ)
  · obtain ⟨T⟩ := h
    rw [cellCenterElem_eq_sum c hτ μ T, map_sum]
    simp
  · have : IsEmpty (M μ) := not_nonempty_iff.mp h
    simp

/-- The $R$-submodule $L(A) = \{\sum_{\mu \in \Lambda} r_\mu x_\mu \mid r_\mu \in R\} \le A$. -/
noncomputable def cellCenterSubmodule (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) : Submodule R A :=
  Submodule.span R (Set.range (cellCenterElem c hτ))

theorem cellCenterSubmodule_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    cellCenterSubmodule c hτ = Submodule.span R (Set.range (cellCenterElem c hτ)) := (rfl)

theorem cellCenterElem_mem_cellCenterSubmodule (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    cellCenterElem c hτ μ ∈ cellCenterSubmodule c hτ :=
  subset_span ⟨μ, rfl⟩

theorem mem_cellCenterSubmodule_iff (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {x : A} :
    x ∈ cellCenterSubmodule c hτ ↔ ∃ r : Λ → R, x = ∑ μ : Λ, r μ • cellCenterElem c hτ μ := by
  rw [cellCenterSubmodule_def, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

/-- The dual-order cellular central element
$x_\mu' = \sum_{T \in M(\mu)} D_{S,T}^\mu C_{S,T}^\mu$ of Theorem 3.3 (independent of
$S \in M(\mu)$ by Lemma 3.1(4), and $0$ if $M(\mu)$ is empty). -/
noncomputable def dualCellCenterElem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) : A := by
  classical
  exact if h : Nonempty (M μ) then
    ∑ T : M μ, cellularDualBasis c hτ ⟨μ, h.some, T⟩ * c.basis ⟨μ, h.some, T⟩
  else 0

theorem dualCellCenterElem_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    dualCellCenterElem c hτ μ = by
      classical
      exact if h : Nonempty (M μ) then
        ∑ T : M μ, cellularDualBasis c hτ ⟨μ, h.some, T⟩ * c.basis ⟨μ, h.some, T⟩
      else 0 := (rfl)

/-- For any choice of $S \in M(\mu)$, $x_\mu' = \sum_{T \in M(\mu)} D_{S,T}^\mu C_{S,T}^\mu$. -/
theorem dualCellCenterElem_eq_sum (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) (S : M μ) :
    dualCellCenterElem c hτ μ =
      ∑ T : M μ, cellularDualBasis c hτ ⟨μ, S, T⟩ * c.basis ⟨μ, S, T⟩ := by
  rw [dualCellCenterElem_def, dite_eq_left ⟨S⟩]
  exact Finset.sum_congr rfl fun T _ ↦ cellularDualBasis_mul_basis_eq_of_right c hτ μ _ T S

@[simp, grind =]
theorem dualCellCenterElem_eq_zero_of_isEmpty (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) [IsEmpty (M μ)] :
    dualCellCenterElem c hτ μ = 0 := by
  rw [dualCellCenterElem_def, dite_eq_right (not_nonempty_iff.mpr inferInstance)]

@[simp, grind =]
theorem apply_trace_dualCellCenterElem (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    τ (dualCellCenterElem c hτ μ) = (Fintype.card (M μ) : R) := by
  classical
  by_cases h : Nonempty (M μ)
  · obtain ⟨S⟩ := h
    rw [dualCellCenterElem_eq_sum c hτ μ S, map_sum]
    simp
  · have : IsEmpty (M μ) := not_nonempty_iff.mp h
    simp

/-- The $R$-submodule $L(A)' = \{\sum_{\mu \in \Lambda} r_\mu x_\mu' \mid r_\mu \in R\} \le A$
of Theorem 3.3. -/
noncomputable def dualCellCenterSubmodule (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) : Submodule R A :=
  Submodule.span R (Set.range (dualCellCenterElem c hτ))

theorem dualCellCenterSubmodule_def (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) :
    dualCellCenterSubmodule c hτ = Submodule.span R (Set.range (dualCellCenterElem c hτ)) := (rfl)

theorem dualCellCenterElem_mem_dualCellCenterSubmodule (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) (μ : Λ) :
    dualCellCenterElem c hτ μ ∈ dualCellCenterSubmodule c hτ :=
  subset_span ⟨μ, rfl⟩

theorem mem_dualCellCenterSubmodule_iff (c : CellularBasis R A M) {τ : A →ₗ[R] R}
    (hτ : τ.IsSymmetrizingTrace) {x : A} :
    x ∈ dualCellCenterSubmodule c hτ ↔
      ∃ r : Λ → R, x = ∑ μ : Λ, r μ • dualCellCenterElem c hτ μ := by
  rw [dualCellCenterSubmodule_def, mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩, fun ⟨r, hr⟩ ↦ ⟨r, hr.symm⟩⟩

end DualCellularBasis

end Papers.arxiv_0911_4576
