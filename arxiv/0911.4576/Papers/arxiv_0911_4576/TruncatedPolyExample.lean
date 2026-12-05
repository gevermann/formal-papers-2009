module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_4576.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Algebra.Frobenius.AdjoinRoot

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Example 2: Truncated Polynomial Algebra $K[X]/(X^n)$ ($n \ge 1$)

Formalization of Section 3, Example 2 from Yanbo Li, *Centers of symmetric cellular algebras*
(`arXiv:0911.4576v1`, lines 585–590) for $A = K[X]/(X^n)$ ($n \ge 1$), modeled on
`AdjoinRoot (Polynomial.X ^ n : K[X])` together with its canonical $K$-algebra isomorphism
`truncPolyAlgEquivAdjoinRoot` from `K[X] ⧸ Ideal.span {Polynomial.X ^ n}` and compatibility
with `AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot`.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.«arxiv-0911.4576».truncPolyAlgEquivAdjoinRoot`: canonical $K$-algebra isomorphism
  $(K[X] \mathbin{/} (X^n)) \simeq_K \mathrm{AdjoinRoot}(X^n)$ (with `_mk`, `_symm_mk`, and
  `_compat_quotAdjoinRoot`).
* `Papers.«arxiv-0911.4576».truncPolyCellularBasis`: cellular basis $\{1, \bar{x}, \dots,
  \bar{x}^{n-1}\}$ indexed by `(Fin n)ᵒᵈ` with singleton cells $M(\mu) = \mathrm{Unit}$.
* `Papers.«arxiv-0911.4576».truncPolyTrace`,
  `Papers.«arxiv-0911.4576».isSymmetrizingTrace_truncPolyTrace`: symmetrizing trace
  $\tau(\sum_{k=0}^{n-1} c_k \bar{x}^k) = c_{n-1}$ (`AdjoinRoot.lastCoeff`).
* `Papers.«arxiv-0911.4576».truncPolyDualBasis_apply`: dual basis $D_k = \bar{x}^{n-1-k}$.
* `Papers.«arxiv-0911.4576».truncPolyCellCenterElem_eq`,
  `Papers.«arxiv-0911.4576».truncPolyCellCenterSubmodule_eq_span`,
  `Papers.«arxiv-0911.4576».finrank_truncPolyCellCenterSubmodule`: $x_k = \bar{x}^{n-1}$,
  $L(A) = K \cdot \bar{x}^{n-1}$, and $\dim_K L(A) = 1$.
* `Papers.«arxiv-0911.4576».center_truncPoly_eq_top`,
  `Papers.«arxiv-0911.4576».finrank_center_truncPoly`,
  `Papers.«arxiv-0911.4576».finrank_center_quotient_X_pow`,
  `Papers.«arxiv-0911.4576».finrank_center_sub_finrank_truncPolyCellCenterSubmodule`:
  $Z(A) = A$, $\dim_K Z(A) = n$, and $\dim_K Z(A) - \dim_K L(A) = n - 1$.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`, Section 3, Example 2,
  lines 585–590):
  * Cellular basis $1, \bar{x}, \dots, \overline{x^{n-1}}$ of $K[X]/(X^n)$ (lines 585–587):
    `truncPolyAlgEquivAdjoinRoot`, `truncPolyCellularBasis`, `truncPolyCellularBasis_basis_apply`,
    `truncPolyCellularBasis_antiInvolution`.
  * Symmetrizing trace and dual basis (lines 587–588): `truncPolyTrace`,
    `truncPolyTrace_root_pow`, `truncPolyTrace_sum_smul_root_pow`,
    `isSymmetrizingTrace_truncPolyTrace`, `truncPolyDualBasis_apply`.
  * Generator $x_k = \overline{x^{n-1}}$ and $\dim_K L(A) = 1$ (lines 587–588):
    `truncPolyCellCenterElem_eq`, `truncPolyCellCenterSubmodule_eq_span`,
    `finrank_truncPolyCellCenterSubmodule`.
  * Center $Z(A) = A$ and dimension gap $\dim_K Z(A) - \dim_K L(A) = n - 1$ (lines 588–590):
    `center_truncPoly_eq_top`, `finrank_center_truncPoly`, `finrank_center_quotient_X_pow`,
    `finrank_center_sub_finrank_truncPolyCellCenterSubmodule`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti Polynomial

section TruncatedPolynomialExample

/-- Canonical $K$-algebra isomorphism
$(K[X] \mathbin{/} (X^n)) \simeq_K \mathrm{AdjoinRoot}(X^n)$. -/
noncomputable def truncPolyAlgEquivAdjoinRoot (K : Type*) [CommRing K] (n : ℕ) :
    (K[X] ⧸ Ideal.span {(X ^ n : K[X])}) ≃ₐ[K] AdjoinRoot (X ^ n : K[X]) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span {(X ^ n : K[X])}) (AdjoinRoot.mkₐ (X ^ n : K[X]))
      fun g hg ↦ by
        rw [Ideal.mem_span_singleton] at hg
        exact AdjoinRoot.mk_eq_zero.mpr hg)
    (AdjoinRoot.liftAlgHom (X ^ n : K[X]) (Algebra.ofId K _)
      (Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) X) <| by
        rw [Algebra.toRingHom_ofId, ← aeval_def]
        change aeval (Ideal.Quotient.mkₐ K (Ideal.span {(X ^ n : K[X])}) X) (X ^ n) = 0
        rw [aeval_algHom_apply, aeval_X_left_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    (by ext; simp; rfl)
    (by
      apply Ideal.Quotient.algHom_ext K
      ext
      simp only [AlgHom.coe_comp, Ideal.Quotient.mkₐ_eq_mk, Function.comp_apply, AlgHom.id_comp]
      change AdjoinRoot.liftAlgHom _ _ _ _ (AdjoinRoot.root (X ^ n)) = _
      exact AdjoinRoot.liftAlgHom_root _ _ _ _)

@[simp]
theorem truncPolyAlgEquivAdjoinRoot_mk (K : Type*) [CommRing K] (n : ℕ) (p : K[X]) :
    truncPolyAlgEquivAdjoinRoot K n (Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) p) =
      AdjoinRoot.mk (X ^ n) p := (rfl)

@[simp]
theorem truncPolyAlgEquivAdjoinRoot_symm_mk (K : Type*) [CommRing K] (n : ℕ) (p : K[X]) :
    (truncPolyAlgEquivAdjoinRoot K n).symm (AdjoinRoot.mk (X ^ n) p) =
      Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) p := by
  rw [← truncPolyAlgEquivAdjoinRoot_mk, AlgEquiv.symm_apply_apply]

/-- Compatibility with Mathlib's `AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot` at
$I = \bot$. -/
theorem truncPolyAlgEquivAdjoinRoot_compat_quotAdjoinRoot (K : Type*) [CommRing K] (n : ℕ)
    (p : K[X]) :
    AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot (⊥ : Ideal K) (X ^ n)
        (Ideal.Quotient.mk _ (truncPolyAlgEquivAdjoinRoot K n
          (Ideal.Quotient.mk (Ideal.span {(X ^ n : K[X])}) p))) =
      Ideal.Quotient.mk _ (p.map (Ideal.Quotient.mk (⊥ : Ideal K))) := by
  rw [truncPolyAlgEquivAdjoinRoot_mk, AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot_mk_of]

private def truncPolyEquiv (K : Type*) [Field K] (n : ℕ) :
    Fin (AdjoinRoot.powerBasis' (monic_X_pow n : (X ^ n : K[X]).Monic)).dim ≃
      Σ _ : (Fin n)ᵒᵈ, Unit × Unit where
  toFun i :=
    ⟨OrderDual.toDual ⟨i.1,
      lt_of_lt_of_eq i.isLt ((AdjoinRoot.powerBasis'_dim _).trans (natDegree_X_pow n))⟩,
      (), ()⟩
  invFun p :=
    ⟨(OrderDual.ofDual p.1).1, by
      rw [AdjoinRoot.powerBasis'_dim, natDegree_X_pow]
      exact (OrderDual.ofDual p.1).2⟩
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨k, hk⟩, ⟨⟨⟩, ⟨⟩⟩⟩; rfl

private def truncPolyAntiInvolution (K : Type*) [CommRing K] (n : ℕ) :
    AdjoinRoot (X ^ n : K[X]) ≃ₐ[K] (AdjoinRoot (X ^ n : K[X]))ᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by rw [MulOpposite.op_mul, mul_comm]
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Cellular basis $\{1, \bar{x}, \dots, \bar{x}^{n-1}\}$ of $K[X]/(X^n)$ (`main.tex` lines
585–587), indexed by $\Lambda = (\mathrm{Fin}\, n)^{\mathrm{op}}$ with singleton cells
$M(\mu) = \mathrm{Unit}$. -/
noncomputable def truncPolyCellularBasis (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    CellularBasis K (AdjoinRoot (X ^ n : K[X])) (fun _ : (Fin n)ᵒᵈ ↦ Unit) where
  basis := (AdjoinRoot.powerBasis' (monic_X_pow n)).basis.reindex (truncPolyEquiv K n)
  antiInvolution := truncPolyAntiInvolution K n
  unop_antiInvolution_basis μ s t := by
    rcases s with ⟨⟩; rcases t with ⟨⟩; rfl
  exists_mul_basis a μ s := by
    let B := (AdjoinRoot.powerBasis' (monic_X_pow n)).basis.reindex (truncPolyEquiv K n)
    let pb := AdjoinRoot.powerBasis' (monic_X_pow n : (X ^ n : K[X]).Monic)
    let i0 : Fin pb.dim := ⟨0, by simp [pb, AdjoinRoot.powerBasis'_dim]; omega⟩
    let r : Unit → K := fun _ ↦ pb.basis.repr a i0
    refine ⟨r, fun t ↦ ?_⟩
    rcases s with ⟨⟩; rcases t with ⟨⟩
    let k : Fin n := OrderDual.ofDual μ
    let err : AdjoinRoot (X ^ n : K[X]) →ₗ[K] AdjoinRoot (X ^ n : K[X]) :=
      { toFun := fun x ↦ x * B ⟨OrderDual.toDual k, (), ()⟩ -
          ∑ u : Unit, pb.basis.repr x i0 • B ⟨OrderDual.toDual k, u, ()⟩
        map_add' := fun x y ↦ by simp [add_mul, add_smul]; abel
        map_smul' := fun c x ↦ by simp [smul_sub, smul_smul] }
    change err a ∈ span K (B '' {i | i.1 < OrderDual.toDual k})
    have ha : a ∈ span K (Set.range pb.basis) := by
      rw [pb.basis.span_eq]
      exact Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj_lt : j.1 < n :=
        lt_of_lt_of_eq j.isLt ((AdjoinRoot.powerBasis'_dim _).trans (natDegree_X_pow n))
      have hB_eq : ∀ (m : Fin n),
          B ⟨OrderDual.toDual m, (), ()⟩ = AdjoinRoot.root (X ^ n) ^ m.1 := fun m ↦ by
        rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
        rfl
      change pb.basis j * B ⟨OrderDual.toDual k, (), ()⟩ -
          ∑ u : Unit, pb.basis.repr (pb.basis j) i0 • B ⟨OrderDual.toDual k, u, ()⟩ ∈
        span K (B '' {i | i.1 < OrderDual.toDual k})
      rw [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pb.basis.repr_self,
        Finsupp.single_apply, pb.basis_eq_pow, AdjoinRoot.powerBasis'_gen, hB_eq k]
      by_cases hj0 : j.1 = 0
      · have hji : i0 = j := Fin.ext (by simp [i0, hj0])
        simp [hj0, hji]
      · have hji : i0 ≠ j := fun h ↦ hj0 (congrArg Fin.val h).symm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hji), zero_smul, sub_zero, ← pow_add]
        by_cases hsum : j.1 + k.1 < n
        · have hlt : OrderDual.toDual ⟨j.1 + k.1, hsum⟩ < OrderDual.toDual k :=
            OrderDual.toDual_lt_toDual.mpr (by simp [Fin.lt_def]; omega)
          rw [← hB_eq ⟨j.1 + k.1, hsum⟩]
          exact subset_span ⟨⟨OrderDual.toDual ⟨j.1 + k.1, hsum⟩, (), ()⟩, hlt, rfl⟩
        · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show n ≤ j.1 + k.1 by omega)
          rw [hm, pow_add, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self, zero_mul]
          exact Submodule.zero_mem _
    | zero => simp [err]
    | add x y _ _ hx hy => simpa [err, map_add] using Submodule.add_mem _ hx hy
    | smul c x _ hx => simpa [err, map_smul] using Submodule.smul_mem _ c hx

theorem truncPolyCellularBasis_basis_apply (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (μ : (Fin n)ᵒᵈ) (s t : Unit) :
    (truncPolyCellularBasis K hn).basis ⟨μ, s, t⟩ =
      AdjoinRoot.root (X ^ n : K[X]) ^ (OrderDual.ofDual μ).1 := by
  change ((AdjoinRoot.powerBasis' (monic_X_pow n)).basis.reindex (truncPolyEquiv K n))
    ⟨μ, s, t⟩ = _
  rw [Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]
  rfl

theorem truncPolyCellularBasis_antiInvolution (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (a : AdjoinRoot (X ^ n : K[X])) :
    (truncPolyCellularBasis K hn).antiInvolution a = MulOpposite.op a := (rfl)

/-- Symmetrizing trace $\tau(\sum_{k=0}^{n-1} c_k \bar{x}^k) = c_{n-1}$ on $K[X]/(X^n)$. -/
noncomputable def truncPolyTrace (K : Type*) [CommRing K] (n : ℕ) :
    AdjoinRoot (X ^ n : K[X]) →ₗ[K] K :=
  AdjoinRoot.lastCoeff (monic_X_pow n)

theorem truncPolyTrace_def (K : Type*) [CommRing K] (n : ℕ) :
    truncPolyTrace K n = AdjoinRoot.lastCoeff (monic_X_pow n) := (rfl)

@[simp]
theorem truncPolyTrace_root_pow (K : Type*) [CommRing K] (n i : ℕ) :
    truncPolyTrace K n (AdjoinRoot.root (X ^ n : K[X]) ^ i) = if i + 1 = n then 1 else 0 :=
  AdjoinRoot.lastCoeff_X_pow_root_pow n i

theorem truncPolyTrace_sum_smul_root_pow (K : Type*) [CommRing K] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → K) :
    truncPolyTrace K n (∑ k : Fin n, c k • AdjoinRoot.root (X ^ n : K[X]) ^ k.1) =
      c ⟨n - 1, by omega⟩ := by
  rw [map_sum, Finset.sum_eq_single ⟨n - 1, by omega⟩]
  · simp [show n - 1 + 1 = n by omega]
  · intro k _ hk
    have hklt := k.isLt
    have hne : k.1 ≠ n - 1 := fun h ↦ hk (Fin.ext h)
    have hne' : k.1 + 1 ≠ n := by omega
    simp [hne']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem isSymmetrizingTrace_truncPolyTrace (K : Type*) [Field K] (n : ℕ) :
    (truncPolyTrace K n).IsSymmetrizingTrace := by
  have : Module.Finite K (AdjoinRoot (X ^ n : K[X])) := (monic_X_pow n).finite_adjoinRoot
  exact LinearMap.isSymmetrizingTrace_iff_isSymmetricFrobeniusFunctional.mpr
    (AdjoinRoot.isSymmetricFrobeniusFunctional_lastCoeff_X_pow n)

/-- Dual basis of `truncPolyCellularBasis` under `truncPolyTrace`:
$D_k = \bar{x}^{n - 1 - k}$. -/
@[simp]
theorem truncPolyDualBasis_apply (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (μ : (Fin n)ᵒᵈ) (s t : Unit) :
    cellularDualBasis (truncPolyCellularBasis K hn) (isSymmetrizingTrace_truncPolyTrace K n)
      ⟨μ, s, t⟩ = AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1 - (OrderDual.ofDual μ).1) := by
  rw [cellularDualBasis_def]
  refine (congrFun ((isSymmetrizingTrace_truncPolyTrace K n).eq_dualBasis_of_apply_mul
    (truncPolyCellularBasis K hn).basis
    (D := fun p : Σ _ : (Fin n)ᵒᵈ, Unit × Unit ↦
      AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1 - (OrderDual.ofDual p.1).1))
    fun i j ↦ ?_) ⟨μ, s, t⟩).symm
  rcases i with ⟨ν1, ⟨⟩, ⟨⟩⟩; rcases j with ⟨ν2, ⟨⟩, ⟨⟩⟩
  dsimp only
  rw [truncPolyCellularBasis_basis_apply, ← pow_add, truncPolyTrace_root_pow]
  have h1 := (OrderDual.ofDual ν1).isLt
  have h2 := (OrderDual.ofDual ν2).isLt
  by_cases heq : ν1 = ν2
  · subst heq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (OrderDual.ofDual.injective (Fin.ext (by omega))) heq),
      ite_eq_right_iff.mpr (fun h ↦ by cases h; exact absurd rfl heq)]

/-- Every cellular central generator $x_\mu$ in $K[X]/(X^n)$ equals $\bar{x}^{n-1}$. -/
@[simp]
theorem truncPolyCellCenterElem_eq (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) (μ : (Fin n)ᵒᵈ) :
    cellCenterElem (truncPolyCellularBasis K hn) (isSymmetrizingTrace_truncPolyTrace K n) μ =
      AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1) := by
  rw [cellCenterElem_eq_sum _ _ _ (), Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, truncPolyCellularBasis_basis_apply, truncPolyDualBasis_apply, ← pow_add]
  have hk := (OrderDual.ofDual μ).isLt
  congr 1; omega

/-- $L(A) = K \cdot \bar{x}^{n-1}$ for $A = K[X]/(X^n)$. -/
theorem truncPolyCellCenterSubmodule_eq_span (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    cellCenterSubmodule (truncPolyCellularBasis K hn) (isSymmetrizingTrace_truncPolyTrace K n) =
      Submodule.span K {AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1)} := by
  apply le_antisymm
  · rw [cellCenterSubmodule_def, Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    rw [truncPolyCellCenterElem_eq]
    exact subset_span rfl
  · rw [Submodule.span_singleton_le_iff_mem]
    have h0 := cellCenterElem_mem_cellCenterSubmodule (truncPolyCellularBasis K hn)
      (isSymmetrizingTrace_truncPolyTrace K n) (OrderDual.toDual ⟨0, by omega⟩)
    rwa [truncPolyCellCenterElem_eq] at h0

/-- $\dim_K L(A) = 1$ for $A = K[X]/(X^n)$ ($n \ge 1$). -/
theorem finrank_truncPolyCellCenterSubmodule (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (cellCenterSubmodule (truncPolyCellularBasis K hn)
      (isSymmetrizingTrace_truncPolyTrace K n)) = 1 := by
  rw [truncPolyCellCenterSubmodule_eq_span]
  refine finrank_span_singleton fun h0 ↦ ?_
  have ht := congrArg (truncPolyTrace K n) h0
  rw [truncPolyTrace_root_pow, map_zero, ite_eq_left_iff.mpr (fun _ ↦ by omega)] at ht
  exact one_ne_zero ht

/-- Non-vanishing of the generator $\bar{x}^{n-1}$ in $K[X]/(X^n)$ ($n \ge 1$). -/
theorem truncPolyCellCenterElem_ne_zero (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1)) ≠ 0 := by
  intro h0
  have ht := congrArg (truncPolyTrace K n) h0
  rw [truncPolyTrace_root_pow, map_zero, ite_eq_left_iff.mpr (fun _ ↦ by omega)] at ht
  exact one_ne_zero ht

/-- Explicit one-element $K$-basis $\{\bar{x}^{n-1}\}$ of $L(A)$ for $A = K[X]/(X^n)$
(`main.tex` line 588). -/
noncomputable def truncPolyCellCenterBasis (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    Module.Basis Unit K (cellCenterSubmodule (truncPolyCellularBasis K hn)
      (isSymmetrizingTrace_truncPolyTrace K n)) :=
  (Basis.singleton Unit K).map <|
    (LinearEquiv.toSpanNonzeroSingleton K (AdjoinRoot (X ^ n : K[X]))
      (AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1))
      (truncPolyCellCenterElem_ne_zero K hn)).trans
    (LinearEquiv.ofEq _ _ (truncPolyCellCenterSubmodule_eq_span K hn).symm)

@[simp]
theorem coe_truncPolyCellCenterBasis (K : Type*) [Field K] {n : ℕ} (hn : 1 ≤ n) :
    (truncPolyCellCenterBasis K hn () : AdjoinRoot (X ^ n : K[X])) =
      AdjoinRoot.root (X ^ n : K[X]) ^ (n - 1) := by
  simp [truncPolyCellCenterBasis]

/-- Since $A = K[X]/(X^n)$ is commutative, $Z(A) = A$ and $\dim_K Z(A) = n$. -/
theorem center_truncPoly_eq_top (K : Type*) [Field K] (n : ℕ) :
    Subalgebra.center K (AdjoinRoot (X ^ n : K[X])) = ⊤ :=
  Subalgebra.center_eq_top K (AdjoinRoot (X ^ n : K[X]))

theorem finrank_center_truncPoly (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (Subalgebra.center K (AdjoinRoot (X ^ n : K[X]))) = n := by
  rw [center_truncPoly_eq_top, LinearEquiv.finrank_eq Subalgebra.topEquiv.toLinearEquiv,
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (monic_X_pow n)).basis,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
  exact natDegree_X_pow n

theorem finrank_center_quotient_X_pow (K : Type*) [Field K] (n : ℕ) :
    Module.finrank K (Subalgebra.center K (K[X] ⧸ Ideal.span {(X ^ n : K[X])})) = n := by
  rw [Subalgebra.center_eq_top, LinearEquiv.finrank_eq Subalgebra.topEquiv.toLinearEquiv,
    LinearEquiv.finrank_eq (truncPolyAlgEquivAdjoinRoot K n).toLinearEquiv,
    Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' (monic_X_pow n)).basis,
    Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
  exact natDegree_X_pow n

/-- **Dimension gap in Example 2 (`main.tex` lines 589–590)**: for $A = K[X]/(X^n)$ ($n \ge 1$),
$\dim_K Z(A) - \dim_K L(A) = n - 1$, which can be arbitrarily large. -/
theorem finrank_center_sub_finrank_truncPolyCellCenterSubmodule (K : Type*) [Field K]
    {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank K (Subalgebra.center K (AdjoinRoot (X ^ n : K[X]))) -
      Module.finrank K (cellCenterSubmodule (truncPolyCellularBasis K hn)
        (isSymmetrizingTrace_truncPolyTrace K n)) = n - 1 := by
  rw [finrank_center_truncPoly, finrank_truncPolyCellCenterSubmodule K hn]

/-- Concrete non-vacuity witness for $A = \mathbb{Q}[X]/(X^3)$ ($n = 3$):
$\dim_{\mathbb{Q}} Z(A) = 3$, $\dim_{\mathbb{Q}} L(A) = 1$, $\dim_{\mathbb{Q}} Z(A) -
\dim_{\mathbb{Q}} L(A) = 2$,
and the cellular central basis generator $\bar{x}^2$ is nonzero. -/
theorem truncPoly_rat_three_witness :
    let hn : 1 ≤ 3 := by omega
    Module.finrank ℚ (Subalgebra.center ℚ (ℚ[X] ⧸ Ideal.span {(X ^ 3 : ℚ[X])})) = 3 ∧
      Module.finrank ℚ (cellCenterSubmodule (truncPolyCellularBasis ℚ hn)
        (isSymmetrizingTrace_truncPolyTrace ℚ 3)) = 1 ∧
      Module.finrank ℚ (Subalgebra.center ℚ (AdjoinRoot (X ^ 3 : ℚ[X]))) -
        Module.finrank ℚ (cellCenterSubmodule (truncPolyCellularBasis ℚ hn)
          (isSymmetrizingTrace_truncPolyTrace ℚ 3)) = 2 ∧
      (truncPolyCellCenterBasis ℚ hn () : AdjoinRoot (X ^ 3 : ℚ[X])) ≠ 0 := by
  refine ⟨finrank_center_quotient_X_pow ℚ 3, finrank_truncPolyCellCenterSubmodule ℚ (by omega),
    finrank_center_sub_finrank_truncPolyCellCenterSubmodule ℚ (by omega), ?_⟩
  rw [coe_truncPolyCellCenterBasis]
  exact truncPolyCellCenterElem_ne_zero ℚ (by omega)

end TruncatedPolynomialExample

end Papers.arxiv_0911_4576
