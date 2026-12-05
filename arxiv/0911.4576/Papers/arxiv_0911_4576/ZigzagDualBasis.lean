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
public import Papers.arxiv_0911_4576.ZigzagCellular
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Trace

/-!
# Symmetrizing Trace, Dual Cellular Basis, and Cell Center Span $L(A)$

Formalization of the trace functional $\tau$, true dual cellular basis, dual-basis discrepancy
witness, and cellular central ideal $L(A)$ for the linear-quiver zigzag algebra ($n \ge 2$) from
Section 3, Example 1 of Yanbo Li, *Centers of symmetric cellular algebras* (`arXiv:0911.4576v1`,
`main.tex` lines 511–566):

* **Symmetrizing trace**: `pathZigzagTrace` satisfies $\tau(e_k) = \tau(\mathrm{vol}_k) = 1$ and
  $\tau(\alpha_i) = \tau(\alpha_i') = 0$, and is proved symmetrizing
  (`isSymmetrizingTrace_pathZigzagTrace`) by twisting `TauCeti.zigzagTrace` by the central unit
  `pathTraceTwist`.
* **True dual basis and discrepancy**: `pathZigzagDualBasis_apply` evaluates the exact dual basis
  `pathZigzagDualFun` (including the `- pathVolume` terms omitted from `main.tex` lines 534–543),
  `paperStatedDualBasis_violates_biorthogonality` and `paperStatedDualBasis_not_dual` certify the
  biorthogonality failure for every $n \ge 2$ and field $K$, while
  `paperStatedDualBasis_eq_zigzagTrace_dualBasis` shows the paper's matrix is dual for
  `TauCeti.zigzagTrace`.
* **Cell center span $L(A)$**: `pathCellCenterElem_zero`, `pathCellCenterElem_last`,
  `pathCellCenterElem_mid`, `pathCellCenterSubmodule_eq_span_volume`,
  `finrank_pathCellCenterSubmodule` ($\dim_K L(A) = n$), and `pathCellCenterMatrix`.

## Main declarations

* `Papers.«arxiv-0911.4576».pathZigzagTrace`,
  `Papers.«arxiv-0911.4576».isSymmetrizingTrace_pathZigzagTrace`: the paper's trace $\tau$ and
  symmetrizing proof.
* `Papers.«arxiv-0911.4576».pathZigzagDualFun`,
  `Papers.«arxiv-0911.4576».pathZigzagDualBasis_apply`:
  exact dual basis of `pathCellularBasis` under `pathZigzagTrace`.
* `Papers.«arxiv-0911.4576».paperStatedDualBasis`,
  `Papers.«arxiv-0911.4576».paperStatedDualBasis_not_dual_n_eq_two`,
  `Papers.«arxiv-0911.4576».paperStatedDualBasis_not_dual`,
  `Papers.«arxiv-0911.4576».paperStatedDualBasis_eq_zigzagTrace_dualBasis`: counterexample and
  diagnostic comparison for `main.tex` lines 534–543.
* `Papers.«arxiv-0911.4576».pathCellCenterSubmodule_eq_span_volume`,
  `Papers.«arxiv-0911.4576».finrank_pathCellCenterSubmodule`,
  `Papers.«arxiv-0911.4576».pathCellCenterMatrix`: computation of $L(A)$ and $\dim_K L(A) = n$.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 3, Example 1 trace and dual basis (lines 511–543): `pathZigzagTrace`,
    `isSymmetrizingTrace_pathZigzagTrace`, `pathZigzagDualBasis_apply`, `paperStatedDualBasis`,
    `paperStatedDualBasis_not_dual`.
  * Section 3, Example 1 generators and dimension of $L(A)$ (lines 545–566):
    `pathCellCenterElem_zero`, `pathCellCenterElem_last`, `pathCellCenterElem_mid`,
    `pathCellCenterSubmodule_eq_span_volume`, `finrank_pathCellCenterSubmodule`,
    `pathCellCenterMatrix`, `pathCellCenterElem_eq_sum_pathCellCenterMatrix`.

## Formalization notes

* Example 1, dual basis (lines 534–543): the paper omits $-\alpha_i \alpha_i'$ from the top-left
  entry of Block $i$ ($1 \le i \le n - 1$) and omits $-\alpha_{n-1}' \alpha_{n-1}$ from Block $n$.
  Verified by `paperStatedDualBasis_not_dual` and `pathZigzagDualBasis_apply`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti

/-! ### 1. The Paper's Trace $\tau$ and Central Unit Twist -/

/-- The paper's linear functional $\tau$ on the linear-quiver zigzag algebra (`main.tex` lines
511–519): $\tau(e_k) = 1$, $\tau(\mathrm{vol}_k) = 1$, and $\tau(\alpha_i) = \tau(\alpha_i') = 0$.
-/
noncomputable def pathZigzagTrace (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) →ₗ[K] K :=
  (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).constr K
    (Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 0) fun _ ↦ 1))

@[simp]
theorem pathZigzagTrace_idempotent (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    pathZigzagTrace K hn (pathIdempotent K n k) = 1 := by
  rw [pathZigzagTrace, pathIdempotent_def, ← zigzagBasisFun_inl,
    ← zigzagBasis_apply K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn),
    Basis.constr_basis]
  rfl

@[simp]
theorem pathZigzagTrace_fwdArrow (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    pathZigzagTrace K hn (pathFwdArrow K i) = 0 := by
  rw [pathZigzagTrace, pathFwdArrow_def, ← zigzagBasisFun_inr_inl,
    ← zigzagBasis_apply K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn),
    Basis.constr_basis]
  rfl

@[simp]
theorem pathZigzagTrace_bwdArrow (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    pathZigzagTrace K hn (pathBwdArrow K i) = 0 := by
  rw [pathZigzagTrace, pathBwdArrow_def, ← zigzagBasisFun_inr_inl,
    ← zigzagBasis_apply K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn),
    Basis.constr_basis]
  rfl

@[simp]
theorem pathZigzagTrace_volume (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    pathZigzagTrace K hn (pathVolume K n k) = 1 := by
  rw [pathZigzagTrace, pathVolume_def, ← zigzagBasisFun_inr_inr,
    ← zigzagBasis_apply K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn),
    Basis.constr_basis]
  rfl

theorem pathZigzagTrace_fwdArrow_mul_bwdArrow (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) :
    pathZigzagTrace K hn (pathFwdArrow K i * pathBwdArrow K i) = 1 := by
  rw [pathFwdArrow_mul_pathBwdArrow, pathZigzagTrace_volume]

theorem pathZigzagTrace_bwdArrow_mul_fwdArrow (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) :
    pathZigzagTrace K hn (pathBwdArrow K i * pathFwdArrow K i) = 1 := by
  rw [pathBwdArrow_mul_pathFwdArrow, pathZigzagTrace_volume]

/-- Central twist element $1 + \sum_i \mathrm{vol}_i$ relating `pathZigzagTrace` to
`TauCeti.zigzagTrace`. -/
noncomputable def pathTraceTwist (K : Type*) [CommRing K] (n : ℕ) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  1 + ∑ i : Fin n, pathVolume K n i

theorem pathTraceTwist_def (K : Type*) [CommRing K] (n : ℕ) :
    pathTraceTwist K n = 1 + ∑ i : Fin n, pathVolume K n i := (rfl)

/-- Inverse $1 - \sum_i \mathrm{vol}_i$ of `pathTraceTwist`. -/
noncomputable def pathTraceTwistInv (K : Type*) [CommRing K] (n : ℕ) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  1 - ∑ i : Fin n, pathVolume K n i

theorem pathTraceTwistInv_def (K : Type*) [CommRing K] (n : ℕ) :
    pathTraceTwistInv K n = 1 - ∑ i : Fin n, pathVolume K n i := (rfl)

private lemma pathTraceTwist_mem_center (K : Type*) [CommRing K] (n : ℕ) :
    pathTraceTwist K n ∈
      Subalgebra.center K (nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n)) :=
  Subalgebra.add_mem _ (one_mem _)
    (Subalgebra.sum_mem _ fun i _ ↦ by
      simpa only [pathVolume_def] using zigzagVolume_mem_center K (SimpleGraph.pathGraph n) i)

/-- Product identity `pathTraceTwist * pathTraceTwistInv = 1`. -/
theorem pathTraceTwist_mul_inv (K : Type*) [CommRing K] (n : ℕ) :
    pathTraceTwist K n * pathTraceTwistInv K n = 1 := by
  rw [pathTraceTwist, pathTraceTwistInv, add_mul, mul_sub, mul_sub, one_mul, mul_one,
    Finset.sum_mul]
  have hsq : ∑ i : Fin n, pathVolume K n i * ∑ j : Fin n, pathVolume K n j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [pathVolume_def, pathVolume_def]
        exact zigzagVolume_mul_zigzagVolume K (SimpleGraph.pathGraph n) i j
  rw [hsq, sub_zero, one_mul, sub_add_cancel]

private lemma pathTraceTwistInv_mul (K : Type*) [CommRing K] (n : ℕ) :
    pathTraceTwistInv K n * pathTraceTwist K n = 1 := by
  rw [Subalgebra.mem_center_iff.mp (pathTraceTwist_mem_center K n) (pathTraceTwistInv K n),
    pathTraceTwist_mul_inv]

theorem pathTraceTwistInv_mul_pathIdempotent (K : Type*) [CommRing K] (n : ℕ) (r : Fin n) :
    pathTraceTwistInv K n * pathIdempotent K n r =
      pathIdempotent K n r - pathVolume K n r := by
  rw [pathTraceTwistInv_def, sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_single r]
  · rw [pathVolume_def, pathIdempotent_def, zigzagVolume_mul_zigzagMk_vertexIdempotent]
  · intro s _ hsr
    rw [pathVolume_def, pathIdempotent_def,
      zigzagVolume_mul_zigzagMk_vertexIdempotent_of_ne K _ hsr.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

theorem pathTraceTwistInv_mul_ofArrow (K : Type*) [CommRing K] (n : ℕ)
    (d : (SimpleGraph.pathGraph n).Dart) :
    pathTraceTwistInv K n * zigzagMk K (SimpleGraph.pathGraph n)
        (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n) d.adj)) =
      zigzagMk K (SimpleGraph.pathGraph n)
        (PathAlgebra.ofArrow (DoubledQuiver.arrow (SimpleGraph.pathGraph n) d.adj)) := by
  rw [pathTraceTwistInv_def, sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero, sub_zero]
  intro r _; rw [pathVolume_def, zigzagVolume_mul_zigzagMk_ofArrow]

theorem pathTraceTwistInv_mul_pathVolume (K : Type*) [CommRing K] (n : ℕ) (r : Fin n) :
    pathTraceTwistInv K n * pathVolume K n r = pathVolume K n r := by
  rw [pathTraceTwistInv_def, sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero, sub_zero]
  intro s _; rw [pathVolume_def, pathVolume_def, zigzagVolume_mul_zigzagVolume]

/-- Relation between `pathZigzagTrace` and `TauCeti.zigzagTrace` via `pathTraceTwist`. -/
theorem pathZigzagTrace_eq_zigzagTrace_mul (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (x : nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n)) :
    pathZigzagTrace K hn x =
      zigzagTrace K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (pathTraceTwist K n * x) := by
  let L : nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) →ₗ[K] K :=
    (zigzagTrace K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).comp
      (LinearMap.mul K _ (pathTraceTwist K n))
  have hEq : pathZigzagTrace K hn = L := (zigzagBasis K (SimpleGraph.pathGraph n)
      (pathGraph_noIsolated hn)).ext fun b ↦ by
    dsimp only [L]
    rw [LinearMap.comp_apply, LinearMap.mul_apply', pathTraceTwist_def, add_mul, one_mul,
      Finset.sum_mul, map_add, map_sum, pathZigzagTrace, Basis.constr_basis, zigzagBasis_apply]
    rcases b with i | d | i
    · rw [Sum.elim_inl, zigzagBasisFun_inl, zigzagTrace_zigzagMk_vertexIdempotent, zero_add]
      rw [Finset.sum_eq_single i]
      · rw [pathVolume_def, zigzagVolume_mul_zigzagMk_vertexIdempotent, zigzagTrace_zigzagVolume]
      · intro j _ hji
        rw [pathVolume_def, zigzagVolume_mul_zigzagMk_vertexIdempotent_of_ne K _ hji.symm, map_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Sum.elim_inr, Sum.elim_inl, zigzagBasisFun_inr_inl, zigzagTrace_zigzagMk_ofArrow,
        zero_add]
      symm
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [pathVolume_def, zigzagVolume_mul_zigzagMk_ofArrow, map_zero]
    · rw [Sum.elim_inr, Sum.elim_inr, zigzagBasisFun_inr_inr, zigzagTrace_zigzagVolume]
      have hz : ∑ j : Fin n, zigzagTrace K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
          (pathVolume K n j * zigzagVolume K (SimpleGraph.pathGraph n) i) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [pathVolume_def, zigzagVolume_mul_zigzagVolume, map_zero]
      rw [hz, add_zero]
  exact LinearMap.congr_fun hEq x

/-- **The paper's trace $\tau$ on the linear-quiver zigzag algebra is a symmetrizing trace** over
every field $K$ (`main.tex` line 521). -/
theorem isSymmetrizingTrace_pathZigzagTrace (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (pathZigzagTrace K hn).IsSymmetrizingTrace := by
  have : Module.Finite K (nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n)) :=
    Module.Finite.of_basis (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn))
  have htr : ∀ a b : nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n),
      pathZigzagTrace K hn (a * b) = pathZigzagTrace K hn (b * a) := fun a b ↦ by
    rw [pathZigzagTrace_eq_zigzagTrace_mul, pathZigzagTrace_eq_zigzagTrace_mul,
      ← mul_assoc, zigzagTrace_mul_comm, ← mul_assoc,
      Subalgebra.mem_center_iff.mp (pathTraceTwist_mem_center K n) b, mul_assoc]
  refine LinearMap.isSymmetrizingTrace_iff_isSymmetricFrobeniusFunctional.mpr
    ⟨LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ ?_, htr⟩
  have hsep : (zigzagTracePairing K (SimpleGraph.pathGraph n)
      (pathGraph_noIsolated hn)).SeparatingLeft :=
    (zigzagTracePairing_isPerfPair K (SimpleGraph.pathGraph n)
      (pathGraph_noIsolated hn)).separatingLeft
  have hta : pathTraceTwist K n * a = 0 := hsep (pathTraceTwist K n * a) fun b ↦ by
    rw [zigzagTracePairing_apply, mul_assoc, ← pathZigzagTrace_eq_zigzagTrace_mul]
    exact ha b
  calc
    a = 1 * a := (one_mul a).symm
    _ = (pathTraceTwistInv K n * pathTraceTwist K n) * a := by rw [pathTraceTwistInv_mul]
    _ = pathTraceTwistInv K n * (pathTraceTwist K n * a) := mul_assoc _ _ _
    _ = 0 := by rw [hta, mul_zero]

/-- Tau Ceti's standard Frobenius trace `zigzagTrace` on `pathGraph n` ($\tau_0(e_i) = 0$,
$\tau_0(\mathrm{vol}_i) = 1$) is also a symmetrizing trace. -/
theorem isSymmetrizingTrace_pathStandardZigzagTrace (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    (zigzagTrace K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).IsSymmetrizingTrace := by
  have : Module.Finite K (nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n)) :=
    Module.Finite.of_basis (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn))
  refine LinearMap.isSymmetrizingTrace_iff_isSymmetricFrobeniusFunctional.mpr
    ⟨LinearMap.IsFrobeniusFunctional.of_left fun a ha ↦ ?_,
      zigzagTrace_mul_comm K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)⟩
  have hsep : (zigzagTracePairing K (SimpleGraph.pathGraph n)
      (pathGraph_noIsolated hn)).SeparatingLeft :=
    (zigzagTracePairing_isPerfPair K (SimpleGraph.pathGraph n)
      (pathGraph_noIsolated hn)).separatingLeft
  exact hsep a fun b ↦ (zigzagTracePairing_apply K _ _ a b).trans (ha b)

/-! ### 2. Exact Dual Basis and Dual-Basis Discrepancy Witness -/

/-- Explicit closed formula for the true dual basis of `pathCellularBasis` under `pathZigzagTrace`,
featuring the `- pathVolume` correction terms missing from `main.tex` lines 534–543. -/
noncomputable def pathZigzagDualFun (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  let k := (OrderDual.ofDual p.1).1
  if hk0 : k = 0 then pathVolume K n ⟨0, by omega⟩
  else if hkn : k = n then
    pathIdempotent K n ⟨n - 1, by omega⟩ - pathVolume K n ⟨n - 1, by omega⟩
  else if p.2.1.1 = 0 then
    if p.2.2.1 = 0 then pathIdempotent K n ⟨k - 1, by omega⟩ - pathVolume K n ⟨k - 1, by omega⟩
    else pathBwdArrow K ⟨k - 1, by omega⟩
  else
    if p.2.2.1 = 0 then pathFwdArrow K ⟨k - 1, by omega⟩
    else pathVolume K n ⟨k, by omega⟩

theorem pathZigzagDualFun_zero (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (s t : pathCellIdx n (OrderDual.toDual 0)) :
    pathZigzagDualFun K hn ⟨OrderDual.toDual 0, s, t⟩ = pathVolume K n ⟨0, by omega⟩ := by
  rw [pathZigzagDualFun]; simp

theorem pathZigzagDualFun_last (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (s t : pathCellIdx n (OrderDual.toDual (Fin.last n))) :
    pathZigzagDualFun K hn ⟨OrderDual.toDual (Fin.last n), s, t⟩ =
      pathIdempotent K n ⟨n - 1, by omega⟩ - pathVolume K n ⟨n - 1, by omega⟩ := by
  rw [pathZigzagDualFun]; simp [show n ≠ 0 by omega]

theorem pathZigzagDualFun_mid (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (s t : pathCellIdx n (OrderDual.toDual ⟨i.1 + 1, by omega⟩)) :
    pathZigzagDualFun K hn ⟨OrderDual.toDual ⟨i.1 + 1, by omega⟩, s, t⟩ =
      if s.1 = 0 then
        if t.1 = 0 then pathIdempotent K n ⟨i.1, by omega⟩ - pathVolume K n ⟨i.1, by omega⟩
        else pathBwdArrow K i
      else
        if t.1 = 0 then pathFwdArrow K i
        else pathVolume K n ⟨i.1 + 1, by omega⟩ := by
  rw [pathZigzagDualFun]
  have hn' : i.1 + 1 ≠ n := by have := i.isLt; omega
  simp [hn', show i.1 + 1 - 1 = i.1 by omega]

/-- The paper's stated "dual basis" matrix from `main.tex` lines 534–543 (which uses $e_i$
instead of $e_i - \mathrm{vol}_i$). It is the dual basis for `TauCeti.zigzagTrace` (where
$\tau_0(e_i) = 0$), NOT for the paper's trace `pathZigzagTrace` (where $\tau(e_i) = 1$). -/
noncomputable def paperStatedDualBasis (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
  let k := (OrderDual.ofDual p.1).1
  if hk0 : k = 0 then pathVolume K n ⟨0, by omega⟩
  else if hkn : k = n then pathIdempotent K n ⟨n - 1, by omega⟩
  else if p.2.1.1 = 0 then
    if p.2.2.1 = 0 then pathIdempotent K n ⟨k - 1, by omega⟩
    else pathBwdArrow K ⟨k - 1, by omega⟩
  else
    if p.2.2.1 = 0 then pathFwdArrow K ⟨k - 1, by omega⟩
    else pathVolume K n ⟨k, by omega⟩

private lemma pathZigzagDualFun_eq_twistInv_mul (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    pathZigzagDualFun K hn p = pathTraceTwistInv K n * paperStatedDualBasis K hn p := by
  have hinv_a : ∀ i : Fin (n - 1),
      pathTraceTwistInv K n * pathFwdArrow K i = pathFwdArrow K i := fun i ↦ by
    rw [pathFwdArrow_def]; exact pathTraceTwistInv_mul_ofArrow K n (pathFwdDart n i)
  have hinv_b : ∀ i : Fin (n - 1),
      pathTraceTwistInv K n * pathBwdArrow K i = pathBwdArrow K i := fun i ↦ by
    rw [pathBwdArrow_def]; exact pathTraceTwistInv_mul_ofArrow K n (pathBwdDart n i)
  rcases p with ⟨μ, s, t⟩
  dsimp [pathZigzagDualFun, paperStatedDualBasis]
  split_ifs <;>
    simp [pathTraceTwistInv_mul_pathIdempotent, hinv_a, hinv_b, pathTraceTwistInv_mul_pathVolume]

private lemma paperStatedDualBasis_eq_dual_index (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    paperStatedDualBasis K hn p =
      zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (zigzagDualIndex (SimpleGraph.pathGraph n) (pathCellToZigzagIndex n hn p)) := by
  rcases p with ⟨μ, s, t⟩
  revert s t
  obtain ⟨k, hμ⟩ : ∃ k : Fin (n + 1), μ = OrderDual.toDual k := ⟨OrderDual.ofDual μ, rfl⟩
  subst μ
  intro s t
  by_cases hk0 : k.1 = 0
  · have hk : k = 0 := Fin.ext hk0
    subst hk
    rw [pathCellToZigzagIndex_zero, zigzagDualIndex_inl, zigzagBasis_apply,
      zigzagBasisFun_inr_inr, ← pathVolume_def, paperStatedDualBasis]
    simp
  · by_cases hkn : k.1 = n
    · have hk : k = Fin.last n := Fin.ext (by simp [hkn])
      subst hk
      rw [pathCellToZigzagIndex_last, zigzagDualIndex_inr_inr, zigzagBasis_apply,
        zigzagBasisFun_inl, ← pathIdempotent_def, paperStatedDualBasis]
      simp [show n ≠ 0 by omega]
    · have h0k : 0 < k.1 := Nat.pos_of_ne_zero hk0
      obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), k.1 = i.1 + 1 :=
        ⟨⟨k.1 - 1, by have := k.isLt; omega⟩, (Nat.sub_add_cancel h0k).symm⟩
      have hik : i.1 + 1 < n + 1 :=
        Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub i.isLt) (Nat.le_refl n))
      have hk_eq : k = ⟨i.1 + 1, hik⟩ := Fin.ext hi
      subst hk_eq
      rw [pathCellToZigzagIndex_mid hn i s t, paperStatedDualBasis]
      have hin : i.1 + 1 ≠ n := by have := i.isLt; omega
      simp only [OrderDual.ofDual_toDual, Nat.add_one_ne_zero, ↓reduceDIte, hin,
        Nat.add_sub_cancel]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hfin2 s.1 with hs | hs <;> rcases hfin2 t.1 with ht | ht
      · simp [hs, ht, pathIdempotent_def]
      · simp [hs, ht, pathBwdArrow_def]
      · simp [hs, ht, pathFwdArrow_def]
      · simp [hs, ht, pathVolume_def]

/-- **True dual basis** of `pathCellularBasis` under the paper's symmetrizing trace
`pathZigzagTrace`, correcting the missing `- pathVolume` terms in `main.tex` lines 534–543. -/
theorem pathZigzagDualBasis_apply (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    cellularDualBasis (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) p =
      pathZigzagDualFun K hn p := by
  rw [cellularDualBasis_def]
  refine (congrFun ((isSymmetrizingTrace_pathZigzagTrace K hn).eq_dualBasis_of_apply_mul
    (pathCellularBasis K hn).basis (D := pathZigzagDualFun K hn) fun i j ↦ ?_) p).symm
  rw [pathZigzagTrace_eq_zigzagTrace_mul, pathZigzagDualFun_eq_twistInv_mul, mul_assoc,
    ← mul_assoc (pathTraceTwist K n), pathTraceTwist_mul_inv, one_mul,
    paperStatedDualBasis_eq_dual_index, pathCellularBasis_basis_apply, zigzagBasis_apply,
    zigzagBasis_apply, ← zigzagTracePairing_apply, zigzagTracePairing_zigzagBasisFun,
    zigzagDualIndex_zigzagDualIndex]
  have hinj : Function.Injective (pathCellToZigzagIndex n hn) :=
    (pathCellToZigzagIndex n hn).injective
  simp only [hinj.eq_iff]

/-- **Discrepancy witness (for all $n \ge 2$ and every field $K$)**: the paper's stated dual-basis
entry $D^{\text{paper},1}_{1,1} = e_1$ (0-based `e 0`) in Block 1 violates the dual-basis
condition $\tau(C^0_{1,1} D^1_{1,1}) = 0$, evaluating to $1 \ne 0$ instead. -/
theorem paperStatedDualBasis_violates_biorthogonality (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    let i0 : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ :=
      ⟨OrderDual.toDual 0, pathCellIdxZero _, pathCellIdxZero _⟩
    let i1 : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ :=
      ⟨OrderDual.toDual ⟨1, by omega⟩, pathCellIdxZero _, pathCellIdxZero _⟩
    pathZigzagTrace K hn ((pathCellularBasis K hn).basis i0 * paperStatedDualBasis K hn i1) = 1 ∧
      pathZigzagTrace K hn ((pathCellularBasis K hn).basis i0 * paperStatedDualBasis K hn i1) ≠
        (0 : K) := by
  intro i0 i1
  have hC : (pathCellularBasis K hn).basis i0 = pathIdempotent K n ⟨0, by omega⟩ :=
    pathCellularBasis_basis_zero K hn _ _
  have hD : paperStatedDualBasis K hn i1 = pathIdempotent K n ⟨0, by omega⟩ := by
    dsimp only [paperStatedDualBasis, i1]
    have h1n : (1 : ℕ) ≠ n := by omega
    simp [h1n]
  have hmul : (pathCellularBasis K hn).basis i0 * paperStatedDualBasis K hn i1 =
      pathIdempotent K n ⟨0, by omega⟩ := by
    rw [hC, hD, pathIdempotent_def]
    exact zigzagMk_vertexIdempotent_mul_self K (SimpleGraph.pathGraph n) ⟨0, by omega⟩
  rw [hmul, pathZigzagTrace_idempotent]
  exact ⟨rfl, one_ne_zero⟩

/-- **Explicit $n = 2$ counterexample to lines 534–543**: for $n = 2$ over any field $K$, the
paper's stated matrix is not the dual basis of `pathCellularBasis` under `pathZigzagTrace`. -/
theorem paperStatedDualBasis_not_dual_n_eq_two (K : Type*) [Field K] :
    paperStatedDualBasis K (le_refl 2) ≠
      ⇑(cellularDualBasis (pathCellularBasis K (le_refl 2))
        (isSymmetrizingTrace_pathZigzagTrace K (le_refl 2))) := by
  intro heq
  let i0 : Σ μ : (Fin 3)ᵒᵈ, pathCellIdx 2 μ × pathCellIdx 2 μ :=
    ⟨OrderDual.toDual 0, pathCellIdxZero _, pathCellIdxZero _⟩
  let i1 : Σ μ : (Fin 3)ᵒᵈ, pathCellIdx 2 μ × pathCellIdx 2 μ :=
    ⟨OrderDual.toDual ⟨1, by omega⟩, pathCellIdxZero _, pathCellIdxZero _⟩
  have hne : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg (fun x : Σ μ : (Fin 3)ᵒᵈ, pathCellIdx 2 μ × pathCellIdx 2 μ ↦
      (OrderDual.ofDual x.1).1) h
    simp [i0, i1] at hv
  have h0 := apply_basis_mul_cellularDualBasis (pathCellularBasis K (le_refl 2))
    (isSymmetrizingTrace_pathZigzagTrace K (le_refl 2)) i0 i1
  rw [ite_eq_right hne, ← heq] at h0
  exact (paperStatedDualBasis_violates_biorthogonality K (le_refl 2)).2 h0

/-- General $n \ge 2$ form: the paper's stated matrix `paperStatedDualBasis` differs from the true
dual basis `cellularDualBasis` under `pathZigzagTrace`. -/
theorem paperStatedDualBasis_not_dual (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    paperStatedDualBasis K hn ≠
      ⇑(cellularDualBasis (pathCellularBasis K hn)
        (isSymmetrizingTrace_pathZigzagTrace K hn)) := by
  intro heq
  let i0 : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ :=
    ⟨OrderDual.toDual 0, pathCellIdxZero _, pathCellIdxZero _⟩
  let i1 : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ :=
    ⟨OrderDual.toDual ⟨1, by omega⟩, pathCellIdxZero _, pathCellIdxZero _⟩
  have hne : i0 ≠ i1 := fun h ↦ by
    have hv := congrArg (fun x : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ ↦
      (OrderDual.ofDual x.1).1) h
    simp [i0, i1] at hv
  have h0 := apply_basis_mul_cellularDualBasis (pathCellularBasis K hn)
    (isSymmetrizingTrace_pathZigzagTrace K hn) i0 i1
  rw [ite_eq_right hne, ← heq] at h0
  exact (paperStatedDualBasis_violates_biorthogonality K hn).2 h0

/-- Under `TauCeti.zigzagTrace` ($\tau_0(e_i) = 0, \tau_0(\mathrm{vol}_i) = 1$), the paper's
stated matrix IS the exact dual basis. -/
theorem paperStatedDualBasis_eq_zigzagTrace_dualBasis (K : Type*) [Field K] {n : ℕ}
    (hn : 2 ≤ n) :
    paperStatedDualBasis K hn =
      ⇑(cellularDualBasis (pathCellularBasis K hn)
        (isSymmetrizingTrace_pathStandardZigzagTrace K hn)) := by
  rw [cellularDualBasis_def]
  refine (isSymmetrizingTrace_pathStandardZigzagTrace K hn).eq_dualBasis_of_apply_mul
    (pathCellularBasis K hn).basis fun i j ↦ ?_
  rw [paperStatedDualBasis_eq_dual_index, pathCellularBasis_basis_apply, zigzagBasis_apply,
    zigzagBasis_apply, ← zigzagTracePairing_apply, zigzagTracePairing_zigzagBasisFun,
    zigzagDualIndex_zigzagDualIndex]
  have hinj : Function.Injective (pathCellToZigzagIndex n hn) :=
    (pathCellToZigzagIndex n hn).injective
  simp only [hinj.eq_iff]

/-! ### 3. Cell Center Generators $x_\lambda$, Span $L(A)$, and Dimension $\dim_K L(A) = n$ -/

theorem pathCellCenterElem_zero (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    cellCenterElem (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
      (OrderDual.toDual 0) = pathVolume K n ⟨0, by omega⟩ := by
  let t0 := pathCellIdxZero (n := n) (OrderDual.toDual 0)
  rw [cellCenterElem_eq_sum _ _ _ t0]
  have huniq : ∀ s : pathCellIdx n (OrderDual.toDual 0), s = t0 := fun s ↦
    Subtype.ext ((s.2 (Or.inl rfl)).trans (pathCellIdxZero_val _).symm)
  rw [Finset.sum_eq_single t0]
  · rw [pathCellularBasis_basis_zero, pathZigzagDualBasis_apply, pathZigzagDualFun_zero,
      pathIdempotent_def, pathVolume_def, zigzagMk_vertexIdempotent_mul_zigzagVolume]
  · intro s _ hs; exact absurd (huniq s) hs
  · intro h; exact absurd (Finset.mem_univ t0) h

theorem pathCellCenterElem_last (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    cellCenterElem (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
      (OrderDual.toDual (Fin.last n)) = pathVolume K n ⟨n - 1, by omega⟩ := by
  let t0 := pathCellIdxZero (n := n) (OrderDual.toDual (Fin.last n))
  rw [cellCenterElem_eq_sum _ _ _ t0]
  have huniq : ∀ s : pathCellIdx n (OrderDual.toDual (Fin.last n)), s = t0 := fun s ↦
    Subtype.ext ((s.2 (Or.inr (Fin.val_last n))).trans (pathCellIdxZero_val _).symm)
  rw [Finset.sum_eq_single t0]
  · rw [pathCellularBasis_basis_last, pathZigzagDualBasis_apply, pathZigzagDualFun_last,
      mul_sub, pathVolume_def, pathIdempotent_def, zigzagVolume_mul_zigzagMk_vertexIdempotent,
      zigzagVolume_mul_zigzagVolume, sub_zero]
  · intro s _ hs; exact absurd (huniq s) hs
  · intro h; exact absurd (Finset.mem_univ t0) h

theorem pathCellCenterElem_mid (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    cellCenterElem (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
      (OrderDual.toDual ⟨i.1 + 1, by omega⟩) =
      pathVolume K n ⟨i.1, by omega⟩ + pathVolume K n ⟨i.1 + 1, by omega⟩ := by
  let μ : (Fin (n + 1))ᵒᵈ := OrderDual.toDual ⟨i.1 + 1, by omega⟩
  have h0 : (OrderDual.ofDual μ).1 ≠ 0 := by dsimp [μ]; omega
  have hn' : (OrderDual.ofDual μ).1 ≠ n := by dsimp [μ]; have := i.isLt; omega
  let t0 := pathCellIdxZero μ
  let t1 := pathCellIdxOne h0 hn'
  rw [cellCenterElem_eq_sum _ _ _ t0]
  let e : pathCellIdx n μ ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun m ↦ ⟨m, fun h ↦ by rcases h with h | h <;> contradiction⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum : (∑ s : pathCellIdx n μ, (pathCellularBasis K hn).basis ⟨μ, s, t0⟩ *
      cellularDualBasis (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
        ⟨μ, s, t0⟩) =
      (pathCellularBasis K hn).basis ⟨μ, t0, t0⟩ *
        cellularDualBasis (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
          ⟨μ, t0, t0⟩ +
      (pathCellularBasis K hn).basis ⟨μ, t1, t0⟩ *
        cellularDualBasis (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
          ⟨μ, t1, t0⟩ := by
    have he0 : e.symm 0 = t0 := Subtype.ext (pathCellIdxZero_val _).symm
    have he1 : e.symm 1 = t1 := Subtype.ext (pathCellIdxOne_val h0 hn').symm
    refine (Fintype.sum_equiv e _ (fun m ↦ (pathCellularBasis K hn).basis ⟨μ, e.symm m, t0⟩ *
      cellularDualBasis (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
        ⟨μ, e.symm m, t0⟩) fun _ ↦ rfl).trans ?_
    rw [Fin.sum_univ_two, he0, he1]
  rw [hsum, pathCellularBasis_basis_mid K hn i t0 t0, pathCellularBasis_basis_mid K hn i t1 t0,
    pathZigzagDualBasis_apply, pathZigzagDualBasis_apply,
    pathZigzagDualFun_mid K hn i t0 t0, pathZigzagDualFun_mid K hn i t1 t0]
  simp only [t0, t1, pathCellIdxZero_val, pathCellIdxOne_val, ↓reduceIte, one_ne_zero, mul_sub]
  rw [pathBwdArrow_mul_pathFwdArrow, pathVolume_def, pathIdempotent_def,
    zigzagVolume_mul_zigzagMk_vertexIdempotent, zigzagVolume_mul_zigzagVolume, sub_zero]

/-- $L(A)$ equals the $K$-span of the $n$ volume classes $\mathrm{vol}_0, \dots,
\mathrm{vol}_{n-1}$. -/
theorem pathCellCenterSubmodule_eq_span_volume (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn) =
      Submodule.span K (Set.range (pathVolume K n)) := by
  let c := pathCellularBasis K hn
  let hτ := isSymmetrizingTrace_pathZigzagTrace K hn
  apply le_antisymm
  · rw [cellCenterSubmodule_def, Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    let k : Fin (n + 1) := OrderDual.ofDual μ
    have hμ : μ = OrderDual.toDual k := rfl
    by_cases hk0 : k.1 = 0
    · have hk : k = 0 := Fin.ext hk0
      rw [hμ, hk, pathCellCenterElem_zero]
      exact subset_span ⟨⟨0, by omega⟩, rfl⟩
    · by_cases hkn : k.1 = n
      · have hk : k = Fin.last n := Fin.ext hkn
        rw [hμ, hk, pathCellCenterElem_last]
        exact subset_span ⟨⟨n - 1, by omega⟩, rfl⟩
      · have hk : k = ⟨(k.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hμ, hk, pathCellCenterElem_mid K hn ⟨k.1 - 1, by omega⟩]
        exact Submodule.add_mem _ (subset_span ⟨⟨k.1 - 1, by omega⟩, rfl⟩)
          (subset_span ⟨⟨k.1 - 1 + 1, by omega⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hind : ∀ (m : ℕ) (hm : m < n), pathVolume K n ⟨m, hm⟩ ∈ cellCenterSubmodule c hτ := by
      intro m
      induction m with
      | zero =>
        intro hm; rw [← pathCellCenterElem_zero K hn]
        exact cellCenterElem_mem_cellCenterSubmodule c hτ _
      | succ m ih =>
        intro hm
        have hm1 := ih (by omega)
        have hmid := cellCenterElem_mem_cellCenterSubmodule c hτ
          (OrderDual.toDual ⟨m + 1, by omega⟩)
        rw [pathCellCenterElem_mid K hn ⟨m, by omega⟩] at hmid
        simpa [add_sub_cancel_left] using Submodule.sub_mem _ hmid hm1
    exact hind j.1 j.2

/-- $\dim_K L(A) = n$ for the linear-quiver zigzag algebra ($n \ge 2$). -/
theorem finrank_pathCellCenterSubmodule (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K
      (cellCenterSubmodule (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)) =
      n := by
  rw [pathCellCenterSubmodule_eq_span_volume]
  have hfun : pathVolume K n = zigzagVolume K (SimpleGraph.pathGraph n) :=
    funext (pathVolume_def K n)
  have hli : LinearIndependent K (pathVolume K n) := by
    rw [hfun]
    exact linearIndependent_zigzagVolume (pathGraph_noIsolated hn)
  simpa using finrank_span_eq_card hli

/-- The coefficient matrix of the $n + 1$ cell-center generators $x_0, \dots, x_n$ in the volume
basis (`main.tex` lines 559–566). -/
def pathCellCenterMatrix (K : Type*) [Ring K] (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) K :=
  Matrix.of fun i j ↦ if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0

theorem pathCellCenterMatrix_def (K : Type*) [Ring K] (n : ℕ) :
    pathCellCenterMatrix K n = Matrix.of fun i j ↦ if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem pathCellCenterMatrix_apply (K : Type*) [Ring K] {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    pathCellCenterMatrix K n i j = if i.1 = j.1 ∨ i.1 = j.1 + 1 then 1 else 0 := (rfl)

theorem pathCellCenterElem_eq_sum_pathCellCenterMatrix (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n + 1)) :
    cellCenterElem (pathCellularBasis K hn) (isSymmetrizingTrace_pathZigzagTrace K hn)
      (OrderDual.toDual i) =
      ∑ j : Fin n, pathCellCenterMatrix K n i j • pathVolume K n j := by
  by_cases hi0 : i.1 = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi; rw [pathCellCenterElem_zero]; symm
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro j _ hj
      have hj0 : (0 : ℕ) ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hin : i.1 = n
    · have hi : i = Fin.last n := Fin.ext (by simp [hin])
      subst hi; rw [pathCellCenterElem_last]; symm
      rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · have h1 : pathCellCenterMatrix K n (Fin.last n) ⟨n - 1, by omega⟩ = 1 := by
          simp only [pathCellCenterMatrix_apply, Fin.val_last]
          exact ite_eq_left (Or.inr (by omega))
        rw [h1, one_smul]
      · intro j _ hj
        have hjlt := j.isLt
        have hjn : n ≠ j.1 ∧ n ≠ j.1 + 1 :=
          ⟨by omega, fun h ↦ hj (Fin.ext (by dsimp; omega))⟩
        simp [hjn.1, hjn.2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi, pathCellCenterElem_mid K hn ⟨i.1 - 1, by omega⟩]; symm
      have hne : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add ⟨i.1 - 1, by omega⟩ ⟨i.1, by omega⟩ hne]
      · simp [show i.1 - 1 + 1 = i.1 by omega]
      · intro j _ ⟨hj1, hj2⟩
        have h1 : j.1 ≠ i.1 - 1 := fun h ↦ hj1 (Fin.ext h)
        have h2 : j.1 ≠ i.1 := fun h ↦ hj2 (Fin.ext h)
        simp only [pathCellCenterMatrix_apply]
        rw [ite_eq_right (by omega), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h

end Papers.arxiv_0911_4576
