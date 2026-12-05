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

public import Papers.arxiv_0909_0361.GrassmannianDrinfeldUniqueness
public import Papers.arxiv_0909_0361.GrassmannianToricBridge

/-!
# Classification of Cluster-Compatible Poisson Structures in Grassmannians

This module combines the cluster-compatibility classification (`ToricCompatibility`), the initial
Grassmannian seed invariants (`GrassmannianGridQuiver`, `GrassmannianTorusInvariance`,
`GrassmannianClusterCompat`), the toric-deformation bridge (`GrassmannianToricBridge`), and Drinfeld
uniqueness (`GrassmannianDrinfeldUniqueness`) to establish **Theorem 4.3** and
**Theorem 1.1** of Gekhtman, Shapiro, Stolin, and Vainshtein
(`arXiv:0909.0361v1`, `poisongrass2.tex`), together with a concrete $G_2(4)$ joint non-vacuity
witness and a concrete $G_2(4)$ pure-toric counterexample to the unrestricted scalar-multiple
statement, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».stdGrassmannianSeed`: standard initial extended cluster seed
  $(\mathbf{x}(k, n), \widetilde{B})$ inside `GrassmannianRatField K k n`.
- `Papers.«arxiv-0909.0361».isClusterCompatible_stdGrassmannianSeed_iff`: complete
  parametrization of all cluster-compatible Poisson brackets on $G_k(n)$ as
  `grassmannianScaledRatBracket c S hkn.le` ($c \in K$, `S : CartanSkewMatrix K n`).
- `Papers.«arxiv-0909.0361».isClusterCompatible_grassmannianScaledRatBracket`,
  `Papers.«arxiv-0909.0361».isClusterCompatible_grassmannianRatBracket`,
  `Papers.«arxiv-0909.0361».isClusterCompatible_of_isPoissonHomogeneousRat`,
  `Papers.«arxiv-0909.0361».isClusterCompatible_iff_exists_poissonHomogeneous`:
  unconditional equivalence between cluster compatibility and Poisson homogeneity with respect to
  $c R_0 + S \pi_0$.
- `Papers.«arxiv-0909.0361».isClusterCompatible_iff_exists_poissonHomogeneous_one_of_isEmpty`,
  `Papers.«arxiv-0909.0361».isClusterCompatible_iff_smul_grassmannianRatBracket`,
  `Papers.«arxiv-0909.0361».exists_nonzero_smul_poissonHomogeneous_one_iff`: sharp classification
  with respect to $R_S = R_0 + S \pi_0$ separating the empty-mutable case ($k = 1$ or $k = n - 1$)
  and the non-degenerate scalar locus from nonzero pure-toric brackets ($c = 0, S \ne 0$).
- `Papers.«arxiv-0909.0361».g24_joint_nonvacuity_witness`: explicit $G_2(4)$ rational witness
  simultaneously satisfying all Theorem 2.1 / Proposition 2.2 hypotheses and Theorems 4.3 / 1.1.
- `Papers.«arxiv-0909.0361».g24_pureToric_counterexample`: explicit nonzero pure-toric compatible
  bracket on $G_2(4)$ over any characteristic-zero field `K` not equal to any scalar multiple of
  `grassmannianRatBracket S`.

## Source correspondence

- `poisongrass2.tex`:
  - Section 1, Theorem 1.1 (lines 241–246) and Section 4.2, Theorem 4.3
    (lines 781–801): `Papers.«arxiv-0909.0361».stdGrassmannianSeed`,
    `Papers.«arxiv-0909.0361».isClusterCompatible_stdGrassmannianSeed_iff`,
    `Papers.«arxiv-0909.0361».isClusterCompatible_grassmannianRatBracket`,
    `Papers.«arxiv-0909.0361».isClusterCompatible_iff_exists_poissonHomogeneous`,
    `Papers.«arxiv-0909.0361».isClusterCompatible_iff_smul_grassmannianRatBracket`,
    `Papers.«arxiv-0909.0361».exists_nonzero_smul_poissonHomogeneous_one_iff`,
    `Papers.«arxiv-0909.0361».g24_joint_nonvacuity_witness`,
    `Papers.«arxiv-0909.0361».g24_pureToric_counterexample`.

## Formalization notes

- Lines 244–245 and 783–786 state that up to a scalar multiple every compatible Poisson bracket on
  $G_k(n)$ is Poisson homogeneous with respect to $R_S$; when $2 \le k \le n - 2$ (e.g. $G_2(4)$,
  `g24_pureToric_counterexample`), nonzero pure-toric compatible brackets ($c = 0$, $S \ne 0$,
  Poisson homogeneous with respect to $S \pi_0$) are compatible yet fail to be scalar multiples of
  any `grassmannianRatBracket S`.
-/

public section

namespace Papers.arxiv_0909_0361

open Matrix
universe u

/-! ### Standard Grassmannian Cluster Seed and Hypothesis Verification -/

section GrassmannianSeedAndAssumptions

/-- Standard initial extended cluster seed $(\mathbf{x}(k, n), \widetilde{B})$ in
`GrassmannianRatField K k n`, obtained by transporting `stdExtendedSeed` along
`grassmannianClusterFieldEquiv K hk hkn`. -/
noncomputable def stdGrassmannianSeed (K : Type u) [Field K] {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) :
    ExtendedSeed (mutableRowEmb k n) (GrassmannianRatField K k n) :=
  (stdExtendedSeed K (mutableRowEmb k n) (grassmannianTauCetiExchange k n)).mapAlgEquiv
    (grassmannianClusterFieldEquiv K hk hkn)

/-- Definitional formula for `stdGrassmannianSeed`. -/
theorem stdGrassmannianSeed_def (K : Type u) [Field K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    stdGrassmannianSeed K hk hkn =
      (stdExtendedSeed K (mutableRowEmb k n) (grassmannianTauCetiExchange k n)).mapAlgEquiv
        (grassmannianClusterFieldEquiv K hk hkn) := by rfl

/-- Initial cluster variables of `stdGrassmannianSeed K hk hkn` are the Plücker ratios
$x(i, j) / x_{[k]}$ represented in `GrassmannianRatField K k n`. -/
@[simp, grind =] theorem stdGrassmannianSeed_x (K : Type u) [Field K] {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) (p : Fin k × Fin (n - k)) :
    (stdGrassmannianSeed K hk hkn).x p =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn p.1 p.2) := by
  rw [stdGrassmannianSeed_def, ExtendedSeed.mapAlgEquiv_x_apply, stdExtendedSeed_x,
    stdExtendedCluster_apply]
  exact grassmannianClusterFieldEquiv_algebraMap_X K hk hkn p

/-- Underlying `TauCeti.ExchangeMatrix` of `stdGrassmannianSeed K hk hkn`. -/
@[simp, grind =] theorem stdGrassmannianSeed_E (K : Type u) [Field K] {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k < n) :
    (stdGrassmannianSeed K hk hkn).E = grassmannianTauCetiExchange k n := by
  rw [stdGrassmannianSeed_def, ExtendedSeed.mapAlgEquiv_E, stdExtendedSeed_E]

private lemma isSkewPrincipal_grassmannianTauCetiExchange (k n : ℕ) :
    IsSkewPrincipal (grassmannianTauCetiExchange k n) :=
  (isSkewPrincipal_iff _).mpr fun a b ↦ by
    have hsk := congrFun (congrFun (transpose_grassmannianQuiverMatrix k n) a.1) b.1
    simpa [grassmannianTauCetiExchange_matrix, Matrix.transpose_apply,
      grassmannianExchangeMatrix_apply, mutableRowEmb_apply] using hsk

private lemma isIrreducibleMatrix_grassmannianTauCetiExchange (k n : ℕ) :
    IsIrreducibleMatrix
      ((grassmannianTauCetiExchange k n).matrix.submatrix (mutableRowEmb k n) id) := by
  refine isIrreducibleMatrix_of_connected fun u v ↦ ?_
  have h := principal_grassmannianExchangeMatrix_connected v u
  have hrev : Relation.ReflTransGen
      (fun a b ↦ ((grassmannianTauCetiExchange k n).matrix.submatrix
        (mutableRowEmb k n) id) a b ≠ 0) u v := by
    induction h with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      refine Relation.ReflTransGen.head ?_ ih
      simpa [grassmannianTauCetiExchange_matrix, Matrix.transpose_apply,
        grassmannianExchangeMatrix_apply, mutableRowEmb_apply] using hbc
  exact hrev

private lemma hExt_grassmannian (k n : ℕ) (u : MutableGridIndex k n) (v : Fin k × Fin (n - k)) :
    grassmannianQuiverMatrix k n (mutableRowEmb k n u) v =
      extMatrixOfExchange (grassmannianTauCetiExchange k n) u v := by
  rw [extMatrixOfExchange_apply, grassmannianTauCetiExchange_matrix, Matrix.transpose_apply,
    grassmannianExchangeMatrix_apply, mutableRowEmb_apply]

private lemma rank_grassmannianTauCetiExchange (k n : ℕ) :
    LinearIndependent ℚ
      (fun u : MutableGridIndex k n ↦
        (extMatrixOfExchange (grassmannianTauCetiExchange k n)).map (Int.cast : ℤ → ℚ) u) := by
  simpa [extMatrixOfExchange_def, transpose_grassmannianTauCetiExchange_matrix] using
    linearIndependent_rows_grassmannianExchangeMatrix ℚ k n

private lemma tau_stdClusterOmega_submatrix_row {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) :
    let Bhat := grassmannianQuiverMatrix k n
    let κ := defaultTauDiag (mutableRowEmb k n)
    let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
    (AK * stdClusterOmega K k n * AKᵀ).submatrix (mutableRowEmb k n) id =
      (1 : K) • (extMatrixOfExchange (grassmannianTauCetiExchange k n)).map (Int.cast : ℤ → K) := by
  intro Bhat κ AK
  have hrow : ∀ (u : MutableGridIndex k n) (p : Fin k × Fin (n - k)),
      AK (mutableRowEmb k n u) p = (grassmannianExchangeMatrix k n u p : K) := fun u p ↦ by
    have hd : Matrix.diagonal κ (mutableRowEmb k n u) p = 0 := by
      by_cases hp : mutableRowEmb k n u = p
      · rw [← hp, Matrix.diagonal_apply_eq]
        exact defaultTauDiag_row (mutableRowEmb k n) u
      · exact Matrix.diagonal_apply_ne _ hp
    dsimp only [AK, Bhat]
    rw [Matrix.map_apply, tauExponentMatrix_apply, hd, add_zero, mutableRowEmb_apply,
      grassmannianExchangeMatrix_apply]
  have hcol : ∀ (p : Fin k × Fin (n - k)) (v : MutableGridIndex k n),
      AK p (mutableRowEmb k n v) = -(grassmannianExchangeMatrix k n v p : K) := fun p v ↦ by
    have hd : Matrix.diagonal κ p (mutableRowEmb k n v) = 0 := by
      by_cases hp : p = mutableRowEmb k n v
      · rw [hp, Matrix.diagonal_apply_eq]
        exact defaultTauDiag_row (mutableRowEmb k n) v
      · exact Matrix.diagonal_apply_ne _ hp
    have hsk := congrFun (congrFun (transpose_grassmannianQuiverMatrix k n) v.1) p
    rw [Matrix.transpose_apply, Matrix.neg_apply] at hsk
    have hsk' : Bhat p (mutableRowEmb k n v) = -grassmannianQuiverMatrix k n v.1 p := by
      dsimp [Bhat]; rw [mutableRowEmb_apply, hsk]
    simp only [AK, Matrix.map_apply, tauExponentMatrix_apply, hd, add_zero, hsk', Int.cast_neg,
      grassmannianExchangeMatrix_apply]
  ext u v
  simp only [Matrix.submatrix_apply, id_eq, Matrix.smul_apply, smul_eq_mul, one_mul,
    Matrix.map_apply, extMatrixOfExchange_apply, grassmannianTauCetiExchange_matrix,
    Matrix.transpose_apply]
  rw [Matrix.mul_apply]
  have hleft : ∀ p : Fin k × Fin (n - k),
      (AK * stdClusterOmega K k n) (mutableRowEmb k n u) p = if p = u.1 then -1 else 0 := fun p ↦ by
    rw [Matrix.mul_apply]
    have hEq : (∑ q, AK (mutableRowEmb k n u) q * stdClusterOmega K k n q p) =
        ((grassmannianExchangeMatrix k n).map (Int.cast : ℤ → K) * stdClusterOmega K k n) u p := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hrow u q, Matrix.map_apply]
    rw [hEq, grassmannianExchangeMatrix_mul_stdClusterOmega K hk hkn u p]
  simp_rw [hleft]
  rw [Finset.sum_eq_single (mutableRowEmb k n u)]
  · rw [Matrix.transpose_apply, hcol v u, mutableRowEmb_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), neg_one_mul, neg_neg]
  · intro p _ hp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simpa [mutableRowEmb_apply] using hp)),
      zero_mul]
  · simp

private def frozenEquivStable (k n : ℕ) :
    FrozenIndex (mutableRowEmb k n) ≃ StableGridIndex k n where
  toFun s := ⟨s.1, fun h ↦ s.2 (Finset.mem_image.mpr
    ⟨⟨s.1, h⟩, Finset.mem_univ _, mutableRowEmb_apply _⟩)⟩
  invFun s := ⟨s.1, fun h ↦ by
    obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h
    rw [mutableRowEmb_apply] at hu
    exact s.2 (hu ▸ u.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def frozenGridEquivFin {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    FrozenIndex (mutableRowEmb k n) ≃ Fin (n - 1) :=
  (frozenEquivStable k n).trans (Fintype.equivFinOfCardEq (card_stableGridIndex hk hkn))

private lemma reducedTorusWeight_submatrix_mul (K : Type u) [Field K] {k n : ℕ}
    (e : FrozenIndex (mutableRowEmb k n) ≃ Fin (n - 1))
    (V : Matrix (FrozenIndex (mutableRowEmb k n)) (FrozenIndex (mutableRowEmb k n)) K) :
    let C := (reducedTorusWeightMatrix k n).submatrix id e
    C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ =
      (reducedTorusWeightMatrix k n).map (Int.cast : ℤ → K) * (V.submatrix e.symm e.symm) *
        ((reducedTorusWeightMatrix k n).map (Int.cast : ℤ → K))ᵀ := by
  intro C
  ext p q
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
    id_eq, C]
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
  rw [← Equiv.sum_comp e.symm]
  simp only [Equiv.apply_symm_apply]

private lemma reducedTorusWeight_mul_submatrix (K : Type u) [Field K] {k n : ℕ}
    (e : FrozenIndex (mutableRowEmb k n) ≃ Fin (n - 1))
    (V_red : Matrix (Fin (n - 1)) (Fin (n - 1)) K) :
    let C := (reducedTorusWeightMatrix k n).submatrix id e
    (reducedTorusWeightMatrix k n).map (Int.cast : ℤ → K) * V_red *
        ((reducedTorusWeightMatrix k n).map (Int.cast : ℤ → K))ᵀ =
      C.map (Int.cast : ℤ → K) * (V_red.submatrix e e) * (C.map (Int.cast : ℤ → K))ᵀ := by
  have h := reducedTorusWeight_submatrix_mul K e (V_red.submatrix e e)
  have hsub : (V_red.submatrix e e).submatrix e.symm e.symm = V_red := by
    ext a b; simp
  rw [hsub] at h
  exact h.symm

end GrassmannianSeedAndAssumptions

/-! ### Main Classification Theorems (Theorem 4.3 and Theorem 1.1) -/

section MainClassification

private noncomputable def pullbackBracket {K F₁ F₂ : Type*} [CommRing K] [Ring F₁] [Ring F₂]
    [Algebra K F₁] [Algebra K F₂] (φ : F₁ ≃ₐ[K] F₂) (B : F₂ →ₗ[K] F₂ →ₗ[K] F₂) :
    F₁ →ₗ[K] F₁ →ₗ[K] F₁ where
  toFun u :=
    { toFun := fun v ↦ φ.symm (B (φ u) (φ v))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private lemma isPoissonBracket_pullbackBracket {K F₁ F₂ : Type*} [CommRing K] [CommRing F₁]
    [CommRing F₂] [Algebra K F₁] [Algebra K F₂] (φ : F₁ ≃ₐ[K] F₂)
    {B : F₂ →ₗ[K] F₂ →ₗ[K] F₂} (hB : B.IsPoissonBracket) :
    (pullbackBracket φ B).IsPoissonBracket :=
  (LinearMap.isPoissonBracket_iff _).mpr
    ⟨fun u ↦ by simp [pullbackBracket, hB.apply_self],
      fun u v w ↦ by simp [pullbackBracket, ← map_add, hB.jacobi],
      fun u v w ↦ by simp [pullbackBracket, hB.leibniz_right]⟩

private lemma isPoissonBracket_of_pullbackBracket {K F₁ F₂ : Type*} [CommRing K] [CommRing F₁]
    [CommRing F₂] [Algebra K F₁] [Algebra K F₂] (φ : F₁ ≃ₐ[K] F₂)
    {B : F₂ →ₗ[K] F₂ →ₗ[K] F₂} (hP : (pullbackBracket φ B).IsPoissonBracket) :
    B.IsPoissonBracket :=
  (LinearMap.isPoissonBracket_iff _).mpr
    ⟨fun u ↦ by
        have h := hP.apply_self (φ.symm u)
        simpa [pullbackBracket] using congrArg φ h,
      fun u v w ↦ by
        have h := hP.jacobi (φ.symm u) (φ.symm v) (φ.symm w)
        simpa [pullbackBracket] using congrArg φ h,
      fun u v w ↦ by
        have h := hP.leibniz_right (φ.symm u) (φ.symm v) (φ.symm w)
        simpa [pullbackBracket] using congrArg φ h⟩

private lemma pullbackBracket_eq_iff {K F₁ F₂ : Type*} [CommRing K] [Ring F₁] [Ring F₂]
    [Algebra K F₁] [Algebra K F₂] (φ : F₁ ≃ₐ[K] F₂) (B₂ : F₂ →ₗ[K] F₂ →ₗ[K] F₂)
    (B₁ : F₁ →ₗ[K] F₁ →ₗ[K] F₁) :
    pullbackBracket φ B₂ = B₁ ↔
      ∀ u v : F₁, φ (B₁ u v) = B₂ (φ u) (φ v) := by
  constructor
  · intro h u v
    have huv := DFunLike.congr_fun (DFunLike.congr_fun h u) v
    have := congrArg φ huv
    simpa [pullbackBracket] using this.symm
  · intro h
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    change φ.symm (B₂ (φ u) (φ v)) = B₁ u v
    rw [← h u v, φ.symm_apply_apply]

private lemma pullbackBracket_injective {K F₁ F₂ : Type*} [CommRing K] [Ring F₁] [Ring F₂]
    [Algebra K F₁] [Algebra K F₂] (φ : F₁ ≃ₐ[K] F₂) :
    Function.Injective (pullbackBracket (K := K) φ) := by
  intro B₁ B₂ h
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ φ.symm.injective ?_
  have huv := DFunLike.congr_fun (DFunLike.congr_fun h (φ.symm u)) (φ.symm v)
  simpa [pullbackBracket] using huv

private lemma isLogCanonicalOn_pullbackBracket_iff {K F₁ F₂ I : Type*} [CommRing K]
    [CommRing F₁] [CommRing F₂] [Algebra K F₁] [Algebra K F₂]
    (φ : F₁ ≃ₐ[K] F₂) (B : F₂ →ₗ[K] F₂ →ₗ[K] F₂) (u : I → F₁) (Ω : Matrix I I K) :
    IsLogCanonicalOn B (φ ∘ u) Ω ↔ IsLogCanonicalOn (pullbackBracket φ B) u Ω := by
  simp only [isLogCanonicalOn_iff, Function.comp_apply]
  exact ⟨fun h i j ↦ φ.injective (by simpa [pullbackBracket] using h i j),
    fun h i j ↦ by simpa [pullbackBracket] using congrArg φ (h i j)⟩

private lemma isClusterCompatible_mapAlgEquiv_iff {K F₁ F₂ M I : Type*} [CommRing K] [Field F₁]
    [Field F₂] [Algebra K F₁] [Algebra K F₂] [Fintype I] [DecidableEq M] [DecidableEq I]
    {row : M ↪ I} (φ : F₁ ≃ₐ[K] F₂) (s : ExtendedSeed row F₁)
    (B : F₂ →ₗ[K] F₂ →ₗ[K] F₂) :
    IsClusterCompatible B (s.mapAlgEquiv φ) ↔ IsClusterCompatible (pullbackBracket φ B) s := by
  rw [isClusterCompatible_iff, isClusterCompatible_iff]
  refine and_congr
    ⟨fun h ↦ isPoissonBracket_pullbackBracket φ h, fun h ↦ isPoissonBracket_of_pullbackBracket φ h⟩
    (forall_congr' fun w ↦ exists_congr fun Ω ↦ ?_)
  rw [ExtendedSeed.mapAlgEquiv_mutateWord,
    show ((s.mutateWord w).mapAlgEquiv φ).x = φ ∘ (s.mutateWord w).x from
      funext (ExtendedSeed.mapAlgEquiv_x_apply φ _)]
  exact isLogCanonicalOn_pullbackBracket_iff φ B _ Ω

private lemma pullbackBracket_grassmannianScaledRatBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hk : 1 ≤ k) (hkn : k < n) :
    pullbackBracket (grassmannianClusterFieldEquiv K hk hkn)
        (grassmannianScaledRatBracket c S hkn.le) =
      toricDeformedBracket (c • stdClusterOmega K k n)
        (by rw [Matrix.transpose_smul, transpose_stdClusterOmega, smul_neg])
        (reducedTorusWeightMatrix k n) (cartanReducedSkewMatrix S (by omega))
        (transpose_cartanReducedSkewMatrix S (by omega)) := by
  symm
  rw [eq_comm, pullbackBracket_eq_iff]
  exact (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (isPoissonAlgHom_toricDeformed_clusterFieldEquiv c S hk hkn)

/-- **Complete cluster-compatible classification on $G_k(n)$**: over any characteristic-zero field
$K$ and for all $1 \le k < n$, a Poisson bracket `B_rat` on `GrassmannianRatField K k n` is
compatible with `stdGrassmannianSeed K hk hkn` if and only if
`B_rat = grassmannianScaledRatBracket c S hkn.le` for some `c : K` and `S : CartanSkewMatrix K n`.
-/
theorem isClusterCompatible_stdGrassmannianSeed_iff {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n) :
    IsClusterCompatible B_rat (stdGrassmannianSeed K hk hkn) ↔
      ∃ (c : K) (S : CartanSkewMatrix K n), B_rat = grassmannianScaledRatBracket c S hkn.le := by
  let φ := grassmannianClusterFieldEquiv K hk hkn
  let E := grassmannianTauCetiExchange k n
  let Bhat := grassmannianQuiverMatrix k n
  let κ := defaultTauDiag (mutableRowEmb k n)
  let e := frozenGridEquivFin hk hkn
  let C := (reducedTorusWeightMatrix k n).submatrix id e
  have hSkew := isSkewPrincipal_grassmannianTauCetiExchange k n
  have hRank := rank_grassmannianTauCetiExchange k n
  have hIrred := isIrreducibleMatrix_grassmannianTauCetiExchange k n
  have hBhat := transpose_grassmannianQuiverMatrix k n
  have hExt := hExt_grassmannian k n
  have hκ := defaultTauDiag_row (mutableRowEmb k n)
  have hDet := det_tauExponentMatrix_default_ne_zero hRank hBhat hExt
  have hc₀_tau := tau_stdClusterOmega_submatrix_row (K := K) hk hkn
  have hC : extMatrixOfExchange E * C = 0 := by
    ext u s
    have h0 := congrFun (congrFun (grassmannianTau_reducedTorusWeight_eq_zero k n) u) (e s)
    simpa [E, extMatrixOfExchange_def, transpose_grassmannianTauCetiExchange_matrix, C,
      Matrix.mul_apply] using h0
  have hC_li : LinearIndependent K (fun s : FrozenIndex (mutableRowEmb k n) ↦ fun i ↦
      (C i s : K)) :=
    (linearIndependent_cols_reducedTorusWeightMatrix K hk hkn).comp e e.injective
  have hEquiv := isClusterCompatible_iff_exists_smul_add_toric E hSkew hRank hIrred hBhat hExt hκ
    hDet (transpose_stdClusterOmega K k n) hc₀_tau (fun _ ↦ one_ne_zero) hC hC_li
    (pullbackBracket φ B_rat)
  rw [stdGrassmannianSeed_def, isClusterCompatible_mapAlgEquiv_iff φ _ B_rat, hEquiv]
  constructor
  · rintro ⟨c, V, hV, hB⟩
    let V_red := V.submatrix e.symm e.symm
    have hV_red : V_redᵀ = -V_red := by
      ext a b; simpa [V_red, Matrix.transpose_apply] using congrFun (congrFun hV (e.symm a))
        (e.symm b)
    let S : CartanSkewMatrix K n :=
      (cartanSkewEquivSkewSymm K (by omega)).symm
        ⟨V_red, mem_skewSymmMatrixSubmodule_iff.mpr hV_red⟩
    have hVS : cartanReducedSkewMatrix S (by omega) = V_red :=
      cartanReducedSkewMatrix_symm_eq (by omega) hV_red
    refine ⟨c, S, ?_⟩
    apply pullbackBracket_injective φ
    rw [pullbackBracket_grassmannianScaledRatBracket, toricDeformedBracket_def]
    refine hB.trans ?_
    congr 1
    rw [toricDeformedMatrix_def, hVS, reducedTorusWeight_submatrix_mul]
  · rintro ⟨c, S, rfl⟩
    let V : Matrix (FrozenIndex (mutableRowEmb k n)) (FrozenIndex (mutableRowEmb k n)) K :=
      (cartanReducedSkewMatrix S (by omega)).submatrix e e
    have hV : Vᵀ = -V := by
      ext s₁ s₂
      simp only [V, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply]
      exact congrFun (congrFun (transpose_cartanReducedSkewMatrix S (by omega)) (e s₁)) (e s₂)
    refine ⟨c, V, hV, ?_⟩
    rw [pullbackBracket_grassmannianScaledRatBracket, toricDeformedBracket_def]
    congr 1
    rw [toricDeformedMatrix_def, reducedTorusWeight_mul_submatrix]

/-- Every scaled $S$-deformed Grassmannian bracket `grassmannianScaledRatBracket c S hkn.le` is
compatible with `stdGrassmannianSeed K hk hkn`. -/
theorem isClusterCompatible_grassmannianScaledRatBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hk : 1 ≤ k) (hkn : k < n) :
    IsClusterCompatible (grassmannianScaledRatBracket c S hkn.le)
      (stdGrassmannianSeed K hk hkn) :=
  (isClusterCompatible_stdGrassmannianSeed_iff hk hkn _).mpr ⟨c, S, rfl⟩

/-- **Theorem 1.1 (forward direction)**: every $S$-deformed Grassmannian
Poisson homogeneous bracket `grassmannianRatBracket S hkn.le` ($\Poi_S^{Gr}$, associated with
$R_S = R_0 + S \pi_0$) is compatible with `stdGrassmannianSeed K hk hkn`. -/
theorem isClusterCompatible_grassmannianRatBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (S : CartanSkewMatrix K n) (hk : 1 ≤ k) (hkn : k < n) :
    IsClusterCompatible (grassmannianRatBracket S hkn.le) (stdGrassmannianSeed K hk hkn) := by
  rw [grassmannianRatBracket_def]
  exact isClusterCompatible_grassmannianScaledRatBracket 1 S hk hkn

/-- Any Poisson homogeneous bracket on `GrassmannianRatField K k n` with respect to
$c R_0 + S \pi_0$ is compatible with `stdGrassmannianSeed K hk hkn`. -/
theorem isClusterCompatible_of_isPoissonHomogeneousRat {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n}
    {c : K} {S : CartanSkewMatrix K n} (hHom : IsPoissonHomogeneousRat B_rat c S hkn.le) :
    IsClusterCompatible B_rat (stdGrassmannianSeed K hk hkn) := by
  rw [(isPoissonHomogeneousRat_iff_eq B_rat c S hkn.le).mp hHom]
  exact isClusterCompatible_grassmannianScaledRatBracket c S hk hkn

/-- **Unconditional equivalence with Poisson homogeneity wrt $c R_0 + S \pi_0$**:
`B_rat` is compatible with `stdGrassmannianSeed K hk hkn` iff `B_rat` satisfies
`IsPoissonHomogeneousRat B_rat c S hkn.le` for some `c : K` and `S : CartanSkewMatrix K n`. -/
theorem isClusterCompatible_iff_exists_poissonHomogeneous
    {K : Type u} [Field K] [CharZero K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n) :
    IsClusterCompatible B_rat (stdGrassmannianSeed K hk hkn) ↔
      ∃ (c : K) (S : CartanSkewMatrix K n), IsPoissonHomogeneousRat B_rat c S hkn.le := by
  rw [isClusterCompatible_stdGrassmannianSeed_iff hk hkn]
  exact exists_congr fun c ↦ exists_congr fun S ↦
    (isPoissonHomogeneousRat_iff_eq B_rat c S hkn.le).symm

/-- **Boundary case ($k = 1$ or $k = n - 1$, i.e. `IsEmpty (MutableGridIndex k n)`)**: every
compatible bracket on `GrassmannianRatField K k n` is itself Poisson homogeneous with respect to
$R_S = R_0 + S \pi_0$ (`c = 1`) for some `S : CartanSkewMatrix K n`, without even needing scalar
rescaling. -/
theorem isClusterCompatible_iff_exists_poissonHomogeneous_one_of_isEmpty {K : Type u} [Field K]
    [CharZero K] {k n : ℕ} [IsEmpty (MutableGridIndex k n)] (hk : 1 ≤ k) (hkn : k < n)
    (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n) :
    IsClusterCompatible B_rat (stdGrassmannianSeed K hk hkn) ↔
      ∃ S : CartanSkewMatrix K n, IsPoissonHomogeneousRat B_rat 1 S hkn.le := by
  constructor
  · intro hCompat
    let φ := grassmannianClusterFieldEquiv K hk hkn
    let Bhat := grassmannianQuiverMatrix k n
    let κ := defaultTauDiag (mutableRowEmb k n)
    let e := frozenGridEquivFin hk hkn
    let C := (reducedTorusWeightMatrix k n).submatrix id e
    have hBhat := transpose_grassmannianQuiverMatrix k n
    have hExt := hExt_grassmannian k n
    have hRank := rank_grassmannianTauCetiExchange k n
    have hDet := det_tauExponentMatrix_default_ne_zero hRank hBhat hExt
    have hC_li : LinearIndependent K (fun s : FrozenIndex (mutableRowEmb k n) ↦ fun i ↦
        (C i s : K)) :=
      (linearIndependent_cols_reducedTorusWeightMatrix K hk hkn).comp e e.injective
    have hCompat₀ : IsClusterCompatible (pullbackBracket φ B_rat)
        (stdExtendedSeed K (mutableRowEmb k n) (grassmannianTauCetiExchange k n)) := by
      rwa [stdGrassmannianSeed_def, isClusterCompatible_mapAlgEquiv_iff] at hCompat
    obtain ⟨V, hV, hEq⟩ := exists_smul_toricDeformedBracket_of_isEmpty
      (grassmannianTauCetiExchange k n) hBhat hDet (transpose_stdClusterOmega K k n) hC_li hCompat₀
    let V_red := V.submatrix e.symm e.symm
    have hV_red : V_redᵀ = -V_red := by
      ext a b; simpa [V_red, Matrix.transpose_apply] using congrFun (congrFun hV (e.symm a))
        (e.symm b)
    let S : CartanSkewMatrix K n :=
      (cartanSkewEquivSkewSymm K (by omega)).symm
        ⟨V_red, mem_skewSymmMatrixSubmodule_iff.mpr hV_red⟩
    have hVS : cartanReducedSkewMatrix S (by omega) = V_red :=
      cartanReducedSkewMatrix_symm_eq (by omega) hV_red
    refine ⟨S, (isPoissonHomogeneousRat_iff_eq B_rat 1 S hkn.le).mpr ?_⟩
    apply pullbackBracket_injective φ
    rw [pullbackBracket_grassmannianScaledRatBracket, toricDeformedBracket_def]
    rw [one_smul, toricDeformedBracket_def] at hEq
    refine hEq.trans ?_
    congr 1
    rw [toricDeformedMatrix_def, toricDeformedMatrix_def, hVS, reducedTorusWeight_submatrix_mul,
      one_smul]
  · rintro ⟨S, hHom⟩
    exact isClusterCompatible_of_isPoissonHomogeneousRat hk hkn hHom

/-- **Sharp Theorem 4.3 / Theorem 1.1, general case
($2 \le k \le n - 2$, i.e. `Nonempty (MutableGridIndex k n)`)**: `B_rat` is a scalar multiple
`c • B_S` of a Poisson homogeneous bracket `B_S` wrt $R_S$ iff `B_rat` is compatible with
`stdGrassmannianSeed K hk hkn` and either `B_rat = 0` or its $\tau$-matrix has nonzero mutable
rows (excluding nonzero pure-toric compatible brackets). -/
theorem isClusterCompatible_iff_smul_grassmannianRatBracket {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} [Nonempty (MutableGridIndex k n)] (hk : 1 ≤ k) (hkn : k < n)
    (B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n) :
    (IsClusterCompatible B_rat (stdGrassmannianSeed K hk hkn) ∧
        (B_rat = 0 ∨ ∀ Ω_τ : Matrix (Fin k × Fin (n - k)) (Fin k × Fin (n - k)) K,
          IsLogCanonicalOn B_rat
            (tauCluster (stdGrassmannianSeed K hk hkn).x
              (grassmannianQuiverMatrix k n) (defaultTauDiag (mutableRowEmb k n))) Ω_τ →
            Ω_τ.submatrix (mutableRowEmb k n) id ≠ 0)) ↔
      ∃ (c : K) (S : CartanSkewMatrix K n), B_rat = c • grassmannianRatBracket S hkn.le := by
  let φ := grassmannianClusterFieldEquiv K hk hkn
  let E := grassmannianTauCetiExchange k n
  let Bhat := grassmannianQuiverMatrix k n
  let κ := defaultTauDiag (mutableRowEmb k n)
  let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
  have hSkew := isSkewPrincipal_grassmannianTauCetiExchange k n
  have hRank := rank_grassmannianTauCetiExchange k n
  have hIrred := isIrreducibleMatrix_grassmannianTauCetiExchange k n
  have hBhat := transpose_grassmannianQuiverMatrix k n
  have hExt := hExt_grassmannian k n
  have hκ := defaultTauDiag_row (mutableRowEmb k n)
  have hDet := det_tauExponentMatrix_default_ne_zero hRank hBhat hExt
  have hc₀_tau := tau_stdClusterOmega_submatrix_row (K := K) hk hkn
  have hAK_det : IsUnit AK.det := isUnit_det_tauExponentMatrix_default hRank hBhat hExt
  have hnonzero_tau : ∀ (c : K) (S : CartanSkewMatrix K n), c ≠ 0 →
      ∀ Ω_τ : Matrix (Fin k × Fin (n - k)) (Fin k × Fin (n - k)) K,
        IsLogCanonicalOn (c • grassmannianRatBracket S hkn.le)
          (tauCluster (stdGrassmannianSeed K hk hkn).x Bhat κ) Ω_τ →
          Ω_τ.submatrix (mutableRowEmb k n) id ≠ 0 := by
    intro c S hc Ω_τ hΩ_τ h0
    have hPB : pullbackBracket φ (c • grassmannianRatBracket S hkn.le) =
        toricDeformedBracket (c • stdClusterOmega K k n)
          (by rw [Matrix.transpose_smul, transpose_stdClusterOmega, smul_neg])
          (reducedTorusWeightMatrix k n) (c • cartanReducedSkewMatrix S (by omega))
          (by rw [Matrix.transpose_smul, transpose_cartanReducedSkewMatrix, smul_neg]) := by
      have hsc : c • grassmannianRatBracket S hkn.le =
          grassmannianScaledRatBracket c (c • S) hkn.le := by
        rw [grassmannianRatBracket_def, smul_grassmannianScaledRatBracket, mul_one]
      rw [hsc, pullbackBracket_grassmannianScaledRatBracket]
      congr 1
      ext a b; simp [cartanReducedSkewMatrix_apply]; ring
    have hLog0 : IsLogCanonicalOn (pullbackBracket φ (c • grassmannianRatBracket S hkn.le))
        (tauCluster (stdExtendedCluster K (Fin k × Fin (n - k))) Bhat κ) Ω_τ := by
      have htau : (stdGrassmannianSeed K hk hkn).x = φ ∘ stdExtendedCluster K _ :=
        funext fun j ↦ by
          rw [stdGrassmannianSeed_def, ExtendedSeed.mapAlgEquiv_x_apply, stdExtendedSeed_x]; rfl
      rw [htau, show tauCluster (φ ∘ stdExtendedCluster K _) Bhat κ =
          φ ∘ tauCluster (stdExtendedCluster K _) Bhat κ from
        funext fun j ↦ by simp [tauCluster_apply]] at hΩ_τ
      exact (isLogCanonicalOn_pullbackBracket_iff φ _ _ Ω_τ).mp hΩ_τ
    rw [hPB, toricDeformedBracket_def] at hLog0
    let M := toricDeformedMatrix (c • stdClusterOmega K k n)
      (reducedTorusWeightMatrix k n) (c • cartanReducedSkewMatrix S (by omega))
    have hM_sk : Mᵀ = -M := toricDeformedMatrix_transpose_eq_neg
      (by rw [Matrix.transpose_smul, transpose_stdClusterOmega, smul_neg]) _
      (by rw [Matrix.transpose_smul, transpose_cartanReducedSkewMatrix, smul_neg])
    have hLogM := isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
      (isPoissonBracket_logCanonicalRatBracket M hM_sk) stdExtendedCluster_ne_zero Bhat κ
      (isLogCanonicalOn_logCanonicalRatBracket M hM_sk)
    have hMat_eq : Ω_τ = AK * M * AKᵀ := by
      have h1 := (isLogCanonicalOn_iff_logRatioMatrix_eq _
        (tauCluster_ne_zero stdExtendedCluster_ne_zero Bhat κ) Ω_τ).mp hLog0
      have h2 := (isLogCanonicalOn_iff_logRatioMatrix_eq _
        (tauCluster_ne_zero stdExtendedCluster_ne_zero Bhat κ) (AK * M * AKᵀ)).mp hLogM
      ext p q
      exact (RingHom.injective (algebraMap K (AmbientField K (Fin k × Fin (n - k)))))
        (by simpa using congrFun (congrFun (h1.symm.trans h2) p) q)
    have hkerC : extMatrixOfExchange E * reducedTorusWeightMatrix k n = 0 := by
      simp [E, extMatrixOfExchange_def, grassmannianTau_reducedTorusWeight_eq_zero]
    have hsub := (tauMatrix_toricDeformed_submatrix_frozen (frozenEmb (mutableRowEmb k n)) E
      hExt hκ hkerC (c • stdClusterOmega K k n) (c • cartanReducedSkewMatrix S (by omega))).1
    have hMsub : (AK * M * AKᵀ).submatrix (mutableRowEmb k n) id =
        c • (extMatrixOfExchange E).map (Int.cast : ℤ → K) := by
      rw [hsub]
      ext u v
      have hhc := congrFun (congrFun hc₀_tau u) v
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_apply, smul_eq_mul] at hhc ⊢
      rw [hhc, one_mul]
    rw [hMat_eq, hMsub] at h0
    obtain ⟨u₀⟩ := ‹Nonempty (MutableGridIndex k n)›
    refine hRank.ne_zero u₀ (funext fun p ↦ ?_)
    have hp := mul_eq_zero.mp (congrFun (congrFun h0 u₀) p)
    exact Int.cast_eq_zero.mpr (Int.cast_eq_zero.mp (hp.resolve_left hc : (_ : K) = 0))
  constructor
  · rintro ⟨hCompat, hCond⟩
    obtain ⟨c, S, rfl⟩ := (isClusterCompatible_stdGrassmannianSeed_iff hk hkn B_rat).mp hCompat
    by_cases hc : c = 0
    · subst hc
      rcases hCond with h0 | hnz
      · exact ⟨0, 0, by rw [h0, zero_smul]⟩
      · exfalso
        let M0 := toricDeformedMatrix (0 : Matrix _ _ K) (reducedTorusWeightMatrix k n)
          (cartanReducedSkewMatrix S (by omega))
        have hM0_pb : pullbackBracket φ (grassmannianScaledRatBracket 0 S hkn.le) =
            logCanonicalRatBracket M0 (toricDeformedMatrix_transpose_eq_neg (by simp) _
              (transpose_cartanReducedSkewMatrix S (by omega))) := by
          rw [pullbackBracket_grassmannianScaledRatBracket, toricDeformedBracket_def]
          congr 1; simp [M0, toricDeformedMatrix_def]
        have hLog_tau : IsLogCanonicalOn (grassmannianScaledRatBracket 0 S hkn.le)
            (tauCluster (stdGrassmannianSeed K hk hkn).x Bhat κ) (AK * M0 * AKᵀ) := by
          have htau : (stdGrassmannianSeed K hk hkn).x = φ ∘ stdExtendedCluster K _ :=
            funext fun j ↦ by
              rw [stdGrassmannianSeed_def, ExtendedSeed.mapAlgEquiv_x_apply, stdExtendedSeed_x]
              rfl
          rw [htau, show tauCluster (φ ∘ stdExtendedCluster K _) Bhat κ =
              φ ∘ tauCluster (stdExtendedCluster K _) Bhat κ from
            funext fun j ↦ by simp [tauCluster_apply], isLogCanonicalOn_pullbackBracket_iff, hM0_pb]
          exact isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
            (isPoissonBracket_logCanonicalRatBracket M0 _) stdExtendedCluster_ne_zero Bhat κ
            (isLogCanonicalOn_logCanonicalRatBracket M0 _)
        have hkerC : extMatrixOfExchange E * reducedTorusWeightMatrix k n = 0 := by
          simp [E, extMatrixOfExchange_def, grassmannianTau_reducedTorusWeight_eq_zero]
        have hsub := (tauMatrix_toricDeformed_submatrix_frozen (frozenEmb (mutableRowEmb k n)) E
          hExt hκ hkerC (0 : Matrix _ _ K) (cartanReducedSkewMatrix S (by omega))).1
        exact hnz (AK * M0 * AKᵀ) hLog_tau (by simpa [M0] using hsub)
    · exact ⟨c, c⁻¹ • S, grassmannianScaledRatBracket_eq_smul_ratBracket hc S hkn.le⟩
  · rintro ⟨c, S, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isClusterCompatible_stdGrassmannianSeed_iff hk hkn]
      exact ⟨c, c • S, by
        rw [grassmannianRatBracket_def, smul_grassmannianScaledRatBracket, mul_one]⟩
    · by_cases hc : c = 0
      · subst hc; exact Or.inl (zero_smul _ _)
      · exact Or.inr (hnonzero_tau c S hc)

/-- Nonzero-scalar version of Theorem 4.3 / Theorem 1.1:
for `B_rat ≠ 0` when `2 ≤ k ≤ n - 2`, there exist `r ≠ 0` and `S` such that
`IsPoissonHomogeneousRat (r • B_rat) 1 S hkn.le` iff `B_rat` is compatible with
`stdGrassmannianSeed K hk hkn` and has nonzero $\tau$-mutable block. -/
theorem exists_nonzero_smul_poissonHomogeneous_one_iff {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} [Nonempty (MutableGridIndex k n)] (hk : 1 ≤ k) (hkn : k < n)
    {B_rat : GrassmannianRatField K k n →ₗ[K] GrassmannianRatField K k n →ₗ[K]
      GrassmannianRatField K k n} (hB_ne : B_rat ≠ 0) :
    (∃ (r : K) (S : CartanSkewMatrix K n),
        r ≠ 0 ∧ IsPoissonHomogeneousRat (r • B_rat) 1 S hkn.le) ↔
      (IsClusterCompatible B_rat (stdGrassmannianSeed K hk hkn) ∧
        ∀ Ω_τ : Matrix (Fin k × Fin (n - k)) (Fin k × Fin (n - k)) K,
          IsLogCanonicalOn B_rat
            (tauCluster (stdGrassmannianSeed K hk hkn).x
              (grassmannianQuiverMatrix k n) (defaultTauDiag (mutableRowEmb k n))) Ω_τ →
            Ω_τ.submatrix (mutableRowEmb k n) id ≠ 0) := by
  constructor
  · rintro ⟨r, S, hr, hHom⟩
    rw [isPoissonHomogeneousRat_iff_eq] at hHom
    have hEq : B_rat = r⁻¹ • grassmannianRatBracket S hkn.le := by
      calc B_rat = r⁻¹ • (r • B_rat) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
        _ = r⁻¹ • grassmannianRatBracket S hkn.le := by rw [hHom, grassmannianRatBracket_def]
    have hres :=
      (isClusterCompatible_iff_smul_grassmannianRatBracket hk hkn B_rat).mpr ⟨r⁻¹, S, hEq⟩
    exact ⟨hres.1, hres.2.resolve_left hB_ne⟩
  · intro ⟨hCompat, hnz⟩
    obtain ⟨c, S, hEq⟩ := (isClusterCompatible_iff_smul_grassmannianRatBracket hk hkn B_rat).mp
      ⟨hCompat, Or.inr hnz⟩
    have hc : c ≠ 0 := by intro hc0; subst hc0; rw [zero_smul] at hEq; exact hB_ne hEq
    refine ⟨c⁻¹, S, inv_ne_zero hc, (isPoissonHomogeneousRat_iff_eq _ 1 S hkn.le).mpr ?_⟩
    rw [hEq, smul_smul, inv_mul_cancel₀ hc, one_smul, grassmannianRatBracket_def]

end MainClassification

/-! ### $G_2(4)$ Joint Non-Vacuity Witness and Pure-Toric Erratum Counterexample -/

section G24WitnessAndCounterexample

private def g24Skew4 (K : Type u) [Field K] : CartanSkewMatrix K 4 where
  matrix := Matrix.of ![![0, 1, -1, 0], ![-1, 0, 1, 0], ![1, -1, 0, 0], ![0, 0, 0, 0]]
  transpose_eq_neg := by ext i j; fin_cases i <;> fin_cases j <;> simp
  sum_row_eq_zero i := by fin_cases i <;> simp [Fin.sum_univ_four]

private lemma g24ScaledZero_ne_zero {K : Type u} [Field K] [CharZero K] :
    grassmannianScaledRatBracket (0 : K) (g24Skew4 K) (by omega : 2 ≤ 4) ≠ 0 := by
  intro h0
  let p : Fin 2 × Fin (4 - 2) := (0, 0)
  let q : Fin 2 × Fin (4 - 2) := (0, 1)
  have hpq := DFunLike.congr_fun (DFunLike.congr_fun h0
    (algebraMap (OpenCellPoly K 2 4) (GrassmannianRatField K 2 4) (MvPolynomial.X p)))
    (algebraMap (OpenCellPoly K 2 4) (GrassmannianRatField K 2 4) (MvPolynomial.X q))
  rw [LinearMap.zero_apply, LinearMap.zero_apply, grassmannianScaledRatBracket_algebraMap,
    grassmannianScaledPolyBracket_X_X] at hpq
  have hval := (IsFractionRing.injective (OpenCellPoly K 2 4) (GrassmannianRatField K 2 4))
    (hpq.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.eval fun _ ↦ (1 : K)) hval
  have hmat : (g24Skew4 K).matrix 0 3 + (g24Skew4 K).matrix 2 0 -
      (g24Skew4 K).matrix 0 0 - (g24Skew4 K).matrix 2 3 = (1 : K) := by
    simp [g24Skew4]
  simp only [p, q, Fin.val_zero, Fin.val_one, zero_div, zero_mul, map_add, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one, zero_add] at hev
  change (((g24Skew4 K).matrix 0 3 + (g24Skew4 K).matrix 2 0 -
      (g24Skew4 K).matrix 0 0 - (g24Skew4 K).matrix 2 3) / 2 : K) = 0 at hev
  rw [hmat] at hev
  exact one_div_ne_zero (two_ne_zero : (2 : K) ≠ 0) hev

private lemma g24ScaledTwo_ne_zero {K : Type u} [Field K] [CharZero K] :
    grassmannianScaledRatBracket (2 : K) (g24Skew4 K) (by omega : 2 ≤ 4) ≠ 0 := by
  intro h0
  let p : Fin 2 × Fin (4 - 2) := (0, 0)
  let q : Fin 2 × Fin (4 - 2) := (0, 1)
  have hpq := DFunLike.congr_fun (DFunLike.congr_fun h0
    (algebraMap (OpenCellPoly K 2 4) (GrassmannianRatField K 2 4) (MvPolynomial.X p)))
    (algebraMap (OpenCellPoly K 2 4) (GrassmannianRatField K 2 4) (MvPolynomial.X q))
  rw [LinearMap.zero_apply, LinearMap.zero_apply, grassmannianScaledRatBracket_algebraMap,
    grassmannianScaledPolyBracket_X_X] at hpq
  have hval := (IsFractionRing.injective (OpenCellPoly K 2 4) (GrassmannianRatField K 2 4))
    (hpq.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.eval fun _ ↦ (1 : K)) hval
  have hmat : (g24Skew4 K).matrix 0 3 + (g24Skew4 K).matrix 2 0 -
      (g24Skew4 K).matrix 0 0 - (g24Skew4 K).matrix 2 3 = (1 : K) := by
    simp [g24Skew4]
  simp only [p, q, Fin.val_zero, Fin.val_one, Nat.cast_one, Nat.cast_zero,
    sub_zero, map_add, map_mul, map_zero, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] at hev
  rw [intSign_of_pos (by omega : (0 : ℤ) < 1), intSign_zero, sub_zero] at hev
  change (2 / 2 * 1 + ((g24Skew4 K).matrix 0 3 + (g24Skew4 K).matrix 2 0 -
      (g24Skew4 K).matrix 0 0 - (g24Skew4 K).matrix 2 3) / 2 : K) = 0 at hev
  rw [hmat, div_self (two_ne_zero : (2 : K) ≠ 0), one_mul] at hev
  have h3 : (3 : K) = 0 := by
    have h2 := congrArg (· * (2 : K)) hev
    rw [zero_mul, add_mul, one_mul, div_mul_cancel₀ _ (two_ne_zero : (2 : K) ≠ 0)] at h2
    linear_combination h2
  exact (by norm_num : (3 : K) ≠ 0) h3

/-- **Joint Non-Vacuity Witness on $G_2(4)$**: exhibits a concrete nonzero Cartan skew matrix
`S₀` and scalar `c = 2` on `GrassmannianRatField K 2 4` (for any characteristic-zero field `K`)
jointly satisfying all structural hypotheses of Theorem 2.1 / Proposition 2.2 together with cluster
compatibility and Poisson homogeneity wrt `R_{S'}`. -/
theorem g24_joint_nonvacuity_witness (K : Type u) [Field K] [CharZero K] :
    ∃ (S₀ : CartanSkewMatrix K 4)
      (B : GrassmannianRatField K 2 4 →ₗ[K] GrassmannianRatField K 2 4 →ₗ[K]
        GrassmannianRatField K 2 4),
      Nonempty (MutableGridIndex 2 4) ∧
      IsSkewPrincipal (grassmannianTauCetiExchange 2 4) ∧
      LinearIndependent ℚ (fun u : MutableGridIndex 2 4 ↦
        (extMatrixOfExchange (grassmannianTauCetiExchange 2 4)).map (Int.cast : ℤ → ℚ) u) ∧
      IsIrreducibleMatrix
        ((grassmannianTauCetiExchange 2 4).matrix.submatrix (mutableRowEmb 2 4) id) ∧
      (tauExponentMatrix (grassmannianQuiverMatrix 2 4)
        (defaultTauDiag (mutableRowEmb 2 4))).det ≠ 0 ∧
      S₀ ≠ 0 ∧ B ≠ 0 ∧
      IsClusterCompatible B
        (stdGrassmannianSeed K (by omega : 1 ≤ 2) (by omega : 2 < 4)) ∧
      IsPoissonHomogeneousRat ((2 : K)⁻¹ • B) 1 ((2 : K)⁻¹ • S₀) (by omega : 2 ≤ 4) := by
  have hS0 : g24Skew4 K ≠ 0 := fun h ↦ by
    have h01 := congrFun (congrFun (congrArg CartanSkewMatrix.matrix h) 0) 1
    simp [g24Skew4] at h01
  let B := grassmannianScaledRatBracket (2 : K) (g24Skew4 K) (by omega : 2 ≤ 4)
  have hPB : (2 : K)⁻¹ • B = grassmannianScaledRatBracket (1 : K) ((2 : K)⁻¹ • g24Skew4 K)
      (by omega : 2 ≤ 4) := by
    rw [smul_grassmannianScaledRatBracket]; congr 1; exact inv_mul_cancel₀ two_ne_zero
  have hmut : Nonempty (MutableGridIndex 2 4) :=
    ⟨⟨((0 : Fin 2), (1 : Fin (4 - 2))),
      (isMutableGridVertex_iff (k := 2) (n := 4) (p := (0, 1))).mpr (by decide)⟩⟩
  refine ⟨g24Skew4 K, B, hmut,
    isSkewPrincipal_grassmannianTauCetiExchange 2 4, rank_grassmannianTauCetiExchange 2 4,
    isIrreducibleMatrix_grassmannianTauCetiExchange 2 4,
    det_tauExponentMatrix_default_ne_zero (rank_grassmannianTauCetiExchange 2 4)
      (transpose_grassmannianQuiverMatrix 2 4) (hExt_grassmannian 2 4),
    hS0, g24ScaledTwo_ne_zero,
    isClusterCompatible_grassmannianScaledRatBracket (2 : K) (g24Skew4 K) (by omega : 1 ≤ 2)
      (by omega : 2 < 4), ?_⟩
  rw [hPB]
  exact isPoissonHomogeneousRat_grassmannianScaledRatBracket 1 ((2 : K)⁻¹ • g24Skew4 K) (by omega)

/-- **Erratum Counterexample on $G_2(4)$**: exhibits a concrete nonzero pure-toric Poisson bracket
`B_pure` on `GrassmannianRatField K 2 4` (over any characteristic-zero field `K`) that is
compatible with `stdGrassmannianSeed K` yet fails to equal `c • grassmannianRatBracket S` for any
`(c, S)` and admits no nonzero scalar multiple satisfying `IsPoissonHomogeneousRat _ 1 S`. -/
theorem g24_pureToric_counterexample (K : Type u) [Field K] [CharZero K] :
    ∃ B_pure : GrassmannianRatField K 2 4 →ₗ[K] GrassmannianRatField K 2 4 →ₗ[K]
      GrassmannianRatField K 2 4,
      IsClusterCompatible B_pure
        (stdGrassmannianSeed K (by omega : 1 ≤ 2) (by omega : 2 < 4)) ∧
      B_pure ≠ 0 ∧
      (∀ (c : K) (S : CartanSkewMatrix K 4),
        B_pure ≠ c • grassmannianRatBracket S (by omega : 2 ≤ 4)) ∧
      (∀ (r : K), r ≠ 0 → ∀ (S : CartanSkewMatrix K 4),
        ¬ IsPoissonHomogeneousRat (r • B_pure) 1 S (by omega : 2 ≤ 4)) := by
  let _ : Nonempty (MutableGridIndex 2 4) :=
    ⟨⟨((0 : Fin 2), (1 : Fin (4 - 2))),
      (isMutableGridVertex_iff (k := 2) (n := 4) (p := (0, 1))).mpr (by decide)⟩⟩
  let B_pure := grassmannianScaledRatBracket (0 : K) (g24Skew4 K) (by omega : 2 ≤ 4)
  have hCompat : IsClusterCompatible B_pure
      (stdGrassmannianSeed K (by omega : 1 ≤ 2) (by omega : 2 < 4)) :=
    isClusterCompatible_grassmannianScaledRatBracket (0 : K) (g24Skew4 K) (by omega : 1 ≤ 2)
      (by omega : 2 < 4)
  have hZeroTau : ∃ Ω_τ : Matrix (Fin 2 × Fin (4 - 2)) (Fin 2 × Fin (4 - 2)) K,
      IsLogCanonicalOn B_pure
        (tauCluster (stdGrassmannianSeed K (by omega : 1 ≤ 2) (by omega : 2 < 4)).x
          (grassmannianQuiverMatrix 2 4) (defaultTauDiag (mutableRowEmb 2 4))) Ω_τ ∧
      Ω_τ.submatrix (mutableRowEmb 2 4) id = 0 := by
    let φ := grassmannianClusterFieldEquiv K (by omega : 1 ≤ 2) (by omega : 2 < 4)
    let Bhat := grassmannianQuiverMatrix 2 4
    let κ := defaultTauDiag (mutableRowEmb 2 4)
    let AK := (tauExponentMatrix Bhat κ).map (Int.cast : ℤ → K)
    let M0 := toricDeformedMatrix (0 : Matrix _ _ K) (reducedTorusWeightMatrix 2 4)
      (cartanReducedSkewMatrix (g24Skew4 K) (by omega))
    have hM0_pb : pullbackBracket φ B_pure =
        logCanonicalRatBracket M0 (toricDeformedMatrix_transpose_eq_neg (by simp) _
          (transpose_cartanReducedSkewMatrix (g24Skew4 K) (by omega))) := by
      rw [pullbackBracket_grassmannianScaledRatBracket, toricDeformedBracket_def]
      congr 1; simp [M0, toricDeformedMatrix_def]
    have hLog : IsLogCanonicalOn B_pure
        (tauCluster (stdGrassmannianSeed K (by omega : 1 ≤ 2) (by omega : 2 < 4)).x Bhat κ)
        (AK * M0 * AKᵀ) := by
      have htau : (stdGrassmannianSeed K (by omega : 1 ≤ 2) (by omega : 2 < 4)).x =
          φ ∘ stdExtendedCluster K _ :=
        funext fun j ↦ by
          rw [stdGrassmannianSeed_def, ExtendedSeed.mapAlgEquiv_x_apply, stdExtendedSeed_x]; rfl
      rw [htau, show tauCluster (φ ∘ stdExtendedCluster K _) Bhat κ =
          φ ∘ tauCluster (stdExtendedCluster K _) Bhat κ from
        funext fun j ↦ by simp [tauCluster_apply], isLogCanonicalOn_pullbackBracket_iff, hM0_pb]
      exact isLogCanonicalOn_tauCluster_of_isLogCanonicalOn
        (isPoissonBracket_logCanonicalRatBracket M0 _) stdExtendedCluster_ne_zero Bhat κ
        (isLogCanonicalOn_logCanonicalRatBracket M0 _)
    have hkerC : extMatrixOfExchange (grassmannianTauCetiExchange 2 4) *
        reducedTorusWeightMatrix 2 4 = 0 := by
      rw [extMatrixOfExchange_def, transpose_grassmannianTauCetiExchange_matrix]
      exact grassmannianTau_reducedTorusWeight_eq_zero 2 4
    have hsub := (tauMatrix_toricDeformed_submatrix_frozen (frozenEmb (mutableRowEmb 2 4))
      (grassmannianTauCetiExchange 2 4) (hExt_grassmannian 2 4)
      (defaultTauDiag_row (mutableRowEmb 2 4)) hkerC (0 : Matrix _ _ K)
      (cartanReducedSkewMatrix (g24Skew4 K) (by omega))).1
    exact ⟨AK * M0 * AKᵀ, hLog, by simpa [M0] using hsub⟩
  obtain ⟨Ω_τ, hΩ_τ, hΩ_τ0⟩ := hZeroTau
  refine ⟨B_pure, hCompat, g24ScaledZero_ne_zero, fun c S hEq ↦ ?_, fun r hr S hHom ↦ ?_⟩
  · have hcond := (isClusterCompatible_iff_smul_grassmannianRatBracket (by omega : 1 ≤ 2)
      (by omega : 2 < 4) B_pure).mpr ⟨c, S, hEq⟩
    rcases hcond.2 with h0 | hnz
    · exact g24ScaledZero_ne_zero h0
    · exact hnz Ω_τ hΩ_τ hΩ_τ0
  · have hnz := ((exists_nonzero_smul_poissonHomogeneous_one_iff (by omega : 1 ≤ 2)
      (by omega : 2 < 4) g24ScaledZero_ne_zero).mp ⟨r, S, hr, hHom⟩).2
    exact hnz Ω_τ hΩ_τ hΩ_τ0

end G24WitnessAndCounterexample

end Papers.arxiv_0909_0361
