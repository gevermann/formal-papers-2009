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

public import Papers.arxiv_0909_0361.GrassmannianHomogeneous
public import Papers.arxiv_0909_0361.GrassmannianSeedField
public import Papers.arxiv_0909_0361.GrassmannianTorusInvariance
public import Papers.arxiv_0909_0361.ToricCompatibility

/-!
# Grassmannian Cluster-Toric Deformation Bridge

This module bridges the Cartan torus coaction on $G_k^0(n)$ (`GrassmannianHomogeneous`) to the
toric-deformed log-canonical cluster Poisson brackets (`ToricCompatibility`): it identifies
`CartanSkewMatrix K n` with $(n - 1) \times (n - 1)$ skew-symmetric matrices via
`cartanReducedSkewMatrix`, computes `openCellTorusCoaction` on initial cluster variables
`initClusterPoly`, proves log-canonicity of `initClusterPoly` under `grassmannianScaledPolyBracket`
with matrix $c \Omega_0 + C_{\mathrm{red}} V_S C_{\mathrm{red}}^T$, and proves that
`grassmannianClusterFieldEquiv` is a Poisson algebra isomorphism from `toricDeformedBracket` to
`grassmannianScaledRatBracket`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».cartanReducedSkewMatrix`,
  `Papers.«arxiv-0909.0361».transpose_cartanReducedSkewMatrix`,
  `Papers.«arxiv-0909.0361».cartanSkewEquivSkewSymm`,
  `Papers.«arxiv-0909.0361».cartanReducedSkewMatrix_symm_eq`: linear equivalence identifying
  $n \times n$ zero-row-sum skew-symmetric matrices `CartanSkewMatrix K n` ($1 \le n$) with
  $(n - 1) \times (n - 1)$ skew-symmetric matrices.
- `Papers.«arxiv-0909.0361».openCellTorusCoaction_initClusterPoly`,
  `Papers.«arxiv-0909.0361».grassmannianScaledPolyBracket_initClusterPoly`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_toricDeformed_clusterFieldEquiv`: cluster-variable
  log-canonicity and toric-deformation Poisson isomorphism on `GrassmannianRatField K k n`.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.2, proof of Theorem 4.3 (lines 789–801):
    `Papers.«arxiv-0909.0361».cartanReducedSkewMatrix`,
    `Papers.«arxiv-0909.0361».cartanSkewEquivSkewSymm`,
    `Papers.«arxiv-0909.0361».grassmannianScaledPolyBracket_initClusterPoly`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_toricDeformed_clusterFieldEquiv`.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix TensorProduct
universe u

section ClusterToricBridge

/-- $(n - 1) \times (n - 1)$ skew-symmetric matrix $V_S = -\frac{1}{2} S([n - 1], [n - 1])$
associated with `S : CartanSkewMatrix K n`. -/
def cartanReducedSkewMatrix {K : Type*} [Field K] {n : ℕ} (S : CartanSkewMatrix K n)
    (hn : 1 ≤ n) : Matrix (Fin (n - 1)) (Fin (n - 1)) K :=
  Matrix.of fun a b ↦ -((2 : K)⁻¹ * S.matrix ⟨a.1, by omega⟩ ⟨b.1, by omega⟩)

theorem cartanReducedSkewMatrix_def {K : Type*} [Field K] {n : ℕ} (S : CartanSkewMatrix K n)
    (hn : 1 ≤ n) :
    cartanReducedSkewMatrix S hn =
      Matrix.of fun a b ↦ -((2 : K)⁻¹ * S.matrix ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) := by rfl

@[simp, grind =] theorem cartanReducedSkewMatrix_apply {K : Type*} [Field K] {n : ℕ}
    (S : CartanSkewMatrix K n) (hn : 1 ≤ n) (a b : Fin (n - 1)) :
    cartanReducedSkewMatrix S hn a b =
      -((2 : K)⁻¹ * S.matrix ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) := by rfl

/-- Skew-symmetry of `cartanReducedSkewMatrix S hn`. -/
@[simp] theorem transpose_cartanReducedSkewMatrix {K : Type*} [Field K] {n : ℕ}
    (S : CartanSkewMatrix K n) (hn : 1 ≤ n) :
    (cartanReducedSkewMatrix S hn)ᵀ = -cartanReducedSkewMatrix S hn := by
  ext a b; simp [S.apply_swap ⟨a.1, by omega⟩ ⟨b.1, by omega⟩]

/-- $K$-linear equivalence identifying `CartanSkewMatrix K n` ($1 \le n$) with $(n - 1) \times
(n - 1)$ skew-symmetric matrices via `S ↦ cartanReducedSkewMatrix S hn`. -/
def cartanSkewEquivSkewSymm (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    CartanSkewMatrix K n ≃ₗ[K] skewSymmMatrixSubmodule K (n - 1) :=
  let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let eC : CartanSkewMatrix K n ≃ₗ[K] CartanSkewMatrix K ((n - 1) + 1) :=
    { toFun S := ⟨S.matrix.submatrix eFin eFin,
        by ext a b; simp [S.apply_swap (eFin a) (eFin b)],
        fun a ↦ by simp_rw [Matrix.submatrix_apply, Equiv.sum_comp eFin, S.sum_row_eq_zero]⟩
      map_add' _ _ := CartanSkewMatrix.ext <| Matrix.ext fun _ _ ↦ rfl
      map_smul' _ _ := CartanSkewMatrix.ext <| Matrix.ext fun _ _ ↦ rfl
      invFun S := ⟨S.1.submatrix eFin.symm eFin.symm,
        by ext a b; simp [S.apply_swap (eFin.symm a) (eFin.symm b)],
        fun a ↦ by simp_rw [Matrix.submatrix_apply, Equiv.sum_comp eFin.symm, S.sum_row_eq_zero]⟩
      left_inv S := CartanSkewMatrix.ext <| Matrix.ext fun _ _ ↦ by simp
      right_inv S := CartanSkewMatrix.ext <| Matrix.ext fun _ _ ↦ by simp }
  let eS : skewSymmMatrixSubmodule K (n - 1) ≃ₗ[K] skewSymmMatrixSubmodule K (n - 1) :=
    { toFun V := ⟨-((2 : K)⁻¹ • V.1), mem_skewSymmMatrixSubmodule_iff.mpr (by
        have hV := mem_skewSymmMatrixSubmodule_iff.mp V.2
        rw [Matrix.transpose_neg, Matrix.transpose_smul, hV, smul_neg, neg_neg])⟩
      map_add' _ _ := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp [smul_add]; ring
      map_smul' _ _ := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp; ring
      invFun V := ⟨-((2 : K) • V.1), mem_skewSymmMatrixSubmodule_iff.mpr (by
        have hV := mem_skewSymmMatrixSubmodule_iff.mp V.2
        rw [Matrix.transpose_neg, Matrix.transpose_smul, hV, smul_neg, neg_neg])⟩
      left_inv V := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp [neg_neg, smul_smul]
      right_inv V := Subtype.ext <| Matrix.ext fun _ _ ↦ by simp [neg_neg, smul_smul] }
  (eC.trans (CartanSkewMatrix.submatrixEquiv K (n - 1))).trans eS

@[simp, grind =] theorem coe_cartanSkewEquivSkewSymm (K : Type*) [Field K] [CharZero K] {n : ℕ}
    (hn : 1 ≤ n) (S : CartanSkewMatrix K n) :
    (cartanSkewEquivSkewSymm K hn S).1 = cartanReducedSkewMatrix S hn := by
  ext a b
  dsimp [cartanSkewEquivSkewSymm]
  rw [CartanSkewMatrix.coe_submatrixEquiv_apply]
  rfl

/-- Given any $(n - 1) \times (n - 1)$ skew-symmetric matrix `V`, its inverse under
`cartanSkewEquivSkewSymm` realizes `V` as `cartanReducedSkewMatrix S hn`. -/
theorem cartanReducedSkewMatrix_symm_eq {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n)
    {V : Matrix (Fin (n - 1)) (Fin (n - 1)) K} (hV : Vᵀ = -V) :
    cartanReducedSkewMatrix
      ((cartanSkewEquivSkewSymm K hn).symm ⟨V, mem_skewSymmMatrixSubmodule_iff.mpr hV⟩) hn = V := by
  rw [← coe_cartanSkewEquivSkewSymm K hn, (cartanSkewEquivSkewSymm K hn).apply_symm_apply]

private lemma prod_cartanDiagUnit_torusWeight_eq_reduced {K : Type u} [CommRing K] {k n : ℕ}
    (p : Fin k × Fin (n - k)) :
    (∏ r : Fin n, ((cartanDiagUnit K n r ^ torusWeightMatrix k n p r : _) : CartanTorusCoord K n)) =
      ∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by have := a.2; omega⟩ ^
        reducedTorusWeightMatrix k n p a : _) : CartanTorusCoord K n) := by
  have hn1 : 1 ≤ n := by have := p.2.2; omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  let d := cartanDiagUnit K n
  have hd_prod : ∏ r : Fin n, d r = 1 := Units.ext (by simp [d, prod_cartanDiagCoord])
  have hd_split : (∏ a : Fin (n - 1), d (e a.castSucc)) * d (e (Fin.last (n - 1))) = 1 := by
    rw [← Fin.prod_univ_castSucc (fun m ↦ d (e m)), Equiv.prod_comp e]; exact hd_prod
  have hd_last : d (e (Fin.last (n - 1))) = (∏ a : Fin (n - 1), d (e a.castSucc))⁻¹ :=
    eq_inv_of_mul_eq_one_right hd_split
  suffices hU : (∏ r : Fin n, d r ^ torusWeightMatrix k n p r) =
      ∏ a : Fin (n - 1),
        d ⟨a.1, by have := a.2; omega⟩ ^ reducedTorusWeightMatrix k n p a by
    simpa only [Units.coe_prod] using congrArg (Units.val : (CartanTorusCoord K n)ˣ → _) hU
  let w : Fin n → ℤ := fun r ↦ torusWeightMatrix k n p r
  rw [show (∏ r : Fin n, d r ^ torusWeightMatrix k n p r) = ∏ r : Fin n, d r ^ w r from rfl,
    ← Equiv.prod_comp e (fun r ↦ d r ^ w r), Fin.prod_univ_castSucc, hd_last, inv_zpow,
    ← zpow_neg, ← Finset.prod_zpow (fun a : Fin (n - 1) ↦ d (e a.castSucc)) Finset.univ
      (-w (e (Fin.last (n - 1)))), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have he_cast : e a.castSucc = ⟨a.1, by have := a.2; omega⟩ := rfl
  have he_last : e (Fin.last (n - 1)) = ⟨n - 1, by have := a.2; omega⟩ := rfl
  rw [← zpow_add, ← sub_eq_add_neg]
  simp only [w, he_cast, he_last, reducedTorusWeightMatrix_apply]

/-- Cartan torus coaction of an initial Grassmannian cluster polynomial `initClusterPoly`. -/
theorem openCellTorusCoaction_initClusterPoly (K : Type u) [CommRing K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (i : Fin k) (j : Fin (n - k)) :
    openCellTorusCoaction K hkn.le (initClusterPoly K hk hkn i j) =
      initClusterPoly K hk hkn i j ⊗ₜ[K]
        ∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^
          reducedTorusWeightMatrix k n (i, j) a : _) : CartanTorusCoord K n) := by
  let A := OpenCellPoly K k n ⊗[K] CartanTorusCoord K n
  let ιL : OpenCellPoly K k n →+* A :=
    (Algebra.TensorProduct.includeLeft : OpenCellPoly K k n →ₐ[K] A).toRingHom
  let ιR : CartanTorusCoord K n →+* A :=
    (Algebra.TensorProduct.includeRight : CartanTorusCoord K n →ₐ[K] A).toRingHom
  let D_left : Matrix (Fin k) (Fin k) A :=
    Matrix.diagonal fun r ↦ ιR (cartanDiagInv K n ⟨r.1, by omega⟩)
  let D_right : Matrix (Fin n) (Fin n) A :=
    Matrix.diagonal fun c ↦ ιR (cartanDiagCoord K n c)
  have hmat : (genericOpenCellMatrix K k n hkn.le).map (openCellTorusCoaction K hkn.le).toRingHom =
      D_left * ((genericOpenCellMatrix K k n hkn.le).map ιL * D_right) := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single r
      (fun r' _ hr' ↦ by simp [D_left, Matrix.diagonal_apply_ne _ hr'.symm]) (by simp)]
    dsimp only [D_left, D_right]
    rw [Matrix.diagonal_apply_eq, Matrix.mul_diagonal, Matrix.map_apply, Matrix.map_apply,
      genericOpenCellMatrix_apply]
    change (openCellTorusCoaction K hkn.le) _ = ιR _ * (ιL _ * ιR _)
    split_ifs with hck hrc
    · have hrc_eq : (⟨r.1, by omega⟩ : Fin n) = c := Fin.ext hrc
      rw [hrc_eq, map_one, map_one, one_mul, ← map_mul ιR, cartanDiagInv_mul_coord, map_one]
    · simp only [map_zero, zero_mul, mul_zero]
    · rw [openCellTorusCoaction_X]
      dsimp only [A, ιL, ιR]
      rw [show (⟨(⟨c.1 - k, by omega⟩ : Fin (n - k)).1 + k, by omega⟩ : Fin n) = c from
        Fin.ext (by dsimp; omega)]
      simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]
  rw [initClusterPoly_def, openCellPlucker_def]
  change (openCellTorusCoaction K hkn.le).toRingHom
      ((genericOpenCellMatrix K k n hkn.le).pluckerMinor (grassmannianClusterEmb hk hkn i j)) = _
  rw [← Matrix.pluckerMinor_map, hmat, Matrix.pluckerMinor_mul, pluckerMinor_mul_diagonal,
    Matrix.pluckerMinor_map, ← openCellPlucker_def, ← initClusterPoly_def]
  have hdetL : D_left.det =
      ιR (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), cartanDiagInv K n r) := by
    rw [Matrix.det_diagonal, ← map_prod]; congr 1
    refine Finset.prod_nbij (fun r : Fin k ↦ (⟨r.1, by omega⟩ : Fin n))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun _ _ ↦ rfl
  have hprodR : (∏ r ∈ Finset.univ.map (grassmannianClusterEmb hk hkn i j).toEmbedding,
        ιR (cartanDiagCoord K n r)) =
      ιR (∏ r ∈ grassmannianClusterIndexSet k n i j, cartanDiagCoord K n r) := by
    rw [map_grassmannianClusterEmb, map_prod]
  rw [hdetL, hprodR, mul_left_comm, ← map_mul]
  have htor : (∏ r ∈ grassmannianClusterIndexSet k n i j, cartanDiagCoord K n r) *
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), cartanDiagInv K n r) =
      ∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^
        reducedTorusWeightMatrix k n (i, j) a : _) : CartanTorusCoord K n) := by
    have h1 : (∏ r ∈ grassmannianClusterIndexSet k n i j, cartanDiagCoord K n r) =
        ∏ r : Fin n, if r ∈ grassmannianClusterIndexSet k n i j then
          cartanDiagCoord K n r else 1 := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), cartanDiagInv K n r) =
        ∏ r : Fin n, if r.1 < k then cartanDiagInv K n r else 1 := Finset.prod_filter _ _
    rw [← prod_cartanDiagUnit_torusWeight_eq_reduced (K := K) (i, j), h1, h2,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [torusWeightMatrix_apply]
    split_ifs <;> simp [cartanDiagCoord_mul_inv]
  rw [mul_comm (∏ r with _, _), htor]
  dsimp only [A, ιL, ιR]
  simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- Log-canonicity of `initClusterPoly` under `grassmannianScaledPolyBracket c S hkn.le` with
explicit matrix `c • stdClusterOmega K k n + C_red * V_S * C_redᵀ`. -/
theorem grassmannianScaledPolyBracket_initClusterPoly {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hk : 1 ≤ k) (hkn : k < n)
    (p q : Fin k × Fin (n - k)) :
    grassmannianScaledPolyBracket c S hkn.le (initClusterPoly K hk hkn p.1 p.2)
        (initClusterPoly K hk hkn q.1 q.2) =
      MvPolynomial.C (toricDeformedMatrix (c • stdClusterOmega K k n)
          (reducedTorusWeightMatrix k n) (cartanReducedSkewMatrix S (by omega)) p q) *
        initClusterPoly K hk hkn p.1 p.2 * initClusterPoly K hk hkn q.1 q.2 := by
  let V := cartanReducedSkewMatrix S (by omega)
  let C := reducedTorusWeightMatrix k n
  let e_red (x : Fin k × Fin (n - k)) (r : Fin n) : ℤ :=
    if hr : r.1 < n - 1 then C x ⟨r.1, hr⟩ else 0
  have hm_eq : ∀ x : Fin k × Fin (n - k),
      (∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^ C x a : _) :
        CartanTorusCoord K n)) = (cartanMonomial K (e_red x) : CartanTorusCoord K n) := fun x ↦ by
    let eFin : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
    rw [cartanMonomial_def, Units.coe_prod, ← Equiv.prod_comp eFin
      (fun r : Fin n ↦ ((cartanDiagUnit K n r ^ e_red x r : _) : CartanTorusCoord K n)),
      Fin.prod_univ_castSucc]
    have hlast : e_red x (eFin (Fin.last (n - 1))) = 0 := by
      simp [e_red, eFin]
    simp only [hlast, zpow_zero, Units.val_one, mul_one]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have ha : (eFin a.castSucc).1 < n - 1 := a.2
    simp only [e_red, ha, ↓reduceDIte]
    rfl
  have hbr : cartanTorusBracket (-((2 : K)⁻¹ • S))
        (∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^ C p a : _) :
          CartanTorusCoord K n))
        (∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^ C q a : _) :
          CartanTorusCoord K n)) =
      (C.map (Int.cast : ℤ → K) * V * (C.map (Int.cast : ℤ → K))ᵀ) p q •
        ((∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^ C p a : _) :
          CartanTorusCoord K n)) *
        (∏ a : Fin (n - 1), ((cartanDiagUnit K n ⟨a.1, by omega⟩ ^ C q a : _) :
          CartanTorusCoord K n))) := by
    rw [hm_eq p, hm_eq q, cartanTorusBracket_cartanMonomial]
    congr 1
    let g := fun r : Fin n ↦
      ∑ s : Fin n, (e_red p r : K) * (-((2 : K)⁻¹ • S)).matrix r s * (e_red q s : K)
    have hsplit_r : (∑ r : Fin n, ∑ s : Fin n,
          (e_red p r : K) * (-((2 : K)⁻¹ • S)).matrix r s * (e_red q s : K)) =
        ∑ a : Fin (n - 1), g ⟨a.1, by omega⟩ := by
      have hperm := Equiv.sum_comp (finCongr (by omega : (n - 1) + 1 = n)) g
      rw [Fin.sum_univ_castSucc] at hperm
      have hg_last : g (finCongr (by omega : (n - 1) + 1 = n) (Fin.last (n - 1))) = 0 := by
        simp [g, e_red]
      rw [show (∑ r : Fin n, ∑ s : Fin n,
          (e_red p r : K) * (-((2 : K)⁻¹ • S)).matrix r s * (e_red q s : K)) =
          ∑ r : Fin n, g r from rfl, ← hperm, hg_last, add_zero]
      rfl
    rw [hsplit_r]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    nth_rw 2 [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsplit_s : g ⟨a.1, by omega⟩ =
        ∑ b : Fin (n - 1), (C p a : K) * V a b * (C q b : K) := by
      have hperm := Equiv.sum_comp (finCongr (by omega : (n - 1) + 1 = n))
        (fun s : Fin n ↦ (e_red p ⟨a.1, by omega⟩ : K) *
          (-((2 : K)⁻¹ • S)).matrix ⟨a.1, by omega⟩ s * (e_red q s : K))
      rw [Fin.sum_univ_castSucc] at hperm
      have hs_last : (e_red p ⟨a.1, by omega⟩ : K) *
          (-((2 : K)⁻¹ • S)).matrix ⟨a.1, by omega⟩
            (finCongr (by omega : (n - 1) + 1 = n) (Fin.last (n - 1))) *
          (e_red q (finCongr (by omega : (n - 1) + 1 = n) (Fin.last (n - 1))) : K) = 0 := by
        simp [e_red]
      rw [show g ⟨a.1, by omega⟩ = _ from hperm.symm, hs_last, add_zero]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have ha : a.1 < n - 1 := a.2; have hb : b.1 < n - 1 := b.2
      have hbc : finCongr (by omega : (n - 1) + 1 = n) b.castSucc = ⟨b.1, by omega⟩ :=
        Fin.ext rfl
      rw [hbc]
      simp [e_red, ha, hb, V, cartanReducedSkewMatrix_apply]
    exact hsplit_s
  apply openCellTorusCoaction_injective K hkn.le
  rw [(LinearMap.isPoissonAlgHom_iff _ _ _).mp
      (isPoissonAlgHom_openCellTorusCoaction c S hkn.le),
    openCellTorusCoaction_initClusterPoly K hk hkn p.1 p.2,
    openCellTorusCoaction_initClusterPoly K hk hkn q.1 q.2,
    LinearMap.tensorPoisson_tmul, LinearMap.smul_apply, LinearMap.smul_apply,
    grassmannianStdPolyBracket_initClusterPoly, hbr,
    map_mul, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    openCellTorusCoaction_initClusterPoly K hk hkn p.1 p.2,
    openCellTorusCoaction_initClusterPoly K hk hkn q.1 q.2]
  simp only [← Algebra.smul_def, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul]
  dsimp only [V, C]
  simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [← add_smul, toricDeformedMatrix_apply, Matrix.smul_apply, smul_eq_mul]

/-- `grassmannianClusterFieldEquiv K hk hkn` is a Poisson isomorphism from
`(AmbientField K (Fin k × Fin (n - k)), toricDeformedBracket ...)` to
`(GrassmannianRatField K k n, grassmannianScaledRatBracket c S hkn.le)`. -/
theorem isPoissonAlgHom_toricDeformed_clusterFieldEquiv {K : Type u} [Field K] [CharZero K]
    {k n : ℕ} (c : K) (S : CartanSkewMatrix K n) (hk : 1 ≤ k) (hkn : k < n) :
    LinearMap.IsPoissonAlgHom
      (toricDeformedBracket (c • stdClusterOmega K k n)
        (by rw [Matrix.transpose_smul, transpose_stdClusterOmega, smul_neg])
        (reducedTorusWeightMatrix k n) (cartanReducedSkewMatrix S (by omega))
        (transpose_cartanReducedSkewMatrix S (by omega)))
      (grassmannianScaledRatBracket c S hkn.le)
      (grassmannianClusterFieldEquiv K hk hkn).toAlgHom := by
  let Ω₀ := c • stdClusterOmega K k n
  let V := cartanReducedSkewMatrix S (by omega)
  let C := reducedTorusWeightMatrix k n
  have hΩ₀ : Ω₀ᵀ = -Ω₀ := by rw [Matrix.transpose_smul, transpose_stdClusterOmega, smul_neg]
  have hV : Vᵀ = -V := transpose_cartanReducedSkewMatrix S (by omega)
  have hB₂ := isPoissonBracket_grassmannianScaledRatBracket (K := K) c S hkn.le
  rw [toricDeformedBracket_def]
  rw [logCanonicalRatBracket_def, (isPoissonBracket_logCanonicalPolyBracket_iff
    (toricDeformedMatrix Ω₀ C V)).mpr (toricDeformedMatrix_transpose_eq_neg hΩ₀ C hV)
    |>.isPoissonAlgHom_localization_iff_comp_toAlgHom _ _ hB₂]
  refine ((isPoissonBracket_logCanonicalPolyBracket_iff (toricDeformedMatrix Ω₀ C V)).mpr
    (toricDeformedMatrix_transpose_eq_neg hΩ₀ C hV)).isPoissonAlgHom_of_eq_on_generators
    hB₂ MvPolynomial.adjoin_range_X ?_
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom',
    logCanonicalPolyBracket_X_X, map_mul, ← MvPolynomial.algebraMap_eq,
    show (grassmannianClusterFieldEquiv K hk hkn)
      (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p)) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn p.1 p.2) from
      grassmannianClusterFieldEquiv_algebraMap_X K hk hkn p,
    show (grassmannianClusterFieldEquiv K hk hkn)
      (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X q)) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (initClusterPoly K hk hkn q.1 q.2) from
      grassmannianClusterFieldEquiv_algebraMap_X K hk hkn q,
    AlgHom.commutes]
  rw [grassmannianScaledRatBracket_algebraMap, grassmannianScaledPolyBracket_initClusterPoly,
    map_mul, map_mul, MvPolynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply K (OpenCellPoly K k n) (GrassmannianRatField K k n)]

end ClusterToricBridge

end Papers.arxiv_0909_0361
