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

import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Right $\mathrm{SL}_n$-Action on Grassmannian Plücker Charts (Proposition 4.1(ii))

This module formalizes the right $\mathrm{SL}_n$-action on the Plücker chart atlas of $G_k(n)$
and proves Section 4.1 **Proposition 4.1(ii)** showing that the chart pullback
`chartActionAlgHom K I J` is a Poisson algebra morphism from
`(OpenCellPoly K k n, grassmannianChartBracket c S J)` into
`(ChartActionCoord K I J, chartActionBracket (grassmannianChartBracket c S I) ... c S I J)`
(and in particular on the standard open cell for `grassmannianScaledPolyBracket c S hkn`),
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».actionFrameMatrix`, `Papers.«arxiv-0909.0361».actionMinor`,
  `Papers.«arxiv-0909.0361».ChartActionCoord`, `Papers.«arxiv-0909.0361».chartActionBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_chartActionBracket`,
  `Papers.«arxiv-0909.0361».chartActionAlgHom`,
  `Papers.«arxiv-0909.0361».chartActionAlgHom_X`.
- `Papers.«arxiv-0909.0361».isPoissonAlgHom_chartActionAlgHom`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_chartActionAlgHom_std`: Proposition 4.1(ii) across all
  Plücker charts $I, J$ and on the standard open cell.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1, Proposition 4.1(ii) (lines 657–685):
    `Papers.«arxiv-0909.0361».actionFrameMatrix`,
    `Papers.«arxiv-0909.0361».chartActionAlgHom`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_chartActionAlgHom`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_chartActionAlgHom_std`.

## Implementation notes

Uses the Section 3 Sklyanin sign convention consistently.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix TensorProduct
universe u

/-! ### Right $\mathrm{SL}_n$-Action on Plücker Charts and Proposition 4.1(ii) -/

section ChartSLAction

private lemma pluckerNormalize_map {R T : Type*} [CommRing R] [CommRing T] {k n : ℕ}
    {I : Fin k → Fin n} {A : Matrix (Fin k) (Fin n) R} (hA : A.InPluckerChart I)
    (φ : R →+* T) :
    (A.pluckerNormalize I).map φ = (A.map φ).pluckerNormalize I := by
  have hAφ : (A.map φ).InPluckerChart I := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map]
    exact ((Matrix.inPluckerChart_iff I A).mp hA).map φ
  have hsub : ((A.pluckerNormalize I).map φ).pluckerSubmatrix I = 1 := by
    rw [Matrix.pluckerSubmatrix_map, Matrix.pluckerSubmatrix_pluckerNormalize hA,
      Matrix.map_one φ (map_zero φ) (map_one φ)]
  have hmul : (A.pluckerNormalize I).map φ =
      ((A.pluckerSubmatrix I)⁻¹).map φ * (A.map φ) := by
    rw [Matrix.pluckerNormalize_def, Matrix.map_mul]
  exact Matrix.eq_pluckerNormalize_of_isPluckerNormalized_mul hAφ
    ((Matrix.isPluckerNormalized_iff I _).mpr hsub) hmul

private lemma algebraTensor_map_eq_productMap {R P₁ P₂ Q₁ Q₂ : Type*} [CommRing R] [CommRing P₁]
    [CommRing P₂] [CommRing Q₁] [CommRing Q₂] [Algebra R P₁] [Algebra R P₂] [Algebra R Q₁]
    [Algebra R Q₂] (φ₁ : P₁ →ₐ[R] Q₁) (φ₂ : P₂ →ₐ[R] Q₂) :
    Algebra.TensorProduct.map φ₁ φ₂ =
      Algebra.TensorProduct.productMap
        ((Algebra.TensorProduct.includeLeft : Q₁ →ₐ[R] Q₁ ⊗[R] Q₂).comp φ₁)
        ((Algebra.TensorProduct.includeRight : Q₂ →ₐ[R] Q₁ ⊗[R] Q₂).comp φ₂) := by
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Right-action matrix $W_I(Y) \cdot X$ over `OpenCellPoly K k n ⊗[K] SLCoord K n`. -/
noncomputable def actionFrameMatrix (K : Type u) [CommRing K] {k n : ℕ} (I : Fin k ↪o Fin n) :
    Matrix (Fin k) (Fin n) (OpenCellPoly K k n ⊗[K] SLCoord K n) :=
  (chartFrameMatrix K I).map
      (Algebra.TensorProduct.includeLeft :
        OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom *
    (slGenericMatrix K n).map
      (Algebra.TensorProduct.includeRight :
        SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom

/-- Definitional formula for `actionFrameMatrix`. -/
theorem actionFrameMatrix_def (K : Type u) [CommRing K] {k n : ℕ} (I : Fin k ↪o Fin n) :
    actionFrameMatrix K I =
      (chartFrameMatrix K I).map
          (Algebra.TensorProduct.includeLeft :
            OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom *
        (slGenericMatrix K n).map
          (Algebra.TensorProduct.includeRight :
            SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom := by rfl

/-- $J$-th Plücker minor $\Delta_J(W_I(Y) X)$ inverted on the action domain $U_{I, J} \subseteq
U_I \times \mathrm{SL}_n$. -/
noncomputable def actionMinor (K : Type u) [CommRing K] {k n : ℕ} (I J : Fin k ↪o Fin n) :
    OpenCellPoly K k n ⊗[K] SLCoord K n :=
  (actionFrameMatrix K I).pluckerMinor J

/-- Definitional formula for `actionMinor`. -/
theorem actionMinor_def (K : Type u) [CommRing K] {k n : ℕ} (I J : Fin k ↪o Fin n) :
    actionMinor K I J = (actionFrameMatrix K I).pluckerMinor J := by rfl

/-- Coordinate ring $\mathcal{O}(U_I \times \mathrm{SL}_n)[\Delta_J(W_I(Y) X)^{-1}]$ of the
open locus where $W_I(Y) X \in U_J$. -/
noncomputable abbrev ChartActionCoord (K : Type u) [CommRing K] {k n : ℕ}
    (I J : Fin k ↪o Fin n) : Type u :=
  Localization.Away (actionMinor K I J)

/-- Localized product Poisson bracket on `ChartActionCoord K I J` induced by a bracket `B` on
`OpenCellPoly K k n` and `slScaledSklyaninBracket c S` on `SLCoord K n`. -/
noncomputable def chartActionBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n)
    (hB : B.IsPoissonBracket) (c : K) (S : CartanSkewMatrix K n) (I J : Fin k ↪o Fin n) :
    ChartActionCoord K I J →ₗ[K] ChartActionCoord K I J →ₗ[K] ChartActionCoord K I J :=
  (hB.tensorPoisson (isPoissonBracket_slScaledSklyaninBracket c S)).localization
    (Submonoid.powers (actionMinor K I J)) (ChartActionCoord K I J)

/-- Definitional formula for `chartActionBracket`. -/
theorem chartActionBracket_def {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n)
    (hB : B.IsPoissonBracket) (c : K) (S : CartanSkewMatrix K n) (I J : Fin k ↪o Fin n) :
    chartActionBracket B hB c S I J =
      (hB.tensorPoisson (isPoissonBracket_slScaledSklyaninBracket c S)).localization
        (Submonoid.powers (actionMinor K I J)) (ChartActionCoord K I J) := by rfl

/-- `chartActionBracket B hB c S I J` is a Poisson bracket on `ChartActionCoord K I J`. -/
theorem isPoissonBracket_chartActionBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (B : OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n)
    (hB : B.IsPoissonBracket) (c : K) (S : CartanSkewMatrix K n) (I J : Fin k ↪o Fin n) :
    (chartActionBracket B hB c S I J).IsPoissonBracket :=
  (hB.tensorPoisson (isPoissonBracket_slScaledSklyaninBracket c S)).isPoissonBracket_localization
    (Submonoid.powers (actionMinor K I J)) (ChartActionCoord K I J)

/-- Pullback algebra homomorphism $U_J \leftarrow U_I \times \mathrm{SL}_n$ along the right action
$(Y, X) \mapsto [W_I(Y) X]_J$ on `OpenCellPoly K k n →ₐ[K] ChartActionCoord K I J`. -/
noncomputable def chartActionAlgHom (K : Type u) [CommRing K] {k n : ℕ}
    (I J : Fin k ↪o Fin n) : OpenCellPoly K k n →ₐ[K] ChartActionCoord K I J :=
  let ι := (algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I J))
  let M : Matrix (Fin k) (Fin n) (ChartActionCoord K I J) := (actionFrameMatrix K I).map ι
  MvPolynomial.aeval fun p ↦ M.pluckerNormalize J p.1 (compPluckerEmb J p.2)

/-- Definitional formula for `chartActionAlgHom`. -/
theorem chartActionAlgHom_def (K : Type u) [CommRing K] {k n : ℕ} (I J : Fin k ↪o Fin n) :
    chartActionAlgHom K I J =
      let ι := (algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I J))
      let M : Matrix (Fin k) (Fin n) (ChartActionCoord K I J) := (actionFrameMatrix K I).map ι
      MvPolynomial.aeval fun p ↦ M.pluckerNormalize J p.1 (compPluckerEmb J p.2) := by rfl

/-- Evaluation of `chartActionAlgHom K I J` on affine coordinate generators `MvPolynomial.X p`. -/
@[simp, grind =] theorem chartActionAlgHom_X (K : Type u) [CommRing K] {k n : ℕ}
    (I J : Fin k ↪o Fin n) (p : Fin k × Fin (n - k)) :
    chartActionAlgHom K I J (MvPolynomial.X p) =
      (((actionFrameMatrix K I).map
        (algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n)
          (ChartActionCoord K I J))).pluckerNormalize J) p.1 (compPluckerEmb J p.2) := by
  rw [chartActionAlgHom_def, MvPolynomial.aeval_X]

private noncomputable def chartActionPhiTensor (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    OpenCellPoly K k n ⊗[K] SLCoord K n →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n :=
  Algebra.TensorProduct.map (chartToSLCoord K hkn I) (AlgHom.id K (SLCoord K n))

private noncomputable abbrev ChartActionTarget (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) : Type u :=
  Localization.Away (chartActionPhiTensor K hkn I (actionMinor K I J))

private lemma chartActionPhi_isUnit {K : Type u} [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    IsUnit
      (((IsScalarTower.toAlgHom K (SLChartCoord K hkn I ⊗[K] SLCoord K n)
          (ChartActionTarget K hkn I J)).comp (chartActionPhiTensor K hkn I))
        (actionMinor K I J)) :=
  IsLocalization.Away.algebraMap_isUnit (chartActionPhiTensor K hkn I (actionMinor K I J))

private noncomputable def chartActionPhiLoc (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    ChartActionCoord K I J →ₐ[K] ChartActionTarget K hkn I J :=
  IsLocalization.Away.liftAlgHom (actionMinor K I J) (chartActionPhi_isUnit hkn I J)

private lemma chartActionPhiLoc_injective (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    Function.Injective (chartActionPhiLoc K hkn I J) := by
  let φTensor := chartActionPhiTensor K hkn I
  let T₂ := ChartActionTarget K hkn I J
  let ι_act := IsScalarTower.toAlgHom K (OpenCellPoly K k n ⊗[K] SLCoord K n)
    (ChartActionCoord K I J)
  let ι₂ := IsScalarTower.toAlgHom K (SLChartCoord K hkn I ⊗[K] SLCoord K n) T₂
  let retTensor : SLChartCoord K hkn I ⊗[K] SLCoord K n →ₐ[K]
      OpenCellPoly K k n ⊗[K] SLCoord K n :=
    Algebra.TensorProduct.map (chartToSLCoordRetract K hkn I) (AlgHom.id K (SLCoord K n))
  have hret_φ : retTensor.comp φTensor = AlgHom.id K _ := by
    apply Algebra.TensorProduct.ext'
    intro f g
    simp only [AlgHom.comp_apply, AlgHom.id_apply, retTensor, φTensor, chartActionPhiTensor,
      Algebra.TensorProduct.map_tmul]
    rw [show (chartToSLCoordRetract K hkn I) ((chartToSLCoord K hkn I) f) = f from
      AlgHom.congr_fun (chartToSLCoordRetract_comp K hkn I) f]
  have hret_unit : IsUnit ((ι_act.comp retTensor) (φTensor (actionMinor K I J))) := by
    change IsUnit (ι_act (retTensor (φTensor (actionMinor K I J))))
    have hret_m : retTensor (φTensor (actionMinor K I J)) = actionMinor K I J := by
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using
        AlgHom.congr_fun hret_φ (actionMinor K I J)
    rw [hret_m]
    exact IsLocalization.Away.algebraMap_isUnit _
  let retLoc : T₂ →ₐ[K] ChartActionCoord K I J :=
    IsLocalization.Away.liftAlgHom (φTensor (actionMinor K I J)) hret_unit
  refine Function.LeftInverse.injective (g := retLoc) fun z ↦ ?_
  have hcomp : (retLoc.comp (chartActionPhiLoc K hkn I J)).comp ι_act = ι_act := by
    apply Algebra.TensorProduct.ext'
    intro f g
    have hf : chartActionPhiLoc K hkn I J (ι_act (f ⊗ₜ[K] g)) = ι₂ (φTensor (f ⊗ₜ[K] g)) :=
      IsLocalization.Away.lift_eq (actionMinor K I J) (chartActionPhi_isUnit hkn I J) (f ⊗ₜ[K] g)
    have hr : retLoc (ι₂ (φTensor (f ⊗ₜ[K] g))) = ι_act (retTensor (φTensor (f ⊗ₜ[K] g))) :=
      IsLocalization.Away.lift_eq (φTensor (actionMinor K I J)) hret_unit _
    have hret_fg : retTensor (φTensor (f ⊗ₜ[K] g)) = f ⊗ₜ[K] g := by
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using AlgHom.congr_fun hret_φ (f ⊗ₜ[K] g)
    simp only [AlgHom.comp_apply]
    rw [hf, hr, hret_fg]
  exact AlgHom.congr_fun (IsLocalization.algHom_ext
    (Submonoid.powers (actionMinor K I J)) (hcomp.trans (AlgHom.id_comp _).symm)) z

private lemma isPoissonAlgHom_chartActionPhiLoc {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    let hSL := isPoissonBracket_slScaledSklyaninBracket (K := K) (n := n) c S
    let BT₂ := ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL).localization
      (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
      (ChartActionTarget K hkn I J)
    LinearMap.IsPoissonAlgHom
      (chartActionBracket (grassmannianChartBracket c S I)
        (isPoissonBracket_grassmannianChartBracket c S hkn I) c S I J)
      BT₂ (chartActionPhiLoc K hkn I J) := by
  intro hSL BT₂
  let BI := grassmannianChartBracket c S I
  have hBI := isPoissonBracket_grassmannianChartBracket c S hkn I
  have hBT₂ := ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL
    ).isPoissonBracket_localization
    (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
    (ChartActionTarget K hkn I J)
  have hφTensor_pois : LinearMap.IsPoissonAlgHom (BI.tensorPoisson (slScaledSklyaninBracket c S))
      (LinearMap.tensorPoisson (slChartBracket c S hkn I) (slScaledSklyaninBracket c S))
      (chartActionPhiTensor K hkn I) := by
    rw [show chartActionPhiTensor K hkn I =
        Algebra.TensorProduct.map (chartToSLCoord K hkn I) (AlgHom.id K (SLCoord K n)) from rfl,
      algebraTensor_map_eq_productMap,
      hBI.isPoissonAlgHom_productMap_iff hSL
        ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL)]
    refine ⟨?_, ?_, ?_⟩
    · exact (LinearMap.isPoissonAlgHom_includeLeft (slChartBracket c S hkn I) hSL).comp
        (isPoissonAlgHom_chartToSLCoord c S hkn I)
    · exact (LinearMap.isPoissonAlgHom_includeRight (isPoissonBracket_slChartBracket c S hkn I)
        _).comp (LinearMap.isPoissonAlgHom_id (slScaledSklyaninBracket c S))
    · intro f g
      exact LinearMap.tensorPoisson_includeLeft_includeRight
        (isPoissonBracket_slChartBracket c S hkn I) hSL _ g
  rw [chartActionBracket_def]
  refine ((hBI.tensorPoisson hSL).isPoissonAlgHom_liftAlgHom_iff
    (Submonoid.powers (actionMinor K I J)) (ChartActionCoord K I J) hBT₂ _).mpr ?_
  exact ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL |>.isPoissonAlgHom_toAlgHom
    (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
    (ChartActionTarget K hkn I J)).comp hφTensor_pois

private noncomputable def chartActionPsi (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    SLCoord K n ⊗[K] SLCoord K n →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n :=
  Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I))
    (AlgHom.id K (SLCoord K n))

private noncomputable def chartActionLeftFactor (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    Matrix (Fin k) (Fin k) (SLChartCoord K hkn I ⊗[K] SLCoord K n) :=
  let ιL_ch : SLChartCoord K hkn I →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n :=
    Algebra.TensorProduct.includeLeft
  let X_top_L : Matrix (Fin k) (Fin n) (SLChartCoord K hkn I ⊗[K] SLCoord K n) :=
    (slTopRowsGeneric K hkn).map
      (ιL_ch.comp (IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I))).toRingHom
  X_top_L.pluckerSubmatrix I

private lemma isUnit_det_chartActionLeftFactor (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    IsUnit (chartActionLeftFactor K hkn I).det := by
  let ιL_ch : SLChartCoord K hkn I →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n :=
    Algebra.TensorProduct.includeLeft
  have hdet : (chartActionLeftFactor K hkn I).det =
      ιL_ch (algebraMap (SLCoord K n) (SLChartCoord K hkn I) (slTopRowsPlucker K hkn I)) := by
    have hmap : chartActionLeftFactor K hkn I =
        (((slTopRowsGeneric K hkn).map
          (algebraMap (SLCoord K n) (SLChartCoord K hkn I))).pluckerSubmatrix I).map
          ιL_ch.toRingHom := by
      ext r c; rfl
    rw [hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.pluckerMinor_def,
      Matrix.pluckerMinor_map, ← slTopRowsPlucker_def]
    rfl
  rw [hdet]
  exact (IsLocalization.Away.algebraMap_isUnit (slTopRowsPlucker K hkn I)).map ιL_ch.toRingHom

private lemma chartAction_comul_mat (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    ((slTopRowsGeneric K hkn).map
      ((chartActionPsi K hkn I).comp (Bialgebra.comulAlgHom K (SLCoord K n))).toRingHom) =
      chartActionLeftFactor K hkn I *
        (actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom := by
  let ιL_ch : SLChartCoord K hkn I →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n :=
    Algebra.TensorProduct.includeLeft
  let X_top_L : Matrix (Fin k) (Fin n) (SLChartCoord K hkn I ⊗[K] SLCoord K n) :=
    (slTopRowsGeneric K hkn).map
      (ιL_ch.comp (IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I))).toRingHom
  have hX_AW : chartActionLeftFactor K hkn I *
      ((slChartNormMatrix K hkn I).map ιL_ch.toRingHom) = X_top_L := by
    let Xloc := (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn I))
    have hAW : Xloc.pluckerSubmatrix I * slChartNormMatrix K hkn I = Xloc := by
      rw [slChartNormMatrix_def]
      exact Matrix.pluckerSubmatrix_mul_pluckerNormalize
        ((Matrix.inPluckerChart_iff I Xloc).mpr (by
          rw [Matrix.pluckerMinor_map, ← slTopRowsPlucker_def]
          exact IsLocalization.Away.algebraMap_isUnit _))
    have hmap := congrArg (Matrix.map · ιL_ch.toRingHom) hAW
    rw [Matrix.map_mul, ← Matrix.pluckerSubmatrix_map] at hmap
    exact hmap
  have hφ_act : (actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom =
      (slChartNormMatrix K hkn I).map ιL_ch.toRingHom *
        (slGenericMatrix K n).map
          (Algebra.TensorProduct.includeRight :
            SLCoord K n →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n).toRingHom := by
    rw [actionFrameMatrix_def, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 1
    · have hcomp_alg : (chartActionPhiTensor K hkn I).comp
          (Algebra.TensorProduct.includeLeft :
            OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n) =
          ιL_ch.comp (chartToSLCoord K hkn I) := by
        apply MvPolynomial.algHom_ext
        intro x
        simp [chartActionPhiTensor, ιL_ch]
      have hcomp : (chartActionPhiTensor K hkn I).toRingHom.comp
          (Algebra.TensorProduct.includeLeft :
            OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom =
          ιL_ch.toRingHom.comp (chartToSLCoord K hkn I).toRingHom :=
        RingHom.ext fun x ↦ AlgHom.congr_fun hcomp_alg x
      rw [← RingHom.coe_comp, hcomp, RingHom.coe_comp, ← Matrix.map_map,
        map_chartFrameMatrix_chartToSLCoord]
    · have hcomp_alg : (chartActionPhiTensor K hkn I).comp
          (Algebra.TensorProduct.includeRight :
            SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n) =
          (Algebra.TensorProduct.includeRight :
            SLCoord K n →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n) := by
        ext x
        simp [chartActionPhiTensor]
      have hcomp : (chartActionPhiTensor K hkn I).toRingHom.comp
          (Algebra.TensorProduct.includeRight :
            SLCoord K n →ₐ[K] OpenCellPoly K k n ⊗[K] SLCoord K n).toRingHom =
          (Algebra.TensorProduct.includeRight :
            SLCoord K n →ₐ[K] SLChartCoord K hkn I ⊗[K] SLCoord K n).toRingHom :=
        RingHom.ext fun x ↦ AlgHom.congr_fun hcomp_alg x
      rw [← RingHom.coe_comp, hcomp]
  rw [hφ_act, ← Matrix.mul_assoc, hX_AW]
  ext r c
  simp only [Matrix.map_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, AlgHom.comp_apply,
    slTopRowsGeneric_apply, Bialgebra.comulAlgHom_apply, comul_slGenericMatrix, map_sum,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp [chartActionPsi, X_top_L, ιL_ch]

private lemma chartAction_comul_minor_eq (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    chartActionPsi K hkn I ((Bialgebra.comulAlgHom K (SLCoord K n)) (slTopRowsPlucker K hkn J)) =
      (chartActionLeftFactor K hkn I).det * chartActionPhiTensor K hkn I (actionMinor K I J) := by
  have hL : chartActionPsi K hkn I
        ((Bialgebra.comulAlgHom K (SLCoord K n)) (slTopRowsPlucker K hkn J)) =
      ((slTopRowsGeneric K hkn).map
        ((chartActionPsi K hkn I).comp
          (Bialgebra.comulAlgHom K (SLCoord K n))).toRingHom).pluckerMinor J := by
    rw [slTopRowsPlucker_def K hkn J, Matrix.pluckerMinor_map]
    rfl
  have hR : chartActionPhiTensor K hkn I (actionMinor K I J) =
      ((actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom).pluckerMinor J := by
    rw [actionMinor_def K I J, Matrix.pluckerMinor_map]
    rfl
  rw [hL, hR, chartAction_comul_mat K hkn I, Matrix.pluckerMinor_def, Matrix.pluckerMinor_def,
    Matrix.pluckerSubmatrix_mul, Matrix.det_mul, ← Matrix.pluckerMinor_def]

private lemma chartAction_comul_isUnit (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    let ι₂ := IsScalarTower.toAlgHom K (SLChartCoord K hkn I ⊗[K] SLCoord K n)
      (ChartActionTarget K hkn I J)
    IsUnit
      ((ι₂.comp ((chartActionPsi K hkn I).comp (Bialgebra.comulAlgHom K (SLCoord K n))))
        (slTopRowsPlucker K hkn J)) := by
  intro ι₂
  change IsUnit (ι₂ (chartActionPsi K hkn I
    ((Bialgebra.comulAlgHom K (SLCoord K n)) (slTopRowsPlucker K hkn J))))
  rw [chartAction_comul_minor_eq K hkn I J, map_mul]
  exact ((isUnit_det_chartActionLeftFactor K hkn I).map ι₂.toRingHom).mul
    (IsLocalization.Away.algebraMap_isUnit (S := ChartActionTarget K hkn I J)
      (chartActionPhiTensor K hkn I (actionMinor K I J)))

private noncomputable def chartActionComulLoc (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    SLChartCoord K hkn J →ₐ[K] ChartActionTarget K hkn I J :=
  IsLocalization.Away.liftAlgHom (slTopRowsPlucker K hkn J) (chartAction_comul_isUnit K hkn I J)

private lemma isPoissonAlgHom_chartActionComulLoc {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    let hSL := isPoissonBracket_slScaledSklyaninBracket (K := K) (n := n) c S
    let BT₂ := ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL).localization
      (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
      (ChartActionTarget K hkn I J)
    LinearMap.IsPoissonAlgHom (slChartBracket c S hkn J) BT₂ (chartActionComulLoc K hkn I J) := by
  intro hSL BT₂
  have hBT₂ := ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL
    ).isPoissonBracket_localization
    (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
    (ChartActionTarget K hkn I J)
  have hψ_pois : LinearMap.IsPoissonAlgHom
      (LinearMap.tensorPoisson (slScaledSklyaninBracket c S) (slScaledSklyaninBracket c S))
      (LinearMap.tensorPoisson (slChartBracket c S hkn I) (slScaledSklyaninBracket c S))
      (chartActionPsi K hkn I) := by
    rw [show chartActionPsi K hkn I = Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I))
        (AlgHom.id K (SLCoord K n)) from rfl, algebraTensor_map_eq_productMap,
      hSL.isPoissonAlgHom_productMap_iff hSL
        ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL)]
    refine ⟨?_, ?_, ?_⟩
    · exact (LinearMap.isPoissonAlgHom_includeLeft (slChartBracket c S hkn I) hSL).comp
        (by
          rw [slChartBracket_def]
          exact hSL.isPoissonAlgHom_toAlgHom _ _)
    · exact (LinearMap.isPoissonAlgHom_includeRight (isPoissonBracket_slChartBracket c S hkn I)
        _).comp (LinearMap.isPoissonAlgHom_id (slScaledSklyaninBracket c S))
    · intro f g
      exact LinearMap.tensorPoisson_includeLeft_includeRight
        (isPoissonBracket_slChartBracket c S hkn I) hSL _ g
  rw [slChartBracket_def]
  refine (hSL.isPoissonAlgHom_liftAlgHom_iff
    (Submonoid.powers (slTopRowsPlucker K hkn J)) (SLChartCoord K hkn J) hBT₂ _).mpr ?_
  exact (((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL
    |>.isPoissonAlgHom_toAlgHom
    (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
    (ChartActionTarget K hkn I J)).comp hψ_pois).comp
    (isPoissonHopfAlgebra_slScaledSklyaninBracket c S).isPoissonAlgHom_comul

private lemma chartActionComulLoc_map_topRows (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    let ι₂ := IsScalarTower.toAlgHom K (SLChartCoord K hkn I ⊗[K] SLCoord K n)
      (ChartActionTarget K hkn I J)
    let ιJ := algebraMap (SLCoord K n) (SLChartCoord K hkn J)
    ((slTopRowsGeneric K hkn).map ιJ).map (chartActionComulLoc K hkn I J).toRingHom =
      ((slTopRowsGeneric K hkn).map
        ((chartActionPsi K hkn I).comp
          (Bialgebra.comulAlgHom K (SLCoord K n))).toRingHom).map ι₂.toRingHom := by
  intro ι₂ ιJ
  ext r s
  simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact IsLocalization.Away.lift_eq (slTopRowsPlucker K hkn J)
    (chartAction_comul_isUnit K hkn I J) (slTopRowsGeneric K hkn r s)

private lemma chartActionPhiLoc_map_frame (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    let ι_act := algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I J)
    let ι₂ := IsScalarTower.toAlgHom K (SLChartCoord K hkn I ⊗[K] SLCoord K n)
      (ChartActionTarget K hkn I J)
    ((actionFrameMatrix K I).map ι_act).map (chartActionPhiLoc K hkn I J).toRingHom =
      ((actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom).map ι₂.toRingHom := by
  intro ι_act ι₂
  ext r s
  simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact IsLocalization.Away.lift_eq (actionMinor K I J)
    (chartActionPhi_isUnit hkn I J) (actionFrameMatrix K I r s)

private lemma chartAction_comm_eq (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    (chartActionComulLoc K hkn I J).comp (chartToSLCoord K hkn J) =
      (chartActionPhiLoc K hkn I J).comp (chartActionAlgHom K I J) := by
  let ι_act := algebraMap (OpenCellPoly K k n ⊗[K] SLCoord K n) (ChartActionCoord K I J)
  let ι₂ := IsScalarTower.toAlgHom K (SLChartCoord K hkn I ⊗[K] SLCoord K n)
    (ChartActionTarget K hkn I J)
  let ιJ := algebraMap (SLCoord K n) (SLChartCoord K hkn J)
  have hXJ : ((slTopRowsGeneric K hkn).map ιJ).InPluckerChart J := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← slTopRowsPlucker_def]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hAct : ((actionFrameMatrix K I).map ι_act).InPluckerChart J := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← actionMinor_def]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hdet_map : ι₂.toRingHom (chartActionLeftFactor K hkn I).det =
      ((chartActionLeftFactor K hkn I).map ι₂.toRingHom).det :=
    RingHom.map_det ι₂.toRingHom (chartActionLeftFactor K hkn I)
  have hg_det : IsUnit ((chartActionLeftFactor K hkn I).map ι₂.toRingHom).det :=
    hdet_map ▸ (isUnit_det_chartActionLeftFactor K hkn I).map ι₂.toRingHom
  have hmat_mid := congrArg (fun M ↦ (M.map ι₂.toRingHom).pluckerNormalize J)
    (chartAction_comul_mat K hkn I)
  have hmat_mul : ((chartActionLeftFactor K hkn I *
        (actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom).map
        ι₂.toRingHom).pluckerNormalize J =
      (((actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom).map
        ι₂.toRingHom).pluckerNormalize J := by
    rw [Matrix.map_mul]
    exact Matrix.pluckerNormalize_mul ((chartActionLeftFactor K hkn I).map ι₂.toRingHom)
      hg_det J (((actionFrameMatrix K I).map (chartActionPhiTensor K hkn I).toRingHom).map
        ι₂.toRingHom)
  have hmat_L := congrArg (Matrix.pluckerNormalize J) (chartActionComulLoc_map_topRows K hkn I J)
  have hmat_R := congrArg (Matrix.pluckerNormalize J) (chartActionPhiLoc_map_frame K hkn I J)
  have hmat_eq : (((slTopRowsGeneric K hkn).map ιJ).map
        (chartActionComulLoc K hkn I J).toRingHom).pluckerNormalize J =
      (((actionFrameMatrix K I).map ι_act).map
        (chartActionPhiLoc K hkn I J).toRingHom).pluckerNormalize J :=
    hmat_L.trans (hmat_mid.trans (hmat_mul.trans hmat_R.symm))
  apply MvPolynomial.algHom_ext
  intro p
  simp only [AlgHom.comp_apply, chartToSLCoord_X, chartActionAlgHom_X]
  have hL_eq : (chartActionComulLoc K hkn I J)
        (slChartNormMatrix K hkn J p.1 (compPluckerEmb J p.2)) =
      ((((slTopRowsGeneric K hkn).map ιJ).map
        (chartActionComulLoc K hkn I J).toRingHom).pluckerNormalize J)
        p.1 (compPluckerEmb J p.2) := by
    have hnorm := congrArg (fun M ↦ M p.1 (compPluckerEmb J p.2))
      (pluckerNormalize_map hXJ (chartActionComulLoc K hkn I J).toRingHom)
    rw [Matrix.map_apply] at hnorm
    rw [slChartNormMatrix_def]
    exact hnorm
  have hR_eq : (chartActionPhiLoc K hkn I J)
        (((actionFrameMatrix K I).map ι_act).pluckerNormalize J p.1 (compPluckerEmb J p.2)) =
      ((((actionFrameMatrix K I).map ι_act).map
        (chartActionPhiLoc K hkn I J).toRingHom).pluckerNormalize J)
        p.1 (compPluckerEmb J p.2) := by
    have hnorm := congrArg (fun M ↦ M p.1 (compPluckerEmb J p.2))
      (pluckerNormalize_map hAct (chartActionPhiLoc K hkn I J).toRingHom)
    rw [Matrix.map_apply] at hnorm
    exact hnorm
  exact hL_eq.trans ((congrArg (fun M ↦ M p.1 (compPluckerEmb J p.2)) hmat_eq).trans hR_eq.symm)

/-- **Proposition 4.1(ii)**: for any `c`, `S`, and Plücker charts `I, J`, the
right action pullback `chartActionAlgHom K I J` is a Poisson algebra morphism from
`(OpenCellPoly K k n, grassmannianChartBracket c S J)` into `(ChartActionCoord K I J,
chartActionBracket (grassmannianChartBracket c S I) ... c S I J)`. -/
theorem isPoissonAlgHom_chartActionAlgHom {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    LinearMap.IsPoissonAlgHom (grassmannianChartBracket c S J)
      (chartActionBracket (grassmannianChartBracket c S I)
        (isPoissonBracket_grassmannianChartBracket c S hkn I) c S I J)
      (chartActionAlgHom K I J) := by
  let hSL := isPoissonBracket_slScaledSklyaninBracket (K := K) (n := n) c S
  let BT₂ := ((isPoissonBracket_slChartBracket c S hkn I).tensorPoisson hSL).localization
    (Submonoid.powers (chartActionPhiTensor K hkn I (actionMinor K I J)))
    (ChartActionTarget K hkn I J)
  have hφLoc_inj := chartActionPhiLoc_injective K hkn I J
  have hφLoc_pois := isPoissonAlgHom_chartActionPhiLoc c S hkn I J
  have hcomulChart_pois := isPoissonAlgHom_chartActionComulLoc c S hkn I J
  have hcomm := chartAction_comm_eq K hkn I J
  rw [LinearMap.isPoissonAlgHom_iff]
  intro f g
  apply hφLoc_inj
  have h1 := AlgHom.congr_fun hcomm (grassmannianChartBracket c S J f g)
  have h2 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp
    (hcomulChart_pois.comp (isPoissonAlgHom_chartToSLCoord c S hkn J)) f g
  have h3 := (LinearMap.isPoissonAlgHom_iff _ _ _).mp hφLoc_pois
    (chartActionAlgHom K I J f) (chartActionAlgHom K I J g)
  have hf := AlgHom.congr_fun hcomm f
  have hg := AlgHom.congr_fun hcomm g
  simp only [AlgHom.comp_apply] at h1 h2 hf hg
  have hBT : BT₂ ((chartActionComulLoc K hkn I J) ((chartToSLCoord K hkn J) f))
        ((chartActionComulLoc K hkn I J) ((chartToSLCoord K hkn J) g)) =
      BT₂ ((chartActionPhiLoc K hkn I J) ((chartActionAlgHom K I J) f))
        ((chartActionPhiLoc K hkn I J) ((chartActionAlgHom K I J) g)) :=
    (congrArg (fun x ↦ BT₂ x _) hf).trans (congrArg (BT₂ _) hg)
  exact h1.symm.trans (h2.trans (hBT.trans h3.symm))

/-- Proposition 4.1(ii) on the standard open cell `I = J = stdPluckerEmb hkn`:
`chartActionAlgHom K (stdPluckerEmb hkn) (stdPluckerEmb hkn)` is a Poisson morphism for
`grassmannianScaledPolyBracket c S hkn`. -/
theorem isPoissonAlgHom_chartActionAlgHom_std {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) :
    let I₀ := stdPluckerEmb hkn
    LinearMap.IsPoissonAlgHom (grassmannianScaledPolyBracket c S hkn)
      (chartActionBracket (grassmannianScaledPolyBracket c S hkn)
        (isPoissonBracket_grassmannianScaledPolyBracket c S hkn) c S I₀ I₀)
      (chartActionAlgHom K I₀ I₀) := by
  intro I₀
  have h := isPoissonAlgHom_chartActionAlgHom (K := K) c S hkn I₀ I₀
  simpa only [grassmannianScaledPolyBracket_eq_grassmannianChartBracket] using h

end ChartSLAction

end Papers.arxiv_0909_0361
