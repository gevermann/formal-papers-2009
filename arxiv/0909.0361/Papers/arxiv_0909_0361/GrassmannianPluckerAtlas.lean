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

public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation
public import Papers.arxiv_0909_0361.GrassmannianParabolic
public import Papers.arxiv_0909_0361.GrassmannianSeedMinors

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Derivation.Basic

/-!
# Plücker Chart Poisson Atlas and Overlap Gluing on $\mathcal{P}_k \backslash \mathrm{SL}_n$

This module formalizes the affine Plücker chart atlas on $\mathcal{P}_k \backslash \mathrm{SL}_n$
via localizations `SLChartCoord K hkn I` of `SLCoord K n` at top-$k$-row Plücker minors
$\Delta_I$, proves injectivity of every chart embedding `chartToSLCoord K hkn I`, derives the
explicit chart Poisson biderivation `grassmannianChartBracket c S I`, proves that each chart
embedding is a Poisson algebra isomorphism onto its image under `slChartBracket c S hkn I` (thereby
proving the Jacobi identity on every chart), and establishes Poisson gluing on overlaps $U_I \cap
U_J$, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».compPluckerEmb`, `Papers.«arxiv-0909.0361».embSumEquiv`,
  `Papers.«arxiv-0909.0361».slTopRowsGeneric`, `Papers.«arxiv-0909.0361».slTopRowsPlucker`:
  complementary column embeddings and top-$k$-row Plücker minors $\Delta_I \in \mathcal{O}
  (\mathrm{SL}_n)$.
- `Papers.«arxiv-0909.0361».SLChartCoord`, `Papers.«arxiv-0909.0361».slChartBracket`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_slChartBracket`,
  `Papers.«arxiv-0909.0361».slChartNormMatrix`, `Papers.«arxiv-0909.0361».chartToSLCoord`,
  `Papers.«arxiv-0909.0361».chartFrameMatrix`,
  `Papers.«arxiv-0909.0361».map_chartFrameMatrix_chartToSLCoord`,
  `Papers.«arxiv-0909.0361».chartToSLCoordRetract`,
  `Papers.«arxiv-0909.0361».chartToSLCoordRetract_topRows`,
  `Papers.«arxiv-0909.0361».chartToSLCoordRetract_comp`,
  `Papers.«arxiv-0909.0361».chartToSLCoord_injective`: Plücker chart localizations, normalized
  chart frames $W_I = A_I^{-1} X_{\mathrm{top}}$, section retractions, and injective chart
  pullbacks.
- `Papers.«arxiv-0909.0361».grassmannianChartBracket`,
  `Papers.«arxiv-0909.0361».isPoissonAlgHom_chartToSLCoord`,
  `Papers.«arxiv-0909.0361».isPoissonBracket_grassmannianChartBracket`: explicit chart Poisson
  brackets on `OpenCellPoly K k n`, Poisson compatibility with `chartToSLCoord`, and Jacobi
  identity.
- `Papers.«arxiv-0909.0361».SLOverlapCoord`, `Papers.«arxiv-0909.0361».slOverlapBracket`,
  `Papers.«arxiv-0909.0361».slChartToOverlapLeft`,
  `Papers.«arxiv-0909.0361».slChartToOverlapRight`,
  `Papers.«arxiv-0909.0361».overlapChartHomLeft`, `Papers.«arxiv-0909.0361».overlapChartHomRight`,
  `Papers.«arxiv-0909.0361».pluckerNormalize_overlapChart_eq`: overlap gluing on $U_I \cap U_J$.

## Source correspondence

- `poisongrass2.tex`:
  - Section 4.1 (lines 620–633, 662–680): `Papers.«arxiv-0909.0361».chartToSLCoord`,
    `Papers.«arxiv-0909.0361».chartFrameMatrix`,
    `Papers.«arxiv-0909.0361».chartToSLCoordRetract`,
    `Papers.«arxiv-0909.0361».chartToSLCoord_injective`,
    `Papers.«arxiv-0909.0361».grassmannianChartBracket`,
    `Papers.«arxiv-0909.0361».isPoissonAlgHom_chartToSLCoord`,
    `Papers.«arxiv-0909.0361».isPoissonBracket_grassmannianChartBracket`,
    `Papers.«arxiv-0909.0361».pluckerNormalize_overlapChart_eq`.

## Implementation notes

`grassmannianChartBracket` adopts the Section 3 Sklyanin sign convention consistently.
-/

public section

namespace Papers.arxiv_0909_0361

open scoped Matrix
universe u

/-! ### 1. Complementary Column Embeddings and Plücker Chart Localizations -/

section PluckerEmbeddingsAndCharts

/-- Strictly increasing order embedding `Fin (n - k) ↪o Fin n` enumerating the complement
$[n] \setminus I([k])$ of a $k$-element Plücker subset $I : \mathrm{Fin}\, k \hookrightarrow_o
\mathrm{Fin}\, n$. -/
def compPluckerEmb {k n : ℕ} (I : Fin k ↪o Fin n) : Fin (n - k) ↪o Fin n :=
  (Finset.univ \ Finset.univ.map I.toEmbedding).orderEmbOfFin (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin])

/-- Definitional formula for `compPluckerEmb`. -/
theorem compPluckerEmb_def {k n : ℕ} (I : Fin k ↪o Fin n) :
    compPluckerEmb I =
      (Finset.univ \ Finset.univ.map I.toEmbedding).orderEmbOfFin (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin]) := by
  rfl

/-- Image of `compPluckerEmb I` equals the complement of the image of `I`. -/
@[simp] theorem map_compPluckerEmb {k n : ℕ} (I : Fin k ↪o Fin n) :
    Finset.univ.map (compPluckerEmb I).toEmbedding =
      Finset.univ \ Finset.univ.map I.toEmbedding := by
  apply Finset.coe_injective
  rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
  change Set.range (compPluckerEmb I) = ↑(Finset.univ \ Finset.univ.map I.toEmbedding)
  rw [compPluckerEmb_def, Finset.range_orderEmbOfFin]

/-- Disjointness of `I` and `compPluckerEmb I`. -/
theorem disjoint_map_compPluckerEmb {k n : ℕ} (I : Fin k ↪o Fin n) :
    Disjoint (Finset.univ.map I.toEmbedding) (Finset.univ.map (compPluckerEmb I).toEmbedding) := by
  rw [map_compPluckerEmb]; exact disjoint_sdiff_self_right

/-- Exhaustiveness of `I` and `compPluckerEmb I`: every `c : Fin n` lies in one of their ranges.
-/
theorem mem_range_or_compPluckerEmb {k n : ℕ} (I : Fin k ↪o Fin n) (c : Fin n) :
    c ∈ Set.range I ∨ c ∈ Set.range (compPluckerEmb I) := by
  by_cases hc : c ∈ Finset.univ.map I.toEmbedding
  · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hc; exact Or.inl ⟨u, rfl⟩
  · have hc' : c ∈ Finset.univ.map (compPluckerEmb I).toEmbedding := by
      rw [map_compPluckerEmb]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hc'; exact Or.inr ⟨v, rfl⟩

/-- On `stdPluckerEmb hkn`, `compPluckerEmb` is the shifted inclusion $j \mapsto k + j$. -/
@[simp] theorem compPluckerEmb_stdPluckerEmb {k n : ℕ} (hkn : k ≤ n) (j : Fin (n - k)) :
    (compPluckerEmb (stdPluckerEmb hkn) j).1 = k + j.1 := by
  let f : Fin (n - k) ↪o Fin n :=
    OrderEmbedding.ofStrictMono (fun s ↦ ⟨k + s.1, by omega⟩) (fun _ _ h ↦ Nat.add_lt_add_left h k)
  have hmem : ∀ s : Fin (n - k),
      f s ∈ Finset.univ \ Finset.univ.map (stdPluckerEmb hkn).toEmbedding := fun s ↦ by
    rw [Finset.mem_sdiff, map_stdPluckerEmb, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h ↦ ?_⟩
    have hlt : k + s.1 < k := h.2
    omega
  have huniq := congrFun (Finset.orderEmbOfFin_unique
    (s := Finset.univ \ Finset.univ.map (stdPluckerEmb hkn).toEmbedding)
    (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_map,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]) hmem f.strictMono) j
  rw [compPluckerEmb_def]
  exact (congrArg Fin.val huniq).symm

/-- Column-partition equivalence `Fin k ⊕ Fin (n - k) ≃ Fin n` attached to `I`. -/
noncomputable def embSumEquiv {k n : ℕ} (I : Fin k ↪o Fin n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim I (compPluckerEmb I)) ⟨by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (I.injective h)
    · exfalso
      have ha : I a ∈ Finset.univ.map I.toEmbedding := Finset.mem_map_of_mem _ (Finset.mem_univ a)
      have hb : compPluckerEmb I b ∈ Finset.univ.map (compPluckerEmb I).toEmbedding :=
        Finset.mem_map_of_mem _ (Finset.mem_univ b)
      change I a = compPluckerEmb I b at h
      rw [h] at ha
      exact Finset.disjoint_left.mp (disjoint_map_compPluckerEmb I) ha hb
    · exfalso
      have ha : compPluckerEmb I a ∈ Finset.univ.map (compPluckerEmb I).toEmbedding :=
        Finset.mem_map_of_mem _ (Finset.mem_univ a)
      have hb : I b ∈ Finset.univ.map I.toEmbedding := Finset.mem_map_of_mem _ (Finset.mem_univ b)
      change compPluckerEmb I a = I b at h
      rw [h] at ha
      exact Finset.disjoint_right.mp (disjoint_map_compPluckerEmb I) ha hb
    · exact congrArg Sum.inr ((compPluckerEmb I).injective h),
    fun c ↦ (mem_range_or_compPluckerEmb I c).elim
      (fun ⟨a, ha⟩ ↦ ⟨Sum.inl a, ha⟩) (fun ⟨b, hb⟩ ↦ ⟨Sum.inr b, hb⟩)⟩

@[simp, grind =] theorem embSumEquiv_inl {k n : ℕ} (I : Fin k ↪o Fin n) (r : Fin k) :
    embSumEquiv I (Sum.inl r) = I r := by
  rfl

@[simp, grind =] theorem embSumEquiv_inr {k n : ℕ} (I : Fin k ↪o Fin n) (c : Fin (n - k)) :
    embSumEquiv I (Sum.inr c) = compPluckerEmb I c := by
  rfl

/-- Generic top-$k$-row matrix of `SLCoord K n`. -/
noncomputable def slTopRowsGeneric (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    Matrix (Fin k) (Fin n) (SLCoord K n) :=
  slTopRows hkn (slGenericMatrix K n)

/-- Definitional formula for `slTopRowsGeneric`. -/
theorem slTopRowsGeneric_def (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n) :
    slTopRowsGeneric K hkn = slTopRows hkn (slGenericMatrix K n) := by
  rfl

/-- Entrywise formula for `slTopRowsGeneric`. -/
@[simp, grind =] theorem slTopRowsGeneric_apply (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (r : Fin k) (c : Fin n) :
    slTopRowsGeneric K hkn r c = slGenericMatrix K n ⟨r.1, by omega⟩ c := by
  rw [slTopRowsGeneric_def, slTopRows_apply]

/-- $I$-th Plücker minor $\Delta_I$ of the top $k$ rows of `slGenericMatrix K n` in `SLCoord K n`.
-/
noncomputable def slTopRowsPlucker (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : SLCoord K n :=
  (slTopRowsGeneric K hkn).pluckerMinor I

/-- Definitional formula for `slTopRowsPlucker`. -/
theorem slTopRowsPlucker_def (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    slTopRowsPlucker K hkn I = (slTopRowsGeneric K hkn).pluckerMinor I := by
  rfl

/-- Coordinate ring $\mathcal{O}(U_I) = \mathcal{O}(\mathrm{SL}_n)[\Delta_I^{-1}]$ of
the $I$-th Plücker chart preimage in $\mathrm{SL}_n$. -/
noncomputable abbrev SLChartCoord (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : Type u :=
  Localization.Away (slTopRowsPlucker K hkn I)

/-- Localized Sklyanin Poisson bracket on `SLChartCoord K hkn I`. -/
noncomputable def slChartBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    SLChartCoord K hkn I →ₗ[K] SLChartCoord K hkn I →ₗ[K] SLChartCoord K hkn I :=
  (isPoissonBracket_slScaledSklyaninBracket c S).localization
    (Submonoid.powers (slTopRowsPlucker K hkn I)) (SLChartCoord K hkn I)

/-- Definitional formula for `slChartBracket`. -/
theorem slChartBracket_def {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    slChartBracket c S hkn I =
      (isPoissonBracket_slScaledSklyaninBracket c S).localization
        (Submonoid.powers (slTopRowsPlucker K hkn I)) (SLChartCoord K hkn I) := by
  rfl

/-- `slChartBracket c S hkn I` is a Poisson bracket on `SLChartCoord K hkn I`. -/
theorem isPoissonBracket_slChartBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    (slChartBracket c S hkn I).IsPoissonBracket :=
  (isPoissonBracket_slScaledSklyaninBracket c S).isPoissonBracket_localization _ _

/-- Normalized $k \times n$ matrix $W_I = A_I^{-1} X_{\mathrm{top}}$ in `SLChartCoord K hkn I`.
-/
noncomputable def slChartNormMatrix (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : Matrix (Fin k) (Fin n) (SLChartCoord K hkn I) :=
  let ι := algebraMap (SLCoord K n) (SLChartCoord K hkn I)
  ((slTopRowsGeneric K hkn).map ι).pluckerNormalize I

/-- Definitional formula for `slChartNormMatrix`. -/
theorem slChartNormMatrix_def (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    slChartNormMatrix K hkn I =
      ((slTopRowsGeneric K hkn).map
        (algebraMap (SLCoord K n) (SLChartCoord K hkn I))).pluckerNormalize I := by
  rfl

private lemma inPluckerChart_slTopRowsGeneric_map (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    ((slTopRowsGeneric K hkn).map
      (algebraMap (SLCoord K n) (SLChartCoord K hkn I))).InPluckerChart I := by
  rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← slTopRowsPlucker_def]
  exact IsLocalization.Away.algebraMap_isUnit _

private lemma slChartNormMatrix_pluckerSubmatrix (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    (slChartNormMatrix K hkn I).pluckerSubmatrix I = 1 :=
  Matrix.pluckerSubmatrix_pluckerNormalize (inPluckerChart_slTopRowsGeneric_map K hkn I)

private lemma slChartNormMatrix_apply_emb (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (r u : Fin k) :
    slChartNormMatrix K hkn I r (I u) = if r = u then 1 else 0 := by
  have h := congrFun (congrFun (slChartNormMatrix_pluckerSubmatrix K hkn I) r) u
  simpa [Matrix.pluckerSubmatrix_apply, Matrix.one_apply] using h

/-- Embedding of the $I$-th affine Plücker chart `OpenCellPoly K k n` into `SLChartCoord K hkn I`
mapping $y_{rc}$ to $(A_I^{-1} X_{\mathrm{top}})_{r, I^c(c)}$. -/
noncomputable def chartToSLCoord (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : OpenCellPoly K k n →ₐ[K] SLChartCoord K hkn I :=
  MvPolynomial.aeval fun p ↦ slChartNormMatrix K hkn I p.1 (compPluckerEmb I p.2)

/-- Definitional formula for `chartToSLCoord`. -/
theorem chartToSLCoord_def (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    chartToSLCoord K hkn I =
      MvPolynomial.aeval fun p ↦ slChartNormMatrix K hkn I p.1 (compPluckerEmb I p.2) := by
  rfl

/-- Action of `chartToSLCoord K hkn I` on coordinate variables. -/
@[simp, grind =] theorem chartToSLCoord_X (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (p : Fin k × Fin (n - k)) :
    chartToSLCoord K hkn I (MvPolynomial.X p) =
      slChartNormMatrix K hkn I p.1 (compPluckerEmb I p.2) := by
  rw [chartToSLCoord_def, MvPolynomial.aeval_X]

end PluckerEmbeddingsAndCharts

/-! ### 2. Chart Frame Matrix, Section Retraction, and Injectivity -/

section ChartInjectivity

/-- Normalized $k \times n$ coordinate frame $W_I(Y)$ over `OpenCellPoly K k n` with identity
columns on `I` and $y_{rc} = X_{(r, c)}$ on `compPluckerEmb I`. -/
noncomputable def chartFrameMatrix (K : Type*) [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) : Matrix (Fin k) (Fin n) (OpenCellPoly K k n) :=
  Matrix.of fun r c ↦ match (embSumEquiv I).symm c with
    | Sum.inl u => if r = u then 1 else 0
    | Sum.inr d => MvPolynomial.X (r, d)

/-- Definitional formula for `chartFrameMatrix`. -/
theorem chartFrameMatrix_def (K : Type*) [CommRing K] {k n : ℕ} (I : Fin k ↪o Fin n) :
    chartFrameMatrix K I = Matrix.of fun r c ↦ match (embSumEquiv I).symm c with
      | Sum.inl u => if r = u then 1 else 0
      | Sum.inr d => MvPolynomial.X (r, d) := by rfl

/-- Evaluation of `chartFrameMatrix K I` on `I u`. -/
@[simp, grind =] theorem chartFrameMatrix_apply_emb (K : Type*) [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) (r u : Fin k) :
    chartFrameMatrix K I r (I u) = if r = u then 1 else 0 := by
  rw [chartFrameMatrix_def, Matrix.of_apply,
    show (embSumEquiv I).symm (I u) = Sum.inl u from (embSumEquiv I).symm_apply_eq.mpr rfl]

/-- Evaluation of `chartFrameMatrix K I` on `compPluckerEmb I d`. -/
@[simp, grind =] theorem chartFrameMatrix_apply_comp (K : Type*) [CommRing K] {k n : ℕ}
    (I : Fin k ↪o Fin n) (r : Fin k) (d : Fin (n - k)) :
    chartFrameMatrix K I r (compPluckerEmb I d) = MvPolynomial.X (r, d) := by
  rw [chartFrameMatrix_def, Matrix.of_apply,
    show (embSumEquiv I).symm (compPluckerEmb I d) = Sum.inr d from
      (embSumEquiv I).symm_apply_eq.mpr rfl]

/-- Pushing `chartFrameMatrix K I` forward via `chartToSLCoord K hkn I` yields
`slChartNormMatrix K hkn I`. -/
theorem map_chartFrameMatrix_chartToSLCoord (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    (chartFrameMatrix K I).map (chartToSLCoord K hkn I).toRingHom =
      slChartNormMatrix K hkn I := by
  ext r c
  rcases mem_range_or_compPluckerEmb I c with ⟨u, rfl⟩ | ⟨d, rfl⟩
  · rw [Matrix.map_apply, chartFrameMatrix_apply_emb, slChartNormMatrix_apply_emb]
    split_ifs <;> simp
  · rw [Matrix.map_apply, chartFrameMatrix_apply_comp]
    exact chartToSLCoord_X K hkn I (r, d)

private lemma prod_fin_diag_update_zero {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (z : R),
      (∏ c : Fin m, if c.1 = 0 then z else (1 : R)) = if m = 0 then 1 else z
  | 0, _ => by simp
  | m + 1, z => by rw [Fin.prod_univ_succ]; simp

private lemma orderEmbedding_fin_self_eq_id {k : ℕ} (I : Fin k ↪o Fin k) (r : Fin k) :
    I r = r := by
  have h1 := Finset.orderEmbOfFin_unique (Fintype.card_fin k)
    (fun _ ↦ Finset.mem_univ _) I.strictMono
  have h2 := Finset.orderEmbOfFin_unique (Fintype.card_fin k)
    (fun _ ↦ Finset.mem_univ _) (strictMono_id : StrictMono (id : Fin k → Fin k))
  exact congrFun (h1.trans h2.symm) r

private noncomputable def chartSectionRawMatrix (K : Type*) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) : Matrix (Fin n) (Fin n) (OpenCellPoly K k n) :=
  let Y : Matrix (Fin k) (Fin (n - k)) (OpenCellPoly K k n) :=
    Matrix.of fun r c ↦ MvPolynomial.X (r, c)
  let e := embSumEquiv I
  let eStd : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let π : Equiv.Perm (Fin n) := eStd.symm.trans e
  let sgn : OpenCellPoly K k n := ((Equiv.Perm.sign π : ℤ) : OpenCellPoly K k n)
  let Dbot : Matrix (Fin (n - k)) (Fin (n - k)) (OpenCellPoly K k n) :=
    Matrix.diagonal fun c : Fin (n - k) ↦ if c.1 = 0 then sgn else 1
  (Matrix.fromBlocks 1 Y 0 Dbot).submatrix eStd.symm e.symm

private lemma chartSectionRawMatrix_det (K : Type*) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    (chartSectionRawMatrix K hkn I).det = 1 := by
  let Y : Matrix (Fin k) (Fin (n - k)) (OpenCellPoly K k n) :=
    Matrix.of fun r c ↦ MvPolynomial.X (r, c)
  let e := embSumEquiv I
  let eStd : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let π : Equiv.Perm (Fin n) := eStd.symm.trans e
  let sgn : OpenCellPoly K k n := ((Equiv.Perm.sign π : ℤ) : OpenCellPoly K k n)
  let Dbot : Matrix (Fin (n - k)) (Fin (n - k)) (OpenCellPoly K k n) :=
    Matrix.diagonal fun c : Fin (n - k) ↦ if c.1 = 0 then sgn else 1
  let B : Matrix (Fin k ⊕ Fin (n - k)) (Fin k ⊕ Fin (n - k)) (OpenCellPoly K k n) :=
    Matrix.fromBlocks 1 Y 0 Dbot
  have hM_eq : chartSectionRawMatrix K hkn I =
      (B.submatrix eStd.symm eStd.symm).submatrix id π.symm := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [chartSectionRawMatrix, B, Matrix.submatrix_apply, id_eq]
    rw [show π.symm j = eStd (e.symm j) from rfl, eStd.symm_apply_apply]
  have hdetB : B.det = Dbot.det := by
    dsimp [B]; rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  rw [hM_eq, Matrix.det_permute', Matrix.det_submatrix_equiv_self, hdetB]
  have hD : Dbot.det = if n - k = 0 then 1 else sgn := by
    dsimp [Dbot]; rw [Matrix.det_diagonal]; exact prod_fin_diag_update_zero sgn
  rw [hD]
  by_cases hnk : n - k = 0
  · have hk_eq : k = n := by omega
    subst hk_eq
    have hπ_one : π = 1 := by
      refine Equiv.ext fun x ↦ ?_
      change e (eStd.symm x) = x
      have heq : ∀ y : Fin k ⊕ Fin (k - k), e y = eStd y := by
        rintro (r | c)
        · apply Fin.ext
          change (I r).1 = (eStd (Sum.inl r)).1
          rw [orderEmbedding_fin_self_eq_id I r]; rfl
        · exact Fin.elim0 (c.cast (by omega))
      rw [heq (eStd.symm x), eStd.apply_symm_apply]
    rw [hπ_one]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnk, Equiv.Perm.sign_symm]
    dsimp only [sgn]; norm_cast; rw [Int.units_mul_self, Units.val_one, Int.cast_one]

private lemma slTopRows_chartSectionRawMatrix (K : Type*) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    slTopRows hkn (chartSectionRawMatrix K hkn I) = chartFrameMatrix K I := by
  let eStd : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  have heStd_inl (r : Fin k) : eStd.symm ⟨r.1, by omega⟩ = Sum.inl r := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext rfl
  ext r c
  rw [slTopRows_apply, chartFrameMatrix_def, Matrix.of_apply]
  dsimp only [chartSectionRawMatrix, Matrix.submatrix_apply]
  rw [heStd_inl]
  cases h : (embSumEquiv I).symm c with
  | inl u => simp [Matrix.one_apply]
  | inr d => simp

private noncomputable def chartSectionSLHom (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) : SLCoord K n →ₐ[K] OpenCellPoly K k n :=
  ((TauCeti.SpecialLinear.pointsMulEquiv (R := K) (A := OpenCellPoly K k n) n).symm
    ⟨chartSectionRawMatrix K hkn I, chartSectionRawMatrix_det K hkn I⟩).ofConv

private lemma chartSectionSLHom_generic (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) (a b : Fin n) :
    chartSectionSLHom K hkn I (slGenericMatrix K n a b) = chartSectionRawMatrix K hkn I a b := by
  rw [chartSectionSLHom, slGenericMatrix_def]
  exact TauCeti.SpecialLinear.ofConv_pointsMulEquiv_symm_genericMatrix K n _ a b

private lemma chartSectionSLHom_plucker_eq_one (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    chartSectionSLHom K hkn I (slTopRowsPlucker K hkn I) = 1 := by
  rw [slTopRowsPlucker_def, Matrix.pluckerMinor_def]
  change (chartSectionSLHom K hkn I).toRingHom ((slTopRowsGeneric K hkn).pluckerSubmatrix I).det = 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.pluckerSubmatrix_map]
  have htop_eq : (slTopRowsGeneric K hkn).map (chartSectionSLHom K hkn I).toRingHom =
      chartFrameMatrix K I := by
    rw [← slTopRows_chartSectionRawMatrix K hkn I]
    ext r c; simp [chartSectionSLHom_generic]
  have hsub : (chartFrameMatrix K I).pluckerSubmatrix I = 1 := by
    ext r u; simp [Matrix.pluckerSubmatrix_apply, Matrix.one_apply]
  rw [htop_eq, hsub, Matrix.det_one]

/-- Section retraction $\mathcal{O}(U_I) \to K[y_{ij}]$ inverting `chartToSLCoord K hkn I`. -/
noncomputable def chartToSLCoordRetract (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : SLChartCoord K hkn I →ₐ[K] OpenCellPoly K k n :=
  IsLocalization.Away.liftAlgHom (slTopRowsPlucker K hkn I) (f := chartSectionSLHom K hkn I)
    (by rw [chartSectionSLHom_plucker_eq_one K hkn I]; exact isUnit_one)

private lemma chartToSLCoordRetract_algebraMap (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (x : SLCoord K n) :
    chartToSLCoordRetract K hkn I (algebraMap (SLCoord K n) (SLChartCoord K hkn I) x) =
      chartSectionSLHom K hkn I x := by
  change IsLocalization.Away.lift (slTopRowsPlucker K hkn I)
      (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        chartSectionSLHom_plucker_eq_one K hkn I]; exact isUnit_one)
      (algebraMap (SLCoord K n) (SLChartCoord K hkn I) x) = _
  exact IsLocalization.Away.lift_eq (slTopRowsPlucker K hkn I) _ x

/-- Pushing `slTopRowsGeneric` through `SLChartCoord` and `chartToSLCoordRetract` yields
`chartFrameMatrix K I`. -/
theorem chartToSLCoordRetract_topRows (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    ((slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn I))).map
        (chartToSLCoordRetract K hkn I).toRingHom =
      chartFrameMatrix K I := by
  rw [← slTopRows_chartSectionRawMatrix K hkn I]
  ext r c
  simp [chartToSLCoordRetract_algebraMap, chartSectionSLHom_generic]

/-- `chartToSLCoordRetract K hkn I` is a left inverse to `chartToSLCoord K hkn I`. -/
@[simp] theorem chartToSLCoordRetract_comp (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) :
    (chartToSLCoordRetract K hkn I).comp (chartToSLCoord K hkn I) =
      AlgHom.id K (OpenCellPoly K k n) := by
  refine MvPolynomial.algHom_ext fun ⟨r, c⟩ ↦ ?_
  let Xloc := (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn I))
  have hAW : Xloc.pluckerSubmatrix I * slChartNormMatrix K hkn I = Xloc :=
    Matrix.pluckerSubmatrix_mul_pluckerNormalize (inPluckerChart_slTopRowsGeneric_map K hkn I)
  have hm := congrArg (fun M : Matrix (Fin k) (Fin n) (SLChartCoord K hkn I) ↦
      M.map (chartToSLCoordRetract K hkn I).toRingHom) hAW
  have hsub : (chartFrameMatrix K I).pluckerSubmatrix I = 1 := by
    ext a b; simp [Matrix.pluckerSubmatrix_apply, Matrix.one_apply]
  rw [Matrix.map_mul, ← Matrix.pluckerSubmatrix_map, chartToSLCoordRetract_topRows, hsub,
    Matrix.one_mul] at hm
  simp only [AlgHom.comp_apply, AlgHom.id_apply, chartToSLCoord_X]
  have hcm := congrFun (congrFun hm r) (compPluckerEmb I c)
  simpa [chartFrameMatrix_apply_comp] using hcm

/-- Every chart embedding `chartToSLCoord K hkn I` is injective over any commutative ring `K`. -/
theorem chartToSLCoord_injective (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : Function.Injective (chartToSLCoord K hkn I) :=
  Function.LeftInverse.injective (g := chartToSLCoordRetract K hkn I) fun f ↦ by
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using
      AlgHom.congr_fun (chartToSLCoordRetract_comp K hkn I) f

end ChartInjectivity

/-! ### 3. Chart Poisson Biderivation and Poisson Isomorphism -/

section ChartPoissonBracket

/-- Explicit chart Poisson biderivation on `OpenCellPoly K k n` induced by `SLChartCoord K hkn I`
equipped with `slChartBracket c S hkn I`. -/
noncomputable def grassmannianChartBracket {K : Type*} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (I : Fin k ↪o Fin n) :
    OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n →ₗ[K] OpenCellPoly K k n :=
  MvPolynomial.polyBiderivation fun p q ↦
    let cI := compPluckerEmb I
    MvPolynomial.C (c / 2 *
      (intSign ((cI q.2 : ℤ) - (cI p.2 : ℤ)) - intSign ((cI q.2 : ℤ) - (I q.1 : ℤ)) -
        intSign ((I p.1 : ℤ) - (cI p.2 : ℤ)) + intSign ((I p.1 : ℤ) - (I q.1 : ℤ)))) *
      MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
    MvPolynomial.C ((S.matrix (I p.1) (cI q.2) + S.matrix (cI p.2) (I q.1) -
      S.matrix (I p.1) (I q.1) - S.matrix (cI p.2) (cI q.2)) / 2) *
      MvPolynomial.X p * MvPolynomial.X q

/-- Definitional formula for `grassmannianChartBracket`. -/
theorem grassmannianChartBracket_def {K : Type*} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (I : Fin k ↪o Fin n) :
    grassmannianChartBracket c S I = MvPolynomial.polyBiderivation fun p q ↦
      let cI := compPluckerEmb I
      MvPolynomial.C (c / 2 *
        (intSign ((cI q.2 : ℤ) - (cI p.2 : ℤ)) - intSign ((cI q.2 : ℤ) - (I q.1 : ℤ)) -
          intSign ((I p.1 : ℤ) - (cI p.2 : ℤ)) + intSign ((I p.1 : ℤ) - (I q.1 : ℤ)))) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
      MvPolynomial.C ((S.matrix (I p.1) (cI q.2) + S.matrix (cI p.2) (I q.1) -
        S.matrix (I p.1) (I q.1) - S.matrix (cI p.2) (cI q.2)) / 2) *
        MvPolynomial.X p * MvPolynomial.X q := by
  rfl

/-- Evaluation of `grassmannianChartBracket` on affine coordinate generators `X p, X q`. -/
@[simp, grind =] theorem grassmannianChartBracket_X_X {K : Type*} [Field K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (I : Fin k ↪o Fin n) (p q : Fin k × Fin (n - k)) :
    grassmannianChartBracket c S I (MvPolynomial.X p) (MvPolynomial.X q) =
      let cI := compPluckerEmb I
      MvPolynomial.C (c / 2 *
        (intSign ((cI q.2 : ℤ) - (cI p.2 : ℤ)) - intSign ((cI q.2 : ℤ) - (I q.1 : ℤ)) -
          intSign ((I p.1 : ℤ) - (cI p.2 : ℤ)) + intSign ((I p.1 : ℤ) - (I q.1 : ℤ)))) *
        MvPolynomial.X (p.1, q.2) * MvPolynomial.X (q.1, p.2) +
      MvPolynomial.C ((S.matrix (I p.1) (cI q.2) + S.matrix (cI p.2) (I q.1) -
        S.matrix (I p.1) (I q.1) - S.matrix (cI p.2) (cI q.2)) / 2) *
        MvPolynomial.X p * MvPolynomial.X q := by
  rw [grassmannianChartBracket_def, MvPolynomial.polyBiderivation_X_X]

private def leftSlotDer {K T : Type*} [CommRing K] [CommRing T] [Algebra K T]
    (B : T →ₗ[K] T →ₗ[K] T) (hB : B.IsPoissonBracket) (v : T) : Derivation K T T :=
  Derivation.mk' (B.flip v) fun a b ↦ by
    simp only [LinearMap.flip_apply, smul_eq_mul, hB.leibniz_left]; ring

private lemma leftSlotDer_apply {K T : Type*} [CommRing K] [CommRing T] [Algebra K T]
    (B : T →ₗ[K] T →ₗ[K] T) (hB : B.IsPoissonBracket) (v u : T) :
    leftSlotDer B hB v u = B u v := by
  rfl

private lemma der_pluckerNormalize_apply {K T : Type*} [CommRing K] [CommRing T] [Algebra K T]
    {k n : ℕ} {X : Matrix (Fin k) (Fin n) T} {I : Fin k → Fin n} (hX : X.InPluckerChart I)
    (D : Derivation K T T) (r : Fin k) (c : Fin n) :
    D (X.pluckerNormalize I r c) =
      ∑ s : Fin k, (X.pluckerSubmatrix I)⁻¹ r s *
        (D (X s c) - ∑ u : Fin k, D (X s (I u)) * X.pluckerNormalize I u c) := by
  let A := X.pluckerSubmatrix I
  let W := X.pluckerNormalize I
  have hAW : A * W = X := Matrix.pluckerSubmatrix_mul_pluckerNormalize hX
  have hmul_map : (A * W).map D = A.map D * W + A * W.map D := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
  have hdiff : W.map D = A⁻¹ * (X.map D - A.map D * W) := by
    have hm := congrArg (fun M : Matrix (Fin k) (Fin n) T ↦ A⁻¹ * M.map D) hAW
    rw [hmul_map, Matrix.mul_add, ← Matrix.mul_assoc A⁻¹ A,
      Matrix.nonsing_inv_mul _ hX.isUnit_det, Matrix.one_mul] at hm
    rw [Matrix.mul_sub, ← hm]; abel
  have hent := congrFun (congrFun hdiff r) c
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.sub_apply] at hent
  exact hent

private noncomputable abbrev slChartXloc (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) : Matrix (Fin k) (Fin n) (SLChartCoord K hkn I) :=
  (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn I))

private noncomputable def slChartRowSum {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (α : Fin k) (f : Fin k → SLChartCoord K hkn I) :
    SLChartCoord K hkn I :=
  ∑ b : Fin k, ((slChartXloc K hkn I).pluckerSubmatrix I)⁻¹ α b * f b

private lemma slChartRowSum_add {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (α : Fin k) (f g : Fin k → SLChartCoord K hkn I) :
    slChartRowSum hkn I α (fun b ↦ f b + g b) =
      slChartRowSum hkn I α f + slChartRowSum hkn I α g := by
  simp only [slChartRowSum, mul_add, Finset.sum_add_distrib]

private lemma slChartRowSum_sum {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (α : Fin k) (s : Finset (Fin k))
    (f : Fin k → Fin k → SLChartCoord K hkn I) :
    slChartRowSum hkn I α (fun b ↦ ∑ u ∈ s, f u b) =
      ∑ u ∈ s, slChartRowSum hkn I α (fun b ↦ f u b) := by
  simp only [slChartRowSum, Finset.mul_sum]; exact Finset.sum_comm

private lemma slChartRowSum_mul {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (α : Fin k) (x : SLChartCoord K hkn I)
    (f : Fin k → SLChartCoord K hkn I) :
    slChartRowSum hkn I α (fun b ↦ f b * x) = slChartRowSum hkn I α f * x := by
  simp only [slChartRowSum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma slChartRowSum_Xloc {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (α : Fin k) (d : Fin n) :
    slChartRowSum hkn I α (fun b ↦ slChartXloc K hkn I b d) =
      slChartNormMatrix K hkn I α d := by
  rw [slChartNormMatrix_def, Matrix.pluckerNormalize_def (I := I)]; rfl

private lemma slChartRowSum_emb {K : Type u} [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I : Fin k ↪o Fin n) (α u : Fin k) :
    slChartRowSum hkn I α (fun b ↦ slChartXloc K hkn I b (I u)) =
      if α = u then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul
    ((slChartXloc K hkn I).pluckerSubmatrix I)
    (inPluckerChart_slTopRowsGeneric_map K hkn I).isUnit_det) α) u
  simpa [slChartRowSum, Matrix.mul_apply, Matrix.one_apply] using h

private lemma slChartBracket_Xloc {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n)
    (r₁ r₂ : Fin k) (c₁ c₂ : Fin n) :
    slChartBracket c S hkn I (slChartXloc K hkn I r₁ c₁) (slChartXloc K hkn I r₂ c₂) =
      algebraMap K (SLChartCoord K hkn I)
          (c / 2 * (intSign ((r₂ : ℤ) - (r₁ : ℤ)) + intSign ((c₂ : ℤ) - (c₁ : ℤ)))) *
          (slChartXloc K hkn I r₁ c₂ * slChartXloc K hkn I r₂ c₁) +
        algebraMap K (SLChartCoord K hkn I)
          ((S.matrix ⟨r₁.1, by omega⟩ ⟨r₂.1, by omega⟩ - S.matrix c₁ c₂) / 2) *
          (slChartXloc K hkn I r₁ c₁ * slChartXloc K hkn I r₂ c₂) := by
  rw [slChartBracket_def]
  dsimp only [slChartXloc]
  rw [Matrix.map_apply, Matrix.map_apply, slTopRowsGeneric_apply, slTopRowsGeneric_apply,
    LinearMap.IsPoissonBracket.localization_algebraMap, slScaledSklyaninBracket_entry]
  simp only [map_add, Algebra.smul_def, map_mul,
    ← IsScalarTower.algebraMap_apply K (SLCoord K n) (SLChartCoord K hkn I),
    Matrix.map_apply, slTopRowsGeneric_apply]

private lemma slChartBracket_Xloc_norm {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n)
    (a : Fin k) (c₀ : Fin n) (α : Fin k) (d : Fin n) :
    slChartBracket c S hkn I (slChartXloc K hkn I a c₀) (slChartNormMatrix K hkn I α d) =
      algebraMap K (SLChartCoord K hkn I) (c / 2) * slChartNormMatrix K hkn I α c₀ *
          (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a d -
            ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I)
              (intSign ((I v : ℤ) - (c₀ : ℤ))) * slChartXloc K hkn I a (I v) *
              slChartNormMatrix K hkn I v d) +
        algebraMap K (SLChartCoord K hkn I) ((S.matrix c₀ (I α) - S.matrix c₀ d) / 2) *
          slChartXloc K hkn I a c₀ * slChartNormMatrix K hkn I α d := by
  let T := SLChartCoord K hkn I
  have hB := isPoissonBracket_slChartBracket c S hkn I
  have hXloc : (slChartXloc K hkn I).InPluckerChart I := inPluckerChart_slTopRowsGeneric_map K hkn I
  have hAW : (slChartXloc K hkn I).pluckerSubmatrix I * slChartNormMatrix K hkn I =
      slChartXloc K hkn I :=
    Matrix.pluckerSubmatrix_mul_pluckerNormalize hXloc
  have hX_AW (b : Fin k) (col : Fin n) :
      slChartXloc K hkn I b col = ∑ v : Fin k,
        slChartXloc K hkn I b (I v) * slChartNormMatrix K hkn I v col := by
    have h := congrFun (congrFun hAW b) col; rw [Matrix.mul_apply] at h; exact h.symm
  have hder := der_pluckerNormalize_apply hXloc
    (hB.hamiltonianDerivation (slChartXloc K hkn I a c₀)) α d
  simp only [hB.hamiltonianDerivation_apply] at hder
  rw [← slChartNormMatrix_def] at hder
  have hterm (b : Fin k) :
      slChartBracket c S hkn I (slChartXloc K hkn I a c₀) (slChartXloc K hkn I b d) -
          ∑ v : Fin k, slChartBracket c S hkn I (slChartXloc K hkn I a c₀)
            (slChartXloc K hkn I b (I v)) * slChartNormMatrix K hkn I v d =
        slChartXloc K hkn I b c₀ * (algebraMap K T (c / 2) *
          (algebraMap K T (intSign ((d : ℤ) - (c₀ : ℤ))) * slChartXloc K hkn I a d -
            ∑ v : Fin k, algebraMap K T (intSign ((I v : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d)) +
        ((-algebraMap K T (S.matrix c₀ d / 2) * slChartXloc K hkn I a c₀) *
            slChartXloc K hkn I b d +
          ∑ v : Fin k, (algebraMap K T (S.matrix c₀ (I v) / 2) * slChartXloc K hkn I a c₀ *
            slChartNormMatrix K hkn I v d) * slChartXloc K hkn I b (I v)) := by
    simp_rw [slChartBracket_Xloc]
    let rC := algebraMap K T (c / 2 * intSign ((b : ℤ) - (a : ℤ)))
    let rS := algebraMap K T (S.matrix ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ / 2)
    have hc1 : (∑ v : Fin k,
        (algebraMap K T (c / 2 * (intSign ((b : ℤ) - (a : ℤ)) +
            intSign ((I v : ℤ) - (c₀ : ℤ)))) *
            (slChartXloc K hkn I a (I v) * slChartXloc K hkn I b c₀) +
          algebraMap K T ((S.matrix ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ - S.matrix c₀ (I v)) / 2) *
            (slChartXloc K hkn I a c₀ * slChartXloc K hkn I b (I v))) *
          slChartNormMatrix K hkn I v d) =
        (rC * slChartXloc K hkn I b c₀ *
            ∑ v : Fin k, slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) +
          (algebraMap K T (c / 2) * slChartXloc K hkn I b c₀ *
            ∑ v : Fin k, algebraMap K T (intSign ((I v : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) +
          (rS * slChartXloc K hkn I a c₀ *
            ∑ v : Fin k, slChartXloc K hkn I b (I v) * slChartNormMatrix K hkn I v d) -
          (∑ v : Fin k, algebraMap K T (S.matrix c₀ (I v) / 2) * slChartXloc K hkn I a c₀ *
            slChartNormMatrix K hkn I v d * slChartXloc K hkn I b (I v)) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [rC, rS, mul_add, sub_div, map_add, map_sub, map_mul]; ring
    rw [hc1, ← hX_AW a d, ← hX_AW b d]
    simp only [rC, rS, mul_add, map_add, map_sub, map_mul, sub_div]; ring
  change _ = slChartRowSum hkn I α (fun b ↦ slChartBracket c S hkn I (slChartXloc K hkn I a c₀)
      (slChartXloc K hkn I b d) - ∑ v : Fin k, slChartBracket c S hkn I (slChartXloc K hkn I a c₀)
        (slChartXloc K hkn I b (I v)) * slChartNormMatrix K hkn I v d) at hder
  simp_rw [hterm] at hder
  rw [hder, slChartRowSum_add, slChartRowSum_add, slChartRowSum_sum,
    show (fun b : Fin k ↦ slChartXloc K hkn I b c₀ * (algebraMap K T (c / 2) * _)) =
      fun b ↦ slChartXloc K hkn I b c₀ * (algebraMap K T (c / 2) *
        (algebraMap K T (intSign ((d : ℤ) - (c₀ : ℤ))) * slChartXloc K hkn I a d -
          ∑ v : Fin k, algebraMap K T (intSign ((I v : ℤ) - (c₀ : ℤ))) *
            slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d)) from rfl,
    slChartRowSum_mul, slChartRowSum_Xloc,
    show (fun b : Fin k ↦
        (-algebraMap K T (S.matrix c₀ d / 2) * slChartXloc K hkn I a c₀) *
          slChartXloc K hkn I b d) =
      fun b ↦ slChartXloc K hkn I b d *
        (-algebraMap K T (S.matrix c₀ d / 2) * slChartXloc K hkn I a c₀) from
      funext fun _ ↦ mul_comm _ _,
    slChartRowSum_mul, slChartRowSum_Xloc]
  have hsum_v : (∑ u : Fin k, slChartRowSum hkn I α (fun b ↦
      (algebraMap K T (S.matrix c₀ (I u) / 2) * slChartXloc K hkn I a c₀ *
        slChartNormMatrix K hkn I u d) * slChartXloc K hkn I b (I u))) =
      algebraMap K T (S.matrix c₀ (I α) / 2) * slChartXloc K hkn I a c₀ *
        slChartNormMatrix K hkn I α d := by
    have hterm_u (u : Fin k) :
        slChartRowSum hkn I α (fun b ↦ (algebraMap K T (S.matrix c₀ (I u) / 2) *
            slChartXloc K hkn I a c₀ * slChartNormMatrix K hkn I u d) *
            slChartXloc K hkn I b (I u)) =
          if α = u then algebraMap K T (S.matrix c₀ (I u) / 2) * slChartXloc K hkn I a c₀ *
            slChartNormMatrix K hkn I u d else 0 := by
      rw [show (fun b : Fin k ↦ (algebraMap K T (S.matrix c₀ (I u) / 2) *
            slChartXloc K hkn I a c₀ * slChartNormMatrix K hkn I u d) *
            slChartXloc K hkn I b (I u)) =
          fun b ↦ slChartXloc K hkn I b (I u) * (algebraMap K T (S.matrix c₀ (I u) / 2) *
            slChartXloc K hkn I a c₀ * slChartNormMatrix K hkn I u d) from
          funext fun _ ↦ mul_comm _ _,
        slChartRowSum_mul, slChartRowSum_emb]
      split_ifs <;> ring
    simp only [hterm_u, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum_v]; simp only [sub_div, map_sub]; ring

private lemma slChartBracket_norm_norm {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n)
    (p q : Fin k × Fin (n - k)) :
    slChartBracket c S hkn I (slChartNormMatrix K hkn I p.1 (compPluckerEmb I p.2))
        (slChartNormMatrix K hkn I q.1 (compPluckerEmb I q.2)) =
      chartToSLCoord K hkn I
        (grassmannianChartBracket c S I (MvPolynomial.X p) (MvPolynomial.X q)) := by
  let c₀ := compPluckerEmb I p.2
  let d := compPluckerEmb I q.2
  have hB := isPoissonBracket_slChartBracket c S hkn I
  have hder := der_pluckerNormalize_apply (inPluckerChart_slTopRowsGeneric_map K hkn I)
    (leftSlotDer (slChartBracket c S hkn I) hB (slChartNormMatrix K hkn I q.1 d)) p.1 c₀
  simp only [leftSlotDer_apply] at hder
  rw [← slChartNormMatrix_def] at hder
  change slChartBracket c S hkn I (slChartNormMatrix K hkn I p.1 c₀)
      (slChartNormMatrix K hkn I q.1 d) =
    slChartRowSum hkn I p.1 (fun a ↦ slChartBracket c S hkn I (slChartXloc K hkn I a c₀)
        (slChartNormMatrix K hkn I q.1 d) -
      ∑ u : Fin k, slChartBracket c S hkn I (slChartXloc K hkn I a (I u))
        (slChartNormMatrix K hkn I q.1 d) * slChartNormMatrix K hkn I u c₀) at hder
  have hA_col (a : Fin k) :
      (∑ u : Fin k, slChartBracket c S hkn I (slChartXloc K hkn I a (I u))
          (slChartNormMatrix K hkn I q.1 d) * slChartNormMatrix K hkn I u c₀) =
        algebraMap K (SLChartCoord K hkn I) (c / 2) *
            (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (I q.1 : ℤ))) *
                slChartXloc K hkn I a d -
              ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I)
                (intSign ((I v : ℤ) - (I q.1 : ℤ))) *
                slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) *
            slChartNormMatrix K hkn I q.1 c₀ +
          ∑ u : Fin k, algebraMap K (SLChartCoord K hkn I)
              ((S.matrix (I u) (I q.1) - S.matrix (I u) d) / 2) *
            slChartXloc K hkn I a (I u) * slChartNormMatrix K hkn I q.1 d *
            slChartNormMatrix K hkn I u c₀ := by
    simp_rw [slChartBracket_Xloc_norm, add_mul, Finset.sum_add_distrib]
    congr 1
    have hterm_u (u : Fin k) :
        (algebraMap K (SLChartCoord K hkn I) (c / 2) * slChartNormMatrix K hkn I q.1 (I u) *
            (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (I u : ℤ))) *
                slChartXloc K hkn I a d -
              ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I)
                (intSign ((I v : ℤ) - (I u : ℤ))) *
                slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d)) *
            slChartNormMatrix K hkn I u c₀ =
          if q.1 = u then algebraMap K (SLChartCoord K hkn I) (c / 2) *
            (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (I u : ℤ))) *
                slChartXloc K hkn I a d -
              ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I)
                (intSign ((I v : ℤ) - (I u : ℤ))) *
                slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) *
            slChartNormMatrix K hkn I u c₀ else 0 := by
      rw [slChartNormMatrix_apply_emb]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun u _ ↦ hterm_u u]; simp
  simp_rw [hA_col, slChartBracket_Xloc_norm _ _ _ _ _ _ q.1 d] at hder
  have hsplit (a : Fin k) :
      (algebraMap K (SLChartCoord K hkn I) (c / 2) * slChartNormMatrix K hkn I q.1 c₀ *
          (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a d -
            ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I)
              (intSign ((I v : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) +
        algebraMap K (SLChartCoord K hkn I) ((S.matrix c₀ (I q.1) - S.matrix c₀ d) / 2) *
          slChartXloc K hkn I a c₀ * slChartNormMatrix K hkn I q.1 d) -
      (algebraMap K (SLChartCoord K hkn I) (c / 2) *
          (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (I q.1 : ℤ))) *
              slChartXloc K hkn I a d -
            ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I)
              (intSign ((I v : ℤ) - (I q.1 : ℤ))) *
              slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) *
          slChartNormMatrix K hkn I q.1 c₀ +
        ∑ u : Fin k, algebraMap K (SLChartCoord K hkn I)
            ((S.matrix (I u) (I q.1) - S.matrix (I u) d) / 2) *
          slChartXloc K hkn I a (I u) * slChartNormMatrix K hkn I q.1 d *
          slChartNormMatrix K hkn I u c₀) =
      (slChartXloc K hkn I a d * (algebraMap K (SLChartCoord K hkn I) (c / 2 *
          (intSign ((d : ℤ) - (c₀ : ℤ)) - intSign ((d : ℤ) - (I q.1 : ℤ)))) *
          slChartNormMatrix K hkn I q.1 c₀) +
        ∑ v : Fin k, slChartXloc K hkn I a (I v) * (algebraMap K (SLChartCoord K hkn I) (c / 2 *
          (intSign ((I v : ℤ) - (I q.1 : ℤ)) - intSign ((I v : ℤ) - (c₀ : ℤ)))) *
          slChartNormMatrix K hkn I v d * slChartNormMatrix K hkn I q.1 c₀)) +
      (slChartXloc K hkn I a c₀ * (algebraMap K (SLChartCoord K hkn I)
          ((S.matrix c₀ (I q.1) - S.matrix c₀ d) / 2) * slChartNormMatrix K hkn I q.1 d) +
        ∑ u : Fin k, slChartXloc K hkn I a (I u) * (algebraMap K (SLChartCoord K hkn I)
          ((S.matrix (I u) d - S.matrix (I u) (I q.1)) / 2) * slChartNormMatrix K hkn I q.1 d *
          slChartNormMatrix K hkn I u c₀)) := by
    have had :
        algebraMap K (SLChartCoord K hkn I) (c / 2) * slChartNormMatrix K hkn I q.1 c₀ *
            (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a d) -
          algebraMap K (SLChartCoord K hkn I) (c / 2) *
            (algebraMap K (SLChartCoord K hkn I) (intSign ((d : ℤ) - (I q.1 : ℤ))) *
              slChartXloc K hkn I a d) *
            slChartNormMatrix K hkn I q.1 c₀ =
        slChartXloc K hkn I a d * (algebraMap K (SLChartCoord K hkn I) (c / 2 *
          (intSign ((d : ℤ) - (c₀ : ℤ)) - intSign ((d : ℤ) - (I q.1 : ℤ)))) *
          slChartNormMatrix K hkn I q.1 c₀) := by
      simp only [map_mul, map_sub]; ring
    have hsumC :
        -(algebraMap K (SLChartCoord K hkn I) (c / 2) * slChartNormMatrix K hkn I q.1 c₀ *
            ∑ v : Fin k, algebraMap K (SLChartCoord K hkn I) (intSign ((I v : ℤ) - (c₀ : ℤ))) *
              slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) +
          algebraMap K (SLChartCoord K hkn I) (c / 2) * (∑ v : Fin k,
            algebraMap K (SLChartCoord K hkn I) (intSign ((I v : ℤ) - (I q.1 : ℤ))) *
              slChartXloc K hkn I a (I v) * slChartNormMatrix K hkn I v d) *
            slChartNormMatrix K hkn I q.1 c₀ =
        ∑ v : Fin k, slChartXloc K hkn I a (I v) * (algebraMap K (SLChartCoord K hkn I) (c / 2 *
          (intSign ((I v : ℤ) - (I q.1 : ℤ)) - intSign ((I v : ℤ) - (c₀ : ℤ)))) *
          slChartNormMatrix K hkn I v d * slChartNormMatrix K hkn I q.1 c₀) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, neg_add_eq_sub,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [map_mul, map_sub]; ring
    have hsumS :
        -(∑ u : Fin k, algebraMap K (SLChartCoord K hkn I)
            ((S.matrix (I u) (I q.1) - S.matrix (I u) d) / 2) *
            slChartXloc K hkn I a (I u) * slChartNormMatrix K hkn I q.1 d *
            slChartNormMatrix K hkn I u c₀) =
        ∑ u : Fin k, slChartXloc K hkn I a (I u) * (algebraMap K (SLChartCoord K hkn I)
          ((S.matrix (I u) d - S.matrix (I u) (I q.1)) / 2) * slChartNormMatrix K hkn I q.1 d *
          slChartNormMatrix K hkn I u c₀) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [sub_div, map_sub]; ring
    linear_combination had + hsumC + hsumS
  have hder' : slChartBracket c S hkn I (slChartNormMatrix K hkn I p.1 c₀)
      (slChartNormMatrix K hkn I q.1 d) =
    slChartRowSum hkn I p.1 fun a ↦
      (slChartXloc K hkn I a d * (algebraMap K (SLChartCoord K hkn I) (c / 2 *
          (intSign ((d : ℤ) - (c₀ : ℤ)) - intSign ((d : ℤ) - (I q.1 : ℤ)))) *
          slChartNormMatrix K hkn I q.1 c₀) +
        ∑ v : Fin k, slChartXloc K hkn I a (I v) * (algebraMap K (SLChartCoord K hkn I) (c / 2 *
          (intSign ((I v : ℤ) - (I q.1 : ℤ)) - intSign ((I v : ℤ) - (c₀ : ℤ)))) *
          slChartNormMatrix K hkn I v d * slChartNormMatrix K hkn I q.1 c₀)) +
      (slChartXloc K hkn I a c₀ * (algebraMap K (SLChartCoord K hkn I)
          ((S.matrix c₀ (I q.1) - S.matrix c₀ d) / 2) * slChartNormMatrix K hkn I q.1 d) +
        ∑ u : Fin k, slChartXloc K hkn I a (I u) * (algebraMap K (SLChartCoord K hkn I)
          ((S.matrix (I u) d - S.matrix (I u) (I q.1)) / 2) * slChartNormMatrix K hkn I q.1 d *
          slChartNormMatrix K hkn I u c₀)) := by
    rw [hder]
    exact congrArg (slChartRowSum hkn I p.1) (funext hsplit)
  have hsum_emb (f : Fin k → SLChartCoord K hkn I) :
      (∑ v : Fin k, slChartRowSum hkn I p.1 (fun a ↦ slChartXloc K hkn I a (I v) * f v)) =
        f p.1 := by
    have hterm (v : Fin k) :
        slChartRowSum hkn I p.1 (fun a ↦ slChartXloc K hkn I a (I v) * f v) =
          if p.1 = v then f v else 0 := by
      rw [slChartRowSum_mul, slChartRowSum_emb]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v]; simp
  rw [hder', slChartRowSum_add, slChartRowSum_add, slChartRowSum_add, slChartRowSum_mul,
    slChartRowSum_Xloc, slChartRowSum_mul, slChartRowSum_Xloc, slChartRowSum_sum,
    slChartRowSum_sum, hsum_emb, hsum_emb, grassmannianChartBracket_X_X]
  simp only [map_add, map_mul, chartToSLCoord_X, MvPolynomial.C_eq_algebraMap, AlgHom.commutes,
    map_sub, add_div, sub_div]
  dsimp only [c₀, d]; ring

/-- Every Plücker chart pullback `chartToSLCoord K hkn I` is a Poisson algebra morphism from
`(OpenCellPoly K k n, grassmannianChartBracket c S I)` into `(SLChartCoord K hkn I,
slChartBracket c S hkn I)`. -/
theorem isPoissonAlgHom_chartToSLCoord {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    LinearMap.IsPoissonAlgHom (grassmannianChartBracket c S I) (slChartBracket c S hkn I)
      (chartToSLCoord K hkn I) := by
  have hB := isPoissonBracket_slChartBracket c S hkn I
  have hgen (x y : Fin k × Fin (n - k)) :
      chartToSLCoord K hkn I
          (grassmannianChartBracket c S I (MvPolynomial.X x) (MvPolynomial.X y)) =
        slChartBracket c S hkn I (chartToSLCoord K hkn I (MvPolynomial.X x))
          (chartToSLCoord K hkn I (MvPolynomial.X y)) := by
    simp only [chartToSLCoord_X]; exact (slChartBracket_norm_norm c S hkn I x y).symm
  have hX (x : Fin k × Fin (n - k)) (g : OpenCellPoly K k n) :
      chartToSLCoord K hkn I (grassmannianChartBracket c S I (MvPolynomial.X x) g) =
        slChartBracket c S hkn I (chartToSLCoord K hkn I (MvPolynomial.X x))
          (chartToSLCoord K hkn I g) := by
    induction g using MvPolynomial.induction_on with
    | C r =>
      rw [grassmannianChartBracket_def, MvPolynomial.polyBiderivation_C_right, map_zero,
        chartToSLCoord_def, MvPolynomial.aeval_C, hB.apply_algebraMap_right]
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X _ y ih =>
      rw [grassmannianChartBracket_def, MvPolynomial.polyBiderivation_mul_right,
        ← grassmannianChartBracket_def, map_add, map_mul, map_mul, map_mul,
        hB.leibniz_right, ih, hgen x y]
  rw [LinearMap.isPoissonAlgHom_iff]; intro f g
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [grassmannianChartBracket_def, MvPolynomial.polyBiderivation_C_left, map_zero,
      chartToSLCoord_def, MvPolynomial.aeval_C, hB.apply_algebraMap_left]
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | mul_X _ x ih =>
    rw [grassmannianChartBracket_def, MvPolynomial.polyBiderivation_mul_left,
      ← grassmannianChartBracket_def, map_add, map_mul, map_mul, map_mul,
      hB.leibniz_left, ih, hX x g]
    ring

/-- For every `c : K`, `S : CartanSkewMatrix K n`, and $k$-element Plücker subset `I`, the chart
biderivation `grassmannianChartBracket c S I` is a Poisson bracket on `OpenCellPoly K k n`. -/
theorem isPoissonBracket_grassmannianChartBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I : Fin k ↪o Fin n) :
    (grassmannianChartBracket c S I).IsPoissonBracket := by
  have hB := isPoissonBracket_slChartBracket c S hkn I
  have hφ := (LinearMap.isPoissonAlgHom_iff _ _ _).mp (isPoissonAlgHom_chartToSLCoord c S hkn I)
  have hinj := chartToSLCoord_injective K hkn I
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ hinj ?_, fun f g h ↦ hinj ?_, fun f g h ↦ hinj ?_⟩
  · rw [hφ, map_zero, hB.apply_self]
  · simp only [map_add, hφ, hB.jacobi, map_zero]
  · simp only [map_add, map_mul, hφ, hB.leibniz_right]

end ChartPoissonBracket

/-! ### 4. Overlap Gluing of Plücker Charts on $U_I \cap U_J$ -/

section ChartOverlapGluing

/-- Coordinate ring $\mathcal{O}(U_I \cap U_J) = \mathcal{O}(\mathrm{SL}_n)
[(\Delta_I\Delta_J)^{-1}]$ of the overlap of two Plücker charts in $\mathrm{SL}_n$. -/
noncomputable abbrev SLOverlapCoord (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) : Type u :=
  Localization.Away (slTopRowsPlucker K hkn I * slTopRowsPlucker K hkn J)

/-- Localized Sklyanin Poisson bracket on `SLOverlapCoord K hkn I J`. -/
noncomputable def slOverlapBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    SLOverlapCoord K hkn I J →ₗ[K] SLOverlapCoord K hkn I J →ₗ[K] SLOverlapCoord K hkn I J :=
  (isPoissonBracket_slScaledSklyaninBracket c S).localization
    (Submonoid.powers (slTopRowsPlucker K hkn I * slTopRowsPlucker K hkn J))
    (SLOverlapCoord K hkn I J)

/-- `slOverlapBracket c S hkn I J` is a Poisson bracket on `SLOverlapCoord K hkn I J`. -/
theorem isPoissonBracket_slOverlapBracket {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    (slOverlapBracket c S hkn I J).IsPoissonBracket :=
  (isPoissonBracket_slScaledSklyaninBracket c S).isPoissonBracket_localization _ _

private lemma isUnit_slTopRowsPlucker_overlap_left (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    IsUnit (algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J) (slTopRowsPlucker K hkn I)) := by
  have hu : IsUnit (algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J)
      (slTopRowsPlucker K hkn I * slTopRowsPlucker K hkn J)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu; exact isUnit_of_mul_isUnit_left hu

private lemma isUnit_slTopRowsPlucker_overlap_right (K : Type u) [CommRing K] {k n : ℕ}
    (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    IsUnit (algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J) (slTopRowsPlucker K hkn J)) := by
  have hu : IsUnit (algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J)
      (slTopRowsPlucker K hkn I * slTopRowsPlucker K hkn J)) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu; exact isUnit_of_mul_isUnit_right hu

/-- Canonical restriction map $\mathcal{O}(U_I) \to \mathcal{O}(U_I \cap U_J)$. -/
noncomputable def slChartToOverlapLeft (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) : SLChartCoord K hkn I →ₐ[K] SLOverlapCoord K hkn I J :=
  IsLocalization.Away.liftAlgHom (slTopRowsPlucker K hkn I)
    (f := IsScalarTower.toAlgHom K (SLCoord K n) (SLOverlapCoord K hkn I J))
    (isUnit_slTopRowsPlucker_overlap_left K hkn I J)

/-- Canonical restriction map $\mathcal{O}(U_J) \to \mathcal{O}(U_I \cap U_J)$. -/
noncomputable def slChartToOverlapRight (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) : SLChartCoord K hkn J →ₐ[K] SLOverlapCoord K hkn I J :=
  IsLocalization.Away.liftAlgHom (slTopRowsPlucker K hkn J)
    (f := IsScalarTower.toAlgHom K (SLCoord K n) (SLOverlapCoord K hkn I J))
    (isUnit_slTopRowsPlucker_overlap_right K hkn I J)

private lemma slChartToOverlapLeft_algebraMap (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) (x : SLCoord K n) :
    slChartToOverlapLeft K hkn I J (algebraMap (SLCoord K n) (SLChartCoord K hkn I) x) =
      algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J) x := by
  change IsLocalization.Away.lift (slTopRowsPlucker K hkn I)
      (isUnit_slTopRowsPlucker_overlap_left K hkn I J)
      (algebraMap (SLCoord K n) (SLChartCoord K hkn I) x) = _
  exact IsLocalization.Away.lift_eq (slTopRowsPlucker K hkn I)
    (isUnit_slTopRowsPlucker_overlap_left K hkn I J) x

private lemma slChartToOverlapRight_algebraMap (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) (x : SLCoord K n) :
    slChartToOverlapRight K hkn I J (algebraMap (SLCoord K n) (SLChartCoord K hkn J) x) =
      algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J) x := by
  change IsLocalization.Away.lift (slTopRowsPlucker K hkn J)
      (isUnit_slTopRowsPlucker_overlap_right K hkn I J)
      (algebraMap (SLCoord K n) (SLChartCoord K hkn J) x) = _
  exact IsLocalization.Away.lift_eq (slTopRowsPlucker K hkn J)
    (isUnit_slTopRowsPlucker_overlap_right K hkn I J) x

/-- Left chart restriction `slChartToOverlapLeft` is a Poisson algebra morphism. -/
theorem isPoissonAlgHom_slChartToOverlapLeft {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    LinearMap.IsPoissonAlgHom (slChartBracket c S hkn I) (slOverlapBracket c S hkn I J)
      (slChartToOverlapLeft K hkn I J) := by
  have hB := isPoissonBracket_slScaledSklyaninBracket c S
  rw [slChartBracket_def, hB.isPoissonAlgHom_localization_iff_comp_toAlgHom _ _
    (isPoissonBracket_slOverlapBracket c S hkn I J)]
  have hcomp : (slChartToOverlapLeft K hkn I J).comp
      (IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn I)) =
      IsScalarTower.toAlgHom K (SLCoord K n) (SLOverlapCoord K hkn I J) :=
    AlgHom.ext fun x ↦ slChartToOverlapLeft_algebraMap K hkn I J x
  rw [hcomp]
  exact hB.isPoissonAlgHom_toAlgHom _ _

/-- Right chart restriction `slChartToOverlapRight` is a Poisson algebra morphism. -/
theorem isPoissonAlgHom_slChartToOverlapRight {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    LinearMap.IsPoissonAlgHom (slChartBracket c S hkn J) (slOverlapBracket c S hkn I J)
      (slChartToOverlapRight K hkn I J) := by
  have hB := isPoissonBracket_slScaledSklyaninBracket c S
  rw [slChartBracket_def, hB.isPoissonAlgHom_localization_iff_comp_toAlgHom _ _
    (isPoissonBracket_slOverlapBracket c S hkn I J)]
  have hcomp : (slChartToOverlapRight K hkn I J).comp
      (IsScalarTower.toAlgHom K (SLCoord K n) (SLChartCoord K hkn J)) =
      IsScalarTower.toAlgHom K (SLCoord K n) (SLOverlapCoord K hkn I J) :=
    AlgHom.ext fun x ↦ slChartToOverlapRight_algebraMap K hkn I J x
  rw [hcomp]
  exact hB.isPoissonAlgHom_toAlgHom _ _

/-- Pullback of the $I$-th Plücker chart coordinates into `SLOverlapCoord K hkn I J`. -/
noncomputable def overlapChartHomLeft (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) : OpenCellPoly K k n →ₐ[K] SLOverlapCoord K hkn I J :=
  (slChartToOverlapLeft K hkn I J).comp (chartToSLCoord K hkn I)

/-- Pullback of the $J$-th Plücker chart coordinates into `SLOverlapCoord K hkn I J`. -/
noncomputable def overlapChartHomRight (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) : OpenCellPoly K k n →ₐ[K] SLOverlapCoord K hkn I J :=
  (slChartToOverlapRight K hkn I J).comp (chartToSLCoord K hkn J)

/-- `overlapChartHomLeft` is a Poisson algebra morphism from `grassmannianChartBracket c S I` to
`slOverlapBracket c S hkn I J`. -/
theorem isPoissonAlgHom_overlapChartHomLeft {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    LinearMap.IsPoissonAlgHom (grassmannianChartBracket c S I) (slOverlapBracket c S hkn I J)
      (overlapChartHomLeft K hkn I J) :=
  (isPoissonAlgHom_slChartToOverlapLeft c S hkn I J).comp
    (isPoissonAlgHom_chartToSLCoord c S hkn I)

/-- `overlapChartHomRight` is a Poisson algebra morphism from `grassmannianChartBracket c S J` to
`slOverlapBracket c S hkn I J`. -/
theorem isPoissonAlgHom_overlapChartHomRight {K : Type u} [Field K] [CharZero K] {k n : ℕ}
    (c : K) (S : CartanSkewMatrix K n) (hkn : k ≤ n) (I J : Fin k ↪o Fin n) :
    LinearMap.IsPoissonAlgHom (grassmannianChartBracket c S J) (slOverlapBracket c S hkn I J)
      (overlapChartHomRight K hkn I J) :=
  (isPoissonAlgHom_slChartToOverlapRight c S hkn I J).comp
    (isPoissonAlgHom_chartToSLCoord c S hkn J)

/-- Algebraic transition gluing on $U_I \cap U_J$: normalizing the pushed-forward $I$-chart
representative $W_I$ along $J$ yields the pushed-forward $J$-chart representative $W_J$. -/
theorem pluckerNormalize_overlapChart_eq (K : Type u) [CommRing K] {k n : ℕ} (hkn : k ≤ n)
    (I J : Fin k ↪o Fin n) :
    ((slChartNormMatrix K hkn I).map (slChartToOverlapLeft K hkn I J).toRingHom).pluckerNormalize
        J =
      (slChartNormMatrix K hkn J).map (slChartToOverlapRight K hkn I J).toRingHom := by
  let φL := (slChartToOverlapLeft K hkn I J).toRingHom
  let φR := (slChartToOverlapRight K hkn I J).toRingHom
  let Xov := (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLOverlapCoord K hkn I J))
  have hXI : Xov.InPluckerChart I := by
    rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← slTopRowsPlucker_def]
    exact isUnit_slTopRowsPlucker_overlap_left K hkn I J
  have hmapI : (slChartNormMatrix K hkn I).map φL = Xov.pluckerNormalize I := by
    let Xloc := (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn I))
    have hAW :=
      Matrix.pluckerSubmatrix_mul_pluckerNormalize (inPluckerChart_slTopRowsGeneric_map K hkn I)
    have hXloc : Xloc.map φL = Xov := by
      refine Matrix.ext fun r c ↦ ?_
      change slChartToOverlapLeft K hkn I J
          (algebraMap (SLCoord K n) (SLChartCoord K hkn I) _) = _
      rw [slChartToOverlapLeft_algebraMap]; rfl
    have hm : Xov.pluckerSubmatrix I * (slChartNormMatrix K hkn I).map φL = Xov := by
      ext r c
      calc (Xov.pluckerSubmatrix I * (slChartNormMatrix K hkn I).map φL) r c
          = ∑ u : Fin k, φL ((Xloc.pluckerSubmatrix I) r u *
              slChartNormMatrix K hkn I u c) := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [map_mul, Matrix.map_apply, Matrix.pluckerSubmatrix_apply,
              ← congrFun (congrFun hXloc r) (I u)]; rfl
        _ = φL ((Xloc.pluckerSubmatrix I * slChartNormMatrix K hkn I) r c) := by
            rw [Matrix.mul_apply, map_sum]
        _ = Xov r c := by
            rw [← slChartNormMatrix_def] at hAW
            rw [hAW]
            exact congrFun (congrFun hXloc r) c
    have hmul := congrArg ((Xov.pluckerSubmatrix I)⁻¹ * ·) hm
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXI.isUnit_det, Matrix.one_mul] at hmul
    exact hmul
  have hmapJ : (slChartNormMatrix K hkn J).map φR = Xov.pluckerNormalize J := by
    have hXJ : Xov.InPluckerChart J := by
      rw [Matrix.inPluckerChart_iff, Matrix.pluckerMinor_map, ← slTopRowsPlucker_def]
      exact isUnit_slTopRowsPlucker_overlap_right K hkn I J
    let Xloc := (slTopRowsGeneric K hkn).map (algebraMap (SLCoord K n) (SLChartCoord K hkn J))
    have hAW :=
      Matrix.pluckerSubmatrix_mul_pluckerNormalize (inPluckerChart_slTopRowsGeneric_map K hkn J)
    have hXloc : Xloc.map φR = Xov := by
      refine Matrix.ext fun r c ↦ ?_
      change slChartToOverlapRight K hkn I J
          (algebraMap (SLCoord K n) (SLChartCoord K hkn J) _) = _
      rw [slChartToOverlapRight_algebraMap]; rfl
    have hm : Xov.pluckerSubmatrix J * (slChartNormMatrix K hkn J).map φR = Xov := by
      ext r c
      calc (Xov.pluckerSubmatrix J * (slChartNormMatrix K hkn J).map φR) r c
          = ∑ u : Fin k, φR ((Xloc.pluckerSubmatrix J) r u *
              slChartNormMatrix K hkn J u c) := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [map_mul, Matrix.map_apply, Matrix.pluckerSubmatrix_apply,
              ← congrFun (congrFun hXloc r) (J u)]; rfl
        _ = φR ((Xloc.pluckerSubmatrix J * slChartNormMatrix K hkn J) r c) := by
            rw [Matrix.mul_apply, map_sum]
        _ = Xov r c := by
            rw [← slChartNormMatrix_def] at hAW
            rw [hAW]
            exact congrFun (congrFun hXloc r) c
    have hmul := congrArg ((Xov.pluckerSubmatrix J)⁻¹ * ·) hm
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXJ.isUnit_det, Matrix.one_mul] at hmul
    exact hmul
  have hinv_unit : IsUnit ((Xov.pluckerSubmatrix I)⁻¹).det :=
    IsUnit.of_mul_eq_one _ (by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hXI.isUnit_det, Matrix.det_one])
  rw [hmapI, hmapJ, Matrix.pluckerNormalize_def I Xov,
    Matrix.pluckerNormalize_mul _ hinv_unit J Xov]

end ChartOverlapGluing

end Papers.arxiv_0909_0361
