module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yong Wu, Er-Min Wang, Yu Zheng, "First
   eigenvalue of the $p$-Laplace operator along the Ricci flow", arXiv:0912.4775,
   https://arxiv.org/abs/0912.4775, DOI: https://doi.org/10.1007/s10455-010-9199-z. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.GeometricFlowsMinMax.GeneralMetricFlows
public import PaperLib.Geometry.RiemannianMetric.DistanceVolume
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_0912_4775.Continuity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Topology.VectorBundle.Section

/-!
# Normalized `p`-Laplace Test Families and Parametric Flow Integral Calculus

Canonical normalized `C¹` variational test families and parametric metric-flow differentiation
infrastructure for `main.tex` (`arXiv:0912.4775`), proved under
standard Lean axioms.

## Source correspondence

* `main.tex` (ll. 691–724, 886–906, 1781–1784; `\label{geneig}`): `generalSmoothEigenvalueFun`,
  `IsNormalizedPLaplaceTestFamily`, `unnormalizedTestFamily`, `canonicalEigenfunctionFamily`,
  `canonicalEigenfunctionDeriv`, `canonicalEigenfunctionFamily_at_anchor`,
  `canonicalEigenfunctionFamily_isNormalizedPLaplaceTestFamily`,
  `exists_canonical_isNormalizedPLaplaceTestFamily`.
-/

public section
noncomputable section
namespace Papers.arxiv_0912_4775

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator

section FlowSmBilHelper
private abbrev SmBil {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (B : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (s : Set ℝ) : Prop :=
  ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (B q.1 q.2))
    (s ×ˢ Set.univ)
end FlowSmBilHelper

section FlowTestFamilyEngine
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "RMet" => ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)
local notation "mkBil" => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
local notation "mkCot" => TotalSpace.mk' (E →L[ℝ] ℝ)
  (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
local notation "mkTan" => TotalSpace.mk' E
local notation "cFrame" => Riemannian.Tensor.chartLocalFrame (I := I)
local notation "dV" => metricRiemannianVolume I M
local notation "BilBund" => I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)
local notation "mBilin" => Manifold.metricBilinTrace
local notation "IsFlow" => Manifold.IsSmoothMetricFlowOn
local notation "IsEig" => IsFirstPLaplaceEigenfunction

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private abbrev rBundle (gm : RMet) : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
  ⟨gm.toContinuousRiemannianMetric.toRiemannianMetric⟩

/-! ### 1. General Smooth Eigenvalue Function and Normalized `C¹` Test Families -/

section TestFamilies
variable [MeasurableSpace M] [BorelSpace M]

/-- Time-dependent `p`-Dirichlet energy `\lambda_{1,p}(f, t) = \int_M |\nabla_{g(t)} f(t)|^p dV`.
-/
def generalSmoothEigenvalueFun [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : ℝ → M → ℝ) (t : ℝ) : ℝ := pLaplaceDirichletEnergy (g t) p (f t)

/-- Unfolding lemma for `generalSmoothEigenvalueFun`. -/
theorem generalSmoothEigenvalueFun_def [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (f : ℝ → M → ℝ) (t : ℝ) :
    generalSmoothEigenvalueFun g p f t = pLaplaceDirichletEnergy (g t) p (f t) := by
  rw [generalSmoothEigenvalueFun]

/-- Variational lower bound `\lambda_{1,p}(g(t)) \le \lambda_{1,p}(f, t)` for any `C¹` slice. -/
theorem generalSmoothEigenvalueFun_ge_firstPLaplaceEigenvalue [CompactSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} (hp : 1 < p) {f : ℝ → M → ℝ} {t : ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 (f t))
    (hnorm : (∫ x, |f t x| ^ p ∂metricRiemannianVolume I M (g t)) = 1)
    (hmean : (∫ x, signedPower p (f t x) ∂metricRiemannianVolume I M (g t)) = 0) :
    firstPLaplaceEigenvalue (g t) p ≤ generalSmoothEigenvalueFun g p f t := by
  have hle := firstPLaplaceEigenvalue_le_pLaplaceRayleighQuotient (g t) hp hf (hnorm ▸ zero_lt_one)
    hmean
  rwa [pLaplaceRayleighQuotient_def, hnorm, div_one, ← pLaplaceDirichletEnergy_def,
    ← generalSmoothEigenvalueFun_def] at hle

/-- At an eigenfunction slice `f t₀`, `generalSmoothEigenvalueFun` equals `\lambda_{1,p}(g(t₀))`.
-/
theorem generalSmoothEigenvalueFun_eq_of_eigenfunction [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p : ℝ} {f : ℝ → M → ℝ} {t₀ : ℝ} (heig : IsFirstPLaplaceEigenfunction (g t₀) p (f t₀)) :
    generalSmoothEigenvalueFun g p f t₀ = firstPLaplaceEigenvalue (g t₀) p :=
  (generalSmoothEigenvalueFun_def g p f t₀).trans heig.pLaplaceDirichletEnergy_eq

/-- Regularity and normalization bundle for a `C¹`-spatial, `C¹`-temporal test-function family
`(f, f_t)` adapted to `g` on `s ⊆ ℝ`, with interior time derivatives on `interior s`. -/
structure IsNormalizedPLaplaceTestFamily [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p : ℝ) (s : Set ℝ) (f f_t : ℝ → M → ℝ) : Prop where
  /-- Each spatial slice `f t` (`t ∈ s`) is `C¹` on `M`. -/
  spatial_c1 : ∀ t ∈ s, ContMDiff I 𝓘(ℝ) 1 (f t)
  /-- Each velocity slice `f_t t` (`t ∈ s`) is `C¹` on `M`. -/
  spatial_c1_deriv : ∀ t ∈ s, ContMDiff I 𝓘(ℝ) 1 (f_t t)
  /-- Joint continuity of `(t, x) ↦ f t x` on `s ×ˢ univ`. -/
  continuousOn_val : ContinuousOn (uncurry f) (s ×ˢ Set.univ)
  /-- Joint continuity of `(t, x) ↦ f_t t x` on `s ×ˢ univ`. -/
  continuousOn_deriv : ContinuousOn (uncurry f_t) (s ×ˢ Set.univ)
  /-- Joint continuity of `(t, x) ↦ mvfderiv I (f t) x` over `s ×ˢ univ`. -/
  continuousOn_mvfderiv : ContinuousOn
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (f q.1) q.2)) (s ×ˢ Set.univ)
  /-- Joint continuity of `(t, x) ↦ mvfderiv I (f_t t) x` over `s ×ˢ univ`. -/
  continuousOn_mvfderiv_deriv : ContinuousOn
    (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2 (mvfderiv I (f_t q.1) q.2)) (s ×ˢ Set.univ)
  /-- Pointwise time derivative `\partial_t (f t x) = f_t t x` on `interior s`. -/
  time_deriv : ∀ t ∈ interior s, ∀ x : M, HasDerivAt (fun τ ↦ f τ x) (f_t t x) t
  /-- Pointwise time derivative of the spatial differential on `interior s`. -/
  mvfderiv_time_deriv : ∀ t ∈ interior s, ∀ (x : M) (v : TangentSpace I x),
    HasDerivAt (fun τ ↦ mvfderiv I (f τ) x v) (mvfderiv I (f_t t) x v) t
  /-- Unit `L^p(M, dV_{g(t)})` normalization on `s`. -/
  norm_lp_eq_one : ∀ t ∈ s, (∫ x, |f t x| ^ p ∂metricRiemannianVolume I M (g t)) = 1
  /-- Zero signed-power mean `\int_M |f(t)|^{p - 2} f(t) dV_{g(t)} = 0` on `s`. -/
  signedPower_mean_zero : ∀ t ∈ s,
    (∫ x, signedPower p (f t x) ∂metricRiemannianVolume I M (g t)) = 0

/-- Restricting a normalized `p`-Laplace test family to a subset `s' ⊆ s`. -/
theorem IsNormalizedPLaplaceTestFamily.mono [LindelofSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p : ℝ} {s s' : Set ℝ} {f f_t : ℝ → M → ℝ}
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) (hss' : s' ⊆ s) :
    IsNormalizedPLaplaceTestFamily g p s' f f_t :=
  ⟨fun t h ↦ hf.1 t (hss' h), fun t h ↦ hf.2 t (hss' h),
   hf.3.mono (prod_mono hss' Subset.rfl), hf.4.mono (prod_mono hss' Subset.rfl),
   hf.5.mono (prod_mono hss' Subset.rfl), hf.6.mono (prod_mono hss' Subset.rfl),
   fun t h ↦ hf.7 t (interior_mono hss' h), fun t h ↦ hf.8 t (interior_mono hss' h),
   fun t h ↦ hf.9 t (hss' h), fun t h ↦ hf.10 t (hss' h)⟩

/-- Restricting a normalized `p`-Laplace test family from `s` to `interior s`. -/
theorem IsNormalizedPLaplaceTestFamily.toInterior [LindelofSpace M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {p : ℝ} {s : Set ℝ} {f f_t : ℝ → M → ℝ}
    (hf : IsNormalizedPLaplaceTestFamily g p s f f_t) :
    IsNormalizedPLaplaceTestFamily g p (interior s) f f_t := hf.mono interior_subset

end TestFamilies

/-! ### 2. Smoothness, Volume-Ratio Variation, and Parametric Integral Calculus -/

section ParametricMetricHelpers

/-- Gram matrix of `g` at `x` with respect to the chart local frame around `α`. -/
def flowChartGram (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α x : M) : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun i j ↦ g.inner x (cFrame α i x) (cFrame α j x)

/-- Entrywise evaluation lemma for `flowChartGram`. -/
@[simp]
theorem flowChartGram_apply (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α x : M) (i j : Fin (finrank ℝ E)) :
    flowChartGram (I := I) g α x i j = g.inner x (cFrame α i x) (cFrame α j x) := by
  rw [flowChartGram, Matrix.of_apply]

/-- Unfolding lemma for `flowChartGram`. -/
theorem flowChartGram_def (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α x : M) :
    flowChartGram (I := I) g α x =
      Matrix.of fun i j ↦ g.inner x (cFrame α i x) (cFrame α j x) := by
  rw [flowChartGram]

/-- Positivity of `det (flowChartGram g α x)` on `(chartAt H α).source`. -/
theorem flowChartGram_det_pos (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    0 < (flowChartGram (I := I) g α x).det := by
  let _ := rBundle g
  rw [show flowChartGram (I := I) g α x = Riemannian.Tensor.chartGramMatrix (I := I) α x from by
    ext i j; simp [flowChartGram_apply, Riemannian.Tensor.chartGramMatrix_apply]; rfl]
  exact Riemannian.Tensor.chartGramMatrix_det_pos α
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)

private lemma volumeRatio_eq_sqrt_flowChartGram_div (g₁ g₂ : RMet) (α : M) {y : M}
    (hy : y ∈ (chartAt H α).source) : g₁.volumeRatio g₂ y = Real.sqrt
      (flowChartGram (I := I) g₂ α y).det / Real.sqrt (flowChartGram (I := I) g₁ α y).det := by
  rw [g₁.volumeRatio_eq_chartVolumeDensity_div g₂ α hy]; congr 1 <;>
  · rw [TauCeti.chartVolumeDensity_def]; congr 2; ext i j
    rw [Riemannian.Tensor.chartGramMatrix_apply, WithMetric.inner_def,
      WithMetric.mfderiv_ofWithMetric_chartLocalFrame,
      WithMetric.mfderiv_ofWithMetric_chartLocalFrame]; rfl

/-- Smoothness of chart-frame entries of a jointly `C^∞` `(0, 2)`-tensor family `B`. -/
theorem contMDiffOn_bilin_chartEntry
    (B : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) {s : Set ℝ}
    (hB : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (B q.1 q.2))
      (s ×ˢ Set.univ))
    (α : M) (i j : Fin (finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ B q.1 q.2 (cFrame α i q.2) (cFrame α j q.2))
      (s ×ˢ (chartAt H α).source) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hfr (k) : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ mkTan q.2 (cFrame α k q.2)) (s ×ˢ (chartAt H α).source) :=
    (Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := ∞) α k).comp contMDiffOn_snd
      fun q hq ↦ by simpa only [mem_preimage, TangentBundle.trivializationAt_baseSet] using hq.2
  exact fun q hq ↦ (contMDiffWithinAt_totalSpace_iff.mp (((hB.mono (prod_mono Subset.rfl
    (subset_univ _))).clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
    (hfr i) (hfr j)) q hq)).2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffOn_det_of_entries {n : ℕ} {W : Set (ℝ × M)}
    {G : ℝ × M → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ G q i j) W) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ (G q).det) W := by
  classical
  rw [show (fun q ↦ (G q).det) = fun q ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, G q (σ i) i from
    funext fun q ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact contMDiffOn_finsetSum fun σ _ ↦ contMDiffOn_const.mul (contMDiffOn_finsetProd fun i _ ↦
    hG (σ i) i)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Smoothness of inverse-matrix entries for a smooth invertible matrix family `G` on `W`. -/
theorem contMDiffOn_inv_entry_of_entries {n : ℕ} {W : Set (ℝ × M)}
    {G : ℝ × M → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ G q i j) W)
    (hdet : ∀ q ∈ W, (G q).det ≠ 0) (i j : Fin n) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ (G q)⁻¹ i j) W := by
  classical
  have hadj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q ↦ (G q).adjugate i j) W := by
    rw [show (fun q ↦ (G q).adjugate i j) = fun q ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ l, Matrix.updateRow (G q) j (Pi.single i 1) (σ l) l
      from funext fun q ↦ by simp [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def]]
    exact contMDiffOn_finsetSum fun σ _ ↦ contMDiffOn_const.mul (contMDiffOn_finsetProd fun l _ ↦
      by by_cases h : σ l = j <;> simp only [Matrix.updateRow_apply, h, ↓reduceIte]
         exacts [contMDiffOn_const, hG _ _])
  exact (hadj.div₀ (contMDiffOn_det_of_entries hG) hdet).congr fun q _ ↦ by
    rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv, div_eq_inv_mul]

private lemma trace_inv_flowChartGram_mul_eq_metricBilinTrace (g : RMet) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (h : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (hsymm : ∀ v w, h x v w = h x w v) : Matrix.trace ((flowChartGram (I := I) g α x)⁻¹ *
      Matrix.of fun i j ↦ h x (cFrame α i x) (cFrame α j x)) = mBilin g h x := by
  let bx := (trivializationAt E (TangentSpace I) α).basisAt (Module.finBasis ℝ E)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)
  have hbx (i) : bx i = cFrame α i x :=
    (Riemannian.Tensor.chartLocalFrame_apply_of_mem_chart_source α hx i).symm
  let MA := LinearMap.toMatrix bx bx (((g.toNondegenerateMetric x).inverse.comp (h x)).toLinearMap)
  have hGM : flowChartGram (I := I) g α x * MA =
      Matrix.of fun i j ↦ h x (cFrame α i x) (cFrame α j x) := by
    ext i j; rw [Matrix.mul_apply, Matrix.of_apply, ← hbx i, ← hbx j]
    have hinv := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (bx i))
      ((g.toNondegenerateMetric.isInvertible x).self_apply_inverse (h x (bx j)))
    rw [g.toNondegenerateMetric.apply_comm, g.toNondegenerateMetric_apply] at hinv
    have hr : (g.toNondegenerateMetric x).inverse (h x (bx j)) = ∑ k, MA k j • bx k := by
      conv_lhs => rw [← bx.sum_repr ((g.toNondegenerateMetric x).inverse (h x (bx j)))]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [MA, LinearMap.toMatrix_apply]
    rw [hsymm (bx i) (bx j), ← hinv, hr, map_sum]; simp_rw [map_smul, smul_eq_mul, hbx]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [flowChartGram_apply, mul_comm]
  rw [Manifold.metricBilinTrace_def, LinearMap.trace_eq_matrix_trace ℝ bx]
  exact congrArg Matrix.trace (by rw [← hGM, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (flowChartGram_det_pos g α hx).ne'.isUnit, Matrix.one_mul])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma contMDiffWithinAt_chartSource_to_univ {f : ℝ × M → ℝ} {s : Set ℝ}
    (hW : ∀ a : M, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (s ×ˢ (chartAt H a).source)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (s ×ˢ univ) := fun ⟨t₀, α₀⟩ hq ↦
  (hW α₀ (t₀, α₀) ⟨hq.1, mem_chart_source H α₀⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (inter_mem_nhdsWithin _ ((isOpen_univ.prod (chartAt H α₀).open_source).mem_nhds
      ⟨mem_univ t₀, mem_chart_source H α₀⟩)) fun _ hp ↦ ⟨hp.1.1, hp.2.2⟩)

private lemma contMDiffOn_volumeRatio_family (g₀ : RMet) {g : ℝ → RMet} {s : Set ℝ}
    (hg : SmBil I (fun r y ↦ (g r).inner y) s) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ g₀.volumeRatio (g q.1) q.2) (s ×ˢ univ) := by
  refine contMDiffWithinAt_chartSource_to_univ fun α ↦ ?_
  have hsq (gm : ℝ → RMet) (hgm : SmBil I (fun r y ↦ (gm r).inner y) s) :
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M ↦ Real.sqrt
        (flowChartGram (I := I) (gm q.1) α q.2).det) (s ×ˢ (chartAt H α).source) := fun p hp ↦
    ((Real.contDiffAt_sqrt (flowChartGram_det_pos (gm p.1) α hp.2).ne').contMDiffAt
      ).comp_contMDiffWithinAt p ((contMDiffOn_det_of_entries fun i j ↦
        contMDiffOn_bilin_chartEntry (fun r y ↦ (gm r).inner y) hgm α i j) p hp)
  have hg₀ : SmBil I (fun _ y ↦ g₀.inner y) s := g₀.contMDiff.comp_contMDiffOn
    (contMDiffOn_snd (s := s ×ˢ Set.univ) : ContMDiffOn (𝓘(ℝ).prod I) I ∞ Prod.snd _)
  exact ((hsq g hg).div₀ (hsq (fun _ ↦ g₀) hg₀)
    fun p hp ↦ (Real.sqrt_pos.mpr (flowChartGram_det_pos g₀ α hp.2)).ne').congr fun p hp ↦
    volumeRatio_eq_sqrt_flowChartGram_div g₀ (g p.1) α hp.2

/-- Joint `C^∞` smoothness of `(t, x) ↦ metricBilinTrace (g t) (h t) x` along
`IsSmoothMetricFlowOn g h s`. -/
theorem contMDiffOn_metricBilinTrace_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {s : Set ℝ}
    (hg : Manifold.IsSmoothMetricFlowOn g h s) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ Manifold.metricBilinTrace (g q.1) (h q.1) q.2) (s ×ˢ Set.univ) := by
  refine contMDiffWithinAt_chartSource_to_univ fun α ↦ ?_
  have hinv := fun i j ↦ contMDiffOn_inv_entry_of_entries
    (contMDiffOn_bilin_chartEntry (fun r y ↦ (g r).inner y) hg.smooth_g α)
    (fun p hp ↦ (flowChartGram_det_pos (g p.1) α hp.2).ne') i j
  refine ContMDiffOn.congr (f := fun q : ℝ × M ↦ ∑ i, ∑ l, (flowChartGram (I := I) (g q.1) α
      q.2)⁻¹ i l * h q.1 q.2 (cFrame α l q.2) (cFrame α i q.2)) (contMDiffOn_finsetSum fun i _ ↦
      contMDiffOn_finsetSum fun l _ ↦ (hinv i l).mul (contMDiffOn_bilin_chartEntry h hg.smooth_h
      α l i)) fun p hp ↦ ?_
  simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using
    (trace_inv_flowChartGram_mul_eq_metricBilinTrace (g p.1) α hp.2 (h p.1)
      (hg.symm_h p.1 hp.1 p.2)).symm

private lemma hasDerivAt_volumeRatio_flow (g₀ : RMet) {g : ℝ → RMet}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {s : Set ℝ}
    (hg : IsFlow g h s) {t : ℝ} (ht : t ∈ s) (x : M) : HasDerivAt
      (fun τ ↦ g₀.volumeRatio (g τ) x) (-g₀.volumeRatio (g t) x * mBilin (g t) (h t) x) t := by
  have hx := mem_chart_source H x; let Gt := flowChartGram (I := I) (g t) x x
  let Hm := Matrix.of fun i j ↦ h t x (cFrame x i x) (cFrame x j x)
  have hdec (A : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) :
      A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℝ) := by
    ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  have hG : HasDerivAt (fun r ↦ flowChartGram (I := I) (g r) x x) ((-2 : ℝ) • Hm) t :=
    ((HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (hg.flow t ht x _ _).smul_const
      (Matrix.single i j (1 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ hdec _)
      ).congr_deriv (by rw [hdec ((-2 : ℝ) • Hm)]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by simp [Hm])
  have hdp := flowChartGram_det_pos (g t) x hx
  refine (((Real.hasDerivAt_sqrt hdp.ne').comp t ((Matrix.hasFDerivAt_det
    hdp.ne'.isUnit).comp_hasDerivAt t hG)).div_const (Real.sqrt
    (flowChartGram (I := I) g₀ x x).det)).congr_of_eventuallyEq (Eventually.of_forall fun r ↦
    volumeRatio_eq_sqrt_flowChartGram_div g₀ (g r) x hx) |>.congr_deriv ?_
  have htr : Matrix.trace (Gt⁻¹ * ((-2 : ℝ) • Hm)) = -2 * mBilin (g t) (h t) x := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      trace_inv_flowChartGram_mul_eq_metricBilinTrace (g t) x hx (h t) (hg.symm_h t ht x)]
  change 1 / (2 * Real.sqrt Gt.det) * (Gt.det • Matrix.trace (Gt⁻¹ * ((-2 : ℝ) • Hm))) /
    Real.sqrt (flowChartGram (I := I) g₀ x x).det = _
  rw [smul_eq_mul, htr, volumeRatio_eq_sqrt_flowChartGram_div g₀ (g t) x hx, ← Real.sq_sqrt hdp.le]
  rw [Real.sqrt_sq (Real.sqrt_nonneg _)]; field_simp [(Real.sqrt_pos.mpr hdp).ne',
    (Real.sqrt_pos.mpr (flowChartGram_det_pos g₀ x hx)).ne']

omit [FiniteDimensional ℝ E] in
private lemma contMDiffOn_totalSpaceMk_mvfderiv_uncurry {s : Set ℝ} {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (s ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (Φ q.1) q.2)) (s ×ˢ univ) := fun q hq ↦ by
  have hΦ' : ContMDiffWithinAt ((𝓘(ℝ).prod I).prod I) 𝓘(ℝ) ∞
      (uncurry fun (p : ℝ × M) (y : M) ↦ Φ p.1 y) ((s ×ˢ univ) ×ˢ univ) (q, q.2) :=
    (hΦ q hq).comp (q, q.2) (((contMDiffAt_fst (I := 𝓘(ℝ)) (J := I)).comp (q, q.2)
      (contMDiffAt_fst (I := 𝓘(ℝ).prod I) (J := I))).prodMk (contMDiffAt_snd
      (I := 𝓘(ℝ).prod I) (J := I))).contMDiffWithinAt fun (p : (ℝ × M) × M)
      (hp : p ∈ (s ×ˢ univ) ×ˢ univ) ↦ ⟨hp.1.1, hp.2⟩
  have hd := ContMDiffWithinAt.mfderivWithin (f := fun (p : ℝ × M) (y : M) ↦ Φ p.1 y)
    (g := Prod.snd) (m := ∞) (n := ∞) hΦ' contMDiffWithinAt_snd hq (mapsTo_univ _ _)
    (by simp) uniqueMDiffOn_univ
  rw [contMDiffWithinAt_hom_bundle]; refine ⟨contMDiffWithinAt_snd, hd.congr (fun _ _ ↦ ?_) ?_⟩ <;>
  · simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
      inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space,
      mfderivWithin_univ]
    rfl

omit [FiniteDimensional ℝ E] in
private lemma continuousOn_cotangent_snd_comb {s : Set ℝ} {c₁ c₂ : ℝ × M → ℝ}
    (hc₁ : ContinuousOn c₁ (s ×ˢ univ)) (hc₂ : ContinuousOn c₂ (s ×ˢ univ))
    {α₁ α₂ : Π q : ℝ × M, TangentSpace I q.2 →L[ℝ] ℝ}
    (h₁ : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (α₁ q)) (s ×ˢ univ))
    (h₂ : ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (α₂ q)) (s ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × M ↦ mkCot q.2 (c₁ q • α₁ q + c₂ q • α₂ q)) (s ×ˢ univ) := by
  intro q₀ hq₀; have h₁' := h₁ q₀ hq₀; have h₂' := h₂ q₀ hq₀
  rw [FiberBundle.continuousWithinAt_totalSpace] at h₁' h₂' ⊢
  obtain ⟨hsnd, hc₁'⟩ := h₁'; obtain ⟨_, hc₂'⟩ := h₂'
  let e := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q₀.2
  have hmem := hsnd.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ q₀.2))
  have hlin {q : ℝ × M} (hq : q.2 ∈ e.baseSet) : (e ⟨q.2, c₁ q • α₁ q + c₂ q • α₂ q⟩).2 =
      c₁ q • (e ⟨q.2, α₁ q⟩).2 + c₂ q • (e ⟨q.2, α₂ q⟩).2 := by
    rw [(e.linear ℝ hq).map_add, (e.linear ℝ hq).map_smul, (e.linear ℝ hq).map_smul]
  exact ⟨hsnd, (((hc₁ q₀ hq₀).smul hc₁').add ((hc₂ q₀ hq₀).smul hc₂')).congr_of_eventuallyEq
    (hmem.mono fun _ ↦ hlin) (hlin (mem_baseSet_trivializationAt _ _ q₀.2))⟩

section CompactParametricIntegral
variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
private lemma integrable_vol (gm : RMet) (φ : M → ℝ) (hφ : Continuous φ) : Integrable φ (dV gm) :=
  by have _ := isFiniteMeasure_metricRiemannianVolume gm
     exact hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
private lemma continuous_slice {s : Set ℝ} {F : ℝ × M → ℝ} (hF : ContinuousOn F (s ×ˢ univ))
    {t : ℝ} (ht : t ∈ s) : Continuous (fun x ↦ F (t, x)) :=
  hF.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩
private lemma integral_metricVol_eq_volumeRatio_mul (g₁ g₂ : RMet) (φ : M → ℝ) :
    (∫ x, φ x ∂dV g₂) = ∫ x, g₁.volumeRatio g₂ x * φ x ∂dV g₁ := by
  have heq (gm : RMet) : dV gm = gm.volume := by
    let _ := rBundle gm
    let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y) :=
      Bundle.instIsContinuousRiemannianBundle gm.toContinuousRiemannianMetric
    exact (metricRiemannianVolume_eq_riemannianVolume gm fun _ _ _ ↦ rfl).trans
      gm.volume_eq_riemannianVolume.symm
  rw [heq g₂, heq g₁, g₁.integral_volume_eq_integral_volumeRatio_smul g₂]; simp only [smul_eq_mul]
private lemma continuousOn_integral_fixed_metricVol (gm : RMet) {s : Set ℝ} {Ψ : ℝ → M → ℝ}
    (hΨ : ContinuousOn (uncurry Ψ) (s ×ˢ univ)) : ContinuousOn (fun t ↦ ∫ x, Ψ t x ∂dV gm) s := by
  have _ := isFiniteMeasure_metricRiemannianVolume gm
  exact continuousOn_integral_of_compact_support (k := univ) isCompact_univ hΨ
    fun _ _ _ hx ↦ absurd (mem_univ _) hx

/-- Continuity on `s` of `t ↦ ∫ x, Φ (t, x) ∂metricRiemannianVolume I M (g t)` for a smooth
metric family `g` and continuous integrand `Φ` on `s ×ˢ univ`. -/
theorem continuousOn_integral_metricFamily
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)} {s : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 ((g q.1).inner q.2))
      (s ×ˢ Set.univ))
    {Φ : ℝ × M → ℝ} (hΦ : ContinuousOn Φ (s ×ˢ Set.univ)) :
    ContinuousOn (fun t ↦ ∫ x, Φ (t, x) ∂metricRiemannianVolume I M (g t)) s :=
  fun t₀ ht₀ ↦ by
  rw [show (fun t ↦ ∫ x, Φ (t, x) ∂dV (g t)) = fun t ↦ ∫ x, (g t₀).volumeRatio (g t) x * Φ (t, x)
      ∂dV (g t₀) from funext fun t ↦ integral_metricVol_eq_volumeRatio_mul (g t₀) (g t) fun x ↦
      Φ (t, x)]
  exact continuousOn_integral_fixed_metricVol (g t₀) (Ψ := fun t x ↦ (g t₀).volumeRatio (g t) x *
    Φ (t, x)) ((contMDiffOn_volumeRatio_family (g t₀) hg).continuousOn.mul hΦ) t₀ ht₀

private lemma hasDerivAt_integral_fixed_metricVol (gm : RMet) {U : Set ℝ} (hU : IsOpen U)
    {Ψ Ψ' : ℝ → M → ℝ} (hΨ : ContinuousOn (uncurry Ψ) (U ×ˢ univ))
    (hΨ' : ContinuousOn (uncurry Ψ') (U ×ˢ univ))
    (hd : ∀ r ∈ U, ∀ x : M, HasDerivAt (fun τ ↦ Ψ τ x) (Ψ' r x) r) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun τ ↦ ∫ x, Ψ τ x ∂dV gm) (∫ x, Ψ' t x ∂dV gm) t := by
  have _ := isFiniteMeasure_metricRiemannianVolume gm
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hIcc : Icc (t - ε / 2) (t + ε / 2) ⊆ U := fun r hr ↦ hball
    (by rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hbl : ball t (ε / 2) ⊆ Icc (t - ε / 2) (t + ε / 2) := fun r hr ↦
    by rw [mem_ball, Real.dist_eq, abs_lt] at hr; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))
    ).exists_bound_of_continuousOn (hΨ'.mono (prod_mono hIcc Subset.rfl))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos hε))
    (by filter_upwards [ball_mem_nhds t (half_pos hε)] with r hr
        exact (continuous_slice hΨ (hIcc (hbl hr))).aestronglyMeasurable)
    (integrable_vol gm (Ψ t) (continuous_slice hΨ ht)) (continuous_slice hΨ'
    ht).aestronglyMeasurable (Eventually.of_forall fun x r hr ↦ hB (r, x) ⟨hbl hr, mem_univ x⟩)
    (integrable_const B) (Eventually.of_forall fun x r hr ↦ hd r (hIcc (hbl hr)) x)).2

/-- Differentiation under the integral sign along `IsSmoothMetricFlowOn g h s` (`\partial_t g =
-2 h`) at interior points `t ∈ interior s`. -/
theorem hasDerivAt_integral_metricFlow
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {s : Set ℝ}
    (hg : Manifold.IsSmoothMetricFlowOn g h s) {Φ Φ' : ℝ → M → ℝ}
    (hΦ : ContinuousOn (uncurry Φ) (interior s ×ˢ Set.univ))
    (hΦ' : ContinuousOn (uncurry Φ') (interior s ×ˢ Set.univ))
    (hd : ∀ r ∈ interior s, ∀ x : M, HasDerivAt (fun τ ↦ Φ τ x) (Φ' r x) r)
    {t : ℝ} (ht : t ∈ interior s) :
    HasDerivAt (fun τ ↦ ∫ x, Φ τ x ∂metricRiemannianVolume I M (g τ))
      (∫ x, (Φ' t x - Φ t x * Manifold.metricBilinTrace (g t) (h t) x)
        ∂metricRiemannianVolume I M (g t)) t := by
  have hgU := hg.mono interior_subset
  have hvr := (contMDiffOn_volumeRatio_family (g t) hgU.smooth_g).continuousOn
  have hdI := hasDerivAt_integral_fixed_metricVol (g t) isOpen_interior
    (Ψ := fun r x ↦ (g t).volumeRatio (g r) x * Φ r x)
    (Ψ' := fun r x ↦ (g t).volumeRatio (g r) x * (Φ' r x - Φ r x * mBilin (g r) (h r) x))
    (hvr.mul hΦ)
    (hvr.mul (hΦ'.sub (hΦ.mul (contMDiffOn_metricBilinTrace_family hgU).continuousOn)))
    (fun r hr x ↦ ((hasDerivAt_volumeRatio_flow (g t) hgU hr x).mul (hd r hr x)).congr_deriv
      (by ring)) ht
  rw [show (fun τ ↦ ∫ x, Φ τ x ∂dV (g τ)) = fun τ ↦ ∫ x, (g t).volumeRatio (g τ) x * Φ τ x
      ∂dV (g t) from funext fun τ ↦ integral_metricVol_eq_volumeRatio_mul (g t) (g τ) (Φ τ)]
  exact hdI.congr_deriv (integral_congr_ae (Eventually.of_forall fun x ↦
    by dsimp only; rw [(g t).volumeRatio_self x, one_mul]))

end CompactParametricIntegral
end ParametricMetricHelpers

/-! ### 3. Canonical Volume-Ratio Test-Function Construction -/

section CanonicalEigenfunctionFamily
private lemma signedPower_mul_pos_right {p : ℝ} (hp : 1 < p) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    signedPower p (a * b) = b ^ (p - 1) * signedPower p a := by
  rcases le_or_gt 0 a with ha | ha
  · rw [signedPower_of_nonneg hp (mul_nonneg ha hb.le), signedPower_of_nonneg hp ha,
      Real.mul_rpow ha hb.le, mul_comm]
  · rw [signedPower_of_neg p (mul_neg_of_neg_of_pos ha hb), signedPower_of_neg p ha,
      show -(a * b) = (-a) * b by ring, Real.mul_rpow (neg_pos.mpr ha).le hb.le]; ring

private def volWeight (g : ℝ → RMet) (p t₀ t : ℝ) (x : M) : ℝ :=
  ((g t₀).volumeRatio (g t) x) ^ (-(1 / (p - 1)))
private def volWeightDeriv (g : ℝ → RMet) (h : ℝ → Π x : M, TangentSpace I x →L[ℝ]
    TangentSpace I x →L[ℝ] ℝ) (p t₀ t : ℝ) (x : M) : ℝ :=
  (1 / (p - 1)) * volWeight g p t₀ t x * mBilin (g t) (h t) x
private lemma contMDiffOn_volWeight {g : ℝ → RMet} {s : Set ℝ}
    (hg : SmBil I (fun r y ↦ (g r).inner y) s) (p t₀ : ℝ) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry (volWeight g p t₀)) (s ×ˢ univ) := fun q hq ↦
  ((Real.contDiffAt_rpow_const_of_ne ((g t₀).volumeRatio_pos (g q.1) q.2).ne').contMDiffAt
    ).comp_contMDiffWithinAt q (contMDiffOn_volumeRatio_family (g t₀) hg q hq)
private lemma hasDerivAt_volWeight {g : ℝ → RMet}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {s : Set ℝ}
    (hg : IsFlow g h s) {p : ℝ} (t₀ : ℝ) {t : ℝ} (ht : t ∈ s) (x : M) :
    HasDerivAt (fun τ ↦ volWeight g p t₀ τ x) (volWeightDeriv g h p t₀ t x) t := by
  have hp := (g t₀).volumeRatio_pos (g t) x
  refine ((Real.hasDerivAt_rpow_const (x := (g t₀).volumeRatio (g t) x) (p := -(1 / (p - 1)))
    (Or.inl hp.ne')).comp t (hasDerivAt_volumeRatio_flow (g t₀) hg ht x)).congr_deriv ?_
  have hr : ((g t₀).volumeRatio (g t) x) ^ (-(1 / (p - 1)) - 1) * (g t₀).volumeRatio (g t) x =
      volWeight g p t₀ t x := by
    dsimp only [volWeight]; rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
  dsimp only [volWeightDeriv]; rw [← hr]; ring
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma mvfderiv_mul_const_mul {f₀ φ : M → ℝ} (hf₀ : ContMDiff I 𝓘(ℝ) 1 f₀)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (c : ℝ) (x : M) : mvfderiv I (fun y ↦ f₀ y * (c * φ y)) x =
      (f₀ x * c) • mvfderiv I φ x + (c * φ x) • mvfderiv I f₀ x := by
  have hm := mvfderiv_mul ((hf₀ x).mdifferentiableAt one_ne_zero)
    ((((contMDiff_const (c := c)).mul hφ) x).mdifferentiableAt one_ne_zero)
  rw [show (fun y ↦ f₀ y * (c * φ y)) = f₀ * ((fun _ ↦ c) * φ) from rfl, hm,
    show (fun _ ↦ c) * φ = c • φ from funext fun _ ↦ (smul_eq_mul _ _).symm,
    mvfderiv_const_smul_field (I := I), smul_smul]; rfl
omit [FiniteDimensional ℝ E] in
private lemma continuousOn_mul_smooth_mvfderiv {f₀ : M → ℝ} (hf₀ : ContMDiff I 𝓘(ℝ) 1 f₀)
    {s : Set ℝ} {c : ℝ → ℝ} (hc : ContinuousOn c s) {Φ : ℝ → M → ℝ}
    (hΦ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry Φ) (s ×ˢ univ)) : ContinuousOn
      (fun q : ℝ × M ↦ mkCot q.2 (mvfderiv I (fun y ↦ f₀ y * (c q.1 * Φ q.1 y)) q.2))
      (s ×ˢ univ) := by
  have hf₀p : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) (0 + 1) (uncurry fun (_ : ℝ) y ↦ f₀ y) :=
    (zero_add (1 : ℕ∞ω)).symm ▸ hf₀.comp contMDiff_snd
  have hdf₀ : Continuous (fun y : M ↦ mkCot y (mvfderiv I f₀ y)) :=
    (hf₀p.contMDiff_totalSpaceMk_mvfderiv_uncurry.comp
      (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)).continuous
  have hcf : ContinuousOn (fun p : ℝ × M ↦ c p.1) (s ×ˢ univ) :=
    hc.comp continuousOn_fst fun _ hp ↦ hp.1
  refine (continuousOn_cotangent_snd_comb
    ((hf₀.continuous.comp continuous_snd).continuousOn.mul hcf) (hcf.mul hΦ.continuousOn)
    (contMDiffOn_totalSpaceMk_mvfderiv_uncurry hΦ).continuousOn
    (hdf₀.continuousOn.comp continuousOn_snd fun _ _ ↦ mem_univ _)).congr fun q hq ↦ ?_
  exact congrArg (mkCot q.2) (mvfderiv_mul_const_mul hf₀ ((hΦ.comp_contMDiff
    (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨hq.1, mem_univ y⟩).of_le (by simp)) (c q.1) q.2)

variable [MeasurableSpace M] [BorelSpace M]

/-- Unnormalized volume-ratio test family `f₀(x) (\mathrm{volRatio}_{g(t₀),g(t)}(x))^{-1/(p-1)}`.
-/
def unnormalizedTestFamily
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p t₀ : ℝ) (f₀ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  f₀ x * ((g t₀).volumeRatio (g t) x) ^ (-(1 / (p - 1)))

omit [MeasurableSpace M] [BorelSpace M] in
/-- Unfolding lemma for `unnormalizedTestFamily`. -/
theorem unnormalizedTestFamily_def
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p t₀ : ℝ) (f₀ : M → ℝ) (t : ℝ) (x : M) :
    unnormalizedTestFamily g p t₀ f₀ t x =
      f₀ x * ((g t₀).volumeRatio (g t) x) ^ (-(1 / (p - 1))) := by rw [unnormalizedTestFamily]

omit [MeasurableSpace M] [BorelSpace M] in
/-- At the anchor time `t = t₀`, `unnormalizedTestFamily g p t₀ f₀ t₀ = f₀`. -/
@[simp]
theorem unnormalizedTestFamily_at_anchor
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p t₀ : ℝ) (f₀ : M → ℝ) : unnormalizedTestFamily g p t₀ f₀ t₀ = f₀ := by
  ext x; rw [unnormalizedTestFamily_def, (g t₀).volumeRatio_self x, Real.one_rpow, mul_one]

/-- Canonical `L^p(M, dV_{g(t)})`-normalized test family `h(t) / ‖h(t)‖_{L^p(g(t))}`. -/
def canonicalEigenfunctionFamily [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p t₀ : ℝ) (f₀ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  unnormalizedTestFamily g p t₀ f₀ t x /
    (∫ y, |unnormalizedTestFamily g p t₀ f₀ t y| ^ p ∂metricRiemannianVolume I M (g t)) ^ (1 / p)

/-- Unfolding lemma for `canonicalEigenfunctionFamily`. -/
theorem canonicalEigenfunctionFamily_def [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (p t₀ : ℝ) (f₀ : M → ℝ) (t : ℝ) (x : M) :
    canonicalEigenfunctionFamily g p t₀ f₀ t x =
      unnormalizedTestFamily g p t₀ f₀ t x / (∫ y, |unnormalizedTestFamily g p t₀ f₀ t y| ^ p
        ∂metricRiemannianVolume I M (g t)) ^ (1 / p) := by rw [canonicalEigenfunctionFamily]

/-- At the anchor time `t = t₀`, `canonicalEigenfunctionFamily` recovers `f₀`. -/
theorem canonicalEigenfunctionFamily_at_anchor [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {p t₀ : ℝ} {f₀ : M → ℝ} (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    canonicalEigenfunctionFamily g p t₀ f₀ t₀ = f₀ := by
  ext x; rw [canonicalEigenfunctionFamily_def, unnormalizedTestFamily_at_anchor,
    hf₀.integral_abs_rpow_eq_one, Real.one_rpow, div_one]

/-- Explicit temporal derivative `f_t` of `canonicalEigenfunctionFamily` along
`\partial_t g = -2 h`. -/
def canonicalEigenfunctionDeriv [LindelofSpace M]
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (p t₀ : ℝ) (f₀ : M → ℝ) (t : ℝ) (x : M) : ℝ :=
  let I_t : ℝ := ∫ y, |unnormalizedTestFamily g p t₀ f₀ t y| ^ p ∂metricRiemannianVolume I M (g t)
  let I'_t : ℝ := ∫ y, |f₀ y| ^ p * volWeightDeriv g h p t₀ t y ∂metricRiemannianVolume I M (g t₀)
  let N_t : ℝ := I_t ^ (1 / p)
  let N'_t : ℝ := (1 / p) * I_t ^ (1 / p - 1) * I'_t
  f₀ x * ((volWeightDeriv g h p t₀ t x * N_t - volWeight g p t₀ t x * N'_t) / N_t ^ 2)

section CompactCanonicalConstruction
variable [CompactSpace M]
private lemma normIntegral_eq_fixed_metricVol (g : ℝ → RMet) {p : ℝ} (hp : 1 < p)
    (t₀ : ℝ) (f₀ : M → ℝ) (t : ℝ) : (∫ y, |unnormalizedTestFamily g p t₀ f₀ t y| ^ p ∂dV (g t))
      = ∫ y, |f₀ y| ^ p * volWeight g p t₀ t y ∂dV (g t₀) := by
  rw [integral_metricVol_eq_volumeRatio_mul (g t₀) (g t)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
  have hvp := (g t₀).volumeRatio_pos (g t) y; have hwp : 0 < volWeight g p t₀ t y :=
    Real.rpow_pos_of_pos hvp _
  rw [unnormalizedTestFamily_def, show ((g t₀).volumeRatio (g t) y) ^ (-(1 / (p - 1))) =
      volWeight g p t₀ t y from rfl, abs_mul, abs_of_pos hwp, Real.mul_rpow (abs_nonneg _) hwp.le]
  dsimp only [volWeight]; rw [← Real.rpow_mul hvp.le, mul_comm ((g t₀).volumeRatio (g t) y),
    mul_assoc, ← Real.rpow_add_one hvp.ne']; congr 2; field_simp [(sub_pos.mpr hp).ne']; ring

private lemma normIntegral_pos (g : ℝ → RMet) {p : ℝ} (hp : 1 < p) (t₀ : ℝ) {f₀ : M → ℝ}
    (hf₀ : IsEig (g t₀) p f₀) (t : ℝ) :
    0 < ∫ y, |unnormalizedTestFamily g p t₀ f₀ t y| ^ p ∂dV (g t) := by
  have _ := isFiniteMeasure_metricRiemannianVolume (g t₀)
  have hne : Nonempty M := by
    by_contra he; rw [not_nonempty_iff] at he
    have h1 := hf₀.integral_abs_rpow_eq_one
    rw [MeasureTheory.integral_of_isEmpty] at h1; norm_num at h1
  have hw : Continuous (volWeight g p t₀ t) := ((g t₀).continuous_volumeRatio (g t)).rpow_const
    fun y ↦ Or.inl ((g t₀).volumeRatio_pos (g t) y).ne'
  obtain ⟨y₀, _, hy₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw.continuousOn
  have hf : Continuous (fun y ↦ |f₀ y| ^ p) :=
    hf₀.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le
  rw [normIntegral_eq_fixed_metricVol g hp t₀ f₀ t]
  refine (Real.rpow_pos_of_pos ((g t₀).volumeRatio_pos (g t) y₀) (-(1 / (p - 1)))).trans_le ?_
  calc volWeight g p t₀ t y₀ = ∫ y, |f₀ y| ^ p * volWeight g p t₀ t y₀ ∂dV (g t₀) := by
        rw [integral_mul_const, hf₀.integral_abs_rpow_eq_one, one_mul]
    _ ≤ ∫ y, |f₀ y| ^ p * volWeight g p t₀ t y ∂dV (g t₀) := integral_mono (integrable_vol (g t₀)
        _ (hf.mul continuous_const)) (integrable_vol (g t₀) _ (hf.mul hw))
        fun y ↦ mul_le_mul_of_nonneg_left (hy₀ (mem_univ y)) (Real.rpow_nonneg (abs_nonneg _) p)

/-- The canonical volume-ratio test family forms a valid `IsNormalizedPLaplaceTestFamily` on `s`
along `IsSmoothMetricFlowOn g h s`. -/
theorem canonicalEigenfunctionFamily_isNormalizedPLaplaceTestFamily
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {s : Set ℝ}
    (hg : Manifold.IsSmoothMetricFlowOn g h s) {p : ℝ} (hp : 1 < p)
    {t₀ : ℝ} {f₀ : M → ℝ} (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    IsNormalizedPLaplaceTestFamily g p s
      (canonicalEigenfunctionFamily g p t₀ f₀) (canonicalEigenfunctionDeriv g h p t₀ f₀) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let w := volWeight g p t₀; let w_t := volWeightDeriv g h p t₀
  let I_fn t := ∫ y, |unnormalizedTestFamily g p t₀ f₀ t y| ^ p ∂dV (g t)
  let I'_fn t := ∫ y, |f₀ y| ^ p * w_t t y ∂dV (g t₀)
  let N_fn t := (I_fn t) ^ (1 / p); let N'_fn t := (1 / p) * (I_fn t) ^ (1 / p - 1) * I'_fn t
  have hw_sm := contMDiffOn_volWeight hg.smooth_g p t₀
  have hwt_sm : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (uncurry w_t) (s ×ˢ univ) :=
    (contMDiffOn_const.mul hw_sm).mul (contMDiffOn_metricBilinTrace_family hg)
  have hf₀p : Continuous (fun y ↦ |f₀ y| ^ p) :=
    hf₀.contMDiff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le
  have hI_eq : I_fn = fun t ↦ ∫ y, |f₀ y| ^ p * w t y ∂dV (g t₀) :=
    funext fun t ↦ normIntegral_eq_fixed_metricVol g hp t₀ f₀ t
  have hI_cont : ContinuousOn I_fn s := hI_eq ▸ continuousOn_integral_fixed_metricVol (g t₀)
    (Ψ := fun t y ↦ |f₀ y| ^ p * w t y) ((hf₀p.comp continuous_snd).continuousOn.mul
    hw_sm.continuousOn)
  have hI'_cont : ContinuousOn I'_fn s := continuousOn_integral_fixed_metricVol (g t₀)
    (Ψ := fun t y ↦ |f₀ y| ^ p * w_t t y) ((hf₀p.comp continuous_snd).continuousOn.mul
    hwt_sm.continuousOn)
  have hI_pos := normIntegral_pos g hp t₀ hf₀
  have hN_pos (t : ℝ) : 0 < N_fn t := Real.rpow_pos_of_pos (hI_pos t) _
  have hN_cont : ContinuousOn N_fn s := hI_cont.rpow_const fun t _ ↦ Or.inl (hI_pos t).ne'
  have hNi_cont : ContinuousOn (fun t ↦ (N_fn t)⁻¹) s := hN_cont.inv₀ fun t _ ↦ (hN_pos t).ne'
  have hNr_cont : ContinuousOn (fun t ↦ -(N'_fn t / (N_fn t) ^ 2)) s :=
    (((continuousOn_const.mul (hI_cont.rpow_const fun t _ ↦ Or.inl (hI_pos t).ne')).mul
      hI'_cont).div (hN_cont.pow 2) fun t _ ↦ pow_ne_zero 2 (hN_pos t).ne').neg
  have hf_eq : canonicalEigenfunctionFamily g p t₀ f₀ = fun t x ↦ f₀ x * ((N_fn t)⁻¹ * w t x) :=
    by ext t x; rw [canonicalEigenfunctionFamily_def, unnormalizedTestFamily_def]
       dsimp only [N_fn, I_fn, w, volWeight]; ring
  have hft_eq : canonicalEigenfunctionDeriv g h p t₀ f₀ = fun t x ↦
      f₀ x * ((N_fn t)⁻¹ * w_t t x) + f₀ x * (-(N'_fn t / (N_fn t) ^ 2) * w t x) := by
    ext t x; rw [canonicalEigenfunctionDeriv]
    change f₀ x * ((w_t t x * N_fn t - w t x * N'_fn t) / (N_fn t) ^ 2) = _
    field_simp [(hN_pos t).ne']; ring
  have hI_d {t : ℝ} (ht : t ∈ interior s) : HasDerivAt I_fn (I'_fn t) t :=
    hI_eq ▸ hasDerivAt_integral_fixed_metricVol (g t₀) isOpen_interior
      (Ψ := fun t y ↦ |f₀ y| ^ p * w t y) (Ψ' := fun t y ↦ |f₀ y| ^ p * w_t t y)
      (((hf₀p.comp continuous_snd).continuousOn.mul hw_sm.continuousOn).mono
        (prod_mono interior_subset Subset.rfl))
      (((hf₀p.comp continuous_snd).continuousOn.mul hwt_sm.continuousOn).mono
        (prod_mono interior_subset Subset.rfl))
      (fun r hr y ↦ (hasDerivAt_volWeight hg t₀ (interior_subset hr) y).const_mul (|f₀ y| ^ p)) ht
  have hN_d {t : ℝ} (ht : t ∈ interior s) : HasDerivAt N_fn (N'_fn t) t :=
    (Real.hasDerivAt_rpow_const (x := I_fn t) (p := 1 / p) (Or.inl (hI_pos t).ne')).comp
      t (hI_d ht)
  have hw_c1 (τ : ℝ) : ContMDiff I 𝓘(ℝ) 1 (w τ) := by
    let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    exact ContMDiff.of_le (n := ∞) (fun y ↦ ((Real.contDiffAt_rpow_const_of_ne
      ((g t₀).volumeRatio_pos (g τ) y).ne').contMDiffAt).comp y
      ((g t₀).contMDiff_volumeRatio (g τ) y)) (by simp)
  have hwt_c1 (t : ℝ) (ht : t ∈ s) : ContMDiff I 𝓘(ℝ) 1 (w_t t) :=
    (hwt_sm.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y ↦ ⟨ht, mem_univ y⟩).of_le
      (by simp)
  have hm_sum (t : ℝ) (ht : t ∈ s) (x : M) :
      mvfderiv I (canonicalEigenfunctionDeriv g h p t₀ f₀ t) x =
        mvfderiv I (fun y ↦ f₀ y * ((N_fn t)⁻¹ * w_t t y)) x +
          mvfderiv I (fun y ↦ f₀ y * (-(N'_fn t / N_fn t ^ 2) * w t y)) x := by
    rw [congrFun hft_eq t]
    exact mvfderiv_add (((hf₀.contMDiff.mul ((contMDiff_const (c := _)).mul
      (hwt_c1 t ht))) x).mdifferentiableAt one_ne_zero) (((hf₀.contMDiff.mul
      ((contMDiff_const (c := _)).mul (hw_c1 t))) x).mdifferentiableAt one_ne_zero)
  have fstS : ContinuousOn (Prod.fst : ℝ × M → ℝ) (s ×ˢ univ) := continuousOn_fst
  have hf_snd : ContinuousOn (fun q : ℝ × M ↦ f₀ q.2) (s ×ˢ univ) :=
    (hf₀.contMDiff.continuous.comp continuous_snd).continuousOn
  refine ⟨fun t _ ↦ hf_eq ▸ hf₀.contMDiff.mul (contMDiff_const.mul (hw_c1 t)),
    fun t ht ↦ hft_eq ▸ (hf₀.contMDiff.mul (contMDiff_const.mul (hwt_c1 t ht))).add
      (hf₀.contMDiff.mul (contMDiff_const.mul (hw_c1 t))),
    hf_eq ▸ hf_snd.mul ((hNi_cont.comp fstS fun _ hq ↦ hq.1).mul hw_sm.continuousOn),
    hft_eq ▸ (hf_snd.mul ((hNi_cont.comp fstS fun _ hq ↦ hq.1).mul hwt_sm.continuousOn)).add
      (hf_snd.mul ((hNr_cont.comp fstS fun _ hq ↦ hq.1).mul hw_sm.continuousOn)),
    hf_eq ▸ continuousOn_mul_smooth_mvfderiv hf₀.contMDiff hNi_cont hw_sm,
    (continuousOn_cotangent_snd_comb (continuousOn_const (c := (1 : ℝ)))
      (continuousOn_const (c := (1 : ℝ)))
      (continuousOn_mul_smooth_mvfderiv hf₀.contMDiff hNi_cont hwt_sm)
      (continuousOn_mul_smooth_mvfderiv hf₀.contMDiff hNr_cont hw_sm)).congr fun q hq ↦
      congrArg (mkCot q.2) (by rw [hm_sum q.1 hq.1 q.2, one_smul, one_smul]),
    fun t ht x ↦ (((hasDerivAt_volWeight hg t₀ (interior_subset ht) x).div (hN_d ht)
      (hN_pos t).ne').const_mul (f₀ x)).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        dsimp only; simp only [congrFun hf_eq τ, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]
        ring), ?_, ?_, ?_⟩
  · intro t ht x v
    have hdw : HasDerivAt (fun τ ↦ mvfderiv I (w τ) x v) (mvfderiv I (w_t t) x v) t := by
      have hd := TauCeti.Manifold.hasDerivAt_mvfderiv_apply
        (((hw_sm.mono (prod_mono interior_subset Subset.rfl)).contMDiffAt
          ((isOpen_interior.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).of_le (by simp)) v
      rwa [show (fun y ↦ deriv (fun r ↦ w r y) t) = w_t t from
        funext fun y ↦ (hasDerivAt_volWeight hg t₀ (interior_subset ht) y).deriv] at hd
    have hcomb := (((hasDerivAt_volWeight (p := p) hg t₀ (interior_subset ht) x).div (hN_d ht)
      (hN_pos t).ne').mul_const (mvfderiv I f₀ x v)).add ((hdw.div (hN_d ht)
      (hN_pos t).ne').const_mul (f₀ x))
    have hmd (c : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 1 φ) : mvfderiv I (fun y ↦ f₀ y *
        (c * φ y)) x v = c * (f₀ x * mvfderiv I φ x v + φ x * mvfderiv I f₀ x v) := by
      rw [mvfderiv_mul_const_mul hf₀.contMDiff hφ c x, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]; ring
    refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
      rw [congrFun hf_eq τ, hmd _ (hw_c1 τ)]
      simp only [Pi.div_apply, Pi.add_apply]
      field_simp [(hN_pos τ).ne']
      ring)).congr_deriv ?_
    rw [hm_sum t (interior_subset ht) x, add_apply, hmd _ (hwt_c1 t (interior_subset ht)),
      hmd _ (hw_c1 t)]; field_simp [(hN_pos t).ne']; ring
  · intro t _; have hNp : (N_fn t) ^ p = I_fn t := by
      dsimp only [N_fn]
      rw [← Real.rpow_mul (hI_pos t).le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    rw [show (fun x ↦ |canonicalEigenfunctionFamily g p t₀ f₀ t x| ^ p) =
        fun x ↦ (I_fn t)⁻¹ * |unnormalizedTestFamily g p t₀ f₀ t x| ^ p from by
      ext x; rw [canonicalEigenfunctionFamily_def, abs_div, abs_of_pos (hN_pos t),
        Real.div_rpow (abs_nonneg _) (hN_pos t).le, hNp, div_eq_inv_mul],
      integral_const_mul, inv_mul_cancel₀ (hI_pos t).ne']
  · intro t _; rw [integral_metricVol_eq_volumeRatio_mul (g t₀) (g t), show (fun x ↦
        (g t₀).volumeRatio (g t) x * signedPower p (canonicalEigenfunctionFamily g p t₀ f₀ t x)) =
        fun x ↦ (N_fn t) ^ (-(p - 1)) * signedPower p (f₀ x) from by
      ext x; have hvp := (g t₀).volumeRatio_pos (g t) x; have hwp : 0 < w t x :=
        Real.rpow_pos_of_pos hvp _
      have hwr : (w t x) ^ (p - 1) * (g t₀).volumeRatio (g t) x = 1 := by
        dsimp only [w, volWeight]; rw [← Real.rpow_mul hvp.le, show -(1 / (p - 1)) * (p - 1) =
          (-1 : ℝ) by field_simp [hp1.ne'], Real.rpow_neg_one, inv_mul_cancel₀ hvp.ne']
      rw [canonicalEigenfunctionFamily_def, unnormalizedTestFamily_def, show f₀ x *
          ((g t₀).volumeRatio (g t) x) ^ (-(1 / (p - 1))) / N_fn t = f₀ x * (w t x / N_fn t) by
          dsimp only [w, volWeight]; ring,
        signedPower_mul_pos_right hp (f₀ x) (div_pos hwp (hN_pos t)),
        Real.div_rpow hwp.le (hN_pos t).le, Real.rpow_neg (hN_pos t).le, div_eq_mul_inv,
        show (g t₀).volumeRatio (g t) x * ((w t x) ^ (p - 1) * ((N_fn t) ^ (p - 1))⁻¹ *
            signedPower p (f₀ x)) = ((w t x) ^ (p - 1) * (g t₀).volumeRatio (g t) x) *
            (((N_fn t) ^ (p - 1))⁻¹ * signedPower p (f₀ x)) by ring, hwr, one_mul],
      integral_const_mul, hf₀.integral_signedPower_eq_zero, mul_zero]

/-- Existence of a normalized `p`-Laplace test family on `s` anchored at an eigenfunction `f₀` of
`(M, g(t₀))` along `IsSmoothMetricFlowOn g h s`. -/
theorem exists_canonical_isNormalizedPLaplaceTestFamily
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {s : Set ℝ}
    (hg : Manifold.IsSmoothMetricFlowOn g h s) {p : ℝ} (hp : 1 < p)
    {t₀ : ℝ} {f₀ : M → ℝ} (hf₀ : IsFirstPLaplaceEigenfunction (g t₀) p f₀) :
    ∃ f f_t : ℝ → M → ℝ, f t₀ = f₀ ∧ IsNormalizedPLaplaceTestFamily g p s f f_t :=
  ⟨canonicalEigenfunctionFamily g p t₀ f₀, canonicalEigenfunctionDeriv g h p t₀ f₀,
    canonicalEigenfunctionFamily_at_anchor g hf₀,
    canonicalEigenfunctionFamily_isNormalizedPLaplaceTestFamily hg hp hf₀⟩

end CompactCanonicalConstruction
end CanonicalEigenfunctionFamily
end FlowTestFamilyEngine
end Papers.arxiv_0912_4775
end
