module

public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-Space Symmetrization, Fubini Transfer, Desymmetrization, and Borel–Cantelli

Independent-copy symmetrization `Papers.«arxiv-0904.0538».symmDiff`, preservation of mutual
independence, identical distribution, and symmetry, Fubini transfer of subadditive nonnegative
moments, desymmetrization of almost-sure convergence, and conditional second Borel–Cantelli
divergence (`arXiv:0904.0538`, Sections 4 and 5).

## Main declarations

* `Papers.«arxiv-0904.0538».symmDiff`, `Papers.«arxiv-0904.0538».iIndepFun_symmDiff`,
  `Papers.«arxiv-0904.0538».identDistrib_symmDiff`, `Papers.«arxiv-0904.0538».map_neg_symmDiff`.
* `Papers.«arxiv-0904.0538».integrable_of_integrable_symmDiff`,
  `Papers.«arxiv-0904.0538».ae_tendsto_zero_of_ae_tendsto_symm_of_tendsto_prob`,
  `Papers.«arxiv-0904.0538».ae_frequently_cofinite_lt_abs_add_of_not_summable_symm_tail`,
  `Papers.«arxiv-0904.0538».measure_forall_abs_add_le_eq_zero_of_not_summable_symm_tail`,
  `Papers.«arxiv-0904.0538».not_ae_tendsto_zero_of_not_summable_symm_tail`.

## Source correspondence

* Supports symmetrization, desymmetrization, and Borel–Cantelli necessity arguments in Sections 1
  (`\label{thmzwei}`), 4 (`\label{thmc}`), and 5 (`\label{thmas}`) of `arXiv:0904.0538`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_0904_0538

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Product-Space Symmetrization, Fubini Moment Transfer, and Desymmetrization -/

section Symmetrization

/-- Product-space symmetrization `(X i p.1 - X i p.2)` of an indexed family of real-valued random
variables `X : ι → Ω → ℝ` on `Ω × Ω`. -/
def symmDiff {ι Ω : Type*} (X : ι → Ω → ℝ) (i : ι) (p : Ω × Ω) : ℝ :=
  X i p.1 - X i p.2

/-- Unfolding definition of `Papers.«arxiv-0904.0538».symmDiff`. -/
theorem symmDiff_def {ι Ω : Type*} (X : ι → Ω → ℝ) :
    symmDiff X = fun i p ↦ X i p.1 - X i p.2 := by rfl

@[simp, grind =]
theorem symmDiff_apply {ι Ω : Type*} (X : ι → Ω → ℝ) (i : ι) (p : Ω × Ω) :
    symmDiff X i p = X i p.1 - X i p.2 := by rfl

/-- Each coordinate `symmDiff X i` is `(P.prod P)`-a.e. measurable when `X i` is `P`-a.e.
measurable. -/
theorem aemeasurable_symmDiff {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} {i : ι} (hX : AEMeasurable (X i) P) :
    AEMeasurable (symmDiff X i) (P.prod P) :=
  (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

/-- Product-space symmetrization preserves mutual independence `iIndepFun` on
`(Ω × Ω, P.prod P)`. -/
theorem iIndepFun_symmDiff {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (hind : iIndepFun X P) :
    iIndepFun (symmDiff X) (P.prod P) := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let X' : ι → Ω → ℝ := fun i ↦ (hX i).mk (X i)
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ (hX i).measurable_mk
  have hX'_ae : ∀ i, X' i =ᵐ[P] X i := fun i ↦ (hX i).ae_eq_mk.symm
  have hind' : iIndepFun X' P := hind.congr fun i ↦ (hX i).ae_eq_mk
  let Y : ι → Ω × Ω → ℝ × ℝ := fun i p ↦ (X' i p.1, X' i p.2)
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦
    ((hX'_meas i).comp measurable_fst).prodMk ((hX'_meas i).comp measurable_snd)
  let π : ι → Set (Set (Ω × Ω)) := fun i ↦
    {E | ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ E = Y i ⁻¹' (A ×ˢ B)}
  have hπ_pi : ∀ i, IsPiSystem (π i) := by
    intro i E₁ ⟨A₁, B₁, hA₁, hB₁, hE₁⟩ E₂ ⟨A₂, B₂, hA₂, hB₂, hE₂⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    subst hE₁ hE₂; ext p; simp only [mem_inter_iff, Set.mem_preimage, mem_prod]; tauto
  have hπ_gen :
      ∀ i, MeasurableSpace.comap (Y i) inferInstance = MeasurableSpace.generateFrom (π i) := by
    intro i
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1; ext E
    simp only [π, Set.mem_image, Set.mem_image2, mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨A, hA, B, hB, hAB⟩, hE⟩ ↦ ⟨A, B, hA, hB, by rw [← hE, ← hAB]⟩,
      fun ⟨A, B, hA, hB, hE⟩ ↦ ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, hE.symm⟩⟩
  have hπ_ind : iIndepSets π (P.prod P) := by
    classical
    rw [iIndepSets_iff]
    intro S f hf
    choose A B hA hB hf_eq using fun i : S ↦ hf i.1 i.2
    have hprod_eq : ∀ i : S, f i.1 = (X' i.1 ⁻¹' A i) ×ˢ (X' i.1 ⁻¹' B i) := fun i ↦ by
      rw [hf_eq i]; rfl
    have hinter : (⋂ i ∈ S, f i) =
        (⋂ i ∈ S, X' i ⁻¹' (if h : i ∈ S then A ⟨i, h⟩ else univ)) ×ˢ
          (⋂ i ∈ S, X' i ⁻¹' (if h : i ∈ S then B ⟨i, h⟩ else univ)) := by
      ext ⟨ω₁, ω₂⟩
      simp only [mem_iInter, mem_prod]
      exact ⟨fun h ↦
          ⟨fun i hi ↦ by have hi' := h i hi; rw [hprod_eq ⟨i, hi⟩] at hi'; simpa [hi] using hi'.1,
           fun i hi ↦ by have hi' := h i hi; rw [hprod_eq ⟨i, hi⟩] at hi'; simpa [hi] using hi'.2⟩,
        fun ⟨h₁, h₂⟩ i hi ↦ by
          rw [hprod_eq ⟨i, hi⟩]; exact ⟨by simpa [hi] using h₁ i hi, by simpa [hi] using h₂ i hi⟩⟩
    rw [hinter, Measure.prod_prod,
      hind'.measure_inter_preimage_eq_mul S (fun i hi ↦ by simp [hi, hA ⟨i, hi⟩]),
      hind'.measure_inter_preimage_eq_mul S (fun i hi ↦ by simp [hi, hB ⟨i, hi⟩]),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ by
      simp only [hi, ↓reduceDIte, ← Measure.prod_prod, ← hprod_eq ⟨i, hi⟩]
  have hY_indep : iIndepFun Y (P.prod P) :=
    iIndepSets.iIndep (fun i ↦ (hY_meas i).comap_le) π hπ_pi hπ_gen hπ_ind
  refine (hY_indep.comp (fun _ (q : ℝ × ℝ) ↦ q.1 - q.2)
    fun _ ↦ measurable_fst.sub measurable_snd).congr fun i ↦ ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp (hX'_ae i),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (hX'_ae i)] with p hp1 hp2
  dsimp only [Y, symmDiff, Function.comp_apply] at hp1 hp2 ⊢
  rw [hp1, hp2]

/-- Product-space symmetrization preserves identical distribution with a reference index `i₀`. -/
theorem identDistrib_symmDiff {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {i₀ : ι}
    (hident : ∀ i, IdentDistrib (X i) (X i₀) P P) (i : ι) :
    IdentDistrib (symmDiff X i) (symmDiff X i₀) (P.prod P) (P.prod P) := by
  have pair_map_eq {f : Ω → ℝ} (hf : AEMeasurable f P) :
      (P.prod P).map (fun p : Ω × Ω ↦ (f p.1, f p.2)) = (P.map f).prod (P.map f) := by
    have hf1 : AEMeasurable (fun p : Ω × Ω ↦ f p.1) (P.prod P) :=
      hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hf2 : AEMeasurable (fun p : Ω × Ω ↦ f p.2) (P.prod P) :=
      hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    rw [(indepFun_prod₀ (μ := P) (ν := P) hf hf).map_prod_eq_prod_map_map hf1 hf2]
    have hm1 : (P.prod P).map (f ∘ Prod.fst) = P.map f := by
      rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_fst.aemeasurable,
        measurePreserving_fst.map_eq]
      rwa [measurePreserving_fst.map_eq]
    have hm2 : (P.prod P).map (f ∘ Prod.snd) = P.map f := by
      rw [← AEMeasurable.map_map_of_aemeasurable _ measurable_snd.aemeasurable,
        measurePreserving_snd.map_eq]
      rwa [measurePreserving_snd.map_eq]
    exact congrArg₂ Measure.prod hm1 hm2
  have hae_pair (j : ι) : AEMeasurable (fun p : Ω × Ω ↦ (X j p.1, X j p.2)) (P.prod P) :=
    ((hident j).aemeasurable_fst.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).prodMk
      ((hident j).aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact (IdentDistrib.mk (hae_pair i) (hae_pair i₀) (by
    rw [pair_map_eq (hident i).aemeasurable_fst, pair_map_eq (hident i₀).aemeasurable_fst,
      (hident i).map_eq])).comp (measurable_fst.sub measurable_snd)

/-- Every coordinate `symmDiff X i` is symmetrically distributed on `(Ω × Ω, P.prod P)`. -/
theorem map_neg_symmDiff {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SigmaFinite P]
    {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (i : ι) :
    (P.prod P).map (symmDiff X i) = (P.prod P).map (-(symmDiff X i)) := by
  have hae : AEMeasurable (symmDiff X i) (P.prod P) := aemeasurable_symmDiff (hX i)
  have hswap : (symmDiff X i) ∘ Prod.swap = -(symmDiff X i) := by
    ext ⟨ω₁, ω₂⟩; simp [symmDiff]
  rw [← hswap, ← AEMeasurable.map_map_of_aemeasurable _ measurable_swap.aemeasurable,
    Measure.prod_swap]
  rwa [Measure.prod_swap]

/-- **Fubini moment transfer from symmetrized differences**: if `f : ℝ → ℝ` is nonnegative,
measurable, and quasi-subadditive (`f (x + y) ≤ C * (f x + f y)`), and `f (X₀ p.1 - X₀ p.2)` is
integrable on `(Ω × Ω, P.prod P)` for a finite measure `P`, then `f ∘ X₀` is integrable on `P`. -/
theorem integrable_of_integrable_symmDiff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : ℝ → ℝ} {C : ℝ} {X₀ : Ω → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : Measurable f)
    (hf_add : ∀ x y, f (x + y) ≤ C * (f x + f y)) (hX₀ : AEMeasurable X₀ P)
    (hint : Integrable (fun p : Ω × Ω ↦ f (X₀ p.1 - X₀ p.2)) (P.prod P)) :
    Integrable (fun ω ↦ f (X₀ ω)) P := by
  by_cases hP0 : P = 0
  · subst hP0; exact integrable_zero_measure
  have : NeZero P := ⟨hP0⟩
  obtain ⟨ω₂, hω₂⟩ := hint.prod_left_ae.exists
  let C' : ℝ := max C 0
  have hdom : Integrable (fun ω₁ ↦ C' * (f (X₀ ω₁ - X₀ ω₂) + f (X₀ ω₂))) P :=
    (hω₂.add (integrable_const (f (X₀ ω₂)))).const_mul C'
  refine hdom.mono' (hf_meas.comp_aemeasurable hX₀).aestronglyMeasurable (.of_forall fun ω₁ ↦ ?_)
  rw [Real.norm_of_nonneg (hf_nn (X₀ ω₁))]
  calc f (X₀ ω₁)
      = f ((X₀ ω₁ - X₀ ω₂) + X₀ ω₂) := by congr 1; ring
    _ ≤ C * (f (X₀ ω₁ - X₀ ω₂) + f (X₀ ω₂)) := hf_add _ _
    _ ≤ C' * (f (X₀ ω₁ - X₀ ω₂) + f (X₀ ω₂)) :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (add_nonneg (hf_nn _) (hf_nn _))

/-- **Desymmetrization for almost-sure convergence**: along any countably generated filter `l` on a
finite measure space `(Ω, P)`, if `U i p.1 - U i p.2 → 0` `(P.prod P)`-almost surely and `U i → 0`
in `P`-measure along `l`, then `U i → 0` `P`-almost surely along `l`. -/
theorem ae_tendsto_zero_of_ae_tendsto_symm_of_tendsto_prob
    {ι Ω : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {U : ι → Ω → ℝ}
    (hsymm : ∀ᵐ p ∂(P.prod P), Tendsto (fun i ↦ U i p.1 - U i p.2) l (𝓝 0))
    (hprob : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ P {ω | ε < |U i ω|}) l (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun i ↦ U i ω) l (𝓝 0) := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have : NeZero P := ⟨hP0⟩
  have hmeas : TendstoInMeasure P U l (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hprob (ε / 2) (half_pos hε)) (fun _ ↦ bot_le) fun i ↦ measure_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    linarith [half_lt_self hε]
  filter_upwards [Measure.ae_ae_of_ae_prod hsymm] with ω₁ hω₁
  rw [tendsto_iff_seq_tendsto]
  intro m hm
  by_contra hnot
  obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨φ, hφ, hφV⟩ := extraction_of_frequently_atTop hfreq
  have hmφ : Tendsto (m ∘ φ) atTop l := hm.comp hφ.tendsto_atTop
  have hsub_meas : TendstoInMeasure P (fun k ↦ U (m (φ k))) atTop (fun _ ↦ (0 : ℝ)) :=
    fun ε hε ↦ (hmeas ε hε).comp hmφ
  obtain ⟨ψ, hψ, hae_ψ⟩ := hsub_meas.exists_seq_tendsto_ae
  obtain ⟨ω₂, hdiff, hlim₂⟩ := (hω₁.and hae_ψ).exists
  have hlim_diff : Tendsto (fun r ↦ U (m (φ (ψ r))) ω₁ - U (m (φ (ψ r))) ω₂) atTop (𝓝 0) :=
    hdiff.comp (hmφ.comp hψ.tendsto_atTop)
  have hlim₁ : Tendsto (fun r ↦ U (m (φ (ψ r))) ω₁) atTop (𝓝 0) := by
    simpa only [sub_add_cancel, add_zero] using hlim_diff.add hlim₂
  obtain ⟨r, hr⟩ := (hlim₁.eventually hV).exists
  exact hφV (ψ r) hr

private lemma symm_tail_le_two_mul_shift_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (c t : ℝ) :
    (P.prod P).real {p : Ω × Ω | 2 * t < |Y p.1 - Y p.2|} ≤
      2 * P.real {ω : Ω | t < |Y ω + c|} := by
  let A : Set Ω := {ω : Ω | t < |Y ω + c|}
  have hcover : {p : Ω × Ω | 2 * t < |Y p.1 - Y p.2|} ⊆ (A ×ˢ univ) ∪ (univ ×ˢ A) := by
    intro ⟨ω₁, ω₂⟩ hp
    simp only [mem_ofPred_eq] at hp
    by_contra hnot
    simp only [mem_union, mem_prod, mem_univ, and_true, true_and, A, mem_ofPred_eq] at hnot
    push Not at hnot
    have htri : |Y ω₁ - Y ω₂| ≤ |Y ω₁ + c| + |Y ω₂ + c| := by
      rw [show Y ω₁ - Y ω₂ = (Y ω₁ + c) - (Y ω₂ + c) by ring]
      exact abs_sub _ _
    linarith
  calc (P.prod P).real {p : Ω × Ω | 2 * t < |Y p.1 - Y p.2|}
      ≤ (P.prod P).real ((A ×ˢ univ) ∪ (univ ×ˢ A)) := measureReal_mono hcover
    _ ≤ (P.prod P).real (A ×ˢ univ) + (P.prod P).real (univ ×ˢ A) := measureReal_union_le _ _
    _ = 2 * P.real A := by
        simp only [measureReal_def, Measure.prod_prod, measure_univ, mul_one, one_mul, two_mul]

/-- **Conditional second Borel–Cantelli lemma (frequent exceedance form)**: on a probability space
`(Ω, P)` and countable index type `S`, if `X : S → Ω → ℝ` is a mutually independent family of
copies of `X₀`, `R : S → Ω → ℝ` has `P`-a.e. measurable coordinates and is jointly independent of
`X`, and the symmetrized tails `(P.prod P).real {2 * ε * a s < |X₀ p.1 - X₀ p.2|}` are not
summable, then `P`-almost surely `ε * a s < |X s ω + R s ω|` holds for infinitely many `s : S`. -/
theorem ae_frequently_cofinite_lt_abs_add_of_not_summable_symm_tail
    {S Ω : Type*} [Countable S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : S → Ω → ℝ} {X₀ : Ω → ℝ} {a : S → ℝ} {ε : ℝ}
    (hX_indep : iIndepFun X P) (hX_ident : ∀ s : S, IdentDistrib (X s) X₀ P P)
    (hR_meas : ∀ s : S, AEMeasurable (R s) P)
    (hXR_indep : IndepFun (fun ω (s : S) ↦ X s ω) (fun ω (s : S) ↦ R s ω) P)
    (hdiv :
      ¬ Summable (fun s : S ↦ (P.prod P).real {p : Ω × Ω | 2 * ε * a s < |X₀ p.1 - X₀ p.2|})) :
    ∀ᵐ ω ∂P, ∃ᶠ s in Filter.cofinite, ε * a s < |X s ω + R s ω| := by
  have : Infinite S := by
    rw [← not_finite_iff_infinite]; intro hfin
    have : Fintype S := Fintype.ofFinite S
    exact hdiv (hasSum_fintype _).summable
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  let X' : S → Ω → ℝ := fun s ↦ (hX_ident s).aemeasurable_fst.mk (X s)
  have hX'_meas : ∀ s, Measurable (X' s) := fun s ↦ (hX_ident s).aemeasurable_fst.measurable_mk
  have hX'_ae : ∀ s, X' s =ᵐ[P] X s := fun s ↦ (hX_ident s).aemeasurable_fst.ae_eq_mk.symm
  have hX'_indep : iIndepFun X' P :=
    hX_indep.congr fun s ↦ (hX_ident s).aemeasurable_fst.ae_eq_mk
  have hX'_ident : ∀ s, IdentDistrib (X' s) X₀ P P := fun s ↦
    (IdentDistrib.of_ae_eq (hX'_meas s).aemeasurable (hX'_ae s)).trans (hX_ident s)
  let vecX' : Ω → (S → ℝ) := fun ω s ↦ X' s ω
  let vecR : Ω → (S → ℝ) := fun ω s ↦ R s ω
  have hvecX'_meas : Measurable vecX' := measurable_pi_iff.mpr hX'_meas
  have hvecR_aem : AEMeasurable vecR P := aemeasurable_pi_iff.mpr hR_meas
  have hvecX_eq : (fun ω (s : S) ↦ X s ω) =ᵐ[P] vecX' := by
    filter_upwards [ae_all_iff.mpr fun s ↦ (hX'_ae s).symm] with ω hω
    exact funext hω
  have hX'R_indep : IndepFun vecX' vecR P := hXR_indep.congr hvecX_eq EventuallyEq.rfl
  let G : Set ((S → ℝ) × (S → ℝ)) :=
    {q | ∃ᶠ n in atTop, ε * a (e n) < |q.1 (e n) + q.2 (e n)|}
  have hG_eq : G = ⋂ N : ℕ, ⋃ k : ℕ,
      {q : (S → ℝ) × (S → ℝ) | ε * a (e (k + N)) < |q.1 (e (k + N)) + q.2 (e (k + N))|} := by
    ext q
    simp only [G, Filter.frequently_atTop, mem_iInter, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun h N ↦ let ⟨n, hn, hgt⟩ := h N; ⟨n - N, by rwa [Nat.sub_add_cancel hn]⟩,
      fun h N ↦ let ⟨k, hgt⟩ := h N; ⟨k + N, Nat.le_add_left N k, hgt⟩⟩
  have hG_meas : MeasurableSet G := by
    rw [hG_eq]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun k ↦
      measurableSet_lt measurable_const ?_
    exact continuous_abs.measurable.comp
      (((measurable_pi_apply (e (k + N))).comp measurable_fst).add
        ((measurable_pi_apply (e (k + N))).comp measurable_snd))
  have hslice : ∀ r : S → ℝ, P.map vecX' ((fun x : S → ℝ ↦ (x, r)) ⁻¹' Gᶜ) = 0 := by
    intro r
    rw [Measure.map_apply hvecX'_meas (hG_meas.compl.preimage measurable_prodMk_right)]
    let E : ℕ → Set Ω := fun n ↦ {ω | ε * a (e n) < |X' (e n) ω + r (e n)|}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hX'_meas (e n)).add measurable_const))
    have hE_indep : iIndepSet E P := by
      rw [iIndepSet_iff_meas_biInter hE_meas]
      exact fun u ↦ (hX'_indep.precomp e.injective).meas_biInter fun n _ ↦
        ⟨{x : ℝ | ε * a (e n) < |x + r (e n)|}, measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_id.add measurable_const)), rfl⟩
    have hE_not_sum : ¬ Summable (fun n : ℕ ↦ P.real (E n)) := by
      intro hsum
      apply (e.summable_iff (f := fun s : S ↦
        (P.prod P).real {p : Ω × Ω | 2 * (ε * a s) < |X₀ p.1 - X₀ p.2|})).not.mpr
        (by simpa [mul_assoc] using hdiv)
      refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hsum.mul_left 2)
      let pairX : Bool → Ω → ℝ := fun b ↦ if b then X' (e n) else X₀
      have hid_symm : IdentDistrib (symmDiff pairX true) (symmDiff pairX false)
          (P.prod P) (P.prod P) :=
        identDistrib_symmDiff (P := P) (X := pairX) (i₀ := false)
          (fun b ↦ by cases b <;>
            [exact IdentDistrib.refl (hX_ident (e n)).aemeasurable_snd; exact hX'_ident (e n)])
          true
      have heq_tail : (P.prod P).real {p : Ω × Ω | 2 * (ε * a (e n)) < |X₀ p.1 - X₀ p.2|} =
          (P.prod P).real {p : Ω × Ω | 2 * (ε * a (e n)) < |X' (e n) p.1 - X' (e n) p.2|} := by
        have hmeas_t : MeasurableSet {x : ℝ | 2 * (ε * a (e n)) < |x|} :=
          measurableSet_lt measurable_const continuous_abs.measurable
        simpa [measureReal_def, symmDiff, pairX] using
          congrArg ENNReal.toReal (hid_symm.symm.measure_mem_eq hmeas_t)
      change (P.prod P).real {p : Ω × Ω | 2 * (ε * a (e n)) < |X₀ p.1 - X₀ p.2|} ≤ 2 * P.real (E n)
      rw [heq_tail]
      exact symm_tail_le_two_mul_shift_tail (r (e n)) (ε * a (e n))
    have hcompl_eq : (vecX' ⁻¹' ((fun x : S → ℝ ↦ (x, r)) ⁻¹' Gᶜ)) =
        ⋃ N : ℕ, (⋃ k : ℕ, E (k + N))ᶜ := by
      rw [hG_eq]; ext ω; simp [E, vecX']
    rw [hcompl_eq]
    refine measure_iUnion_null fun N ↦ ?_
    rw [prob_compl_eq_zero_iff (MeasurableSet.iUnion fun k ↦ hE_meas (k + N))]
    exact (hE_indep.precomp (add_left_injective N)).measure_iUnion_eq_one_of_not_summable
      (fun k ↦ hE_meas (k + N)) ((summable_nat_add_iff N).not.mpr hE_not_sum)
  have hprod_compl : P {ω | (vecX' ω, vecR ω) ∈ Gᶜ} = 0 := by
    change P ((fun ω ↦ (vecX' ω, vecR ω)) ⁻¹' Gᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable (hvecX'_meas.aemeasurable.prodMk hvecR_aem)
        hG_meas.compl,
      hX'R_indep.map_prod_eq_prod_map_map hvecX'_meas.aemeasurable hvecR_aem,
      Measure.prod_apply_symm hG_meas.compl]
    have hzero : ∀ y : S → ℝ, (P.map vecX') (((fun x : S → ℝ ↦ (x, y)) ⁻¹' G)ᶜ) = 0 := hslice
    simp [hzero]
  have hae_G : ∀ᵐ ω ∂P, (vecX' ω, vecR ω) ∈ G := by
    rwa [ae_iff, show {ω | ¬ (vecX' ω, vecR ω) ∈ G} = {ω | (vecX' ω, vecR ω) ∈ Gᶜ} from rfl]
  filter_upwards [hae_G, hvecX_eq] with ω hωG hωX
  have hinf_nat : {n : ℕ | ε * a (e n) < |X (e n) ω + R (e n) ω|}.Infinite := by
    rw [← Nat.frequently_atTop_iff_infinite]
    simpa only [G, mem_ofPred_eq, vecX', vecR, ← congrFun hωX] using hωG
  intro hfin
  have hfin_compl : {s : S | ¬ ε * a s < |X s ω + R s ω|}ᶜ.Finite := hfin
  have hset_eq : {s : S | ¬ ε * a s < |X s ω + R s ω|}ᶜ =
      {s : S | ε * a s < |X s ω + R s ω|} := by ext s; simp
  exact hinf_nat ((hset_eq ▸ hfin_compl).preimage e.injective.injOn)

/-- **Conditional second Borel–Cantelli lemma (uniform bound nullity)**: under the hypotheses of
`ae_frequently_cofinite_lt_abs_add_of_not_summable_symm_tail`, the event on which
`|X s ω + R s ω| ≤ ε * a s` holds for every `s : S` has `P`-measure zero. -/
theorem measure_forall_abs_add_le_eq_zero_of_not_summable_symm_tail
    {S Ω : Type*} [Countable S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : S → Ω → ℝ} {X₀ : Ω → ℝ} {a : S → ℝ} {ε : ℝ}
    (hX_indep : iIndepFun X P) (hX_ident : ∀ s : S, IdentDistrib (X s) X₀ P P)
    (hR_meas : ∀ s : S, AEMeasurable (R s) P)
    (hXR_indep : IndepFun (fun ω (s : S) ↦ X s ω) (fun ω (s : S) ↦ R s ω) P)
    (hdiv :
      ¬ Summable (fun s : S ↦ (P.prod P).real {p : Ω × Ω | 2 * ε * a s < |X₀ p.1 - X₀ p.2|})) :
    P {ω : Ω | ∀ s : S, |X s ω + R s ω| ≤ ε * a s} = 0 := by
  have : Infinite S := by
    rw [← not_finite_iff_infinite]; intro hfin
    have : Fintype S := Fintype.ofFinite S
    exact hdiv (hasSum_fintype _).summable
  have hae := ae_frequently_cofinite_lt_abs_add_of_not_summable_symm_tail
    hX_indep hX_ident hR_meas hXR_indep hdiv
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
  change ¬ ∃ᶠ s in Filter.cofinite, ε * a s < |X s ω + R s ω|
  intro hfreq; obtain ⟨s, hs⟩ := hfreq.exists
  exact not_lt_of_ge (hω s) hs

/-- **Conditional second Borel–Cantelli lemma (cofinite divergence)**: on a probability space
`(Ω, P)` and countable index type `S`, if `X : S → Ω → ℝ` is a mutually independent family of
copies of `X₀`, `R : S → Ω → ℝ` has `P`-a.e. measurable coordinates and is jointly independent of
`X`, `0 < a s` for all `s : S`, and `∑_s (P.prod P).real {2 * ε * a s < |X₀ p.1 - X₀ p.2|} = ∞`
for some `ε > 0`, then `P`-almost surely `(X s ω + R s ω) / a s` fails to converge to `0` along
`Filter.cofinite`. -/
theorem not_ae_tendsto_zero_of_not_summable_symm_tail
    {S Ω : Type*} [Countable S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X R : S → Ω → ℝ} {X₀ : Ω → ℝ} {a : S → ℝ}
    (hX_indep : iIndepFun X P) (hX_ident : ∀ s : S, IdentDistrib (X s) X₀ P P)
    (hR_meas : ∀ s : S, AEMeasurable (R s) P)
    (hXR_indep : IndepFun (fun ω (s : S) ↦ X s ω) (fun ω (s : S) ↦ R s ω) P)
    (ha_pos : ∀ s : S, 0 < a s)
    (hdiv : ∃ ε > 0,
      ¬ Summable (fun s : S ↦ (P.prod P).real {p : Ω × Ω | 2 * ε * a s < |X₀ p.1 - X₀ p.2|})) :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun s : S ↦ (X s ω + R s ω) / a s) Filter.cofinite (𝓝 0) := by
  obtain ⟨ε, hε, hdiv_ε⟩ := hdiv
  filter_upwards [ae_frequently_cofinite_lt_abs_add_of_not_summable_symm_tail
    hX_indep hX_ident hR_meas hXR_indep hdiv_ε] with ω hfreq htend
  have hev : ∀ᶠ s in Filter.cofinite, |(X s ω + R s ω) / a s| < ε := by
    simpa only [Real.dist_eq, sub_zero] using htend.eventually (Metric.ball_mem_nhds 0 hε)
  obtain ⟨s, hgt, hlt⟩ := (hfreq.and_eventually hev).exists
  rw [abs_div, abs_of_pos (ha_pos s), div_lt_iff₀ (ha_pos s)] at hlt
  exact lt_irrefl _ (hgt.trans hlt)

end Symmetrization

end Papers.arxiv_0904_0538
