module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Moradi, A. Beiranvand, "A Fixed-Point
   Theorem For Mapping Satisfying a General Contractive Condition Of Integral Type Depended an
   Another Function", arXiv:0903.1569 (v1), https://arxiv.org/abs/0903.1569. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.Edelstein
public import PaperLib.Topology.FixedPoint.IntegralContraction
public import PaperLib.Topology.FixedPoint.TContraction

/-!
# Definitions and Classical Fixed-Point Preliminaries (`arXiv:0903.1569v1`)

Preliminary definitions and classical fixed-point theorems cited in Sections 1 and 2 of
S. Moradi and A. Beiranvand, *"A Fixed-Point Theorem For Mapping Satisfying a General Contractive
Condition Of Integral Type Depended an Another Function"* (`arXiv:0903.1569v1`), together with the
$T_{\int \phi}$-contraction condition and its specialization bridges to Banach and Branciari
contractions.

## Main declarations

- `banach_contraction_principle`: Banach's contraction principle on nonempty complete metric spaces.
- `edelstein_fixed_point`: Edelstein's fixed-point theorem on nonempty compact metric spaces.
- `branciari_fixed_point`: Branciari's integral-type fixed-point theorem on nonempty complete
  metric spaces.
- `IsTIntegralContractionWith`, `IsTIntegralContraction`: $T_{\int \phi}$-contractions with a
  prescribed constant $\alpha \in (0, 1)$ and existentially quantified $\alpha \in (0, 1)$.
- `isTIntegralContractionWith_id_const_one_iff`, `isTIntegralContraction_id_const_one_iff`,
  `isTIntegralContractionWith_id_iff`, `IsTIntegralContraction.isBranciariContraction_of_id`:
  specialization equivalences and implications when $T = \mathrm{id}$ and $\phi \equiv 1$.
- `IsSequentiallyConvergent`, `IsSubsequentiallyConvergent`: sequential and subsequential
  convergence predicates imported from `PaperLib.Topology.FixedPoint.TContraction`.

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1569v1`, Section 1–2)
- Theorem 1.1 (`main.tex:108-115`): `banach_contraction_principle`
- Theorem 1.2 (`main.tex:131-137`): `edelstein_fixed_point`
- Theorem 1.3 (`main.tex:144-156`): `branciari_fixed_point`
- Definition 2.1 (`main.tex:189-197`): `IsTIntegralContractionWith`, `IsTIntegralContraction`
- Remark 2.2 (`main.tex:198-202`): `isTIntegralContractionWith_id_const_one_iff`,
  `isTIntegralContraction_id_const_one_iff`, `isTIntegralContractionWith_id_iff`,
  `IsTIntegralContraction.isBranciariContraction_of_id`
- Definition 2.4 (`main.tex:211-218`): `IsSequentiallyConvergent`, `IsSubsequentiallyConvergent`

## Formalization notes

None in this module; see `Papers/arxiv-0903.1569/README.md` (`## Formalization Notes`) for notes on
Section 3 examples.
-/

@[expose] public section

namespace Papers.arxiv_0903_1569

open Filter Function MeasureTheory Set
open scoped Topology NNReal

section ClassicalBackground

/-- **Banach's Contraction Principle** (`main.tex`, Theorem 1.1): if $(X, d)$ is a nonempty
complete metric space and $f : X \to X$ satisfies $d(fx, fy) \le k\,d(x, y)$ for all $x, y \in X$
with $k \in (0, 1)$, then $f$ has a unique fixed point $a \in X$ and $f^{[n]}(x_0) \to a$ for every
$x_0 \in X$. -/
theorem banach_contraction_principle {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hf : ∀ x y : X, dist (f x) (f y) ≤ k * dist x y) :
    ∃! a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 a) := by
  let K : ℝ≥0 := ⟨k, hk₀.le⟩
  have hcw : ContractingWith K f := ⟨NNReal.coe_lt_one.mp hk₁, LipschitzWith.of_dist_le_mul hf⟩
  refine ⟨hcw.fixedPoint f, ⟨hcw.fixedPoint_isFixedPt, fun x₀ ↦ hcw.tendsto_iterate_fixedPoint x₀⟩,
    ?_⟩
  rintro b ⟨hb, _⟩
  exact hcw.fixedPoint_unique hb

/-- **Edelstein's Fixed-Point Theorem** (`main.tex`, Theorem 1.2): if $(X, d)$ is a nonempty
compact metric space and $f : X \to X$ is contractive ($d(fx, fy) < d(x, y)$ for all $x \ne y$),
then $f$ has a unique fixed point $a \in X$ and $f^{[n]}(x_0) \to a$ for every $x_0 \in X$. -/
theorem edelstein_fixed_point {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {f : X → X} (hf : IsEdelsteinContractive f) :
    ∃! a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 a) := by
  refine ⟨hf.fixedPoint, ⟨hf.isFixedPt_fixedPoint, fun x₀ ↦ hf.tendsto_iterate_of_compactSpace x₀⟩,
    ?_⟩
  rintro b ⟨hb, _⟩
  exact hf.eq_fixedPoint_of_isFixedPt hb

/-- **Branciari's Fixed-Point Theorem** (`main.tex`, Theorem 1.3): if $(X, d)$ is a nonempty
complete metric space, $\alpha \in (0, 1)$, $\phi : \mathbb{R} \to \mathbb{R}$ is a positive
integral kernel on $[0, \infty)$ (nonnegative, Lebesgue-integrable on every compact subset of
$[0, \infty)$, and strictly positive in integral over $[0, \varepsilon]$ for every
$\varepsilon > 0$), and $\int_0^{d(fx, fy)} \phi(t)\,dt \le \alpha \int_0^{d(x, y)} \phi(t)\,dt$
for all $x, y \in X$, then $f$ has a unique fixed point $a \in X$ and $f^{[n]}(x_0) \to a$ for
every $x_0 \in X$. -/
theorem branciari_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {φ : ℝ → ℝ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hφ_int : ∀ K : Set ℝ, K ⊆ Set.Ici 0 → IsCompact K → IntegrableOn φ K volume)
    (hφ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t)
    (hφ_pos : ∀ ε : ℝ, 0 < ε → 0 < ∫ t in (0 : ℝ)..ε, φ t)
    (hf : ∀ x y : X, (∫ t in (0 : ℝ)..dist (f x) (f y), φ t) ≤
      α * ∫ t in (0 : ℝ)..dist x y, φ t) :
    ∃! a : X, IsFixedPt f a ∧ ∀ x₀ : X, Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 a) := by
  have hφ : IsPositiveIntegralKernel φ :=
    isPositiveIntegralKernel_iff_integrableOn_isCompact.mpr ⟨hφ_int, hφ_nonneg, hφ_pos⟩
  have hbr : IsBranciariContraction φ α f := ⟨hα₀.le, hα₁, hφ, hf⟩
  refine ⟨hbr.fixedPoint, ⟨hbr.isFixedPt_fixedPoint, fun x₀ ↦ hbr.tendsto_iterate x₀⟩, ?_⟩
  rintro b ⟨hb, _⟩
  exact hbr.eq_fixedPoint_of_isFixedPt hb

end ClassicalBackground

section TIntegralContraction

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- A self-mapping $f : X \to X$ is a *$T_{\int \phi}$-contraction with constant
$\alpha \in (0, 1)$* with respect to $T : X \to Y$ and positive integral kernel $\phi$ if
$\int_0^{d(T(fx), T(fy))} \phi(t)\,dt \le \alpha \int_0^{d(Tx, Ty)} \phi(t)\,dt$ for all
$x, y \in X$ (`main.tex`, Definition 2.1). -/
def IsTIntegralContractionWith (φ : ℝ → ℝ) (α : ℝ) (T : X → Y) (f : X → X) : Prop :=
  0 < α ∧ α < 1 ∧ IsPositiveIntegralKernel φ ∧
    ∀ x y : X, (∫ t in (0 : ℝ)..dist (T (f x)) (T (f y)), φ t) ≤
      α * ∫ t in (0 : ℝ)..dist (T x) (T y), φ t

/-- Unfolding identity for `IsTIntegralContractionWith`. -/
lemma isTIntegralContractionWith_def (φ : ℝ → ℝ) (α : ℝ) (T : X → Y) (f : X → X) :
    IsTIntegralContractionWith φ α T f =
      (0 < α ∧ α < 1 ∧ IsPositiveIntegralKernel φ ∧
        ∀ x y : X, (∫ t in (0 : ℝ)..dist (T (f x)) (T (f y)), φ t) ≤
          α * ∫ t in (0 : ℝ)..dist (T x) (T y), φ t) :=
  rfl

/-- Unfolding characterization of `IsTIntegralContractionWith`. -/
@[grind =]
lemma isTIntegralContractionWith_iff {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X} :
    IsTIntegralContractionWith φ α T f ↔
      0 < α ∧ α < 1 ∧ IsPositiveIntegralKernel φ ∧
        ∀ x y : X, (∫ t in (0 : ℝ)..dist (T (f x)) (T (f y)), φ t) ≤
          α * ∫ t in (0 : ℝ)..dist (T x) (T y), φ t :=
  Iff.rfl

/-- A self-mapping $f : X \to X$ is a *$T_{\int \phi}$-contraction* if there exists
$\alpha \in (0, 1)$ witnessing `IsTIntegralContractionWith φ α T f` (`main.tex`, Definition 2.1). -/
def IsTIntegralContraction (φ : ℝ → ℝ) (T : X → Y) (f : X → X) : Prop :=
  ∃ α : ℝ, IsTIntegralContractionWith φ α T f

/-- Unfolding identity for `IsTIntegralContraction`. -/
lemma isTIntegralContraction_def (φ : ℝ → ℝ) (T : X → Y) (f : X → X) :
    IsTIntegralContraction φ T f = ∃ α : ℝ, IsTIntegralContractionWith φ α T f :=
  rfl

/-- Unfolding characterization of `IsTIntegralContraction`. -/
@[grind =]
lemma isTIntegralContraction_iff {φ : ℝ → ℝ} {T : X → Y} {f : X → X} :
    IsTIntegralContraction φ T f ↔ ∃ α : ℝ, IsTIntegralContractionWith φ α T f :=
  Iff.rfl

namespace IsTIntegralContractionWith

/-- Strict positivity $0 < \alpha$ of the contraction constant. -/
lemma alpha_pos {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}
    (h : IsTIntegralContractionWith φ α T f) : 0 < α :=
  h.1

/-- Nonnegativity $0 \le \alpha$ of the contraction constant. -/
lemma alpha_nonneg {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}
    (h : IsTIntegralContractionWith φ α T f) : 0 ≤ α :=
  h.1.le

/-- Strict upper bound $\alpha < 1$ on the contraction constant. -/
lemma alpha_lt_one {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}
    (h : IsTIntegralContractionWith φ α T f) : α < 1 :=
  h.2.1

/-- Positive integral kernel witness in `IsTIntegralContractionWith`. -/
lemma isPositiveIntegralKernel {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}
    (h : IsTIntegralContractionWith φ α T f) : IsPositiveIntegralKernel φ :=
  h.2.2.1

/-- Pointwise integral contraction inequality in `IsTIntegralContractionWith`. -/
lemma integral_dist_le {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}
    (h : IsTIntegralContractionWith φ α T f) (x y : X) :
    (∫ t in (0 : ℝ)..dist (T (f x)) (T (f y)), φ t) ≤
      α * ∫ t in (0 : ℝ)..dist (T x) (T y), φ t :=
  h.2.2.2 x y

/-- Existential witness `IsTIntegralContraction φ T f` from `IsTIntegralContractionWith φ α T f`. -/
lemma isTIntegralContraction {φ : ℝ → ℝ} {α : ℝ} {T : X → Y} {f : X → X}
    (h : IsTIntegralContractionWith φ α T f) : IsTIntegralContraction φ T f :=
  ⟨α, h⟩

end IsTIntegralContractionWith

section Remark22

variable {Z : Type*} [PseudoMetricSpace Z]

/-- When $T = \mathrm{id}$ and $\phi \equiv 1$, `IsTIntegralContractionWith (fun _ ↦ 1) α id f` is
equivalent to the ordinary $\alpha$-contraction condition with $\alpha \in (0, 1)$
(`main.tex`, Remark 2.2). -/
theorem isTIntegralContractionWith_id_const_one_iff {α : ℝ} {f : Z → Z} :
    IsTIntegralContractionWith (fun _ ↦ (1 : ℝ)) α (id : Z → Z) f ↔
      0 < α ∧ α < 1 ∧ ∀ x y : Z, dist (f x) (f y) ≤ α * dist x y := by
  simp [isTIntegralContractionWith_iff, isPositiveIntegralKernel_const_one]

/-- When $T = \mathrm{id}$ and $\phi \equiv 1$, `IsTIntegralContraction (fun _ ↦ 1) id f` is
equivalent to $f$ being a Banach contraction with constant $\alpha \in (0, 1)$
(`main.tex`, Remark 2.2). -/
@[simp]
theorem isTIntegralContraction_id_const_one_iff {f : Z → Z} :
    IsTIntegralContraction (fun _ ↦ (1 : ℝ)) (id : Z → Z) f ↔
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ x y : Z, dist (f x) (f y) ≤ α * dist x y := by
  simp [isTIntegralContraction_iff, isTIntegralContractionWith_id_const_one_iff]

/-- When $T = \mathrm{id}$, `IsTIntegralContractionWith φ α id f` specializes to Branciari's
$\int \phi$-contraction condition with $\alpha \in (0, 1)$ (`main.tex`, Remark 2.2). -/
@[simp]
theorem isTIntegralContractionWith_id_iff {φ : ℝ → ℝ} {α : ℝ} {f : Z → Z} :
    IsTIntegralContractionWith φ α (id : Z → Z) f ↔
      0 < α ∧ IsBranciariContraction φ α f := by
  rw [isTIntegralContractionWith_iff, isBranciariContraction_iff]
  exact ⟨fun ⟨h₀, h₁, hφ, hf⟩ ↦ ⟨h₀, h₀.le, h₁, hφ, hf⟩,
    fun ⟨h₀, _, h₁, hφ, hf⟩ ↦ ⟨h₀, h₁, hφ, hf⟩⟩

/-- Every $\mathrm{id}_{\int \phi}$-contraction is a Branciari integral-type contraction
(`main.tex`, Remark 2.2). -/
theorem IsTIntegralContraction.isBranciariContraction_of_id {φ : ℝ → ℝ} {f : Z → Z}
    (h : IsTIntegralContraction φ (id : Z → Z) f) :
    ∃ α : ℝ, 0 < α ∧ IsBranciariContraction φ α f := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α, isTIntegralContractionWith_id_iff.mp hα⟩

end Remark22

end TIntegralContraction

end Papers.arxiv_0903_1569
