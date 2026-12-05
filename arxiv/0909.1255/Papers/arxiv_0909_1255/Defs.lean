module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José R. Morales and Edixon Rojas,
   "T-Zamfirescu and T-weak contraction mappings on cone metric spaces", arXiv:0909.1255v1,
   https://arxiv.org/abs/0909.1255 (Notas de Matemática 5(1) (2009), 64–71). Original paper
   copyright (c) 2009 José R. Morales and Edixon Rojas, licensed under Creative Commons
   Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Instances
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.SequentialMaps
public import PaperLib.Topology.FixedPoint.ClassicalContraction

/-!
# $T$-Banach, $T$-Kannan, $T$-Chatterjea, $T$-Zamfirescu, and $T$-Weak Contractions

Section 2 note and Section 3 contraction classes, operator inequalities, dual characterizations,
classical metric specializations, and hierarchy inclusions for Morales and Rojas, *"T-Zamfirescu
and T-weak contraction mappings on cone metric spaces"* (`arXiv:0909.1255v1`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-0909.1255»`.

- `Papers.«arxiv-0909.1255».not_exists_coneLt_zero_and_eq_zero_iff`: inconsistency of replacing
  `0 ≤_P d(x, y)` by strict `0 <_P d(x, y)` alongside `d(x, y) = 0 ↔ x = y` on any nonempty space.
- `Papers.«arxiv-0909.1255».IsTBContractionWith`, `Papers.«arxiv-0909.1255».IsTBContraction`,
  `Papers.«arxiv-0909.1255».IsTKContractionWith`, `Papers.«arxiv-0909.1255».IsTKContraction`,
  `Papers.«arxiv-0909.1255».IsTCContractionWith`, `Papers.«arxiv-0909.1255».IsTCContraction`:
  $T$-Banach, $T$-Kannan, and $T$-Chatterjea contractions on cone metric spaces and their
  $T = \mathrm{id}$ metric equivalences.
- `Papers.«arxiv-0909.1255».IsTKContractionWith.coneLe_add_map`: derivation of the symmetric
  $T$-Kannan bound $d(TSx, TSy) \le_P b(d(Tx, TSx) + d(Ty, TSy))$ from the literal formula
  $d(TSx, TSy) \le_P b(d(Tx, TSx) + d(y, TSy))$ via closedness of the cone $P$.
- `Papers.«arxiv-0909.1255».IsTZamfirescuWith`, `Papers.«arxiv-0909.1255».IsTZamfirescu`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_coneLe_add_two_mul_left`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_coneLe_add_two_mul_right`: $T$-Zamfirescu
  mappings and their unified $\delta$-estimates.
- `Papers.«arxiv-0909.1255».IsTWeakContractionWith`, `Papers.«arxiv-0909.1255».IsTWeakContraction`,
  `Papers.«arxiv-0909.1255».isTWeakContractionWith_iff_dual`,
  `Papers.«arxiv-0909.1255».IsTBContraction.isTWeakContraction`,
  `Papers.«arxiv-0909.1255».IsTKContraction.isTWeakContraction`,
  `Papers.«arxiv-0909.1255».IsTCContraction.isTWeakContraction`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.isTWeakContraction`: $T$-weak contractions, dual
  symmetry equivalence, Berinde specialization, and inclusion of $TB$-, $TK$-, $TC$-, and
  $TZ$-mappings.

## Source correspondence

- Source file: `main.tex` (`arXiv:0909.1255v1`)
- Definition 2.3(d1) (`main.tex:139-147`): `ConeMetric.IsConeMetric` (repaired `0 ≤_P d(x, y)`),
  `Papers.«arxiv-0909.1255».not_exists_coneLt_zero_and_eq_zero_iff`
- Definition 3.1 (`main.tex:193-216`): `Papers.«arxiv-0909.1255».IsTBContractionWith`,
  `Papers.«arxiv-0909.1255».IsTBContraction`, `Papers.«arxiv-0909.1255».IsTKContractionWith`,
  `Papers.«arxiv-0909.1255».IsTKContraction`, `Papers.«arxiv-0909.1255».IsTCContractionWith`,
  `Papers.«arxiv-0909.1255».IsTCContraction`,
  `Papers.«arxiv-0909.1255».isTBContractionWith_dist_id_iff`,
  `Papers.«arxiv-0909.1255».isTKContractionWith_dist_id_iff`,
  `Papers.«arxiv-0909.1255».isTCContractionWith_dist_id_iff`,
  `Papers.«arxiv-0909.1255».IsTKContractionWith.coneLe_add_map`
- Definition 3.2 (`main.tex:221-233`): `Papers.«arxiv-0909.1255».IsTZamfirescuWith`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu`,
  `Papers.«arxiv-0909.1255».isTZamfirescuWith_dist_id_iff`
- Lemma 3.1 (`main.tex:234-270`):
  `Papers.«arxiv-0909.1255».IsTZamfirescuWith.coneLe_add_two_mul_left`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_coneLe_add_two_mul_left`
- Remark 1 (`main.tex:272-278`):
  `Papers.«arxiv-0909.1255».IsTZamfirescuWith.coneLe_add_two_mul_right`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_coneLe_add_two_mul_right`
- Definition 3.3 & Dual Condition (`main.tex:379-395`):
  `Papers.«arxiv-0909.1255».IsTWeakContractionWith`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction`,
  `Papers.«arxiv-0909.1255».isTWeakContractionWith_dist_id_iff`,
  `Papers.«arxiv-0909.1255».isTWeakContractionWith_iff_dual`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_coneLe_dual`
- Proposition 3.3 (`main.tex:398-409`):
  `Papers.«arxiv-0909.1255».IsTBContraction.isTWeakContraction`,
  `Papers.«arxiv-0909.1255».IsTKContraction.isTWeakContraction`,
  `Papers.«arxiv-0909.1255».IsTCContraction.isTWeakContraction`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.isTWeakContraction`

## Formalization Notes

In Definition 2.3(d1) (`main.tex:142`), writing strict $0 < d(x, y)$ (where $x < y$ is defined in
Definition 2.1 as $x \le y$ and $x \neq y$) for all $x, y \in M$ is inconsistent with
$d(x, x) = 0$ on any nonempty set $M$
(`Papers.«arxiv-0909.1255».not_exists_coneLt_zero_and_eq_zero_iff`); all results use the standard
cone metric axiom $0 \le_P d(x, y)$ (`ConeMetric.IsConeMetric`). See
`Papers/arxiv-0909.1255/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_0909_1255

open Filter Set PaperLib.ConeMetric
open scoped Topology

/-! ### Section 2 Note on Strict Order in Axiom (d1) -/

/-- On any nonempty set $M$, no map $d : M \times M \to E$ can simultaneously satisfy
$0 <_P d(x, y)$ for all $x, y \in M$ and $d(x, y) = 0 \iff x = y$, since $y = x$ forces both
$0 \neq d(x, x)$ and $d(x, x) = 0$. -/
theorem not_exists_coneLt_zero_and_eq_zero_iff {M E : Type*} [Nonempty M] [AddCommGroup E]
    (P : Set E) :
    ¬ ∃ d : M → M → E, (∀ x y : M, coneLt P 0 (d x y)) ∧ (∀ x y : M, d x y = 0 ↔ x = y) := by
  rintro ⟨d, hlt, heq⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  exact (hlt x x).2 ((heq x x).mpr rfl).symm

/-! ### Contraction Classes on Cone Metric Spaces -/

section ContractionDefs

variable {M E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A self-mapping $S : M \to M$ is a *$T$-Banach contraction* (`TB`-contraction) with constant
$a$ with respect to $(P, d, T)$ if $a \in [0, 1)$ and $d(TSx, TSy) \le_P a \, d(Tx, Ty)$ for all
$x, y \in M$. -/
@[expose] def IsTBContractionWith (P : Set E) (d : M → M → E) (a : ℝ) (T S : M → M) : Prop :=
  0 ≤ a ∧ a < 1 ∧ ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (a • d (T x) (T y))

lemma isTBContractionWith_def (P : Set E) (d : M → M → E) (a : ℝ) (T S : M → M) :
    IsTBContractionWith P d a T S =
      (0 ≤ a ∧ a < 1 ∧ ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (a • d (T x) (T y))) := rfl

@[grind =]
lemma isTBContractionWith_iff {P : Set E} {d : M → M → E} {a : ℝ} {T S : M → M} :
    IsTBContractionWith P d a T S ↔
      0 ≤ a ∧ a < 1 ∧ ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (a • d (T x) (T y)) :=
  Iff.rfl

/-- Existential predicate asserting that $S : M \to M$ is a *$T$-Banach contraction* for some
constant $a \in [0, 1)$. -/
@[expose] def IsTBContraction (P : Set E) (d : M → M → E) (T S : M → M) : Prop :=
  ∃ a : ℝ, IsTBContractionWith P d a T S

lemma isTBContraction_def (P : Set E) (d : M → M → E) (T S : M → M) :
    IsTBContraction P d T S = (∃ a : ℝ, IsTBContractionWith P d a T S) := rfl

@[grind =]
lemma isTBContraction_iff {P : Set E} {d : M → M → E} {T S : M → M} :
    IsTBContraction P d T S ↔ ∃ a : ℝ, IsTBContractionWith P d a T S := Iff.rfl

/-- A self-mapping $S : M \to M$ is a *$T$-Kannan contraction* (`TK`-contraction) with constant
$b$ with respect to $(P, d, T)$ if $b \in [0, 1/2)$ and
$d(TSx, TSy) \le_P b \bigl(d(Tx, TSx) + d(y, TSy)\bigr)$ for all $x, y \in M$. -/
@[expose] def IsTKContractionWith (P : Set E) (d : M → M → E) (b : ℝ) (T S : M → M) : Prop :=
  0 ≤ b ∧ b < 1 / 2 ∧
    ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (b • (d (T x) (T (S x)) + d y (T (S y))))

lemma isTKContractionWith_def (P : Set E) (d : M → M → E) (b : ℝ) (T S : M → M) :
    IsTKContractionWith P d b T S =
      (0 ≤ b ∧ b < 1 / 2 ∧
        ∀ x y : M, coneLe P (d (T (S x)) (T (S y)))
          (b • (d (T x) (T (S x)) + d y (T (S y))))) := rfl

@[grind =]
lemma isTKContractionWith_iff {P : Set E} {d : M → M → E} {b : ℝ} {T S : M → M} :
    IsTKContractionWith P d b T S ↔
      0 ≤ b ∧ b < 1 / 2 ∧
        ∀ x y : M, coneLe P (d (T (S x)) (T (S y)))
          (b • (d (T x) (T (S x)) + d y (T (S y)))) :=
  Iff.rfl

/-- Existential predicate asserting that $S : M \to M$ is a *$T$-Kannan contraction* for some
constant $b \in [0, 1/2)$. -/
@[expose] def IsTKContraction (P : Set E) (d : M → M → E) (T S : M → M) : Prop :=
  ∃ b : ℝ, IsTKContractionWith P d b T S

lemma isTKContraction_def (P : Set E) (d : M → M → E) (T S : M → M) :
    IsTKContraction P d T S = (∃ b : ℝ, IsTKContractionWith P d b T S) := rfl

@[grind =]
lemma isTKContraction_iff {P : Set E} {d : M → M → E} {T S : M → M} :
    IsTKContraction P d T S ↔ ∃ b : ℝ, IsTKContractionWith P d b T S := Iff.rfl

/-- A self-mapping $S : M \to M$ is a *$T$-Chatterjea contraction* (`TC`-contraction) with constant
$c$ with respect to $(P, d, T)$ if $c \in [0, 1/2)$ and
$d(TSx, TSy) \le_P c \bigl(d(Tx, TSy) + d(Ty, TSx)\bigr)$ for all $x, y \in M$. -/
@[expose] def IsTCContractionWith (P : Set E) (d : M → M → E) (c : ℝ) (T S : M → M) : Prop :=
  0 ≤ c ∧ c < 1 / 2 ∧
    ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (c • (d (T x) (T (S y)) + d (T y) (T (S x))))

lemma isTCContractionWith_def (P : Set E) (d : M → M → E) (c : ℝ) (T S : M → M) :
    IsTCContractionWith P d c T S =
      (0 ≤ c ∧ c < 1 / 2 ∧
        ∀ x y : M, coneLe P (d (T (S x)) (T (S y)))
          (c • (d (T x) (T (S y)) + d (T y) (T (S x))))) := rfl

@[grind =]
lemma isTCContractionWith_iff {P : Set E} {d : M → M → E} {c : ℝ} {T S : M → M} :
    IsTCContractionWith P d c T S ↔
      0 ≤ c ∧ c < 1 / 2 ∧
        ∀ x y : M, coneLe P (d (T (S x)) (T (S y)))
          (c • (d (T x) (T (S y)) + d (T y) (T (S x)))) :=
  Iff.rfl

/-- Existential predicate asserting that $S : M \to M$ is a *$T$-Chatterjea contraction* for some
constant $c \in [0, 1/2)$. -/
@[expose] def IsTCContraction (P : Set E) (d : M → M → E) (T S : M → M) : Prop :=
  ∃ c : ℝ, IsTCContractionWith P d c T S

lemma isTCContraction_def (P : Set E) (d : M → M → E) (T S : M → M) :
    IsTCContraction P d T S = (∃ c : ℝ, IsTCContractionWith P d c T S) := rfl

@[grind =]
lemma isTCContraction_iff {P : Set E} {d : M → M → E} {T S : M → M} :
    IsTCContraction P d T S ↔ ∃ c : ℝ, IsTCContractionWith P d c T S := Iff.rfl

/-- A self-mapping $S : M \to M$ is a *$T$-Zamfirescu mapping* (`TZ`-mapping) with parameters
$(a, b, c)$ with respect to $(P, d, T)$ if $0 \le a < 1$, $0 \le b < 1/2$, $0 \le c < 1/2$, and
for every pair $x, y \in M$ at least one of the conditions $(TZ_1)$, $(TZ_2)$, or $(TZ_3)$ holds. -/
@[expose] def IsTZamfirescuWith (P : Set E) (d : M → M → E) (a b c : ℝ) (T S : M → M) : Prop :=
  0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 / 2 ∧ 0 ≤ c ∧ c < 1 / 2 ∧
    ∀ x y : M,
      coneLe P (d (T (S x)) (T (S y))) (a • d (T x) (T y)) ∨
      coneLe P (d (T (S x)) (T (S y))) (b • (d (T x) (T (S x)) + d (T y) (T (S y)))) ∨
      coneLe P (d (T (S x)) (T (S y))) (c • (d (T x) (T (S y)) + d (T y) (T (S x))))

lemma isTZamfirescuWith_def (P : Set E) (d : M → M → E) (a b c : ℝ) (T S : M → M) :
    IsTZamfirescuWith P d a b c T S =
      (0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 / 2 ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ x y : M,
          coneLe P (d (T (S x)) (T (S y))) (a • d (T x) (T y)) ∨
          coneLe P (d (T (S x)) (T (S y))) (b • (d (T x) (T (S x)) + d (T y) (T (S y)))) ∨
          coneLe P (d (T (S x)) (T (S y))) (c • (d (T x) (T (S y)) + d (T y) (T (S x))))) := rfl

@[grind =]
lemma isTZamfirescuWith_iff {P : Set E} {d : M → M → E} {a b c : ℝ} {T S : M → M} :
    IsTZamfirescuWith P d a b c T S ↔
      0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 / 2 ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ x y : M,
          coneLe P (d (T (S x)) (T (S y))) (a • d (T x) (T y)) ∨
          coneLe P (d (T (S x)) (T (S y))) (b • (d (T x) (T (S x)) + d (T y) (T (S y)))) ∨
          coneLe P (d (T (S x)) (T (S y))) (c • (d (T x) (T (S y)) + d (T y) (T (S x)))) :=
  Iff.rfl

/-- Existential predicate asserting that $S : M \to M$ is a *$T$-Zamfirescu mapping* for some
parameters $a \in [0, 1)$ and $b, c \in [0, 1/2)$. -/
@[expose] def IsTZamfirescu (P : Set E) (d : M → M → E) (T S : M → M) : Prop :=
  ∃ a b c : ℝ, IsTZamfirescuWith P d a b c T S

lemma isTZamfirescu_def (P : Set E) (d : M → M → E) (T S : M → M) :
    IsTZamfirescu P d T S = (∃ a b c : ℝ, IsTZamfirescuWith P d a b c T S) := rfl

@[grind =]
lemma isTZamfirescu_iff {P : Set E} {d : M → M → E} {T S : M → M} :
    IsTZamfirescu P d T S ↔ ∃ a b c : ℝ, IsTZamfirescuWith P d a b c T S := Iff.rfl

/-- A self-mapping $S : M \to M$ is a *$T$-weak contraction* (`TW`-contraction) with parameters
$(\delta, L)$ with respect to $(P, d, T)$ if $\delta \in (0, 1)$, $L \ge 0$, and
$d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + L \, d(Ty, TSx)$ for all $x, y \in M$. -/
@[expose] def IsTWeakContractionWith (P : Set E) (d : M → M → E) (δ L : ℝ) (T S : M → M) : Prop :=
  0 < δ ∧ δ < 1 ∧ 0 ≤ L ∧
    ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + L • d (T y) (T (S x)))

lemma isTWeakContractionWith_def (P : Set E) (d : M → M → E) (δ L : ℝ) (T S : M → M) :
    IsTWeakContractionWith P d δ L T S =
      (0 < δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : M,
          coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + L • d (T y) (T (S x)))) := rfl

@[grind =]
lemma isTWeakContractionWith_iff {P : Set E} {d : M → M → E} {δ L : ℝ} {T S : M → M} :
    IsTWeakContractionWith P d δ L T S ↔
      0 < δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : M,
          coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + L • d (T y) (T (S x))) :=
  Iff.rfl

/-- Existential predicate asserting that $S : M \to M$ is a *$T$-weak contraction* for some
$\delta \in (0, 1)$ and $L \ge 0$. -/
@[expose] def IsTWeakContraction (P : Set E) (d : M → M → E) (T S : M → M) : Prop :=
  ∃ δ L : ℝ, IsTWeakContractionWith P d δ L T S

lemma isTWeakContraction_def (P : Set E) (d : M → M → E) (T S : M → M) :
    IsTWeakContraction P d T S = (∃ δ L : ℝ, IsTWeakContractionWith P d δ L T S) := rfl

@[grind =]
lemma isTWeakContraction_iff {P : Set E} {d : M → M → E} {T S : M → M} :
    IsTWeakContraction P d T S ↔ ∃ δ L : ℝ, IsTWeakContractionWith P d δ L T S := Iff.rfl

end ContractionDefs

/-! ### Classical Metric Specializations at $T = \mathrm{id}$ and $E = \mathbb{R}$ -/

section ClassicalSpecializations

variable {M : Type*} [PseudoMetricSpace M]

/-- At $T = \mathrm{id}$ over $(\mathbb{R}, [0, \infty))$, `IsTBContractionWith` reduces to the
classical Banach $a$-contraction condition $d(Sx, Sy) \le a \, d(x, y)$. -/
theorem isTBContractionWith_dist_id_iff {a : ℝ} {S : M → M} :
    IsTBContractionWith (Set.Ici (0 : ℝ)) (dist : M → M → ℝ) a id S ↔
      0 ≤ a ∧ a < 1 ∧ ∀ x y : M, dist (S x) (S y) ≤ a * dist x y := by
  simp [isTBContractionWith_iff, sub_nonneg]

/-- At $T = \mathrm{id}$ over $(\mathbb{R}, [0, \infty))$, `IsTKContractionWith` coincides with
Kannan's contraction predicate `IsKannanContraction`. -/
theorem isTKContractionWith_dist_id_iff {b : ℝ} {S : M → M} :
    IsTKContractionWith (Set.Ici (0 : ℝ)) (dist : M → M → ℝ) b id S ↔ IsKannanContraction b S := by
  simp [isTKContractionWith_iff, isKannanContraction_iff, sub_nonneg]

/-- At $T = \mathrm{id}$ over $(\mathbb{R}, [0, \infty))$, `IsTCContractionWith` coincides with
Chatterjea's contraction predicate `IsChatterjeaContraction`. -/
theorem isTCContractionWith_dist_id_iff {c : ℝ} {S : M → M} :
    IsTCContractionWith (Set.Ici (0 : ℝ)) (dist : M → M → ℝ) c id S ↔
      IsChatterjeaContraction c S := by
  simp [isTCContractionWith_iff, isChatterjeaContraction_iff, sub_nonneg]

/-- At $T = \mathrm{id}$ over $(\mathbb{R}, [0, \infty))$, `IsTZamfirescuWith` reduces to
Zamfirescu's pointwise disjunctive metric contraction condition. -/
theorem isTZamfirescuWith_dist_id_iff {a b c : ℝ} {S : M → M} :
    IsTZamfirescuWith (Set.Ici (0 : ℝ)) (dist : M → M → ℝ) a b c id S ↔
      0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 / 2 ∧ 0 ≤ c ∧ c < 1 / 2 ∧
        ∀ x y : M,
          dist (S x) (S y) ≤ a * dist x y ∨
          dist (S x) (S y) ≤ b * (dist x (S x) + dist y (S y)) ∨
          dist (S x) (S y) ≤ c * (dist x (S y) + dist y (S x)) := by
  simp [isTZamfirescuWith_iff, sub_nonneg]

/-- At $T = \mathrm{id}$ over $(\mathbb{R}, [0, \infty))$ with $\delta > 0$,
`IsTWeakContractionWith` coincides with Berinde's almost contraction predicate
`IsAlmostContraction δ L S` together with $0 < \delta$. -/
theorem isTWeakContractionWith_dist_id_iff {δ L : ℝ} {S : M → M} :
    IsTWeakContractionWith (Set.Ici (0 : ℝ)) (dist : M → M → ℝ) δ L id S ↔
      0 < δ ∧ IsAlmostContraction δ L S := by
  rw [isTWeakContractionWith_iff, isAlmostContraction_iff]
  constructor
  · rintro ⟨hδ0, hδ1, hL, h⟩
    exact ⟨hδ0, hδ0.le, hδ1, hL, fun x y ↦ by simpa [sub_nonneg] using h x y⟩
  · rintro ⟨hδ0, _, hδ1, hL, h⟩
    exact ⟨hδ0, hδ1, hL, fun x y ↦ by simpa [sub_nonneg] using h x y⟩

end ClassicalSpecializations

/-! ### Dual $T$-Weak Contraction Symmetry, $\delta$-Inequalities, and Class Inclusions -/

section DualSymmetry

variable {M E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E} {d : M → M → E}

/-- By symmetry of the cone metric $d$, the $T$-weak contraction inequality
$d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + L \, d(Ty, TSx)$ for all $x, y \in M$ is equivalent to
the dual inequality $d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + L \, d(Tx, TSy)$ for all
$x, y \in M$. -/
theorem isTWeakContractionWith_iff_dual (hd : IsConeMetric P d) {δ L : ℝ} {T S : M → M} :
    IsTWeakContractionWith P d δ L T S ↔
      0 < δ ∧ δ < 1 ∧ 0 ≤ L ∧
        ∀ x y : M,
          coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + L • d (T x) (T (S y))) := by
  rw [isTWeakContractionWith_iff]
  refine and_congr_right' (and_congr_right' (and_congr_right' ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩))
  · have hyx := h y x
    rwa [hd.symm (T (S y)) (T (S x)), hd.symm (T y) (T x)] at hyx
  · have hyx := h y x
    rwa [hd.symm (T (S y)) (T (S x)), hd.symm (T y) (T x)] at hyx

/-- Every $T$-weak contraction satisfies the dual estimate
$d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + L \, d(Tx, TSy)$ for some $\delta \in (0, 1)$ and
$L \ge 0$. -/
theorem IsTWeakContraction.exists_coneLe_dual (hd : IsConeMetric P d) {T S : M → M}
    (h : IsTWeakContraction P d T S) :
    ∃ δ L : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ L ∧
      ∀ x y : M, coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + L • d (T x) (T (S y))) := by
  obtain ⟨δ, L, hδL⟩ := h
  exact ⟨δ, L, (isTWeakContractionWith_iff_dual hd).mp hδL⟩

end DualSymmetry

section OperatorEstimatesAndHierarchy

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : M → M → E}

private lemma coneLe_inv_one_sub_of_add_smul_self (hP : IsCone P) {b : ℝ} (hb : b < 1) {u w : E}
    (h : coneLe P u (w + b • u)) : coneLe P u ((1 - b)⁻¹ • w) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb
  have hsub : coneLe P ((1 - b) • u) w := by
    rw [coneLe_iff] at h ⊢
    convert h using 1
    module
  have hmul := hP.coneLe_smul (inv_nonneg.mpr h1b.le) hsub
  rwa [inv_smul_smul₀ h1b.ne'] at hmul

private lemma coneLe_mono_smul_of_mem (hP : IsCone P) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {v : E}
    (hv : v ∈ P) : coneLe P (r₁ • v) (r₂ • v) := by
  rw [coneLe_iff, ← sub_smul]
  exact hP.smul_mem (sub_nonneg.mpr hr) hv

/-- Every $T$-Kannan contraction satisfying $d(TSx, TSy) \le_P b(d(Tx, TSx) + d(y, TSy))$ with
$b \in [0, 1/2)$ over a cone $P$ also satisfies the symmetric $T$-Kannan bound
$d(TSx, TSy) \le_P b(d(Tx, TSx) + d(Ty, TSy))$ (`(TZ₂)`). -/
theorem IsTKContractionWith.coneLe_add_map (hP : IsCone P) (hd : IsConeMetric P d) {b : ℝ}
    {T S : M → M} (hS : IsTKContractionWith P d b T S) (x y : M) :
    coneLe P (d (T (S x)) (T (S y))) (b • (d (T x) (T (S x)) + d (T y) (T (S y)))) := by
  obtain ⟨hb0, hb2, hTK⟩ := hS
  have hb1 : b < 1 := by linarith
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  let q : ℝ := b / (1 - b)
  have hq0 : 0 ≤ q := div_nonneg hb0 h1b.le
  have hq1 : q < 1 := (div_lt_one h1b).mpr (by linarith)
  let r : ℝ := q ^ 2
  have hr0 : 0 ≤ r := sq_nonneg q
  have hr1 : r < 1 := pow_lt_one₀ hq0 hq1 (by decide)
  let u : M → M := fun z ↦ T (S z)
  let Φ : M → M := fun z ↦ u (S z)
  have hstep1 : ∀ z : M, coneLe P (d (u z) (Φ z)) (q • d z (u z)) := fun z ↦ by
    have h1 := hTK (S z) z
    rw [hd.symm (T (S (S z))) (T (S z)), smul_add, add_comm] at h1
    have h2 := coneLe_inv_one_sub_of_add_smul_self hP hb1 h1
    rwa [smul_smul, inv_mul_eq_div] at h2
  have hstep2 : ∀ z : M, coneLe P (d (Φ z) (u (Φ z))) (r • d z (u z)) := fun z ↦ by
    have h1 := hTK (S z) (Φ z)
    rw [smul_add] at h1
    have h2 := coneLe_inv_one_sub_of_add_smul_self hP hb1 h1
    rw [smul_smul, inv_mul_eq_div] at h2
    have h3 := hP.coneLe_smul hq0 (hstep1 z)
    rw [smul_smul, ← sq] at h3
    exact hP.coneLe_trans h2 h3
  have hiter : ∀ n : ℕ, coneLe P (d (Φ^[n] x) (u (Φ^[n] x))) ((r ^ n) • d x (u x)) := by
    intro n
    induction n with
    | zero => simp [hP.zero_mem]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hnext := hstep2 (Φ^[n] x)
      have hscale := hP.coneLe_smul hr0 ih
      rw [smul_smul, ← pow_succ'] at hscale
      exact hP.coneLe_trans hnext hscale
  have hmem_n : ∀ n : ℕ,
      (b • (d (T x) (u x) + d (T y) (u y)) - d (u x) (u y)) +
        ((2 * b) * r ^ n) • d x (u x) ∈ P := fun n ↦ by
    let zn := Φ^[n] x
    have hx_zn := hTK x zn
    have hy_zn := hTK y zn
    have htri := hd.triangle (u x) (u y) (u zn)
    rw [hd.symm (u zn) (u y)] at htri
    have hsum := hP.coneLe_trans htri (hP.coneLe_add_add hx_zn hy_zn)
    have hdecay := hP.coneLe_smul (mul_nonneg zero_le_two hb0) (hiter n)
    rw [smul_smul] at hdecay
    have hcomb : coneLe P (d (u x) (u y))
        (b • (d (T x) (u x) + d (T y) (u y)) + ((2 * b) * r ^ n) • d x (u x)) := by
      refine hP.coneLe_trans hsum ?_
      have hrew : b • (d (T x) (u x) + d zn (u zn)) + b • (d (T y) (u y) + d zn (u zn)) =
          b • (d (T x) (u x) + d (T y) (u y)) + (2 * b) • d zn (u zn) := by module
      rw [hrew]
      exact hP.coneLe_add_add (hP.coneLe_refl _) hdecay
    rw [coneLe_iff] at hcomb
    convert hcomb using 1
    abel
  have htend : Tendsto (fun n : ℕ ↦
      (b • (d (T x) (u x) + d (T y) (u y)) - d (u x) (u y)) +
        ((2 * b) * r ^ n) • d x (u x))
      atTop (𝓝 (b • (d (T x) (u x) + d (T y) (u y)) - d (u x) (u y))) := by
    have hr_pow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have hsmul0 : Tendsto (fun n : ℕ ↦ ((2 * b) * r ^ n) • d x (u x)) atTop (𝓝 0) := by
      simpa using (hr_pow.const_mul (2 * b)).smul_const (d x (u x))
    simpa using tendsto_const_nhds.add hsmul0
  exact hP.isClosed.mem_of_tendsto htend (Eventually.of_forall hmem_n)

/-- Every $T$-Banach contraction is a $T$-Zamfirescu mapping. -/
theorem IsTBContraction.isTZamfirescu {T S : M → M} (h : IsTBContraction P d T S) :
    IsTZamfirescu P d T S := by
  obtain ⟨a, ha0, ha1, hTB⟩ := h
  exact ⟨a, 0, 0, ha0, ha1, le_rfl, by norm_num, le_rfl, by norm_num, fun x y ↦ Or.inl (hTB x y)⟩

/-- Every $T$-Kannan contraction on a cone metric space is a $T$-Zamfirescu mapping. -/
theorem IsTKContraction.isTZamfirescu (hP : IsCone P) (hd : IsConeMetric P d) {T S : M → M}
    (h : IsTKContraction P d T S) : IsTZamfirescu P d T S := by
  obtain ⟨b, hb⟩ := h
  exact ⟨0, b, 0, le_rfl, zero_lt_one, hb.1, hb.2.1, le_rfl, by norm_num,
    fun x y ↦ Or.inr (Or.inl (hb.coneLe_add_map hP hd x y))⟩

/-- Every $T$-Chatterjea contraction is a $T$-Zamfirescu mapping. -/
theorem IsTCContraction.isTZamfirescu {T S : M → M} (h : IsTCContraction P d T S) :
    IsTZamfirescu P d T S := by
  obtain ⟨c, hc0, hc1, hTC⟩ := h
  exact ⟨0, 0, c, le_rfl, zero_lt_one, le_rfl, by norm_num, hc0, hc1,
    fun x y ↦ Or.inr (Or.inr (hTC x y))⟩

/-- Unified left $\delta$-estimate for a $T$-Zamfirescu mapping with parameters $(a, b, c)$:
for $\delta = \max\bigl\{a, \frac{b}{1 - b}, \frac{c}{1 - c}\bigr\} \in [0, 1)$, every $x, y \in M$
satisfies $d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + 2 \delta \, d(Tx, TSx)$. -/
theorem IsTZamfirescuWith.coneLe_add_two_mul_left (hP : IsCone P) (hd : IsConeMetric P d)
    {a b c : ℝ} {T S : M → M} (hS : IsTZamfirescuWith P d a b c T S) :
    let δ := max a (max (b / (1 - b)) (c / (1 - c)))
    0 ≤ δ ∧ δ < 1 ∧
      ∀ x y : M,
        coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + (2 * δ) • d (T x) (T (S x))) := by
  obtain ⟨ha0, ha1, hb0, hb2, hc0, hc2, hTZ⟩ := hS
  have h1b : 0 < 1 - b := by linarith
  have h1c : 0 < 1 - c := by linarith
  let δ := max a (max (b / (1 - b)) (c / (1 - c)))
  have hδ0 : 0 ≤ δ := ha0.trans (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt ha1
    (max_lt ((div_lt_one h1b).mpr (by linarith)) ((div_lt_one h1c).mpr (by linarith)))
  refine ⟨hδ0, hδ1, fun x y ↦ ?_⟩
  have h_a_le : a ≤ δ := le_max_left _ _
  have h_b_le : b / (1 - b) ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have h_c_le : c / (1 - c) ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  rcases hTZ x y with h1 | h2 | h3
  · have hmono := coneLe_mono_smul_of_mem hP h_a_le (hd.mem_cone (T x) (T y))
    have hnonneg : coneLe P 0 ((2 * δ) • d (T x) (T (S x))) :=
      coneLe_zero_left.mpr (hP.smul_mem (mul_nonneg zero_le_two hδ0) (hd.mem_cone _ _))
    have hadd := hP.coneLe_add_add (hP.coneLe_trans h1 hmono) hnonneg
    simpa using hadd
  · have htri1 := hd.triangle (T y) (T (S y)) (T x)
    rw [hd.symm (T y) (T x)] at htri1
    have htri2 := hd.triangle (T x) (T (S y)) (T (S x))
    have htri := hP.coneLe_trans htri1 (hP.coneLe_add_add (hP.coneLe_refl _) htri2)
    have hsum := hP.coneLe_trans h2
      (hP.coneLe_smul hb0 (hP.coneLe_add_add (hP.coneLe_refl _) htri))
    have hrew : b • (d (T x) (T (S x)) + (d (T x) (T y) +
        (d (T x) (T (S x)) + d (T (S x)) (T (S y))))) =
        (b • d (T x) (T y) + (2 * b) • d (T x) (T (S x))) + b • d (T (S x)) (T (S y)) := by
      module
    rw [hrew] at hsum
    have hinv := coneLe_inv_one_sub_of_add_smul_self hP (by linarith) hsum
    have hrew2 : (1 - b)⁻¹ • (b • d (T x) (T y) + (2 * b) • d (T x) (T (S x))) =
        (b / (1 - b)) • d (T x) (T y) + (2 * (b / (1 - b))) • d (T x) (T (S x)) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hrew2] at hinv
    exact hP.coneLe_trans hinv (hP.coneLe_add_add
      (coneLe_mono_smul_of_mem hP h_b_le (hd.mem_cone _ _))
      (coneLe_mono_smul_of_mem hP (mul_le_mul_of_nonneg_left h_b_le zero_le_two)
        (hd.mem_cone _ _)))
  · have htri1 := hd.triangle (T x) (T (S y)) (T (S x))
    have htri2 := hd.triangle (T y) (T (S x)) (T x)
    rw [hd.symm (T y) (T x)] at htri2
    have hsum := hP.coneLe_trans h3 (hP.coneLe_smul hc0 (hP.coneLe_add_add htri1 htri2))
    have hrew : c • ((d (T x) (T (S x)) + d (T (S x)) (T (S y))) +
        (d (T x) (T y) + d (T x) (T (S x)))) =
        (c • d (T x) (T y) + (2 * c) • d (T x) (T (S x))) + c • d (T (S x)) (T (S y)) := by
      module
    rw [hrew] at hsum
    have hinv := coneLe_inv_one_sub_of_add_smul_self hP (by linarith) hsum
    have hrew2 : (1 - c)⁻¹ • (c • d (T x) (T y) + (2 * c) • d (T x) (T (S x))) =
        (c / (1 - c)) • d (T x) (T y) + (2 * (c / (1 - c))) • d (T x) (T (S x)) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hrew2] at hinv
    exact hP.coneLe_trans hinv (hP.coneLe_add_add
      (coneLe_mono_smul_of_mem hP h_c_le (hd.mem_cone _ _))
      (coneLe_mono_smul_of_mem hP (mul_le_mul_of_nonneg_left h_c_le zero_le_two)
        (hd.mem_cone _ _)))

/-- Existential left $\delta$-estimate for a $T$-Zamfirescu mapping: there exists
$\delta \in [0, 1)$ such that $d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + 2 \delta \, d(Tx, TSx)$ for
all $x, y \in M$. -/
theorem IsTZamfirescu.exists_coneLe_add_two_mul_left (hP : IsCone P) (hd : IsConeMetric P d)
    {T S : M → M} (hS : IsTZamfirescu P d T S) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ x y : M,
        coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + (2 * δ) • d (T x) (T (S x))) := by
  obtain ⟨a, b, c, habc⟩ := hS
  exact ⟨_, habc.coneLe_add_two_mul_left hP hd⟩

/-- Unified right $\delta$-estimate for a $T$-Zamfirescu mapping with parameters $(a, b, c)$:
for $\delta = \max\bigl\{a, \frac{b}{1 - b}, \frac{c}{1 - c}\bigr\} \in [0, 1)$, every $x, y \in M$
satisfies $d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + 2 \delta \, d(Tx, TSy)$. -/
theorem IsTZamfirescuWith.coneLe_add_two_mul_right (hP : IsCone P) (hd : IsConeMetric P d)
    {a b c : ℝ} {T S : M → M} (hS : IsTZamfirescuWith P d a b c T S) :
    let δ := max a (max (b / (1 - b)) (c / (1 - c)))
    0 ≤ δ ∧ δ < 1 ∧
      ∀ x y : M,
        coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + (2 * δ) • d (T x) (T (S y))) := by
  obtain ⟨ha0, ha1, hb0, hb2, hc0, hc2, hTZ⟩ := hS
  have h1b : 0 < 1 - b := by linarith
  have h1c : 0 < 1 - c := by linarith
  let δ := max a (max (b / (1 - b)) (c / (1 - c)))
  have hδ0 : 0 ≤ δ := ha0.trans (le_max_left _ _)
  have hδ1 : δ < 1 := max_lt ha1
    (max_lt ((div_lt_one h1b).mpr (by linarith)) ((div_lt_one h1c).mpr (by linarith)))
  refine ⟨hδ0, hδ1, fun x y ↦ ?_⟩
  have h_a_le : a ≤ δ := le_max_left _ _
  have h_b_le : b / (1 - b) ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have h_c_le : c / (1 - c) ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  rcases hTZ x y with h1 | h2 | h3
  · have hmono := coneLe_mono_smul_of_mem hP h_a_le (hd.mem_cone (T x) (T y))
    have hnonneg : coneLe P 0 ((2 * δ) • d (T x) (T (S y))) :=
      coneLe_zero_left.mpr (hP.smul_mem (mul_nonneg zero_le_two hδ0) (hd.mem_cone _ _))
    have hadd := hP.coneLe_add_add (hP.coneLe_trans h1 hmono) hnonneg
    simpa using hadd
  · have htri1 := hd.triangle (T x) (T (S x)) (T (S y))
    rw [hd.symm (T (S y)) (T (S x))] at htri1
    have htri2 := hd.triangle (T y) (T (S y)) (T x)
    rw [hd.symm (T y) (T x)] at htri2
    have hsum := hP.coneLe_trans h2 (hP.coneLe_smul hb0 (hP.coneLe_add_add htri1 htri2))
    have hrew : b • ((d (T x) (T (S y)) + d (T (S x)) (T (S y))) +
        (d (T x) (T y) + d (T x) (T (S y)))) =
        (b • d (T x) (T y) + (2 * b) • d (T x) (T (S y))) + b • d (T (S x)) (T (S y)) := by
      module
    rw [hrew] at hsum
    have hinv := coneLe_inv_one_sub_of_add_smul_self hP (by linarith) hsum
    have hrew2 : (1 - b)⁻¹ • (b • d (T x) (T y) + (2 * b) • d (T x) (T (S y))) =
        (b / (1 - b)) • d (T x) (T y) + (2 * (b / (1 - b))) • d (T x) (T (S y)) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hrew2] at hinv
    exact hP.coneLe_trans hinv (hP.coneLe_add_add
      (coneLe_mono_smul_of_mem hP h_b_le (hd.mem_cone _ _))
      (coneLe_mono_smul_of_mem hP (mul_le_mul_of_nonneg_left h_b_le zero_le_two)
        (hd.mem_cone _ _)))
  · have htri1 := hd.triangle (T y) (T (S x)) (T x)
    rw [hd.symm (T y) (T x)] at htri1
    have htri2 := hd.triangle (T x) (T (S x)) (T (S y))
    rw [hd.symm (T (S y)) (T (S x))] at htri2
    have htri := hP.coneLe_trans htri1 (hP.coneLe_add_add (hP.coneLe_refl _) htri2)
    have hsum := hP.coneLe_trans h3
      (hP.coneLe_smul hc0 (hP.coneLe_add_add (hP.coneLe_refl _) htri))
    have hrew : c • (d (T x) (T (S y)) + (d (T x) (T y) +
        (d (T x) (T (S y)) + d (T (S x)) (T (S y))))) =
        (c • d (T x) (T y) + (2 * c) • d (T x) (T (S y))) + c • d (T (S x)) (T (S y)) := by
      module
    rw [hrew] at hsum
    have hinv := coneLe_inv_one_sub_of_add_smul_self hP (by linarith) hsum
    have hrew2 : (1 - c)⁻¹ • (c • d (T x) (T y) + (2 * c) • d (T x) (T (S y))) =
        (c / (1 - c)) • d (T x) (T y) + (2 * (c / (1 - c))) • d (T x) (T (S y)) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    rw [hrew2] at hinv
    exact hP.coneLe_trans hinv (hP.coneLe_add_add
      (coneLe_mono_smul_of_mem hP h_c_le (hd.mem_cone _ _))
      (coneLe_mono_smul_of_mem hP (mul_le_mul_of_nonneg_left h_c_le zero_le_two)
        (hd.mem_cone _ _)))

/-- Existential right $\delta$-estimate for a $T$-Zamfirescu mapping: there exists
$\delta \in [0, 1)$ such that $d(TSx, TSy) \le_P \delta \, d(Tx, Ty) + 2 \delta \, d(Tx, TSy)$ for
all $x, y \in M$. -/
theorem IsTZamfirescu.exists_coneLe_add_two_mul_right (hP : IsCone P) (hd : IsConeMetric P d)
    {T S : M → M} (hS : IsTZamfirescu P d T S) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < 1 ∧
      ∀ x y : M,
        coneLe P (d (T (S x)) (T (S y))) (δ • d (T x) (T y) + (2 * δ) • d (T x) (T (S y))) := by
  obtain ⟨a, b, c, habc⟩ := hS
  exact ⟨_, habc.coneLe_add_two_mul_right hP hd⟩

/-- Every $T$-Zamfirescu mapping on a cone metric space is a $T$-weak contraction. -/
theorem IsTZamfirescu.isTWeakContraction (hP : IsCone P) (hd : IsConeMetric P d) {T S : M → M}
    (hS : IsTZamfirescu P d T S) : IsTWeakContraction P d T S := by
  obtain ⟨δ₀, hδ₀, hδ₁, hright⟩ := hS.exists_coneLe_add_two_mul_right hP hd
  let δ : ℝ := max δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num) (le_max_right δ₀ (1 / 2))
  have hδ_lt_one : δ < 1 := max_lt hδ₁ (by norm_num)
  refine ⟨δ, 2 * δ₀, hδ_pos, hδ_lt_one, mul_nonneg zero_le_two hδ₀, ?_⟩
  exact ((isTWeakContractionWith_iff_dual hd).mpr ⟨hδ_pos, hδ_lt_one,
    mul_nonneg zero_le_two hδ₀, fun x y ↦ hP.coneLe_trans (hright x y)
      (hP.coneLe_add_add (coneLe_mono_smul_of_mem hP (le_max_left _ _) (hd.mem_cone _ _))
        (hP.coneLe_refl _))⟩).2.2.2

/-- Every $T$-Banach contraction on a cone metric space is a $T$-weak contraction. -/
theorem IsTBContraction.isTWeakContraction (hP : IsCone P) (hd : IsConeMetric P d) {T S : M → M}
    (hS : IsTBContraction P d T S) : IsTWeakContraction P d T S :=
  hS.isTZamfirescu.isTWeakContraction hP hd

/-- Every $T$-Kannan contraction on a cone metric space is a $T$-weak contraction. -/
theorem IsTKContraction.isTWeakContraction (hP : IsCone P) (hd : IsConeMetric P d) {T S : M → M}
    (hS : IsTKContraction P d T S) : IsTWeakContraction P d T S :=
  (hS.isTZamfirescu hP hd).isTWeakContraction hP hd

/-- Every $T$-Chatterjea contraction on a cone metric space is a $T$-weak contraction. -/
theorem IsTCContraction.isTWeakContraction (hP : IsCone P) (hd : IsConeMetric P d) {T S : M → M}
    (hS : IsTCContraction P d T S) : IsTWeakContraction P d T S :=
  hS.isTZamfirescu.isTWeakContraction hP hd

end OperatorEstimatesAndHierarchy

end Papers.arxiv_0909_1255
