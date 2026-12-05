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

public import Papers.arxiv_0903_1569.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Examples 2.3, 3.4, and 3.5 (Part 1: Kernel & Non-Reduction) (`arXiv:0903.1569v1`)

Formalization of Examples 2.3 and 3.4, together with the metric space, mappings, positive
integral kernel $\phi$, and non-applicability proofs of Theorems 1.1, 1.2, 1.3, and 3.3 in
Example 3.5 of S. Moradi and A. Beiranvand, *"A Fixed-Point Theorem For Mapping Satisfying a
General Contractive Condition Of Integral Type Depended an Another Function"* (`arXiv:0903.1569v1`).

## Main declarations

- `example23T`, `example23F`, `not_exists_contraction_example23F`,
  `isTIntegralContractionWith_example23`: Example 2.3 on $[1, \infty)$ showing $f(x) = 2x$ is a
  $T_{\int 1}$-contraction for $T(x) = \frac{1}{x} + 1$ without being a contraction.
- `log_add_one_mem_ici`, `example34T`, `example34F`, `contractingWith_example34F_one`,
  `not_exists_contraction_example34F`, `isSequentiallyConvergent_example34T`,
  `isTIntegralContractionWith_example34`, `example34_existsUnique_fixedPt`: Example 3.4 on
  $[1, \infty)$ with $T(x) = \ln x + 1$ and $f(x) = k\sqrt{x}$ ($k \ge 1$), verifying unique
  fixed point $x = k^2$ via Theorem 2.5 and sharp non-contraction for $k \ge 2$.
- `example35Set`, `isClosed_example35Set`, `isCompact_example35Set`, `example35F`, `example35T`,
  `example35TF_formula`: the compact complete subspace $X = \{1/n : n \ge 1\} \cup \{0\}$ and the
  mappings $f, T, T \circ f : X \to X$ in Example 3.5.
- `example35RawPhi`, `example35RawPhi_three_neg`, `example35Phi`,
  `integral_example35Phi_eq_rpow_inv`, `isPositiveIntegralKernel_example35Phi`: counterexample
  showing the raw kernel formula is negative at $t = 3 > e$, its nonnegative truncation
  $\phi(t) = \max(\phi_{\mathrm{raw}}(t), 0)$, the antiderivative identity
  $\int_0^\tau \phi(t)\,dt = \tau^{1/\tau}$ for $0 < \tau \le 1$, and `IsPositiveIntegralKernel`.
- `not_isEdelsteinContractive_example35F`, `not_exists_contraction_example35F`,
  `not_isBranciariContraction_example35F`, `not_isTContraction_example35`: proofs that Example 3.5
  cannot be handled by Theorems 1.1, 1.2, 1.3 (Branciari), or 3.3 ($T$-contractions).

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1569v1`, Sections 2–3)
- Example 2.3 (`main.tex:203-209`): `example23T`, `example23F`, `not_exists_contraction_example23F`,
  `isTIntegralContractionWith_example23`
- Example 3.4 (`main.tex:392-401`): `example34T`, `example34F`, `contractingWith_example34F_one`,
  `not_exists_contraction_example34F`, `isSequentiallyConvergent_example34T`,
  `isTIntegralContractionWith_example34`, `example34_existsUnique_fixedPt`
- Example 3.5 setup, kernel, and non-reduction (`main.tex:408-450`): `example35Set`,
  `isClosed_example35Set`, `isCompact_example35Set`, `example35F`, `example35T`,
  `example35TF_formula`, `example35RawPhi`, `example35Phi`, `integral_example35Phi_eq_rpow_inv`,
  `isPositiveIntegralKernel_example35Phi`, `not_isEdelsteinContractive_example35F`,
  `not_exists_contraction_example35F`, `not_isBranciariContraction_example35F`,
  `not_isTContraction_example35`

## Formalization notes

- In Example 3.4 (`main.tex:396-397`), $f(x) = k\sqrt{x}$ on $[1, \infty)$ is actually a
  $(1/2)$-contraction at $k = 1$ (`contractingWith_example34F_one`) and fails to be a contraction
  for $k \ge 2$ (`not_exists_contraction_example34F`), while remaining a $T_{\int 1}$-contraction
  with unique fixed point $k^2$ for all $k \ge 1$.
- In Example 3.5 (`main.tex:417-419`), $\phi_{\mathrm{raw}}(t) = t^{1/t - 2}(1 - \log t)$ takes
  negative values for $t > e$ (`example35RawPhi_three_neg`); truncating by $\max(\cdot, 0)$ yields
  a valid positive integral kernel on $[0, \infty)$ agreeing with $\phi_{\mathrm{raw}}$ on
  $[0, e] \supseteq [0, 1]$. See `Papers/arxiv-0903.1569/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_0903_1569

open Filter Function MeasureTheory Set
open scoped Topology NNReal

section Example23

/-- Membership proof that $1/x + 1 \in [1, \infty)$ when $x \in [1, \infty)$. -/
theorem one_div_add_one_mem_ici (x : Set.Ici (1 : ℝ)) : 1 / x.1 + 1 ∈ Set.Ici (1 : ℝ) := by
  have hx : 1 ≤ x.1 := Set.mem_Ici.mp x.2
  have hpos : 0 ≤ 1 / x.1 := by positivity
  exact Set.mem_Ici.mpr (by linarith)

/-- Membership proof that $2x \in [1, \infty)$ when $x \in [1, \infty)$. -/
theorem two_mul_mem_ici (x : Set.Ici (1 : ℝ)) : 2 * x.1 ∈ Set.Ici (1 : ℝ) := by
  have hx : 1 ≤ x.1 := Set.mem_Ici.mp x.2
  exact Set.mem_Ici.mpr (by linarith)

/-- Auxiliary mapping $T(x) = \frac{1}{x} + 1$ on $[1, \infty)$ (`main.tex`, Example 2.3). -/
noncomputable def example23T (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨1 / x.1 + 1, one_div_add_one_mem_ici x⟩

/-- Underlying real value of `example23T x`. -/
@[simp]
lemma coe_example23T (x : Set.Ici (1 : ℝ)) : (example23T x : ℝ) = 1 / x.1 + 1 :=
  rfl

/-- Self-mapping $f(x) = 2x$ on $[1, \infty)$ (`main.tex`, Example 2.3). -/
noncomputable def example23F (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨2 * x.1, two_mul_mem_ici x⟩

/-- Underlying real value of `example23F x`. -/
@[simp]
lemma coe_example23F (x : Set.Ici (1 : ℝ)) : (example23F x : ℝ) = 2 * x.1 :=
  rfl

/-- $f(x) = 2x$ on $[1, \infty)$ is not a contraction for any $\alpha \in (0, 1)$
(`main.tex`, Example 2.3). -/
theorem not_exists_contraction_example23F :
    ¬ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ x y : Set.Ici (1 : ℝ), dist (example23F x) (example23F y) ≤ α * dist x y := by
  rintro ⟨α, _, hα1, hle⟩
  have h12 := hle ⟨1, Set.mem_Ici.mpr le_rfl⟩ ⟨2, Set.mem_Ici.mpr (by norm_num)⟩
  simp only [Subtype.dist_eq, coe_example23F, Real.dist_eq] at h12
  norm_num at h12
  linarith

/-- $f(x) = 2x$ is not `ContractingWith K` for any $K \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_example23F (K : ℝ≥0) : ¬ ContractingWith K example23F := by
  intro hK
  have h12 := hK.dist_le_mul ⟨1, Set.mem_Ici.mpr le_rfl⟩ ⟨2, Set.mem_Ici.mpr (by norm_num)⟩
  simp only [Subtype.dist_eq, coe_example23F, Real.dist_eq] at h12
  norm_num at h12
  have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK.1
  linarith

/-- $f(x) = 2x$ is a $T_{\int 1}$-contraction on $[1, \infty)$ with constant $\alpha = 1/2$
(`main.tex`, Example 2.3). -/
theorem isTIntegralContractionWith_example23 :
    IsTIntegralContractionWith (fun _ ↦ (1 : ℝ)) (1 / 2) example23T example23F := by
  refine ⟨by norm_num, by norm_num, isPositiveIntegralKernel_const_one, fun x y ↦ ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, Subtype.dist_eq,
    coe_example23T, coe_example23F, Real.dist_eq]
  have hx : x.1 ≠ 0 := by linarith [Set.mem_Ici.mp x.2]
  have hy : y.1 ≠ 0 := by linarith [Set.mem_Ici.mp y.2]
  have heq : (1 / (2 * x.1) + 1) - (1 / (2 * y.1) + 1) =
      (1 / 2) * ((1 / x.1 + 1) - (1 / y.1 + 1)) := by
    field_simp
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

end Example23

section Example34

/-- Membership proof that $\ln x + 1 \in [1, \infty)$ when $x \in [1, \infty)$. -/
theorem log_add_one_mem_ici (x : Set.Ici (1 : ℝ)) : Real.log x.1 + 1 ∈ Set.Ici (1 : ℝ) := by
  exact Set.mem_Ici.mpr (by linarith [Real.log_nonneg (Set.mem_Ici.mp x.2)])

/-- Membership proof that $k\sqrt{x} \in [1, \infty)$ when $k \ge 1$ and $x \in [1, \infty)$. -/
theorem mul_sqrt_mem_ici {k : ℝ} (hk : 1 ≤ k) (x : Set.Ici (1 : ℝ)) :
    k * Real.sqrt x.1 ∈ Set.Ici (1 : ℝ) := by
  have hsq : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt (Set.mem_Ici.mp x.2)
  exact Set.mem_Ici.mpr (by nlinarith)

/-- Auxiliary mapping $T(x) = \ln x + 1$ on $[1, \infty)$ (`main.tex`, Example 3.4). -/
noncomputable def example34T (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨Real.log x.1 + 1, log_add_one_mem_ici x⟩

/-- Underlying real value of `example34T x`. -/
@[simp]
lemma coe_example34T (x : Set.Ici (1 : ℝ)) : (example34T x : ℝ) = Real.log x.1 + 1 :=
  rfl

/-- Self-mapping $f(x) = k\sqrt{x}$ on $[1, \infty)$ for $k \ge 1$ (`main.tex`, Example 3.4). -/
noncomputable def example34F {k : ℝ} (hk : 1 ≤ k) (x : Set.Ici (1 : ℝ)) : Set.Ici (1 : ℝ) :=
  ⟨k * Real.sqrt x.1, mul_sqrt_mem_ici hk x⟩

/-- Underlying real value of `example34F hk x`. -/
@[simp]
lemma coe_example34F {k : ℝ} (hk : 1 ≤ k) (x : Set.Ici (1 : ℝ)) :
    (example34F hk x : ℝ) = k * Real.sqrt x.1 :=
  rfl

/-- Boundary counterexample for Example 3.4 (`main.tex:396-397`): at $k = 1$, $f(x) = \sqrt{x}$ on
$[1, \infty)$ is a $(1/2)$-contraction (`ContractingWith (1 / 2)`). -/
theorem contractingWith_example34F_one : ContractingWith (1 / 2 : ℝ≥0) (example34F le_rfl) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  simp only [Subtype.dist_eq, coe_example34F, one_mul, Real.dist_eq, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  have hx0 : 0 ≤ x.1 := by linarith [Set.mem_Ici.mp x.2]
  have hy0 : 0 ≤ y.1 := by linarith [Set.mem_Ici.mp y.2]
  have hx1 : 1 ≤ Real.sqrt x.1 := by simpa using Real.sqrt_le_sqrt (Set.mem_Ici.mp x.2)
  have hy1 : 1 ≤ Real.sqrt y.1 := by simpa using Real.sqrt_le_sqrt (Set.mem_Ici.mp y.2)
  have hsum_pos : 0 < Real.sqrt x.1 + Real.sqrt y.1 := by linarith
  have hsq_id : x.1 - y.1 =
      (Real.sqrt x.1 - Real.sqrt y.1) * (Real.sqrt x.1 + Real.sqrt y.1) := by
    nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  rw [hsq_id, abs_mul, abs_of_pos hsum_pos]
  nlinarith [abs_nonneg (Real.sqrt x.1 - Real.sqrt y.1)]

/-- Repaired non-contraction statement for Example 3.4: for every $k \ge 2$, $f(x) = k\sqrt{x}$ is
not a contraction on $[1, \infty)$ for any $\alpha \in (0, 1)$. -/
theorem not_exists_contraction_example34F {k : ℝ} (hk : 2 ≤ k) :
    ¬ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ x y : Set.Ici (1 : ℝ),
        dist (example34F (show 1 ≤ k by linarith) x)
          (example34F (show 1 ≤ k by linarith) y) ≤ α * dist x y := by
  rintro ⟨α, hα0, hα1, hle⟩
  let r : ℝ := 2 / (1 + α)
  have h1α : 0 < 1 + α := by linarith
  have hr1 : 1 < r := (one_lt_div h1α).mpr (by linarith)
  have hr_sq : 1 ≤ r ^ 2 := by nlinarith
  let y : Set.Ici (1 : ℝ) := ⟨r ^ 2, Set.mem_Ici.mpr hr_sq⟩
  have h1y := hle ⟨1, Set.mem_Ici.mpr le_rfl⟩ y
  simp only [Subtype.dist_eq, coe_example34F, Real.dist_eq, y] at h1y
  rw [Real.sqrt_one, Real.sqrt_sq (by linarith : 0 ≤ r)] at h1y
  rw [abs_of_nonpos (by nlinarith : k * 1 - k * r ≤ 0),
    abs_of_nonpos (by nlinarith : (1 : ℝ) - r ^ 2 ≤ 0)] at h1y
  have hneg : -(k * 1 - k * r) = k * (r - 1) := by ring
  have hneg2 : -((1 : ℝ) - r ^ 2) = (r - 1) * (r + 1) := by ring
  rw [hneg, hneg2] at h1y
  have hr_sub : 0 < r - 1 := sub_pos.mpr hr1
  have hk_le : k ≤ α * (r + 1) := by nlinarith
  have hαr : α * (r + 1) < 2 := by
    have hmul : α * (r + 1) * (1 + α) = α * (3 + α) := by
      dsimp [r]
      field_simp
      ring
    nlinarith
  linarith

/-- $T(x) = \ln x + 1$ is injective on $[1, \infty)$ (`main.tex`, Example 3.4). -/
theorem injective_example34T : Function.Injective example34T := by
  intro x y hxy
  have hlog : Real.log x.1 = Real.log y.1 := by
    have hval := congr_arg Subtype.val hxy
    simp only [coe_example34T] at hval
    linarith
  have hx : 0 < x.1 := by linarith [Set.mem_Ici.mp x.2]
  have hy : 0 < y.1 := by linarith [Set.mem_Ici.mp y.2]
  exact Subtype.ext (Real.log_injOn_pos hx hy hlog)

/-- $T(x) = \ln x + 1$ is continuous on $[1, \infty)$ (`main.tex`, Example 3.4). -/
theorem continuous_example34T : Continuous example34T := by
  refine Continuous.subtype_mk ?_ _
  have hcont : ContinuousOn (fun x : Set.Ici (1 : ℝ) ↦ Real.log x.1) univ :=
    Real.continuousOn_log.comp continuous_subtype_val.continuousOn
      (fun x _ ↦ ne_of_gt (by linarith [Set.mem_Ici.mp x.2] : (0 : ℝ) < x.1))
  exact (continuousOn_univ.mp hcont).add continuous_const

/-- $T(x) = \ln x + 1$ is sequentially convergent on $[1, \infty)$ (`main.tex`, Example 3.4). -/
theorem isSequentiallyConvergent_example34T : IsSequentiallyConvergent example34T := by
  rintro y ⟨z, hz⟩
  have hlog : Tendsto (fun n ↦ Real.log (y n).1) atTop (𝓝 (z.1 - 1)) := by
    have hval : Tendsto (fun n ↦ Real.log (y n).1 + 1) atTop (𝓝 z.1) :=
      (continuous_subtype_val.tendsto z).comp hz
    simpa only [add_sub_cancel_right] using hval.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hexp : Tendsto (fun n ↦ (y n).1) atTop (𝓝 (Real.exp (z.1 - 1))) := by
    have he := (Real.continuous_exp.tendsto (z.1 - 1)).comp hlog
    refine he.congr fun n ↦ ?_
    exact Real.exp_log (by linarith [Set.mem_Ici.mp (y n).2] : 0 < (y n).1)
  have hmem : Real.exp (z.1 - 1) ∈ Set.Ici (1 : ℝ) :=
    isClosed_Ici.mem_of_tendsto hexp (Eventually.of_forall fun n ↦ (y n).2)
  refine ⟨⟨Real.exp (z.1 - 1), hmem⟩, ?_⟩
  exact tendsto_subtype_rng.mpr hexp

/-- For every $k \ge 1$, $f(x) = k\sqrt{x}$ is a $T_{\int 1}$-contraction on $[1, \infty)$ with
constant $\alpha = 1/2$ (`main.tex`, Example 3.4). -/
theorem isTIntegralContractionWith_example34 {k : ℝ} (hk : 1 ≤ k) :
    IsTIntegralContractionWith (fun _ ↦ (1 : ℝ)) (1 / 2) example34T (example34F hk) := by
  refine ⟨by norm_num, by norm_num, isPositiveIntegralKernel_const_one, fun x y ↦ ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, Subtype.dist_eq,
    coe_example34T, coe_example34F, Real.dist_eq]
  have hk0 : k ≠ 0 := by linarith
  have hx0 : 0 ≤ x.1 := by linarith [Set.mem_Ici.mp x.2]
  have hy0 : 0 ≤ y.1 := by linarith [Set.mem_Ici.mp y.2]
  have hsqx : Real.sqrt x.1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp x.2]))
  have hsqy : Real.sqrt y.1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith [Set.mem_Ici.mp y.2]))
  rw [Real.log_mul hk0 hsqx, Real.log_mul hk0 hsqy, Real.log_sqrt hx0, Real.log_sqrt hy0]
  have heq : (Real.log k + Real.log x.1 / 2 + 1) - (Real.log k + Real.log y.1 / 2 + 1) =
      (1 / 2) * ((Real.log x.1 + 1) - (Real.log y.1 + 1)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Application of Theorem 2.5 to Example 3.4: for every $k \ge 1$, $f(x) = k\sqrt{x}$ has a
unique fixed point in $[1, \infty)$ (namely $x = k^2$) and every Picard orbit converges to it
(`main.tex`, Example 3.4). -/
theorem example34_existsUnique_fixedPt {k : ℝ} (hk : 1 ≤ k) :
    (∃! a : Set.Ici (1 : ℝ), IsFixedPt (example34F hk) a) ∧
      (∀ x₀ : Set.Ici (1 : ℝ),
        Tendsto (fun n : ℕ ↦ (example34F hk)^[n] x₀) atTop
          (𝓝 ⟨k ^ 2, Set.mem_Ici.mpr (by nlinarith)⟩)) := by
  have : Nonempty (Set.Ici (1 : ℝ)) := ⟨⟨1, Set.mem_Ici.mpr le_rfl⟩⟩
  have : CompleteSpace (Set.Ici (1 : ℝ)) := isClosed_Ici.completeSpace_coe
  obtain ⟨⟨a, ha, huniq⟩, hseq⟩ := theorem_2_5 continuous_example34T injective_example34T
    isSequentiallyConvergent_example34T.isSubsequentiallyConvergent
    (isTIntegralContractionWith_example34 hk)
  refine ⟨⟨a, ha, huniq⟩, fun x₀ ↦ ?_⟩
  obtain ⟨b, hb, hconv⟩ := hseq isSequentiallyConvergent_example34T
  have hk2 : IsFixedPt (example34F hk) ⟨k ^ 2, Set.mem_Ici.mpr (by nlinarith)⟩ := by
    ext
    simp only [coe_example34F, Real.sqrt_sq (by linarith : 0 ≤ k)]
    ring
  have hbk2 : b = ⟨k ^ 2, Set.mem_Ici.mpr (by nlinarith)⟩ := (huniq b hb).trans (huniq _ hk2).symm
  exact hbk2 ▸ hconv x₀

end Example34

section Example35Setup

/-- Underlying point set $X = \{1/n : n \in \mathbb{N},\, n \ge 1\} \cup \{0\} \subseteq \mathbb{R}$
of Example 3.5 (`main.tex:409`). -/
def example35Set : Set ℝ :=
  {x : ℝ | x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ)}

/-- Membership characterization for `example35Set`. -/
@[simp]
lemma mem_example35Set_iff {x : ℝ} :
    x ∈ example35Set ↔ x = 0 ∨ ∃ n : ℕ, 1 ≤ n ∧ x = 1 / (n : ℝ) :=
  Iff.rfl

/-- $0 \in X$ (`example35Set`). -/
lemma zero_mem_example35Set : (0 : ℝ) ∈ example35Set :=
  Or.inl rfl

/-- $1/n \in X$ for every natural number $n \ge 1$. -/
lemma one_div_nat_mem_example35Set {n : ℕ} (hn : 1 ≤ n) : 1 / (n : ℝ) ∈ example35Set :=
  Or.inr ⟨n, hn, rfl⟩

/-- Every element of `example35Set` lies in $[0, 1]$. -/
lemma example35Set_subset_Icc : example35Set ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x (rfl | ⟨n, hn, rfl⟩)
  · exact ⟨le_rfl, zero_le_one⟩
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨by positivity, div_le_one_of_le₀ hn1 (by positivity)⟩

/-- `example35Set` is closed in $\mathbb{R}$ (`main.tex:410-411`). -/
theorem isClosed_example35Set : IsClosed example35Set := by
  refine isSeqClosed_iff_isClosed.mp fun u a hu hlim ↦ ?_
  by_cases ha0 : a = 0
  · exact Or.inl ha0
  · have ha_nonneg : 0 ≤ a :=
      isClosed_Ici.mem_of_tendsto hlim
        (Eventually.of_forall fun k ↦ (example35Set_subset_Icc (hu k)).1)
    have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
    let δ : ℝ := min (a / 2) (a ^ 2 / 8)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
    rcases hu N with hN0 | ⟨n₀, hn₀1, hN_eq⟩
    · have hdist := hN N le_rfl
      rw [hN0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ha_pos] at hdist
      have hle : δ ≤ a / 2 := min_le_left _ _
      linarith
    · have hN_half : a / 2 < u N := by
        have hdist := hN N le_rfl
        rw [Real.dist_eq, abs_lt] at hdist
        linarith [min_le_left (a / 2) (a ^ 2 / 8)]
      have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast (Nat.zero_lt_of_lt hn₀1)
      have hn₀_lt : (n₀ : ℝ) < 2 / a := by
        rw [hN_eq] at hN_half
        rw [lt_div_iff₀ ha_pos]
        have hmul : a / 2 * (n₀ : ℝ) < 1 := (lt_div_iff₀ hn₀_pos).mp hN_half
        linarith
      have hconst : ∀ k ≥ N, u k = u N := by
        intro k hk
        rcases hu k with hk0 | ⟨nk, hnk1, hk_eq⟩
        · have hdist := hN k hk
          rw [hk0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos ha_pos] at hdist
          linarith [min_le_left (a / 2) (a ^ 2 / 8)]
        · have hk_half : a / 2 < u k := by
            have hdist := hN k hk
            rw [Real.dist_eq, abs_lt] at hdist
            linarith [min_le_left (a / 2) (a ^ 2 / 8)]
          have hnk_pos : (0 : ℝ) < nk := by exact_mod_cast (Nat.zero_lt_of_lt hnk1)
          have hnk_lt : (nk : ℝ) < 2 / a := by
            rw [hk_eq] at hk_half
            rw [lt_div_iff₀ ha_pos]
            have hmul : a / 2 * (nk : ℝ) < 1 := (lt_div_iff₀ hnk_pos).mp hk_half
            linarith
          by_cases hnk_eq : nk = n₀
          · rw [hk_eq, hN_eq, hnk_eq]
          · exfalso
            have hdiff_ge : (1 : ℝ) ≤ |(n₀ : ℝ) - (nk : ℝ)| := by
              have hne_int : (n₀ : ℤ) ≠ (nk : ℤ) := by exact_mod_cast Ne.symm hnk_eq
              have habs_int : (1 : ℤ) ≤ |(n₀ : ℤ) - (nk : ℤ)| :=
                Int.one_le_abs (sub_ne_zero.mpr hne_int)
              exact_mod_cast habs_int
            have hdist_uk_uN : dist (u k) (u N) ≤ a ^ 2 / 4 := by
              have h1 := hN k hk
              have h2 := hN N le_rfl
              have hle1 : dist (u k) a < a ^ 2 / 8 := lt_of_lt_of_le h1 (min_le_right _ _)
              have hle2 : dist a (u N) < a ^ 2 / 8 := by
                rw [dist_comm]; exact lt_of_lt_of_le h2 (min_le_right _ _)
              linarith [dist_triangle (u k) a (u N)]
            have hlower : a ^ 2 / 4 < dist (u k) (u N) := by
              rw [Real.dist_eq, hk_eq, hN_eq]
              have hsub : 1 / (nk : ℝ) - 1 / (n₀ : ℝ) =
                  ((n₀ : ℝ) - (nk : ℝ)) / ((nk : ℝ) * (n₀ : ℝ)) := by
                field_simp
              rw [hsub, abs_div, abs_of_pos (mul_pos hnk_pos hn₀_pos)]
              have hprod : (nk : ℝ) * (n₀ : ℝ) < 4 / a ^ 2 := by
                calc (nk : ℝ) * (n₀ : ℝ) < (2 / a) * (2 / a) :=
                      mul_lt_mul'' hnk_lt hn₀_lt hnk_pos.le hn₀_pos.le
                  _ = 4 / a ^ 2 := by ring
              have hinv : a ^ 2 / 4 < 1 / ((nk : ℝ) * (n₀ : ℝ)) := by
                rw [div_lt_div_iff₀ (by norm_num) (mul_pos hnk_pos hn₀_pos), one_mul]
                have hmul := (lt_div_iff₀ (sq_pos_of_pos ha_pos)).mp hprod
                linarith
              have hge1 : 1 / ((nk : ℝ) * (n₀ : ℝ)) ≤
                  |(n₀ : ℝ) - (nk : ℝ)| / ((nk : ℝ) * (n₀ : ℝ)) :=
                div_le_div_of_nonneg_right hdiff_ge (mul_pos hnk_pos hn₀_pos).le
              linarith
            linarith
      have ha_eq : a = u N :=
        tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
          (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hconst k hk).symm⟩))
      exact ha_eq ▸ hu N

/-- `example35Set` is compact in $\mathbb{R}$. -/
theorem isCompact_example35Set : IsCompact example35Set :=
  isCompact_Icc.of_isClosed_subset isClosed_example35Set example35Set_subset_Icc

/-- Index bound $1 \le n - 1$ for even $n \ge 1$. -/
theorem sub_one_ge_one_of_even {n : ℕ} (hn1 : 1 ≤ n) (hne : Even n) : 1 ≤ n - 1 := by
  rcases hne with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  omega

/-- Uniqueness of the denominator $n \ge 1$ representing a nonzero point $x = 1/n \in X$. -/
theorem choose_eq_of_one_div_eq {x : example35Set} (hx : x.1 ≠ 0) {n : ℕ}
    (hn1 : 1 ≤ n) (hxn : x.1 = 1 / (n : ℝ)) :
    Classical.choose (x.2.resolve_left hx) = n := by
  have hspec := Classical.choose_spec (x.2.resolve_left hx)
  have hdiv : 1 / ((Classical.choose (x.2.resolve_left hx) : ℕ) : ℝ) = 1 / (n : ℝ) :=
    hspec.2.symm.trans hxn
  have hpos1 : (0 : ℝ) < Classical.choose (x.2.resolve_left hx) := by
    exact_mod_cast (Nat.zero_lt_of_lt hspec.1)
  have hpos2 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have heq_real : ((Classical.choose (x.2.resolve_left hx) : ℕ) : ℝ) = (n : ℝ) := by
    field_simp at hdiv
    exact hdiv.symm
  exact_mod_cast heq_real

/-- Self-mapping $f : X \to X$ in Example 3.5 (`main.tex:412-416`):
$f(1/n) = \frac{1}{n + 3}$ for $n$ odd, $f(1/n) = \frac{1}{n - 1}$ for $n$ even, and $f(0) = 0$. -/
noncomputable def example35F (x : example35Set) : example35Set :=
  if hx : x.1 = 0 then ⟨0, zero_mem_example35Set⟩
  else
    let n := Classical.choose (x.2.resolve_left hx)
    @dite _ (Even n) (Classical.propDecidable _)
      (fun hne ↦
        ⟨1 / ((n - 1 : ℕ) : ℝ),
          one_div_nat_mem_example35Set
            (sub_one_ge_one_of_even (Classical.choose_spec (x.2.resolve_left hx)).1 hne)⟩)
      (fun _ ↦ ⟨1 / ((n + 3 : ℕ) : ℝ), one_div_nat_mem_example35Set (by omega)⟩)

/-- Value of `example35F` at $0$. -/
@[simp]
lemma coe_example35F_zero : (example35F ⟨0, zero_mem_example35Set⟩ : ℝ) = 0 := by
  simp [example35F]

/-- Value of `example35F` at $1/n$ for $n \ge 1$ even. -/
lemma coe_example35F_inv_even {n : ℕ} (hn1 : 1 ≤ n) (hne : Even n) :
    (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ : ℝ) = 1 / ((n - 1 : ℕ) : ℝ) := by
  have hx0 : (1 / (n : ℝ)) ≠ 0 := by positivity
  have hch : Classical.choose ((one_div_nat_mem_example35Set hn1).resolve_left hx0) = n :=
    choose_eq_of_one_div_eq (x := ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩) hx0 hn1 rfl
  dsimp only [example35F]
  split_ifs with h0 hev
  · exact absurd h0 hx0
  · dsimp only
    rw [hch]
  · rw [hch] at hev
    exact absurd hne hev

/-- Value of `example35F` at $1/n$ for $n \ge 1$ odd. -/
lemma coe_example35F_inv_odd {n : ℕ} (hn1 : 1 ≤ n) (hno : ¬ Even n) :
    (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ : ℝ) = 1 / ((n + 3 : ℕ) : ℝ) := by
  have hx0 : (1 / (n : ℝ)) ≠ 0 := by positivity
  have hch : Classical.choose ((one_div_nat_mem_example35Set hn1).resolve_left hx0) = n :=
    choose_eq_of_one_div_eq (x := ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩) hx0 hn1 rfl
  dsimp only [example35F]
  split_ifs with h0 hev
  · exact absurd h0 hx0
  · rw [hch] at hev
    exact absurd hev hno
  · dsimp only
    rw [hch]

/-- Auxiliary mapping $T : X \to X$ in Example 3.5 (`main.tex:438-441`):
$T(1/n) = \frac{1}{n - 1}$ for $n$ even, $T(1/n) = \frac{1}{n + 1}$ for $n$ odd, and $T(0) = 0$. -/
noncomputable def example35T (x : example35Set) : example35Set :=
  if hx : x.1 = 0 then ⟨0, zero_mem_example35Set⟩
  else
    let n := Classical.choose (x.2.resolve_left hx)
    @dite _ (Even n) (Classical.propDecidable _)
      (fun hne ↦
        ⟨1 / ((n - 1 : ℕ) : ℝ),
          one_div_nat_mem_example35Set
            (sub_one_ge_one_of_even (Classical.choose_spec (x.2.resolve_left hx)).1 hne)⟩)
      (fun _ ↦ ⟨1 / ((n + 1 : ℕ) : ℝ), one_div_nat_mem_example35Set (by omega)⟩)

/-- Value of `example35T` at $0$. -/
@[simp]
lemma coe_example35T_zero : (example35T ⟨0, zero_mem_example35Set⟩ : ℝ) = 0 := by
  simp [example35T]

/-- Value of `example35T` at $1/n$ for $n \ge 1$ even. -/
lemma coe_example35T_inv_even {n : ℕ} (hn1 : 1 ≤ n) (hne : Even n) :
    (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ : ℝ) = 1 / ((n - 1 : ℕ) : ℝ) := by
  have hx0 : (1 / (n : ℝ)) ≠ 0 := by positivity
  have hch : Classical.choose ((one_div_nat_mem_example35Set hn1).resolve_left hx0) = n :=
    choose_eq_of_one_div_eq (x := ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩) hx0 hn1 rfl
  dsimp only [example35T]
  split_ifs with h0 hev
  · exact absurd h0 hx0
  · dsimp only
    rw [hch]
  · rw [hch] at hev
    exact absurd hne hev

/-- Value of `example35T` at $1/n$ for $n \ge 1$ odd. -/
lemma coe_example35T_inv_odd {n : ℕ} (hn1 : 1 ≤ n) (hno : ¬ Even n) :
    (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
  have hx0 : (1 / (n : ℝ)) ≠ 0 := by positivity
  have hch : Classical.choose ((one_div_nat_mem_example35Set hn1).resolve_left hx0) = n :=
    choose_eq_of_one_div_eq (x := ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩) hx0 hn1 rfl
  dsimp only [example35T]
  split_ifs with h0 hev
  · exact absurd h0 hx0
  · rw [hch] at hev
    exact absurd hev hno
  · dsimp only
    rw [hch]

/-- Composite formula for $T(f(x))$ in Example 3.5 (`main.tex:445-446`):
$T(f(1/n)) = \frac{1}{n + 2}$ for $n$ odd, $T(f(1/n)) = \frac{1}{n}$ for $n$ even, and
$T(f(0)) = 0$. -/
theorem example35TF_formula :
    (example35T (example35F ⟨0, zero_mem_example35Set⟩) : ℝ) = 0 ∧
      (∀ {n : ℕ} (hn1 : 1 ≤ n), Even n →
        (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩) : ℝ) =
          1 / (n : ℝ)) ∧
      (∀ {n : ℕ} (hn1 : 1 ≤ n), ¬ Even n →
        (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩) : ℝ) =
          1 / ((n + 2 : ℕ) : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hf0 : example35F ⟨0, zero_mem_example35Set⟩ = ⟨0, zero_mem_example35Set⟩ :=
      Subtype.ext coe_example35F_zero
    rw [hf0, coe_example35T_zero]
  · intro n hn1 hne
    rcases hne with ⟨k, hk_eq⟩
    subst hk_eq
    have hk1 : 1 ≤ k + k - 1 := by omega
    have hno : ¬ Even (k + k - 1) := by
      rintro ⟨m, hm⟩
      omega
    have hsub : k + k - 1 + 1 = k + k := by omega
    have hfeq : example35F ⟨1 / ((k + k : ℕ) : ℝ), one_div_nat_mem_example35Set hn1⟩ =
        ⟨1 / ((k + k - 1 : ℕ) : ℝ), one_div_nat_mem_example35Set hk1⟩ :=
      Subtype.ext (coe_example35F_inv_even hn1 ⟨k, rfl⟩)
    rw [hfeq, coe_example35T_inv_odd hk1 hno, hsub]
  · intro n hn1 hno
    have hn3 : 1 ≤ n + 3 := by omega
    have hne : Even (n + 3) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact absurd ⟨k, rfl⟩ hno
      · exact ⟨k + 2, by omega⟩
    have hsub : n + 3 - 1 = n + 2 := by omega
    have hfeq : example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ =
        ⟨1 / ((n + 3 : ℕ) : ℝ), one_div_nat_mem_example35Set hn3⟩ :=
      Subtype.ext (coe_example35F_inv_odd hn1 hno)
    rw [hfeq, coe_example35T_inv_even hn3 hne, hsub]

end Example35Setup

section Example35KernelAndNonReduction

/-- Unmodified kernel formula $\phi_{\mathrm{raw}}(t) = t^{1/t - 2}(1 - \log t)$ for $t > 0$
and $0$ for $t \le 0$ from `main.tex:418-419`. -/
noncomputable def example35RawPhi (t : ℝ) : ℝ :=
  if 0 < t then t ^ (1 / t - 2) * (1 - Real.log t) else 0

/-- Counterexample for Example 3.5 (`main.tex:417-419`): at $t = 3 > e$,
$\phi_{\mathrm{raw}}(3) < 0$, so $\phi_{\mathrm{raw}}$ does not map $[0, \infty)$ into
$[0, \infty)$. -/
theorem example35RawPhi_three_neg : example35RawPhi 3 < 0 := by
  simp only [example35RawPhi, show (0 : ℝ) < 3 by norm_num, ↓reduceIte]
  have hlog : 1 < Real.log 3 := by
    have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  have hrpow : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3 - 2) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

/-- Repaired nonnegative kernel $\phi(t) = \max(\phi_{\mathrm{raw}}(t), 0)$ agreeing with
$\phi_{\mathrm{raw}}$ on $[0, e] \supseteq [0, 1]$ (`main.tex:418-419`). -/
noncomputable def example35Phi (t : ℝ) : ℝ :=
  max (example35RawPhi t) 0

/-- `example35Phi` is nonnegative everywhere. -/
lemma example35Phi_nonneg (t : ℝ) : 0 ≤ example35Phi t :=
  le_max_right _ _

/-- `example35Phi` agrees with `example35RawPhi` on $(-\infty, e]$. -/
lemma example35Phi_eq_raw_of_le_exp_one {t : ℝ} (ht : t ≤ Real.exp 1) :
    example35Phi t = example35RawPhi t := by
  refine max_eq_left ?_
  by_cases ht0 : 0 < t
  · simp only [example35RawPhi, ht0, ↓reduceIte]
    have hlog : Real.log t ≤ 1 := by
      simpa using Real.log_le_log ht0 ht
    have hrpow : 0 ≤ t ^ (1 / t - 2) := Real.rpow_nonneg ht0.le _
    nlinarith
  · simp [example35RawPhi, ht0]

/-- Antiderivative function $F(t) = t^{1/t}$ for $t > 0$ and $0$ for $t \le 0$. -/
noncomputable def example35Prim (t : ℝ) : ℝ :=
  if 0 < t then t ^ (1 / t) else 0

private lemma hasDerivAt_example35Prim {t : ℝ} (ht : 0 < t) :
    HasDerivAt example35Prim (example35RawPhi t) t := by
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hdiv : HasDerivAt (fun s : ℝ ↦ Real.log s / s) ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
    hlog.div hid ht.ne'
  have hderiv_eq : (t⁻¹ * t - Real.log t * 1) / t ^ 2 = (1 - Real.log t) / t ^ 2 := by
    field_simp [ht.ne']
  rw [hderiv_eq] at hdiv
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (Real.log s / s))
      (Real.exp (Real.log t / t) * ((1 - Real.log t) / t ^ 2)) t := hdiv.exp
  have hcongr : example35Prim =ᶠ[𝓝 t] fun s : ℝ ↦ Real.exp (Real.log s / s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    dsimp only [example35Prim]
    split_ifs with hpos
    · rw [Real.rpow_def_of_pos hs]
      congr 1
      ring
    · exact absurd hs hpos
  refine (hexp.congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hrpow : Real.exp (Real.log t / t) = t ^ (1 / t) := by
    rw [Real.rpow_def_of_pos ht, div_eq_mul_inv, one_div]
  rw [hrpow]
  have hsub : t ^ (1 / t) / t ^ 2 = t ^ (1 / t - 2) := by
    rw [← Real.rpow_two t, ← Real.rpow_sub ht]
  dsimp only [example35RawPhi]
  split_ifs
  rw [← hsub]
  ring

private lemma tendsto_example35Prim_nhdsGT_zero :
    Tendsto example35Prim (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun s : ℝ ↦ Real.log s / s) (𝓝[>] 0) atBot := by
    refine tendsto_atBot_mono' (𝓝[>] 0) ?_ Real.tendsto_log_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hs_pos : 0 < s := hs.1
    have hs_lt1 : s < 1 := hs.2
    have hlog_neg : Real.log s ≤ 0 := Real.log_nonpos hs_pos.le hs_lt1.le
    rw [div_le_iff₀ hs_pos]
    nlinarith
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (Real.log s / s)) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlog
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [example35Prim]
  split_ifs with hpos
  · rw [Real.rpow_def_of_pos hs, div_eq_mul_inv, one_div]
  · exact absurd hs hpos

private lemma continuousOn_example35Prim (b : ℝ) :
    ContinuousOn example35Prim (Set.Icc 0 b) := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · have h0 : ContinuousWithinAt example35Prim (Set.Ioi 0) 0 := by
      simpa [ContinuousWithinAt, example35Prim] using tendsto_example35Prim_nhdsGT_zero
    exact (continuousWithinAt_Ioi_iff_Ici.mp h0).mono Icc_subset_Ici_self
  · exact (hasDerivAt_example35Prim hx_pos).continuousAt.continuousWithinAt

private lemma intervalIntegrable_example35Phi_of_le_exp_one {b : ℝ} (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ Real.exp 1) : IntervalIntegrable example35Phi volume 0 b := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := example35Prim) ?_ ?_ ?_
  · simpa [uIcc_of_le hb₀] using continuousOn_example35Prim b
  · simp only [min_eq_left hb₀, max_eq_right hb₀]
    intro t ht
    rw [example35Phi_eq_raw_of_le_exp_one (ht.2.le.trans hb₁)]
    exact hasDerivAt_example35Prim ht.1
  · intro t _; exact example35Phi_nonneg t

private lemma intervalIntegrable_example35Phi_nonneg {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable example35Phi volume 0 a := by
  rcases le_or_gt a (Real.exp 1) with hle | hgt
  · exact intervalIntegrable_example35Phi_of_le_exp_one ha hle
  · have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 := intervalIntegrable_example35Phi_of_le_exp_one he1.le le_rfl
    have hcont2 : ContinuousOn example35Phi (uIcc (Real.exp 1) a) := by
      rw [uIcc_of_le hgt.le]
      refine ContinuousOn.sup ?_ continuousOn_const
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le he1 ht.1
      have hcongr : (fun s : ℝ ↦ s ^ (1 / s - 2) * (1 - Real.log s)) =ᶠ[𝓝 t]
          example35RawPhi := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s hs
        dsimp only [example35RawPhi]
        split_ifs with hpos
        · rfl
        · exact absurd hs hpos
      refine (ContinuousAt.congr ?_ hcongr).continuousWithinAt
      have hpow : ContinuousAt (fun s : ℝ ↦ s ^ (1 / s - 2)) t :=
        ContinuousAt.rpow continuousAt_id
          ((continuousAt_const.div continuousAt_id ht_pos.ne').sub continuousAt_const)
          (Or.inl ht_pos.ne')
      have hlg : ContinuousAt (fun s : ℝ ↦ 1 - Real.log s) t :=
        continuousAt_const.sub (Real.continuousAt_log ht_pos.ne')
      exact hpow.mul hlg
    exact h1.trans hcont2.intervalIntegrable

/-- Antiderivative formula $\int_0^\tau \phi(t)\,dt = \tau^{1/\tau}$ for $0 < \tau \le e$
(in particular for all $0 < \tau \le 1$) (`main.tex:420`). -/
theorem integral_example35Phi_eq_rpow_inv {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ ≤ Real.exp 1) :
    (∫ t in (0 : ℝ)..τ, example35Phi t) = τ ^ (1 / τ) := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) τ, HasDerivAt example35Prim (example35Phi t) t := by
    intro t ht
    rw [example35Phi_eq_raw_of_le_exp_one (ht.2.le.trans hτ₁)]
    exact hasDerivAt_example35Prim ht.1
  have hint := intervalIntegrable_example35Phi_of_le_exp_one hτ₀.le hτ₁
  have hb : Tendsto example35Prim (𝓝[<] τ) (𝓝 (τ ^ (1 / τ))) := by
    have hcont := (hasDerivAt_example35Prim hτ₀).continuousAt.continuousWithinAt (s := Set.Iio τ)
    simpa [ContinuousWithinAt, example35Prim, hτ₀] using hcont
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτ₀ hderiv hint
    tendsto_example35Prim_nhdsGT_zero hb
  simpa using hsub

/-- `example35Phi` is a valid positive integral kernel on $[0, \infty)$ (`main.tex:417-420`). -/
theorem isPositiveIntegralKernel_example35Phi : IsPositiveIntegralKernel example35Phi := by
  refine ⟨fun _ ha ↦ intervalIntegrable_example35Phi_nonneg ha,
    fun t _ ↦ example35Phi_nonneg t, fun ε hε ↦ ?_⟩
  let δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : δ ≤ Real.exp 1 := hδ1.trans (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hint_ε := intervalIntegrable_example35Phi_nonneg hε.le
  have hδ_le_max : δ ≤ max 0 ε := (min_le_left ε 1).trans (le_max_right 0 ε)
  have hmin_le : min 0 ε ≤ δ := (min_le_left 0 ε).trans hδ0.le
  have hint_0δ := hint_ε.mono_set (uIcc_subset_uIcc_left ⟨hmin_le, hδ_le_max⟩)
  have hint_δε := hint_ε.mono_set (uIcc_subset_uIcc_right ⟨hmin_le, hδ_le_max⟩)
  have hnonneg_δε : 0 ≤ ∫ t in δ..ε, example35Phi t :=
    intervalIntegral.integral_nonneg (min_le_left ε 1) fun t _ ↦ example35Phi_nonneg t
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δε
  have hmono : (∫ t in (0 : ℝ)..δ, example35Phi t) ≤ ∫ t in (0 : ℝ)..ε, example35Phi t := by
    linarith
  rw [integral_example35Phi_eq_rpow_inv hδ0 hδe] at hmono
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hδ0 _) hmono

/-- In Example 3.5, taking $n = 2$ and $m = 4$ gives $|f(1/4) - f(1/2)| = 2/3 > 1/4 = |1/4 - 1/2|$,
so $f$ is neither Edelstein contractive (Theorem 1.2) nor a Banach contraction (Theorem 1.1)
(`main.tex:421-423`). -/
theorem not_isEdelsteinContractive_example35F : ¬ IsEdelsteinContractive example35F := by
  intro h
  let x : example35Set := ⟨1 / ((4 : ℕ) : ℝ), one_div_nat_mem_example35Set (by norm_num)⟩
  let y : example35Set := ⟨1 / ((2 : ℕ) : ℝ), one_div_nat_mem_example35Set (by norm_num)⟩
  have hxy : x ≠ y := by
    intro heq
    have hval := congr_arg Subtype.val heq
    norm_num [x, y] at hval
  have hlt := h hxy
  simp only [Subtype.dist_eq, x, y, coe_example35F_inv_even (by norm_num : 1 ≤ 4) (by decide),
    coe_example35F_inv_even (by norm_num : 1 ≤ 2) (by decide), Real.dist_eq] at hlt
  norm_num at hlt

/-- $f$ in Example 3.5 is not a Banach contraction (`main.tex:421-423`). -/
theorem not_exists_contraction_example35F :
    ¬ ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ x y : example35Set, dist (example35F x) (example35F y) ≤ α * dist x y := by
  rintro ⟨α, _, hα1, hle⟩
  let x : example35Set := ⟨1 / ((4 : ℕ) : ℝ), one_div_nat_mem_example35Set (by norm_num)⟩
  let y : example35Set := ⟨1 / ((2 : ℕ) : ℝ), one_div_nat_mem_example35Set (by norm_num)⟩
  have h42 := hle x y
  simp only [Subtype.dist_eq, x, y, coe_example35F_inv_even (by norm_num : 1 ≤ 4) (by decide),
    coe_example35F_inv_even (by norm_num : 1 ≤ 2) (by decide), Real.dist_eq] at h42
  norm_num at h42
  linarith

/-- Branciari's Theorem 1.3 fails for $f$ and $\phi$ in Example 3.5: evaluating at $x = 1/4$ and
$y = 1/2$ forces $\alpha > 1$ (`main.tex:424-437`). -/
theorem not_isBranciariContraction_example35F :
    ¬ ∃ α : ℝ, IsBranciariContraction example35Phi α example35F := by
  rintro ⟨α, hα0, hα1, _, hle⟩
  let x : example35Set := ⟨1 / ((4 : ℕ) : ℝ), one_div_nat_mem_example35Set (by norm_num)⟩
  let y : example35Set := ⟨1 / ((2 : ℕ) : ℝ), one_div_nat_mem_example35Set (by norm_num)⟩
  have h42 := hle x y
  simp only [Subtype.dist_eq, x, y, coe_example35F_inv_even (by norm_num : 1 ≤ 4) (by decide),
    coe_example35F_inv_even (by norm_num : 1 ≤ 2) (by decide), Real.dist_eq] at h42
  norm_num at h42
  have he1 : (2 : ℝ) / 3 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : (1 : ℝ) / 4 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [integral_example35Phi_eq_rpow_inv (by norm_num) he1,
    integral_example35Phi_eq_rpow_inv (by norm_num) he2] at h42
  have hpow4 : ((1 : ℝ) / 4) ^ ((1 : ℝ) / (1 / 4)) = 1 / 256 := by
    have h4 : (1 : ℝ) / (1 / 4) = (4 : ℝ) := by norm_num
    rw [h4, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hpow23 : (1 : ℝ) / 2 < ((2 : ℝ) / 3) ^ ((1 : ℝ) / (2 / 3)) := by
    have h32 : (1 : ℝ) / (2 / 3) = (3 : ℝ) / 2 := by norm_num
    rw [h32]
    have hsq : ((1 : ℝ) / 2) ^ 2 < (((2 : ℝ) / 3) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (((2 : ℝ) / 3) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num)]
      have h3 : (3 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
      norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) ((3 : ℝ) / 2)]
  rw [hpow4] at h42
  nlinarith

/-- Theorem 3.3 fails for $(T, f)$ in Example 3.5: $\sup |Tfx - Tfy| / |Tx - Ty| = 1$, so $f$ is
not a $T$-contraction (`main.tex:448-450`). -/
theorem not_isTContraction_example35 : ¬ IsTContraction example35T example35F := by
  rintro ⟨α, _, hα1, hle⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - α))
  let n : ℕ := 2 * (k + 1)
  have hn1 : 1 ≤ n := by omega
  have hne : Even n := ⟨k + 1, by omega⟩
  let x : example35Set := ⟨0, zero_mem_example35Set⟩
  let y : example35Set := ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩
  have hxy := hle x y
  simp only [Subtype.dist_eq, x, y, coe_example35T_zero, coe_example35T_inv_even hn1 hne,
    Real.dist_eq] at hxy
  rw [example35TF_formula.1, example35TF_formula.2.1 hn1 hne] at hxy
  simp only [zero_sub, abs_neg] at hxy
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have hn_sub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by push_cast [Nat.cast_sub hn1]; ring
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  rw [hn_sub1, abs_of_pos (by positivity), abs_of_pos (by positivity)] at hxy
  rw [div_le_iff₀ hn_pos, mul_one_div, div_mul_eq_mul_div, one_le_div hsub_pos] at hxy
  have hk_bound : 1 / (1 - α) < n := by
    have : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmul := (div_lt_iff₀ h1α).mp hk_bound
  nlinarith

end Example35KernelAndNonReduction

end Papers.arxiv_0903_1569
