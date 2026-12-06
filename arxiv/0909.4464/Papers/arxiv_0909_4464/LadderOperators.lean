module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Erlangen Program at
   Large-2.5: Induced Representations and Hypercomplex Numbers", arXiv:0909.4464,
   https://arxiv.org/abs/0909.4464, DOI: https://doi.org/10.1007/s00006-012-0373-1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0909_4464.Sl2LadderSystems
public import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Unified Hypercomplex Ladder Operators and Killing Form Characterization

Section 8.4 (Proposition 33) of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced
Representations and Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.SubgroupCase`, `caseSign`, `caseGenX`, `caseGenY`,
  `unifiedLadderPos`, `unifiedLadderNeg`: unified elliptic, parabolic, and hyperbolic generators
  and ladder operators $L_\pm = \pm \iota A + Y$ in
  $\mathfrak{sl}_2(\mathrm{QuadraticAlgebra}\,\mathbb{R}\,\sigma\,0)$.
* `Papers.arxiv_0909_4464.lie_caseGenX_unifiedLadderPos`, `lie_caseGenX_unifiedLadderNeg`,
  `lie_unifiedLadderNeg_unifiedLadderPos`, `caseGenY_eq_lie_and_neg_lie`,
  `caseGenX_eq_lie_caseGenY_sl2GenA`: unified $\mathfrak{sl}_2$ ladder commutation relations
  $[X, L_\pm] = \pm \iota L_\pm$ and $[L_-, L_+] = 2 \iota X$ together with double-commutator
  characterizations of $Y$.
* `Papers.arxiv_0909_4464.killingForm_caseGenX_caseGenY`, `killingForm_caseGenX_eq_zero_iff`,
  `eq_neg_one_smul_caseGenY_of_eq_lie`, `eq_neg_one_smul_caseGenY_of_caseGenX_eq_lie`: Killing
  orthogonality $B(X, Y) = 0$ and one-dimensional uniqueness of $\mathbb{R} \cdot Y$ inside
  $\mathrm{span}_{\mathbb{R}}\{B, Z\}$.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Section 8, Proposition 33
  (lines 1717–1746).

## Formalization Notes

* Line 1721 lists unnormalized $X = Z$ in the elliptic case, where $\mathrm{ad}(Z)$ has
  eigenvalues $\pm 2\mathrm{i}$ (`no_unnormalized_elliptic_ladder`); the normalized generator
  $X = \frac{1}{2} Z$ yields $\pm \mathrm{i}$.
* Line 1736 writes $Y = [A, X]$, whereas $[X, L_\pm] = \pm \iota L_\pm$ for $L_\pm = \pm
  \iota A + Y$ requires $Y = [X, A] = -[A,
  X]$ (`lie_sl2GenA_sign_disproof`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0909_4464

open Matrix LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma lie_sl2GenA_sl2GenZ : ⁅sl2GenA, sl2GenZ⁆ = (-2 : ℝ) • sl2GenB := by
  rw [← lie_skew sl2GenA sl2GenZ, lie_sl2GenZ_sl2GenA, neg_smul]

private lemma lie_sl2GenB_sl2GenZ : ⁅sl2GenB, sl2GenZ⁆ = (2 : ℝ) • sl2GenA := by
  rw [← lie_skew sl2GenB sl2GenZ, lie_sl2GenZ_sl2GenB, neg_smul, neg_neg]

private lemma lie_sl2GenB_sl2GenA : ⁅sl2GenB, sl2GenA⁆ = (1 / 2 : ℝ) • sl2GenZ := by
  rw [← lie_skew sl2GenB sl2GenA, lie_sl2GenA_sl2GenB, ← neg_smul]; norm_num

private lemma omega_sq_split : (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) ^ 2 = 1 := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add]; simp


/-! ### 4. Unified hypercomplex ladder operators and Killing form characterization -/

/-- Companion vector $Y = [X, A] = -[A, X] \in \mathrm{span}_{\mathbb{R}}\{B, Z\}$ of `caseGenX`. -/
def caseGenY (c : SubgroupCase) : SpecialLinear.sl (Fin 2) ℝ :=
  ⁅caseGenX c, sl2GenA⁆

/-- Explicit values of `caseGenY`: $B$ (elliptic), $-B + \frac{1}{2} Z$ (parabolic), and
$\frac{1}{2} Z$ (hyperbolic). -/
theorem caseGenY_explicit :
    caseGenY .elliptic = sl2GenB ∧
      caseGenY .parabolic = -sl2GenB + (1 / 2 : ℝ) • sl2GenZ ∧
      caseGenY .hyperbolic = (1 / 2 : ℝ) • sl2GenZ := by
  refine ⟨?_, ?_, lie_sl2GenB_sl2GenA⟩
  · simp [caseGenY, lie_sl2GenZ_sl2GenA, smul_smul]
  · simp only [caseGenY, caseGenX_parabolic, sub_lie, smul_lie, lie_sl2GenB_sl2GenA,
      lie_sl2GenZ_sl2GenA, smul_smul]
    norm_num; abel

/-- Unified hypercomplex raising operator
$L_+ = \iota A + Y \in \mathfrak{sl}_2(\mathbb{R}[\iota])$ over
`QuadraticAlgebra ℝ (caseSign c) 0`. -/
def unifiedLadderPos (c : SubgroupCase) :
    SpecialLinear.sl (Fin 2) (QuadraticAlgebra ℝ (caseSign c) 0) :=
  (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign c) 0) •
      sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) sl2GenA +
    sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) (caseGenY c)

/-- Unified hypercomplex lowering operator
$L_- = -\iota A + Y \in \mathfrak{sl}_2(\mathbb{R}[\iota])$ over
`QuadraticAlgebra ℝ (caseSign c) 0`. -/
def unifiedLadderNeg (c : SubgroupCase) :
    SpecialLinear.sl (Fin 2) (QuadraticAlgebra ℝ (caseSign c) 0) :=
  (-(QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign c) 0)) •
      sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) sl2GenA +
    sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) (caseGenY c)

/-- In $\mathfrak{sl}_2(\mathbb{R})$, $Y = [X, A] = -[A, X]$ holds for every subgroup case. -/
theorem caseGenY_eq_lie_and_neg_lie (c : SubgroupCase) :
    caseGenY c = ⁅caseGenX c, sl2GenA⁆ ∧ caseGenY c = -⁅sl2GenA, caseGenX c⁆ :=
  ⟨rfl, by rw [caseGenY, ← lie_skew (caseGenX c) sl2GenA]⟩

/-- Double commutator involution $X = [Y, A] = -[A, Y]$ across all three subgroup cases. -/
theorem caseGenX_eq_lie_caseGenY_sl2GenA (c : SubgroupCase) :
    caseGenX c = ⁅caseGenY c, sl2GenA⁆ ∧ caseGenX c = -⁅sl2GenA, caseGenY c⁆ := by
  have hexp := caseGenY_explicit
  have h1 : caseGenX c = ⁅caseGenY c, sl2GenA⁆ := by
    cases c
    · rw [hexp.1, lie_sl2GenB_sl2GenA]; rfl
    · rw [hexp.2.1, add_lie, neg_lie, smul_lie, lie_sl2GenB_sl2GenA, lie_sl2GenZ_sl2GenA,
        smul_smul, caseGenX_parabolic]
      norm_num; abel
    · rw [hexp.2.2, smul_lie, lie_sl2GenZ_sl2GenA, smul_smul, caseGenX_hyperbolic]; norm_num
  exact ⟨h1, by rw [h1, ← lie_skew (caseGenY c) sl2GenA]⟩

private lemma lie_caseGenX_caseGenY (c : SubgroupCase) :
    ⁅caseGenX c, caseGenY c⁆ = caseSign c • sl2GenA := by
  have hexp := caseGenY_explicit
  cases c
  · rw [hexp.1, caseGenX_elliptic, smul_lie, lie_sl2GenZ_sl2GenB, smul_smul, caseSign_elliptic]
    norm_num
  · rw [show caseGenY .parabolic = -caseGenX .parabolic by rw [hexp.2.1, caseGenX_parabolic]; abel,
      lie_neg, lie_self, neg_zero, caseSign_parabolic, zero_smul]
  · rw [hexp.2.2, caseGenX_hyperbolic, lie_smul, lie_sl2GenB_sl2GenZ, smul_smul,
      caseSign_hyperbolic]
    norm_num

private lemma omega_mul_omega_caseSign (c : SubgroupCase) :
    (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign c) 0) * QuadraticAlgebra.omega =
      algebraMap ℝ _ (caseSign c) := by
  ext <;> simp

/-- Unified raising commutation relation $[X, L_+] = \iota L_+$ over
`QuadraticAlgebra ℝ (caseSign c) 0`. -/
theorem lie_caseGenX_unifiedLadderPos (c : SubgroupCase) :
    ⁅sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) (caseGenX c), unifiedLadderPos c⁆ =
      (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign c) 0) • unifiedLadderPos c := by
  let R := QuadraticAlgebra ℝ (caseSign c) 0
  rw [unifiedLadderPos, lie_add, lie_smul, ← (sl2Lift R).map_lie, ← (sl2Lift R).map_lie,
    ← caseGenY, lie_caseGenX_caseGenY, map_smul, smul_add, smul_smul, omega_mul_omega_caseSign,
    IsScalarTower.algebraMap_smul, add_comm]

/-- Unified lowering commutation relation $[X, L_-] = -\iota L_-$ over
`QuadraticAlgebra ℝ (caseSign c) 0`. -/
theorem lie_caseGenX_unifiedLadderNeg (c : SubgroupCase) :
    ⁅sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) (caseGenX c), unifiedLadderNeg c⁆ =
      (-(QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign c) 0)) • unifiedLadderNeg c := by
  let R := QuadraticAlgebra ℝ (caseSign c) 0
  rw [unifiedLadderNeg, lie_add, lie_smul, ← (sl2Lift R).map_lie, ← (sl2Lift R).map_lie,
    ← caseGenY, lie_caseGenX_caseGenY, map_smul, smul_add, smul_smul, neg_mul_neg,
    omega_mul_omega_caseSign, IsScalarTower.algebraMap_smul, add_comm]

/-- Unified bracket $[L_-, L_+] = 2\iota X$ between lowering and raising operators over
`QuadraticAlgebra ℝ (caseSign c) 0`. -/
theorem lie_unifiedLadderNeg_unifiedLadderPos (c : SubgroupCase) :
    ⁅unifiedLadderNeg c, unifiedLadderPos c⁆ =
      (2 • (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign c) 0)) •
        sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0) (caseGenX c) := by
  simp only [unifiedLadderNeg, unifiedLadderPos, add_lie, lie_add, smul_lie, lie_smul,
    lie_self, smul_zero, zero_add, add_zero]
  rw [← (sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0)).map_lie,
    ← (sl2Lift (QuadraticAlgebra ℝ (caseSign c) 0)).map_lie]
  have hYA : ⁅caseGenY c, sl2GenA⁆ = caseGenX c := (caseGenX_eq_lie_caseGenY_sl2GenA c).1.symm
  have hAY : ⁅sl2GenA, caseGenY c⁆ = -caseGenX c := by rw [← lie_skew sl2GenA (caseGenY c), hYA]
  rw [hAY, hYA, map_neg, smul_neg, neg_smul, neg_neg, two_nsmul, add_smul]

/-- The companion vector $Y$ lies in $\mathrm{span}_{\mathbb{R}}\{B, Z\}$ for every subgroup
case. -/
theorem caseGenY_mem_span_BZ (c : SubgroupCase) :
    caseGenY c ∈ Submodule.span ℝ {sl2GenB, sl2GenZ} := by
  have hexp := caseGenY_explicit
  have hB : sl2GenB ∈ Submodule.span ℝ {sl2GenB, sl2GenZ} :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hZ : sl2GenZ ∈ Submodule.span ℝ {sl2GenB, sl2GenZ} :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  cases c
  · rw [hexp.1]; exact hB
  · rw [hexp.2.1]; exact Submodule.add_mem _ (Submodule.neg_mem _ hB) (Submodule.smul_mem _ _ hZ)
  · rw [hexp.2.2]; exact Submodule.smul_mem _ _ hZ

private lemma killingForm_BZ :
    killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) sl2GenB sl2GenB = 2 ∧
      killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) sl2GenZ sl2GenZ = -8 ∧
      killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) sl2GenB sl2GenZ = 0 ∧
      killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) sl2GenZ sl2GenB = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TauCeti.killingForm_slFinTwo_apply]; simp [Matrix.trace_fin_two]; norm_num
  · rw [TauCeti.killingForm_slFinTwo_apply]; simp [Matrix.trace_fin_two]; norm_num
  · rw [TauCeti.killingForm_slFinTwo_apply]; simp [Matrix.trace_fin_two]
  · rw [TauCeti.killingForm_slFinTwo_apply]; simp [Matrix.trace_fin_two]

/-- The Killing form $K(X, Y)$ of $\mathfrak{sl}_2(\mathbb{R})$ vanishes on
`(caseGenX c, caseGenY c)` for every subgroup case. -/
theorem killingForm_caseGenX_caseGenY (c : SubgroupCase) :
    killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) (caseGenX c) (caseGenY c) = 0 := by
  have hexp := caseGenY_explicit
  have hk := killingForm_BZ
  cases c
  · simp [hexp.1, hk.2.2.2]
  · simp [hexp.2.1, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]; norm_num
  · simp [hexp.2.2, hk.2.2.1]

/-- Equivalently, the adjoint `LieModule.traceForm` vanishes on `(caseGenX c, caseGenY c)` for
every subgroup case. -/
theorem traceForm_caseGenX_caseGenY (c : SubgroupCase) :
    LieModule.traceForm ℝ (SpecialLinear.sl (Fin 2) ℝ) (SpecialLinear.sl (Fin 2) ℝ)
      (caseGenX c) (caseGenY c) = 0 :=
  killingForm_caseGenX_caseGenY c

/-- First uniqueness characterization: $W = [A, X]$ determines $W = (-1) \cdot Y$ uniquely. -/
theorem eq_neg_one_smul_caseGenY_of_eq_lie (c : SubgroupCase) {W : SpecialLinear.sl (Fin 2) ℝ}
    (hW : W = ⁅sl2GenA, caseGenX c⁆) :
    W = (-1 : ℝ) • caseGenY c := by
  rw [hW, (caseGenY_eq_lie_and_neg_lie c).2, neg_one_smul, neg_neg]

/-- Second uniqueness characterization: within $\mathrm{span}_{\mathbb{R}}\{B, Z\}$, the equation
$X = [A, W]$ determines $W = (-1) \cdot Y$ uniquely. -/
theorem eq_neg_one_smul_caseGenY_of_caseGenX_eq_lie (c : SubgroupCase)
    {W : SpecialLinear.sl (Fin 2) ℝ} (hspan : W ∈ Submodule.span ℝ {sl2GenB, sl2GenZ})
    (hW : caseGenX c = ⁅sl2GenA, W⁆) :
    W = (-1 : ℝ) • caseGenY c := by
  rw [Submodule.mem_span_pair] at hspan
  rcases hspan with ⟨u, v, rfl⟩
  have had2 : ⁅sl2GenA, ⁅sl2GenA, u • sl2GenB + v • sl2GenZ⁆⁆ = u • sl2GenB + v • sl2GenZ := by
    simp only [lie_add, lie_smul, lie_sl2GenA_sl2GenB, lie_sl2GenA_sl2GenZ, smul_smul]
    rw [show u * (-1 / 2) * -2 = u by ring, show v * -2 * (-1 / 2) = v by ring, add_comm]
  calc
    u • sl2GenB + v • sl2GenZ = ⁅sl2GenA, ⁅sl2GenA, u • sl2GenB + v • sl2GenZ⁆⁆ := had2.symm
    _ = ⁅sl2GenA, caseGenX c⁆ := by rw [← hW]
    _ = (-1 : ℝ) • caseGenY c := eq_neg_one_smul_caseGenY_of_eq_lie c rfl

/-- Third uniqueness characterization: a vector $W \in \mathrm{span}_{\mathbb{R}}\{B, Z\}$ is
Killing-orthogonal to `caseGenX c` if and only if $W$ is a real scalar multiple of `caseGenY c`. -/
theorem killingForm_caseGenX_eq_zero_iff (c : SubgroupCase) {W : SpecialLinear.sl (Fin 2) ℝ}
    (hspan : W ∈ Submodule.span ℝ {sl2GenB, sl2GenZ}) :
    killingForm ℝ (SpecialLinear.sl (Fin 2) ℝ) (caseGenX c) W = 0 ↔
      ∃ r : ℝ, W = r • caseGenY c := by
  constructor
  · intro hk
    rw [Submodule.mem_span_pair] at hspan
    rcases hspan with ⟨u, v, rfl⟩
    have hexp := caseGenY_explicit
    have hbz := killingForm_BZ
    cases c
    · simp only [caseGenX_elliptic, map_add, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hbz.2.2.2, hbz.2.1, mul_zero, zero_add] at hk
      have hv : v = 0 := by linarith
      exact ⟨u, by rw [hexp.1, hv, zero_smul, add_zero]⟩
    · simp only [caseGenX_parabolic, map_sub, map_add, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hbz.1, hbz.2.1, hbz.2.2.1, hbz.2.2.2, mul_zero] at hk
      have huv : u = -2 * v := by linarith
      refine ⟨2 * v, ?_⟩
      rw [hexp.2.1, huv, smul_add, smul_neg, smul_smul,
        show (-2 * v : ℝ) = -(2 * v) by ring, neg_smul, show 2 * v * (1 / 2 : ℝ) = v by ring]
    · simp only [caseGenX_hyperbolic, map_add, map_smul, smul_eq_mul, hbz.1, hbz.2.2.1,
        mul_zero, add_zero] at hk
      have hu : u = 0 := by linarith
      refine ⟨2 * v, ?_⟩
      rw [hexp.2.2, hu, zero_smul, zero_add, smul_smul, show 2 * v * (1 / 2 : ℝ) = v by ring]
  · rintro ⟨r, rfl⟩
    rw [map_smul, killingForm_caseGenX_caseGenY, smul_eq_mul, mul_zero]

/-- Counterexample for unnormalized elliptic generator $X = Z$: over
`QuadraticAlgebra ℝ (-1) 0` ($\iota^2 = -1$), $\mathrm{ad}(Z)$ has no nonzero eigenvector with
eigenvalue $\iota$. -/
theorem no_unnormalized_elliptic_ladder :
    ¬ ∃ L : SpecialLinear.sl (Fin 2) (QuadraticAlgebra ℝ (-1) 0),
      L ≠ 0 ∧ ⁅sl2Lift (QuadraticAlgebra ℝ (-1) 0) sl2GenZ, L⁆ =
        (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (-1) 0) • L := by
  rintro ⟨L, hL, heig⟩
  set R := QuadraticAlgebra ℝ (-1) 0
  set v := sl2ABZEquiv R L
  have hLv : v 0 • sl2Lift R sl2GenA + v 1 • sl2Lift R sl2GenB + v 2 • sl2Lift R sl2GenZ = L :=
    (sl2ABZEquiv R).symm_apply_apply L
  rw [← hLv, elliptic_eigen_system_iff] at heig
  rcases heig with ⟨ha, hb, hc⟩
  have hom2 : (QuadraticAlgebra.omega : R) * QuadraticAlgebra.omega = -1 := by
    rw [QuadraticAlgebra.omega_mul_omega_eq_add]; simp
  have hc0 : v 2 = 0 := by linear_combination QuadraticAlgebra.omega * hc + v 2 * hom2
  have h3a : (3 : R) * v 0 = 0 := by
    linear_combination -QuadraticAlgebra.omega * ha + 2 * hb - v 0 * hom2
  have ha0 : v 0 = 0 := by
    have hinv : algebraMap ℝ R (1 / 3 : ℝ) * 3 = 1 := by
      rw [← map_ofNat (algebraMap ℝ R) 3, ← map_mul]; norm_num
    linear_combination algebraMap ℝ R (1 / 3 : ℝ) * h3a - v 0 * hinv
  have hb0 : v 1 = 0 := by
    rw [ha0, mul_zero] at hb
    linear_combination QuadraticAlgebra.omega * hb + v 1 * hom2
  exact hL (by rw [← hLv, ha0, hb0, hc0]; simp)

/-- Counterexample for the negated companion $Y' = [A, X] = -Y$ in the hyperbolic case:
$L'_+ = \iota A + [A, X]$ fails $[X, L'_+] = \iota L'_+$. -/
theorem lie_sl2GenA_sign_disproof :
    ⁅sl2Lift (QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) (caseGenX .hyperbolic),
        (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) •
            sl2Lift (QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) sl2GenA +
          sl2Lift (QuadraticAlgebra ℝ (caseSign .hyperbolic) 0)
            ⁅sl2GenA, caseGenX .hyperbolic⁆⁆ ≠
      (QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) •
        ((QuadraticAlgebra.omega : QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) •
            sl2Lift (QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) sl2GenA +
          sl2Lift (QuadraticAlgebra ℝ (caseSign .hyperbolic) 0)
            ⁅sl2GenA, caseGenX .hyperbolic⁆) := by
  intro h
  rw [caseGenX_hyperbolic, lie_sl2GenA_sl2GenB, map_smul, ← IsScalarTower.algebraMap_smul
    (QuadraticAlgebra ℝ (caseSign .hyperbolic) 0) (-1 / 2 : ℝ)] at h
  have h0 : (0 : QuadraticAlgebra ℝ 1 0) • sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB = 0 :=
    zero_smul _ _
  have hsys := (hyperbolic_eigen_system_iff
    (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) 0
    (algebraMap ℝ (QuadraticAlgebra ℝ 1 0) (-1 / 2 : ℝ)) QuadraticAlgebra.omega).mp
    (by rw [h0, add_zero]; exact h)
  have h1 := hsys.1
  rw [← map_ofNat (algebraMap ℝ (QuadraticAlgebra ℝ 1 0)) 2, ← map_mul,
    show (2 : ℝ) * (-1 / 2) = -1 by norm_num, map_neg, map_one, ← sq, omega_sq_split] at h1
  have hre : (-1 : ℝ) = 1 := by
    simpa [show (1 : QuadraticAlgebra ℝ 1 0).re = 1 from rfl] using
      congrArg QuadraticAlgebra.re h1
  norm_num at hre

end Papers.arxiv_0909_4464

end
