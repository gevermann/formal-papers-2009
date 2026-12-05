module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gady Kozma, "The triangle and the open triangle", arXiv:0907.1959 (v1),
https://arxiv.org/abs/0907.1959v1. Original paper copyright (c) 2009 Gady Kozma, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Complexification

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Positive Square Root of Bounded Positive Operators on Real Hilbert Spaces

Construction and uniqueness of the positive self-adjoint square root $\sqrt{T}$ of a bounded
positive operator $T \in \mathcal{B}(E)$ on a real Hilbert space $E$, used in Section 2 of
Gady Kozma, *The triangle and the open triangle* (`arXiv:0907.1959v1`), to form
$S_n = \sqrt{B_n}$ and verify
$\langle B_n B\mathbf{1}_v, B\mathbf{1}_w \rangle =
\langle S_n B\mathbf{1}_v, S_n B\mathbf{1}_w \rangle$ and $[S_n, \Phi_\varphi] = 0$.

## Construction

Because Mathlib's $C^*$-algebra continuous functional calculus (`CFC.sqrt`) requires a complex
$C^*$-algebra, we pass from $T : E \to_L[\mathbb{R}] E$ to its Hilbert-space complexification
$T_{\mathbb{C}} = \text{T.complexifyL2}$ on $E_{\mathbb{C}} = \mathrm{WithLp}\;2\;(E \oplus iE)$,
take $S_{\mathbb{C}} = \mathrm{CFC.sqrt}\;T_{\mathbb{C}}$, and show via conjugation invariance
and `CFC.sqrt_unique` that $S_{\mathbb{C}}$ leaves the real subspace $E \oplus \{0\}$ invariant.
Restricting $S_{\mathbb{C}}$ to $E$ yields `posOpSqrt T : E →L[ℝ] E`.

## Main declarations

- `Papers.arxiv_0907_1959.posOpSqrt`, `Papers.arxiv_0907_1959.posOpSqrt_def`: the bounded
  positive square root $\sqrt{T}$ (totalized to $0$ when $\neg T.\mathrm{IsPositive}$).
- `Papers.arxiv_0907_1959.posOpSqrt_complexifyL2`:
  $(\mathrm{posOpSqrt}\;T)_{\mathbb{C}} = \mathrm{CFC.sqrt}\;T_{\mathbb{C}}$ for $T \ge 0$.
- `Papers.arxiv_0907_1959.posOpSqrt_isPositive`,
  `Papers.arxiv_0907_1959.posOpSqrt_isSelfAdjoint`: positivity and self-adjointness.
- `Papers.arxiv_0907_1959.posOpSqrt_sq`, `Papers.arxiv_0907_1959.posOpSqrt_unique`:
  $(\mathrm{posOpSqrt}\;T)^2 = T$ and uniqueness among positive operators.
- `Papers.arxiv_0907_1959.posOpSqrt_commute`, `Papers.arxiv_0907_1959.posOpSqrt_comp_eq`:
  commutation with any bounded operator commuting with $T$.
- `Papers.arxiv_0907_1959.inner_posOpSqrt_self`, `Papers.arxiv_0907_1959.norm_sq_posOpSqrt`:
  quadratic-form identities $\langle \sqrt{T} x, \sqrt{T} y \rangle = \langle T x, y \rangle$ and
  $\|\sqrt{T} x\|^2 = \langle T x, x \rangle$.
-/

open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_0907_1959

public section

section Conj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev ComplexH (E : Type*) := WithLp 2 (TauCeti.Complexification E)

private noncomputable def conjL2 (z : ComplexH E) : ComplexH E :=
  WithLp.toLp 2 (TauCeti.Complexification.conj E z.ofLp)

@[simp]
private lemma ofLp_conjL2 (z : ComplexH E) :
    (conjL2 z).ofLp = TauCeti.Complexification.conj E z.ofLp := rfl

private lemma conjL2_conjL2 (z : ComplexH E) : conjL2 (conjL2 z) = z := by
  apply WithLp.ofLp_injective
  ext <;> simp

private lemma conjL2_ofReal (x : E) :
    conjL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x)) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal x) := by
  apply WithLp.ofLp_injective
  ext <;> simp

private lemma conjL2_add (z w : ComplexH E) : conjL2 (z + w) = conjL2 z + conjL2 w := by
  apply WithLp.ofLp_injective
  ext <;> simp

private lemma conjL2_smul (c : ℂ) (z : ComplexH E) : conjL2 (c • z) = star c • conjL2 z := by
  apply WithLp.ofLp_injective
  ext
  · change ((TauCeti.Complexification.conj E) (c • z.ofLp)).re =
      (starRingEnd ℂ c • (TauCeti.Complexification.conj E z.ofLp)).re
    rw [map_smulₛₗ]
  · change ((TauCeti.Complexification.conj E) (c • z.ofLp)).im =
      (starRingEnd ℂ c • (TauCeti.Complexification.conj E z.ofLp)).im
    rw [map_smulₛₗ]

private lemma norm_conjL2 (z : ComplexH E) : ‖conjL2 z‖ = ‖z‖ := by
  have hsq : ‖conjL2 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]
    simp [norm_neg]
  nlinarith [norm_nonneg (conjL2 z), norm_nonneg z]

private lemma inner_conjL2 (z w : ComplexH E) : ⟪conjL2 z, conjL2 w⟫_ℂ = star ⟪z, w⟫_ℂ := by
  apply Complex.ext
  · simp only [WithLp.complexification_re_inner, ofLp_conjL2, TauCeti.Complexification.conj_re,
      TauCeti.Complexification.conj_im, inner_neg_left, inner_neg_right, neg_neg,
      RCLike.star_def, Complex.conj_re]
  · simp only [WithLp.complexification_im_inner, ofLp_conjL2, TauCeti.Complexification.conj_re,
      TauCeti.Complexification.conj_im, inner_neg_left, inner_neg_right, RCLike.star_def,
      Complex.conj_im]
    ring

private lemma conjL2_complexifyL2 (T : E →L[ℝ] E) (z : ComplexH E) :
    conjL2 (T.complexifyL2 z) = T.complexifyL2 (conjL2 z) := by
  apply WithLp.ofLp_injective
  ext
  · simp [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re]
  · simp [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_im]

private noncomputable def conjOp (A : ComplexH E →L[ℂ] ComplexH E) :
    ComplexH E →L[ℂ] ComplexH E :=
  LinearMap.mkContinuous
    { toFun := fun z => conjL2 (A (conjL2 z))
      map_add' := fun z w => by simp [conjL2_add]
      map_smul' := fun c z => by simp [conjL2_smul] }
    ‖A‖
    (fun z => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_conjL2]
      exact (A.le_opNorm (conjL2 z)).trans_eq (by rw [norm_conjL2]))

private lemma conjOp_apply (A : ComplexH E →L[ℂ] ComplexH E) (z : ComplexH E) :
    conjOp A z = conjL2 (A (conjL2 z)) := rfl

private lemma conjOp_mul (A B : ComplexH E →L[ℂ] ComplexH E) :
    conjOp (A * B) = conjOp A * conjOp B := by
  ext z
  simp [conjOp_apply, conjL2_conjL2]

private lemma conjOp_complexifyL2 (T : E →L[ℝ] E) :
    conjOp T.complexifyL2 = T.complexifyL2 := by
  ext z
  simp [conjOp_apply, conjL2_complexifyL2, conjL2_conjL2]

private lemma isPositive_complexifyL2_of_isPositive {T : E →L[ℝ] E} (hT : T.IsPositive) :
    T.complexifyL2.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro z
  have hre : 0 ≤ (⟪T.complexifyL2 z, z⟫_ℂ).re := by
    rw [WithLp.complexification_re_inner]
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
    exact add_nonneg (hT.inner_nonneg_left _) (hT.inner_nonneg_left _)
  have him : (⟪T.complexifyL2 z, z⟫_ℂ).im = 0 := by
    rw [WithLp.complexification_im_inner]
    simp only [ContinuousLinearMap.ofLp_complexifyL2_apply,
      ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im]
    rw [hT.inner_left_eq_inner_right, real_inner_comm]
    exact sub_self _
  exact ⟨Complex.ext (by simp) (by simp [him]), hre⟩

private lemma nonneg_complexifyL2_of_isPositive {T : E →L[ℝ] E} (hT : T.IsPositive) :
    (0 : ComplexH E →L[ℂ] ComplexH E) ≤ T.complexifyL2 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_complexifyL2_of_isPositive hT)

private lemma conjOp_nonneg {A : ComplexH E →L[ℂ] ComplexH E} (hA : 0 ≤ A) : 0 ≤ conjOp A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hA ⊢
  rw [ContinuousLinearMap.isPositive_iff_complex] at hA ⊢
  intro z
  obtain ⟨hreal, hre⟩ := hA (conjL2 z)
  simp only [RCLike.re_to_complex] at hreal hre ⊢
  have hinner : ⟪conjOp A z, z⟫_ℂ = star ⟪A (conjL2 z), conjL2 z⟫_ℂ := by
    calc
      ⟪conjOp A z, z⟫_ℂ
          = ⟪conjL2 (A (conjL2 z)), conjL2 (conjL2 z)⟫_ℂ := by
              rw [conjOp_apply, conjL2_conjL2]
      _ = star ⟪A (conjL2 z), conjL2 z⟫_ℂ := inner_conjL2 (A (conjL2 z)) (conjL2 z)
  have hstar : star ⟪A (conjL2 z), conjL2 z⟫_ℂ = ⟪A (conjL2 z), conjL2 z⟫_ℂ := by
    conv_lhs => rw [← hreal]
    rw [RCLike.star_def, Complex.conj_ofReal, hreal]
  rw [hinner, hstar]
  exact ⟨hreal, hre⟩

end Conj

section Sqrt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma isPositive_of_nonneg_complexifyL2 {T : E →L[ℝ] E}
    (hTℂ : (0 : ComplexH E →L[ℂ] ComplexH E) ≤ T.complexifyL2) : T.IsPositive := by
  have hpos : T.complexifyL2.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hTℂ
  rw [ContinuousLinearMap.isPositive_iff']
  refine ⟨ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mp hpos.isSelfAdjoint, fun x => ?_⟩
  let z : ComplexH E := WithLp.toLp 2 (TauCeti.Complexification.ofReal x)
  have hre := hpos.re_inner_nonneg_left z
  simp only [RCLike.re_to_complex, WithLp.complexification_re_inner] at hre
  simpa [z, ContinuousLinearMap.ofLp_complexifyL2_apply,
    ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im] using hre

private lemma conjOp_cfc_sqrt_eq {T : E →L[ℝ] E} (hT : T.IsPositive) :
    conjOp (CFC.sqrt T.complexifyL2) = CFC.sqrt T.complexifyL2 := by
  have hTℂ : (0 : ComplexH E →L[ℂ] ComplexH E) ≤ T.complexifyL2 :=
    nonneg_complexifyL2_of_isPositive hT
  have hsq : conjOp (CFC.sqrt T.complexifyL2) * conjOp (CFC.sqrt T.complexifyL2) =
      T.complexifyL2 := by
    rw [← conjOp_mul, CFC.sqrt_mul_sqrt_self T.complexifyL2 hTℂ, conjOp_complexifyL2]
  exact (CFC.sqrt_unique hsq (conjOp_nonneg (CFC.sqrt_nonneg T.complexifyL2))).symm

private lemma cfc_sqrt_complexifyL2_ofReal_im {T : E →L[ℝ] E} (hT : T.IsPositive) (x : E) :
    (CFC.sqrt T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.im = 0 := by
  let z₀ : ComplexH E := WithLp.toLp 2 (TauCeti.Complexification.ofReal x)
  have hfix : conjL2 (CFC.sqrt T.complexifyL2 z₀) = CFC.sqrt T.complexifyL2 z₀ := by
    calc
      conjL2 (CFC.sqrt T.complexifyL2 z₀)
          = conjOp (CFC.sqrt T.complexifyL2) z₀ := by simp [conjOp_apply, z₀, conjL2_ofReal]
      _ = CFC.sqrt T.complexifyL2 z₀ := by rw [conjOp_cfc_sqrt_eq hT]
  have him : -(CFC.sqrt T.complexifyL2 z₀).ofLp.im = (CFC.sqrt T.complexifyL2 z₀).ofLp.im := by
    have := congrArg (fun w : ComplexH E => w.ofLp.im) hfix
    simpa [ofLp_conjL2] using this
  have h2 : (2 : ℝ) • (CFC.sqrt T.complexifyL2 z₀).ofLp.im = 0 := by
    rw [two_smul]
    conv_lhs => arg 1; rw [← him]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private noncomputable def posOpSqrtOfPos (T : E →L[ℝ] E) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        (CFC.sqrt T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.re
      map_add' := fun x y => by
        have h : (WithLp.toLp 2 (TauCeti.Complexification.ofReal (x + y)) : ComplexH E) =
            WithLp.toLp 2 (TauCeti.Complexification.ofReal x) +
              WithLp.toLp 2 (TauCeti.Complexification.ofReal y) := by
          apply WithLp.ofLp_injective
          ext <;> simp
        rw [h, map_add]
        rfl
      map_smul' := fun r x => by
        have h : (WithLp.toLp 2 (TauCeti.Complexification.ofReal (r • x)) : ComplexH E) =
            (r : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal x) := by
          apply WithLp.ofLp_injective
          ext <;> simp
        rw [h, map_smul]
        change ((r : ℂ) •
          (CFC.sqrt T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp).re =
          r • (CFC.sqrt T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.re
        simp }
    ‖CFC.sqrt T.complexifyL2‖
    (fun x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      let z₀ : ComplexH E := WithLp.toLp 2 (TauCeti.Complexification.ofReal x)
      have hre_le : ‖(CFC.sqrt T.complexifyL2 z₀).ofLp.re‖ ≤ ‖CFC.sqrt T.complexifyL2 z₀‖ := by
        have hsq : ‖(CFC.sqrt T.complexifyL2 z₀).ofLp.re‖ ^ 2 ≤
            ‖CFC.sqrt T.complexifyL2 z₀‖ ^ 2 := by
          rw [WithLp.complexification_norm_sq_eq]
          nlinarith [sq_nonneg ‖(CFC.sqrt T.complexifyL2 z₀).ofLp.im‖]
        nlinarith [norm_nonneg (CFC.sqrt T.complexifyL2 z₀).ofLp.re,
          norm_nonneg (CFC.sqrt T.complexifyL2 z₀)]
      calc
        ‖(CFC.sqrt T.complexifyL2 z₀).ofLp.re‖
            ≤ ‖CFC.sqrt T.complexifyL2 z₀‖ := hre_le
        _ ≤ ‖CFC.sqrt T.complexifyL2‖ * ‖z₀‖ := (CFC.sqrt T.complexifyL2).le_opNorm z₀
        _ = ‖CFC.sqrt T.complexifyL2‖ * ‖x‖ := by
          rw [WithLp.complexification_norm_toLp_ofReal])

/-- The bounded positive square root $\sqrt{T}$ of a bounded operator $T \in \mathcal{B}(E)$ on a
real Hilbert space $E$, defined via the $C^*$-functional calculus square root of the
complexification $T_{\mathbb{C}}$ when $T$ is positive, and totalized to $0$ otherwise. -/
noncomputable def posOpSqrt (T : E →L[ℝ] E) : E →L[ℝ] E :=
  @ite _ T.IsPositive (Classical.propDecidable _) (posOpSqrtOfPos T) 0

/-- Explicit formula defining `posOpSqrt T` on vectors `x : E`. -/
theorem posOpSqrt_def (T : E →L[ℝ] E) (x : E) :
    posOpSqrt T x =
      @ite _ T.IsPositive (Classical.propDecidable _)
        (CFC.sqrt T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.re
        0 := by
  unfold posOpSqrt posOpSqrtOfPos
  split_ifs <;> rfl

/-- Evaluation of `posOpSqrt T` on `x : E` when `T` is positive. -/
@[simp]
theorem posOpSqrt_apply_of_isPositive {T : E →L[ℝ] E} (hT : T.IsPositive) (x : E) :
    posOpSqrt T x =
      (CFC.sqrt T.complexifyL2 (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))).ofLp.re := by
  simp [posOpSqrt_def, hT]

/-- When `T` is not positive, `posOpSqrt T` vanishes identically. -/
@[simp]
theorem posOpSqrt_eq_zero_of_not_isPositive {T : E →L[ℝ] E} (hT : ¬ T.IsPositive) :
    posOpSqrt T = 0 := by
  simp [posOpSqrt, hT]

/-- Complexifying `posOpSqrt T` recovers the $C^*$-functional calculus square root
`CFC.sqrt T.complexifyL2` whenever `T` is positive. -/
theorem posOpSqrt_complexifyL2 {T : E →L[ℝ] E} (hT : T.IsPositive) :
    (posOpSqrt T).complexifyL2 = CFC.sqrt T.complexifyL2 := by
  symm
  rw [ContinuousLinearMap.eq_complexifyL2_iff]
  intro x
  apply WithLp.ofLp_injective
  ext
  · simp [posOpSqrt_apply_of_isPositive hT]
  · simpa using cfc_sqrt_complexifyL2_ofReal_im hT x

/-- `posOpSqrt T` is always a positive bounded operator. -/
theorem posOpSqrt_isPositive (T : E →L[ℝ] E) : (posOpSqrt T).IsPositive := by
  by_cases hT : T.IsPositive
  · apply isPositive_of_nonneg_complexifyL2
    rw [posOpSqrt_complexifyL2 hT]
    exact CFC.sqrt_nonneg T.complexifyL2
  · rw [posOpSqrt_eq_zero_of_not_isPositive hT]
    exact ContinuousLinearMap.isPositive_zero

/-- `posOpSqrt T` is always self-adjoint. -/
theorem posOpSqrt_isSelfAdjoint (T : E →L[ℝ] E) : IsSelfAdjoint (posOpSqrt T) :=
  (posOpSqrt_isPositive T).isSelfAdjoint

/-- Squaring `posOpSqrt T` recovers `T` whenever `T` is positive. -/
theorem posOpSqrt_sq {T : E →L[ℝ] E} (hT : T.IsPositive) : posOpSqrt T ^ 2 = T := by
  apply (ContinuousLinearMap.complexifyL2ₗᵢ (X := E) (Y := E)).injective
  simp only [ContinuousLinearMap.complexifyL2ₗᵢ_apply]
  calc
    (posOpSqrt T ^ 2).complexifyL2
        = ((posOpSqrt T).comp (posOpSqrt T)).complexifyL2 := by rw [sq]; rfl
    _ = (posOpSqrt T).complexifyL2 * (posOpSqrt T).complexifyL2 := by
          rw [ContinuousLinearMap.complexifyL2_comp]; rfl
    _ = CFC.sqrt T.complexifyL2 * CFC.sqrt T.complexifyL2 := by
          rw [posOpSqrt_complexifyL2 hT]
    _ = T.complexifyL2 :=
          CFC.sqrt_mul_sqrt_self T.complexifyL2 (nonneg_complexifyL2_of_isPositive hT)

/-- Pointwise square property `posOpSqrt T (posOpSqrt T x) = T x` for positive `T`. -/
theorem posOpSqrt_apply_posOpSqrt {T : E →L[ℝ] E} (hT : T.IsPositive) (x : E) :
    posOpSqrt T (posOpSqrt T x) = T x := by
  have hsq := congrArg (fun A : E →L[ℝ] E => A x) (posOpSqrt_sq hT)
  simpa [sq] using hsq

/-- Uniqueness of the positive square root: any positive operator `S` with `S ^ 2 = T` equals
`posOpSqrt T`. -/
theorem posOpSqrt_unique {S T : E →L[ℝ] E} (hS : S.IsPositive) (hST : S ^ 2 = T) :
    posOpSqrt T = S := by
  have hT : T.IsPositive := by
    rw [← hST, ContinuousLinearMap.isPositive_iff']
    refine ⟨(hS.isSelfAdjoint).pow 2, fun x => ?_⟩
    change 0 ≤ ⟪S (S x), x⟫_ℝ
    rw [hS.inner_left_eq_inner_right]
    exact real_inner_self_nonneg
  apply (ContinuousLinearMap.complexifyL2ₗᵢ (X := E) (Y := E)).injective
  simp only [ContinuousLinearMap.complexifyL2ₗᵢ_apply, posOpSqrt_complexifyL2 hT]
  have hS_sq : S.complexifyL2 * S.complexifyL2 = T.complexifyL2 := by
    calc
      S.complexifyL2 * S.complexifyL2
          = (S.comp S).complexifyL2 := by rw [ContinuousLinearMap.complexifyL2_comp]; rfl
      _ = (S ^ 2).complexifyL2 := by rw [sq]; rfl
      _ = T.complexifyL2 := by rw [hST]
  exact CFC.sqrt_unique hS_sq (nonneg_complexifyL2_of_isPositive hS)

/-- `posOpSqrt T` commutes with any bounded operator `U` commuting with `T`. -/
theorem posOpSqrt_commute {T U : E →L[ℝ] E} (hT : T.IsPositive) (hcomm : Commute T U) :
    Commute (posOpSqrt T) U := by
  have hcommℂ : Commute T.complexifyL2 U.complexifyL2 := by
    rw [Commute, SemiconjBy]
    calc
      T.complexifyL2 * U.complexifyL2
          = (T.comp U).complexifyL2 := by rw [ContinuousLinearMap.complexifyL2_comp]; rfl
      _ = (U.comp T).complexifyL2 := by
          have : T * U = U * T := hcomm
          exact congrArg ContinuousLinearMap.complexifyL2 this
      _ = U.complexifyL2 * T.complexifyL2 := by rw [ContinuousLinearMap.complexifyL2_comp]; rfl
  have hsqrt_comm : Commute (CFC.sqrt T.complexifyL2) U.complexifyL2 := by
    rw [CFC.sqrt_eq_nnrpow, CFC.nnrpow_def]
    exact hcommℂ.cfcₙ_nnreal _
  rw [Commute, SemiconjBy]
  apply (ContinuousLinearMap.complexifyL2ₗᵢ (X := E) (Y := E)).injective
  simp only [ContinuousLinearMap.complexifyL2ₗᵢ_apply]
  calc
    (posOpSqrt T * U).complexifyL2
        = ((posOpSqrt T).comp U).complexifyL2 := rfl
    _ = (posOpSqrt T).complexifyL2 * U.complexifyL2 := by
          rw [ContinuousLinearMap.complexifyL2_comp]; rfl
    _ = CFC.sqrt T.complexifyL2 * U.complexifyL2 := by rw [posOpSqrt_complexifyL2 hT]
    _ = U.complexifyL2 * CFC.sqrt T.complexifyL2 := hsqrt_comm
    _ = U.complexifyL2 * (posOpSqrt T).complexifyL2 := by rw [posOpSqrt_complexifyL2 hT]
    _ = (U.comp (posOpSqrt T)).complexifyL2 := by
          rw [ContinuousLinearMap.complexifyL2_comp]; rfl
    _ = (U * posOpSqrt T).complexifyL2 := rfl

/-- Composition form of `posOpSqrt_commute`: `T ∘L U = U ∘L T` implies
`posOpSqrt T ∘L U = U ∘L posOpSqrt T`. -/
theorem posOpSqrt_comp_eq {T U : E →L[ℝ] E} (hT : T.IsPositive) (hcomm : T ∘L U = U ∘L T) :
    posOpSqrt T ∘L U = U ∘L posOpSqrt T :=
  posOpSqrt_commute hT hcomm

/-- Inner-product factorization `⟪posOpSqrt T x, posOpSqrt T y⟫_ℝ = ⟪T x, y⟫_ℝ` for positive `T`. -/
theorem inner_posOpSqrt_self {T : E →L[ℝ] E} (hT : T.IsPositive) (x y : E) :
    ⟪posOpSqrt T x, posOpSqrt T y⟫_ℝ = ⟪T x, y⟫_ℝ := by
  rw [(posOpSqrt_isPositive T).inner_left_eq_inner_right, posOpSqrt_apply_posOpSqrt hT]
  exact (hT.inner_left_eq_inner_right x y).symm

/-- Norm-squared quadratic form identity `‖posOpSqrt T x‖ ^ 2 = ⟪T x, x⟫_ℝ` for positive `T`. -/
theorem norm_sq_posOpSqrt {T : E →L[ℝ] E} (hT : T.IsPositive) (x : E) :
    ‖posOpSqrt T x‖ ^ 2 = ⟪T x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_posOpSqrt_self hT]

/-- The positive square root of `0` is `0`. -/
@[simp]
theorem posOpSqrt_zero : posOpSqrt (0 : E →L[ℝ] E) = 0 :=
  posOpSqrt_unique ContinuousLinearMap.isPositive_zero (zero_pow two_ne_zero)

/-- The positive square root of `ContinuousLinearMap.id ℝ E` is `ContinuousLinearMap.id ℝ E`. -/
@[simp]
theorem posOpSqrt_id :
    posOpSqrt (ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E :=
  posOpSqrt_unique ContinuousLinearMap.isPositive_id (one_pow 2)

end Sqrt

end

end Papers.arxiv_0907_1959
