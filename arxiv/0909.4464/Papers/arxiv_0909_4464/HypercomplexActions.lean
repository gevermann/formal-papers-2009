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

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.RingTheory.Nilpotent.Exp
public import Papers.arxiv_0909_4464.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Homogeneous-Space Actions, Mackey Induction, and Algebraic Hypercomplex Characters

Sections 2 and 3 of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced Representations
and Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations
* `Papers.arxiv_0909_4464.existsUnique_section_decomp`, `cosetAction_eq_smul`,
  `sectionRMap_cocycle`, `mackeyIndRep_mul`, `sl2Section_act_subgroupK`,
  `sl2Section_act_subgroupNPrime`, `sl2Section_act_subgroupAPrime`, `re_hypercomplexMoebius`,
  `im_hypercomplexMoebius`, `hypercomplexMoebius_mul`.
* `Papers.arxiv_0909_4464.hypercomplex_generator_sq`, `ellipticExp_eq_cos_add_sin`,
  `parabolicAlgExp_eq_and_nilpotent_exp`, `hyperbolicExp_eq_cosh_add_sinh`,
  `dualNumber_polar_yaglom`, `subgroupK_mulEquiv_circle`, `subgroupN_mulEquiv_parabolicPosUnit`,
  `subgroupAPrime_mulEquiv_hyperbolicPosUnit`.

## Source correspondence
* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Sections 2–3
  (`\eqref{eq:g-action}`–`\eqref{eq:p-polar-yaglom}`, lines 260–540).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_0909_4464

open Matrix.SpecialLinearGroup DualNumber TrivSqZeroExt
open scoped MatrixGroups UpperHalfPlane QuadraticAlgebra DualNumber
private lemma sl2_det_eq (g : SL(2, ℝ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe; rwa [Matrix.det_fin_two] at h

private lemma of_mul_of (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma mat_mul_of (M : Matrix (Fin 2) (Fin 2) ℝ) (a₂ b₂ c₂ d₂ : ℝ) :
    M * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![M 0 0 * a₂ + M 0 1 * c₂, M 0 0 * b₂ + M 0 1 * d₂],
        ![M 1 0 * a₂ + M 1 1 * c₂, M 1 0 * b₂ + M 1 1 * d₂]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma of_eq_of_iff {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] = Matrix.of ![![a₂, b₂], ![c₂, d₂]] ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ :=
  ⟨fun h ↦ ⟨congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 0) 1,
    congr_fun (congr_fun h 1) 0, congr_fun (congr_fun h 1) 1⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ by rw [h1, h2, h3, h4]⟩

private lemma lower_row_sq_pos (g : SL(2, ℝ)) : 0 < g 1 0 ^ 2 + g 1 1 ^ 2 := by
  by_contra h
  have hc : g 1 0 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hd : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 1 1)]
  have hdet := sl2_det_eq g
  rw [hc, hd] at hdet; norm_num at hdet


/-! ### 2. Homogeneous-space sections, Mackey induction, and hypercomplex Möbius actions -/

section HomogeneousSpace

variable {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
  (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s)

/-- Every group element factors as $g = s(p(g)) r(g)$ along a section $s : G / H \to G$. -/
theorem section_mul_sectionRMap (g : G) : s (QuotientGroup.mk g) * (sectionRMap H s hs g : G) = g :=
  by rw [coe_sectionRMap, mul_inv_cancel_left]

include hs in
/-- Every element $g \in G$ admits a unique factorization $g = s(\omega) h$ with $\omega \in G / H$
and $h \in H$. -/
theorem existsUnique_section_decomp (g : G) : ∃! p : (G ⧸ H) × H, s p.1 * (p.2 : G) = g := by
  refine ⟨(QuotientGroup.mk g, sectionRMap H s hs g), section_mul_sectionRMap H s hs g, ?_⟩
  rintro ⟨q, h⟩ hgh
  dsimp only at hgh
  have hq : q = QuotientGroup.mk g := by
    rw [← hs q, ← hgh, QuotientGroup.eq, inv_mul_cancel_left]; exact h.2
  subst hq
  exact Prod.ext rfl (Subtype.ext
    (mul_left_cancel (hgh.trans (section_mul_sectionRMap H s hs g).symm)))

include hs in
/-- The section-defined action $p(g s(\omega))$ agrees with the canonical left $G$-action on
$G / H$. -/
theorem cosetAction_eq_smul (g : G) (q : G ⧸ H) : cosetAction s g q = g • q := by
  conv_rhs => rw [← hs q]
  rfl

include hs in
/-- Commutative diagram $p(g x) = g \cdot p(x)$ intertwining left translation on $G$ with
`cosetAction` on $G / H$. -/
theorem mk_mul_eq_cosetAction (g x : G) :
    QuotientGroup.mk (s := H) (g * x) = cosetAction s g (QuotientGroup.mk x) :=
  (cosetAction_eq_smul H s hs g (QuotientGroup.mk x)).symm

/-- On section images $s(\omega)$, the Mackey factor $r(s(\omega))$ is the identity of $H$. -/
@[simp]
theorem sectionRMap_self (q : G ⧸ H) : sectionRMap H s hs (s q) = 1 :=
  Subtype.ext (by rw [coe_sectionRMap, hs q, inv_mul_cancel]; rfl)

/-- Mackey cocycle identity $r((g_1 g_2)^{-1} s(\omega)) = r(g_2^{-1} s(g_1^{-1} \cdot \omega))
r(g_1^{-1} s(\omega))$ for a section $s : G / H \to G$. -/
theorem sectionRMap_cocycle (g₁ g₂ : G) (q : G ⧸ H) :
    sectionRMap H s hs ((g₁ * g₂)⁻¹ * s q) =
      sectionRMap H s hs (g₂⁻¹ * s (g₁⁻¹ • q)) * sectionRMap H s hs (g₁⁻¹ * s q) := by
  apply Subtype.ext
  have hmk1 : QuotientGroup.mk (s := H) (g₁⁻¹ * s q) = g₁⁻¹ • q :=
    cosetAction_eq_smul H s hs g₁⁻¹ q
  have hmk12 : QuotientGroup.mk (s := H) ((g₁ * g₂)⁻¹ * s q) = (g₁ * g₂)⁻¹ • q :=
    cosetAction_eq_smul H s hs (g₁ * g₂)⁻¹ q
  have hmk2 : QuotientGroup.mk (s := H) (g₂⁻¹ * s (g₁⁻¹ • q)) = (g₁ * g₂)⁻¹ • q := by
    change cosetAction s g₂⁻¹ (g₁⁻¹ • q) = (g₁ * g₂)⁻¹ • q
    rw [cosetAction_eq_smul H s hs, smul_smul, mul_inv_rev]
  rw [Subgroup.coe_mul, coe_sectionRMap, coe_sectionRMap, coe_sectionRMap, hmk1, hmk12, hmk2]
  group

/-- The Mackey induced operator of the identity element $1 \in G$ is the identity on functions
$G / H \to V$. -/
@[simp]
theorem mackeyIndRep_one {𝕜 V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (χ : H →* (V →ₗ[𝕜] V)) (f : G ⧸ H → V) :
    mackeyIndRep H s hs χ 1 f = f := by
  funext q
  rw [mackeyIndRep_apply, inv_one, one_mul, sectionRMap_self H s hs q, map_one,
    cosetAction_eq_smul H s hs 1 q, one_smul]
  rfl

/-- For any commutative subgroup $H \le G$, Mackey's induced formula satisfies the representation
composition law $\rho_\chi(g_1 g_2) f = \rho_\chi(g_1)(\rho_\chi(g_2) f)$. -/
theorem mackeyIndRep_mul {𝕜 V : Type*} [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (hcomm : ∀ x y : H, x * y = y * x) (χ : H →* (V →ₗ[𝕜] V)) (g₁ g₂ : G) (f : G ⧸ H → V) :
    mackeyIndRep H s hs χ (g₁ * g₂) f = mackeyIndRep H s hs χ g₁ (mackeyIndRep H s hs χ g₂ f) := by
  funext q
  simp only [mackeyIndRep_apply, cosetAction_eq_smul H s hs]
  rw [sectionRMap_cocycle H s hs g₁ g₂ q, hcomm, map_mul, mul_inv_rev, mul_smul]
  rfl

end HomogeneousSpace

/-- The subgroup $A \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupA_mul_comm (x y : subgroupA) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupA_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupA_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matA_add, add_comm])

/-- The subgroup $N \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupN_mul_comm (x y : subgroupN) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupN_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupN_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matN_add, add_comm])

/-- The subgroup $K \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupK_mul_comm (x y : subgroupK) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupK_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupK_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matK_add, add_comm])

/-- The subgroup $A' \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupAPrime_mul_comm (x y : subgroupAPrime) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupAPrime_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupAPrime_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matAPrime_add, add_comm])

/-- The subgroup $N' \le \mathrm{SL}_2(\mathbb{R})$ is commutative. -/
theorem subgroupNPrime_mul_comm (x y : subgroupNPrime) : x * y = y * x := by
  obtain ⟨s, hs⟩ := mem_subgroupNPrime_iff.mp x.2
  obtain ⟨t, ht⟩ := mem_subgroupNPrime_iff.mp y.2
  exact Subtype.ext (by simp only [Subgroup.coe_mul, ← hs, ← ht, ← matNPrime_add, add_comm])

private lemma sl2Section_mul_param_eq (σ : ℝ) (g : SL(2, ℝ)) (u v r : ℝ) (hv : 0 < v)
    (hr : 0 < r) (hr_sq : r ^ 2 = (g 1 0 * u + g 1 1) ^ 2 - σ * (g 1 0 * v) ^ 2)
    (hv' : 0 < (sl2BruteAct σ g (u, v)).2) :
    ((g * sl2Section u v hv : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      (sl2Section (sl2BruteAct σ g (u, v)).1 (sl2BruteAct σ g (u, v)).2 hv' :
          Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.of ![![(g 1 0 * u + g 1 1) / r, σ * g 1 0 * v / r],
          ![g 1 0 * v / r, (g 1 0 * u + g 1 1) / r]] := by
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hsqrt_v' : Real.sqrt (sl2BruteAct σ g (u, v)).2 = Real.sqrt v / r := by
    rw [sl2BruteAct_def, ← hr_sq, Real.sqrt_div hv.le, Real.sqrt_sq hr.le]
  have hu' : (sl2BruteAct σ g (u, v)).1 =
      ((g 0 0 * u + g 0 1) * (g 1 0 * u + g 1 1) - σ * g 1 0 * g 0 0 * v ^ 2) / r ^ 2 := by
    rw [sl2BruteAct_def, ← hr_sq]
  have hdet := sl2_det_eq g
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_sl2Section, coe_sl2Section, hsqrt_v', hu',
    mat_mul_of, of_mul_of, of_eq_of_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hr.ne', hsqv.ne']
  · linear_combination g 0 0 * v * hr_sq + v * (g 1 0 * u + g 1 1) * hdet +
      (g 0 0 * r ^ 2 - (g 1 0 * u + g 1 1)) * hv_sq
  · linear_combination (g 0 0 * u + g 0 1) * hr_sq + σ * g 1 0 * v ^ 2 * hdet -
      σ * g 1 0 * v * hv_sq
  · linear_combination g 1 0 * r * hv_sq
  · ring

/-- Elliptic ($\sigma = -1$, $H = K$) upper-half-plane action decomposition
$g s(u, v) = s(u', v') h$ with uniqueness of $(u', v', h)$. -/
theorem sl2Section_act_subgroupK (g : SL(2, ℝ)) (u v : ℝ) (hv : 0 < v) :
    0 < (sl2BruteAct (-1) g (u, v)).2 ∧
      ∀ hv' : 0 < (sl2BruteAct (-1) g (u, v)).2,
        (∃ h ∈ subgroupK,
          g * sl2Section u v hv =
            sl2Section (sl2BruteAct (-1) g (u, v)).1 (sl2BruteAct (-1) g (u, v)).2 hv' * h) ∧
        (∀ u₁ v₁ : ℝ, ∀ hv₁ : 0 < v₁, ∀ h₁ ∈ subgroupK,
          g * sl2Section u v hv = sl2Section u₁ v₁ hv₁ * h₁ →
            u₁ = (sl2BruteAct (-1) g (u, v)).1 ∧ v₁ = (sl2BruteAct (-1) g (u, v)).2) := by
  have hden : 0 < (g 1 0 * u + g 1 1) ^ 2 - (-1 : ℝ) * (g 1 0 * v) ^ 2 := by
    by_contra hle
    have hcv : g 1 0 * v = 0 := by nlinarith [sq_nonneg (g 1 0 * u + g 1 1), sq_nonneg (g 1 0 * v)]
    have hc : g 1 0 = 0 := (mul_eq_zero.mp hcv).resolve_right hv.ne'
    rw [hc] at hle
    have hd : g 1 1 = 0 := by nlinarith [sq_nonneg (g 1 1)]
    linarith [lower_row_sq_pos g, show g 1 0 ^ 2 + g 1 1 ^ 2 = 0 by simp [hc, hd]]
  set r := Real.sqrt ((g 1 0 * u + g 1 1) ^ 2 - (-1 : ℝ) * (g 1 0 * v) ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hden
  have hr_sq : r ^ 2 = (g 1 0 * u + g 1 1) ^ 2 - (-1 : ℝ) * (g 1 0 * v) ^ 2 :=
    Real.sq_sqrt hden.le
  set z : ℂ := ⟨g 1 0 * u + g 1 1, -(g 1 0 * v)⟩
  have hnorm : ‖z‖ = r := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; exact congrArg Real.sqrt (by dsimp [z]; ring)
  have hz : z ≠ 0 := fun h0 ↦ hr.ne' (by simpa [h0] using hnorm.symm)
  have hv'0 : 0 < (sl2BruteAct (-1) g (u, v)).2 := by rw [sl2BruteAct_def]; exact div_pos hv hden
  have hex (hv' : 0 < (sl2BruteAct (-1) g (u, v)).2) :
      g * sl2Section u v hv =
        sl2Section (sl2BruteAct (-1) g (u, v)).1 (sl2BruteAct (-1) g (u, v)).2 hv' *
          matK (Complex.arg z) := by
    apply Subtype.ext
    rw [sl2Section_mul_param_eq (-1) g u v r hv hr hr_sq hv',
      Matrix.SpecialLinearGroup.coe_mul, coe_matK]
    congr 1
    have hcos : Real.cos (Complex.arg z) = (g 1 0 * u + g 1 1) / r := by
      rw [Complex.cos_arg hz, hnorm]
    have hsin : Real.sin (Complex.arg z) = -(g 1 0 * v) / r := by rw [Complex.sin_arg, hnorm]
    rw [hcos, hsin, of_eq_of_iff]
    exact ⟨by ring, by ring, by ring, by ring⟩
  refine ⟨hv'0, fun hv' ↦ ⟨⟨matK (Complex.arg z), mem_subgroupK_iff.mpr ⟨_, rfl⟩, hex hv'⟩, ?_⟩⟩
  intro u₁ v₁ hv₁ h₁ hh₁ heq
  obtain ⟨θ, rfl⟩ := mem_subgroupK_iff.mp hh₁
  have hmat := congrArg (fun x : SL(2, ℝ) ↦ (x : Matrix (Fin 2) (Fin 2) ℝ)) heq
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    coe_sl2Section, coe_sl2Section, coe_matK, mat_mul_of, of_mul_of, of_eq_of_iff] at hmat
  obtain ⟨-, -, h10, h11⟩ := hmat
  have hsqv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsqv1 : 0 < Real.sqrt v₁ := Real.sqrt_pos.mpr hv₁
  have hv₁_eq : v₁ = (sl2BruteAct (-1) g (u, v)).2 := by
    have hsq := congrArg₂ (fun x y : ℝ ↦ x ^ 2 + y ^ 2) h10 h11
    have hrhs : (0 * Real.cos θ + 1 / Real.sqrt v₁ * -Real.sin θ) ^ 2 +
        (0 * Real.sin θ + 1 / Real.sqrt v₁ * Real.cos θ) ^ 2 = 1 / v₁ := by
      rw [zero_mul, zero_add, zero_mul, zero_add, mul_pow, mul_pow, div_pow, Real.sq_sqrt hv₁.le]
      linear_combination (1 ^ 2 / v₁) * Real.sin_sq_add_cos_sq θ
    have hlhs : (g 1 0 * Real.sqrt v + g 1 1 * 0) ^ 2 +
        (g 1 0 * (u / Real.sqrt v) + g 1 1 * (1 / Real.sqrt v)) ^ 2 = r ^ 2 / v := by
      have hterm : g 1 0 * (u / Real.sqrt v) + g 1 1 * (1 / Real.sqrt v) =
          (g 1 0 * u + g 1 1) / Real.sqrt v := by ring
      rw [mul_zero, add_zero, hterm, mul_pow, div_pow, Real.sq_sqrt hv.le, hr_sq]
      field_simp [hv.ne']; ring
    rw [hlhs, hrhs] at hsq
    rw [sl2BruteAct_def, ← hr_sq]
    field_simp [hv.ne', hv₁.ne', hr.ne'] at hsq ⊢
    linarith
  subst hv₁_eq
  refine ⟨?_, rfl⟩
  have hmat0 := congrArg (fun x : SL(2, ℝ) ↦ (x : Matrix (Fin 2) (Fin 2) ℝ))
    (heq.symm.trans (hex hv₁))
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    coe_sl2Section, coe_sl2Section, coe_matK, coe_matK, of_mul_of, of_mul_of,
    of_eq_of_iff] at hmat0
  obtain ⟨-, -, hm10, hm11⟩ := hmat0
  have hsin_eq : Real.sin θ = Real.sin (Complex.arg z) :=
    mul_left_cancel₀ (one_div_ne_zero hsqv1.ne') (by linarith)
  have hcos_eq : Real.cos θ = Real.cos (Complex.arg z) :=
    mul_left_cancel₀ (one_div_ne_zero hsqv1.ne') (by linarith)
  have hk_eq : matK θ = matK (Complex.arg z) :=
    Subtype.ext (by rw [coe_matK, coe_matK, hcos_eq, hsin_eq])
  rw [hk_eq] at heq
  have hs_eq := congrArg (fun x : SL(2, ℝ) ↦ (x : Matrix (Fin 2) (Fin 2) ℝ))
    (mul_right_cancel (heq.symm.trans (hex hv₁)))
  rw [coe_sl2Section, coe_sl2Section, of_eq_of_iff] at hs_eq
  exact (div_left_inj₀ hsqv1.ne').mp hs_eq.2.1

/-- Parabolic ($\sigma = 0$, $H = N'$) upper-half-plane action decomposition
$g s(u, v) = s(u', v') \, \mathrm{matNPrime}\!\left(\frac{c v}{c u + d}\right)$ when
$c u + d > 0$ and $v > 0$. -/
theorem sl2Section_act_subgroupNPrime (g : SL(2, ℝ)) (u v : ℝ) (hv : 0 < v)
    (hcud : 0 < g 1 0 * u + g 1 1) :
    0 < (sl2BruteAct 0 g (u, v)).2 ∧
      ∀ hv' : 0 < (sl2BruteAct 0 g (u, v)).2,
        g * sl2Section u v hv =
          sl2Section (sl2BruteAct 0 g (u, v)).1 (sl2BruteAct 0 g (u, v)).2 hv' *
            matNPrime (g 1 0 * v / (g 1 0 * u + g 1 1)) := by
  have hr_sq : (g 1 0 * u + g 1 1) ^ 2 = (g 1 0 * u + g 1 1) ^ 2 - (0 : ℝ) * (g 1 0 * v) ^ 2 := by
    ring
  refine ⟨by rw [sl2BruteAct_def, ← hr_sq]; exact div_pos hv (sq_pos_of_pos hcud),
    fun hv' ↦ Subtype.ext ?_⟩
  rw [sl2Section_mul_param_eq 0 g u v (g 1 0 * u + g 1 1) hv hcud hr_sq hv',
    Matrix.SpecialLinearGroup.coe_mul, coe_matNPrime]
  congr 1
  rw [of_eq_of_iff]
  exact ⟨div_self hcud.ne', by simp, rfl, div_self hcud.ne'⟩

/-- Hyperbolic ($\sigma = 1$, $H = A'$) upper-half-plane action decomposition
$g s(u, v) = s(u', v') h$ when $(c u + d)^2 - (c v)^2 > 0$, $c u + d > 0$, and $v > 0$. -/
theorem sl2Section_act_subgroupAPrime (g : SL(2, ℝ)) (u v : ℝ) (hv : 0 < v)
    (hcud : 0 < g 1 0 * u + g 1 1)
    (hden : 0 < (g 1 0 * u + g 1 1) ^ 2 - (g 1 0 * v) ^ 2) :
    0 < (sl2BruteAct 1 g (u, v)).2 ∧
      ∀ hv' : 0 < (sl2BruteAct 1 g (u, v)).2,
        ∃ h ∈ subgroupAPrime,
          g * sl2Section u v hv =
            sl2Section (sl2BruteAct 1 g (u, v)).1 (sl2BruteAct 1 g (u, v)).2 hv' * h := by
  have hden1 : 0 < (g 1 0 * u + g 1 1) ^ 2 - (1 : ℝ) * (g 1 0 * v) ^ 2 := by linarith
  set r := Real.sqrt ((g 1 0 * u + g 1 1) ^ 2 - (1 : ℝ) * (g 1 0 * v) ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr hden1
  have hr_sq : r ^ 2 = (g 1 0 * u + g 1 1) ^ 2 - (1 : ℝ) * (g 1 0 * v) ^ 2 := Real.sq_sqrt hden1.le
  refine ⟨by rw [sl2BruteAct_def]; exact div_pos hv hden1, fun hv' ↦ ?_⟩
  have hplus_pos : 0 < g 1 0 * u + g 1 1 + g 1 0 * v := by nlinarith
  set q := (g 1 0 * u + g 1 1 + g 1 0 * v) / r
  have hq_pos : 0 < q := div_pos hplus_pos hr
  have hq_inv : q⁻¹ = (g 1 0 * u + g 1 1 - g 1 0 * v) / r := by
    rw [inv_div]; field_simp [hplus_pos.ne', hr.ne']; linear_combination hr_sq
  set t := Real.log q
  refine ⟨matAPrime t, mem_subgroupAPrime_iff.mpr ⟨t, rfl⟩, Subtype.ext ?_⟩
  rw [sl2Section_mul_param_eq 1 g u v r hv hr hr_sq hv',
    Matrix.SpecialLinearGroup.coe_mul, coe_matAPrime]
  congr 1
  have hcosh : Real.cosh t = (g 1 0 * u + g 1 1) / r := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hq_pos, hq_inv]; dsimp only [q]; ring
  have hsinh : Real.sinh t = g 1 0 * v / r := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hq_pos, hq_inv]; dsimp only [q]; ring
  rw [hcosh, hsinh, of_eq_of_iff]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Real part of the hypercomplex Möbius transformation `hypercomplexMoebius σ g ⟨u, v⟩` agrees
with the first coordinate of `sl2BruteAct σ g (u, v)`. -/
theorem re_hypercomplexMoebius (σ : ℝ) (g : SL(2, ℝ)) (u v : ℝ) :
    (hypercomplexMoebius σ g ⟨u, v⟩).re = (sl2BruteAct σ g (u, v)).1 := by
  rw [hypercomplexMoebius_def, quadraticDiv_def, sl2BruteAct_def]
  simp only [QuadraticAlgebra.norm_def, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, smul_eq_mul, div_eq_inv_mul]
  ring

/-- Hypercomplex part of `hypercomplexMoebius σ g ⟨u, v⟩` agrees with the second coordinate of
`sl2BruteAct σ g (u, v)` for every $g \in \mathrm{SL}_2(\mathbb{R})$. -/
theorem im_hypercomplexMoebius (σ : ℝ) (g : SL(2, ℝ)) (u v : ℝ) :
    (hypercomplexMoebius σ g ⟨u, v⟩).im = (sl2BruteAct σ g (u, v)).2 := by
  have hdet := sl2_det_eq g
  rw [hypercomplexMoebius_def, quadraticDiv_def, sl2BruteAct_def]
  simp only [QuadraticAlgebra.norm_def, Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.im_smul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, smul_eq_mul, div_eq_inv_mul]
  linear_combination ((g 1 0 * u + g 1 1) ^ 2 - σ * (g 1 0 * v) ^ 2)⁻¹ * v * hdet

private lemma mul_star_eq_algebraMap_norm {σ : ℝ} (z : QuadraticAlgebra ℝ σ 0) :
    z * star z = algebraMap ℝ (QuadraticAlgebra ℝ σ 0) z.norm := by
  ext <;> simp [QuadraticAlgebra.norm_def, Algebra.algebraMap_eq_smul_one] <;> ring

private lemma norm_star_quadratic {σ : ℝ} (z : QuadraticAlgebra ℝ σ 0) :
    (star z).norm = z.norm := by simp [QuadraticAlgebra.norm_def]

/-- Fractional-linear composition law `hypercomplexMoebius σ (g₁ * g₂) w =
hypercomplexMoebius σ g₁ (hypercomplexMoebius σ g₂ w)` whenever the inner denominator has nonzero
quadratic norm. -/
theorem hypercomplexMoebius_mul (σ : ℝ) (g₁ g₂ : SL(2, ℝ)) (w : QuadraticAlgebra ℝ σ 0)
    (h₂ : (g₂ 1 0 • w + algebraMap ℝ _ (g₂ 1 1)).norm ≠ 0) :
    hypercomplexMoebius σ (g₁ * g₂) w =
      hypercomplexMoebius σ g₁ (hypercomplexMoebius σ g₂ w) := by
  set N₂ : QuadraticAlgebra ℝ σ 0 := g₂ 0 0 • w + algebraMap ℝ _ (g₂ 0 1)
  set D₂ : QuadraticAlgebra ℝ σ 0 := g₂ 1 0 • w + algebraMap ℝ _ (g₂ 1 1)
  set n₂ : ℝ := D₂.norm
  have hn₂ : n₂ ≠ 0 := h₂
  set N₁₂ : QuadraticAlgebra ℝ σ 0 := (g₁ * g₂) 0 0 • w + algebraMap ℝ _ ((g₁ * g₂) 0 1)
  set D₁₂ : QuadraticAlgebra ℝ σ 0 := (g₁ * g₂) 1 0 • w + algebraMap ℝ _ ((g₁ * g₂) 1 1)
  have hlin (p q : ℝ) :
      p • (n₂⁻¹ • (N₂ * star D₂)) + algebraMap ℝ _ q =
        n₂⁻¹ • ((p • N₂ + q • D₂) * star D₂) := by
    have hq : algebraMap ℝ (QuadraticAlgebra ℝ σ 0) q = n₂⁻¹ • (q • (D₂ * star D₂)) := by
      rw [mul_star_eq_algebraMap_norm]
      ext
      · simp only [Algebra.algebraMap_eq_smul_one, QuadraticAlgebra.re_smul,
          QuadraticAlgebra.re_one, smul_eq_mul, mul_one, n₂]
        field_simp; exact (mul_div_cancel_right₀ q h₂).symm
      · simp [Algebra.algebraMap_eq_smul_one]
    have hdist : (p • N₂ + q • D₂) * star D₂ = p • (N₂ * star D₂) + q • (D₂ * star D₂) := by
      ext <;> simp <;> ring
    rw [hdist, smul_add, ← hq, smul_smul, smul_smul, mul_comm p n₂⁻¹]
  have hN : g₁ 0 0 • N₂ + g₁ 0 1 • D₂ = N₁₂ := by
    ext <;> simp [N₂, D₂, N₁₂, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring
  have hD : g₁ 1 0 • N₂ + g₁ 1 1 • D₂ = D₁₂ := by
    ext <;> simp [N₂, D₂, D₁₂, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring
  rw [hypercomplexMoebius_def, hypercomplexMoebius_def, hypercomplexMoebius_def,
    quadraticDiv_def, quadraticDiv_def, quadraticDiv_def]
  change (D₁₂.norm)⁻¹ • (N₁₂ * star D₁₂) =
    (g₁ 1 0 • (n₂⁻¹ • (N₂ * star D₂)) + algebraMap ℝ _ (g₁ 1 1)).norm⁻¹ •
      ((g₁ 0 0 • (n₂⁻¹ • (N₂ * star D₂)) + algebraMap ℝ _ (g₁ 0 1)) *
        star (g₁ 1 0 • (n₂⁻¹ • (N₂ * star D₂)) + algebraMap ℝ _ (g₁ 1 1)))
  rw [hlin (g₁ 0 0) (g₁ 0 1), hlin (g₁ 1 0) (g₁ 1 1), hN, hD]
  have hnorm_D : (n₂⁻¹ • (D₁₂ * star D₂)).norm = n₂⁻¹ * D₁₂.norm := by
    rw [QuadraticAlgebra.norm_smul, map_mul, norm_star_quadratic, smul_eq_mul]
    change (n₂⁻¹) ^ 2 * (D₁₂.norm * n₂) = n₂⁻¹ * D₁₂.norm; field_simp [hn₂]
  have hstar_D : star (n₂⁻¹ • (D₁₂ * star D₂)) = n₂⁻¹ • (star D₁₂ * D₂) := by ext <;> simp; ring
  have hprod : (n₂⁻¹ • (N₁₂ * star D₂)) * (n₂⁻¹ • (star D₁₂ * D₂)) = n₂⁻¹ • (N₁₂ * star D₁₂) := by
    calc (n₂⁻¹ • (N₁₂ * star D₂)) * (n₂⁻¹ • (star D₁₂ * D₂))
        = (n₂⁻¹ * n₂⁻¹) • ((N₁₂ * star D₁₂) * (D₂ * star D₂)) := by
          rw [smul_mul_smul_comm]; congr 1; ring
      _ = (n₂⁻¹ * n₂⁻¹ * n₂) • (N₁₂ * star D₁₂) := by
          rw [mul_star_eq_algebraMap_norm, Algebra.algebraMap_eq_smul_one, mul_smul_one, smul_smul]
      _ = n₂⁻¹ • (N₁₂ * star D₁₂) := by congr 1; field_simp [hn₂]
  rw [hnorm_D, hstar_D, hprod, smul_smul, mul_inv_rev, inv_inv, mul_assoc,
    mul_inv_cancel₀ hn₂, mul_one]

/-- For $\sigma = -1$, `hypercomplexMoebius (-1) g` intertwines via `QuadraticAlgebra.equivComplex`
with the standard Möbius action of $\mathrm{SL}_2(\mathbb{R})$ on the complex upper half-plane
`ℍ`. -/
theorem equivComplex_hypercomplexMoebius_eq_smul (g : SL(2, ℝ)) (τ : ℍ) :
    QuadraticAlgebra.equivComplex
        (hypercomplexMoebius (-1) g (QuadraticAlgebra.equivComplex.symm (τ : ℂ))) =
      ((g • τ : ℍ) : ℂ) := by
  set z := QuadraticAlgebra.equivComplex.symm (τ : ℂ)
  have hz : z = ⟨τ.re, τ.im⟩ := QuadraticAlgebra.ext
    (by simpa [z] using (QuadraticAlgebra.re_equivComplex z).symm)
    (by simpa [z] using (QuadraticAlgebra.im_equivComplex z).symm)
  rw [hz, ← toGL_smul]
  apply Complex.ext
  · rw [QuadraticAlgebra.re_equivComplex, re_hypercomplexMoebius, sl2BruteAct_def,
      UpperHalfPlane.coe_re, UpperHalfPlane.re_smul, UpperHalfPlane.num, UpperHalfPlane.denom,
      Complex.div_re, Complex.normSq_apply]
    simp only [coe_GL_coe_matrix, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  · rw [QuadraticAlgebra.im_equivComplex, im_hypercomplexMoebius, sl2BruteAct_def,
      UpperHalfPlane.coe_im, UpperHalfPlane.im_smul_eq_div_normSq, UpperHalfPlane.denom,
      Complex.normSq_apply]
    have hdet : (toGL g).det.val = 1 := by simp
    simp only [hdet, abs_one, one_mul, coe_GL_coe_matrix, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring

private lemma snd_inv_dual (x : DualNumber ℝ) : x⁻¹.snd = -(x.fst⁻¹ * (x.snd * x.fst⁻¹)) := by
  simp [TrivSqZeroExt.snd_inv, mul_assoc]

/-- For $\sigma = 0$, `hypercomplexMoebius 0 g` intertwines via
`QuadraticAlgebra.algEquivDualNumber` with fractional-linear division $(a w + b)(c w + d)^{-1}$ in
`DualNumber ℝ` whenever $c w_1 + d \neq 0$. -/
theorem algEquivDualNumber_hypercomplexMoebius (g : SL(2, ℝ)) (w : QuadraticAlgebra ℝ 0 0)
    (hden : g 1 0 * w.re + g 1 1 ≠ 0) :
    QuadraticAlgebra.algEquivDualNumber (hypercomplexMoebius 0 g w) =
      (g 0 0 • QuadraticAlgebra.algEquivDualNumber w + algebraMap ℝ _ (g 0 1)) *
        (g 1 0 • QuadraticAlgebra.algEquivDualNumber w + algebraMap ℝ _ (g 1 1))⁻¹ := by
  have hw : w = ⟨w.re, w.im⟩ := rfl
  have hdet := sl2_det_eq g
  ext
  · rw [QuadraticAlgebra.fst_algEquivDualNumber, hw, re_hypercomplexMoebius, sl2BruteAct_def]
    simp only [zero_mul, sub_zero, fst_mul, fst_add, fst_smul, Algebra.algebraMap_eq_smul_one,
      fst_one, smul_eq_mul, mul_one, TrivSqZeroExt.fst_inv,
      QuadraticAlgebra.fst_algEquivDualNumber]
    field_simp [hden]
  · rw [QuadraticAlgebra.snd_algEquivDualNumber, hw, im_hypercomplexMoebius, sl2BruteAct_def]
    simp only [zero_mul, sub_zero, DualNumber.snd_mul, fst_add, snd_add, fst_smul, snd_smul,
      Algebra.algebraMap_eq_smul_one, fst_one, snd_one, smul_eq_mul, mul_one, mul_zero, add_zero,
      TrivSqZeroExt.fst_inv, snd_inv_dual, QuadraticAlgebra.fst_algEquivDualNumber,
      QuadraticAlgebra.snd_algEquivDualNumber]
    field_simp [hden]
    linear_combination -w.im * hdet

/-! ### 3. Algebraic hypercomplex characters, polar decompositions, and unit cycles -/

/-- Squares of the elliptic ($\mathrm{i}^2 = -1$), parabolic ($\varepsilon^2 = 0$), and hyperbolic
($\epsilon^2 = 1$) hypercomplex generators. -/
theorem hypercomplex_generator_sq :
    (Complex.I : ℂ) ^ 2 = -1 ∧
      (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 ∧
      (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) ^ 2 = 1 :=
  ⟨Complex.I_sq, DualNumber.eps_pow_two, by ext <;> simp [sq]⟩

/-- Unified hypercomplex unit relation $\iota^2 = \sigma$ in `QuadraticAlgebra ℝ σ 0`. -/
theorem hypercomplex_unit_sq (σ : ℝ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra ℝ σ 0) ^ 2 = algebraMap ℝ _ σ := by
  ext <;> simp [sq, Algebra.algebraMap_eq_smul_one]

/-- Conjugation $\overline{x + \mathrm{i} y} = x - \mathrm{i} y$ in $\mathbb{C}$,
$\overline{x + \varepsilon y} = x - \varepsilon y$ in `DualNumber ℝ`, and
$\overline{x + \epsilon y} = x - \epsilon y$ in `QuadraticAlgebra ℝ 1 0`. -/
theorem hypercomplex_conj_formulas (x y : ℝ) :
    star ((x : ℂ) + y * Complex.I) = (x : ℂ) - y * Complex.I ∧
      dualAlgConj (inl x + y • eps) = inl x - y • eps ∧
      star (algebraMap ℝ (QuadraticAlgebra ℝ 1 0) x + y • QuadraticAlgebra.omega) =
        algebraMap ℝ (QuadraticAlgebra ℝ 1 0) x - y • QuadraticAlgebra.omega :=
  ⟨by simp [sub_eq_add_neg], by ext <;> simp, by ext <;> simp⟩

/-- Elliptic Euler formula $e^{\mathrm{i} t} = \cos t + \mathrm{i} \sin t$. -/
theorem ellipticExp_eq_cos_add_sin (t : ℝ) :
    ellipticExp t = Real.cos t + Real.sin t * Complex.I := by
  change Complex.exp (Complex.I * t) = _
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Parabolic Euler formula $e^{\varepsilon t} = 1 + \varepsilon t$ and agreement with the
nilpotent algebra exponential `IsNilpotent.exp (t • ε)`. -/
theorem parabolicAlgExp_eq_and_nilpotent_exp (t : ℝ) :
    parabolicAlgExp t = 1 + t • eps ∧ parabolicAlgExp t = IsNilpotent.exp (t • (eps : ℝ[ε])) := by
  refine ⟨by ext <;> simp, ?_⟩
  have hnil : (t • (eps : ℝ[ε])) ^ 2 = 0 := by rw [smul_pow, DualNumber.eps_pow_two, smul_zero]
  rw [IsNilpotent.exp_eq_sum hnil, Finset.sum_range_succ, Finset.sum_range_one]
  ext <;> simp

/-- Hyperbolic Euler formula $e^{\epsilon t} = \cosh t + \epsilon \sinh t$ in
`QuadraticAlgebra ℝ 1 0`. -/
theorem hyperbolicExp_eq_cosh_add_sinh (t : ℝ) :
    hyperbolicExp t =
      algebraMap ℝ (QuadraticAlgebra ℝ 1 0) (Real.cosh t) +
        Real.sinh t • QuadraticAlgebra.omega := by
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Group homomorphism law $e^{\mathrm{i}(s + t)} = e^{\mathrm{i} s} e^{\mathrm{i} t}$ for the
elliptic exponential. -/
theorem ellipticExp_add (s t : ℝ) : ellipticExp (s + t) = ellipticExp s * ellipticExp t := by
  change Complex.exp (Complex.I * ↑(s + t)) =
    Complex.exp (Complex.I * ↑s) * Complex.exp (Complex.I * ↑t)
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Group homomorphism law $e^{\varepsilon(s + t)} = e^{\varepsilon s} e^{\varepsilon t}$ for the
parabolic algebraic exponential. -/
theorem parabolicAlgExp_add (s t : ℝ) :
    parabolicAlgExp (s + t) = parabolicAlgExp s * parabolicAlgExp t := by
  ext <;> simp [add_comm]

/-- Group homomorphism law $e^{\epsilon(s + t)} = e^{\epsilon s} e^{\epsilon t}$ for the hyperbolic
exponential. -/
theorem hyperbolicExp_add (s t : ℝ) :
    hyperbolicExp (s + t) = hyperbolicExp s * hyperbolicExp t := by
  ext <;> simp [Real.cosh_add, Real.sinh_add]; ring

/-- Squared moduli $w \bar{w}$ in the elliptic ($x^2 + y^2$), parabolic ($x^2$), and hyperbolic
($x^2 - y^2$) algebras. -/
theorem hypercomplex_mul_conj_moduli (x y : ℝ) :
    ((x : ℂ) + y * Complex.I) * star ((x : ℂ) + y * Complex.I) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ∧
      (inl x + y • eps) * dualAlgConj (inl x + y • eps) = inl (x ^ 2) ∧
      (⟨x, y⟩ : QuadraticAlgebra ℝ 1 0) * star (⟨x, y⟩ : QuadraticAlgebra ℝ 1 0) =
        algebraMap ℝ _ (x ^ 2 - y ^ 2) := by
  refine ⟨?_, by ext <;> simp [sq]; ring, ?_⟩
  · apply Complex.ext <;> simp [sq]; ring
  · ext <;> simp [Algebra.algebraMap_eq_smul_one, sq] <;> ring

/-- Multiplication by `ellipticExp t`, `parabolicAlgExp t`, and `hyperbolicExp t` preserves the
respective squared moduli. -/
theorem hypercomplex_exp_preserves_modulus (t : ℝ) (z : ℂ) (w : DualNumber ℝ)
    (h : QuadraticAlgebra ℝ 1 0) :
    Complex.normSq (ellipticExp t * z) = Complex.normSq z ∧
      (parabolicAlgExp t * w) * dualAlgConj (parabolicAlgExp t * w) = w * dualAlgConj w ∧
      (hyperbolicExp t * h).norm = h.norm := by
  refine ⟨?_, by ext <;> simp; ring, ?_⟩
  · rw [map_mul, ellipticExp_eq_cos_add_sin]
    have h1 : Complex.normSq ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) = 1 := by
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      linear_combination Real.cos_sq_add_sin_sq t
    rw [h1, one_mul]
  · rw [map_mul]
    have h1 : (hyperbolicExp t).norm = 1 := by
      rw [QuadraticAlgebra.norm_def, re_hyperbolicExp, im_hyperbolicExp]
      linear_combination Real.cosh_sq_sub_sinh_sq t
    rw [h1, one_mul]

/-- Elliptic inverse-tangent argument recovery $\arctan(\mathrm{Im}\,e^{\mathrm{i} t} /
\mathrm{Re}\,e^{\mathrm{i} t}) = t$ for $t \in (-\frac{\pi}{2}, \frac{\pi}{2})$. -/
theorem arctan_ellipticExp {t : ℝ} (ht : t ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.arctan ((ellipticExp t).im / (ellipticExp t).re) = t := by
  rw [ellipticExp_eq_cos_add_sin]
  have hre : ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I).re = Real.cos t := by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have him : ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I).im = Real.sin t := by
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  rw [hre, him, ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith [ht.1]) ht.2

/-- Parabolic algebraic argument recovery $\frac{\mathrm{Im}\,e^{\varepsilon t}}
{\mathrm{Re}\,e^{\varepsilon t}} = t$ for all $t \in \mathbb{R}$. -/
theorem arg_parabolicAlgExp (t : ℝ) : (parabolicAlgExp t).snd / (parabolicAlgExp t).fst = t := by
  simp

/-- Hyperbolic inverse-hyperbolic-tangent argument recovery
$\mathrm{artanh}(\mathrm{Im}\,e^{\epsilon t} / \mathrm{Re}\,e^{\epsilon t}) = t$ for all
$t \in \mathbb{R}$. -/
theorem artanh_hyperbolicExp (t : ℝ) :
    Real.artanh ((hyperbolicExp t).im / (hyperbolicExp t).re) = t := by
  rw [re_hyperbolicExp, im_hyperbolicExp, ← Real.tanh_eq_sinh_div_cosh, Real.artanh_tanh]

/-- Galilean shear action $e^{\varepsilon x} (a + \varepsilon b) = a + \varepsilon (a x + b)$ on
`DualNumber ℝ`. -/
theorem parabolicAlgExp_mul_inl_add_eps (x a b : ℝ) :
    parabolicAlgExp x * (inl a + b • eps) = inl a + (a * x + b) • eps := by
  ext <;> simp; ring

/-- Yaglom polar decomposition $u + \varepsilon v = u (1 + \varepsilon \frac{v}{u}) =
u e^{\varepsilon (v / u)}$ of a dual number with $u \neq 0$. -/
theorem dualNumber_polar_yaglom {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    inl u + v • eps = inl u * ((1 : ℝ[ε]) + (v / u) • eps) ∧
      inl u + v • eps = inl u * parabolicAlgExp (v / u) := by
  refine ⟨?_, ?_⟩ <;> (ext <;> simp [mul_div_cancel₀ _ hu])

/-- Characterization of the unit circle (`‖z‖ ^ 2 = 1`), the parabolic unit strip
($(w \bar{w})_1 = 1 \iff w_1 = \pm 1$), and the unit hyperbola
($z \in \mathrm{unitary}(\mathbb{R}[\epsilon]) \iff z_1^2 - z_2^2 = 1$). -/
theorem hypercomplex_unit_loci (z : ℂ) (w : DualNumber ℝ) (h : QuadraticAlgebra ℝ 1 0) :
    (‖z‖ ^ 2 = 1 ↔ z ∈ Submonoid.unitSphere ℂ) ∧
      ((w * dualAlgConj w).fst = 1 ↔ w.fst = 1 ∨ w.fst = -1) ∧
      (h ∈ unitary (QuadraticAlgebra ℝ 1 0) ↔ h.re ^ 2 - h.im ^ 2 = 1) ∧
      (h.norm = 1 ↔ h.re ^ 2 - h.im ^ 2 = 1) := by
  refine ⟨?_, by simp [← sq, sq_eq_one_iff], ?_, by simp [QuadraticAlgebra.norm_def, sq]⟩
  · change ‖z‖ ^ 2 = 1 ↔ z ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, sq_eq_one_iff]
    exact ⟨fun h1 ↦ h1.resolve_right (by linarith [norm_nonneg z]), fun h1 ↦ Or.inl h1⟩
  · rw [Unitary.mem_iff, mul_comm (star h) h, and_self, mul_star_eq_algebraMap_norm]
    constructor
    · intro h1
      have hre := congrArg QuadraticAlgebra.re h1
      simpa [QuadraticAlgebra.norm_def, Algebra.algebraMap_eq_smul_one, sq] using hre
    · intro h1
      ext <;> simp [QuadraticAlgebra.norm_def, Algebra.algebraMap_eq_smul_one, ← sq, h1]

/-- Positive branch $\{ w \in \mathbb{R}[\varepsilon] \mid w_1 = 1 \}$ of the parabolic unit strip
as a multiplicative submonoid of `DualNumber ℝ`. -/
def parabolicPosUnitSubmonoid : Submonoid (DualNumber ℝ) where
  carrier := { w : DualNumber ℝ | w.fst = 1 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, fst_mul] at ha hb ⊢
    rw [ha, hb, mul_one]

/-- Positive branch $\{ z \in \mathbb{R}[\epsilon] \mid z.\mathrm{norm} = 1 \land z_1 > 0 \}$ of
the unit hyperbola as a multiplicative submonoid of `QuadraticAlgebra ℝ 1 0`. -/
def hyperbolicPosUnitSubmonoid : Submonoid (QuadraticAlgebra ℝ 1 0) where
  carrier := { z : QuadraticAlgebra ℝ 1 0 | z.norm = 1 ∧ 0 < z.re }
  one_mem' := ⟨by simp, zero_lt_one⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [map_mul, ha.1, hb.1, mul_one], ?_⟩
    have ha' : a.re ^ 2 - a.im ^ 2 = 1 := by simpa [QuadraticAlgebra.norm_def, sq] using ha.1
    have hb' : b.re ^ 2 - b.im ^ 2 = 1 := by simpa [QuadraticAlgebra.norm_def, sq] using hb.1
    have hprod_pos : 0 < a.re * b.re := mul_pos ha.2 hb.2
    have hdiff : (a.re * b.re) ^ 2 - (a.im * b.im) ^ 2 = a.im ^ 2 + b.im ^ 2 + 1 := by
      linear_combination b.re ^ 2 * ha' + (a.im ^ 2 + 1) * hb'
    simp only [QuadraticAlgebra.re_mul]
    nlinarith [sq_nonneg a.im, sq_nonneg b.im, sq_nonneg (a.re * b.re + a.im * b.im)]

private lemma matK_row0 (t : ℝ) : matK t 0 0 = Real.cos t ∧ matK t 0 1 = Real.sin t :=
  ⟨by rw [coe_matK]; simp, by rw [coe_matK]; simp⟩
private lemma matN_entry01 (t : ℝ) : matN t 0 1 = t := by rw [coe_matN]; simp
private lemma matAPrime_row0 (t : ℝ) :
    matAPrime t 0 0 = Real.cosh t ∧ matAPrime t 0 1 = Real.sinh t :=
  ⟨by rw [coe_matAPrime]; simp, by rw [coe_matAPrime]; simp⟩

/-- Multiplicative group isomorphism between the rotation subgroup $K \le \mathrm{SL}_2(\mathbb{R})$
and the unit circle `Circle`. -/
def subgroupK_mulEquiv_circle : subgroupK ≃* Circle where
  toFun g := ⟨(g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I, by
    rcases g with ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := mem_subgroupK_iff.mp hg
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, (matK_row0 t).1, (matK_row0 t).2]
    simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using Complex.norm_cos_add_sin_mul_I t⟩
  invFun z := ⟨⟨Matrix.of ![![(z : ℂ).re, (z : ℂ).im], ![-(z : ℂ).im, (z : ℂ).re]], by
      have hz := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hz
      rw [Matrix.det_fin_two_of]; linarith⟩, by
    refine mem_subgroupK_iff.mpr ⟨Complex.arg (z : ℂ), Subtype.ext ?_⟩
    rw [coe_matK, Complex.cos_arg (Circle.coe_ne_zero z), Complex.sin_arg, Circle.norm_coe,
      div_one, div_one]⟩
  left_inv := by
    rintro ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := mem_subgroupK_iff.mp hg
    apply Subtype.ext; apply Subtype.ext
    have hre : ((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I).re = Real.cos t := by
      rw [(matK_row0 t).1, (matK_row0 t).2]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have him : ((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I).im = Real.sin t := by
      rw [(matK_row0 t).1, (matK_row0 t).2]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    change Matrix.of ![![((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I).re,
        ((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I).im],
      ![-((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I).im,
        ((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I).re]] = (matK t : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hre, him, coe_matK]
  right_inv z := Circle.ext (by simp)
  map_mul' := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    obtain ⟨s, rfl⟩ := mem_subgroupK_iff.mp hg₁
    obtain ⟨t, rfl⟩ := mem_subgroupK_iff.mp hg₂
    apply Circle.ext
    change ((matK s * matK t) 0 0 : ℂ) + ((matK s * matK t) 0 1 : ℂ) * Complex.I =
      ((matK s 0 0 : ℂ) + (matK s 0 1 : ℂ) * Complex.I) *
        ((matK t 0 0 : ℂ) + (matK t 0 1 : ℂ) * Complex.I)
    rw [← matK_add, (matK_row0 (s + t)).1, (matK_row0 (s + t)).2, (matK_row0 s).1,
      (matK_row0 s).2, (matK_row0 t).1, (matK_row0 t).2, Real.cos_add, Real.sin_add]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
/-- Coercion of `subgroupK_mulEquiv_circle g` to `ℂ`. -/
theorem coe_subgroupK_mulEquiv_circle (g : subgroupK) :
    (subgroupK_mulEquiv_circle g : ℂ) = (g.1 0 0 : ℂ) + (g.1 0 1 : ℂ) * Complex.I := rfl
/-- Multiplicative isomorphism between the parabolic subgroup $N \le \mathrm{SL}_2(\mathbb{R})$ and
the positive unit-strip branch `parabolicPosUnitSubmonoid`. -/
def subgroupN_mulEquiv_parabolicPosUnit : subgroupN ≃* parabolicPosUnitSubmonoid where
  toFun g := ⟨parabolicAlgExp (g.1 0 1), fst_parabolicAlgExp (g.1 0 1)⟩
  invFun w := ⟨matN w.1.snd, mem_subgroupN_iff.mpr ⟨w.1.snd, rfl⟩⟩
  left_inv := by
    rintro ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := mem_subgroupN_iff.mp hg
    apply Subtype.ext
    change matN ((parabolicAlgExp (matN t 0 1)).snd) = matN t
    rw [matN_entry01, snd_parabolicAlgExp]
  right_inv w := Subtype.ext (by
    ext
    · rw [fst_parabolicAlgExp]; exact w.2.symm
    · change (parabolicAlgExp (matN w.1.snd 0 1)).snd = w.1.snd
      rw [snd_parabolicAlgExp, matN_entry01])
  map_mul' := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    obtain ⟨s, rfl⟩ := mem_subgroupN_iff.mp hg₁
    obtain ⟨t, rfl⟩ := mem_subgroupN_iff.mp hg₂
    apply Subtype.ext
    change parabolicAlgExp ((matN s * matN t) 0 1) =
      parabolicAlgExp (matN s 0 1) * parabolicAlgExp (matN t 0 1)
    rw [← matN_add, matN_entry01, matN_entry01, matN_entry01, parabolicAlgExp_add]

/-- Multiplicative isomorphism between the hyperbolic subgroup $A' \le \mathrm{SL}_2(\mathbb{R})$
and the positive unit-hyperbola branch `hyperbolicPosUnitSubmonoid`. -/
def subgroupAPrime_mulEquiv_hyperbolicPosUnit : subgroupAPrime ≃* hyperbolicPosUnitSubmonoid where
  toFun g := ⟨⟨g.1 0 0, g.1 0 1⟩, by
    rcases g with ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := mem_subgroupAPrime_iff.mp hg
    refine ⟨?_, ?_⟩
    · simp only [QuadraticAlgebra.norm_def, (matAPrime_row0 t).1, (matAPrime_row0 t).2]
      linear_combination Real.cosh_sq_sub_sinh_sq t
    · simpa [(matAPrime_row0 t).1] using Real.cosh_pos t⟩
  invFun z := ⟨⟨Matrix.of ![![z.1.re, z.1.im], ![z.1.im, z.1.re]], by
      rw [Matrix.det_fin_two_of]; simpa [QuadraticAlgebra.norm_def] using z.2.1⟩, by
    have hnorm : z.1.re ^ 2 - z.1.im ^ 2 = 1 := by
      simpa [QuadraticAlgebra.norm_def, sq] using z.2.1
    have hplus : 0 < z.1.re + z.1.im := by nlinarith [z.2.2]
    have hinv : (z.1.re + z.1.im)⁻¹ = z.1.re - z.1.im := by
      field_simp [hplus.ne']; linear_combination -hnorm
    refine mem_subgroupAPrime_iff.mpr ⟨Real.log (z.1.re + z.1.im), Subtype.ext ?_⟩
    rw [coe_matAPrime]
    have hcosh : Real.cosh (Real.log (z.1.re + z.1.im)) = z.1.re := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hplus, hinv]; ring
    have hsinh : Real.sinh (Real.log (z.1.re + z.1.im)) = z.1.im := by
      rw [Real.sinh_eq, Real.exp_neg, Real.exp_log hplus, hinv]; ring
    rw [hcosh, hsinh]⟩
  left_inv := by
    rintro ⟨g, hg⟩
    obtain ⟨t, rfl⟩ := mem_subgroupAPrime_iff.mp hg
    apply Subtype.ext; apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [coe_matAPrime, (matAPrime_row0 t).1, (matAPrime_row0 t).2]
  right_inv z := Subtype.ext (QuadraticAlgebra.ext rfl rfl)
  map_mul' := by
    rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    obtain ⟨s, rfl⟩ := mem_subgroupAPrime_iff.mp hg₁
    obtain ⟨t, rfl⟩ := mem_subgroupAPrime_iff.mp hg₂
    apply Subtype.ext
    change (⟨(matAPrime s * matAPrime t) 0 0, (matAPrime s * matAPrime t) 0 1⟩ :
        QuadraticAlgebra ℝ 1 0) =
      ⟨matAPrime s 0 0, matAPrime s 0 1⟩ * ⟨matAPrime t 0 0, matAPrime t 0 1⟩
    rw [← matAPrime_add, (matAPrime_row0 (s + t)).1, (matAPrime_row0 (s + t)).2,
      (matAPrime_row0 s).1, (matAPrime_row0 s).2, (matAPrime_row0 t).1, (matAPrime_row0 t).2]
    ext <;> simp [Real.cosh_add, Real.sinh_add]; ring

end Papers.arxiv_0909_4464
end
