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

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.Algebra.QuadraticAlgebra.DualNumber
public import TauCeti.Algebra.QuadraticAlgebra.Split
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic
public import TauCeti.FieldTheory.RealClosure.Complexification

/-!
# Core Definitions for Induced Representations and Hypercomplex Numbers

This module establishes the shared canonical carriers, subgroup families of
$\mathrm{SL}_2(\mathbb{R})$, homogeneous-space sections and Mackey cocycles, unified hypercomplex
algebras `QuadraticAlgebra ℝ σ 0` ($\iota^2 = \sigma \in \{-1, 0, 1\}$), parabolic Cayley-Möbius
rotations, parabolic moduli and arguments, parabolic multiplication and exotic linear operations,
induced representations on upper half-planes, and $\mathfrak{sl}_2$ Lie algebra generators for the
formalization of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced Representations and
Hypercomplex Numbers* (`arXiv:0909.4464v6`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.matA`, `matN`, `matK`, `matAPrime`, `matNPrime` and corresponding
  subgroups `subgroupA`, `subgroupN`, `subgroupK`, `subgroupAPrime`, `subgroupNPrime` of `SL(2, ℝ)`.
* `Papers.arxiv_0909_4464.cosetAction`, `sectionRMap`, `mackeyIndRep`, and `sl2Section`:
  homogeneous-space section geometry and Mackey induced representations.
* `Papers.arxiv_0909_4464.sl2BruteAct`, `quadraticDiv`, and `hypercomplexMoebius`:
  $\mathrm{SL}_2(\mathbb{R})$ fractional-linear actions over `QuadraticAlgebra ℝ σ 0`.
* `Papers.arxiv_0909_4464.parabolicRotN`, `parabolicRotNPrime`, `parabolicModN`,
  `parabolicModNPrime`, `parabolicArgN`, `parabolicArgNPrime`, `parabolicConj`, `parabolicMulN`,
  `parabolicMulNPrime`, `parabolicSMulN`, `parabolicSMulNPrime`, `parabolicAddN`,
  `parabolicAddNPrime`, and `HomogPolar`: geometric parabolic structures on dual numbers.
* `Papers.arxiv_0909_4464.discreteIndRep`, `DualUpperHalfPlane`, `parabolicComplexIndRep`,
  `parabolicAlgIndRep`, `parabolicGeomIndRep`: induced representations on upper half-planes.
* `Papers.arxiv_0909_4464.sl2GenA`, `sl2GenB`, `sl2GenZ`: $\mathfrak{sl}_2$ basis elements.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464v6`, equations
  `\eqref{eq:a-subgroup}`–`\eqref{eq:np-subgroup}`, `\eqref{eq:g-action}`–`\eqref{eq:def-ind}`,
  `\eqref{eq:par-cayley}`–`\eqref{eq:p-add-norm-exotic}`,
  `\eqref{eq:k-character}`–`\eqref{eq:inner-product}`, and `\eqref{eq:sl2-commutator}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0909_4464

open Matrix Matrix.SpecialLinearGroup MeasureTheory DualNumber TrivSqZeroExt
open scoped MatrixGroups UpperHalfPlane

/-! ### 1. One-parameter subgroups of `SL(2, ℝ)` -/

/-- Diagonal hyperbolic one-parameter element
$\mathrm{diag}(e^t, e^{-t}) \in \mathrm{SL}_2(\mathbb{R})$. -/
def matA (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.exp t, 0], ![0, Real.exp (-t)]], by
    simp [Matrix.det_fin_two_of, ← Real.exp_add]⟩

@[simp]
theorem coe_matA (t : ℝ) :
    (matA t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![Real.exp t, 0], ![0, Real.exp (-t)]] := rfl

@[simp]
theorem matA_zero : matA 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matA_add (s t : ℝ) : matA (s + t) = matA s * matA t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_add, neg_add_rev, mul_comm]

/-- Upper unitriangular parabolic element
$\begin{pmatrix} 1 & t \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def matN (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, t], ![0, 1]], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem coe_matN (t : ℝ) :
    (matN t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, t], ![0, 1]] := rfl

@[simp]
theorem matN_zero : matN 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matN_add (s t : ℝ) : matN (s + t) = matN s * matN t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- Elliptic rotation element
$\begin{pmatrix} \cos t & \sin t \\ -\sin t & \cos t \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
def matK (t : ℝ) : SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.rotation t

theorem matK_def (t : ℝ) : matK t = Matrix.SpecialLinearGroup.rotation t := rfl

@[simp]
theorem coe_matK (t : ℝ) :
    (matK t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos t, Real.sin t], ![-Real.sin t, Real.cos t]] := by
  rw [matK_def, Matrix.SpecialLinearGroup.coe_rotation]

@[simp]
theorem matK_zero : matK 0 = 1 := Matrix.SpecialLinearGroup.rotation_zero

theorem matK_add (s t : ℝ) : matK (s + t) = matK s * matK t :=
  Matrix.SpecialLinearGroup.rotation_add s t

/-- Symmetric hyperbolic element
$\begin{pmatrix} \cosh t & \sinh t \\ \sinh t & \cosh t \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$. -/
def matAPrime (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cosh_sq_sub_sinh_sq t⟩

@[simp]
theorem coe_matAPrime (t : ℝ) :
    (matAPrime t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cosh t, Real.sinh t], ![Real.sinh t, Real.cosh t]] := rfl

@[simp]
theorem matAPrime_zero : matAPrime 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matAPrime_add (s t : ℝ) : matAPrime (s + t) = matAPrime s * matAPrime t := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Real.cosh_add, Real.sinh_add] <;> ring

/-- Lower unitriangular parabolic element
$\begin{pmatrix} 1 & 0 \\ t & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$. -/
def matNPrime (t : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of ![![1, 0], ![t, 1]], by simp [Matrix.det_fin_two_of]⟩

@[simp]
theorem coe_matNPrime (t : ℝ) :
    (matNPrime t : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![t, 1]] := rfl

@[simp]
theorem matNPrime_zero : matNPrime 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem matNPrime_add (s t : ℝ) : matNPrime (s + t) = matNPrime s * matNPrime t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $A$. -/
def homA : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matA (Multiplicative.toAdd x)
  map_one' := matA_zero
  map_mul' _ _ := matA_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $N$. -/
def homN : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matN (Multiplicative.toAdd x)
  map_one' := matN_zero
  map_mul' _ _ := matN_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $K$. -/
def homK : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matK (Multiplicative.toAdd x)
  map_one' := matK_zero
  map_mul' _ _ := matK_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $A'$. -/
def homAPrime : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matAPrime (Multiplicative.toAdd x)
  map_one' := matAPrime_zero
  map_mul' _ _ := matAPrime_add _ _

/-- Group homomorphism `Multiplicative ℝ →* SL(2, ℝ)` parametrizing subgroup $N'$. -/
def homNPrime : Multiplicative ℝ →* SL(2, ℝ) where
  toFun x := matNPrime (Multiplicative.toAdd x)
  map_one' := matNPrime_zero
  map_mul' _ _ := matNPrime_add _ _

/-- The diagonal hyperbolic one-parameter subgroup $A \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupA : Subgroup SL(2, ℝ) := homA.range

/-- The upper unitriangular parabolic subgroup $N \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupN : Subgroup SL(2, ℝ) := homN.range

/-- The compact rotation subgroup $K = \mathrm{SO}(2) \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupK : Subgroup SL(2, ℝ) := homK.range

/-- The symmetric hyperbolic subgroup $A' \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupAPrime : Subgroup SL(2, ℝ) := homAPrime.range

/-- The lower unitriangular parabolic subgroup $N' \le \mathrm{SL}_2(\mathbb{R})$. -/
def subgroupNPrime : Subgroup SL(2, ℝ) := homNPrime.range

@[simp]
theorem mem_subgroupA_iff {g : SL(2, ℝ)} : g ∈ subgroupA ↔ ∃ t : ℝ, matA t = g :=
  Multiplicative.ofAdd.surjective.exists

@[simp]
theorem mem_subgroupN_iff {g : SL(2, ℝ)} : g ∈ subgroupN ↔ ∃ t : ℝ, matN t = g :=
  Multiplicative.ofAdd.surjective.exists

@[simp]
theorem mem_subgroupK_iff {g : SL(2, ℝ)} : g ∈ subgroupK ↔ ∃ t : ℝ, matK t = g :=
  Multiplicative.ofAdd.surjective.exists

@[simp]
theorem mem_subgroupAPrime_iff {g : SL(2, ℝ)} : g ∈ subgroupAPrime ↔ ∃ t : ℝ, matAPrime t = g :=
  Multiplicative.ofAdd.surjective.exists

@[simp]
theorem mem_subgroupNPrime_iff {g : SL(2, ℝ)} : g ∈ subgroupNPrime ↔ ∃ t : ℝ, matNPrime t = g :=
  Multiplicative.ofAdd.surjective.exists

/-! ### 2. Homogeneous-space sections, Mackey `r`-map, and `SL(2, ℝ)` upper-half-plane section -/

/-- Left action $g \cdot \omega = p(g s(\omega))$ on $G / H$ associated to a section
$s : G / H \to G$. -/
def cosetAction {G : Type*} [Group G] {H : Subgroup G} (s : G ⧸ H → G) (g : G) (ω : G ⧸ H) :
    G ⧸ H :=
  QuotientGroup.mk (g * s ω)

theorem cosetAction_def {G : Type*} [Group G] {H : Subgroup G} (s : G ⧸ H → G) (g : G)
    (ω : G ⧸ H) : cosetAction s g ω = QuotientGroup.mk (g * s ω) := rfl

/-- The Mackey $H$-factor map $r(g) = s(p(g))^{-1} g \in H$ associated to a section
$s : G / H \to G$. -/
def sectionRMap {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s) (g : G) : H :=
  ⟨(s (QuotientGroup.mk g))⁻¹ * g, by
    rw [← QuotientGroup.eq]
    exact hs (QuotientGroup.mk g)⟩

@[simp]
theorem coe_sectionRMap {G : Type*} [Group G] (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s) (g : G) :
    (sectionRMap H s hs g : G) = (s (QuotientGroup.mk g))⁻¹ * g := rfl

/-- Mackey's induced representation formula
$[\rho_\chi(g) f](\omega) = \chi(r(g^{-1} s(\omega))) f(g^{-1} \cdot \omega)$
on functions $G / H \to V$. -/
def mackeyIndRep {G 𝕜 V : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s)
    (χ : H →* (V →ₗ[𝕜] V)) (g : G) (f : G ⧸ H → V) (ω : G ⧸ H) : V :=
  χ (sectionRMap H s hs (g⁻¹ * s ω)) (f (cosetAction s g⁻¹ ω))

theorem mackeyIndRep_apply {G 𝕜 V : Type*} [Group G] [Semiring 𝕜] [AddCommMonoid V] [Module 𝕜 V]
    (H : Subgroup G) (s : G ⧸ H → G)
    (hs : Function.LeftInverse (QuotientGroup.mk (s := H)) s)
    (χ : H →* (V →ₗ[𝕜] V)) (g : G) (f : G ⧸ H → V) (ω : G ⧸ H) :
    mackeyIndRep H s hs χ g f ω = χ (sectionRMap H s hs (g⁻¹ * s ω)) (f (cosetAction s g⁻¹ ω)) :=
  rfl

/-- The upper-half-plane section
$s(u, v) = \frac{1}{\sqrt{v}} \begin{pmatrix} v & u \\ 0 & 1 \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{R})$ for $v > 0$. -/
def sl2Section (u v : ℝ) (hv : 0 < v) : SL(2, ℝ) :=
  ⟨Matrix.of ![![Real.sqrt v, u / Real.sqrt v], ![0, 1 / Real.sqrt v]], by
    have hsq : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    simp [Matrix.det_fin_two_of, hsq]⟩

@[simp]
theorem coe_sl2Section (u v : ℝ) (hv : 0 < v) :
    (sl2Section u v hv : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.sqrt v, u / Real.sqrt v], ![0, 1 / Real.sqrt v]] := rfl

theorem coe_sl2Section_eq_smul (u v : ℝ) (hv : 0 < v) :
    (sl2Section u v hv : Matrix (Fin 2) (Fin 2) ℝ) =
      (1 / Real.sqrt v) • Matrix.of ![![v, u], ![0, 1]] := by
  have hsq : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp
    field_simp [hsq]
    exact Real.sq_sqrt hv.le
  · simp [div_eq_inv_mul]
  · simp
  · simp

/-- Coordinate action of $\mathrm{SL}_2(\mathbb{R})$ on $\mathbb{R}^2$ parametrized by
$\sigma \in \{-1, 0, 1\}$. -/
def sl2BruteAct (σ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let den := (c * p.1 + d) ^ 2 - σ * (c * p.2) ^ 2
  (((a * p.1 + b) * (c * p.1 + d) - σ * c * a * p.2 ^ 2) / den, p.2 / den)

theorem sl2BruteAct_def (σ : ℝ) (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    sl2BruteAct σ g p =
      ((((g 0 0 * p.1 + g 0 1) * (g 1 0 * p.1 + g 1 1) - σ * g 1 0 * g 0 0 * p.2 ^ 2) /
          ((g 1 0 * p.1 + g 1 1) ^ 2 - σ * (g 1 0 * p.2) ^ 2)),
        p.2 / ((g 1 0 * p.1 + g 1 1) ^ 2 - σ * (g 1 0 * p.2) ^ 2)) := rfl

/-! ### 3. Unified hypercomplex algebras `QuadraticAlgebra ℝ σ 0` and algebraic exponentials -/

/-- Division $(w.\mathrm{norm})^{-1} \cdot (z \bar{w})$ in `QuadraticAlgebra ℝ σ 0`. -/
def quadraticDiv {σ : ℝ} (z w : QuadraticAlgebra ℝ σ 0) : QuadraticAlgebra ℝ σ 0 :=
  (w.norm)⁻¹ • (z * star w)

theorem quadraticDiv_def {σ : ℝ} (z w : QuadraticAlgebra ℝ σ 0) :
    quadraticDiv z w = (w.norm)⁻¹ • (z * star w) := rfl

/-- Fractional-linear Möbius transformation $w \mapsto \frac{a w + b}{c w + d}$ on
`QuadraticAlgebra ℝ σ 0`. -/
def hypercomplexMoebius (σ : ℝ) (g : SL(2, ℝ)) (w : QuadraticAlgebra ℝ σ 0) :
    QuadraticAlgebra ℝ σ 0 :=
  quadraticDiv (g 0 0 • w + algebraMap ℝ _ (g 0 1)) (g 1 0 • w + algebraMap ℝ _ (g 1 1))

theorem hypercomplexMoebius_def (σ : ℝ) (g : SL(2, ℝ)) (w : QuadraticAlgebra ℝ σ 0) :
    hypercomplexMoebius σ g w =
      quadraticDiv (g 0 0 • w + algebraMap ℝ _ (g 0 1)) (g 1 0 • w + algebraMap ℝ _ (g 1 1)) := rfl

/-- Algebraic involution $x + \varepsilon y \mapsto x - \varepsilon y$ on `DualNumber ℝ` as an
$\mathbb{R}$-algebra equivalence. -/
def dualAlgConj : DualNumber ℝ ≃ₐ[ℝ] DualNumber ℝ :=
  QuadraticAlgebra.algEquivDualNumber.symm.trans
    (QuadraticAlgebra.starAlgEquiv.trans QuadraticAlgebra.algEquivDualNumber)

@[simp]
theorem fst_dualAlgConj (w : DualNumber ℝ) : (dualAlgConj w).fst = w.fst := by
  simp [dualAlgConj]

@[simp]
theorem snd_dualAlgConj (w : DualNumber ℝ) : (dualAlgConj w).snd = -w.snd := by
  simp [dualAlgConj]

/-- Elliptic algebraic exponential $e^{\mathrm{i} t} = \cos t + \mathrm{i} \sin t \in
\mathbb{C}$. -/
def ellipticExp (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

theorem ellipticExp_def (t : ℝ) : ellipticExp t = Complex.exp (Complex.I * t) := rfl

/-- Parabolic algebraic exponential
$e^{\varepsilon t} = 1 + \varepsilon t \in \mathbb{R}[\varepsilon]$. -/
def parabolicAlgExp (t : ℝ) : DualNumber ℝ := 1 + t • DualNumber.eps

theorem parabolicAlgExp_def (t : ℝ) : parabolicAlgExp t = 1 + t • DualNumber.eps := rfl

/-- Hyperbolic algebraic exponential $e^{\epsilon t} = \cosh t + \epsilon \sinh t$ in
`QuadraticAlgebra ℝ 1 0`. -/
def hyperbolicExp (t : ℝ) : QuadraticAlgebra ℝ 1 0 := ⟨Real.cosh t, Real.sinh t⟩

@[simp]
theorem fst_parabolicAlgExp (t : ℝ) : (parabolicAlgExp t).fst = 1 := by
  simp [parabolicAlgExp]

@[simp]
theorem snd_parabolicAlgExp (t : ℝ) : (parabolicAlgExp t).snd = t := by
  simp [parabolicAlgExp]

@[simp]
theorem re_hyperbolicExp (t : ℝ) : (hyperbolicExp t).re = Real.cosh t := rfl

@[simp]
theorem im_hyperbolicExp (t : ℝ) : (hyperbolicExp t).im = Real.sinh t := rfl

/-! ### 4. Parabolic Cayley transforms, geometric rotations, moduli, arguments, and algebras -/

/-- Elliptic Cayley matrix
$\begin{pmatrix} 1 & -\mathrm{i} \\ -\mathrm{i} & 1 \end{pmatrix}$ over $\mathbb{C}$. -/
def ellipticCayley : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, -Complex.I], ![-Complex.I, 1]]

theorem ellipticCayley_def :
    ellipticCayley = Matrix.of ![![1, -Complex.I], ![-Complex.I, 1]] := rfl

/-- Unscaled inverse elliptic Cayley matrix
$\begin{pmatrix} 1 & \mathrm{i} \\ \mathrm{i} & 1 \end{pmatrix}$ over $\mathbb{C}$. -/
def ellipticCayleyRight : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, Complex.I], ![Complex.I, 1]]

theorem ellipticCayleyRight_def :
    ellipticCayleyRight = Matrix.of ![![1, Complex.I], ![Complex.I, 1]] := rfl

/-- Hyperbolic Cayley matrix
$\begin{pmatrix} 1 & \epsilon \\ -\epsilon & 1 \end{pmatrix}$ over `QuadraticAlgebra ℝ 1 0`. -/
def hyperbolicCayley : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℝ 1 0) :=
  Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 1]]

theorem hyperbolicCayley_def :
    hyperbolicCayley = Matrix.of ![![1, QuadraticAlgebra.omega], ![-QuadraticAlgebra.omega, 1]] :=
  rfl

/-- Unscaled inverse hyperbolic Cayley matrix
$\begin{pmatrix} 1 & -\epsilon \\ \epsilon & 1 \end{pmatrix}$. -/
def hyperbolicCayleyRight : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℝ 1 0) :=
  Matrix.of ![![1, -QuadraticAlgebra.omega], ![QuadraticAlgebra.omega, 1]]

theorem hyperbolicCayleyRight_def :
    hyperbolicCayleyRight =
      Matrix.of ![![1, -QuadraticAlgebra.omega], ![QuadraticAlgebra.omega, 1]] := rfl

/-- Parabolic Cayley matrix
$C_\varepsilon = \begin{pmatrix} 1 & -\varepsilon \\ -\varepsilon & 1 \end{pmatrix}$ over
`DualNumber ℝ`. -/
def parabolicCayley : Matrix (Fin 2) (Fin 2) (DualNumber ℝ) :=
  Matrix.of ![![1, -DualNumber.eps], ![-DualNumber.eps, 1]]

theorem parabolicCayley_def :
    parabolicCayley = Matrix.of ![![1, -DualNumber.eps], ![-DualNumber.eps, 1]] := rfl

/-- Inverse parabolic Cayley matrix
$C_\varepsilon^{-1} = \begin{pmatrix} 1 & \varepsilon \\ \varepsilon & 1 \end{pmatrix}$ over
`DualNumber ℝ`. -/
def parabolicCayleyInv : Matrix (Fin 2) (Fin 2) (DualNumber ℝ) :=
  Matrix.of ![![1, DualNumber.eps], ![DualNumber.eps, 1]]

theorem parabolicCayleyInv_def :
    parabolicCayleyInv = Matrix.of ![![1, DualNumber.eps], ![DualNumber.eps, 1]] := rfl

/-- Geometric parabolic cosine $\mathrm{cosp}\,t = 1 - t^2$. -/
def cosp (t : ℝ) : ℝ := 1 - t ^ 2

/-- Geometric parabolic sine $\mathrm{sinp}\,t = t$. -/
def sinp (t : ℝ) : ℝ := t

@[simp] theorem cosp_apply (t : ℝ) : cosp t = 1 - t ^ 2 := rfl
@[simp] theorem sinp_apply (t : ℝ) : sinp t = t := rfl

/-- Geometric $N$-parabolic Möbius rotation
$w \mapsto \frac{(1 + \varepsilon t) w + t}{1 - \varepsilon t}$ on `DualNumber ℝ`. -/
def parabolicRotN (t : ℝ) (w : DualNumber ℝ) : DualNumber ℝ :=
  ((1 + t • DualNumber.eps) * w + TrivSqZeroExt.inl t) * (1 - t • DualNumber.eps)⁻¹

theorem parabolicRotN_def (t : ℝ) (w : DualNumber ℝ) :
    parabolicRotN t w =
      ((1 + t • DualNumber.eps) * w + TrivSqZeroExt.inl t) * (1 - t • DualNumber.eps)⁻¹ := rfl

@[simp]
theorem fst_parabolicRotN (t : ℝ) (w : DualNumber ℝ) :
    (parabolicRotN t w).fst = w.fst + t := by
  simp [parabolicRotN]

@[simp]
theorem snd_parabolicRotN (t : ℝ) (w : DualNumber ℝ) :
    (parabolicRotN t w).snd = w.snd + 2 * w.fst * t + t ^ 2 := by
  simp [parabolicRotN, TrivSqZeroExt.snd_inv]
  ring

/-- Geometric $N'$-parabolic Möbius rotation
$w \mapsto \frac{(1 - \varepsilon t) w}{t w + (1 + \varepsilon t)}$ on `DualNumber ℝ`. -/
def parabolicRotNPrime (t : ℝ) (w : DualNumber ℝ) : DualNumber ℝ :=
  ((1 - t • DualNumber.eps) * w) * (TrivSqZeroExt.inl t * w + (1 + t • DualNumber.eps))⁻¹

theorem parabolicRotNPrime_def (t : ℝ) (w : DualNumber ℝ) :
    parabolicRotNPrime t w =
      ((1 - t • DualNumber.eps) * w) * (TrivSqZeroExt.inl t * w + (1 + t • DualNumber.eps))⁻¹ :=
  rfl

/-- Parabolic modulus $|u + \varepsilon v| = u^2 - v$ for subgroup $N$. -/
def parabolicModN (w : DualNumber ℝ) : ℝ := w.fst ^ 2 - w.snd

/-- Parabolic modulus $|u + \varepsilon v|' = \frac{u^2}{v + 1}$ for subgroup $N'$. -/
def parabolicModNPrime (w : DualNumber ℝ) : ℝ := w.fst ^ 2 / (w.snd + 1)

/-- Parabolic argument $\arg(u + \varepsilon v) = u$ for subgroup $N$. -/
def parabolicArgN (w : DualNumber ℝ) : ℝ := w.fst

/-- Parabolic argument $\arg'(u + \varepsilon v) = \frac{1}{u}$ for subgroup $N'$. -/
def parabolicArgNPrime (w : DualNumber ℝ) : ℝ := 1 / w.fst

@[simp] theorem parabolicModN_apply (w : DualNumber ℝ) : parabolicModN w = w.fst ^ 2 - w.snd := rfl
@[simp] theorem parabolicModNPrime_apply (w : DualNumber ℝ) :
    parabolicModNPrime w = w.fst ^ 2 / (w.snd + 1) := rfl
@[simp] theorem parabolicArgN_apply (w : DualNumber ℝ) : parabolicArgN w = w.fst := rfl
@[simp] theorem parabolicArgNPrime_apply (w : DualNumber ℝ) :
    parabolicArgNPrime w = 1 / w.fst := rfl

/-- Geometric parabolic conjugation $\overline{u + \varepsilon v} = -u + \varepsilon v$. -/
def parabolicConj (w : DualNumber ℝ) : DualNumber ℝ := ⟨-w.fst, w.snd⟩

@[simp] theorem fst_parabolicConj (w : DualNumber ℝ) : (parabolicConj w).fst = -w.fst := rfl
@[simp] theorem snd_parabolicConj (w : DualNumber ℝ) : (parabolicConj w).snd = w.snd := rfl

/-- Geometric parabolic product for subgroup $N$:
$(u, v) * (u', v') = (u + u', (u + u')^2 - (u^2 - v)(u'^2 - v'))$. -/
def parabolicMulN (w w' : DualNumber ℝ) : DualNumber ℝ :=
  ⟨w.fst + w'.fst, (w.fst + w'.fst) ^ 2 - (w.fst ^ 2 - w.snd) * (w'.fst ^ 2 - w'.snd)⟩

/-- Geometric parabolic product for subgroup $N'$:
$(u, v) * (u', v') = \left(\frac{u u'}{u + u'}, \frac{(v + 1)(v' + 1)}{(u + u')^2} - 1\right)$. -/
def parabolicMulNPrime (w w' : DualNumber ℝ) : DualNumber ℝ :=
  ⟨w.fst * w'.fst / (w.fst + w'.fst),
    (w.snd + 1) * (w'.snd + 1) / (w.fst + w'.fst) ^ 2 - 1⟩

@[simp]
theorem fst_parabolicMulN (w w' : DualNumber ℝ) :
    (parabolicMulN w w').fst = w.fst + w'.fst := rfl

@[simp]
theorem snd_parabolicMulN (w w' : DualNumber ℝ) :
    (parabolicMulN w w').snd =
      (w.fst + w'.fst) ^ 2 - (w.fst ^ 2 - w.snd) * (w'.fst ^ 2 - w'.snd) := rfl

@[simp]
theorem fst_parabolicMulNPrime (w w' : DualNumber ℝ) :
    (parabolicMulNPrime w w').fst = w.fst * w'.fst / (w.fst + w'.fst) := rfl

@[simp]
theorem snd_parabolicMulNPrime (w w' : DualNumber ℝ) :
    (parabolicMulNPrime w w').snd =
      (w.snd + 1) * (w'.snd + 1) / (w.fst + w'.fst) ^ 2 - 1 := rfl

/-- Parabolic scalar multiplication $a \cdot (u, v) = (u, a v + u^2 (1 - a))$ for subgroup $N$. -/
def parabolicSMulN (a : ℝ) (w : DualNumber ℝ) : DualNumber ℝ :=
  ⟨w.fst, a * w.snd + w.fst ^ 2 * (1 - a)⟩

/-- Parabolic scalar multiplication $a \cdot (u, v) = \left(u, \frac{v + 1}{a} - 1\right)$ for
subgroup $N'$. -/
def parabolicSMulNPrime (a : ℝ) (w : DualNumber ℝ) : DualNumber ℝ :=
  ⟨w.fst, (w.snd + 1) / a - 1⟩

@[simp] theorem fst_parabolicSMulN (a : ℝ) (w : DualNumber ℝ) :
    (parabolicSMulN a w).fst = w.fst := rfl
@[simp] theorem snd_parabolicSMulN (a : ℝ) (w : DualNumber ℝ) :
    (parabolicSMulN a w).snd = a * w.snd + w.fst ^ 2 * (1 - a) := rfl
@[simp] theorem fst_parabolicSMulNPrime (a : ℝ) (w : DualNumber ℝ) :
    (parabolicSMulNPrime a w).fst = w.fst := rfl
@[simp] theorem snd_parabolicSMulNPrime (a : ℝ) (w : DualNumber ℝ) :
    (parabolicSMulNPrime a w).snd = (w.snd + 1) / a - 1 := rfl

/-- Exotic vector addition for subgroup $N$ determined by $|w_1 + w_2| = |w_1| + |w_2|$ and
$\arg(w_1 + w_2) = \frac{\arg w_1 |w_1| + \arg w_2 |w_2|}{|w_1 + w_2|}$. -/
def parabolicAddN (w₁ w₂ : DualNumber ℝ) : DualNumber ℝ :=
  let r := parabolicModN w₁ + parabolicModN w₂
  let u := (parabolicArgN w₁ * parabolicModN w₁ + parabolicArgN w₂ * parabolicModN w₂) / r
  ⟨u, u ^ 2 - r⟩

/-- Exotic vector addition for subgroup $N'$ determined by $|w_1 + w_2|' = |w_1|' + |w_2|'$ and
$\arg'(w_1 + w_2) = \frac{\arg' w_1 |w_1|' + \arg' w_2 |w_2|'}{|w_1 + w_2|'}$. -/
def parabolicAddNPrime (w₁ w₂ : DualNumber ℝ) : DualNumber ℝ :=
  let r := parabolicModNPrime w₁ + parabolicModNPrime w₂
  let arg :=
    (parabolicArgNPrime w₁ * parabolicModNPrime w₁ +
      parabolicArgNPrime w₂ * parabolicModNPrime w₂) / r
  let u := 1 / arg
  ⟨u, u ^ 2 / r - 1⟩

theorem parabolicAddN_def (w₁ w₂ : DualNumber ℝ) :
    parabolicAddN w₁ w₂ =
      let r := parabolicModN w₁ + parabolicModN w₂
      let u := (parabolicArgN w₁ * parabolicModN w₁ + parabolicArgN w₂ * parabolicModN w₂) / r
      ⟨u, u ^ 2 - r⟩ := rfl

theorem parabolicAddNPrime_def (w₁ w₂ : DualNumber ℝ) :
    parabolicAddNPrime w₁ w₂ =
      let r := parabolicModNPrime w₁ + parabolicModNPrime w₂
      let arg :=
        (parabolicArgNPrime w₁ * parabolicModNPrime w₁ +
          parabolicArgNPrime w₂ * parabolicModNPrime w₂) / r
      let u := 1 / arg
      ⟨u, u ^ 2 / r - 1⟩ := rfl

/-- Homogeneous polar coordinate pair $[a, r] = [|w|^{(\prime)} \arg^{(\prime)} w, |w|^{(\prime)}]$
linearizing exotic addition and parabolic multiplication across denominator zeros. -/
@[ext]
structure HomogPolar where
  /-- Weighted angular coordinate $a = |w|^{(\prime)} \arg^{(\prime)} w$. -/
  angProd : ℝ
  /-- Parabolic modulus coordinate $r = |w|^{(\prime)}$. -/
  modCoord : ℝ

/-- Map from $N$-coordinates $(u, v)$ to homogeneous polar coordinates $[u(u^2 - v), u^2 - v]$. -/
def toHomogPolarN (w : DualNumber ℝ) : HomogPolar :=
  ⟨parabolicArgN w * parabolicModN w, parabolicModN w⟩

theorem toHomogPolarN_def (w : DualNumber ℝ) :
    toHomogPolarN w = ⟨parabolicArgN w * parabolicModN w, parabolicModN w⟩ := rfl

/-- Map from $N'$-coordinates $(u, v)$ to homogeneous polar coordinates
$[\frac{u}{v + 1}, \frac{u^2}{v + 1}]$. -/
def toHomogPolarNPrime (w : DualNumber ℝ) : HomogPolar :=
  ⟨parabolicArgNPrime w * parabolicModNPrime w, parabolicModNPrime w⟩

theorem toHomogPolarNPrime_def (w : DualNumber ℝ) :
    toHomogPolarNPrime w = ⟨parabolicArgNPrime w * parabolicModNPrime w, parabolicModNPrime w⟩ :=
  rfl

/-! ### 5. Induced representations on upper half-planes -/

/-- Complex character $\chi_k(\mathrm{matK}\,t) = e^{-\mathrm{i} k t}$ for $k \in \mathbb{Z}$. -/
def charKParam (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * k * t)

theorem charKParam_def (k : ℤ) (t : ℝ) :
    charKParam k t = Complex.exp (-Complex.I * k * t) := rfl

/-- Discrete-series action
$\rho_k(g) f(w) = \frac{|c w + d|^k}{(c w + d)^k} f\left(\frac{a w + b}{c w + d}\right)$
on `ℍ → ℂ`, where $g^{-1} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def discreteIndRep (k : ℤ) (g : SL(2, ℝ)) (f : ℍ → ℂ) (w : ℍ) : ℂ :=
  let gi := g⁻¹
  let denom : ℂ := (gi 1 0 : ℂ) * (w : ℂ) + (gi 1 1 : ℂ)
  ((‖denom‖ : ℂ) ^ k / denom ^ k) * f (g⁻¹ • w)

theorem discreteIndRep_def (k : ℤ) (g : SL(2, ℝ)) (f : ℍ → ℂ) (w : ℍ) :
    discreteIndRep k g f w =
      (((‖((g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ))‖ : ℂ) ^ k) /
          (((g⁻¹ 1 0 : ℂ) * (w : ℂ) + (g⁻¹ 1 1 : ℂ)) ^ k)) *
        f (g⁻¹ • w) := rfl

/-- The upper half-plane $\mathbb{R}^2_+ = \{ u + \varepsilon v \in \mathbb{R}[\varepsilon] \mid
v > 0 \}$ of dual numbers. -/
def DualUpperHalfPlane : Type := { w : DualNumber ℝ // 0 < w.snd }

/-- Coordinate equivalence between `DualUpperHalfPlane` and `{ p : ℝ × ℝ // 0 < p.2 }`. -/
def dualUpperHalfPlaneEquiv : DualUpperHalfPlane ≃ { p : ℝ × ℝ // 0 < p.2 } where
  toFun w := ⟨(w.1.fst, w.1.snd), w.2⟩
  invFun p := ⟨⟨p.1.1, p.1.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Invariant measure $\frac{du\,dv}{v^2}$ on $\mathbb{R} \times \mathbb{R}$ restricted to the upper
half-plane $\{ (u, v) \mid v > 0 \}$. -/
def dualHalfPlaneMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict { p : ℝ × ℝ | 0 < p.2 }).withDensity
    fun p ↦ ENNReal.ofReal (1 / p.2 ^ 2)

theorem dualHalfPlaneMeasure_def :
    dualHalfPlaneMeasure = (volume.restrict { p : ℝ × ℝ | 0 < p.2 }).withDensity
      fun p ↦ ENNReal.ofReal (1 / p.2 ^ 2) := rfl

/-- Dual-number Möbius action
$(u, v) \mapsto \left(\frac{a u + b}{c u + d}, \frac{v}{(c u + d)^2}\right)$
for $g^{-1} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def dualMoebiusInv (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  sl2BruteAct 0 g⁻¹ p

theorem dualMoebiusInv_def (g : SL(2, ℝ)) (p : ℝ × ℝ) :
    dualMoebiusInv g p = sl2BruteAct 0 g⁻¹ p := rfl

/-- Complex-valued $N'$-induced representation
$\rho_\tau^{\mathbb{C}}(g) f(u, v) = \exp\left(\mathrm{i} \frac{\tau c v}{c u + d}\right)
f\left(\frac{a w + b}{c u + d}\right)$ with $g^{-1} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$.
-/
def parabolicComplexIndRep (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  let gi := g⁻¹
  Complex.exp (Complex.I * (τ * gi 1 0 * p.2 / (gi 1 0 * p.1 + gi 1 1))) *
    f (dualMoebiusInv g p)

theorem parabolicComplexIndRep_def (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    parabolicComplexIndRep τ g f p =
      Complex.exp (Complex.I * (τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1))) *
        f (dualMoebiusInv g p) := rfl

/-- Algebraic dual-number $N'$-induced representation
$\rho_\tau(g) f(u, v) = \left(1 + \varepsilon \frac{\tau c v}{c u + d}\right)
f\left(\frac{a w + b}{c w + d}\right)$ with $g^{-1} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$.
-/
def parabolicAlgIndRep (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    DualNumber ℝ :=
  let gi := g⁻¹
  parabolicAlgExp (τ * gi 1 0 * p.2 / (gi 1 0 * p.1 + gi 1 1)) * f (dualMoebiusInv g p)

theorem parabolicAlgIndRep_def (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    parabolicAlgIndRep τ g f p =
      parabolicAlgExp (τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)) *
        f (dualMoebiusInv g p) := rfl

/-- Geometric dual-number $N'$-induced representation
$\rho_\tau^g(g) f(u, v) = \left(1 + \varepsilon \frac{2 \tau c v}{c u + d}\right)
f\left(\frac{a w + b}{c w + d}\right) + \frac{\tau c v}{c u + d} +
\varepsilon \frac{(\tau c v)^2}{(c u + d)^2}$
with $g^{-1} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
def parabolicGeomIndRep (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    DualNumber ℝ :=
  let gi := g⁻¹
  let s := τ * gi 1 0 * p.2 / (gi 1 0 * p.1 + gi 1 1)
  (1 + (2 * s) • DualNumber.eps) * f (dualMoebiusInv g p) + ⟨s, s ^ 2⟩

theorem parabolicGeomIndRep_def (τ : ℝ) (g : SL(2, ℝ)) (f : ℝ × ℝ → DualNumber ℝ) (p : ℝ × ℝ) :
    parabolicGeomIndRep τ g f p =
      let s := τ * g⁻¹ 1 0 * p.2 / (g⁻¹ 1 0 * p.1 + g⁻¹ 1 1)
      (1 + (2 * s) • DualNumber.eps) * f (dualMoebiusInv g p) + ⟨s, s ^ 2⟩ := rfl

/-! ### 6. Lie algebra $\mathfrak{sl}_2$ basis $\{A, B, Z\}$ -/

/-- Basis element $A = \frac{1}{2} \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix} \in
\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2GenA : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨Matrix.of ![![(-1 / 2 : ℝ), 0], ![0, (1 / 2 : ℝ)]], by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_fin_two_of]; ring⟩

/-- Basis element $B = \frac{1}{2} \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \in
\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2GenB : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]], by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_fin_two_of]; ring⟩

/-- Basis element $Z = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix} \in
\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2GenZ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨Matrix.of ![![0, (1 : ℝ)], ![(-1 : ℝ), 0]], by
    rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_fin_two_of]; ring⟩

@[simp]
theorem coe_sl2GenA :
    (sl2GenA : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![(-1 / 2 : ℝ), 0], ![0, (1 / 2 : ℝ)]] :=
  rfl

@[simp]
theorem coe_sl2GenB :
    (sl2GenB : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, (1 / 2 : ℝ)], ![(1 / 2 : ℝ), 0]] :=
  rfl

@[simp]
theorem coe_sl2GenZ :
    (sl2GenZ : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, (1 : ℝ)], ![(-1 : ℝ), 0]] :=
  rfl

/-- The three one-parameter subgroup geometries of $\mathrm{SL}_2(\mathbb{R})$: elliptic ($K$),
parabolic ($N'$), and hyperbolic ($A'$). -/
inductive SubgroupCase
  /-- Compact elliptic rotation subgroup $K$. -/
  | elliptic
  /-- Nilpotent parabolic subgroup $N'$. -/
  | parabolic
  /-- Split hyperbolic subgroup $A'$. -/
  | hyperbolic
  deriving DecidableEq, Repr

/-- Hypercomplex unit square $\sigma = \iota^2 \in \{-1, 0, 1\}$ associated to each subgroup
geometry. -/
def caseSign : SubgroupCase → ℝ
  | .elliptic => -1
  | .parabolic => 0
  | .hyperbolic => 1

@[simp] theorem caseSign_elliptic : caseSign .elliptic = -1 := rfl
@[simp] theorem caseSign_parabolic : caseSign .parabolic = 0 := rfl
@[simp] theorem caseSign_hyperbolic : caseSign .hyperbolic = 1 := rfl

/-- Normalized Lie algebra generator $X \in \mathfrak{sl}_2(\mathbb{R})$ of $K$, $N'$, or $A'$,
equal to $\frac{1}{2} Z$, $B - \frac{1}{2} Z$, and $B$ respectively. -/
def caseGenX : SubgroupCase → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ
  | .elliptic => (1 / 2 : ℝ) • sl2GenZ
  | .parabolic => sl2GenB - (1 / 2 : ℝ) • sl2GenZ
  | .hyperbolic => sl2GenB

@[simp] theorem caseGenX_elliptic : caseGenX .elliptic = (1 / 2 : ℝ) • sl2GenZ := rfl
@[simp] theorem caseGenX_parabolic : caseGenX .parabolic = sl2GenB - (1 / 2 : ℝ) • sl2GenZ := rfl
@[simp] theorem caseGenX_hyperbolic : caseGenX .hyperbolic = sl2GenB := rfl

end Papers.arxiv_0909_4464

end
