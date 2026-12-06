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

public import Papers.arxiv_0909_4464.Defs
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Basis of $\mathfrak{sl}_2(\mathbb{R})$, Weight Shifts, and Subgroup Adjoint Eigenvalue Systems

Sections 8.1–8.3 of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced Representations
and Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.lie_sl2GenZ_sl2GenA`, `lie_sl2GenZ_sl2GenB`, `lie_sl2GenA_sl2GenB`,
  `sl2Lift`, `sl2Basis`, `sl2ABZEquiv`: commutation relations of $\{A, B, Z\}$ in
  $\mathfrak{sl}_2(\mathbb{R})$, scalar extension, and basis decomposition.
* `Papers.arxiv_0909_4464.lieModule_ladder_shift`, `endomorphism_ladder_shift`,
  `derivedRep_commutator`, `derivedRep_ladder_shift`: weight-shifting property of ladder operators.
* `Papers.arxiv_0909_4464.elliptic_eigen_system_iff`, `hyperbolic_eigen_system_iff`,
  `parabolic_eigen_system_iff`, `ellipticLadderPos`, `ellipticLadderNeg`,
  `hyperbolicRealLadderPos`, `hyperbolicRealLadderNeg`, `hyperbolicSplitLadderPos`,
  `hyperbolicSplitLadderNeg`, `parabolicLadderPos`, `parabolicLadderNeg`: adjoint eigenvalue
  systems for $K$, $A'$, and $N'$ over $\mathbb{R}$, $\mathbb{C}$, `QuadraticAlgebra ℝ 1 0`,
  and `DualNumber ℝ`.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Section 8
  (`\eqref{eq:sl2-commutator}`, `\eqref{eq:raising-lowering}`, Example 31, Remark 32,
  lines 1554–1716).

## Formalization Notes

* Line 1679 prints `\rmp` ($\varepsilon$, dual unit) in place of `\rmh` ($\epsilon$,
  split-complex unit) in $L_\pm^h = \pm \epsilon \tilde{A} + \tilde{Z}/2$
  (`hyperbolic_dual_typo_disproof`).
* Line 1685 writes $-B + Z/2$ while lines 1689–1691 state the linear system for $B - Z/2$
  (`parabolic_negGen_sign_disproof`), and line 1699 prints $-\tilde{B} + \tilde{B}/2$ in place of
  $-\tilde{B} + \tilde{Z}/2$ (`parabolic_typo_B_half_disproof`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0909_4464

open Matrix LieAlgebra DualNumber

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Scalar restriction endowing $\mathfrak{sl}_2(R)$ with its natural $\mathbb{R}$-Lie algebra
structure for any commutative $\mathbb{R}$-algebra $R$. -/
scoped instance instLieAlgebraRealSlFinTwo (R : Type*) [CommRing R] [Algebra ℝ R] :
    LieAlgebra ℝ (SpecialLinear.sl (Fin 2) R) where
  lie_smul t x y := by
    rw [← IsScalarTower.algebraMap_smul R t y, lie_smul, IsScalarTower.algebraMap_smul]

/-! ### 1. Basis `{A, B, Z}` of `𝔰𝔩₂(ℝ)`, commutation relations, and scalar extension -/

/-- The commutation relation $[Z, A] = 2 B$ in $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem lie_sl2GenZ_sl2GenA : ⁅sl2GenZ, sl2GenA⁆ = (2 : ℝ) • sl2GenB := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The commutation relation $[Z, B] = -2 A$ in $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem lie_sl2GenZ_sl2GenB : ⁅sl2GenZ, sl2GenB⁆ = (-2 : ℝ) • sl2GenA := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The commutation relation $[A, B] = -\frac{1}{2} Z$ in $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem lie_sl2GenA_sl2GenB : ⁅sl2GenA, sl2GenB⁆ = (-1 / 2 : ℝ) • sl2GenZ := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma lie_sl2GenA_sl2GenZ : ⁅sl2GenA, sl2GenZ⁆ = (-2 : ℝ) • sl2GenB := by
  rw [← lie_skew sl2GenA sl2GenZ, lie_sl2GenZ_sl2GenA, neg_smul]

private lemma lie_sl2GenB_sl2GenZ : ⁅sl2GenB, sl2GenZ⁆ = (2 : ℝ) • sl2GenA := by
  rw [← lie_skew sl2GenB sl2GenZ, lie_sl2GenZ_sl2GenB, neg_smul, neg_neg]

private lemma lie_sl2GenB_sl2GenA : ⁅sl2GenB, sl2GenA⁆ = (1 / 2 : ℝ) • sl2GenZ := by
  rw [← lie_skew sl2GenB sl2GenA, lie_sl2GenA_sl2GenB, ← neg_smul]; norm_num

/-- Scalar-extension $\mathbb{R}$-Lie algebra homomorphism
$\mathfrak{sl}_2(\mathbb{R}) \to \mathfrak{sl}_2(R)$ induced by `algebraMap ℝ R`. -/
def sl2Lift (R : Type*) [CommRing R] [Algebra ℝ R] :
    SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) R where
  toFun X := ⟨X.1.map (algebraMap ℝ R), by
    rw [SpecialLinear.mem_sl_iff, Matrix.trace_fin_two]
    have htr : X.1.trace = 0 := X.2
    rw [Matrix.trace_fin_two] at htr
    rw [Matrix.map_apply, Matrix.map_apply, ← map_add, htr, map_zero]⟩
  map_add' X Y := Subtype.ext <| by ext i j; simp
  map_smul' r X := Subtype.ext <| by
    change (r • X.1).map (algebraMap ℝ R) = r • X.1.map (algebraMap ℝ R)
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Algebra.smul_def, map_mul]
  map_lie' {X Y} := Subtype.ext <| by
    change (⁅X, Y⁆.1).map (algebraMap ℝ R) =
      X.1.map (algebraMap ℝ R) * Y.1.map (algebraMap ℝ R) -
        Y.1.map (algebraMap ℝ R) * X.1.map (algebraMap ℝ R)
    rw [SpecialLinear.sl_bracket]
    ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `sl2Lift R X` obtained by mapping entries along `algebraMap ℝ R`. -/
@[simp]
theorem coe_sl2Lift (R : Type*) [CommRing R] [Algebra ℝ R] (X : SpecialLinear.sl (Fin 2) ℝ) :
    (sl2Lift R X : Matrix (Fin 2) (Fin 2) R) = X.1.map (algebraMap ℝ R) := rfl

/-- Scalar extension along the identity $\mathbb{R}$-algebra is the identity on
$\mathfrak{sl}_2(\mathbb{R})$. -/
@[simp]
theorem sl2Lift_self (X : SpecialLinear.sl (Fin 2) ℝ) : sl2Lift ℝ X = X := by
  apply Subtype.ext; ext i j; simp

private lemma two_mul_half {R : Type*} [CommRing R] [Algebra ℝ R] :
    (2 : R) * algebraMap ℝ R (1 / 2 : ℝ) = 1 := by
  rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]; norm_num

private lemma two_mul_inv_two {R : Type*} [CommRing R] [Algebra ℝ R] :
    (2 : R) * algebraMap ℝ R (2⁻¹ : ℝ) = 1 := by
  simpa [one_div] using two_mul_half (R := R)

private lemma coe_sl2Lift_comb {R : Type*} [CommRing R] [Algebra ℝ R] (a b c : R) :
    (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ).1 =
      Matrix.of ![![-(a * algebraMap ℝ R (2⁻¹ : ℝ)), b * algebraMap ℝ R (2⁻¹ : ℝ) + c],
        ![b * algebraMap ℝ R (2⁻¹ : ℝ) - c, a * algebraMap ℝ R (2⁻¹ : ℝ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div, sub_eq_add_neg]

/-- Coordinate linear equivalence identifying $\mathfrak{sl}_2(R)$ with $R^3$ in the lifted basis
$\{A, B, Z\}$ over any commutative $\mathbb{R}$-algebra $R$. -/
def sl2ABZEquiv (R : Type*) [CommRing R] [Algebra ℝ R] :
    SpecialLinear.sl (Fin 2) R ≃ₗ[R] (Fin 3 → R) where
  toFun M := ![-2 * M.1 0 0, M.1 0 1 + M.1 1 0, algebraMap ℝ R (2⁻¹ : ℝ) * (M.1 0 1 - M.1 1 0)]
  map_add' M N := by ext k; fin_cases k <;> simp <;> ring
  map_smul' r M := by ext k; fin_cases k <;> simp <;> ring
  invFun v := v 0 • sl2Lift R sl2GenA + v 1 • sl2Lift R sl2GenB + v 2 • sl2Lift R sl2GenZ
  left_inv M := by
    apply Subtype.ext; rw [coe_sl2Lift_comb]
    have h11 := TauCeti.val_one_one_eq_neg_val_zero_zero M
    have h2 := two_mul_inv_two (R := R)
    ext i j; fin_cases i <;> fin_cases j
    · simp; linear_combination M.1 0 0 * h2
    · simp; linear_combination M.1 0 1 * h2
    · simp; linear_combination M.1 1 0 * h2
    · simp [h11]; linear_combination M.1 0 0 * h2
  right_inv v := by
    have h2 := two_mul_inv_two (R := R)
    ext k; fin_cases k <;> simp [coe_sl2Lift_comb]
    · linear_combination v 0 * h2
    · linear_combination v 1 * h2
    · linear_combination v 2 * h2

/-- The $R$-basis $\{A, B, Z\}$ of $\mathfrak{sl}_2(R)$ over any commutative $\mathbb{R}$-algebra
$R$. -/
def sl2ABZBasis (R : Type*) [CommRing R] [Algebra ℝ R] :
    Module.Basis (Fin 3) R (SpecialLinear.sl (Fin 2) R) :=
  Module.Basis.ofEquivFun (sl2ABZEquiv R)

/-- The $\mathbb{R}$-basis $\{A, B, Z\}$ of $\mathfrak{sl}_2(\mathbb{R})$. -/
def sl2Basis : Module.Basis (Fin 3) ℝ (SpecialLinear.sl (Fin 2) ℝ) :=
  sl2ABZBasis ℝ

/-- The basis `sl2Basis` enumerates `![sl2GenA, sl2GenB, sl2GenZ]`. -/
@[simp]
theorem coe_sl2Basis : ⇑sl2Basis = ![sl2GenA, sl2GenB, sl2GenZ] := by
  ext k; rw [sl2Basis, sl2ABZBasis, Module.Basis.coe_ofEquivFun]
  fin_cases k <;> simp [sl2ABZEquiv]

/-- Linear independence of $\{A, B, Z\}$ in $\mathfrak{sl}_2(\mathbb{R})$. -/
theorem linearIndependent_sl2Gen : LinearIndependent ℝ ![sl2GenA, sl2GenB, sl2GenZ] := by
  rw [← coe_sl2Basis]; exact sl2Basis.linearIndependent

/-- The vectors $\{A, B, Z\}$ span $\mathfrak{sl}_2(\mathbb{R})$ over $\mathbb{R}$. -/
theorem span_sl2Gen_eq_top : Submodule.span ℝ {sl2GenA, sl2GenB, sl2GenZ} = ⊤ := by
  have hrange : Set.range (⇑sl2Basis) = {sl2GenA, sl2GenB, sl2GenZ} := by
    rw [coe_sl2Basis]; ext x; simp; tauto
  rw [← hrange]; exact sl2Basis.span_eq

/-- Coordinate uniqueness for linear combinations of the lifted generators $\{A, B, Z\}$ in
$\mathfrak{sl}_2(R)$. -/
theorem sl2Lift_comb_eq_iff {R : Type*} [CommRing R] [Algebra ℝ R] {a₁ b₁ c₁ a₂ b₂ c₂ : R} :
    a₁ • sl2Lift R sl2GenA + b₁ • sl2Lift R sl2GenB + c₁ • sl2Lift R sl2GenZ =
      a₂ • sl2Lift R sl2GenA + b₂ • sl2Lift R sl2GenB + c₂ • sl2Lift R sl2GenZ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have h := (sl2ABZEquiv R).symm.injective.eq_iff (a := ![a₁, b₁, c₁]) (b := ![a₂, b₂, c₂])
  simpa [sl2ABZEquiv, funext_iff, Fin.forall_fin_succ] using h

/-! ### 2. General derived representation and Lie module eigenspace shift -/

/-- In any Lie module $M$ over a Lie algebra $L$, if $[X, L_+] = \lambda L_+$ in $L$ and $X$ acts
on $v \in M$ with eigenvalue $\mu$, then $X$ acts on $L_+ \cdot v$ with eigenvalue
$\mu + \lambda$. -/
theorem lieModule_ladder_shift {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {X Lpos : L} {lam mu : R} {v : M}
    (hcomm : ⁅X, Lpos⁆ = lam • Lpos) (hv : ⁅X, v⁆ = mu • v) :
    ⁅X, ⁅Lpos, v⁆⁆ = (mu + lam) • ⁅Lpos, v⁆ := by
  rw [leibniz_lie, hcomm, hv, smul_lie, lie_smul, add_comm, add_smul]

/-- For linear endomorphisms $\tilde{X}, L_+ \in \mathrm{End}_R(V)$, if
$[\tilde{X}, L_+] = \lambda L_+$ and $\tilde{X} v = \mu v$, then
$\tilde{X}(L_+ v) = (\mu + \lambda)(L_+ v)$. -/
theorem endomorphism_ladder_shift {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {Xtilde Lpos : Module.End R V} {lam mu : R} {v : V}
    (hcomm : ⁅Xtilde, Lpos⁆ = lam • Lpos) (hv : Xtilde v = mu • v) :
    Xtilde (Lpos v) = (mu + lam) • (Lpos v) := by
  have happ : Xtilde (Lpos v) - Lpos (Xtilde v) = lam • Lpos v :=
    LinearMap.congr_fun hcomm v
  rw [hv, map_smul, sub_eq_iff_eq_add] at happ
  rw [happ, add_comm, add_smul]

/-- Any Lie algebra representation $\rho : \mathfrak{sl}_2(R) \to \mathrm{End}_R(V)$ intertwines
the Lie bracket with the endomorphism commutator $[\rho(X), \rho(L)] = \rho([X, L])$. -/
theorem derivedRep_commutator {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ρ : SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ Module.End R V)
    (X L : SpecialLinear.sl (Fin 2) R) :
    ⁅ρ X, ρ L⁆ = ρ ⁅X, L⁆ :=
  (ρ.map_lie X L).symm

/-- Weight-shift formula for a Lie algebra representation
$\rho : \mathfrak{sl}_2(R) \to \mathrm{End}_R(V)$: if $[X, L_+] = \lambda L_+$ and
$\rho(X) v = \mu v$, then $\rho(X)(\rho(L_+) v) = (\mu + \lambda)(\rho(L_+) v)$. -/
theorem derivedRep_ladder_shift {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (ρ : SpecialLinear.sl (Fin 2) R →ₗ⁅R⁆ Module.End R V)
    {X Lpos : SpecialLinear.sl (Fin 2) R} {lam mu : R} {v : V}
    (hcomm : ⁅X, Lpos⁆ = lam • Lpos) (hv : ρ X v = mu • v) :
    ρ X (ρ Lpos v) = (mu + lam) • (ρ Lpos v) :=
  endomorphism_ladder_shift (by rw [derivedRep_commutator, hcomm, map_smul]) hv

/-! ### 3. Subgroup cases and linear eigenvalue systems -/

private lemma lie_sl2Lift_Z {R : Type*} [CommRing R] [Algebra ℝ R] (a b c : R) :
    ⁅sl2Lift R sl2GenZ,
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      (-2 * b) • sl2Lift R sl2GenA + (2 * a) • sl2Lift R sl2GenB +
        (0 : R) • sl2Lift R sl2GenZ := by
  simp only [lie_add, lie_smul, ← (sl2Lift R).map_lie, lie_sl2GenZ_sl2GenA, lie_sl2GenZ_sl2GenB,
    lie_self, map_zero, map_smul, smul_zero, add_zero, zero_smul]
  rw [← IsScalarTower.algebraMap_smul R (2 : ℝ), ← IsScalarTower.algebraMap_smul R (-2 : ℝ),
    smul_smul, smul_smul, map_neg, map_ofNat, add_comm,
    show b * -(2 : R) = -2 * b by ring, show a * (2 : R) = 2 * a by ring]

/-- Linear eigenvalue system for $\mathrm{ad}(Z)$ on
$L = a A + b B + c Z \in \mathfrak{sl}_2(R)$: $[Z, L] = \lambda L$ holds if and only if
$-2 b = \lambda a$, $2 a = \lambda b$, and $0 = \lambda c$. -/
theorem elliptic_eigen_system_iff {R : Type*} [CommRing R] [Algebra ℝ R] (a b c lam : R) :
    ⁅sl2Lift R sl2GenZ,
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      lam • (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ) ↔
      (-2 * b = lam * a ∧ 2 * a = lam * b ∧ 0 = lam * c) := by
  rw [lie_sl2Lift_Z]; simp only [smul_add, smul_smul]; exact sl2Lift_comb_eq_iff

/-- Over $\mathbb{C}$, the roots of $\lambda^2 + 4 = 0$ are $\pm 2\mathrm{i}$. -/
theorem complex_sq_add_four_eq_zero_iff {lam : ℂ} :
    lam ^ 2 + 4 = 0 ↔ lam = 2 * Complex.I ∨ lam = -2 * Complex.I := by
  have hfac : lam ^ 2 + 4 = (lam - 2 * Complex.I) * (lam + 2 * Complex.I) := by
    calc
      lam ^ 2 + 4 = lam ^ 2 - (2 * Complex.I) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      _ = (lam - 2 * Complex.I) * (lam + 2 * Complex.I) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]

/-- Over $\mathbb{C}$, a nonzero eigenvector $(a, b, c) \neq 0$ of $\mathrm{ad}(Z)$ with nonzero
eigenvalue $\lambda \neq 0$ exists if and only if $\lambda^2 + 4 = 0$. -/
theorem elliptic_complex_solvable_iff {lam : ℂ} (hlam : lam ≠ 0) :
    (∃ a b c : ℂ, (a, b, c) ≠ 0 ∧
      ⁅sl2Lift ℂ sl2GenZ,
          a • sl2Lift ℂ sl2GenA + b • sl2Lift ℂ sl2GenB + c • sl2Lift ℂ sl2GenZ⁆ =
        lam • (a • sl2Lift ℂ sl2GenA + b • sl2Lift ℂ sl2GenB + c • sl2Lift ℂ sl2GenZ)) ↔
      lam ^ 2 + 4 = 0 := by
  constructor
  · rintro ⟨a, b, c, hne, hsys⟩
    rcases (elliptic_eigen_system_iff a b c lam).mp hsys with ⟨ha, hb, hc⟩
    have hc0 : c = 0 := (mul_eq_zero.mp hc.symm).resolve_left hlam
    have ha2 : (lam ^ 2 + 4) * a = 0 := by linear_combination -lam * ha + 2 * hb
    have hb2 : (lam ^ 2 + 4) * b = 0 := by linear_combination -lam * hb - 2 * ha
    by_contra h4
    exact hne (by simp [(mul_eq_zero.mp ha2).resolve_left h4,
      (mul_eq_zero.mp hb2).resolve_left h4, hc0])
  · intro h4
    rcases complex_sq_add_four_eq_zero_iff.mp h4 with rfl | rfl
    · refine ⟨Complex.I, 1, 0, by simp, (elliptic_eigen_system_iff _ _ _ _).mpr ?_⟩
      exact ⟨by linear_combination -2 * Complex.I_sq, by ring, by ring⟩
    · refine ⟨-Complex.I, 1, 0, by simp, (elliptic_eigen_system_iff _ _ _ _).mpr ?_⟩
      exact ⟨by linear_combination -2 * Complex.I_sq, by ring, by ring⟩

/-- Elliptic raising operator $L_+ = \mathrm{i} A + B \in \mathfrak{sl}_2(\mathbb{C})$. -/
def ellipticLadderPos : SpecialLinear.sl (Fin 2) ℂ :=
  Complex.I • sl2Lift ℂ sl2GenA + sl2Lift ℂ sl2GenB

/-- Elliptic lowering operator $L_- = -\mathrm{i} A + B \in \mathfrak{sl}_2(\mathbb{C})$. -/
def ellipticLadderNeg : SpecialLinear.sl (Fin 2) ℂ :=
  (-Complex.I) • sl2Lift ℂ sl2GenA + sl2Lift ℂ sl2GenB

/-- The elliptic raising operator satisfies $[Z, L_+] = 2\mathrm{i} L_+$ in
$\mathfrak{sl}_2(\mathbb{C})$. -/
theorem lie_sl2GenZ_ellipticLadderPos :
    ⁅sl2Lift ℂ sl2GenZ, ellipticLadderPos⁆ = (2 * Complex.I) • ellipticLadderPos := by
  have h := (elliptic_eigen_system_iff Complex.I (1 : ℂ) 0 (2 * Complex.I)).mpr
    ⟨by linear_combination -2 * Complex.I_sq, by ring, by ring⟩
  simpa [ellipticLadderPos] using h

/-- The elliptic lowering operator satisfies $[Z, L_-] = -2\mathrm{i} L_-$ in
$\mathfrak{sl}_2(\mathbb{C})$. -/
theorem lie_sl2GenZ_ellipticLadderNeg :
    ⁅sl2Lift ℂ sl2GenZ, ellipticLadderNeg⁆ = (-2 * Complex.I) • ellipticLadderNeg := by
  have h := (elliptic_eigen_system_iff (-Complex.I) (1 : ℂ) 0 (-2 * Complex.I)).mpr
    ⟨by linear_combination -2 * Complex.I_sq, by ring, by ring⟩
  simpa [ellipticLadderNeg] using h

private lemma real_sq_add_four_ne_zero (lam : ℝ) : lam ^ 2 + 4 ≠ 0 := by positivity

/-- Over $\mathbb{R}$, $\lambda^2 + 4 \neq 0$ for all $\lambda \in \mathbb{R}$, and $\mathrm{ad}(Z)$
admits no nonzero eigenvector in $\mathfrak{sl}_2(\mathbb{R})$ with nonzero real eigenvalue. -/
theorem no_real_elliptic_ladder :
    (∀ lam : ℝ, lam ^ 2 + 4 ≠ 0) ∧
      ¬ ∃ (lam : ℝ) (L : SpecialLinear.sl (Fin 2) ℝ),
        lam ≠ 0 ∧ L ≠ 0 ∧ ⁅sl2GenZ, L⁆ = lam • L := by
  refine ⟨real_sq_add_four_ne_zero, ?_⟩
  rintro ⟨lam, L, hlam, hL, heig⟩
  set v := sl2ABZEquiv ℝ L
  have hLv : v 0 • sl2Lift ℝ sl2GenA + v 1 • sl2Lift ℝ sl2GenB + v 2 • sl2Lift ℝ sl2GenZ = L :=
    (sl2ABZEquiv ℝ).symm_apply_apply L
  rw [← sl2Lift_self sl2GenZ, ← hLv, elliptic_eigen_system_iff] at heig
  rcases heig with ⟨ha, hb, hc⟩
  have hc0 : v 2 = 0 := (mul_eq_zero.mp hc.symm).resolve_left hlam
  have ha2 : (lam ^ 2 + 4) * v 0 = 0 := by linear_combination -lam * ha + 2 * hb
  have hb2 : (lam ^ 2 + 4) * v 1 = 0 := by linear_combination -lam * hb - 2 * ha
  have ha0 : v 0 = 0 := (mul_eq_zero.mp ha2).resolve_left (real_sq_add_four_ne_zero lam)
  have hb0 : v 1 = 0 := (mul_eq_zero.mp hb2).resolve_left (real_sq_add_four_ne_zero lam)
  exact hL (by rw [← hLv, ha0, hb0, hc0]; simp)

private lemma lie_sl2Lift_B {R : Type*} [CommRing R] [Algebra ℝ R] (a b c : R) :
    ⁅sl2Lift R sl2GenB,
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      (2 * c) • sl2Lift R sl2GenA + (0 : R) • sl2Lift R sl2GenB +
        ((1 / 2 : ℝ) • a) • sl2Lift R sl2GenZ := by
  simp only [lie_add, lie_smul, ← (sl2Lift R).map_lie, lie_sl2GenB_sl2GenA, lie_sl2GenB_sl2GenZ,
    lie_self, map_zero, map_smul, smul_zero, add_zero, zero_smul]
  rw [← IsScalarTower.algebraMap_smul R (1 / 2 : ℝ), ← IsScalarTower.algebraMap_smul R (2 : ℝ),
    smul_smul, smul_smul, map_ofNat, Algebra.smul_def, mul_comm a, mul_comm c, add_comm]

/-- Linear eigenvalue system for $\mathrm{ad}(B)$ on
$L = a A + b B + c Z \in \mathfrak{sl}_2(R)$: $[B, L] = \lambda L$ holds if and only if
$2 c = \lambda a$, $0 = \lambda b$, and $\frac{1}{2} a = \lambda c$. -/
theorem hyperbolic_eigen_system_iff {R : Type*} [CommRing R] [Algebra ℝ R] (a b c lam : R) :
    ⁅sl2Lift R sl2GenB,
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      lam • (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ) ↔
      (2 * c = lam * a ∧ 0 = lam * b ∧ (1 / 2 : ℝ) • a = lam * c) := by
  rw [lie_sl2Lift_B]; simp only [smul_add, smul_smul]; exact sl2Lift_comb_eq_iff

private lemma two_mul_half_smul {R : Type*} [CommRing R] [Algebra ℝ R] (x : R) :
    2 * ((1 / 2 : ℝ) • x) = x := by
  rw [Algebra.smul_def]; linear_combination x * two_mul_half (R := R)

/-- Over any commutative $\mathbb{R}$-algebra $R$, $\mathrm{ad}(B)$ admits an eigenvector
$a A + b B + c Z$ with unit $A$-coefficient $a \in R^\times$ for eigenvalue $\lambda \in R$ if and
only if $\lambda^2 = 1$. -/
theorem hyperbolic_unit_solvable_iff {R : Type*} [CommRing R] [Algebra ℝ R] {lam : R} :
    (∃ a b c : R, IsUnit a ∧
      ⁅sl2Lift R sl2GenB,
          a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
        lam • (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ)) ↔
      lam ^ 2 = 1 := by
  constructor
  · rintro ⟨a, b, c, hu, hsys⟩
    rcases (hyperbolic_eigen_system_iff a b c lam).mp hsys with ⟨hc, _, ha⟩
    refine hu.mul_right_cancel ?_
    calc
      lam ^ 2 * a = lam * (2 * c) := by rw [hc]; ring
      _ = 2 * (lam * c) := by ring
      _ = 2 * ((1 / 2 : ℝ) • a) := by rw [← ha]
      _ = 1 * a := by rw [two_mul_half_smul, one_mul]
  · intro hsq
    refine ⟨lam, 0, algebraMap ℝ R (1 / 2 : ℝ),
      IsUnit.of_mul_eq_one lam (by simpa [sq] using hsq),
      (hyperbolic_eigen_system_iff _ _ _ _).mpr ⟨?_, by ring, by rw [Algebra.smul_def, mul_comm]⟩⟩
    rw [two_mul_half, ← sq, hsq]

/-- Normalized hyperbolic solubility: an eigenvector of $\mathrm{ad}(B)$ of the form
$a A + \frac{1}{2} Z$ with eigenvalue $\lambda \in R$ exists if and only if $\lambda^2 = 1$. -/
theorem hyperbolic_normalized_solvable_iff {R : Type*} [CommRing R] [Algebra ℝ R] {lam : R} :
    (∃ a : R,
      ⁅sl2Lift R sl2GenB,
          a • sl2Lift R sl2GenA + algebraMap ℝ R (1 / 2 : ℝ) • sl2Lift R sl2GenZ⁆ =
        lam • (a • sl2Lift R sl2GenA + algebraMap ℝ R (1 / 2 : ℝ) • sl2Lift R sl2GenZ)) ↔
      lam ^ 2 = 1 := by
  constructor
  · rintro ⟨a, h⟩
    rcases (hyperbolic_eigen_system_iff a 0 (algebraMap ℝ R (1 / 2 : ℝ)) lam).mp
      (by simpa using h) with ⟨hc, _, ha⟩
    have halam : a = lam := by
      calc
        a = 2 * ((1 / 2 : ℝ) • a) := (two_mul_half_smul a).symm
        _ = lam * (2 * algebraMap ℝ R (1 / 2 : ℝ)) := by rw [ha]; ring
        _ = lam := by rw [two_mul_half, mul_one]
    rw [two_mul_half, halam] at hc
    linear_combination -hc
  · intro hsq
    refine ⟨lam, ?_⟩
    have h := (hyperbolic_eigen_system_iff lam 0 (algebraMap ℝ R (1 / 2 : ℝ)) lam).mpr
      ⟨by rw [two_mul_half, ← sq, hsq], by ring, by rw [Algebra.smul_def, mul_comm]⟩
    simpa using h

/-- Standard real hyperbolic raising operator $L_+ = A + \frac{1}{2} Z \in
\mathfrak{sl}_2(\mathbb{R})$. -/
def hyperbolicRealLadderPos : SpecialLinear.sl (Fin 2) ℝ :=
  sl2GenA + (1 / 2 : ℝ) • sl2GenZ

/-- Standard real hyperbolic lowering operator $L_- = -A + \frac{1}{2} Z \in
\mathfrak{sl}_2(\mathbb{R})$. -/
def hyperbolicRealLadderNeg : SpecialLinear.sl (Fin 2) ℝ :=
  -sl2GenA + (1 / 2 : ℝ) • sl2GenZ

/-- The real hyperbolic raising operator satisfies $[B, L_+] = 1 \cdot L_+$ in
$\mathfrak{sl}_2(\mathbb{R})$. -/
theorem lie_sl2GenB_hyperbolicRealLadderPos :
    ⁅sl2GenB, hyperbolicRealLadderPos⁆ = (1 : ℝ) • hyperbolicRealLadderPos := by
  have h := (hyperbolic_eigen_system_iff (1 : ℝ) 0 (1 / 2 : ℝ) 1).mpr
    ⟨by ring, by ring, by norm_num⟩
  simpa [hyperbolicRealLadderPos] using h

/-- The real hyperbolic lowering operator satisfies $[B, L_-] = (-1) \cdot L_-$ in
$\mathfrak{sl}_2(\mathbb{R})$. -/
theorem lie_sl2GenB_hyperbolicRealLadderNeg :
    ⁅sl2GenB, hyperbolicRealLadderNeg⁆ = (-1 : ℝ) • hyperbolicRealLadderNeg := by
  have h := (hyperbolic_eigen_system_iff (-1 : ℝ) 0 (1 / 2 : ℝ) (-1)).mpr
    ⟨by ring, by ring, by norm_num⟩
  simpa [hyperbolicRealLadderNeg] using h

/-- Additional split-complex hyperbolic raising operator
$L_+^h = \epsilon A + \frac{1}{2} Z \in \mathfrak{sl}_2(\mathbb{R}[\epsilon])$ over
`QuadraticAlgebra ℝ 1 0` ($\epsilon^2 = 1$). -/
def hyperbolicSplitLadderPos : SpecialLinear.sl (Fin 2) (QuadraticAlgebra ℝ 1 0) :=
  (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) •
      sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenA +
    algebraMap ℝ (QuadraticAlgebra ℝ 1 0) (1 / 2 : ℝ) •
      sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenZ

/-- Additional split-complex hyperbolic lowering operator
$L_-^h = -\epsilon A + \frac{1}{2} Z \in \mathfrak{sl}_2(\mathbb{R}[\epsilon])$ over
`QuadraticAlgebra ℝ 1 0` ($\epsilon^2 = 1$). -/
def hyperbolicSplitLadderNeg : SpecialLinear.sl (Fin 2) (QuadraticAlgebra ℝ 1 0) :=
  (-(QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0)) •
      sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenA +
    algebraMap ℝ (QuadraticAlgebra ℝ 1 0) (1 / 2 : ℝ) •
      sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenZ

private lemma omega_sq_split : (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) ^ 2 = 1 := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_add]; simp

/-- The split-complex hyperbolic raising operator satisfies $[B, L_+^h] = \epsilon L_+^h$ over
`QuadraticAlgebra ℝ 1 0`. -/
theorem lie_sl2GenB_hyperbolicSplitLadderPos :
    ⁅sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB, hyperbolicSplitLadderPos⁆ =
      (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) • hyperbolicSplitLadderPos := by
  have h := (hyperbolic_eigen_system_iff
    (QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) 0
    (algebraMap ℝ _ (1 / 2 : ℝ)) QuadraticAlgebra.omega).mpr
    ⟨by rw [two_mul_half, ← sq, omega_sq_split], by ring, by rw [Algebra.smul_def, mul_comm]⟩
  simpa [hyperbolicSplitLadderPos] using h

/-- The split-complex hyperbolic lowering operator satisfies $[B, L_-^h] = -\epsilon L_-^h$ over
`QuadraticAlgebra ℝ 1 0`. -/
theorem lie_sl2GenB_hyperbolicSplitLadderNeg :
    ⁅sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB, hyperbolicSplitLadderNeg⁆ =
      (-(QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0)) • hyperbolicSplitLadderNeg := by
  have h := (hyperbolic_eigen_system_iff
    (-QuadraticAlgebra.omega : QuadraticAlgebra ℝ 1 0) 0
    (algebraMap ℝ _ (1 / 2 : ℝ)) (-QuadraticAlgebra.omega)).mpr
    ⟨by rw [two_mul_half, neg_mul_neg, ← sq, omega_sq_split], by ring,
      by rw [Algebra.smul_def, mul_comm]⟩
  simpa [hyperbolicSplitLadderNeg] using h

/-- Real linear independence of $1$ and $\epsilon$ (`QuadraticAlgebra.omega`) in
`QuadraticAlgebra ℝ 1 0`, witnessing that $\pm 1$ and $\pm \epsilon$ shift $B$-weights along
$\mathbb{R}$-linearly independent directions in the double-number plane. -/
theorem linearIndependent_one_omega_split :
    LinearIndependent ℝ ![(1 : QuadraticAlgebra ℝ 1 0), QuadraticAlgebra.omega] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hre1 : (1 : QuadraticAlgebra ℝ 1 0).re = 1 := rfl
  have him1 : (1 : QuadraticAlgebra ℝ 1 0).im = 0 := rfl
  exact ⟨by simpa [hre1] using congrArg QuadraticAlgebra.re hst,
    by simpa [him1] using congrArg QuadraticAlgebra.im hst⟩

/-- Orthogonal two-directional $B$-weight shifts: in any representation of
$\mathfrak{sl}_2(\mathbb{R}[\epsilon])$, $L_+$ shifts a $B$-eigenvector of weight $\mu$ to
$\mu + 1$, whereas $L_\pm^h$ shifts it to $\mu \pm \epsilon$. -/
theorem hyperbolic_split_orthogonal_shifts {V : Type*} [AddCommGroup V]
    [Module (QuadraticAlgebra ℝ 1 0) V]
    (ρ : SpecialLinear.sl (Fin 2) (QuadraticAlgebra ℝ 1 0) →ₗ⁅QuadraticAlgebra ℝ 1 0⁆
      Module.End (QuadraticAlgebra ℝ 1 0) V)
    {mu : QuadraticAlgebra ℝ 1 0} {v : V}
    (hv : ρ (sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB) v = mu • v) :
    ρ (sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB)
        (ρ (sl2Lift (QuadraticAlgebra ℝ 1 0) hyperbolicRealLadderPos) v) =
        (mu + 1) • ρ (sl2Lift (QuadraticAlgebra ℝ 1 0) hyperbolicRealLadderPos) v ∧
      ρ (sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB) (ρ hyperbolicSplitLadderPos v) =
        (mu + QuadraticAlgebra.omega) • ρ hyperbolicSplitLadderPos v ∧
      ρ (sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB) (ρ hyperbolicSplitLadderNeg v) =
        (mu - QuadraticAlgebra.omega) • ρ hyperbolicSplitLadderNeg v := by
  have hreal : ⁅sl2Lift (QuadraticAlgebra ℝ 1 0) sl2GenB,
      sl2Lift (QuadraticAlgebra ℝ 1 0) hyperbolicRealLadderPos⁆ =
      (1 : QuadraticAlgebra ℝ 1 0) • sl2Lift (QuadraticAlgebra ℝ 1 0) hyperbolicRealLadderPos := by
    rw [← (sl2Lift (QuadraticAlgebra ℝ 1 0)).map_lie, lie_sl2GenB_hyperbolicRealLadderPos,
      one_smul, one_smul]
  refine ⟨derivedRep_ladder_shift ρ hreal hv,
    derivedRep_ladder_shift ρ lie_sl2GenB_hyperbolicSplitLadderPos hv, ?_⟩
  simpa [sub_eq_add_neg] using
    derivedRep_ladder_shift ρ lie_sl2GenB_hyperbolicSplitLadderNeg hv

/-- Disproof of the dual-unit macro typo $\pm \varepsilon A + \frac{1}{2} Z$ over `DualNumber ℝ`
for generator $B$: since $\varepsilon^2 = 0 \neq 1$, neither $+\varepsilon A + \frac{1}{2} Z$ nor
$-\varepsilon A + \frac{1}{2} Z$ is an $\mathrm{ad}(B)$-eigenvector for any
$\lambda \in \mathbb{R}[\varepsilon]$. -/
theorem hyperbolic_dual_typo_disproof (lam : DualNumber ℝ) :
    ⁅sl2Lift (DualNumber ℝ) sl2GenB,
        (DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA +
          algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ⁆ ≠
      lam • ((DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA +
        algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ) ∧
    ⁅sl2Lift (DualNumber ℝ) sl2GenB,
        (-(DualNumber.eps : DualNumber ℝ)) • sl2Lift (DualNumber ℝ) sl2GenA +
          algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ⁆ ≠
      lam • ((-(DualNumber.eps : DualNumber ℝ)) • sl2Lift (DualNumber ℝ) sl2GenA +
        algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ) := by
  constructor <;> intro h
  · have hsys := (hyperbolic_eigen_system_iff
      (DualNumber.eps : DualNumber ℝ) 0 (algebraMap ℝ _ (1 / 2 : ℝ)) lam).mp (by simpa using h)
    have hfst := congrArg TrivSqZeroExt.fst hsys.1
    rw [two_mul_half] at hfst; norm_num at hfst
  · have hsys := (hyperbolic_eigen_system_iff
      (-DualNumber.eps : DualNumber ℝ) 0 (algebraMap ℝ _ (1 / 2 : ℝ)) lam).mp (by simpa using h)
    have hfst := congrArg TrivSqZeroExt.fst hsys.1
    rw [two_mul_half] at hfst; norm_num at hfst

private lemma lie_sl2Lift_parabolic {R : Type*} [CommRing R] [Algebra ℝ R] (a b c : R) :
    ⁅sl2Lift R (sl2GenB - (1 / 2 : ℝ) • sl2GenZ),
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      (b + 2 * c) • sl2Lift R sl2GenA + (-a) • sl2Lift R sl2GenB +
        ((1 / 2 : ℝ) • a) • sl2Lift R sl2GenZ := by
  rw [map_sub, map_smul, sub_lie, smul_lie, lie_sl2Lift_B, lie_sl2Lift_Z]
  simp only [zero_smul, add_zero, smul_add]
  rw [← IsScalarTower.algebraMap_smul R (1 / 2 : ℝ) ((-2 * b) • sl2Lift R sl2GenA),
    ← IsScalarTower.algebraMap_smul R (1 / 2 : ℝ) ((2 * a) • sl2Lift R sl2GenB),
    smul_smul, smul_smul]
  have h1 : algebraMap ℝ R (1 / 2 : ℝ) * (-2 * b) = -b := by
    linear_combination -b * two_mul_half (R := R)
  have h2 : algebraMap ℝ R (1 / 2 : ℝ) * (2 * a) = a := by
    linear_combination a * two_mul_half (R := R)
  rw [h1, h2]
  rw [show (2 * c) • sl2Lift R sl2GenA + ((1 / 2 : ℝ) • a) • sl2Lift R sl2GenZ -
      ((-b) • sl2Lift R sl2GenA + a • sl2Lift R sl2GenB) =
      (b • sl2Lift R sl2GenA + (2 * c) • sl2Lift R sl2GenA) + -(a • sl2Lift R sl2GenB) +
        ((1 / 2 : ℝ) • a) • sl2Lift R sl2GenZ by rw [neg_smul]; abel, ← add_smul, ← neg_smul]

/-- Linear eigenvalue system for the positive parabolic generator $X = B - \frac{1}{2} Z$ of $N'$
on $L = a A + b B + c Z \in \mathfrak{sl}_2(R)$: $[B - \frac{1}{2} Z, L] = \lambda L$ holds if and
only if $b + 2 c = \lambda a$, $-a = \lambda b$, and $\frac{1}{2} a = \lambda c$. -/
theorem parabolic_eigen_system_iff {R : Type*} [CommRing R] [Algebra ℝ R] (a b c lam : R) :
    ⁅sl2Lift R (sl2GenB - (1 / 2 : ℝ) • sl2GenZ),
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      lam • (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ) ↔
      ((b + 2 * c) = lam * a ∧ -a = lam * b ∧ (1 / 2 : ℝ) • a = lam * c) := by
  rw [lie_sl2Lift_parabolic]; simp only [smul_add, smul_smul]; exact sl2Lift_comb_eq_iff

/-- Linear eigenvalue system for the negated parabolic generator $-B + \frac{1}{2} Z$ of $N'$,
negating the left-hand sides of the positive-generator system. -/
theorem parabolic_negGen_eigen_system_iff {R : Type*} [CommRing R] [Algebra ℝ R] (a b c lam : R) :
    ⁅sl2Lift R (-sl2GenB + (1 / 2 : ℝ) • sl2GenZ),
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      lam • (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ) ↔
      (-(b + 2 * c) = lam * a ∧ a = lam * b ∧ (-1 / 2 : ℝ) • a = lam * c) := by
  rw [show -sl2GenB + (1 / 2 : ℝ) • sl2GenZ = -(sl2GenB - (1 / 2 : ℝ) • sl2GenZ) by abel,
    map_neg, neg_lie, neg_eq_iff_eq_neg, ← neg_smul, parabolic_eigen_system_iff]
  rw [neg_div, neg_smul]
  simp only [neg_mul, neg_eq_iff_eq_neg, neg_neg]

/-- Normalized parabolic solubility: an eigenvector of $\mathrm{ad}(B - \frac{1}{2} Z)$ of the form
$a A - B + \frac{1}{2} Z$ with eigenvalue $\lambda \in R$ exists if and only if
$\lambda^2 = 0$. -/
theorem parabolic_normalized_solvable_iff {R : Type*} [CommRing R] [Algebra ℝ R] {lam : R} :
    (∃ a : R,
      ⁅sl2Lift R (sl2GenB - (1 / 2 : ℝ) • sl2GenZ),
          a • sl2Lift R sl2GenA - sl2Lift R sl2GenB +
            algebraMap ℝ R (1 / 2 : ℝ) • sl2Lift R sl2GenZ⁆ =
        lam • (a • sl2Lift R sl2GenA - sl2Lift R sl2GenB +
          algebraMap ℝ R (1 / 2 : ℝ) • sl2Lift R sl2GenZ)) ↔
      lam ^ 2 = 0 := by
  have h2 : (-1 : R) + 2 * algebraMap ℝ R (1 / 2 : ℝ) = 0 := by
    rw [two_mul_half]; ring
  have hform (a : R) :
      a • sl2Lift R sl2GenA - sl2Lift R sl2GenB +
          algebraMap ℝ R (1 / 2 : ℝ) • sl2Lift R sl2GenZ =
        a • sl2Lift R sl2GenA + (-1 : R) • sl2Lift R sl2GenB +
          algebraMap ℝ R (1 / 2 : ℝ) • sl2Lift R sl2GenZ := by
    rw [neg_one_smul, sub_eq_add_neg]
  constructor
  · rintro ⟨a, h⟩
    rw [hform] at h
    rcases (parabolic_eigen_system_iff a (-1) (algebraMap ℝ R (1 / 2 : ℝ)) lam).mp h with
      ⟨hbc, hb, _⟩
    have halam : a = lam := by linear_combination -hb
    rw [h2, halam] at hbc
    linear_combination -hbc
  · intro hsq
    refine ⟨lam, ?_⟩
    rw [hform]
    exact (parabolic_eigen_system_iff lam (-1) (algebraMap ℝ R (1 / 2 : ℝ)) lam).mpr
      ⟨by rw [h2, ← sq, hsq], by ring, by rw [Algebra.smul_def, mul_comm]⟩

/-- Over any integral domain $\mathbb{R}$-algebra $R$ (in particular $\mathbb{R}$ or $\mathbb{C}$),
every nonzero eigenvector of $\mathrm{ad}(B - \frac{1}{2} Z)$ has eigenvalue $\lambda = 0$ and
satisfies $a = 0$, $b + 2 c = 0$, so it fails to shift weights. -/
theorem parabolic_domain_eigen_eq_zero {R : Type*} [CommRing R] [IsDomain R] [Algebra ℝ R]
    {a b c lam : R} (hne : (a, b, c) ≠ 0)
    (heig : ⁅sl2Lift R (sl2GenB - (1 / 2 : ℝ) • sl2GenZ),
        a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ⁆ =
      lam • (a • sl2Lift R sl2GenA + b • sl2Lift R sl2GenB + c • sl2Lift R sl2GenZ)) :
    lam = 0 ∧ a = 0 ∧ b + 2 * c = 0 := by
  rcases (parabolic_eigen_system_iff a b c lam).mp heig with ⟨hbc, hb, hc⟩
  have hsqa : lam ^ 2 * a = 0 := by
    calc
      lam ^ 2 * a = lam * (b + 2 * c) := by rw [hbc]; ring
      _ = lam * b + 2 * (lam * c) := by ring
      _ = -a + 2 * ((1 / 2 : ℝ) • a) := by rw [← hb, ← hc]
      _ = 0 := by rw [two_mul_half_smul]; ring
  have hlam0 : lam = 0 := by
    by_contra hlam
    have ha0 : a = 0 := (mul_eq_zero.mp hsqa).resolve_left (pow_ne_zero 2 hlam)
    have hb0 : b = 0 := (mul_eq_zero.mp (by rw [ha0, neg_zero] at hb; exact hb.symm)).resolve_left
      hlam
    have hc0 : c = 0 := (mul_eq_zero.mp (by rw [ha0, smul_zero] at hc; exact hc.symm)).resolve_left
      hlam
    exact hne (by simp [ha0, hb0, hc0])
  subst hlam0
  exact ⟨rfl, by simpa using hb, by simpa using hbc⟩

/-- Parabolic raising operator
$L_+ = \varepsilon A - B + \frac{1}{2} Z \in \mathfrak{sl}_2(\mathbb{R}[\varepsilon])$ over
`DualNumber ℝ`. -/
def parabolicLadderPos : SpecialLinear.sl (Fin 2) (DualNumber ℝ) :=
  (DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA -
    sl2Lift (DualNumber ℝ) sl2GenB +
    (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ

/-- Parabolic lowering operator
$L_- = -\varepsilon A - B + \frac{1}{2} Z \in \mathfrak{sl}_2(\mathbb{R}[\varepsilon])$ over
`DualNumber ℝ`. -/
def parabolicLadderNeg : SpecialLinear.sl (Fin 2) (DualNumber ℝ) :=
  (-(DualNumber.eps : DualNumber ℝ)) • sl2Lift (DualNumber ℝ) sl2GenA -
    sl2Lift (DualNumber ℝ) sl2GenB +
    (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ

/-- The dual unit $\varepsilon \in \mathbb{R}[\varepsilon]$ is nonzero while satisfying
$\varepsilon^2 = 0$. -/
theorem dualNumber_eps_ne_zero_and_sq :
    (DualNumber.eps : DualNumber ℝ) ≠ 0 ∧ (-DualNumber.eps : DualNumber ℝ) ≠ 0 ∧
      (DualNumber.eps : DualNumber ℝ) ^ 2 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_, by rw [sq, DualNumber.eps_mul_eps]⟩ <;>
    · have := congrArg TrivSqZeroExt.snd h; norm_num at this

/-- The parabolic raising operator satisfies $[B - \frac{1}{2} Z, L_+] = \varepsilon L_+$ over
`DualNumber ℝ`. -/
theorem lie_parabolic_parabolicLadderPos :
    ⁅sl2Lift (DualNumber ℝ) (sl2GenB - (1 / 2 : ℝ) • sl2GenZ), parabolicLadderPos⁆ =
      (DualNumber.eps : DualNumber ℝ) • parabolicLadderPos := by
  have h := (parabolic_eigen_system_iff
    (DualNumber.eps : DualNumber ℝ) (-1) (algebraMap ℝ _ (1 / 2 : ℝ)) DualNumber.eps).mpr
    ⟨by rw [two_mul_half, DualNumber.eps_mul_eps]; ring, by ring,
      by rw [Algebra.smul_def, mul_comm]⟩
  simpa [parabolicLadderPos, IsScalarTower.algebraMap_smul, sub_eq_add_neg] using h

/-- The parabolic lowering operator satisfies $[B - \frac{1}{2} Z, L_-] = -\varepsilon L_-$ over
`DualNumber ℝ`. -/
theorem lie_parabolic_parabolicLadderNeg :
    ⁅sl2Lift (DualNumber ℝ) (sl2GenB - (1 / 2 : ℝ) • sl2GenZ), parabolicLadderNeg⁆ =
      (-(DualNumber.eps : DualNumber ℝ)) • parabolicLadderNeg := by
  have h := (parabolic_eigen_system_iff
    (-DualNumber.eps : DualNumber ℝ) (-1) (algebraMap ℝ _ (1 / 2 : ℝ)) (-DualNumber.eps)).mpr
    ⟨by rw [two_mul_half, neg_mul_neg, DualNumber.eps_mul_eps]; ring, by ring,
      by rw [Algebra.smul_def, mul_comm]⟩
  simpa [parabolicLadderNeg, IsScalarTower.algebraMap_smul, sub_eq_add_neg] using h

/-- Disproof of the typographical formula $\varepsilon A - B + \frac{1}{2} B$ over `DualNumber ℝ`:
replacing $\frac{1}{2} Z$ by $\frac{1}{2} B$ fails the parabolic ladder commutation relation. -/
theorem parabolic_typo_B_half_disproof :
    ⁅sl2Lift (DualNumber ℝ) (sl2GenB - (1 / 2 : ℝ) • sl2GenZ),
        (DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA -
          sl2Lift (DualNumber ℝ) sl2GenB + (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenB⁆ ≠
      (DualNumber.eps : DualNumber ℝ) •
        ((DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA -
          sl2Lift (DualNumber ℝ) sl2GenB + (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenB) := by
  intro h
  have hcomb :
      (DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA -
          sl2Lift (DualNumber ℝ) sl2GenB + (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenB =
        (DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA +
          algebraMap ℝ (DualNumber ℝ) (-1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenB +
          (0 : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ := by
    rw [IsScalarTower.algebraMap_smul, zero_smul, add_zero, sub_eq_add_neg, add_assoc,
      ← neg_one_smul ℝ (sl2Lift (DualNumber ℝ) sl2GenB), ← add_smul]
    norm_num
  rw [hcomb] at h
  have h1 := ((parabolic_eigen_system_iff (DualNumber.eps : DualNumber ℝ)
    (algebraMap ℝ _ (-1 / 2 : ℝ)) 0 DualNumber.eps).mp h).1
  rw [mul_zero, add_zero, DualNumber.eps_mul_eps] at h1
  have hfst : (-1 / 2 : ℝ) = 0 := congrArg TrivSqZeroExt.fst h1
  norm_num at hfst

/-- Counterexample showing that while `(a, b, c, λ) = (ε, -1, 1/2, ε)` satisfies the printed
linear system on lines 1689–1691 of `eph-wheel-mi.tex`, the printed negated generator
`-B + (1/2) Z` on line 1685 fails `[-B + (1/2) Z, L_+] = ε L_+` over `DualNumber ℝ`. -/
theorem parabolic_negGen_sign_disproof :
    ((-1 : DualNumber ℝ) + 2 * algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ) =
        DualNumber.eps * DualNumber.eps ∧
      -(DualNumber.eps : DualNumber ℝ) = DualNumber.eps * (-1) ∧
      (1 / 2 : ℝ) • (DualNumber.eps : DualNumber ℝ) =
        DualNumber.eps * algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ)) ∧
      ⁅sl2Lift (DualNumber ℝ) (-sl2GenB + (1 / 2 : ℝ) • sl2GenZ), parabolicLadderPos⁆ ≠
        (DualNumber.eps : DualNumber ℝ) • parabolicLadderPos := by
  refine ⟨⟨by rw [two_mul_half, DualNumber.eps_mul_eps]; ring, by ring,
    by rw [Algebra.smul_def, mul_comm]⟩, fun h ↦ ?_⟩
  have hform : parabolicLadderPos =
      (DualNumber.eps : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenA +
        (-1 : DualNumber ℝ) • sl2Lift (DualNumber ℝ) sl2GenB +
        algebraMap ℝ (DualNumber ℝ) (1 / 2 : ℝ) • sl2Lift (DualNumber ℝ) sl2GenZ := by
    rw [parabolicLadderPos, IsScalarTower.algebraMap_smul, neg_one_smul, sub_eq_add_neg]
  rw [hform] at h
  have hb := ((parabolic_negGen_eigen_system_iff (DualNumber.eps : DualNumber ℝ) (-1)
    (algebraMap ℝ _ (1 / 2 : ℝ)) DualNumber.eps).mp h).2.1
  have hsnd : (1 : ℝ) = -1 := by simpa using congrArg TrivSqZeroExt.snd hb
  norm_num at hsnd

end Papers.arxiv_0909_4464

end
