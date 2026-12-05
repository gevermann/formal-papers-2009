module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.Bialgebra.SkewPairing
public import PaperLib.Algebra.HopfAlgebra.Antipode
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.HopfAlgebra.Star

/-!
# Pairing of Complex Hopf $*$-Algebras and Mutual Actions

Core pairing theory and mutual module actions for complex Hopf $*$-algebras and finite Hopf
$C^*$-algebras from Section 2 of Ming Liu, Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum
Double of Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`), developed at complex Hopf $*$-algebra
generality (`[Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A]`).

## Main declarations
- `Papers.arxiv_0908_1046.inverseAntipode_star`, `Papers.arxiv_0908_1046.IsStarPairing`,
  `Papers.arxiv_0908_1046.isStarPairing_iff`, `Papers.arxiv_0908_1046.IsStarPairing.star_pair`,
  `Papers.arxiv_0908_1046.IsStarPairing.star_pair_inverseAntipode`,
  `Papers.arxiv_0908_1046.IsStarPairing.flip`,
  `Papers.arxiv_0908_1046.IsStarPairing.toIsSkewPairing_coop`: pairings of complex Hopf
  $*$-algebras, star and inverse-antipode identities, symmetry, and coopposite skew-pairing bridge.
- `Papers.arxiv_0908_1046.IsNondegenerateStarPairing`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_iff`,
  `Papers.arxiv_0908_1046.IsNondegenerateStarPairing.flip`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_mul_complex`: non-degenerate pairings and the
  concrete ground witness on `ℂ`.
- `Papers.arxiv_0908_1046.leftActAB`, `Papers.arxiv_0908_1046.rightActAB`,
  `Papers.arxiv_0908_1046.leftActBA`, `Papers.arxiv_0908_1046.rightActBA`,
  `Papers.arxiv_0908_1046.muLeftAB`, `Papers.arxiv_0908_1046.muRightAB`,
  `Papers.arxiv_0908_1046.muLeftBA`, `Papers.arxiv_0908_1046.muRightBA`: mutual left and right
  actions, bundled `Module` structures, pairing adjointness, and bimodule associativity.

## Source correspondence
`main.tex` (`arXiv:0908.1046v1`), Section 2 (lines 124–222):
- Definition 2.1 (lines 129–141): `Papers.arxiv_0908_1046.IsStarPairing`,
  `Papers.arxiv_0908_1046.isStarPairing_iff`, `Papers.arxiv_0908_1046.IsStarPairing.star_pair`,
  `Papers.arxiv_0908_1046.IsStarPairing.star_pair_inverseAntipode`,
  `Papers.arxiv_0908_1046.isStarPairing_curry_iff`,
  `Papers.arxiv_0908_1046.IsStarPairing.toIsSkewPairing_coop`.
- Definition 2.2 (lines 143–148): `Papers.arxiv_0908_1046.IsNondegenerateStarPairing`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_iff`,
  `Papers.arxiv_0908_1046.IsNondegenerateStarPairing.flip`,
  `Papers.arxiv_0908_1046.isNondegenerateStarPairing_mul_complex`.
- Mutual actions & Proposition 2.3 (lines 151–186): `Papers.arxiv_0908_1046.leftActAB`,
  `Papers.arxiv_0908_1046.rightActAB`, `Papers.arxiv_0908_1046.leftActBA`,
  `Papers.arxiv_0908_1046.rightActBA`, `Papers.arxiv_0908_1046.muLeftAB`,
  `Papers.arxiv_0908_1046.muRightAB`, `Papers.arxiv_0908_1046.muLeftBA`,
  `Papers.arxiv_0908_1046.muRightBA`, `Papers.arxiv_0908_1046.IsStarPairing.leftModuleAB`,
  `Papers.arxiv_0908_1046.IsStarPairing.rightModuleAB`,
  `Papers.arxiv_0908_1046.IsStarPairing.leftModuleBA`,
  `Papers.arxiv_0908_1046.IsStarPairing.rightModuleBA` (line 157 prints codomain $B$ instead of
  $A$ for $\mu_{B,A}^r : A \otimes B \to A$).
- Lemma 2.4 & Prop. 2.5 (lines 188–210): `Papers.arxiv_0908_1046.IsStarPairing.pair_leftActBA`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_rightActBA`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_leftActAB`,
  `Papers.arxiv_0908_1046.IsStarPairing.pair_rightActAB`,
  `Papers.arxiv_0908_1046.rightActBA_leftActBA`, `Papers.arxiv_0908_1046.rightActAB_leftActAB`,
  `Papers.arxiv_0908_1046.IsNondegenerateStarPairing.rightActBA_leftActBA`,
  `Papers.arxiv_0908_1046.IsNondegenerateStarPairing.rightActAB_leftActAB`,
  `Papers.arxiv_0908_1046.IsStarPairing.smulCommClass_BA`,
  `Papers.arxiv_0908_1046.IsStarPairing.smulCommClass_AB`.
- Remark 2.6 (1) (lines 216–222): `Papers.arxiv_0908_1046.IsStarPairing.pair_star_right`,
  `Papers.arxiv_0908_1046.IsStarPairing.flip`, `Papers.arxiv_0908_1046.inverseAntipode_star`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_0908_1046
open scoped TensorProduct Coalgebra
private lemma tensorPairing_flip {A B C D : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] [AddCommMonoid C] [Module ℂ C] [AddCommMonoid D] [Module ℂ D]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (Q : C →ₗ[ℂ] D →ₗ[ℂ] ℂ) (t : A ⊗[ℂ] C) (u : B ⊗[ℂ] D) :
    Bialgebra.tensorPairing P.flip Q.flip u t = Bialgebra.tensorPairing P Q t u :=
  TensorProduct.inductionOn t
    (fun a c ↦ TensorProduct.inductionOn u (fun b d ↦ by simp [Bialgebra.tensorPairing_tmul])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂]))
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
/-- In any complex Hopf $*$-algebra `B`, $S^{-1}(b^*) = S(b)^*$. -/
theorem inverseAntipode_star {B : Type*} [Ring B] [StarRing B] [HopfAlgebra ℂ B]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] (b : B) :
    TauCeti.HopfAlgebra.inverseAntipode
        (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)) (star b) =
      star (HopfAlgebra.antipode ℂ b) := by
  apply (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)).injective
  rw [TauCeti.HopfAlgebra.antipode_inverseAntipode]
  have h := congrArg star (TauCeti.HopfAlgebra.star_antipode_star_antipode (R := ℂ) b)
  rw [star_star] at h; exact h.symm
/-! ### 1. Pairing of Complex Hopf $*$-Algebras -/
section IsStarPairing
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B]
/-- Complex bilinear pairing $P : A \to_{\mathbb{C}} B \to_{\mathbb{C}} \mathbb{C}$ of complex Hopf
$*$-algebras satisfying comultiplication-multiplication duality, star-antipode adjointness,
unit-counit duality, and antipode symmetry. -/
class IsStarPairing (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : Prop where
  /-- Left comultiplication duality: `(P ⊗ P)(Δ_A a, b₁ ⊗ b₂) = P a (b₁ * b₂)`. -/
  pair_comul_left (a : A) (b₁ b₂ : B) :
    Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂)
  /-- Right comultiplication duality: `(P ⊗ P)(a₁ ⊗ a₂, Δ_B b) = P (a₁ * a₂) b`. -/
  pair_comul_right (a₁ a₂ : A) (b : B) :
    Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b
  /-- Star-antipode adjointness on the left: $P(a^*, b) = \overline{P(a, S_B(b)^*)}$. -/
  pair_star_left (a : A) (b : B) : P (star a) b = star (P a (star (HopfAlgebra.antipode ℂ b)))
  /-- Right unit-counit duality: $P(a, 1_B) = \varepsilon_A(a)$. -/
  pair_one_right (a : A) : P a 1 = Coalgebra.counit a
  /-- Left unit-counit duality: $P(1_A, b) = \varepsilon_B(b)$. -/
  pair_one_left (b : B) : P 1 b = Coalgebra.counit b
  /-- Antipode symmetry: $P(S_A(a), b) = P(a, S_B(b))$. -/
  pair_antipode (a : A) (b : B) :
    P (HopfAlgebra.antipode ℂ a) b = P a (HopfAlgebra.antipode ℂ b)
/-- Characterization of `IsStarPairing` by its six defining equations. -/
@[grind =] theorem isStarPairing_iff (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    IsStarPairing P ↔
      (∀ (a : A) (b₁ b₂ : B),
        Bialgebra.tensorPairing P P (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = P a (b₁ * b₂)) ∧
      (∀ (a₁ a₂ : A) (b : B),
        Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = P (a₁ * a₂) b) ∧
      (∀ (a : A) (b : B), P (star a) b = star (P a (star (HopfAlgebra.antipode ℂ b)))) ∧
      (∀ a : A, P a 1 = Coalgebra.counit a) ∧ (∀ b : B, P 1 b = Coalgebra.counit b) ∧
      (∀ (a : A) (b : B), P (HopfAlgebra.antipode ℂ a) b = P a (HopfAlgebra.antipode ℂ b)) :=
  ⟨fun h ↦ ⟨h.pair_comul_left, h.pair_comul_right, h.pair_star_left,
      h.pair_one_right, h.pair_one_left, h.pair_antipode⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩
/-- Sweedler sum expansion for `P a (b₁ * b₂)` along any coproduct representation `r` of `a`. -/
theorem IsStarPairing.pair_mul_right_eq_sum {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    {a : A} {ι : Type*} (r : Coalgebra.Repr ℂ a ι) (b₁ b₂ : B) :
    P a (b₁ * b₂) = ∑ i ∈ r.index, P (r.left i) b₁ * P (r.right i) b₂ := by
  rw [← hP.pair_comul_left, ← r.eq, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Bialgebra.tensorPairing_tmul P P _ _ b₁ b₂
/-- Sweedler sum expansion for `P (a₁ * a₂) b` along any coproduct representation `r` of `b`. -/
theorem IsStarPairing.pair_mul_left_eq_sum {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a₁ a₂ : A) {b : B} {ι : Type*} (r : Coalgebra.Repr ℂ b ι) :
    P (a₁ * a₂) b = ∑ i ∈ r.index, P a₁ (r.left i) * P a₂ (r.right i) := by
  rw [← hP.pair_comul_right, ← r.eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Bialgebra.tensorPairing_tmul P P a₁ a₂ _ _
/-- Compatibility of a pairing with inverse antipodes for bijectivity witnesses on `A` and `B`. -/
theorem IsStarPairing.pair_inverseAntipode {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    {hSA : Function.Bijective (HopfAlgebra.antipode ℂ : A →ₗ[ℂ] A)}
    {hSB : Function.Bijective (HopfAlgebra.antipode ℂ : B →ₗ[ℂ] B)} (a : A) (b : B) :
    P (TauCeti.HopfAlgebra.inverseAntipode hSA a) b =
      P a (TauCeti.HopfAlgebra.inverseAntipode hSB b) := by
  conv_lhs => rw [← TauCeti.HopfAlgebra.antipode_inverseAntipode hSB b]
  rw [← hP.pair_antipode, TauCeti.HopfAlgebra.antipode_inverseAntipode]
/-- Symmetric star-antipode adjointness on the right: $P(a, b^*) = \overline{P(S_A(a)^*, b)}$. -/
theorem IsStarPairing.pair_star_right [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) (b : B) :
    P a (star b) = star (P (star (HopfAlgebra.antipode ℂ a)) b) := by
  have hS := congrArg star (TauCeti.HopfAlgebra.star_antipode_star_antipode (R := ℂ) b)
  rw [star_star] at hS; rw [← hS, ← hP.pair_antipode, hP.pair_star_left, star_star]
/-- Pairing $a^*$ with $S_B(b)^*$ yields $\overline{P(a, b)}$. -/
theorem IsStarPairing.pair_star_antipode_right [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) (b : B) :
    P (star a) (star (HopfAlgebra.antipode ℂ b)) = star (P a b) := by
  rw [hP.pair_star_left, TauCeti.HopfAlgebra.star_antipode_star_antipode]
/-- Pairing $S_A(a)^*$ with $b^*$ yields $\overline{P(a, b)}$. -/
theorem IsStarPairing.pair_star_antipode_left [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) (a : A) (b : B) :
    P (star (HopfAlgebra.antipode ℂ a)) (star b) = star (P a b) := by
  rw [hP.pair_star_right, TauCeti.HopfAlgebra.star_antipode_star_antipode]
/-- Complex conjugation of a pairing value: $\overline{P(a, b)} = P(a^*, S_B(b)^*)$. -/
theorem IsStarPairing.star_pair [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) (b : B) :
    star (P a b) = P (star a) (star (HopfAlgebra.antipode ℂ b)) :=
  (hP.pair_star_antipode_right a b).symm
/-- Conjugation against the inverse antipode: $\overline{P(a, S_B^{-1} b)} = P(a^*, b^*)$. -/
theorem IsStarPairing.star_pair_inverseAntipode [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) (b : B) :
    star (P a (TauCeti.HopfAlgebra.inverseAntipode
      (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)) b)) = P (star a) (star b) := by
  rw [hP.star_pair, TauCeti.HopfAlgebra.antipode_inverseAntipode]
/-- Symmetry of Hopf $*$-algebra pairings: `P.flip` is a pairing of `B` and `A`. -/
theorem IsStarPairing.flip [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) : IsStarPairing P.flip where
  pair_comul_left b a₁ a₂ := by rw [tensorPairing_flip, hP.pair_comul_right]; rfl
  pair_comul_right b₁ b₂ a := by rw [tensorPairing_flip, hP.pair_comul_left]; rfl
  pair_star_left b a := hP.pair_star_right a b
  pair_one_right := hP.pair_one_left; pair_one_left := hP.pair_one_right
  pair_antipode b a := (hP.pair_antipode a b).symm
/-- A bilinear pairing `P` is a Hopf $*$-algebra pairing iff `P.flip` is. -/
@[simp, grind =] theorem isStarPairing_flip_iff [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    IsStarPairing P.flip ↔ IsStarPairing P := ⟨fun h ↦ by simpa using h.flip, fun h ↦ h.flip⟩
/-- Evaluating `TensorProduct.lift P` on `a ⊗ₜ[ℂ] 1` gives the counit of `a`. -/
theorem IsStarPairing.lift_tmul_one {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) :
    TensorProduct.lift P (a ⊗ₜ[ℂ] (1 : B)) = Coalgebra.counit a := hP.pair_one_right a
/-- Evaluating `TensorProduct.lift P` on `1 ⊗ₜ[ℂ] b` gives the counit of `b`. -/
theorem IsStarPairing.lift_one_tmul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (b : B) :
    TensorProduct.lift P ((1 : A) ⊗ₜ[ℂ] b) = Coalgebra.counit b := hP.pair_one_left b
/-- Uncurried antipode symmetry: `TensorProduct.lift P` intertwines `S_A ⊗ id` and `id ⊗ S_B`. -/
theorem IsStarPairing.lift_comp_antipode {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) :
    (TensorProduct.lift P).comp (TensorProduct.map (HopfAlgebra.antipode ℂ) LinearMap.id) =
      (TensorProduct.lift P).comp (TensorProduct.map LinearMap.id (HopfAlgebra.antipode ℂ)) :=
  TensorProduct.ext' fun a b ↦ by simp [hP.pair_antipode]
/-- Characterization of `IsStarPairing` for a curried tensor functional `φ : A ⊗[ℂ] B →ₗ[ℂ] ℂ`. -/
theorem isStarPairing_curry_iff (φ : A ⊗[ℂ] B →ₗ[ℂ] ℂ) :
    IsStarPairing (TensorProduct.curry φ) ↔
      (∀ (a : A) (b₁ b₂ : B), Bialgebra.tensorPairing (TensorProduct.curry φ)
        (TensorProduct.curry φ) (Coalgebra.comul a) (b₁ ⊗ₜ[ℂ] b₂) = φ (a ⊗ₜ[ℂ] (b₁ * b₂))) ∧
      (∀ (a₁ a₂ : A) (b : B), Bialgebra.tensorPairing (TensorProduct.curry φ)
        (TensorProduct.curry φ) (a₁ ⊗ₜ[ℂ] a₂) (Coalgebra.comul b) = φ ((a₁ * a₂) ⊗ₜ[ℂ] b)) ∧
      (∀ (a : A) (b : B),
        φ (star a ⊗ₜ[ℂ] b) = star (φ (a ⊗ₜ[ℂ] star (HopfAlgebra.antipode ℂ b)))) ∧
      (∀ a : A, φ (a ⊗ₜ[ℂ] 1) = Coalgebra.counit a) ∧
      (∀ b : B, φ (1 ⊗ₜ[ℂ] b) = Coalgebra.counit b) ∧
      (∀ (a : A) (b : B),
        φ (HopfAlgebra.antipode ℂ a ⊗ₜ[ℂ] b) = φ (a ⊗ₜ[ℂ] HopfAlgebra.antipode ℂ b)) :=
  isStarPairing_iff (TensorProduct.curry φ)
/-- Passing to `Coalgebra.Coop B` turns every `IsStarPairing` into a `Bialgebra.IsSkewPairing`. -/
theorem IsStarPairing.toIsSkewPairing_coop {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) :
    Bialgebra.IsSkewPairing
      (P.compl₂ (Coalgebra.Coop.coopLinearEquiv ℂ (C := B)).symm.toLinearMap) where
  pair_mul_right a b₁ b₂ := by
    let Q := P.compl₂ (Coalgebra.Coop.coopLinearEquiv ℂ (C := B)).symm.toLinearMap
    have htp (t : A ⊗[ℂ] A) : Bialgebra.tensorPairing Q Q t (b₁ ⊗ₜ[ℂ] b₂) =
        Bialgebra.tensorPairing P P t (b₁.uncop ⊗ₜ[ℂ] b₂.uncop) :=
      TensorProduct.inductionOn t (fun _ _ ↦ by simp [Q, Bialgebra.tensorPairing_tmul])
        (fun _ _ h₁ h₂ ↦ by simp [map_add, LinearMap.add_apply, h₁, h₂])
    rw [htp (Coalgebra.comul a), hP.pair_comul_left]; rfl
  pair_mul_left a₁ a₂ b := by
    let Q := P.compl₂ (Coalgebra.Coop.coopLinearEquiv ℂ (C := B)).symm.toLinearMap
    have htp (t : B ⊗[ℂ] B) : Bialgebra.tensorPairing Q Q (a₁ ⊗ₜ[ℂ] a₂)
        (TensorProduct.comm ℂ (Coalgebra.Coop B) (Coalgebra.Coop B)
          (TensorProduct.map (Coalgebra.Coop.coopLinearEquiv ℂ).toLinearMap
            (Coalgebra.Coop.coopLinearEquiv ℂ).toLinearMap (TensorProduct.comm ℂ B B t))) =
        Bialgebra.tensorPairing P P (a₁ ⊗ₜ[ℂ] a₂) t :=
      TensorProduct.inductionOn t (fun _ _ ↦ by simp [Q, Bialgebra.tensorPairing_tmul])
        (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
    cases b with | cop b =>
      rw [Coalgebra.comulOp_apply, Coalgebra.Coop.comul_cop, htp (Coalgebra.comul b),
        hP.pair_comul_right]; rfl
  pair_one_left b := by simpa [Coalgebra.Coop.counit_def] using hP.pair_one_left b.uncop
  pair_one_right a := by simpa using hP.pair_one_right a
end IsStarPairing
/-! ### 2. Non-Degenerate Pairings -/
section IsNondegenerateStarPairing
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B]
/-- A pairing $P$ of complex Hopf $*$-algebras is non-degenerate if `P.Nondegenerate` holds. -/
class IsNondegenerateStarPairing (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : Prop extends IsStarPairing P where
  /-- Underlying bilinear non-degeneracy (`P.Nondegenerate`). -/
  nondegenerate : P.Nondegenerate
/-- Characterization of `IsNondegenerateStarPairing`. -/
@[simp, grind =] theorem isNondegenerateStarPairing_iff (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    IsNondegenerateStarPairing P ↔ IsStarPairing P ∧ P.Nondegenerate :=
  ⟨fun h ↦ ⟨h.toIsStarPairing, h.nondegenerate⟩,
   fun ⟨h1, h2⟩ ↦ { toIsStarPairing := h1, nondegenerate := h2 }⟩
/-- Underlying `IsStarPairing` proof of a non-degenerate pairing. -/
theorem IsNondegenerateStarPairing.isStarPairing {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) : IsStarPairing P := hP.toIsStarPairing
/-- Left-separation of a non-degenerate pairing. -/
theorem IsNondegenerateStarPairing.separatingLeft {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) : P.SeparatingLeft := hP.nondegenerate.1
/-- Right-separation of a non-degenerate pairing. -/
theorem IsNondegenerateStarPairing.separatingRight {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) : P.SeparatingRight := hP.nondegenerate.2
/-- If `a : A` pairs to zero with every `b : B` under a non-degenerate pairing, then `a = 0`. -/
theorem IsNondegenerateStarPairing.eq_zero_of_forall_right {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) {a : A} (ha : ∀ b : B, P a b = 0) : a = 0 :=
  hP.nondegenerate.1 a ha
/-- If `b : B` pairs to zero with every `a : A` under a non-degenerate pairing, then `b = 0`. -/
theorem IsNondegenerateStarPairing.eq_zero_of_forall_left {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) {b : B} (hb : ∀ a : A, P a b = 0) : b = 0 :=
  hP.nondegenerate.2 b hb
/-- Two elements of `A` that pair identically with every `b : B` are equal. -/
theorem IsNondegenerateStarPairing.eq_of_forall_right {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) {a₁ a₂ : A} (h : ∀ b : B, P a₁ b = P a₂ b) : a₁ = a₂ :=
  sub_eq_zero.mp <| hP.eq_zero_of_forall_right fun b ↦ by simp [h b]
/-- Two elements of `B` that pair identically with every `a : A` are equal. -/
theorem IsNondegenerateStarPairing.eq_of_forall_left {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) {b₁ b₂ : B} (h : ∀ a : A, P a b₁ = P a b₂) : b₁ = b₂ :=
  sub_eq_zero.mp <| hP.eq_zero_of_forall_left fun a ↦ by simp [h a]
/-- Symmetry of non-degenerate Hopf $*$-algebra pairings. -/
theorem IsNondegenerateStarPairing.flip [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsNondegenerateStarPairing P) :
    IsNondegenerateStarPairing P.flip :=
  { toIsStarPairing := hP.toIsStarPairing.flip
    nondegenerate := LinearMap.flip_nondegenerate.mpr hP.nondegenerate }
/-- A bilinear pairing `P` is a non-degenerate Hopf $*$-algebra pairing iff `P.flip` is. -/
@[grind =] theorem isNondegenerateStarPairing_flip_iff [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    IsNondegenerateStarPairing P.flip ↔ IsNondegenerateStarPairing P :=
  ⟨fun h ↦ by simpa using h.flip, fun h ↦ h.flip⟩
end IsNondegenerateStarPairing
/-! ### 3. Mutual Left and Right Actions -/
section MutualActions
section ActionAB
variable {A B : Type*} [AddCommMonoid A] [Module ℂ A]
  [AddCommMonoid B] [Module ℂ B] [CoalgebraStruct ℂ B]
/-- Left action of `A` on `B`: $a \triangleright b = \sum_{(b)} P(a, b_{(2)}) b_{(1)}$. -/
noncomputable def leftActAB (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : A →ₗ[ℂ] B →ₗ[ℂ] B where
  toFun a := (TensorProduct.rid ℂ B).toLinearMap ∘ₗ (P a).lTensor B ∘ₗ Coalgebra.comul
  map_add' a₁ a₂ := by ext b; simp [LinearMap.lTensor_add]
  map_smul' c a := by ext b; simp [LinearMap.lTensor_smul]
/-- Definitional unfolding of `leftActAB`. -/
theorem leftActAB_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) :
    leftActAB P a = (TensorProduct.rid ℂ B).toLinearMap ∘ₗ (P a).lTensor B ∘ₗ Coalgebra.comul := by
  rfl
/-- Pointwise formula for `leftActAB`. -/
theorem leftActAB_apply (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    leftActAB P a b = TensorProduct.rid ℂ B ((P a).lTensor B (Coalgebra.comul b)) := by rfl
/-- Sweedler sum expansion of `leftActAB P a b` along any coproduct representation `r` of `b`. -/
theorem leftActAB_apply_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) {b : B} {ι : Type*}
    (r : Coalgebra.Repr ℂ b ι) : leftActAB P a b = ∑ i ∈ r.index, P a (r.right i) • r.left i := by
  rw [leftActAB_apply, ← r.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
/-- Right action of `A` on `B`: $b \triangleleft a = \sum_{(b)} P(a, b_{(1)}) b_{(2)}$. -/
noncomputable def rightActAB (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : B →ₗ[ℂ] A →ₗ[ℂ] B :=
  LinearMap.mk₂ ℂ (fun b a ↦ TensorProduct.lid ℂ B ((P a).rTensor B (Coalgebra.comul b)))
    (fun b₁ b₂ a ↦ by simp only [map_add]) (fun c b a ↦ by simp only [map_smul])
    (fun b a₁ a₂ ↦ by simp only [map_add, LinearMap.rTensor_add, LinearMap.add_apply])
    (fun c b a ↦ by simp only [map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply])
/-- Definitional unfolding of `rightActAB`. -/
theorem rightActAB_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b : B) (a : A) :
    rightActAB P b a = TensorProduct.lid ℂ B ((P a).rTensor B (Coalgebra.comul b)) := by rfl
/-- Pointwise formula for `rightActAB`. -/
theorem rightActAB_apply (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b : B) (a : A) :
    rightActAB P b a = TensorProduct.lid ℂ B ((P a).rTensor B (Coalgebra.comul b)) := by rfl
/-- Sweedler sum expansion of `rightActAB P b a` along any coproduct representation `r` of `b`. -/
theorem rightActAB_apply_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) {b : B} {ι : Type*}
    (r : Coalgebra.Repr ℂ b ι) (a : A) :
    rightActAB P b a = ∑ i ∈ r.index, P a (r.left i) • r.right i := by
  rw [rightActAB_apply, ← r.eq, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
/-- Tensor-uncurried left action $\mu_{A,B}^l : A \otimes_{\mathbb{C}} B \to_{\mathbb{C}} B$. -/
noncomputable def muLeftAB (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] B :=
  TensorProduct.lift (leftActAB P)
/-- Definitional unfolding of `muLeftAB`. -/
theorem muLeftAB_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : muLeftAB P = TensorProduct.lift (leftActAB P) := by
  rfl
/-- Evaluation of `muLeftAB` on pure tensors. -/
@[simp, grind =] theorem muLeftAB_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    muLeftAB P (a ⊗ₜ[ℂ] b) = leftActAB P a b := by rfl
/-- Tensor-uncurried right action $\mu_{A,B}^r : B \otimes_{\mathbb{C}} A \to_{\mathbb{C}} B$. -/
noncomputable def muRightAB (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : B ⊗[ℂ] A →ₗ[ℂ] B :=
  TensorProduct.lift (rightActAB P)
/-- Definitional unfolding of `muRightAB`. -/
theorem muRightAB_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    muRightAB P = TensorProduct.lift (rightActAB P) := by rfl
/-- Evaluation of `muRightAB` on pure tensors. -/
@[simp, grind =] theorem muRightAB_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b : B) (a : A) :
    muRightAB P (b ⊗ₜ[ℂ] a) = rightActAB P b a := by rfl
end ActionAB
section ActionBA
variable {A B : Type*} [AddCommMonoid A] [Module ℂ A] [CoalgebraStruct ℂ A]
  [AddCommMonoid B] [Module ℂ B]
/-- Left action of `B` on `A`: $b \triangleright a = \sum_{(a)} P(a_{(2)}, b) a_{(1)}$. -/
noncomputable def leftActBA (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : B →ₗ[ℂ] A →ₗ[ℂ] A := leftActAB P.flip
/-- Definitional unfolding of `leftActBA`. -/
theorem leftActBA_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : leftActBA P = leftActAB P.flip := by rfl
/-- Flip compatibility for `leftActAB` and `leftActBA`. -/
@[simp, grind =] theorem leftActAB_flip (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    leftActAB P.flip = leftActBA P := by rfl
/-- Pointwise formula for `leftActBA`. -/
theorem leftActBA_apply (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b : B) (a : A) :
    leftActBA P b a = TensorProduct.rid ℂ A ((P.flip b).lTensor A (Coalgebra.comul a)) := by rfl
/-- Sweedler sum expansion of `leftActBA P b a` along any coproduct representation `r` of `a`. -/
theorem leftActBA_apply_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b : B) {a : A} {ι : Type*}
    (r : Coalgebra.Repr ℂ a ι) : leftActBA P b a = ∑ i ∈ r.index, P (r.right i) b • r.left i := by
  exact leftActAB_apply_sum P.flip b r
/-- Right action of `B` on `A`: $a \triangleleft b = \sum_{(a)} P(a_{(1)}, b) a_{(2)}$. -/
noncomputable def rightActBA (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : A →ₗ[ℂ] B →ₗ[ℂ] A := rightActAB P.flip
/-- Definitional unfolding of `rightActBA`. -/
theorem rightActBA_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : rightActBA P = rightActAB P.flip := by rfl
/-- Flip compatibility for `rightActAB` and `rightActBA`. -/
@[simp, grind =] theorem rightActAB_flip (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    rightActAB P.flip = rightActBA P := by rfl
/-- Pointwise formula for `rightActBA`. -/
theorem rightActBA_apply (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    rightActBA P a b = TensorProduct.lid ℂ A ((P.flip b).rTensor A (Coalgebra.comul a)) := by rfl
/-- Sweedler sum expansion of `rightActBA P a b` along any coproduct representation `r` of `a`. -/
theorem rightActBA_apply_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) {a : A} {ι : Type*}
    (r : Coalgebra.Repr ℂ a ι) (b : B) :
    rightActBA P a b = ∑ i ∈ r.index, P (r.left i) b • r.right i := by
  exact rightActAB_apply_sum P.flip r b
/-- Tensor-uncurried left action $\mu_{B,A}^l : B \otimes_{\mathbb{C}} A \to_{\mathbb{C}} A$. -/
noncomputable def muLeftBA (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : B ⊗[ℂ] A →ₗ[ℂ] A :=
  TensorProduct.lift (leftActBA P)
/-- Definitional unfolding of `muLeftBA`. -/
theorem muLeftBA_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : muLeftBA P = TensorProduct.lift (leftActBA P) := by
  rfl
/-- Evaluation of `muLeftBA` on pure tensors. -/
@[simp, grind =] theorem muLeftBA_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b : B) (a : A) :
    muLeftBA P (b ⊗ₜ[ℂ] a) = leftActBA P b a := by rfl
/-- Tensor-uncurried right action $\mu_{B,A}^r : A \otimes_{\mathbb{C}} B \to_{\mathbb{C}} A$. -/
noncomputable def muRightBA (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] A :=
  TensorProduct.lift (rightActBA P)
/-- Definitional unfolding of `muRightBA`. -/
theorem muRightBA_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    muRightBA P = TensorProduct.lift (rightActBA P) := by rfl
/-- Evaluation of `muRightBA` on pure tensors. -/
@[simp, grind =] theorem muRightBA_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a : A) (b : B) :
    muRightBA P (a ⊗ₜ[ℂ] b) = rightActBA P a b := by rfl
end ActionBA
section ActionFlipBA
variable {A B : Type*} [AddCommMonoid A] [Module ℂ A]
  [AddCommMonoid B] [Module ℂ B] [CoalgebraStruct ℂ B]
/-- Flip compatibility for `leftActBA` back to `leftActAB`. -/
@[simp, grind =] theorem leftActBA_flip (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    leftActBA P.flip = leftActAB P := by rfl
/-- Flip compatibility for `rightActBA` back to `rightActAB`. -/
@[simp, grind =] theorem rightActBA_flip (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) :
    rightActBA P.flip = rightActAB P := by rfl
end ActionFlipBA
end MutualActions
/-! ### 4. Module Action Laws -/
section ModuleLaws
private noncomputable def triSmulLeft {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (f g : C →ₗ[ℂ] ℂ) : C ⊗[ℂ] (C ⊗[ℂ] C) →ₗ[ℂ] C :=
  (TensorProduct.rid ℂ C).toLinearMap ∘ₗ (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g).lTensor C
@[simp] private lemma triSmulLeft_tmul {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (f g : C →ₗ[ℂ] ℂ) (x y z : C) :
    triSmulLeft f g (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = (f y * g z) • x := by simp [triSmulLeft]
private noncomputable def triSmulRight {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (f g : C →ₗ[ℂ] ℂ) : C ⊗[ℂ] (C ⊗[ℂ] C) →ₗ[ℂ] C :=
  (TensorProduct.lid ℂ C).toLinearMap ∘ₗ (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g).rTensor C ∘ₗ
    (TensorProduct.assoc ℂ C C C).symm.toLinearMap
@[simp] private lemma triSmulRight_tmul {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (f g : C →ₗ[ℂ] ℂ) (x y z : C) :
    triSmulRight f g (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = (f x * g y) • z := by simp [triSmulRight]
private lemma leftActAB_eq_comp_of_sum {X C : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid C] [Module ℂ C] [Coalgebra ℂ C] (Q : X →ₗ[ℂ] C →ₗ[ℂ] ℂ) {x₁₂ x₁ x₂ : X}
    (hQ : ∀ d : C, Q x₁₂ d = ∑ j ∈ (ℛ ℂ d).index, Q x₁ ((ℛ ℂ d).left j) * Q x₂ ((ℛ ℂ d).right j))
    (c : C) : leftActAB Q x₁₂ c = leftActAB Q x₁ (leftActAB Q x₂ c) := by
  let r := ℛ ℂ c; let r₁ := fun i ↦ ℛ ℂ (r.left i); let r₂ := fun i ↦ ℛ ℂ (r.right i)
  have hco := congrArg (triSmulLeft (Q x₁) (Q x₂)) (Coalgebra.sum_tmul_tmul_eq r r₁ r₂)
  simp only [map_sum, triSmulLeft_tmul] at hco
  have h₁ : leftActAB Q x₁₂ c = ∑ i ∈ r.index, ∑ j ∈ (r₂ i).index,
      (Q x₁ ((r₂ i).left j) * Q x₂ ((r₂ i).right j)) • r.left i := by
    rw [leftActAB_apply_sum Q x₁₂ r]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ (r.right i), Finset.sum_smul]
  have h₂ : leftActAB Q x₁ (leftActAB Q x₂ c) = ∑ i ∈ r.index, ∑ j ∈ (r₁ i).index,
      (Q x₁ ((r₁ i).right j) * Q x₂ (r.right i)) • (r₁ i).left j := by
    rw [leftActAB_apply_sum Q x₂ r, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, leftActAB_apply_sum Q x₁ (r₁ i), Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
  exact h₁.trans (hco.symm.trans h₂.symm)
private lemma rightActAB_eq_comp_of_sum {X C : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid C] [Module ℂ C] [Coalgebra ℂ C] (Q : X →ₗ[ℂ] C →ₗ[ℂ] ℂ) {x₁₂ x₁ x₂ : X}
    (hQ : ∀ d : C, Q x₁₂ d = ∑ j ∈ (ℛ ℂ d).index, Q x₁ ((ℛ ℂ d).left j) * Q x₂ ((ℛ ℂ d).right j))
    (c : C) : rightActAB Q c x₁₂ = rightActAB Q (rightActAB Q c x₁) x₂ := by
  let r := ℛ ℂ c; let r₁ := fun i ↦ ℛ ℂ (r.left i); let r₂ := fun i ↦ ℛ ℂ (r.right i)
  have hco := congrArg (triSmulRight (Q x₁) (Q x₂)) (Coalgebra.sum_tmul_tmul_eq r r₁ r₂)
  simp only [map_sum, triSmulRight_tmul] at hco
  have h₁ : rightActAB Q c x₁₂ = ∑ i ∈ r.index, ∑ j ∈ (r₁ i).index,
      (Q x₁ ((r₁ i).left j) * Q x₂ ((r₁ i).right j)) • r.right i := by
    rw [rightActAB_apply_sum Q r x₁₂]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hQ (r.left i), Finset.sum_smul]
  have h₂ : rightActAB Q (rightActAB Q c x₁) x₂ = ∑ i ∈ r.index, ∑ j ∈ (r₂ i).index,
      (Q x₁ (r.left i) * Q x₂ ((r₂ i).left j)) • (r₂ i).right j := by
    rw [rightActAB_apply_sum Q r x₁, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul₂, rightActAB_apply_sum Q (r₂ i) x₂, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
  exact h₁.trans (hco.trans h₂.symm)
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B]
/-- Unitality of `leftActAB`: $1_A \triangleright b = b$. -/
theorem IsStarPairing.leftActAB_one {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (b : B) :
    leftActAB P 1 b = b := by
  rw [leftActAB_apply, LinearMap.ext hP.pair_one_left, Coalgebra.lTensor_counit_comul,
    TensorProduct.rid_tmul, one_smul]
/-- Associativity of `leftActAB`: `(a * a') ▹ b = a ▹ (a' ▹ b)`. -/
theorem IsStarPairing.leftActAB_mul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a a' : A) (b : B) : leftActAB P (a * a') b = leftActAB P a (leftActAB P a' b) := by
  exact leftActAB_eq_comp_of_sum P (fun d ↦ hP.pair_mul_left_eq_sum a a' (ℛ ℂ d)) b
/-- Unitality of `rightActAB`: $b \triangleleft 1_A = b$. -/
theorem IsStarPairing.rightActAB_one {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (b : B) :
    rightActAB P b 1 = b := by
  rw [rightActAB_apply, LinearMap.ext hP.pair_one_left, Coalgebra.rTensor_counit_comul,
    TensorProduct.lid_tmul, one_smul]
/-- Associativity of `rightActAB`: `b ◃ (a * a') = (b ◃ a) ◃ a'`. -/
theorem IsStarPairing.rightActAB_mul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (b : B) (a a' : A) : rightActAB P b (a * a') = rightActAB P (rightActAB P b a) a' := by
  exact rightActAB_eq_comp_of_sum P (fun d ↦ hP.pair_mul_left_eq_sum a a' (ℛ ℂ d)) b
/-- Unitality of `leftActBA`: $1_B \triangleright a = a$. -/
theorem IsStarPairing.leftActBA_one {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) :
    leftActBA P 1 a = a := by
  rw [leftActBA_apply, (LinearMap.ext hP.pair_one_right : P.flip 1 = Coalgebra.counit),
    Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
/-- Associativity of `leftActBA`: `(b * b') ▹ a = b ▹ (b' ▹ a)`. -/
theorem IsStarPairing.leftActBA_mul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (b b' : B) (a : A) : leftActBA P (b * b') a = leftActBA P b (leftActBA P b' a) := by
  exact leftActAB_eq_comp_of_sum P.flip (fun d ↦ hP.pair_mul_right_eq_sum (ℛ ℂ d) b b') a
/-- Unitality of `rightActBA`: $a \triangleleft 1_B = a$. -/
theorem IsStarPairing.rightActBA_one {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) :
    rightActBA P a 1 = a := by
  rw [rightActBA_apply, (LinearMap.ext hP.pair_one_right : P.flip 1 = Coalgebra.counit),
    Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
/-- Associativity of `rightActBA`: `a ◃ (b * b') = (a ◃ b) ◃ b'`. -/
theorem IsStarPairing.rightActBA_mul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a : A) (b b' : B) : rightActBA P a (b * b') = rightActBA P (rightActBA P a b) b' := by
  exact rightActAB_eq_comp_of_sum P.flip (fun d ↦ hP.pair_mul_right_eq_sum (ℛ ℂ d) b b') a
/-- Bundled left `A`-module structure on `B` induced by `leftActAB`. -/
@[instance_reducible] noncomputable def IsStarPairing.leftModuleAB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) : Module A B where
  smul a b := leftActAB P a b; one_smul b := hP.leftActAB_one b
  mul_smul a a' b := hP.leftActAB_mul a a' b; smul_zero a := (leftActAB P a).map_zero
  smul_add a b₁ b₂ := (leftActAB P a).map_add b₁ b₂
  add_smul a₁ a₂ b := (leftActAB P).map_add₂ a₁ a₂ b; zero_smul b := (leftActAB P).map_zero₂ b
/-- Scalar multiplication in `hP.leftModuleAB` is `leftActAB P`. -/
theorem IsStarPairing.leftModuleAB_smul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a : A) (b : B) : @SMul.smul A B hP.leftModuleAB.toSMul a b = leftActAB P a b := by rfl
/-- Bundled right `A`-module (`Module Aᵐᵒᵖ B`) structure on `B` induced by `rightActAB`. -/
@[instance_reducible] noncomputable def IsStarPairing.rightModuleAB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) : Module Aᵐᵒᵖ B where
  smul a b := rightActAB P b a.unop; one_smul b := hP.rightActAB_one b
  mul_smul a a' b := hP.rightActAB_mul b a'.unop a.unop
  smul_zero a := (rightActAB P).map_zero₂ a.unop; zero_smul b := (rightActAB P b).map_zero
  smul_add a b₁ b₂ := (rightActAB P).map_add₂ b₁ b₂ a.unop
  add_smul a₁ a₂ b := (rightActAB P b).map_add a₁.unop a₂.unop
/-- Scalar multiplication in `hP.rightModuleAB` is `rightActAB P`. -/
theorem IsStarPairing.rightModuleAB_smul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : Aᵐᵒᵖ)
    (b : B) : @SMul.smul Aᵐᵒᵖ B hP.rightModuleAB.toSMul a b = rightActAB P b a.unop := by rfl
/-- Bundled left `B`-module structure on `A` induced by `leftActBA`. -/
@[instance_reducible] noncomputable def IsStarPairing.leftModuleBA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) : Module B A where
  smul b a := leftActBA P b a; one_smul a := hP.leftActBA_one a
  mul_smul b b' a := hP.leftActBA_mul b b' a; smul_zero b := (leftActBA P b).map_zero
  smul_add b a₁ a₂ := (leftActBA P b).map_add a₁ a₂
  add_smul b₁ b₂ a := (leftActBA P).map_add₂ b₁ b₂ a; zero_smul a := (leftActBA P).map_zero₂ a
/-- Scalar multiplication in `hP.leftModuleBA` is `leftActBA P`. -/
theorem IsStarPairing.leftModuleBA_smul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (b : B) (a : A) : @SMul.smul B A hP.leftModuleBA.toSMul b a = leftActBA P b a := by rfl
/-- Bundled right `B`-module (`Module Bᵐᵒᵖ A`) structure on `A` induced by `rightActBA`. -/
@[instance_reducible] noncomputable def IsStarPairing.rightModuleBA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) : Module Bᵐᵒᵖ A where
  smul b a := rightActBA P a b.unop; one_smul a := hP.rightActBA_one a
  mul_smul b b' a := hP.rightActBA_mul a b'.unop b.unop
  smul_zero b := (rightActBA P).map_zero₂ b.unop; zero_smul a := (rightActBA P a).map_zero
  smul_add b a₁ a₂ := (rightActBA P).map_add₂ a₁ a₂ b.unop
  add_smul b₁ b₂ a := (rightActBA P a).map_add b₁.unop b₂.unop
/-- Scalar multiplication in `hP.rightModuleBA` is `rightActBA P`. -/
theorem IsStarPairing.rightModuleBA_smul {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (b : Bᵐᵒᵖ)
    (a : A) : @SMul.smul Bᵐᵒᵖ A hP.rightModuleBA.toSMul b a = rightActBA P a b.unop := by rfl
end ModuleLaws
/-! ### 5. Pairing Adjointness of Mutual Actions -/
section Adjointness
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B]
/-- Left action adjointness on `A`: `P (b ▹ a) b' = P a (b' * b)`. -/
theorem IsStarPairing.pair_leftActBA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (b : B) (a : A) (b' : B) : P (leftActBA P b a) b' = P a (b' * b) := by
  rw [leftActBA_apply_sum P b (ℛ ℂ a), map_sum, LinearMap.sum_apply,
    hP.pair_mul_right_eq_sum (ℛ ℂ a) b' b]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]
/-- Right action adjointness on `A`: `P (a ◃ b) b' = P a (b * b')`. -/
theorem IsStarPairing.pair_rightActBA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a : A) (b b' : B) : P (rightActBA P a b) b' = P a (b * b') := by
  rw [rightActBA_apply_sum P (ℛ ℂ a) b, map_sum, LinearMap.sum_apply,
    hP.pair_mul_right_eq_sum (ℛ ℂ a) b b']
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
/-- Left action adjointness on `B`: `P a (a' ▹ b) = P (a * a') b`. -/
theorem IsStarPairing.pair_leftActAB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a a' : A) (b : B) : P a (leftActAB P a' b) = P (a * a') b := by
  rw [leftActAB_apply_sum P a' (ℛ ℂ b), map_sum, hP.pair_mul_left_eq_sum a a' (ℛ ℂ b)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_comm]
/-- Right action adjointness on `B`: `P a (b ◃ a') = P (a' * a) b`. -/
theorem IsStarPairing.pair_rightActAB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P)
    (a : A) (b : B) (a' : A) : P a (rightActAB P b a') = P (a' * a) b := by
  rw [rightActAB_apply_sum P (ℛ ℂ b) a', map_sum, hP.pair_mul_left_eq_sum a' a (ℛ ℂ b)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
end Adjointness
/-! ### 6. Bimodule Associativity -/
section BimoduleAssociativity
private noncomputable def triSmulMid {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (f g : C →ₗ[ℂ] ℂ) : C ⊗[ℂ] (C ⊗[ℂ] C) →ₗ[ℂ] C :=
  (TensorProduct.rid ℂ C).toLinearMap ∘ₗ g.lTensor C ∘ₗ
    (TensorProduct.lid ℂ (C ⊗[ℂ] C)).toLinearMap ∘ₗ f.rTensor (C ⊗[ℂ] C)
@[simp] private lemma triSmulMid_tmul {C : Type*} [AddCommMonoid C] [Module ℂ C]
    (f g : C →ₗ[ℂ] ℂ) (x y z : C) :
    triSmulMid f g (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] z)) = (f x * g z) • y := by simp [triSmulMid, smul_smul]
section Unconditional
variable {A B : Type*} [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B]
/-- Left-associated triple-coproduct Sweedler expansion of `(b₁ ▹ a) ◃ b₂`. -/
theorem rightActBA_leftActBA_eq_sum [Coalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    {a : A} {ι : Type*} {κ : ι → Type*} (r : Coalgebra.Repr ℂ a ι)
    (r₁ : ∀ i, Coalgebra.Repr ℂ (r.left i) (κ i)) (b₁ b₂ : B) :
    rightActBA P (leftActBA P b₁ a) b₂ = ∑ i ∈ r.index, ∑ j ∈ (r₁ i).index,
      (P ((r₁ i).left j) b₂ * P (r.right i) b₁) • (r₁ i).right j := by
  rw [leftActBA_apply_sum P b₁ r, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.map_smul₂, rightActBA_apply_sum P (r₁ i) b₂, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
/-- Right-associated triple-coproduct Sweedler expansion of `b₁ ▹ (a ◃ b₂)`. -/
theorem rightActBA_leftActBA_eq_sum' [Coalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    {a : A} {ι : Type*} {Λ : ι → Type*} (r : Coalgebra.Repr ℂ a ι)
    (r₂ : ∀ i, Coalgebra.Repr ℂ (r.right i) (Λ i)) (b₁ b₂ : B) :
    leftActBA P b₁ (rightActBA P a b₂) = ∑ i ∈ r.index, ∑ j ∈ (r₂ i).index,
      (P (r.left i) b₂ * P ((r₂ i).right j) b₁) • (r₂ i).left j := by
  rw [rightActBA_apply_sum P r b₂, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, leftActBA_apply_sum P b₁ (r₂ i), Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
/-- Unconditional bimodule associativity on `A`: `(b₁ ▹ a) ◃ b₂ = b₁ ▹ (a ◃ b₂)`. -/
theorem rightActBA_leftActBA [Coalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (b₁ : B) (a : A) (b₂ : B) :
    rightActBA P (leftActBA P b₁ a) b₂ = leftActBA P b₁ (rightActBA P a b₂) := by
  let r := ℛ ℂ a; let r₁ := fun i ↦ ℛ ℂ (r.left i); let r₂ := fun i ↦ ℛ ℂ (r.right i)
  have hco := congrArg (triSmulMid (P.flip b₂) (P.flip b₁)) (Coalgebra.sum_tmul_tmul_eq r r₁ r₂)
  simp only [map_sum, triSmulMid_tmul, LinearMap.flip_apply] at hco
  rw [rightActBA_leftActBA_eq_sum P r r₁ b₁ b₂, rightActBA_leftActBA_eq_sum' P r r₂ b₁ b₂, hco]
/-- Left-associated triple-coproduct Sweedler expansion of `(a₁ ▹ b) ◃ a₂`. -/
theorem rightActAB_leftActAB_eq_sum [Coalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    {b : B} {ι : Type*} {κ : ι → Type*} (r : Coalgebra.Repr ℂ b ι)
    (r₁ : ∀ i, Coalgebra.Repr ℂ (r.left i) (κ i)) (a₁ a₂ : A) :
    rightActAB P (leftActAB P a₁ b) a₂ = ∑ i ∈ r.index, ∑ j ∈ (r₁ i).index,
      (P a₂ ((r₁ i).left j) * P a₁ (r.right i)) • (r₁ i).right j := by
  exact rightActBA_leftActBA_eq_sum P.flip r r₁ a₁ a₂
/-- Unconditional bimodule associativity on `B`: `(a₁ ▹ b) ◃ a₂ = a₁ ▹ (b ◃ a₂)`. -/
theorem rightActAB_leftActAB [Coalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (a₁ : A) (b : B) (a₂ : A) :
    rightActAB P (leftActAB P a₁ b) a₂ = leftActAB P a₁ (rightActAB P b a₂) := by
  exact rightActBA_leftActBA P.flip a₁ b a₂
end Unconditional
section NondegenerateBimodule
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B]
/-- For a non-degenerate pairing `P`, `A` is a `B`-bimodule under `leftActBA` and `rightActBA`. -/
theorem IsNondegenerateStarPairing.rightActBA_leftActBA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) (b₁ : B) (a : A) (b₂ : B) :
    rightActBA P (leftActBA P b₁ a) b₂ = leftActBA P b₁ (rightActBA P a b₂) :=
  hP.eq_of_forall_right fun b₃ ↦ by
    rw [hP.isStarPairing.pair_rightActBA, hP.isStarPairing.pair_leftActBA,
      hP.isStarPairing.pair_leftActBA, hP.isStarPairing.pair_rightActBA, mul_assoc]
/-- For a non-degenerate pairing `P`, `B` is an `A`-bimodule under `leftActAB` and `rightActAB`. -/
theorem IsNondegenerateStarPairing.rightActAB_leftActAB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) (a₁ : A) (b : B) (a₂ : A) :
    rightActAB P (leftActAB P a₁ b) a₂ = leftActAB P a₁ (rightActAB P b a₂) :=
  hP.eq_of_forall_left fun a₃ ↦ by
    rw [hP.isStarPairing.pair_rightActAB, hP.isStarPairing.pair_leftActAB,
      hP.isStarPairing.pair_leftActAB, hP.isStarPairing.pair_rightActAB, mul_assoc]
/-- Bundled `B`-bimodule compatibility (`SMulCommClass B Bᵐᵒᵖ A`) on `A`. -/
theorem IsStarPairing.smulCommClass_BA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) :
    @SMulCommClass B Bᵐᵒᵖ A hP.leftModuleBA.toSMul hP.rightModuleBA.toSMul := by
  exact @SMulCommClass.mk B Bᵐᵒᵖ A hP.leftModuleBA.toSMul hP.rightModuleBA.toSMul fun b₁ b₂ a ↦
    (rightActBA_leftActBA P b₁ a b₂.unop).symm
/-- Bundled `A`-bimodule compatibility (`SMulCommClass A Aᵐᵒᵖ B`) on `B`. -/
theorem IsStarPairing.smulCommClass_AB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) :
    @SMulCommClass A Aᵐᵒᵖ B hP.leftModuleAB.toSMul hP.rightModuleAB.toSMul := by
  exact @SMulCommClass.mk A Aᵐᵒᵖ B hP.leftModuleAB.toSMul hP.rightModuleAB.toSMul fun a₁ a₂ b ↦
    (rightActAB_leftActAB P a₁ b a₂.unop).symm
/-- Bundled `B`-bimodule compatibility (`SMulCommClass B Bᵐᵒᵖ A`) for a non-degenerate pairing. -/
theorem IsNondegenerateStarPairing.smulCommClass_BA {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) :
    @SMulCommClass B Bᵐᵒᵖ A hP.isStarPairing.leftModuleBA.toSMul
      hP.isStarPairing.rightModuleBA.toSMul := by
  exact @SMulCommClass.mk B Bᵐᵒᵖ A hP.isStarPairing.leftModuleBA.toSMul
    hP.isStarPairing.rightModuleBA.toSMul fun b₁ b₂ a ↦ (hP.rightActBA_leftActBA b₁ a b₂.unop).symm
/-- Bundled `A`-bimodule compatibility (`SMulCommClass A Aᵐᵒᵖ B`) for a non-degenerate pairing. -/
theorem IsNondegenerateStarPairing.smulCommClass_AB {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsNondegenerateStarPairing P) :
    @SMulCommClass A Aᵐᵒᵖ B hP.isStarPairing.leftModuleAB.toSMul
      hP.isStarPairing.rightModuleAB.toSMul := by
  exact @SMulCommClass.mk A Aᵐᵒᵖ B hP.isStarPairing.leftModuleAB.toSMul
    hP.isStarPairing.rightModuleAB.toSMul fun a₁ a₂ b ↦ (hP.rightActAB_leftActAB a₁ b a₂.unop).symm
end NondegenerateBimodule
end BimoduleAssociativity
/-! ### 7. Concrete Ground Witness on $\mathbb{C}$ -/
/-- Concrete ground witness on `ℂ`: scalar multiplication `LinearMap.mul ℂ ℂ` is a non-degenerate
pairing of complex Hopf $*$-algebras (and finite Hopf $C^*$-algebras). -/
theorem isNondegenerateStarPairing_mul_complex :
    IsNondegenerateStarPairing (LinearMap.mul ℂ ℂ) := by
  refine { toIsStarPairing := ⟨?_, ?_, ?_, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
           nondegenerate := ⟨fun x hx ↦ by simpa using hx 1, fun y hy ↦ by simpa using hy 1⟩ }
  · intro a b₁ b₂; simp [CommSemiring.comul_apply, Bialgebra.tensorPairing_tmul, mul_left_comm]
  · intro a₁ a₂ b; simp [CommSemiring.comul_apply, Bialgebra.tensorPairing_tmul, mul_assoc]
  · intro a b; simp [mul_comm]
end Papers.arxiv_0908_1046
