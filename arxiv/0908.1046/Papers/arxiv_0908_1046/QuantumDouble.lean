module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Algebra.HopfAlgebra.TwoCocycle
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_0908_1046.Pairing

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.HopfAlgebra.Antipode

/-!
# The Quantum Double as a Complex Hopf $*$-Algebra

Formalization of the algebraic quantum double $D(A, B)$ and its complex Hopf $*$-algebra structure
from Section 3 (Definition 3.1 through Theorem 3.6) of Ming Liu, Li Ning Jiang, and Guo Sheng
Zhang, *Pairing and Quantum Double of Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`), developed at
complex Hopf $*$-algebra generality (`[IsStarPairing P]`).

## Main declarations
- `Papers.arxiv_0908_1046.invAntipode`: inverse antipode $S^{-1}$ on a complex Hopf $*$-algebra.
- `Papers.arxiv_0908_1046.QuantumDouble`, `Papers.arxiv_0908_1046.mkD`,
  `Papers.arxiv_0908_1046.QuantumDouble.toTensorLinearEquiv`,
  `Papers.arxiv_0908_1046.QuantumDouble.mkD_eq_zero_iff`: carrier $D(A, B) \cong A \otimes B$.
- `Papers.arxiv_0908_1046.quantumDoubleCocycle`,
  `Papers.arxiv_0908_1046.QuantumDouble.toCocycleDeformBialgEquiv`: Doi–Takeuchi $2$-cocycle on
  $A \otimes_{\mathbb{C}} B^{\mathrm{cop}}$ inducing algebra and bialgebra structures on $D(A, B)$.
- `Papers.arxiv_0908_1046.mkD_mul_mkD_eq_sum`, `Papers.arxiv_0908_1046.mkD_mul_mkD_eq_act`,
  `Papers.arxiv_0908_1046.QuantumDouble.mul_left_eq_zero_iff`,
  `Papers.arxiv_0908_1046.QuantumDouble.mul_right_eq_zero_iff`: Definition 3.1 & Proposition 3.2.
- `Papers.arxiv_0908_1046.star_mkD`, `Papers.arxiv_0908_1046.star_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.QuantumDouble.star_star`,
  `Papers.arxiv_0908_1046.QuantumDouble.star_mul`, `Papers.arxiv_0908_1046.QuantumDouble.inl`,
  `Papers.arxiv_0908_1046.QuantumDouble.inr`: $*_D$, Lemmas 3.3–3.4, and Proposition 3.5.
- `Papers.arxiv_0908_1046.QuantumDouble.instHopfAlgebra`, `Papers.arxiv_0908_1046.antipode_mkD`,
  `Papers.arxiv_0908_1046.antipode_mkD_eq_sum`,
  `Papers.arxiv_0908_1046.QuantumDouble.instStarCoalgebra`,
  `Papers.arxiv_0908_1046.quantumDouble_hopfStarAlgebra`: Hopf $*$-algebra structure (Thm 3.6).

## Source correspondence
`main.tex` (`arXiv:0908.1046v1`), Section 3 (lines 241–423):
- Definition 3.1 (lines 251–271): `QuantumDouble`, `mkD`, `QuantumDouble.instRing`,
  `QuantumDouble.instAlgebra`, `mkD_mul_mkD_eq_sum`, `mkD_mul_mkD_eq_act`, `mkD_one_mul_mkD`,
  `mkD_mul_one_mkD`.
- Proposition 3.2 (lines 273–283): `QuantumDouble.mul_left_eq_zero_iff`,
  `QuantumDouble.mul_right_eq_zero_iff`, `QuantumDouble.forall_mkD_mul_eq_zero_iff`,
  `QuantumDouble.forall_mul_mkD_eq_zero_iff`, `QuantumDouble.mkD_eq_zero_iff`.
- Involution $*_D$ & Lemma 3.3 (lines 286–323): `QuantumDouble.instStar`, `star_mkD`,
  `star_mkD_eq_sum`, `star_mkD_one`, `star_one_mkD`, `star_star_mkD`, `QuantumDouble.star_star`.
- Lemma 3.4 & Proposition 3.5 (lines 325–375): `star_one_mkD_mul_mkD`, `star_mkD_mul_mkD`,
  `QuantumDouble.star_mul`, `QuantumDouble.instStarRing`, `quantumDouble_nondegenerate_starAlgebra`,
  `QuantumDouble.inl`, `QuantumDouble.inr`.
- Structure maps $\Delta_D, \varepsilon_D, S_D$ & Theorem 3.6 (lines 376–422): `counit_mkD`,
  `comul_mkD_eq_sum`, `antipode_mkD`, `antipode_mkD_eq_sum`, `star_antipode_mkD`,
  `QuantumDouble.instStarCoalgebra`, `quantumDouble_hopfStarAlgebra`.

## Formalization Notes
1. Definition 3.1 (`main.tex` line 258 vs 259–260): expanding lines 259–260 gives
   $b_{(1)} \triangleright a' \triangleleft S_B^{-1} b_{(3)}$ (`mkD_mul_mkD_eq_act`).
2. Before Theorem 3.6 (`main.tex` lines 380–383): for $D(A, B) \cong A \bowtie B^{\mathrm{cop}}$,
   $\Delta_D(a, b) = \sum (a_{(1)}, b_{(2)}) \otimes (a_{(2)}, b_{(1)})$ (`comul_mkD_eq_sum`) and
   $S_D(a, b) = (1_A, S_B^{-1} b)(S_A a, 1_B)$ (`antipode_mkD`); see
   `Papers/arxiv_0908_1046/README.md` (`## Formalization Notes`).
-/

public section
namespace Papers.arxiv_0908_1046
open scoped TensorProduct Coalgebra
open Coalgebra WithConv

/-! ### 1. Inverse Antipode on a Complex Hopf $*$-Algebra -/

/-- Canonical complex-linear inverse antipode $S_B^{-1} : B \to_{\mathbb{C}} B$ of a complex Hopf
$*$-algebra `B`. -/
noncomputable def invAntipode (B : Type*) [Ring B] [StarRing B] [HopfAlgebra ℂ B]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] : B →ₗ[ℂ] B :=
  TauCeti.HopfAlgebra.inverseAntipode (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B))

section InvAntipode
variable {B : Type*} [Ring B] [StarRing B] [HopfAlgebra ℂ B]
  [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]

/-- Definitional unfolding of `invAntipode`. -/
theorem invAntipode_def : invAntipode B =
    TauCeti.HopfAlgebra.inverseAntipode
      (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)) := by rfl
/-- Right inverse law $S_B(S_B^{-1} b) = b$. -/
@[simp, grind =] theorem antipode_invAntipode (b : B) :
    HopfAlgebra.antipode ℂ (invAntipode B b) = b := TauCeti.HopfAlgebra.antipode_inverseAntipode _ b
/-- Left inverse law $S_B^{-1}(S_B b) = b$. -/
@[simp, grind =] theorem invAntipode_antipode (b : B) :
    invAntipode B (HopfAlgebra.antipode ℂ b) = b := TauCeti.HopfAlgebra.inverseAntipode_antipode _ b
/-- Normalization $S_B^{-1}(1_B) = 1_B$. -/
@[simp, grind =] theorem invAntipode_one : invAntipode B 1 = 1 :=
  TauCeti.HopfAlgebra.inverseAntipode_one _
/-- Anti-multiplicativity of `invAntipode`: $S_B^{-1}(b_1 b_2) = S_B^{-1}(b_2) S_B^{-1}(b_1)$. -/
theorem invAntipode_mul (b₁ b₂ : B) :
    invAntipode B (b₁ * b₂) = invAntipode B b₂ * invAntipode B b₁ :=
  TauCeti.HopfAlgebra.inverseAntipode_mul _ b₁ b₂
/-- Compatibility of `invAntipode` with `algebraMap ℂ B`. -/
@[simp, grind =] theorem invAntipode_algebraMap (c : ℂ) :
    invAntipode B (algebraMap ℂ B c) = algebraMap ℂ B c :=
  TauCeti.HopfAlgebra.inverseAntipode_algebraMap _ c
/-- Star relation for `invAntipode`: $S_B^{-1}(b^*) = S_B(b)^*$. -/
theorem invAntipode_star (b : B) :
    invAntipode B (star b) = star (HopfAlgebra.antipode ℂ b) := inverseAntipode_star b
/-- Adjoint form of the star relation: $(S_B^{-1} b)^* = S_B(b^*)$. -/
theorem star_invAntipode (b : B) : star (invAntipode B b) = HopfAlgebra.antipode ℂ (star b) := by
  simpa only [star_star] using congrArg star (invAntipode_star (star b))
/-- Counit invariance $\varepsilon_B(S_B^{-1} b) = \varepsilon_B(b)$. -/
@[simp, grind =] theorem counit_invAntipode (b : B) :
    Coalgebra.counit (R := ℂ) (invAntipode B b) = Coalgebra.counit (R := ℂ) b := by
  conv_rhs => rw [← antipode_invAntipode (B := B) b]
  exact (HopfAlgebra.counit_antipode (R := ℂ) (invAntipode B b)).symm

/-- Anti-comultiplicativity of `invAntipode`:
$\Delta_B(S_B^{-1} b) = (S_B^{-1} \otimes S_B^{-1})(\Delta_B^{\mathrm{op}} b)$. -/
theorem comul_invAntipode (b : B) : Coalgebra.comul (R := ℂ) (invAntipode B b) =
    TensorProduct.map (invAntipode B) (invAntipode B)
      (TensorProduct.comm ℂ B B (Coalgebra.comul b)) := by
  have h := congrArg
    (TensorProduct.map (invAntipode B) (invAntipode B) ∘ₗ (TensorProduct.comm ℂ B B).toLinearMap)
    (TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply (R := ℂ) (invAntipode B b))
  rw [antipode_invAntipode] at h
  have hmap : ∀ t : B ⊗[ℂ] B, TensorProduct.map (invAntipode B) (invAntipode B)
      (TensorProduct.comm ℂ B B (TensorProduct.map (HopfAlgebra.antipode ℂ)
        (HopfAlgebra.antipode ℂ) (TensorProduct.comm ℂ B B t))) = t := fun t ↦
    TensorProduct.inductionOn t (fun x y ↦ by simp) (fun u v hu hv ↦ by simp [hu, hv])
  exact (hmap _).symm.trans h.symm

/-- Under an involutive Kac antipode (`S_B² = id`), `invAntipode B = HopfAlgebra.antipode ℂ`. -/
theorem invAntipode_eq_antipode_of_isKacAntipode (hKB : HopfAlgebra.IsKacAntipode ℂ B) (b : B) :
    invAntipode B b = HopfAlgebra.antipode ℂ b :=
  (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)).injective <| by
    rw [antipode_invAntipode, hKB b]

/-- Reversed left cancellation $\sum S_B^{-1}(b_{(2)}) b_{(1)} = \varepsilon_B(b) 1_B$. -/
theorem sum_invAntipode_mul_left {ι : Type*} {b : B} (rb : Coalgebra.Repr ℂ b ι) :
    ∑ i ∈ rb.index, invAntipode B (rb.right i) * rb.left i =
      algebraMap ℂ B (Coalgebra.counit b) := by
  have h := TauCeti.HopfAlgebra.mul_inverseAntipode_rTensor_comm_comul_apply
    (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)) b
  rw [← rb.eq, map_sum, map_sum, map_sum] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by rfl).trans h

/-- Reversed right cancellation $\sum b_{(2)} S_B^{-1}(b_{(1)}) = \varepsilon_B(b) 1_B$. -/
theorem sum_right_mul_invAntipode {ι : Type*} {b : B} (rb : Coalgebra.Repr ℂ b ι) :
    ∑ i ∈ rb.index, rb.right i * invAntipode B (rb.left i) =
      algebraMap ℂ B (Coalgebra.counit b) := by
  have h := TauCeti.HopfAlgebra.mul_inverseAntipode_lTensor_comm_comul_apply
    (TauCeti.HopfAlgebra.antipode_bijective (R := ℂ) (A := B)) b
  rw [← rb.eq, map_sum, map_sum, map_sum] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by rfl).trans h

/-- Conjugation of `P a (invAntipode B b)` yields `P (star a) (star b)`. -/
theorem IsStarPairing.star_pair_invAntipode {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (hP : IsStarPairing P) (a : A) (b : B) :
    star (P a (invAntipode B b)) = P (star a) (star b) := hP.star_pair_inverseAntipode a b
/-- Antipode symmetry of a pairing with respect to `invAntipode`. -/
theorem IsStarPairing.pair_invAntipode {A : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    (hP : IsStarPairing P) (a : A) (b : B) :
    P (invAntipode A a) b = P a (invAntipode B b) := hP.pair_inverseAntipode a b
end InvAntipode

/-! ### 2. Quantum Double Carrier and Linear Space API -/

/-- Underlying vector-space carrier $D(A, B) \cong A \otimes_{\mathbb{C}} B$ of the quantum double
associated to a complex bilinear pairing `P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ`. -/
@[ext] structure QuantumDouble {A B : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) where
  /-- Wraps an element of `A ⊗[ℂ] B` into `QuantumDouble P`. -/ ofTensor ::
  /-- Underlying tensor in `A ⊗[ℂ] B`. -/ toTensor : A ⊗[ℂ] B

section Carrier
variable {A B : Type*}
section AddCommMonoid
variable [AddCommMonoid A] [Module ℂ A] [AddCommMonoid B] [Module ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)

/-- Simplification for `toTensor (ofTensor t)`. -/
@[simp] theorem QuantumDouble.toTensor_ofTensor (t : A ⊗[ℂ] B) :
    (QuantumDouble.ofTensor (P := P) t).toTensor = t := by rfl
/-- Simplification for `ofTensor x.toTensor`. -/
@[simp] theorem QuantumDouble.ofTensor_toTensor (x : QuantumDouble P) :
    QuantumDouble.ofTensor x.toTensor = x := by rfl
/-- Injectivity equivalence for `QuantumDouble.toTensor`. -/
@[simp, grind =] theorem QuantumDouble.toTensor_inj {x y : QuantumDouble P} :
    x.toTensor = y.toTensor ↔ x = y := ⟨QuantumDouble.ext, congrArg QuantumDouble.toTensor⟩

/-- `AddCommMonoid` structure on `QuantumDouble P` transported from `A ⊗[ℂ] B`. -/
instance QuantumDouble.instAddCommMonoid : AddCommMonoid (QuantumDouble P) where
  zero := ⟨0⟩; add x y := ⟨x.toTensor + y.toTensor⟩; nsmul n x := ⟨n • x.toTensor⟩
  add_assoc x y z := QuantumDouble.ext (add_assoc x.toTensor y.toTensor z.toTensor)
  zero_add x := QuantumDouble.ext (zero_add x.toTensor)
  add_zero x := QuantumDouble.ext (add_zero x.toTensor)
  nsmul_zero x := QuantumDouble.ext (zero_nsmul x.toTensor)
  nsmul_succ n x := QuantumDouble.ext (succ_nsmul x.toTensor n)
  add_comm x y := QuantumDouble.ext (add_comm x.toTensor y.toTensor)

/-- `Module ℂ` structure on `QuantumDouble P` transported from `A ⊗[ℂ] B`. -/
instance QuantumDouble.instModule : Module ℂ (QuantumDouble P) where
  smul c x := ⟨c • x.toTensor⟩; one_smul x := QuantumDouble.ext (one_smul ℂ x.toTensor)
  mul_smul c d x := QuantumDouble.ext (mul_smul c d x.toTensor)
  smul_zero c := QuantumDouble.ext (smul_zero c)
  smul_add c x y := QuantumDouble.ext (smul_add c x.toTensor y.toTensor)
  add_smul c d x := QuantumDouble.ext (add_smul c d x.toTensor)
  zero_smul x := QuantumDouble.ext (zero_smul ℂ x.toTensor)

/-- `toTensor` preserves `0`. -/
@[simp, grind =] theorem QuantumDouble.toTensor_zero : (0 : QuantumDouble P).toTensor = 0 := by rfl
/-- `ofTensor` preserves `0`. -/
@[simp, grind =] theorem QuantumDouble.ofTensor_zero :
    QuantumDouble.ofTensor (P := P) 0 = 0 := by rfl
/-- `toTensor` preserves addition. -/
@[simp, grind =] theorem QuantumDouble.toTensor_add (x y : QuantumDouble P) :
    (x + y).toTensor = x.toTensor + y.toTensor := by rfl
/-- `ofTensor` preserves addition. -/
@[simp, grind =] theorem QuantumDouble.ofTensor_add (t u : A ⊗[ℂ] B) :
    QuantumDouble.ofTensor (P := P) (t + u) = .ofTensor t + .ofTensor u := by rfl
/-- `toTensor` preserves scalar multiplication. -/
@[simp, grind =] theorem QuantumDouble.toTensor_smul (c : ℂ) (x : QuantumDouble P) :
    (c • x).toTensor = c • x.toTensor := by rfl
/-- `ofTensor` preserves scalar multiplication. -/
@[simp, grind =] theorem QuantumDouble.ofTensor_smul (c : ℂ) (t : A ⊗[ℂ] B) :
    QuantumDouble.ofTensor (P := P) (c • t) = c • .ofTensor t := by rfl
/-- `toTensor` commutes with finite sums. -/
@[simp, grind =] theorem QuantumDouble.toTensor_sum {ι : Type*} (s : Finset ι)
    (f : ι → QuantumDouble P) : (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor :=
  map_sum ({ toFun := QuantumDouble.toTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    QuantumDouble P →+ A ⊗[ℂ] B) f s
/-- `ofTensor` commutes with finite sums. -/
@[simp, grind =] theorem QuantumDouble.ofTensor_sum {ι : Type*} (s : Finset ι) (f : ι → A ⊗[ℂ] B) :
    QuantumDouble.ofTensor (P := P) (∑ i ∈ s, f i) = ∑ i ∈ s, .ofTensor (f i) :=
  QuantumDouble.ext (by simp)

/-- Canonical `ℂ`-linear isomorphism `QuantumDouble P ≃ₗ[ℂ] A ⊗[ℂ] B`. -/
def QuantumDouble.toTensorLinearEquiv : QuantumDouble P ≃ₗ[ℂ] A ⊗[ℂ] B where
  toFun := QuantumDouble.toTensor; invFun := QuantumDouble.ofTensor
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Forward application of `QuantumDouble.toTensorLinearEquiv`. -/
@[simp, grind =] theorem QuantumDouble.toTensorLinearEquiv_apply (x : QuantumDouble P) :
    QuantumDouble.toTensorLinearEquiv P x = x.toTensor := by rfl
/-- Inverse application of `QuantumDouble.toTensorLinearEquiv`. -/
@[simp, grind =] theorem QuantumDouble.toTensorLinearEquiv_symm_apply (t : A ⊗[ℂ] B) :
    (QuantumDouble.toTensorLinearEquiv P).symm t = .ofTensor t := by rfl

/-- Pure-tensor generator $(a, b) := a \otimes b$ in `QuantumDouble P`. -/
def mkD (a : A) (b : B) : QuantumDouble P := ⟨a ⊗ₜ[ℂ] b⟩
/-- Definitional unfolding of `mkD`. -/
theorem mkD_def (a : A) (b : B) : mkD P a b = ⟨a ⊗ₜ[ℂ] b⟩ := by rfl
/-- Underlying tensor of `mkD P a b`. -/
@[simp, grind =] theorem QuantumDouble.toTensor_mkD (a : A) (b : B) :
    (mkD P a b).toTensor = a ⊗ₜ[ℂ] b := by rfl
/-- `ofTensor` on a pure tensor is `mkD`. -/
@[simp, grind =] theorem QuantumDouble.ofTensor_tmul (a : A) (b : B) :
    QuantumDouble.ofTensor (P := P) (a ⊗ₜ[ℂ] b) = mkD P a b := by rfl
/-- Left zero law `mkD P 0 b = 0`. -/
@[simp, grind =] theorem mkD_zero_left (b : B) : mkD P 0 b = 0 := by ext; simp
/-- Right zero law `mkD P a 0 = 0`. -/
@[simp, grind =] theorem mkD_zero_right (a : A) : mkD P a 0 = 0 := by ext; simp
/-- Left additivity of `mkD`. -/
@[simp, grind =] theorem mkD_add_left (a₁ a₂ : A) (b : B) :
    mkD P (a₁ + a₂) b = mkD P a₁ b + mkD P a₂ b := QuantumDouble.ext (TensorProduct.add_tmul ..)
/-- Right additivity of `mkD`. -/
@[simp, grind =] theorem mkD_add_right (a : A) (b₁ b₂ : B) :
    mkD P a (b₁ + b₂) = mkD P a b₁ + mkD P a b₂ := QuantumDouble.ext (TensorProduct.tmul_add ..)
/-- Left scalar linearity of `mkD`. -/
@[simp, grind =] theorem mkD_smul_left (c : ℂ) (a : A) (b : B) :
    mkD P (c • a) b = c • mkD P a b := QuantumDouble.ext (TensorProduct.smul_tmul' c a b)
/-- Right scalar linearity of `mkD`. -/
@[simp, grind =] theorem mkD_smul_right (c : ℂ) (a : A) (b : B) :
    mkD P a (c • b) = c • mkD P a b := QuantumDouble.ext (TensorProduct.tmul_smul c a b)
/-- Left finite-sum linearity of `mkD`. -/
theorem mkD_sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (b : B) :
    mkD P (∑ i ∈ s, f i) b = ∑ i ∈ s, mkD P (f i) b := by ext; simp [TensorProduct.sum_tmul]
/-- Right finite-sum linearity of `mkD`. -/
theorem mkD_sum_right {ι : Type*} (a : A) (s : Finset ι) (g : ι → B) :
    mkD P a (∑ i ∈ s, g i) = ∑ i ∈ s, mkD P a (g i) := by ext; simp [TensorProduct.tmul_sum]
/-- Complex bilinear constructor `a ↦ b ↦ mkD P a b`. -/
def mkDBilinear : A →ₗ[ℂ] B →ₗ[ℂ] QuantumDouble P :=
  LinearMap.mk₂ ℂ (mkD P) (mkD_add_left P) (mkD_smul_left P) (mkD_add_right P) (mkD_smul_right P)
/-- Evaluation of `mkDBilinear`. -/
@[simp, grind =] theorem mkDBilinear_apply (a : A) (b : B) : mkDBilinear P a b = mkD P a b := by rfl

/-- Induction principle on `QuantumDouble P` along pure generators `mkD P a b` and addition. -/
theorem QuantumDouble.induction_on {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ}
    {motive : QuantumDouble P → Prop} (x : QuantumDouble P)
    (tmul : ∀ (a : A) (b : B), motive (mkD P a b))
    (add : ∀ y z : QuantumDouble P, motive y → motive z → motive (y + z)) : motive x := by
  rcases x with ⟨t⟩; exact TensorProduct.inductionOn t tmul (fun u v hu hv ↦ add ⟨u⟩ ⟨v⟩ hu hv)

/-- Two `ℂ`-linear maps out of `QuantumDouble P` agree iff they agree on all `mkD P a b`. -/
theorem QuantumDouble.linearMap_ext {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} {M : Type*}
    [AddCommMonoid M] [Module ℂ M] {f g : QuantumDouble P →ₗ[ℂ] M}
    (h : ∀ (a : A) (b : B), f (mkD P a b) = g (mkD P a b)) : f = g := by
  ext x
  induction x using QuantumDouble.induction_on with
  | tmul a b => exact h a b
  | add y z hy hz => simp [hy, hz]
end AddCommMonoid

section AddCommGroup
variable [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)

/-- `AddCommGroup` structure on `QuantumDouble P` transported from `A ⊗[ℂ] B`. -/
instance QuantumDouble.instAddCommGroup : AddCommGroup (QuantumDouble P) where
  __ := QuantumDouble.instAddCommMonoid P
  neg x := ⟨-x.toTensor⟩; sub x y := ⟨x.toTensor - y.toTensor⟩; zsmul z x := ⟨z • x.toTensor⟩
  sub_eq_add_neg x y := QuantumDouble.ext (sub_eq_add_neg x.toTensor y.toTensor)
  zsmul_zero' x := QuantumDouble.ext (zero_zsmul x.toTensor)
  zsmul_succ' n x := QuantumDouble.ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := QuantumDouble.ext (SubNegMonoid.zsmul_neg' n x.toTensor)
  neg_add_cancel x := QuantumDouble.ext (neg_add_cancel x.toTensor)
/-- `toTensor` preserves negation. -/
@[simp, grind =] theorem QuantumDouble.toTensor_neg (x : QuantumDouble P) :
    (-x).toTensor = -x.toTensor := by rfl
/-- `toTensor` preserves subtraction. -/
@[simp, grind =] theorem QuantumDouble.toTensor_sub (x y : QuantumDouble P) :
    (x - y).toTensor = x.toTensor - y.toTensor := by rfl
/-- Left negation for `mkD`. -/
@[simp, grind =] theorem mkD_neg_left (a : A) (b : B) : mkD P (-a) b = -mkD P a b :=
  QuantumDouble.ext (TensorProduct.neg_tmul a b)
/-- Right negation for `mkD`. -/
@[simp, grind =] theorem mkD_neg_right (a : A) (b : B) : mkD P a (-b) = -mkD P a b :=
  QuantumDouble.ext (TensorProduct.tmul_neg a b)
/-- `QuantumDouble P` is finite-dimensional over `ℂ` whenever `A` and `B` are. -/
instance QuantumDouble.instFiniteDimensional [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] :
    FiniteDimensional ℂ (QuantumDouble P) :=
  Module.Finite.equiv (QuantumDouble.toTensorLinearEquiv P).symm

/-- Over `ℂ`, a pure generator `mkD P a b` vanishes in `QuantumDouble P` iff `a = 0` or `b = 0`. -/
@[simp, grind =] theorem QuantumDouble.mkD_eq_zero_iff {P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ} (a : A) (b : B) :
    mkD P a b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ha ↦ by simp [ha]) (fun hb ↦ by simp [hb])⟩
  by_contra hne; push Not at hne; obtain ⟨ha, hb⟩ := hne
  let eA := Module.Basis.ofVectorSpace ℂ A; let eB := Module.Basis.ofVectorSpace ℂ B
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (show eA.repr a ≠ 0 from fun h0 ↦ ha (eA.repr.injective
    (h0.trans (map_zero _).symm)))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp (show eB.repr b ≠ 0 from fun h0 ↦ hb (eB.repr.injective
    (h0.trans (map_zero _).symm)))
  have h0 : (eA.tensorProduct eB).repr (mkD P a b).toTensor (i, j) = 0 := by rw [h]; simp
  rw [QuantumDouble.toTensor_mkD, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at h0
  exact mul_ne_zero hj hi h0

/-- `QuantumDouble P` is nontrivial whenever `A` and `B` are nontrivial `ℂ`-vector spaces. -/
instance QuantumDouble.instNontrivialOfSpaces [Nontrivial A] [Nontrivial B] :
    Nontrivial (QuantumDouble P) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A); obtain ⟨b, hb⟩ := exists_ne (0 : B)
  exact ⟨⟨mkD P a b, 0, fun h ↦ ((QuantumDouble.mkD_eq_zero_iff a b).mp h).elim ha hb⟩⟩
end AddCommGroup
end Carrier

/-! ### 3. Doi–Takeuchi $2$-Cocycle Bridge, Definition 3.1, and Proposition 3.2 -/
section AlgebraAndBialgebra
private noncomputable def reprOneK (C : Type*) [Semiring C] [Bialgebra ℂ C] :
    Coalgebra.Repr ℂ (1 : C) Unit :=
  ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
private noncomputable def reprCopB {B : Type*} [AddCommMonoid B] [Module ℂ B] [CoalgebraStruct ℂ B]
    {b : B} {ι : Type*} (rb : Coalgebra.Repr ℂ b ι) : Coalgebra.Repr ℂ (Coalgebra.Coop.cop b) ι :=
  ⟨rb.index, fun i ↦ .cop (rb.right i), fun i ↦ .cop (rb.left i),
    by rw [Coalgebra.Coop.comul_cop, ← rb.eq, map_sum, map_sum]; rfl⟩
private noncomputable def reprInvAntipode {B : Type*} [Ring B] [StarRing B] [HopfAlgebra ℂ B]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] {b : B} {ι : Type*}
    (rb : Coalgebra.Repr ℂ b ι) : Coalgebra.Repr ℂ (invAntipode B b) ι :=
  ⟨rb.index, fun i ↦ invAntipode B (rb.right i), fun i ↦ invAntipode B (rb.left i),
    by rw [comul_invAntipode, ← rb.eq, map_sum, map_sum]; rfl⟩
private lemma sum_counit_left_smul {C : Type*} [AddCommMonoid C] [Module ℂ C] [Coalgebra ℂ C]
    {x : C} {ι : Type*} (rx : Coalgebra.Repr ℂ x ι) :
    ∑ i ∈ rx.index, Coalgebra.counit (R := ℂ) (rx.left i) • rx.right i = x :=
  Coalgebra.sum_counit_smul rx
private lemma sum_counit_right_smul {C : Type*} [AddCommMonoid C] [Module ℂ C] [Coalgebra ℂ C]
    {x : C} {ι : Type*} (rx : Coalgebra.Repr ℂ x ι) :
    ∑ i ∈ rx.index, Coalgebra.counit (R := ℂ) (rx.right i) • rx.left i = x := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid ℂ C) (Coalgebra.sum_tmul_counit_eq (R := ℂ) rx)
private lemma sum_counit_mul_counit {C : Type*} [AddCommMonoid C] [Module ℂ C] [Coalgebra ℂ C]
    {x : C} {ι : Type*} (rx : Coalgebra.Repr ℂ x ι) :
    ∑ i ∈ rx.index, Coalgebra.counit (R := ℂ) (rx.left i) *
      Coalgebra.counit (R := ℂ) (rx.right i) = Coalgebra.counit (R := ℂ) x := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (Coalgebra.counit (R := ℂ)) (sum_counit_left_smul rx)

private noncomputable def cocycleMapAux {A B : Type*} [AddCommMonoid A] [Module ℂ A]
    [CoalgebraStruct ℂ A] [AddCommMonoid B] [Module ℂ B] [CoalgebraStruct ℂ B]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (f : B →ₗ[ℂ] B) :
    (A ⊗[ℂ] Coalgebra.Coop B) ⊗[ℂ] (A ⊗[ℂ] Coalgebra.Coop B) →ₗ[ℂ] ℂ :=
  TensorProduct.lift <| TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ ℂ
      (fun a' b' ↦ Coalgebra.counit (R := ℂ) a * P a' (f b.uncop) *
        Coalgebra.counit (R := ℂ) b'.uncop)
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ ↦ by simp only [Coalgebra.Coop.uncop_add, map_add]; ring)
      (fun _ _ _ ↦ by simp only [Coalgebra.Coop.uncop_smul, map_smul, smul_eq_mul]; ring))
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.smul_apply]; ring)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.smul_apply]; ring)
@[simp] private lemma cocycleMapAux_tmul {A B : Type*} [AddCommMonoid A] [Module ℂ A]
    [CoalgebraStruct ℂ A] [AddCommMonoid B] [Module ℂ B] [CoalgebraStruct ℂ B]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (f : B →ₗ[ℂ] B) (a a' : A) (b b' : B) :
    cocycleMapAux P f ((a ⊗ₜ[ℂ] .cop b) ⊗ₜ[ℂ] (a' ⊗ₜ[ℂ] .cop b')) =
      Coalgebra.counit (R := ℂ) a * P a' (f b) * Coalgebra.counit (R := ℂ) b' := by rfl

private lemma cocycleMapAux_convMul {A B : Type*} [Ring A] [HopfAlgebra ℂ A]
    [Ring B] [HopfAlgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (f g : B →ₗ[ℂ] B)
    (hfg : ∀ (a' : A) (b : B), ∑ j ∈ (ℛ ℂ b).index, ∑ k ∈ (ℛ ℂ a').index,
      P ((ℛ ℂ a').left k) (f ((ℛ ℂ b).right j)) * P ((ℛ ℂ a').right k) (g ((ℛ ℂ b).left j)) =
      Coalgebra.counit (R := ℂ) a' * Coalgebra.counit (R := ℂ) b) :
    toConv (cocycleMapAux P f) * toConv (cocycleMapAux P g) = 1 := by
  apply WithConv.ext; refine TensorProduct.ext' fun x y ↦ ?_
  refine TensorProduct.inductionOn x (fun a b ↦ ?_)
    (fun u v hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, hu, hv])
  cases b with | cop b =>
  refine TensorProduct.inductionOn y (fun a' b' ↦ ?_)
    (fun u v hu hv ↦ by simp only [TensorProduct.tmul_add, map_add, hu, hv])
  cases b' with | cop b' =>
  rw [(((ℛ ℂ a).tmul (reprCopB (ℛ ℂ b))).tmul
    ((ℛ ℂ a').tmul (reprCopB (ℛ ℂ b')))).convMul_apply, LinearMap.convOne_apply]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    reprCopB, Finset.sum_product, cocycleMapAux_tmul, Algebra.algebraMap_self, RingHom.id_apply,
    TensorProduct.counit_tmul, Coalgebra.Coop.counit_cop, smul_eq_mul]
  refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ show _ =
      (Coalgebra.counit (R := ℂ) ((ℛ ℂ a).left i) *
        Coalgebra.counit (R := ℂ) ((ℛ ℂ a).right i)) *
      (P ((ℛ ℂ a').left k) (f ((ℛ ℂ b).right j)) *
        P ((ℛ ℂ a').right k) (g ((ℛ ℂ b).left j))) *
      Coalgebra.counit (R := ℂ) b' by
        rw [← sum_counit_mul_counit (ℛ ℂ b'), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans ?_
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hfg a' b, ← Finset.sum_mul,
    sum_counit_mul_counit (ℛ ℂ a)]; ring

variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]

/-- Normalized Doi–Takeuchi Hopf $2$-cocycle on $A \otimes_{\mathbb{C}} B^{\mathrm{cop}}$ attached
to a Hopf $*$-algebra pairing `P`, sending
`((a ⊗ₜ cop b) ⊗ₜ (a' ⊗ₜ cop b')) ↦ ε_A(a) * P a' (S_B⁻¹ b) * ε_B(b')`. -/
noncomputable def quantumDoubleCocycle (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [hP : IsStarPairing P] :
    HopfAlgebra.TwoCocycle ℂ (A ⊗[ℂ] Coalgebra.Coop B) where
  toLinearMap := cocycleMapAux P (invAntipode B)
  inv := cocycleMapAux P LinearMap.id
  convMul_inv := cocycleMapAux_convMul P (invAntipode B) LinearMap.id fun a' b ↦ by
    simp_rw [LinearMap.id_apply, ← hP.pair_mul_right_eq_sum (ℛ ℂ a'), ← map_sum,
      sum_invAntipode_mul_left (ℛ ℂ b), Algebra.algebraMap_eq_smul_one, map_smul,
      hP.pair_one_right, smul_eq_mul, mul_comm]
  inv_convMul := cocycleMapAux_convMul P LinearMap.id (invAntipode B) fun a' b ↦ by
    simp_rw [LinearMap.id_apply, ← hP.pair_mul_right_eq_sum (ℛ ℂ a'), ← map_sum,
      sum_right_mul_invAntipode (ℛ ℂ b), Algebra.algebraMap_eq_smul_one, map_smul,
      hP.pair_one_right, smul_eq_mul, mul_comm]
  cocycle := by
    refine TensorProduct.ext_threefold fun x y z ↦ ?_
    refine TensorProduct.inductionOn x (fun a b ↦ ?_)
      (fun u v hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, hu, hv])
    cases b with | cop b =>
    refine TensorProduct.inductionOn y (fun a' b' ↦ ?_)
      (fun u v hu hv ↦ by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add,
        hu, hv])
    cases b' with | cop b' =>
    refine TensorProduct.inductionOn z (fun a'' b'' ↦ ?_)
      (fun u v hu hv ↦ by simp only [TensorProduct.tmul_add, map_add, hu, hv])
    cases b'' with | cop b'' =>
    rw [HopfAlgebra.twoCocycleLHS_tmul _
        ((ℛ ℂ a).tmul (reprCopB (ℛ ℂ b))) ((ℛ ℂ a').tmul (reprCopB (ℛ ℂ b'))),
      HopfAlgebra.twoCocycleRHS_tmul _ _
        ((ℛ ℂ a').tmul (reprCopB (ℛ ℂ b'))) ((ℛ ℂ a'').tmul (reprCopB (ℛ ℂ b'')))]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      reprCopB, Finset.sum_product, Algebra.TensorProduct.tmul_mul_tmul,
      ← Coalgebra.Coop.cop_mul, cocycleMapAux_tmul, Bialgebra.counit_mul]
    have hl (y : B) : ∑ l ∈ (ℛ ℂ b').index, Coalgebra.counit (R := ℂ) ((ℛ ℂ b').right l) *
          P a'' (invAntipode B ((ℛ ℂ b').left l) * y) = P a'' (invAntipode B b' * y) := by
      conv_rhs => rw [← sum_counit_right_smul (ℛ ℂ b')]
      simp only [map_sum, Finset.sum_mul, map_smul, smul_mul_assoc, smul_eq_mul]
    have hk (y : B) : ∑ k ∈ (ℛ ℂ a').index,
        Coalgebra.counit (R := ℂ) ((ℛ ℂ a').right k) * P ((ℛ ℂ a').left k) y = P a' y := by
      conv_rhs => rw [← sum_counit_right_smul (ℛ ℂ a')]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hl' (u : A) : ∑ l ∈ (ℛ ℂ b').index,
        Coalgebra.counit (R := ℂ) ((ℛ ℂ b').left l) * P u (invAntipode B ((ℛ ℂ b').right l)) =
        P u (invAntipode B b') := by
      conv_rhs => rw [← sum_counit_left_smul (ℛ ℂ b')]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hk' (u : A) : ∑ k ∈ (ℛ ℂ a').index, Coalgebra.counit (R := ℂ) ((ℛ ℂ a').left k) *
          P (((ℛ ℂ a').right k) * u) (invAntipode B b) = P (a' * u) (invAntipode B b) := by
      conv_rhs => rw [← sum_counit_left_smul (ℛ ℂ a')]
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
    trans (Coalgebra.counit (R := ℂ) a * Coalgebra.counit (R := ℂ) b'') *
      ∑ j ∈ (ℛ ℂ b).index, P a' (invAntipode B ((ℛ ℂ b).right j)) *
        P a'' (invAntipode B b' * invAntipode B ((ℛ ℂ b).left j))
    · refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ show _ =
          ((Coalgebra.counit (R := ℂ) ((ℛ ℂ a).left i) *
              Coalgebra.counit (R := ℂ) ((ℛ ℂ a).right i)) * Coalgebra.counit (R := ℂ) b'') *
            ((Coalgebra.counit (R := ℂ) ((ℛ ℂ a').right k) *
                P ((ℛ ℂ a').left k) (invAntipode B ((ℛ ℂ b).right j))) *
              P a'' (invAntipode B b' * invAntipode B ((ℛ ℂ b).left j))) by
          rw [← hl (invAntipode B ((ℛ ℂ b).left j)), Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [invAntipode_mul]; ring).trans ?_
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hk, sum_counit_mul_counit (ℛ ℂ a)]
    symm
    trans (Coalgebra.counit (R := ℂ) a * Coalgebra.counit (R := ℂ) b'') *
      ∑ m ∈ (ℛ ℂ a'').index, P ((ℛ ℂ a'').left m) (invAntipode B b') *
        P (a' * ((ℛ ℂ a'').right m)) (invAntipode B b)
    · refine (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun m _ ↦ show _ =
          (Coalgebra.counit (R := ℂ) a * Coalgebra.counit (R := ℂ) b'') *
            ((Coalgebra.counit (R := ℂ) ((ℛ ℂ b').left l) *
                P ((ℛ ℂ a'').left m) (invAntipode B ((ℛ ℂ b').right l))) *
              (Coalgebra.counit (R := ℂ) ((ℛ ℂ a').left k) *
                P (((ℛ ℂ a').right k) * ((ℛ ℂ a'').right m)) (invAntipode B b))) by
          rw [← sum_counit_mul_counit (ℛ ℂ b''), Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring).trans ?_
      simp_rw [← Finset.mul_sum]; congr 1
      simp_rw [Finset.sum_comm (s := (ℛ ℂ b').index)]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp_rw [← Finset.sum_mul, hl', ← Finset.mul_sum, hk']
    symm; congr 1
    simp_rw [hP.pair_mul_left_eq_sum a' _ (reprInvAntipode (ℛ ℂ b)), reprInvAntipode,
      Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP.pair_mul_right_eq_sum (ℛ ℂ a''), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  one_left x := TensorProduct.inductionOn x
    (fun a' b' ↦ by
      cases b' with | cop b' =>
      change cocycleMapAux P (invAntipode B) ((1 ⊗ₜ[ℂ] .cop 1) ⊗ₜ[ℂ] (a' ⊗ₜ[ℂ] .cop b')) = _
      rw [cocycleMapAux_tmul, Bialgebra.counit_one, invAntipode_one, hP.pair_one_right,
        TensorProduct.counit_tmul]; simp [mul_comm])
    (fun u v hu hv ↦ by simp only [TensorProduct.tmul_add, map_add, hu, hv])
  one_right x := TensorProduct.inductionOn x
    (fun a b ↦ by
      cases b with | cop b =>
      change cocycleMapAux P (invAntipode B) ((a ⊗ₜ[ℂ] .cop b) ⊗ₜ[ℂ] (1 ⊗ₜ[ℂ] .cop 1)) = _
      rw [cocycleMapAux_tmul, Bialgebra.counit_one, hP.pair_one_left, counit_invAntipode,
        TensorProduct.counit_tmul]; simp [mul_comm])
    (fun u v hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, hu, hv])
/-- Evaluation of `quantumDoubleCocycle P` on pure tensors. -/
@[simp, grind =] theorem quantumDoubleCocycle_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a a' : A) (b b' : B) :
    quantumDoubleCocycle P ((a ⊗ₜ[ℂ] .cop b) ⊗ₜ[ℂ] (a' ⊗ₜ[ℂ] .cop b')) =
      Coalgebra.counit (R := ℂ) a * P a' (invAntipode B b) * Coalgebra.counit (R := ℂ) b' := by rfl
/-- Evaluation of `(quantumDoubleCocycle P).inv` on pure tensors. -/
@[simp, grind =] theorem quantumDoubleCocycle_inv_tmul (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a a' : A) (b b' : B) :
    (quantumDoubleCocycle P).inv ((a ⊗ₜ[ℂ] .cop b) ⊗ₜ[ℂ] (a' ⊗ₜ[ℂ] .cop b')) =
      Coalgebra.counit (R := ℂ) a * P a' b * Coalgebra.counit (R := ℂ) b' := by rfl

/-- Canonical linear equivalence `QuantumDouble P ≃ₗ[ℂ] CocycleDeform (quantumDoubleCocycle P)`. -/
noncomputable def QuantumDouble.toCocycleDeformLinearEquiv (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : QuantumDouble P ≃ₗ[ℂ] HopfAlgebra.CocycleDeform (quantumDoubleCocycle P) :=
  ((QuantumDouble.toTensorLinearEquiv P).trans
    (TensorProduct.congr (LinearEquiv.refl ℂ A) (Coalgebra.Coop.coopLinearEquiv ℂ))).trans
    (HopfAlgebra.CocycleDeform.linearEquiv (quantumDoubleCocycle P)).symm
/-- Action of `toCocycleDeformLinearEquiv` on `mkD P a b`. -/
@[simp, grind =] theorem QuantumDouble.toCocycleDeformLinearEquiv_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (a : A) (b : B) : QuantumDouble.toCocycleDeformLinearEquiv P (mkD P a b) =
      HopfAlgebra.CocycleDeform.toDeform (a ⊗ₜ[ℂ] Coalgebra.Coop.cop b) := by rfl
/-- Inverse action of `toCocycleDeformLinearEquiv` on `.toDeform (a ⊗ₜ cop b)`. -/
@[simp, grind =] theorem QuantumDouble.toCocycleDeformLinearEquiv_symm_toDeform_tmul
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) (b : B) :
    (QuantumDouble.toCocycleDeformLinearEquiv P).symm
      (HopfAlgebra.CocycleDeform.toDeform (a ⊗ₜ[ℂ] Coalgebra.Coop.cop b)) = mkD P a b := by rfl

/-- Associative `Semiring` structure on `QuantumDouble P` compatible with `instAddCommMonoid`. -/
noncomputable instance QuantumDouble.instSemiring (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Semiring (QuantumDouble P) :=
  let e := QuantumDouble.toCocycleDeformLinearEquiv P
  have he1 : e (mkD P 1 1) = 1 := by rfl
  { __ := QuantumDouble.instAddCommMonoid P
    one := mkD P 1 1
    mul x y := e.symm (e x * e y)
    mul_assoc x y z := by
      change e.symm (e (e.symm (e x * e y)) * e z) = e.symm (e x * e (e.symm (e y * e z)))
      rw [e.apply_symm_apply, e.apply_symm_apply, mul_assoc]
    one_mul x := by change e.symm (e (mkD P 1 1) * e x) = x; rw [he1, one_mul, e.symm_apply_apply]
    mul_one x := by change e.symm (e x * e (mkD P 1 1)) = x; rw [he1, mul_one, e.symm_apply_apply]
    zero_mul x := by change e.symm (e 0 * e x) = 0; simp
    mul_zero x := by change e.symm (e x * e 0) = 0; simp
    left_distrib x y z := by
      change e.symm (e x * e (y + z)) = e.symm (e x * e y) + e.symm (e x * e z)
      rw [map_add, mul_add, map_add]
    right_distrib x y z := by
      change e.symm (e (x + y) * e z) = e.symm (e x * e z) + e.symm (e y * e z)
      rw [map_add, add_mul, map_add] }
/-- Associative `Ring` structure on `QuantumDouble P` induced by `quantumDoubleCocycle P`. -/
noncomputable instance QuantumDouble.instRing (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Ring (QuantumDouble P) where
  __ := QuantumDouble.instSemiring P; __ := QuantumDouble.instAddCommGroup P
/-- Unit of `QuantumDouble P` is `mkD P 1 1`. -/
theorem QuantumDouble.one_def (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    (1 : QuantumDouble P) = mkD P 1 1 := by rfl

/-- `Algebra ℂ` structure on `QuantumDouble P` compatible definitionally with `instModule`. -/
noncomputable instance QuantumDouble.instAlgebra (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Algebra ℂ (QuantumDouble P) :=
  let e := QuantumDouble.toCocycleDeformLinearEquiv P
  have he1 : e (1 : QuantumDouble P) = 1 := by rfl
  { smul c x := c • x
    algebraMap :=
      { toFun := fun c ↦ c • (1 : QuantumDouble P)
        map_one' := by exact one_smul ℂ (1 : QuantumDouble P)
        map_mul' := fun c d ↦ by
          change (c * d) • (1 : QuantumDouble P) =
            e.symm (e (c • (1 : QuantumDouble P)) * e (d • (1 : QuantumDouble P)))
          rw [map_smul, map_smul, he1, smul_mul_smul_comm, one_mul, ← he1, ← map_smul,
            e.symm_apply_apply]
        map_zero' := by exact zero_smul ℂ (1 : QuantumDouble P)
        map_add' := fun c d ↦ by exact add_smul c d (1 : QuantumDouble P) }
    commutes' c x := by
      change e.symm (e (c • (1 : QuantumDouble P)) * e x) =
        e.symm (e x * e (c • (1 : QuantumDouble P)))
      rw [map_smul, he1, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    smul_def' c x := by
      change c • x = e.symm (e (c • (1 : QuantumDouble P)) * e x)
      rw [map_smul, he1, smul_mul_assoc, one_mul, ← map_smul, e.symm_apply_apply] }
/-- Action of `algebraMap ℂ (QuantumDouble P)` on scalars. -/
theorem QuantumDouble.algebraMap_apply (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (c : ℂ) :
    algebraMap ℂ (QuantumDouble P) c = c • mkD P 1 1 := by rfl
/-- `QuantumDouble P` is nontrivial for any complex Hopf $*$-algebra pairing `P`. -/
instance QuantumDouble.instNontrivial (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Nontrivial (QuantumDouble P) := by
  have h1A : (1 : A) ≠ 0 := fun h ↦ (one_ne_zero (α := ℂ)) <| by
    rw [← Bialgebra.counit_one (R := ℂ) (A := A), h, map_zero]
  have h1B : (1 : B) ≠ 0 := fun h ↦ (one_ne_zero (α := ℂ)) <| by
    rw [← Bialgebra.counit_one (R := ℂ) (A := B), h, map_zero]
  exact ⟨⟨mkD P 1 1, 0, fun h ↦ ((QuantumDouble.mkD_eq_zero_iff 1 1).mp h).elim h1A h1B⟩⟩

/-- `CoalgebraStruct ℂ` on `QuantumDouble P` transported from $A \otimes B^{\mathrm{cop}}$. -/
noncomputable instance QuantumDouble.instCoalgebraStruct (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : CoalgebraStruct ℂ (QuantumDouble P) where
  comul := TensorProduct.map (QuantumDouble.toCocycleDeformLinearEquiv P).symm.toLinearMap
      (QuantumDouble.toCocycleDeformLinearEquiv P).symm.toLinearMap ∘ₗ
    Coalgebra.comul ∘ₗ (QuantumDouble.toCocycleDeformLinearEquiv P).toLinearMap
  counit := Coalgebra.counit ∘ₗ (QuantumDouble.toCocycleDeformLinearEquiv P).toLinearMap
/-- Canonical bialgebra equivalence `QuantumDouble P ≃ₐc[ℂ] CocycleDeform (quantumDoubleCocycle P)`.
-/
noncomputable def QuantumDouble.toCocycleDeformBialgEquiv (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : QuantumDouble P ≃ₐc[ℂ] HopfAlgebra.CocycleDeform (quantumDoubleCocycle P) :=
  let e := QuantumDouble.toCocycleDeformLinearEquiv P
  have hcomp : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
    LinearMap.ext e.apply_symm_apply
  { __ := e
    counit_comp := rfl
    map_comp_comul := by
      change TensorProduct.map e.toLinearMap e.toLinearMap ∘ₗ
        (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap ∘ₗ
          (Coalgebra.comul ∘ₗ e.toLinearMap)) = Coalgebra.comul ∘ₗ e.toLinearMap
      rw [← LinearMap.comp_assoc, ← TensorProduct.map_comp, hcomp, TensorProduct.map_id,
        LinearMap.id_comp]
    map_mul' x y := e.apply_symm_apply (e x * e y) }
/-- Action of `toCocycleDeformBialgEquiv` on `mkD P a b`. -/
@[simp, grind =] theorem QuantumDouble.toCocycleDeformBialgEquiv_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (a : A) (b : B) : QuantumDouble.toCocycleDeformBialgEquiv P (mkD P a b) =
      HopfAlgebra.CocycleDeform.toDeform (a ⊗ₜ[ℂ] Coalgebra.Coop.cop b) := by rfl
/-- Inverse action of `toCocycleDeformBialgEquiv` on `.toDeform (a ⊗ₜ cop b)`. -/
@[simp, grind =] theorem QuantumDouble.toCocycleDeformBialgEquiv_symm_toDeform_tmul
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) (b : B) :
    (QuantumDouble.toCocycleDeformBialgEquiv P).symm
      (HopfAlgebra.CocycleDeform.toDeform (a ⊗ₜ[ℂ] Coalgebra.Coop.cop b)) = mkD P a b := by rfl
/-- Coassociative `Coalgebra ℂ` instance on `QuantumDouble P`. -/
noncomputable instance QuantumDouble.instCoalgebra (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Coalgebra ℂ (QuantumDouble P) :=
  (QuantumDouble.toCocycleDeformBialgEquiv P).toCoalgEquiv.symm.toCoalgebra
/-- `Bialgebra ℂ` instance on `QuantumDouble P` transported across `toCocycleDeformBialgEquiv`. -/
noncomputable instance QuantumDouble.instBialgebra (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Bialgebra ℂ (QuantumDouble P) :=
  let eL := QuantumDouble.toCocycleDeformLinearEquiv P
  Bialgebra.mk' ℂ (QuantumDouble P)
    (by change Coalgebra.counit (1 : HopfAlgebra.CocycleDeform (quantumDoubleCocycle P)) = 1
        exact Bialgebra.counit_one)
    (fun {x y} ↦ by
      change Coalgebra.counit (eL (eL.symm (eL x * eL y))) = _
      rw [eL.apply_symm_apply, Bialgebra.counit_mul]; rfl)
    (by change TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap
          (Coalgebra.comul (1 : HopfAlgebra.CocycleDeform (quantumDoubleCocycle P))) = 1
        rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
          Algebra.TensorProduct.one_def]; rfl)
    (fun {x y} ↦ by
      have heL_mul : ∀ a₁ a₂ : HopfAlgebra.CocycleDeform (quantumDoubleCocycle P),
          eL.symm (a₁ * a₂) = eL.symm a₁ * eL.symm a₂ := fun a₁ a₂ ↦ by
        change eL.symm (a₁ * a₂) = eL.symm (eL (eL.symm a₁) * eL (eL.symm a₂))
        rw [eL.apply_symm_apply, eL.apply_symm_apply]
      have hmul : ∀ u v : HopfAlgebra.CocycleDeform (quantumDoubleCocycle P) ⊗[ℂ]
            HopfAlgebra.CocycleDeform (quantumDoubleCocycle P),
          TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap (u * v) =
            TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap u *
              TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap v := fun u v ↦
        TensorProduct.inductionOn u
          (fun a₁ b₁ ↦ TensorProduct.inductionOn v
            (fun a₂ b₂ ↦ by
              simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul,
                LinearEquiv.coe_coe, heL_mul])
            (fun _ _ h₁ h₂ ↦ by simp only [mul_add, map_add, h₁, h₂]))
          (fun _ _ h₁ h₂ ↦ by simp only [add_mul, map_add, h₁, h₂])
      change TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap
        (Coalgebra.comul (eL (eL.symm (eL x * eL y)))) = _
      rw [eL.apply_symm_apply, Bialgebra.comul_mul, hmul]; rfl)

/-- Right-associated Sweedler pairing formula for `mkD P a b * mkD P a' b'` on `a'`. -/
theorem mkD_mul_mkD_eq_sum' (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) {b : B} {a' : A} (b' : B) {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra' : Coalgebra.Repr ℂ a' ι) (ra'₂ : ∀ i, Coalgebra.Repr ℂ (ra'.right i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    mkD P a b * mkD P a' b' =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index, ∑ i ∈ ra'.index, ∑ j ∈ (ra'₂ i).index,
        (P (ra'.left i) (invAntipode B (rb.right k)) * P ((ra'₂ i).right j) ((rb₁ k).left l)) •
          mkD P (a * (ra'₂ i).left j) ((rb₁ k).right l * b') := by
  let e := QuantumDouble.toCocycleDeformLinearEquiv P
  apply e.injective; change e (e.symm (e (mkD P a b) * e (mkD P a' b'))) = e _
  rw [e.apply_symm_apply, QuantumDouble.toCocycleDeformLinearEquiv_mkD,
    QuantumDouble.toCocycleDeformLinearEquiv_mkD]
  change HopfAlgebra.CocycleDeform.toDeform
    (HopfAlgebra.CocycleDeform.deformedMulMap (quantumDoubleCocycle P)
      ((a ⊗ₜ[ℂ] .cop b) ⊗ₜ[ℂ] (a' ⊗ₜ[ℂ] .cop b'))) = e _
  rw [HopfAlgebra.CocycleDeform.deformedMulMap_def, mul_assoc]
  change HopfAlgebra.CocycleDeform.toDeform
    ((toConv (Algebra.linearMap ℂ (A ⊗[ℂ] Coalgebra.Coop B) ∘ₗ
        (quantumDoubleCocycle P).toLinearMap) *
      (toConv (LinearMap.mul' ℂ (A ⊗[ℂ] Coalgebra.Coop B)) *
        toConv (Algebra.linearMap ℂ (A ⊗[ℂ] Coalgebra.Coop B) ∘ₗ
          (quantumDoubleCocycle P).inv))).ofConv
      ((a ⊗ₜ[ℂ] .cop b) ⊗ₜ[ℂ] (a' ⊗ₜ[ℂ] .cop b'))) = _
  rw [(((ℛ ℂ a).tmul (reprCopB rb)).tmul (ra'.tmul (reprCopB (ℛ ℂ b')))).convMul_apply,
    HopfAlgebra.CocycleDeform.toDeform_sum]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    reprCopB, Finset.sum_product, map_sum, map_smul]
  have hcollapse (u : A) (c : ℂ) (x : A) (y : B) (v : B) :
      HopfAlgebra.CocycleDeform.toDeform (σ := quantumDoubleCocycle P)
        (c • ((u * x) ⊗ₜ[ℂ] Coalgebra.Coop.cop (y * v))) =
      c • e (mkD P (u * x) (y * v)) := by simp [e]
  refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ show _ =
      ∑ l ∈ (rb₁ k).index, ∑ j ∈ (ra'₂ i).index,
        (Coalgebra.counit (R := ℂ) ((ℛ ℂ a).left p) *
          Coalgebra.counit (R := ℂ) ((ℛ ℂ b').right q) *
          (P (ra'.left i) (invAntipode B (rb.right k)) * P ((ra'₂ i).right j) ((rb₁ k).left l))) •
          e (mkD P (((ℛ ℂ a).right p) * (ra'₂ i).left j)
            (((rb₁ k).right l) * ((ℛ ℂ b').left q))) by
      rw [(((ℛ ℂ ((ℛ ℂ a).right p)).tmul (reprCopB (rb₁ k))).tmul
        ((ra'₂ i).tmul (reprCopB (ℛ ℂ ((ℛ ℂ b').left q))))).convMul_apply]
      simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
        reprCopB, Finset.sum_product, LinearMap.comp_apply, Algebra.linearMap_apply,
        HopfAlgebra.TwoCocycle.toLinearMap_apply, quantumDoubleCocycle_tmul,
        quantumDoubleCocycle_inv_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
        ← Coalgebra.Coop.cop_mul, Finset.mul_sum, ← Algebra.commutes _ (_ ⊗ₜ[ℂ] _),
        ← Algebra.smul_def, smul_smul, HopfAlgebra.CocycleDeform.toDeform_sum, hcollapse]
      symm
      conv_lhs =>
        arg 2; ext l; arg 2; ext j
        rw [← sum_counit_right_smul (ℛ ℂ ((ℛ ℂ a).right p)),
          ← sum_counit_left_smul (ℛ ℂ ((ℛ ℂ b').left q)),
          Finset.sum_mul, mkD_sum_left, map_sum, Finset.smul_sum]
      simp only [Finset.mul_sum, mul_smul_comm, smul_mul_assoc, mkD_sum_right, mkD_smul_left,
        mkD_smul_right, map_sum, map_smul, Finset.smul_sum, smul_smul]
      simp_rw [Finset.sum_comm (t := (ℛ ℂ ((ℛ ℂ a).right p)).index)]
      exact Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q' _ ↦ by congr 1; ring).trans ?_
  symm
  conv_lhs =>
    arg 2; ext k; arg 2; ext l; arg 2; ext i; arg 2; ext j
    rw [← sum_counit_left_smul (ℛ ℂ a), ← sum_counit_right_smul (ℛ ℂ b'),
      Finset.sum_mul, mkD_sum_left, map_sum, Finset.smul_sum]
  simp only [Finset.mul_sum, mul_smul_comm, smul_mul_assoc, mkD_sum_right, mkD_smul_left,
    mkD_smul_right, map_sum, map_smul, Finset.smul_sum, smul_smul]
  simp_rw [Finset.sum_comm (t := (ℛ ℂ a).index)]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_comm (t := (ℛ ℂ b').index)]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun j _ ↦ by congr 1; ring

/-- Mutual-action formula for multiplication in `QuantumDouble P`:
$(a, b)(a', b') = \sum_{(b)} (a (b_{(1)} \triangleright a' \triangleleft S_B^{-1} b_{(3)}),
b_{(2)} b')$. -/
theorem mkD_mul_mkD_eq_act (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) {b : B} (a' : A) (b' : B) {μ : Type*} {ν : μ → Type*}
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    mkD P a b * mkD P a' b' =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index,
        mkD P (a * rightActBA P (leftActBA P ((rb₁ k).left l) a') (invAntipode B (rb.right k)))
          ((rb₁ k).right l * b') := by
  rw [mkD_mul_mkD_eq_sum' P a b' (ℛ ℂ a') (fun i ↦ ℛ ℂ ((ℛ ℂ a').right i)) rb rb₁]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  symm; rw [rightActBA_leftActBA,
    rightActBA_leftActBA_eq_sum' P (ℛ ℂ a') (fun i ↦ ℛ ℂ ((ℛ ℂ a').right i)),
    Finset.mul_sum, mkD_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, mkD_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, mkD_smul_left]

/-- Sweedler pairing formula for multiplication in `QuantumDouble P` (Definition 3.1, `main.tex`
lines 259–260): $(a, b)(a', b') = \sum_{(a')(b)} \langle a'_{(1)}, S_B^{-1}(b_{(3)}) \rangle
\langle a'_{(3)}, b_{(1)} \rangle (a a'_{(2)}, b_{(2)} b')$. -/
theorem mkD_mul_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) {b : B} {a' : A} (b' : B) {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra' : Coalgebra.Repr ℂ a' ι) (ra'₁ : ∀ i, Coalgebra.Repr ℂ (ra'.left i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    mkD P a b * mkD P a' b' =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index, ∑ i ∈ ra'.index, ∑ j ∈ (ra'₁ i).index,
        (P ((ra'₁ i).left j) (invAntipode B (rb.right k)) * P (ra'.right i) ((rb₁ k).left l)) •
          mkD P (a * (ra'₁ i).right j) ((rb₁ k).right l * b') := by
  rw [mkD_mul_mkD_eq_act P a a' b' rb rb₁]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [rightActBA_leftActBA_eq_sum P ra' ra'₁, Finset.mul_sum, mkD_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, mkD_sum_left]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, mkD_smul_left]

/-- Specialization of `mkD_mul_mkD_eq_sum` when `B` has an involutive Kac-type antipode. -/
theorem mkD_mul_mkD_eq_sum_of_isKacAntipode (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (hKB : HopfAlgebra.IsKacAntipode ℂ B) (a : A) {b : B} {a' : A} (b' : B)
    {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra' : Coalgebra.Repr ℂ a' ι) (ra'₁ : ∀ i, Coalgebra.Repr ℂ (ra'.left i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    mkD P a b * mkD P a' b' =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index, ∑ i ∈ ra'.index, ∑ j ∈ (ra'₁ i).index,
        (P ((ra'₁ i).left j) (HopfAlgebra.antipode ℂ (rb.right k)) *
            P (ra'.right i) ((rb₁ k).left l)) •
          mkD P (a * (ra'₁ i).right j) ((rb₁ k).right l * b') := by
  simpa only [invAntipode_eq_antipode_of_isKacAntipode hKB] using
    mkD_mul_mkD_eq_sum P a b' ra' ra'₁ rb rb₁

/-- Specialization of `mkD_mul_mkD_eq_act` when `B` has an involutive Kac-type antipode. -/
theorem mkD_mul_mkD_eq_act_of_isKacAntipode (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (hKB : HopfAlgebra.IsKacAntipode ℂ B) (a : A) {b : B} (a' : A) (b' : B)
    {μ : Type*} {ν : μ → Type*}
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    mkD P a b * mkD P a' b' =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index,
        mkD P (a * rightActBA P (leftActBA P ((rb₁ k).left l) a')
          (HopfAlgebra.antipode ℂ (rb.right k))) ((rb₁ k).right l * b') := by
  simpa only [invAntipode_eq_antipode_of_isKacAntipode hKB] using
    mkD_mul_mkD_eq_act P a a' b' rb rb₁

/-- Left boundary multiplication identity $(a, 1_B)(a', b) = (a a', b)$ (line 267 of `main.tex`). -/
@[simp, grind =] theorem mkD_one_mul_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [hP : IsStarPairing P]
    (a a' : A) (b : B) : mkD P a 1 * mkD P a' b = mkD P (a * a') b := by
  rw [mkD_mul_mkD_eq_act P a a' b (reprOneK B) (fun _ ↦ reprOneK B)]
  simp [reprOneK, hP.leftActBA_one, hP.rightActBA_one]

/-- Right boundary multiplication identity $(a, b)(1_A, b') = (a, b b')$ (lines 267–268 of
`main.tex`). -/
@[simp, grind =] theorem mkD_mul_one_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b b' : B) : mkD P a b * mkD P 1 b' = mkD P a (b * b') := by
  rw [mkD_mul_mkD_eq_sum P a b' (reprOneK A) (fun _ ↦ reprOneK A) (ℛ ℂ b)
    (fun k ↦ ℛ ℂ ((ℛ ℂ b).left k))]
  simp only [reprOneK, Finset.sum_singleton, IsStarPairing.pair_one_left, counit_invAntipode,
    mul_one]
  have hb : ∑ k ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ ((ℛ ℂ b).left k)).index,
      (Coalgebra.counit (R := ℂ) ((ℛ ℂ b).right k) *
        Coalgebra.counit (R := ℂ) ((ℛ ℂ ((ℛ ℂ b).left k)).left l)) •
        (ℛ ℂ ((ℛ ℂ b).left k)).right l = b := by
    conv_rhs => rw [← sum_counit_right_smul (ℛ ℂ b)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_rhs => rw [← sum_counit_left_smul (ℛ ℂ ((ℛ ℂ b).left k)), Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (smul_smul _ _ _).symm
  conv_rhs => rw [← hb, Finset.sum_mul, mkD_sum_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, mkD_sum_right]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_mul_assoc, mkD_smul_right]

/-- Factorization $(a, 1_B)(1_A, b) = (a, b)$ of any pure generator in `QuantumDouble P`. -/
theorem mkD_one_mul_one_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) (b : B) :
    mkD P a 1 * mkD P 1 b = mkD P a b := by rw [mkD_one_mul_mkD, mul_one]

/-- Left non-degeneracy of multiplication in `QuantumDouble P` (Proposition 3.2, `main.tex`
lines 273–283): `x * y = 0` for all `y` iff `x = 0`. -/
theorem QuantumDouble.mul_left_eq_zero_iff (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (x : QuantumDouble P) : (∀ y : QuantumDouble P, x * y = 0) ↔ x = 0 :=
  ⟨fun h ↦ by simpa using h 1, fun hx y ↦ by simp [hx]⟩

/-- Right non-degeneracy of multiplication in `QuantumDouble P` (Proposition 3.2, `main.tex`
lines 273–283): `x * y = 0` for all `x` iff `y = 0`. -/
theorem QuantumDouble.mul_right_eq_zero_iff (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (y : QuantumDouble P) : (∀ x : QuantumDouble P, x * y = 0) ↔ y = 0 :=
  ⟨fun h ↦ by simpa using h 1, fun hy x ↦ by simp [hy]⟩

/-- Pure-tensor left non-degeneracy (Proposition 3.2 proof, `main.tex` lines 276–281). -/
theorem QuantumDouble.forall_mkD_mul_eq_zero_iff (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b : B) : (∀ (a' : A) (b' : B), mkD P a b * mkD P a' b' = 0) ↔ a = 0 ∨ b = 0 := by
  rw [← QuantumDouble.mkD_eq_zero_iff (P := P) a b]
  exact ⟨fun h ↦ by simpa [← QuantumDouble.one_def P] using h 1 1, fun h _ _ ↦ by simp [h]⟩

/-- Pure-tensor right non-degeneracy (Proposition 3.2 proof, `main.tex` lines 281–283). -/
theorem QuantumDouble.forall_mul_mkD_eq_zero_iff (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a' : A) (b' : B) : (∀ (a : A) (b : B), mkD P a b * mkD P a' b' = 0) ↔ a' = 0 ∨ b' = 0 := by
  rw [← QuantumDouble.mkD_eq_zero_iff (P := P) a' b']
  exact ⟨fun h ↦ by simpa [← QuantumDouble.one_def P] using h 1 1, fun h _ _ ↦ by simp [h]⟩
end AlgebraAndBialgebra

/-! ### 4. Involution $*_D$, Lemma 3.3, Lemma 3.4, and Proposition 3.5 -/
section StarHelpers
private noncomputable def reprStar {C : Type*} [AddCommMonoid C] [StarAddMonoid C] [Module ℂ C]
    [StarModule ℂ C] [CoalgebraStruct ℂ C] [TauCeti.StarCoalgebra ℂ C] {c : C} {ι : Type*}
    (rc : Coalgebra.Repr ℂ c ι) : Coalgebra.Repr ℂ (star c) ι :=
  ⟨rc.index, fun i ↦ star (rc.left i), fun i ↦ star (rc.right i),
    by rw [TauCeti.StarCoalgebra.comul_star, ← rc.eq, star_sum]; simp⟩

private noncomputable def reprToDeform {K : Type*} [Semiring K] [Bialgebra ℂ K]
    {σ : HopfAlgebra.TwoCocycle ℂ K} {x : K} {ι : Type*} (rx : Coalgebra.Repr ℂ x ι) :
    Coalgebra.Repr ℂ (HopfAlgebra.CocycleDeform.toDeform (σ := σ) x) ι :=
  ⟨rx.index, fun i ↦ .toDeform (rx.left i), fun i ↦ .toDeform (rx.right i), by
    symm; change TensorProduct.map (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap
      (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap (Coalgebra.comul x) = _
    rw [← rx.eq, map_sum]; rfl⟩
end StarHelpers

section StarStructure
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]

/-- Involution $*_D$ on `QuantumDouble P`, extending $(a, b)^* = (1_A, b^*)(a^*, 1_B)$
conjugate-linearly across $A \otimes_{\mathbb{C}} B$. -/
noncomputable instance QuantumDouble.instStar (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    Star (QuantumDouble P) where
  star x := TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun u v ↦ mkD P 1 v * mkD P u 1)
      (fun _ _ _ ↦ by rw [mkD_add_left, mul_add]) (fun _ _ _ ↦ by rw [mkD_smul_left, mul_smul_comm])
      (fun _ _ _ ↦ by rw [mkD_add_right, add_mul])
      (fun _ _ _ ↦ by rw [mkD_smul_right, smul_mul_assoc]))
    (star x.toTensor)

/-- Factored formula for $*_D$ on pure generators: $(a, b)^* = (1_A, b^*)(a^*, 1_B)$. -/
theorem star_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b : B) : star (mkD P a b) = mkD P 1 (star b) * mkD P (star a) 1 := by
  change TensorProduct.lift _ (star (a ⊗ₜ[ℂ] b)) = _
  rw [TensorProduct.star_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]

/-- Left embedding compatibility with $*_D$: $(a, 1_B)^* = (a^*, 1_B)$. -/
@[simp, grind =] theorem star_mkD_one (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (a : A) : star (mkD P a 1) = mkD P (star a) 1 := by
  rw [star_mkD, star_one, ← QuantumDouble.one_def P, one_mul]

/-- Right embedding compatibility with $*_D$: $(1_A, b)^* = (1_A, b^*)$. -/
@[simp, grind =] theorem star_one_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (b : B) : star (mkD P 1 b) = mkD P 1 (star b) := by
  rw [star_mkD, star_one, ← QuantumDouble.one_def P, mul_one]

/-- Sweedler expansion of $(a, b)^*$:
$(a, b)^* = \sum_{(a)(b)} \langle a^*_{(3)}, b^*_{(1)} \rangle
\langle a^*_{(1)}, (S_B b_{(3)})^* \rangle (a^*_{(2)}, b^*_{(2)})$. -/
theorem star_mkD_eq_sum [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    {a : A} {b : B} {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra : Coalgebra.Repr ℂ a ι) (ra₁ : ∀ i, Coalgebra.Repr ℂ (ra.left i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    star (mkD P a b) =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index, ∑ i ∈ ra.index, ∑ j ∈ (ra₁ i).index,
        (P (star (ra.right i)) (star ((rb₁ k).left l)) *
            P (star ((ra₁ i).left j)) (star (HopfAlgebra.antipode ℂ (rb.right k)))) •
          mkD P (star ((ra₁ i).right j)) (star ((rb₁ k).right l)) := by
  rw [star_mkD, mkD_mul_mkD_eq_sum P 1 1 (reprStar ra) (fun i ↦ reprStar (ra₁ i)) (reprStar rb)
    (fun k ↦ reprStar (rb₁ k))]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [reprStar, invAntipode_star, one_mul, mul_one, mul_comm]

private lemma star_add_aux (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (x y : QuantumDouble P) : star (x + y) = star x + star y := by
  change TensorProduct.lift _ (star (x.toTensor + y.toTensor)) =
    TensorProduct.lift _ (star x.toTensor) + TensorProduct.lift _ (star y.toTensor)
  rw [star_add, map_add]

private lemma star_smul_aux (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (c : ℂ) (x : QuantumDouble P) : star (c • x) = star c • star x := by
  change TensorProduct.lift _ (star (c • x.toTensor)) =
    star c • TensorProduct.lift _ (star x.toTensor)
  rw [star_smul, map_smul]

private lemma star_sum_aux (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    {ι : Type*} (s : Finset ι) (f : ι → QuantumDouble P) :
    star (∑ i ∈ s, f i) = ∑ i ∈ s, star (f i) := by
  change TensorProduct.lift _ (star (∑ i ∈ s, f i).toTensor) = _
  rw [QuantumDouble.toTensor_sum, star_sum, map_sum]; rfl

/-- Key cancellation identity for $*_D$: $((1_A, b)(a, 1_B))^* = (a^*, b^*)$. -/
theorem star_one_mkD_mul_mkD_one [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [hP : IsStarPairing P] (b : B) (a : A) :
    star (mkD P 1 b * mkD P a 1) = mkD P (star a) (star b) := by
  let σ := quantumDoubleCocycle P
  let e := (QuantumDouble.toCocycleDeformBialgEquiv P).toAlgEquiv
  have he_mkD (u : A) (v : B) :
      e (mkD P u v) = HopfAlgebra.CocycleDeform.toDeform (u ⊗ₜ[ℂ] Coalgebra.Coop.cop v) := rfl
  let ra := ℛ ℂ a; let ra₂ := fun i ↦ ℛ ℂ (ra.right i)
  let rb := ℛ ℂ b; let rb₁ := fun k ↦ ℛ ℂ (rb.left k)
  let x0 : HopfAlgebra.CocycleDeform σ := .toDeform (1 ⊗ₜ[ℂ] .cop (star b))
  let y0 : HopfAlgebra.CocycleDeform σ := .toDeform (star a ⊗ₜ[ℂ] (1 : Coalgebra.Coop B))
  have hinv := congrArg (HopfAlgebra.CocycleDeform.toDeform (σ := σ))
    ((HopfAlgebra.CocycleDeform.invCocycleBialgEquiv σ).map_mul (.toDeform x0) (.toDeform y0))
  change HopfAlgebra.CocycleDeform.deformedMulMap σ.invCocycle (x0 ⊗ₜ[ℂ] y0) =
    HopfAlgebra.CocycleDeform.toDeform
      (((1 : A) ⊗ₜ[ℂ] Coalgebra.Coop.cop (star b)) * (star a ⊗ₜ[ℂ] (1 : Coalgebra.Coop B))) at hinv
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    HopfAlgebra.CocycleDeform.deformedMulMap_tmul_repr σ.invCocycle
      (reprToDeform (σ := σ) ((reprOneK A).tmul (reprCopB (reprStar rb))))
      (fun p ↦ reprToDeform (σ := σ) ((reprOneK A).tmul (reprCopB (reprStar (rb₁ p.2)))))
      (reprToDeform (σ := σ) ((reprStar ra).tmul (reprOneK (Coalgebra.Coop B))))
      (fun q ↦ reprToDeform (σ := σ) ((reprStar (ra₂ q.1)).tmul (reprOneK (Coalgebra.Coop B))))]
    at hinv
  apply e.injective
  rw [mkD_mul_mkD_eq_sum' P 1 1 ra ra₂ rb rb₁, star_sum_aux, map_sum, he_mkD, ← hinv]
  simp only [star_sum_aux, star_smul_aux, map_sum, map_smul, star_mul, hP.star_pair_invAntipode,
    hP.star_pair, ← invAntipode_star, star_mkD, one_mul, mul_one, map_mul, he_mkD, reprToDeform,
    reprOneK, reprCopB, reprStar, Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
    Coalgebra.Repr.tmul_right, Finset.sum_product, Finset.sum_singleton, ← Coalgebra.Coop.cop_one,
    HopfAlgebra.TwoCocycle.invCocycle_tmul, HopfAlgebra.TwoCocycle.invCocycle_inv_tmul, σ,
    quantumDoubleCocycle_tmul, quantumDoubleCocycle_inv_tmul, Bialgebra.counit_one,
    ← Algebra.commutes _ (_ * _ : HopfAlgebra.CocycleDeform (quantumDoubleCocycle P)),
    ← Algebra.smul_def, smul_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by congr 1; exact mul_comm _ _

/-- Involutivity of $*_D$ on pure generators: $(a, b)^{**} = (a, b)$. -/
theorem star_star_mkD [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b : B) : star (star (mkD P a b)) = mkD P a b := by
  rw [star_mkD, star_one_mkD_mul_mkD_one, star_star, star_star]

/-- Involutivity of $*_D$ on all of `QuantumDouble P`. -/
theorem QuantumDouble.star_star [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (x : QuantumDouble P) : star (star x) = x := by
  induction x using QuantumDouble.induction_on with
  | tmul a b => exact star_star_mkD P a b
  | add _ _ hy hz => rw [star_add_aux, star_add_aux, hy, hz]

/-- `InvolutiveStar` instance on `QuantumDouble P`. -/
noncomputable instance QuantumDouble.instInvolutiveStar [TauCeti.StarCoalgebra ℂ A]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] : InvolutiveStar (QuantumDouble P) where
  star_involutive := QuantumDouble.star_star P

/-- `StarAddMonoid` instance on `QuantumDouble P`. -/
noncomputable instance QuantumDouble.instStarAddMonoid [TauCeti.StarCoalgebra ℂ A]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] : StarAddMonoid (QuantumDouble P) where
  star_add x y := by exact star_add_aux P x y

/-- `StarModule ℂ` instance on `QuantumDouble P`. -/
noncomputable instance QuantumDouble.instStarModule
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] : StarModule ℂ (QuantumDouble P) where
  star_smul c x := by exact star_smul_aux P c x

private lemma star_mkD_one_mul_mul_one_mkD [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (a : A) (z : QuantumDouble P) (b' : B) :
    star (mkD P a 1 * z * mkD P 1 b') = mkD P 1 (star b') * star z * mkD P (star a) 1 := by
  induction z using QuantumDouble.induction_on with
  | tmul u v =>
    rw [mkD_one_mul_mkD, mkD_mul_one_mkD, star_mkD, star_mul, star_mul,
      ← mkD_mul_one_mkD P 1 (star b') (star v), ← mkD_one_mul_mkD P (star u) (star a) 1,
      star_mkD]
    simp only [mul_assoc]
  | add _ _ hx hy => simp only [mul_add, add_mul, star_add, hx, hy]

/-- Pure-generator anti-multiplicativity of $*_D$: $((a, b)(a', b'))^* = (a', b')^* (a, b)^*$. -/
theorem star_mkD_mul_mkD [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b : B) (a' : A) (b' : B) :
    star (mkD P a b * mkD P a' b') = star (mkD P a' b') * star (mkD P a b) := by
  calc star (mkD P a b * mkD P a' b')
      = star (mkD P a 1 * (mkD P 1 b * mkD P a' 1) * mkD P 1 b') := by
        rw [← mkD_one_mul_one_mkD P a b, ← mkD_one_mul_one_mkD P a' b']; simp only [mul_assoc]
    _ = mkD P 1 (star b') * star (mkD P 1 b * mkD P a' 1) * mkD P (star a) 1 :=
        star_mkD_one_mul_mul_one_mkD P a _ b'
    _ = mkD P 1 (star b') * mkD P (star a') (star b) * mkD P (star a) 1 := by
        rw [star_one_mkD_mul_mkD_one]
    _ = (mkD P 1 (star b') * mkD P (star a') 1) * (mkD P 1 (star b) * mkD P (star a) 1) := by
        rw [← mkD_one_mul_one_mkD P (star a') (star b)]; simp only [mul_assoc]
    _ = star (mkD P a' b') * star (mkD P a b) := by rw [star_mkD, star_mkD]

/-- Left-unit generator anti-multiplicativity: $((1_A, b)(a', b'))^* = (a', b')^* (1_A, b)^*$. -/
theorem star_one_mkD_mul_mkD [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (b : B) (a' : A) (b' : B) :
    star (mkD P 1 b * mkD P a' b') = star (mkD P a' b') * star (mkD P 1 b) :=
  star_mkD_mul_mkD P 1 b a' b'

/-- Anti-multiplicativity of $*_D$ on all of `QuantumDouble P`. -/
theorem QuantumDouble.star_mul [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (x y : QuantumDouble P) : star (x * y) = star y * star x := by
  induction x using QuantumDouble.induction_on with
  | tmul a b =>
    induction y using QuantumDouble.induction_on with
    | tmul a' b' => exact star_mkD_mul_mkD P a b a' b'
    | add _ _ hy₁ hy₂ => simp only [mul_add, add_mul, star_add, hy₁, hy₂]
  | add _ _ hx₁ hx₂ => simp only [add_mul, mul_add, star_add, hx₁, hx₂]

/-- `StarRing` instance on `QuantumDouble P`. -/
noncomputable instance QuantumDouble.instStarRing [TauCeti.StarCoalgebra ℂ A]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] : StarRing (QuantumDouble P) where
  __ := QuantumDouble.instStarAddMonoid P; star_mul := QuantumDouble.star_mul P

/-- `QuantumDouble P` is a non-degenerate complex $*$-algebra under $*_D$. -/
theorem quantumDouble_nondegenerate_starAlgebra [TauCeti.StarCoalgebra ℂ A]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    (∀ x : QuantumDouble P, star (star x) = x) ∧
    (∀ x y : QuantumDouble P, star (x * y) = star y * star x) ∧
    (∀ (c : ℂ) (x : QuantumDouble P), star (c • x) = star c • star x) ∧
    (∀ x : QuantumDouble P, (∀ y : QuantumDouble P, x * y = 0) ↔ x = 0) ∧
    (∀ y : QuantumDouble P, (∀ x : QuantumDouble P, x * y = 0) ↔ y = 0) :=
  ⟨star_star, star_mul, star_smul, QuantumDouble.mul_left_eq_zero_iff P,
    QuantumDouble.mul_right_eq_zero_iff P⟩

/-- Canonical unital $*$-algebra embedding $i_A : A \hookrightarrow D(A, B)$ sending
$a \mapsto (a, 1_B)$. -/
noncomputable def QuantumDouble.inl (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : A →⋆ₐ[ℂ] QuantumDouble P where
  toFun a := mkD P a 1; map_one' := (QuantumDouble.one_def P).symm
  map_mul' a a' := (mkD_one_mul_mkD P a a' 1).symm; map_zero' := mkD_zero_left P 1
  map_add' a₁ a₂ := mkD_add_left P a₁ a₂ 1; map_star' a := (star_mkD_one P a).symm
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mkD_smul_left, QuantumDouble.algebraMap_apply]

/-- Evaluation of `QuantumDouble.inl`. -/
@[simp, grind =] theorem QuantumDouble.inl_apply
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) : QuantumDouble.inl P a = mkD P a 1 := by rfl

/-- Injectivity of the canonical embedding $i_A : A \to D(A, B)$. -/
theorem QuantumDouble.inl_injective (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : Function.Injective (QuantumDouble.inl P) := fun _ _ h ↦ by
  have hret : ∀ a : A, TensorProduct.rid ℂ A
      ((Coalgebra.counit (R := ℂ)).lTensor A (QuantumDouble.inl P a).toTensor) = a := fun _ ↦ by
    simp [Bialgebra.counit_one]
  simpa only [hret] using congrArg (fun x : QuantumDouble P ↦
    TensorProduct.rid ℂ A ((Coalgebra.counit (R := ℂ)).lTensor A x.toTensor)) h

/-- Canonical unital $*$-algebra embedding $i_B : B \hookrightarrow D(A, B)$ sending
$b \mapsto (1_A, b)$. -/
noncomputable def QuantumDouble.inr (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : B →⋆ₐ[ℂ] QuantumDouble P where
  toFun b := mkD P 1 b; map_one' := (QuantumDouble.one_def P).symm
  map_mul' b b' := (mkD_mul_one_mkD P 1 b b').symm; map_zero' := mkD_zero_right P 1
  map_add' b₁ b₂ := mkD_add_right P 1 b₁ b₂; map_star' b := (star_one_mkD P b).symm
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, mkD_smul_right, QuantumDouble.algebraMap_apply]

/-- Evaluation of `QuantumDouble.inr`. -/
@[simp, grind =] theorem QuantumDouble.inr_apply
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (b : B) : QuantumDouble.inr P b = mkD P 1 b := by rfl

/-- Injectivity of the canonical embedding $i_B : B \to D(A, B)$. -/
theorem QuantumDouble.inr_injective (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] : Function.Injective (QuantumDouble.inr P) := fun _ _ h ↦ by
  have hret : ∀ b : B, TensorProduct.lid ℂ B
      ((Coalgebra.counit (R := ℂ)).rTensor B (QuantumDouble.inr P b).toTensor) = b := fun _ ↦ by
    simp [Bialgebra.counit_one]
  simpa only [hret] using congrArg (fun x : QuantumDouble P ↦
    TensorProduct.lid ℂ B ((Coalgebra.counit (R := ℂ)).rTensor B x.toTensor)) h
end StarStructure

/-! ### 5. Structure Maps $\Delta_D, \varepsilon_D, S_D$ and Theorem 3.6 -/
section HopfStructure
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]

/-- Counit formula $\varepsilon_D(a, b) = \varepsilon_A(a) \varepsilon_B(b)$. -/
@[simp, grind =] theorem counit_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) (b : B) :
    Coalgebra.counit (R := ℂ) (mkD P a b) =
      Coalgebra.counit (R := ℂ) a * Coalgebra.counit (R := ℂ) b := by
  change Coalgebra.counit (R := ℂ) (a ⊗ₜ[ℂ] Coalgebra.Coop.cop b) = _
  rw [TensorProduct.counit_tmul]; simp [mul_comm]

/-- Coproduct formula $\Delta_D(a, b) = \sum_{(a)(b)} (a_{(1)}, b_{(2)}) \otimes
(a_{(2)}, b_{(1)})$ on `QuantumDouble P`. -/
theorem comul_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    {a : A} {b : B} {ι κ : Type*} (ra : Coalgebra.Repr ℂ a ι) (rb : Coalgebra.Repr ℂ b κ) :
    Coalgebra.comul (R := ℂ) (mkD P a b) =
      ∑ i ∈ ra.index, ∑ j ∈ rb.index,
        mkD P (ra.left i) (rb.right j) ⊗ₜ[ℂ] mkD P (ra.right i) (rb.left j) := by
  let eL := QuantumDouble.toCocycleDeformLinearEquiv P
  change TensorProduct.map eL.symm.toLinearMap eL.symm.toLinearMap
      (TensorProduct.map
        (HopfAlgebra.CocycleDeform.linearEquiv (quantumDoubleCocycle P)).symm.toLinearMap
        (HopfAlgebra.CocycleDeform.linearEquiv (quantumDoubleCocycle P)).symm.toLinearMap
        (Coalgebra.comul (a ⊗ₜ[ℂ] Coalgebra.Coop.cop b))) = _
  rw [← (ra.tmul (reprCopB rb)).eq, map_sum, map_sum]
  simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
    reprCopB, Finset.sum_product, TensorProduct.map_tmul]; rfl

private noncomputable def reprMkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    {a : A} {b : B} {ι κ : Type*} (ra : Coalgebra.Repr ℂ a ι) (rb : Coalgebra.Repr ℂ b κ) :
    Coalgebra.Repr ℂ (mkD P a b) (ι × κ) :=
  ⟨ra.index ×ˢ rb.index, fun p ↦ mkD P (ra.left p.1) (rb.right p.2),
    fun p ↦ mkD P (ra.right p.1) (rb.left p.2), by
      rw [comul_mkD_eq_sum P ra rb, Finset.sum_product]⟩

/-- Sweedler sum form of $\Delta_D(a, 1_B)$. -/
theorem comul_mkD_one_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    {a : A} {ι : Type*} (ra : Coalgebra.Repr ℂ a ι) : Coalgebra.comul (R := ℂ) (mkD P a 1) =
      ∑ i ∈ ra.index, mkD P (ra.left i) 1 ⊗ₜ[ℂ] mkD P (ra.right i) 1 := by
  simpa [reprOneK] using comul_mkD_eq_sum P ra (reprOneK B)

/-- Sweedler sum form of $\Delta_D(1_A, b)$. -/
theorem comul_one_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    {b : B} {κ : Type*} (rb : Coalgebra.Repr ℂ b κ) : Coalgebra.comul (R := ℂ) (mkD P 1 b) =
      ∑ j ∈ rb.index, mkD P 1 (rb.right j) ⊗ₜ[ℂ] mkD P 1 (rb.left j) := by
  simpa [reprOneK] using comul_mkD_eq_sum P (reprOneK A) rb

/-- Explicit antipode linear map $S_D : D(A, B) \to_{\mathbb{C}} D(A, B)$ sending
$(a, b) \mapsto (1_A, S_B^{-1} b)(S_A a, 1_B)$. -/
noncomputable def quantumDoubleAntipode (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    QuantumDouble P →ₗ[ℂ] QuantumDouble P :=
  (TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun a b ↦ mkD P 1 (invAntipode B b) * mkD P (HopfAlgebra.antipode ℂ a) 1)
    (fun _ _ _ ↦ by rw [map_add, mkD_add_left, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, mkD_smul_left, mul_smul_comm])
    (fun _ _ _ ↦ by rw [map_add, mkD_add_right, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, mkD_smul_right, smul_mul_assoc])) ∘ₗ
    (QuantumDouble.toTensorLinearEquiv P).toLinearMap

@[simp] private lemma quantumDoubleAntipode_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b : B) : quantumDoubleAntipode P (mkD P a b) =
      mkD P 1 (invAntipode B b) * mkD P (HopfAlgebra.antipode ℂ a) 1 := by rfl

/-- `HopfAlgebra ℂ` structure on `QuantumDouble P` with antipode `quantumDoubleAntipode P`. -/
noncomputable instance QuantumDouble.instHopfAlgebra (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] :
    HopfAlgebra ℂ (QuantumDouble P) :=
  HopfAlgebra.ofConvInverse (quantumDoubleAntipode P)
    (WithConv.ext <| QuantumDouble.linearMap_ext fun a b ↦ by
      rw [(reprMkD P (ℛ ℂ a) (ℛ ℂ b)).convMul_apply, LinearMap.convOne_apply]
      simp only [reprMkD, Finset.sum_product, quantumDoubleAntipode_mkD, LinearMap.id_apply,
        counit_mkD]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun j _ ↦ show _ =
          Coalgebra.counit (R := ℂ) a •
            mkD P 1 (invAntipode B ((ℛ ℂ b).right j) * (ℛ ℂ b).left j) by
        refine (Finset.sum_congr rfl fun i _ ↦ show _ =
            mkD P 1 (invAntipode B ((ℛ ℂ b).right j)) *
              mkD P (HopfAlgebra.antipode ℂ ((ℛ ℂ a).left i) * (ℛ ℂ a).right i)
                ((ℛ ℂ b).left j) by rw [mul_assoc, mkD_one_mul_mkD]).trans ?_
        rw [← Finset.mul_sum, ← mkD_sum_left, HopfAlgebra.sum_antipode_mul_eq_smul (ℛ ℂ a),
          mkD_smul_left, mul_smul_comm, mkD_mul_one_mkD]).trans ?_
      rw [← Finset.smul_sum, ← mkD_sum_right, sum_invAntipode_mul_left (ℛ ℂ b),
        Algebra.algebraMap_eq_smul_one, mkD_smul_right, smul_smul, QuantumDouble.algebraMap_apply])
    (WithConv.ext <| QuantumDouble.linearMap_ext fun a b ↦ by
      rw [(reprMkD P (ℛ ℂ a) (ℛ ℂ b)).convMul_apply, LinearMap.convOne_apply]
      simp only [reprMkD, Finset.sum_product, quantumDoubleAntipode_mkD, LinearMap.id_apply,
        counit_mkD]
      refine (Finset.sum_congr rfl fun i _ ↦ show _ =
          Coalgebra.counit (R := ℂ) b •
            mkD P ((ℛ ℂ a).left i * HopfAlgebra.antipode ℂ ((ℛ ℂ a).right i)) 1 by
        refine (Finset.sum_congr rfl fun j _ ↦ show _ =
            mkD P ((ℛ ℂ a).left i) ((ℛ ℂ b).right j * invAntipode B ((ℛ ℂ b).left j)) *
              mkD P (HopfAlgebra.antipode ℂ ((ℛ ℂ a).right i)) 1 by
          rw [← mul_assoc, mkD_mul_one_mkD]).trans ?_
        rw [← Finset.sum_mul, ← mkD_sum_right, sum_right_mul_invAntipode (ℛ ℂ b),
          Algebra.algebraMap_eq_smul_one, mkD_smul_right, smul_mul_assoc,
          mkD_one_mul_mkD]).trans ?_
      rw [← Finset.smul_sum, ← mkD_sum_left, HopfAlgebra.sum_mul_antipode_eq_smul (ℛ ℂ a),
        mkD_smul_left, smul_smul, mul_comm, QuantumDouble.algebraMap_apply])

/-- Factored antipode formula on `QuantumDouble P`: $S_D(a, b) = (1_A, S_B^{-1} b)(S_A a, 1_B)$. -/
theorem antipode_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) (b : B) :
    HopfAlgebra.antipode ℂ (mkD P a b) =
      mkD P 1 (invAntipode B b) * mkD P (HopfAlgebra.antipode ℂ a) 1 := by rfl

/-- Antipode on $i_A(A)$: $S_D(a, 1_B) = (S_A a, 1_B)$ (line 406 of `main.tex`). -/
@[simp, grind =] theorem antipode_mkD_one (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (a : A) :
    HopfAlgebra.antipode ℂ (mkD P a 1) = mkD P (HopfAlgebra.antipode ℂ a) 1 := by
  rw [antipode_mkD, invAntipode_one, ← QuantumDouble.one_def P, one_mul]

/-- Antipode on $i_B(B)$: $S_D(1_A, b) = (1_A, S_B^{-1} b)$. -/
@[simp, grind =] theorem antipode_one_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] (b : B) :
    HopfAlgebra.antipode ℂ (mkD P 1 b) = mkD P 1 (invAntipode B b) := by
  rw [antipode_mkD, HopfAlgebra.antipode_one, ← QuantumDouble.one_def P, mul_one]

private noncomputable def reprAntipodeA {a : A} {ι : Type*} (ra : Coalgebra.Repr ℂ a ι) :
    Coalgebra.Repr ℂ (HopfAlgebra.antipode ℂ a) ι :=
  ⟨ra.index, fun i ↦ HopfAlgebra.antipode ℂ (ra.right i),
    fun i ↦ HopfAlgebra.antipode ℂ (ra.left i),
    by rw [TauCeti.HopfAlgebra.antipode_comul_antidistrib_apply, ← ra.eq, map_sum, map_sum]; rfl⟩

/-- Explicit Sweedler expansion of $S_D(a, b)$ (repairing lines 382–383 of `main.tex`):
$S_D(a, b) = \sum_{(a)(b)} \langle a_{(1)}, b_{(3)} \rangle
\langle a_{(3)}, S_B^{-1}(b_{(1)}) \rangle (S_A a_{(2)}, S_B^{-1} b_{(2)})$. -/
theorem antipode_mkD_eq_sum (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [hP : IsStarPairing P]
    {a : A} {b : B} {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra : Coalgebra.Repr ℂ a ι) (ra₁ : ∀ i, Coalgebra.Repr ℂ (ra.left i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    HopfAlgebra.antipode ℂ (mkD P a b) =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index, ∑ i ∈ ra.index, ∑ j ∈ (ra₁ i).index,
        (P ((ra₁ i).left j) (rb.right k) * P (ra.right i) (invAntipode B ((rb₁ k).left l))) •
          mkD P (HopfAlgebra.antipode ℂ ((ra₁ i).right j)) (invAntipode B ((rb₁ k).right l)) := by
  let rb₂ := fun k ↦ ℛ ℂ (rb.right k)
  rw [antipode_mkD, mkD_mul_mkD_eq_sum' P 1 1 (reprAntipodeA ra)
    (fun i ↦ reprAntipodeA (ra₁ i)) (reprInvAntipode rb) (fun k ↦ reprInvAntipode (rb₂ k))]
  simp only [reprAntipodeA, reprInvAntipode, hP.pair_antipode, antipode_invAntipode,
    one_mul, mul_one]
  let ψ (x : B) : B ⊗[ℂ] B →ₗ[ℂ] QuantumDouble P :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ
      (fun y' z ↦ ∑ i ∈ ra.index, ∑ j ∈ (ra₁ i).index,
        (P ((ra₁ i).left j) z * P (ra.right i) (invAntipode B x)) •
          mkD P (HopfAlgebra.antipode ℂ ((ra₁ i).right j)) (invAntipode B y'))
      (fun _ _ _ ↦ by simp only [map_add, mkD_add_right, smul_add, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        simp only [map_smul, mkD_smul_right, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by simp only [map_add, add_mul, add_smul, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by
        simp only [map_smul, smul_eq_mul, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_assoc, mul_smul])
  let Φ : B ⊗[ℂ] (B ⊗[ℂ] B) →ₗ[ℂ] QuantumDouble P :=
    TensorProduct.lift <| LinearMap.mk₂ ℂ (fun x y ↦ ψ x y)
      (fun x₁ x₂ y ↦ LinearMap.congr_fun (show ψ (x₁ + x₂) = ψ x₁ + ψ x₂ from
        TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.add_apply, ψ, TensorProduct.lift.tmul, LinearMap.mk₂_apply, map_add,
            mul_add, add_smul, Finset.sum_add_distrib]) y)
      (fun c x y ↦ LinearMap.congr_fun (show ψ (c • x) = c • ψ x from
        TensorProduct.ext' fun _ _ ↦ by
          simp only [LinearMap.smul_apply, ψ, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
            map_smul, smul_eq_mul, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [mul_left_comm, mul_smul]) y)
      (fun x y₁ y₂ ↦ map_add (ψ x) y₁ y₂) (fun c x y ↦ map_smul (ψ x) c y)
  have hco := congrArg Φ (Coalgebra.sum_tmul_tmul_eq rb rb₁ rb₂)
  simp only [Φ, ψ, map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at hco
  refine Eq.trans ?_ hco.symm
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- Specialization of `antipode_mkD` when `B` has an involutive Kac-type antipode (`S_B² = id`),
matching line 409 of `main.tex`: $S_D(a, b) = (1_A, S_B b)(S_A a, 1_B)$. -/
theorem antipode_mkD_of_isKacAntipode (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (hKB : HopfAlgebra.IsKacAntipode ℂ B) (a : A) (b : B) :
    HopfAlgebra.antipode ℂ (mkD P a b) =
      mkD P 1 (HopfAlgebra.antipode ℂ b) * mkD P (HopfAlgebra.antipode ℂ a) 1 := by
  rw [antipode_mkD, invAntipode_eq_antipode_of_isKacAntipode hKB]

/-- Specialization of `antipode_mkD_eq_sum` when `B` has an involutive Kac-type antipode. -/
theorem antipode_mkD_eq_sum_of_isKacAntipode (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (hKB : HopfAlgebra.IsKacAntipode ℂ B)
    {a : A} {b : B} {ι : Type*} {κ : ι → Type*} {μ : Type*} {ν : μ → Type*}
    (ra : Coalgebra.Repr ℂ a ι) (ra₁ : ∀ i, Coalgebra.Repr ℂ (ra.left i) (κ i))
    (rb : Coalgebra.Repr ℂ b μ) (rb₁ : ∀ k, Coalgebra.Repr ℂ (rb.left k) (ν k)) :
    HopfAlgebra.antipode ℂ (mkD P a b) =
      ∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index, ∑ i ∈ ra.index, ∑ j ∈ (ra₁ i).index,
        (P ((ra₁ i).left j) (rb.right k) *
            P (ra.right i) (HopfAlgebra.antipode ℂ ((rb₁ k).left l))) •
          mkD P (HopfAlgebra.antipode ℂ ((ra₁ i).right j))
            (HopfAlgebra.antipode ℂ ((rb₁ k).right l)) := by
  simpa only [invAntipode_eq_antipode_of_isKacAntipode hKB] using
    antipode_mkD_eq_sum P ra ra₁ rb rb₁
end HopfStructure

section HopfStarStructure
variable {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [HopfAlgebra ℂ B] [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B]

/-- Comultiplication on $i_A(A)$: $\Delta_D(a, 1_B) = (i_A \otimes i_A)(\Delta_A a)$. -/
@[simp, grind =] theorem comul_mkD_one (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (a : A) : Coalgebra.comul (R := ℂ) (mkD P a 1) =
      TensorProduct.map (QuantumDouble.inl P).toLinearMap (QuantumDouble.inl P).toLinearMap
        (Coalgebra.comul a) := by
  rw [comul_mkD_one_eq_sum P (ℛ ℂ a), ← (ℛ ℂ a).eq, map_sum]; simp

/-- Comultiplication on $i_B(B)$:
$\Delta_D(1_A, b) = (i_B \otimes i_B)(\Delta_B^{\mathrm{op}} b)$. -/
@[simp, grind =] theorem comul_one_mkD (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (b : B) : Coalgebra.comul (R := ℂ) (mkD P 1 b) =
      TensorProduct.map (QuantumDouble.inr P).toLinearMap (QuantumDouble.inr P).toLinearMap
        (TensorProduct.comm ℂ B B (Coalgebra.comul b)) := by
  rw [comul_one_mkD_eq_sum P (ℛ ℂ b), ← (ℛ ℂ b).eq, map_sum, map_sum]; simp

/-- Star of the antipode on pure generators:
$(S_D(a, b))^* = ((S_A a)^*, (S_B^{-1} b)^*)$. -/
theorem star_antipode_mkD [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (a : A) (b : B) : star (HopfAlgebra.antipode ℂ (mkD P a b)) =
      mkD P (star (HopfAlgebra.antipode ℂ a)) (star (invAntipode B b)) := by
  rw [antipode_mkD, star_mul, star_mkD_one, star_one_mkD, mkD_one_mul_one_mkD]

/-- Specialization of `star_antipode_mkD` under a Kac-type antipode on `B`:
$(S_D(a, b))^* = ((S_A a)^*, (S_B b)^*)$. -/
theorem star_antipode_mkD_of_isKacAntipode [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] (hKB : HopfAlgebra.IsKacAntipode ℂ B) (a : A) (b : B) :
    star (HopfAlgebra.antipode ℂ (mkD P a b)) =
      mkD P (star (HopfAlgebra.antipode ℂ a)) (star (HopfAlgebra.antipode ℂ b)) := by
  rw [star_antipode_mkD, invAntipode_eq_antipode_of_isKacAntipode hKB]

/-- `TauCeti.StarCoalgebra ℂ` instance on `QuantumDouble P`. -/
noncomputable instance QuantumDouble.instStarCoalgebra [TauCeti.StarCoalgebra ℂ A]
    (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P] : TauCeti.StarCoalgebra ℂ (QuantumDouble P) where
  comul_star x := by
    induction x using QuantumDouble.induction_on with
    | tmul a b =>
      rw [star_mkD, Bialgebra.comul_mul, comul_one_mkD_eq_sum P (reprStar (ℛ ℂ b)),
        comul_mkD_one_eq_sum P (reprStar (ℛ ℂ a)), comul_mkD_eq_sum P (ℛ ℂ a) (ℛ ℂ b),
        Finset.sum_mul]
      simp only [reprStar, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, ← star_mkD,
        star_sum, TensorProduct.star_tmul]
      exact Finset.sum_comm
    | add _ _ hy hz => simp only [star_add, map_add, hy, hz]

/-- `QuantumDouble P` is a complex Hopf $*$-algebra (`Δ_D(x*) = Δ_D(x)*`, `ε_D(x*) = (ε_D x)*`,
and `S_D(S_D(x)*)* = x`). -/
theorem quantumDouble_hopfStarAlgebra [TauCeti.StarCoalgebra ℂ A] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ)
    [IsStarPairing P] :
    (∀ x : QuantumDouble P,
      Coalgebra.comul (R := ℂ) (star x) = star (Coalgebra.comul (R := ℂ) x)) ∧
    (∀ x : QuantumDouble P,
      Coalgebra.counit (R := ℂ) (star x) = star (Coalgebra.counit (R := ℂ) x)) ∧
    (∀ x : QuantumDouble P,
      star (HopfAlgebra.antipode ℂ (star (HopfAlgebra.antipode ℂ x))) = x) :=
  ⟨TauCeti.StarCoalgebra.comul_star, TauCeti.StarCoalgebra.counit_star,
    TauCeti.HopfAlgebra.star_antipode_star_antipode⟩
end HopfStarStructure

/-- Whenever both `A` and `B` have involutive Kac-type antipodes (`S² = id`, as holds for all
finite Hopf $C^*$-algebras), `QuantumDouble P` also has an involutive Kac-type antipode. -/
theorem QuantumDouble.isKacAntipode {A B : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    [StarModule ℂ A] [TauCeti.StarCoalgebra ℂ A] [Ring B] [StarRing B] [HopfAlgebra ℂ B]
    [StarModule ℂ B] [TauCeti.StarCoalgebra ℂ B] (P : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) [IsStarPairing P]
    (hKA : HopfAlgebra.IsKacAntipode ℂ A) (hKB : HopfAlgebra.IsKacAntipode ℂ B) :
    HopfAlgebra.IsKacAntipode ℂ (QuantumDouble P) := by
  have hAS (a : A) : HopfAlgebra.antipode ℂ (star a) = star (HopfAlgebra.antipode ℂ a) := by
    rw [← invAntipode_eq_antipode_of_isKacAntipode hKA, invAntipode_star]
  have hBS (b : B) : HopfAlgebra.antipode ℂ (star b) = star (HopfAlgebra.antipode ℂ b) := by
    rw [← invAntipode_eq_antipode_of_isKacAntipode hKB, invAntipode_star]
  have hDS (x : QuantumDouble P) :
      HopfAlgebra.antipode ℂ (star x) = star (HopfAlgebra.antipode ℂ x) := by
    induction x using QuantumDouble.induction_on with
    | tmul a b =>
      rw [star_mkD, HopfAlgebra.antipode_mul_antidistrib, antipode_mkD_one, antipode_one_mkD,
        invAntipode_eq_antipode_of_isKacAntipode hKB, mkD_one_mul_one_mkD,
        star_antipode_mkD_of_isKacAntipode P hKB, hAS, hBS]
    | add _ _ hy hz => simp only [star_add, map_add, hy, hz]
  intro x
  calc HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ x)
      = HopfAlgebra.antipode ℂ (star (star (HopfAlgebra.antipode ℂ x))) := by rw [star_star]
    _ = star (HopfAlgebra.antipode ℂ (star (HopfAlgebra.antipode ℂ x))) := hDS _
    _ = x := TauCeti.HopfAlgebra.star_antipode_star_antipode x

/-! ### 6. Concrete Ground Non-Vacuity Witness -/

/-- Ground non-vacuity check: for the non-degenerate pairing `LinearMap.mul ℂ ℂ` on `ℂ`, the
quantum double `QuantumDouble (LinearMap.mul ℂ ℂ)` is a nontrivial finite-dimensional complex
Hopf $*$-algebra with involutive Kac-type antipode. -/
theorem quantumDouble_mul_complex_nontrivial :
    let _ : TauCeti.StarCoalgebra ℂ ℂ := ⟨fun c ↦ by simp [CommSemiring.comul_apply]⟩
    let _ : IsStarPairing (LinearMap.mul ℂ ℂ) :=
      isNondegenerateStarPairing_mul_complex.isStarPairing
    Nontrivial (QuantumDouble (LinearMap.mul ℂ ℂ)) ∧
      FiniteDimensional ℂ (QuantumDouble (LinearMap.mul ℂ ℂ)) ∧
      HopfAlgebra.IsKacAntipode ℂ (QuantumDouble (LinearMap.mul ℂ ℂ)) := by
  let _ : TauCeti.StarCoalgebra ℂ ℂ := ⟨fun c ↦ by simp [CommSemiring.comul_apply]⟩
  let _ : IsStarPairing (LinearMap.mul ℂ ℂ) :=
    isNondegenerateStarPairing_mul_complex.isStarPairing
  exact ⟨inferInstance, inferInstance, QuantumDouble.isKacAntipode (LinearMap.mul ℂ ℂ)
    (HopfAlgebra.IsKacAntipode.of_commSemiring ℂ ℂ)
    (HopfAlgebra.IsKacAntipode.of_commSemiring ℂ ℂ)⟩

end Papers.arxiv_0908_1046
