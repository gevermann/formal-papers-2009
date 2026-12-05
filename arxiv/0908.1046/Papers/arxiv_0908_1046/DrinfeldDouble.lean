module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_0908_1046.PairingDual
public import Papers.arxiv_0908_1046.QuantumDoubleCStar

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Drinfeld's Quantum Double and Group-Algebra Benchmark

Specialization of the paired quantum double construction $D(A, B)$ to Drinfeld's quantum double
$D(H) = D(H, H')$ of any finite Hopf $C^*$-algebra $H$ and its convolution dual $H'$ (Example 3.10
of Ming Liu, Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum Double of Finite Hopf
C*-Algebras*, `arXiv:0908.1046v1`), together with explicit group-algebra conjugation formulas in
$D(\mathbb{C}[G])$ and a $36$-dimensional non-commutative, non-cocommutative finite Hopf
$C^*$-algebra benchmark on $D(\mathbb{C}[S_3])$.

## Main declarations

* `Papers.arxiv_0908_1046.instIsStarPairingCanonicalDual`,
  `Papers.arxiv_0908_1046.instIsNondegenerateStarPairingCanonicalDual`,
  `Papers.arxiv_0908_1046.DrinfeldDouble`,
  `Papers.arxiv_0908_1046.DrinfeldDouble.finrank_eq`,
  `Papers.arxiv_0908_1046.finiteHaarState_convolutionDual_eq`,
  `Papers.arxiv_0908_1046.DrinfeldDouble.finiteHaarState_mkD`,
  `Papers.arxiv_0908_1046.drinfeldDouble_finiteHopfCStarAlgebra`: Drinfeld's quantum double
  $D(H)$ of a finite Hopf $C^*$-algebra $H$ with product Haar state $h \otimes h'$ and isometric
  canonical embeddings.
* `Papers.arxiv_0908_1046.dualBasisElem`,
  `Papers.arxiv_0908_1046.dualBasisElem_mul`,
  `Papers.arxiv_0908_1046.comul_dualBasisElem`,
  `Papers.arxiv_0908_1046.mkD_one_dualBasisElem_mul_mkD_single_one`,
  `Papers.arxiv_0908_1046.mkD_single_dualBasisElem_mul`,
  `Papers.arxiv_0908_1046.drinfeldDouble_permFin3_benchmark`: coordinate basis of
  $(\mathbb{C}[G])^*$, conjugation cross-relations in $D(\mathbb{C}[G])$, and $36$-dimensional
  benchmark on $D(\mathbb{C}[S_3])$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0908.1046v1`), Section 3:

* Example 3.10 (lines 484–491):
  `Papers.arxiv_0908_1046.instIsStarPairingCanonicalDual`,
  `Papers.arxiv_0908_1046.instIsNondegenerateStarPairingCanonicalDual`,
  `Papers.arxiv_0908_1046.DrinfeldDouble`,
  `Papers.arxiv_0908_1046.DrinfeldDouble.finrank_eq`,
  `Papers.arxiv_0908_1046.finiteHaarState_convolutionDual_eq`,
  `Papers.arxiv_0908_1046.DrinfeldDouble.finiteHaarState_mkD`,
  `Papers.arxiv_0908_1046.drinfeldDouble_finiteHopfCStarAlgebra`,
  `Papers.arxiv_0908_1046.dualBasisElem`,
  `Papers.arxiv_0908_1046.mkD_one_dualBasisElem_mul_mkD_single_one`,
  `Papers.arxiv_0908_1046.mkD_single_dualBasisElem_mul`,
  `Papers.arxiv_0908_1046.drinfeldDouble_permFin3_benchmark`.

## Formalization Notes

None (Section 3 statement-discrepancy counterexamples are formalized in
`Papers.arxiv_0908_1046.ErrataCounterexamples`).
-/

public section

namespace Papers.arxiv_0908_1046

open scoped Papers.arxiv_0908_1046 ComplexOrder TensorProduct Coalgebra MonoidAlgebra

/-! ### 1. Drinfeld's Quantum Double of a Finite Hopf $C^*$-Algebra -/

section DrinfeldDouble

/-- Scoped `IsStarPairing` instance for `canonicalDualPairing H` between a finite-dimensional
complex Hopf $*$-algebra `H` and `TauCeti.ConvolutionDual ℂ H`. -/
scoped instance instIsStarPairingCanonicalDual (H : Type*) [Ring H] [StarRing H]
    [HopfAlgebra ℂ H] [StarModule ℂ H] [TauCeti.StarCoalgebra ℂ H] [FiniteDimensional ℂ H] :
    IsStarPairing (canonicalDualPairing H) :=
  isStarPairing_canonicalDualPairing H fun _ _ ↦ rfl

/-- Scoped `IsNondegenerateStarPairing` instance for `canonicalDualPairing H` between a
finite-dimensional complex Hopf $*$-algebra `H` and `TauCeti.ConvolutionDual ℂ H`. -/
scoped instance instIsNondegenerateStarPairingCanonicalDual (H : Type*) [Ring H] [StarRing H]
    [HopfAlgebra ℂ H] [StarModule ℂ H] [TauCeti.StarCoalgebra ℂ H] [FiniteDimensional ℂ H] :
    IsNondegenerateStarPairing (canonicalDualPairing H) :=
  isNondegenerateStarPairing_canonicalDualPairing H fun _ _ ↦ rfl

/-- Drinfeld's quantum double $D(H) := D(H, H')$ of a complex vector space `H` paired with its
convolution dual `TauCeti.ConvolutionDual ℂ H` via `canonicalDualPairing H`. -/
abbrev DrinfeldDouble (H : Type*) [AddCommMonoid H] [Module ℂ H] :=
  QuantumDouble (canonicalDualPairing H)

/-- Vector-space dimension of `DrinfeldDouble H`:
`finrank ℂ (DrinfeldDouble H) = finrank ℂ H * finrank ℂ H`. -/
theorem DrinfeldDouble.finrank_eq (H : Type*) [AddCommGroup H] [Module ℂ H] :
    Module.finrank ℂ (DrinfeldDouble H) = Module.finrank ℂ H * Module.finrank ℂ H := by
  have hdual : Module.finrank ℂ (TauCeti.ConvolutionDual ℂ H) = Module.finrank ℂ H :=
    (WithConv.linearEquiv ℂ (Module.Dual ℂ H)).finrank_eq.trans Subspace.dual_finrank_eq
  rw [(QuantumDouble.toTensorLinearEquiv (canonicalDualPairing H)).finrank_eq,
    Module.finrank_tensorProduct, hdual]

section FiniteHopfCStar

variable (H : Type*) [NormedRing H] [StarRing H] [CompleteSpace H] [CStarRing H]
  [HopfAlgebra ℂ H] [StarModule ℂ H] [IsBoundedSMul ℂ H] [TauCeti.StarCoalgebra ℂ H]
  [FiniteDimensional ℂ H]

/-- On `TauCeti.ConvolutionDual ℂ H`, Van Daele's canonical Haar state coincides with
`dualHaarState H`. -/
theorem finiteHaarState_convolutionDual_eq :
    HopfAlgebra.finiteHaarState (TauCeti.ConvolutionDual ℂ H) = dualHaarState H :=
  (HopfAlgebra.finiteHaarState_isHaarState (TauCeti.ConvolutionDual ℂ H)).eq
    (dualHaarState_isHaarState H)

/-- On `DrinfeldDouble H`, Van Daele's canonical Haar state evaluates on pure generators
`mkD (canonicalDualPairing H) a μ` as the product `finiteHaarState H a * dualHaarState H μ`. -/
theorem DrinfeldDouble.finiteHaarState_mkD (a : H) (μ : TauCeti.ConvolutionDual ℂ H) :
    HopfAlgebra.finiteHaarState (DrinfeldDouble H) (mkD (canonicalDualPairing H) a μ) =
      HopfAlgebra.finiteHaarState H a * dualHaarState H μ := by
  rw [QuantumDouble.finiteHaarState_eq, quantumDoubleHaarState_mkD,
    finiteHaarState_convolutionDual_eq]

/-- For any finite Hopf $C^*$-algebra `H`, Drinfeld's quantum double `DrinfeldDouble H` is a finite
Hopf $C^*$-algebra with involutive antipode, isometric canonical embeddings of `H` and
`TauCeti.ConvolutionDual ℂ H`, and invariant Haar state factoring on pure generators as
`finiteHaarState H a * dualHaarState H μ`. -/
theorem drinfeldDouble_finiteHopfCStarAlgebra :
    FiniteDimensional ℂ (DrinfeldDouble H) ∧
      HopfAlgebra.IsKacAntipode ℂ (DrinfeldDouble H) ∧
      HopfAlgebra.HasHaarState (DrinfeldDouble H) ∧
      HopfAlgebra.finiteHaarState (DrinfeldDouble H) =
        quantumDoubleHaarState (canonicalDualPairing H) ∧
      (∀ (a : H) (μ : TauCeti.ConvolutionDual ℂ H),
        HopfAlgebra.finiteHaarState (DrinfeldDouble H) (mkD (canonicalDualPairing H) a μ) =
          HopfAlgebra.finiteHaarState H a * dualHaarState H μ) ∧
      Isometry (QuantumDouble.inl (canonicalDualPairing H)) ∧
      Isometry (QuantumDouble.inr (canonicalDualPairing H)) :=
  ⟨inferInstance,
    HopfAlgebra.isKacAntipode_of_finiteHopfCStar (DrinfeldDouble H),
    HopfAlgebra.hasHaarState_of_finiteHopfCStar (DrinfeldDouble H),
    QuantumDouble.finiteHaarState_eq (canonicalDualPairing H),
    DrinfeldDouble.finiteHaarState_mkD H,
    QuantumDouble.isometry_inl (canonicalDualPairing H),
    QuantumDouble.isometry_inr (canonicalDualPairing H)⟩

end FiniteHopfCStar

end DrinfeldDouble

/-! ### 2. Group-Algebra Drinfeld Double $D(\mathbb{C}[G])$ and $D(\mathbb{C}[S_3])$ Benchmark -/

section GroupDrinfeldDouble

private lemma convolutionDual_monoidAlgebra_ext {G : Type*}
    {μ ν : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G)}
    (h : ∀ x : G, μ.ofConv (MonoidAlgebra.single x 1) = ν.ofConv (MonoidAlgebra.single x 1)) :
    μ = ν :=
  WithConv.ofConv_injective <| (MonoidAlgebra.basis G ℂ).ext fun x ↦ by
    simpa only [MonoidAlgebra.basis_apply] using h x

private noncomputable def reprSingle {G : Type*} (g : G) :
    Coalgebra.Repr ℂ (MonoidAlgebra.single g (1 : ℂ)) Unit :=
  ⟨{()}, fun _ ↦ MonoidAlgebra.single g 1, fun _ ↦ MonoidAlgebra.single g 1, by simp⟩

/-- Coordinate indicator functional $\delta_h$ in `TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G)`
extracting the coefficient at `h : G`. -/
noncomputable def dualBasisElem (G : Type*) (h : G) :
    TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G) :=
  WithConv.toConv ((MonoidAlgebra.basis G ℂ).coord h)

/-- Definitional unfolding of `dualBasisElem`. -/
theorem dualBasisElem_def (G : Type*) (h : G) :
    dualBasisElem G h = WithConv.toConv ((MonoidAlgebra.basis G ℂ).coord h) := by
  rfl

@[simp, grind =]
theorem dualBasisElem_ofConv_apply (G : Type*) (h : G) (a : MonoidAlgebra ℂ G) :
    (dualBasisElem G h).ofConv a = a.coeff h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [dualBasisElem_def]
  | add x y hx hy => simp [hx, hy]
  | single g c =>
      classical
      have hbas : MonoidAlgebra.single g c = c • MonoidAlgebra.basis G ℂ g := by simp
      conv_lhs =>
        rw [dualBasisElem_def, WithConv.ofConv_toConv, hbas, map_smul, Module.Basis.coord_apply,
          Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply]
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> ring

@[simp, grind =]
theorem dualBasisElem_eq_iff {G : Type*} {h₁ h₂ : G} :
    dualBasisElem G h₁ = dualBasisElem G h₂ ↔ h₁ = h₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  classical
  by_cases h12 : h₁ = h₂
  · exact h12
  · have h1 := congrArg (fun μ ↦ μ.ofConv (MonoidAlgebra.single h₁ 1)) heq
    simp [MonoidAlgebra.coeff_single, h12] at h1

theorem dualBasisElem_ne_zero {G : Type*} (h : G) : dualBasisElem G h ≠ 0 := by
  intro h0
  have h1 := congrArg (fun μ ↦ μ.ofConv (MonoidAlgebra.single h 1)) h0
  simp [MonoidAlgebra.coeff_single] at h1

theorem dualBasisElem_mul {G : Type*} (h₁ h₂ : G) [Decidable (h₁ = h₂)] :
    dualBasisElem G h₁ * dualBasisElem G h₂ = if h₁ = h₂ then dualBasisElem G h₁ else 0 := by
  apply convolutionDual_monoidAlgebra_ext
  intro x
  classical
  rw [(reprSingle x).convMul_apply]
  simp only [reprSingle, Finset.sum_singleton, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h1 <;> simp_all

@[simp, grind =]
theorem dualBasisElem_mul_self {G : Type*} (h : G) :
    dualBasisElem G h * dualBasisElem G h = dualBasisElem G h := by
  classical
  simp [dualBasisElem_mul]

section GroupOps

variable {G : Type*} [Group G]

@[simp, grind =]
theorem star_dualBasisElem (h : G) : star (dualBasisElem G h) = dualBasisElem G h := by
  apply convolutionDual_monoidAlgebra_ext
  intro x
  classical
  rw [star_convolutionDual_ofConv_apply, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one,
    MonoidAlgebra.star_single_group, inv_inv, star_one, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> simp

@[simp, grind =]
theorem antipode_dualBasisElem [Finite G] (h : G) :
    HopfAlgebra.antipode ℂ (dualBasisElem G h) = dualBasisElem G h⁻¹ := by
  apply convolutionDual_monoidAlgebra_ext
  intro x
  classical
  rw [TauCeti.ConvolutionDual.antipode_apply, MonoidAlgebra.antipode_single,
    HopfAlgebra.antipode_one, dualBasisElem_ofConv_apply, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply, inv_eq_iff_eq_inv]

@[simp, grind =]
theorem invAntipode_dualBasisElem [Finite G] (h : G) :
    invAntipode (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G)) (dualBasisElem G h) =
      dualBasisElem G h⁻¹ := by
  rw [invAntipode_eq_antipode_of_isKacAntipode
    (HopfAlgebra.isKacAntipode_of_finiteHopfCStar _), antipode_dualBasisElem]

theorem counit_dualBasisElem [Finite G] (h : G) [Decidable (h = 1)] :
    Coalgebra.counit (R := ℂ) (dualBasisElem G h) = if h = 1 then 1 else 0 := by
  classical
  rw [TauCeti.ConvolutionDual.counit_apply, MonoidAlgebra.one_def, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hh : h = 1
  · subst hh; simp
  · simp [hh, Ne.symm hh]

/-- Explicit coproduct of `dualBasisElem G h` over any finite group `G`:
`Δ(δ_h) = ∑ u, δ_u ⊗ δ_{u⁻¹ * h}`. -/
theorem comul_dualBasisElem [Fintype G] (h : G) :
    Coalgebra.comul (R := ℂ) (dualBasisElem G h) =
      ∑ u : G, dualBasisElem G u ⊗ₜ[ℂ] dualBasisElem G (u⁻¹ * h) := by
  classical
  apply (TauCeti.ConvolutionDual.dualDistribEquiv ℂ (MonoidAlgebra ℂ G)).injective
  refine (MonoidAlgebra.basis G ℂ).tensorProduct (MonoidAlgebra.basis G ℂ) |>.ext fun p ↦ ?_
  rcases p with ⟨x, y⟩
  simp only [Module.Basis.tensorProduct_apply, MonoidAlgebra.basis_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_comul_apply, MonoidAlgebra.single_mul_single,
    one_mul, map_sum, LinearMap.sum_apply,
    TauCeti.ConvolutionDual.dualDistribEquiv_tmul_apply, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hsum : (∑ u : G, (if x = u then (1 : ℂ) else 0) * if y = u⁻¹ * h then 1 else 0) =
      if y = x⁻¹ * h then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hux
      simp [Ne.symm hux]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  rw [hsum]
  have heq : (x * y = h) ↔ (y = x⁻¹ * h) := ⟨fun hxy ↦ by rw [← hxy, inv_mul_cancel_left],
    fun hy ↦ by rw [hy, mul_inv_cancel_left]⟩
  by_cases hxy : x * y = h
  · rw [ite_eq_left hxy, ite_eq_left (heq.mp hxy)]
  · rw [ite_eq_right hxy, ite_eq_right (mt heq.mpr hxy)]

/-- Conjugation cross-relation in `DrinfeldDouble (MonoidAlgebra ℂ G)`:
`(1, δ_h) * (g, 1) = (g, δ_{g⁻¹ * h * g})`. -/
theorem mkD_one_dualBasisElem_mul_mkD_single_one [Finite G] (h g : G) :
    let P := canonicalDualPairing (MonoidAlgebra ℂ G)
    mkD P 1 (dualBasisElem G h) * mkD P (MonoidAlgebra.single g 1) 1 =
      mkD P (MonoidAlgebra.single g 1) (dualBasisElem G (g⁻¹ * h * g)) := by
  intro P
  let B := TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ G)
  let hP : IsStarPairing P := inferInstance
  let b := dualBasisElem G h
  let rb := ℛ ℂ b
  let rb₁ := fun k ↦ ℛ ℂ (rb.left k)
  rw [mkD_mul_mkD_eq_sum' P 1 1 (reprSingle g) (fun _ ↦ reprSingle g) rb rb₁]
  simp only [reprSingle, Finset.sum_singleton, one_mul, mul_one, ← mkD_smul_right,
    ← mkD_sum_right]
  congr 1
  apply convolutionDual_monoidAlgebra_ext
  intro x
  classical
  have hP_eval (μ : B) (y : G) : μ.ofConv (MonoidAlgebra.single y 1) =
      P (MonoidAlgebra.single y 1) μ := (canonicalDualPairing_apply _ _).symm
  rw [WithConv.ofConv_sum, LinearMap.sum_apply]
  have hinner (k : _) :
      (∑ l ∈ (rb₁ k).index,
        ((P (MonoidAlgebra.single g 1) (invAntipode B (rb.right k)) *
            P (MonoidAlgebra.single g 1) ((rb₁ k).left l)) • ((rb₁ k).right l)).ofConv
          (MonoidAlgebra.single x 1)) =
        P (MonoidAlgebra.single (g * x) 1) (rb.left k) *
          P (MonoidAlgebra.single g⁻¹ 1) (rb.right k) := by
    have hS : P (MonoidAlgebra.single g 1) (invAntipode B (rb.right k)) =
        P (MonoidAlgebra.single g⁻¹ 1) (rb.right k) := by
      rw [invAntipode_eq_antipode_of_isKacAntipode
        (HopfAlgebra.isKacAntipode_of_finiteHopfCStar B),
        ← hP.pair_antipode, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one]
    calc ∑ l ∈ (rb₁ k).index,
          ((P (MonoidAlgebra.single g 1) (invAntipode B (rb.right k)) *
              P (MonoidAlgebra.single g 1) ((rb₁ k).left l)) • ((rb₁ k).right l)).ofConv
            (MonoidAlgebra.single x 1)
        = P (MonoidAlgebra.single g⁻¹ 1) (rb.right k) *
            ∑ l ∈ (rb₁ k).index, P (MonoidAlgebra.single g 1) ((rb₁ k).left l) *
              P (MonoidAlgebra.single x 1) ((rb₁ k).right l) := by
            rw [hS, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [WithConv.ofConv_smul, LinearMap.smul_apply, smul_eq_mul, hP_eval, mul_assoc]
      _ = P (MonoidAlgebra.single (g * x) 1) (rb.left k) *
            P (MonoidAlgebra.single g⁻¹ 1) (rb.right k) := by
            rw [← hP.pair_mul_left_eq_sum (MonoidAlgebra.single g 1) (MonoidAlgebra.single x 1)
              (rb₁ k), MonoidAlgebra.single_mul_single, one_mul, mul_comm]
  have hsum : (∑ k ∈ rb.index, ∑ l ∈ (rb₁ k).index,
        ((P (MonoidAlgebra.single g 1) (invAntipode B (rb.right k)) *
            P (MonoidAlgebra.single g 1) ((rb₁ k).left l)) • ((rb₁ k).right l)).ofConv
          (MonoidAlgebra.single x 1)) =
      P (MonoidAlgebra.single (g * x * g⁻¹) 1) b := by
    calc _ = ∑ k ∈ rb.index, P (MonoidAlgebra.single (g * x) 1) (rb.left k) *
              P (MonoidAlgebra.single g⁻¹ 1) (rb.right k) :=
            Finset.sum_congr rfl fun k _ ↦ hinner k
      _ = P (MonoidAlgebra.single (g * x * g⁻¹) 1) b := by
            rw [← hP.pair_mul_left_eq_sum (MonoidAlgebra.single (g * x) 1)
              (MonoidAlgebra.single g⁻¹ 1) rb, MonoidAlgebra.single_mul_single, one_mul]
  have hstep : (∑ k ∈ rb.index,
      (∑ l ∈ (rb₁ k).index,
        (P (MonoidAlgebra.single g 1) (invAntipode B (rb.right k)) *
            P (MonoidAlgebra.single g 1) ((rb₁ k).left l)) • (rb₁ k).right l).ofConv
        (MonoidAlgebra.single x 1)) = P (MonoidAlgebra.single (g * x * g⁻¹) 1) b := by
    simpa only [WithConv.ofConv_sum, LinearMap.sum_apply] using hsum
  rw [hstep, canonicalDualPairing_apply, dualBasisElem_ofConv_apply, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  have hconj : (g * x * g⁻¹ = h) ↔ (x = g⁻¹ * h * g) :=
    ⟨fun h1 ↦ by rw [← h1]; group, fun h2 ↦ by rw [h2]; group⟩
  by_cases h1 : g * x * g⁻¹ = h
  · rw [ite_eq_left h1, ite_eq_left (hconj.mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (mt hconj.mpr h1)]

/-- Complete basis multiplication rule in `DrinfeldDouble (MonoidAlgebra ℂ G)`:
`(g₁, δ_{h₁}) * (g₂, δ_{h₂}) = (g₁ * g₂, δ_{h₂})` if `g₂⁻¹ * h₁ * g₂ = h₂`, and `0` otherwise. -/
theorem mkD_single_dualBasisElem_mul [Finite G] (g₁ h₁ g₂ h₂ : G)
    [Decidable (g₂⁻¹ * h₁ * g₂ = h₂)] :
    let P := canonicalDualPairing (MonoidAlgebra ℂ G)
    mkD P (MonoidAlgebra.single g₁ 1) (dualBasisElem G h₁) *
        mkD P (MonoidAlgebra.single g₂ 1) (dualBasisElem G h₂) =
      if g₂⁻¹ * h₁ * g₂ = h₂ then
        mkD P (MonoidAlgebra.single (g₁ * g₂) 1) (dualBasisElem G h₂)
      else 0 := by
  intro P
  calc mkD P (MonoidAlgebra.single g₁ 1) (dualBasisElem G h₁) *
        mkD P (MonoidAlgebra.single g₂ 1) (dualBasisElem G h₂)
      = mkD P (MonoidAlgebra.single g₁ 1) 1 *
          (mkD P 1 (dualBasisElem G h₁) * mkD P (MonoidAlgebra.single g₂ 1) 1) *
          mkD P 1 (dualBasisElem G h₂) := by
            rw [← mkD_one_mul_one_mkD P (MonoidAlgebra.single g₁ 1) (dualBasisElem G h₁),
              ← mkD_one_mul_one_mkD P (MonoidAlgebra.single g₂ 1) (dualBasisElem G h₂)]
            simp only [mul_assoc]
    _ = mkD P (MonoidAlgebra.single (g₁ * g₂) 1)
          (dualBasisElem G (g₂⁻¹ * h₁ * g₂) * dualBasisElem G h₂) := by
            rw [mkD_one_dualBasisElem_mul_mkD_single_one, mkD_one_mul_mkD, mkD_mul_one_mkD,
              MonoidAlgebra.single_mul_single, one_mul]
    _ = if g₂⁻¹ * h₁ * g₂ = h₂ then
          mkD P (MonoidAlgebra.single (g₁ * g₂) 1) (dualBasisElem G h₂)
        else 0 := by
          rw [dualBasisElem_mul]
          split_ifs with heq
          · rw [heq]
          · rw [mkD_zero_right]

end GroupOps

private lemma finrank_drinfeldDouble_permFin3 :
    Module.finrank ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) = 36 := by
  have hfinA : Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) = 6 := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℂ)]
    decide
  rw [DrinfeldDouble.finrank_eq, hfinA]

private lemma exists_mul_ne_comm_drinfeldDouble_permFin3 :
    ∃ x y : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))), x * y ≠ y * x := by
  let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨QuantumDouble.inl P (MonoidAlgebra.single σ 1),
    QuantumDouble.inl P (MonoidAlgebra.single τ 1), fun h ↦ ?_⟩
  rw [← map_mul, ← map_mul] at h
  have hinj := QuantumDouble.inl_injective P h
  have hcoeff := congrArg
    (fun z : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ z.coeff (σ * τ)) hinj
  have hne : τ * σ ≠ σ * τ := by decide
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_single, hne] at hcoeff

private lemma not_isCocomm_drinfeldDouble_permFin3 :
    ¬ Coalgebra.IsCocomm ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) := by
  intro hcoc
  let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let x : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
    mkD P 1 (dualBasisElem (Equiv.Perm (Fin 3)) (σ * τ))
  have hcomm :=
    @Coalgebra.comm_comul ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) _ _ _ _ hcoc x
  let ev (g : Equiv.Perm (Fin 3)) :
      DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) →ₗ[ℂ] ℂ :=
    quantumDoubleFunctional P (Coalgebra.counit (R := ℂ)) (P (MonoidAlgebra.single g 1))
  let Φ : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ⊗[ℂ]
      DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) →ₗ[ℂ] ℂ :=
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (ev τ) (ev σ)
  have hΦ := congrArg Φ hcomm
  have hcomm_eval (z : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) ⊗[ℂ]
      DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :
      Φ (TensorProduct.comm ℂ _ _ z) =
        (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (ev σ) (ev τ)) z :=
    TensorProduct.inductionOn z (fun u v ↦ by simp [Φ, mul_comm])
      (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  let rB : Coalgebra.Repr ℂ (dualBasisElem (Equiv.Perm (Fin 3)) (σ * τ)) (Equiv.Perm (Fin 3)) :=
    ⟨Finset.univ, fun u ↦ dualBasisElem _ u, fun u ↦ dualBasisElem _ (u⁻¹ * (σ * τ)),
      (comul_dualBasisElem (σ * τ)).symm⟩
  rw [hcomm_eval, show x = mkD P 1 (dualBasisElem (Equiv.Perm (Fin 3)) (σ * τ)) from rfl,
    comul_one_mkD_eq_sum P rB] at hΦ
  simp only [rB, Φ, ev, P, map_sum, TensorProduct.map_tmul, LinearMap.comp_apply,
    LinearMap.mul'_apply, quantumDoubleFunctional_mkD, Bialgebra.counit_one, one_mul,
    canonicalDualPairing_apply, dualBasisElem_ofConv_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply] at hΦ
  have hL : (∑ j : Equiv.Perm (Fin 3),
      (if σ = j⁻¹ * (σ * τ) then (1 : ℂ) else 0) * if τ = j then 1 else 0) = 0 := by
    rw [Finset.sum_eq_single τ]
    · have h2 : σ ≠ τ⁻¹ * (σ * τ) := by decide
      rw [ite_eq_right h2, zero_mul]
    · intro j _ hj
      rw [ite_eq_right hj.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ τ) h
  have hR : (∑ j : Equiv.Perm (Fin 3),
      (if τ = j⁻¹ * (σ * τ) then (1 : ℂ) else 0) * if σ = j then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single σ]
    · have h1 : τ = σ⁻¹ * (σ * τ) := by decide
      rw [ite_eq_left h1, ite_eq_left rfl, mul_one]
    · intro j _ hj
      rw [ite_eq_right hj.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [hL, hR] at hΦ
  exact zero_ne_one hΦ

/-- Concrete non-commutative and non-cocommutative $36$-dimensional benchmark on
`DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))`: it has dimension $36$, is both
non-commutative and non-cocommutative, has an involutive Kac-type antipode, admits a faithful Haar
state, and embeds both factors isometrically. -/
theorem drinfeldDouble_permFin3_benchmark :
    let P := canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
    Module.finrank ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) = 36 ∧
      (∃ x y : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))), x * y ≠ y * x) ∧
      ¬ Coalgebra.IsCocomm ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
      HopfAlgebra.IsKacAntipode ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
      HopfAlgebra.HasHaarState (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ∧
      Isometry (QuantumDouble.inl P) ∧
      Isometry (QuantumDouble.inr P) := by
  intro P
  have hK : HopfAlgebra.IsKacAntipode ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
    HopfAlgebra.isKacAntipode_of_finiteHopfCStar _
  have hH : HopfAlgebra.HasHaarState (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
    HopfAlgebra.hasHaarState_of_finiteHopfCStar _
  have hinl : Isometry (QuantumDouble.inl P) := QuantumDouble.isometry_inl P
  have hinr : Isometry (QuantumDouble.inr P) := QuantumDouble.isometry_inr P
  exact ⟨finrank_drinfeldDouble_permFin3, exists_mul_ne_comm_drinfeldDouble_permFin3,
    not_isCocomm_drinfeldDouble_permFin3, hK, hH, hinl, hinr⟩

end GroupDrinfeldDouble

end Papers.arxiv_0908_1046

end
