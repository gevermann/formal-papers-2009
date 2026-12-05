module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ming Liu, Li Ning Jiang, and Guo Sheng Zhang,
"Pairing and Quantum Double of Finite Hopf C*-Algebras", arXiv:0908.1046 (v1),
https://arxiv.org/abs/0908.1046v1. Original paper copyright (c) 2009 the author(s), licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_0908_1046.ErrataHopfCounterexamples

/-!
# Counterexamples for Section 3 Coproduct and $C^*$-Norm Discrepancies

Genuine-carrier counterexamples under all standing finite Hopf $C^*$-algebra and non-degenerate
pairing assumptions of Ming Liu, Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum Double of
Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`), Section 3 (Theorem 3.6 unflipped coproduct,
Theorem 3.8 proof norm formula, and Remark 3.9 pure-generator norm multiplicativity).

## Main declarations

* `Papers.arxiv_0908_1046.errata_thm3_6_unflippedComul_discrepancy`: Theorem 3.6 unflipped
  coproduct discrepancy (`main.tex` line 380) on $(D(\mathbb{C}[S_3]), D(\mathbb{C}[S_3])^*)$.
* `Papers.arxiv_0908_1046.errata_thm3_8_rem3_9_norm_discrepancy`: Theorem 3.8 proof and Remark
  3.9 norm discrepancies (`main.tex` lines 473–474, 479–480) on $D(\mathbb{C}[S_3])$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:0908.1046v1`), Section 3:

* Pre-Theorem 3.6 (`main.tex` line 380):
  `Papers.arxiv_0908_1046.errata_thm3_6_unflippedComul_discrepancy`.
* Theorem 3.8 proof (`main.tex` lines 473–474) and Remark 3.9 (`main.tex` lines 479–480):
  `Papers.arxiv_0908_1046.errata_thm3_8_rem3_9_norm_discrepancy`.

## Formalization Notes

See `Papers/arxiv_0908_1046/README.md` (`## Formalization Notes`) for full documentation of all
discrepancies and their verified repairs.
-/

public section

namespace Papers.arxiv_0908_1046

open scoped Papers.arxiv_0908_1046 ComplexOrder TensorProduct Coalgebra MonoidAlgebra

section DiscrepancyTwo

private noncomputable def errataE (u : Equiv.Perm (Fin 3)) :
    DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
    (dualBasisElem (Equiv.Perm (Fin 3)) u)

private noncomputable def errataP1 :
    DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
    (MonoidAlgebra.single (Equiv.swap 1 2) 1)
    (dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))

private noncomputable def errataP2 :
    DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) :=
  errataE (Equiv.swap 0 1)

private lemma errata_s3_p1_mul_p2 : errataP1 * errataP2 = errataP1 := by
  dsimp only [errataP1, errataP2, errataE]
  rw [MonoidAlgebra.one_def, mkD_single_dualBasisElem_mul,
    ite_eq_left (by decide : (1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 1 * 1 = Equiv.swap 0 1),
    mul_one]

private lemma errata_s3_inv_e (u : Equiv.Perm (Fin 3)) :
    invAntipode (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) (errataE u) =
      errataE u⁻¹ := by
  have hK : HopfAlgebra.IsKacAntipode ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
    QuantumDouble.isKacAntipode (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
      permFin3_finiteHopfCStar_benchmark.2.2.1 permFin3_dual_finiteHopfCStar_benchmark.2.2.1
  dsimp only [errataE]
  rw [invAntipode_eq_antipode_of_isKacAntipode hK, antipode_one_mkD, invAntipode_dualBasisElem]

private lemma errata_s3_e_mul_p (u v w h : Equiv.Perm (Fin 3)) :
    errataE u *
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
          (MonoidAlgebra.single w 1) (dualBasisElem (Equiv.Perm (Fin 3)) h) *
        errataE v =
      if w⁻¹ * u * w = h ∧ h = v then
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
          (MonoidAlgebra.single w 1) (dualBasisElem (Equiv.Perm (Fin 3)) h)
      else 0 := by
  dsimp only [errataE]
  rw [MonoidAlgebra.one_def, mkD_single_dualBasisElem_mul]
  by_cases h1 : w⁻¹ * u * w = h
  · rw [ite_eq_left h1, one_mul, ← MonoidAlgebra.one_def, mkD_mul_one_mkD, dualBasisElem_mul]
    by_cases h2 : h = v
    · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right h2, mkD_zero_right, ite_eq_right fun hc ↦ h2 hc.2]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right fun hc ↦ h1 hc.1]

private noncomputable def errataS3F :
    TauCeti.ConvolutionDual ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
  WithConv.toConv
    (quantumDoubleFunctional (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
      ((canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))).flip
        (dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 1 2)))
      (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
        (MonoidAlgebra.single (Equiv.swap 0 1) 1)))

private lemma errataS3F_eval (w v : Equiv.Perm (Fin 3)) :
    errataS3F.ofConv
        (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
          (MonoidAlgebra.single w 1) (dualBasisElem (Equiv.Perm (Fin 3)) v)) =
      if w = Equiv.swap 1 2 ∧ v = Equiv.swap 0 1 then 1 else 0 := by
  dsimp only [errataS3F]
  rw [quantumDoubleFunctional_mkD, LinearMap.flip_apply, canonicalDualPairing_apply,
    canonicalDualPairing_apply, dualBasisElem_ofConv_apply, dualBasisElem_ofConv_apply,
    MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases hw : w = Equiv.swap 1 2 <;>
    by_cases hv : v = Equiv.swap 0 1 <;>
    simp [hw, hv, eq_comm]

private noncomputable def errataS3Phi2 :
    TauCeti.ConvolutionDual ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :=
  WithConv.toConv
    (quantumDoubleFunctional (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
      (Coalgebra.counit (R := ℂ))
      (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
        (MonoidAlgebra.single (Equiv.swap 1 2) 1)))

private lemma errataS3Phi2_eval (u : Equiv.Perm (Fin 3)) :
    errataS3Phi2.ofConv (errataE u) = if u = Equiv.swap 1 2 then 1 else 0 := by
  dsimp only [errataS3Phi2, errataE]
  rw [quantumDoubleFunctional_mkD, Bialgebra.counit_one, one_mul, canonicalDualPairing_apply,
    dualBasisElem_ofConv_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hu : u = Equiv.swap 1 2 <;> simp [hu, eq_comm]

private lemma errata_s3_hev_one_mul {H : Type*} [Ring H] [StarRing H] [HopfAlgebra ℂ H]
    [StarModule ℂ H] [TauCeti.StarCoalgebra ℂ H] [FiniteDimensional ℂ H]
    (ψ : H →ₗ[ℂ] ℂ) (p : H) (φ : TauCeti.ConvolutionDual ℂ H)
    {a : H} {κ : Type*} {ν : κ → Type*} (ra : Coalgebra.Repr ℂ a κ)
    (ra₂ : ∀ k, Coalgebra.Repr ℂ (ra.right k) (ν k)) :
    quantumDoubleFunctional (canonicalDualPairing H) ψ (canonicalDualPairing H p)
        (mkD (canonicalDualPairing H) 1 φ * mkD (canonicalDualPairing H) a 1) =
      ∑ k ∈ ra.index, ∑ j ∈ (ra₂ k).index,
        ψ ((ra₂ k).left j) * φ.ofConv ((ra₂ k).right j * p * invAntipode H (ra.left k)) := by
  let hQ : IsStarPairing (canonicalDualPairing H) := instIsStarPairingCanonicalDual H
  let rφ := ℛ ℂ φ
  let rφ₁ := fun l ↦ ℛ ℂ (rφ.left l)
  rw [mkD_mul_mkD_eq_sum' (canonicalDualPairing H) 1 1 ra ra₂ rφ rφ₁]
  simp only [one_mul, mul_one, map_sum, map_smul, smul_eq_mul, quantumDoubleFunctional_mkD]
  have hinner (k : κ) (j : ν k) :
      ∑ l ∈ rφ.index, ∑ m ∈ (rφ₁ l).index,
        (canonicalDualPairing H (ra.left k)
            (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
          canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
          (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)) =
        ψ ((ra₂ k).left j) *
          φ.ofConv ((ra₂ k).right j * p * invAntipode H (ra.left k)) := by
    have hm (l : _) :
        ∑ m ∈ (rφ₁ l).index,
          (canonicalDualPairing H (ra.left k)
              (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
            canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
            (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)) =
          ψ ((ra₂ k).left j) *
            (canonicalDualPairing H ((ra₂ k).right j * p) (rφ.left l) *
              canonicalDualPairing H (invAntipode H (ra.left k)) (rφ.right l)) := by
      rw [hQ.pair_invAntipode, hQ.pair_mul_left_eq_sum ((ra₂ k).right j) p (rφ₁ l),
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp_rw [hm, ← Finset.mul_sum]
    rw [← hQ.pair_mul_left_eq_sum ((ra₂ k).right j * p) (invAntipode H (ra.left k)) rφ,
      canonicalDualPairing_apply]
  calc (∑ l ∈ rφ.index, ∑ m ∈ (rφ₁ l).index, ∑ k ∈ ra.index, ∑ j ∈ (ra₂ k).index,
        (canonicalDualPairing H (ra.left k)
            (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
          canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
          (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)))
      = ∑ l ∈ rφ.index, ∑ k ∈ ra.index, ∑ m ∈ (rφ₁ l).index, ∑ j ∈ (ra₂ k).index,
          (canonicalDualPairing H (ra.left k)
              (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
            canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
            (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ ra.index, ∑ l ∈ rφ.index, ∑ m ∈ (rφ₁ l).index, ∑ j ∈ (ra₂ k).index,
          (canonicalDualPairing H (ra.left k)
              (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
            canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
            (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)) :=
          Finset.sum_comm
    _ = ∑ k ∈ ra.index, ∑ l ∈ rφ.index, ∑ j ∈ (ra₂ k).index, ∑ m ∈ (rφ₁ l).index,
          (canonicalDualPairing H (ra.left k)
              (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
            canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
            (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ ra.index, ∑ j ∈ (ra₂ k).index, ∑ l ∈ rφ.index, ∑ m ∈ (rφ₁ l).index,
          (canonicalDualPairing H (ra.left k)
              (invAntipode (TauCeti.ConvolutionDual ℂ H) (rφ.right l)) *
            canonicalDualPairing H ((ra₂ k).right j) ((rφ₁ l).left m)) *
            (ψ ((ra₂ k).left j) * canonicalDualPairing H p ((rφ₁ l).right m)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ ra.index, ∑ j ∈ (ra₂ k).index,
          ψ ((ra₂ k).left j) * φ.ofConv ((ra₂ k).right j * p * invAntipode H (ra.left k)) :=
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hinner k j

private lemma errata_s3_hev_one_mul_counit {H : Type*} [Ring H] [StarRing H] [HopfAlgebra ℂ H]
    [StarModule ℂ H] [TauCeti.StarCoalgebra ℂ H] [FiniteDimensional ℂ H]
    (p : H) (φ : TauCeti.ConvolutionDual ℂ H) {a : H} {κ : Type*} (ra : Coalgebra.Repr ℂ a κ) :
    quantumDoubleFunctional (canonicalDualPairing H) (Coalgebra.counit (R := ℂ))
        (canonicalDualPairing H p)
        (mkD (canonicalDualPairing H) 1 φ * mkD (canonicalDualPairing H) a 1) =
      ∑ k ∈ ra.index, φ.ofConv (ra.right k * p * invAntipode H (ra.left k)) := by
  rw [errata_s3_hev_one_mul (Coalgebra.counit (R := ℂ)) p φ ra fun k ↦ ℛ ℂ (ra.right k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [← Coalgebra.sum_counit_smul (R := ℂ) (ℛ ℂ (ra.right k))]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

private lemma errata_s3_hPsi_unflip {H : Type*} [Ring H] [StarRing H] [HopfAlgebra ℂ H]
    [StarModule ℂ H] [TauCeti.StarCoalgebra ℂ H] [FiniteDimensional ℂ H]
    (φ₁ φ₂ : TauCeti.ConvolutionDual ℂ H) (p₁ p₂ : H) (z : DrinfeldDouble H) :
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
        (quantumDoubleFunctional (canonicalDualPairing H) φ₁.ofConv (canonicalDualPairing H p₁))
        (quantumDoubleFunctional (canonicalDualPairing H) φ₂.ofConv (canonicalDualPairing H p₂)))
      (unflippedComul (canonicalDualPairing H) z) =
    quantumDoubleFunctional (canonicalDualPairing H) (φ₁ * φ₂).ofConv
      (canonicalDualPairing H (p₁ * p₂)) z := by
  let hQ : IsStarPairing (canonicalDualPairing H) := instIsStarPairingCanonicalDual H
  induction z using QuantumDouble.induction_on with
  | add u v hu hv =>
    simp only [map_add, LinearMap.comp_apply] at hu hv ⊢
    simp only [hu, hv]
  | tmul a b =>
  rw [unflippedComul_mkD_eq_sum (canonicalDualPairing H) (ℛ ℂ a) (ℛ ℂ b)]
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    quantumDoubleFunctional_mkD]
  have hs (i : H × H) :
      (∑ j ∈ (ℛ ℂ b).index,
        (φ₁.ofConv ((ℛ ℂ a).left i) * canonicalDualPairing H p₁ ((ℛ ℂ b).left j)) *
          (φ₂.ofConv ((ℛ ℂ a).right i) * canonicalDualPairing H p₂ ((ℛ ℂ b).right j))) =
        (φ₁.ofConv ((ℛ ℂ a).left i) * φ₂.ofConv ((ℛ ℂ a).right i)) *
          canonicalDualPairing H (p₁ * p₂) b := by
    rw [hQ.pair_mul_left_eq_sum p₁ p₂ (ℛ ℂ b), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hs, ← Finset.sum_mul, ← (ℛ ℂ a).convMul_apply]

private noncomputable def errataS3ReprE (u : Equiv.Perm (Fin 3)) :
    Coalgebra.Repr ℂ (errataE u) (Equiv.Perm (Fin 3)) :=
  ⟨Finset.univ,
    fun r ↦ errataE (r⁻¹ * u),
    fun r ↦ errataE r,
    (comul_one_mkD_eq_sum (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
      ⟨Finset.univ, fun r ↦ dualBasisElem _ r, fun r ↦ dualBasisElem _ (r⁻¹ * u),
        (comul_dualBasisElem u).symm⟩).symm⟩

private lemma errata_s3_unflipped_lhs_eq_zero :
    quantumDoubleFunctional
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
        errataS3Phi2.ofConv
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
          (errataP1 * errataP2))
        (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            1 errataS3F *
          mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            (errataE (Equiv.swap 0 1)) 1) = 0 := by
  rw [errata_s3_hev_one_mul errataS3Phi2.ofConv (errataP1 * errataP2) errataS3F
    (errataS3ReprE (Equiv.swap 0 1)) (fun r ↦ errataS3ReprE r), errata_s3_p1_mul_p2]
  rw [Finset.sum_eq_zero]
  intro r _
  rw [Finset.sum_eq_zero]
  intro s _
  dsimp only [errataS3ReprE, errataP1]
  rw [errata_s3_inv_e, show (r⁻¹ * Equiv.swap 0 1)⁻¹ = (Equiv.swap 0 1)⁻¹ * r by group,
    errataS3Phi2_eval, errata_s3_e_mul_p]
  have hno :
      ¬ (s⁻¹ * r = Equiv.swap 1 2 ∧
        (Equiv.swap 1 2)⁻¹ * s * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
        Equiv.swap 0 1 = (Equiv.swap 0 1)⁻¹ * r) := by
    revert r s; decide
  by_cases hφ : s⁻¹ * r = Equiv.swap 1 2
  · rw [ite_eq_left hφ, one_mul]
    by_cases hmul :
        (Equiv.swap 1 2)⁻¹ * s * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
        Equiv.swap 0 1 = (Equiv.swap 0 1)⁻¹ * r
    · exact absurd ⟨hφ, hmul⟩ hno
    · rw [ite_eq_right hmul, map_zero]
  · rw [ite_eq_right hφ, zero_mul]

private lemma errata_s3_rhs_hL (φ : TauCeti.ConvolutionDual ℂ
    (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) (r : Equiv.Perm (Fin 3)) :
    quantumDoubleFunctional
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
        (1 : TauCeti.ConvolutionDual ℂ
          (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).ofConv
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP1)
        (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) 1 φ *
          mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            ((errataS3ReprE (Equiv.swap 0 1)).left r) 1) =
      ∑ s : Equiv.Perm (Fin 3),
        φ.ofConv (errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) := by
  have hc1 :
      (1 : TauCeti.ConvolutionDual ℂ
          (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).ofConv =
        Coalgebra.counit (R := ℂ) :=
    LinearMap.ext fun a ↦
      (canonicalDualPairing_apply a 1).symm.trans (canonicalDualPairing_pair_one_right a)
  rw [hc1]
  have hL0 := errata_s3_hev_one_mul_counit errataP1 φ (errataS3ReprE (r⁻¹ * Equiv.swap 0 1))
  dsimp only [errataS3ReprE] at hL0 ⊢
  rw [hL0]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [errata_s3_inv_e,
    show (s⁻¹ * (r⁻¹ * Equiv.swap 0 1))⁻¹ = (Equiv.swap 0 1)⁻¹ * r * s by group]

private lemma errata_s3_rhs_hR (φ : TauCeti.ConvolutionDual ℂ
    (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) (r : Equiv.Perm (Fin 3)) :
    quantumDoubleFunctional
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
        errataS3Phi2.ofConv
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP2)
        (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) 1 φ *
          mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            ((errataS3ReprE (Equiv.swap 0 1)).right r) 1) =
      ∑ t : Equiv.Perm (Fin 3), ∑ v : Equiv.Perm (Fin 3),
        errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
          φ.ofConv (errataE v * errataP2 * errataE (r⁻¹ * t)) := by
  have hR0 := errata_s3_hev_one_mul errataS3Phi2.ofConv errataP2 φ
    (errataS3ReprE r) (fun t ↦ errataS3ReprE t)
  dsimp only [errataS3ReprE] at hR0 ⊢
  rw [hR0]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [errata_s3_inv_e, show (t⁻¹ * r)⁻¹ = r⁻¹ * t by group]

private lemma errata_s3_rhs_hval (r s t v : Equiv.Perm (Fin 3)) :
    errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
        errataS3F.ofConv
          ((errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) *
            (errataE v * errataP2 * errataE (r⁻¹ * t))) =
      if (Equiv.swap 1 2)⁻¹ * s * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
          Equiv.swap 0 1 = (Equiv.swap 0 1)⁻¹ * r * s ∧
          v⁻¹ * t = Equiv.swap 1 2 ∧
          v = Equiv.swap 0 1 ∧
          Equiv.swap 0 1 = r⁻¹ * t
      then 1 else 0 := by
  have hp1_mul_e :
      errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s) =
        if (Equiv.swap 1 2)⁻¹ * s * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
            Equiv.swap 0 1 = (Equiv.swap 0 1)⁻¹ * r * s then
          errataP1 else 0 :=
    errata_s3_e_mul_p s ((Equiv.swap 0 1)⁻¹ * r * s) (Equiv.swap 1 2) (Equiv.swap 0 1)
  have hp2_mul_e :
      errataE v * errataP2 * errataE (r⁻¹ * t) =
        if v = Equiv.swap 0 1 ∧ Equiv.swap 0 1 = r⁻¹ * t then errataP2 else 0 := by
    have h0 := errata_s3_e_mul_p v (r⁻¹ * t) 1 (Equiv.swap 0 1)
    dsimp only [errataP2, errataE] at h0 ⊢
    simpa only [inv_one, one_mul, mul_one, ← MonoidAlgebra.one_def] using h0
  rw [errataS3Phi2_eval, hp1_mul_e, hp2_mul_e]
  by_cases hφ : v⁻¹ * t = Equiv.swap 1 2
  · rw [ite_eq_left hφ, one_mul]
    by_cases h1 :
        (Equiv.swap 1 2)⁻¹ * s * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
        Equiv.swap 0 1 = (Equiv.swap 0 1)⁻¹ * r * s
    · rw [ite_eq_left h1]
      by_cases h2 : v = Equiv.swap 0 1 ∧ Equiv.swap 0 1 = r⁻¹ * t
      · rw [ite_eq_left h2, errata_s3_p1_mul_p2, errataP1, errataS3F_eval,
          ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨h1.1, h1.2, hφ, h2.1, h2.2⟩]
      · rw [ite_eq_right h2, mul_zero, map_zero,
          ite_eq_right fun hc ↦ h2 ⟨hc.2.2.2.1, hc.2.2.2.2⟩]
    · rw [ite_eq_right h1, zero_mul, map_zero,
        ite_eq_right fun hc ↦ h1 ⟨hc.1, hc.2.1⟩]
  · rw [ite_eq_right hφ, zero_mul, ite_eq_right fun hc ↦ hφ hc.2.2.1]

private lemma errata_s3_rhs_huniq {r s t v : Equiv.Perm (Fin 3)}
    (hc : (Equiv.swap 1 2)⁻¹ * s * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
      Equiv.swap 0 1 = (Equiv.swap 0 1)⁻¹ * r * s ∧
      v⁻¹ * t = Equiv.swap 1 2 ∧
      v = Equiv.swap 0 1 ∧
      Equiv.swap 0 1 = r⁻¹ * t) :
    r = Equiv.swap 0 2 ∧ s = Equiv.swap 0 2 ∧
      t = Equiv.swap 0 1 * Equiv.swap 1 2 ∧ v = Equiv.swap 0 1 := by
  rcases hc with ⟨h1, _, h3, hv, h5⟩
  have ht : t = Equiv.swap 0 1 * Equiv.swap 1 2 := by
    rw [← h3, hv]; simp
  have hr : r = Equiv.swap 0 2 := by
    rw [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ by decide, ← ht, h5]
    simp
  have hs : s = Equiv.swap 0 2 := by
    rw [show (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ by decide, ← h1]
    simp [mul_assoc]
  exact ⟨hr, hs, ht, hv⟩

private lemma errata_s3_unflipped_rhs_eq_one {κ : Type*} (rf : Coalgebra.Repr ℂ errataS3F κ) :
    (∑ i ∈ rf.index, ∑ r : Equiv.Perm (Fin 3),
      quantumDoubleFunctional
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
          (1 : TauCeti.ConvolutionDual ℂ
            (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).ofConv
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP1)
          (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
              1 (rf.left i) *
            mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
              ((errataS3ReprE (Equiv.swap 0 1)).left r) 1) *
        quantumDoubleFunctional
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
          errataS3Phi2.ofConv
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP2)
          (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
              1 (rf.right i) *
            mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
              ((errataS3ReprE (Equiv.swap 0 1)).right r) 1)) = 1 := by
  have hterm (i : κ) (r : Equiv.Perm (Fin 3)) :
      quantumDoubleFunctional
            (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            (1 : TauCeti.ConvolutionDual ℂ
              (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).ofConv
            (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP1)
            (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
                1 (rf.left i) *
              mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
                ((errataS3ReprE (Equiv.swap 0 1)).left r) 1) *
          quantumDoubleFunctional
            (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            errataS3Phi2.ofConv
            (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP2)
            (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
                1 (rf.right i) *
              mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
                ((errataS3ReprE (Equiv.swap 0 1)).right r) 1) =
        ∑ s : Equiv.Perm (Fin 3), ∑ t : Equiv.Perm (Fin 3), ∑ v : Equiv.Perm (Fin 3),
          errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
            ((rf.left i).ofConv (errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) *
              (rf.right i).ofConv (errataE v * errataP2 * errataE (r⁻¹ * t))) := by
    rw [errata_s3_rhs_hL, errata_s3_rhs_hR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have hcollapse (r s t v : Equiv.Perm (Fin 3)) :
      (∑ i ∈ rf.index,
        errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
          ((rf.left i).ofConv (errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) *
            (rf.right i).ofConv (errataE v * errataP2 * errataE (r⁻¹ * t)))) =
        errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
          errataS3F.ofConv
            ((errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) *
              (errataE v * errataP2 * errataE (r⁻¹ * t))) := by
    rw [← Finset.mul_sum]
    congr 1
    simpa only [canonicalDualPairing_apply] using
      ((instIsStarPairingCanonicalDual
          (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).pair_mul_left_eq_sum
        (errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s))
        (errataE v * errataP2 * errataE (r⁻¹ * t)) rf).symm
  have hswap (r : Equiv.Perm (Fin 3)) :
      (∑ i ∈ rf.index, ∑ s : Equiv.Perm (Fin 3), ∑ t : Equiv.Perm (Fin 3),
          ∑ v : Equiv.Perm (Fin 3),
        errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
          ((rf.left i).ofConv (errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) *
            (rf.right i).ofConv (errataE v * errataP2 * errataE (r⁻¹ * t)))) =
        ∑ s : Equiv.Perm (Fin 3), ∑ t : Equiv.Perm (Fin 3), ∑ v : Equiv.Perm (Fin 3),
          errataS3Phi2.ofConv (errataE (v⁻¹ * t)) *
            errataS3F.ofConv
              ((errataE s * errataP1 * errataE ((Equiv.swap 0 1)⁻¹ * r * s)) *
                (errataE v * errataP2 * errataE (r⁻¹ * t))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ hcollapse r s t v
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [hswap, errata_s3_rhs_hval]
  rw [Finset.sum_eq_single (Equiv.swap 0 2)]
  · rw [Finset.sum_eq_single (Equiv.swap 0 2)]
    · rw [Finset.sum_eq_single (Equiv.swap 0 1 * Equiv.swap 1 2)]
      · rw [Finset.sum_eq_single (Equiv.swap 0 1)]
        · have hok :
              (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap 0 2 * Equiv.swap 1 2 = Equiv.swap 0 1 ∧
              Equiv.swap (0 : Fin 3) 1 = (Equiv.swap 0 1)⁻¹ * Equiv.swap 0 2 * Equiv.swap 0 2 ∧
              (Equiv.swap (0 : Fin 3) 1)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 1 2 ∧
              Equiv.swap (0 : Fin 3) 1 = Equiv.swap 0 1 ∧
              Equiv.swap (0 : Fin 3) 1 =
                (Equiv.swap 0 2)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) := by
            decide
          exact ite_eq_left hok
        · intro v _ hv
          exact ite_eq_right fun hc ↦ hv (errata_s3_rhs_huniq hc).2.2.2
        · intro h; exact absurd (Finset.mem_univ (Equiv.swap 0 1)) h
      · intro t _ ht
        rw [Finset.sum_eq_zero]
        intro v _
        exact ite_eq_right fun hc ↦ ht (errata_s3_rhs_huniq hc).2.2.1
      · intro h; exact absurd (Finset.mem_univ (Equiv.swap 0 1 * Equiv.swap 1 2)) h
    · intro s _ hs
      rw [Finset.sum_eq_zero]
      intro t _
      rw [Finset.sum_eq_zero]
      intro v _
      exact ite_eq_right fun hc ↦ hs (errata_s3_rhs_huniq hc).2.1
    · intro h; exact absurd (Finset.mem_univ (Equiv.swap 0 2)) h
  · intro r _ hr
    rw [Finset.sum_eq_zero]
    intro s _
    rw [Finset.sum_eq_zero]
    intro t _
    rw [Finset.sum_eq_zero]
    intro v _
    exact ite_eq_right fun hc ↦ hr (errata_s3_rhs_huniq hc).1
  · intro h; exact absurd (Finset.mem_univ (Equiv.swap 0 2)) h

private noncomputable def errataPsi :
    DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ⊗[ℂ]
        DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
    (quantumDoubleFunctional
      (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      (1 : TauCeti.ConvolutionDual ℂ
        (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).ofConv
      (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP1))
    (quantumDoubleFunctional
      (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      errataS3Phi2.ofConv
      (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataP2))

private lemma errata_s3_unflipped_lhs_psi :
    errataPsi
      (unflippedComul
        (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
        (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            1 errataS3F *
          mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            (errataE (Equiv.swap 0 1)) 1)) = 0 := by
  dsimp only [errataPsi]
  rw [errata_s3_hPsi_unflip 1 errataS3Phi2 errataP1 errataP2, one_mul]
  exact errata_s3_unflipped_lhs_eq_zero

private noncomputable def errataS3ReprF :
    Coalgebra.Repr ℂ errataS3F
      (TauCeti.ConvolutionDual ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ×
        TauCeti.ConvolutionDual ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) :=
  ℛ ℂ errataS3F

private lemma tensor_sum_mul_sum_eval {A : Type*} [Semiring A] [Algebra ℂ A]
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a b : ι → A) (c d : κ → A) (f g : A →ₗ[ℂ] ℂ) :
    (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f g)
      ((∑ i ∈ s, a i ⊗ₜ[ℂ] b i) * (∑ j ∈ t, c j ⊗ₜ[ℂ] d j)) =
      ∑ i ∈ s, ∑ j ∈ t, f (a i * c j) * g (b i * d j) := by
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.mul'_apply]

private lemma errata_s3_unflipped_rhs_psi :
    let _ : Semiring
        (DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ⊗[ℂ]
          DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) :=
      @Algebra.TensorProduct.instSemiring ℂ _ _ _
        (QuantumDouble.instSemiring _) (QuantumDouble.instAlgebra _)
        (QuantumDouble.instSemiring _) (QuantumDouble.instAlgebra _)
    errataPsi
      (unflippedComul
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
          (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            1 errataS3F) *
        unflippedComul
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
          (mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
            (errataE (Equiv.swap 0 1)) 1)) = 1 := by
  intro _
  let r_1H : Coalgebra.Repr ℂ (1 : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  let r_1H' :
      Coalgebra.Repr ℂ
        (1 : TauCeti.ConvolutionDual ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
        Unit :=
    ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩
  rw [unflippedComul_mkD_eq_sum
      (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      r_1H errataS3ReprF,
    unflippedComul_mkD_eq_sum
      (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      (errataS3ReprE (Equiv.swap 0 1)) r_1H']
  simp only [r_1H, r_1H', Finset.sum_singleton]
  have hidx : (errataS3ReprE (Equiv.swap 0 1)).index = Finset.univ := rfl
  rw [hidx]
  exact Eq.trans
    (@tensor_sum_mul_sum_eval _ (QuantumDouble.instSemiring _) (QuantumDouble.instAlgebra _) _ _
      errataS3ReprF.index Finset.univ _ _ _ _ _ _)
    (errata_s3_unflipped_rhs_eq_one errataS3ReprF)

/-- Discrepancy 2(a) counterexample (`main.tex` line 380, Theorem 3.6): on the genuine
non-degenerate finite Hopf $C^*$-algebra pairing `(DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm
(Fin 3))), TauCeti.ConvolutionDual ℂ (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))),
canonicalDualPairing _)`, the unflipped tensor coproduct `unflippedComul Q` fails
multiplicativity (`unflippedComul Q (x * y) ≠ unflippedComul Q x * unflippedComul Q y`). -/
theorem errata_thm3_6_unflippedComul_discrepancy :
    let _ : Semiring
        (DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) ⊗[ℂ]
          DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) :=
      @Algebra.TensorProduct.instSemiring ℂ _ _ _
        (QuantumDouble.instSemiring _) (QuantumDouble.instAlgebra _)
        (QuantumDouble.instSemiring _) (QuantumDouble.instAlgebra _)
    ∃ x y : DrinfeldDouble (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))),
      unflippedComul
          (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
          (x * y) ≠
        unflippedComul
            (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) x *
          unflippedComul
            (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))) y := by
  intro _
  refine ⟨mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      1 errataS3F,
    mkD (canonicalDualPairing (DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))
      (errataE (Equiv.swap 0 1)) 1, fun h ↦ ?_⟩
  have hΨ := congrArg errataPsi h
  rw [errata_s3_unflipped_lhs_psi, errata_s3_unflipped_rhs_psi] at hΨ
  exact zero_ne_one hΨ

end DiscrepancyTwo

section DiscrepancyThree

private lemma norm_eq_one_of_isSelfAdjoint_idempotent {E : Type*} [CStarAlgebra E]
    {q : E} (hsa : star q = q) (hidem : q * q = q) (hne : q ≠ 0) : ‖q‖ = 1 := by
  have hsq : ‖q‖ ^ 2 = ‖q‖ := by
    calc ‖q‖ ^ 2 = ‖q‖ * ‖q‖ := sq ‖q‖
      _ = ‖star q * q‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖q‖ := by rw [hsa, hidem]
  have hpos : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  exact mul_left_cancel₀ hpos (by simpa [sq, mul_one] using hsq)

private noncomputable def errataS3ProjA : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
  (6 : ℂ)⁻¹ • ∑ g : Equiv.Perm (Fin 3), MonoidAlgebra.single g 1

private lemma errataS3ProjA_star : star errataS3ProjA = errataS3ProjA := by
  simp only [errataS3ProjA, star_smul, star_sum, star_inv₀]
  rw [show star (6 : ℂ) = 6 by norm_num]
  congr 1
  rw [Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.star_single_group, star_one]]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ fun g ↦ rfl

private lemma errataS3ProjA_mul : errataS3ProjA * errataS3ProjA = errataS3ProjA := by
  have hsum (x : Equiv.Perm (Fin 3)) :
      (∑ g : Equiv.Perm (Fin 3), MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single x 1) =
        ∑ g : Equiv.Perm (Fin 3), MonoidAlgebra.single g 1 := by
    simp_rw [MonoidAlgebra.single_mul_single, one_mul]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun g ↦ rfl
  calc errataS3ProjA * errataS3ProjA
      = ((6 : ℂ)⁻¹ * (6 : ℂ)⁻¹) • ∑ x : Equiv.Perm (Fin 3),
          ∑ g : Equiv.Perm (Fin 3),
            MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single x 1 := by
            dsimp only [errataS3ProjA]
            rw [smul_mul_smul_comm, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
    _ = ((6 : ℂ)⁻¹ * (6 : ℂ)⁻¹) • ∑ _x : Equiv.Perm (Fin 3),
          ∑ g : Equiv.Perm (Fin 3), MonoidAlgebra.single g (1 : ℂ) := by
            congr 1; exact Finset.sum_congr rfl fun x _ ↦ hsum x
    _ = ((6 : ℂ)⁻¹ * (6 : ℂ)⁻¹) • ((6 : ℂ) • ∑ g : Equiv.Perm (Fin 3),
          MonoidAlgebra.single g 1) := by
            rw [Finset.sum_const, Finset.card_univ]
            have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
            rw [hcard, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat]
    _ = errataS3ProjA := by
            rw [smul_smul]; norm_num [errataS3ProjA]

private lemma errataS3ProjA_coeff_one :
    errataS3ProjA.coeff (1 : Equiv.Perm (Fin 3)) = (6 : ℂ)⁻¹ := by
  dsimp only [errataS3ProjA]
  rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_sum, Finsupp.coe_smul, Pi.smul_apply,
    Finsupp.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]
  · intro g _ hg
    rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hg)]
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma errataS3ProjA_norm : ‖errataS3ProjA‖ = 1 := by
  have ha_ne : errataS3ProjA ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ z.coeff 1) h0
    rw [errataS3ProjA_coeff_one, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    norm_num at h1
  exact norm_eq_one_of_isSelfAdjoint_idempotent errataS3ProjA_star errataS3ProjA_mul ha_ne

private lemma errata_s3_ab_norm_sq :
    ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
      (dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))‖ ^ 2 = (1 / 3 : ℝ) := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let e₀ : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) :=
    (2 : ℂ)⁻¹ • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single σ 1)
  have hσ_sq : σ * σ = 1 := by decide
  have hσ_inv : σ⁻¹ = σ := by decide
  have he₀_star : star e₀ = e₀ := by
    dsimp only [e₀]
    rw [star_smul, star_add, MonoidAlgebra.star_single_group, MonoidAlgebra.star_single_group,
      star_one, inv_one, hσ_inv, show star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by norm_num, add_comm]
  have he₀_mul : e₀ * e₀ = e₀ := by
    dsimp only [e₀]
    simp only [smul_mul_smul_comm, add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul,
      mul_one, hσ_sq]
    rw [show (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : ℂ) +
        MonoidAlgebra.single σ 1) + (MonoidAlgebra.single σ 1 + MonoidAlgebra.single 1 1) =
        (2 : ℂ) • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single σ 1) by
          rw [two_smul]; abel]
    rw [smul_smul]; norm_num
  have hcomm_e₀_b :
      mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀ 1 =
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
          (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
    rw [show e₀ = (2 : ℂ)⁻¹ • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single σ 1) from rfl,
      mkD_smul_left, mul_smul_comm, mkD_add_left, mul_add,
      mkD_one_dualBasisElem_mul_mkD_single_one, mkD_one_dualBasisElem_mul_mkD_single_one]
    have hconj1 : (1 : Equiv.Perm (Fin 3))⁻¹ * σ * 1 = σ := by decide
    have hconj2 : σ⁻¹ * σ * σ = σ := by decide
    rw [hconj1, hconj2, ← mkD_add_left, ← mkD_smul_left]
  have hq_star :
      star (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)) =
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
          (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
    rw [star_mkD, star_dualBasisElem, he₀_star, hcomm_e₀_b]
  have hq_mul :
      mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) =
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
          (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
    calc mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
            (dualBasisElem (Equiv.Perm (Fin 3)) σ)
        = mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀ 1 *
            (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
                (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
              mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀ 1) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [← mkD_one_mul_one_mkD
              (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
              (dualBasisElem (Equiv.Perm (Fin 3)) σ)]
            simp only [mul_assoc]
      _ = mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀ 1 *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [hcomm_e₀_b]
      _ = mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) (e₀ * e₀)
            (dualBasisElem (Equiv.Perm (Fin 3)) σ * dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [mkD_one_mul_mkD, mkD_mul_one_mkD]
      _ = mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [he₀_mul, dualBasisElem_mul_self]
  have hq_ne :
      mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
        (dualBasisElem (Equiv.Perm (Fin 3)) σ) ≠ 0 := by
    intro h0
    rw [QuantumDouble.mkD_eq_zero_iff] at h0
    rcases h0 with he0 | hb0
    · have hc := congrArg (fun z : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)) ↦ z.coeff 1) he0
      have hne1 : σ ≠ 1 := by decide
      dsimp only [e₀] at hc
      rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add, Finsupp.coe_smul, Finsupp.coe_add,
        Pi.smul_apply, Pi.add_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne1.symm, add_zero, smul_eq_mul, mul_one,
        MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      norm_num at hc
    · exact dualBasisElem_ne_zero _ hb0
  have hnorm_q :
      ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
        (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ = 1 :=
    norm_eq_one_of_isSelfAdjoint_idempotent hq_star hq_mul hq_ne
  have hsq_ab :
      star (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)) *
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) σ) =
      (3 : ℂ)⁻¹ • mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
        (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
    have hba1 :
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1 =
        (6 : ℂ)⁻¹ • ∑ g : Equiv.Perm (Fin 3),
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
            (MonoidAlgebra.single g 1) (dualBasisElem _ (g⁻¹ * σ * g)) := by
      dsimp only [errataS3ProjA]
      rw [mkD_smul_left, mul_smul_comm, mkD_sum_left, Finset.mul_sum]
      refine congrArg ((6 : ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun g _ ↦ ?_)
      exact mkD_one_dualBasisElem_mul_mkD_single_one σ g
    have hprod :
        (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) =
        (3 : ℂ)⁻¹ •
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
      rw [hba1, smul_mul_assoc, Finset.sum_mul]
      have hterm (g : Equiv.Perm (Fin 3)) :
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
              (MonoidAlgebra.single g 1) (dualBasisElem _ (g⁻¹ * σ * g)) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) =
            if g⁻¹ * σ * g = σ then
              mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
                (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) σ)
            else 0 := by
        rw [mkD_mul_one_mkD, dualBasisElem_mul]
        split_ifs with heq
        · rw [heq]
        · rw [mkD_zero_right]
      simp_rw [hterm]
      have hcent : (∑ g : Equiv.Perm (Fin 3),
          if g⁻¹ * σ * g = σ then
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
              (MonoidAlgebra.single g 1) (dualBasisElem (Equiv.Perm (Fin 3)) σ)
          else 0) =
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
            (MonoidAlgebra.single 1 1 + MonoidAlgebra.single σ 1)
            (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
        rw [← Finset.sum_filter, mkD_add_left]
        have hset : (Finset.univ.filter fun g : Equiv.Perm (Fin 3) ↦ g⁻¹ * σ * g = σ) =
            {1, σ} := by decide
        rw [hset, Finset.sum_pair (by decide)]
      rw [hcent, show e₀ = (2 : ℂ)⁻¹ • (MonoidAlgebra.single 1 1 + MonoidAlgebra.single σ 1)
          from rfl,
        mkD_smul_left, smul_smul]
      congr 1; norm_num
    have hb_star : star (dualBasisElem (Equiv.Perm (Fin 3)) σ) =
        dualBasisElem (Equiv.Perm (Fin 3)) σ := star_dualBasisElem _
    calc star (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
            (dualBasisElem (Equiv.Perm (Fin 3)) σ)) *
          mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
            (dualBasisElem (Equiv.Perm (Fin 3)) σ)
        = (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (star (dualBasisElem (Equiv.Perm (Fin 3)) σ)) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
              (star errataS3ProjA) 1) *
            (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1 *
              mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
                (dualBasisElem (Equiv.Perm (Fin 3)) σ)) := by
            rw [star_mkD, ← mkD_one_mul_one_mkD
              (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
              (dualBasisElem (Equiv.Perm (Fin 3)) σ)]
      _ = mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
            (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1 *
              mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [hb_star, errataS3ProjA_star]; simp only [mul_assoc]
      _ = mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
              (errataS3ProjA * errataS3ProjA) 1 *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [mkD_one_mul_mkD]
      _ = (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1) *
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) 1
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) := by
            rw [errataS3ProjA_mul]
      _ = (3 : ℂ)⁻¹ •
            mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
              (dualBasisElem (Equiv.Perm (Fin 3)) σ) := hprod
  calc ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
        (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ ^ 2
      = ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ *
        ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ := sq _
    _ = ‖star (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)) *
        mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ :=
        (CStarRing.norm_star_mul_self).symm
    _ = ‖(3 : ℂ)⁻¹ • mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ := by rw [hsq_ab]
    _ = ‖(3 : ℂ)⁻¹‖ * ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) e₀
          (dualBasisElem (Equiv.Perm (Fin 3)) σ)‖ := norm_smul _ _
    _ = 1 / 3 := by rw [hnorm_q, mul_one, norm_inv]; norm_num

/-- Discrepancy 3 counterexample (`main.tex` lines 473–474 and Remark 3.9 lines 479–480): on the
genuine finite Hopf $C^*$-algebra `DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))`:
(a) the $L^2(\theta)$ quantity `quantumDoubleHaarState P (d * star d)` can differ strictly from
`‖d‖ ^ 2` (so `(θ(d d*))^(1/2) ≠ ‖d‖` and fails the $C^*$-identity);
(b) pure-generator $C^*$-norm multiplicativity fails strictly (`‖mkD P a b‖ ≠ ‖a‖ * ‖b‖` with
`‖a‖ = 1`, `‖b‖ = 1`, and `‖mkD P a b‖ ^ 2 = 1 / 3 < 1`). -/
theorem errata_thm3_8_rem3_9_norm_discrepancy :
    ∃ (d : DrinfeldDouble (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
      (a : MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))
      (b : TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))),
      ‖d‖ = 1 ∧
      quantumDoubleHaarState
          (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) (d * star d) =
        (6 : ℂ)⁻¹ ∧
      quantumDoubleHaarState
          (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) (d * star d) ≠
        ((‖d‖ ^ 2 : ℝ) : ℂ) ∧
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) a b‖ ^ 2 =
        (1 / 3 : ℝ) ∧
      ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) a b‖ < ‖a‖ * ‖b‖ ∧
      ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) a b‖ ≠
        ‖a‖ * ‖b‖ := by
  have hnorm_a : ‖errataS3ProjA‖ = 1 := errataS3ProjA_norm
  have hnorm_b : ‖dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)‖ = 1 :=
    norm_eq_one_of_isSelfAdjoint_idempotent (star_dualBasisElem _) (dualBasisElem_mul_self _)
      (dualBasisElem_ne_zero _)
  have hnorm_d :
      ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1‖ = 1 := by
    rw [QuantumDouble.norm_mkD_one, hnorm_a]
  have htheta :
      quantumDoubleHaarState (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
        (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1 *
          star (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
            errataS3ProjA 1)) = (6 : ℂ)⁻¹ := by
    rw [quantumDoubleHaarState_mkD_mul_star_self, star_one, mul_one,
      (HopfAlgebra.finiteHaarState_isHaarState
        (TauCeti.ConvolutionDual ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))).map_one,
      mul_one, errataS3ProjA_star, errataS3ProjA_mul, permFin3_finiteHopfCStar_benchmark.2.2.2.2,
      MonoidAlgebra.haarState_apply, errataS3ProjA_coeff_one]
  have hne_theta :
      quantumDoubleHaarState (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
          (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1 *
            star (mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
              errataS3ProjA 1)) ≠
        ((‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))))
          errataS3ProjA 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [htheta, hnorm_d]; norm_num
  have hlt :
      ‖mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA
          (dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1))‖ <
        ‖errataS3ProjA‖ * ‖dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)‖ := by
    rw [hnorm_a, hnorm_b, mul_one]
    exact (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [errata_s3_ab_norm_sq]; norm_num)
  exact ⟨mkD (canonicalDualPairing (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) errataS3ProjA 1,
    errataS3ProjA, dualBasisElem (Equiv.Perm (Fin 3)) (Equiv.swap 0 1),
    hnorm_d, htheta, hne_theta, hnorm_a, hnorm_b, errata_s3_ab_norm_sq, hlt, hlt.ne⟩

end DiscrepancyThree

end Papers.arxiv_0908_1046

end
