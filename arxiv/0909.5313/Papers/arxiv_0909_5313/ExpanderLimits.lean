module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikraman Arvind, Srikanth Srinivasan, "The
   Remote Point Problem, Small Bias Space, and Expanding Generator Sets", arXiv:0909.5313,
   https://arxiv.org/abs/0909.5313. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0909_5313.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.InformationTheory.Coding.CoveringRate
import PaperLib.InformationTheory.Coding.SpherePacking
import Papers.arxiv_0909_5313.AbelianCayley

/-!
# Limitations of Expanding Generator Sets

This module formalizes Theorem `thm_exp_limits` (`Arvind.tex:955-960`) of V. Arvind and
S. Srinivasan, *"The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets"*
(`arXiv:0909.5313`): for any constant `c > 0` and all sufficiently large `n`, there exist a
symmetric multiset `S` in `𝔽₂ ^ n` (represented multiplicatively as `Fin n → Multiplicative
(ZMod 2)`) and an `𝔽₂`-subspace `L ≤ (Fin n → ZMod 2)` of dimension `n / 2` such that
`λ(C(𝔽₂ ^ n, S)) ≤ 1 / n ^ c` while `S ⊆ B(L, 20 c log₂ n)`.

The proof constructs a Varshamov–Gilbert linear code `C ≤ 𝔽₂ ^ n` of dimension `n - n / 2` and
minimum distance `≥ n / 10` (via `TauCeti.LinearCode.exists_linearCode_varshamov_gilbert`),
takes its orthogonal complement `L = C ^ ⊥` of dimension `n / 2`, and builds `S` as the exact
uniform multiset over the conditioned product space `{(x, r) ∈ L × (Fin n → Fin n) | wt(y(r)) ≤ 2a}`
with `a = ⌊10 c log₂ n⌋`. Character cancellation on `z ∉ C`, exponential decay `(1 - 2a/n) ^ wt(z)`
on `z ∈ C \ {0}`, and the multiplicative Chernoff bound (`pi_sum_ge_one_add_mul_of_le_one`)
yield `1 / n ^ c`-bias, whence `lemma_e_bias_exp_pow` gives `λ(C(𝔽₂ ^ n, S)) ≤ 1 / n ^ c`.
-/

public section

namespace Papers.arxiv_0909_5313

open Finset Filter
open scoped BigOperators Topology

/-! ### Converting `𝔽₂`-Subspaces to Multiplicative Subgroups of `(Multiplicative (ZMod 2)) ^ n` -/

section ZMod2Encoding

/-- Embed a vector `x : Fin n → ZMod 2` into the multiplicative group
`Fin n → Multiplicative (ZMod 2)`. -/
def zmod2ToMul {n : ℕ} (x : Fin n → ZMod 2) : Fin n → Multiplicative (ZMod 2) :=
  fun i ↦ Multiplicative.ofAdd (x i)

/-- Convert an `𝔽₂`-subspace `L ≤ (Fin n → ZMod 2)` into a subgroup of
`Fin n → Multiplicative (ZMod 2)`. -/
def zmod2SubspaceToSubgroup {n : ℕ} (L : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Subgroup (Fin n → Multiplicative (ZMod 2)) where
  carrier := zmod2ToMul '' (L : Set (Fin n → ZMod 2))
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, L.add_mem hx hy, funext fun i ↦ rfl⟩
  one_mem' := ⟨0, L.zero_mem, funext fun _ ↦ rfl⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, L.neg_mem hx, funext fun _ ↦ rfl⟩

/-- Every element of `Fin n → Multiplicative (ZMod 2)` is its own inverse. -/
private theorem zmod2Mul_inv_self {n : ℕ} (x : Fin n → Multiplicative (ZMod 2)) :
    x⁻¹ = x := by
  funext i
  change Multiplicative.ofAdd (-(Multiplicative.toAdd (x i))) = x i
  have hneg : -(Multiplicative.toAdd (x i)) = Multiplicative.toAdd (x i) :=
    CharTwo.neg_eq _
  rw [hneg]
  rfl

/-- Hamming distance is preserved by `zmod2ToMul`. -/
private theorem hammingDist_zmod2ToMul {n : ℕ} (x y : Fin n → ZMod 2) :
    hammingDist (zmod2ToMul x) (zmod2ToMul y) = hammingDist x y := by
  simp only [hammingDist, zmod2ToMul, ne_eq, EmbeddingLike.apply_eq_iff_eq]

end ZMod2Encoding

/-! ### Binary Entropy Bound and Varshamov–Gilbert Dual Subspace -/

section DualCode

/-- Binary entropy at `1 / 10` is strictly less than `49 / 100`. -/
private theorem qaryEntropyBase_two_one_tenth_lt :
    Real.qaryEntropyBase 2 (1 / 10 : ℝ) < 49 / 100 := by
  rw [Real.qaryEntropyBase_eq_logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog10 : Real.logb 2 10 < 17 / 5 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    have hpow : ((10 : ℝ) ^ (5 : ℕ)) < ((2 : ℝ) ^ (17 : ℕ)) := by norm_num
    have h1 : (10 : ℝ) < ((2 : ℝ) ^ (17 : ℕ)) ^ ((1 : ℝ) / 5) := by
      have hpos : (0 : ℝ) ≤ 10 := by norm_num
      calc (10 : ℝ) = ((10 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
            norm_num
        _ < ((2 : ℝ) ^ (17 : ℕ)) ^ ((1 : ℝ) / 5) :=
            Real.rpow_lt_rpow (by positivity) hpow (by norm_num)
    rwa [← Real.rpow_natCast (2 : ℝ) 17, ← Real.rpow_mul zero_le_two, Nat.cast_ofNat,
      show (17 : ℝ) * ((1 : ℝ) / 5) = 17 / 5 by norm_num] at h1
  have hlog10_9 : Real.logb 2 (10 / 9 : ℝ) ≤ (1 / 9 : ℝ) / Real.log 2 := by
    rw [Real.logb]
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)]
  have hterm1 : -(1 / 10 : ℝ) * Real.logb 2 (1 / 10 : ℝ) < 34 / 100 := by
    rw [one_div, Real.logb_inv]
    linarith
  have hterm2 : -(1 - 1 / 10 : ℝ) * Real.logb 2 (1 - 1 / 10 : ℝ) < 15 / 100 := by
    have h910 : (1 - 1 / 10 : ℝ) = (10 / 9 : ℝ)⁻¹ := by norm_num
    rw [h910, Real.logb_inv]
    have hle : (10 / 9 : ℝ)⁻¹ * Real.logb 2 (10 / 9 : ℝ) ≤
        (10 / 9 : ℝ)⁻¹ * ((1 / 9 : ℝ) / Real.log 2) := by
      gcongr
    have hlt : (10 / 9 : ℝ)⁻¹ * ((1 / 9 : ℝ) / Real.log 2) < 15 / 100 := by
      have : (10 / 9 : ℝ)⁻¹ * ((1 / 9 : ℝ) / Real.log 2) = (1 / 10 : ℝ) / Real.log 2 := by ring
      rw [this, div_lt_iff₀ hlog2_pos]
      linarith
    linarith
  have h2sub1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [h2sub1, Real.logb_one, mul_zero, zero_sub]
  linarith

/-- For every `n ≥ 200`, there exists an `𝔽₂`-subspace `L ≤ (Fin n → ZMod 2)` of dimension `n / 2`
such that every nonzero vector `z ∈ L ^ ⊥` has Hamming weight at least `n / 10`. -/
private theorem exists_subspace_dual_high_weight {n : ℕ} (hn : 200 ≤ n) :
    ∃ L : Submodule (ZMod 2) (Fin n → ZMod 2),
      Module.finrank (ZMod 2) L = n / 2 ∧
      ∀ z : Fin n → ZMod 2, (∀ x ∈ L, dotProduct x z = 0) → z ≠ 0 →
        (n : ℝ) / 10 ≤ (hammingNorm z : ℝ) := by
  set k : ℕ := n - n / 2
  set d : ℕ := Nat.ceil ((n : ℝ) / 10)
  have hk : k ≤ Fintype.card (Fin n) := by simp [k]
  have hd1 : 1 ≤ d := by
    have : (0 : ℝ) < (n : ℝ) / 10 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have hd_sub2_le : d - 2 ≤ Nat.floor ((1 / 10 : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    have hn_ge : (200 : ℝ) ≤ n := by exact_mod_cast hn
    have hd_lt : (d : ℝ) < (n : ℝ) / 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hle : ((d - 2 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      have hd2 : 2 ≤ d := by
        have h10 : (1 : ℝ) < (n : ℝ) / 10 := by linarith
        have : 1 < d := Nat.lt_ceil.mpr (by simpa using h10)
        omega
      have h1 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub hd2]; norm_num
      have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      rw [h1, h2]
      linarith
    exact Nat.le_floor hle
  have hvg : TauCeti.hammingBallVolume (Fintype.card (ZMod 2)) (Fintype.card (Fin n) - 1) (d - 2) <
      Fintype.card (ZMod 2) ^ (Fintype.card (Fin n) - k) := by
    rw [ZMod.card, Fintype.card_fin]
    have hnk : n - k = n / 2 := by omega
    rw [hnk]
    have hmono : TauCeti.hammingBallVolume 2 (n - 1) (d - 2) ≤
        TauCeti.hammingBallVolume 2 (n - 1) (Nat.floor ((1 / 10 : ℝ) * ((n - 1 : ℕ) : ℝ))) := by
      rw [TauCeti.hammingBallVolume_def, TauCeti.hammingBallVolume_def]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right hd_sub2_le 1))
    have hent := TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase (q := 2) (n := n - 1)
      (ρ := 1 / 10) le_rfl (by omega) ⟨by norm_num, by norm_num⟩
    have hltR : (TauCeti.hammingBallVolume 2 (n - 1) (d - 2) : ℝ) < (2 : ℝ) ^ (n / 2 : ℕ) := by
      have hHlt := qaryEntropyBase_two_one_tenth_lt
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hexp_lt : ((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / 10) < (n / 2 : ℕ) := by
        have h1 : ((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / 10) <
            ((n - 1 : ℕ) : ℝ) * (49 / 100) := by gcongr
        have hn1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
        have hdiv : (n : ℝ) / 2 - 1 ≤ (n / 2 : ℕ) := by
          have : n ≤ 2 * (n / 2) + 1 := by omega
          have hR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        have hn200 : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      calc (TauCeti.hammingBallVolume 2 (n - 1) (d - 2) : ℝ)
          ≤ (TauCeti.hammingBallVolume 2 (n - 1)
              (Nat.floor ((1 / 10 : ℝ) * ((n - 1 : ℕ) : ℝ))) : ℝ) := by exact_mod_cast hmono
        _ ≤ (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) * Real.qaryEntropyBase 2 (1 / 10)) := hent
        _ < (2 : ℝ) ^ ((n / 2 : ℕ) : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt
        _ = (2 : ℝ) ^ (n / 2 : ℕ) := Real.rpow_natCast _ _
    exact_mod_cast hltR
  obtain ⟨C, hC_dim, hC_wt⟩ :=
    TauCeti.LinearCode.exists_linearCode_varshamov_gilbert (F := ZMod 2) (ι := Fin n) hk hd1
      (Or.inr hvg)
  -- Orthogonal complement `L = C ^ ⊥` via the kernel of the restriction of `dotProduct` to `C`.
  let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) C :=
    { toFun := fun x ↦
        { toFun := fun z ↦ dotProduct x z.1
          map_add' := fun z₁ z₂ ↦ by simp [dotProduct_add]
          map_smul' := fun a z ↦ by simp [dotProduct_smul] }
      map_add' := fun x₁ x₂ ↦ by ext z; simp [add_dotProduct]
      map_smul' := fun a x ↦ by ext z; simp [smul_dotProduct] }
  have hφ_surj : Function.Surjective φ := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := C) f
    refine ⟨fun i ↦ g (Pi.single i 1), ?_⟩
    ext ⟨z, hz⟩
    change dotProduct (fun i ↦ g (Pi.single i 1)) z = f ⟨z, hz⟩
    have hcomp : g z = f ⟨z, hz⟩ := LinearMap.congr_fun hg ⟨z, hz⟩
    rw [← hcomp]
    have hz_eq : z = ∑ i : Fin n, z i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz_eq]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  set L : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.ker φ
  have hmemL : ∀ x : Fin n → ZMod 2, x ∈ L ↔ ∀ z ∈ C, dotProduct x z = 0 := fun x ↦ by
    simp only [L, LinearMap.mem_ker, LinearMap.ext_iff, φ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Subtype.forall]
  have hL_dim : Module.finrank (ZMod 2) L = n / 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq, hC_dim,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change k + Module.finrank (ZMod 2) L = n at hrn
    dsimp only [k] at hrn
    omega
  -- Show `L ^ ⊥ = C` by inclusion `C ≤ L ^ ⊥` and equality of dimensions.
  let ψ : (Fin n → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) L :=
    { toFun := fun z ↦
        { toFun := fun x ↦ dotProduct x.1 z
          map_add' := fun x₁ x₂ ↦ by simp [add_dotProduct]
          map_smul' := fun a x ↦ by simp [smul_dotProduct] }
      map_add' := fun z₁ z₂ ↦ by ext x; simp [dotProduct_add]
      map_smul' := fun a z ↦ by ext x; simp [dotProduct_smul] }
  have hψ_surj : Function.Surjective ψ := by
    intro f
    obtain ⟨g, hg⟩ := LinearMap.exists_extend (p := L) f
    refine ⟨fun i ↦ g (Pi.single i 1), ?_⟩
    ext ⟨x, hx⟩
    change dotProduct x (fun i ↦ g (Pi.single i 1)) = f ⟨x, hx⟩
    have hcomp : g x = f ⟨x, hx⟩ := LinearMap.congr_fun hg ⟨x, hx⟩
    rw [← hcomp]
    have hx_eq : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx_eq]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct]
  have hC_le_ker : C ≤ LinearMap.ker ψ := by
    intro z hz
    rw [LinearMap.mem_ker]
    ext ⟨x, hx⟩
    exact (hmemL x).mp hx z hz
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ψ) = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker ψ
    rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq, hL_dim,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    omega
  have hC_eq_ker : C = LinearMap.ker ψ :=
    Submodule.eq_of_le_of_finrank_eq hC_le_ker (by rw [hC_dim, hker_dim])
  refine ⟨L, hL_dim, fun z hz hz0 ↦ ?_⟩
  have hzC : z ∈ C := by
    rw [hC_eq_ker, LinearMap.mem_ker]
    ext ⟨x, hx⟩
    exact hz x hx
  have hge_d : d ≤ hammingNorm z := hC_wt z hzC hz0
  exact (Nat.le_ceil ((n : ℝ) / 10)).trans (by exact_mod_cast hge_d)

end DualCode

/-! ### Characters of `(Multiplicative (ZMod 2)) ^ n` -/

section ZMod2Characters

private theorem zmod2_eq_zero_or_one (u : ZMod 2) : u = 0 ∨ u = 1 := by
  revert u
  decide

/-- Extract the support vector `z_χ : Fin n → ZMod 2` of a character
`χ : (Fin n → Multiplicative (ZMod 2)) →* Circle`. -/
private noncomputable def charVector {n : ℕ}
    (χ : (Fin n → Multiplicative (ZMod 2)) →* Circle) : Fin n → ZMod 2 := by
  classical
  exact fun i ↦ if χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) = 1 then 0 else 1

/-- Value of a character at a single coordinate `Pi.mulSingle i (ofAdd u)`. -/
private theorem char_single_eq {n : ℕ}
    (χ : (Fin n → Multiplicative (ZMod 2)) →* Circle) (i : Fin n) (u : ZMod 2) :
    (χ (Pi.mulSingle i (Multiplicative.ofAdd u)) : ℂ) =
      if u = 1 ∧ charVector χ i = 1 then -1 else 1 := by
  classical
  rcases zmod2_eq_zero_or_one u with rfl | rfl
  · have h1 : Pi.mulSingle i (Multiplicative.ofAdd (0 : ZMod 2)) =
        (1 : Fin n → Multiplicative (ZMod 2)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.mulSingle_eq_of_ne hj]
    rw [h1, map_one]
    simp
  · have hsq : (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) : ℂ) ^ 2 = 1 := by
      have hmul : Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) *
          Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) =
          (1 : Fin n → Multiplicative (ZMod 2)) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [Pi.mulSingle_eq_same]
          rfl
        · simp [Pi.mulSingle_eq_of_ne hj]
      calc (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) : ℂ) ^ 2
          = ((χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) *
              χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)))) : Circle) := by
            rw [sq, Circle.coe_mul]
        _ = (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) *
              Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) : ℂ) := by
            rw [map_mul]
        _ = 1 := by rw [hmul, map_one]; rfl
    have hpm := sq_eq_one_iff.mp hsq
    by_cases h1 : χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) = 1
    · have hz : charVector χ i = 0 := by simp [charVector, h1]
      simp [h1, hz]
    · have hz : charVector χ i = 1 := by simp [charVector, h1]
      have hneC : (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) : ℂ) ≠ 1 :=
        fun hc ↦ h1 (Subtype.ext hc)
      have hneg : (χ (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2))) : ℂ) = -1 :=
        hpm.resolve_left hneC
      simp [hz, hneg]

/-- Product factorization of `χ (zmod2ToMul x)` over coordinates `i : Fin n`. -/
private theorem char_zmod2ToMul_eq_prod {n : ℕ}
    (χ : (Fin n → Multiplicative (ZMod 2)) →* Circle) (x : Fin n → ZMod 2) :
    (χ (zmod2ToMul x) : ℂ) =
      ∏ i : Fin n, (if x i = 1 ∧ charVector χ i = 1 then (-1 : ℂ) else 1) := by
  have hx : zmod2ToMul x = ∏ i : Fin n, Pi.mulSingle i (Multiplicative.ofAdd (x i)) := by
    funext j
    rw [Finset.prod_apply]
    rw [Finset.prod_eq_single j]
    · simp [zmod2ToMul]
    · intro i _ hij
      exact Pi.mulSingle_eq_of_ne (Ne.symm hij) _
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [hx, map_prod]
  have hcoe : ((∏ i : Fin n, χ (Pi.mulSingle i (Multiplicative.ofAdd (x i))) : Circle) : ℂ) =
      ∏ i : Fin n, (χ (Pi.mulSingle i (Multiplicative.ofAdd (x i))) : ℂ) :=
    map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ _
  rw [hcoe]
  refine Finset.prod_congr rfl fun i _ ↦ char_single_eq χ i (x i)

/-- A character `χ` evaluates on `zmod2ToMul x` as `(-1) ^ (dotProduct x (charVector χ)).val`. -/
private theorem char_zmod2ToMul_eq_neg_one_pow_dotProduct {n : ℕ}
    (χ : (Fin n → Multiplicative (ZMod 2)) →* Circle) (x : Fin n → ZMod 2) :
    (χ (zmod2ToMul x) : ℂ) = if dotProduct x (charVector χ) = 1 then -1 else 1 := by
  rw [char_zmod2ToMul_eq_prod]
  have hterm (i : Fin n) :
      (if x i = 1 ∧ charVector χ i = 1 then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (x i * charVector χ i).val := by
    rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (charVector χ i) with h2 | h2 <;>
      simp [h1, h2, ZMod.val_one]
  simp_rw [hterm, Finset.prod_pow_eq_pow_sum]
  have hparity : (∑ i : Fin n, (x i * charVector χ i).val) % 2 =
      (dotProduct x (charVector χ)).val := by
    have hmod : ((∑ i : Fin n, (x i * charVector χ i).val : ℕ) : ZMod 2) =
        dotProduct x (charVector χ) := by
      rw [dotProduct, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ZMod.natCast_zmod_val _
    have hval := congrArg ZMod.val hmod
    rw [ZMod.val_natCast] at hval
    exact hval
  rcases Nat.mod_two_eq_zero_or_one (∑ i : Fin n, (x i * charVector χ i).val) with h0 | h1
  · have hdot : dotProduct x (charVector χ) = 0 := by
      rw [← ZMod.natCast_zmod_val (dotProduct x (charVector χ)), ← hparity, h0]
      rfl
    have heven : Even (∑ i : Fin n, (x i * charVector χ i).val) := Nat.even_iff.mpr h0
    simp [hdot, heven.neg_one_pow]
  · have hdot : dotProduct x (charVector χ) = 1 := by
      rw [← ZMod.natCast_zmod_val (dotProduct x (charVector χ)), ← hparity, h1]
      rfl
    have hodd : Odd (∑ i : Fin n, (x i * charVector χ i).val) := Nat.odd_iff.mpr h1
    simp [hdot, hodd.neg_one_pow]

/-- `charVector χ = 0` iff `χ = 1`. -/
private theorem charVector_eq_zero_iff {n : ℕ}
    (χ : (Fin n → Multiplicative (ZMod 2)) →* Circle) :
    charVector χ = 0 ↔ χ = 1 := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro x
    have hx : x = zmod2ToMul (fun i ↦ Multiplicative.toAdd (x i)) := funext fun _ ↦ rfl
    rw [hx]
    have hc := char_zmod2ToMul_eq_neg_one_pow_dotProduct χ (fun i ↦ Multiplicative.toAdd (x i))
    rw [h, dotProduct_zero] at hc
    exact Subtype.ext (by simpa using hc)
  · intro h
    funext i
    simp [charVector, h]

/-- If `dotProduct x₀ (charVector χ) ≠ 0` for some `x₀ ∈ L`, then `∑ x : L, χ(zmod2ToMul x) = 0`. -/
private theorem sum_char_subspace_eq_zero {n : ℕ}
    (L : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype L]
    (χ : (Fin n → Multiplicative (ZMod 2)) →* Circle)
    (h : ∃ x₀ ∈ L, dotProduct x₀ (charVector χ) ≠ 0) :
    ∑ x : L, (χ (zmod2ToMul x.1) : ℂ) = 0 := by
  obtain ⟨x₀, hx₀, hne⟩ := h
  have h1 : dotProduct x₀ (charVector χ) = 1 := by
    rcases zmod2_eq_zero_or_one (dotProduct x₀ (charVector χ)) with hd | hd
    · exact absurd hd hne
    · exact hd
  have hχx₀ : (χ (zmod2ToMul x₀) : ℂ) = -1 := by
    rw [char_zmod2ToMul_eq_neg_one_pow_dotProduct, h1]
    simp
  have hshift : ∑ x : L, (χ (zmod2ToMul x.1) : ℂ) =
      (χ (zmod2ToMul x₀) : ℂ) * ∑ x : L, (χ (zmod2ToMul x.1) : ℂ) := by
    rw [Finset.mul_sum]
    let e : L ≃ L := Equiv.addLeft ⟨x₀, hx₀⟩
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul : zmod2ToMul (x₀ + x.1) = zmod2ToMul x₀ * zmod2ToMul x.1 := funext fun _ ↦ rfl
    change (χ (zmod2ToMul (x₀ + x.1)) : ℂ) = _
    rw [hmul, map_mul, Circle.coe_mul]
  rw [hχx₀] at hshift
  have h2 : (2 : ℂ) * ∑ x : L, (χ (zmod2ToMul x.1) : ℂ) = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end ZMod2Characters

/-! ### Conditioned Noisy Subspace Multiset and Main Theorem `thm_exp_limits` -/

section ExpanderLimitsProof

/-- Threshold for `thm_exp_limits`: for `c > 0`, for all sufficiently large `n`,
`n ≥ 200`, `a = ⌊10 c log₂ n⌋` satisfies `0 < a`, `2 * a < n`, `12 * c * log n ≤ a`,
and `3 * n ^ (-2.4 c) ≤ n ^ (-c)` and `n ^ (-4 c) < 1 / 4`. -/
private theorem exists_threshold_exp_limits {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let a := Nat.floor (10 * c * Real.logb 2 n)
      200 ≤ n ∧ 0 < a ∧ 2 * a < n ∧
        12 * c * Real.log n ≤ (a : ℝ) ∧
        3 * Real.exp (-(a : ℝ) / 5) ≤ 1 / (n : ℝ) ^ c ∧
        Real.exp (-(a : ℝ) / 3) < 1 / 4 := by
  have hlog2_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_div_n : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have ho := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using ho.tendsto_div_nhds_zero
    have h0' : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) / Real.log 2) atTop (𝓝 0) := by
      simpa using (h0.comp tendsto_natCast_atTop_atTop).div_const (Real.log 2)
    refine h0'.congr fun n ↦ ?_
    rw [Real.logb, div_div, mul_comm (n : ℝ) (Real.log 2), ← div_div]
  have hev1 : ∀ᶠ n : ℕ in atTop, (Real.log 4 + 2) / c < Real.log (n : ℝ) :=
    hlog_tend.eventually_gt_atTop _
  have hev2 : ∀ᶠ n : ℕ in atTop, Real.logb 2 (n : ℝ) / (n : ℝ) < 1 / (40 * c) :=
    hlog_div_n.eventually (gt_mem_nhds (by positivity))
  have hall := hev1.and (hev2.and (eventually_ge_atTop 200))
  rw [Filter.eventually_atTop] at hall
  obtain ⟨N₀, hN₀⟩ := hall
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hlog_big, hratio_small, h200⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc_log_big : Real.log 4 + 2 < c * Real.log n := by
    have := (div_lt_iff₀ hc).mp hlog_big
    linarith
  set a : ℕ := Nat.floor (10 * c * Real.logb 2 n)
  have h10_gt : 14 * c * Real.log n < 10 * c * Real.logb 2 n := by
    rw [Real.logb]
    have h1 : 14 * Real.log 2 < 10 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < c * Real.log n by positivity)
    rw [show 10 * c * (Real.log n / Real.log 2) = 10 * (c * Real.log n) / Real.log 2 by ring]
    rw [lt_div_iff₀ hlog2_pos]
    linarith
  have ha_ge : 12 * c * Real.log n ≤ (a : ℝ) := by
    have hfl := Nat.lt_floor_add_one (10 * c * Real.logb 2 n)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have ha_pos : 0 < a := by
    have : (0 : ℝ) < (a : ℝ) := by
      have : (0 : ℝ) < 12 * c * Real.log n := by positivity
      linarith
    exact_mod_cast this
  have h2a_lt : 2 * a < n := by
    have ha_le : (a : ℝ) ≤ 10 * c * Real.logb 2 n := Nat.floor_le (by
      have : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
      positivity)
    have hL_lt : Real.logb 2 n < (n : ℝ) / (40 * c) := by
      have := (div_lt_iff₀ hn_pos).mp hratio_small
      linarith [show (1 / (40 * c) : ℝ) * (n : ℝ) = (n : ℝ) / (40 * c) by ring]
    have h2a_R : (2 * a : ℝ) < (n : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hL_lt (show (0 : ℝ) < 20 * c by positivity)
      have hsimp : 20 * c * ((n : ℝ) / (40 * c)) = (n : ℝ) / 2 := by
        field_simp [hc.ne']
        ring
      linarith
    exact_mod_cast h2a_R
  have hexp5 : 3 * Real.exp (-(a : ℝ) / 5) ≤ 1 / (n : ℝ) ^ c := by
    have h3 : (3 : ℝ) ≤ Real.exp (Real.log 4) := by
      rw [Real.exp_log (by norm_num)]
      norm_num
    have hpow : 1 / (n : ℝ) ^ c = Real.exp (-(c * Real.log n)) := by
      rw [one_div, Real.rpow_def_of_pos hn_pos, ← Real.exp_neg]
      congr 1
      ring
    rw [hpow]
    calc 3 * Real.exp (-(a : ℝ) / 5)
        ≤ Real.exp (Real.log 4) * Real.exp (-(a : ℝ) / 5) := by gcongr
      _ = Real.exp (Real.log 4 - (a : ℝ) / 5) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(c * Real.log n)) := by
          apply Real.exp_le_exp.mpr
          linarith
  have hexp3 : Real.exp (-(a : ℝ) / 3) < 1 / 4 := by
    have h14 : (1 / 4 : ℝ) = Real.exp (-Real.log 4) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h14]
    apply Real.exp_lt_exp.mpr
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  exact ⟨h200, ha_pos, h2a_lt, ha_ge, hexp5, hexp3⟩

/-- **Theorem `thm_exp_limits` (`Arvind.tex:955-960`)**:
For any constant `c > 0` and all sufficiently large `n`, there exist a nonempty symmetric multiset
`S` in `𝔽₂ ^ n` (`Fin n → Multiplicative (ZMod 2)`) and an `𝔽₂`-subspace `L ≤ (Fin n → ZMod 2)`
of dimension `n / 2` such that `λ(C(𝔽₂ ^ n, S)) ≤ 1 / n ^ c` while
`S ⊆ B(L, 20 c log₂ n)`. -/
theorem thm_exp_limits {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (S : SymmetricMultiset (Fin n → Multiplicative (ZMod 2)))
        (L : Submodule (ZMod 2) (Fin n → ZMod 2)),
        0 < S.card ∧
        S.cayleyGraph.spectralExpansion ≤ 1 / (n : ℝ) ^ c ∧
        Module.finrank (ZMod 2) L = n / 2 ∧
        ∀ j : S.Index,
          S.val j ∈ subsetBall (zmod2SubspaceToSubgroup L : Set _) (20 * c * Real.logb 2 n) := by
  classical
  obtain ⟨N₀, hN₀⟩ := exists_threshold_exp_limits hc
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨h200, ha_pos, h2a_lt, ha_ge, hexp5, hexp3⟩ := hN₀ n hn
  set a : ℕ := Nat.floor (10 * c * Real.logb 2 n)
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos_nat
  have : NeZero n := ⟨by omega⟩
  obtain ⟨L, hL_dim, hL_dual⟩ := exists_subspace_dual_high_weight h200
  -- Single-coordinate Bernoulli(`a / n`) bit sampled uniformly from `Fin n`.
  let bit : Fin n → ZMod 2 := fun r ↦ if r.val < a then 1 else 0
  let noise : (Fin n → Fin n) → (Fin n → ZMod 2) := fun r i ↦ bit (r i)
  -- Product sample space `Ω = L × (Fin n → Fin n)` and conditioned subset `Good`.
  let GoodR : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun r ↦ hammingNorm (noise r) ≤ 2 * a
  let BadR : Finset (Fin n → Fin n) :=
    Finset.univ.filter fun r ↦ 2 * a < hammingNorm (noise r)
  -- Chernoff bound on `BadR`: `|BadR| / n ^ n ≤ exp(-a / 3)`.
  have hBadR_bound : (BadR.card : ℝ) / (Fintype.card (Fin n → Fin n) : ℝ) ≤
      Real.exp (-(a : ℝ) / 3) := by
    let p : Fin n → PMF (Fin n) := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin n)
    let score : Fin n → Fin n → ℝ := fun _ r ↦ if bit r = 1 then 1 else 0
    have hscore : ∀ i r, r ∈ (p i).support → score i r ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ r _
      dsimp only [score]
      split_ifs <;> norm_num
    have hmean_one (i : Fin n) : ∑ r : Fin n, (p i r).toReal * score i r = (a : ℝ) / n := by
      have hcard_lt : (Finset.univ.filter fun r : Fin n ↦ bit r = 1).card = a := by
        have heq : (Finset.univ.filter fun r : Fin n ↦ bit r = 1) =
            Finset.univ.filter fun r : Fin n ↦ r.val < a := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, bit]
          split_ifs with h <;> simp [h]
        rw [heq]
        have hbij : (Finset.univ.filter fun r : Fin n ↦ r.val < a).card =
            (Finset.range a).card := by
          refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
          · intro r hr
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
          · intro r₁ _ r₂ _ h
            exact Fin.ext h
          · intro m hm
            have hma : m < a := Finset.mem_range.mp hm
            exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hma⟩, rfl⟩
        rw [hbij, Finset.card_range]
      simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, score, mul_ite, mul_one, mul_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        hcard_lt, div_eq_mul_inv]
    have hmean : ∑ i : Fin n, ∑ r : Fin n, (p i r).toReal * score i r ≤ (a : ℝ) := by
      simp_rw [hmean_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (n : ℝ) * ((a : ℝ) / n) = a := mul_div_cancel₀ _ hn_pos.ne'
      linarith
    have hchernoff := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_of_le_one p score hscore
      hmean zero_le_one le_rfl
    have hsub : (BadR : Set (Fin n → Fin n)) ⊆
        {r | (1 + 1 : ℝ) * (a : ℝ) ≤ ∑ i : Fin n, score i (r i)} := by
      intro r hr
      have hgt : 2 * a < hammingNorm (noise r) := (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).2
      have hsum_eq : ∑ i : Fin n, score i (r i) = (hammingNorm (noise r) : ℝ) := by
        simp only [score, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_one, hammingNorm, noise]
        congr 2
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases zmod2_eq_zero_or_one (bit (r i)) with hb | hb <;> simp [hb]
      change (1 + 1 : ℝ) * (a : ℝ) ≤ ∑ i : Fin n, score i (r i)
      rw [hsum_eq]
      have hgtR : (2 * a : ℝ) < (hammingNorm (noise r) : ℝ) := by exact_mod_cast hgt
      linarith
    have hprob_eq : ((Cslib.Probability.PMF.pi p).toOuterMeasure (BadR : Set _)).toReal =
        (BadR.card : ℝ) / (Fintype.card (Fin n → Fin n) : ℝ) := by
      have hpi : Cslib.Probability.PMF.pi p =
          Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin n) :=
        Cslib.Probability.PMF.pi_uniformOfFintype
      rw [hpi, PMF.toOuterMeasure_apply_finset]
      simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
    have hle_ev : ((Cslib.Probability.PMF.pi p).toOuterMeasure (BadR : Set _)).toReal ≤
        ((Cslib.Probability.PMF.pi p).toOuterMeasure
          {r | (1 + 1 : ℝ) * (a : ℝ) ≤ ∑ i : Fin n, score i (r i)}).toReal := by
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((Cslib.Probability.PMF.pi p).toOuterMeasure.mono hsub)
    calc (BadR.card : ℝ) / (Fintype.card (Fin n → Fin n) : ℝ)
        = ((Cslib.Probability.PMF.pi p).toOuterMeasure (BadR : Set _)).toReal := hprob_eq.symm
      _ ≤ _ := hle_ev
      _ ≤ Real.exp (-(1 ^ 2 * (a : ℝ) / 3)) := hchernoff
      _ = Real.exp (-(a : ℝ) / 3) := by congr 1; ring
  -- Nonemptiness of `GoodR` since `|BadR| / n ^ n < 1 / 4 < 1`.
  have hpart_card : GoodR.card + BadR.card = Fintype.card (Fin n → Fin n) := by
    have hdisj : Disjoint GoodR BadR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : GoodR ∪ BadR = Finset.univ := by
      ext r
      simp only [GoodR, BadR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hGoodR_pos : 0 < GoodR.card := by
    have htot_pos : (0 : ℝ) < Fintype.card (Fin n → Fin n) := Nat.cast_pos.mpr Fintype.card_pos
    have hbad_lt : (BadR.card : ℝ) < Fintype.card (Fin n → Fin n) := by
      have := hBadR_bound.trans_lt hexp3
      have h1 := (div_lt_iff₀ htot_pos).mp this
      linarith
    have hbad_lt_nat : BadR.card < Fintype.card (Fin n → Fin n) := by exact_mod_cast hbad_lt
    omega
  have : Nonempty GoodR := Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp hGoodR_pos)
  -- Construct the symmetric multiset `S` indexed by `L × GoodR`.
  let S : SymmetricMultiset (Fin n → Multiplicative (ZMod 2)) :=
    { Index := L × GoodR
      val := fun p ↦ zmod2ToMul (p.1.1 + noise p.2.1)
      inv := id
      inv_involutive := fun _ ↦ rfl
      val_inv := fun p ↦ (zmod2Mul_inv_self _).symm }
  have : Nonempty S.Index := inferInstanceAs (Nonempty (L × GoodR))
  have hSpos : 0 < S.card := by
    rw [SymmetricMultiset.card_eq]
    exact Fintype.card_pos
  -- Distance property: every `S.val p` lies in `B(L, 20 c log₂ n)`.
  have hS_close : ∀ j : S.Index,
      S.val j ∈ subsetBall (zmod2SubspaceToSubgroup L : Set _) (20 * c * Real.logb 2 n) := by
    rintro ⟨⟨x, hx⟩, ⟨r, hr⟩⟩
    rw [mem_subsetBall_iff]
    refine ⟨zmod2ToMul x, ⟨x, hx, rfl⟩, ?_⟩
    change (hammingDist (zmod2ToMul (x + noise r)) (zmod2ToMul x) : ℝ) ≤ 20 * c * Real.logb 2 n
    rw [hammingDist_zmod2ToMul]
    have hdist_eq : hammingDist (x + noise r) x = hammingNorm (noise r) := by
      simp [hammingDist, hammingNorm]
    rw [hdist_eq]
    have hle2a : (hammingNorm (noise r) : ℝ) ≤ 2 * (a : ℝ) := by
      exact_mod_cast (Finset.mem_filter.mp hr).2
    have ha_le : (a : ℝ) ≤ 10 * c * Real.logb 2 n := Nat.floor_le (by
      have : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
      positivity)
    linarith
  -- Bias bound: `S` is `(1 / n ^ c)`-biased.
  have hS_bias : IsEpsBiasedSpace (1 / (n : ℝ) ^ c) S := by
    rw [isEpsBiasedSpace_iff]
    refine ⟨hSpos, fun χ hχ ↦ ?_⟩
    -- Compute average of `χ` over full product `L × (Fin n → Fin n)`.
    have hfull_factor :
        (∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
            ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ) =
          ((∑ x : L, (χ (zmod2ToMul x.1) : ℂ)) / (Fintype.card L : ℂ)) *
          ((∑ r : Fin n → Fin n, (χ (zmod2ToMul (noise r)) : ℂ)) /
            (Fintype.card (Fin n → Fin n) : ℂ)) := by
      rw [Fintype.sum_prod_type]
      have hmul_sum :
          ∑ x : L, ∑ r : Fin n → Fin n, (χ (zmod2ToMul (x.1 + noise r)) : ℂ) =
            (∑ x : L, (χ (zmod2ToMul x.1) : ℂ)) *
            (∑ r : Fin n → Fin n, (χ (zmod2ToMul (noise r)) : ℂ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hadd : zmod2ToMul (x.1 + noise r) = zmod2ToMul x.1 * zmod2ToMul (noise r) :=
          funext fun _ ↦ rfl
        rw [hadd, map_mul, Circle.coe_mul]
      rw [hmul_sum, Nat.cast_mul, div_mul_div_comm]
    -- Bound the full-product expectation by `exp(-a / 5)`.
    have hfull_bound :
        ‖(∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
            ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ)‖ ≤
          Real.exp (-(a : ℝ) / 5) := by
      rw [hfull_factor, norm_mul]
      by_cases hdual : ∀ x ∈ L, dotProduct x (charVector χ) = 0
      · have hz_ne : charVector χ ≠ 0 := mt (charVector_eq_zero_iff χ).mp hχ
        have hwt_ge : (n : ℝ) / 10 ≤ (hammingNorm (charVector χ) : ℝ) := hL_dual _ hdual hz_ne
        have hL_le1 : ‖(∑ x : L, (χ (zmod2ToMul x.1) : ℂ)) / (Fintype.card L : ℂ)‖ ≤ 1 := by
          rw [norm_div, Complex.norm_natCast]
          have hLpos : (0 : ℝ) < Fintype.card L := Nat.cast_pos.mpr Fintype.card_pos
          rw [div_le_one hLpos]
          calc ‖∑ x : L, (χ (zmod2ToMul x.1) : ℂ)‖
              ≤ ∑ x : L, ‖(χ (zmod2ToMul x.1) : ℂ)‖ := norm_sum_le _ _
            _ = (Fintype.card L : ℝ) := by simp
        -- Factor the noise sum over `i : Fin n`.
        have hnoise_prod :
            (∑ r : Fin n → Fin n, (χ (zmod2ToMul (noise r)) : ℂ)) /
                (Fintype.card (Fin n → Fin n) : ℂ) =
              ∏ i : Fin n,
                (if charVector χ i = 1 then ((1 - 2 * ((a : ℝ) / n) : ℝ) : ℂ) else 1) := by
          have hsum_eq : ∑ r : Fin n → Fin n, (χ (zmod2ToMul (noise r)) : ℂ) =
              ∏ i : Fin n, ∑ u : Fin n,
                (if bit u = 1 ∧ charVector χ i = 1 then (-1 : ℂ) else 1) := by
            simp_rw [char_zmod2ToMul_eq_prod]
            exact (Fintype.prod_sum fun i u ↦
              if bit u = 1 ∧ charVector χ i = 1 then (-1 : ℂ) else 1).symm
          have hpow : ((n : ℂ) ^ n) = ∏ _i : Fin n, (n : ℂ) := by simp
          rw [hsum_eq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, hpow,
            ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hzi : charVector χ i = 1
          · simp only [hzi, and_true, ↓reduceIte]
            have hcard1 : (Finset.univ.filter fun u : Fin n ↦ bit u = 1).card = a := by
              have heq : (Finset.univ.filter fun u : Fin n ↦ bit u = 1) =
                  Finset.univ.filter fun u : Fin n ↦ u.val < a := by
                ext u
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, bit]
                split_ifs with h <;> simp [h]
              rw [heq]
              have hbij : (Finset.univ.filter fun u : Fin n ↦ u.val < a).card =
                  (Finset.range a).card := by
                refine Finset.card_bij (fun r _ ↦ r.val)
                  (fun r hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
              rw [hbij, Finset.card_range]
            have hcard0 : (Finset.univ.filter fun u : Fin n ↦ ¬bit u = 1).card = n - a := by
              have hdisj : Disjoint (Finset.univ.filter fun u : Fin n ↦ bit u = 1)
                  (Finset.univ.filter fun u : Fin n ↦ ¬bit u = 1) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
              have hunion : (Finset.univ.filter fun u : Fin n ↦ bit u = 1) ∪
                  (Finset.univ.filter fun u : Fin n ↦ ¬bit u = 1) = Finset.univ := by
                ext u; simp [em]
              have hsum := Finset.card_union_of_disjoint hdisj
              rw [hunion, Finset.card_univ, Fintype.card_fin, hcard1] at hsum
              omega
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard0]
            simp only [nsmul_eq_mul, mul_neg, mul_one, Complex.ofReal_sub, Complex.ofReal_one,
              Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_natCast]
            have hna : ((n - a : ℕ) : ℂ) = (n : ℂ) - (a : ℂ) := by
              exact_mod_cast Nat.cast_sub (by omega : a ≤ n)
            have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos_nat.ne'
            rw [hna]
            field_simp [hnC]
            ring
          · simp only [hzi, and_false, ↓reduceIte, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact div_self (Nat.cast_ne_zero.mpr hn_pos_nat.ne')
        have hnoise_norm :
            ‖(∑ r : Fin n → Fin n, (χ (zmod2ToMul (noise r)) : ℂ)) /
                (Fintype.card (Fin n → Fin n) : ℂ)‖ ≤ Real.exp (-(a : ℝ) / 5) := by
          rw [hnoise_prod, norm_prod]
          have h1sub_nn : 0 ≤ 1 - 2 * ((a : ℝ) / n) := by
            have h2aR : (2 * a : ℝ) ≤ n := by exact_mod_cast h2a_lt.le
            have : 2 * ((a : ℝ) / n) ≤ 1 := by
              rw [show 2 * ((a : ℝ) / n) = (2 * a : ℝ) / n by ring, div_le_one hn_pos]
              exact h2aR
            linarith
          have hterm_norm (i : Fin n) :
              ‖if charVector χ i = 1 then ((1 - 2 * ((a : ℝ) / n) : ℝ) : ℂ) else 1‖ =
                if charVector χ i ≠ 0 then 1 - 2 * ((a : ℝ) / n) else 1 := by
            rcases zmod2_eq_zero_or_one (charVector χ i) with hzi | hzi
            · simp [hzi]
            · simp only [hzi, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1sub_nn]
          simp_rw [hterm_norm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have hcard_supp : (Finset.univ.filter fun i : Fin n ↦ charVector χ i ≠ 0).card =
              hammingNorm (charVector χ) := rfl
          rw [hcard_supp]
          have hexp_base : 1 - 2 * ((a : ℝ) / n) ≤ Real.exp (-(2 * ((a : ℝ) / n))) := by
            linarith [Real.add_one_le_exp (-(2 * ((a : ℝ) / n)))]
          calc (1 - 2 * ((a : ℝ) / n)) ^ hammingNorm (charVector χ)
              ≤ (Real.exp (-(2 * ((a : ℝ) / n)))) ^ hammingNorm (charVector χ) :=
                pow_le_pow_left₀ h1sub_nn hexp_base _
            _ = Real.exp ((hammingNorm (charVector χ) : ℝ) * (-(2 * ((a : ℝ) / n)))) := by
                rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (-(a : ℝ) / 5) := by
                apply Real.exp_le_exp.mpr
                have hmul := mul_le_mul_of_nonneg_right hwt_ge
                  (show 0 ≤ 2 * ((a : ℝ) / n) by positivity)
                have hsimp : (n : ℝ) / 10 * (2 * ((a : ℝ) / n)) = (a : ℝ) / 5 := by
                  field_simp [hn_pos.ne']
                  ring
                linarith
        calc ‖(∑ x : L, (χ (zmod2ToMul x.1) : ℂ)) / (Fintype.card L : ℂ)‖ *
              ‖(∑ r : Fin n → Fin n, (χ (zmod2ToMul (noise r)) : ℂ)) /
                (Fintype.card (Fin n → Fin n) : ℂ)‖
            ≤ 1 * Real.exp (-(a : ℝ) / 5) :=
              mul_le_mul hL_le1 hnoise_norm (norm_nonneg _) zero_le_one
          _ = Real.exp (-(a : ℝ) / 5) := one_mul _
      · push Not at hdual
        rw [sum_char_subspace_eq_zero L χ hdual, zero_div, norm_zero, zero_mul]
        exact (Real.exp_pos _).le
    -- Compare `charExpect S χ` (on `L × GoodR`) to the full average over `L × (Fin n → Fin n)`.
    have hdiff :
        ‖charExpect S χ -
            (∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
              ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ)‖ ≤
          2 * ((BadR.card : ℝ) / (Fintype.card (Fin n → Fin n) : ℝ)) := by
      set A : ℂ := ∑ x : L, ∑ r ∈ GoodR, (χ (zmod2ToMul (x.1 + noise r)) : ℂ)
      set B : ℂ := ∑ x : L, ∑ r ∈ BadR, (χ (zmod2ToMul (x.1 + noise r)) : ℂ)
      set N_L : ℕ := Fintype.card L
      set N_G : ℕ := GoodR.card
      set N_B : ℕ := BadR.card
      set N_T : ℕ := Fintype.card (Fin n → Fin n)
      have hcharS : charExpect S χ = A / ((N_L * N_G : ℕ) : ℂ) := by
        rw [charExpect_eq, SymmetricMultiset.card_eq]
        change (∑ p : L × GoodR, (χ (zmod2ToMul (p.1.1 + noise p.2.1)) : ℂ)) /
            (Fintype.card (L × GoodR) : ℂ) = _
        rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_coe]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact Finset.sum_coe_sort GoodR fun r ↦ (χ (zmod2ToMul (x.1 + noise r)) : ℂ)
      have hfull_split :
          (∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) = A + B := by
        rw [Fintype.sum_prod_type]
        have hdisj : Disjoint GoodR BadR := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        have hunion : GoodR ∪ BadR = Finset.univ := by
          ext r
          simp only [GoodR, BadR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          omega
        simp_rw [A, B, ← Finset.sum_add_distrib, ← Finset.sum_union hdisj, hunion]
      have hNL_ne : (N_L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hNG_ne : (N_G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hGoodR_pos.ne'
      have hNT_ne : (N_T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hNT_eq : (N_T : ℂ) = (N_G : ℂ) + (N_B : ℂ) := by exact_mod_cast hpart_card.symm
      have hid : A / ((N_L * N_G : ℕ) : ℂ) - (A + B) / ((N_L * N_T : ℕ) : ℂ) =
          (A / ((N_L * N_G : ℕ) : ℂ)) * ((N_B : ℂ) / (N_T : ℂ)) -
            B / ((N_L * N_T : ℕ) : ℂ) := by
        push_cast
        field_simp [hNL_ne, hNG_ne, hNT_ne]
        rw [hNT_eq]
        ring
      have hA_norm : ‖A / ((N_L * N_G : ℕ) : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast]
        have hpos : (0 : ℝ) < (N_L * N_G : ℕ) :=
          Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos hGoodR_pos)
        rw [div_le_one hpos]
        calc ‖A‖ ≤ ∑ x : L, ‖∑ r ∈ GoodR, (χ (zmod2ToMul (x.1 + noise r)) : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ x : L, ∑ r ∈ GoodR, ‖(χ (zmod2ToMul (x.1 + noise r)) : ℂ)‖ :=
              Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
          _ = ((N_L * N_G : ℕ) : ℝ) := by simp [N_L, N_G]
      have hB_norm : ‖B / ((N_L * N_T : ℕ) : ℂ)‖ ≤ (N_B : ℝ) / (N_T : ℝ) := by
        rw [norm_div, Complex.norm_natCast, Nat.cast_mul]
        have hNL_pos : (0 : ℝ) < N_L := Nat.cast_pos.mpr Fintype.card_pos
        have hNT_pos : (0 : ℝ) < N_T := Nat.cast_pos.mpr Fintype.card_pos
        have hB_le : ‖B‖ ≤ (N_L : ℝ) * (N_B : ℝ) := by
          calc ‖B‖ ≤ ∑ x : L, ‖∑ r ∈ BadR, (χ (zmod2ToMul (x.1 + noise r)) : ℂ)‖ := norm_sum_le _ _
            _ ≤ ∑ x : L, ∑ r ∈ BadR, ‖(χ (zmod2ToMul (x.1 + noise r)) : ℂ)‖ :=
                Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
            _ = (N_L : ℝ) * (N_B : ℝ) := by simp [N_L, N_B]
        calc ‖B‖ / ((N_L : ℝ) * (N_T : ℝ))
            ≤ ((N_L : ℝ) * (N_B : ℝ)) / ((N_L : ℝ) * (N_T : ℝ)) := by gcongr
          _ = (N_B : ℝ) / (N_T : ℝ) := mul_div_mul_left _ _ hNL_pos.ne'
      rw [hcharS, hfull_split, hid]
      calc ‖A / ((N_L * N_G : ℕ) : ℂ) * ((N_B : ℂ) / (N_T : ℂ)) - B / ((N_L * N_T : ℕ) : ℂ)‖
          ≤ ‖A / ((N_L * N_G : ℕ) : ℂ) * ((N_B : ℂ) / (N_T : ℂ))‖ +
              ‖B / ((N_L * N_T : ℕ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖A / ((N_L * N_G : ℕ) : ℂ)‖ * ((N_B : ℝ) / (N_T : ℝ)) +
              ‖B / ((N_L * N_T : ℕ) : ℂ)‖ := by
              rw [norm_mul, norm_div (N_B : ℂ) (N_T : ℂ), Complex.norm_natCast,
                Complex.norm_natCast]
        _ ≤ 1 * ((N_B : ℝ) / (N_T : ℝ)) + (N_B : ℝ) / (N_T : ℝ) := by gcongr
        _ = 2 * ((N_B : ℝ) / (N_T : ℝ)) := by ring
    have hexp3_le5 : Real.exp (-(a : ℝ) / 3) ≤ Real.exp (-(a : ℝ) / 5) := by
      apply Real.exp_le_exp.mpr
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
      linarith
    have htri : ‖charExpect S χ‖ ≤
        ‖charExpect S χ -
          (∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
            ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ)‖ +
        ‖(∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
            ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ)‖ := by
      simpa using norm_add_le
        (charExpect S χ -
          (∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
            ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ))
        ((∑ p : L × (Fin n → Fin n), (χ (zmod2ToMul (p.1.1 + noise p.2)) : ℂ)) /
          ((Fintype.card L * Fintype.card (Fin n → Fin n) : ℕ) : ℂ))
    linarith [hBadR_bound, hexp3_le5, hexp5]
  have hExp := (lemma_e_bias_exp_pow (G := Multiplicative (ZMod 2)) n S (by positivity)).mpr hS_bias
  exact ⟨S, L, hSpos, (isExpanderGraph_iff.mp hExp).2.2.2, hL_dim, hS_close⟩

end ExpanderLimitsProof

end Papers.arxiv_0909_5313
