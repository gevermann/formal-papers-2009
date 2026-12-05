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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_0909_5313.Berkowitz
public import Papers.arxiv_0909_5313.MulmuleyRank
public import Papers.arxiv_0909_5313.UniformCircuitTree
public import Papers.arxiv_0909_5313.UniformCircuitTruthTable

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel `NC^1`/`NC^2` Arithmetic and Matrix Products over `ZMod q` and `(ZMod p)[t]/(t^D)`

This module provides:

* **`StageSpec.rewireConst`**: 2-gate, depth-1 routing combinator sending each output either to an
  input wire or to a constant bit `false`/`true`.
* **`TruncPoly p D`**: concrete `CommRing` structure on truncated polynomials `Fin D → ZMod p`
  representing `(ZMod p)[t]/(t^D)` with canonical ring homomorphism `truncHom : (ZMod p)[X] →+*
  TruncPoly p D` and Mulmuley degree preservation.
* **Constant-width `ZMod q` gadgets**: `zmodWidth`, `zmodToBits`, `bitsToZMod`, and `O(1)`-depth
  truth-table stages (`zmodAddStage`, `zmodSubStage`, `zmodNegStage`, `zmodMulStage`,
  `zmodInvStage`, `zmodEqZeroStage`, `zmodMuxStage`, `zmodLiftStage`, `zmodRedStage`,
  `zmodDivPStage`).
* **Parallel matrix arithmetic**: `zmodSumStage` (`NC^1`), `zmodMatMulStage` (`NC^1`),
  `truncPolyMatMulStage` (`NC^1`), and `truncPolyMatProdStage` (`NC^2`).
-/

public section

namespace Papers.arxiv_0909_5313

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Matrix
open scoped Polynomial

/-! ### 2-Gate Depth-1 Constant-Aware Rewiring (`StageSpec.rewireConst`) -/

section RewireConst

namespace StageSpec

/-- 2-gate, depth-1 rewiring combinator: gate `0` is `const false` (wire `inL n`), gate `1` is
`const true` (wire `inL n + 1`), and output `j < outL n` reads wire `src (n, j) < inL n + 2`. -/
def rewireConst (inL outL : ℕ → ℕ) (src : ℕ × ℕ → ℕ)
    (h_wf : ∀ n j, j < outL n → src (n, j) < inL n + 2)
    (h_inPoly : ∃ d, ∀ n, inL n ≤ (n + 2) ^ d)
    (h_outPoly : ∃ d, ∀ n, outL n ≤ (n + 2) ^ d)
    (h_inSpace : ComputableInSpace inL encNat encNat fun n ↦ (encNat n).length)
    (h_outSpace : ComputableInSpace outL encNat encNat fun n ↦ (encNat n).length)
    (h_srcSpace : ComputableInSpace src (encPair encNat encNat) encNat
      fun p ↦ (encPair encNat encNat p).length) : StageSpec where
  inLen := inL
  outLen := outL
  numGates := fun _ ↦ 2
  gateAt := fun p ↦ if p.2 = 0 then (.const false, []) else (.const true, [])
  outputAt := src
  depthBound := fun _ ↦ 1
  gate_wf := fun _ g hg ↦ by
    dsimp only; split_ifs <;> exact ⟨rfl, fun _ hw ↦ by cases hw⟩
  output_wf := h_wf
  inLen_poly := h_inPoly
  outLen_poly := h_outPoly
  numGates_poly := poly_const 2
  inLen_space := h_inSpace
  outLen_space := h_outSpace
  numGates_space := budget_const 2
  gateAt_space :=
    (budget_ite (budget_natIsZero (ComputableInSpace.snd encNat encNat))
      (budget_gate0 (.const false)) (budget_gate0 (.const true))).of_enc_eq fun _ ↦ by
        simp only [decide_eq_true_eq]
  outputAt_space := h_srcSpace
  depth_le := fun n g hg ↦ by
    have hle := stageWireDepth_le_of_layer inL (fun _ ↦ 2)
      (fun p ↦ if p.2 = 0 then (.const false, []) else (.const true, []))
      (fun _ _ _ ↦ by split_ifs <;> exact ⟨rfl, fun _ hw ↦ by cases hw⟩) n
      (fun w ↦ if w < inL n then 0 else 1)
      (fun g' _ ↦ by simp)
      (fun _ _ _ hw ↦ by split_ifs at hw <;> cases hw)
      (inL n + g) (by omega)
    simp only [show ¬(inL n + g < inL n) by omega, ↓reduceIte] at hle
    exact hle

/-- Semantic evaluation of `StageSpec.rewireConst`: input wires evaluate `x`, wire `inL n` is
`false`, and wire `inL n + 1` is `true`. -/
theorem eval_rewireConst (inL outL : ℕ → ℕ) (src : ℕ × ℕ → ℕ)
    (h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace)
    (n : ℕ) (x : ℕ → Bool) {j : ℕ} (hj : j < outL n) :
    (rewireConst inL outL src h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace).eval n x j =
      if src (n, j) < inL n then x (src (n, j)) else decide (src (n, j) = inL n + 1) := by
  let S := rewireConst inL outL src h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace
  have hlt := h_wf n j hj
  rw [StageSpec.eval_eq]
  change S.wireVal n x (src (n, j)) = _
  by_cases h1 : src (n, j) < inL n
  · simp only [h1, ↓reduceIte]
    exact S.wireVal_lt_inLen n x h1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : src (n, j) = inL n
    · rw [h2]
      have hg := S.wireVal_gate n x (g := 0) (by change 0 < 2; omega)
      simp only [Nat.add_zero, show ¬(inL n = inL n + 1) by omega, decide_false] at hg ⊢
      simpa [S, rewireConst, UniformCircuitSpec.boolInterp_const] using hg
    · have h3 : src (n, j) = inL n + 1 := by omega
      rw [h3]
      have hg := S.wireVal_gate n x (g := 1) (by change 1 < 2; omega)
      simp only [decide_true]
      simpa [S, rewireConst, UniformCircuitSpec.boolInterp_const] using hg

/-- Input width of `StageSpec.rewireConst`. -/
theorem inLen_rewireConst (inL outL : ℕ → ℕ) (src : ℕ × ℕ → ℕ)
    (h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace) :
    (rewireConst inL outL src h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace).inLen =
      inL := by rfl

/-- Output width of `StageSpec.rewireConst`. -/
theorem outLen_rewireConst (inL outL : ℕ → ℕ) (src : ℕ × ℕ → ℕ)
    (h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace) :
    (rewireConst inL outL src h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace).outLen =
      outL := by rfl

/-- Depth bound of `StageSpec.rewireConst`. -/
theorem depthBound_rewireConst (inL outL : ℕ → ℕ) (src : ℕ × ℕ → ℕ)
    (h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace) (n : ℕ) :
    (rewireConst inL outL src h_wf h_inPoly h_outPoly h_inSpace h_outSpace h_srcSpace).depthBound
      n = 1 := by rfl

end StageSpec

end RewireConst

/-! ### Truncated Polynomial Ring `TruncPoly p D ≅ (ZMod p)[t]/(t^D)` -/

section TruncatedPolynomials

/-- Truncated polynomial `∑_{d < D} coeff d · t ^ d` in `(ZMod p)[t]/(t ^ D)`. -/
@[ext]
structure TruncPoly (p D : ℕ) where
  /-- Coefficient of `t ^ d` for `d < D`. -/
  coeff : Fin D → ZMod p

namespace TruncPoly

/-- Convert a truncated polynomial to an ordinary polynomial in `(ZMod p)[X]`. -/
noncomputable def toPoly {p D : ℕ} (f : TruncPoly p D) : (ZMod p)[X] :=
  ∑ i : Fin D, Polynomial.monomial i.val (f.coeff i)

/-- Truncate an ordinary polynomial `P ∈ (ZMod p)[X]` modulo `X ^ D`. -/
def ofPoly {p D : ℕ} (P : (ZMod p)[X]) : TruncPoly p D :=
  ⟨fun i ↦ P.coeff i.val⟩

theorem coeff_toPoly {p D : ℕ} (f : TruncPoly p D) (k : ℕ) :
    (toPoly f).coeff k = if h : k < D then f.coeff ⟨k, h⟩ else 0 := by
  unfold toPoly
  change (Polynomial.lcoeff (ZMod p) k) _ = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases h : k < D
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hne
      have : i.val ≠ k := fun heq ↦ hne (Fin.ext heq)
      simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have : i.val ≠ k := by omega
      simp [this]

theorem ofPoly_toPoly {p D : ℕ} (f : TruncPoly p D) : ofPoly (toPoly f) = f := by
  ext i
  simp [ofPoly, coeff_toPoly]

instance {p D : ℕ} : Zero (TruncPoly p D) := ⟨⟨fun _ ↦ 0⟩⟩
instance {p D : ℕ} : One (TruncPoly p D) := ⟨⟨fun i ↦ if i.val = 0 then 1 else 0⟩⟩
instance {p D : ℕ} : Add (TruncPoly p D) := ⟨fun f g ↦ ⟨fun i ↦ f.coeff i + g.coeff i⟩⟩
instance {p D : ℕ} : Neg (TruncPoly p D) := ⟨fun f ↦ ⟨fun i ↦ -f.coeff i⟩⟩
instance {p D : ℕ} : Sub (TruncPoly p D) := ⟨fun f g ↦ ⟨fun i ↦ f.coeff i - g.coeff i⟩⟩
instance {p D : ℕ} : Mul (TruncPoly p D) :=
  ⟨fun f g ↦ ⟨fun k ↦ ∑ a : Fin (k.val + 1),
    f.coeff ⟨a.val, by omega⟩ * g.coeff ⟨k.val - a.val, by omega⟩⟩⟩

theorem coeff_zero {p D : ℕ} (k : Fin D) : (0 : TruncPoly p D).coeff k = 0 := by rfl

theorem coeff_one {p D : ℕ} (k : Fin D) :
    (1 : TruncPoly p D).coeff k = if k.val = 0 then 1 else 0 := by rfl

theorem coeff_add {p D : ℕ} (f g : TruncPoly p D) (k : Fin D) :
    (f + g).coeff k = f.coeff k + g.coeff k := by rfl

theorem coeff_neg {p D : ℕ} (f : TruncPoly p D) (k : Fin D) :
    (-f).coeff k = -f.coeff k := by rfl

theorem coeff_mul {p D : ℕ} (f g : TruncPoly p D) (k : Fin D) :
    (f * g).coeff k = ∑ a : Fin (k.val + 1),
      f.coeff ⟨a.val, by omega⟩ * g.coeff ⟨k.val - a.val, by omega⟩ := by rfl

private theorem ofPoly_mul_eq {p D : ℕ} (P Q : (ZMod p)[X]) :
    ofPoly (p := p) (D := D) (P * Q) = ofPoly P * ofPoly Q := by
  ext k
  rw [coeff_mul]
  change (P * Q).coeff k.val =
    ∑ r : Fin (k.val + 1), P.coeff r.val * Q.coeff (k.val - r.val)
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ P.coeff x * Q.coeff y),
    ← Fin.sum_univ_eq_sum_range]

instance {p D : ℕ} : CommRing (TruncPoly p D) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by ext i; exact add_assoc (a.coeff i) (b.coeff i) (c.coeff i)
  zero_add a := by ext i; exact zero_add (a.coeff i)
  add_zero a := by ext i; exact add_zero (a.coeff i)
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.coeff i)
  add_comm a b := by ext i; exact add_comm (a.coeff i) (b.coeff i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg (a.coeff i) (b.coeff i)
  mul_assoc a b c := by
    have h1 := ofPoly_mul_eq (p := p) (D := D) (toPoly a) (toPoly b)
    have h2 := ofPoly_mul_eq (p := p) (D := D) (toPoly b) (toPoly c)
    rw [ofPoly_toPoly, ofPoly_toPoly] at h1 h2
    have h3 := ofPoly_mul_eq (p := p) (D := D) (toPoly a * toPoly b) (toPoly c)
    have h4 := ofPoly_mul_eq (p := p) (D := D) (toPoly a) (toPoly b * toPoly c)
    rw [h1, ofPoly_toPoly] at h3
    rw [h2, ofPoly_toPoly] at h4
    have hEq := congrArg (ofPoly (p := p) (D := D)) (mul_assoc (toPoly a) (toPoly b) (toPoly c))
    rw [h3, h4] at hEq
    exact hEq
  zero_mul a := by
    ext k; rw [coeff_mul, coeff_zero]
    exact Finset.sum_eq_zero fun r _ ↦ zero_mul (a.coeff ⟨k.val - r.val, by omega⟩)
  mul_zero a := by
    ext k; rw [coeff_mul, coeff_zero]
    exact Finset.sum_eq_zero fun r _ ↦ mul_zero (a.coeff ⟨r.val, by omega⟩)
  one_mul a := by
    ext k
    rw [coeff_mul]
    simp_rw [coeff_one]
    rw [Finset.sum_eq_single (0 : Fin (k.val + 1))]
    · simp
    · intro r _ hr
      have : r.val ≠ 0 := fun h ↦ hr (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  mul_one a := by
    ext k
    rw [coeff_mul]
    simp_rw [coeff_one]
    rw [Finset.sum_eq_single ⟨k.val, Nat.lt_succ_self _⟩]
    · simp
    · intro r _ hr
      have : k.val - r.val ≠ 0 := by
        have hne : r.val ≠ k.val := fun h ↦ hr (Fin.ext h)
        omega
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  left_distrib a b c := by
    ext k
    simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ left_distrib _ _ _
  right_distrib a b c := by
    ext k
    simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ right_distrib _ _ _
  mul_comm a b := by
    ext k
    simp only [coeff_mul]
    refine Finset.sum_bij (fun (r : Fin (k.val + 1)) _ ↦
        (⟨k.val - r.val, by omega⟩ : Fin (k.val + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
      (fun r _ ↦ ⟨⟨k.val - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
      fun r _ ↦ ?_
    dsimp only
    rw [mul_comm]
    congr 2; ext; dsimp only; omega

/-- Canonical truncation ring homomorphism `(ZMod p)[X] →+* TruncPoly p D`. -/
def truncHom (p D : ℕ) : (ZMod p)[X] →+* TruncPoly p D where
  toFun := ofPoly
  map_one' := by
    ext i
    rw [coeff_one]
    change (1 : (ZMod p)[X]).coeff i.val = _
    simp [Polynomial.coeff_one]
  map_mul' := ofPoly_mul_eq
  map_zero' := by ext i; rfl
  map_add' P Q := by ext i; exact Polynomial.coeff_add P Q i.val

theorem truncHom_coeff {p D : ℕ} (P : (ZMod p)[X]) (k : Fin D) :
    (truncHom p D P).coeff k = P.coeff k.val := by rfl

/-- If every coefficient of `P` of degree `≥ D` vanishes, then `truncHom p D P = 0 ↔ P = 0`. -/
theorem truncHom_eq_zero_iff {p D : ℕ} {P : (ZMod p)[X]} (hdeg : ∀ d ≥ D, P.coeff d = 0) :
    truncHom p D P = 0 ↔ P = 0 := by
  constructor
  · intro h0
    ext d
    by_cases hd : d < D
    · have := congrArg (fun f : TruncPoly p D ↦ f.coeff ⟨d, hd⟩) h0
      simpa [truncHom, ofPoly, coeff_zero] using this
    · exact hdeg d (by omega)
  · rintro rfl; exact map_zero _

/-- Every entry of `mulmuleyPolyMat A` has `X`-degree `< m + n`, so every coefficient of
`(mulmuleyPolyMat A).charpoly` vanishes in degrees `≥ (m + n) ^ 2 + 1`. -/
theorem mulmuley_charpoly_coeff_zero_of_ge {p m n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (k d : ℕ) (hd : (m + n) ^ 2 + 1 ≤ d) :
    ((mulmuleyPolyMat A).charpoly.coeff k).coeff d = 0 := by
  set N := m + n
  have hentry : ∀ (i j : Fin N) (r : ℕ), N ≤ r → (mulmuleyPolyMat A i j).coeff r = 0 := by
    intro i j r hr
    rw [mulmuleyPolyMat_apply, Polynomial.coeff_X_pow_mul']
    split_ifs with h1
    · rw [Polynomial.coeff_C]; simp [show r - i.val ≠ 0 by omega]
    · rfl
  have hprod_deg : ∀ {s : ℕ} (f : Fin s → (ZMod p)[X]),
      (∀ t, ∀ r ≥ N, (f t).coeff r = 0) →
      ∀ r ≥ s * N + 1, (∏ t : Fin s, f t).coeff r = 0 := by
    intro s
    induction s with
    | zero =>
      intro f _ r hr
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
      simp [show r ≠ 0 by omega]
    | succ s ih =>
      intro f hf r hr
      rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hxsum := Finset.mem_antidiagonal.mp hx
      by_cases h1 : N ≤ x.1
      · rw [hf 0 x.1 h1, zero_mul]
      · have h2 : s * N + 1 ≤ x.2 := by rw [Nat.succ_mul] at hr; omega
        rw [ih (fun t ↦ f t.succ) (fun t ↦ hf t.succ) x.2 h2, mul_zero]
  have hdet_deg : ∀ (I : Finset (Fin N)) (r : ℕ), I.card * N + 1 ≤ r →
      (((mulmuleyPolyMat A).submatrix (Subtype.val : I → Fin N)
        (Subtype.val : I → Fin N)).det).coeff r = 0 := by
    intro I r hr
    rw [Matrix.det_apply]
    change (Polynomial.lcoeff (ZMod p) r) _ = 0
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
    have hcard : Fintype.card I = I.card := Fintype.card_coe I
    let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq hcard).symm
    have hprod_eq : ∏ i : I, (mulmuleyPolyMat A) (σ i).val i.val =
        ∏ t : Fin I.card, (mulmuleyPolyMat A) (σ (e t)).val (e t).val :=
      (Fintype.prod_equiv e (fun t ↦ (mulmuleyPolyMat A) (σ (e t)).val (e t).val)
        (fun i ↦ (mulmuleyPolyMat A) (σ i).val i.val) (fun _ ↦ rfl)).symm
    simp only [Matrix.submatrix_apply]
    rw [hprod_eq, hprod_deg _ (fun t ↦ hentry _ _) r hr, mul_zero]
  by_cases hk : k ≤ N
  · rw [charpoly_coeff_eq_sum_principal_minors (mulmuleyPolyMat A) k hk]
    change (Polynomial.lcoeff (ZMod p) d) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    simp only [Polynomial.lcoeff_apply]
    have hpow : (-1 : (ZMod p)[X]) ^ (N - k) = Polynomial.C ((-1 : ZMod p) ^ (N - k)) := by simp
    rw [hpow, Polynomial.coeff_C_mul]
    have hIcard : I.card = N - k := (Finset.mem_powersetCard.mp hI).2
    have hle : I.card * N + 1 ≤ d := by
      have : I.card ≤ N := by omega
      have hmul : I.card * N ≤ N * N := Nat.mul_le_mul_right N this
      rw [sq] at hd; omega
    rw [hdet_deg I d hle, mul_zero]
  · have hdeg : (mulmuleyPolyMat A).charpoly.natDegree = N := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hlt : (mulmuleyPolyMat A).charpoly.natDegree < k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, Polynomial.coeff_zero]

/-- **Berkowitz-Mulmuley bridge over `TruncPoly`**: for `D = (m + n)^2 + 1` and `k ≤ m + n`,
the `(m + n - k)`-th coefficient of `(mulmuleyPolyMat A).charpoly` vanishes iff the `k`-th
entry of `berkowitzVec` over `TruncPoly p D` vanishes! -/
theorem berkowitzVec_trunc_mulmuley_eq_zero_iff {p m n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin m) (Fin n) (ZMod p)) (k : Fin (m + n + 1)) :
    berkowitzVec (m + n) ((mulmuleyPolyMat A).map (truncHom p ((m + n) ^ 2 + 1))) k = 0 ↔
      (mulmuleyPolyMat A).charpoly.coeff (m + n - k.val) = 0 := by
  rw [berkowitzVec_eq_charpoly_coeff, Matrix.charpoly_map, Polynomial.coeff_map]
  exact truncHom_eq_zero_iff (mulmuley_charpoly_coeff_zero_of_ge A (m + n - k.val))

end TruncPoly

end TruncatedPolynomials

/-! ### Constant-Width `ZMod q` Bit Encodings and `O(1)`-Depth Truth-Table Gadgets -/

section ZModGadgets

/-- Constant bit-width `Nat.clog 2 (max 2 q)` for elements of `ZMod q`. -/
def zmodWidth (q : ℕ) : ℕ :=
  Nat.clog 2 (max 2 q)

theorem zmodWidth_pos (q : ℕ) : 0 < zmodWidth q := by
  unfold zmodWidth
  have : 1 < max 2 q := by omega
  exact (Nat.clog_pos one_lt_two this)

theorem le_two_pow_zmodWidth (q : ℕ) : q ≤ 2 ^ zmodWidth q := by
  unfold zmodWidth
  exact (le_max_right 2 q).trans (Nat.le_pow_clog one_lt_two (max 2 q))

/-- Little-endian binary encoding of `z : ZMod q`. -/
def zmodToBits (q : ℕ) (z : ZMod q) (i : ℕ) : Bool :=
  z.val.testBit i

theorem zmodToBits_zero (q i : ℕ) : zmodToBits q 0 i = false := by
  unfold zmodToBits
  simp [ZMod.val_zero]

theorem zmodToBits_one {q : ℕ} [Fact (1 < q)] (i : ℕ) :
    zmodToBits q 1 i = decide (i = 0) := by
  unfold zmodToBits
  rw [ZMod.val_one q]
  cases i with
  | zero => simp
  | succ k => simp [Nat.testBit_succ]

/-- Decode `zmodWidth q` little-endian bits into `ZMod q`. -/
def bitsToZMod (q : ℕ) (x : ℕ → Bool) : ZMod q :=
  ((∑ i ∈ Finset.range (zmodWidth q), if x i then 2 ^ i else 0 : ℕ) : ZMod q)

/-- Exact natural-number value decoded from `w` little-endian bits. -/
private def bitsToNat (w : ℕ) (x : ℕ → Bool) : ℕ :=
  ∑ i ∈ Finset.range w, if x i then 2 ^ i else 0

private theorem bitsToNat_testBit (w : ℕ) (m : ℕ) (hm : m < 2 ^ w) :
    bitsToNat w (fun i ↦ m.testBit i) = m := by
  induction w generalizing m with
  | zero => simp [bitsToNat]; omega
  | succ w ih =>
    unfold bitsToNat
    rw [Finset.sum_range_succ']
    have hdiv : m / 2 < 2 ^ w := by rw [pow_succ'] at hm; omega
    have hih := ih (m / 2) hdiv
    have hshift : ∑ k ∈ Finset.range w, (if m.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * bitsToNat w (fun k ↦ (m / 2).testBit k) := by
      unfold bitsToNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [hshift, hih, pow_zero]
    dsimp only
    simp only [Nat.testBit_zero]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

theorem bitsToZMod_zmodToBits {q : ℕ} [NeZero q] (z : ZMod q) :
    bitsToZMod q (zmodToBits q z) = z := by
  unfold bitsToZMod zmodToBits
  have hlt : z.val < 2 ^ zmodWidth q := lt_of_lt_of_le (ZMod.val_lt z) (le_two_pow_zmodWidth q)
  change ((bitsToNat (zmodWidth q) fun i ↦ z.val.testBit i : ℕ) : ZMod q) = z
  rw [bitsToNat_testBit (zmodWidth q) z.val hlt, ZMod.natCast_zmod_val]

theorem bitsToZMod_congr (q : ℕ) {x₁ x₂ : ℕ → Bool}
    (h : ∀ i < zmodWidth q, x₁ i = x₂ i) : bitsToZMod q x₁ = bitsToZMod q x₂ := by
  unfold bitsToZMod
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [h i (Finset.mem_range.mp hi)]

/-- Helper: compile any binary function `f : ZMod q₁ → ZMod q₂ → ZMod q₃` into an `O(1)`-depth
`StageSpec` via `StageSpec.ofTruthTable`. -/
def zmodBinOpStage (q₁ q₂ q₃ : ℕ) (f : ZMod q₁ → ZMod q₂ → ZMod q₃) : StageSpec :=
  StageSpec.ofTruthTable (wIn := zmodWidth q₁ + zmodWidth q₂) (wOut := zmodWidth q₃)
    fun v j ↦
      let a := bitsToZMod q₁ (fun i ↦ if h : i < zmodWidth q₁ then v ⟨i, by omega⟩ else false)
      let b := bitsToZMod q₂ (fun i ↦ if h : i < zmodWidth q₂ then
        v ⟨zmodWidth q₁ + i, by omega⟩ else false)
      zmodToBits q₃ (f a b) j.val

theorem eval_zmodBinOpStage {q₁ q₂ q₃ : ℕ} [NeZero q₁] [NeZero q₂]
    (f : ZMod q₁ → ZMod q₂ → ZMod q₃) (n : ℕ) (x : ℕ → Bool) (a : ZMod q₁) (b : ZMod q₂)
    (ha : ∀ i < zmodWidth q₁, x i = zmodToBits q₁ a i)
    (hb : ∀ i < zmodWidth q₂, x (zmodWidth q₁ + i) = zmodToBits q₂ b i)
    {j : ℕ} (hj : j < zmodWidth q₃) :
    (zmodBinOpStage q₁ q₂ q₃ f).eval n x j = zmodToBits q₃ (f a b) j := by
  unfold zmodBinOpStage
  rw [StageSpec.eval_ofTruthTable _ n x hj]
  dsimp only
  have ha' : bitsToZMod q₁ (fun i ↦ if h : i < zmodWidth q₁ then x i else false) = a := by
    rw [bitsToZMod_congr q₁ (x₂ := zmodToBits q₁ a) (fun i hi ↦ by simp [hi, ha i hi]),
      bitsToZMod_zmodToBits]
  have hb' : bitsToZMod q₂ (fun i ↦ if h : i < zmodWidth q₂ then
      x (zmodWidth q₁ + i) else false) = b := by
    rw [bitsToZMod_congr q₂ (x₂ := zmodToBits q₂ b) (fun i hi ↦ by simp [hi, hb i hi]),
      bitsToZMod_zmodToBits]
  rw [ha', hb']

/-- Helper: compile any unary function `f : ZMod q₁ → ZMod q₂` into an `O(1)`-depth `StageSpec`. -/
def zmodUnOpStage (q₁ q₂ : ℕ) (f : ZMod q₁ → ZMod q₂) : StageSpec :=
  StageSpec.ofTruthTable (wIn := zmodWidth q₁) (wOut := zmodWidth q₂)
    fun v j ↦
      let a := bitsToZMod q₁ (fun i ↦ if h : i < zmodWidth q₁ then v ⟨i, h⟩ else false)
      zmodToBits q₂ (f a) j.val

theorem eval_zmodUnOpStage {q₁ q₂ : ℕ} [NeZero q₁]
    (f : ZMod q₁ → ZMod q₂) (n : ℕ) (x : ℕ → Bool) (a : ZMod q₁)
    (ha : ∀ i < zmodWidth q₁, x i = zmodToBits q₁ a i) {j : ℕ} (hj : j < zmodWidth q₂) :
    (zmodUnOpStage q₁ q₂ f).eval n x j = zmodToBits q₂ (f a) j := by
  unfold zmodUnOpStage
  rw [StageSpec.eval_ofTruthTable _ n x hj]
  dsimp only
  have ha' : bitsToZMod q₁ (fun i ↦ if h : i < zmodWidth q₁ then x i else false) = a := by
    rw [bitsToZMod_congr q₁ (x₂ := zmodToBits q₁ a) (fun i hi ↦ by simp [hi, ha i hi]),
      bitsToZMod_zmodToBits]
  rw [ha']

/-- `O(1)`-depth `ZMod q` addition stage. -/
def zmodAddStage (q : ℕ) : StageSpec := zmodBinOpStage q q q (· + ·)
/-- `O(1)`-depth `ZMod q` subtraction stage. -/
def zmodSubStage (q : ℕ) : StageSpec := zmodBinOpStage q q q (· - ·)
/-- `O(1)`-depth `ZMod q` negation stage. -/
def zmodNegStage (q : ℕ) : StageSpec := zmodUnOpStage q q (- ·)
/-- `O(1)`-depth `ZMod q` multiplication stage. -/
def zmodMulStage (q : ℕ) : StageSpec := zmodBinOpStage q q q (· * ·)
/-- `O(1)`-depth `ZMod p` field inversion stage (`0⁻¹ = 0`). -/
def zmodInvStage (p : ℕ) : StageSpec := zmodUnOpStage p p (·⁻¹)

theorem eval_zmodAddStage {q : ℕ} [NeZero q] (n : ℕ) (x : ℕ → Bool) (a b : ZMod q)
    (ha : ∀ i < zmodWidth q, x i = zmodToBits q a i)
    (hb : ∀ i < zmodWidth q, x (zmodWidth q + i) = zmodToBits q b i)
    {j : ℕ} (hj : j < zmodWidth q) :
    (zmodAddStage q).eval n x j = zmodToBits q (a + b) j :=
  eval_zmodBinOpStage (· + ·) n x a b ha hb hj

theorem eval_zmodSubStage {q : ℕ} [NeZero q] (n : ℕ) (x : ℕ → Bool) (a b : ZMod q)
    (ha : ∀ i < zmodWidth q, x i = zmodToBits q a i)
    (hb : ∀ i < zmodWidth q, x (zmodWidth q + i) = zmodToBits q b i)
    {j : ℕ} (hj : j < zmodWidth q) :
    (zmodSubStage q).eval n x j = zmodToBits q (a - b) j :=
  eval_zmodBinOpStage (· - ·) n x a b ha hb hj

theorem eval_zmodNegStage {q : ℕ} [NeZero q] (n : ℕ) (x : ℕ → Bool) (a : ZMod q)
    (ha : ∀ i < zmodWidth q, x i = zmodToBits q a i) {j : ℕ} (hj : j < zmodWidth q) :
    (zmodNegStage q).eval n x j = zmodToBits q (-a) j :=
  eval_zmodUnOpStage (- ·) n x a ha hj

theorem eval_zmodMulStage {q : ℕ} [NeZero q] (n : ℕ) (x : ℕ → Bool) (a b : ZMod q)
    (ha : ∀ i < zmodWidth q, x i = zmodToBits q a i)
    (hb : ∀ i < zmodWidth q, x (zmodWidth q + i) = zmodToBits q b i)
    {j : ℕ} (hj : j < zmodWidth q) :
    (zmodMulStage q).eval n x j = zmodToBits q (a * b) j :=
  eval_zmodBinOpStage (· * ·) n x a b ha hb hj

theorem eval_zmodInvStage {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℕ → Bool) (a : ZMod p)
    (ha : ∀ i < zmodWidth p, x i = zmodToBits p a i) {j : ℕ} (hj : j < zmodWidth p) :
    (zmodInvStage p).eval n x j = zmodToBits p a⁻¹ j :=
  eval_zmodUnOpStage (·⁻¹) n x a ha hj

theorem depthBound_zmodAddStage (q : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodAddStage q).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodSubStage (q : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodSubStage q).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodNegStage (q : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodNegStage q).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodMulStage (q : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodMulStage q).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodInvStage (p : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodInvStage p).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

/-- `O(1)`-depth zero-test stage `z ↦ decide (z = 0)` on `ZMod q`. -/
def zmodEqZeroStage (q : ℕ) : StageSpec :=
  StageSpec.ofTruthTable (wIn := zmodWidth q) (wOut := 1) fun v _ ↦
    let a := bitsToZMod q (fun i ↦ if h : i < zmodWidth q then v ⟨i, h⟩ else false)
    decide (a = 0)

theorem eval_zmodEqZeroStage {q : ℕ} [NeZero q] (n : ℕ) (x : ℕ → Bool) (a : ZMod q)
    (ha : ∀ i < zmodWidth q, x i = zmodToBits q a i) :
    (zmodEqZeroStage q).eval n x 0 = decide (a = 0) := by
  unfold zmodEqZeroStage
  rw [StageSpec.eval_ofTruthTable _ n x (by omega)]
  dsimp only
  have ha' : bitsToZMod q (fun i ↦ if h : i < zmodWidth q then x i else false) = a := by
    rw [bitsToZMod_congr q (x₂ := zmodToBits q a) (fun i hi ↦ by simp [hi, ha i hi]),
      bitsToZMod_zmodToBits]
  rw [ha']

/-- `O(1)`-depth multiplexer `(c, a, b) ↦ if c then a else b` on `ZMod q`. -/
def zmodMuxStage (q : ℕ) : StageSpec :=
  StageSpec.ofTruthTable (wIn := 1 + zmodWidth q + zmodWidth q) (wOut := zmodWidth q)
    fun v j ↦ if v ⟨0, by omega⟩ then v ⟨1 + j.val, by omega⟩
      else v ⟨1 + zmodWidth q + j.val, by omega⟩

theorem eval_zmodMuxStage (q : ℕ) (n : ℕ) (x : ℕ → Bool) (c : Bool) (a b : ZMod q)
    (hc : x 0 = c)
    (ha : ∀ i < zmodWidth q, x (1 + i) = zmodToBits q a i)
    (hb : ∀ i < zmodWidth q, x (1 + zmodWidth q + i) = zmodToBits q b i)
    {j : ℕ} (hj : j < zmodWidth q) :
    (zmodMuxStage q).eval n x j = zmodToBits q (if c then a else b) j := by
  unfold zmodMuxStage
  rw [StageSpec.eval_ofTruthTable _ n x hj]
  dsimp only
  simp only [hc, ha j hj, hb j hj]
  cases c <;> rfl

/-- `O(1)`-depth lift `ZMod p → ZMod (p ^ E)` sending `z ↦ (z.val : ZMod (p ^ E))`. -/
def zmodLiftStage (p E : ℕ) : StageSpec :=
  zmodUnOpStage p (p ^ E) fun z ↦ (z.val : ZMod (p ^ E))

/-- `O(1)`-depth reduction `ZMod (p ^ E₁) → ZMod (p ^ E₂)` (`E₂ ≤ E₁`) via `ZMod.castHom`. -/
def zmodRedStage (p E₁ E₂ : ℕ) (h : E₂ ≤ E₁) : StageSpec :=
  zmodUnOpStage (p ^ E₁) (p ^ E₂) (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ E₂)))

/-- `O(1)`-depth exact `/ p` division stage `ZMod (p ^ (E + 1)) → ZMod (p ^ E)`. -/
def zmodDivPStage (p E : ℕ) : StageSpec :=
  zmodUnOpStage (p ^ (E + 1)) (p ^ E) fun z ↦ ((z.val / p : ℕ) : ZMod (p ^ E))

theorem eval_zmodLiftStage {p : ℕ} [NeZero p] (E : ℕ) (n : ℕ) (x : ℕ → Bool) (a : ZMod p)
    (ha : ∀ i < zmodWidth p, x i = zmodToBits p a i) {j : ℕ} (hj : j < zmodWidth (p ^ E)) :
    (zmodLiftStage p E).eval n x j = zmodToBits (p ^ E) (a.val : ZMod (p ^ E)) j :=
  eval_zmodUnOpStage (fun z : ZMod p ↦ (z.val : ZMod (p ^ E))) n x a ha hj

theorem eval_zmodRedStage {p : ℕ} [NeZero p] (E₁ E₂ : ℕ) (h : E₂ ≤ E₁) (n : ℕ) (x : ℕ → Bool)
    (a : ZMod (p ^ E₁)) (ha : ∀ i < zmodWidth (p ^ E₁), x i = zmodToBits (p ^ E₁) a i)
    {j : ℕ} (hj : j < zmodWidth (p ^ E₂)) :
    (zmodRedStage p E₁ E₂ h).eval n x j =
      zmodToBits (p ^ E₂) (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ E₂)) a) j :=
  eval_zmodUnOpStage (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ E₂))) n x a ha hj

theorem eval_zmodDivPStage {p : ℕ} [NeZero p] (E : ℕ) (n : ℕ) (x : ℕ → Bool)
    (a : ZMod (p ^ (E + 1)))
    (ha : ∀ i < zmodWidth (p ^ (E + 1)), x i = zmodToBits (p ^ (E + 1)) a i)
    {j : ℕ} (hj : j < zmodWidth (p ^ E)) :
    (zmodDivPStage p E).eval n x j = zmodToBits (p ^ E) ((a.val / p : ℕ) : ZMod (p ^ E)) j :=
  eval_zmodUnOpStage (fun z : ZMod (p ^ (E + 1)) ↦ ((z.val / p : ℕ) : ZMod (p ^ E))) n x a ha hj

theorem depthBound_zmodLiftStage (p E : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodLiftStage p E).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodRedStage (p E₁ E₂ : ℕ) (h : E₂ ≤ E₁) :
    ∃ C : ℕ, ∀ n, (zmodRedStage p E₁ E₂ h).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodDivPStage (p E : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodDivPStage p E).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

/-- `O(1)`-depth 2-bit OR combiner for `treeFold` reductions. -/
def boolOrStage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 2) (wOut := 1) fun v _ ↦ v ⟨0, by omega⟩ || v ⟨1, by omega⟩

/-- `O(1)`-depth 2-bit AND combiner for `treeFold` reductions. -/
def boolAndStage : StageSpec :=
  StageSpec.ofTruthTable (wIn := 2) (wOut := 1) fun v _ ↦ v ⟨0, by omega⟩ && v ⟨1, by omega⟩

theorem eval_boolOrStage (n : ℕ) (x : ℕ → Bool) :
    boolOrStage.eval n x 0 = (x 0 || x 1) := by
  unfold boolOrStage
  rw [StageSpec.eval_ofTruthTable _ n x (by omega)]

theorem eval_boolAndStage (n : ℕ) (x : ℕ → Bool) :
    boolAndStage.eval n x 0 = (x 0 && x 1) := by
  unfold boolAndStage
  rw [StageSpec.eval_ofTruthTable _ n x (by omega)]

theorem inLen_zmodBinOpStage (q₁ q₂ q₃ : ℕ) (f : ZMod q₁ → ZMod q₂ → ZMod q₃) :
    (zmodBinOpStage q₁ q₂ q₃ f).inLen = fun _ ↦ zmodWidth q₁ + zmodWidth q₂ :=
  StageSpec.inLen_ofTruthTable _

theorem outLen_zmodBinOpStage (q₁ q₂ q₃ : ℕ) (f : ZMod q₁ → ZMod q₂ → ZMod q₃) :
    (zmodBinOpStage q₁ q₂ q₃ f).outLen = fun _ ↦ zmodWidth q₃ :=
  StageSpec.outLen_ofTruthTable _

theorem inLen_zmodUnOpStage (q₁ q₂ : ℕ) (f : ZMod q₁ → ZMod q₂) :
    (zmodUnOpStage q₁ q₂ f).inLen = fun _ ↦ zmodWidth q₁ :=
  StageSpec.inLen_ofTruthTable _

theorem outLen_zmodUnOpStage (q₁ q₂ : ℕ) (f : ZMod q₁ → ZMod q₂) :
    (zmodUnOpStage q₁ q₂ f).outLen = fun _ ↦ zmodWidth q₂ :=
  StageSpec.outLen_ofTruthTable _

theorem inLen_zmodAddStage (q : ℕ) : (zmodAddStage q).inLen = fun _ ↦ 2 * zmodWidth q := by
  rw [zmodAddStage, inLen_zmodBinOpStage]; funext _; omega

theorem outLen_zmodAddStage (q : ℕ) : (zmodAddStage q).outLen = fun _ ↦ zmodWidth q :=
  outLen_zmodBinOpStage q q q _

theorem inLen_zmodSubStage (q : ℕ) : (zmodSubStage q).inLen = fun _ ↦ 2 * zmodWidth q := by
  rw [zmodSubStage, inLen_zmodBinOpStage]; funext _; omega

theorem outLen_zmodSubStage (q : ℕ) : (zmodSubStage q).outLen = fun _ ↦ zmodWidth q :=
  outLen_zmodBinOpStage q q q _

theorem inLen_zmodNegStage (q : ℕ) : (zmodNegStage q).inLen = fun _ ↦ zmodWidth q :=
  inLen_zmodUnOpStage q q _

theorem outLen_zmodNegStage (q : ℕ) : (zmodNegStage q).outLen = fun _ ↦ zmodWidth q :=
  outLen_zmodUnOpStage q q _

theorem inLen_zmodMulStage (q : ℕ) : (zmodMulStage q).inLen = fun _ ↦ 2 * zmodWidth q := by
  rw [zmodMulStage, inLen_zmodBinOpStage]; funext _; omega

theorem outLen_zmodMulStage (q : ℕ) : (zmodMulStage q).outLen = fun _ ↦ zmodWidth q :=
  outLen_zmodBinOpStage q q q _

theorem inLen_zmodInvStage (p : ℕ) :
    (zmodInvStage p).inLen = fun _ ↦ zmodWidth p :=
  inLen_zmodUnOpStage p p _

theorem outLen_zmodInvStage (p : ℕ) :
    (zmodInvStage p).outLen = fun _ ↦ zmodWidth p :=
  outLen_zmodUnOpStage p p _

theorem inLen_zmodEqZeroStage (q : ℕ) : (zmodEqZeroStage q).inLen = fun _ ↦ zmodWidth q :=
  StageSpec.inLen_ofTruthTable _

theorem outLen_zmodEqZeroStage (q : ℕ) : (zmodEqZeroStage q).outLen = fun _ ↦ 1 :=
  StageSpec.outLen_ofTruthTable _

theorem inLen_zmodMuxStage (q : ℕ) :
    (zmodMuxStage q).inLen = fun _ ↦ 1 + zmodWidth q + zmodWidth q :=
  StageSpec.inLen_ofTruthTable _

theorem outLen_zmodMuxStage (q : ℕ) : (zmodMuxStage q).outLen = fun _ ↦ zmodWidth q :=
  StageSpec.outLen_ofTruthTable _

theorem inLen_zmodLiftStage (p E : ℕ) : (zmodLiftStage p E).inLen = fun _ ↦ zmodWidth p :=
  inLen_zmodUnOpStage p (p ^ E) _

theorem outLen_zmodLiftStage (p E : ℕ) : (zmodLiftStage p E).outLen = fun _ ↦ zmodWidth (p ^ E) :=
  outLen_zmodUnOpStage p (p ^ E) _

theorem inLen_zmodRedStage (p E₁ E₂ : ℕ) (h : E₂ ≤ E₁) :
    (zmodRedStage p E₁ E₂ h).inLen = fun _ ↦ zmodWidth (p ^ E₁) :=
  inLen_zmodUnOpStage (p ^ E₁) (p ^ E₂) _

theorem outLen_zmodRedStage (p E₁ E₂ : ℕ) (h : E₂ ≤ E₁) :
    (zmodRedStage p E₁ E₂ h).outLen = fun _ ↦ zmodWidth (p ^ E₂) :=
  outLen_zmodUnOpStage (p ^ E₁) (p ^ E₂) _

theorem inLen_zmodDivPStage (p E : ℕ) :
    (zmodDivPStage p E).inLen = fun _ ↦ zmodWidth (p ^ (E + 1)) :=
  inLen_zmodUnOpStage (p ^ (E + 1)) (p ^ E) _

theorem outLen_zmodDivPStage (p E : ℕ) :
    (zmodDivPStage p E).outLen = fun _ ↦ zmodWidth (p ^ E) :=
  outLen_zmodUnOpStage (p ^ (E + 1)) (p ^ E) _

theorem inLen_boolOrStage : boolOrStage.inLen = fun _ ↦ 2 := StageSpec.inLen_ofTruthTable _
theorem outLen_boolOrStage : boolOrStage.outLen = fun _ ↦ 1 := StageSpec.outLen_ofTruthTable _
theorem inLen_boolAndStage : boolAndStage.inLen = fun _ ↦ 2 := StageSpec.inLen_ofTruthTable _
theorem outLen_boolAndStage : boolAndStage.outLen = fun _ ↦ 1 := StageSpec.outLen_ofTruthTable _

theorem depthBound_zmodBinOpStage (q₁ q₂ q₃ : ℕ) (f : ZMod q₁ → ZMod q₂ → ZMod q₃) :
    ∃ C : ℕ, ∀ n, (zmodBinOpStage q₁ q₂ q₃ f).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodUnOpStage (q₁ q₂ : ℕ) (f : ZMod q₁ → ZMod q₂) :
    ∃ C : ℕ, ∀ n, (zmodUnOpStage q₁ q₂ f).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodEqZeroStage (q : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodEqZeroStage q).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_zmodMuxStage (q : ℕ) :
    ∃ C : ℕ, ∀ n, (zmodMuxStage q).depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_boolOrStage : ∃ C : ℕ, ∀ n, boolOrStage.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

theorem depthBound_boolAndStage : ∃ C : ℕ, ∀ n, boolAndStage.depthBound n = C :=
  StageSpec.depthBound_ofTruthTable _

end ZModGadgets

/-! ### Parallel `NC^1` Sums and Matrix Products over `ZMod q` and `TruncPoly p D` -/

section ParallelSumsAndProducts

/-- `NC^1` parallel sum of `M n` elements of `ZMod q`, using `rewireConst` zero-padding and
`StageSpec.treeFold` over `zmodAddStage q`. Depth is `O(log (M n) + 1)`. -/
def zmodSumStage (q : ℕ) (M : ℕ → ℕ)
    (hM_poly : ∃ d, ∀ n, M n ≤ (n + 2) ^ d)
    (hM_space : ComputableInSpace M encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let B := zmodWidth q
  let D (n : ℕ) : ℕ := Nat.clog 2 (max 2 (M n))
  have hmax_space : ComputableInSpace (fun n ↦ max 2 (M n)) encNat encNat
      fun n ↦ (encNat n).length :=
    (budget_ite (budget_natLt hM_space (budget_const 2)) (budget_const 2) hM_space).of_enc_eq
      fun n ↦ by congr 1; simp only [decide_eq_true_eq]; split_ifs <;> omega
  have hD_pos : ∀ n, 1 ≤ D n := fun n ↦
    Nat.clog_pos one_lt_two (by omega : 1 < max 2 (M n))
  have hD_space : ComputableInSpace D encNat encNat fun n ↦ (encNat n).length :=
    budget_clog2 hmax_space
  have hP_poly : ∃ d, ∀ n, 2 ^ D n ≤ (n + 2) ^ d := by
    obtain ⟨d, hd⟩ := hM_poly
    refine ⟨d + 2, fun n ↦ ?_⟩
    have hle : 2 ^ D n ≤ 2 * max 2 (M n) := by
      have hpos : 0 < D n := hD_pos n
      have hlt : 2 ^ (D n - 1) < max 2 (M n) := by
        by_contra hge; push Not at hge
        have : D n ≤ D n - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
        omega
      have hpow : 2 ^ D n = 2 * 2 ^ (D n - 1) := by rw [← pow_succ']; congr 1; omega
      omega
    have hm_le : max 2 (M n) ≤ (n + 2) ^ (d + 1) := by
      have h1 : 2 ≤ (n + 2) ^ (d + 1) :=
        le_trans (by omega : 2 ≤ n + 2) (Nat.le_self_pow (by omega) _)
      have h2 : M n ≤ (n + 2) ^ (d + 1) :=
        (hd n).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact max_le h1 h2
    calc 2 ^ D n ≤ 2 * (n + 2) ^ (d + 1) := le_trans hle (Nat.mul_le_mul_left 2 hm_le)
      _ ≤ (n + 2) * (n + 2) ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 2) ^ (d + 2) := (pow_succ' _ _).symm
  have hP_space : ComputableInSpace (fun n ↦ 2 ^ D n) encNat encNat
      fun n ↦ (encNat n).length :=
    budget_powClog2 hmax_space
  let pad : StageSpec := StageSpec.rewireConst
    (fun n ↦ M n * B) (fun n ↦ 2 ^ D n * B)
    (fun p ↦ if p.2 < M p.1 * B then p.2 else M p.1 * B)
    (fun n j _ ↦ by dsimp only; split_ifs <;> omega)
    (poly_mul hM_poly (poly_const B))
    (poly_mul hP_poly (poly_const B))
    (budget_natMul hM_space (budget_const B))
    (budget_natMul hP_space (budget_const B))
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hj := ComputableInSpace.snd encNat encNat
      have hMB := budget_natMul (budget_comp_linear hM_space hn) (budget_const B)
      exact (budget_ite (budget_natLt hj hMB) hj hMB).of_enc_eq fun _ ↦ by
        simp only [decide_eq_true_eq])
  let fold : StageSpec := StageSpec.treeFold (fun _ ↦ B) D (zmodAddStage q)
    (poly_const B) (budget_const B) hD_pos hD_space hP_poly hP_space
    (inLen_zmodAddStage q) (outLen_zmodAddStage q)
  pad.seq fold (by rw [StageSpec.inLen_treeFold, StageSpec.outLen_rewireConst])

/-- Input width of `zmodSumStage`. -/
theorem inLen_zmodSumStage (q : ℕ) (M : ℕ → ℕ) (hM_poly hM_space) :
    (zmodSumStage q M hM_poly hM_space).inLen = fun n ↦ M n * zmodWidth q := by
  unfold zmodSumStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `zmodSumStage`. -/
theorem outLen_zmodSumStage (q : ℕ) (M : ℕ → ℕ) (hM_poly hM_space) :
    (zmodSumStage q M hM_poly hM_space).outLen = fun _ ↦ zmodWidth q := by
  unfold zmodSumStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_treeFold]

/-- Depth of `zmodSumStage q M` at parameter `n`. -/
theorem depthBound_zmodSumStage (q : ℕ) (M : ℕ → ℕ) (hM_poly hM_space) (n : ℕ) :
    (zmodSumStage q M hM_poly hM_space).depthBound n =
      1 + (1 + Nat.clog 2 (max 2 (M n)) * ((zmodAddStage q).depthBound n + 1)) := by
  unfold zmodSumStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_treeFold]

/-- `zmodSumStage q M` computes the exact finite sum `∑ k : Fin (M n), vals k` in `ZMod q`. -/
theorem eval_zmodSumStage {q : ℕ} [NeZero q] (M : ℕ → ℕ) (hM_poly hM_space)
    (n : ℕ) (x : ℕ → Bool) (vals : Fin (M n) → ZMod q)
    (hx : ∀ (k : Fin (M n)) (b : ℕ), b < zmodWidth q →
      x (k.val * zmodWidth q + b) = zmodToBits q (vals k) b)
    {b : ℕ} (hb : b < zmodWidth q) :
    (zmodSumStage q M hM_poly hM_space).eval n x b =
      zmodToBits q (∑ k : Fin (M n), vals k) b := by
  unfold zmodSumStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_treeFold]; exact hb)]
  let B := zmodWidth q
  let D := Nat.clog 2 (max 2 (M n))
  let extVals : ℕ → ZMod q := fun k ↦ if h : k < M n then vals ⟨k, h⟩ else 0
  let f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun y₁ y₂ i ↦
    zmodToBits q (bitsToZMod q y₁ + bitsToZMod q y₂) i
  rw [StageSpec.eval_treeFold (fun _ ↦ B) (fun m ↦ Nat.clog 2 (max 2 (M m))) (zmodAddStage q)
    _ _ _ _ _ _ _ _ n _ f
    (fun y₁ y₂ i hi ↦ by
      unfold zmodAddStage zmodBinOpStage
      rw [StageSpec.eval_ofTruthTable _ n _ hi]
      dsimp only [f]
      congr 1
      have h1 : bitsToZMod q (fun r ↦ if h : r < B then
          (if r < B then y₁ r else y₂ (r - B)) else false) = bitsToZMod q y₁ :=
        bitsToZMod_congr q fun r hr ↦ by
          have hrB : r < B := hr
          simp [hrB]
      have h2 : bitsToZMod q (fun r ↦ if h : r < B then
          (if B + r < B then y₁ (B + r) else y₂ (B + r - B)) else false) = bitsToZMod q y₂ :=
        bitsToZMod_congr q fun r hr ↦ by
          have hrB : r < B := hr
          simp [hrB, show ¬(B + r < B) by omega]
      rw [h1, h2])
    hb]
  rw [treeReduce_eq_foldl (· + ·) (0 : ZMod q) add_assoc zero_add add_zero B D (zmodToBits q) f
    (fun x₁ x₂ a b h1 h2 i hi ↦ by
      dsimp only [f]
      rw [bitsToZMod_congr q h1, bitsToZMod_zmodToBits,
        bitsToZMod_congr q h2, bitsToZMod_zmodToBits])
    extVals _ (fun k hkP i hi ↦ by
      have hidx : k * B + i < 2 ^ D * B := by
        have h1 : (k + 1) * B ≤ 2 ^ D * B := Nat.mul_le_mul_right _ hkP
        rw [Nat.succ_mul] at h1; omega
      rw [StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hidx]
      by_cases hk : k < M n
      · have hidxM : k * B + i < M n * zmodWidth q := by
          have h1 : (k + 1) * B ≤ M n * B := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at h1; dsimp only [B] at h1 hi ⊢; omega
        simp only [hidxM, ↓reduceIte, extVals, hk, ↓reduceDIte]
        exact hx ⟨k, hk⟩ i hi
      · have hnot : ¬(k * B + i < M n * zmodWidth q) := by
          have h1 : M n * B ≤ k * B := Nat.mul_le_mul_right _ (by omega)
          dsimp only [B] at h1 ⊢; omega
        simp only [hnot, ↓reduceIte, lt_self_iff_false,
          show ¬(M n * zmodWidth q = M n * zmodWidth q + 1) by omega,
          decide_false, extVals, hk, ↓reduceDIte, zmodToBits, ZMod.val_zero, Nat.zero_testBit])
    D le_rfl 0 (by simp) b hb]
  congr 1
  have hfold_eq : ∀ (k : ℕ),
      ((List.range k).map fun t ↦ extVals t).foldl (· + ·) (0 : ZMod q) =
        ∑ t ∈ Finset.range k, extVals t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ]
  simp only [Nat.zero_mul, Nat.zero_add]
  rw [hfold_eq (2 ^ D)]
  have hMle : M n ≤ 2 ^ D :=
    (le_max_right 2 (M n)).trans (Nat.le_pow_clog one_lt_two (max 2 (M n)))
  rw [← Finset.sum_subset (Finset.range_mono hMle) (fun k _ hk ↦ by
    have : ¬(k < M n) := by simpa [Finset.mem_range] using hk
    simp [extVals, this])]
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ extVals k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [extVals, k.isLt]

/-- Helper: space-computable `Nat.clog 2 (max 2 (M n))` and `2 ^ Nat.clog 2 (max 2 (M n))`
polynomial/space proofs packaged for `treeFold` callers. -/
theorem poly_pow2Clog2_max2 {M : ℕ → ℕ} (hM_poly : ∃ d, ∀ n, M n ≤ (n + 2) ^ d) :
    ∃ d, ∀ n, 2 ^ Nat.clog 2 (max 2 (M n)) ≤ (n + 2) ^ d := by
  obtain ⟨d, hd⟩ := hM_poly
  refine ⟨d + 2, fun n ↦ ?_⟩
  set D := Nat.clog 2 (max 2 (M n))
  have hD_pos : 1 ≤ D := Nat.clog_pos one_lt_two (by omega : 1 < max 2 (M n))
  have hle : 2 ^ D ≤ 2 * max 2 (M n) := by
    have hlt : 2 ^ (D - 1) < max 2 (M n) := by
      by_contra hge; push Not at hge
      have : D ≤ D - 1 := (Nat.clog_le_iff_le_pow one_lt_two).mpr hge
      omega
    have hpow : 2 ^ D = 2 * 2 ^ (D - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have hm_le : max 2 (M n) ≤ (n + 2) ^ (d + 1) := by
    have h1 : 2 ≤ (n + 2) ^ (d + 1) :=
      le_trans (by omega : 2 ≤ n + 2) (Nat.le_self_pow (by omega) _)
    have h2 : M n ≤ (n + 2) ^ (d + 1) :=
      (hd n).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact max_le h1 h2
  calc 2 ^ D ≤ 2 * (n + 2) ^ (d + 1) := le_trans hle (Nat.mul_le_mul_left 2 hm_le)
    _ ≤ (n + 2) * (n + 2) ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
    _ = (n + 2) ^ (d + 2) := (pow_succ' _ _).symm

theorem budget_max2 {M : ℕ → ℕ}
    (hM_space : ComputableInSpace M encNat encNat fun n ↦ (encNat n).length) :
    ComputableInSpace (fun n ↦ max 2 (M n)) encNat encNat fun n ↦ (encNat n).length :=
  (budget_ite (budget_natLt hM_space (budget_const 2)) (budget_const 2) hM_space).of_enc_eq
    fun _ ↦ by congr 1; simp only [decide_eq_true_eq]; split_ifs <;> omega

/-- `NC^1` parallel Boolean reduction (`isOr = true` for `OR`, `isOr = false` for `AND`) over
`M n` input bits. Depth is `O(log (M n) + 1)`. -/
def boolTreeStage (isOr : Bool) (M : ℕ → ℕ)
    (hM_poly : ∃ d, ∀ n, M n ≤ (n + 2) ^ d)
    (hM_space : ComputableInSpace M encNat encNat fun n ↦ (encNat n).length) : StageSpec :=
  let D (n : ℕ) : ℕ := Nat.clog 2 (max 2 (M n))
  have hmax := budget_max2 hM_space
  have hD_pos : ∀ n, 1 ≤ D n := fun n ↦ Nat.clog_pos one_lt_two (by omega : 1 < max 2 (M n))
  have hD_space := budget_clog2 hmax
  have hP_poly := poly_pow2Clog2_max2 hM_poly
  have hP_space := budget_powClog2 hmax
  let padVal (n : ℕ) : ℕ := if isOr then M n else M n + 1
  let pad : StageSpec := StageSpec.rewireConst M (fun n ↦ 2 ^ D n)
    (fun p ↦ if p.2 < M p.1 then p.2 else padVal p.1)
    (fun n j _ ↦ by dsimp only [padVal]; split_ifs <;> omega)
    hM_poly hP_poly hM_space hP_space
    (by
      have hn := ComputableInSpace.fst encNat encNat
      have hj := ComputableInSpace.snd encNat encNat
      have hMp := budget_comp_linear hM_space hn
      cases isOr
      · exact (budget_ite (budget_natLt hj hMp) hj (budget_natAdd hMp (budget_const 1))).of_enc_eq
          fun _ ↦ by congr 1; simp only [decide_eq_true_eq, padVal]; rfl
      · exact (budget_ite (budget_natLt hj hMp) hj hMp).of_enc_eq fun _ ↦ by
          congr 1; simp only [decide_eq_true_eq, padVal]; rfl)
  let comb : StageSpec := if isOr then boolOrStage else boolAndStage
  have hcomb_in : comb.inLen = fun _ ↦ 2 * 1 := by
    cases isOr
    · simpa [comb] using inLen_boolAndStage
    · simpa [comb] using inLen_boolOrStage
  have hcomb_out : comb.outLen = fun _ ↦ 1 := by
    cases isOr
    · simpa [comb] using outLen_boolAndStage
    · simpa [comb] using outLen_boolOrStage
  let fold : StageSpec := StageSpec.treeFold (fun _ ↦ 1) D comb
    (poly_const 1) (budget_const 1) hD_pos hD_space hP_poly hP_space hcomb_in hcomb_out
  pad.seq fold (by rw [StageSpec.inLen_treeFold, StageSpec.outLen_rewireConst]; funext _; ring)

/-- Input width of `boolTreeStage`. -/
theorem inLen_boolTreeStage (isOr : Bool) (M : ℕ → ℕ) (hM_poly hM_space) :
    (boolTreeStage isOr M hM_poly hM_space).inLen = M := by
  unfold boolTreeStage
  rw [StageSpec.inLen_seq, StageSpec.inLen_rewireConst]

/-- Output width of `boolTreeStage`. -/
theorem outLen_boolTreeStage (isOr : Bool) (M : ℕ → ℕ) (hM_poly hM_space) :
    (boolTreeStage isOr M hM_poly hM_space).outLen = fun _ ↦ 1 := by
  unfold boolTreeStage
  rw [StageSpec.outLen_seq, StageSpec.outLen_treeFold]

/-- Depth bound of `boolTreeStage`. -/
theorem depthBound_boolTreeStage (isOr : Bool) (M : ℕ → ℕ) (hM_poly hM_space) (n : ℕ) :
    (boolTreeStage isOr M hM_poly hM_space).depthBound n =
      1 + (1 + Nat.clog 2 (max 2 (M n)) *
        ((if isOr then boolOrStage else boolAndStage).depthBound n + 1)) := by
  unfold boolTreeStage
  rw [StageSpec.depthBound_seq, StageSpec.depthBound_rewireConst, StageSpec.depthBound_treeFold]

theorem eval_boolTreeStage_or (M : ℕ → ℕ) (hM_poly hM_space) (n : ℕ) (x : ℕ → Bool) :
    (boolTreeStage true M hM_poly hM_space).eval n x 0 = true ↔
      ∃ k < M n, x k = true := by
  unfold boolTreeStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_treeFold]; omega)]
  simp only [↓reduceIte]
  let D := Nat.clog 2 (max 2 (M n))
  let extVals : ℕ → Bool := fun k ↦ if k < M n then x k else false
  let f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun y₁ y₂ _ ↦ y₁ 0 || y₂ 0
  rw [StageSpec.eval_treeFold (fun _ ↦ 1) (fun m ↦ Nat.clog 2 (max 2 (M m))) boolOrStage
    _ _ _ _ _ _ _ _ n _ f
    (fun y₁ y₂ i hi ↦ by
      have : i = 0 := by omega
      subst this
      rw [eval_boolOrStage]
      simp [f])
    (by omega)]
  rw [treeReduce_eq_foldl (· || ·) false Bool.or_assoc Bool.false_or Bool.or_false 1 D
    (fun b _ ↦ b) f (fun x₁ x₂ a b h1 h2 i hi ↦ by
      simp [f, h1 0 (by omega), h2 0 (by omega)])
    extVals _ (fun k hkP i hi ↦ by
      have : i = 0 := by omega
      subst this
      rw [Nat.mul_one, Nat.add_zero, StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hkP]
      by_cases hk : k < M n
      · simp [hk, extVals]
      · simp [hk, extVals])
    D le_rfl 0 (by simp) 0 (by omega)]
  have hfold_iff : ∀ (l : List Bool), l.foldl (· || ·) false = true ↔ true ∈ l := by
    intro l
    have hgen : ∀ (init : Bool) (l : List Bool),
        l.foldl (· || ·) init = true ↔ init = true ∨ true ∈ l := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons a t ih =>
        rw [List.foldl_cons, ih]
        cases init <;> cases a <;> simp
    simpa using hgen false l
  simp only [Nat.zero_mul, Nat.zero_add, hfold_iff, List.mem_map, List.mem_range]
  have hMle : M n ≤ 2 ^ D :=
    (le_max_right 2 (M n)).trans (Nat.le_pow_clog one_lt_two (max 2 (M n)))
  constructor
  · rintro ⟨k, -, hk⟩
    by_cases h : k < M n
    · exact ⟨k, h, by simpa [extVals, h] using hk⟩
    · simp [extVals, h] at hk
  · rintro ⟨k, hk, hxk⟩
    exact ⟨k, lt_of_lt_of_le hk hMle, by simp [extVals, hk, hxk]⟩

theorem eval_boolTreeStage_and (M : ℕ → ℕ) (hM_poly hM_space) (n : ℕ) (x : ℕ → Bool) :
    (boolTreeStage false M hM_poly hM_space).eval n x 0 = true ↔
      ∀ k < M n, x k = true := by
  unfold boolTreeStage
  rw [StageSpec.eval_seq _ _ _ n x (by rw [StageSpec.outLen_treeFold]; omega)]
  simp only [↓reduceIte, Bool.false_eq_true]
  let D := Nat.clog 2 (max 2 (M n))
  let extVals : ℕ → Bool := fun k ↦ if k < M n then x k else true
  let f : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun y₁ y₂ _ ↦ y₁ 0 && y₂ 0
  rw [StageSpec.eval_treeFold (fun _ ↦ 1) (fun m ↦ Nat.clog 2 (max 2 (M m))) boolAndStage
    _ _ _ _ _ _ _ _ n _ f
    (fun y₁ y₂ i hi ↦ by
      have : i = 0 := by omega
      subst this
      rw [eval_boolAndStage]
      simp [f])
    (by omega)]
  rw [treeReduce_eq_foldl (· && ·) true Bool.and_assoc Bool.true_and Bool.and_true 1 D
    (fun b _ ↦ b) f (fun x₁ x₂ a b h1 h2 i hi ↦ by
      simp [f, h1 0 (by omega), h2 0 (by omega)])
    extVals _ (fun k hkP i hi ↦ by
      have : i = 0 := by omega
      subst this
      rw [Nat.mul_one, Nat.add_zero, StageSpec.eval_rewireConst _ _ _ _ _ _ _ _ _ n x hkP]
      by_cases hk : k < M n
      · simp [hk, extVals]
      · simp [hk, extVals, show ¬(M n + 1 < M n) by omega])
    D le_rfl 0 (by simp) 0 (by omega)]
  have hfold_iff : ∀ (l : List Bool), l.foldl (· && ·) true = true ↔ ∀ b ∈ l, b = true := by
    intro l
    have hgen : ∀ (init : Bool) (l : List Bool),
        l.foldl (· && ·) init = true ↔ init = true ∧ ∀ b ∈ l, b = true := by
      intro init l
      induction l generalizing init with
      | nil => simp
      | cons a t ih =>
        rw [List.foldl_cons, ih]
        cases init <;> cases a <;> simp
    simpa using hgen true l
  simp only [Nat.zero_mul, Nat.zero_add, hfold_iff, List.mem_map, List.mem_range]
  have hMle : M n ≤ 2 ^ D :=
    (le_max_right 2 (M n)).trans (Nat.le_pow_clog one_lt_two (max 2 (M n)))
  constructor
  · intro hall k hk
    have h1 := hall (extVals k) ⟨k, lt_of_lt_of_le hk hMle, rfl⟩
    simpa [extVals, hk] using h1
  · rintro hall _ ⟨k, -, rfl⟩
    by_cases hk : k < M n
    · simp [extVals, hk, hall k hk]
    · simp [extVals, hk]

end ParallelSumsAndProducts

end Papers.arxiv_0909_5313
