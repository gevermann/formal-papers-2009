module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Zhang, Henry D. Pfister, "Modulation
   Codes for Flash Memory Based on Load-Balancing Theory", arXiv:0910.2005 (v1),
   https://arxiv.org/abs/0910.2005. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_0910_2005.SystemModel

/-!
# Section IV-B: Load-Balancing Modulation Codes (Construction, 2-Transitivity, and CRT Schedule)

Formalizes the load-balancing modulation code construction in Section IV-B (*Load-balancing
Modulation Codes*) of Fan Zhang and Henry D. Pfister, *Modulation Codes for Flash Memory Based on
Load-Balancing Theory* (`arXiv:0910.2005v1`). Trajectory termination, Conjecture 1 (`thm:gamma2`),
and Remarks 8–9 are formalized in `Papers.«arxiv-0910.2005».LoadBalancingAsymptotics`.

## Main definitions and results

* `zmodEquivOfCardEq`, `zmodEquivGaloisField`, `zmodEquivBinaryGaloisField`: zero-preserving
  bijections $h : \mathbb{Z}_{l^{k+1}} \simeq H$ with $h(0) = 0$ onto a Galois field $H$ of
  order $l^{k+1}$ (and concretely $\mathrm{GF}(2^{k+1})$ when $l = 2$).
* `loadBalRawDecode`, `loadBalCoeffA`, `loadBalCoeffB`, `loadBalDecode`, `loadBalLift`,
  `loadBalCandidateVal`, `loadBalCandidateCell`, `loadBalMinChoice`, `loadBalEncodeWithChoice`,
  `loadBalEncode`, `loadBalEncodeSkip`: Steps 1–4 of the literal load-balancing decoder and
  encoder, exact decodability, and validity in $\mathcal{Q}$.
* `affinePerm`, `affinePerm_bijective`, `existsUnique_affinePerm_pair`,
  `affinePermPairEval_bijective`, `affinePermShiftedPairEval_bijective`,
  `card_affinePerm_parameters`: exact 2-transitivity of $\pi_x^{(a,b)} = h^{-1}(a h(x) + b)$ on
  $(H \setminus \{0\}) \times H$.
* `loadBalCoeffA_ne_pow`, `loadBalCoeffPair_not_surjective`, `card_image_loadBalCoeffPair_le`,
  `card_range_loadBalCoeffPair_lt`, `loadBalCoeffA_binary_one`,
  `loadBalCoeffPair_not_surjective_binary_one`, `card_image_loadBalCoeffPair_binary_one_le`:
  CRT discrepancy witnesses for the literal moduli $l^k - 1$ and $l^k$.
* `loadBalCoeffAFull`, `loadBalCoeffBFull`, `loadBalDecodeFull`, `loadBalCandidateValFull`,
  `loadBalCandidateCellFull`, `loadBalMinChoiceFull`, `loadBalEncodeFull`, `loadBalEncodeSkipFull`,
  `isValidModulationCode_loadBalFull`, `isValidModulationCode_binaryLoadBalFull`,
  `bijective_loadBalCoeffFullPair_cycle`: repaired full-period schedule with moduli $n - 1$ and
  $n$ ($n = l^{k+1}$), visiting every pair in $(H \setminus \{0\}) \times H$ once per cycle.
-/

@[expose] public section

namespace Papers.arxiv_0910_2005

open scoped BigOperators

/-! ### Zero-Preserving Bijections onto Galois Fields -/

/-- Any finite type `H` with `0 : H` and cardinality `n` (`[NeZero n]`) admits a bijection
`h : ZMod n ≃ H` satisfying `h 0 = 0`. -/
noncomputable def zmodEquivOfCardEq {n : ℕ} [NeZero n] {H : Type*} [Fintype H] [Zero H]
    (hcard : Fintype.card H = n) : ZMod n ≃ H := by
  classical
  let e := Fintype.equivOfCardEq (by rw [ZMod.card, hcard] : Fintype.card (ZMod n) = Fintype.card H)
  exact e.trans (Equiv.swap (e 0) 0)
@[simp] theorem zmodEquivOfCardEq_zero {n : ℕ} [NeZero n] {H : Type*} [Fintype H] [Zero H]
    (hcard : Fintype.card H = n) : zmodEquivOfCardEq hcard 0 = 0 := by
  classical simp [zmodEquivOfCardEq]

/-- For every prime power $l^{k+1} = p^d$ ($d \ne 0$), there is a zero-preserving bijection
$h : \mathbb{Z}_{l^{k+1}} \simeq \mathrm{GF}(p^d)$ satisfying $h(0) = 0$. -/
noncomputable def zmodEquivGaloisField (l k p d : ℕ) [NeZero l] [Fact p.Prime]
    (hd : d ≠ 0) (hpow : l ^ (k + 1) = p ^ d) : ZMod (l ^ (k + 1)) ≃ GaloisField p d := by
  classical
  let : Fintype (GaloisField p d) := Fintype.ofFinite (GaloisField p d)
  exact zmodEquivOfCardEq (by rw [← Nat.card_eq_fintype_card, GaloisField.card p d hd, hpow])
@[simp] theorem zmodEquivGaloisField_zero (l k p d : ℕ) [NeZero l] [Fact p.Prime]
    (hd : d ≠ 0) (hpow : l ^ (k + 1) = p ^ d) :
    zmodEquivGaloisField l k p d hd hpow 0 = 0 := by
  classical simp [zmodEquivGaloisField]

/-- Concrete zero-preserving bijection $h : \mathbb{Z}_{2^{k+1}} \simeq \mathrm{GF}(2^{k+1})$
for the primary binary case $l = 2$ (Section IV-B). -/
noncomputable def zmodEquivBinaryGaloisField (k : ℕ) :
    ZMod (2 ^ (k + 1)) ≃ GaloisField 2 (k + 1) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  zmodEquivGaloisField 2 k 2 (k + 1) (Nat.succ_ne_zero k) rfl
@[simp] theorem zmodEquivBinaryGaloisField_zero (k : ℕ) : zmodEquivBinaryGaloisField k 0 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact zmodEquivGaloisField_zero 2 k 2 (k + 1) (Nat.succ_ne_zero k) rfl

/-! ### Load-Balancing Decoder (Steps 1–4) -/

/-- Step 2 of the load-balancing decoder: intermediate weighted sum
$\hat{x}_t' = \sum_{i=0}^{n-1} i\, s_t(i) \bmod l^{k+1} \in \mathbb{Z}_{l^{k+1}}$. -/
def loadBalRawDecode {l k : ℕ} (s : CellState (l ^ (k + 1))) : ZMod (l ^ (k + 1)) :=
  ((∑ i : Fin (l ^ (k + 1)), (i : ℕ) * s i : ℕ) : ZMod (l ^ (k + 1)))
@[simp] theorem loadBalRawDecode_zero (l k : ℕ) :
    loadBalRawDecode (zeroCellState (l ^ (k + 1))) = 0 := by simp [loadBalRawDecode]

/-- Equivalence between the 0-indexed weighted sum $\sum_{i=0}^{n-1} i\, s_t(i) \bmod l^{k+1}$ and
the paper's 1-indexed notation $\sum_{i=1}^n i\, s_t(i) \bmod l^{k+1}$ (where index $n = l^{k+1}$
represents cell $0$, contributing $n\, s_t(0) \equiv 0 \pmod{l^{k+1}}$). -/
theorem loadBalRawDecode_eq_oneIndexedSum {l k : ℕ} (s : CellState (l ^ (k + 1))) :
    loadBalRawDecode s = ((∑ i : Fin (l ^ (k + 1)),
      (if (i : ℕ) = 0 then l ^ (k + 1) else (i : ℕ)) * s i : ℕ) : ZMod (l ^ (k + 1))) := by
  unfold loadBalRawDecode; simp only [Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hi <;> [simp [hi]; rfl]

/-- Incrementing cell `w` by `1` shifts `loadBalRawDecode` by `(w : ZMod (l ^ (k + 1)))`. -/
@[simp] theorem loadBalRawDecode_incrCell {l k : ℕ}
    (s : CellState (l ^ (k + 1))) (w : Fin (l ^ (k + 1))) :
    loadBalRawDecode (incrCell s w) = loadBalRawDecode s + ((w : ℕ) : ZMod (l ^ (k + 1))) := by
  unfold loadBalRawDecode
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
  conv_rhs => rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
  simp only [incrCell_self]
  rw [Finset.sum_congr rfl fun x hx ↦ by rw [incrCell_ne s (Finset.ne_of_mem_erase hx)]]
  push_cast; ring

/-- Step 3 of the decoder / Step 2 of the encoder: multiplier
$a_t = h\bigl((r_t \bmod (l^k - 1)) + 1\bigr) \in H$. -/
def loadBalCoeffA {l k : ℕ} {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) (r : ℕ) : H :=
  h (((r % (l ^ k - 1)) + 1 : ℕ) : ZMod (l ^ (k + 1)))

/-- Step 3 of the decoder / Step 2 of the encoder: shift $b_t = h(r_t \bmod l^k) \in H$. -/
def loadBalCoeffB {l k : ℕ} {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) (r : ℕ) : H :=
  h ((r % (l ^ k) : ℕ) : ZMod (l ^ (k + 1)))
@[simp] theorem loadBalCoeffB_zero {l k : ℕ} {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) :
    loadBalCoeffB h 0 = h 0 := by simp [loadBalCoeffB]

private theorem two_le_pow_of_two_le {l k : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k) : 2 ≤ l ^ k :=
  calc 2 = 2 ^ 1 := by ring
    _ ≤ l ^ 1 := Nat.pow_le_pow_left hl 1
    _ ≤ l ^ k := Nat.pow_le_pow_right (by omega) hk
private theorem pow_lt_pow_succ_of_two_le {l k : ℕ} (hl : 2 ≤ l) : l ^ k < l ^ (k + 1) := by
  rw [pow_succ]; have : 0 < l ^ k := Nat.pow_pos (by omega); nlinarith
private theorem natCast_succ_mod_ne_zero {m n : ℕ} (hm : 0 < m) (hmn : m < n) (r : ℕ) :
    (((r % m) + 1 : ℕ) : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have hlt : (r % m) + 1 < n := by have := Nat.mod_lt r hm; omega
  intro hcast; have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] at hval; omega

/-- For $l \ge 2$, $k \ge 1$, and $h(0) = 0$, the multiplier
$a_t = h\bigl((r_t \bmod (l^k - 1)) + 1\bigr)$ is always nonzero in $H$. -/
theorem loadBalCoeffA_ne_zero {l k : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Zero H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) (r : ℕ) :
    loadBalCoeffA h r ≠ 0 := by
  unfold loadBalCoeffA; rw [← h0, h.injective.ne_iff]
  have h2 := two_le_pow_of_two_le hl hk
  have hlt := pow_lt_pow_succ_of_two_le (k := k) hl
  exact natCast_succ_mod_ne_zero (by omega) (by omega) r

/-- Step 4 of the load-balancing decoder:
$\hat{x}_t = h^{-1}\bigl(a_t^{-1}(h(\hat{x}_t') - b_t)\bigr) \bmod l^k \in \mathbb{Z}_{l^k}$. -/
def loadBalDecode {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) : ZMod (l ^ k) :=
  ((h.symm ((loadBalCoeffA h (cellL1Norm s))⁻¹ *
    (h (loadBalRawDecode s) - loadBalCoeffB h (cellL1Norm s)))).val : ZMod (l ^ k))

/-- At $t = 0$, the all-zero state vector $\bar{s}_0 = (0, \dots, 0)$ decodes to $x_0 = 0$. -/
@[simp] theorem loadBalDecode_zero {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    loadBalDecode h (zeroCellState (l ^ (k + 1))) = 0 := by
  have hsymm0 : h.symm 0 = 0 := by rw [← h0, Equiv.symm_apply_apply]
  simp [loadBalDecode, hsymm0]

/-! ### Load-Balancing Encoder (Steps 1–4) and Exact Decodability -/

/-- Step 3 of the encoder: the $i$-th representative $x_t + i\, l^k \in \mathbb{Z}_{l^{k+1}}$
of symbol $x_t \in \mathbb{Z}_{l^k}$ for choice $i \in \{0, \dots, l - 1\}$. -/
def loadBalLift {l k : ℕ} (x : ZMod (l ^ k)) (i : Fin l) : ZMod (l ^ (k + 1)) :=
  ((x.val + (i : ℕ) * l ^ k : ℕ) : ZMod (l ^ (k + 1)))
private theorem loadBalLift_nat_lt {l k : ℕ} (hl : 2 ≤ l) (x : ZMod (l ^ k)) (i : Fin l) :
    x.val + (i : ℕ) * l ^ k < l ^ (k + 1) := by
  have : NeZero (l ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  calc x.val + (i : ℕ) * l ^ k
      < l ^ k + (i : ℕ) * l ^ k := Nat.add_lt_add_right (ZMod.val_lt x) _
    _ = ((i : ℕ) + 1) * l ^ k := by ring
    _ ≤ l * l ^ k := Nat.mul_le_mul_right (l ^ k) i.isLt
    _ = l ^ (k + 1) := by rw [pow_succ']
theorem loadBalLift_val {l k : ℕ} (hl : 2 ≤ l) (x : ZMod (l ^ k)) (i : Fin l) :
    (loadBalLift x i).val = x.val + (i : ℕ) * l ^ k := by
  have : NeZero (l ^ (k + 1)) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  unfold loadBalLift; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (loadBalLift_nat_lt hl x i)]
@[simp] theorem loadBalLift_val_cast_zmod {l k : ℕ} (hl : 2 ≤ l) (x : ZMod (l ^ k)) (i : Fin l) :
    ((loadBalLift x i).val : ZMod (l ^ k)) = x := by
  have : NeZero (l ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos (by omega))⟩
  rw [loadBalLift_val hl, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    mul_zero, add_zero, ZMod.natCast_zmod_val]

/-- For fixed $x \in \mathbb{Z}_{l^k}$, the $l$ lifted values $x + i\, l^k \in \mathbb{Z}_{l^{k+1}}$
($i \in \mathrm{Fin}\,l$) are pairwise distinct. -/
theorem loadBalLift_injective {l k : ℕ} (hl : 2 ≤ l) (x : ZMod (l ^ k)) :
    Function.Injective (loadBalLift x) := fun _ _ hij ↦ by
  have hval := congrArg ZMod.val hij; rw [loadBalLift_val hl, loadBalLift_val hl] at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) (Nat.add_left_cancel hval))

/-- Step 3 of the encoder: candidate target value
$x_t^{(i)} = h^{-1}\bigl(a_t\, h(x_t + i\, l^k) + b_t\bigr) \in \mathbb{Z}_{l^{k+1}}$
where $r_t = \|\bar{s}_{t-1}\|_1 + 1$. -/
def loadBalCandidateVal {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : ZMod (l ^ (k + 1)) :=
  h.symm (loadBalCoeffA h (cellL1Norm s + 1) * h (loadBalLift x i) +
    loadBalCoeffB h (cellL1Norm s + 1))

/-- Step 3 of the encoder: candidate cell index
$\Delta x_t^{(i)} = (x_t^{(i)} - \hat{x}_{t-1}') \bmod l^{k+1} \in \mathrm{Fin}\,(l^{k+1})$. -/
def loadBalCandidateCell {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : Fin (l ^ (k + 1)) :=
  ⟨(loadBalCandidateVal h s x i - loadBalRawDecode s).val, ZMod.val_lt _⟩

/-- The $l$ candidate cell indices $\Delta x_t^{(0)}, \dots, \Delta x_t^{(l-1)}$ are always
pairwise distinct. -/
theorem loadBalCandidateCell_injective {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    Function.Injective (loadBalCandidateCell h s x) := fun i j hij ↦ by
  have hh := congrArg h (sub_left_inj.mp (ZMod.val_injective _ (congrArg Fin.val hij)))
  unfold loadBalCandidateVal at hh; simp only [Equiv.apply_symm_apply, add_left_inj] at hh
  exact loadBalLift_injective hl x
    (h.injective (mul_left_cancel₀ (loadBalCoeffA_ne_zero hl hk h h0 (cellL1Norm s + 1)) hh))

/-- The set of candidate cells $\{\Delta x_t^{(0)}, \dots, \Delta x_t^{(l-1)}\}$ has cardinality
exactly $l$. -/
theorem card_image_loadBalCandidateCell {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    (Finset.univ.image (loadBalCandidateCell h s x)).card = l := by
  rw [Finset.card_image_of_injective _ (loadBalCandidateCell_injective hl hk h h0 s x),
    Finset.card_fin]

/-- Step 4 of the encoder: minimum-load choice
$w_t \in \arg\min_{j \in \mathrm{Fin}\,l} s_{t-1}(\Delta x_t^{(j)})$. -/
noncomputable def loadBalMinChoice {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) : Fin l :=
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (NeZero.pos l)
  (Finset.exists_min_image Finset.univ
    (fun j : Fin l ↦ s (loadBalCandidateCell h s x j)) Finset.univ_nonempty).choose

/-- The greedy choice `loadBalMinChoice h s x` achieves the minimum current charge level among all
$l$ candidate cells $\Delta x_t^{(j)}$. -/
theorem loadBalMinChoice_spec {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) (j : Fin l) :
    s (loadBalCandidateCell h s x (loadBalMinChoice h s x)) ≤
      s (loadBalCandidateCell h s x j) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (NeZero.pos l)
  exact (Finset.exists_min_image Finset.univ
    (fun j : Fin l ↦ s (loadBalCandidateCell h s x j)) Finset.univ_nonempty).choose_spec.2
    j (Finset.mem_univ j)

/-- Encoding step with an arbitrary choice $i \in \mathrm{Fin}\,l$: increment cell
$\Delta x_t^{(i)}$ by $1$. -/
def loadBalEncodeWithChoice {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : CellState (l ^ (k + 1)) :=
  incrCell s (loadBalCandidateCell h s x i)

/-- The unconditional load-balancing encoder (Steps 2–4): increment cell $\Delta x_t^{(w_t)}$
where $w_t = \mathrm{loadBalMinChoice}\,h\,s\,x$. -/
noncomputable def loadBalEncode {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) : CellState (l ^ (k + 1)) :=
  loadBalEncodeWithChoice h s x (loadBalMinChoice h s x)

/-- The full load-balancing encoder including the Step 1 skip check: if $\hat{x}_{t-1} = x_t$,
do nothing; otherwise apply `loadBalEncode`. -/
noncomputable def loadBalEncodeSkip {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) : CellState (l ^ (k + 1)) :=
  if loadBalDecode h s = x then s else loadBalEncode h s x

@[simp] theorem cellL1Norm_loadBalEncodeWithChoice {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) :
    cellL1Norm (loadBalEncodeWithChoice h s x i) = cellL1Norm s + 1 :=
  cellL1Norm_incrCell s (loadBalCandidateCell h s x i)
@[simp] theorem cellL1Norm_loadBalEncode {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    cellL1Norm (loadBalEncode h s x) = cellL1Norm s + 1 :=
  cellL1Norm_loadBalEncodeWithChoice h s x (loadBalMinChoice h s x)
@[simp] theorem loadBalRawDecode_encodeWithChoice {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) :
    loadBalRawDecode (loadBalEncodeWithChoice h s x i) = loadBalCandidateVal h s x i := by
  unfold loadBalEncodeWithChoice; rw [loadBalRawDecode_incrCell]
  simp only [loadBalCandidateCell, ZMod.natCast_zmod_val, add_sub_cancel]

/-- For ANY choice $i \in \mathrm{Fin}\,l$, incrementing the candidate cell $\Delta x_t^{(i)}$
produces a state that decodes to $x$. -/
@[simp] theorem loadBalDecode_encodeWithChoice {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) (i : Fin l) :
    loadBalDecode h (loadBalEncodeWithChoice h s x i) = x := by
  unfold loadBalDecode; rw [cellL1Norm_loadBalEncodeWithChoice, loadBalRawDecode_encodeWithChoice]
  unfold loadBalCandidateVal
  rw [Equiv.apply_symm_apply, add_sub_cancel_right,
    inv_mul_cancel_left₀ (loadBalCoeffA_ne_zero hl hk h h0 (cellL1Norm s + 1)),
    Equiv.symm_apply_apply, loadBalLift_val_cast_zmod hl]
@[simp] theorem loadBalDecode_loadBalEncode {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    loadBalDecode h (loadBalEncode h s x) = x :=
  loadBalDecode_encodeWithChoice hl hk h h0 s x (loadBalMinChoice h s x)
@[simp] theorem loadBalDecode_loadBalEncodeSkip {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    loadBalDecode h (loadBalEncodeSkip h s x) = x := by
  unfold loadBalEncodeSkip
  split_ifs with hdec <;> [exact hdec; exact loadBalDecode_loadBalEncode hl hk h h0 s x]
theorem le_loadBalEncodeWithChoice {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : s ≤ loadBalEncodeWithChoice h s x i :=
  le_incrCell s (loadBalCandidateCell h s x i)
theorem le_loadBalEncode {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    s ≤ loadBalEncode h s x :=
  le_loadBalEncodeWithChoice h s x (loadBalMinChoice h s x)
theorem le_loadBalEncodeSkip {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    s ≤ loadBalEncodeSkip h s x := by
  unfold loadBalEncodeSkip; split_ifs <;> [exact le_rfl; exact le_loadBalEncode h s x]
theorem isSingleCellIncrementAt_loadBalEncode {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) :
    IsSingleCellIncrementAt (loadBalEncode h) s := fun x ↦
  Or.inr ⟨loadBalCandidateCell h s x (loadBalMinChoice h s x), rfl⟩
theorem isSingleCellIncrementAt_loadBalEncodeSkip {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) :
    IsSingleCellIncrementAt (loadBalEncodeSkip h) s := fun x ↦ by
  unfold loadBalEncodeSkip
  split_ifs <;>
    [exact Or.inl rfl; exact Or.inr ⟨loadBalCandidateCell h s x (loadBalMinChoice h s x), rfl⟩]

/-- The load-balancing encoder/decoder pair `(loadBalEncode h, loadBalDecode h)` is a valid
modulation code in $\mathcal{Q}$. -/
theorem isValidModulationCode_loadBal {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    IsValidModulationCode (loadBalEncode h) (loadBalDecode h) where
  decode_encode s x := loadBalDecode_loadBalEncode hl hk h h0 s x
  monotone_state s x := le_loadBalEncode h s x

/-- The skip-enabled load-balancing encoder/decoder pair `(loadBalEncodeSkip h, loadBalDecode h)`
is a valid modulation code in $\mathcal{Q}$. -/
theorem isValidModulationCode_loadBalSkip {l k : ℕ} [NeZero l] (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    IsValidModulationCode (loadBalEncodeSkip h) (loadBalDecode h) where
  decode_encode s x := loadBalDecode_loadBalEncodeSkip hl hk h h0 s x
  monotone_state s x := le_loadBalEncodeSkip h s x

/-- Concrete unconditional instantiation of the binary ($l = 2$, $n = 2^{k+1}$) load-balancing
modulation code over $\mathrm{GF}(2^{k+1})$ for every $k \ge 1$. -/
theorem isValidModulationCode_binaryLoadBal {k : ℕ} (hk : 1 ≤ k) :
    IsValidModulationCode (loadBalEncode (zmodEquivBinaryGaloisField k))
      (loadBalDecode (zmodEquivBinaryGaloisField k)) :=
  isValidModulationCode_loadBal le_rfl hk
    (zmodEquivBinaryGaloisField k) (zmodEquivBinaryGaloisField_zero k)

/-! ### Affine Permutations $\pi_x^{(a,b)}$ and Exact 2-Transitivity -/

/-- The affine map $\pi_x^{(a,b)} = h^{-1}(a\, h(x) + b)$ on $\mathbb{Z}_n$ induced by a bijection
$h : \mathbb{Z}_n \simeq H$ onto a field $H$ (Proof Sketch of Conjecture 1, line 682). -/
def affinePerm {n : ℕ} {H : Type*} [Field H] (h : ZMod n ≃ H) (a b : H) (x : ZMod n) : ZMod n :=
  h.symm (a * h x + b)

/-- The candidate value $x_t^{(i)}$ in Step 3 of the encoder equals the affine permutation
$\pi^{(a_t, b_t)}$ applied to the lifted symbol $x_t + i\, l^k$. -/
theorem loadBalCandidateVal_eq_affinePerm {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) (i : Fin l) :
    loadBalCandidateVal h s x i = affinePerm h (loadBalCoeffA h (cellL1Norm s + 1))
      (loadBalCoeffB h (cellL1Norm s + 1)) (loadBalLift x i) := rfl

theorem affinePerm_injective {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {a : H} (ha : a ≠ 0) (b : H) : Function.Injective (affinePerm h a b) := by
  intro x₁ x₂ hEq; have hh := congrArg h hEq
  unfold affinePerm at hh; simp only [Equiv.apply_symm_apply, add_left_inj] at hh
  exact h.injective (mul_left_cancel₀ ha hh)
theorem affinePerm_surjective {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {a : H} (ha : a ≠ 0) (b : H) :
    Function.Surjective (affinePerm h a b) := fun y ↦
  ⟨h.symm (a⁻¹ * (h y - b)), by
    unfold affinePerm
    rw [Equiv.apply_symm_apply, mul_inv_cancel_left₀ ha, sub_add_cancel, Equiv.symm_apply_apply]⟩

/-- For every $a \in H \setminus \{0\}$ and $b \in H$, $\pi_x^{(a,b)}$ is a bijection on
$\mathbb{Z}_n$. -/
theorem affinePerm_bijective {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {a : H} (ha : a ≠ 0) (b : H) : Function.Bijective (affinePerm h a b) :=
  ⟨affinePerm_injective h ha b, affinePerm_surjective h ha b⟩

/-- Exact 2-transitivity of the affine permutation family $\{\pi^{(a,b)} \mid a \ne 0, b \in H\}$:
for any pair of distinct inputs $x_1 \ne x_2$ in $\mathbb{Z}_n$ and any pair of distinct target
outputs $y_1 \ne y_2$ in $\mathbb{Z}_n$, there exists a unique parameter pair
$(a, b) \in (H \setminus \{0\}) \times H$ mapping $x_1 \mapsto y_1$ and $x_2 \mapsto y_2$. -/
theorem existsUnique_affinePerm_pair {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {x₁ x₂ y₁ y₂ : ZMod n} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    ∃! p : {a : H // a ≠ 0} × H,
      affinePerm h p.1.1 p.2 x₁ = y₁ ∧ affinePerm h p.1.1 p.2 x₂ = y₂ := by
  have hdx : h x₁ - h x₂ ≠ 0 := sub_ne_zero.mpr (h.injective.ne hx)
  have hdy : h y₁ - h y₂ ≠ 0 := sub_ne_zero.mpr (h.injective.ne hy)
  let a₀ : H := (h y₁ - h y₂) / (h x₁ - h x₂)
  let b₀ : H := h y₁ - a₀ * h x₁
  refine ⟨(⟨a₀, div_ne_zero hdy hdx⟩, b₀), ⟨?_, ?_⟩, ?_⟩
  · unfold affinePerm
    rw [show a₀ * h x₁ + b₀ = h y₁ by dsimp [b₀]; ring, Equiv.symm_apply_apply]
  · unfold affinePerm
    rw [show a₀ * h x₂ + b₀ = h y₂ by
      calc a₀ * h x₂ + b₀ = h y₁ - a₀ * (h x₁ - h x₂) := by dsimp [b₀]; ring
        _ = h y₂ := by dsimp [a₀]; rw [div_mul_cancel₀ _ hdx]; ring, Equiv.symm_apply_apply]
  · rintro ⟨⟨a, ha⟩, b⟩ ⟨h1, h2⟩
    have hh1 : a * h x₁ + b = h y₁ := by simpa [affinePerm] using congrArg h h1
    have hh2 : a * h x₂ + b = h y₂ := by simpa [affinePerm] using congrArg h h2
    have ha_eq : a = a₀ := (eq_div_iff hdx).mpr (by
      calc a * (h x₁ - h x₂) = (a * h x₁ + b) - (a * h x₂ + b) := by ring
        _ = h y₁ - h y₂ := by rw [hh1, hh2])
    have hb_eq : b = b₀ := by dsimp [b₀]; rw [← ha_eq, ← hh1]; ring
    ext <;> [exact ha_eq; exact hb_eq]

/-- The pair-evaluation map sending $(a, b) \in (H \setminus \{0\}) \times H$ to the ordered pair
of distinct outputs $(\pi_{x_1}^{(a,b)}, \pi_{x_2}^{(a,b)})$ for fixed $x_1 \ne x_2$. -/
def affinePermPairEval {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {x₁ x₂ : ZMod n} (hx : x₁ ≠ x₂)
    (p : {a : H // a ≠ 0} × H) : {q : ZMod n × ZMod n // q.1 ≠ q.2} :=
  ⟨(affinePerm h p.1.1 p.2 x₁, affinePerm h p.1.1 p.2 x₂),
    (affinePerm_injective h p.1.2 p.2).ne hx⟩

/-- As $(a, b)$ ranges over $(H \setminus \{0\}) \times H$, the pair
$(\pi_{x_1}^{(a,b)}, \pi_{x_2}^{(a,b)})$ ranges bijectively (hence uniformly, once each) over all
ordered pairs of distinct elements of $\mathbb{Z}_n$. -/
theorem affinePermPairEval_bijective {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {x₁ x₂ : ZMod n} (hx : x₁ ≠ x₂) :
    Function.Bijective (affinePermPairEval h hx) := by
  rw [Function.bijective_iff_existsUnique]; rintro ⟨⟨y₁, y₂⟩, hy⟩
  obtain ⟨p, hp, huniq⟩ := existsUnique_affinePerm_pair h hx hy
  refine ⟨p, by ext <;> [exact hp.1; exact hp.2], fun p' hp' ↦ huniq p' ?_⟩
  exact ⟨congrArg (fun q ↦ q.1.1) hp', congrArg (fun q ↦ q.1.2) hp'⟩

/-- The shifted pair-evaluation map $(a, b) \mapsto (\pi_{x_1}^{(a,b)} - c, \pi_{x_2}^{(a,b)} - c)$
modeling the candidate cell pair $(\Delta x_t^{(0)}, \Delta x_t^{(1)})$ when $l = 2$ and
$c = \hat{x}_{t-1}'$. -/
def affinePermShiftedPairEval {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {x₁ x₂ : ZMod n} (hx : x₁ ≠ x₂) (c : ZMod n)
    (p : {a : H // a ≠ 0} × H) : {q : ZMod n × ZMod n // q.1 ≠ q.2} :=
  ⟨(affinePerm h p.1.1 p.2 x₁ - c, affinePerm h p.1.1 p.2 x₂ - c),
    fun hEq ↦ (affinePerm_injective h p.1.2 p.2).ne hx (sub_left_inj.mp hEq)⟩

/-- Subtracting $\hat{x}_{t-1}'$ preserves bijectivity onto all ordered pairs of distinct cell
indices in $\mathbb{Z}_n$. -/
theorem affinePermShiftedPairEval_bijective {n : ℕ} {H : Type*} [Field H]
    (h : ZMod n ≃ H) {x₁ x₂ : ZMod n} (hx : x₁ ≠ x₂) (c : ZMod n) :
    Function.Bijective (affinePermShiftedPairEval h hx c) := by
  rw [Function.bijective_iff_existsUnique]; rintro ⟨⟨y₁, y₂⟩, hy⟩
  obtain ⟨p, hp, huniq⟩ := existsUnique_affinePerm_pair h hx (fun hEq ↦ hy (add_right_cancel hEq))
  refine ⟨p, ?_, fun p' hp' ↦ huniq p' ?_⟩
  · ext <;> dsimp [affinePermShiftedPairEval] <;> [rw [hp.1]; rw [hp.2]] <;>
      exact add_sub_cancel_right _ _
  · exact ⟨sub_eq_iff_eq_add.mp (congrArg (fun q ↦ q.1.1) hp'),
      sub_eq_iff_eq_add.mp (congrArg (fun q ↦ q.1.2) hp')⟩

/-- When $|H| = n$, the affine-permutation parameter space $(H \setminus \{0\}) \times H$ has
cardinality $(n - 1) n = n(n - 1)$ (line 685). -/
theorem card_affinePerm_parameters {n : ℕ} {H : Type*} [Fintype H] [DecidableEq H] [Zero H]
    (hcard : Fintype.card H = n) : Fintype.card ({a : H // a ≠ 0} × H) = (n - 1) * n := by
  have hne : Fintype.card {a : H // a ≠ 0} = Fintype.card H - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ (0 : H)), Finset.card_univ]
  rw [Fintype.card_prod, hne, hcard]

/-! ### CRT Full-Period Schedule Discrepancy and Repaired Full-Period Schedule -/

private theorem two_le_pow_succ_of_two_le {l : ℕ} (hl : 2 ≤ l) (k : ℕ) : 2 ≤ l ^ (k + 1) :=
  two_le_pow_of_two_le hl (Nat.succ_pos k)

/-- Under the literal coefficient schedule $a_t = h((r_t \bmod (l^k - 1)) + 1)$, the multiplier
never takes the nonzero value $h(l^k) \in H \setminus \{0\}$. -/
theorem loadBalCoeffA_ne_pow {l k : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) (r : ℕ) :
    loadBalCoeffA h r ≠ h ((l ^ k : ℕ) : ZMod (l ^ (k + 1))) := by
  unfold loadBalCoeffA; rw [h.injective.ne_iff]
  have h2 := two_le_pow_of_two_le hl hk
  have hlt1 := pow_lt_pow_succ_of_two_le (k := k) hl
  have hmod : r % (l ^ k - 1) < l ^ k - 1 := Nat.mod_lt r (by omega)
  have hlt2 : (r % (l ^ k - 1)) + 1 < l ^ (k + 1) := by omega
  have : NeZero (l ^ (k + 1)) := ⟨by omega⟩
  intro hcast; have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at hval
  omega

/-- Discrepancy witness for the literal schedule: for all $l \ge 2$ and $k \ge 1$, the map
$r \mapsto (a_r, b_r)$ using moduli $l^k - 1$ and $l^k$ fails to surject onto
$(H \setminus \{0\}) \times H$. -/
theorem loadBalCoeffPair_not_surjective {l k : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Zero H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    ¬ Function.Surjective (fun r : ℕ ↦
      (⟨loadBalCoeffA h r, loadBalCoeffA_ne_zero hl hk h h0 r⟩, loadBalCoeffB h r) :
      ℕ → {a : H // a ≠ 0} × H) := by
  intro hsurj
  have h2 := two_le_pow_of_two_le hl hk
  have hlt1 := pow_lt_pow_succ_of_two_le (k := k) hl
  have : NeZero (l ^ (k + 1)) := ⟨by omega⟩
  have hne : h ((l ^ k : ℕ) : ZMod (l ^ (k + 1))) ≠ 0 := by
    rw [← h0, h.injective.ne_iff]
    intro hcast; have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt1] at hval; omega
  obtain ⟨r, hr⟩ := hsurj (⟨h ((l ^ k : ℕ) : ZMod (l ^ (k + 1))), hne⟩, h 0)
  exact loadBalCoeffA_ne_pow hl hk h r (congrArg (fun p ↦ p.1.1) hr)

/-- Any finite collection of steps under the literal moduli $l^k - 1$ and $l^k$ visits at most
$(l^k - 1) l^k$ pairs in $(H \setminus \{0\}) \times H$. -/
theorem card_image_loadBalCoeffPair_le {l k : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [DecidableEq H] [Zero H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : Finset ℕ) :
    (s.image (fun r ↦
      (⟨loadBalCoeffA h r, loadBalCoeffA_ne_zero hl hk h h0 r⟩, loadBalCoeffB h r) :
      ℕ → {a : H // a ≠ 0} × H)).card ≤ (l ^ k - 1) * l ^ k := by
  have h2 := two_le_pow_of_two_le hl hk
  have hlt1 := pow_lt_pow_succ_of_two_le (k := k) hl
  have : NeZero (l ^ (k + 1)) := ⟨by omega⟩
  let g : Fin (l ^ k - 1) × Fin (l ^ k) → {a : H // a ≠ 0} × H := fun q ↦
    (⟨h ((q.1.val + 1 : ℕ) : ZMod (l ^ (k + 1))), by
      rw [← h0, h.injective.ne_iff]
      simpa [Nat.mod_eq_of_lt q.1.isLt] using
        natCast_succ_mod_ne_zero (m := l ^ k - 1) (n := l ^ (k + 1)) (by omega) (by omega) q.1.val⟩,
      h ((q.2.val : ℕ) : ZMod (l ^ (k + 1))))
  have hsub : s.image (fun r ↦ (⟨loadBalCoeffA h r, loadBalCoeffA_ne_zero hl hk h h0 r⟩,
      loadBalCoeffB h r) : ℕ → {a : H // a ≠ 0} × H) ⊆ Finset.univ.image g := by
    rintro p hp; rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    exact Finset.mem_image.mpr
      ⟨(⟨r % (l ^ k - 1), Nat.mod_lt r (by omega)⟩, ⟨r % l ^ k, Nat.mod_lt r (by omega)⟩),
        Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Under the literal moduli $l^k - 1$ and $l^k$, any finite set of steps visits strictly fewer
than $|(H \setminus \{0\}) \times H| = n(n - 1)$ parameter pairs. -/
theorem card_range_loadBalCoeffPair_lt {l k : ℕ} (hl : 2 ≤ l) (hk : 1 ≤ k)
    {H : Type*} [Fintype H] [DecidableEq H] [Zero H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : Finset ℕ) :
    (s.image (fun r ↦
      (⟨loadBalCoeffA h r, loadBalCoeffA_ne_zero hl hk h h0 r⟩, loadBalCoeffB h r) :
      ℕ → {a : H // a ≠ 0} × H)).card < Fintype.card ({a : H // a ≠ 0} × H) := by
  have h2 := two_le_pow_of_two_le hl hk
  have hlt1 := pow_lt_pow_succ_of_two_le (k := k) hl
  have : NeZero (l ^ (k + 1)) := ⟨by omega⟩
  have hcardH : Fintype.card H = l ^ (k + 1) := by
    rw [← ZMod.card (l ^ (k + 1))]; exact Fintype.card_congr h.symm
  rw [card_affinePerm_parameters hcardH]
  exact lt_of_le_of_lt (card_image_loadBalCoeffPair_le hl hk h h0 s)
    (Nat.mul_lt_mul_of_lt_of_lt (by omega) hlt1)

/-- Concrete counterexample at $l = 2, k = 1$ ($n = 4$): because $2^1 - 1 = 1$, the literal
multiplier $a_r$ is identically $h(1)$ for every step $r$. -/
theorem loadBalCoeffA_binary_one (r : ℕ) :
    loadBalCoeffA (zmodEquivBinaryGaloisField 1) r = zmodEquivBinaryGaloisField 1 1 := by
  simp [loadBalCoeffA, Nat.mod_one]

/-- Concrete non-surjectivity witness at $l = 2, k = 1$ ($n = 4$): the literal schedule visits
at most $2$ of the $12$ parameter pairs in $(\mathrm{GF}(4) \setminus \{0\}) \times \mathrm{GF}(4)$
and fails to surject onto the full parameter space. -/
theorem loadBalCoeffPair_not_surjective_binary_one :
    ¬ Function.Surjective (fun r : ℕ ↦
      (⟨loadBalCoeffA (zmodEquivBinaryGaloisField 1) r,
        loadBalCoeffA_ne_zero le_rfl le_rfl (zmodEquivBinaryGaloisField 1)
          (zmodEquivBinaryGaloisField_zero 1) r⟩,
        loadBalCoeffB (zmodEquivBinaryGaloisField 1) r) :
      ℕ → {a : GaloisField 2 2 // a ≠ 0} × GaloisField 2 2) :=
  loadBalCoeffPair_not_surjective le_rfl le_rfl
    (zmodEquivBinaryGaloisField 1) (zmodEquivBinaryGaloisField_zero 1)

/-- At $l = 2, k = 1$, any finite set of steps under the literal schedule visits at most $2$
distinct pairs in $(\mathrm{GF}(4) \setminus \{0\}) \times \mathrm{GF}(4)$. -/
theorem card_image_loadBalCoeffPair_binary_one_le (s : Finset ℕ) :
    let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
    (s.image (fun r ↦
      (⟨loadBalCoeffA (zmodEquivBinaryGaloisField 1) r,
        loadBalCoeffA_ne_zero le_rfl le_rfl (zmodEquivBinaryGaloisField 1)
          (zmodEquivBinaryGaloisField_zero 1) r⟩,
        loadBalCoeffB (zmodEquivBinaryGaloisField 1) r) :
      ℕ → {a : GaloisField 2 2 // a ≠ 0} × GaloisField 2 2)).card ≤ 2 :=
  let _ : DecidableEq (GaloisField 2 2) := Classical.decEq _
  card_image_loadBalCoeffPair_le (l := 2) (k := 1) le_rfl le_rfl
    (zmodEquivBinaryGaloisField 1) (zmodEquivBinaryGaloisField_zero 1) s

/-- Repaired full-period multiplier $a_t = h((r_t \bmod (n - 1)) + 1) \in H \setminus \{0\}$ with
$n = l^{k+1}$. -/
def loadBalCoeffAFull {l k : ℕ} {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) (r : ℕ) : H :=
  h (((r % (l ^ (k + 1) - 1)) + 1 : ℕ) : ZMod (l ^ (k + 1)))

/-- Repaired full-period shift $b_t = h(r_t \bmod n) \in H$ with $n = l^{k+1}$. -/
def loadBalCoeffBFull {l k : ℕ} {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) (r : ℕ) : H :=
  h ((r % (l ^ (k + 1)) : ℕ) : ZMod (l ^ (k + 1)))
@[simp] theorem loadBalCoeffBFull_zero {l k : ℕ} {H : Type*} (h : ZMod (l ^ (k + 1)) ≃ H) :
    loadBalCoeffBFull h 0 = h 0 := by simp [loadBalCoeffBFull]

/-- For every $l \ge 2$ and zero-preserving bijection $h : \mathbb{Z}_{l^{k+1}} \simeq H$, the
repaired multiplier $a_t = h((r_t \bmod (l^{k+1} - 1)) + 1)$ is always nonzero in $H$. -/
theorem loadBalCoeffAFull_ne_zero {l k : ℕ} (hl : 2 ≤ l)
    {H : Type*} [Zero H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) (r : ℕ) :
    loadBalCoeffAFull h r ≠ 0 := by
  unfold loadBalCoeffAFull; rw [← h0, h.injective.ne_iff]
  have h2 := two_le_pow_succ_of_two_le hl k
  exact natCast_succ_mod_ne_zero (by omega) (by omega) r

/-- Repaired full-period load-balancing decoder using moduli $n - 1$ and $n$ ($n = l^{k+1}$). -/
def loadBalDecodeFull {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) : ZMod (l ^ k) :=
  ((h.symm ((loadBalCoeffAFull h (cellL1Norm s))⁻¹ *
    (h (loadBalRawDecode s) - loadBalCoeffBFull h (cellL1Norm s)))).val : ZMod (l ^ k))
@[simp] theorem loadBalDecodeFull_zero {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    loadBalDecodeFull h (zeroCellState (l ^ (k + 1))) = 0 := by
  have hsymm0 : h.symm 0 = 0 := by rw [← h0, Equiv.symm_apply_apply]
  simp [loadBalDecodeFull, hsymm0]

/-- Repaired full-period candidate target value
$x_t^{(i)} = h^{-1}(a_t\, h(x_t + i\, l^k) + b_t) \in \mathbb{Z}_{l^{k+1}}$. -/
def loadBalCandidateValFull {l k : ℕ} {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : ZMod (l ^ (k + 1)) :=
  h.symm (loadBalCoeffAFull h (cellL1Norm s + 1) * h (loadBalLift x i) +
    loadBalCoeffBFull h (cellL1Norm s + 1))

/-- Repaired full-period candidate cell index
$\Delta x_t^{(i)} = (x_t^{(i)} - \hat{x}_{t-1}') \bmod l^{k+1} \in \mathrm{Fin}\,(l^{k+1})$. -/
def loadBalCandidateCellFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : Fin (l ^ (k + 1)) :=
  ⟨(loadBalCandidateValFull h s x i - loadBalRawDecode s).val, ZMod.val_lt _⟩

/-- Under the repaired full-period schedule, the $l$ candidate cells are pairwise distinct. -/
theorem loadBalCandidateCellFull_injective {l k : ℕ} [NeZero l] (hl : 2 ≤ l)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    Function.Injective (loadBalCandidateCellFull h s x) := fun i j hij ↦ by
  have hh := congrArg h (sub_left_inj.mp (ZMod.val_injective _ (congrArg Fin.val hij)))
  unfold loadBalCandidateValFull at hh; simp only [Equiv.apply_symm_apply, add_left_inj] at hh
  exact loadBalLift_injective hl x
    (h.injective (mul_left_cancel₀ (loadBalCoeffAFull_ne_zero hl h h0 (cellL1Norm s + 1)) hh))

/-- Repaired full-period minimum-load greedy choice among the $l$ candidate cells. -/
noncomputable def loadBalMinChoiceFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) : Fin l :=
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (NeZero.pos l)
  (Finset.exists_min_image Finset.univ
    (fun j : Fin l ↦ s (loadBalCandidateCellFull h s x j)) Finset.univ_nonempty).choose
theorem loadBalMinChoiceFull_spec {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) (j : Fin l) :
    s (loadBalCandidateCellFull h s x (loadBalMinChoiceFull h s x)) ≤
      s (loadBalCandidateCellFull h s x j) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp (NeZero.pos l)
  exact (Finset.exists_min_image Finset.univ
    (fun j : Fin l ↦ s (loadBalCandidateCellFull h s x j)) Finset.univ_nonempty).choose_spec.2
    j (Finset.mem_univ j)

/-- Repaired full-period encoding step with an explicit choice $i \in \mathrm{Fin}\,l$. -/
def loadBalEncodeWithChoiceFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) : CellState (l ^ (k + 1)) :=
  incrCell s (loadBalCandidateCellFull h s x i)

/-- Repaired full-period unconditional load-balancing encoder incrementing the minimum-load
candidate cell. -/
noncomputable def loadBalEncodeFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) : CellState (l ^ (k + 1)) :=
  loadBalEncodeWithChoiceFull h s x (loadBalMinChoiceFull h s x)

/-- Repaired full-period skip-enabled load-balancing encoder. -/
noncomputable def loadBalEncodeSkipFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) : CellState (l ^ (k + 1)) :=
  if loadBalDecodeFull h s = x then s else loadBalEncodeFull h s x

@[simp] theorem cellL1Norm_loadBalEncodeWithChoiceFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) :
    cellL1Norm (loadBalEncodeWithChoiceFull h s x i) = cellL1Norm s + 1 :=
  cellL1Norm_incrCell s (loadBalCandidateCellFull h s x i)
@[simp] theorem cellL1Norm_loadBalEncodeFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    cellL1Norm (loadBalEncodeFull h s x) = cellL1Norm s + 1 :=
  cellL1Norm_loadBalEncodeWithChoiceFull h s x (loadBalMinChoiceFull h s x)
@[simp] theorem loadBalRawDecode_encodeWithChoiceFull {l k : ℕ} [NeZero l] {H : Type*} [Field H]
    (h : ZMod (l ^ (k + 1)) ≃ H) (s : CellState (l ^ (k + 1)))
    (x : ZMod (l ^ k)) (i : Fin l) :
    loadBalRawDecode (loadBalEncodeWithChoiceFull h s x i) = loadBalCandidateValFull h s x i := by
  unfold loadBalEncodeWithChoiceFull; rw [loadBalRawDecode_incrCell]
  simp only [loadBalCandidateCellFull, ZMod.natCast_zmod_val, add_sub_cancel]
@[simp] theorem loadBalDecodeFull_encodeWithChoiceFull {l k : ℕ} [NeZero l] (hl : 2 ≤ l)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) (i : Fin l) :
    loadBalDecodeFull h (loadBalEncodeWithChoiceFull h s x i) = x := by
  unfold loadBalDecodeFull
  rw [cellL1Norm_loadBalEncodeWithChoiceFull, loadBalRawDecode_encodeWithChoiceFull]
  unfold loadBalCandidateValFull
  rw [Equiv.apply_symm_apply, add_sub_cancel_right,
    inv_mul_cancel_left₀ (loadBalCoeffAFull_ne_zero hl h h0 (cellL1Norm s + 1)),
    Equiv.symm_apply_apply, loadBalLift_val_cast_zmod hl]
@[simp] theorem loadBalDecodeFull_loadBalEncodeFull {l k : ℕ} [NeZero l] (hl : 2 ≤ l)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    loadBalDecodeFull h (loadBalEncodeFull h s x) = x :=
  loadBalDecodeFull_encodeWithChoiceFull hl h h0 s x (loadBalMinChoiceFull h s x)
@[simp] theorem loadBalDecodeFull_loadBalEncodeSkipFull {l k : ℕ} [NeZero l] (hl : 2 ≤ l)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0)
    (s : CellState (l ^ (k + 1))) (x : ZMod (l ^ k)) :
    loadBalDecodeFull h (loadBalEncodeSkipFull h s x) = x := by
  unfold loadBalEncodeSkipFull
  split_ifs with hdec <;> [exact hdec; exact loadBalDecodeFull_loadBalEncodeFull hl h h0 s x]

/-- The repaired full-period encoder/decoder pair `(loadBalEncodeFull h, loadBalDecodeFull h)`
is a valid modulation code in $\mathcal{Q}$. -/
theorem isValidModulationCode_loadBalFull {l k : ℕ} [NeZero l] (hl : 2 ≤ l)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    IsValidModulationCode (loadBalEncodeFull h) (loadBalDecodeFull h) where
  decode_encode s x := loadBalDecodeFull_loadBalEncodeFull hl h h0 s x
  monotone_state s _ := le_incrCell s _

/-- The repaired skip-enabled encoder/decoder pair is a valid modulation code in $\mathcal{Q}$. -/
theorem isValidModulationCode_loadBalSkipFull {l k : ℕ} [NeZero l] (hl : 2 ≤ l)
    {H : Type*} [Field H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) :
    IsValidModulationCode (loadBalEncodeSkipFull h) (loadBalDecodeFull h) where
  decode_encode s x := loadBalDecodeFull_loadBalEncodeSkipFull hl h h0 s x
  monotone_state s x := by
    unfold loadBalEncodeSkipFull; split_ifs <;> [exact le_rfl; exact le_incrCell s _]

/-- Concrete instantiation of the repaired full-period binary ($l = 2$, $n = 2^{k+1}$)
load-balancing modulation code over $\mathrm{GF}(2^{k+1})$. -/
theorem isValidModulationCode_binaryLoadBalFull (k : ℕ) :
    IsValidModulationCode (loadBalEncodeFull (zmodEquivBinaryGaloisField k))
      (loadBalDecodeFull (zmodEquivBinaryGaloisField k)) :=
  isValidModulationCode_loadBalFull le_rfl
    (zmodEquivBinaryGaloisField k) (zmodEquivBinaryGaloisField_zero k)

/-- **CRT full-period bijection theorem**: under the repaired schedule with moduli $n - 1$ and
$n$ ($n = l^{k+1} \ge 2$), over any $m = n(n - 1)$ consecutive steps starting at $r_0$, every
parameter pair $(a, b) \in (H \setminus \{0\}) \times H$ occurs exactly once. -/
theorem bijective_loadBalCoeffFullPair_cycle {l k : ℕ} (hl : 2 ≤ l)
    {H : Type*} [Zero H] (h : ZMod (l ^ (k + 1)) ≃ H) (h0 : h 0 = 0) (r₀ : ℕ) :
    Function.Bijective (fun t : Fin (l ^ (k + 1) * (l ^ (k + 1) - 1)) ↦
      (⟨loadBalCoeffAFull h (r₀ + t.val), loadBalCoeffAFull_ne_zero hl h h0 (r₀ + t.val)⟩,
        loadBalCoeffBFull h (r₀ + t.val)) :
      Fin (l ^ (k + 1) * (l ^ (k + 1) - 1)) → {a : H // a ≠ 0} × H) := by
  classical
  let n := l ^ (k + 1)
  have h2 := two_le_pow_succ_of_two_le hl k
  have : NeZero n := ⟨by omega⟩
  let : Fintype H := Fintype.ofEquiv (ZMod n) h
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
    rw [Fintype.card_fin, card_affinePerm_parameters (n := n)
      (by rw [← ZMod.card n]; exact Fintype.card_congr h.symm), mul_comm]⟩
  have hcop : Nat.Coprime (n - 1) n :=
    (show n = (n - 1) + 1 by omega) ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hinj_le : ∀ {t₁ t₂ : Fin (n * (n - 1))}, t₁.val ≤ t₂.val →
      loadBalCoeffAFull h (r₀ + t₁.val) = loadBalCoeffAFull h (r₀ + t₂.val) →
      loadBalCoeffBFull h (r₀ + t₁.val) = loadBalCoeffBFull h (r₀ + t₂.val) → t₁ = t₂ := by
    intro t₁ t₂ hle hA hB
    have hA_val := congrArg ZMod.val (h.injective hA)
    have hB_val := congrArg ZMod.val (h.injective hB)
    have hltA : ∀ u : ℕ, (r₀ + u) % (n - 1) + 1 < n := fun u ↦ by
      have := Nat.mod_lt (r₀ + u) (by omega : 0 < n - 1); omega
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hltA _),
      Nat.mod_eq_of_lt (hltA _)] at hA_val
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega)),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))] at hB_val
    have hsub_eq : (r₀ + t₂.val) - (r₀ + t₁.val) = t₂.val - t₁.val := by omega
    have hdvd : (n - 1) * n ∣ (t₂.val - t₁.val) := hcop.mul_dvd_of_dvd_of_dvd
      (hsub_eq ▸ (Nat.modEq_iff_dvd' (by omega)).mp (by
        change (r₀ + t₁.val) % (n - 1) = (r₀ + t₂.val) % (n - 1); omega))
      (hsub_eq ▸ (Nat.modEq_iff_dvd' (by omega)).mp hB_val)
    have hzero := Nat.eq_zero_of_dvd_of_lt hdvd
      ((Nat.sub_le _ _).trans_lt (t₂.isLt.trans_eq (mul_comm n (n - 1))))
    exact Fin.ext (by omega)
  intro t₁ t₂ hEq
  rcases le_total t₁.val t₂.val with hle | hle
  · exact hinj_le hle (congrArg (fun p ↦ p.1.1) hEq) (congrArg Prod.snd hEq)
  · exact (hinj_le hle (congrArg (fun p ↦ p.1.1) hEq).symm (congrArg Prod.snd hEq).symm).symm

end Papers.arxiv_0910_2005
