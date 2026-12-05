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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_0909_5313.GroupEncodings
public import Papers.arxiv_0909_5313.SchreierSims

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_0909_5313.ZModPrimePowNC2

/-!
# Polynomial-Time Affine Slice Counting in `G ^ n`

This module proves Lemma `corollary_affine_xn` (`Arvind.tex:390-395`) of V. Arvind and
S. Srinivasan, *"The Remote Point Problem, Small Bias Spaces, and Expanding Generator Sets"*
(`arXiv:0909.5313`), reducing prefix-slice counting `|H_y|` for a subgroup `H ≤ G ^ n` to the
polynomial-time Schreier–Sims algorithms of `SchreierSims.lean` via the regular left-multiplication
permutation representation of `G ^ n` on `Fin (n * |G|)`.

## Main definitions
* `prefixSlice`: prefix-constrained slice `H_y = {x ∈ H | ∀ j < y.length, x j = y_j}` of `H ≤ G^n`.
* `AffineSliceInput`, `encAffineSliceInput`: canonical bitstring encoding of `((n, gens), y)`.

## Main results
* `corollary_affine_xn`: Lemma `corollary_affine_xn` (`Arvind.tex:390-395`) — for any fixed finite
  group `G`, there is a deterministic polynomial-time algorithm computing `|H_y|` in binary.
-/

public section

namespace Papers.arxiv_0909_5313

open Turing Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Prefix Slices and Canonical Input Encoding -/

section Encodings

/-- Prefix-constrained slice `H_y = {x ∈ H | ∀ j < y.length, x j = y_j}` of `H ≤ G ^ n`. -/
def prefixSlice {G : Type*} [Group G] {n : ℕ} (H : Subgroup (Fin n → G)) (y : List G) :
    Set (Fin n → G) :=
  { x | x ∈ H ∧ ∀ j : Fin n, j.val < y.length → x j = y.getD j.val 1 }

/-- Membership characterization of `prefixSlice`. -/
theorem mem_prefixSlice_iff {G : Type*} [Group G] {n : ℕ} {H : Subgroup (Fin n → G)}
    {y : List G} {x : Fin n → G} :
    x ∈ prefixSlice H y ↔ x ∈ H ∧ ∀ j : Fin n, j.val < y.length → x j = y.getD j.val 1 := by
  rfl

/-- Input type `((n, gens), y)` for affine slice counting `|H_y|` over a fixed finite group `G`. -/
abbrev AffineSliceInput (G : Type) : Type := (ℕ × List (List G)) × List G

/-- Canonical bitstring encoding of `((n, gens), y)`. -/
noncomputable abbrev encAffineSliceInput (G : Type) [Fintype G] :
    AffineSliceInput G ↪ List Bool :=
  encPair (encSubgroupInput G) (encList (encGroup G))

end Encodings

/-! ### Regular Permutation Representation and Lemma `corollary_affine_xn` -/

section AffineSliceCounting

private abbrev encPermSlice : List ℕ ↪ List Bool := encList encUnary

/-- Regular left-multiplication permutation list on `Fin (n * |G|)` for a vector `v : List G`. -/
private noncomputable def regPermOfVec (G : Type) [Group G] [Fintype G]
    (n : ℕ) (v : List G) : List ℕ :=
  (List.range n).flatMap fun j ↦
    (List.finRange (Fintype.card G)).map fun r ↦
      j * Fintype.card G + (Fintype.equivFin G (v.getD j 1 * (Fintype.equivFin G).symm r)).val

/-- Explicit bijection `G × Fin n ≃ Fin (n * |G|)` matching `regPermOfVec`. -/
private noncomputable def prodFinEquiv (G : Type) [Fintype G] (n : ℕ) :
    G × Fin n ≃ Fin (n * Fintype.card G) where
  toFun p :=
    ⟨p.2.val * Fintype.card G + (Fintype.equivFin G p.1).val, by
      have h1 : (p.2.val + 1) * Fintype.card G ≤ n * Fintype.card G :=
        Nat.mul_le_mul_right _ p.2.isLt
      rw [Nat.succ_mul] at h1
      have h2 := (Fintype.equivFin G p.1).isLt
      omega⟩
  invFun k :=
    have hb : 0 < Fintype.card G := by
      by_contra h0
      have hc : Fintype.card G = 0 := by omega
      exact absurd k.isLt (by simp [hc])
    ((Fintype.equivFin G).symm ⟨k.val % Fintype.card G, Nat.mod_lt _ hb⟩,
      ⟨k.val / Fintype.card G, (Nat.div_lt_iff_lt_mul hb).mpr k.isLt⟩)
  left_inv p := by
    have hb : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨p.1⟩
    have hlt := (Fintype.equivFin G p.1).isLt
    have hdiv : (p.2.val * Fintype.card G + (Fintype.equivFin G p.1).val) / Fintype.card G =
        p.2.val := by
      rw [show p.2.val * Fintype.card G + (Fintype.equivFin G p.1).val =
          (Fintype.equivFin G p.1).val + Fintype.card G * p.2.val by ring,
        Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmod : (p.2.val * Fintype.card G + (Fintype.equivFin G p.1).val) % Fintype.card G =
        (Fintype.equivFin G p.1).val := by
      rw [show p.2.val * Fintype.card G + (Fintype.equivFin G p.1).val =
          (Fintype.equivFin G p.1).val + Fintype.card G * p.2.val by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    ext
    · simp [hmod]
    · simp [hdiv]
  right_inv k := by
    have hb : 0 < Fintype.card G := by
      by_contra h0
      have hc : Fintype.card G = 0 := by omega
      exact absurd k.isLt (by simp [hc])
    ext
    simp only [Equiv.apply_symm_apply]
    rw [Nat.mul_comm]; exact Nat.div_add_mod k.val (Fintype.card G)

/-- Local transparent regular left-multiplication homomorphism `G ^ n →* Equiv.Perm (G × Fin n)`.
-/
private def localRegHom (G : Type) [Group G] (n : ℕ) :
    (Fin n → G) →* Equiv.Perm (G × Fin n) where
  toFun x :=
    { toFun := fun p ↦ (x p.2 * p.1, p.2)
      invFun := fun p ↦ ((x p.2)⁻¹ * p.1, p.2)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp }
  map_one' := by ext ⟨_, _⟩ <;> simp
  map_mul' x y := by ext ⟨_, _⟩ <;> simp [mul_assoc]

private theorem localRegHom_injective (G : Type) [Group G] (n : ℕ) :
    Function.Injective (localRegHom G n) := by
  intro x y hxy
  funext i
  have h := congrArg Prod.fst (Equiv.Perm.congr_fun hxy (1, i))
  simpa [localRegHom] using h

/-- Injective group homomorphism `G ^ n →* Equiv.Perm (Fin (n * |G|))`. -/
private noncomputable def regPermFinHom (G : Type) [Group G] [Fintype G] (n : ℕ) :
    (Fin n → G) →* Equiv.Perm (Fin (n * Fintype.card G)) where
  toFun x := (prodFinEquiv G n).permCongr (localRegHom G n x)
  map_one' := by
    ext k
    simp [Equiv.permCongr_apply]
  map_mul' x y := by
    ext k
    simp [Equiv.permCongr_apply]

private theorem regPermFinHom_injective (G : Type) [Group G] [Fintype G] (n : ℕ) :
    Function.Injective (regPermFinHom G n) :=
  (prodFinEquiv G n).permCongr.injective.comp (localRegHom_injective G n)

private theorem length_regPermOfVec (G : Type) [Group G] [Fintype G] (n : ℕ) (v : List G) :
    (regPermOfVec G n v).length = n * Fintype.card G := by
  unfold regPermOfVec
  rw [List.length_flatMap]
  have hmap : ((List.range n).map fun j ↦
      ((List.finRange (Fintype.card G)).map fun r ↦
        j * Fintype.card G +
          (Fintype.equivFin G (v.getD j 1 * (Fintype.equivFin G).symm r)).val).length) =
      List.replicate n (Fintype.card G) := by
    apply List.ext_getElem (by simp)
    intro j _ _; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem regPermOfVec_getD (G : Type) [Group G] [Fintype G] (n : ℕ) (v : List G)
    {k : ℕ} (hk : k < n * Fintype.card G) :
    (regPermOfVec G n v).getD k 0 = (regPermFinHom G n (vecOfList G n v) ⟨k, hk⟩).val := by
  have hb : 0 < Fintype.card G := Fintype.card_pos
  set j := k / Fintype.card G
  set r := k % Fintype.card G
  have hj : j < n := (Nat.div_lt_iff_lt_mul hb).mpr hk
  have hr : r < Fintype.card G := Nat.mod_lt _ hb
  have hk_eq : k = j * Fintype.card G + r := by
    dsimp only [j, r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod k (Fintype.card G)).symm
  have hfm : ∀ (L : List ℕ) (f : ℕ → List ℕ), (∀ a ∈ L, (f a).length = Fintype.card G) →
      ∀ a (ha : a < L.length), (L.flatMap f)[a * Fintype.card G + r]? = (f (L[a]'ha))[r]? := by
    intro L f hfl
    induction L with
    | nil => intro a ha; simp at ha
    | cons x tl ih =>
      intro a ha
      have hxlen : (f x).length = Fintype.card G := hfl x List.mem_cons_self
      rw [List.flatMap_cons]
      cases a with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (hxlen.symm ▸ hr)]
      | succ a =>
        have hge : (f x).length ≤ (a + 1) * Fintype.card G + r := by
          rw [hxlen, Nat.succ_mul]; omega
        rw [List.getElem?_append_right hge, hxlen,
          show (a + 1) * Fintype.card G + r - Fintype.card G = a * Fintype.card G + r by
            rw [Nat.succ_mul]; omega]
        exact ih (fun y hy ↦ hfl y (List.mem_cons_of_mem x hy)) a (by simpa using ha)
  have hget : (regPermOfVec G n v)[k]? =
      some (j * Fintype.card G +
        (Fintype.equivFin G (v.getD j 1 * (Fintype.equivFin G).symm ⟨r, hr⟩)).val) := by
    rw [hk_eq]
    unfold regPermOfVec
    rw [hfm (List.range n) _ (fun _ _ ↦ by simp) j (by simpa using hj)]
    simp [hr]
  rw [List.getD_eq_getElem?_getD, hget, Option.getD_some]
  simp only [regPermFinHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
    prodFinEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, localRegHom, vecOfList_apply, j, r]

private theorem isPermList_regPermOfVec (G : Type) [Group G] [Fintype G] (n : ℕ) (v : List G) :
    IsPermList (n * Fintype.card G) (regPermOfVec G n v) := by
  rw [isPermList_iff]
  refine ⟨length_regPermOfVec G n v, fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
  · rw [regPermOfVec_getD G n v hi]
    exact (regPermFinHom G n (vecOfList G n v) ⟨i, hi⟩).isLt
  · rw [regPermOfVec_getD G n v hi, regPermOfVec_getD G n v hj] at hij
    exact congrArg Fin.val ((regPermFinHom G n (vecOfList G n v)).injective (Fin.ext hij))

private theorem permOfList_regPermOfVec (G : Type) [Group G] [Fintype G] (n : ℕ) (v : List G) :
    permOfList (n * Fintype.card G) (regPermOfVec G n v) =
      regPermFinHom G n (vecOfList G n v) := by
  ext k
  rw [permOfList_apply_val (isPermList_regPermOfVec G n v) k,
    regPermOfVec_getD G n v k.isLt]

private theorem pt_regPermOfVec (G : Type) [Group G] [Fintype G] :
    ComputableInPolyTime (fun p : ℕ × List G ↦ regPermOfVec G p.1 p.2)
      (encPair encUnary (encList (encGroup G))) encPermSlice := by
  let encIn := encPair encUnary (encList (encGroup G))
  have hn := fst encUnary (encList (encGroup G))
  have hv := snd encUnary (encList (encGroup G))
  have hcell (r : Fin (Fintype.card G)) : ComputableInPolyTime
      (fun q : (ℕ × List G) × ℕ ↦
        q.2 * Fintype.card G +
          (Fintype.equivFin G (q.1.2.getD q.2 1 * (Fintype.equivFin G).symm r)).val)
      (encPair encIn encUnary) encUnary := by
    have hq1 := fst encIn encUnary
    have hj := snd encIn encUnary
    have hg := listGetDWithInput (hv.comp hq1) hj (1 : G)
    have hmulIdx : ComputableInPolyTime
        (fun g : G ↦ (Fintype.equivFin G (g * (Fintype.equivFin G).symm r)).val)
        (encGroup G) encUnary :=
      ComputableInLogSpace.computableInPolyTime
        (computableInLogSpace_of_fintype (encA := encGroup G) (encB := encUnary) _)
    exact unary_add' (unary_mul' hj (const (Fintype.card G))) (hmulIdx.comp hg)
  have hrow := mapConst (List.finRange (Fintype.card G)) (fun r _ ↦ hcell r)
  exact flatMapWith hrow id' (unary_range' hn)

/-- **Lemma `corollary_affine_xn` (`Arvind.tex:390-395`)**:
For any fixed finite group `G`, there is a deterministic polynomial-time algorithm that takes as
input a subgroup `H ≤ G ^ n` (given by a generator list `gens` with `n` in unary) and a prefix
`y : List G` with `y.length ≤ n`, and computes `|H_y|` in binary (`encNat`). -/
theorem corollary_affine_xn (G : Type) [Group G] [Fintype G] :
    ∃ alg : AffineSliceInput G → ℕ,
      ComputableInPolyTime alg (encAffineSliceInput G) encNat ∧
      ∀ (n : ℕ) (gens : List (List G)) (y : List G),
        y.length ≤ n →
        alg ((n, gens), y) = Nat.card (prefixSlice (subgroupOfGens G n gens) y) := by
  obtain ⟨⟨stabAlg, hstab_pt, hstab_spec⟩, ⟨orderAlg, horder_pt, horder_spec⟩,
    ⟨memAlg, hmem_pt, hmem_spec⟩⟩ := schreier_sims
  let b := Fintype.card G
  let alg : AffineSliceInput G → ℕ := fun inp ↦
    let n := inp.1.1
    let gens := inp.1.2
    let y := inp.2
    let i := y.length
    let projGens := gens.map fun v ↦ regPermOfVec G i v
    let projTarget := regPermOfVec G i y
    if memAlg (i * b, (projGens, projTarget)) then
      let fullGens := gens.map fun v ↦ regPermOfVec G n v
      let delta := List.range (i * b)
      orderAlg (n * b, stabAlg (n * b, (fullGens, delta)))
    else 0
  refine ⟨alg, ?_, ?_⟩
  · have hp1 := fst (encSubgroupInput G) (encList (encGroup G))
    have hn := (fst encUnary (encList (encList (encGroup G)))).comp hp1
    have hgens := (snd encUnary (encList (encList (encGroup G)))).comp hp1
    have hy := snd (encSubgroupInput G) (encList (encGroup G))
    have hi := (length_list (encGroup G)).comp hy
    have hib := unary_mul' hi (const b)
    have hnb := unary_mul' hn (const b)
    have hprojGens := mapWith (pt_regPermOfVec G) hi hgens
    have hprojTar := (pt_regPermOfVec G).comp (hi.prod hy)
    have hcond := hmem_pt.comp (hib.prod (hprojGens.prod hprojTar))
    have hfullGens := mapWith (pt_regPermOfVec G) hn hgens
    have hdelta := unary_range' hib
    have hstab := hstab_pt.comp (hnb.prod (hfullGens.prod hdelta))
    have hord := horder_pt.comp (hnb.prod hstab)
    exact ite' hcond hord (const 0)
  · intro n gens y hyn
    set i := y.length
    set H := subgroupOfGens G n gens
    set projGens := gens.map fun v ↦ regPermOfVec G i v
    set projTarget := regPermOfVec G i y
    set fullGens := gens.map fun v ↦ regPermOfVec G n v
    set delta := List.range (i * b)
    let projHom : (Fin n → G) →* (Fin i → G) :=
      { toFun := fun x j ↦ x ⟨j.val, lt_of_lt_of_le j.isLt hyn⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
    have hproj_gens : subgroupOfGens G i gens = H.map projHom := by
      dsimp only [H]
      rw [subgroupOfGens_eq, subgroupOfGens_eq, MonoidHom.map_closure]
      congr 1
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨vecOfList G n v, ⟨v, hv, rfl⟩, by ext j; simp [projHom, vecOfList_apply]⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨v, hv, by ext j; simp [projHom, vecOfList_apply]⟩
    have hproj_perm_sub : permSubgroupOfGens (i * b) projGens =
        (subgroupOfGens G i gens).map (regPermFinHom G i) := by
      rw [permSubgroupOfGens_eq, subgroupOfGens_eq, MonoidHom.map_closure]
      congr 1
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        exact ⟨vecOfList G i v, ⟨v, hv, rfl⟩, (permOfList_regPermOfVec G i v).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨regPermOfVec G i v, List.mem_map.mpr ⟨v, hv, rfl⟩,
          permOfList_regPermOfVec G i v⟩
    have hfull_perm_sub : permSubgroupOfGens (n * b) fullGens = H.map (regPermFinHom G n) := by
      dsimp only [H]
      rw [permSubgroupOfGens_eq, subgroupOfGens_eq, MonoidHom.map_closure]
      congr 1
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨l, hl, rfl⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        exact ⟨vecOfList G n v, ⟨v, hv, rfl⟩, (permOfList_regPermOfVec G n v).symm⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨regPermOfVec G n v, List.mem_map.mpr ⟨v, hv, rfl⟩,
          permOfList_regPermOfVec G n v⟩
    have hproj_isP : ∀ l ∈ projGens, IsPermList (i * b) l := by
      intro l hl
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact isPermList_regPermOfVec G i v
    have hfull_isP : ∀ l ∈ fullGens, IsPermList (n * b) l := by
      intro l hl
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      exact isPermList_regPermOfVec G n v
    have hmem_iff : memAlg (i * b, (projGens, projTarget)) = true ↔
        (prefixSlice H y).Nonempty := by
      rw [hmem_spec (i * b) projGens projTarget hproj_isP (isPermList_regPermOfVec G i y),
        permOfList_regPermOfVec, hproj_perm_sub, hproj_gens]
      constructor
      · rintro ⟨_, ⟨x, hxH, rfl⟩, hEq⟩
        have hx_proj : projHom x = vecOfList G i y := regPermFinHom_injective G i hEq
        refine ⟨x, mem_prefixSlice_iff.mpr ⟨hxH, fun j hj ↦ ?_⟩⟩
        have hval := congrFun hx_proj ⟨j.val, hj⟩
        simpa [projHom, vecOfList_apply] using hval
      · rintro ⟨x, hx⟩
        obtain ⟨hxH, hxeq⟩ := mem_prefixSlice_iff.mp hx
        refine ⟨projHom x, ⟨x, hxH, rfl⟩, congrArg (regPermFinHom G i) ?_⟩
        ext j
        rw [vecOfList_apply]
        exact hxeq ⟨j.val, lt_of_lt_of_le j.isLt hyn⟩ j.isLt
    dsimp only [alg]
    split_ifs with hcond
    · obtain ⟨x₀, hx₀⟩ := hmem_iff.mp hcond
      obtain ⟨hx₀H, hx₀_eq⟩ := mem_prefixSlice_iff.mp hx₀
      obtain ⟨hstab_isP, hstab_eq⟩ := hstab_spec (n * b) fullGens delta hfull_isP
      rw [horder_spec (n * b) _ hstab_isP, hstab_eq, hfull_perm_sub]
      let K : Subgroup (Fin n → G) :=
        { carrier := { x | x ∈ H ∧ ∀ j : Fin n, j.val < i → x j = 1 }
          mul_mem' := fun hx hz ↦ ⟨H.mul_mem hx.1 hz.1, fun j hj ↦ by simp [hx.2 j hj, hz.2 j hj]⟩
          one_mem' := ⟨H.one_mem, fun _ _ ↦ rfl⟩
          inv_mem' := fun hx ↦ ⟨H.inv_mem hx.1, fun j hj ↦ by simp [hx.2 j hj]⟩ }
      have hcard_K_slice : Nat.card K = Nat.card (prefixSlice H y) := by
        refine Nat.card_congr
          { toFun := fun k ↦ ⟨x₀ * k.1, mem_prefixSlice_iff.mpr
              ⟨H.mul_mem hx₀H k.2.1, fun j hj ↦ by simp [hx₀_eq j hj, k.2.2 j hj]⟩⟩
            invFun := fun x ↦ ⟨x₀⁻¹ * x.1,
              ⟨H.mul_mem (H.inv_mem hx₀H) (mem_prefixSlice_iff.mp x.2).1, fun j hj ↦ by
                simp [(mem_prefixSlice_iff.mp x.2).2 j hj, hx₀_eq j hj]⟩⟩
            left_inv := fun k ↦ Subtype.ext (by simp)
            right_inv := fun x ↦ Subtype.ext (by simp) }
      rw [← hcard_K_slice]
      have hstab_K : pointwiseStabilizer (H.map (regPermFinHom G n))
            { t : Fin (n * b) | t.val ∈ delta } = K.map (regPermFinHom G n) := by
        ext σ
        simp only [mem_pointwiseStabilizer_iff, Subgroup.mem_map, delta, List.mem_range]
        constructor
        · rintro ⟨⟨x, hxH, rfl⟩, hfix⟩
          refine ⟨x, ⟨hxH, fun j hj ↦ ?_⟩, rfl⟩
          have ht_lt : j.val * b + (Fintype.equivFin G (1 : G)).val < i * b := by
            have h1 : (j.val + 1) * b ≤ i * b := Nat.mul_le_mul_right b hj
            rw [Nat.succ_mul] at h1
            have h2 := (Fintype.equivFin G (1 : G)).isLt
            omega
          have hft := hfix (prodFinEquiv G n (1, j)) ht_lt
          have h1 := congrArg (prodFinEquiv G n).symm hft
          simp only [regPermFinHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
            Equiv.symm_apply_apply] at h1
          have hfst := congrArg Prod.fst h1
          simpa [localRegHom] using hfst
        · rintro ⟨x, ⟨hxH, hx1⟩, rfl⟩
          refine ⟨⟨x, hxH, rfl⟩, fun t ht ↦ ?_⟩
          have hb : 0 < b := Fintype.card_pos
          set p := (prodFinEquiv G n).symm t
          have hp2_lt : p.2.val < i := by
            have : p.2.val = t.val / b := rfl
            rw [this]
            exact (Nat.div_lt_iff_lt_mul hb).mpr ht
          have hact : localRegHom G n x p = p := by
            ext
            · simp [localRegHom, hx1 p.2 hp2_lt]
            · rfl
          change prodFinEquiv G n (localRegHom G n x p) = t
          rw [hact]
          exact (prodFinEquiv G n).apply_symm_apply t
      rw [hstab_K]
      symm
      exact Nat.card_congr
        (Equiv.ofBijective
          (fun k : K ↦ (⟨regPermFinHom G n k.1, ⟨k.1, k.2, rfl⟩⟩ : K.map (regPermFinHom G n)))
          ⟨fun a b h ↦ Subtype.ext (regPermFinHom_injective G n (congrArg Subtype.val h)),
           fun ⟨_, k, hk, hEq⟩ ↦ ⟨⟨k, hk⟩, Subtype.ext hEq⟩⟩)
    · have hemp : prefixSlice H y = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        exact hcond (hmem_iff.mpr ⟨x, hx⟩)
      simp [hemp]

end AffineSliceCounting

end Papers.arxiv_0909_5313
