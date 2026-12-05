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

public import Papers.arxiv_0909_5313.AMNSmallBias

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Small-Bias Spaces and Expanding Generator Sets in Abelian Groups

This module proves the three headline small-bias and expander-construction results of Section 4:
* Theorem `thm_AMN_construction` (`Arvind.tex:658-664`): explicit deterministic logspace and
  logspace-uniform `FNC^2` construction of `O((n / ε) ^ 2)`-size symmetric `ε`-biased spaces
  in `ℤ_d ^ n` for any fixed `d ≥ 1`.
* Lemma `corollary_gp_spaces` (`Arvind.tex:696-701`): extension to arbitrary fixed finite Abelian
  groups `G ^ n` with the same `O((n / ε) ^ 2)` size bound via the fundamental theorem of finite
  Abelian groups and `IsEpsBiasedSpace.map_of_surjective`.
* Lemma `corollary_exp_groups` (`Arvind.tex:797-803`): explicit logspace / `FNC^2` construction
  of symmetric `O((n / α) ^ 2)`-size expanding generating sets for Cayley graphs on `G ^ n` via
  `lemma_e_bias_exp_pow`.
-/

public section

namespace Papers.arxiv_0909_5313

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

section MainTheorems

private theorem equiv_symmetrize_of_half {G : Type} [Group G] (n q : ℕ)
    (v : Fin q → Fin n → G) (L : List (List G))
    (hL_len : L.length = 2 * q)
    (hL_first : ∀ x : Fin q, vecOfList G n (L[x.val]'(by omega)) = v x)
    (hL_second : ∀ x : Fin q, vecOfList G n (L[q + x.val]'(by omega)) = (v x)⁻¹) :
    let S := SymmetricMultiset.symmetrize v
    S.card = L.length ∧
      ∃ e : S.Index ≃ Fin L.length, ∀ i : S.Index, S.val i = vecOfList G n (L[(e i).val]) := by
  intro S
  refine ⟨by rw [SymmetricMultiset.card_symmetrize, Fintype.card_fin, hL_len], ?_⟩
  let e0 : Fin q ⊕ Fin q ≃ Fin (2 * q) :=
    { toFun := Sum.elim (fun x ↦ ⟨x.val, by omega⟩) (fun x ↦ ⟨q + x.val, by omega⟩)
      invFun := fun i ↦ if h : i.val < q then Sum.inl ⟨i.val, h⟩
        else Sum.inr ⟨i.val - q, by omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x => simp [x.isLt]
        | inr x =>
          have hnot : ¬(q + x.val < q) := by omega
          simp [hnot]
      right_inv := fun i ↦ by
        by_cases h : i.val < q
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Fin.ext (by dsimp only; omega) }
  let eFull : S.Index ≃ Fin L.length :=
    (SymmetricMultiset.symmetrizeIndexEquiv v).trans (e0.trans (finCongr hL_len.symm))
  refine ⟨eFull, fun i ↦ ?_⟩
  rw [SymmetricMultiset.symmetrize_val_apply]
  have hval (s : Fin q ⊕ Fin q) :
      Sum.elim v (fun j ↦ (v j)⁻¹) s =
        vecOfList G n (L[(e0 s).val]'(by have := (e0 s).isLt; omega)) := by
    cases s with
    | inl x => exact (hL_first x).symm
    | inr x => exact (hL_second x).symm
  exact hval (SymmetricMultiset.symmetrizeIndexEquiv v i)

/-- **Theorem `thm_AMN_construction` (`Arvind.tex:658-664`, Azar–Motwani–Naor 1998)**:
For any fixed `d ≥ 1`, there is a deterministic logspace (and hence logspace-uniform `FNC^2`)
algorithm that, on unary inputs `(n, m)` (`ε = 1 / m`), outputs a list of `2 * q = O_d((n * m)^2)`
vectors of length `n` in `Multiplicative (ZMod d)` forming a symmetric `(1 / m)`-biased space in
`(Multiplicative (ZMod d)) ^ n`. -/
theorem thm_AMN_construction (d : ℕ) [NeZero d] :
    ∃ (alg : ℕ × ℕ → List (List (Multiplicative (ZMod d)))) (C : ℕ),
      ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup (Multiplicative (ZMod d))))) ∧
      LogSpaceUniformFNC 2 alg (encPair encUnary encUnary)
        (encList (encList (encGroup (Multiplicative (ZMod d))))) ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (∀ v ∈ alg (n, m), v.length = n) ∧
        ∃ S : SymmetricMultiset (Fin n → Multiplicative (ZMod d)),
          S.card = (alg (n, m)).length ∧
          (∃ e : S.Index ≃ Fin (alg (n, m)).length,
            ∀ i : S.Index,
              S.val i = vecOfList (Multiplicative (ZMod d)) n ((alg (n, m))[(e i).val])) ∧
          S.card ≤ C * (n * m) ^ 2 ∧
          IsEpsBiasedSpace ((1 : ℝ) / m) S := by
  by_cases hd : 2 ≤ d
  · let rows : ℕ × ℕ → ℕ := fun nm ↦ 2 * (amnParams d nm.1 nm.2).2
    let entry : (ℕ × ℕ) × (ℕ × ℕ) → Multiplicative (ZMod d) := fun p ↦
      Multiplicative.ofAdd ((amnCoord d p.1.1 p.1.2 p.2.1 p.2.2 : ℕ) : ZMod d)
    let alg : ℕ × ℕ → List (List (Multiplicative (ZMod d))) := fun nm ↦
      (List.range (rows nm)).map fun r ↦ (List.range nm.1).map fun j ↦ entry (nm, (r, j))
    let C : ℕ := 2 * (amnPrime d) ^ (Nat.totient d) * (16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2
    have hrows : ComputableInSpace rows (encPair encNat encNat) encNat
        fun p ↦ (encPair encNat encNat p).length :=
      budget_natMul (budget_const 2)
        (budget_amnParams hd (ComputableInSpace.fst encNat encNat)
          (ComputableInSpace.snd encNat encNat)).snd'
    have hentry : ComputableInSpace entry
        (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encGroup (Multiplicative (ZMod d)))
        fun p ↦ (encPair (encPair encNat encNat) (encPair encNat encNat) p).length := by
      have hp1 := ComputableInSpace.fst (encPair encNat encNat) (encPair encNat encNat)
      have hp2 := ComputableInSpace.snd (encPair encNat encNat) (encPair encNat encNat)
      have hcoord := budget_amnCoord hd hp1.fst' hp1.snd' hp2.fst' hp2.snd'
      have hfin := budget_finMod (by omega : 0 < d) hcoord
      refine (budget_finite (encC := encGroup (Multiplicative (ZMod d)))
        (fun a : Fin d ↦ Multiplicative.ofAdd ((a.val : ℕ) : ZMod d)) hfin).of_enc_eq fun p ↦ ?_
      dsimp only [entry]
      congr 1; congr 1
      have hmod : amnCoord d p.1.1 p.1.2 p.2.1 p.2.2 % d = amnCoord d p.1.1 p.1.2 p.2.1 p.2.2 := by
        rw [amnCoord_eq]
        dsimp only
        split_ifs <;> exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      rw [hmod]
    have hlog : ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup (Multiplicative (ZMod d))))) :=
      computableInLogSpace_matrix_unary_pair (Multiplicative (ZMod d)) hrows
        (amnRows_poly_bound hd) hentry
    refine ⟨alg, C, hlog, FL_subset_LogSpaceUniformFNC2 hlog, fun n m hn hm ↦ ?_⟩
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hv
      simp
    · let pq := amnParams d n m
      let k := pq.1
      let q := pq.2
      let p := amnPrime d
      let tail := leastIrredCode p k
      let g := leastPrimGenCode p k tail
      let f : Fin q → (Fin n → Multiplicative (ZMod d)) :=
        fun x i ↦ Multiplicative.ofAdd
          ((dlogModDCode p k tail g d (polySubCode p k x.val i.val) : ℕ) : ZMod d)
      let S := SymmetricMultiset.symmetrize f
      have hlen : (alg (n, m)).length = 2 * q := by simp [alg, rows, q, pq]
      have hfirst (x : Fin q) :
          vecOfList (Multiplicative (ZMod d)) n ((alg (n, m))[x.val]'(by omega)) = f x := by
        funext i
        rw [vecOfList_apply]
        simp only [alg, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
          entry, amnCoord_eq, x.isLt, ↓reduceIte, f, pq, q]
        congr 1
        exact ZMod.natCast_mod _ d
      have hsecond (x : Fin q) :
          vecOfList (Multiplicative (ZMod d)) n ((alg (n, m))[q + x.val]'(by omega)) = (f x)⁻¹ := by
        funext i
        rw [vecOfList_apply, Pi.inv_apply]
        have hnot : ¬(q + x.val < q) := by omega
        simp only [alg, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some,
          entry, amnCoord_eq, hnot, ↓reduceIte, Nat.add_sub_cancel_left, f, pq, q]
        change Multiplicative.ofAdd (((d - dlogModDCode p k tail g d (polySubCode p k x.val i.val) %
          d) % d : ℕ) : ZMod d) =
          Multiplicative.ofAdd (-((dlogModDCode p k tail g d (polySubCode p k x.val i.val) : ℕ) :
            ZMod d))
        congr 1
        have hlt : dlogModDCode p k tail g d (polySubCode p k x.val i.val) % d < d :=
          Nat.mod_lt _ (by omega)
        rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      obtain ⟨hcard, he⟩ := equiv_symmetrize_of_half n q f (alg (n, m)) hlen hfirst hsecond
      refine ⟨S, hcard, he, ?_, amn_isEpsBiasedSpace hd n m hn hm⟩
      rw [hcard, hlen]
      have hq_le := (amnParams_spec hd n m).2.2.2.2.1
      have ht_le := amnTarget_le_const_mul_sq d n m hn hm
      calc 2 * q ≤ 2 * (p ^ Nat.totient d * amnTarget d n m) := Nat.mul_le_mul_left 2 hq_le
        _ ≤ 2 * (p ^ Nat.totient d * ((16 * (d + 1) ^ 3 * (d + 2) + 3) ^ 2 * (n * m) ^ 2)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ht_le)
        _ = C * (n * m) ^ 2 := by dsimp only [C, p]; ring
  · have hd1 : d = 1 := by have := NeZero.ne d; omega
    subst hd1
    let alg : ℕ × ℕ → List (List (Multiplicative (ZMod 1))) := fun nm ↦
      (List.range 2).map fun _ ↦ (List.range nm.1).map fun _ ↦ (1 : Multiplicative (ZMod 1))
    have hlog : ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup (Multiplicative (ZMod 1))))) :=
      computableInLogSpace_matrix_unary_pair (Multiplicative (ZMod 1))
        (budget_const 2) ⟨1, fun _ _ ↦ by simp⟩
        (budget_const (1 : Multiplicative (ZMod 1)))
    refine ⟨alg, 2, hlog, FL_subset_LogSpaceUniformFNC2 hlog, fun n m hn hm ↦ ?_⟩
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv; simp
    · let f : Fin 1 → (Fin n → Multiplicative (ZMod 1)) := fun _ _ ↦ 1
      let S := SymmetricMultiset.symmetrize f
      have hlen : (alg (n, m)).length = 2 * 1 := rfl
      have hfirst (x : Fin 1) :
          vecOfList (Multiplicative (ZMod 1)) n ((alg (n, m))[x.val]'(by omega)) = f x := by
        funext i; exact Subsingleton.elim _ _
      have hsecond (x : Fin 1) :
          vecOfList (Multiplicative (ZMod 1)) n ((alg (n, m))[1 + x.val]'(by omega)) = (f x)⁻¹ := by
        funext i; exact Subsingleton.elim _ _
      obtain ⟨hcard, he⟩ := equiv_symmetrize_of_half n 1 f (alg (n, m)) hlen hfirst hsecond
      refine ⟨S, hcard, he, ?_, ?_⟩
      · rw [hcard, hlen]; have : 1 ≤ (n * m) ^ 2 := Nat.one_le_pow 2 _ (Nat.mul_pos hn hm); omega
      · rw [isEpsBiasedSpace_iff]
        refine ⟨by rw [hcard, hlen]; omega, fun χ hχ ↦ absurd ?_ hχ⟩
        refine DFunLike.ext _ _ fun v ↦ ?_
        have hv1 : v = 1 := funext fun _ ↦ Subsingleton.elim _ _
        rw [hv1, map_one, MonoidHom.one_apply]

/-- Helper: computing the base-`D` tuple code `∑ t < s, amnCoord D (r * n) m row (r * j + t) * D^t`
within a common space budget for a fixed constant `r`. -/
private theorem budget_amnTupleCode {D : ℕ} (hD : 2 ≤ D) (r : ℕ)
    {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {nf mf rowf jf : α → ℕ}
    (hn : ComputableInSpace nf encIn encNat Bs)
    (hm : ComputableInSpace mf encIn encNat Bs)
    (hrow : ComputableInSpace rowf encIn encNat Bs)
    (hj : ComputableInSpace jf encIn encNat Bs) :
    ∀ s : ℕ, ComputableInSpace
      (fun x ↦ ∑ t ∈ Finset.range s,
        amnCoord D (r * nf x) (mf x) (rowf x) (r * jf x + t) * D ^ t)
      encIn encNat Bs := by
  intro s
  induction s with
  | zero =>
    simpa using
      (budget_const (encB := encNat) 0 : ComputableInSpace (fun _ : α ↦ 0) encIn encNat Bs)
  | succ s ih =>
    have hcoord := budget_amnCoord hD (budget_natMul (budget_const r) hn) hm hrow
      (budget_natAdd (budget_natMul (budget_const r) hj) (budget_const s))
    have hterm := budget_natMul hcoord (budget_const (D ^ s))
    refine (budget_natAdd ih hterm).of_enc_eq fun x ↦ ?_
    rw [Finset.sum_range_succ]

private theorem amnTupleCode_digit {D s : ℕ} (hD : 0 < D) (f : ℕ → ℕ)
    (hf : ∀ t < s, f t < D) (t : ℕ) (ht : t < s) :
    ((∑ i ∈ Finset.range s, f i * D ^ i) / D ^ t) % D = f t := by
  induction s generalizing f t with
  | zero => omega
  | succ s ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∑ i ∈ Finset.range s, f (i + 1) * D ^ (i + 1) =
        D * ∑ i ∈ Finset.range s, f (i + 1) * D ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
    rw [hshift, pow_zero, mul_one]
    cases t with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos s))]
    | succ t =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hD,
        Nat.div_eq_of_lt (hf 0 (Nat.succ_pos s)), Nat.add_zero]
      exact ih (fun i ↦ f (i + 1)) (fun i hi ↦ hf (i + 1) (by omega)) t (by omega)

private theorem amnTupleCode_lt {D s : ℕ} (f : ℕ → ℕ) (hf : ∀ t < s, f t < D) :
    ∑ i ∈ Finset.range s, f i * D ^ i < D ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih fun i hi ↦ hf i (by omega)
    have h2 : f s + 1 ≤ D := hf s (Nat.lt_succ_self s)
    have h3 : (f s + 1) * D ^ s ≤ D * D ^ s := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, one_mul] at h3
    omega

/-- **Lemma `corollary_gp_spaces` (`Arvind.tex:696-701`)**:
For any fixed finite Abelian group `G`, there is a deterministic logspace (and hence
logspace-uniform `FNC^2`) algorithm that, on unary inputs `(n, m)` (`ε = 1 / m`), outputs a list
of `O_G((n * m) ^ 2)` vectors of length `n` in `G` forming a symmetric `(1 / m)`-biased space in
`G ^ n`. -/
theorem corollary_gp_spaces (G : Type) [CommGroup G] [Fintype G] :
    ∃ (alg : ℕ × ℕ → List (List G)) (C : ℕ),
      ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup G))) ∧
      LogSpaceUniformFNC 2 alg (encPair encUnary encUnary)
        (encList (encList (encGroup G))) ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (∀ v ∈ alg (n, m), v.length = n) ∧
        ∃ S : SymmetricMultiset (Fin n → G),
          S.card = (alg (n, m)).length ∧
          (∃ e : S.Index ≃ Fin (alg (n, m)).length,
            ∀ i : S.Index, S.val i = vecOfList G n ((alg (n, m))[(e i).val])) ∧
          S.card ≤ C * (n * m) ^ 2 ∧
          IsEpsBiasedSpace ((1 : ℝ) / m) S := by
  classical
  obtain ⟨ι, hιFin, dFam, hdFam_gt1, ⟨eG⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  by_cases hι_empty : IsEmpty ι
  · have hsub : Subsingleton G := by
      refine ⟨fun x y ↦ eG.injective (funext fun i ↦ (hι_empty.false i).elim)⟩
    let alg : ℕ × ℕ → List (List G) := fun nm ↦
      (List.range 2).map fun _ ↦ (List.range nm.1).map fun _ ↦ (1 : G)
    have hlog : ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup G))) :=
      computableInLogSpace_matrix_unary_pair G (budget_const 2) ⟨1, fun _ _ ↦ by simp⟩
        (budget_const (1 : G))
    refine ⟨alg, 2, hlog, FL_subset_LogSpaceUniformFNC2 hlog, fun n m hn hm ↦ ?_⟩
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv; simp
    · let f : Fin 1 → (Fin n → G) := fun _ _ ↦ 1
      let S := SymmetricMultiset.symmetrize f
      have hlen : (alg (n, m)).length = 2 * 1 := rfl
      have hfirst (x : Fin 1) : vecOfList G n ((alg (n, m))[x.val]'(by omega)) = f x := by
        funext i; exact Subsingleton.elim _ _
      have hsecond (x : Fin 1) : vecOfList G n ((alg (n, m))[1 + x.val]'(by omega)) = (f x)⁻¹ := by
        funext i; exact Subsingleton.elim _ _
      obtain ⟨hcard, he⟩ := equiv_symmetrize_of_half n 1 f (alg (n, m)) hlen hfirst hsecond
      refine ⟨S, hcard, he, ?_, ?_⟩
      · rw [hcard, hlen]; have : 1 ≤ (n * m) ^ 2 := Nat.one_le_pow 2 _ (Nat.mul_pos hn hm); omega
      · rw [isEpsBiasedSpace_iff]
        refine ⟨by rw [hcard, hlen]; omega, fun χ hχ ↦ absurd ?_ hχ⟩
        refine DFunLike.ext _ _ fun v ↦ ?_
        have hv1 : v = 1 := funext fun _ ↦ Subsingleton.elim _ _
        rw [hv1, map_one, MonoidHom.one_apply]
  · have : Nonempty ι := not_isEmpty_iff.mp hι_empty
    let r : ℕ := Fintype.card ι
    have hr_pos : 1 ≤ r := Fintype.card_pos
    let eι : Fin r ≃ ι := (Fintype.equivFin ι).symm
    let D : ℕ := ∏ i : ι, dFam i
    have hD_ge2 : 2 ≤ D := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h1 : dFam i₀ ∣ D := Finset.dvd_prod_of_mem dFam (Finset.mem_univ i₀)
      have hpos : 0 < D := Finset.prod_pos fun i _ ↦ by have := hdFam_gt1 i; omega
      have hle : dFam i₀ ≤ D := Nat.le_of_dvd hpos h1
      have := hdFam_gt1 i₀
      omega
    have : NeZero D := ⟨by omega⟩
    have hNeZ (i : ι) : NeZero (dFam i) := ⟨by have := hdFam_gt1 i; omega⟩
    let projComp (i : ι) : Multiplicative (ZMod D) →* Multiplicative (ZMod (dFam i)) :=
      AddMonoidHom.toMultiplicative
        (ZMod.castHom (Finset.dvd_prod_of_mem dFam (Finset.mem_univ i))
          (ZMod (dFam i))).toAddMonoidHom
    have hprojComp_surj (i : ι) : Function.Surjective (projComp i) := fun y ↦ by
      obtain ⟨x, hx⟩ := ZMod.castHom_surjective (Finset.dvd_prod_of_mem dFam (Finset.mem_univ i))
        (Multiplicative.toAdd y)
      exact ⟨Multiplicative.ofAdd x, hx⟩
    let π : (Fin r → Multiplicative (ZMod D)) →* G :=
      eG.symm.toMonoidHom.comp
        (MonoidHom.pi fun i : ι ↦ (projComp i).comp (Pi.evalMonoidHom _ (eι.symm i)))
    have hπ_surj : Function.Surjective π := fun g ↦ by
      choose pre hpre using fun i : ι ↦ hprojComp_surj i (eG g i)
      refine ⟨fun t : Fin r ↦ pre (eι t), ?_⟩
      change eG.symm (fun i ↦ projComp i (pre (eι (eι.symm i)))) = g
      have hfun : (fun i ↦ projComp i (pre (eι (eι.symm i)))) = eG g := by
        funext i; rw [eι.apply_symm_apply, hpre i]
      rw [hfun, eG.symm_apply_apply]
    let decodeG : Fin (D ^ r) → G := fun code ↦
      π (fun t : Fin r ↦ Multiplicative.ofAdd ((((code.val / D ^ t.val) % D : ℕ) : ZMod D)))
    let rows : ℕ × ℕ → ℕ := fun nm ↦ 2 * (amnParams D (r * nm.1) nm.2).2
    let entry : (ℕ × ℕ) × (ℕ × ℕ) → G := fun p ↦
      π (fun t : Fin r ↦ Multiplicative.ofAdd
        ((amnCoord D (r * p.1.1) p.1.2 p.2.1 (r * p.2.2 + t.val) : ℕ) : ZMod D))
    let alg : ℕ × ℕ → List (List G) := fun nm ↦
      (List.range (rows nm)).map fun row ↦ (List.range nm.1).map fun j ↦ entry (nm, (row, j))
    let C : ℕ :=
      2 * (amnPrime D) ^ (Nat.totient D) * (16 * (D + 1) ^ 3 * (D + 2) + 3) ^ 2 * r ^ 2
    have hrows : ComputableInSpace rows (encPair encNat encNat) encNat
        fun p ↦ (encPair encNat encNat p).length :=
      budget_natMul (budget_const 2)
        (budget_amnParams hD_ge2
          (budget_natMul (budget_const r) (ComputableInSpace.fst encNat encNat))
          (ComputableInSpace.snd encNat encNat)).snd'
    have hrows_poly : ∃ c : ℕ, ∀ n m, rows (n, m) ≤ (n + m + 2) ^ c := by
      obtain ⟨c0, hc0⟩ := amnRows_poly_bound hD_ge2
      refine ⟨(r + 1) * c0, fun n m ↦ ?_⟩
      have h1 := hc0 (r * n) m
      have h2 : r * n + m + 2 ≤ (n + m + 2) ^ (r + 1) := by
        have hlin : r * n + m + 2 ≤ (r + 1) * (n + m + 2) := by nlinarith
        have hr_pow : r + 1 ≤ (n + m + 2) ^ r := by
          calc r + 1 ≤ 2 ^ r := by
                induction r with
                | zero => simp
                | succ k ih => rw [pow_succ']; omega
            _ ≤ (n + m + 2) ^ r := Nat.pow_le_pow_left (by omega) r
        calc r * n + m + 2 ≤ (r + 1) * (n + m + 2) := hlin
          _ ≤ (n + m + 2) ^ r * (n + m + 2) := Nat.mul_le_mul_right _ hr_pow
          _ = (n + m + 2) ^ (r + 1) := (pow_succ _ _).symm
      calc rows (n, m) ≤ (r * n + m + 2) ^ c0 := h1
        _ ≤ ((n + m + 2) ^ (r + 1)) ^ c0 := Nat.pow_le_pow_left h2 c0
        _ = (n + m + 2) ^ ((r + 1) * c0) := (pow_mul _ _ _).symm
    have hentry : ComputableInSpace entry
        (encPair (encPair encNat encNat) (encPair encNat encNat)) (encGroup G)
        fun p ↦ (encPair (encPair encNat encNat) (encPair encNat encNat) p).length := by
      have hp1 := ComputableInSpace.fst (encPair encNat encNat) (encPair encNat encNat)
      have hp2 := ComputableInSpace.snd (encPair encNat encNat) (encPair encNat encNat)
      have hcode := budget_amnTupleCode hD_ge2 r hp1.fst' hp1.snd' hp2.fst' hp2.snd' r
      have hfin := budget_finMod (Nat.pow_pos (n := r) (by omega : 0 < D)) hcode
      refine (budget_finite (encC := encGroup G) decodeG hfin).of_enc_eq fun p ↦ ?_
      dsimp only [entry, decodeG]
      congr 1; congr 1
      funext t
      have hlt_all : ∀ i < r, amnCoord D (r * p.1.1) p.1.2 p.2.1 (r * p.2.2 + i) < D := by
        intro i _
        rw [amnCoord_eq]
        dsimp only
        split_ifs <;> exact Nat.mod_lt _ (by omega)
      have hsum_lt := amnTupleCode_lt (D := D) (s := r)
        (fun i ↦ amnCoord D (r * p.1.1) p.1.2 p.2.1 (r * p.2.2 + i)) hlt_all
      rw [Nat.mod_eq_of_lt hsum_lt,
        amnTupleCode_digit (by omega : 0 < D) _ hlt_all t.val t.isLt]
    have hlog : ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup G))) :=
      computableInLogSpace_matrix_unary_pair G hrows hrows_poly hentry
    refine ⟨alg, C, hlog, FL_subset_LogSpaceUniformFNC2 hlog, fun n m hn hm ↦ ?_⟩
    refine ⟨fun v hv ↦ ?_, ?_⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hv; simp
    · let pq := amnParams D (r * n) m
      let k := pq.1
      let q := pq.2
      let p := amnPrime D
      let tail := leastIrredCode p k
      let g := leastPrimGenCode p k tail
      let f0 : Fin q → (Fin (r * n) → Multiplicative (ZMod D)) :=
        fun x idx ↦ Multiplicative.ofAdd
          ((dlogModDCode p k tail g D (polySubCode p k x.val idx.val) : ℕ) : ZMod D)
      let πN : (Fin (r * n) → Multiplicative (ZMod D)) →* (Fin n → G) :=
        MonoidHom.pi fun j : Fin n ↦
          π.comp (MonoidHom.pi fun t : Fin r ↦
            Pi.evalMonoidHom _ ⟨r * j.val + t.val, by
              have hj := j.isLt; have ht := t.isLt; nlinarith⟩)
      have hπN_surj : Function.Surjective πN := fun y ↦ by
        choose u hu using fun j : Fin n ↦ hπ_surj (y j)
        refine ⟨fun idx : Fin (r * n) ↦ u ⟨idx.val / r, Nat.div_lt_of_lt_mul idx.isLt⟩
          ⟨idx.val % r, Nat.mod_lt _ (by omega)⟩, ?_⟩
        funext j
        change π (fun t : Fin r ↦ u ⟨(r * j.val + t.val) / r, _⟩ ⟨(r * j.val + t.val) % r, _⟩) =
          y j
        have harg : (fun t : Fin r ↦
            u ⟨(r * j.val + t.val) / r, Nat.div_lt_of_lt_mul (by
              have := j.isLt; have := t.isLt; nlinarith)⟩
              ⟨(r * j.val + t.val) % r, Nat.mod_lt _ (by omega)⟩) = u j := by
          funext t
          have hdiv : (r * j.val + t.val) / r = j.val := by
            rw [Nat.mul_add_div (by omega : 0 < r), Nat.div_eq_of_lt t.isLt, Nat.add_zero]
          have hmod : (r * j.val + t.val) % r = t.val := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
          congr 1 <;> exact Fin.ext (by assumption)
        rw [harg, hu j]
      have hS0 : IsEpsBiasedSpace ((1 : ℝ) / m) (SymmetricMultiset.symmetrize f0) :=
        amn_isEpsBiasedSpace hD_ge2 (r * n) m (Nat.mul_pos hr_pos hn) hm
      let S := (SymmetricMultiset.symmetrize f0).map πN
      have hS_bias : IsEpsBiasedSpace ((1 : ℝ) / m) S :=
        hS0.map_of_surjective hπN_surj
      have hlen : (alg (n, m)).length = 2 * q := by simp [alg, rows, q, pq]
      have hfirst (x : Fin q) :
          vecOfList G n ((alg (n, m))[x.val]'(by omega)) = πN (f0 x) := by
        funext j
        rw [vecOfList_apply]
        simp only [alg, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
          entry, amnCoord_eq, x.isLt, ↓reduceIte, pq, q]
        change π _ = π _
        congr 1; funext t; dsimp only [f0]
        exact congrArg Multiplicative.ofAdd (ZMod.natCast_mod _ D)
      have hsecond (x : Fin q) :
          vecOfList G n ((alg (n, m))[q + x.val]'(by omega)) = (πN (f0 x))⁻¹ := by
        funext j
        rw [vecOfList_apply, Pi.inv_apply, ← Pi.inv_apply (πN (f0 x)), ← map_inv]
        have hnot : ¬(q + x.val < q) := by omega
        simp only [alg, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
          entry, amnCoord_eq, hnot, ↓reduceIte, Nat.add_sub_cancel_left, pq, q]
        change π _ = π _
        congr 1; funext t; dsimp only [f0]
        change Multiplicative.ofAdd (((D - dlogModDCode p k tail g D
          (polySubCode p k x.val (r * j.val + t.val)) % D) % D : ℕ) : ZMod D) =
          Multiplicative.ofAdd (-((dlogModDCode p k tail g D
            (polySubCode p k x.val (r * j.val + t.val)) : ℕ) : ZMod D))
        congr 1
        have hlt : dlogModDCode p k tail g D (polySubCode p k x.val (r * j.val + t.val)) % D < D :=
          Nat.mod_lt _ (by omega)
        rw [ZMod.natCast_mod, Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
      obtain ⟨hcard, e0, he0⟩ := equiv_symmetrize_of_half n q (fun x ↦ πN (f0 x)) (alg (n, m))
        hlen hfirst hsecond
      let eMap : S.Index ≃ Fin (alg (n, m)).length :=
        (SymmetricMultiset.mapIndexEquiv πN _).trans
          ((SymmetricMultiset.symmetrizeIndexEquiv f0).trans
            ((SymmetricMultiset.symmetrizeIndexEquiv (fun x ↦ πN (f0 x))).symm.trans e0))
      have hS_card : S.card = (alg (n, m)).length := by
        rw [SymmetricMultiset.card_map, SymmetricMultiset.card_symmetrize, Fintype.card_fin, hlen]
      refine ⟨S, hS_card, ⟨eMap, fun i ↦ ?_⟩, ?_, hS_bias⟩
      · rw [SymmetricMultiset.map_val_apply, SymmetricMultiset.symmetrize_val_apply]
        set s := SymmetricMultiset.symmetrizeIndexEquiv f0 (SymmetricMultiset.mapIndexEquiv πN _ i)
        have hval := he0 ((SymmetricMultiset.symmetrizeIndexEquiv (fun x ↦ πN (f0 x))).symm s)
        rw [SymmetricMultiset.symmetrize_val_apply, Equiv.apply_symm_apply] at hval
        change πN (Sum.elim f0 (fun j ↦ (f0 j)⁻¹) s) =
          vecOfList G n ((alg (n, m))[(e0 ((SymmetricMultiset.symmetrizeIndexEquiv
            (fun x ↦ πN (f0 x))).symm s)).val])
        rw [← hval]
        cases s with
        | inl x => rfl
        | inr x => exact map_inv πN (f0 x)
      · rw [hS_card, hlen]
        have hq_le := (amnParams_spec hD_ge2 (r * n) m).2.2.2.2.1
        have ht_le := amnTarget_le_const_mul_sq D (r * n) m (Nat.mul_pos hr_pos hn) hm
        calc 2 * q ≤ 2 * (p ^ Nat.totient D * amnTarget D (r * n) m) := Nat.mul_le_mul_left 2 hq_le
          _ ≤ 2 * (p ^ Nat.totient D *
                ((16 * (D + 1) ^ 3 * (D + 2) + 3) ^ 2 * (r * n * m) ^ 2)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ ht_le)
          _ = C * (n * m) ^ 2 := by dsimp only [C, p]; ring

/-- **Lemma `corollary_exp_groups` (`Arvind.tex:797-803`)**:
For any fixed finite Abelian group `G`, there is a deterministic logspace (and hence
logspace-uniform `FNC^2`) algorithm that, on unary inputs `(n, m)` (`α = 1 / m`), produces a
symmetric multiset `S ⊆ G ^ n` of size `O_G((n / α) ^ 2)` such that the Cayley graph
`C(G ^ n, S)` is a `(|G| ^ n, |S|, α)`-graph. -/
theorem corollary_exp_groups (G : Type) [CommGroup G] [Fintype G] :
    ∃ (alg : ℕ × ℕ → List (List G)) (C : ℕ),
      ComputableInLogSpace alg (encPair encUnary encUnary)
        (encList (encList (encGroup G))) ∧
      LogSpaceUniformFNC 2 alg (encPair encUnary encUnary)
        (encList (encList (encGroup G))) ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        (∀ v ∈ alg (n, m), v.length = n) ∧
        ∃ S : SymmetricMultiset (Fin n → G),
          S.card = (alg (n, m)).length ∧
          (∃ e : S.Index ≃ Fin (alg (n, m)).length,
            ∀ i : S.Index, S.val i = vecOfList G n ((alg (n, m))[(e i).val])) ∧
          S.card ≤ C * (n * m) ^ 2 ∧
          IsExpanderGraph S.cayleyGraph (Fintype.card G ^ n) S.card ((1 : ℝ) / m) := by
  obtain ⟨alg, C, hlog, hfnc, hspec⟩ := corollary_gp_spaces G
  refine ⟨alg, C, hlog, hfnc, fun n m hn hm ↦ ?_⟩
  obtain ⟨hlen, S, hcard, he, hbd, hbias⟩ := hspec n m hn hm
  refine ⟨hlen, S, hcard, he, hbd, ?_⟩
  exact (lemma_e_bias_exp_pow n S (by positivity : (0 : ℝ) ≤ (1 : ℝ) / m)).mpr hbias

end MainTheorems

end Papers.arxiv_0909_5313
