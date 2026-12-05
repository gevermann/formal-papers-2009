module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "Is Ramsey's theorem
   omega-automatic?", arXiv:0912.2625, https://arxiv.org/abs/0912.2625. Original paper copyright
   (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0912_2625.Defs
import Cslib.Computability.Automata.NA.Pair
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Cslib.Foundations.Data.OmegaSequence.Temporal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth

/-!
# Finite ω-Semigroups, Algebraic Characterization of ω-Regularity, and Automatic Closure

This module proves the algebraic characterization of regular `ω`-languages via finite
`ω`-semigroups (Section 1.2 of Dietrich Kuske, *"Is Ramsey's theorem ω-automatic?"*,
`arXiv:0912.2625`), together with closure properties of `ω`-regular languages and `ω`-automatic
relations used throughout the paper.

## Main results

- `exists_idempotent_pow`: every finite semigroup admits a universal idempotent exponent `P ≥ 1`
  such that `s^(2P) = s^P` for all `s`.
- `isRegular_iff_omegaSemigroup` (Proposition, Section 1.2): an `ω`-language `L ⊆ Γ^ω` is
  regular if and only if there exist a finite `ω`-semigroup `S`, a subset `T ⊆ S_ω`, and an
  `ω`-semigroup homomorphism `η : Γ^∞ → S` such that `L = η⁻¹(T)`.
- `isRegular_map`, `isRegular_preimage`: closure of `ω`-regular languages under letter maps
  and preimages.
- `isRegular_exists_ultimately_periodic`: every nonempty `ω`-regular language contains an
  ultimately periodic word.
- `eq_isOmegaAutomatic`, `ultimatelyEqual_isOmegaAutomatic`, `omegaLexLT_isOmegaAutomatic`:
  `ω`-automaticity of equality, ultimate equality `∼_e`, and lexicographic order `<_lex`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Cslib.ωSequence Cslib.ωLanguage Filter Set

/-! ### Semigroup powers and universal idempotent exponent -/

/-- `(n + 1)`-fold power `s^(n + 1)` in a semigroup with multiplication `mul`. -/
def spow1 {S : Type*} (mul : S → S → S) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => mul s (spow1 mul s n)

@[simp]
theorem spow1_zero {S : Type*} (mul : S → S → S) (s : S) : spow1 mul s 0 = s := by
  rfl

@[simp]
theorem spow1_succ {S : Type*} (mul : S → S → S) (s : S) (n : ℕ) :
    spow1 mul s (n + 1) = mul s (spow1 mul s n) := by
  rfl

theorem spow1_add {S : Type*} {mul : S → S → S}
    (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (s : S) (m n : ℕ) :
    mul (spow1 mul s m) (spow1 mul s n) = spow1 mul s (m + n + 1) := by
  induction m with
  | zero =>
    simp [spow1]
  | succ m ih =>
    rw [spow1_succ, hmul, ih]
    rw [show m + 1 + n + 1 = (m + n + 1) + 1 by omega]
    rfl

theorem spow1_mul_self_of_idempotent {S : Type*} {mul : S → S → S}
    {e : S} (he : mul e e = e) (n : ℕ) :
    spow1 mul e n = e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spow1_succ, ih, he]

theorem spow1_mul {S : Type*} {mul : S → S → S}
    (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (s : S) (m n : ℕ) :
    spow1 mul (spow1 mul s m) n = spow1 mul s ((n + 1) * (m + 1) - 1) := by
  induction n with
  | zero => simp [spow1]
  | succ n ih =>
    rw [spow1_succ, ih, spow1_add hmul]
    congr 1
    have hpos : 1 ≤ (n + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)
    have h1 : m + ((n + 1) * (m + 1) - 1) + 1 = (m + 1) + (n + 1) * (m + 1) - 1 := by omega
    rw [h1]
    congr 1
    ring

theorem semigroupProdRange_const {S : Type*} (mul : S → S → S) (s : S) (a n : ℕ) :
    semigroupProdRange mul (fun _ => s) a n = spow1 mul s n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => simp [ih]

/-- Every element of a finite semigroup has a positive idempotent power. -/
theorem exists_idempotent_pow_single {S : Type*} [Finite S] {mul : S → S → S}
    (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c)) (s : S) :
    ∃ k : ℕ, 0 < k ∧ mul (spow1 mul s (k - 1)) (spow1 mul s (k - 1)) = spow1 mul s (k - 1) := by
  have hnotinj : ¬ Function.Injective (spow1 mul s) := fun hinj => by
    have : Finite ℕ := Finite.of_injective (spow1 mul s) hinj
    exact _root_.not_finite ℕ
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hne.symm (lt_of_le_of_ne (Nat.le_of_not_gt hlt) hne.symm)
  set d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hper : ∀ m, i ≤ m → spow1 mul s (m + d) = spow1 mul s m := by
    intro m hm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction t with
    | zero =>
      simp only [Nat.add_zero]
      have : i + d = j := Nat.add_sub_of_le hlt.le
      rw [this]
      exact hij.symm
    | succ t ih =>
      have heq1 : i + (t + 1) + d = (i + t + d) + 1 := by omega
      have heq2 : i + (t + 1) = (i + t) + 1 := by omega
      rw [heq1, heq2, spow1_succ, spow1_succ, ih]
  have hper_mul : ∀ m r, i ≤ m → spow1 mul s (m + r * d) = spow1 mul s m := by
    intro m r hm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, hper (m + r * d) (by omega), ih]
  let k := (i + 1) * d
  have hk_pos : 0 < k := Nat.mul_pos (Nat.succ_pos i) hd
  have hk_ge : i ≤ k - 1 := by
    have : i + 1 ≤ k := by
      calc i + 1 = (i + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (i + 1) * d := Nat.mul_le_mul_left _ hd
    omega
  refine ⟨k, hk_pos, ?_⟩
  rw [spow1_add hmul]
  have heq : (k - 1) + (k - 1) + 1 = (k - 1) + (i + 1) * d := by omega
  rw [heq]
  exact hper_mul (k - 1) (i + 1) hk_ge

/-- Every finite semigroup admits a universal exponent `P > 0` such that `(s^P)^2 = s^P` for
all `s`. -/
theorem exists_idempotent_pow {S : Type*} [Finite S] {mul : S → S → S}
    (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c)) :
    ∃ P : ℕ, 0 < P ∧ ∀ s : S,
      mul (spow1 mul s (P - 1)) (spow1 mul s (P - 1)) = spow1 mul s (P - 1) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  choose k hk_pos hk_idem using exists_idempotent_pow_single (S := S) hmul
  let P : ℕ := ∏ s : S, k s
  have hP_pos : 0 < P := Finset.prod_pos fun s _ => hk_pos s
  refine ⟨P, hP_pos, fun s => ?_⟩
  have hdvd : k s ∣ P := Finset.dvd_prod_of_mem k (Finset.mem_univ s)
  obtain ⟨q, hq⟩ := hdvd
  have hq_pos : 0 < q := by
    by_contra hq0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hP_eq : spow1 mul s (P - 1) = spow1 mul s (k s - 1) := by
    have h1 : P - 1 = (q - 1 + 1) * (k s - 1 + 1) - 1 := by
      rw [Nat.sub_add_cancel hq_pos, Nat.sub_add_cancel (hk_pos s), Nat.mul_comm, hq]
    rw [h1, ← spow1_mul hmul]
    exact spow1_mul_self_of_idempotent (hk_idem s) (q - 1)
  rw [hP_eq]
  exact hk_idem s

/-! ### Products of ω-semigroups and homomorphisms -/

/-- Binary product of two `ω`-semigroups. -/
def OmegaSemigroup.prod {S₁ S₂ T₁ T₂ : Type*}
    (S : OmegaSemigroup S₁ S₂) (T : OmegaSemigroup T₁ T₂) :
    OmegaSemigroup (S₁ × T₁) (S₂ × T₂) where
  mul a b := (S.mul a.1 b.1, T.mul a.2 b.2)
  act a x := (S.act a.1 x.1, T.act a.2 x.2)
  pi f := (S.pi (f.map Prod.fst), T.pi (f.map Prod.snd))
  mul_assoc a b c := Prod.ext (S.mul_assoc _ _ _) (T.mul_assoc _ _ _)
  act_act a b x := Prod.ext (S.act_act _ _ _) (T.act_act _ _ _)
  act_pi f := by
    apply Prod.ext
    · have h := S.act_pi (f.map Prod.fst)
      simpa [ωSequence.drop_map] using h
    · have h := T.act_pi (f.map Prod.snd)
      simpa [ωSequence.drop_map] using h
  pi_group f k hk hk0 := by
    have hprod : ∀ a n,
        semigroupProdRange (fun x y : S₁ × T₁ => (S.mul x.1 y.1, T.mul x.2 y.2)) f a n =
          (semigroupProdRange S.mul (f.map Prod.fst) a n,
           semigroupProdRange T.mul (f.map Prod.snd) a n) := by
      intro a n
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        simp only [semigroupProdRange_succ, ih]
        rfl
    apply Prod.ext
    · convert S.pi_group (f.map Prod.fst) k hk hk0 using 2
      ext i
      exact congrArg Prod.fst (hprod (k i) (k (i + 1) - k i - 1))
    · convert T.pi_group (f.map Prod.snd) k hk hk0 using 2
      ext i
      exact congrArg Prod.snd (hprod (k i) (k (i + 1) - k i - 1))

/-- Pairing of two `ω`-semigroup homomorphisms with a common domain. -/
def OmegaSemigroupHom.prod {R₁ R₂ S₁ S₂ T₁ T₂ : Type*}
    {R : OmegaSemigroup R₁ R₂} {S : OmegaSemigroup S₁ S₂} {T : OmegaSemigroup T₁ T₂}
    (f : OmegaSemigroupHom R S) (g : OmegaSemigroupHom R T) :
    OmegaSemigroupHom R (S.prod T) where
  toPlus x := (f.toPlus x, g.toPlus x)
  toOmega x := (f.toOmega x, g.toOmega x)
  map_mul x y := Prod.ext (f.map_mul x y) (g.map_mul x y)
  map_act x y := Prod.ext (f.map_act x y) (g.map_act x y)
  map_pi u := by
    apply Prod.ext
    · change f.toOmega (R.pi u) = S.pi ((u.map fun x => (f.toPlus x, g.toPlus x)).map Prod.fst)
      rw [ωSequence.map_map]
      exact f.map_pi u
    · change g.toOmega (R.pi u) = T.pi ((u.map fun x => (f.toPlus x, g.toPlus x)).map Prod.snd)
      rw [ωSequence.map_map]
      exact g.map_pi u

/-- Indexed product of a family of `ω`-semigroups. -/
def OmegaSemigroup.piType {ι : Type*} {P O : ι → Type*}
    (S : ∀ i, OmegaSemigroup (P i) (O i)) :
    OmegaSemigroup (∀ i, P i) (∀ i, O i) where
  mul a b i := (S i).mul (a i) (b i)
  act a x i := (S i).act (a i) (x i)
  pi f i := (S i).pi (f.map fun g => g i)
  mul_assoc a b c := funext fun i => (S i).mul_assoc _ _ _
  act_act a b x := funext fun i => (S i).act_act _ _ _
  act_pi f := funext fun i => by
    simpa [ωSequence.drop_map] using (S i).act_pi (f.map fun g => g i)
  pi_group f k hk hk0 := funext fun i => by
    have hprod : ∀ a n,
        semigroupProdRange (fun (x y : ∀ j, P j) j => (S j).mul (x j) (y j)) f a n i =
          semigroupProdRange (S i).mul (f.map fun g => g i) a n := by
      intro a n
      induction n generalizing a with
      | zero => simp
      | succ n ih =>
        simp only [semigroupProdRange_succ, ih]
        rfl
    convert (S i).pi_group (f.map fun g => g i) k hk hk0 using 2
    ext m
    exact hprod (k m) (k (m + 1) - k m - 1)

/-- Tupling of an indexed family of `ω`-semigroup homomorphisms with a common domain. -/
def OmegaSemigroupHom.piType {ι : Type*} {R₁ R₂ : Type*} {P O : ι → Type*}
    {R : OmegaSemigroup R₁ R₂} {S : ∀ i, OmegaSemigroup (P i) (O i)}
    (f : ∀ i, OmegaSemigroupHom R (S i)) :
    OmegaSemigroupHom R (OmegaSemigroup.piType S) where
  toPlus x i := (f i).toPlus x
  toOmega x i := (f i).toOmega x
  map_mul x y := funext fun i => (f i).map_mul x y
  map_act x y := funext fun i => (f i).map_act x y
  map_pi u := funext fun i => by
    change (f i).toOmega (R.pi u) = (S i).pi ((u.map fun x j => (f j).toPlus x).map fun g => g i)
    rw [ωSequence.map_map]
    exact (f i).map_pi u

/-! ### Transition ω-semigroup of a Büchi automaton -/

/-- Helper: concatenating adjacent `extract` segments of an `ωSequence`. -/
private theorem extract_append_extract {α : Type*} (x : ωSequence α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    x.extract a b ++ x.extract b c = x.extract a c := by
  apply List.ext_getElem
  · simp only [List.length_append, ωSequence.length_extract]
    omega
  · intro i hi₁ hi₂
    simp only [ωSequence.length_extract] at hi₂
    rw [ωSequence.get_extract (by omega)]
    by_cases hlt : i < (x.extract a b).length
    · rw [List.getElem_append_left hlt, ωSequence.get_extract (by
        simp only [ωSequence.length_extract] at hlt; omega)]
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp only [ωSequence.length_extract] at hlt ⊢
      rw [ωSequence.get_extract (by omega)]
      congr 1
      omega

/-- Element of the transition semigroup `S_+` of a Büchi automaton with state space `State`:
a pair of binary relations `(reach, viaAcc)` with `viaAcc ⊆ reach`. -/
@[ext]
private structure BuchiTransElem (State : Type) where
  reach : State → State → Prop
  viaAcc : State → State → Prop
  viaAcc_le : ∀ s t, viaAcc s t → reach s t

private theorem buchiTransElem_finite (State : Type) [Finite State] :
    Finite (BuchiTransElem State) := by
  have hinj : Function.Injective (fun e : BuchiTransElem State => (e.reach, e.viaAcc)) := by
    intro a b h
    ext s t
    · exact iff_of_eq (congrFun (congrFun (congrArg Prod.fst h) s) t)
    · exact iff_of_eq (congrFun (congrFun (congrArg Prod.snd h) s) t)
  exact Finite.of_injective _ hinj

private def buchiTransMul {State : Type} (a b : BuchiTransElem State) : BuchiTransElem State where
  reach s t := ∃ r, a.reach s r ∧ b.reach r t
  viaAcc s t := ∃ r, (a.viaAcc s r ∧ b.reach r t) ∨ (a.reach s r ∧ b.viaAcc r t)
  viaAcc_le s t h := by
    rcases h with ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨r, a.viaAcc_le s r h1, h2⟩
    · exact ⟨r, h1, b.viaAcc_le r t h2⟩

private theorem buchiTransMul_assoc {State : Type} (a b c : BuchiTransElem State) :
    buchiTransMul (buchiTransMul a b) c = buchiTransMul a (buchiTransMul b c) := by
  ext s t
  · simp only [buchiTransMul]
    constructor
    · rintro ⟨r₂, ⟨r₁, h1, h2⟩, h3⟩; exact ⟨r₁, h1, r₂, h2, h3⟩
    · rintro ⟨r₁, h1, r₂, h2, h3⟩; exact ⟨r₂, ⟨r₁, h1, h2⟩, h3⟩
  · simp only [buchiTransMul]
    constructor
    · rintro ⟨r₂, ⟨⟨r₁, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩, h3⟩ | ⟨⟨r₁, h1, h2⟩, h3⟩⟩
      · exact ⟨r₁, Or.inl ⟨h1, r₂, h2, h3⟩⟩
      · exact ⟨r₁, Or.inr ⟨h1, r₂, Or.inl ⟨h2, h3⟩⟩⟩
      · exact ⟨r₁, Or.inr ⟨h1, r₂, Or.inr ⟨h2, h3⟩⟩⟩
    · rintro ⟨r₁, ⟨h1, r₂, h2, h3⟩ | ⟨h1, r₂, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩⟩
      · exact ⟨r₂, Or.inl ⟨⟨r₁, Or.inl ⟨h1, h2⟩⟩, h3⟩⟩
      · exact ⟨r₂, Or.inl ⟨⟨r₁, Or.inr ⟨h1, h2⟩⟩, h3⟩⟩
      · exact ⟨r₂, Or.inr ⟨⟨r₁, h1, h2⟩, h3⟩⟩

private theorem semigroupProdRange_buchiTrans_reach {State : Type}
    (f : ℕ → BuchiTransElem State) (a n : ℕ) (s t : State) :
    (semigroupProdRange buchiTransMul f a n).reach s t ↔
      ∃ q : ℕ → State, q 0 = s ∧ q (n + 1) = t ∧
        ∀ j ≤ n, (f (a + j)).reach (q j) (q (j + 1)) := by
  induction n generalizing a s with
  | zero =>
    simp only [semigroupProdRange_zero, Nat.zero_add, Nat.le_zero]
    constructor
    · intro h
      refine ⟨fun j => if j = 0 then s else t, by simp, by simp, fun j hj => ?_⟩
      simpa [hj] using h
    · rintro ⟨q, h0, h1, hq⟩
      have := hq 0 rfl
      simpa [h0, h1] using this
  | succ n ih =>
    simp only [semigroupProdRange_succ, buchiTransMul]
    constructor
    · rintro ⟨r, hr, hrest⟩
      obtain ⟨q, hq0, hq1, hq⟩ := (ih (a + 1) r).mp hrest
      refine ⟨fun j => match j with | 0 => s | j + 1 => q j, rfl, hq1, fun j hj => ?_⟩
      cases j with
      | zero => simpa [hq0] using hr
      | succ j =>
        have := hq j (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · rintro ⟨q, h0, h1, hq⟩
      refine ⟨q 1, ?_, (ih (a + 1) (q 1)).mpr ⟨fun j => q (j + 1), rfl, h1, fun j hj => ?_⟩⟩
      · have := hq 0 (Nat.zero_le _)
        simpa [h0] using this
      · have := hq (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private theorem semigroupProdRange_buchiTrans_viaAcc {State : Type}
    (f : ℕ → BuchiTransElem State) (a n : ℕ) (s t : State) :
    (semigroupProdRange buchiTransMul f a n).viaAcc s t ↔
      ∃ q : ℕ → State, q 0 = s ∧ q (n + 1) = t ∧
        (∀ j ≤ n, (f (a + j)).reach (q j) (q (j + 1))) ∧
        (∃ j ≤ n, (f (a + j)).viaAcc (q j) (q (j + 1))) := by
  induction n generalizing a s with
  | zero =>
    simp only [semigroupProdRange_zero, Nat.zero_add, Nat.le_zero]
    constructor
    · intro h
      refine ⟨fun j => if j = 0 then s else t, by simp, by simp, fun j hj => ?_, 0, rfl, ?_⟩
      · simpa [hj] using (f a).viaAcc_le s t h
      · simpa using h
    · rintro ⟨q, h0, h1, _, j, hj, hv⟩
      subst hj
      simpa [h0, h1] using hv
  | succ n ih =>
    simp only [semigroupProdRange_succ, buchiTransMul]
    constructor
    · rintro ⟨r, ⟨hva, hrest⟩ | ⟨hre, hrest⟩⟩
      · obtain ⟨q, hq0, hq1, hq⟩ := (semigroupProdRange_buchiTrans_reach f (a + 1) n r t).mp hrest
        refine ⟨fun j => match j with | 0 => s | j + 1 => q j, rfl, hq1, fun j hj => ?_,
          0, Nat.zero_le _, ?_⟩
        · cases j with
          | zero => simpa [hq0] using (f a).viaAcc_le s r hva
          | succ j =>
            have := hq j (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · simpa [hq0] using hva
      · obtain ⟨q, hq0, hq1, hq, j₀, hj₀, hv₀⟩ := (ih (a + 1) r).mp hrest
        refine ⟨fun j => match j with | 0 => s | j + 1 => q j, rfl, hq1, fun j hj => ?_,
          j₀ + 1, by omega, ?_⟩
        · cases j with
          | zero => simpa [hq0] using hre
          | succ j =>
            have := hq j (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · simpa [Nat.add_assoc, Nat.add_comm 1 j₀] using hv₀
    · rintro ⟨q, h0, h1, hq, j₀, hj₀, hv₀⟩
      cases j₀ with
      | zero =>
        refine ⟨q 1, Or.inl ⟨?_, ?_⟩⟩
        · simpa [h0] using hv₀
        · exact (semigroupProdRange_buchiTrans_reach f (a + 1) n (q 1) t).mpr
            ⟨fun j => q (j + 1), rfl, h1, fun j hj => by
              have := hq (j + 1) (by omega)
              simpa [Nat.add_assoc, Nat.add_comm 1 j] using this⟩
      | succ j₀ =>
        refine ⟨q 1, Or.inr ⟨?_, (ih (a + 1) (q 1)).mpr ⟨fun j => q (j + 1), rfl, h1,
          fun j hj => ?_, j₀, by omega, ?_⟩⟩⟩
        · have := hq 0 (Nat.zero_le _)
          simpa [h0] using this
        · have := hq (j + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        · simpa [Nat.add_assoc, Nat.add_comm 1 j₀] using hv₀

/-- The finite transition `ω`-semigroup on state space `State`. -/
private def buchiOmegaSemigroup (State : Type) :
    OmegaSemigroup (BuchiTransElem State) (Set State) where
  mul := buchiTransMul
  act a X := { s | ∃ t ∈ X, a.reach s t }
  pi f := { s | ∃ q : ℕ → State, q 0 = s ∧
    (∀ i, (f i).reach (q i) (q (i + 1))) ∧
    (∃ᶠ i in atTop, (f i).viaAcc (q i) (q (i + 1))) }
  mul_assoc := buchiTransMul_assoc
  act_act a b X := by
    ext s
    simp only [mem_ofPred_eq, buchiTransMul]
    constructor
    · rintro ⟨r, ⟨t, ht, h2⟩, h1⟩; exact ⟨t, ht, r, h1, h2⟩
    · rintro ⟨t, ht, r, h1, h2⟩; exact ⟨r, ⟨t, ht, h2⟩, h1⟩
  act_pi f := by
    ext s
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨t, ⟨q, hq0, hqr, hqv⟩, hst⟩
      refine ⟨fun i => match i with | 0 => s | i + 1 => q i, rfl, fun i => ?_, ?_⟩
      · cases i with
        | zero => simpa [hq0] using hst
        | succ i => simpa [ωSequence.get_drop, Nat.add_comm 1 i] using hqr i
      · rw [Filter.frequently_atTop] at hqv ⊢
        intro N
        obtain ⟨i, hi, hvi⟩ := hqv N
        exact ⟨i + 1, by omega, by simpa [ωSequence.get_drop, Nat.add_comm 1 i] using hvi⟩
    · rintro ⟨q, hq0, hqr, hqv⟩
      refine ⟨q 1, ⟨fun i => q (i + 1), rfl, fun i => ?_, ?_⟩, ?_⟩
      · simpa [ωSequence.get_drop, Nat.add_comm 1 i] using hqr (i + 1)
      · rw [Filter.frequently_atTop] at hqv ⊢
        intro N
        obtain ⟨i, hi, hvi⟩ := hqv (N + 1)
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        exact ⟨j, by omega, by simpa [ωSequence.get_drop, Nat.add_comm 1 j] using hvi⟩
      · simpa [hq0] using hqr 0
  pi_group f k hk hk0 := by
    classical
    ext s
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq0, hqr, hqv⟩
      have hblk : ∀ i, ∃ p : ℕ → State, p 0 = q i ∧ p (k (i + 1) - k i) = q (i + 1) ∧
          (∀ j < k (i + 1) - k i, (f (k i + j)).reach (p j) (p (j + 1))) ∧
          ((semigroupProdRange buchiTransMul f (k i)
              (k (i + 1) - k i - 1)).viaAcc (q i) (q (i + 1)) →
            ∃ j < k (i + 1) - k i, (f (k i + j)).viaAcc (p j) (p (j + 1))) := by
        intro i
        have hlt : k i < k (i + 1) := hk (Nat.lt_succ_self i)
        by_cases hva : (semigroupProdRange buchiTransMul f (k i) (k (i + 1) - k i - 1)).viaAcc
            (q i) (q (i + 1))
        · obtain ⟨p, hp0, hp1, hpr, j₀, hj₀, hpv⟩ :=
            (semigroupProdRange_buchiTrans_viaAcc f (k i) (k (i + 1) - k i - 1) _ _).mp hva
          rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)] at hp1
          exact ⟨p, hp0, hp1, fun j hj => hpr j (by omega), fun _ => ⟨j₀, by omega, hpv⟩⟩
        · obtain ⟨p, hp0, hp1, hpr⟩ :=
            (semigroupProdRange_buchiTrans_reach f (k i) (k (i + 1) - k i - 1) _ _).mp (hqr i)
          rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)] at hp1
          exact ⟨p, hp0, hp1, fun j hj => hpr j (by omega), fun h => absurd h hva⟩
      choose p hp0 hp1 hpr hpv using hblk
      have hidx : ∀ n : ℕ, ∃ i, k i ≤ n ∧ n < k (i + 1) := by
        intro n
        have hex : ∃ i, n < k (i + 1) :=
          ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hk.id_le (n + 1))⟩
        let i := Nat.find hex
        refine ⟨i, ?_, Nat.find_spec hex⟩
        by_cases hi0 : i = 0
        · simp [hi0, hk0]
        · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi0) Nat.one_pos)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at hprev
          exact Nat.le_of_not_lt hprev
      have hidx_uniq : ∀ {n i₁ i₂}, k i₁ ≤ n → n < k (i₁ + 1) → k i₂ ≤ n → n < k (i₂ + 1) →
          i₁ = i₂ := by
        intro n i₁ i₂ h1l h1u h2l h2u
        rcases lt_trichotomy i₁ i₂ with h | h | h
        · have : k (i₁ + 1) ≤ k i₂ := hk.monotone h
          omega
        · exact h
        · have : k (i₂ + 1) ≤ k i₁ := hk.monotone h
          omega
      let Q : ℕ → State := fun n =>
        let i := (hidx n).choose
        p i (n - k i)
      have hQ_at : ∀ i j, j < k (i + 1) - k i → Q (k i + j) = p i j := by
        intro i j hj
        have hspec := (hidx (k i + j)).choose_spec
        have heq : (hidx (k i + j)).choose = i :=
          hidx_uniq hspec.1 hspec.2 (Nat.le_add_right _ _) (by omega)
        dsimp only [Q]
        rw [heq, Nat.add_sub_cancel_left]
      have hQ_at_k : ∀ i, Q (k i) = q i := by
        intro i
        have hlt : k i < k (i + 1) := hk (Nat.lt_succ_self i)
        have := hQ_at i 0 (by omega)
        simpa [hp0] using this
      refine ⟨Q, ?_, ?_, ?_⟩
      · rw [← hk0, hQ_at_k 0, hq0]
      · intro n
        set i := (hidx n).choose
        have hil : k i ≤ n := (hidx n).choose_spec.1
        have hiu : n < k (i + 1) := (hidx n).choose_spec.2
        set j := n - k i
        have hj : j < k (i + 1) - k i := by omega
        have hn : n = k i + j := by omega
        rw [hn, hQ_at i j hj]
        by_cases hj' : j + 1 < k (i + 1) - k i
        · have hn1 : k i + j + 1 = k i + (j + 1) := by omega
          rw [hn1, hQ_at i (j + 1) hj']
          exact hpr i j hj
        · have hlast : j + 1 = k (i + 1) - k i := by omega
          have hn1 : k i + j + 1 = k (i + 1) := by omega
          rw [hn1, hQ_at_k (i + 1), ← hp1 i, ← hlast]
          exact hpr i j hj
      · rw [Filter.frequently_atTop] at hqv ⊢
        intro N
        obtain ⟨i, hi, hvi⟩ := hqv N
        obtain ⟨j, hj, hpvj⟩ := hpv i hvi
        refine ⟨k i + j, ?_, ?_⟩
        · have hki : i ≤ k i := hk.id_le i
          omega
        · rw [hQ_at i j hj]
          by_cases hj' : j + 1 < k (i + 1) - k i
          · have hn1 : k i + j + 1 = k i + (j + 1) := by omega
            rw [hn1, hQ_at i (j + 1) hj']
            exact hpvj
          · have hlast : j + 1 = k (i + 1) - k i := by omega
            have hn1 : k i + j + 1 = k (i + 1) := by omega
            rw [hn1, hQ_at_k (i + 1), ← hp1 i, ← hlast]
            exact hpvj
    · rintro ⟨Q, hQ0, hQr, hQv⟩
      refine ⟨fun i => Q (k i), ?_, fun i => ?_, ?_⟩
      · dsimp only
        rw [hk0, hQ0]
      · have hlt : k i < k (i + 1) := hk (Nat.lt_succ_self i)
        change (semigroupProdRange buchiTransMul f (k i) (k (i + 1) - k i - 1)).reach
          (Q (k i)) (Q (k (i + 1)))
        rw [semigroupProdRange_buchiTrans_reach]
        refine ⟨fun j => Q (k i + j), by simp, ?_, fun j hj => ?_⟩
        · have hsub : k i + (k (i + 1) - k i - 1 + 1) = k (i + 1) := by omega
          simp [hsub]
        · simpa [Nat.add_assoc] using hQr (k i + j)
      · rw [Filter.frequently_atTop] at hQv ⊢
        intro N
        obtain ⟨n, hn, hvn⟩ := hQv (k N)
        have hex : ∃ i, n < k (i + 1) :=
          ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hk.id_le (n + 1))⟩
        let i := Nat.find hex
        have hiu : n < k (i + 1) := Nat.find_spec hex
        have hil : k i ≤ n := by
          by_cases hi0 : i = 0
          · simp [hi0, hk0]
          · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi0) Nat.one_pos)
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at hprev
            exact Nat.le_of_not_lt hprev
        have hiN : N ≤ i := by
          by_contra hlt'
          push Not at hlt'
          have : k (i + 1) ≤ k N := hk.monotone hlt'
          omega
        have hlt : k i < k (i + 1) := hk (Nat.lt_succ_self i)
        refine ⟨i, hiN, ?_⟩
        change (semigroupProdRange buchiTransMul f (k i) (k (i + 1) - k i - 1)).viaAcc
          (Q (k i)) (Q (k (i + 1)))
        rw [semigroupProdRange_buchiTrans_viaAcc]
        refine ⟨fun j => Q (k i + j), by simp, ?_, fun j hj => ?_, n - k i, by omega, ?_⟩
        · have hsub : k i + (k (i + 1) - k i - 1 + 1) = k (i + 1) := by omega
          simp [hsub]
        · simpa [Nat.add_assoc] using hQr (k i + j)
        · have heq : k i + (n - k i) = n := by omega
          have heq2 : k i + (n - k i + 1) = n + 1 := by omega
          simpa [heq, heq2] using hvn

/-- `NonemptyWord.flatten` equals `Cslib.ωSequence.flatten` of `.val` when `[Inhabited Γ]`. -/
private theorem nonemptyWord_flatten_eq_cslib {Γ : Type*} [Inhabited Γ]
    (ws : ωSequence (NonemptyWord Γ)) :
    NonemptyWord.flatten ws = (ws.map NonemptyWord.val).flatten := by
  have hpos : ∀ k, 0 < (ws.map NonemptyWord.val k).length := fun k => (ws k).val_length_pos
  have hcum : ∀ m, NonemptyWord.cumLen ws m = (ws.map NonemptyWord.val).cumLen m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => simp [NonemptyWord.cumLen_succ, ωSequence.cumLen_succ, ih]
  ext n
  have hex : ∃ m, n < NonemptyWord.cumLen ws (m + 1) :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (NonemptyWord.id_le_cumLen ws (n + 1))⟩
  let m := Nat.find hex
  have hm_u : n < NonemptyWord.cumLen ws (m + 1) := Nat.find_spec hex
  have hm_l : NonemptyWord.cumLen ws m ≤ n := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] at hprev
      exact Nat.le_of_not_lt hprev
  set k := n - NonemptyWord.cumLen ws m
  have hk : k < (ws m).val.length := by
    rw [NonemptyWord.cumLen_succ] at hm_u
    omega
  have hn : n = NonemptyWord.cumLen ws m + k := by omega
  rw [hn, NonemptyWord.flatten_get_add ws m k hk, hcum m]
  exact (ωSequence.flatten_get_add (ws.map NonemptyWord.val) hk hpos).symm

/-- Canonical homomorphism from the free `ω`-semigroup `Γ^∞` into the transition `ω`-semigroup
of a Büchi automaton `na`. -/
private def buchiOmegaSemigroupHom {State Γ : Type} (na : NA.Buchi State Γ) :
    OmegaSemigroupHom (freeOmegaSemigroup Γ) (buchiOmegaSemigroup State) where
  toPlus w :=
    { reach := fun s t => w.val ∈ na.pairLang s t
      viaAcc := fun s t => w.val ∈ na.pairViaLang na.accept s t
      viaAcc_le := fun s t h => by
        obtain ⟨r, _, u, v, hu, hv, huv⟩ := LTS.mem_pairViaLang.mp h
        rw [← huv]
        exact LTS.mem_pairLang.mpr (LTS.MTr.comp _ hu hv) }
  toOmega x :=
    { s | ∃ ss : ωSequence State, ss 0 = s ∧ na.OmegaExecution ss x ∧
        ∃ᶠ k in atTop, ss k ∈ na.accept }
  map_mul u v := by
    ext s t
    · simp only [freeOmegaSemigroup_mul, NonemptyWord.append_val, buchiOmegaSemigroup,
        buchiTransMul]
      exact ⟨LTS.pairLang_split, fun ⟨r, h1, h2⟩ => LTS.pairLang_append h1 h2⟩
    · simp only [freeOmegaSemigroup_mul, NonemptyWord.append_val, buchiOmegaSemigroup,
        buchiTransMul]
      exact ⟨LTS.pairViaLang_split, fun ⟨r, h⟩ => h.elim
        (fun ⟨h1, h2⟩ => LTS.pairViaLang_append_pairLang h1 h2)
        (fun ⟨h1, h2⟩ => LTS.pairLang_append_pairViaLang h1 h2)⟩
  map_act u x := by
    ext s
    simp only [freeOmegaSemigroup_act, buchiOmegaSemigroup, mem_ofPred_eq]
    constructor
    · rintro ⟨ss, hss0, hexec, hacc⟩
      refine ⟨ss u.val.length, ⟨ss.drop u.val.length, by simp [ωSequence.get_drop],
        fun i => by
          have := hexec (u.val.length + i)
          simpa [ωSequence.get_drop, ωSequence.get_append_right, Nat.add_assoc,
            Nat.add_comm i u.val.length] using this, ?_⟩, ?_⟩
      · rw [Filter.frequently_atTop] at hacc ⊢
        intro N
        obtain ⟨k, hk, hka⟩ := hacc (u.val.length + N)
        refine ⟨k - u.val.length, by omega, ?_⟩
        simpa [ωSequence.get_drop, Nat.add_sub_cancel' (show u.val.length ≤ k by omega)] using hka
      · have hmtr := hexec.extract_mTr (Nat.zero_le u.val.length)
        rw [hss0] at hmtr
        have hextr : (u.val ++ω x).extract 0 u.val.length = u.val := by
          apply List.ext_getElem
          · simp [ωSequence.length_extract]
          · intro k hk₁ hk₂
            rw [ωSequence.get_extract (by omega), Nat.zero_add,
              ωSequence.get_append_left _ _ _ hk₂]
        rwa [hextr] at hmtr
    · rintro ⟨t, ⟨ss, hss0, hexec, hacc⟩, hmtr⟩
      obtain ⟨ss', hexec', hss'0, _, hdrop⟩ :=
        LTS.OmegaExecution.append (LTS.mem_pairLang.mp hmtr) hexec hss0
      refine ⟨ss', hss'0, hexec', ?_⟩
      rw [Filter.frequently_atTop] at hacc ⊢
      intro N
      obtain ⟨k, hk, hka⟩ := hacc N
      refine ⟨u.val.length + k, by omega, ?_⟩
      have heq : ss' (u.val.length + k) = ss k := by
        rw [← hdrop, ωSequence.get_drop]
      rwa [heq]
  map_pi ws := by
    classical
    have : Inhabited Γ := ⟨(ws 0).val.head (ws 0).ne_nil⟩
    ext s
    have : Inhabited State := ⟨s⟩
    simp only [freeOmegaSemigroup_pi, buchiOmegaSemigroup, mem_ofPred_eq]
    constructor
    · rintro ⟨ss, hss0, hexec, hacc⟩
      refine ⟨fun i => ss (NonemptyWord.cumLen ws i), by simp [hss0], fun i => ?_, ?_⟩
      · have hle : NonemptyWord.cumLen ws i ≤ NonemptyWord.cumLen ws (i + 1) :=
          ((NonemptyWord.cumLen_strictMono ws) (Nat.lt_succ_self i)).le
        have hmtr := hexec.extract_mTr hle
        rw [NonemptyWord.flatten_extract ws i] at hmtr
        exact hmtr
      · rw [Filter.frequently_atTop] at hacc ⊢
        intro N
        obtain ⟨k, hk, hka⟩ := hacc (NonemptyWord.cumLen ws N)
        have hex : ∃ i, k < NonemptyWord.cumLen ws (i + 1) :=
          ⟨k, Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (NonemptyWord.id_le_cumLen ws (k + 1))⟩
        let i := Nat.find hex
        have hiu : k < NonemptyWord.cumLen ws (i + 1) := Nat.find_spec hex
        have hil : NonemptyWord.cumLen ws i ≤ k := by
          by_cases hi0 : i = 0
          · simp [hi0]
          · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi0) Nat.one_pos)
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at hprev
            exact Nat.le_of_not_lt hprev
        have hiN : N ≤ i := by
          by_contra hlt'
          push Not at hlt'
          have : NonemptyWord.cumLen ws (i + 1) ≤ NonemptyWord.cumLen ws N :=
            (NonemptyWord.cumLen_strictMono ws).monotone hlt'
          omega
        refine ⟨i, hiN, ?_⟩
        rw [ωSequence.get_map]
        apply LTS.mem_pairViaLang.mpr
        refine ⟨ss k, hka, (NonemptyWord.flatten ws).extract (NonemptyWord.cumLen ws i) k,
          (NonemptyWord.flatten ws).extract k (NonemptyWord.cumLen ws (i + 1)),
          hexec.extract_mTr hil, hexec.extract_mTr hiu.le, ?_⟩
        rw [extract_append_extract _ hil hiu.le, NonemptyWord.flatten_extract ws i]
    · rintro ⟨q, hq0, hqr, hqv⟩
      have hseg : ∀ i, ∃ sl : List State,
          na.Execution (q i) (ws i).val (q (i + 1)) sl ∧
          ((ws i).val ∈ na.pairViaLang na.accept (q i) (q (i + 1)) →
            ∃ r ∈ na.accept, r ∈ sl) := by
        intro i
        by_cases hva : (ws i).val ∈ na.pairViaLang na.accept (q i) (q (i + 1))
        · obtain ⟨r, hr, u, v, hu, hv, huv⟩ := LTS.mem_pairViaLang.mp hva
          obtain ⟨sl₁, he₁⟩ := LTS.Execution.of_mTr hu
          obtain ⟨sl₂, he₂⟩ := LTS.Execution.of_mTr hv
          refine ⟨sl₁ ++ sl₂.tail, huv ▸ he₁.comp he₂, fun _ => ⟨r, hr, ?_⟩⟩
          exact List.mem_append_left _ (he₁.getLast ▸ List.getLast_mem he₁.ss_ne_nil)
        · obtain ⟨sl, he⟩ := LTS.Execution.of_mTr (LTS.mem_pairLang.mp (hqr i))
          exact ⟨sl, he, fun h => absurd h hva⟩
      choose sl hsl_exec hsl_acc using hseg
      let sls : ωSequence (List State) := ωSequence.mk sl
      let μls : ωSequence (List Γ) := ws.map NonemptyWord.val
      have hpos : ∀ i, 0 < (μls i).length := fun i => (ws i).val_length_pos
      have hexec_flat :=
        LTS.OmegaExecution.flatten_execution' (ts := ωSequence.mk q) (μls := μls) (sls := sls)
          hsl_exec hpos
      rw [← nonemptyWord_flatten_eq_cslib ws] at hexec_flat
      let ss : ωSequence State := (sls.map List.dropLast).flatten
      have hlen_drop : ∀ i, (sls.map List.dropLast i).length = (ws i).val.length := fun i => by
        simp [sls, List.length_dropLast, (hsl_exec i).length]
      have hpos_drop : ∀ i, 0 < (sls.map List.dropLast i).length := fun i =>
        hlen_drop i ▸ (ws i).val_length_pos
      have hcum_eq : ∀ i, (sls.map List.dropLast).cumLen i = NonemptyWord.cumLen ws i := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          rw [ωSequence.cumLen_succ, NonemptyWord.cumLen_succ, hlen_drop i, ih]
      refine ⟨ss, ?_, hexec_flat, ?_⟩
      · have h0 := ωSequence.flatten_get_add (sls.map List.dropLast) (hpos_drop 0) hpos_drop
        simp only [ωSequence.cumLen_zero, Nat.add_zero, ωSequence.get_map,
          List.getElem_dropLast] at h0
        simpa [ss, sls, (hsl_exec 0).start, hq0] using h0
      · rw [Filter.frequently_atTop] at hqv ⊢
        intro N
        obtain ⟨i, hi, hvi⟩ := hqv N
        obtain ⟨r, hr_acc, hr_mem⟩ := hsl_acc i hvi
        obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hr_mem
        have hk_le : k ≤ (ws i).val.length := by
          have := (hsl_exec i).length
          omega
        rcases lt_or_eq_of_le hk_le with hlt | rfl
        · refine ⟨NonemptyWord.cumLen ws i + k, ?_, ?_⟩
          · have := NonemptyWord.id_le_cumLen ws i
            omega
          · have hk' : k < (sls.map List.dropLast i).length := hlen_drop i ▸ hlt
            have hget := ωSequence.flatten_get_add (sls.map List.dropLast) hk' hpos_drop
            rw [hcum_eq i] at hget
            simpa [ss, sls, List.getElem_dropLast, hget] using hr_acc
        · refine ⟨NonemptyWord.cumLen ws (i + 1), ?_, ?_⟩
          · have := NonemptyWord.id_le_cumLen ws (i + 1)
            omega
          · have hget := ωSequence.flatten_get_cumLen (sls.map List.dropLast) (n := i + 1) hpos_drop
            rw [hcum_eq (i + 1)] at hget
            have hlast : (sl i)[(ws i).val.length] = q (i + 1) := (hsl_exec i).last'
            have hstart : (sl (i + 1))[0]'(hsl_exec (i + 1)).length_ss_pos = q (i + 1) :=
              (hsl_exec (i + 1)).start
            have hss_eq : ss (NonemptyWord.cumLen ws (i + 1)) = (sl i)[(ws i).val.length] := by
              change (sls.map List.dropLast).flatten (NonemptyWord.cumLen ws (i + 1)) = _
              rw [hget]
              have hdrop_get : ((sls.map List.dropLast) (i + 1))[0]'(hpos_drop (i + 1)) =
                  (sl (i + 1))[0]'(hsl_exec (i + 1)).length_ss_pos := by
                simp [sls]
              rw [hdrop_get, hstart, ← hlast]
            rwa [hss_eq]

/-- Splitting an `ω`-word at index `n` into `take n` and `drop n`. -/
theorem take_append_drop_eq {Γ : Type*} (x : ωSequence Γ) (n : ℕ) :
    x.take n ++ω x.drop n = x := by
  ext k
  by_cases hk : k < n
  · have hl : k < (x.take n).length := by simp [ωSequence.length_take, hk]
    rw [ωSequence.get_append_left _ _ _ hl]
    have htake : x.take n = x.extract 0 n := rfl
    simp only [htake, ωSequence.get_extract (show k < n - 0 by omega), Nat.zero_add]
  · have hl : (x.take n).length = n := by simp [ωSequence.length_take]
    have hk' : k = (x.take n).length + (k - n) := by omega
    conv_lhs => rw [hk']
    rw [ωSequence.get_append_right, ωSequence.get_drop]
    congr 1
    omega

/-- Any strictly monotone partition `f` decomposes `x.drop (f 0)` as the flattening of the
nonempty factors `x.extract (f m) (f (m + 1))`. -/
theorem drop_eq_flatten_extract {Γ : Type*} (x : ωSequence Γ) {f : ℕ → ℕ}
    (hf : StrictMono f) :
    x.drop (f 0) = NonemptyWord.flatten (ωSequence.mk fun m =>
      ⟨x.extract (f m) (f (m + 1)), by
        rw [← List.length_pos_iff, ωSequence.length_extract]
        have : f m < f (m + 1) := hf (Nat.lt_succ_self m)
        omega⟩) := by
  let ws : ωSequence (NonemptyWord Γ) := ωSequence.mk fun m =>
    ⟨x.extract (f m) (f (m + 1)), by
      rw [← List.length_pos_iff, ωSequence.length_extract]
      have : f m < f (m + 1) := hf (Nat.lt_succ_self m)
      omega⟩
  have hlen : ∀ m, (ws m).val.length = f (m + 1) - f m := fun m => by
    change (x.extract (f m) (f (m + 1))).length = _
    exact ωSequence.length_extract
  have hcum : ∀ m, NonemptyWord.cumLen ws m = f m - f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [NonemptyWord.cumLen_succ, ih, hlen m]
      have h1 : f 0 ≤ f m := hf.monotone (Nat.zero_le m)
      have h2 : f m < f (m + 1) := hf (Nat.lt_succ_self m)
      omega
  ext n
  have hex : ∃ m, n < NonemptyWord.cumLen ws (m + 1) :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (NonemptyWord.id_le_cumLen ws (n + 1))⟩
  let m := Nat.find hex
  have hmu : n < NonemptyWord.cumLen ws (m + 1) := Nat.find_spec hex
  have hml : NonemptyWord.cumLen ws m ≤ n := by
    by_cases hm0 : m = 0
    · simp [hm0]
    · have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] at hprev
      exact Nat.le_of_not_lt hprev
  set k := n - NonemptyWord.cumLen ws m
  have hk : k < (ws m).val.length := by
    rw [NonemptyWord.cumLen_succ] at hmu
    omega
  have hn : n = NonemptyWord.cumLen ws m + k := by omega
  rw [hn, NonemptyWord.flatten_get_add ws m k hk, ωSequence.get_drop]
  change x (f 0 + (NonemptyWord.cumLen ws m + k)) = (x.extract (f m) (f (m + 1)))[k]'(by
    rw [ωSequence.length_extract]; rw [hlen m] at hk; exact hk)
  rw [ωSequence.get_extract (by rw [hlen m] at hk; exact hk)]
  congr 1
  have : f 0 ≤ f m := hf.monotone (Nat.zero_le m)
  rw [hcum m]
  omega

/-- Helper: every infinite set of natural numbers is the range of a strictly monotone function. -/
private theorem exists_strictMono_of_infinite {ns : Set ℕ} (hinf : ns.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ Set.range f = ns :=
  ⟨Nat.nth (· ∈ ns), Nat.nth_strictMono hinf, Nat.range_nth_of_infinite hinf⟩

/-- Proposition (Section 1.2 of `arXiv:0912.2625`):
an `ω`-language `L ⊆ Γ^ω` is regular if and only if there exist a finite `ω`-semigroup `S`,
a subset `T ⊆ S_ω`, and an `ω`-semigroup homomorphism `η : Γ^∞ → S` with `L = η⁻¹(T)`. -/
theorem isRegular_iff_omegaSemigroup {Γ : Type} (L : ωLanguage Γ) :
    L.IsRegular ↔
      ∃ (SPlus SOmega : Type) (_ : Finite SPlus) (_ : Finite SOmega)
        (S : OmegaSemigroup SPlus SOmega) (T : Set SOmega)
        (η : OmegaSemigroupHom (freeOmegaSemigroup Γ) S),
        L = ωLanguage.ofSet (η.toOmega ⁻¹' T) := by
  constructor
  · rintro ⟨State, hfin, na, rfl⟩
    have : Finite (BuchiTransElem State) := buchiTransElem_finite State
    refine ⟨BuchiTransElem State, Set State, inferInstance, inferInstance,
      buchiOmegaSemigroup State, { X | ∃ s ∈ na.start, s ∈ X },
      buchiOmegaSemigroupHom na, ?_⟩
    apply ωLanguage.mem_ext
    intro x
    change (∃ ss, na.Run x ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
      ∃ s ∈ na.start, ∃ ss : ωSequence State, ss 0 = s ∧ na.OmegaExecution ss x ∧
        ∃ᶠ k in atTop, ss k ∈ na.accept
    constructor
    · rintro ⟨ss, ⟨hstart, hexec⟩, hacc⟩
      exact ⟨ss 0, hstart, ss, rfl, hexec, hacc⟩
    · rintro ⟨s, hs, ss, hss0, hexec, hacc⟩
      exact ⟨ss, ⟨hss0 ▸ hs, hexec⟩, hacc⟩
  · rintro ⟨SPlus, SOmega, hfinP, hfinO, S, T, η, rfl⟩
    by_cases hΓ : IsEmpty Γ
    · rw [ωLanguage.eq_bot_ofIsEmpty (ωLanguage.ofSet (η.toOmega ⁻¹' T))]
      exact ωLanguage.IsRegular.bot
    · rw [not_isEmpty_iff] at hΓ
      have : Inhabited Γ := Classical.inhabited_of_nonempty hΓ
      let Lf : SPlus → Language Γ := fun a =>
        { w : List Γ | ∃ hw : w ≠ [], η.toPlus ⟨w, hw⟩ = a }
      have hreg_fiber : ∀ a : SPlus, (Lf a).IsRegular := by
        intro a
        rw [Cslib.Language.IsRegular.iff_dfa]
        let tr : Option SPlus → Γ → Option SPlus
          | none, c => some (η.toPlus (NonemptyWord.single c))
          | some s, c => some (S.mul s (η.toPlus (NonemptyWord.single c)))
        let dfa : DA.FinAcc (Option SPlus) Γ :=
          { tr := tr
            start := none
            accept := {some a} }
        refine ⟨Option SPlus, inferInstance, dfa, ?_⟩
        have hrun_nonempty : ∀ (w : List Γ) (hw : w ≠ []),
            dfa.mtr none w = some (η.toPlus ⟨w, hw⟩) := by
          intro w
          induction w using List.reverseRecOn with
          | nil => intro hw; exact absurd rfl hw
          | append_singleton u c ih =>
            intro hw
            rw [FLTS.mtr_concat_eq]
            by_cases hu : u = []
            · subst hu
              simp only [dfa, tr, FLTS.mtr_nil_eq, List.nil_append]
              congr 2; ext; simp
            · rw [ih hu]
              dsimp only [dfa, tr]
              congr 1
              have hcat : (⟨u ++ [c], hw⟩ : NonemptyWord Γ) =
                  (freeOmegaSemigroup Γ).mul ⟨u, hu⟩ (NonemptyWord.single c) := by
                ext; simp
              rw [hcat, η.map_mul]
        ext w
        change (dfa.mtr none w = some a) ↔ ∃ hw : w ≠ [], η.toPlus ⟨w, hw⟩ = a
        constructor
        · intro hacc
          by_cases hw : w = []
          · subst hw; simp [dfa, FLTS.mtr_nil_eq] at hacc
          · rw [hrun_nonempty w hw] at hacc
            exact ⟨hw, Option.some.inj hacc⟩
        · rintro ⟨hw, hval⟩
          rw [hrun_nonempty w hw, hval]
      let P1 : ωLanguage Γ := ⨆ b ∈ { b : SPlus | S.pi (ωSequence.const b) ∈ T }, (Lf b)^ω
      let P2 : ωLanguage Γ :=
        ⨆ p ∈ { p : SPlus × SPlus | S.act p.1 (S.pi (ωSequence.const p.2)) ∈ T },
          Lf p.1 * (Lf p.2)^ω
      have heq : ωLanguage.ofSet (η.toOmega ⁻¹' T) = P1 ⊔ P2 := by
        apply ωLanguage.mem_ext
        intro x
        rw [ωLanguage.mem_sup]
        simp only [P1, P2, ωLanguage.mem_iSup, Prod.exists, mem_ofPred_eq, exists_prop]
        change η.toOmega x ∈ T ↔
          (∃ b, S.pi (ωSequence.const b) ∈ T ∧ x ∈ (Lf b)^ω) ∨
          (∃ a b, S.act a (S.pi (ωSequence.const b)) ∈ T ∧ x ∈ Lf a * (Lf b)^ω)
        constructor
        · intro hx
          let col : Finset ℕ → SPlus := fun e =>
            if h : e.Nonempty then
              if hlt : e.min' h < e.max' h then
                η.toPlus ⟨x.extract (e.min' h) (e.max' h), by
                  rw [← List.length_pos_iff, ωSequence.length_extract]
                  omega⟩
              else η.toPlus (NonemptyWord.single (x 0))
            else η.toPlus (NonemptyWord.single (x 0))
          obtain ⟨b, ns, hns_inf, hcol⟩ := infinite_graph_ramsey col
          obtain ⟨f, hf_mono, hns_eq⟩ := exists_strictMono_of_infinite hns_inf
          have hf_blk : ∀ m, η.toPlus ⟨x.extract (f m) (f (m + 1)), by
              rw [← List.length_pos_iff, ωSequence.length_extract]
              have : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
              omega⟩ = b := by
            intro m
            have hlt : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
            have hsub : (↑({f m, f (m + 1)} : Finset ℕ) : Set ℕ) ⊆ ns := by
              rw [← hns_eq]
              intro n hn
              simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
                mem_singleton_iff] at hn
              rcases hn with rfl | rfl <;> exact ⟨_, rfl⟩
            have hcard : ({f m, f (m + 1)} : Finset ℕ).card = 2 :=
              Finset.card_pair (ne_of_lt hlt)
            have hce := hcol {f m, f (m + 1)} hcard hsub
            have hne : ({f m, f (m + 1)} : Finset ℕ).Nonempty := Finset.insert_nonempty _ _
            have hmin : ({f m, f (m + 1)} : Finset ℕ).min' hne = f m := by
              apply le_antisymm
              · exact Finset.min'_le _ _ (by simp)
              · apply Finset.le_min'
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> omega
            have hmax : ({f m, f (m + 1)} : Finset ℕ).max' hne = f (m + 1) := by
              apply le_antisymm
              · apply Finset.max'_le
                intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl <;> omega
              · exact Finset.le_max' _ _ (by simp)
            simp only [col, hne, ↓reduceDIte, hmin, hmax, hlt] at hce
            exact hce
          let ws : ωSequence (NonemptyWord Γ) := ωSequence.mk fun m =>
            ⟨x.extract (f m) (f (m + 1)), by
              rw [← List.length_pos_iff, ωSequence.length_extract]
              have : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
              omega⟩
          have hdrop_eq : x.drop (f 0) = NonemptyWord.flatten ws :=
            drop_eq_flatten_extract x hf_mono
          have hη_drop : η.toOmega (x.drop (f 0)) = S.pi (ωSequence.const b) := by
            rw [hdrop_eq, ← freeOmegaSemigroup_pi, η.map_pi]
            congr 1
            ext m
            exact hf_blk m
          have hdrop_pow : x.drop (f 0) ∈ (Lf b)^ω := by
            rw [ωLanguage.omegaPow_seq_prop]
            refine ⟨fun m => f m - f 0, ?_, by simp, fun m => ?_⟩
            · intro i j hij
              dsimp only
              have h0 : f 0 ≤ f i := hf_mono.monotone (Nat.zero_le i)
              have h1 : f i < f j := hf_mono hij
              omega
            · have h0 : f 0 ≤ f m := hf_mono.monotone (Nat.zero_le m)
              have h1 : f m < f (m + 1) := hf_mono (Nat.lt_succ_self m)
              have hextr : (x.drop (f 0)).extract (f m - f 0) (f (m + 1) - f 0) =
                  x.extract (f m) (f (m + 1)) := by
                rw [ωSequence.extract_drop, Nat.add_sub_cancel' h0,
                  Nat.add_sub_cancel' (le_trans h0 h1.le)]
              rw [hextr]
              exact ⟨(ws m).ne_nil, hf_blk m⟩
          by_cases hf0 : f 0 = 0
          · left
            rw [hf0, ωSequence.drop_zero] at hη_drop hdrop_pow
            exact ⟨b, hη_drop ▸ hx, hdrop_pow⟩
          · right
            have hne0 : x.take (f 0) ≠ [] := by
              rw [← List.length_pos_iff, ωSequence.length_take]
              omega
            let u : NonemptyWord Γ := ⟨x.take (f 0), hne0⟩
            let a : SPlus := η.toPlus u
            have hx_eq : x = u.val ++ω x.drop (f 0) := (take_append_drop_eq x (f 0)).symm
            have hηx : η.toOmega x = S.act a (S.pi (ωSequence.const b)) := by
              rw [hx_eq, ← freeOmegaSemigroup_act, η.map_act, hη_drop]
            refine ⟨a, b, hηx ▸ hx, ?_⟩
            rw [ωLanguage.mem_hmul]
            exact ⟨u.val, ⟨u.ne_nil, rfl⟩, x.drop (f 0), hdrop_pow, hx_eq.symm⟩
        · rintro (⟨b, hbT, hxb⟩ | ⟨a, b, habT, hxab⟩)
          · rw [ωLanguage.omegaPow_seq_prop] at hxb
            obtain ⟨f, hf_mono, hf0, hf_mem⟩ := hxb
            have hflat := drop_eq_flatten_extract x hf_mono
            rw [hf0, ωSequence.drop_zero] at hflat
            have hηx : η.toOmega x = S.pi (ωSequence.const b) := by
              rw [hflat, ← freeOmegaSemigroup_pi, η.map_pi]
              congr 1
              ext m
              exact (hf_mem m).2
            rwa [hηx]
          · rw [ωLanguage.mem_hmul] at hxab
            obtain ⟨u, hu, y, hy_pow, rfl⟩ := hxab
            obtain ⟨hu_ne, hu_val⟩ := hu
            rw [ωLanguage.omegaPow_seq_prop] at hy_pow
            obtain ⟨f, hf_mono, hf0, hf_mem⟩ := hy_pow
            have hflat := drop_eq_flatten_extract y hf_mono
            rw [hf0, ωSequence.drop_zero] at hflat
            have hηy : η.toOmega y = S.pi (ωSequence.const b) := by
              rw [hflat, ← freeOmegaSemigroup_pi, η.map_pi]
              congr 1
              ext m
              exact (hf_mem m).2
            have hηx : η.toOmega (u ++ω y) = S.act a (S.pi (ωSequence.const b)) := by
              rw [show u ++ω y = (freeOmegaSemigroup Γ).act ⟨u, hu_ne⟩ y from
                (freeOmegaSemigroup_act ⟨u, hu_ne⟩ y).symm, η.map_act, hu_val, hηy]
            rwa [hηx]
      rw [heq]
      apply ωLanguage.IsRegular.sup
      · apply ωLanguage.IsRegular.iSup
        intro b _
        exact ωLanguage.IsRegular.omegaPow (hreg_fiber b)
      · apply ωLanguage.IsRegular.iSup
        intro p _
        exact ωLanguage.IsRegular.hmul (hreg_fiber p.1)
          (ωLanguage.IsRegular.omegaPow (hreg_fiber p.2))

/-! ### Closure properties of ω-regular languages and ω-automatic relations -/

/-- Image of an `ω`-regular language under a symbol map `f : Γ → Δ` is `ω`-regular. -/
theorem isRegular_map {Γ Δ : Type*} (f : Γ → Δ) {L : ωLanguage Γ} (hL : L.IsRegular) :
    (ωLanguage.ofSet (ωSequence.map f '' L.toSet)).IsRegular := by
  obtain ⟨State, hfin, na, rfl⟩ := hL
  let na' : NA.Buchi State Δ :=
    { Tr := fun s b t => ∃ a, f a = b ∧ na.Tr s a t
      start := na.start
      accept := na.accept }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro y
  change (∃ ss, na'.Run y ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    ∃ x ∈ (ωAcceptor.language na).toSet, x.map f = y
  constructor
  · rintro ⟨ss, ⟨hstart, hexec⟩, hacc⟩
    choose a hfa htr using hexec
    exact ⟨ωSequence.mk a, ⟨ss, ⟨hstart, htr⟩, hacc⟩, ωSequence.ext hfa⟩
  · rintro ⟨x, ⟨ss, ⟨hstart, hexec⟩, hacc⟩, rfl⟩
    exact ⟨ss, ⟨hstart, fun i => ⟨x i, rfl, hexec i⟩⟩, hacc⟩

/-- Preimage of an `ω`-regular language under a symbol map `f : Γ → Δ` is `ω`-regular. -/
theorem isRegular_preimage {Γ Δ : Type*} (f : Γ → Δ) {L : ωLanguage Δ} (hL : L.IsRegular) :
    (ωLanguage.ofSet (ωSequence.map f ⁻¹' L.toSet)).IsRegular := by
  obtain ⟨State, hfin, na, rfl⟩ := hL
  let na' : NA.Buchi State Γ :=
    { Tr := fun s a t => na.Tr s (f a) t
      start := na.start
      accept := na.accept }
  refine ⟨State, hfin, na', ?_⟩
  apply ωLanguage.mem_ext
  intro x
  constructor <;> rintro ⟨ss, ⟨h0, htr⟩, hacc⟩ <;>
    exact ⟨ss, ⟨h0, fun n => by simpa [na', ωSequence.get_map] using htr n⟩, hacc⟩

/-- Complement of an `ω`-regular language over any `Γ : Type` (without `[Inhabited Γ]`). -/
theorem isRegular_compl {Γ : Type} {L : ωLanguage Γ} (hL : L.IsRegular) : Lᶜ.IsRegular := by
  by_cases hΓ : IsEmpty Γ
  · rw [ωLanguage.eq_bot_ofIsEmpty Lᶜ]
    exact ωLanguage.IsRegular.bot
  · rw [not_isEmpty_iff] at hΓ
    have : Inhabited Γ := Classical.inhabited_of_nonempty hΓ
    exact ωLanguage.IsRegular.compl hL

/-- `omegaPow'` of a regular language is `ω`-regular (without `[Inhabited Γ]`). -/
theorem isRegular_omegaPow' {Γ : Type} {V : Language Γ} (hV : V.IsRegular) :
    (omegaPow' V).IsRegular := by
  by_cases hΓ : IsEmpty Γ
  · rw [ωLanguage.eq_bot_ofIsEmpty (omegaPow' V)]
    exact ωLanguage.IsRegular.bot
  · rw [not_isEmpty_iff] at hΓ
    have : Inhabited Γ := Classical.inhabited_of_nonempty hΓ
    rw [omegaPow'_eq_omegaPow]
    exact ωLanguage.IsRegular.omegaPow hV

/-- Every nonempty `ω`-regular language contains an ultimately periodic word `u ++ω v^ω`. -/
theorem isRegular_exists_ultimately_periodic {Γ : Type} {L : ωLanguage Γ}
    (hL : L.IsRegular) (hne : L.toSet.Nonempty) :
    ∃ (u : List Γ) (v : NonemptyWord Γ),
      u ++ω NonemptyWord.flatten (ωSequence.const v) ∈ L := by
  obtain ⟨x, hx⟩ := hne
  have : Inhabited Γ := ⟨x 0⟩
  obtain ⟨n, l, m, _, rfl⟩ := (ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow L).mp hL
  have hx' : x ∈ ⨆ i, l i * (m i)^ω := hx
  rw [ωLanguage.mem_iSup] at hx'
  obtain ⟨i, hi⟩ := hx'
  rw [ωLanguage.mem_hmul] at hi
  obtain ⟨u, hu, y, hy, _⟩ := hi
  rw [ωLanguage.omegaPow_seq_prop] at hy
  obtain ⟨f, hf_mono, _, hf_mem⟩ := hy
  have hv_ne : y.extract (f 0) (f 1) ≠ [] := by
    rw [← List.length_pos_iff, ωSequence.length_extract]
    have := hf_mono (Nat.zero_lt_one)
    omega
  let v : NonemptyWord Γ := ⟨y.extract (f 0) (f 1), hv_ne⟩
  refine ⟨u, v, ?_⟩
  rw [ωLanguage.mem_iSup]
  refine ⟨i, ωLanguage.mem_hmul.mpr ⟨u, hu, NonemptyWord.flatten (ωSequence.const v), ?_, rfl⟩⟩
  rw [ωLanguage.omegaPow_seq_prop]
  refine ⟨fun k => k * v.val.length,
    fun a b hab => Nat.mul_lt_mul_of_pos_right hab v.val_length_pos,
    by simp, fun k => ?_⟩
  have hcum : ∀ j, NonemptyWord.cumLen (ωSequence.const v) j = j * v.val.length := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [NonemptyWord.cumLen_succ, ih, Nat.succ_mul]
      rfl
  dsimp only
  rw [← hcum k, ← hcum (k + 1), NonemptyWord.flatten_extract]
  exact hf_mem 0

/-- Equality on `ωSequence Γ` is `ω`-automatic. -/
theorem eq_isOmegaAutomatic (Γ : Type) :
    IsOmegaAutomaticBinRel (fun x y : ωSequence Γ => x = y) := by
  rw [isOmegaAutomaticBinRel_iff]
  let na : NA.Buchi Unit (Γ × Γ) :=
    { Tr := fun _ p _ => p.1 = p.2
      start := {()}
      accept := {()} }
  refine ⟨Unit, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro z
  change (∃ ss, na.Run z ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    z.map Prod.fst = z.map Prod.snd
  constructor
  · rintro ⟨ss, ⟨_, hexec⟩, _⟩
    ext n
    exact hexec n
  · intro heq
    refine ⟨ωSequence.const (), ⟨rfl, fun i => ?_⟩, ?_⟩
    · have := congrArg (fun s => s i) heq
      simpa [na, ωSequence.get_map] using this
    · simp [na, Filter.atTop_neBot]

/-- Ultimate equality `x ∼_e y` is `ω`-automatic. -/
theorem ultimatelyEqual_isOmegaAutomatic (Γ : Type) :
    IsOmegaAutomaticBinRel (@ultimatelyEqual Γ) := by
  rw [isOmegaAutomaticBinRel_iff]
  let na : NA.Buchi Bool (Γ × Γ) :=
    { Tr := fun s p t => match s, t with
        | false, false => True
        | false, true => p.1 = p.2
        | true, false => False
        | true, true => p.1 = p.2
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro z
  change (∃ ss, na.Run z ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    ultimatelyEqual (z.map Prod.fst) (z.map Prod.snd)
  rw [ultimatelyEqual_iff]
  constructor
  · rintro ⟨ss, ⟨_, hexec⟩, hacc⟩
    obtain ⟨k, _, hk⟩ := Filter.frequently_atTop.mp hacc 0
    have hstay : ∀ n ≥ k, ss n = true := by
      intro n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      clear hn
      induction d with
      | zero => exact hk
      | succ d ih =>
        have htr := hexec (k + d)
        rw [ih] at htr
        cases hnext : ss (k + d + 1)
        · rw [hnext] at htr; exact False.elim htr
        · rfl
    refine ⟨k, fun n hn => ?_⟩
    have htr := hexec n
    rw [hstay n hn, hstay (n + 1) (by omega)] at htr
    simpa [na, ωSequence.get_map] using htr
  · rintro ⟨k, hk⟩
    let ss : ωSequence Bool := ωSequence.mk fun n => decide (k + 1 ≤ n)
    refine ⟨ss, ⟨by simp [na, ss], fun i => ?_⟩, ?_⟩
    · have hget_i : ss i = decide (k + 1 ≤ i) := rfl
      have hget_i1 : ss (i + 1) = decide (k + 1 ≤ i + 1) := rfl
      change (match ss i, ss (i + 1) with
        | false, false => True
        | false, true => (z i).1 = (z i).2
        | true, false => False
        | true, true => (z i).1 = (z i).2)
      rw [hget_i, hget_i1]
      by_cases h1 : k + 1 ≤ i
      · have h2 : k + 1 ≤ i + 1 := by omega
        rw [decide_eq_true h1, decide_eq_true h2]
        exact hk i (by omega)
      · by_cases h2 : k + 1 ≤ i + 1
        · rw [decide_eq_false h1, decide_eq_true h2]
          exact hk i (by omega)
        · rw [decide_eq_false h1, decide_eq_false h2]
          trivial
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N (k + 1), le_max_left _ _, ?_⟩
      change decide (k + 1 ≤ max N (k + 1)) = true
      exact decide_eq_true (le_max_right _ _)

/-- Strict lexicographic order `omegaLexLT` is `ω`-automatic. -/
theorem omegaLexLT_isOmegaAutomatic (Γ : Type) [LinearOrder Γ] :
    IsOmegaAutomaticBinRel (@omegaLexLT Γ _) := by
  rw [isOmegaAutomaticBinRel_iff]
  let na : NA.Buchi Bool (Γ × Γ) :=
    { Tr := fun s p t => match s, t with
        | false, false => p.1 = p.2
        | false, true => p.1 < p.2
        | true, false => False
        | true, true => True
      start := {false}
      accept := {true} }
  refine ⟨Bool, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro z
  change (∃ ss, na.Run z ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔
    omegaLexLT (z.map Prod.fst) (z.map Prod.snd)
  rw [omegaLexLT_iff]
  constructor
  · rintro ⟨ss, ⟨hstart, hexec⟩, hacc⟩
    have hex : ∃ n, ss n = true := by
      obtain ⟨n, _, hn⟩ := Filter.frequently_atTop.mp hacc 0
      exact ⟨n, hn⟩
    classical
    let m := Nat.find hex
    have hm : ss m = true := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hm
      rw [hm] at hstart
      simp [na] at hstart
    refine ⟨m - 1, fun i hi => ?_, ?_⟩
    · have h1 : ss i = false := by
        cases hsi : ss i
        · rfl
        · exact absurd hsi (Nat.find_min hex (by omega))
      have h2 : ss (i + 1) = false := by
        cases hsi : ss (i + 1)
        · rfl
        · exact absurd hsi (Nat.find_min hex (by omega))
      have htr := hexec i
      rw [h1, h2] at htr
      exact htr
    · have h1 : ss (m - 1) = false := by
        cases hsi : ss (m - 1)
        · rfl
        · exact absurd hsi (Nat.find_min hex (by omega))
      have htr := hexec (m - 1)
      rw [h1, Nat.sub_add_cancel hm_pos, hm] at htr
      exact htr
  · rintro ⟨n, heq, hlt⟩
    let ss : ωSequence Bool := ωSequence.mk fun i => decide (n + 1 ≤ i)
    refine ⟨ss, ⟨by simp [na, ss], fun i => ?_⟩, ?_⟩
    · have hget_i : ss i = decide (n + 1 ≤ i) := rfl
      have hget_i1 : ss (i + 1) = decide (n + 1 ≤ i + 1) := rfl
      change (match ss i, ss (i + 1) with
        | false, false => (z i).1 = (z i).2
        | false, true => (z i).1 < (z i).2
        | true, false => False
        | true, true => True)
      rw [hget_i, hget_i1]
      by_cases h1 : n + 1 ≤ i
      · have h2 : n + 1 ≤ i + 1 := by omega
        rw [decide_eq_true h1, decide_eq_true h2]
        trivial
      · by_cases h2 : n + 1 ≤ i + 1
        · have hi : i = n := by omega
          rw [decide_eq_false h1, decide_eq_true h2]
          subst hi
          exact hlt
        · rw [decide_eq_false h1, decide_eq_false h2]
          exact heq i (by omega)
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N (n + 1), le_max_left _ _, ?_⟩
      change decide (n + 1 ≤ max N (n + 1)) = true
      exact decide_eq_true (le_max_right _ _)

/-- Boolean closure of `IsOmegaAutomaticBinRel`: conjunction. -/
theorem IsOmegaAutomaticBinRel.and {Γ : Type} {R₁ R₂ : ωSequence Γ → ωSequence Γ → Prop}
    (h₁ : IsOmegaAutomaticBinRel R₁) (h₂ : IsOmegaAutomaticBinRel R₂) :
    IsOmegaAutomaticBinRel (fun x y => R₁ x y ∧ R₂ x y) := by
  rw [isOmegaAutomaticBinRel_iff] at h₁ h₂ ⊢
  exact h₁.inf h₂

/-- Boolean closure of `IsOmegaAutomaticBinRel`: disjunction. -/
theorem IsOmegaAutomaticBinRel.or {Γ : Type} {R₁ R₂ : ωSequence Γ → ωSequence Γ → Prop}
    (h₁ : IsOmegaAutomaticBinRel R₁) (h₂ : IsOmegaAutomaticBinRel R₂) :
    IsOmegaAutomaticBinRel (fun x y => R₁ x y ∨ R₂ x y) := by
  rw [isOmegaAutomaticBinRel_iff] at h₁ h₂ ⊢
  exact h₁.sup h₂

/-- Boolean closure of `IsOmegaAutomaticBinRel`: negation. -/
theorem IsOmegaAutomaticBinRel.not {Γ : Type} {R : ωSequence Γ → ωSequence Γ → Prop}
    (h : IsOmegaAutomaticBinRel R) :
    IsOmegaAutomaticBinRel (fun x y => ¬ R x y) := by
  rw [isOmegaAutomaticBinRel_iff] at h ⊢
  exact isRegular_compl h

/-- Symmetry/swap closure of `IsOmegaAutomaticBinRel`. -/
theorem IsOmegaAutomaticBinRel.swap {Γ : Type} {R : ωSequence Γ → ωSequence Γ → Prop}
    (h : IsOmegaAutomaticBinRel R) :
    IsOmegaAutomaticBinRel (fun x y => R y x) := by
  rw [isOmegaAutomaticBinRel_iff] at h ⊢
  have heq : ωLanguage.ofSet { z : ωSequence (Γ × Γ) | R (z.map Prod.snd) (z.map Prod.fst) } =
      ωLanguage.ofSet (ωSequence.map Prod.swap ⁻¹'
        { z : ωSequence (Γ × Γ) | R (z.map Prod.fst) (z.map Prod.snd) }) := by
    apply ωLanguage.mem_ext
    intro z
    simp only [ωLanguage.mem_def, mem_ofPred_eq, mem_preimage, ωSequence.map_map]
    rfl
  rw [heq]
  exact isRegular_preimage Prod.swap h

/-- Right image of an `ω`-regular language under an `ω`-automatic binary relation is `ω`-regular. -/
theorem IsOmegaAutomaticBinRel.image_regular {Γ : Type}
    {R : ωSequence Γ → ωSequence Γ → Prop} (hR : IsOmegaAutomaticBinRel R)
    {A : ωLanguage Γ} (hA : A.IsRegular) :
    (ωLanguage.ofSet { y : ωSequence Γ | ∃ x ∈ A, R x y }).IsRegular := by
  rw [isOmegaAutomaticBinRel_iff] at hR
  have hA' : (ωLanguage.ofSet (ωSequence.map (Prod.fst : Γ × Γ → Γ) ⁻¹' A.toSet)).IsRegular :=
    isRegular_preimage (Prod.fst : Γ × Γ → Γ) hA
  have hinter := hA'.inf hR
  have hproj := isRegular_map Prod.snd hinter
  convert hproj using 1
  apply ωLanguage.mem_ext
  intro y
  change (∃ x ∈ A, R x y) ↔
    ∃ z : ωSequence (Γ × Γ),
      (z.map Prod.fst ∈ A ∧ R (z.map Prod.fst) (z.map Prod.snd)) ∧ z.map Prod.snd = y
  constructor
  · rintro ⟨x, hxA, hRxy⟩
    refine ⟨convolve₂ x y, ⟨?_, ?_⟩, ?_⟩
    · have : (convolve₂ x y).map Prod.fst = x := by ext n; simp [ωSequence.get_map]
      rwa [this]
    · have hf : (convolve₂ x y).map Prod.fst = x := by ext n; simp [ωSequence.get_map]
      have hs : (convolve₂ x y).map Prod.snd = y := by ext n; simp [ωSequence.get_map]
      rwa [hf, hs]
    · ext n; simp [ωSequence.get_map]
  · rintro ⟨z, ⟨hzA, hzR⟩, rfl⟩
    exact ⟨z.map Prod.fst, hzA, hzR⟩

/-- Cartesian product `A × B` is `ω`-automatic when `A` and `B` are `ω`-regular. -/
theorem isOmegaAutomaticBinRel_prod {Γ : Type} {A B : ωLanguage Γ}
    (hA : A.IsRegular) (hB : B.IsRegular) :
    IsOmegaAutomaticBinRel (fun x y => x ∈ A ∧ y ∈ B) := by
  rw [isOmegaAutomaticBinRel_iff]
  exact (isRegular_preimage Prod.fst hA).inf (isRegular_preimage Prod.snd hB)

/-- Convert `IsOmegaAutomaticBinRel` to `IsOmegaAutomaticRel` on `Fin 2`. -/
theorem isOmegaAutomaticRel_fin2_of_bin {Γ : Type} {R : ωSequence Γ → ωSequence Γ → Prop}
    (hR : IsOmegaAutomaticBinRel R) :
    IsOmegaAutomaticRel { xs : Fin 2 → ωSequence Γ | R (xs 0) (xs 1) } := by
  rw [isOmegaAutomaticBinRel_iff] at hR
  rw [isOmegaAutomaticRel_iff]
  let f : (Fin 2 → Γ) → Γ × Γ := fun g => (g 0, g 1)
  have heq : ωLanguage.ofSet (convolve '' { xs : Fin 2 → ωSequence Γ | R (xs 0) (xs 1) }) =
      ωLanguage.ofSet (ωSequence.map f ⁻¹'
        { z : ωSequence (Γ × Γ) | R (z.map Prod.fst) (z.map Prod.snd) }) := by
    apply ωLanguage.mem_ext
    intro z
    change (∃ xs, R (xs 0) (xs 1) ∧ convolve xs = z) ↔
      R ((z.map f).map Prod.fst) ((z.map f).map Prod.snd)
    constructor
    · rintro ⟨xs, hxs, rfl⟩
      have h1 : ((convolve xs).map f).map Prod.fst = xs 0 := by
        ext n; simp [f, ωSequence.get_map]
      have h2 : ((convolve xs).map f).map Prod.snd = xs 1 := by
        ext n; simp [f, ωSequence.get_map]
      rwa [h1, h2]
    · intro hz
      refine ⟨unconvolve z, ?_, convolve_unconvolve z⟩
      have h1 : (z.map f).map Prod.fst = unconvolve z 0 := by
        ext n
        have hu : unconvolve z 0 n = z n 0 := by
          rw [← convolve_apply (unconvolve z) n 0, convolve_unconvolve]
        simp [f, ωSequence.get_map, hu]
      have h2 : (z.map f).map Prod.snd = unconvolve z 1 := by
        ext n
        have hu : unconvolve z 1 n = z n 1 := by
          rw [← convolve_apply (unconvolve z) n 1, convolve_unconvolve]
        simp [f, ωSequence.get_map, hu]
      rwa [← h1, ← h2]
  rw [heq]
  exact isRegular_preimage f hR

/-- Convert `IsOmegaAutomaticRel` on `Fin 2` to `IsOmegaAutomaticBinRel`. -/
theorem isOmegaAutomaticBinRel_of_fin2 {Γ : Type} {R : Set (Fin 2 → ωSequence Γ)}
    (hR : IsOmegaAutomaticRel R) :
    IsOmegaAutomaticBinRel (fun x y => ![x, y] ∈ R) := by
  rw [isOmegaAutomaticRel_iff] at hR
  rw [isOmegaAutomaticBinRel_iff]
  let g : Γ × Γ → Fin 2 → Γ := fun p i => if i = 0 then p.1 else p.2
  have heq : ωLanguage.ofSet { z : ωSequence (Γ × Γ) | ![z.map Prod.fst, z.map Prod.snd] ∈ R } =
      ωLanguage.ofSet (ωSequence.map g ⁻¹' (convolve '' R)) := by
    apply ωLanguage.mem_ext
    intro z
    change ![z.map Prod.fst, z.map Prod.snd] ∈ R ↔ ∃ xs ∈ R, convolve xs = z.map g
    constructor
    · intro hz
      refine ⟨![z.map Prod.fst, z.map Prod.snd], hz, ?_⟩
      ext k i
      fin_cases i <;> simp [g, ωSequence.get_map]
    · rintro ⟨xs, hxs, heq'⟩
      have hxs_eq : xs = ![z.map Prod.fst, z.map Prod.snd] := by
        funext i
        ext k
        have hk := congrArg (fun w => w k i) heq'
        fin_cases i <;> simpa [g, ωSequence.get_map] using hk
      rwa [← hxs_eq]
  rw [heq]
  exact isRegular_preimage g hR

end Papers.arxiv_0912_2625
