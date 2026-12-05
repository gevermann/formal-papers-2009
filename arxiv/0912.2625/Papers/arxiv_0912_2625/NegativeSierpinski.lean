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
public import Papers.arxiv_0912_2625.OmegaSemigroup
public import Papers.arxiv_0912_2625.LanguageClasses
public import Papers.arxiv_0912_2625.AlmostDisjoint
public import Papers.arxiv_0912_2625.UncountableRamsey
import Cslib.Computability.Automata.NA.Pair
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Sierpiński Theorem for Higher-Arity ω-Automatic Partitions

This module formalizes Section 3.2 of Dietrich Kuske, *"Is Ramsey's theorem
ω-automatic?"* (`arXiv:0912.2625`):

## Main results

- `omegaPow'_two_distinct_exists_pair`: if `V^ω` contains two distinct `ω`-words, then `V⁺`
  contains two distinct equal-length words whose arbitrary infinite concatenations stay in `V^ω`.
- `lemma_sierpinski_ternary` (Lemma `L-S2`): `(𝔠, ωiA) ↛ (ℵ₁, ωLANG)^3_2`.
- `theorem_sierpinski_hypergraph` (Theorem `T-S2`): for all `k ≥ 3`, `ℓ ≥ 2`, `λ > ℵ₀`,
  `(𝔠, ωiA) ↛ (λ, ωLANG)^k_ℓ`.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.Automata Set Filter
open scoped Cardinal

/-! ### Helper: equal-length distinct words in `V⁺` whenever `|V^ω| ≥ 2` -/

theorem fin2_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  have hlt := c.2
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with h1 | h0
  · right; exact Fin.ext h1
  · left; exact Fin.ext (by omega)

private theorem list_replicate_flatMap_length {α : Type*} (n : ℕ) (l : List α) :
    ((List.replicate n l).flatten).length = n * l.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    omega

/-- If `omegaPow' V` contains two distinct `ω`-words, then there exist distinct equal-length
nonempty words `v₁, v₂` such that every infinite concatenation of `v₁` and `v₂` lies in
`omegaPow' V`. -/
theorem omegaPow'_two_distinct_exists_pair {Γ : Type*} {V : Language Γ}
    {y₁ y₂ : ωSequence Γ} (hy₁ : y₁ ∈ omegaPow' V) (hy₂ : y₂ ∈ omegaPow' V) (hne : y₁ ≠ y₂) :
    ∃ v₁ v₂ : NonemptyWord Γ, v₁.val.length = v₂.val.length ∧ v₁ ≠ v₂ ∧
      ∀ z : ωSequence (NonemptyWord Γ), (∀ m, z m = v₁ ∨ z m = v₂) →
        NonemptyWord.flatten z ∈ omegaPow' V := by
  classical
  rw [mem_omegaPow'] at hy₁ hy₂
  obtain ⟨f₁, hf₁_mono, hf₁0, hf₁_mem⟩ := hy₁
  obtain ⟨f₂, hf₂_mono, hf₂0, hf₂_mem⟩ := hy₂
  have hdiff : ∃ N, y₁ N ≠ y₂ N := by
    by_contra hall; push Not at hall; exact hne (ωSequence.ext hall)
  obtain ⟨N, hN⟩ := hdiff
  let m := N + 1
  have hm1_gt : N < f₁ m := lt_of_lt_of_le (Nat.lt_succ_self N) (hf₁_mono.id_le m)
  have hm2_gt : N < f₂ m := lt_of_lt_of_le (Nat.lt_succ_self N) (hf₂_mono.id_le m)
  have hL1_pos : 0 < f₁ m := by omega
  have hL2_pos : 0 < f₂ m := by omega
  -- Lists of nonempty `V`-atoms whose concatenations are `y₁.take (f₁ m)` and `y₂.take (f₂ m)`
  let mkList : (y : ωSequence Γ) → (f : ℕ → ℕ) → StrictMono f → List (NonemptyWord Γ) :=
    fun y f hf => (List.range m).map fun i =>
      ⟨y.extract (f i) (f (i + 1)), by
        rw [← List.length_pos_iff, ωSequence.length_extract]
        have hlt : f i < f (i + 1) := hf (Nat.lt_succ_self i)
        omega⟩
  have hmkList_flat : ∀ (y : ωSequence Γ) (f : ℕ → ℕ) (hf : StrictMono f) (hf0 : f 0 = 0),
      ∀ r, ((List.range r).map fun i => y.extract (f i) (f (i + 1))).flatten = y.take (f r) := by
    intro y f hf hf0 r
    induction r with
    | zero => simp [hf0]
    | succ r ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, ih]
      apply List.ext_getElem
      · simp [ωSequence.length_take, ωSequence.length_extract]
        have h0 : f 0 ≤ f r := hf.monotone (Nat.zero_le r)
        have h1 : f r < f (r + 1) := hf (Nat.lt_succ_self r)
        omega
      · intro i hi₁ hi₂
        rw [ωSequence.length_take] at hi₂
        have htake_eq : ∀ n k (hk : k < n),
            (y.take n)[k]'(by simp [ωSequence.length_take, hk]) = y k := fun n k hk => by
          change (y.extract 0 n)[k]'(by simp [ωSequence.length_extract, hk]) = y k
          rw [ωSequence.get_extract (by omega), Nat.zero_add]
        rw [htake_eq (f (r + 1)) i hi₂]
        by_cases hlt : i < f r
        · rw [List.getElem_append_left (by simp [ωSequence.length_take, hlt]),
            htake_eq (f r) i hlt]
        · rw [List.getElem_append_right (by simp [ωSequence.length_take]; omega)]
          simp only [ωSequence.length_take]
          rw [ωSequence.get_extract (by omega), Nat.add_sub_cancel' (Nat.le_of_not_lt hlt)]
  let atoms₁ : List (NonemptyWord Γ) := (List.replicate (f₂ m) (mkList y₁ f₁ hf₁_mono)).flatten
  let atoms₂ : List (NonemptyWord Γ) := (List.replicate (f₁ m) (mkList y₂ f₂ hf₂_mono)).flatten
  have hatoms₁_ne : atoms₁ ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [list_replicate_flatMap_length] at hlen
    simp only [mkList, List.length_map, List.length_range, List.length_nil] at hlen
    have : 0 < f₂ m * m := Nat.mul_pos hL2_pos (Nat.succ_pos N)
    omega
  have hatoms₂_ne : atoms₂ ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [list_replicate_flatMap_length] at hlen
    simp only [mkList, List.length_map, List.length_range, List.length_nil] at hlen
    have : 0 < f₁ m * m := Nat.mul_pos hL1_pos (Nat.succ_pos N)
    omega
  have hatoms₁_mem : ∀ w ∈ atoms₁, w.val ∈ V := by
    intro w hw
    rw [List.mem_flatten] at hw
    obtain ⟨l, hl, hwl⟩ := hw
    have hl_eq : l = mkList y₁ f₁ hf₁_mono := (List.mem_replicate.mp hl).2
    rw [hl_eq] at hwl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hwl
    exact hf₁_mem i
  have hatoms₂_mem : ∀ w ∈ atoms₂, w.val ∈ V := by
    intro w hw
    rw [List.mem_flatten] at hw
    obtain ⟨l, hl, hwl⟩ := hw
    have hl_eq : l = mkList y₂ f₂ hf₂_mono := (List.mem_replicate.mp hl).2
    rw [hl_eq] at hwl
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hwl
    exact hf₂_mem i
  have hrep_flatMap : ∀ (r : ℕ) (l : List (NonemptyWord Γ)),
      (List.replicate r l).flatten.flatMap NonemptyWord.val =
        (List.replicate r (l.flatMap NonemptyWord.val)).flatten := by
    intro r l
    induction r with
    | zero => simp
    | succ r ih => simp [List.replicate_succ, List.flatMap_append, ih]
  have hflatMap_eq : ∀ l : List (NonemptyWord Γ),
      l.flatMap NonemptyWord.val = (l.map NonemptyWord.val).flatten := by
    intro l; induction l with | nil => rfl | cons a t ih => simp [ih]
  have hflat_atoms₁ : atoms₁.flatMap NonemptyWord.val =
      (List.replicate (f₂ m) (y₁.take (f₁ m))).flatten := by
    dsimp only [atoms₁]
    rw [hrep_flatMap]
    congr 1; congr 1
    rw [hflatMap_eq]
    have hmap : (mkList y₁ f₁ hf₁_mono).map NonemptyWord.val =
        (List.range m).map fun i => y₁.extract (f₁ i) (f₁ (i + 1)) := by
      simp [mkList, List.map_map, Function.comp_def]
    rw [hmap]
    exact hmkList_flat y₁ f₁ hf₁_mono hf₁0 m
  have hflat_atoms₂ : atoms₂.flatMap NonemptyWord.val =
      (List.replicate (f₁ m) (y₂.take (f₂ m))).flatten := by
    dsimp only [atoms₂]
    rw [hrep_flatMap]
    congr 1; congr 1
    rw [hflatMap_eq]
    have hmap : (mkList y₂ f₂ hf₂_mono).map NonemptyWord.val =
        (List.range m).map fun i => y₂.extract (f₂ i) (f₂ (i + 1)) := by
      simp [mkList, List.map_map, Function.comp_def]
    rw [hmap]
    exact hmkList_flat y₂ f₂ hf₂_mono hf₂0 m
  let v₁ : NonemptyWord Γ := ⟨atoms₁.flatMap NonemptyWord.val, by
    rw [hflat_atoms₁, ← List.length_pos_iff, list_replicate_flatMap_length, ωSequence.length_take]
    exact Nat.mul_pos hL2_pos hL1_pos⟩
  let v₂ : NonemptyWord Γ := ⟨atoms₂.flatMap NonemptyWord.val, by
    rw [hflat_atoms₂, ← List.length_pos_iff, list_replicate_flatMap_length, ωSequence.length_take]
    exact Nat.mul_pos hL1_pos hL2_pos⟩
  have hlen_eq : v₁.val.length = v₂.val.length := by
    change (atoms₁.flatMap NonemptyWord.val).length = (atoms₂.flatMap NonemptyWord.val).length
    rw [hflat_atoms₁, hflat_atoms₂, list_replicate_flatMap_length, list_replicate_flatMap_length,
      ωSequence.length_take, ωSequence.length_take, Nat.mul_comm]
  have hv_ne : v₁ ≠ v₂ := by
    intro hEq
    have hval := congrArg (fun (w : NonemptyWord Γ) => w.val[N]?) hEq
    have hget_rep : ∀ (k : ℕ) (hk : 0 < k) (u : List Γ) (i : ℕ) (hi : i < u.length),
        ((List.replicate k u).flatten)[i]? = some (u[i]'hi) := by
      intro k hk u i hi
      cases k with
      | zero => omega
      | succ k =>
        rw [List.replicate_succ, List.flatten_cons, List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi]
    have htake_get : ∀ (y : ωSequence Γ) (n : ℕ) (hn : N < n),
        (y.take n)[N]'(by simp [ωSequence.length_take, hn]) = y N := fun y n hn => by
      change (y.extract 0 n)[N]'(by simp [ωSequence.length_extract, hn]) = y N
      rw [ωSequence.get_extract (by omega), Nat.zero_add]
    have h1 : v₁.val[N]? = some (y₁ N) := by
      change (atoms₁.flatMap NonemptyWord.val)[N]? = some (y₁ N)
      rw [hflat_atoms₁, hget_rep (f₂ m) hL2_pos (y₁.take (f₁ m)) N
        (by simp [ωSequence.length_take, hm1_gt]), htake_get y₁ (f₁ m) hm1_gt]
    have h2 : v₂.val[N]? = some (y₂ N) := by
      change (atoms₂.flatMap NonemptyWord.val)[N]? = some (y₂ N)
      rw [hflat_atoms₂, hget_rep (f₁ m) hL1_pos (y₂.take (f₂ m)) N
        (by simp [ωSequence.length_take, hm2_gt]), htake_get y₂ (f₂ m) hm2_gt]
    rw [h1, h2] at hval
    exact hN (Option.some.inj hval)
  refine ⟨v₁, v₂, hlen_eq, hv_ne, ?_⟩
  intro z hz
  -- Refine `z` into a sequence of single `V`-atoms
  let blkList : ℕ → List (NonemptyWord Γ) := fun k => if z k = v₁ then atoms₁ else atoms₂
  have hblk_ne : ∀ k, 0 < (blkList k).length := fun k => by
    dsimp only [blkList]; split_ifs
    · exact List.length_pos_of_ne_nil hatoms₁_ne
    · exact List.length_pos_of_ne_nil hatoms₂_ne
  have hblk_flat : ∀ k, (blkList k).flatMap NonemptyWord.val = (z k).val := fun k => by
    dsimp only [blkList]
    by_cases h1 : z k = v₁
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1, ↓reduceIte]
      have h2 : z k = v₂ := (hz k).resolve_left h1
      rw [h2]
  let cnt : ℕ → ℕ := Nat.rec 0 (fun k prev => prev + (blkList k).length)
  have hcnt0 : cnt 0 = 0 := rfl
  have hcnt_succ : ∀ k, cnt (k + 1) = cnt k + (blkList k).length := fun _ => rfl
  have hcnt_mono : StrictMono cnt := strictMono_nat_of_lt_succ fun k => by
    rw [hcnt_succ]; have := hblk_ne k; omega
  have hex_blk : ∀ i, ∃ k, cnt k ≤ i ∧ i < cnt (k + 1) := by
    intro i
    induction i with
    | zero => exact ⟨0, by rw [hcnt0], by rw [hcnt_succ, hcnt0, Nat.zero_add]; exact hblk_ne 0⟩
    | succ i ih =>
      obtain ⟨k, hk1, hk2⟩ := ih
      by_cases h : i + 1 < cnt (k + 1)
      · exact ⟨k, by omega, h⟩
      · exact ⟨k + 1, by omega, by
          have := hcnt_succ (k + 1); have := hblk_ne (k + 1); omega⟩
  let atom : ωSequence (NonemptyWord Γ) := ωSequence.mk fun i =>
    (blkList (hex_blk i).choose)[i - cnt (hex_blk i).choose]'(by
      obtain ⟨h1, h2⟩ := (hex_blk i).choose_spec
      rw [hcnt_succ] at h2; omega)
  have hatom_eq : ∀ k j (hj : j < (blkList k).length),
      atom (cnt k + j) = (blkList k)[j]'hj := by
    intro k j hj
    have huniq : (hex_blk (cnt k + j)).choose = k := by
      set k' := (hex_blk (cnt k + j)).choose
      obtain ⟨hk'1, hk'2⟩ := (hex_blk (cnt k + j)).choose_spec
      change cnt k' ≤ cnt k + j at hk'1
      change cnt k + j < cnt (k' + 1) at hk'2
      rcases lt_trichotomy k' k with hlt | heq | hgt
      · have hle : cnt (k' + 1) ≤ cnt k := hcnt_mono.monotone (Nat.succ_le_of_lt hlt)
        omega
      · exact heq
      · have hle : cnt (k + 1) ≤ cnt k' := hcnt_mono.monotone (Nat.succ_le_of_lt hgt)
        rw [hcnt_succ] at hle; omega
    dsimp only [atom]
    have hidx : cnt k + j - cnt (hex_blk (cnt k + j)).choose = j := by rw [huniq]; omega
    have hget : ∀ (k₁ : ℕ) (i₁ : ℕ) (h1 : k₁ = k) (h2 : i₁ = j) (hi : i₁ < (blkList k₁).length),
        (blkList k₁)[i₁]'hi = (blkList k)[j]'hj := by
      rintro _ _ rfl rfl _; rfl
    exact hget _ _ huniq hidx _
  have hatom_mem : ∀ i, (atom i).val ∈ V := by
    intro i
    set k := (hex_blk i).choose
    have hmem : atom i ∈ blkList k := List.getElem_mem _
    dsimp only [blkList] at hmem
    split_ifs at hmem
    · exact hatoms₁_mem _ hmem
    · exact hatoms₂_mem _ hmem
  -- Grouping `atom` at `cnt` yields `z` via `(freeOmegaSemigroup Γ).pi_group`
  have hflat_eq : NonemptyWord.flatten atom = NonemptyWord.flatten z := by
    have hg := (freeOmegaSemigroup Γ).pi_group atom cnt hcnt_mono hcnt0
    simp only [freeOmegaSemigroup_pi] at hg
    rw [← hg]
    congr 1; apply ωSequence.ext; intro k
    apply NonemptyWord.ext
    have hsub : cnt (k + 1) - cnt k = (blkList k).length := by rw [hcnt_succ]; omega
    have hpos : 0 < (blkList k).length := hblk_ne k
    have hprod := semigroupProdRange_nonemptyWord_val atom (cnt k) ((blkList k).length - 1)
    change (semigroupProdRange (freeOmegaSemigroup Γ).mul atom (cnt k)
      (cnt (k + 1) - cnt k - 1)).val = (z k).val
    rw [show (freeOmegaSemigroup Γ).mul = NonemptyWord.append from by
      funext a b; exact freeOmegaSemigroup_mul a b, hsub, hprod, Nat.sub_add_cancel hpos,
      ← hblk_flat k]
    have hmap : (List.range (blkList k).length).map (fun j => atom (cnt k + j)) = blkList k := by
      apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [List.getElem_map, List.getElem_range]
        exact hatom_eq k j hj2
    conv_rhs => rw [← hmap, List.flatMap_map]
  rw [← hflat_eq, mem_omegaPow']
  refine ⟨NonemptyWord.cumLen atom, NonemptyWord.cumLen_strictMono atom,
    NonemptyWord.cumLen_zero atom, fun k => ?_⟩
  rw [NonemptyWord.flatten_extract]
  exact hatom_mem k

/-! ### Section 3.2: Sierpiński's Theorem for ω-Automatic (k, ℓ)-Partitions (`k ≥ 3`) -/

/-- Length of the longest common prefix of two distinct binary `ω`-words. -/
private noncomputable def lcpLen (x y : ωSequence (Fin 2)) : ℕ := by
  classical
  exact if h : ∃ n, x n ≠ y n then Nat.find h else 0

private theorem lcpLen_spec {x y : ωSequence (Fin 2)} (hne : x ≠ y) :
    (∀ i < lcpLen x y, x i = y i) ∧ x (lcpLen x y) ≠ y (lcpLen x y) := by
  classical
  have hex : ∃ n, x n ≠ y n := by
    by_contra hall; push Not at hall; exact hne (ωSequence.ext hall)
  have heq : lcpLen x y = Nat.find hex := by simp only [lcpLen, hex, ↓reduceDIte]
  rw [heq]
  exact ⟨fun i hi => by by_contra h; exact Nat.find_min hex hi h, Nat.find_spec hex⟩

private theorem lcpLen_lt_of_omegaLexLT {x y : ωSequence (Fin 2)} (hxy : omegaLexLT x y) :
    x (lcpLen x y) = 0 ∧ y (lcpLen x y) = 1 := by
  have hne : x ≠ y := fun h => by
    rw [omegaLexLT_iff] at hxy; obtain ⟨n, _, hlt⟩ := hxy; rw [h] at hlt; exact lt_irrefl _ hlt
  obtain ⟨hpref, hdiff⟩ := lcpLen_spec hne
  rw [omegaLexLT_iff] at hxy
  obtain ⟨n, hn_eq, hn_lt⟩ := hxy
  have hne_n : x n ≠ y n := ne_of_lt hn_lt
  have hle1 : lcpLen x y ≤ n := by
    by_contra hgt; push Not at hgt; exact hne_n (hpref n hgt)
  have hle2 : n ≤ lcpLen x y := by
    by_contra hgt; push Not at hgt; exact hdiff (hn_eq _ hgt)
  have heq : lcpLen x y = n := le_antisymm hle1 hle2
  rw [heq]
  rcases fin2_cases (x n) with hx | hx <;> rcases fin2_cases (y n) with hy | hy
  · rw [hx, hy] at hn_lt; exact absurd hn_lt (lt_irrefl _)
  · exact ⟨hx, hy⟩
  · rw [hx, hy] at hn_lt; exact absurd hn_lt (by decide)
  · rw [hx, hy] at hn_lt; exact absurd hn_lt (lt_irrefl _)

/-- Ordered ternary relation `x <_{lex} y <_{lex} z ∧ lcp(x, y) < lcp(y, z)`. -/
private def ternaryOrderedE1 (x y z : ωSequence (Fin 2)) : Prop :=
  omegaLexLT x y ∧ omegaLexLT y z ∧ lcpLen x y < lcpLen y z

/-- Ordered ternary relation `x <_{lex} y <_{lex} z ∧ lcp(y, z) < lcp(x, y)`. -/
private def ternaryOrderedE2 (x y z : ωSequence (Fin 2)) : Prop :=
  omegaLexLT x y ∧ omegaLexLT y z ∧ lcpLen y z < lcpLen x y

private theorem ternaryOrderedE1_iff (x y z : ωSequence (Fin 2)) :
    ternaryOrderedE1 x y z ↔
      ∃ m n : ℕ, m < n ∧
        (∀ i < m, x i = y i ∧ y i = z i) ∧
        (x m = 0 ∧ y m = 1 ∧ z m = 1) ∧
        (∀ i, m < i → i < n → y i = z i) ∧
        (y n = 0 ∧ z n = 1) := by
  constructor
  · rintro ⟨hxy, hyz, hlcp⟩
    have hxy_ne : x ≠ y := fun h => by
      rw [omegaLexLT_iff] at hxy; obtain ⟨n, _, hlt⟩ := hxy; rw [h] at hlt; exact lt_irrefl _ hlt
    have hyz_ne : y ≠ z := fun h => by
      rw [omegaLexLT_iff] at hyz; obtain ⟨n, _, hlt⟩ := hyz; rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨hpxy, _⟩ := lcpLen_spec hxy_ne
    obtain ⟨hpyz, _⟩ := lcpLen_spec hyz_ne
    obtain ⟨hxm, hym⟩ := lcpLen_lt_of_omegaLexLT hxy
    obtain ⟨hyn, hzn⟩ := lcpLen_lt_of_omegaLexLT hyz
    refine ⟨lcpLen x y, lcpLen y z, hlcp,
      fun i hi => ⟨hpxy i hi, hpyz i (lt_trans hi hlcp)⟩,
      ⟨hxm, hym, (hpyz _ hlcp).symm.trans hym⟩,
      fun i _ hi2 => hpyz i hi2, ⟨hyn, hzn⟩⟩
  · rintro ⟨m, n, hmn, h1, ⟨hxm, hym, hzm⟩, h2, ⟨hyn, hzn⟩⟩
    have hxy : omegaLexLT x y := by
      rw [omegaLexLT_iff]
      exact ⟨m, fun i hi => (h1 i hi).1, by rw [hxm, hym]; decide⟩
    have hyz : omegaLexLT y z := by
      rw [omegaLexLT_iff]
      refine ⟨n, fun i hi => ?_, by rw [hyn, hzn]; decide⟩
      rcases lt_trichotomy i m with hlt | rfl | hgt
      · exact (h1 i hlt).2
      · rw [hym, hzm]
      · exact h2 i hgt hi
    have hm_eq : lcpLen x y = m := by
      have hne : x ≠ y := fun h => by rw [h] at hxm; rw [hxm] at hym; exact absurd hym (by decide)
      obtain ⟨hpref, hdiff⟩ := lcpLen_spec hne
      apply le_antisymm
      · by_contra hgt; push Not at hgt; have := hpref m hgt; rw [hxm, hym] at this
        exact absurd this (by decide)
      · by_contra hlt; push Not at hlt; exact hdiff (h1 _ hlt).1
    have hn_eq : lcpLen y z = n := by
      have hne : y ≠ z := fun h => by rw [h] at hyn; rw [hyn] at hzn; exact absurd hzn (by decide)
      obtain ⟨hpref, hdiff⟩ := lcpLen_spec hne
      apply le_antisymm
      · by_contra hgt; push Not at hgt; have := hpref n hgt; rw [hyn, hzn] at this
        exact absurd this (by decide)
      · by_contra hlt; push Not at hlt
        rcases lt_trichotomy (lcpLen y z) m with hlt' | heq' | hgt'
        · exact hdiff (h1 _ hlt').2
        · rw [heq'] at hdiff; exact hdiff (by rw [hym, hzm])
        · exact hdiff (h2 _ hgt' hlt)
    exact ⟨hxy, hyz, by rw [hm_eq, hn_eq]; exact hmn⟩

private theorem ternaryOrderedE2_iff (x y z : ωSequence (Fin 2)) :
    ternaryOrderedE2 x y z ↔
      ∃ m n : ℕ, m < n ∧
        (∀ i < m, x i = y i ∧ y i = z i) ∧
        (x m = 0 ∧ y m = 0 ∧ z m = 1) ∧
        (∀ i, m < i → i < n → x i = y i) ∧
        (x n = 0 ∧ y n = 1) := by
  constructor
  · rintro ⟨hxy, hyz, hlcp⟩
    have hxy_ne : x ≠ y := fun h => by
      rw [omegaLexLT_iff] at hxy; obtain ⟨n, _, hlt⟩ := hxy; rw [h] at hlt; exact lt_irrefl _ hlt
    have hyz_ne : y ≠ z := fun h => by
      rw [omegaLexLT_iff] at hyz; obtain ⟨n, _, hlt⟩ := hyz; rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨hpxy, _⟩ := lcpLen_spec hxy_ne
    obtain ⟨hpyz, _⟩ := lcpLen_spec hyz_ne
    obtain ⟨hxn, hyn⟩ := lcpLen_lt_of_omegaLexLT hxy
    obtain ⟨hym, hzm⟩ := lcpLen_lt_of_omegaLexLT hyz
    refine ⟨lcpLen y z, lcpLen x y, hlcp,
      fun i hi => ⟨hpxy i (lt_trans hi hlcp), hpyz i hi⟩,
      ⟨(hpxy _ hlcp).trans hym, hym, hzm⟩,
      fun i _ hi2 => hpxy i hi2, ⟨hxn, hyn⟩⟩
  · rintro ⟨m, n, hmn, h1, ⟨hxm, hym, hzm⟩, h2, ⟨hxn, hyn⟩⟩
    have hxy : omegaLexLT x y := by
      rw [omegaLexLT_iff]
      refine ⟨n, fun i hi => ?_, by rw [hxn, hyn]; decide⟩
      rcases lt_trichotomy i m with hlt | rfl | hgt
      · exact (h1 i hlt).1
      · rw [hxm, hym]
      · exact h2 i hgt hi
    have hyz : omegaLexLT y z := by
      rw [omegaLexLT_iff]
      exact ⟨m, fun i hi => (h1 i hi).2, by rw [hym, hzm]; decide⟩
    have hm_eq : lcpLen y z = m := by
      have hne : y ≠ z := fun h => by rw [h] at hym; rw [hym] at hzm; exact absurd hzm (by decide)
      obtain ⟨hpref, hdiff⟩ := lcpLen_spec hne
      apply le_antisymm
      · by_contra hgt; push Not at hgt; have := hpref m hgt; rw [hym, hzm] at this
        exact absurd this (by decide)
      · by_contra hlt; push Not at hlt; exact hdiff (h1 _ hlt).2
    have hn_eq : lcpLen x y = n := by
      have hne : x ≠ y := fun h => by rw [h] at hxn; rw [hxn] at hyn; exact absurd hyn (by decide)
      obtain ⟨hpref, hdiff⟩ := lcpLen_spec hne
      apply le_antisymm
      · by_contra hgt; push Not at hgt; have := hpref n hgt; rw [hxn, hyn] at this
        exact absurd this (by decide)
      · by_contra hlt; push Not at hlt
        rcases lt_trichotomy (lcpLen x y) m with hlt' | heq' | hgt'
        · exact hdiff (h1 _ hlt').1
        · rw [heq'] at hdiff; exact hdiff (by rw [hxm, hym])
        · exact hdiff (h2 _ hgt' hlt)
    exact ⟨hxy, hyz, by rw [hm_eq, hn_eq]; exact hmn⟩

/-- Generic 3-state Büchi recognizer for a 2-transition pattern `(stay₀, jump₀₁, stay₁, jump₁₂)`. -/
private theorem isRegular_three_stage {A : Type} (stay₀ jump₀₁ stay₁ jump₁₂ : A → Prop) :
    (ωLanguage.ofSet { w : ωSequence A |
      ∃ m n : ℕ, m < n ∧
        (∀ i < m, stay₀ (w i)) ∧ jump₀₁ (w m) ∧
        (∀ i, m < i → i < n → stay₁ (w i)) ∧ jump₁₂ (w n) }).IsRegular := by
  let na : NA.Buchi (Fin 3) A :=
    { Tr := fun s a t =>
        if s = 0 ∧ t = 0 then stay₀ a
        else if s = 0 ∧ t = 1 then jump₀₁ a
        else if s = 1 ∧ t = 1 then stay₁ a
        else if s = 1 ∧ t = 2 then jump₁₂ a
        else if s = 2 ∧ t = 2 then True
        else False
      start := {0}
      accept := {2} }
  refine ⟨Fin 3, inferInstance, na, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  change (∃ ss, na.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept) ↔ _
  constructor
  · rintro ⟨ss, ⟨h0, htr⟩, hacc⟩
    have hfin3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := fun s => by
      have hs := s.2
      by_cases h0' : s.1 = 0
      · left; exact Fin.ext h0'
      · by_cases h1' : s.1 = 1
        · right; left; exact Fin.ext h1'
        · right; right; exact Fin.ext (by omega)
    have hmono : ∀ i, ss i ≤ ss (i + 1) := fun i => by
      have h := htr i
      rcases hfin3 (ss i) with h1 | h1 | h1 <;> rcases hfin3 (ss (i + 1)) with h2 | h2 | h2 <;>
        simp_all [na]
    have hex2 : ∃ k, ss k = 2 := by
      obtain ⟨k, _, hk⟩ := Filter.frequently_atTop.mp hacc 0; exact ⟨k, hk⟩
    classical
    let k₂ := Nat.find hex2
    have hk₂ : ss k₂ = 2 := Nat.find_spec hex2
    have hk₂_pos : 0 < k₂ := by
      by_contra h; have : k₂ = 0 := by omega
      rw [this] at hk₂; rw [show ss 0 = 0 from h0] at hk₂; exact absurd hk₂ (by decide)
    have hprev2 : ss (k₂ - 1) = 1 := by
      have h := htr (k₂ - 1)
      rw [Nat.sub_add_cancel hk₂_pos, hk₂] at h
      have hne2 : ss (k₂ - 1) ≠ 2 := Nat.find_min hex2 (by omega)
      rcases hfin3 (ss (k₂ - 1)) with h1 | h1 | h1 <;> simp_all [na]
    have hex1 : ∃ k, ss k = 1 := ⟨k₂ - 1, hprev2⟩
    let k₁ := Nat.find hex1
    have hk₁ : ss k₁ = 1 := Nat.find_spec hex1
    have hk₁_le : k₁ ≤ k₂ - 1 := Nat.find_min' hex1 hprev2
    have hk₁_pos : 0 < k₁ := by
      by_contra h; have : k₁ = 0 := by omega
      rw [this] at hk₁; rw [show ss 0 = 0 from h0] at hk₁; exact absurd hk₁ (by decide)
    have hss_mono : Monotone ss := monotone_nat_of_le_succ hmono
    have hss0 : ∀ i < k₁, ss i = 0 := fun i hi => by
      have hle : ss i ≤ 1 := hk₁ ▸ hss_mono hi.le
      have hne1 : ss i ≠ 1 := Nat.find_min hex1 hi
      rcases hfin3 (ss i) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 hne1
      · rw [h1] at hle; exact absurd hle (by decide)
    have hss1 : ∀ i, k₁ ≤ i → i < k₂ → ss i = 1 := fun i h1 h2 => by
      have hge : 1 ≤ ss i := hk₁ ▸ hss_mono h1
      have hne2 : ss i ≠ 2 := Nat.find_min hex2 h2
      rcases hfin3 (ss i) with h3 | h3 | h3
      · rw [h3] at hge; exact absurd hge (by decide)
      · exact h3
      · exact absurd h3 hne2
    refine ⟨k₁ - 1, k₂ - 1, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h := htr i
      rw [hss0 i (by omega), hss0 (i + 1) (by omega)] at h
      simpa [na] using h
    · have h := htr (k₁ - 1)
      rw [hss0 (k₁ - 1) (by omega), Nat.sub_add_cancel hk₁_pos, hk₁] at h
      simpa [na] using h
    · intro i hi1 hi2
      have h := htr i
      rw [hss1 i (by omega) (by omega), hss1 (i + 1) (by omega) (by omega)] at h
      simpa [na] using h
    · have h := htr (k₂ - 1)
      rw [hprev2, Nat.sub_add_cancel hk₂_pos, hk₂] at h
      simpa [na] using h
  · rintro ⟨m, n, hmn, h1, h2, h3, h4⟩
    let ss : ωSequence (Fin 3) := ωSequence.mk fun i =>
      if i ≤ m then 0 else if i ≤ n then 1 else 2
    refine ⟨ss, ⟨by simp [na, ss], fun i => ?_⟩, ?_⟩
    · change (if ss i = 0 ∧ ss (i + 1) = 0 then stay₀ (w i)
        else if ss i = 0 ∧ ss (i + 1) = 1 then jump₀₁ (w i)
        else if ss i = 1 ∧ ss (i + 1) = 1 then stay₁ (w i)
        else if ss i = 1 ∧ ss (i + 1) = 2 then jump₁₂ (w i)
        else if ss i = 2 ∧ ss (i + 1) = 2 then True
        else False)
      by_cases hi1 : i < m
      · have hs1 : ss i = 0 := by simp [ss, hi1.le]
        have hs2 : ss (i + 1) = 0 := by simp [ss, show i + 1 ≤ m by omega]
        rw [hs1, hs2]; simpa using h1 i hi1
      · by_cases hi2 : i = m
        · subst hi2
          have hs1 : ss i = 0 := by simp [ss]
          have hs2 : ss (i + 1) = 1 := by
            simp [ss, show ¬ (i + 1 ≤ i) by omega, show i + 1 ≤ n by omega]
          rw [hs1, hs2]; simpa using h2
        · by_cases hi3 : i < n
          · have hs1 : ss i = 1 := by simp [ss, show ¬ (i ≤ m) by omega, hi3.le]
            have hs2 : ss (i + 1) = 1 := by
              simp [ss, show ¬ (i + 1 ≤ m) by omega, show i + 1 ≤ n by omega]
            rw [hs1, hs2]; simpa using h3 i (by omega) hi3
          · by_cases hi4 : i = n
            · subst hi4
              have hs1 : ss i = 1 := by simp [ss, show ¬ (i ≤ m) by omega]
              have hs2 : ss (i + 1) = 2 := by
                simp [ss, show ¬ (i + 1 ≤ m) by omega, show ¬ (i + 1 ≤ i) by omega]
              rw [hs1, hs2]; simpa using h4
            · have hs1 : ss i = 2 := by
                simp [ss, show ¬ (i ≤ m) by omega, show ¬ (i ≤ n) by omega]
              have hs2 : ss (i + 1) = 2 := by
                simp [ss, show ¬ (i + 1 ≤ m) by omega, show ¬ (i + 1 ≤ n) by omega]
              rw [hs1, hs2]; simp
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N (n + 1), le_max_left _ _, ?_⟩
      have hge : n + 1 ≤ max N (n + 1) := le_max_right _ _
      change ss (max N (n + 1)) = 2
      simp [ss, show ¬ (max N (n + 1) ≤ m) by omega, show ¬ (max N (n + 1) ≤ n) by omega]

/-- Any infinite set `H ⊆ {0, 1}^ω` that is `E₁`-homogeneous or `E₂`-homogeneous in the
Section 3.2 ternary partition is countable (`main.tex:850-878`). -/
private theorem ternary_hom_countable (H : Set (ωSequence (Fin 2)))
    (hhom : (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, omegaLexLT x y → omegaLexLT y z →
        lcpLen x y < lcpLen y z) ∨
      (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, omegaLexLT x y → omegaLexLT y z →
        lcpLen y z < lcpLen x y)) :
    H.Countable := by
  classical
  let splits : List (Fin 2) → Prop := fun u =>
    (∃ x ∈ H, x.take u.length = u ∧ x u.length = 0) ∧
    (∃ y ∈ H, y.take u.length = u ∧ y u.length = 1)
  have htake_eq : ∀ (x y : ωSequence (Fin 2)) (n : ℕ),
      x.take n = y.take n ↔ ∀ i < n, x i = y i := fun x y n => by
    constructor
    · intro h i hi
      have hget := congrArg (fun l => l[i]?) h
      rw [List.getElem?_eq_getElem (by simp [ωSequence.length_take, hi]),
        List.getElem?_eq_getElem (by simp [ωSequence.length_take, hi])] at hget
      have hv := Option.some.inj hget
      have h1 : (x.take n)[i]'(by simp [ωSequence.length_take, hi]) = x i := by
        change (x.extract 0 n)[i]'(by simp [ωSequence.length_extract, hi]) = x i
        rw [ωSequence.get_extract (by omega), Nat.zero_add]
      have h2 : (y.take n)[i]'(by simp [ωSequence.length_take, hi]) = y i := by
        change (y.extract 0 n)[i]'(by simp [ωSequence.length_extract, hi]) = y i
        rw [ωSequence.get_extract (by omega), Nat.zero_add]
      rwa [h1, h2] at hv
    · intro hall
      apply List.ext_getElem
      · simp [ωSequence.length_take]
      · intro i hi1 hi2
        rw [ωSequence.length_take] at hi1
        have h1 : (x.take n)[i]'(by simp [ωSequence.length_take, hi1]) = x i := by
          change (x.extract 0 n)[i]'(by simp [ωSequence.length_extract, hi1]) = x i
          rw [ωSequence.get_extract (by omega), Nat.zero_add]
        have h2 : (y.take n)[i]'(by simp [ωSequence.length_take, hi1]) = y i := by
          change (y.extract 0 n)[i]'(by simp [ωSequence.length_extract, hi1]) = y i
          rw [ωSequence.get_extract (by omega), Nat.zero_add]
        rw [h1, h2]; exact hall i hi1
  -- Unified proof parameterized by which branch (`b : Fin 2`) is a singleton at every split
  have hcount_of_subsing : ∀ (b : Fin 2),
      (∀ u : List (Fin 2), splits u →
        { x ∈ H | x.take u.length = u ∧ x u.length = b }.Subsingleton) →
      H.Countable := by
    intro b hsub
    let B : Set (ωSequence (Fin 2)) := { x ∈ H | ∃ n, splits (x.take n) ∧ x n = b }
    have hB_count : B.Countable := by
      let f : B → List (Fin 2) := fun x => x.1.take x.2.2.choose
      have hf_inj : Function.Injective f := by
        intro x₁ x₂ hEq
        have hsp : splits (f x₁) := x₁.2.2.choose_spec.1
        have hlen1 : (f x₁).length = x₁.2.2.choose := by simp [f, ωSequence.length_take]
        have hlen2 : (f x₁).length = x₂.2.2.choose := by
          rw [hEq]; simp [f, ωSequence.length_take]
        have hx₁ : x₁.1 ∈ { z ∈ H | z.take (f x₁).length = f x₁ ∧ z (f x₁).length = b } :=
          ⟨x₁.2.1, by rw [hlen1], by rw [hlen1]; exact x₁.2.2.choose_spec.2⟩
        have hx₂ : x₂.1 ∈ { z ∈ H | z.take (f x₁).length = f x₁ ∧ z (f x₁).length = b } :=
          ⟨x₂.2.1, by rw [hlen2]; exact hEq.symm, by rw [hlen2]; exact x₂.2.2.choose_spec.2⟩
        exact Subtype.ext (hsub (f x₁) hsp hx₁ hx₂)
      exact Set.countable_coe_iff.mp (Function.Injective.countable hf_inj)
    have hrem_sub : (H \ B).Subsingleton := by
      intro x hx y hy
      by_contra hne
      obtain ⟨hpref, hdiff⟩ := lcpLen_spec hne
      set n := lcpLen x y
      have htake_xy : x.take n = y.take n := (htake_eq x y n).mpr hpref
      have hlen_n : (x.take n).length = n := by simp [ωSequence.length_take]
      rcases fin2_cases (x n) with hxn | hxn <;> rcases fin2_cases (y n) with hyn | hyn
      · exact hdiff (hxn.trans hyn.symm)
      · have hsp : splits (x.take n) :=
          ⟨⟨x, hx.1, by rw [hlen_n], by rw [hlen_n]; exact hxn⟩,
           ⟨y, hy.1, by rw [hlen_n]; exact htake_xy.symm, by rw [hlen_n]; exact hyn⟩⟩
        rcases fin2_cases b with rfl | rfl
        · exact hx.2 ⟨hx.1, n, hsp, hxn⟩
        · exact hy.2 ⟨hy.1, n, htake_xy ▸ hsp, hyn⟩
      · have hsp : splits (x.take n) :=
          ⟨⟨y, hy.1, by rw [hlen_n]; exact htake_xy.symm, by rw [hlen_n]; exact hyn⟩,
           ⟨x, hx.1, by rw [hlen_n], by rw [hlen_n]; exact hxn⟩⟩
        rcases fin2_cases b with rfl | rfl
        · exact hy.2 ⟨hy.1, n, htake_xy ▸ hsp, hyn⟩
        · exact hx.2 ⟨hx.1, n, hsp, hxn⟩
      · exact hdiff (hxn.trans hyn.symm)
    have hEq : H = B ∪ (H \ B) := by
      ext x; by_cases hx : x ∈ B
      · exact ⟨fun _ => Or.inl hx, fun _ => hx.1⟩
      · simp only [Set.mem_union, Set.mem_sdiff, hx, false_or, not_false_eq_true, and_true]
    rw [hEq]
    exact hB_count.union hrem_sub.countable
  rcases hhom with h1 | h2
  · apply hcount_of_subsing 0
    intro u ⟨_, ⟨z, hzH, hzu, hz1⟩⟩ x ⟨hxH, hxu, hx0⟩ y ⟨hyH, hyu, hy0⟩
    by_contra hne
    wlog hxy : omegaLexLT x y generalizing x y
    · have hyx : omegaLexLT y x := by
        have hlt_or := lt_or_gt_of_ne (show OmegaLex.mk x ≠ OmegaLex.mk y from
          fun h => hne (congrArg OmegaLex.val h))
        rcases hlt_or with h | h
        · exact absurd (omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h)) hxy
        · exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h)
      exact this hyH hyu hy0 hxH hxu hx0 (Ne.symm hne) hyx
    have hyz : omegaLexLT y z := by
      rw [omegaLexLT_iff]
      refine ⟨u.length, (htake_eq y z u.length).mp (hyu.trans hzu.symm), ?_⟩
      rw [hy0, hz1]; decide
    have hlt_lcp := h1 x hxH y hyH z hzH hxy hyz
    have hle_xy : u.length + 1 ≤ lcpLen x y := by
      obtain ⟨_, hdiff⟩ := lcpLen_spec hne
      by_contra hlt; push Not at hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl | heq
      · exact hdiff ((htake_eq x y u.length).mp (hxu.trans hyu.symm) _ hl)
      · rw [heq] at hdiff; exact hdiff (hx0.trans hy0.symm)
    have hle_yz : lcpLen y z ≤ u.length := by
      have hyz_ne : y ≠ z :=
        fun h => by rw [h] at hy0; rw [hy0] at hz1; exact absurd hz1 (by decide)
      obtain ⟨hpref, _⟩ := lcpLen_spec hyz_ne
      by_contra hgt; push Not at hgt
      have := hpref u.length hgt; rw [hy0, hz1] at this; exact absurd this (by decide)
    omega
  · apply hcount_of_subsing 1
    intro u ⟨⟨x, hxH, hxu, hx0⟩, _⟩ y ⟨hyH, hyu, hy1⟩ z ⟨hzH, hzu, hz1⟩
    by_contra hne
    wlog hyz : omegaLexLT y z generalizing y z
    · have hzy : omegaLexLT z y := by
        have hlt_or := lt_or_gt_of_ne (show OmegaLex.mk y ≠ OmegaLex.mk z from
          fun h => hne (congrArg OmegaLex.val h))
        rcases hlt_or with h | h
        · exact absurd (omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h)) hyz
        · exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp h)
      exact this hzH hzu hz1 hyH hyu hy1 (Ne.symm hne) hzy
    have hxy : omegaLexLT x y := by
      rw [omegaLexLT_iff]
      refine ⟨u.length, (htake_eq x y u.length).mp (hxu.trans hyu.symm), ?_⟩
      rw [hx0, hy1]; decide
    have hlt_lcp := h2 x hxH y hyH z hzH hxy hyz
    have hle_yz : u.length + 1 ≤ lcpLen y z := by
      obtain ⟨_, hdiff⟩ := lcpLen_spec hne
      by_contra hlt; push Not at hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl | heq
      · exact hdiff ((htake_eq y z u.length).mp (hyu.trans hzu.symm) _ hl)
      · rw [heq] at hdiff; exact hdiff (hy1.trans hz1.symm)
    have hle_xy : lcpLen x y ≤ u.length := by
      have hxy_ne : x ≠ y :=
        fun h => by rw [h] at hx0; rw [hx0] at hy1; exact absurd hy1 (by decide)
      obtain ⟨hpref, _⟩ := lcpLen_spec hxy_ne
      by_contra hgt; push Not at hgt
      have := hpref u.length hgt; rw [hx0, hy1] at this; exact absurd this (by decide)
    omega

/-- Helper: removing elements without `m` strictly greater elements in a linear order removes at
most finitely many elements. -/
private theorem finite_compl_has_larger' {α : Type*} [LinearOrder α] (W : Set α) (m : ℕ) :
    (W \ { x ∈ W | ∃ T : Finset α, T.card = m ∧ (↑T : Set α) ⊆ W ∧ ∀ y ∈ T, x < y }).Finite := by
  classical
  set B : Set α := W \ { x ∈ W | ∃ T : Finset α, T.card = m ∧ (↑T : Set α) ⊆ W ∧ ∀ y ∈ T, x < y }
  by_contra hinf
  have hinf' : B.Infinite := hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq (m + 1)
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let x := S.min' hS_ne
  have hx_S : x ∈ S := Finset.min'_mem S hS_ne
  have hx_B : x ∈ B := hS_sub hx_S
  let T := S.erase x
  have hT_card : T.card = m := by rw [Finset.card_erase_of_mem hx_S, hS_card]; omega
  have hT_sub : (↑T : Set α) ⊆ W := fun y hy => (hS_sub (Finset.mem_erase.mp hy).2).1
  have hT_gt : ∀ y ∈ T, x < y := fun y hy =>
    lt_of_le_of_ne (Finset.min'_le S y (Finset.mem_erase.mp hy).2)
      (Ne.symm (Finset.mem_erase.mp hy).1)
  exact hx_B.2 ⟨hx_B.1, T, hT_card, hT_sub, hT_gt⟩

/-- Helper: `#{0, 1}^ω = 𝔠`. -/
theorem mk_omegaSequence_fin2 : #(ωSequence (Fin 2)) = 𝔠 := by
  have heq : #(ωSequence (Fin 2)) = #(ℕ → Fin 2) :=
    Cardinal.mk_congr ⟨fun x => x.get, ωSequence.mk, fun _ => rfl, fun _ => rfl⟩
  rw [heq, Cardinal.mk_arrow, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.mk_denumerable]
  simp [Cardinal.two_power_aleph0]

/-- Strictly lexicographically monotone bijections `Fin k ≃ s` are unique. -/
theorem fin_strictMono_bijective_unique {Γ : Type*} [LinearOrder Γ] {k : ℕ}
    {s : Finset (ωSequence Γ)} (e₁ e₂ : Fin k ≃ s)
    (h₁ : ∀ a b : Fin k, a < b → omegaLexLT (e₁ a).1 (e₁ b).1)
    (h₂ : ∀ a b : Fin k, a < b → omegaLexLT (e₂ a).1 (e₂ b).1) :
    e₁ = e₂ := by
  have hlt₁ : ∀ a b : Fin k, a < b → OmegaLex.mk (e₁ a).1 < OmegaLex.mk (e₁ b).1 :=
    fun a b hab => OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (h₁ a b hab))
  have hlt₂ : ∀ a b : Fin k, a < b → OmegaLex.mk (e₂ a).1 < OmegaLex.mk (e₂ b).1 :=
    fun a b hab => OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (h₂ a b hab))
  have hval : ∀ n (hn : n < k), e₁ ⟨n, hn⟩ = e₂ ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let i : Fin k := ⟨n, hn⟩
      let j₁ : Fin k := e₂.symm (e₁ i)
      let j₂ : Fin k := e₁.symm (e₂ i)
      have hj₁_ge : i ≤ j₁ := by
        by_contra hlt; push Not at hlt
        have heq := ih j₁.1 hlt j₁.2
        have h' : e₁ j₁ = e₁ i := by rw [heq]; exact e₂.apply_symm_apply (e₁ i)
        exact ne_of_lt hlt (e₁.injective h')
      have hj₂_ge : i ≤ j₂ := by
        by_contra hlt; push Not at hlt
        have heq := ih j₂.1 hlt j₂.2
        have h' : e₂ j₂ = e₂ i := by rw [← heq]; exact e₁.apply_symm_apply (e₂ i)
        exact ne_of_lt hlt (e₂.injective h')
      have hle1 : OmegaLex.mk (e₂ i).1 ≤ OmegaLex.mk (e₁ i).1 := by
        rcases eq_or_lt_of_le hj₁_ge with heq | hlt
        · have heq' : e₂ i = e₁ i := (congrArg e₂ heq).trans (e₂.apply_symm_apply (e₁ i))
          rw [heq']
        · have h := hlt₂ i j₁ hlt; rw [e₂.apply_symm_apply] at h; exact le_of_lt h
      have hle2 : OmegaLex.mk (e₁ i).1 ≤ OmegaLex.mk (e₂ i).1 := by
        rcases eq_or_lt_of_le hj₂_ge with heq | hlt
        · have heq' : e₁ i = e₂ i := (congrArg e₁ heq).trans (e₁.apply_symm_apply (e₂ i))
          rw [heq']
        · have h := hlt₁ i j₂ hlt; rw [e₁.apply_symm_apply] at h; exact le_of_lt h
      exact Subtype.ext (congrArg OmegaLex.val (le_antisymm hle2 hle1))
  exact Equiv.ext fun i => hval i.1 i.2

/-- Every `k`-element finite set of `ω`-words has a strictly lex-increasing enumeration. -/
theorem exists_omegaLex_sorted_equiv {Γ : Type*} [LinearOrder Γ] {k : ℕ}
    (s : Finset (ωSequence Γ)) (hs : s.card = k) :
    ∃ e : Fin k ≃ s, ∀ a b : Fin k, a < b → omegaLexLT (e a).1 (e b).1 := by
  classical
  let s' : Finset (OmegaLex Γ) := s.image OmegaLex.mk
  have hs' : s'.card = k := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg OmegaLex.val h), hs]
  let iso : Fin k ≃o s' := s'.orderIsoOfFin hs'
  let e : Fin k ≃ s :=
    { toFun := fun t => ⟨(iso t).1.val, by
        obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (iso t).2
        exact congrArg OmegaLex.val hEq ▸ hx⟩
      invFun := fun a => iso.symm ⟨OmegaLex.mk a.1, Finset.mem_image_of_mem _ a.2⟩
      left_inv := fun t => by
        have h : (⟨OmegaLex.mk (iso t).1.val,
            Finset.mem_image_of_mem _ (by
              obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (iso t).2
              exact congrArg OmegaLex.val hEq ▸ hx)⟩ : s') = iso t := by
          apply Subtype.ext; cases (iso t).1; rfl
        simp [h]
      right_inv := fun a => by simp }
  exact ⟨e, fun a b hab => omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (iso.strictMono hab))⟩

/-- Theorem `T-S2` (`main.tex:880-907`):
For all `k ≥ 3`, `ℓ ≥ 2`, and `λ > ℵ₀`, we have `(𝔠, ωiA) ↛ (λ, ωLANG)^k_ℓ`. -/
theorem theorem_sierpinski_hypergraph {k ℓ : ℕ} (hk : 3 ≤ k) (hℓ : 2 ≤ ℓ)
    {μ : Cardinal.{0}} (hμ : ℵ₀ < μ) :
    ¬ InjOmegaAutoPartitionArrow 𝔠 μ (fun _ _ _ _ => True) k ℓ := by
  classical
  intro harrow
  rw [injOmegaAutoPartitionArrow_iff] at harrow
  -- Build the `(k, ℓ)`-partition on `ωSequence (Fin 2)` induced by the 3 lex-least elements
  let V := ωSequence (Fin 2)
  let least3 : Finset V → Prop := fun s =>
    ∃ (e : Fin k ≃ s),
      (∀ i j : Fin k, i < j → omegaLexLT (e i).1 (e j).1) ∧
      ternaryOrderedE1 (e ⟨0, by omega⟩).1 (e ⟨1, by omega⟩).1 (e ⟨2, by omega⟩).1
  let c : Finset V → Fin ℓ := fun s =>
    if least3 s then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let G : Partition V k ℓ := Partition.ofColoring c
  have hG_edges : ∀ (i : Fin ℓ) (s : Finset V), s ∈ G.edges i ↔ s.card = k ∧ c s = i :=
    fun i s => Partition.mem_ofColoring_edges c i s
  -- Show `(⊤, id)` is an injective `ω`-automatic presentation of `G`
  have hedge_auto : ∀ i : Fin ℓ,
      IsOmegaAutomaticRel
        { xs : Fin k → V | (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
          ∃ s ∈ G.edges i, (↑s : Set V) = Set.range xs } := by
    intro i
    by_cases hi2 : 2 ≤ i.1
    · -- `G.edges i = ∅` for `i ≥ 2`
      rw [isOmegaAutomaticRel_iff]
      have hempty : convolve '' { xs : Fin k → V | (∀ j, xs j ∈ (⊤ : ωLanguage (Fin 2))) ∧
          ∃ s ∈ G.edges i, (↑s : Set V) = Set.range xs } = ∅ := by
        ext z; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro xs ⟨_, s, hs, _⟩ _
        have hc := ((hG_edges i s).mp hs).2
        dsimp only [c] at hc
        split_ifs at hc <;> (have := congrArg Fin.val hc; dsimp at this; omega)
      rw [hempty]
      exact ωLanguage.IsRegular.bot
    · -- `i = 0` or `i = 1`: finite union over `σ : Equiv.Perm (Fin k)` of strictly lex-ordered
      -- tuples whose first 3 elements satisfy `ternaryOrderedE1` (for `i = 0`) or `E2` (for `i =
      -- 1`)
      have hord_reg : ∀ (isE1 : Bool) (σ : Equiv.Perm (Fin k)),
          (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            (∀ j : Fin (k - 1),
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩))) ∧
            (if isE1 then
              ternaryOrderedE1 (unconvolve z (σ ⟨0, by omega⟩))
                (unconvolve z (σ ⟨1, by omega⟩)) (unconvolve z (σ ⟨2, by omega⟩))
            else
              ternaryOrderedE2 (unconvolve z (σ ⟨0, by omega⟩))
                (unconvolve z (σ ⟨1, by omega⟩)) (unconvolve z (σ ⟨2,
                  by omega⟩))) }).IsRegular := by
        intro isE1 σ
        have hlex_j : ∀ j : Fin (k - 1),
            (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) }).IsRegular := fun j => by
          let proj : (Fin k → Fin 2) → Fin 2 × Fin 2 :=
            fun a => (a (σ ⟨j.1, by omega⟩), a (σ ⟨j.1 + 1, by omega⟩))
          have hreg := isRegular_preimage proj
            ((isOmegaAutomaticBinRel_iff).mp (omegaLexLT_isOmegaAutomatic (Fin 2)))
          convert hreg using 1
          apply ωLanguage.mem_ext; intro z
          have hunconv : ∀ (z : ωSequence (Fin k → Fin 2)) (idx : Fin k) (t : ℕ),
              unconvolve z idx t = z t idx := fun z idx t => by
            rw [← convolve_apply (unconvolve z) t idx, convolve_unconvolve]
          have hf : (z.map proj).map Prod.fst = unconvolve z (σ ⟨j.1, by omega⟩) := by
            apply ωSequence.ext; intro t
            rw [ωSequence.get_map, ωSequence.get_map, hunconv]
          have hs : (z.map proj).map Prod.snd = unconvolve z (σ ⟨j.1 + 1, by omega⟩) := by
            apply ωSequence.ext; intro t
            rw [ωSequence.get_map, ωSequence.get_map, hunconv]
          change omegaLexLT _ _ ↔ omegaLexLT ((z.map proj).map Prod.fst) ((z.map proj).map Prod.snd)
          rw [hf, hs]
        have hlex_all : (⨅ j ∈ (Set.univ : Set (Fin (k - 1))),
            ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) }).IsRegular := by
          have hfin : (Set.univ : Set (Fin (k - 1))).Finite := Set.finite_univ
          -- Finite intersection of `ω`-regular languages is `ω`-regular via De Morgan
          have hEq : (⨅ j ∈ (Set.univ : Set (Fin (k - 1))),
              ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
                omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                  (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) }) =
              (⨆ j ∈ (Set.univ : Set (Fin (k - 1))),
                (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
                  omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                    (unconvolve z (σ ⟨j.1 + 1, by omega⟩)) })ᶜ)ᶜ := by
            apply ωLanguage.mem_ext; intro z
            simp only [ωLanguage.mem_compl, ωLanguage.mem_iInf, ωLanguage.mem_iSup, not_exists,
              not_not]
          rw [hEq]
          exact isRegular_compl (ωLanguage.IsRegular.iSup fun j _ => isRegular_compl (hlex_j j))
        have htern : (ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            if isE1 then
              ternaryOrderedE1 (unconvolve z (σ ⟨0, by omega⟩))
                (unconvolve z (σ ⟨1, by omega⟩)) (unconvolve z (σ ⟨2, by omega⟩))
            else
              ternaryOrderedE2 (unconvolve z (σ ⟨0, by omega⟩))
                (unconvolve z (σ ⟨1, by omega⟩)) (unconvolve z (σ ⟨2, by omega⟩)) }).IsRegular := by
          let a0 := σ ⟨0, by omega⟩
          let a1 := σ ⟨1, by omega⟩
          let a2 := σ ⟨2, by omega⟩
          have hunconv : ∀ (z : ωSequence (Fin k → Fin 2)) (idx : Fin k) (t : ℕ),
              unconvolve z idx t = z t idx := fun z idx t => by
            rw [← convolve_apply (unconvolve z) t idx, convolve_unconvolve]
          cases isE1
          · convert isRegular_three_stage
              (fun f : Fin k → Fin 2 => f a0 = f a1 ∧ f a1 = f a2)
              (fun f => f a0 = 0 ∧ f a1 = 0 ∧ f a2 = 1)
              (fun f => f a0 = f a1)
              (fun f => f a0 = 0 ∧ f a1 = 1) using 1
            apply ωLanguage.mem_ext; intro z
            change ternaryOrderedE2 (unconvolve z a0) (unconvolve z a1) (unconvolve z a2) ↔ _
            rw [ternaryOrderedE2_iff]
            simp only [hunconv]
            exact Iff.rfl
          · convert isRegular_three_stage
              (fun f : Fin k → Fin 2 => f a0 = f a1 ∧ f a1 = f a2)
              (fun f => f a0 = 0 ∧ f a1 = 1 ∧ f a2 = 1)
              (fun f => f a1 = f a2)
              (fun f => f a1 = 0 ∧ f a2 = 1) using 1
            apply ωLanguage.mem_ext; intro z
            change ternaryOrderedE1 (unconvolve z a0) (unconvolve z a1) (unconvolve z a2) ↔ _
            rw [ternaryOrderedE1_iff]
            simp only [hunconv]
            exact Iff.rfl
        have hinter := hlex_all.inf htern
        convert hinter using 1
        apply ωLanguage.mem_ext; intro z
        simp only [ωLanguage.mem_inf, ωLanguage.mem_iInf, Set.mem_univ, forall_true_left]
        rfl
      have his01 : i.1 = 0 ∨ i.1 = 1 := by omega
      rw [isOmegaAutomaticRel_iff]
      let flag : Bool := decide (i.1 = 0)
      have hreg_u : (⨆ σ ∈ (Set.univ : Set (Equiv.Perm (Fin k))),
          ωLanguage.ofSet { z : ωSequence (Fin k → Fin 2) |
            (∀ j : Fin (k - 1),
              omegaLexLT (unconvolve z (σ ⟨j.1, by omega⟩))
                (unconvolve z (σ ⟨j.1 + 1, by omega⟩))) ∧
            (if flag then
              ternaryOrderedE1 (unconvolve z (σ ⟨0, by omega⟩))
                (unconvolve z (σ ⟨1, by omega⟩)) (unconvolve z (σ ⟨2, by omega⟩))
            else
              ternaryOrderedE2 (unconvolve z (σ ⟨0, by omega⟩))
                (unconvolve z (σ ⟨1, by omega⟩)) (unconvolve z (σ ⟨2, by omega⟩))) }).IsRegular :=
        ωLanguage.IsRegular.iSup fun σ _ => hord_reg flag σ
      convert hreg_u using 1
      apply ωLanguage.mem_ext; intro z
      rw [ωLanguage.mem_iSup]
      -- Helper: strict monotonicity of `Fin k → OmegaLex (Fin 2)` from adjacent steps
      have hadj_mono : ∀ (g : Fin k → V),
          (∀ j : Fin (k - 1), omegaLexLT (g ⟨j.1, by omega⟩) (g ⟨j.1 + 1, by omega⟩)) →
          ∀ a b : Fin k, a < b → omegaLexLT (g a) (g b) := by
        intro g hadj a b hab
        have hsm : StrictMono (fun t : Fin k => OmegaLex.mk (g t)) := by
          intro p q hpq
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hpq
          induction d generalizing p q with
          | zero =>
            have hq : q = ⟨p.1 + 1, by omega⟩ := Fin.ext (by omega)
            rw [hq]; exact OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (hadj ⟨p.1, by omega⟩))
          | succ d ih =>
            have hmid : (⟨p.1 + 1, by omega⟩ : Fin k) < q := by
              change p.1 + 1 < q.1; omega
            exact lt_trans (OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp (hadj ⟨p.1, by omega⟩)))
              (ih (p := ⟨p.1 + 1, by omega⟩) (q := q) hmid (by change q.1 = p.1 + 1 + d + 1; omega))
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (hsm hab))
      have hlcp_ne : ∀ x y z : V, omegaLexLT x y → omegaLexLT y z → lcpLen x y ≠ lcpLen y z := by
        intro x y z hxy hyz hEq
        obtain ⟨_, hym⟩ := lcpLen_lt_of_omegaLexLT hxy
        obtain ⟨hym', _⟩ := lcpLen_lt_of_omegaLexLT hyz
        rw [hEq, hym'] at hym; exact absurd hym (by decide)
      constructor
      · rintro ⟨xs, ⟨_, s, hs, hrange⟩, rfl⟩
        obtain ⟨hs_card, hcs⟩ := (hG_edges i s).mp hs
        have hxs_inj : Function.Injective xs := by
          have hcard_rng : (Finset.univ.image xs).card = k := by
            have hcoe : (↑(Finset.univ.image xs) : Set V) = (↑s : Set V) := by
              rw [hrange]; simp
            rw [Finset.coe_injective hcoe, hs_card]
          have hinjOn := Finset.card_image_iff.mp (by rw [hcard_rng, Finset.card_fin])
          intro a b hEq
          exact hinjOn (Finset.mem_univ a) (Finset.mem_univ b) hEq
        -- Sort `Fin k` by `OmegaLex (xs ·)`
        obtain ⟨e, he_mono⟩ := exists_omegaLex_sorted_equiv s hs_card
        have hxs_surj : ∀ a : s, ∃ j : Fin k, xs j = a.1 := fun a => by
          have : a.1 ∈ Set.range xs := hrange ▸ a.2
          exact this
        let σfun : Fin k → Fin k := fun t => (hxs_surj (e t)).choose
        have hσ_spec : ∀ t, xs (σfun t) = (e t).1 := fun t => (hxs_surj (e t)).choose_spec
        have hσ_inj : Function.Injective σfun := fun t₁ t₂ h =>
          e.injective (Subtype.ext (by rw [← hσ_spec t₁, ← hσ_spec t₂, h]))
        let σ : Equiv.Perm (Fin k) :=
          Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
        refine ⟨σ, ?_⟩
        rw [ωLanguage.mem_iSup]
        refine ⟨Set.mem_univ σ, ?_, ?_⟩
        · intro j
          rw [unconvolve_convolve, show σ ⟨j.1, by omega⟩ = σfun ⟨j.1, by omega⟩ from rfl,
            show σ ⟨j.1 + 1, by omega⟩ = σfun ⟨j.1 + 1, by omega⟩ from rfl, hσ_spec, hσ_spec]
          exact he_mono _ _ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
        · have h01 : omegaLexLT (e ⟨0, by omega⟩).1 (e ⟨1, by omega⟩).1 :=
            he_mono _ _ (Fin.mk_lt_mk.mpr (by omega))
          have h12 : omegaLexLT (e ⟨1, by omega⟩).1 (e ⟨2, by omega⟩).1 :=
            he_mono _ _ (Fin.mk_lt_mk.mpr (by omega))
          have hσ0 : unconvolve (convolve xs) (σ ⟨0, by omega⟩) = (e ⟨0, by omega⟩).1 := by
            rw [unconvolve_convolve]; exact hσ_spec _
          have hσ1 : unconvolve (convolve xs) (σ ⟨1, by omega⟩) = (e ⟨1, by omega⟩).1 := by
            rw [unconvolve_convolve]; exact hσ_spec _
          have hσ2 : unconvolve (convolve xs) (σ ⟨2, by omega⟩) = (e ⟨2, by omega⟩).1 := by
            rw [unconvolve_convolve]; exact hσ_spec _
          rw [hσ0, hσ1, hσ2]
          rcases his01 with hi0 | hi1
          · have hfl : flag = true := decide_eq_true hi0
            simp only [hfl, ↓reduceIte]
            by_contra hnot
            have hnot_l3 : ¬ least3 s := by
              rintro ⟨e', he'_mono, hE1'⟩
              have hee' : e' = e := fin_strictMono_bijective_unique e' e he'_mono he_mono
              rw [hee'] at hE1'
              exact hnot hE1'
            simp only [c, hnot_l3, ↓reduceIte] at hcs
            have := congrArg Fin.val hcs; dsimp at this; omega
          · have hfl : flag = false := decide_eq_false (by omega)
            simp only [hfl, Bool.false_eq_true, ↓reduceIte]
            have hnot_l3 : ¬ least3 s := by
              intro hl3
              simp only [c, hl3, ↓reduceIte] at hcs
              have := congrArg Fin.val hcs; dsimp at this; omega
            have hnot_E1 : ¬ ternaryOrderedE1 (e ⟨0, by omega⟩).1 (e ⟨1, by omega⟩).1
                (e ⟨2, by omega⟩).1 := fun h => hnot_l3 ⟨e, he_mono, h⟩
            refine ⟨h01, h12, ?_⟩
            rcases lt_or_gt_of_ne (hlcp_ne _ _ _ h01 h12) with hlt | hgt
            · exact absurd ⟨h01, h12, hlt⟩ hnot_E1
            · exact hgt
      · rintro ⟨σ, hσ⟩
        rw [ωLanguage.mem_iSup] at hσ
        obtain ⟨_, hadj, htern⟩ := hσ
        let xs := unconvolve z
        have hmono : ∀ a b : Fin k, a < b → omegaLexLT (xs (σ a)) (xs (σ b)) :=
          hadj_mono (fun t => xs (σ t)) hadj
        have hxs_inj : Function.Injective xs := by
          intro a b hEq
          by_contra hne
          have hne' : σ.symm a ≠ σ.symm b := fun h => hne (σ.symm.injective h)
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · have h := hmono _ _ hlt; simp only [Equiv.apply_symm_apply, hEq] at h
            rw [omegaLexLT_iff] at h; obtain ⟨n, _, h'⟩ := h; exact lt_irrefl _ h'
          · have h := hmono _ _ hlt; simp only [Equiv.apply_symm_apply, hEq] at h
            rw [omegaLexLT_iff] at h; obtain ⟨n, _, h'⟩ := h; exact lt_irrefl _ h'
        let s : Finset V := Finset.univ.image xs
        have hs_card : s.card = k := by
          rw [Finset.card_image_of_injective _ hxs_inj, Finset.card_fin]
        let e : Fin k ≃ s :=
          Equiv.ofBijective (fun t => ⟨xs (σ t), Finset.mem_image_of_mem xs (Finset.mem_univ _)⟩)
            ⟨fun a b h => σ.injective (hxs_inj (congrArg Subtype.val h)),
             fun ⟨v, hv⟩ => by
               obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
               exact ⟨σ.symm j, Subtype.ext (by simp)⟩⟩
        refine ⟨xs, ⟨fun _ => trivial, s, (hG_edges i s).mpr ⟨hs_card, ?_⟩, ?_⟩,
          convolve_unconvolve z⟩
        · rcases his01 with hi0 | hi1
          · have hfl : flag = true := decide_eq_true hi0
            simp only [hfl, ↓reduceIte] at htern
            have hl3 : least3 s := ⟨e, hmono, htern⟩
            simp only [c, hl3, ↓reduceIte]
            exact Fin.ext hi0.symm
          · have hfl : flag = false := decide_eq_false (by omega)
            simp only [hfl, Bool.false_eq_true, ↓reduceIte] at htern
            have hnot_l3 : ¬ least3 s := by
              rintro ⟨e', he'_mono, hE1'⟩
              have hee' : e' = e := fin_strictMono_bijective_unique e' e he'_mono hmono
              rw [hee'] at hE1'
              exact lt_asymm hE1'.2.2 htern.2.2
            simp only [c, hnot_l3, ↓reduceIte]
            exact Fin.ext hi1.symm
        · ext v; simp [s]
  let P : OmegaAutomaticPresentation (Fin 2) G :=
    ⟨⊤, ωLanguage.IsRegular.top, id, fun v => ⟨v, trivial, rfl⟩,
      by simpa using eq_isOmegaAutomatic (Fin 2), hedge_auto⟩
  obtain ⟨H', _, _, hH'_hom, hH'_card⟩ :=
    harrow V G (Fin 2) P (OmegaAutomaticPresentation.isInjective_iff.mpr fun _ _ _ _ h => h)
      mk_omegaSequence_fin2
  have hH'_unc : ¬ (H'.toSet).Countable := by
    intro hc
    have hle : #(H'.toSet) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hc
    have hEq : id '' H'.toSet = H'.toSet := Set.image_id _
    rw [hEq] at hH'_card
    exact not_lt_of_ge (hH'_card ▸ hle) hμ
  -- Discard the at most `k - 3` lexicographically largest elements of `H'`
  let W : Set (OmegaLex (Fin 2)) := OmegaLex.mk '' H'.toSet
  let W₀ : Set (OmegaLex (Fin 2)) :=
    { x ∈ W | ∃ T : Finset (OmegaLex (Fin 2)), T.card = k - 3 ∧ (↑T : Set _) ⊆ W ∧ ∀ y ∈ T, x < y }
  have hdiff_fin : (W \ W₀).Finite := finite_compl_has_larger' W (k - 3)
  let H : Set V := OmegaLex.val '' W₀
  have hH_unc : ¬ H.Countable := by
    intro hHc
    have hW₀c : W₀.Countable := by
      have hinj : Function.Injective (OmegaLex.val : OmegaLex (Fin 2) → V) :=
        fun _ _ h => congrArg OmegaLex.mk h
      exact (hHc.preimage hinj).mono fun x hx => Set.mem_image_of_mem OmegaLex.val hx
    have hWc : W.Countable := by
      have hEq : W = W₀ ∪ (W \ W₀) := by
        ext x; by_cases hx : x ∈ W₀
        · exact ⟨fun _ => Or.inl hx, fun _ => hx.1⟩
        · simp only [Set.mem_union, Set.mem_sdiff, hx, false_or, not_false_eq_true, and_true]
      rw [hEq]; exact hW₀c.union hdiff_fin.countable
    have hH'c : H'.toSet.Countable := by
      have hEq : H'.toSet = OmegaLex.val '' W := by ext x; simp [W]
      rw [hEq]; exact hWc.image OmegaLex.val
    exact hH'_unc hH'c
  obtain ⟨col, hcol⟩ := Partition.isHomogeneous_iff.mp hH'_hom
  rw [Partition.isHomogeneousFor_iff] at hcol
  -- Every `x <_{lex} y <_{lex} z` in `H` extends to a `k`-set in `H'` with 3 lex-least elements `x,
  -- y, z`
  have hext : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, omegaLexLT x y → omegaLexLT y z →
      ∃ s : Finset V, s.card = k ∧ (↑s : Set V) ⊆ id '' H'.toSet ∧
        (least3 s ↔ lcpLen x y < lcpLen y z) := by
    intro x hx y hy z hz hxy hyz
    obtain ⟨wx, ⟨hxW, _⟩, hwx⟩ := hx
    obtain ⟨wy, ⟨hyW, _⟩, hwy⟩ := hy
    obtain ⟨wz, ⟨hzW, T, hT_card, hT_sub, hT_gt⟩, hwz⟩ := hz
    have hwx_eq : wx = OmegaLex.mk x := by cases wx; exact congrArg OmegaLex.mk hwx
    have hwy_eq : wy = OmegaLex.mk y := by cases wy; exact congrArg OmegaLex.mk hwy
    have hwz_eq : wz = OmegaLex.mk z := by cases wz; exact congrArg OmegaLex.mk hwz
    rw [hwx_eq] at hxW
    rw [hwy_eq] at hyW
    rw [hwz_eq] at hzW hT_gt
    let T' : Finset V := T.image OmegaLex.val
    have hT'_card : T'.card = k - 3 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg OmegaLex.mk h), hT_card]
    have hx_lt_y : OmegaLex.mk x < OmegaLex.mk y := OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp hxy)
    have hy_lt_z : OmegaLex.mk y < OmegaLex.mk z := OmegaLex.lt_iff.mpr (omegaLexLT_iff.mp hyz)
    have hgt_all : ∀ w ∈ T', OmegaLex.mk z < OmegaLex.mk w := by
      intro w hw
      obtain ⟨w', hw'T, rfl⟩ := Finset.mem_image.mp hw
      have hw'_eq : OmegaLex.mk w'.val = w' := by cases w'; rfl
      rw [hw'_eq]
      exact hT_gt w' hw'T
    let s : Finset V := insert x (insert y (insert z T'))
    have hz_not : z ∉ T' := fun h => lt_irrefl _ (hgt_all z h)
    have hy_not : y ∉ insert z T' := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => ne_of_lt hy_lt_z (congrArg OmegaLex.mk h),
        fun h => lt_irrefl _ (lt_trans hy_lt_z (hgt_all y h))⟩
    have hx_not : x ∉ insert y (insert z T') := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => ne_of_lt hx_lt_y (congrArg OmegaLex.mk h),
        fun h => ne_of_lt (lt_trans hx_lt_y hy_lt_z) (congrArg OmegaLex.mk h),
        fun h => lt_irrefl _ (lt_trans (lt_trans hx_lt_y hy_lt_z) (hgt_all x h))⟩
    have hs_card : s.card = k := by
      simp only [s, Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy_not,
        Finset.card_insert_of_notMem hz_not, hT'_card]
      omega
    have hs_sub : (↑s : Set V) ⊆ id '' H'.toSet := by
      intro w hw
      rw [Set.image_id]
      simp only [s, Finset.coe_insert, Set.mem_insert_iff] at hw
      rcases hw with rfl | rfl | rfl | hwT
      · obtain ⟨x', hx', hEq⟩ := hxW
        have h' : x' = w := congrArg OmegaLex.val hEq
        exact h' ▸ hx'
      · obtain ⟨y', hy', hEq⟩ := hyW
        have h' : y' = w := congrArg OmegaLex.val hEq
        exact h' ▸ hy'
      · obtain ⟨z', hz', hEq⟩ := hzW
        have h' : z' = w := congrArg OmegaLex.val hEq
        exact h' ▸ hz'
      · obtain ⟨w', hw'T, rfl⟩ := Finset.mem_image.mp hwT
        obtain ⟨u', hu', hEq⟩ := hT_sub hw'T
        have h' : u' = w'.val := congrArg OmegaLex.val hEq
        exact h' ▸ hu'
    -- The three lex-least elements of `s` are `x, y, z`
    obtain ⟨eT, heT_mono⟩ := exists_omegaLex_sorted_equiv T' hT'_card
    let eFun : Fin k → s := fun t =>
      if h0 : t.1 = 0 then ⟨x, by simp [s]⟩
      else if h1 : t.1 = 1 then ⟨y, by simp [s]⟩
      else if h2 : t.1 = 2 then ⟨z, by simp [s]⟩
      else ⟨(eT ⟨t.1 - 3, by omega⟩).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (eT ⟨t.1 - 3, by omega⟩).2))⟩
    have heFun_mono : ∀ a b : Fin k, a < b → omegaLexLT (eFun a).1 (eFun b).1 := by
      intro a b hab
      have hlt_ab : a.1 < b.1 := hab
      have he0 : ∀ t : Fin k, t.1 = 0 → (eFun t).1 = x := fun t ht => by simp [eFun, ht]
      have he1 : ∀ t : Fin k, t.1 = 1 → (eFun t).1 = y := fun t ht => by simp [eFun, ht]
      have he2 : ∀ t : Fin k, t.1 = 2 → (eFun t).1 = z := fun t ht => by simp [eFun, ht]
      have he3 : ∀ t : Fin k, (ht : 3 ≤ t.1) →
          (eFun t).1 = (eT ⟨t.1 - 3, by omega⟩).1 := fun t ht => by
        have h0 : t.1 ≠ 0 := by omega
        have h1 : t.1 ≠ 1 := by omega
        have h2 : t.1 ≠ 2 := by omega
        simp [eFun, h0, h1, h2]
      have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ 3 ≤ a.1 := by omega
      have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 ∨ 3 ≤ b.1 := by omega
      rcases ha with ha0 | ha1 | ha2 | ha3 <;> rcases hb with hb0 | hb1 | hb2 | hb3
      all_goals try omega
      · rw [he0 a ha0, he1 b hb1]; exact hxy
      · rw [he0 a ha0, he2 b hb2]
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (lt_trans hx_lt_y hy_lt_z))
      · rw [he0 a ha0, he3 b hb3]
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp
          (lt_trans (lt_trans hx_lt_y hy_lt_z) (hgt_all _ (eT _).2)))
      · rw [he1 a ha1, he2 b hb2]; exact hyz
      · rw [he1 a ha1, he3 b hb3]
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (lt_trans hy_lt_z (hgt_all _ (eT _).2)))
      · rw [he2 a ha2, he3 b hb3]
        exact omegaLexLT_iff.mpr (OmegaLex.lt_iff.mp (hgt_all _ (eT _).2))
      · rw [he3 a ha3, he3 b hb3]
        exact heT_mono ⟨a.1 - 3, by omega⟩ ⟨b.1 - 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    have heFun_inj : Function.Injective eFun := fun a b hEq => by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hlt := heFun_mono a b h; rw [hEq, omegaLexLT_iff] at hlt
        obtain ⟨n, _, h'⟩ := hlt; exact lt_irrefl _ h'
      · have hlt := heFun_mono b a h; rw [hEq, omegaLexLT_iff] at hlt
        obtain ⟨n, _, h'⟩ := hlt; exact lt_irrefl _ h'
    let e : Fin k ≃ s := Equiv.ofBijective eFun
      ((Fintype.bijective_iff_injective_and_card eFun).mpr
        ⟨heFun_inj, by rw [Fintype.card_fin, Fintype.card_coe, hs_card]⟩)
    have he0 : (e ⟨0, by omega⟩).1 = x := by simp [e, eFun]
    have he1 : (e ⟨1, by omega⟩).1 = y := by simp [e, eFun]
    have he2 : (e ⟨2, by omega⟩).1 = z := by simp [e, eFun]
    refine ⟨s, hs_card, hs_sub, ?_⟩
    constructor
    · rintro ⟨e', he'_mono, hE1'⟩
      have hee' : e' = e := fin_strictMono_bijective_unique e' e he'_mono heFun_mono
      rw [hee', he0, he1, he2] at hE1'
      exact hE1'.2.2
    · intro hlcp
      exact ⟨e, heFun_mono, by rw [he0, he1, he2]; exact ⟨hxy, hyz, hlcp⟩⟩
  -- Deduce `H` is `E₁`- or `E₂`-homogeneous, contradicting `ternary_hom_countable`
  have hH_hom : (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, omegaLexLT x y → omegaLexLT y z →
      lcpLen x y < lcpLen y z) ∨
      (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, omegaLexLT x y → omegaLexLT y z →
        lcpLen y z < lcpLen x y) := by
    by_cases hcol0 : col.1 = 0
    · left
      intro x hx y hy z hz hxy hyz
      obtain ⟨s, hs_card, hs_sub, hl3⟩ := hext x hx y hy z hz hxy hyz
      have hcs := ((hG_edges col s).mp (hcol s hs_card hs_sub)).2
      rw [← hl3]
      by_contra hnot
      simp only [c, hnot, ↓reduceIte] at hcs
      have := congrArg Fin.val hcs; dsimp at this; omega
    · right
      intro x hx y hy z hz hxy hyz
      obtain ⟨s, hs_card, hs_sub, hl3⟩ := hext x hx y hy z hz hxy hyz
      have hcs := ((hG_edges col s).mp (hcol s hs_card hs_sub)).2
      have hnot_l3 : ¬ least3 s := by
        intro hl; simp only [c, hl, ↓reduceIte] at hcs
        have := congrArg Fin.val hcs; dsimp at this; omega
      have hne_lcp : lcpLen x y ≠ lcpLen y z := by
        intro hEq
        obtain ⟨_, hym⟩ := lcpLen_lt_of_omegaLexLT hxy
        obtain ⟨hym', _⟩ := lcpLen_lt_of_omegaLexLT hyz
        rw [hEq, hym'] at hym; exact absurd hym (by decide)
      rcases lt_or_gt_of_ne hne_lcp with hlt | hgt
      · exact absurd (hl3.mpr hlt) hnot_l3
      · exact hgt
  exact hH_unc (ternary_hom_countable H hH_hom)

/-- Lemma `L-S2` (`main.tex:833-835`):
`(𝔠, ωiA) ↛ (ℵ₁, ωLANG)^3_2`. -/
theorem lemma_sierpinski_ternary :
    ¬ InjOmegaAutoPartitionArrow 𝔠 (Cardinal.aleph 1) (fun _ _ _ _ => True) 3 2 :=
  theorem_sierpinski_hypergraph le_rfl le_rfl (by
    rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one)


end Papers.arxiv_0912_2625
