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

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Cslib.Computability.Languages.RegularLanguage
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.PiLex
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Core Definitions for "Is Ramsey's theorem ω-automatic?"

This module formalizes the definitions from Section 1 of Dietrich Kuske,
*"Is Ramsey's theorem ω-automatic?"* (`arXiv:0912.2625`):

## Main definitions

- `Partition`: a `(k, ℓ)`-partition `(V, E₁, …, E_ℓ)` of the `k`-element subsets of `V`,
  together with `Partition.IsHomogeneousFor`, `Partition.IsHomogeneous`, and the Erdős–Rado
  partition arrow `PartitionArrow`.
- `ultimatelyEqual`, `support`, `OmegaLex`: ultimate equality `∼_e`, binary support `supp(x)`,
  and the lexicographic linear order on `ωSequence Γ`.
- `NonemptyWord`, `OmegaSemigroup`, `freeOmegaSemigroup`, `OmegaSemigroupHom`: finite and free
  `ω`-semigroups and their homomorphisms.
- `convolve`, `convolve₂`, `IsOmegaAutomaticRel`, `IsOmegaAutomaticBinRel`: synchronous
  convolutions and `ω`-automatic relations on `ωSequence Γ`.
- `omegaPow'`, `InLangStar`, `BuchiPDA`, `IsOmegaCF`, `IsCoOmegaCF`, `IsEventuallyRegCF`,
  `IsCoEventuallyRegCF`, `InLambda`: the `ω`-language complexity classes `LANG*`, `ωCF`,
  `co-ωCF`, `ωerCF`, `co-ωerCF`, and `Λ`.
- `OmegaAutomaticPresentation`, `OmegaAutoPartitionArrow`, `InjOmegaAutoPartitionArrow`:
  `(injective)` `ω`-automatic presentations of `(k, ℓ)`-partitions and the corresponding
  partition arrows `(κ, ωA) → (μ, C)^k_ℓ` and `(κ, ωiA) → (μ, C)^k_ℓ`.
- `padConvolve`, `IsAutomaticBinRel`, `AutomaticPartialOrderPresentation`,
  `OmegaAutomaticPartialOrderPresentation`, `IsScattered`: automatic and `ω`-automatic
  presentations of partial and linear orders, and scattered linear orders.
-/

public section

namespace Papers.arxiv_0912_2625

open Cslib Cslib.ωSequence Cslib.ωLanguage Filter Set
open scoped Cardinal

/-! ### Section 1.1: Ramsey-theory -/

/-- A `(k, ℓ)`-partition `G = (V, E₁, …, E_ℓ)` consists of a vertex type `V` and a partition
of the `k`-element subsets of `V` into `ℓ` (possibly empty) sets. -/
@[ext]
structure Partition (V : Type*) (k ℓ : ℕ) where
  /-- The `ℓ` color classes of `k`-element subsets of `V`. -/
  edges : Fin ℓ → Set (Finset V)
  /-- Every edge in every color class has cardinality `k`. -/
  card_eq : ∀ i s, s ∈ edges i → s.card = k
  /-- Distinct color classes are disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (edges i) (edges j)
  /-- Every `k`-element subset of `V` lies in some color class. -/
  covers : ∀ s : Finset V, s.card = k → ∃ i, s ∈ edges i

namespace Partition

variable {V : Type*} {k ℓ : ℕ}

/-- A subset `W ⊆ V` is `E_i`-homogeneous in `G` if every `k`-element subset of `W` belongs
to `G.edges i`. -/
def IsHomogeneousFor (G : Partition V k ℓ) (i : Fin ℓ) (W : Set V) : Prop :=
  ∀ s : Finset V, s.card = k → (↑s : Set V) ⊆ W → s ∈ G.edges i

theorem isHomogeneousFor_iff {G : Partition V k ℓ} {i : Fin ℓ} {W : Set V} :
    G.IsHomogeneousFor i W ↔
      ∀ s : Finset V, s.card = k → (↑s : Set V) ⊆ W → s ∈ G.edges i :=
  Iff.rfl

/-- A subset `W ⊆ V` is homogeneous in `G` if it is `E_i`-homogeneous for some `i : Fin ℓ`. -/
def IsHomogeneous (G : Partition V k ℓ) (W : Set V) : Prop :=
  ∃ i : Fin ℓ, G.IsHomogeneousFor i W

theorem isHomogeneous_iff {G : Partition V k ℓ} {W : Set V} :
    G.IsHomogeneous W ↔ ∃ i : Fin ℓ, G.IsHomogeneousFor i W :=
  Iff.rfl

/-- A subset of an `E_i`-homogeneous set is `E_i`-homogeneous. -/
theorem IsHomogeneousFor.mono {G : Partition V k ℓ} {i : Fin ℓ} {W₁ W₂ : Set V}
    (h : G.IsHomogeneousFor i W₂) (hsub : W₁ ⊆ W₂) : G.IsHomogeneousFor i W₁ :=
  fun s hs hW₁ => h s hs (hW₁.trans hsub)

/-- A subset of a homogeneous set is homogeneous. -/
theorem IsHomogeneous.mono {G : Partition V k ℓ} {W₁ W₂ : Set V}
    (h : G.IsHomogeneous W₂) (hsub : W₁ ⊆ W₂) : G.IsHomogeneous W₁ :=
  let ⟨i, hi⟩ := h
  ⟨i, hi.mono hsub⟩

/-- The unique color assigned to a `k`-element subset `s` in a `(k, ℓ)`-partition. -/
noncomputable def colorOf (G : Partition V k ℓ) (s : Finset V) (hs : s.card = k) : Fin ℓ :=
  (G.covers s hs).choose

theorem mem_edges_colorOf (G : Partition V k ℓ) (s : Finset V) (hs : s.card = k) :
    s ∈ G.edges (G.colorOf s hs) :=
  (G.covers s hs).choose_spec

theorem eq_colorOf_of_mem (G : Partition V k ℓ) {i : Fin ℓ} {s : Finset V}
    (hs : s.card = k) (hi : s ∈ G.edges i) : i = G.colorOf s hs := by
  by_contra hne
  exact Set.disjoint_left.mp (G.pairwise_disjoint hne) hi (G.mem_edges_colorOf s hs)

/-- Construct a `(k, ℓ)`-partition from a coloring `c : Finset V → Fin ℓ`. -/
def ofColoring {V : Type*} {k ℓ : ℕ} (c : Finset V → Fin ℓ) : Partition V k ℓ where
  edges i := { s | s.card = k ∧ c s = i }
  card_eq _ _ h := h.1
  pairwise_disjoint _ _ hij := Set.disjoint_left.mpr fun _ h₁ h₂ => hij (h₁.2.symm.trans h₂.2)
  covers s hs := ⟨c s, hs, rfl⟩

@[simp]
theorem mem_ofColoring_edges {V : Type*} {k ℓ : ℕ} (c : Finset V → Fin ℓ)
    (i : Fin ℓ) (s : Finset V) :
    s ∈ (ofColoring (k := k) c).edges i ↔ s.card = k ∧ c s = i := by
  rfl

end Partition

/-- The Erdős–Rado partition arrow `κ → (μ)^k_ℓ`: every `(k, ℓ)`-partition on a type of
cardinality `κ` admits a homogeneous subset of cardinality `μ`. -/
def PartitionArrow.{u} (κ μ : Cardinal.{u}) (k ℓ : ℕ) : Prop :=
  ∀ (V : Type u) (G : Partition V k ℓ), #V = κ →
    ∃ W : Set V, G.IsHomogeneous W ∧ #W = μ

theorem partitionArrow_iff.{u} {κ μ : Cardinal.{u}} {k ℓ : ℕ} :
    PartitionArrow κ μ k ℓ ↔
      ∀ (V : Type u) (G : Partition V k ℓ), #V = κ →
        ∃ W : Set V, G.IsHomogeneous W ∧ #W = μ :=
  Iff.rfl

/-! ### Section 1.2: ω-words, lexicographic order, ultimate equality, and support -/

/-- Two `ω`-words `x, y : ωSequence Γ` are ultimately equal (`x ∼_e y`) if they agree
from some index onward. -/
def ultimatelyEqual {Γ : Type*} (x y : ωSequence Γ) : Prop :=
  ∃ i : ℕ, x.drop i = y.drop i

theorem ultimatelyEqual_iff {Γ : Type*} {x y : ωSequence Γ} :
    ultimatelyEqual x y ↔ ∃ i : ℕ, ∀ n ≥ i, x n = y n := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, fun n hn => ?_⟩
    have h := congrArg (fun s => s (n - i)) hi
    simp only [ωSequence.get_drop] at h
    rwa [Nat.add_sub_cancel' hn] at h
  · rintro ⟨i, hi⟩
    refine ⟨i, ωSequence.ext fun n => ?_⟩
    simp only [ωSequence.get_drop]
    exact hi (i + n) (Nat.le_add_right i n)

theorem ultimatelyEqual_equivalence (Γ : Type*) : Equivalence (@ultimatelyEqual Γ) where
  refl x := ⟨0, rfl⟩
  symm := fun ⟨i, hi⟩ => ⟨i, hi.symm⟩
  trans := by
    intro x y z hxy hyz
    rw [ultimatelyEqual_iff] at hxy hyz ⊢
    rcases hxy with ⟨i, hi⟩
    rcases hyz with ⟨j, hj⟩
    exact ⟨max i j, fun n hn =>
      (hi n (le_trans (le_max_left i j) hn)).trans (hj n (le_trans (le_max_right i j) hn))⟩

/-- The support `supp(x) ⊆ ℕ` of a binary `ω`-word `x ∈ {0, 1}^ω` is the set of positions
carrying the letter `1`. -/
def support (x : ωSequence (Fin 2)) : Set ℕ :=
  { n : ℕ | x n = 1 }

@[simp]
theorem mem_support {x : ωSequence (Fin 2)} {n : ℕ} : n ∈ support x ↔ x n = 1 := by
  rfl

/-- Type wrapper around `ωSequence Γ` carrying the lexicographic linear order induced by
a linear order on `Γ`. -/
@[ext]
structure OmegaLex (Γ : Type*) where
  /-- The underlying `ω`-sequence. -/
  val : ωSequence Γ

/-- Order-preserving bijection between `OmegaLex Γ` and `Lex (ℕ → Γ)`. -/
def OmegaLex.toPiLex {Γ : Type*} (x : OmegaLex Γ) : Lex (ℕ → Γ) :=
  toLex (fun n => x.val n)

theorem OmegaLex.toPiLex_injective {Γ : Type*} : Function.Injective (@OmegaLex.toPiLex Γ) := by
  intro x y h
  ext n
  have hfun : (ofLex x.toPiLex : ℕ → Γ) = ofLex y.toPiLex := congrArg ofLex h
  exact congrFun hfun n

noncomputable instance {Γ : Type*} [LinearOrder Γ] : LinearOrder (OmegaLex Γ) :=
  LinearOrder.lift' OmegaLex.toPiLex OmegaLex.toPiLex_injective

theorem OmegaLex.lt_iff {Γ : Type*} [LinearOrder Γ] {x y : OmegaLex Γ} :
    x < y ↔ ∃ n : ℕ, (∀ i < n, x.val i = y.val i) ∧ x.val n < y.val n := by
  change Pi.Lex (· < ·) (fun {_} a b => a < b) (fun n => x.val n) (fun n => y.val n) ↔ _
  rfl

theorem OmegaLex.le_iff {Γ : Type*} [LinearOrder Γ] {x y : OmegaLex Γ} :
    x ≤ y ↔ x = y ∨ ∃ n : ℕ, (∀ i < n, x.val i = y.val i) ∧ x.val n < y.val n := by
  rw [le_iff_eq_or_lt, OmegaLex.lt_iff]

/-- Lexicographic strict order on `ωSequence Γ`. -/
def omegaLexLT {Γ : Type*} [LinearOrder Γ] (x y : ωSequence Γ) : Prop :=
  OmegaLex.mk x < OmegaLex.mk y

/-- Lexicographic non-strict order on `ωSequence Γ`. -/
def omegaLexLE {Γ : Type*} [LinearOrder Γ] (x y : ωSequence Γ) : Prop :=
  OmegaLex.mk x ≤ OmegaLex.mk y

theorem omegaLexLT_iff {Γ : Type*} [LinearOrder Γ] {x y : ωSequence Γ} :
    omegaLexLT x y ↔ ∃ n : ℕ, (∀ i < n, x i = y i) ∧ x n < y n :=
  OmegaLex.lt_iff

theorem omegaLexLE_iff {Γ : Type*} [LinearOrder Γ] {x y : ωSequence Γ} :
    omegaLexLE x y ↔ x = y ∨ ∃ n : ℕ, (∀ i < n, x i = y i) ∧ x n < y n := by
  rw [omegaLexLE, OmegaLex.le_iff]
  simp [OmegaLex.ext_iff]

/-! ### Nonempty words and ω-semigroups -/

/-- A nonempty finite word over an alphabet `Γ`, representing an element of `Γ⁺`. -/
@[ext]
structure NonemptyWord (Γ : Type*) where
  /-- The underlying list of symbols. -/
  val : List Γ
  /-- Proof that the word is nonempty. -/
  ne_nil : val ≠ []

namespace NonemptyWord

variable {Γ : Type*}

/-- Length of a nonempty word. -/
def length (w : NonemptyWord Γ) : ℕ := w.val.length

@[simp]
theorem length_eq (w : NonemptyWord Γ) : w.length = w.val.length := by
  rfl

theorem length_pos (w : NonemptyWord Γ) : 0 < w.length :=
  List.length_pos_iff.mpr w.ne_nil

theorem val_length_pos (w : NonemptyWord Γ) : 0 < w.val.length :=
  List.length_pos_iff.mpr w.ne_nil

/-- Concatenation of nonempty words. -/
def append (u v : NonemptyWord Γ) : NonemptyWord Γ :=
  ⟨u.val ++ v.val, List.append_ne_nil_of_left_ne_nil u.ne_nil _⟩

@[simp]
theorem append_val (u v : NonemptyWord Γ) : (u.append v).val = u.val ++ v.val := by
  rfl

theorem append_assoc (u v w : NonemptyWord Γ) :
    (u.append v).append w = u.append (v.append w) := by
  ext
  simp [List.append_assoc]

/-- Singleton nonempty word `[a]`. -/
def single (a : Γ) : NonemptyWord Γ :=
  ⟨[a], List.cons_ne_nil _ _⟩

@[simp]
theorem single_val (a : Γ) : (single a).val = [a] := by
  rfl

/-- Cumulative length of an `ω`-sequence of nonempty words. -/
def cumLen (ws : ωSequence (NonemptyWord Γ)) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cumLen ws n + (ws n).val.length

@[simp]
theorem cumLen_zero (ws : ωSequence (NonemptyWord Γ)) : cumLen ws 0 = 0 := by
  rfl

@[simp]
theorem cumLen_succ (ws : ωSequence (NonemptyWord Γ)) (n : ℕ) :
    cumLen ws (n + 1) = cumLen ws n + (ws n).val.length := by
  rfl

theorem cumLen_strictMono (ws : ωSequence (NonemptyWord Γ)) : StrictMono (cumLen ws) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [cumLen_succ]
    exact Nat.lt_add_of_pos_right (ws n).length_pos

theorem id_le_cumLen (ws : ωSequence (NonemptyWord Γ)) (n : ℕ) : n ≤ cumLen ws n :=
  (cumLen_strictMono ws).id_le n

theorem length_flatMap_range (ws : ωSequence (NonemptyWord Γ)) (m : ℕ) :
    ((List.range m).flatMap fun i => (ws i).val).length = cumLen ws m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [cumLen_succ]

/-- Flatten an `ω`-sequence of nonempty words into an `ω`-word, without requiring `Inhabited Γ`. -/
def flatten (ws : ωSequence (NonemptyWord Γ)) : ωSequence Γ :=
  ωSequence.mk fun n =>
    ((List.range (n + 1)).flatMap fun i => (ws i).val)[n]'(by
      rw [length_flatMap_range]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_cumLen ws (n + 1)))

theorem flatten_get_eq_of_lt (ws : ωSequence (NonemptyWord Γ)) {n m : ℕ}
    (h : n < cumLen ws m) :
    flatten ws n = ((List.range m).flatMap fun i => (ws i).val)[n]'(by
      rwa [length_flatMap_range]) := by
  have hpref : ∀ a b, a ≤ b →
      ((List.range a).flatMap fun i => (ws i).val) <+:
      ((List.range b).flatMap fun i => (ws i).val) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [List.range_add, List.flatMap_append]
    exact List.prefix_append _ _
  by_cases hle : m ≤ n + 1
  · exact (List.IsPrefix.getElem (hpref m (n + 1) hle) (by rwa [length_flatMap_range])).symm
  · exact List.IsPrefix.getElem (hpref (n + 1) m (Nat.le_of_not_ge hle))
      (by
        rw [length_flatMap_range]
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (id_le_cumLen ws (n + 1)))

theorem flatten_get_add (ws : ωSequence (NonemptyWord Γ)) (m k : ℕ)
    (hk : k < (ws m).val.length) :
    flatten ws (cumLen ws m + k) = (ws m).val[k]'hk := by
  have hlt : cumLen ws m + k < cumLen ws (m + 1) := by
    rw [cumLen_succ]
    exact Nat.add_lt_add_left hk _
  rw [flatten_get_eq_of_lt ws hlt]
  have hsplit : ((List.range (m + 1)).flatMap fun i => (ws i).val) =
      ((List.range m).flatMap fun i => (ws i).val) ++ (ws m).val := by
    rw [List.range_succ, List.flatMap_append]
    simp
  have hlen : ((List.range m).flatMap fun i => (ws i).val).length = cumLen ws m :=
    length_flatMap_range ws m
  simp only [hsplit]
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

theorem flatten_extract (ws : ωSequence (NonemptyWord Γ)) (m : ℕ) :
    (flatten ws).extract (cumLen ws m) (cumLen ws (m + 1)) = (ws m).val := by
  apply List.ext_getElem
  · simp [ωSequence.length_extract, cumLen_succ]
  · intro k hk₁ hk₂
    rw [ωSequence.get_extract (by rw [cumLen_succ]; omega)]
    exact flatten_get_add ws m k hk₂

theorem flatten_drop_one (ws : ωSequence (NonemptyWord Γ)) :
    (ws 0).val ++ω flatten (ws.drop 1) = flatten ws := by
  ext n
  by_cases hn : n < (ws 0).val.length
  · rw [ωSequence.get_append_left _ _ _ hn]
    have := flatten_get_add ws 0 n hn
    simpa [cumLen_zero] using this.symm
  · push Not at hn
    have hsplit : n = (ws 0).val.length + (n - (ws 0).val.length) := by omega
    conv_lhs => rw [hsplit]
    rw [ωSequence.get_append_right]
    have hcum : ∀ j, cumLen ws (j + 1) = (ws 0).val.length + cumLen (ws.drop 1) j := by
      intro j
      induction j with
      | zero => simp [cumLen_succ, cumLen_zero]
      | succ j ih =>
        rw [cumLen_succ, ih, cumLen_succ, Nat.add_assoc]
        rfl
    have hlt : ∃ j, n - (ws 0).val.length < cumLen (ws.drop 1) (j + 1) :=
      ⟨n - (ws 0).val.length,
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (id_le_cumLen (ws.drop 1) _)⟩
    let j := Nat.find hlt
    have hj_lt : n - (ws 0).val.length < cumLen (ws.drop 1) (j + 1) := Nat.find_spec hlt
    have hj_le : cumLen (ws.drop 1) j ≤ n - (ws 0).val.length := by
      by_cases hj0 : j = 0
      · simp [hj0]
      · have hprev := Nat.find_min hlt (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos)
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] at hprev
        exact Nat.le_of_not_lt hprev
    set k := (n - (ws 0).val.length) - cumLen (ws.drop 1) j
    have hk : k < (ws (j + 1)).val.length := by
      rw [cumLen_succ] at hj_lt
      have hdrop : (ws.drop 1 j).val = (ws (j + 1)).val := by
        simp [ωSequence.get_drop, Nat.add_comm]
      rw [hdrop] at hj_lt
      omega
    have heq1 : n - (ws 0).val.length = cumLen (ws.drop 1) j + k := by omega
    have heq2 : n = cumLen ws (j + 1) + k := by
      rw [hcum j]
      omega
    rw [heq1, flatten_get_add (ws.drop 1) j k (by
      simpa [ωSequence.get_drop, Nat.add_comm] using hk)]
    rw [heq2, flatten_get_add ws (j + 1) k hk]
    simp [ωSequence.get_drop, Nat.add_comm]

end NonemptyWord

/-- Product of `n + 1` consecutive elements `f a, f (a + 1), …, f (a + n)` under a binary
operation `mul`. -/
def semigroupProdRange {S : Type*} (mul : S → S → S) (f : ℕ → S) : ℕ → ℕ → S
  | a, 0 => f a
  | a, n + 1 => mul (f a) (semigroupProdRange mul f (a + 1) n)

@[simp]
theorem semigroupProdRange_zero {S : Type*} (mul : S → S → S) (f : ℕ → S) (a : ℕ) :
    semigroupProdRange mul f a 0 = f a := by
  simp [semigroupProdRange]

@[simp]
theorem semigroupProdRange_succ {S : Type*} (mul : S → S → S) (f : ℕ → S) (a n : ℕ) :
    semigroupProdRange mul f a (n + 1) = mul (f a) (semigroupProdRange mul f (a + 1) n) := by
  simp [semigroupProdRange]

theorem semigroupProdRange_add {S : Type*} {mul : S → S → S}
    (hmul : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (f : ℕ → S) (a n m : ℕ) :
    mul (semigroupProdRange mul f a n) (semigroupProdRange mul f (a + n + 1) m) =
      semigroupProdRange mul f a (n + m + 1) := by
  induction n generalizing a with
  | zero =>
    simp [semigroupProdRange]
  | succ n ih =>
    simp only [semigroupProdRange]
    rw [hmul]
    have h := ih (a + 1)
    rw [show a + 1 + n + 1 = a + (n + 1) + 1 by omega] at h
    rw [show n + 1 + m = n + m + 1 by omega]
    exact congrArg (mul (f a)) h

/-- An `ω`-semigroup `S = (S_+, S_ω; ·, *, π)` in the sense of Perrin–Pin and Section 1.2 of
Kuske (`arXiv:0912.2625`). -/
structure OmegaSemigroup (Plus : Type*) (Omega : Type*) where
  /-- Associative multiplication on `S_+`. -/
  mul : Plus → Plus → Plus
  /-- Left action of `S_+` on `S_ω`. -/
  act : Plus → Omega → Omega
  /-- Infinite product `π : (S_+)^ω → S_ω`. -/
  pi : ωSequence Plus → Omega
  /-- Associativity of `mul`. -/
  mul_assoc : ∀ s t u, mul (mul s t) u = mul s (mul t u)
  /-- Mixed associativity `s * (t * u) = (s · t) * u`. -/
  act_act : ∀ s t u, act s (act t u) = act (mul s t) u
  /-- Unfolding one step of `π`: `s₀ * π((s_i)_{i ≥ 1}) = π((s_i)_{i ≥ 0})`. -/
  act_pi : ∀ f : ωSequence Plus, act (f 0) (pi (f.drop 1)) = pi f
  /-- Generalized associativity of `π` under any strictly increasing grouping `0 = k₀ < k₁ < …`. -/
  pi_group : ∀ (f : ωSequence Plus) (k : ℕ → ℕ),
    StrictMono k → k 0 = 0 →
      pi (ωSequence.mk fun i => semigroupProdRange mul f (k i) (k (i + 1) - k i - 1)) = pi f

/-- Helper: `semigroupProdRange` in `NonemptyWord Γ` concatenates the lists from `a` to `a + n`. -/
theorem semigroupProdRange_nonemptyWord_val {Γ : Type*} (f : ωSequence (NonemptyWord Γ))
    (a n : ℕ) :
    (semigroupProdRange NonemptyWord.append f a n).val =
      ((List.range (n + 1)).flatMap fun j => (f (a + j)).val) := by
  induction n generalizing a with
  | zero =>
    simp [semigroupProdRange]
  | succ n ih =>
    simp only [semigroupProdRange, NonemptyWord.append_val, ih]
    conv_rhs => rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro j _
    congr 2
    omega

/-- The free `ω`-semigroup `Γ^∞ = (Γ⁺, Γ^ω; ·, *, π)` generated by an alphabet `Γ`. -/
def freeOmegaSemigroup (Γ : Type*) : OmegaSemigroup (NonemptyWord Γ) (ωSequence Γ) where
  mul := NonemptyWord.append
  act u x := u.val ++ω x
  pi := NonemptyWord.flatten
  mul_assoc := NonemptyWord.append_assoc
  act_act u v x := by
    simp [NonemptyWord.append_val, ωSequence.append_append_ωSequence]
  act_pi := NonemptyWord.flatten_drop_one
  pi_group f k hk hk0 := by
    let g : ωSequence (NonemptyWord Γ) :=
      ωSequence.mk fun i => semigroupProdRange NonemptyWord.append f (k i) (k (i + 1) - k i - 1)
    have hcum : ∀ m, NonemptyWord.cumLen g m = NonemptyWord.cumLen f (k m) := by
      intro m
      induction m with
      | zero => simp [hk0]
      | succ m ih =>
        rw [NonemptyWord.cumLen_succ, ih]
        have hlen : (g m).val.length =
            NonemptyWord.cumLen f (k (m + 1)) - NonemptyWord.cumLen f (k m) := by
          have hval : (g m).val =
              ((List.range (k (m + 1) - k m)).flatMap fun j => (f (k m + j)).val) := by
            have hlt : k m < k (m + 1) := hk (Nat.lt_succ_self m)
            have h := semigroupProdRange_nonemptyWord_val f (k m) (k (m + 1) - k m - 1)
            simpa [g, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)] using h
          have hflat : ((List.range (k (m + 1))).flatMap fun i => (f i).val) =
              ((List.range (k m)).flatMap fun i => (f i).val) ++
              ((List.range (k (m + 1) - k m)).flatMap fun j => (f (k m + j)).val) := by
            have hle : k m ≤ k (m + 1) := (hk (Nat.lt_succ_self m)).le
            conv_lhs => rw [← Nat.add_sub_of_le hle, List.range_add, List.flatMap_append,
              List.flatMap_map]
          have := congrArg List.length hflat
          rw [List.length_append, NonemptyWord.length_flatMap_range,
            NonemptyWord.length_flatMap_range, ← hval] at this
          omega
        rw [hlen, Nat.add_sub_cancel' ((NonemptyWord.cumLen_strictMono f).monotone
          (hk (Nat.lt_succ_self m)).le)]
    have hflat_eq : ∀ m,
        ((List.range m).flatMap fun i => (g i).val) =
          ((List.range (k m)).flatMap fun i => (f i).val) := by
      intro m
      induction m with
      | zero => simp [hk0]
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
        have hlt : k m < k (m + 1) := hk (Nat.lt_succ_self m)
        have hval : (g m).val =
            ((List.range (k (m + 1) - k m)).flatMap fun j => (f (k m + j)).val) := by
          have h := semigroupProdRange_nonemptyWord_val f (k m) (k (m + 1) - k m - 1)
          simpa [g, Nat.sub_add_cancel (Nat.sub_pos_of_lt hlt)] using h
        rw [hval]
        conv_rhs => rw [← Nat.add_sub_of_le hlt.le, List.range_add, List.flatMap_append,
          List.flatMap_map]
    ext n
    have hlt_g : n < NonemptyWord.cumLen g (n + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (NonemptyWord.id_le_cumLen g (n + 1))
    have hlt_f : n < NonemptyWord.cumLen f (k (n + 1)) := by
      rwa [← hcum (n + 1)]
    rw [NonemptyWord.flatten_get_eq_of_lt g hlt_g, NonemptyWord.flatten_get_eq_of_lt f hlt_f]
    simp [hflat_eq (n + 1)]

@[simp]
theorem freeOmegaSemigroup_mul {Γ : Type*} (u v : NonemptyWord Γ) :
    (freeOmegaSemigroup Γ).mul u v = u.append v := by
  rfl

@[simp]
theorem freeOmegaSemigroup_act {Γ : Type*} (u : NonemptyWord Γ) (x : ωSequence Γ) :
    (freeOmegaSemigroup Γ).act u x = u.val ++ω x := by
  rfl

@[simp]
theorem freeOmegaSemigroup_pi {Γ : Type*} (ws : ωSequence (NonemptyWord Γ)) :
    (freeOmegaSemigroup Γ).pi ws = NonemptyWord.flatten ws := by
  rfl

/-- A homomorphism of `ω`-semigroups `η : S → T` preserves `·`, `*`, and `π`. -/
structure OmegaSemigroupHom {S₁ S₂ T₁ T₂ : Type*}
    (S : OmegaSemigroup S₁ S₂) (T : OmegaSemigroup T₁ T₂) where
  /-- Map on the finite-word sort `S_+ → T_+`. -/
  toPlus : S₁ → T₁
  /-- Map on the infinite-word sort `S_ω → T_ω`. -/
  toOmega : S₂ → T₂
  /-- Preservation of `·`. -/
  map_mul : ∀ s t, toPlus (S.mul s t) = T.mul (toPlus s) (toPlus t)
  /-- Preservation of `*`. -/
  map_act : ∀ s u, toOmega (S.act s u) = T.act (toPlus s) (toOmega u)
  /-- Preservation of `π`. -/
  map_pi : ∀ f : ωSequence S₁, toOmega (S.pi f) = T.pi (f.map toPlus)

/-- The canonical free `ω`-semigroup homomorphism `Γ^∞ → Δ^∞` induced by a map `f : Γ → Δ⁺`. -/
def freeOmegaSemigroupHom {Γ Δ : Type*} (f : Γ → NonemptyWord Δ) :
    OmegaSemigroupHom (freeOmegaSemigroup Γ) (freeOmegaSemigroup Δ) where
  toPlus w := ⟨w.val.flatMap fun a => (f a).val, by
    cases h : w.val with
    | nil => exact absurd h w.ne_nil
    | cons a l =>
      simp only [List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil (f a).ne_nil _⟩
  toOmega x := NonemptyWord.flatten (x.map f)
  map_mul u v := by
    ext
    simp [List.flatMap_append]
  map_act u x := by
    rcases u with ⟨l, hl⟩
    induction l with
    | nil => exact absurd rfl hl
    | cons a l ih =>
      cases l with
      | nil =>
        have h := NonemptyWord.flatten_drop_one ((a ::ω x).map f)
        have h0 : ((a ::ω x).map f) 0 = f a := by
          rw [ωSequence.get_map, ωSequence.get_zero_cons]
        have hdrop : ((a ::ω x).map f).drop 1 = x.map f := by
          ext n
          rw [ωSequence.get_drop, ωSequence.get_map, ωSequence.get_map,
            Nat.add_comm 1 n, ωSequence.get_succ_cons]
        rw [h0, hdrop] at h
        simp only [freeOmegaSemigroup_act, ωSequence.append_eq_cons, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        exact h.symm
      | cons b l' =>
        have hih := ih (List.cons_ne_nil b l')
        have hstep := NonemptyWord.flatten_drop_one (((a :: b :: l') ++ω x).map f)
        have h0 : (((a :: b :: l') ++ω x).map f) 0 = f a := by
          rw [ωSequence.get_map]
          exact congrArg f (ωSequence.get_cons_append_zero)
        have hdrop : (((a :: b :: l') ++ω x).map f).drop 1 = (((b :: l') ++ω x).map f) := by
          apply ωSequence.ext
          intro n
          rw [ωSequence.get_drop, ωSequence.get_map, ωSequence.get_map, Nat.add_comm 1 n]
          exact congrArg f (ωSequence.get_succ_cons n ((b :: l') ++ω x) a)
        rw [h0, hdrop] at hstep
        simp only [freeOmegaSemigroup_act, List.flatMap_cons] at hih ⊢
        rw [← hstep, hih]
        simp only [ωSequence.append_append_ωSequence]
  map_pi ws := by
    let g : ωSequence (NonemptyWord Δ) :=
      ωSequence.mk fun i => ⟨(ws i).val.flatMap fun a => (f a).val, by
        cases h : (ws i).val with
        | nil => exact absurd h (ws i).ne_nil
        | cons a l =>
          simp only [List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil (f a).ne_nil _⟩
    have hseg_eq : ∀ m,
        ((List.range (ws m).val.length).flatMap
          fun j => (f (NonemptyWord.flatten ws (NonemptyWord.cumLen ws m + j))).val) =
        (g m).val := by
      intro m
      have hlist : (List.range (ws m).val.length).map
          (fun j => NonemptyWord.flatten ws (NonemptyWord.cumLen ws m + j)) = (ws m).val := by
        apply List.ext_getElem
        · simp
        · intro j hj₁ hj₂
          simp only [List.getElem_map, List.getElem_range]
          exact NonemptyWord.flatten_get_add ws m j hj₂
      calc ((List.range (ws m).val.length).flatMap
            fun j => (f (NonemptyWord.flatten ws (NonemptyWord.cumLen ws m + j))).val)
          = ((List.range (ws m).val.length).map
              (fun j => NonemptyWord.flatten ws (NonemptyWord.cumLen ws m + j))).flatMap
              (fun a => (f a).val) := by rw [List.flatMap_map]
        _ = (ws m).val.flatMap (fun a => (f a).val) := by rw [hlist]
        _ = (g m).val := rfl
    have hflat_eq : ∀ m,
        ((List.range m).flatMap fun i => (g i).val) =
          ((List.range (NonemptyWord.cumLen ws m)).flatMap
            fun i => (f (NonemptyWord.flatten ws i)).val) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
          NonemptyWord.cumLen_succ, List.range_add, List.flatMap_append, List.flatMap_map]
        congr 1
        exact (hseg_eq m).symm
    have hcum : ∀ m, NonemptyWord.cumLen g m =
        NonemptyWord.cumLen ((NonemptyWord.flatten ws).map f) (NonemptyWord.cumLen ws m) := by
      intro m
      rw [← NonemptyWord.length_flatMap_range g m, hflat_eq m]
      exact (NonemptyWord.length_flatMap_range ((NonemptyWord.flatten ws).map f)
        (NonemptyWord.cumLen ws m))
    ext n
    have hlt_g : n < NonemptyWord.cumLen g (n + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (NonemptyWord.id_le_cumLen g (n + 1))
    have hlt_f : n < NonemptyWord.cumLen ((NonemptyWord.flatten ws).map f)
        (NonemptyWord.cumLen ws (n + 1)) := by
      rwa [← hcum (n + 1)]
    simp only [freeOmegaSemigroup_pi]
    change NonemptyWord.flatten ((NonemptyWord.flatten ws).map f) n = NonemptyWord.flatten g n
    rw [NonemptyWord.flatten_get_eq_of_lt ((NonemptyWord.flatten ws).map f) hlt_f,
      NonemptyWord.flatten_get_eq_of_lt g hlt_g]
    simp [hflat_eq (n + 1)]

@[simp]
theorem freeOmegaSemigroupHom_toPlus_val {Γ Δ : Type*} (f : Γ → NonemptyWord Δ)
    (w : NonemptyWord Γ) :
    ((freeOmegaSemigroupHom f).toPlus w).val = w.val.flatMap fun a => (f a).val := by
  rfl

@[simp]
theorem freeOmegaSemigroupHom_toOmega {Γ Δ : Type*} (f : Γ → NonemptyWord Δ)
    (x : ωSequence Γ) :
    (freeOmegaSemigroupHom f).toOmega x = NonemptyWord.flatten (x.map f) := by
  rfl

/-! ### Convolutions and ω-automatic relations -/

/-- The synchronous `n`-fold convolution `(x₁, …, x_n)^⊗ ∈ (Γ^n)^ω`. -/
def convolve {Γ : Type*} {n : ℕ} (xs : Fin n → ωSequence Γ) : ωSequence (Fin n → Γ) :=
  ωSequence.mk fun k i => xs i k

@[simp]
theorem convolve_apply {Γ : Type*} {n : ℕ} (xs : Fin n → ωSequence Γ) (k : ℕ) (i : Fin n) :
    convolve xs k i = xs i k := by
  rfl

/-- The inverse of `convolve`: project an `ω`-word over `Fin n → Γ` to an `n`-tuple of
`ω`-words over `Γ`. -/
def unconvolve {Γ : Type*} {n : ℕ} (z : ωSequence (Fin n → Γ)) : Fin n → ωSequence Γ :=
  fun i => ωSequence.mk fun k => z k i

@[simp]
theorem unconvolve_convolve {Γ : Type*} {n : ℕ} (xs : Fin n → ωSequence Γ) :
    unconvolve (convolve xs) = xs := by
  funext i
  ext k
  rfl

@[simp]
theorem convolve_unconvolve {Γ : Type*} {n : ℕ} (z : ωSequence (Fin n → Γ)) :
    convolve (unconvolve z) = z := by
  ext k
  rfl

/-- Equivalence between `Fin n → ωSequence Γ` and `ωSequence (Fin n → Γ)`. -/
def convolveEquiv (Γ : Type*) (n : ℕ) : (Fin n → ωSequence Γ) ≃ ωSequence (Fin n → Γ) where
  toFun := convolve
  invFun := unconvolve
  left_inv := unconvolve_convolve
  right_inv := convolve_unconvolve

/-- Synchronous binary convolution `x ⊗ y ∈ (Γ × Γ)^ω`. -/
def convolve₂ {Γ : Type*} (x y : ωSequence Γ) : ωSequence (Γ × Γ) :=
  ωSequence.zip Prod.mk x y

@[simp]
theorem convolve₂_apply {Γ : Type*} (x y : ωSequence Γ) (k : ℕ) :
    convolve₂ x y k = (x k, y k) := by
  rfl

/-- An `n`-ary relation `R ⊆ (Γ^ω)^n` is `ω`-automatic if its convolution `ω`-language is
`ω`-regular. -/
def IsOmegaAutomaticRel {Γ : Type*} {n : ℕ} (R : Set (Fin n → ωSequence Γ)) : Prop :=
  (ωLanguage.ofSet (convolve '' R)).IsRegular

theorem isOmegaAutomaticRel_iff {Γ : Type*} {n : ℕ} {R : Set (Fin n → ωSequence Γ)} :
    IsOmegaAutomaticRel R ↔ (ωLanguage.ofSet (convolve '' R)).IsRegular :=
  Iff.rfl

/-- A binary relation `R : ωSequence Γ → ωSequence Γ → Prop` is `ω`-automatic if
`{ x ⊗ y | R x y }` is `ω`-regular. -/
def IsOmegaAutomaticBinRel {Γ : Type*} (R : ωSequence Γ → ωSequence Γ → Prop) : Prop :=
  (ωLanguage.ofSet { z : ωSequence (Γ × Γ) | R (z.map Prod.fst) (z.map Prod.snd) }).IsRegular

theorem isOmegaAutomaticBinRel_iff {Γ : Type*} {R : ωSequence Γ → ωSequence Γ → Prop} :
    IsOmegaAutomaticBinRel R ↔
      (ωLanguage.ofSet { z : ωSequence (Γ × Γ) | R (z.map Prod.fst) (z.map Prod.snd) }).IsRegular :=
  Iff.rfl

/-! ### ω-language complexity classes: LANG*, ωCF, ωerCF, co-ωerCF, Λ -/

/-- Inhabited-free `ω`-power of a language `V ⊆ Γ*`: all `ω`-words of the form `v₀ v₁ v₂ …`
with each `v_i ∈ V` nonempty. Equals `Cslib.ωLanguage.omegaPow V` whenever `[Inhabited Γ]`. -/
def omegaPow' {Γ : Type*} (V : Language Γ) : ωLanguage Γ :=
  ωLanguage.ofSet { s : ωSequence Γ |
    ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧ ∀ m, s.extract (f m) (f (m + 1)) ∈ V }

theorem mem_omegaPow' {Γ : Type*} {V : Language Γ} {s : ωSequence Γ} :
    s ∈ omegaPow' V ↔
      ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧ ∀ m, s.extract (f m) (f (m + 1)) ∈ V :=
  Iff.rfl

theorem omegaPow'_eq_omegaPow {Γ : Type*} [Inhabited Γ] (V : Language Γ) :
    omegaPow' V = V^ω := by
  ext s
  rw [ωLanguage.omegaPow_seq_prop]
  rfl

/-- An `ω`-language belongs to `LANG*` if it is a finite union `⋃_{i < n} U_i · V_i^ω`
for arbitrary languages `U_i, V_i ⊆ Γ*`. -/
def InLangStar {Γ : Type*} (L : ωLanguage Γ) : Prop :=
  ∃ (n : ℕ) (U V : Fin n → Language Γ), L = ⨆ i, U i * omegaPow' (V i)

theorem inLangStar_iff {Γ : Type*} {L : ωLanguage Γ} :
    InLangStar L ↔ ∃ (n : ℕ) (U V : Fin n → Language Γ), L = ⨆ i, U i * omegaPow' (V i) :=
  Iff.rfl

/-- A single transition rule of a Büchi pushdown automaton. -/
@[ext]
structure PDATransition (State Symbol StackSym : Type*) where
  /-- Current control state. -/
  fromState : State
  /-- Input symbol consumed (`none` for an `ε`-transition). -/
  input : Option Symbol
  /-- Stack symbol popped from the top of the stack. -/
  pop : StackSym
  /-- Next control state. -/
  toState : State
  /-- Finite word of stack symbols pushed onto the top of the stack. -/
  push : List StackSym

/-- A nondeterministic pushdown automaton with Büchi acceptance on control states
(Section 1.2 of Kuske, `arXiv:0912.2625`). -/
structure BuchiPDA (State Symbol StackSym : Type*) where
  /-- Initial control state. -/
  initState : State
  /-- Initial bottom-of-stack symbol. -/
  initStack : StackSym
  /-- Set of Büchi accepting control states. -/
  accept : Set State
  /-- Finite set of transition rules. -/
  rules : Finset (PDATransition State Symbol StackSym)

namespace BuchiPDA

/-- A valid infinite run of a Büchi pushdown automaton `M` on an `ω`-word `x` that reads all
symbols of `x` (i.e. makes infinitely many input-consuming transitions). -/
structure Run {State Symbol StackSym : Type*} (M : BuchiPDA State Symbol StackSym)
    (x : ωSequence Symbol) where
  /-- Control state at each computation step. -/
  state : ℕ → State
  /-- Stack contents (head = top of stack) at each computation step. -/
  stack : ℕ → List StackSym
  /-- Number of input symbols consumed before step `t`. -/
  pos : ℕ → ℕ
  /-- Starts in `M.initState`. -/
  init_state : state 0 = M.initState
  /-- Starts with `[M.initStack]`. -/
  init_stack : stack 0 = [M.initStack]
  /-- Starts at input position `0`. -/
  init_pos : pos 0 = 0
  /-- Every step follows a transition rule in `M.rules`. -/
  step_valid : ∀ t, ∃ (top : StackSym) (rest push : List StackSym),
    stack t = top :: rest ∧ stack (t + 1) = push ++ rest ∧
      ((pos (t + 1) = pos t ∧
          ⟨state t, none, top, state (t + 1), push⟩ ∈ M.rules) ∨
       (pos (t + 1) = pos t + 1 ∧
          ⟨state t, some (x (pos t)), top, state (t + 1), push⟩ ∈ M.rules))
  /-- Infinitely many input symbols are consumed (the entire `ω`-word `x` is read). -/
  reads_all : Tendsto pos atTop atTop

/-- A Büchi pushdown automaton `M` accepts `x` if it admits a run on `x` visiting `M.accept`
infinitely often. -/
def Accepts {State Symbol StackSym : Type*} (M : BuchiPDA State Symbol StackSym)
    (x : ωSequence Symbol) : Prop :=
  ∃ r : M.Run x, ∃ᶠ t in atTop, r.state t ∈ M.accept

theorem accepts_iff {State Symbol StackSym : Type*} {M : BuchiPDA State Symbol StackSym}
    {x : ωSequence Symbol} :
    M.Accepts x ↔ ∃ r : M.Run x, ∃ᶠ t in atTop, r.state t ∈ M.accept :=
  Iff.rfl

/-- The `ω`-language accepted by a Büchi pushdown automaton `M`. -/
def language {State Symbol StackSym : Type*} (M : BuchiPDA State Symbol StackSym) :
    ωLanguage Symbol :=
  ωLanguage.ofSet { x | M.Accepts x }

theorem mem_language_iff {State Symbol StackSym : Type*} {M : BuchiPDA State Symbol StackSym}
    {x : ωSequence Symbol} : x ∈ M.language ↔ M.Accepts x :=
  Iff.rfl

end BuchiPDA

/-- An `ω`-language belongs to `ωCF` (context-free `ω`-languages) if it is accepted by some
finite-state, finite-stack-alphabet Büchi pushdown automaton. -/
def IsOmegaCF {Γ : Type*} (L : ωLanguage Γ) : Prop :=
  ∃ (State StackSym : Type) (_ : Finite State) (_ : Finite StackSym)
    (M : BuchiPDA State Γ StackSym), M.language = L

theorem isOmegaCF_iff {Γ : Type*} {L : ωLanguage Γ} :
    IsOmegaCF L ↔ ∃ (State StackSym : Type) (_ : Finite State) (_ : Finite StackSym)
      (M : BuchiPDA State Γ StackSym), M.language = L :=
  Iff.rfl

/-- An `ω`-language belongs to `co-ωCF` if its complement is in `ωCF`. -/
def IsCoOmegaCF {Γ : Type*} (L : ωLanguage Γ) : Prop :=
  IsOmegaCF Lᶜ

theorem isCoOmegaCF_iff {Γ : Type*} {L : ωLanguage Γ} :
    IsCoOmegaCF L ↔ IsOmegaCF Lᶜ :=
  Iff.rfl

/-- An `ω`-language belongs to `ωerCF` (eventually regular context-free `ω`-languages) if it is
a finite union `⋃_{i < n} U_i · V_i^ω` with each `U_i` context-free and each `V_i` regular. -/
def IsEventuallyRegCF {Γ : Type*} (L : ωLanguage Γ) : Prop :=
  ∃ (n : ℕ) (U V : Fin n → Language Γ),
    (∀ i, (U i).IsContextFree ∧ (V i).IsRegular) ∧ L = ⨆ i, U i * omegaPow' (V i)

theorem isEventuallyRegCF_iff {Γ : Type*} {L : ωLanguage Γ} :
    IsEventuallyRegCF L ↔ ∃ (n : ℕ) (U V : Fin n → Language Γ),
      (∀ i, (U i).IsContextFree ∧ (V i).IsRegular) ∧ L = ⨆ i, U i * omegaPow' (V i) :=
  Iff.rfl

/-- An `ω`-language belongs to `co-ωerCF` if its complement belongs to `ωerCF`. -/
def IsCoEventuallyRegCF {Γ : Type*} (L : ωLanguage Γ) : Prop :=
  IsEventuallyRegCF Lᶜ

theorem isCoEventuallyRegCF_iff {Γ : Type*} {L : ωLanguage Γ} :
    IsCoEventuallyRegCF L ↔ IsEventuallyRegCF Lᶜ :=
  Iff.rfl

/-- The class `Λ` of `ω`-languages `L ⊆ Γ^ω` such that `(ℝ, ≤)` order-embeds into
`(L, ≤_lex)`. -/
def InLambda {Γ : Type*} [LinearOrder Γ] (L : ωLanguage Γ) : Prop :=
  Nonempty (ℝ ↪o { x : OmegaLex Γ // x.val ∈ L })

theorem inLambda_iff {Γ : Type*} [LinearOrder Γ] {L : ωLanguage Γ} :
    InLambda L ↔ Nonempty (ℝ ↪o { x : OmegaLex Γ // x.val ∈ L }) :=
  Iff.rfl

/-! ### Section 1.3: ω-automatic (k, ℓ)-partitions and partition arrows -/

/-- An `ω`-automatic presentation `(L, h)` over a finite alphabet `Γ` of a `(k, ℓ)`-partition
`G = (V, E₁, …, E_ℓ)`. -/
structure OmegaAutomaticPresentation (Γ : Type) [Finite Γ] {V : Type*} {k ℓ : ℕ}
    (G : Partition V k ℓ) where
  /-- Domain `ω`-language `L ⊆ Γ^ω`. -/
  dom : ωLanguage Γ
  /-- `L` is `ω`-regular. -/
  dom_regular : dom.IsRegular
  /-- Surjective naming map `h : L → V` (represented on all of `Γ^ω` and used on `dom`). -/
  map : ωSequence Γ → V
  /-- Surjectivity of `h` restricted to `dom`. -/
  map_surjective : ∀ v : V, ∃ x ∈ dom, map x = v
  /-- The equality relation `R_≈ = {(x, y) ∈ L² | h(x) = h(y)}` is `ω`-automatic. -/
  eq_automatic : IsOmegaAutomaticBinRel fun x y => x ∈ dom ∧ y ∈ dom ∧ map x = map y
  /-- For each `i : Fin ℓ`, `{(x₁, …, x_k) ∈ L^k | {h(x₁), …, h(x_k)} ∈ E_i}` is
  `ω`-automatic. -/
  edge_automatic : ∀ i : Fin ℓ,
    IsOmegaAutomaticRel
      { xs : Fin k → ωSequence Γ |
        (∀ j, xs j ∈ dom) ∧ ∃ s ∈ G.edges i, (↑s : Set V) = Set.range (fun j => map (xs j)) }

/-- An `ω`-automatic presentation `(L, h)` is injective if `h` is injective on `L`. -/
def OmegaAutomaticPresentation.IsInjective {Γ : Type} [Finite Γ] {V : Type*} {k ℓ : ℕ}
    {G : Partition V k ℓ} (P : OmegaAutomaticPresentation Γ G) : Prop :=
  Set.InjOn P.map P.dom.toSet

theorem OmegaAutomaticPresentation.isInjective_iff {Γ : Type} [Finite Γ] {V : Type*} {k ℓ : ℕ}
    {G : Partition V k ℓ} {P : OmegaAutomaticPresentation Γ G} :
    P.IsInjective ↔ Set.InjOn P.map P.dom.toSet :=
  Iff.rfl

/-- The `ω`-automatic partition arrow `(κ, ωA) → (μ, C)^k_ℓ`: for every `ω`-automatic
presentation `(L, h)` of a `(k, ℓ)`-partition `G` of size `κ`, there exists `H ⊆ L` in `C`
such that `h(H)` is homogeneous in `G` and of size `μ`. -/
def OmegaAutoPartitionArrow (κ μ : Cardinal.{0})
    (C : ∀ (Γ : Type) [Finite Γ] [LinearOrder Γ], ωLanguage Γ → Prop)
    (k ℓ : ℕ) : Prop :=
  ∀ (V : Type) (G : Partition V k ℓ) (Γ : Type) [Finite Γ] [LinearOrder Γ]
    (P : OmegaAutomaticPresentation Γ G),
    #V = κ →
    ∃ H : ωLanguage Γ, H ≤ P.dom ∧ C Γ H ∧
      G.IsHomogeneous (P.map '' H.toSet) ∧ #(P.map '' H.toSet) = μ

theorem omegaAutoPartitionArrow_iff {κ μ : Cardinal.{0}}
    {C : ∀ (Γ : Type) [Finite Γ] [LinearOrder Γ], ωLanguage Γ → Prop} {k ℓ : ℕ} :
    OmegaAutoPartitionArrow κ μ C k ℓ ↔
      ∀ (V : Type) (G : Partition V k ℓ) (Γ : Type) [Finite Γ] [LinearOrder Γ]
        (P : OmegaAutomaticPresentation Γ G),
        #V = κ →
        ∃ H : ωLanguage Γ, H ≤ P.dom ∧ C Γ H ∧
          G.IsHomogeneous (P.map '' H.toSet) ∧ #(P.map '' H.toSet) = μ :=
  Iff.rfl

/-- The injectively `ω`-automatic partition arrow `(κ, ωiA) → (μ, C)^k_ℓ`. -/
def InjOmegaAutoPartitionArrow (κ μ : Cardinal.{0})
    (C : ∀ (Γ : Type) [Finite Γ] [LinearOrder Γ], ωLanguage Γ → Prop)
    (k ℓ : ℕ) : Prop :=
  ∀ (V : Type) (G : Partition V k ℓ) (Γ : Type) [Finite Γ] [LinearOrder Γ]
    (P : OmegaAutomaticPresentation Γ G),
    P.IsInjective →
    #V = κ →
    ∃ H : ωLanguage Γ, H ≤ P.dom ∧ C Γ H ∧
      G.IsHomogeneous (P.map '' H.toSet) ∧ #(P.map '' H.toSet) = μ

theorem injOmegaAutoPartitionArrow_iff {κ μ : Cardinal.{0}}
    {C : ∀ (Γ : Type) [Finite Γ] [LinearOrder Γ], ωLanguage Γ → Prop} {k ℓ : ℕ} :
    InjOmegaAutoPartitionArrow κ μ C k ℓ ↔
      ∀ (V : Type) (G : Partition V k ℓ) (Γ : Type) [Finite Γ] [LinearOrder Γ]
        (P : OmegaAutomaticPresentation Γ G),
        P.IsInjective →
        #V = κ →
        ∃ H : ωLanguage Γ, H ≤ P.dom ∧ C Γ H ∧
          G.IsHomogeneous (P.map '' H.toSet) ∧ #(P.map '' H.toSet) = μ :=
  Iff.rfl

/-! ### Automatic and ω-automatic partial / linear orders -/

/-- Padded convolution of two finite words `u, v ∈ Γ*` over `(Option Γ) × (Option Γ)`, where
`none` serves as the end-of-word padding symbol `⊥`. -/
def padConvolve {Γ : Type*} : List Γ → List Γ → List (Option Γ × Option Γ)
  | [], [] => []
  | a :: u, [] => (some a, none) :: padConvolve u []
  | [], b :: v => (none, some b) :: padConvolve [] v
  | a :: u, b :: v => (some a, some b) :: padConvolve u v

@[simp]
theorem padConvolve_nil_nil {Γ : Type*} : padConvolve ([] : List Γ) [] = [] := by
  simp [padConvolve]

@[simp]
theorem padConvolve_cons_nil {Γ : Type*} (a : Γ) (u : List Γ) :
    padConvolve (a :: u) [] = (some a, none) :: padConvolve u [] := by
  simp [padConvolve]

@[simp]
theorem padConvolve_nil_cons {Γ : Type*} (b : Γ) (v : List Γ) :
    padConvolve [] (b :: v) = (none, some b) :: padConvolve [] v := by
  simp [padConvolve]

@[simp]
theorem padConvolve_cons_cons {Γ : Type*} (a b : Γ) (u v : List Γ) :
    padConvolve (a :: u) (b :: v) = (some a, some b) :: padConvolve u v := by
  simp [padConvolve]

theorem padConvolve_length {Γ : Type*} (u v : List Γ) :
    (padConvolve u v).length = max u.length v.length := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp
    | cons b v ih => simp [ih]
  | cons a u ih =>
    cases v with
    | nil => simp [ih []]
    | cons b v =>
      simp only [padConvolve, List.length_cons, ih v]
      omega

theorem padConvolve_append_of_length_eq {Γ : Type*} {u₁ v₁ : List Γ}
    (hlen : u₁.length = v₁.length) (u₂ v₂ : List Γ) :
    padConvolve (u₁ ++ u₂) (v₁ ++ v₂) = padConvolve u₁ v₁ ++ padConvolve u₂ v₂ := by
  induction u₁ generalizing v₁ with
  | nil =>
    cases v₁ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases v₁ with
    | nil => simp at hlen
    | cons b v₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp [ih hlen]

/-- A binary relation `R` on finite words over `Γ` is automatic if the padded convolution
language `{ padConvolve u v | R u v }` is regular. -/
def IsAutomaticBinRel {Γ : Type*} (R : List Γ → List Γ → Prop) : Prop :=
  Language.IsRegular
    ({ w : List (Option Γ × Option Γ) | ∃ u v, R u v ∧ w = padConvolve u v } :
      Language (Option Γ × Option Γ))

theorem isAutomaticBinRel_iff {Γ : Type*} {R : List Γ → List Γ → Prop} :
    IsAutomaticBinRel R ↔
      Language.IsRegular
        ({ w : List (Option Γ × Option Γ) | ∃ u v, R u v ∧ w = padConvolve u v } :
          Language (Option Γ × Option Γ)) :=
  Iff.rfl

/-- An `ω`-automatic presentation of a partial order `(V, ≤)`. -/
structure OmegaAutomaticPartialOrderPresentation (Γ : Type) [Finite Γ]
    (V : Type*) [PartialOrder V] where
  /-- Regular domain `ω`-language `L ⊆ Γ^ω`. -/
  dom : ωLanguage Γ
  /-- `L` is `ω`-regular. -/
  dom_regular : dom.IsRegular
  /-- Surjective naming map `h : L → V`. -/
  map : ωSequence Γ → V
  /-- Surjectivity of `h` on `dom`. -/
  map_surjective : ∀ v : V, ∃ x ∈ dom, map x = v
  /-- The equality relation `{(x, y) ∈ L² | h(x) = h(y)}` is `ω`-automatic. -/
  eq_automatic : IsOmegaAutomaticBinRel fun x y => x ∈ dom ∧ y ∈ dom ∧ map x = map y
  /-- The order relation `{(x, y) ∈ L² | h(x) ≤ h(y)}` is `ω`-automatic. -/
  le_automatic : IsOmegaAutomaticBinRel fun x y => x ∈ dom ∧ y ∈ dom ∧ map x ≤ map y

/-- A partial order `(V, ≤)` is `ω`-automatic if it admits an `ω`-automatic presentation over
some finite alphabet `Γ`. -/
def IsOmegaAutomaticPartialOrder (V : Type*) [PartialOrder V] : Prop :=
  ∃ (Γ : Type) (_ : Finite Γ), Nonempty (OmegaAutomaticPartialOrderPresentation Γ V)

theorem isOmegaAutomaticPartialOrder_iff {V : Type*} [PartialOrder V] :
    IsOmegaAutomaticPartialOrder V ↔
      ∃ (Γ : Type) (_ : Finite Γ), Nonempty (OmegaAutomaticPartialOrderPresentation Γ V) :=
  Iff.rfl

/-- An automatic presentation (over finite words) of a partial order `(V, ≤)`. -/
structure AutomaticPartialOrderPresentation (Γ : Type) [Finite Γ]
    (V : Type*) [PartialOrder V] where
  /-- Regular domain language `K ⊆ Γ*`. -/
  dom : Language Γ
  /-- `K` is regular. -/
  dom_regular : dom.IsRegular
  /-- Surjective naming map `h : K → V`. -/
  map : ∀ u : List Γ, u ∈ dom → V
  /-- Surjectivity of `h` on `dom`. -/
  map_surjective : ∀ v : V, ∃ (u : List Γ) (hu : u ∈ dom), map u hu = v
  /-- The equality relation `{(u, v) ∈ K² | h(u) = h(v)}` is automatic. -/
  eq_automatic :
    IsAutomaticBinRel fun u v => ∃ (hu : u ∈ dom) (hv : v ∈ dom), map u hu = map v hv
  /-- The order relation `{(u, v) ∈ K² | h(u) ≤ h(v)}` is automatic. -/
  le_automatic :
    IsAutomaticBinRel fun u v => ∃ (hu : u ∈ dom) (hv : v ∈ dom), map u hu ≤ map v hv

/-- A partial order `(V, ≤)` is automatic if it admits an automatic presentation over some
finite alphabet `Γ`. -/
def IsAutomaticPartialOrder (V : Type*) [PartialOrder V] : Prop :=
  ∃ (Γ : Type) (_ : Finite Γ), Nonempty (AutomaticPartialOrderPresentation Γ V)

theorem isAutomaticPartialOrder_iff {V : Type*} [PartialOrder V] :
    IsAutomaticPartialOrder V ↔
      ∃ (Γ : Type) (_ : Finite Γ), Nonempty (AutomaticPartialOrderPresentation Γ V) :=
  Iff.rfl

/-- A linear order `(V, ≤)` is scattered if `(ℚ, ≤)` does not order-embed into `(V, ≤)`. -/
def IsScattered (V : Type*) [LinearOrder V] : Prop :=
  IsEmpty (ℚ ↪o V)

theorem isScattered_iff {V : Type*} [LinearOrder V] :
    IsScattered V ↔ IsEmpty (ℚ ↪o V) :=
  Iff.rfl

end Papers.arxiv_0912_2625
