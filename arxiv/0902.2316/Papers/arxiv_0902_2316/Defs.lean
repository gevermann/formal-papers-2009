module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Yu. Mogilnykh, "On weak isometries of
   Preparata codes", arXiv:0902.2316 (v1), https://arxiv.org/abs/0902.2316. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.TDesign
public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import PaperLib.InformationTheory.Coding.ConstantWeight
public import PaperLib.InformationTheory.Coding.PrescribedDistance

/-!
# Binary Codes, Minimal Distance Graphs, Weak Isometries, and Metrical Rigidity

Foundational definitions and preliminary equivalences from Section 1 of Ivan Yu. Mogilnykh,
*On weak isometries of Preparata codes* (`arXiv:0902.2316v1`):

1. **Binary word space $E^n$ and code parameters**: `BinaryWord n` (`Fin n → ZMod 2`),
   `IsCodeWithParams`, `IsReducedCode`, support-intersection and symmetric-difference identities
   for binary words, and `ContainsTDesign` connecting weight-$k$ subcollections of a binary code
   to `Finset.IsTDesign`.
2. **Minimal distance graph and $d$-adjacency**: `AreDAdjacent` and `minDistGraph C`
   (`SimpleGraph C`).
3. **Automorphisms of $E^n$, code equivalence, isometries, and weak isometries**:
   `IsSpaceAutomorphism`, `spaceAutomorphismOfPermAdd`, characterization of space automorphisms
   as coordinate permutations composed with translations (`isSpaceAutomorphism_iff_exists_perm_add`)
   and as `TauCeti.hammingIsometry` (`isSpaceAutomorphism_iff_exists_hammingIsometry`),
   `AreEquivalentCodes`, `IsCodeIsometry`, `AreIsometricCodes`, `IsWeakIsometry`,
   `AreWeaklyIsometricCodes`, and the isomorphism characterization
   `areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso`.
4. **Metrical rigidity**: `IsMetricallyRigid`, invariance under translation to a reduced code,
   and `areEquivalentCodes_of_isMetricallyRigid`.

## Main declarations

- `Papers.«arxiv-0902.2316».BinaryWord`
- `Papers.«arxiv-0902.2316».IsCodeWithParams`
- `Papers.«arxiv-0902.2316».IsReducedCode`
- `Papers.«arxiv-0902.2316».ContainsTDesign`
- `Papers.«arxiv-0902.2316».AreDAdjacent`
- `Papers.«arxiv-0902.2316».minDistGraph`
- `Papers.«arxiv-0902.2316».IsSpaceAutomorphism`
- `Papers.«arxiv-0902.2316».spaceAutomorphismOfPermAdd`
- `Papers.«arxiv-0902.2316».isSpaceAutomorphism_iff_exists_perm_add`
- `Papers.«arxiv-0902.2316».isSpaceAutomorphism_iff_exists_hammingIsometry`
- `Papers.«arxiv-0902.2316».AreEquivalentCodes`
- `Papers.«arxiv-0902.2316».IsCodeIsometry`
- `Papers.«arxiv-0902.2316».AreIsometricCodes`
- `Papers.«arxiv-0902.2316».IsWeakIsometry`
- `Papers.«arxiv-0902.2316».AreWeaklyIsometricCodes`
- `Papers.«arxiv-0902.2316».areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso`
- `Papers.«arxiv-0902.2316».IsMetricallyRigid`
- `Papers.«arxiv-0902.2316».areEquivalentCodes_of_isMetricallyRigid`
- `Papers.«arxiv-0902.2316».theorem2_isMetricallyRigid_of_containsTDesign`

## Source correspondence

- `main.tex`, Section 1 (lines 115–172) & Section 2 (line 384):
  - Binary vectors $E^n$, Hamming distance, weight, and support $\mathrm{supp}(x)$ (lines 117–123):
    `BinaryWord`, `hammingDist`, `hammingNorm`, `TauCeti.wordSupport`, `mem_wordSupport_iff_eq_one`.
  - Code with parameters $(n, M, d)$ and reduced code (lines 126–128):
    `IsCodeWithParams`, `IsReducedCode`.
  - $(\lambda, n, k, t)$-design / $t$-$(n, k, \lambda)$-design contained in a code (lines 131–134,
    169–171): `Finset.IsTDesign`, `ContainsTDesign`.
  - Minimal distance graph and $d$-adjacent codewords (lines 136–141):
    `minDistGraph`, `AreDAdjacent`.
  - Automorphisms of $E^n$, equivalent codes, code isometries, and weak isometries (lines 143–153):
    `IsSpaceAutomorphism`, `AreEquivalentCodes`, `IsCodeIsometry`, `AreIsometricCodes`,
    `IsWeakIsometry`, `AreWeaklyIsometricCodes`,
    `areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso`.
  - Metrical rigidity, equivalence of metrically rigid isometric codes, and Theorem 2 (lines
    163–171, 384): `IsMetricallyRigid`, `areEquivalentCodes_of_isMetricallyRigid`,
    `theorem2_isMetricallyRigid_of_containsTDesign`.
-/

public section

namespace Papers.arxiv_0902_2316

open Finset Function SimpleGraph TauCeti PaperLib.InformationTheory.Coding

/-! ### 1. Binary Word Space $E^n$ and Support Identities -/

section BinaryWords

/-- The binary word space $E^n = (\mathrm{Fin}\ n \to \mathrm{ZMod}\ 2)$ of binary vectors of
length `n`. -/
abbrev BinaryWord (n : ℕ) : Type := Fin n → ZMod 2

variable {n : ℕ}

/-- In `ZMod 2`, an element is nonzero if and only if it equals `1`. -/
@[scoped simp]
lemma zmod2_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  revert a
  decide

/-- In `ZMod 2`, an element is not `1` if and only if it equals `0`. -/
@[scoped simp]
lemma zmod2_ne_one_iff {a : ZMod 2} : a ≠ 1 ↔ a = 0 := by
  revert a
  decide

/-- Every element of `ZMod 2` satisfies `a + a = 0`. -/
@[scoped simp]
lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

/-- A coordinate `i : Fin n` lies in `wordSupport x` if and only if `x i = 1`. -/
@[scoped grind =]
lemma mem_wordSupport_iff_eq_one {x : BinaryWord n} {i : Fin n} :
    i ∈ wordSupport x ↔ x i = 1 := by
  rw [mem_wordSupport, zmod2_ne_zero_iff]

/-- A coordinate `i : Fin n` does not lie in `wordSupport x` if and only if `x i = 0`. -/
lemma notMem_wordSupport_iff_eq_zero {x : BinaryWord n} {i : Fin n} :
    i ∉ wordSupport x ↔ x i = 0 := by
  rw [mem_wordSupport, not_not]

/-- Two binary words are equal if and only if their supports are equal. -/
theorem wordSupport_inj {x y : BinaryWord n} :
    wordSupport x = wordSupport y ↔ x = y := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hi : i ∈ wordSupport x ↔ i ∈ wordSupport y := by rw [h]
  rcases eq_or_ne (x i) 0 with hx | hx <;> rcases eq_or_ne (y i) 0 with hy | hy
  · rw [hx, hy]
  · exfalso
    exact (mem_wordSupport.mp (hi.mpr (mem_wordSupport.mpr hy))) hx
  · exfalso
    exact (mem_wordSupport.mp (hi.mp (mem_wordSupport.mpr hx))) hy
  · rw [zmod2_ne_zero_iff.mp hx, zmod2_ne_zero_iff.mp hy]

/-- The support of the zero word is empty. -/
@[scoped simp]
theorem wordSupport_zero : wordSupport (0 : BinaryWord n) = ∅ := by
  ext i
  simp

/-- In `ZMod 2`, subtraction agrees with addition. -/
@[scoped simp]
lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  revert a b
  decide

/-- For binary words `x, y : BinaryWord n`, subtraction agrees with addition. -/
@[scoped simp]
lemma binaryWord_sub_eq_add (x y : BinaryWord n) : x - y = x + y := by
  ext i
  exact zmod2_sub_eq_add (x i) (y i)

/-- Every binary word satisfies `x + x = 0`. -/
@[scoped simp]
lemma binaryWord_add_self (x : BinaryWord n) : x + x = 0 := by
  ext i
  exact zmod2_add_self (x i)

/-- The Hamming distance between two binary words equals the Hamming weight of their sum. -/
theorem hammingDist_eq_hammingNorm_add (x y : BinaryWord n) :
    hammingDist x y = hammingNorm (x + y) := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, binaryWord_sub_eq_add]

/-- Translation by a fixed binary word `a` preserves Hamming distance. -/
@[scoped simp]
theorem hammingDist_add_right (x y a : BinaryWord n) :
    hammingDist (x + a) (y + a) = hammingDist x y := by
  rw [hammingDist_eq_hammingNorm_add, hammingDist_eq_hammingNorm_add]
  congr 1
  ext i
  change (x i + a i) + (y i + a i) = x i + y i
  generalize x i = u; generalize y i = v; generalize a i = w
  revert u v w
  decide

/-- Translation on the left by a fixed binary word `a` preserves Hamming distance. -/
@[scoped simp]
theorem hammingDist_add_left (a x y : BinaryWord n) :
    hammingDist (a + x) (a + y) = hammingDist x y := by
  rw [add_comm a x, add_comm a y, hammingDist_add_right]

/-- The support of `x + y` is the symmetric difference of `wordSupport x` and `wordSupport y`. -/
theorem wordSupport_add_eq_symmDiff (x y : BinaryWord n) :
    wordSupport (x + y) = symmDiff (wordSupport x) (wordSupport y) := by
  ext i
  simp only [mem_wordSupport, Finset.mem_symmDiff, Pi.add_apply]
  generalize x i = a; generalize y i = b
  revert a b
  decide

/-- The set of coordinates in `wordSupport x` where `y` is zero is `wordSupport x \ wordSupport y`,
and the set of coordinates outside `wordSupport x` where `y` is nonzero is
`wordSupport y \ wordSupport x`; their sizes sum to `hammingDist x y`. -/
theorem card_sdiff_add_card_sdiff_eq_hammingDist (x y : BinaryWord n) :
    #(wordSupport x \ wordSupport y) + #(wordSupport y \ wordSupport x) = hammingDist x y := by
  rw [hammingDist_eq_hammingNorm_add, ← card_wordSupport (x + y), wordSupport_add_eq_symmDiff,
    Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]

/-- Weight balance identity between two binary words `x` and `y`:
`hammingNorm y + #(wordSupport x \ wordSupport y) =
  hammingNorm x + #(wordSupport y \ wordSupport x)`. -/
theorem hammingNorm_add_card_sdiff_eq (x y : BinaryWord n) :
    hammingNorm y + #(wordSupport x \ wordSupport y) =
      hammingNorm x + #(wordSupport y \ wordSupport x) := by
  rw [← card_wordSupport x, ← card_wordSupport y]
  have hx := Finset.card_sdiff_add_card_inter (wordSupport x) (wordSupport y)
  have hy := Finset.card_sdiff_add_card_inter (wordSupport y) (wordSupport x)
  rw [Finset.inter_comm (wordSupport y) (wordSupport x)] at hy
  omega

/-- Fundamental binary Hamming weight-distance-intersection identity:
`hammingNorm x + hammingNorm y = hammingDist x y + 2 * #(wordSupport x ∩ wordSupport y)`. -/
theorem hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter (x y : BinaryWord n) :
    hammingNorm x + hammingNorm y =
      hammingDist x y + 2 * #(wordSupport x ∩ wordSupport y) :=
  (Coding.hammingDist_add_two_mul_card_inter_wordSupport x y).symm

/-- Parity of Hamming weights and distance: `hammingNorm x + hammingNorm y` and `hammingDist x y`
have the same parity. -/
theorem even_hammingNorm_add_iff_even_hammingDist (x y : BinaryWord n) :
    Even (hammingNorm x + hammingNorm y) ↔ Even (hammingDist x y) := by
  rw [hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter]
  simp [Nat.even_add]

end BinaryWords

/-! ### 2. Codes, Parameters, Reduced Codes, Designs, and Minimal Distance Graphs -/

section CodeDefs

variable {n : ℕ}

/-- A subset `C ⊆ E^n` is a *code with parameters* `(n, M, d)` if `|C| = M` and the minimal
Hamming distance between distinct codewords of `C` equals `d`. -/
def IsCodeWithParams (n M d : ℕ) (C : Finset (BinaryWord n)) : Prop :=
  C.card = M ∧ (C : Set (BinaryWord n)).hammingMinDist = d

/-- Definitional expansion of `IsCodeWithParams`. -/
theorem isCodeWithParams_def (n M d : ℕ) (C : Finset (BinaryWord n)) :
    IsCodeWithParams n M d C ↔
      C.card = M ∧ (C : Set (BinaryWord n)).hammingMinDist = d := Iff.rfl

/-- Characterization of `IsCodeWithParams`. -/
@[simp, grind =]
theorem isCodeWithParams_iff {n M d : ℕ} {C : Finset (BinaryWord n)} :
    IsCodeWithParams n M d C ↔
      C.card = M ∧ (C : Set (BinaryWord n)).hammingMinDist = d := Iff.rfl

/-- A binary code `C ⊆ E^n` is *reduced* if it contains the all-zero vector `0`. -/
def IsReducedCode (C : Finset (BinaryWord n)) : Prop :=
  (0 : BinaryWord n) ∈ C

/-- Definitional expansion of `IsReducedCode`. -/
theorem isReducedCode_def (C : Finset (BinaryWord n)) :
    IsReducedCode C ↔ (0 : BinaryWord n) ∈ C := Iff.rfl

/-- Characterization of `IsReducedCode`. -/
@[simp, grind =]
theorem isReducedCode_iff {C : Finset (BinaryWord n)} :
    IsReducedCode C ↔ (0 : BinaryWord n) ∈ C := Iff.rfl

/-- The finset of codewords of `C` having Hamming weight `k`. -/
def weightSubcode (C : Finset (BinaryWord n)) (k : ℕ) : Finset (BinaryWord n) :=
  C.filter fun x ↦ hammingNorm x = k

/-- Definitional expansion of `weightSubcode`. -/
theorem weightSubcode_def (C : Finset (BinaryWord n)) (k : ℕ) :
    weightSubcode C k = C.filter fun x ↦ hammingNorm x = k := by
  rfl

/-- Membership in `weightSubcode C k`. -/
@[simp, grind =]
theorem mem_weightSubcode {C : Finset (BinaryWord n)} {k : ℕ} {x : BinaryWord n} :
    x ∈ weightSubcode C k ↔ x ∈ C ∧ hammingNorm x = k := by
  simp [weightSubcode]

/-- Every weight-`k` subcode of `C` is a subset of `C`. -/
theorem weightSubcode_subset (C : Finset (BinaryWord n)) (k : ℕ) :
    weightSubcode C k ⊆ C :=
  Finset.filter_subset _ C

/-- The family of coordinate supports of all weight-`k` codewords of `C`. -/
def weightSupportBlocks (C : Finset (BinaryWord n)) (k : ℕ) : Finset (Finset (Fin n)) :=
  (weightSubcode C k).image wordSupport

/-- Definitional expansion of `weightSupportBlocks`. -/
theorem weightSupportBlocks_def (C : Finset (BinaryWord n)) (k : ℕ) :
    weightSupportBlocks C k = (weightSubcode C k).image wordSupport := by
  rfl

/-- Membership in `weightSupportBlocks C k`. -/
@[simp, grind =]
theorem mem_weightSupportBlocks {C : Finset (BinaryWord n)} {k : ℕ} {β : Finset (Fin n)} :
    β ∈ weightSupportBlocks C k ↔ ∃ u ∈ weightSubcode C k, wordSupport u = β :=
  Finset.mem_image

/-- The cardinality of `weightSupportBlocks C k` equals the cardinality of `weightSubcode C k`. -/
@[simp]
theorem card_weightSupportBlocks (C : Finset (BinaryWord n)) (k : ℕ) :
    #(weightSupportBlocks C k) = #(weightSubcode C k) :=
  Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp

/-- A binary code `C ⊆ E^n` *contains a `t`-(n, k, l)-design* if `t ≤ k ≤ n` and there exists a
subcollection `D ⊆ C` of weight-`k` codewords of `C` whose support blocks form a
`t`-(n, k, l)-design (`Finset.IsTDesign t n k l (D.image wordSupport)`). -/
def ContainsTDesign (t n k l : ℕ) (C : Finset (BinaryWord n)) : Prop :=
  t ≤ k ∧ k ≤ n ∧ ∃ D ⊆ C, (∀ x ∈ D, hammingNorm x = k) ∧ (D.image wordSupport).IsTDesign t n k l

/-- Definitional expansion of `ContainsTDesign`. -/
theorem containsTDesign_def (t n k l : ℕ) (C : Finset (BinaryWord n)) :
    ContainsTDesign t n k l C ↔
      t ≤ k ∧ k ≤ n ∧ ∃ D ⊆ C, (∀ x ∈ D, hammingNorm x = k) ∧
        (D.image wordSupport).IsTDesign t n k l := Iff.rfl

/-- Characterization of `ContainsTDesign`. -/
theorem containsTDesign_iff {t n k l : ℕ} {C : Finset (BinaryWord n)} :
    ContainsTDesign t n k l C ↔
      t ≤ k ∧ k ≤ n ∧ ∃ D ⊆ C, (∀ x ∈ D, hammingNorm x = k) ∧
        (D.image wordSupport).IsTDesign t n k l := Iff.rfl

/-- If the full weight-`k` support family `weightSupportBlocks C k` forms a `t`-(n, k, l)-design
with `t ≤ k ≤ n`, then `C` contains a `t`-(n, k, l)-design. -/
theorem containsTDesign_of_weightSupportBlocks {t k l : ℕ} {C : Finset (BinaryWord n)}
    (htk : t ≤ k) (hkn : k ≤ n) (hB : (weightSupportBlocks C k).IsTDesign t n k l) :
    ContainsTDesign t n k l C :=
  ⟨htk, hkn, weightSubcode C k, filter_subset _ _, fun _ hx ↦ (mem_weightSubcode.mp hx).2, hB⟩

/-- Downward strength reduction for `ContainsTDesign`: if `C` contains a `t`-(n, k, l)-design
and `s ≤ t`, then `C` contains an `s`-design with index
`l * (n - s).choose (t - s) / (k - s).choose (t - s)`. -/
theorem ContainsTDesign.of_le {s t k l : ℕ} {C : Finset (BinaryWord n)}
    (hC : ContainsTDesign t n k l C) (hst : s ≤ t) :
    ContainsTDesign s n k (l * (n - s).choose (t - s) / (k - s).choose (t - s)) C := by
  rcases hC with ⟨htk, hkn, D, hDC, hDw, hDdes⟩
  exact ⟨hst.trans htk, hkn, D, hDC, hDw, hDdes.of_le hst htk hkn⟩

/-- Two codewords `x, y` of `C` are *$d$-adjacent* if their Hamming distance equals the code
distance `hammingMinDist C`. -/
def AreDAdjacent (C : Finset (BinaryWord n)) (x y : BinaryWord n) : Prop :=
  x ∈ C ∧ y ∈ C ∧ hammingDist x y = (C : Set (BinaryWord n)).hammingMinDist

/-- Definitional expansion of `AreDAdjacent`. -/
theorem areDAdjacent_def (C : Finset (BinaryWord n)) (x y : BinaryWord n) :
    AreDAdjacent C x y ↔
      x ∈ C ∧ y ∈ C ∧ hammingDist x y = (C : Set (BinaryWord n)).hammingMinDist := Iff.rfl

/-- Characterization of `AreDAdjacent`. -/
@[simp, grind =]
theorem areDAdjacent_iff {C : Finset (BinaryWord n)} {x y : BinaryWord n} :
    AreDAdjacent C x y ↔
      x ∈ C ∧ y ∈ C ∧ hammingDist x y = (C : Set (BinaryWord n)).hammingMinDist := Iff.rfl

/-- The *minimal distance graph* of a code `C`, whose vertices are the codewords `x : C` and where
two distinct vertices are adjacent if and only if the Hamming distance between them equals the
code distance `hammingMinDist C`. -/
def minDistGraph (C : Finset (BinaryWord n)) : SimpleGraph C where
  Adj x y := x ≠ y ∧ hammingDist x.1 y.1 = (C : Set (BinaryWord n)).hammingMinDist
  symm := ⟨fun _ _ ⟨hne, hd⟩ ↦ ⟨hne.symm, by rw [hammingDist_comm, hd]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency in `minDistGraph C`. -/
@[simp, grind =]
theorem minDistGraph_adj {C : Finset (BinaryWord n)} {x y : C} :
    (minDistGraph C).Adj x y ↔
      x ≠ y ∧ hammingDist x.1 y.1 = (C : Set (BinaryWord n)).hammingMinDist := by
  rfl

/-- When `0 < hammingMinDist C`, two codewords `x, y : C` are adjacent in `minDistGraph C`
if and only if `hammingDist x.1 y.1 = hammingMinDist C`. -/
theorem minDistGraph_adj_iff_of_pos {C : Finset (BinaryWord n)}
    (hd : 0 < (C : Set (BinaryWord n)).hammingMinDist) {x y : C} :
    (minDistGraph C).Adj x y ↔
      hammingDist x.1 y.1 = (C : Set (BinaryWord n)).hammingMinDist := by
  rw [minDistGraph_adj]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rintro rfl
  simp only [hammingDist_self] at h
  omega

end CodeDefs

/-! ### 3. Space Automorphisms, Code Equivalence, Isometries, and Weak Isometries -/

section IsometriesAndEquivalence

variable {n : ℕ}

/-- An *automorphism* (isometry) of the binary Hamming space $E^n$ is a bijection
`F : BinaryWord n ≃ BinaryWord n` preserving Hamming distance on all pairs of words. -/
def IsSpaceAutomorphism (F : BinaryWord n ≃ BinaryWord n) : Prop :=
  ∀ x y : BinaryWord n, hammingDist (F x) (F y) = hammingDist x y

/-- Definitional expansion of `IsSpaceAutomorphism`. -/
theorem isSpaceAutomorphism_def (F : BinaryWord n ≃ BinaryWord n) :
    IsSpaceAutomorphism F ↔
      ∀ x y : BinaryWord n, hammingDist (F x) (F y) = hammingDist x y := Iff.rfl

/-- Characterization of `IsSpaceAutomorphism`. -/
@[simp, grind =]
theorem isSpaceAutomorphism_iff {F : BinaryWord n ≃ BinaryWord n} :
    IsSpaceAutomorphism F ↔
      ∀ x y : BinaryWord n, hammingDist (F x) (F y) = hammingDist x y := Iff.rfl

/-- The identity equivalence on $E^n$ is a space automorphism. -/
theorem isSpaceAutomorphism_refl : IsSpaceAutomorphism (Equiv.refl (BinaryWord n)) :=
  fun _ _ ↦ rfl

/-- The inverse of a space automorphism is a space automorphism. -/
theorem IsSpaceAutomorphism.symm {F : BinaryWord n ≃ BinaryWord n} (hF : IsSpaceAutomorphism F) :
    IsSpaceAutomorphism F.symm := by
  intro x y
  have := hF (F.symm x) (F.symm y)
  simpa using this.symm

/-- The composition of two space automorphisms is a space automorphism. -/
theorem IsSpaceAutomorphism.trans {F G : BinaryWord n ≃ BinaryWord n}
    (hF : IsSpaceAutomorphism F) (hG : IsSpaceAutomorphism G) :
    IsSpaceAutomorphism (F.trans G) :=
  fun x y ↦ (hG (F x) (F y)).trans (hF x y)

/-- The canonical automorphism of $E^n$ given by a coordinate permutation `σ : Equiv.Perm (Fin n)`
followed by translation by `a : BinaryWord n`: `x ↦ (x ∘ σ) + a`. -/
def spaceAutomorphismOfPermAdd (σ : Equiv.Perm (Fin n)) (a : BinaryWord n) :
    BinaryWord n ≃ BinaryWord n where
  toFun x := (x ∘ σ) + a
  invFun y := (y + a) ∘ σ.symm
  left_inv x := by
    ext i
    simp [Function.comp_apply, add_assoc]
  right_inv y := by
    ext i
    simp [Function.comp_apply, add_assoc]

/-- Evaluation of `spaceAutomorphismOfPermAdd σ a` on a word `x`. -/
@[simp]
theorem spaceAutomorphismOfPermAdd_apply (σ : Equiv.Perm (Fin n)) (a x : BinaryWord n) :
    spaceAutomorphismOfPermAdd σ a x = (x ∘ σ) + a := by
  rfl

/-- Evaluation of `(spaceAutomorphismOfPermAdd σ a).symm` on a word `y`. -/
@[simp]
theorem spaceAutomorphismOfPermAdd_symm_apply (σ : Equiv.Perm (Fin n)) (a y : BinaryWord n) :
    (spaceAutomorphismOfPermAdd σ a).symm y = (y + a) ∘ σ.symm := by
  rfl

/-- Every coordinate-permutation-plus-translation map `spaceAutomorphismOfPermAdd σ a` is a
space automorphism of $E^n$. -/
theorem isSpaceAutomorphism_spaceAutomorphismOfPermAdd (σ : Equiv.Perm (Fin n))
    (a : BinaryWord n) :
    IsSpaceAutomorphism (spaceAutomorphismOfPermAdd σ a) := by
  intro x y
  simp only [spaceAutomorphismOfPermAdd_apply, hammingDist_add_right, Equiv.hammingDist_comp]

/-- Every `TauCeti.hammingIsometry e τ` on $E^n$ is a space automorphism. -/
theorem isSpaceAutomorphism_hammingIsometry (e : Equiv.Perm (Fin n))
    (τ : Fin n → Equiv.Perm (ZMod 2)) :
    IsSpaceAutomorphism (TauCeti.hammingIsometry e τ) :=
  fun x y ↦ TauCeti.hammingDist_hammingIsometry e τ x y

/-- Identifying `spaceAutomorphismOfPermAdd σ a` with `TauCeti.hammingIsometry`. -/
theorem spaceAutomorphismOfPermAdd_eq_hammingIsometry (σ : Equiv.Perm (Fin n)) (a : BinaryWord n) :
    spaceAutomorphismOfPermAdd σ a =
      TauCeti.hammingIsometry σ (fun j ↦ Equiv.addRight (a j)) := by
  ext x j
  simp [TauCeti.hammingIsometry_apply]

private def unitBitWord (i : Fin n) : BinaryWord n :=
  fun j ↦ if j = i then 1 else 0

@[simp]
private lemma unitBitWord_self (i : Fin n) : unitBitWord i i = 1 := by
  simp [unitBitWord]

private lemma unitBitWord_of_ne {i j : Fin n} (h : j ≠ i) : unitBitWord i j = 0 := by
  simp [unitBitWord, h]

private lemma wordSupport_unitBitWord (i : Fin n) : wordSupport (unitBitWord i) = {i} := by
  ext j
  simp [unitBitWord]

private lemma hammingNorm_unitBitWord (i : Fin n) : hammingNorm (unitBitWord i) = 1 := by
  rw [← card_wordSupport, wordSupport_unitBitWord, Finset.card_singleton]

private lemma unitBitWord_injective : Function.Injective (unitBitWord (n := n)) := by
  intro i₁ i₂ h
  have := congrArg wordSupport h
  simpa [wordSupport_unitBitWord] using this

/-- Characterization of space automorphisms of $E^n$: a map `F : BinaryWord n ≃ BinaryWord n`
preserves Hamming distance if and only if it is of the form `x ↦ (x ∘ σ) + a` for a coordinate
permutation `σ : Equiv.Perm (Fin n)` and a translation word `a : BinaryWord n`. -/
theorem isSpaceAutomorphism_iff_exists_perm_add {F : BinaryWord n ≃ BinaryWord n} :
    IsSpaceAutomorphism F ↔
      ∃ (σ : Equiv.Perm (Fin n)) (a : BinaryWord n), F = spaceAutomorphismOfPermAdd σ a := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · let a : BinaryWord n := F 0
    let G : BinaryWord n → BinaryWord n := fun x ↦ F x + a
    have hG0 : G 0 = 0 := by simp [G, a]
    have hGdist : ∀ x y, hammingDist (G x) (G y) = hammingDist x y := by
      intro x y
      simp only [G, hammingDist_add_right, hF x y]
    have hGnorm : ∀ x, hammingNorm (G x) = hammingNorm x := by
      intro x
      rw [← hammingDist_zero_right, ← hG0, hGdist, hammingDist_zero_right]
    have hex_coord : ∀ i : Fin n, ∃ j : Fin n, G (unitBitWord i) = unitBitWord j := by
      intro i
      have hcard : #(wordSupport (G (unitBitWord i))) = 1 := by
        rw [card_wordSupport, hGnorm, hammingNorm_unitBitWord]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
      refine ⟨j, wordSupport_inj.mp ?_⟩
      rw [hj, wordSupport_unitBitWord]
    choose π hπ using hex_coord
    have hπ_inj : Function.Injective π := by
      intro i₁ i₂ h12
      have hd : hammingDist (G (unitBitWord i₁)) (G (unitBitWord i₂)) = 0 := by
        rw [hπ i₁, hπ i₂, h12, hammingDist_self]
      rw [hGdist] at hd
      exact unitBitWord_injective (hammingDist_eq_zero.mp hd)
    let σ_inv : Equiv.Perm (Fin n) := Equiv.ofBijective π
      ((Finite.injective_iff_bijective).mp hπ_inj)
    let σ : Equiv.Perm (Fin n) := σ_inv.symm
    refine ⟨σ, a, Equiv.ext fun x ↦ ?_⟩
    have hGx : ∀ j : Fin n, G x (σ_inv j) = x j := by
      intro j
      have h1 : hammingDist (G x) (unitBitWord (σ_inv j)) =
          hammingDist x (unitBitWord j) := by
        have hπj : G (unitBitWord j) = unitBitWord (σ_inv j) := hπ j
        rw [← hπj, hGdist]
      have hdist_single : ∀ (w : BinaryWord n) (k : Fin n),
          hammingNorm w + 1 =
            hammingDist w (unitBitWord k) + 2 * (if w k = 1 then 1 else 0) := by
        intro w k
        have := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter w (unitBitWord k)
        rw [hammingNorm_unitBitWord k, wordSupport_unitBitWord k] at this
        have hinter : #(wordSupport w ∩ {k}) = if w k = 1 then 1 else 0 := by
          by_cases hwk : w k = 1
          · have hk : k ∈ wordSupport w := mem_wordSupport_iff_eq_one.mpr hwk
            simp [hwk]
          · have hk : k ∉ wordSupport w := by
              rw [mem_wordSupport_iff_eq_one]; exact hwk
            simp [Finset.inter_singleton_of_notMem hk, hwk]
        rwa [hinter] at this
      have hL := hdist_single (G x) (σ_inv j)
      have hR := hdist_single x j
      rw [h1, hGnorm x] at hL
      rcases eq_or_ne (G x (σ_inv j)) 1 with hL1 | hL0 <;>
        rcases eq_or_ne (x j) 1 with hR1 | hR0
      · rw [hL1, hR1]
      · simp only [hL1, hR0, ↓reduceIte] at hL hR
        omega
      · simp only [hL0, hR1, ↓reduceIte] at hL hR
        omega
      · rw [zmod2_ne_one_iff.mp hL0, zmod2_ne_one_iff.mp hR0]
    ext k
    have hk := hGx (σ k)
    have hσ : σ_inv (σ k) = k := σ_inv.apply_symm_apply k
    rw [hσ] at hk
    have hG_def : F x k = G x k + a k := by
      simp [G, add_assoc]
    rw [hG_def, hk]
    rfl
  · rintro ⟨σ, a, rfl⟩
    exact isSpaceAutomorphism_spaceAutomorphismOfPermAdd σ a

/-- Characterization of space automorphisms of $E^n$ via `TauCeti.hammingIsometry`. -/
theorem isSpaceAutomorphism_iff_exists_hammingIsometry {F : BinaryWord n ≃ BinaryWord n} :
    IsSpaceAutomorphism F ↔
      ∃ (e : Equiv.Perm (Fin n)) (τ : Fin n → Equiv.Perm (ZMod 2)),
        F = TauCeti.hammingIsometry e τ := by
  refine ⟨fun hF ↦ ?_, ?_⟩
  · rcases isSpaceAutomorphism_iff_exists_perm_add.mp hF with ⟨σ, a, rfl⟩
    exact ⟨σ, fun j ↦ Equiv.addRight (a j), spaceAutomorphismOfPermAdd_eq_hammingIsometry σ a⟩
  · rintro ⟨e, τ, rfl⟩
    exact isSpaceAutomorphism_hammingIsometry e τ

/-- Two codes `C₁` and `C₂` of length `n` are *equivalent* if there exists an automorphism `F` of
$E^n$ such that `F(C₁) = C₂`. -/
def AreEquivalentCodes (C₁ C₂ : Finset (BinaryWord n)) : Prop :=
  ∃ F : BinaryWord n ≃ BinaryWord n, IsSpaceAutomorphism F ∧ C₁.image F = C₂

/-- Definitional expansion of `AreEquivalentCodes`. -/
theorem areEquivalentCodes_def (C₁ C₂ : Finset (BinaryWord n)) :
    AreEquivalentCodes C₁ C₂ ↔
      ∃ F : BinaryWord n ≃ BinaryWord n, IsSpaceAutomorphism F ∧ C₁.image F = C₂ := Iff.rfl

/-- Characterization of `AreEquivalentCodes`. -/
theorem areEquivalentCodes_iff {C₁ C₂ : Finset (BinaryWord n)} :
    AreEquivalentCodes C₁ C₂ ↔
      ∃ F : BinaryWord n ≃ BinaryWord n, IsSpaceAutomorphism F ∧ C₁.image F = C₂ := Iff.rfl

/-- Code equivalence is reflexive. -/
theorem AreEquivalentCodes.refl (C : Finset (BinaryWord n)) : AreEquivalentCodes C C :=
  ⟨Equiv.refl _, isSpaceAutomorphism_refl, by simp⟩

/-- Code equivalence is symmetric. -/
theorem AreEquivalentCodes.symm {C₁ C₂ : Finset (BinaryWord n)} (h : AreEquivalentCodes C₁ C₂) :
    AreEquivalentCodes C₂ C₁ := by
  rcases h with ⟨F, hF, rfl⟩
  refine ⟨F.symm, hF.symm, ?_⟩
  ext x
  simp [Finset.mem_image]

/-- Code equivalence is transitive. -/
theorem AreEquivalentCodes.trans {C₁ C₂ C₃ : Finset (BinaryWord n)}
    (h₁₂ : AreEquivalentCodes C₁ C₂) (h₂₃ : AreEquivalentCodes C₂ C₃) :
    AreEquivalentCodes C₁ C₃ := by
  rcases h₁₂ with ⟨F, hF, rfl⟩
  rcases h₂₃ with ⟨G, hG, rfl⟩
  refine ⟨F.trans G, hF.trans hG, ?_⟩
  rw [Finset.image_image]
  rfl

/-- A mapping `I : C₁ → C₂` between two codes `C₁` and `C₂` is an *isometry* if
`hammingDist (I x) (I y) = hammingDist x y` for all `x, y ∈ C₁`. -/
def IsCodeIsometry (C₁ C₂ : Finset (BinaryWord n)) (I : C₁ → C₂) : Prop :=
  ∀ x y : C₁, hammingDist (I x).1 (I y).1 = hammingDist x.1 y.1

/-- Definitional expansion of `IsCodeIsometry`. -/
theorem isCodeIsometry_def (C₁ C₂ : Finset (BinaryWord n)) (I : C₁ → C₂) :
    IsCodeIsometry C₁ C₂ I ↔
      ∀ x y : C₁, hammingDist (I x).1 (I y).1 = hammingDist x.1 y.1 := Iff.rfl

/-- Characterization of `IsCodeIsometry`. -/
@[simp, grind =]
theorem isCodeIsometry_iff {C₁ C₂ : Finset (BinaryWord n)} {I : C₁ → C₂} :
    IsCodeIsometry C₁ C₂ I ↔
      ∀ x y : C₁, hammingDist (I x).1 (I y).1 = hammingDist x.1 y.1 := Iff.rfl

/-- Every code isometry `I : C₁ → C₂` is injective. -/
theorem IsCodeIsometry.injective {C₁ C₂ : Finset (BinaryWord n)} {I : C₁ → C₂}
    (hI : IsCodeIsometry C₁ C₂ I) : Function.Injective I := by
  intro x y hxy
  ext1
  apply hammingDist_eq_zero.mp
  rw [← hI x y, hxy, hammingDist_self]

/-- Two codes `C₁` and `C₂` are *isometric* if there exists a bijective isometry `I : C₁ ≃ C₂`. -/
def AreIsometricCodes (C₁ C₂ : Finset (BinaryWord n)) : Prop :=
  ∃ I : C₁ ≃ C₂, IsCodeIsometry C₁ C₂ I

/-- Definitional expansion of `AreIsometricCodes`. -/
theorem areIsometricCodes_def (C₁ C₂ : Finset (BinaryWord n)) :
    AreIsometricCodes C₁ C₂ ↔ ∃ I : C₁ ≃ C₂, IsCodeIsometry C₁ C₂ I := Iff.rfl

/-- Characterization of `AreIsometricCodes`. -/
theorem areIsometricCodes_iff {C₁ C₂ : Finset (BinaryWord n)} :
    AreIsometricCodes C₁ C₂ ↔ ∃ I : C₁ ≃ C₂, IsCodeIsometry C₁ C₂ I := Iff.rfl

/-- When `#C₁ = #C₂`, two codes `C₁` and `C₂` are isometric if and only if there exists a mapping
`I : C₁ → C₂` that is a code isometry. -/
theorem areIsometricCodes_iff_exists_map_of_card_eq {C₁ C₂ : Finset (BinaryWord n)}
    (hcard : C₁.card = C₂.card) :
    AreIsometricCodes C₁ C₂ ↔ ∃ I : C₁ → C₂, IsCodeIsometry C₁ C₂ I := by
  refine ⟨fun ⟨I, hI⟩ ↦ ⟨I, hI⟩, fun ⟨I, hI⟩ ↦ ?_⟩
  have hbij : Function.Bijective I :=
    (Fintype.bijective_iff_injective_and_card I).mpr ⟨hI.injective, by simpa using hcard⟩
  exact ⟨Equiv.ofBijective I hbij, hI⟩

/-- Being isometric is reflexive. -/
theorem AreIsometricCodes.refl (C : Finset (BinaryWord n)) : AreIsometricCodes C C :=
  ⟨Equiv.refl C, fun _ _ ↦ rfl⟩

/-- Being isometric is symmetric. -/
theorem AreIsometricCodes.symm {C₁ C₂ : Finset (BinaryWord n)} (h : AreIsometricCodes C₁ C₂) :
    AreIsometricCodes C₂ C₁ := by
  rcases h with ⟨I, hI⟩
  refine ⟨I.symm, fun x y ↦ ?_⟩
  have := hI (I.symm x) (I.symm y)
  simpa using this.symm

/-- Being isometric is transitive. -/
theorem AreIsometricCodes.trans {C₁ C₂ C₃ : Finset (BinaryWord n)}
    (h₁₂ : AreIsometricCodes C₁ C₂) (h₂₃ : AreIsometricCodes C₂ C₃) :
    AreIsometricCodes C₁ C₃ := by
  rcases h₁₂ with ⟨I, hI⟩
  rcases h₂₃ with ⟨J, hJ⟩
  exact ⟨I.trans J, fun x y ↦ (hJ (I x) (I y)).trans (hI x y)⟩

/-- Equivalent codes are isometric. -/
theorem AreEquivalentCodes.areIsometricCodes {C₁ C₂ : Finset (BinaryWord n)}
    (h : AreEquivalentCodes C₁ C₂) : AreIsometricCodes C₁ C₂ := by
  rcases h with ⟨F, hF, rfl⟩
  let I : C₁ ≃ (C₁.image F) :=
    { toFun := fun x ↦ ⟨F x.1, Finset.mem_image_of_mem F x.2⟩
      invFun := fun y ↦ ⟨F.symm y.1, by
        rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  exact ⟨I, fun x y ↦ hF x.1 y.1⟩

/-- A mapping `J : C₁ → C₂` of two codes `C₁` and `C₂` is a *weak isometry* if for all `x, y ∈ C₁`,
`hammingDist x y = d ↔ hammingDist (J x) (J y) = d`, where `d` is the code distance of `C₁`. -/
def IsWeakIsometry (C₁ C₂ : Finset (BinaryWord n)) (J : C₁ → C₂) : Prop :=
  ∀ x y : C₁,
    hammingDist x.1 y.1 = (C₁ : Set (BinaryWord n)).hammingMinDist ↔
      hammingDist (J x).1 (J y).1 = (C₁ : Set (BinaryWord n)).hammingMinDist

/-- Definitional expansion of `IsWeakIsometry`. -/
theorem isWeakIsometry_def (C₁ C₂ : Finset (BinaryWord n)) (J : C₁ → C₂) :
    IsWeakIsometry C₁ C₂ J ↔
      ∀ x y : C₁,
        hammingDist x.1 y.1 = (C₁ : Set (BinaryWord n)).hammingMinDist ↔
          hammingDist (J x).1 (J y).1 = (C₁ : Set (BinaryWord n)).hammingMinDist := Iff.rfl

/-- Characterization of `IsWeakIsometry`. -/
@[simp, grind =]
theorem isWeakIsometry_iff {C₁ C₂ : Finset (BinaryWord n)} {J : C₁ → C₂} :
    IsWeakIsometry C₁ C₂ J ↔
      ∀ x y : C₁,
        hammingDist x.1 y.1 = (C₁ : Set (BinaryWord n)).hammingMinDist ↔
          hammingDist (J x).1 (J y).1 = (C₁ : Set (BinaryWord n)).hammingMinDist := Iff.rfl

/-- Every code isometry `I : C₁ → C₂` is a weak isometry. -/
theorem IsCodeIsometry.isWeakIsometry {C₁ C₂ : Finset (BinaryWord n)} {I : C₁ → C₂}
    (hI : IsCodeIsometry C₁ C₂ I) : IsWeakIsometry C₁ C₂ I := by
  intro x y
  rw [hI x y]

/-- Two codes `C₁` and `C₂` with the same code distance are *weakly isometric* if there exists a
bijective weak isometry `J : C₁ ≃ C₂`. -/
def AreWeaklyIsometricCodes (C₁ C₂ : Finset (BinaryWord n)) : Prop :=
  (C₁ : Set (BinaryWord n)).hammingMinDist = (C₂ : Set (BinaryWord n)).hammingMinDist ∧
    ∃ J : C₁ ≃ C₂, IsWeakIsometry C₁ C₂ J

/-- Definitional expansion of `AreWeaklyIsometricCodes`. -/
theorem areWeaklyIsometricCodes_def (C₁ C₂ : Finset (BinaryWord n)) :
    AreWeaklyIsometricCodes C₁ C₂ ↔
      (C₁ : Set (BinaryWord n)).hammingMinDist = (C₂ : Set (BinaryWord n)).hammingMinDist ∧
        ∃ J : C₁ ≃ C₂, IsWeakIsometry C₁ C₂ J := Iff.rfl

/-- Characterization of `AreWeaklyIsometricCodes`. -/
theorem areWeaklyIsometricCodes_iff {C₁ C₂ : Finset (BinaryWord n)} :
    AreWeaklyIsometricCodes C₁ C₂ ↔
      (C₁ : Set (BinaryWord n)).hammingMinDist = (C₂ : Set (BinaryWord n)).hammingMinDist ∧
        ∃ J : C₁ ≃ C₂, IsWeakIsometry C₁ C₂ J := Iff.rfl

/-- Two codes `C₁` and `C₂` with equal positive code distance `d > 0` are weakly isometric if and
only if their minimal distance graphs `minDistGraph C₁` and `minDistGraph C₂` are isomorphic. -/
theorem areWeaklyIsometricCodes_iff_nonempty_minDistGraph_iso
    {C₁ C₂ : Finset (BinaryWord n)}
    (hd : (C₁ : Set (BinaryWord n)).hammingMinDist = (C₂ : Set (BinaryWord n)).hammingMinDist)
    (hpos : 0 < (C₁ : Set (BinaryWord n)).hammingMinDist) :
    AreWeaklyIsometricCodes C₁ C₂ ↔ Nonempty (minDistGraph C₁ ≃g minDistGraph C₂) := by
  have hpos₂ : 0 < (C₂ : Set (BinaryWord n)).hammingMinDist := hd ▸ hpos
  refine ⟨fun ⟨_, J, hJ⟩ ↦ ⟨{ toEquiv := J, map_rel_iff' := ?_ }⟩,
    fun ⟨iso⟩ ↦ ⟨hd, iso.toEquiv, fun x y ↦ ?_⟩⟩
  · intro x y
    rw [minDistGraph_adj_iff_of_pos hpos, minDistGraph_adj_iff_of_pos hpos₂, ← hd]
    exact (hJ x y).symm
  · by_cases hxy : x = y
    · subst hxy
      simp
    · rw [← minDistGraph_adj_iff_of_pos hpos, ← iso.map_rel_iff,
        minDistGraph_adj_iff_of_pos hpos₂, hd]
      rfl

/-! ### 4. Metrical Rigidity -/

/-- A binary code `C ⊆ E^n` is *metrically rigid* if every isometry `I : C → E^n` can be extended
to an automorphism `F` of the whole space $E^n$. -/
def IsMetricallyRigid (C : Finset (BinaryWord n)) : Prop :=
  ∀ I : C → BinaryWord n,
    (∀ x y : C, hammingDist (I x) (I y) = hammingDist x.1 y.1) →
      ∃ F : BinaryWord n ≃ BinaryWord n, IsSpaceAutomorphism F ∧ ∀ x : C, F x.1 = I x

/-- Definitional expansion of `IsMetricallyRigid`. -/
theorem isMetricallyRigid_def (C : Finset (BinaryWord n)) :
    IsMetricallyRigid C ↔
      ∀ I : C → BinaryWord n,
        (∀ x y : C, hammingDist (I x) (I y) = hammingDist x.1 y.1) →
          ∃ F : BinaryWord n ≃ BinaryWord n, IsSpaceAutomorphism F ∧ ∀ x : C, F x.1 = I x :=
  Iff.rfl

/-- Characterization of `IsMetricallyRigid`. -/
theorem isMetricallyRigid_iff {C : Finset (BinaryWord n)} :
    IsMetricallyRigid C ↔
      ∀ I : C → BinaryWord n,
        (∀ x y : C, hammingDist (I x) (I y) = hammingDist x.1 y.1) →
          ∃ F : BinaryWord n ≃ BinaryWord n, IsSpaceAutomorphism F ∧ ∀ x : C, F x.1 = I x :=
  Iff.rfl

/-- Metrical rigidity is invariant under space automorphisms of $E^n$. -/
theorem IsMetricallyRigid.image_spaceAutomorphism {C : Finset (BinaryWord n)}
    (hC : IsMetricallyRigid C) {G : BinaryWord n ≃ BinaryWord n} (hG : IsSpaceAutomorphism G) :
    IsMetricallyRigid (C.image G) := by
  intro I hI
  let e : C → C.image G := fun x ↦ ⟨G x.1, Finset.mem_image_of_mem G x.2⟩
  obtain ⟨F, hF, hFI⟩ := hC (I ∘ e) (fun x y ↦ by
    simp only [Function.comp_apply, hI (e x) (e y), e, hG x.1 y.1])
  refine ⟨G.symm.trans F, hG.symm.trans hF, fun y ↦ ?_⟩
  rcases Finset.mem_image.mp y.2 with ⟨x, hx, hxy⟩
  have h1 := hFI ⟨x, hx⟩
  simp only [Equiv.trans_apply, Function.comp_apply, e] at h1 ⊢
  have hy : (⟨G x, Finset.mem_image_of_mem G hx⟩ : C.image G) = y := Subtype.ext hxy
  rw [← hxy, G.symm_apply_apply, h1, hy]

/-- Any two metrically rigid isometric codes (or whenever one of two isometric codes is metrically
rigid) are equivalent. -/
theorem areEquivalentCodes_of_isMetricallyRigid {C₁ C₂ : Finset (BinaryWord n)}
    (hrig : IsMetricallyRigid C₁) (hiso : AreIsometricCodes C₁ C₂) :
    AreEquivalentCodes C₁ C₂ := by
  rcases hiso with ⟨I, hI⟩
  obtain ⟨F, hF, hFI⟩ := hrig (fun x ↦ (I x).1) hI
  refine ⟨F, hF, ?_⟩
  ext y
  simp only [Finset.mem_image]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hxy, hFI ⟨x, hx⟩]
    exact (I ⟨x, hx⟩).2
  · let x := I.symm ⟨y, hy⟩
    refine ⟨x.1, x.2, ?_⟩
    rw [hFI x]
    simp [x]

/-! ### 5. Theorem 2: Metrical Rigidity of Codes Containing a $2$-$(n, k, \lambda)$-Design -/

private lemma sum_card_inter_eq_sum_filter {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → Finset β) (W : Finset β) :
    ∑ x ∈ S, #(f x ∩ W) = ∑ j ∈ W, #(S.filter fun x ↦ j ∈ f x) := by
  calc
    ∑ x ∈ S, #(f x ∩ W)
      = ∑ x ∈ S, ∑ j ∈ W, if j ∈ f x then 1 else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp [and_comm]
    _ = ∑ j ∈ W, ∑ x ∈ S, if j ∈ f x then 1 else 0 := Finset.sum_comm
    _ = ∑ j ∈ W, #(S.filter fun x ↦ j ∈ f x) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter, Finset.card_eq_sum_ones]

private lemma exists_mem_le_mul_card_filter {α β : Type*} [DecidableEq β]
    {S : Finset α} {f : α → Finset β} {W : Finset β} {k : ℕ}
    (hW : #W = k) (hk : 0 < k) (hinter : ∀ x ∈ S, 1 ≤ #(f x ∩ W)) :
    ∃ j ∈ W, #S ≤ k * #(S.filter fun x ↦ j ∈ f x) := by
  have hne : W.Nonempty := Finset.card_pos.mp (hW ▸ hk)
  have hsum : #S ≤ ∑ j ∈ W, #(S.filter fun x ↦ j ∈ f x) := by
    rw [← sum_card_inter_eq_sum_filter]
    calc
      #S = ∑ _x ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, #(f x ∩ W) := Finset.sum_le_sum hinter
  by_contra! hlt
  have hmul : k * ∑ j ∈ W, #(S.filter fun x ↦ j ∈ f x) < k * #S := by
    calc
      k * ∑ j ∈ W, #(S.filter fun x ↦ j ∈ f x)
        = ∑ j ∈ W, k * #(S.filter fun x ↦ j ∈ f x) := by rw [Finset.mul_sum]
      _ < ∑ _j ∈ W, #S := Finset.sum_lt_sum_of_nonempty hne hlt
      _ = k * #S := by simp [hW]
  have hle : k * #S ≤ k * ∑ j ∈ W, #(S.filter fun x ↦ j ∈ f x) :=
    Nat.mul_le_mul_left k hsum
  omega

private lemma card_filter_pair_wordSupport_eq {D : Finset (BinaryWord n)} {k l : ℕ}
    (hDdes : (D.image wordSupport).IsTDesign 2 n k l) {i j : Fin n} (hij : i ≠ j) :
    #(D.filter fun x ↦ i ∈ wordSupport x ∧ j ∈ wordSupport x) = l := by
  have hbibd : (D.image wordSupport).IsBIBD n k l := hDdes
  have h1 := hbibd.card_filter_pair_eq hij
  rw [← h1, Finset.filter_image]
  exact (Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp).symm

private lemma card_filter_single_wordSupport_mul_eq {D : Finset (BinaryWord n)} {k l : ℕ}
    (hDdes : (D.image wordSupport).IsTDesign 2 n k l) (i : Fin n) :
    #(D.filter fun x ↦ i ∈ wordSupport x) * (k - 1) = l * (n - 1) := by
  have h1 := hDdes.card_filter_subset_mul_choose_eq (Finset.card_singleton i) (by decide)
  change #((D.image wordSupport).filter ({i} ⊆ ·)) * (k - 1).choose 1 =
    l * (n - 1).choose 1 at h1
  rw [Nat.choose_one_right, Nat.choose_one_right] at h1
  rw [← h1]
  congr 1
  rw [Finset.filter_image, Finset.card_image_of_injective _ fun _ _ ↦ wordSupport_inj.mp]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.singleton_subset_iff]

private lemma sum_inter_star_eq {D : Finset (BinaryWord n)} {k l : ℕ}
    (hDdes : (D.image wordSupport).IsTDesign 2 n k l) (i : Fin n) (W : Finset (Fin n)) :
    ∑ x ∈ D.filter (fun x ↦ i ∈ wordSupport x), #(wordSupport x ∩ W) =
      (if i ∈ W then #(D.filter fun x ↦ i ∈ wordSupport x) else 0) + #(W.erase i) * l := by
  let S := D.filter fun x ↦ i ∈ wordSupport x
  change ∑ x ∈ S, #(wordSupport x ∩ W) = (if i ∈ W then #S else 0) + #(W.erase i) * l
  rw [sum_card_inter_eq_sum_filter]
  have hpair : ∀ j ∈ W.erase i, #(S.filter fun x ↦ j ∈ wordSupport x) = l := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hfilter : S.filter (fun x ↦ j ∈ wordSupport x) =
        D.filter (fun x ↦ i ∈ wordSupport x ∧ j ∈ wordSupport x) := by
      ext x
      simp [S, and_assoc]
    rw [hfilter]
    exact card_filter_pair_wordSupport_eq hDdes hji.symm
  by_cases hi : i ∈ W
  · simp only [hi, ↓reduceIte]
    rw [← Finset.sum_erase_add _ _ hi, add_comm]
    congr 1
    · congr 1
      exact Finset.filter_eq_self.mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
    · rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul]
  · rw [Finset.erase_eq_of_notMem hi]
    simp only [hi, ↓reduceIte, zero_add]
    have hpair' : ∀ j ∈ W, #(S.filter fun x ↦ j ∈ wordSupport x) = l := by
      intro j hj
      exact hpair j (Finset.mem_erase.mpr ⟨fun h ↦ hi (h ▸ hj), hj⟩)
    rw [Finset.sum_congr rfl hpair', Finset.sum_const, smul_eq_mul]

/-- **Theorem 2** (Avgustinovich–Solov'eva [4]): Any reduced binary code `C` of length `n` that
contains a $2$-$(n, k, \lambda)$-design is metrically rigid for $n \ge k^4$. -/
theorem theorem2_isMetricallyRigid_of_containsTDesign {k l : ℕ} {C : Finset (BinaryWord n)}
    (hred : IsReducedCode C) (hdes : ContainsTDesign 2 n k l C) (hn : k ^ 4 ≤ n) :
    IsMetricallyRigid C := by
  rcases hdes with ⟨htk, hkn, D, hDC, hDw, hDdes⟩
  have hl_pos : 0 < l := hDdes.pos
  have hk_pos : 0 < k := by omega
  have hkn_lt : k < n := by
    have : k * 1 < k * k ^ 3 := by
      refine Nat.mul_lt_mul_of_pos_left ?_ hk_pos
      calc
        1 < 2 ^ 3 := by decide
        _ ≤ k ^ 3 := Nat.pow_le_pow_left htk 3
    have hk4 : k * k ^ 3 = k ^ 4 := by ring
    omega
  intro I hI
  let a : BinaryWord n := I ⟨0, hred⟩
  let G : C → BinaryWord n := fun x ↦ I x + a
  have hG0 : G ⟨0, hred⟩ = 0 := by simp [G, a]
  have hGdist : ∀ x y : C, hammingDist (G x) (G y) = hammingDist x.1 y.1 := by
    intro x y
    simp only [G, hammingDist_add_right, hI x y]
  have hGnorm : ∀ x : C, hammingNorm (G x) = hammingNorm x.1 := by
    intro x
    rw [← hammingDist_zero_right, ← hG0, hGdist x ⟨0, hred⟩, hammingDist_zero_right]
  have hGinter : ∀ x y : C,
      #(wordSupport (G x) ∩ wordSupport (G y)) = #(wordSupport x.1 ∩ wordSupport y.1) := by
    intro x y
    have h1 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter (G x) (G y)
    have h2 := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul_inter x.1 y.1
    rw [hGnorm x, hGnorm y, hGdist x y] at h1
    omega
  let φ : BinaryWord n → Finset (Fin n) := fun x ↦
    if hx : x ∈ C then wordSupport (G ⟨x, hx⟩) else ∅
  have hφ_eq : ∀ (x : BinaryWord n) (hx : x ∈ C), φ x = wordSupport (G ⟨x, hx⟩) :=
    fun x hx ↦ by simp [φ, hx]
  have hφ_card : ∀ x ∈ D, #(φ x) = k := by
    intro x hx
    rw [hφ_eq x (hDC hx), card_wordSupport, hGnorm ⟨x, hDC hx⟩, hDw x hx]
  have hφ_inter : ∀ x ∈ D, ∀ y ∈ D,
      #(φ x ∩ φ y) = #(wordSupport x ∩ wordSupport y) := by
    intro x hx y hy
    rw [hφ_eq x (hDC hx), hφ_eq y (hDC hy)]
    exact hGinter ⟨x, hDC hx⟩ ⟨y, hDC hy⟩
  let S : Fin n → Finset (BinaryWord n) := fun i ↦ D.filter fun x ↦ i ∈ wordSupport x
  have hS_mul : ∀ i : Fin n, #(S i) * (k - 1) = l * (n - 1) :=
    card_filter_single_wordSupport_mul_eq hDdes
  have hS_gt_l : ∀ i : Fin n, l < #(S i) := by
    intro i
    have h1 := hS_mul i
    have : l * (k - 1) < l * (n - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hl_pos
    rw [← h1] at this
    exact (Nat.mul_lt_mul_right (by omega)).mp this
  have hS_pos : ∀ i : Fin n, 0 < #(S i) := fun i ↦ lt_trans hl_pos (hS_gt_l i)
  have hex_star : ∀ i : Fin n, ∃ j₀ : Fin n, ∀ x ∈ S i, j₀ ∈ φ x := by
    intro i
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hS_pos i)
    have hx₀D : x₀ ∈ D := (Finset.mem_filter.mp hx₀).1
    have hinter₀ : ∀ x ∈ S i, 1 ≤ #(φ x ∩ φ x₀) := by
      intro x hx
      have hxD : x ∈ D := (Finset.mem_filter.mp hx).1
      rw [hφ_inter x hxD x₀ hx₀D]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hx₀).2⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_le⟩ :=
      exists_mem_le_mul_card_filter (hφ_card x₀ hx₀D) hk_pos hinter₀
    refine ⟨j₀, fun w hw ↦ ?_⟩
    by_contra hw_not
    let T := (S i).filter fun x ↦ j₀ ∈ φ x
    have hwD : w ∈ D := (Finset.mem_filter.mp hw).1
    have hinter_w : ∀ x ∈ T, 1 ≤ #(φ x ∩ φ w) := by
      intro x hx
      have hxS : x ∈ S i := (Finset.mem_filter.mp hx).1
      have hxD : x ∈ D := (Finset.mem_filter.mp hxS).1
      rw [hφ_inter x hxD w hwD]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hxS).2, (Finset.mem_filter.mp hw).2⟩⟩
    obtain ⟨j₁, hj₁_mem, hj₁_le⟩ :=
      exists_mem_le_mul_card_filter (hφ_card w hwD) hk_pos hinter_w
    have hj₁_ne : j₁ ≠ j₀ := fun h ↦ hw_not (h ▸ hj₁_mem)
    let U := T.filter fun x ↦ j₁ ∈ φ x
    have hSU : #(S i) ≤ k ^ 2 * #U := by
      calc
        #(S i) ≤ k * #T := hj₀_le
        _ ≤ k * (k * #U) := Nat.mul_le_mul_left k hj₁_le
        _ = k ^ 2 * #U := by ring
    have hU_pos : 0 < #U := by
      by_contra! hU0
      have hU_eq : #U = 0 := Nat.le_zero.mp hU0
      rw [hU_eq, mul_zero] at hSU
      exact (hS_pos i).not_ge hSU
    obtain ⟨x₁, hx₁U⟩ := Finset.card_pos.mp hU_pos
    have hx₁T : x₁ ∈ T := (Finset.mem_filter.mp hx₁U).1
    have hx₁S : x₁ ∈ S i := (Finset.mem_filter.mp hx₁T).1
    have hx₁D : x₁ ∈ D := (Finset.mem_filter.mp hx₁S).1
    have hx₁_i : i ∈ wordSupport x₁ := (Finset.mem_filter.mp hx₁S).2
    have hU_sub : U ⊆ (wordSupport x₁ \ {i}).biUnion
        (fun i' ↦ D.filter fun x ↦ i ∈ wordSupport x ∧ i' ∈ wordSupport x) := by
      intro x hxU
      have hxT : x ∈ T := (Finset.mem_filter.mp hxU).1
      have hxS : x ∈ S i := (Finset.mem_filter.mp hxT).1
      have hxD : x ∈ D := (Finset.mem_filter.mp hxS).1
      have hx_i : i ∈ wordSupport x := (Finset.mem_filter.mp hxS).2
      have h2 : 2 ≤ #(wordSupport x ∩ wordSupport x₁) := by
        rw [← hφ_inter x hxD x₁ hx₁D]
        have hsub : {j₁, j₀} ⊆ φ x ∩ φ x₁ := by
          rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxU).2, (Finset.mem_filter.mp hx₁U).2⟩,
            Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hxT).2, (Finset.mem_filter.mp hx₁T).2⟩⟩
        simpa [Finset.card_pair hj₁_ne] using Finset.card_le_card hsub
      have h1 : 1 ≤ #((wordSupport x ∩ wordSupport x₁).erase i) := by
        have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hx_i, hx₁_i⟩)
        omega
      obtain ⟨i', hi'⟩ := Finset.card_pos.mp h1
      have hi'_ne : i' ≠ i := (Finset.mem_erase.mp hi').1
      have hi'_inter : i' ∈ wordSupport x ∩ wordSupport x₁ := (Finset.mem_erase.mp hi').2
      rw [Finset.mem_biUnion]
      refine ⟨i', Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hi'_inter).2,
        Finset.notMem_singleton.mpr hi'_ne⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hxD, hx_i, (Finset.mem_inter.mp hi'_inter).1⟩
    have hU_le : #U ≤ (k - 1) * l := by
      calc
        #U ≤ #((wordSupport x₁ \ {i}).biUnion
          (fun i' ↦ D.filter fun x ↦ i ∈ wordSupport x ∧ i' ∈ wordSupport x)) :=
          Finset.card_le_card hU_sub
        _ ≤ ∑ i' ∈ wordSupport x₁ \ {i},
            #(D.filter fun x ↦ i ∈ wordSupport x ∧ i' ∈ wordSupport x) :=
          Finset.card_biUnion_le
        _ = ∑ _i' ∈ wordSupport x₁ \ {i}, l := by
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hi'_ne : i ≠ i' := Ne.symm (Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hi').2)
          exact card_filter_pair_wordSupport_eq hDdes hi'_ne
        _ = #(wordSupport x₁ \ {i}) * l := by simp
        _ = (k - 1) * l := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx₁_i),
            Finset.card_singleton, card_wordSupport, hDw x₁ hx₁D]
    have hmul_ineq : l * (n - 1) ≤ k ^ 2 * (k - 1) ^ 2 * l := by
      calc
        l * (n - 1) = #(S i) * (k - 1) := (hS_mul i).symm
        _ ≤ (k ^ 2 * #U) * (k - 1) := Nat.mul_le_mul_right (k - 1) hSU
        _ = k ^ 2 * (k - 1) * #U := by ring
        _ ≤ k ^ 2 * (k - 1) * ((k - 1) * l) := Nat.mul_le_mul_left _ hU_le
        _ = k ^ 2 * (k - 1) ^ 2 * l := by ring
    have hn_le : n - 1 ≤ k ^ 2 * (k - 1) ^ 2 := by
      have : l * (n - 1) ≤ l * (k ^ 2 * (k - 1) ^ 2) := by
        linarith
      exact (Nat.mul_le_mul_left_iff hl_pos).mp this
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hpoly : (m + 2) ^ 2 * (m + 2 - 1) ^ 2 + 1 < (m + 2) ^ 4 := by
      change (m + 2) ^ 2 * (m + 1) ^ 2 + 1 < (m + 2) ^ 4
      linarith [show 0 ≤ m ^ 3 from Nat.zero_le _, show 0 ≤ m ^ 2 from Nat.zero_le _,
        show 0 ≤ m from Nat.zero_le _]
    omega
  choose π hπ using hex_star
  have hπ_inj : Function.Injective π := by
    intro i₁ i₂ h12
    by_contra hne
    have hnot_sub : ¬ S i₁ ⊆ D.filter (fun x ↦ i₁ ∈ wordSupport x ∧ i₂ ∈ wordSupport x) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [card_filter_pair_wordSupport_eq hDdes hne] at hle
      exact (hS_gt_l i₁).not_ge hle
    obtain ⟨x₁, hx₁S, hx₁_not⟩ := Finset.not_subset.mp hnot_sub
    have hx₁D : x₁ ∈ D := (Finset.mem_filter.mp hx₁S).1
    have hx₁_i₁ : i₁ ∈ wordSupport x₁ := (Finset.mem_filter.mp hx₁S).2
    have hx₁_not_i₂ : i₂ ∉ wordSupport x₁ := fun h ↦
      hx₁_not (Finset.mem_filter.mpr ⟨hx₁D, hx₁_i₁, h⟩)
    have hS₂_sub : S i₂ ⊆ (wordSupport x₁).biUnion
        (fun i' ↦ D.filter fun y ↦ i₂ ∈ wordSupport y ∧ i' ∈ wordSupport y) := by
      intro y hyS₂
      have hyD : y ∈ D := (Finset.mem_filter.mp hyS₂).1
      have hy_i₂ : i₂ ∈ wordSupport y := (Finset.mem_filter.mp hyS₂).2
      have h1 : 1 ≤ #(wordSupport x₁ ∩ wordSupport y) := by
        rw [← hφ_inter x₁ hx₁D y hyD]
        refine Finset.card_pos.mpr ⟨π i₁, Finset.mem_inter.mpr ⟨hπ i₁ x₁ hx₁S, ?_⟩⟩
        rw [h12]
        exact hπ i₂ y hyS₂
      obtain ⟨i', hi'⟩ := Finset.card_pos.mp h1
      rw [Finset.mem_biUnion]
      exact ⟨i', (Finset.mem_inter.mp hi').1,
        Finset.mem_filter.mpr ⟨hyD, hy_i₂, (Finset.mem_inter.mp hi').2⟩⟩
    have hS₂_le : #(S i₂) ≤ k * l := by
      calc
        #(S i₂) ≤ #((wordSupport x₁).biUnion
          (fun i' ↦ D.filter fun y ↦ i₂ ∈ wordSupport y ∧ i' ∈ wordSupport y)) :=
          Finset.card_le_card hS₂_sub
        _ ≤ ∑ i' ∈ wordSupport x₁,
            #(D.filter fun y ↦ i₂ ∈ wordSupport y ∧ i' ∈ wordSupport y) :=
          Finset.card_biUnion_le
        _ = ∑ _i' ∈ wordSupport x₁, l := by
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          have hi'_ne : i₂ ≠ i' := fun h ↦ hx₁_not_i₂ (h ▸ hi')
          exact card_filter_pair_wordSupport_eq hDdes hi'_ne
        _ = #(wordSupport x₁) * l := by simp
        _ = k * l := by rw [card_wordSupport, hDw x₁ hx₁D]
    have hmul_ineq : l * (n - 1) ≤ k * (k - 1) * l := by
      calc
        l * (n - 1) = #(S i₂) * (k - 1) := (hS_mul i₂).symm
        _ ≤ (k * l) * (k - 1) := Nat.mul_le_mul_right (k - 1) hS₂_le
        _ = k * (k - 1) * l := by ring
    have hn_le : n - 1 ≤ k * (k - 1) := by
      have : l * (n - 1) ≤ l * (k * (k - 1)) := by linarith
      exact (Nat.mul_le_mul_left_iff hl_pos).mp this
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hpoly : (m + 2) * (m + 2 - 1) + 1 < (m + 2) ^ 4 := by
      change (m + 2) * (m + 1) + 1 < (m + 2) ^ 4
      linarith [show 0 ≤ m ^ 4 from Nat.zero_le _, show 0 ≤ m ^ 3 from Nat.zero_le _,
        show 0 ≤ m ^ 2 from Nat.zero_le _, show 0 ≤ m from Nat.zero_le _]
    omega
  let σ_inv : Equiv.Perm (Fin n) := Equiv.ofBijective π
    ((Finite.injective_iff_bijective).mp hπ_inj)
  let σ : Equiv.Perm (Fin n) := σ_inv.symm
  have hφ_image : ∀ x ∈ D, φ x = (wordSupport x).image σ_inv := by
    intro x hxD
    refine (Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_).symm
    · rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact hπ i x (Finset.mem_filter.mpr ⟨hxD, hi⟩)
    · rw [hφ_card x hxD, Finset.card_image_of_injective _ σ_inv.injective,
        card_wordSupport, hDw x hxD]
  refine ⟨spaceAutomorphismOfPermAdd σ a, isSpaceAutomorphism_spaceAutomorphismOfPermAdd σ a,
    fun c ↦ ?_⟩
  have hGc_supp : wordSupport (G c) = (wordSupport c.1).image σ_inv := by
    let W₁ := wordSupport c.1
    let W₂ := (wordSupport (G c)).image σ
    have hW_card : #W₂ = #W₁ := by
      simp only [W₂, W₁, Finset.card_image_of_injective _ σ.injective,
        card_wordSupport, hGnorm c]
    have hW_eq : W₁ = W₂ := by
      ext i
      have hsum_eq : ∑ x ∈ S i, #(wordSupport x ∩ W₁) = ∑ x ∈ S i, #(wordSupport x ∩ W₂) := by
        refine Finset.sum_congr rfl fun x hxS ↦ ?_
        have hxD : x ∈ D := (Finset.mem_filter.mp hxS).1
        have h1 : #(wordSupport x ∩ W₁) = #(φ x ∩ wordSupport (G c)) := by
          rw [hφ_eq x (hDC hxD)]
          exact (hGinter ⟨x, hDC hxD⟩ c).symm
        rw [h1, hφ_image x hxD]
        have himg : (wordSupport x).image σ_inv ∩ wordSupport (G c) =
            (wordSupport x ∩ W₂).image σ_inv := by
          ext j
          simp only [Finset.mem_inter, Finset.mem_image, W₂]
          refine ⟨fun ⟨⟨i', hi', hi'j⟩, hj⟩ ↦ ⟨i', ⟨hi', ⟨j, hj, ?_⟩⟩, hi'j⟩,
            fun ⟨i', ⟨hi', ⟨j', hj', hj'i'⟩⟩, hi'j⟩ ↦ ⟨⟨i', hi', hi'j⟩, ?_⟩⟩
          · rw [← hi'j]; exact σ_inv.symm_apply_apply i'
          · have : j = j' := by
              rw [← hi'j, ← hj'i']
              exact σ_inv.apply_symm_apply j'
            rwa [this]
        rw [himg, Finset.card_image_of_injective _ σ_inv.injective]
      rw [sum_inter_star_eq hDdes i W₁, sum_inter_star_eq hDdes i W₂] at hsum_eq
      have hS_gt : l < #(D.filter fun x ↦ i ∈ wordSupport x) := hS_gt_l i
      by_cases hi1 : i ∈ W₁ <;> by_cases hi2 : i ∈ W₂
      · simp [hi1, hi2]
      · have h1 := Finset.card_erase_add_one hi1
        have h2 : #(W₂.erase i) = #W₂ := by rw [Finset.erase_eq_of_notMem hi2]
        simp only [hi1, hi2, ↓reduceIte, zero_add, h2, hW_card] at hsum_eq
        have : #(W₁.erase i) * l + l = #W₁ * l := by
          calc
            #(W₁.erase i) * l + l = (#(W₁.erase i) + 1) * l := by ring
            _ = #W₁ * l := by rw [h1]
        omega
      · have h2 := Finset.card_erase_add_one hi2
        have h1 : #(W₁.erase i) = #W₁ := by rw [Finset.erase_eq_of_notMem hi1]
        simp only [hi1, hi2, ↓reduceIte, zero_add, h1] at hsum_eq
        have : #(W₂.erase i) * l + l = #W₁ * l := by
          calc
            #(W₂.erase i) * l + l = (#(W₂.erase i) + 1) * l := by ring
            _ = #W₂ * l := by rw [h2]
            _ = #W₁ * l := by rw [hW_card]
        omega
      · simp [hi1, hi2]
    calc
      wordSupport (G c) = W₂.image σ_inv := by
        ext j
        simp only [W₂, Finset.mem_image]
        refine ⟨fun hj ↦ ⟨σ j, ⟨j, hj, rfl⟩, σ_inv.apply_symm_apply j⟩, ?_⟩
        rintro ⟨i, ⟨j', hj', rfl⟩, rfl⟩
        simpa [σ] using hj'
      _ = (wordSupport c.1).image σ_inv := by rw [← hW_eq]
  have hGc : G c = c.1 ∘ σ := by
    apply wordSupport_inj.mp
    rw [hGc_supp]
    ext j
    simp only [Finset.mem_image, mem_wordSupport_iff_eq_one, Function.comp_apply]
    refine ⟨?_, fun hj ↦ ⟨σ j, hj, σ_inv.apply_symm_apply j⟩⟩
    rintro ⟨i, hi, rfl⟩
    simpa [σ] using hi
  ext j
  have hIc : I c j = G c j + a j := by simp [G, add_assoc]
  rw [hIc, hGc, spaceAutomorphismOfPermAdd_apply]
  rfl

end IsometriesAndEquivalence

end Papers.arxiv_0902_2316
