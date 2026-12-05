module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Tanaka, "Hahn Decomposition Theorem of
   Signed Lattice Measure", arXiv:0906.0147, https://arxiv.org/abs/0906.0147. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_0147.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Hahn Decomposition Theorem for Signed Lattice Measures

This module formalizes Lemma 1, Lemma 2, the main Lattice Hahn Decomposition Theorem, and the
classical subset-lattice conclusion from Sections 3, 4, and 5 of Jun Tanaka,
*Hahn Decomposition Theorem of Signed Lattice Measure* (`arXiv:0906.0147v1`), together with
joint non-vacuity witnesses and sharpness counterexamples when double negation `(L8)` is dropped.

## Main declarations

* `Papers.arxiv_0906_0147.isPositiveLattice_of_le`,
  `Papers.arxiv_0906_0147.isPositiveLattice_sup_of_frame`,
  `Papers.arxiv_0906_0147.isPositiveLattice_iSup_of_frame`, and
  `Papers.arxiv_0906_0147.isPositiveLattice_sublattice_and_iSup`: downward closure and closure
  under finite and countable suprema of positive lattice elements (both on complete Heyting
  algebras under `IsSignedLatticeMeasure` and on standing lattices under
  `IsModularSignedLatticeMeasure` and `IsSignedLatticeMeasure`).
* `Papers.arxiv_0906_0147.exists_positiveLattice_le_of_modular_pos_lt_top` and
  `Papers.arxiv_0906_0147.exists_positiveLattice_le_of_pos_lt_top`: every measurable element $E$
  with $0 < \nu(E) < \infty$ admits a positive measurable element $A \le E$ with $0 < \nu(A)$.
* `Papers.arxiv_0906_0147.hahn_decomposition_of_modular` and
  `Papers.arxiv_0906_0147.hahn_decomposition`: Lattice Hahn Decomposition of $\top$ into a
  positive element $A$ and negative complement $B = c(A)$ with $A \sqcup B = \top$ and
  $\nu(A \sqcap B) = 0$.
* `Papers.arxiv_0906_0147.set_hahn_decomposition` and
  `Papers.arxiv_0906_0147.set_hahn_decomposition_of_modular`: classical set-lattice consequences
  $A \cup B = \mathrm{univ}$ and $A \cap B = \emptyset$.
* `Papers.arxiv_0906_0147.exists_nontrivial_signedLatticeMeasure_fin2`: concrete non-vacuity
  witness on `Set (Fin 2)` taking both strictly positive finite values and strictly negative values.
* `Papers.arxiv_0906_0147.not_lemma2_and_not_hahn_decomposition_without_involutive`: concrete
  sharpness counterexample on a lattice $\sigma$-algebra of subsets of `Fin 2` obeying `(L1)`--
  `(L5)` and `(L7)` while failing `(L6)` (by dropping `(L8)`), refuting both Lemma 2 and the Hahn
  decomposition for finite real-valued signed lattice measures.

## Source correspondence

* Lemma 1 (`\label{Le:1}`, `main.tex:213-221`): `isPositiveLattice_of_le`,
  `isPositiveLattice_sup_of_frame`, `isPositiveLattice_iSup_of_frame`,
  `isPositiveLattice_sublattice_and_iSup_of_modular`, and `isPositiveLattice_sublattice_and_iSup`.
* Lemma 2 (`\label{Le:2}`, `main.tex:224-241`): `isPositiveLattice_of_nonneg_of_lt_top`,
  `exists_positiveLattice_le_of_modular_pos_lt_top`, and `exists_positiveLattice_le_of_pos_lt_top`.
* Main Result, Section 4 (`\label{sec:4}`, `main.tex:244-257`):
  `hahn_decomposition_of_modular_ne_top`, `hahn_decomposition_of_modular`, and
  `hahn_decomposition`.
* Conclusion, Section 5 (`main.tex:260-262`): `set_hahn_decomposition` and
  `set_hahn_decomposition_of_modular`.

## Formalization Notes

1. In the proof of Lemma 2 (`main.tex:229-234`), line 229 omits the complement superscript in
   $E_k \le E \wedge \bigwedge_{j=1}^{k-1} E_j^C$, and line 232 writes $A = (\bigvee E_k)^C$ rather
   than $A = E \wedge (\bigvee E_k)^C$ (compare line 234, which evaluates $\nu(E \wedge A)$) so
   that $A \le E$ holds as claimed in `main.tex:226`. Both the exact `IsSignedLatticeMeasure`
   statement (`exists_positiveLattice_le_of_pos_lt_top`) and the full exhaustion argument for
   `IsModularSignedLatticeMeasure` (`exists_positiveLattice_le_of_modular_pos_lt_top`) are proved
   with $A = E \sqcap c(\bigsqcup_k F_k) \le E$.
2. In Section 4 (`main.tex:252`), the intermediate display prints a trailing `$= 0$` in
   $\lambda = \lim \nu(A_i) = \nu(A) = 0$, whereas line 254 immediately uses $\nu(A) = \lambda$.
   `hahn_decomposition_of_modular_ne_top` proves $\nu(A) = \lambda$ directly.
3. If `(L8)` is dropped so that `(L6)` genuinely fails while retaining `(L1)`--`(L5)` and `(L7)` on
   `Set (Fin 2)`, both Lemma 2 and the Hahn Decomposition Theorem fail even for finite real-valued
   `IsSignedLatticeMeasure`s (`not_lemma2_and_not_hahn_decomposition_without_involutive`).
-/

public section

namespace Papers.arxiv_0906_0147

open Filter Topology

universe u

/-! ### Closure Properties of Positive and Negative Lattice Elements -/

/-- Every measurable element bounded above by a positive lattice element is positive. -/
theorem isPositiveLattice_of_le {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {A B : L}
    (hA : IsPositiveLattice S ν A) (hB : B ∈ S) (hBA : B ≤ A) :
    IsPositiveLattice S ν B := by
  rw [isPositiveLattice_iff] at hA ⊢
  exact ⟨hB, fun E hE hEB ↦ hA.2 hE (hEB.trans hBA)⟩

/-- Every measurable element bounded above by a negative lattice element is negative. -/
theorem isNegativeLattice_of_le {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {A B : L}
    (hA : IsNegativeLattice S ν A) (hB : B ∈ S) (hBA : B ≤ A) :
    IsNegativeLattice S ν B := by
  rw [isNegativeLattice_iff] at hA ⊢
  exact ⟨hB, fun E hE hEB ↦ hA.2 hE (hEB.trans hBA)⟩

private def partialSup {L : Type*} [SemilatticeSup L] (A : ℕ → L) : ℕ → L
  | 0 => A 0
  | n + 1 => partialSup A n ⊔ A (n + 1)

private lemma partialSup_mem {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) {A : ℕ → L} (hA : ∀ n, A n ∈ S) :
    ∀ n, partialSup A n ∈ S
  | 0 => hA 0
  | n + 1 => S.sup_mem (partialSup_mem S hA n) (hA (n + 1))

private lemma le_partialSup_self {L : Type*} [SemilatticeSup L] (A : ℕ → L) :
    ∀ n, A n ≤ partialSup A n
  | 0 => le_rfl
  | _ + 1 => le_sup_right

private lemma partialSup_monotone {L : Type*} [SemilatticeSup L] (A : ℕ → L) :
    Monotone (partialSup A) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

private lemma iSup_partialSup_eq {L : Type*} [CompleteLattice L] (A : ℕ → L) :
    (⨆ n, partialSup A n) = ⨆ n, A n := by
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    induction n with
    | zero => exact le_iSup A 0
    | succ k ih => exact sup_le ih (le_iSup A (k + 1))
  · exact iSup_le fun n ↦ (le_partialSup_self A n).trans (le_iSup (partialSup A) n)

/-- On any complete Heyting algebra, the binary join of two positive lattice elements is positive
with respect to an `IsSignedLatticeMeasure` omitting $+\infty$ (without requiring complementation
axioms on $c$). -/
theorem isPositiveLattice_sup_of_frame {L : Type u} [CompleteLattice L] {c : L → L}
    (hFrame : IsCompleteHeytingAlgebra L)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) (hne_top : ∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)
    {A B : L} (hA : IsPositiveLattice S ν A) (hB : IsPositiveLattice S ν B) :
    IsPositiveLattice S ν (A ⊔ B) := by
  rw [isPositiveLattice_iff] at hA hB ⊢
  rcases isSignedLatticeMeasure_iff.mp hν with ⟨_, _, hmono_pos, _, hmod, _⟩
  refine ⟨S.sup_mem hA.1 hB.1, fun E hE hEAB ↦ ?_⟩
  have hAE_mem : A ⊓ E ∈ S := S.inf_mem hA.1 hE
  have hBE_mem : B ⊓ E ∈ S := S.inf_mem hB.1 hE
  have hABE_mem : A ⊓ B ⊓ E ∈ S := S.inf_mem (S.inf_mem hA.1 hB.1) hE
  have hAE_nn : 0 ≤ ν (A ⊓ E) := hA.2 hAE_mem inf_le_left
  have hBE_nn : 0 ≤ ν (B ⊓ E) := hB.2 hBE_mem inf_le_left
  have hABE_nn : 0 ≤ ν (A ⊓ B ⊓ E) :=
    hB.2 hABE_mem (inf_le_left.trans inf_le_right)
  have hle_BE : ν (A ⊓ B ⊓ E) ≤ ν (B ⊓ E) :=
    hmono_pos hABE_mem hBE_mem hABE_nn hBE_nn (inf_le_inf_right E inf_le_right)
  have hjoin : (A ⊓ E) ⊔ (B ⊓ E) = E := by
    have hdist := hFrame.iSup_inf_eq (fun b : Bool ↦ if b then A else B) E
    simp only [iSup_bool_eq, ↓reduceIte, Bool.false_eq_true] at hdist
    rw [hdist, inf_comm, inf_eq_left.mpr hEAB]
  have hmeet : (A ⊓ E) ⊓ (B ⊓ E) = A ⊓ B ⊓ E := by
    calc
      (A ⊓ E) ⊓ (B ⊓ E) = A ⊓ (E ⊓ (B ⊓ E)) := by rw [inf_assoc]
      _ = A ⊓ (B ⊓ E) := by rw [← inf_assoc E B E, inf_comm E B, inf_assoc, inf_idem]
      _ = A ⊓ B ⊓ E := (inf_assoc A B E).symm
  have hEq := hmod hAE_mem hBE_mem
  rw [hjoin, hmeet] at hEq
  lift ν (A ⊓ E) to ℝ using ⟨hne_top hAE_mem,
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hAE_nn)⟩ with rAE
  lift ν (B ⊓ E) to ℝ using ⟨hne_top hBE_mem,
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hBE_nn)⟩ with rBE
  lift ν (A ⊓ B ⊓ E) to ℝ using ⟨hne_top hABE_mem,
    ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hABE_nn)⟩ with rABE
  have hrAE_nn : 0 ≤ rAE := by exact_mod_cast hAE_nn
  have hrle : rABE ≤ rBE := by exact_mod_cast hle_BE
  rcases eq_bot_or_bot_lt (ν E) with hbotE | hbotlt
  · rw [hbotE] at hEq
    simp only [EReal.bot_add] at hEq
    rw [← EReal.coe_add] at hEq
    exact (EReal.coe_ne_bot _ hEq.symm).elim
  · lift ν E to ℝ using ⟨hne_top hE, hbotlt.ne'⟩ with rE
    have hsum : rE + rABE = rAE + rBE := by exact_mod_cast hEq
    have hrE_nn : 0 ≤ rE := by linarith
    exact_mod_cast hrE_nn

/-- On any complete Heyting algebra, the countable supremum of positive lattice elements is
positive with respect to an `IsSignedLatticeMeasure` omitting $+\infty$. -/
theorem isPositiveLattice_iSup_of_frame {L : Type u} [CompleteLattice L] {c : L → L}
    (hFrame : IsCompleteHeytingAlgebra L)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) (hne_top : ∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤)
    {A : ℕ → L} (hA : ∀ n, IsPositiveLattice S ν (A n)) :
    IsPositiveLattice S ν (⨆ n, A n) := by
  have hP : ∀ n, IsPositiveLattice S ν (partialSup A n) := by
    intro n
    induction n with
    | zero => exact hA 0
    | succ k ih => exact isPositiveLattice_sup_of_frame hFrame hν hne_top ih (hA (k + 1))
  have hSup_mem : (⨆ n, A n) ∈ S := S.iSup_mem A fun n ↦ (isPositiveLattice_iff.mp (hA n)).1
  rw [isPositiveLattice_iff]
  refine ⟨hSup_mem, fun E hE hESup ↦ ?_⟩
  let Em : ℕ → L := fun m ↦ E ⊓ partialSup A m
  have hEm_mem : ∀ m, Em m ∈ S := fun m ↦
    S.inf_mem hE (isPositiveLattice_iff.mp (hP m)).1
  have hEm_nn : ∀ m, 0 ≤ ν (Em m) := fun m ↦
    (isPositiveLattice_iff.mp (hP m)).2 (hEm_mem m) inf_le_right
  have hEm_mono : Monotone Em := fun m k hmk ↦
    inf_le_inf_left E (partialSup_monotone A hmk)
  have hEm_iSup : (⨆ m, Em m) = E := by
    dsimp [Em]
    have hdist := hFrame.iSup_inf_eq (partialSup A) E
    simp_rw [inf_comm E _]
    rw [hdist, iSup_partialSup_eq, inf_comm, inf_eq_left.mpr hESup]
  have htend := (isSignedLatticeMeasure_iff.mp hν).2.2.2.2.2 Em hEm_mem hEm_mono
  rw [hEm_iSup] at htend
  exact ge_of_tendsto' htend hEm_nn

private lemma modular_disjoint_add {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) {x y : L}
    (hx : x ∈ S) (hy : y ∈ S) (hdisj : x ⊓ y = ⊥) :
    ν (x ⊔ y) = ν x + ν y := by
  rcases isModularSignedLatticeMeasure_iff.mp hν with ⟨_, hbot, hmod, _⟩
  have hm := hmod hx hy
  rwa [hdisj, hbot, add_zero] at hm

private lemma standing_decomp {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    (E F : L) (hFE : F ≤ E) :
    F ⊔ (E ⊓ c F) = E ∧ F ⊓ (E ⊓ c F) = ⊥ := by
  have hd := isDistributiveLaw_iff.mp hL4
  have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8 F
  constructor
  · calc
      F ⊔ (E ⊓ c F) = (F ⊔ E) ⊓ (F ⊔ c F) := (hd F E (c F)).1
      _ = E ⊓ ⊤ := by rw [sup_eq_right.mpr hFE, hL5 F]
      _ = E := inf_top_eq E
  · calc
      F ⊓ (E ⊓ c F) = E ⊓ (F ⊓ c F) := by rw [← inf_assoc, inf_comm F E, inf_assoc]
      _ = E ⊓ ⊥ := by rw [hL6]
      _ = ⊥ := inf_bot_eq E

/-- Under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)`, the binary join of two
positive lattice elements is positive with respect to any `IsModularSignedLatticeMeasure`. -/
theorem isPositiveLattice_sup_of_modular {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) {A B : L}
    (hA : IsPositiveLattice S ν A) (hB : IsPositiveLattice S ν B) :
    IsPositiveLattice S ν (A ⊔ B) := by
  rw [isPositiveLattice_iff] at hA hB ⊢
  have hd := isDistributiveLaw_iff.mp hL4
  have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8 A
  refine ⟨S.sup_mem hA.1 hB.1, fun E hE hEAB ↦ ?_⟩
  have h1_mem : E ⊓ A ∈ S := S.inf_mem hE hA.1
  have h2_mem : E ⊓ c A ∈ S := S.inf_mem hE (S.compl_mem hA.1)
  have hjoin : (E ⊓ A) ⊔ (E ⊓ c A) = E := by
    rw [← (hd E A (c A)).2, hL5 A, inf_top_eq]
  have hdisj : (E ⊓ A) ⊓ (E ⊓ c A) = ⊥ := by
    calc
      (E ⊓ A) ⊓ (E ⊓ c A) = E ⊓ (A ⊓ (E ⊓ c A)) := by rw [inf_assoc]
      _ = E ⊓ (E ⊓ (A ⊓ c A)) := by rw [← inf_assoc A E (c A), inf_comm A E, inf_assoc]
      _ = ⊥ := by rw [hL6, inf_bot_eq, inf_bot_eq]
  have h2_le_B : E ⊓ c A ≤ B := by
    calc
      E ⊓ c A ≤ (A ⊔ B) ⊓ c A := inf_le_inf_right (c A) hEAB
      _ = (c A ⊓ A) ⊔ (c A ⊓ B) := by rw [inf_comm, (hd (c A) A B).2]
      _ = ⊥ ⊔ (c A ⊓ B) := by rw [inf_comm (c A) A, hL6]
      _ ≤ B := by simp [inf_le_right]
  have hEq := modular_disjoint_add hν h1_mem h2_mem hdisj
  rw [hjoin] at hEq
  rw [hEq]
  exact add_nonneg (hA.2 h1_mem inf_le_right) (hB.2 h2_mem h2_le_B)

/-- Under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)`, the countable supremum
of positive lattice elements is positive with respect to any `IsModularSignedLatticeMeasure`. -/
theorem isPositiveLattice_iSup_of_modular {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) {A : ℕ → L}
    (hA : ∀ n, IsPositiveLattice S ν (A n)) :
    IsPositiveLattice S ν (⨆ n, A n) := by
  have hFrame := isCompleteHeytingAlgebra_of_standingAxioms c hL4 hL5 hL7 hL8
  have hP : ∀ n, IsPositiveLattice S ν (partialSup A n) := by
    intro n
    induction n with
    | zero => exact hA 0
    | succ k ih =>
      exact isPositiveLattice_sup_of_modular c hL4 hL5 hL7 hL8 hν ih (hA (k + 1))
  have hSup_mem : (⨆ n, A n) ∈ S := S.iSup_mem A fun n ↦ (isPositiveLattice_iff.mp (hA n)).1
  rw [isPositiveLattice_iff]
  refine ⟨hSup_mem, fun E hE hESup ↦ ?_⟩
  let Em : ℕ → L := fun m ↦ E ⊓ partialSup A m
  have hEm_mem : ∀ m, Em m ∈ S := fun m ↦
    S.inf_mem hE (isPositiveLattice_iff.mp (hP m)).1
  have hEm_nn : ∀ m, 0 ≤ ν (Em m) := fun m ↦
    (isPositiveLattice_iff.mp (hP m)).2 (hEm_mem m) inf_le_right
  have hEm_mono : Monotone Em := fun m k hmk ↦
    inf_le_inf_left E (partialSup_monotone A hmk)
  have hEm_iSup : (⨆ m, Em m) = E := by
    dsimp [Em]
    have hdist := hFrame.iSup_inf_eq (partialSup A) E
    simp_rw [inf_comm E _]
    rw [hdist, iSup_partialSup_eq, inf_comm, inf_eq_left.mpr hESup]
  have htend := (isModularSignedLatticeMeasure_iff.mp hν).2.2.2 Em hEm_mem hEm_mono
  rw [hEm_iSup] at htend
  exact ge_of_tendsto' htend hEm_nn

/-- Under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)`, every measurable
sub-element of a positive lattice element is positive and every countable supremum of positive
lattice elements is positive with respect to any `IsModularSignedLatticeMeasure`. -/
theorem isPositiveLattice_sublattice_and_iSup_of_modular {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) :
    (∀ {A B : L}, IsPositiveLattice S ν A → B ∈ S → B ≤ A → IsPositiveLattice S ν B) ∧
      (∀ {A : ℕ → L}, (∀ n, IsPositiveLattice S ν (A n)) →
        IsPositiveLattice S ν (⨆ n, A n)) :=
  ⟨fun hA hB hBA ↦ isPositiveLattice_of_le hA hB hBA,
   fun hA ↦ isPositiveLattice_iSup_of_modular c hL4 hL5 hL7 hL8 hν hA⟩

/-- Under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)`, every measurable
sub-element of a positive lattice element is positive and every countable supremum of positive
lattice elements is positive with respect to any `IsSignedLatticeMeasure`. -/
theorem isPositiveLattice_sublattice_and_iSup {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) :
    (∀ {A B : L}, IsPositiveLattice S ν A → B ∈ S → B ≤ A → IsPositiveLattice S ν B) ∧
      (∀ {A : ℕ → L}, (∀ n, IsPositiveLattice S ν (A n)) →
        IsPositiveLattice S ν (⨆ n, A n)) :=
  isPositiveLattice_sublattice_and_iSup_of_modular c hL4 hL5 hL7 hL8 S
    hν.toIsModularSignedLatticeMeasure

/-! ### Extraction of Positive Lattice Elements (Exhaustion and Monotonicity) -/

private lemma modular_ne_bot_ne_top_of_le {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) {E F : L}
    (hE : E ∈ S) (hEb : ν E ≠ ⊥) (hEt : ν E ≠ ⊤)
    (hF : F ∈ S) (hFE : F ≤ E) : ν F ≠ ⊥ ∧ ν F ≠ ⊤ := by
  have hG : E ⊓ c F ∈ S := S.inf_mem hE (S.compl_mem hF)
  obtain ⟨hjoin, hdisj⟩ := standing_decomp c hL4 hL5 hL7 hL8 E F hFE
  have hsum := modular_disjoint_add hν hF hG hdisj
  rw [hjoin] at hsum
  rcases (isModularSignedLatticeMeasure_iff.mp hν).1 with hno_bot | hno_top
  · refine ⟨hno_bot hF, fun hFt ↦ hEt ?_⟩
    rw [hsum, hFt]
    exact EReal.top_add_of_ne_bot (hno_bot hG)
  · refine ⟨fun hFb ↦ hEb ?_, hno_top hF⟩
    rw [hsum, hFb]
    rcases eq_bot_or_bot_lt (ν (E ⊓ c F)) with hGb | hGlt
    · simp [hGb]
    · lift ν (E ⊓ c F) to ℝ using ⟨hno_top hG, hGlt.ne'⟩ with r
      simp

/-- Under `IsSignedLatticeMeasure` and the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and
`(L8)`, every measurable element $E \in S$ with $0 \le \nu(E) < \top$ is already a positive
lattice element. -/
theorem isPositiveLattice_of_nonneg_of_lt_top {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) {E : L}
    (hE : E ∈ S) (hE0 : 0 ≤ ν E) (hEt : ν E < ⊤) :
    IsPositiveLattice S ν E := by
  rw [isPositiveLattice_iff]
  refine ⟨hE, fun F hF hFE ↦ ?_⟩
  have hEb : ν E ≠ ⊥ := ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hE0)
  have hG : E ⊓ c F ∈ S := S.inf_mem hE (S.compl_mem hF)
  have hFfin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8
    hν.toIsModularSignedLatticeMeasure hE hEb hEt.ne hF hFE
  have hGfin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8
    hν.toIsModularSignedLatticeMeasure hE hEb hEt.ne hG inf_le_left
  obtain ⟨hjoin, hdisj⟩ := standing_decomp c hL4 hL5 hL7 hL8 E F hFE
  have hsum := modular_disjoint_add hν.toIsModularSignedLatticeMeasure hF hG hdisj
  rw [hjoin] at hsum
  lift ν E to ℝ using ⟨hEt.ne, hEb⟩ with rE hrE
  lift ν F to ℝ using ⟨hFfin.2, hFfin.1⟩ with rF hrF
  lift ν (E ⊓ c F) to ℝ using ⟨hGfin.2, hGfin.1⟩ with rG hrG
  have hrE0 : 0 ≤ rE := by exact_mod_cast hE0
  have hrsum : rE = rF + rG := by exact_mod_cast hsum
  by_contra hneg
  push Not at hneg
  have hrF_neg : rF < 0 := by exact_mod_cast hneg
  have hrG_pos : 0 ≤ rG := by linarith
  have hmono_pos := (isSignedLatticeMeasure_iff.mp hν).2.2.1
  have hle := hmono_pos hG hE (by rw [← hrG]; exact_mod_cast hrG_pos)
    (by rw [← hrE]; exact_mod_cast hrE0) inf_le_left
  rw [← hrG, ← hrE] at hle
  have hrGE : rG ≤ rE := by exact_mod_cast hle
  linarith

private def negSubExists {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (R : L) (n : ℕ) : Prop :=
  ∃ F ∈ S, F ≤ R ∧ ν F < ((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal)

private noncomputable def exhaustPiece {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (R : L) : L :=
  by
    classical
    exact if h : ∃ n : ℕ, negSubExists S ν R n then Classical.choose (Nat.find_spec h) else ⊥

private noncomputable def exhaustRem {L : Type*} [CompleteLattice L] (c : L → L)
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (E : L) : ℕ → L
  | 0 => E
  | k + 1 => exhaustRem c S ν E k ⊓ c (exhaustPiece S ν (exhaustRem c S ν E k))

private lemma exhaustPiece_spec {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal} (hbot : ν ⊥ = 0) (R : L) :
    exhaustPiece S ν R ∈ S ∧ exhaustPiece S ν R ≤ R ∧ ν (exhaustPiece S ν R) ≤ 0 := by
  classical
  unfold exhaustPiece
  split_ifs with h
  · obtain ⟨hmem, hle, hlt⟩ := Classical.choose_spec (Nat.find_spec h)
    refine ⟨hmem, hle, le_of_lt (hlt.trans_le ?_)⟩
    have hpos : (0 : ℝ) ≤ 1 / ((Nat.find h : ℝ) + 1) := by positivity
    exact_mod_cast neg_nonpos.mpr hpos
  · exact ⟨S.bot_mem, bot_le, by rw [hbot]⟩

private lemma exhaustRem_mem_and_le {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal} (hbot : ν ⊥ = 0) {E : L} (hE : E ∈ S) :
    ∀ k, exhaustRem c S ν E k ∈ S ∧ exhaustRem c S ν E k ≤ E
  | 0 => ⟨hE, le_rfl⟩
  | k + 1 => by
    obtain ⟨hRk_mem, hRk_le⟩ := exhaustRem_mem_and_le S hbot hE k
    have hF_mem := (exhaustPiece_spec S hbot (exhaustRem c S ν E k)).1
    exact ⟨S.inf_mem hRk_mem (S.compl_mem hF_mem), inf_le_left.trans hRk_le⟩

private def finUnionPieces {L : Type*} [CompleteLattice L] (F : ℕ → L) : ℕ → L
  | 0 => ⊥
  | m + 1 => finUnionPieces F m ⊔ F m

private lemma finUnionPieces_mem {L : Type*} [CompleteLattice L] {c : L → L}
    (S : LatticeSigmaAlgebra L c) {F : ℕ → L} (hF : ∀ k, F k ∈ S) :
    ∀ m, finUnionPieces F m ∈ S
  | 0 => S.bot_mem
  | m + 1 => S.sup_mem (finUnionPieces_mem S hF m) (hF m)

private lemma finUnionPieces_monotone {L : Type*} [CompleteLattice L] (F : ℕ → L) :
    Monotone (finUnionPieces F) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

private lemma iSup_finUnionPieces_eq {L : Type*} [CompleteLattice L] (F : ℕ → L) :
    (⨆ m, finUnionPieces F m) = ⨆ k, F k := by
  apply le_antisymm
  · refine iSup_le fun m ↦ ?_
    induction m with
    | zero => exact bot_le
    | succ k ih => exact sup_le ih (le_iSup F k)
  · exact iSup_le fun k ↦ (le_sup_right : F k ≤ finUnionPieces F (k + 1)).trans
      (le_iSup (finUnionPieces F) (k + 1))

private lemma exhaustRem_le_compl_piece {L : Type*} [CompleteLattice L] (c : L → L)
    (S : LatticeSigmaAlgebra L c) (ν : L → EReal) (E : L) {j m : ℕ} (hjm : j < m) :
    exhaustRem c S ν E m ≤ c (exhaustPiece S ν (exhaustRem c S ν E j)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
    · exact inf_le_left.trans (ih hlt)
    · exact inf_le_right

private lemma tendsto_toReal_of_tendsto_ereal_coe {u : ℕ → ℝ} {r : ℝ}
    (ht : Tendsto (fun n ↦ (u n : EReal)) atTop (𝓝 (r : EReal))) :
    Tendsto u atTop (𝓝 r) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : Set.Ioo (((r - ε : ℝ) : EReal)) (((r + ε : ℝ) : EReal)) ∈ 𝓝 (r : EReal) :=
    Ioo_mem_nhds (by exact_mod_cast sub_lt_self r hε) (by exact_mod_cast lt_add_of_pos_right r hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hmem)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hN n hn
  have hl' : r - ε < u n := by exact_mod_cast hl
  have hu' : u n < r + ε := by exact_mod_cast hu
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)`, for any
`IsModularSignedLatticeMeasure` $\nu$ and measurable element $E \in S$ with $0 < \nu(E) < \infty$,
there exists a positive lattice element $A \le E$ with $0 < \nu(A)$ (proved via exhaustion, without
requiring conditional monotonicity). -/
theorem exists_positiveLattice_le_of_modular_pos_lt_top {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) {E : L}
    (hE : E ∈ S) (hE0 : 0 < ν E) (hEt : ν E < ⊤) :
    ∃ A : L, A ≤ E ∧ IsPositiveLattice S ν A ∧ 0 < ν A := by
  classical
  have hbot : ν ⊥ = 0 := (isModularSignedLatticeMeasure_iff.mp hν).2.1
  have hEb : ν E ≠ ⊥ := ne_of_gt (EReal.bot_lt_zero.trans hE0)
  let R : ℕ → L := exhaustRem c S ν E
  let F : ℕ → L := fun k ↦ exhaustPiece S ν (R k)
  have hR_mem : ∀ k, R k ∈ S := fun k ↦ (exhaustRem_mem_and_le S hbot hE k).1
  have hR_le : ∀ k, R k ≤ E := fun k ↦ (exhaustRem_mem_and_le S hbot hE k).2
  have hF_spec : ∀ k, F k ∈ S ∧ F k ≤ R k ∧ ν (F k) ≤ 0 := fun k ↦
    exhaustPiece_spec S hbot (R k)
  let U : ℕ → L := finUnionPieces F
  have hU_mem : ∀ m, U m ∈ S := finUnionPieces_mem S fun k ↦ (hF_spec k).1
  have hU_le : ∀ m, U m ≤ E := by
    intro m
    induction m with
    | zero => exact bot_le
    | succ k ih => exact sup_le ih (((hF_spec k).2.1).trans (hR_le k))
  have hUF_disj : ∀ m, U m ⊓ F m = ⊥ := by
    intro m
    have hU_le_cFm : ∀ j < m, F j ≤ c (F m) := fun j hjm ↦ by
      have hRm : R m ≤ c (F j) := exhaustRem_le_compl_piece c S ν E hjm
      have hFm : F m ≤ c (F j) := ((hF_spec m).2.1).trans hRm
      simpa [hL8 (F j)] using hL7 hFm
    have hUm_le_cFm : U m ≤ c (F m) := by
      have haux : ∀ k ≤ m, finUnionPieces F k ≤ c (F m) := by
        intro k hk
        induction k with
        | zero => exact bot_le
        | succ j ih =>
          exact sup_le (ih (Nat.le_of_succ_le hk)) (hU_le_cFm j (Nat.lt_of_succ_le hk))
      exact haux m le_rfl
    have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8 (F m)
    exact le_bot_iff.mp ((inf_le_inf_right (F m) hUm_le_cFm).trans
      (by rw [inf_comm, hL6]))
  have hU_add : ∀ m, ν (U (m + 1)) = ν (U m) + ν (F m) := fun m ↦
    modular_disjoint_add hν (hU_mem m) (hF_spec m).1 (hUF_disj m)
  have hU_nonpos : ∀ m, ν (U m) ≤ 0 := by
    intro m
    induction m with
    | zero => simp [U, finUnionPieces, hbot]
    | succ k ih =>
      rw [hU_add k]
      exact add_nonpos ih (hF_spec k).2.2
  let Uinf : L := ⨆ k, F k
  have hUinf_mem : Uinf ∈ S := S.iSup_mem F fun k ↦ (hF_spec k).1
  have hUinf_le : Uinf ≤ E := iSup_le fun k ↦ ((hF_spec k).2.1).trans (hR_le k)
  have hUinf_fin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8 hν
    hE hEb hEt.ne hUinf_mem hUinf_le
  have htendU : Tendsto (fun m ↦ ν (U m)) atTop (𝓝 (ν Uinf)) := by
    have ht := (isModularSignedLatticeMeasure_iff.mp hν).2.2.2 U hU_mem (finUnionPieces_monotone F)
    rwa [iSup_finUnionPieces_eq] at ht
  have hUinf_nonpos : ν Uinf ≤ 0 := le_of_tendsto' htendU hU_nonpos
  have hU_coe : ∀ m, ((ν (U m)).toReal : EReal) = ν (U m) := fun m ↦ by
    have hfin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8 hν
      hE hEb hEt.ne (hU_mem m) (hU_le m)
    exact EReal.coe_toReal hfin.2 hfin.1
  have hF_coe : ∀ k, ((ν (F k)).toReal : EReal) = ν (F k) := fun k ↦ by
    have hfin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8 hν
      hE hEb hEt.ne (hF_spec k).1 (((hF_spec k).2.1).trans (hR_le k))
    exact EReal.coe_toReal hfin.2 hfin.1
  have hUinf_coe : ((ν Uinf).toReal : EReal) = ν Uinf :=
    EReal.coe_toReal hUinf_fin.2 hUinf_fin.1
  have htendU_real : Tendsto (fun m ↦ (ν (U m)).toReal) atTop (𝓝 (ν Uinf).toReal) := by
    apply tendsto_toReal_of_tendsto_ereal_coe
    simpa [hU_coe, hUinf_coe] using htendU
  have htendF_zero : Tendsto (fun k ↦ (ν (F k)).toReal) atTop (𝓝 0) := by
    have hstep : ∀ k, (ν (F k)).toReal = (ν (U (k + 1))).toReal - (ν (U k)).toReal := fun k ↦ by
      have ha := hU_add k
      rw [← hU_coe (k + 1), ← hU_coe k, ← hF_coe k, ← EReal.coe_add] at ha
      have ha' : (ν (U (k + 1))).toReal = (ν (U k)).toReal + (ν (F k)).toReal := by
        exact_mod_cast ha
      linarith
    simp_rw [hstep]
    simpa [sub_self] using (htendU_real.comp (tendsto_add_atTop_nat 1)).sub htendU_real
  let A : L := E ⊓ c Uinf
  have hA_mem : A ∈ S := S.inf_mem hE (S.compl_mem hUinf_mem)
  have hA_le_R : ∀ k, A ≤ R k := by
    intro k
    induction k with
    | zero => exact inf_le_left
    | succ j ih =>
      refine le_inf ih (inf_le_right.trans (hL7 (le_iSup F j)))
  obtain ⟨hjoinA, hdisjA⟩ := standing_decomp c hL4 hL5 hL7 hL8 E Uinf hUinf_le
  have hsumA := modular_disjoint_add hν hUinf_mem hA_mem hdisjA
  rw [hjoinA] at hsumA
  have hA_fin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8 hν
    hE hEb hEt.ne hA_mem inf_le_left
  have hA_pos : 0 < ν A := by
    have hE_coe : ((ν E).toReal : EReal) = ν E := EReal.coe_toReal hEt.ne hEb
    have hA_coe : ((ν A).toReal : EReal) = ν A := EReal.coe_toReal hA_fin.2 hA_fin.1
    rw [← hE_coe, ← hUinf_coe, ← hA_coe, ← EReal.coe_add] at hsumA
    have hrsum : (ν E).toReal = (ν Uinf).toReal + (ν A).toReal := by exact_mod_cast hsumA
    have hrE0 : 0 < (ν E).toReal := by exact_mod_cast (hE_coe.symm ▸ hE0)
    have hrU0 : (ν Uinf).toReal ≤ 0 := by exact_mod_cast (hUinf_coe.symm ▸ hUinf_nonpos)
    rw [← hA_coe]
    exact_mod_cast (by linarith : 0 < (ν A).toReal)
  refine ⟨A, inf_le_left, ?_, hA_pos⟩
  rw [isPositiveLattice_iff]
  refine ⟨hA_mem, fun G hG hGA ↦ ?_⟩
  by_contra hGneg
  push Not at hGneg
  have hGfin := modular_ne_bot_ne_top_of_le c hL4 hL5 hL7 hL8 hν
    hE hEb hEt.ne hG (hGA.trans inf_le_left)
  have hG_coe : ((ν G).toReal : EReal) = ν G := EReal.coe_toReal hGfin.2 hGfin.1
  have hrG_neg : (ν G).toReal < 0 := by exact_mod_cast (hG_coe.symm ▸ hGneg)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hrG_neg)
  have hGn : ν G < ((-(1 / ((n : ℝ) + 1)) : ℝ) : EReal) := by
    rw [← hG_coe]
    exact_mod_cast (by linarith : (ν G).toReal < -(1 / ((n : ℝ) + 1)))
  have hFk_bound : ∀ k, (ν (F k)).toReal < -(1 / ((n : ℝ) + 1)) := fun k ↦ by
    have hex : ∃ m : ℕ, negSubExists S ν (R k) m :=
      ⟨n, G, hG, hGA.trans (hA_le_R k), hGn⟩
    have hle_find : Nat.find hex ≤ n := Nat.find_min' hex ⟨G, hG, hGA.trans (hA_le_R k), hGn⟩
    have hFk_eq : F k = Classical.choose (Nat.find_spec hex) := by
      simp [F, exhaustPiece, hex]
    have hlt := (Classical.choose_spec (Nat.find_spec hex)).2.2
    rw [← hFk_eq, ← hF_coe k] at hlt
    have hlt' : (ν (F k)).toReal < -(1 / ((Nat.find hex : ℝ) + 1)) := by exact_mod_cast hlt
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((Nat.find hex : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hle_find 1
    linarith
  have hpos_eps : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [Metric.tendsto_atTop] at htendF_zero
  obtain ⟨N, hN⟩ := htendF_zero (1 / ((n : ℝ) + 1)) hpos_eps
  have hdist := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  linarith [hFk_bound N, hdist.1]

/-- Under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)`, for any
`IsSignedLatticeMeasure` $\nu$ and measurable element $E \in S$ with $0 < \nu(E) < \infty$, there
exists a positive lattice element $A \le E$ with $0 < \nu(A)$. -/
theorem exists_positiveLattice_le_of_pos_lt_top {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) {E : L}
    (hE : E ∈ S) (hE0 : 0 < ν E) (hEt : ν E < ⊤) :
    ∃ A : L, A ≤ E ∧ IsPositiveLattice S ν A ∧ 0 < ν A :=
  ⟨E, le_rfl, isPositiveLattice_of_nonneg_of_lt_top c hL4 hL5 hL7 hL8 hν hE hE0.le hEt, hE0⟩

/-! ### Main Result: Lattice Hahn Decomposition -/

private lemma modular_mono_of_positive {L : Type*} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) {X Y : L}
    (hX : X ∈ S) (hY : IsPositiveLattice S ν Y) (hXY : X ≤ Y) :
    ν X ≤ ν Y := by
  have hYp := isPositiveLattice_iff.mp hY
  have hG_mem : Y ⊓ c X ∈ S := S.inf_mem hYp.1 (S.compl_mem hX)
  obtain ⟨hjoin, hdisj⟩ := standing_decomp c hL4 hL5 hL7 hL8 Y X hXY
  have hsum := modular_disjoint_add hν hX hG_mem hdisj
  rw [hjoin] at hsum
  have hG_nn : 0 ≤ ν (Y ⊓ c X) := hYp.2 hG_mem inf_le_left
  rw [hsum]
  exact le_add_of_nonneg_right hG_nn

/-- Lattice Hahn Decomposition for a modular signed lattice measure omitting $+\infty$. -/
theorem hahn_decomposition_of_modular_ne_top {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν)
    (hne_top : ∀ ⦃x : L⦄, x ∈ S → ν x ≠ ⊤) :
    ∃ A B : L, B = c A ∧ IsPositiveLattice S ν A ∧ IsNegativeLattice S ν B ∧
      A ⊔ B = ⊤ ∧ ν (A ⊓ B) = 0 := by
  classical
  have hbot : ν ⊥ = 0 := (isModularSignedLatticeMeasure_iff.mp hν).2.1
  let PosSet : Set L := { P : L | IsPositiveLattice S ν P }
  have hbot_pos : (⊥ : L) ∈ PosSet := isPositiveLattice_bot hbot
  let lam : EReal := sSup (ν '' PosSet)
  have hlam_nn : 0 ≤ lam := by
    rw [← hbot]
    exact le_sSup ⟨⊥, hbot_pos, rfl⟩
  have hex_seq : ∃ seq : ℕ → L, (∀ n, seq n ∈ PosSet) ∧
      Tendsto (fun n ↦ ν (seq n)) atTop (𝓝 lam) := by
    rcases eq_top_or_lt_top lam with hlam_top | hlam_lt
    · have hex : ∀ n : ℕ, ∃ P ∈ PosSet, ((n : ℝ) : EReal) < ν P := fun n ↦ by
        have hlt : ((n : ℝ) : EReal) < lam := by
          rw [hlam_top]
          exact EReal.coe_lt_top n
        obtain ⟨_, ⟨P, hP, rfl⟩, hPgt⟩ := lt_sSup_iff.mp hlt
        exact ⟨P, hP, hPgt⟩
      refine ⟨fun n ↦ Classical.choose (hex n), fun n ↦ (Classical.choose_spec (hex n)).1, ?_⟩
      rw [hlam_top, EReal.tendsto_nhds_top_iff_real]
      intro x
      obtain ⟨N, hN⟩ := exists_nat_gt x
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hgt := (Classical.choose_spec (hex n)).2
      have hcast : (x : EReal) < ((n : ℝ) : EReal) := by
        exact_mod_cast hN.trans_le (Nat.cast_le.mpr hn)
      exact hcast.trans hgt
    · lift lam to ℝ using ⟨hlam_lt.ne, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hlam_nn)⟩
        with r hr
      have hex : ∀ n : ℕ, ∃ P ∈ PosSet, (((r - 1 / ((n : ℝ) + 1)) : ℝ) : EReal) < ν P := fun n ↦ by
        have hlt : (((r - 1 / ((n : ℝ) + 1)) : ℝ) : EReal) < lam := by
          rw [← hr]
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact_mod_cast sub_lt_self r hpos
        obtain ⟨_, ⟨P, hP, rfl⟩, hPgt⟩ := lt_sSup_iff.mp hlt
        exact ⟨P, hP, hPgt⟩
      refine ⟨fun n ↦ Classical.choose (hex n), fun n ↦ (Classical.choose_spec (hex n)).1, ?_⟩
      have hlo : Tendsto (fun n : ℕ ↦ (((r - 1 / ((n : ℝ) + 1)) : ℝ) : EReal))
          atTop (𝓝 (r : EReal)) := by
        have hreal : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
          have ht := (tendsto_const_nhds (x := r)).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          rwa [sub_zero] at ht
        exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
        (fun n ↦ (Classical.choose_spec (hex n)).2.le)
        (fun n ↦ hr ▸ le_sSup ⟨_, (Classical.choose_spec (hex n)).1, rfl⟩)
  obtain ⟨seq, hseq_pos, hseq_tend⟩ := hex_seq
  let Bseq : ℕ → L := partialSup seq
  have hBseq_pos : ∀ n, IsPositiveLattice S ν (Bseq n) := by
    intro n
    induction n with
    | zero => exact hseq_pos 0
    | succ k ih =>
      exact isPositiveLattice_sup_of_modular c hL4 hL5 hL7 hL8 hν ih (hseq_pos (k + 1))
  let A : L := ⨆ n, Bseq n
  have hA_pos : IsPositiveLattice S ν A :=
    isPositiveLattice_iSup_of_modular c hL4 hL5 hL7 hL8 hν hBseq_pos
  have hA_mem : A ∈ S := (isPositiveLattice_iff.mp hA_pos).1
  have htendB : Tendsto (fun n ↦ ν (Bseq n)) atTop (𝓝 (ν A)) :=
    (isModularSignedLatticeMeasure_iff.mp hν).2.2.2 Bseq
      (fun n ↦ (isPositiveLattice_iff.mp (hBseq_pos n)).1) (partialSup_monotone seq)
  have hseq_le_B : ∀ n, ν (seq n) ≤ ν (Bseq n) := fun n ↦
    modular_mono_of_positive c hL4 hL5 hL7 hL8 hν
      (isPositiveLattice_iff.mp (hseq_pos n)).1 (hBseq_pos n) (le_partialSup_self seq n)
  have hB_le_lam : ∀ n, ν (Bseq n) ≤ lam := fun n ↦
    le_sSup ⟨Bseq n, hBseq_pos n, rfl⟩
  have htendB_lam : Tendsto (fun n ↦ ν (Bseq n)) atTop (𝓝 lam) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hseq_tend tendsto_const_nhds hseq_le_B hB_le_lam
  have hnuA_eq_lam : ν A = lam := tendsto_nhds_unique htendB htendB_lam
  have hA_nn : 0 ≤ ν A := (isPositiveLattice_iff.mp hA_pos).2 hA_mem le_rfl
  have hA_ne_top : ν A ≠ ⊤ := hne_top hA_mem
  have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8
  refine ⟨A, c A, rfl, hA_pos, ?_, hL5 A, by rw [hL6 A, hbot]⟩
  rw [isNegativeLattice_iff]
  refine ⟨S.compl_mem hA_mem, fun F hF hFcA ↦ ?_⟩
  by_contra hFpos
  push Not at hFpos
  have hFt : ν F < ⊤ := lt_top_iff_ne_top.mpr (hne_top hF)
  obtain ⟨E, hEF, hE_pos, hE0⟩ :=
    exists_positiveLattice_le_of_modular_pos_lt_top c hL4 hL5 hL7 hL8 hν hF hFpos hFt
  have hAE_pos : IsPositiveLattice S ν (A ⊔ E) :=
    isPositiveLattice_sup_of_modular c hL4 hL5 hL7 hL8 hν hA_pos hE_pos
  have hAE_le_lam : ν (A ⊔ E) ≤ ν A := by
    rw [hnuA_eq_lam]
    exact le_sSup ⟨A ⊔ E, hAE_pos, rfl⟩
  have hAE_disj : A ⊓ E = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left A (hEF.trans hFcA)).trans (hL6 A).le)
  have hE_mem : E ∈ S := (isPositiveLattice_iff.mp hE_pos).1
  have hAE_sum := modular_disjoint_add hν hA_mem hE_mem hAE_disj
  rw [hAE_sum] at hAE_le_lam
  lift ν A to ℝ using ⟨hA_ne_top, ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero hA_nn)⟩ with rA
  lift ν E to ℝ using ⟨hne_top hE_mem, ne_of_gt (EReal.bot_lt_zero.trans hE0)⟩ with rE
  have hrE0 : 0 < rE := by exact_mod_cast hE0
  have hrle : rA + rE ≤ rA := by exact_mod_cast hAE_le_lam
  linarith

/-- Lattice Hahn Decomposition for any `IsModularSignedLatticeMeasure` under the standing lattice
axioms `(L4)`, `(L5)`, `(L7)`, and `(L8)` (covering both $+\infty$-omitting and $-\infty$-omitting
measures, including differences of lattice measures). -/
theorem hahn_decomposition_of_modular {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) :
    ∃ A B : L, B = c A ∧ IsPositiveLattice S ν A ∧ IsNegativeLattice S ν B ∧
      A ⊔ B = ⊤ ∧ ν (A ⊓ B) = 0 := by
  rcases (isModularSignedLatticeMeasure_iff.mp hν).1 with hno_bot | hno_top
  · let μ : L → EReal := fun x ↦ -ν x
    have hμ : IsModularSignedLatticeMeasure S μ := by
      rcases isModularSignedLatticeMeasure_iff.mp hν with ⟨_, hbot, hmod, htend⟩
      rw [isModularSignedLatticeMeasure_iff]
      refine ⟨Or.inr fun x hx ↦ mt EReal.neg_eq_top_iff.mp (hno_bot hx),
        by simp [μ, hbot], fun h g hh hg ↦ ?_,
        fun h hh hmono ↦ (htend h hh hmono).neg⟩
      dsimp [μ]
      have hneg_add : ∀ {a b : EReal}, a ≠ ⊥ → b ≠ ⊥ → -(a + b) = -a + -b := by
        intro a b ha hb
        rcases eq_top_or_lt_top a with rfl | hat
        · rcases eq_top_or_lt_top b with rfl | hbt
          · simp
          · lift b to ℝ using ⟨hbt.ne, hb⟩; simp
        · lift a to ℝ using ⟨hat.ne, ha⟩
          rcases eq_top_or_lt_top b with rfl | hbt
          · simp
          · lift b to ℝ using ⟨hbt.ne, hb⟩; norm_cast; ring
      have hEq := congrArg Neg.neg (hmod hh hg)
      rwa [hneg_add (hno_bot (S.sup_mem hh hg)) (hno_bot (S.inf_mem hh hg)),
        hneg_add (hno_bot hh) (hno_bot hg)] at hEq
    have hμ_ne_top : ∀ ⦃x : L⦄, x ∈ S → μ x ≠ ⊤ := fun x hx ↦
      mt EReal.neg_eq_top_iff.mp (hno_bot hx)
    obtain ⟨A', B', rfl, hA'_pos, hB'_neg, _, _⟩ :=
      hahn_decomposition_of_modular_ne_top c hL4 hL5 hL7 hL8 S hμ hμ_ne_top
    have hL6 := inf_compl_eq_bot_of_excludedMiddle_antitone_involutive hL5 hL7 hL8
    have hbot : ν ⊥ = 0 := (isModularSignedLatticeMeasure_iff.mp hν).2.1
    refine ⟨c A', A', (hL8 A').symm, ?_, ?_, ?_, ?_⟩
    · exact isNegativeLattice_neg_iff.mp hB'_neg
    · exact isPositiveLattice_neg_iff.mp hA'_pos
    · rw [sup_comm, hL5 A']
    · rw [inf_comm, hL6 A', hbot]
  · exact hahn_decomposition_of_modular_ne_top c hL4 hL5 hL7 hL8 S hν hno_top

/-- Lattice Hahn Decomposition Theorem: under the standing lattice axioms `(L4)`, `(L5)`, `(L7)`,
and `(L8)`, for any `IsSignedLatticeMeasure` $\nu$ on $S$, there exist a positive lattice element
$A$ and a negative lattice element $B = c(A)$ such that $A \sqcup B = \top$ and
$\nu(A \sqcap B) = 0$. -/
theorem hahn_decomposition {L : Type u} [CompleteLattice L]
    (c : L → L) (hL4 : IsDistributiveLaw L) (hL5 : ∀ x : L, x ⊔ c x = ⊤)
    (hL7 : Antitone c) (hL8 : Function.Involutive c)
    (S : LatticeSigmaAlgebra L c) {ν : L → EReal}
    (hν : IsSignedLatticeMeasure S ν) :
    ∃ A B : L, B = c A ∧ IsPositiveLattice S ν A ∧ IsNegativeLattice S ν B ∧
      A ⊔ B = ⊤ ∧ ν (A ⊓ B) = 0 :=
  hahn_decomposition_of_modular c hL4 hL5 hL7 hL8 S hν.toIsModularSignedLatticeMeasure

/-! ### Classical Set-Lattice Specialization -/

/-- Set-lattice Hahn Decomposition for a modular signed lattice measure on `Set X`: $X$ decomposes
into a positive measurable set $A$ and negative complement $B = A^c$ satisfying
$\nu(A \cap B) = 0$, $A \cup B = \mathrm{univ}$, and $A \cap B = \emptyset$. -/
theorem set_hahn_decomposition_of_modular {X : Type u}
    (S : LatticeSigmaAlgebra (Set X) Compl.compl) {ν : Set X → EReal}
    (hν : IsModularSignedLatticeMeasure S ν) :
    ∃ A B : Set X, B = Aᶜ ∧ IsPositiveLattice S ν A ∧ IsNegativeLattice S ν B ∧
      ν (A ∩ B) = 0 ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅ := by
  obtain ⟨A, B, rfl, hA, hB, hsup, hnu_inf⟩ :=
    hahn_decomposition_of_modular (Compl.compl : Set X → Set X)
      (IsDistributiveLaw.of_distribLattice (Set X)) (fun _ ↦ sup_compl_eq_top)
      compl_anti compl_involutive S hν
  exact ⟨A, Aᶜ, rfl, hA, hB, hnu_inf, hsup, Set.inter_compl_self A⟩

/-- Set-lattice Hahn Decomposition for an `IsSignedLatticeMeasure` on `Set X`: $X$ decomposes into
a positive measurable set $A$ and negative complement $B = A^c$ satisfying $\nu(A \cap B) = 0$,
$A \cup B = \mathrm{univ}$, and $A \cap B = \emptyset$. -/
theorem set_hahn_decomposition {X : Type u}
    (S : LatticeSigmaAlgebra (Set X) Compl.compl) {ν : Set X → EReal}
    (hν : IsSignedLatticeMeasure S ν) :
    ∃ A B : Set X, B = Aᶜ ∧ IsPositiveLattice S ν A ∧ IsNegativeLattice S ν B ∧
      ν (A ∩ B) = 0 ∧ A ∪ B = Set.univ ∧ A ∩ B = ∅ :=
  set_hahn_decomposition_of_modular S hν.toIsModularSignedLatticeMeasure

/-! ### Joint Non-Vacuity Witness and Sharpness Without Involutivity `(L8)` -/

/-- Concrete joint non-vacuity witness on `Set (Fin 2)`: there exists an `IsSignedLatticeMeasure`
on $\mathcal{P}(\mathrm{Fin}\ 2)$ taking both a finite strictly positive value ($0 < \nu(\{0\}) <
\top$) and a strictly negative value ($\nu(\{1\}) < 0$). -/
theorem exists_nontrivial_signedLatticeMeasure_fin2 :
    ∃ ν : Set (Fin 2) → EReal,
      IsSignedLatticeMeasure (⊤ : LatticeSigmaAlgebra (Set (Fin 2)) Compl.compl) ν ∧
      0 < ν ({0} : Set (Fin 2)) ∧ ν ({0} : Set (Fin 2)) < ⊤ ∧
      ν ({1} : Set (Fin 2)) < 0 := by
  classical
  let ν : Set (Fin 2) → EReal :=
    fun E ↦ if (1 : Fin 2) ∈ E then ⊥ else if (0 : Fin 2) ∈ E then ((1 : ℝ) : EReal) else 0
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · rw [isSignedLatticeMeasure_iff]
    refine ⟨Or.inr fun E _ ↦ ?_, ?_, fun h g _ _ hh0 hg0 hle ↦ ?_,
      fun h g _ _ hh0 hg0 hle ↦ ?_, fun h g _ _ ↦ ?_,
      fun h _ hmono ↦ tendsto_set_fin2_of_monotone ν hmono⟩
    · dsimp [ν]
      split_ifs
      · exact bot_ne_top
      · exact EReal.coe_ne_top _
      · exact EReal.coe_ne_top 0
    · simp [ν]
    · by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g
      · simp [ν, h1h] at hh0
      · simp [ν, h1h] at hh0
      · simp [ν, h1g] at hg0
      · by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        · simp [ν, h1h, h1g, h0h, h0g]
        · exact (h0g (hle h0h)).elim
        · simp [ν, h1h, h1g, h0h, h0g]
        · simp [ν, h1h, h1g, h0h, h0g]
    · by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g
      · simp [ν, h1h, h1g]
      · exact (h1g (hle h1h)).elim
      · by_cases h0h : (0 : Fin 2) ∈ h
        · simp only [ν, h1h, h0h, ↓reduceIte] at hh0
          have hbad : (1 : ℝ) ≤ 0 := by exact_mod_cast hh0
          linarith
        · simp [ν, h1h, h1g, h0h]
      · by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        · simp only [ν, h1h, h0h, ↓reduceIte] at hh0
          have hbad : (1 : ℝ) ≤ 0 := by exact_mod_cast hh0
          linarith
        · simp only [ν, h1h, h0h, ↓reduceIte] at hh0
          have hbad : (1 : ℝ) ≤ 0 := by exact_mod_cast hh0
          linarith
        · simp only [ν, h1g, h0g, ↓reduceIte] at hg0
          have hbad : (1 : ℝ) ≤ 0 := by exact_mod_cast hg0
          linarith
        · simp [ν, h1h, h1g, h0h, h0g]
    · dsimp [ν]
      by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g
      · have h1u : (1 : Fin 2) ∈ h ⊔ g := Or.inl h1h
        have h1i : (1 : Fin 2) ∈ h ⊓ g := ⟨h1h, h1g⟩
        simp [h1h, h1g, h1u, h1i]
      · have h1u : (1 : Fin 2) ∈ h ⊔ g := Or.inl h1h
        have h1i : (1 : Fin 2) ∉ h ⊓ g := fun hx ↦ h1g hx.2
        by_cases h0g : (0 : Fin 2) ∈ g <;> simp [h1h, h1g, h1u, h1i, h0g]
      · have h1u : (1 : Fin 2) ∈ h ⊔ g := Or.inr h1g
        have h1i : (1 : Fin 2) ∉ h ⊓ g := fun hx ↦ h1h hx.1
        by_cases h0h : (0 : Fin 2) ∈ h <;> simp [h1h, h1g, h1u, h1i, h0h]
      · have h1u : (1 : Fin 2) ∉ h ⊔ g := fun hx ↦ hx.elim h1h h1g
        have h1i : (1 : Fin 2) ∉ h ⊓ g := fun hx ↦ h1h hx.1
        by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        · have h0u : (0 : Fin 2) ∈ h ⊔ g := Or.inl h0h
          have h0i : (0 : Fin 2) ∈ h ⊓ g := ⟨h0h, h0g⟩
          simp [h1h, h1g, h1u, h1i, h0h, h0g, h0u, h0i]
        · have h0u : (0 : Fin 2) ∈ h ⊔ g := Or.inl h0h
          have h0i : (0 : Fin 2) ∉ h ⊓ g := fun hx ↦ h0g hx.2
          simp [h1h, h1g, h1u, h1i, h0h, h0g, h0u, h0i]
        · have h0u : (0 : Fin 2) ∈ h ⊔ g := Or.inr h0g
          have h0i : (0 : Fin 2) ∉ h ⊓ g := fun hx ↦ h0h hx.1
          simp [h1h, h1g, h1u, h1i, h0h, h0g, h0u, h0i]
        · have h0u : (0 : Fin 2) ∉ h ⊔ g := fun hx ↦ hx.elim h0h h0g
          have h0i : (0 : Fin 2) ∉ h ⊓ g := fun hx ↦ h0h hx.1
          simp [h1h, h1g, h1u, h1i, h0h, h0g, h0u, h0i]
  · have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
    simp [ν, h10]
  · have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
    simp only [ν, h10, ↓reduceIte, Set.mem_singleton_iff]
    exact EReal.coe_lt_top 1
  · simp [ν]

private lemma sierpinski_total {h g : Set (Fin 2)}
    (hh : (1 : Fin 2) ∈ h → (0 : Fin 2) ∈ h)
    (hg : (1 : Fin 2) ∈ g → (0 : Fin 2) ∈ g) : h ⊆ g ∨ g ⊆ h := by
  by_cases h1h : (1 : Fin 2) ∈ h
  · right
    intro x _
    rcases x with ⟨_ | _ | k, hk⟩
    · exact hh h1h
    · exact h1h
    · omega
  · by_cases h0h : (0 : Fin 2) ∈ h
    · by_cases h0g : (0 : Fin 2) ∈ g
      · left
        intro x hx
        rcases x with ⟨_ | _ | k, hk⟩
        · exact h0g
        · exact (h1h hx).elim
        · omega
      · right
        intro x hx
        rcases x with ⟨_ | _ | k, hk⟩
        · exact (h0g hx).elim
        · exact (h0g (hg hx)).elim
        · omega
    · left
      intro x hx
      rcases x with ⟨_ | _ | k, hk⟩
      · exact (h0h hx).elim
      · exact (h1h hx).elim
      · omega

/-- On the complete Heyting algebra `Set (Fin 2)`, there exist an operator $c$ obeying `(L4)`,
excluded middle `(L5)`, and antitonicity `(L7)`, a lattice $\sigma$-algebra $S$ of subsets of
`Fin 2` containing $\emptyset$ and `Set.univ` on which non-contradiction `(L6)` genuinely fails
($\exists E \in S,\ E \cap c(E) \neq \emptyset$, since `(L8)` is dropped), and finite real-valued
`IsSignedLatticeMeasure`s $\nu$ and $\mu$ on $S$ such that:
1. $0 < \mu(\top) < \top$, yet no positive element $A \le \top$ satisfies $0 < \mu(A)$; and
2. no positive element $A$ and negative element $B$ satisfy $A \sqcup B = \top$ for $\nu$. -/
theorem not_lemma2_and_not_hahn_decomposition_without_involutive :
    ∃ (c : Set (Fin 2) → Set (Fin 2)) (S : LatticeSigmaAlgebra (Set (Fin 2)) c)
      (ν μ : Set (Fin 2) → EReal),
      IsCompleteHeytingAlgebra (Set (Fin 2)) ∧
      IsDistributiveLaw (Set (Fin 2)) ∧
      (∀ E : Set (Fin 2), E ⊔ c E = ⊤) ∧
      Antitone c ∧
      (∃ E ∈ S, E ⊓ c E ≠ ⊥) ∧
      IsSignedLatticeMeasure S ν ∧
      IsSignedLatticeMeasure S μ ∧
      (∀ E ∈ S, ν E ≠ ⊥ ∧ ν E ≠ ⊤ ∧ μ E ≠ ⊥ ∧ μ E ≠ ⊤) ∧
      0 < μ ⊤ ∧ μ ⊤ < ⊤ ∧
      (¬ ∃ A : Set (Fin 2), A ≤ ⊤ ∧ IsPositiveLattice S μ A ∧ 0 < μ A) ∧
      (¬ ∃ A B : Set (Fin 2), IsPositiveLattice S ν A ∧ IsNegativeLattice S ν B ∧ A ⊔ B = ⊤) := by
  classical
  let c : Set (Fin 2) → Set (Fin 2) := fun E ↦
    if (0 : Fin 2) ∈ E ∧ (1 : Fin 2) ∈ E then ∅
    else if (1 : Fin 2) ∈ E then {0}
    else Set.univ
  let S : LatticeSigmaAlgebra (Set (Fin 2)) c :=
    { carrier := { E : Set (Fin 2) | (1 : Fin 2) ∈ E → (0 : Fin 2) ∈ E }
      bot_mem' := fun h ↦ h.elim
      top_mem' := fun _ ↦ trivial
      inf_mem' := fun ha hb h1 ↦ ⟨ha h1.1, hb h1.2⟩
      compl_mem' := fun {E} hE ↦ by
        dsimp [c]
        split_ifs with h01 h1
        · exact fun h ↦ h.elim
        · exact (h01 ⟨hE h1, h1⟩).elim
        · exact fun _ ↦ trivial
      iSup_mem' := fun f hf h1 ↦ by
        simp only [Set.iSup_eq_iUnion, Set.mem_iUnion] at h1 ⊢
        obtain ⟨n, hn⟩ := h1
        exact ⟨n, hf n hn⟩ }
  let νr : Set (Fin 2) → ℝ := fun E ↦
    if (1 : Fin 2) ∈ E then -1 else if (0 : Fin 2) ∈ E then 2 else 0
  let μr : Set (Fin 2) → ℝ := fun E ↦ -νr E
  let ν : Set (Fin 2) → EReal := fun E ↦ (νr E : EReal)
  let μ : Set (Fin 2) → EReal := fun E ↦ (μr E : EReal)
  have hmod_S : ∀ (r : Set (Fin 2) → ℝ) {h g : Set (Fin 2)}, h ∈ S → g ∈ S →
      ((r (h ⊔ g) : EReal)) + ((r (h ⊓ g) : EReal)) = (r h : EReal) + (r g : EReal) := by
    intro r h g hh hg
    rcases sierpinski_total hh hg with hle | hge
    · rw [sup_eq_right.mpr hle, inf_eq_left.mpr hle, add_comm]
    · rw [sup_eq_left.mpr hge, inf_eq_right.mpr hge]
  refine ⟨c, S, ν, μ, IsCompleteHeytingAlgebra.of_frame (Set (Fin 2)),
    IsDistributiveLaw.of_distribLattice (Set (Fin 2)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E
    ext x
    simp only [Set.top_eq_univ, Set.mem_union, Set.mem_univ, iff_true]
    dsimp [c]
    split_ifs with h01 h1
    · left
      rcases x with ⟨_ | _ | k, hk⟩
      · exact h01.1
      · exact h01.2
      · omega
    · rcases x with ⟨_ | _ | k, hk⟩
      · right; rfl
      · exact Or.inl h1
      · omega
    · right; trivial
  · intro E F hEF x hx
    dsimp [c] at hx ⊢
    split_ifs at hx with h01F h1F
    · exact hx.elim
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      split_ifs with h01E h1E
      · exact (h01F ⟨hEF h01E.1, hEF h01E.2⟩).elim
      · rfl
      · trivial
    · split_ifs with h01E h1E
      · exact (h1F (hEF h01E.2)).elim
      · exact (h1F (hEF h1E)).elim
      · trivial
  · refine ⟨({0} : Set (Fin 2)), ?_, ?_⟩
    · intro h1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      exact (hne h1).elim
    · intro hempty
      have hmem : (0 : Fin 2) ∈ ({0} : Set (Fin 2)) ⊓ c {0} := by
        have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
        simp [c, h10]
      rw [hempty] at hmem
      exact hmem
  · rw [isSignedLatticeMeasure_iff]
    refine ⟨Or.inl fun _ _ ↦ EReal.coe_ne_bot _, by simp [ν, νr],
      fun h g hh hg hh0 hg0 hle ↦ ?_, fun h g hh hg hh0 hg0 hle ↦ ?_,
      fun h g hh hg ↦ hmod_S νr hh hg, fun h _ hmono ↦ tendsto_set_fin2_of_monotone ν hmono⟩
    · dsimp [ν] at hh0 hg0 ⊢
      have hh' : 0 ≤ νr h := by exact_mod_cast hh0
      have hg' : 0 ≤ νr g := by exact_mod_cast hg0
      have hres : νr h ≤ νr g := by
        dsimp [νr] at hh' hg' ⊢
        by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g <;>
          by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        all_goals simp only [h1h, h1g, h0h, h0g, ↓reduceIte] at hh' hg' ⊢
        all_goals try linarith
        exact (h0g (hle h0h)).elim
      exact_mod_cast hres
    · dsimp [ν] at hh0 hg0 ⊢
      have hh' : νr h ≤ 0 := by exact_mod_cast hh0
      have hg' : νr g ≤ 0 := by exact_mod_cast hg0
      have hres : νr g ≤ νr h := by
        dsimp [νr] at hh' hg' ⊢
        by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g <;>
          by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        all_goals simp only [h1h, h1g, h0h, h0g, ↓reduceIte] at hh' hg' ⊢
        all_goals try linarith
        all_goals exact (h1g (hle h1h)).elim
      exact_mod_cast hres
  · rw [isSignedLatticeMeasure_iff]
    refine ⟨Or.inl fun _ _ ↦ EReal.coe_ne_bot _, by simp [μ, μr, νr],
      fun h g hh hg hh0 hg0 hle ↦ ?_, fun h g hh hg hh0 hg0 hle ↦ ?_,
      fun h g hh hg ↦ hmod_S μr hh hg, fun h _ hmono ↦ tendsto_set_fin2_of_monotone μ hmono⟩
    · dsimp [μ] at hh0 hg0 ⊢
      have hh' : 0 ≤ μr h := by exact_mod_cast hh0
      have hg' : 0 ≤ μr g := by exact_mod_cast hg0
      have hres : μr h ≤ μr g := by
        dsimp [μr, νr] at hh' hg' ⊢
        by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g <;>
          by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        all_goals simp only [h1h, h1g, h0h, h0g, ↓reduceIte] at hh' hg' ⊢
        all_goals try linarith
        all_goals exact (h1g (hle h1h)).elim
      exact_mod_cast hres
    · dsimp [μ] at hh0 hg0 ⊢
      have hh' : μr h ≤ 0 := by exact_mod_cast hh0
      have hg' : μr g ≤ 0 := by exact_mod_cast hg0
      have hres : μr g ≤ μr h := by
        dsimp [μr, νr] at hh' hg' ⊢
        by_cases h1h : (1 : Fin 2) ∈ h <;> by_cases h1g : (1 : Fin 2) ∈ g <;>
          by_cases h0h : (0 : Fin 2) ∈ h <;> by_cases h0g : (0 : Fin 2) ∈ g
        all_goals simp only [h1h, h1g, h0h, h0g, ↓reduceIte] at hh' hg' ⊢
        all_goals try linarith
        exact (h0g (hle h0h)).elim
      exact_mod_cast hres
  · intro E _
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · dsimp [μ, μr, νr]
    norm_num
  · exact EReal.coe_lt_top _
  · rintro ⟨A, _, hApos, hA0⟩
    rw [isPositiveLattice_iff] at hApos
    have h0_not_in_A : (0 : Fin 2) ∉ A := by
      intro h0A
      have h0memS : ({0} : Set (Fin 2)) ∈ S := fun h1 ↦ by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        exact (hne h1).elim
      have hsub : ({0} : Set (Fin 2)) ≤ A := Set.singleton_subset_iff.mpr h0A
      have hge := hApos.2 h0memS hsub
      have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
      dsimp [μ, μr, νr] at hge
      simp only [h10, ↓reduceIte, Set.mem_singleton_iff] at hge
      have hbad : (0 : ℝ) ≤ -2 := by exact_mod_cast hge
      linarith
    have h1_not_in_A : (1 : Fin 2) ∉ A := fun h1A ↦ h0_not_in_A (hApos.1 h1A)
    dsimp [μ, μr, νr] at hA0
    simp only [h1_not_in_A, h0_not_in_A, ↓reduceIte, neg_zero, EReal.coe_zero,
      lt_self_iff_false] at hA0
  · rintro ⟨A, B, hApos, hBneg, hAB⟩
    rw [isPositiveLattice_iff] at hApos
    rw [isNegativeLattice_iff] at hBneg
    have h1_not_in_A : (1 : Fin 2) ∉ A := by
      intro h1A
      have h0A : (0 : Fin 2) ∈ A := hApos.1 h1A
      have hge := hApos.2 hApos.1 le_rfl
      dsimp [ν, νr] at hge
      simp only [h1A, ↓reduceIte] at hge
      have _ := h0A
      have hbad : (0 : ℝ) ≤ -1 := by exact_mod_cast hge
      linarith
    have h0_not_in_B : (0 : Fin 2) ∉ B := by
      intro h0B
      have h0memS : ({0} : Set (Fin 2)) ∈ S := fun h1 ↦ by
        have hne : (1 : Fin 2) ≠ 0 := by decide
        exact (hne h1).elim
      have hle := hBneg.2 h0memS (Set.singleton_subset_iff.mpr h0B)
      have h10 : (1 : Fin 2) ∉ ({0} : Set (Fin 2)) := by decide
      dsimp [ν, νr] at hle
      simp only [h10, ↓reduceIte, Set.mem_singleton_iff] at hle
      have hbad : (2 : ℝ) ≤ 0 := by exact_mod_cast hle
      linarith
    have h1_not_in_B : (1 : Fin 2) ∉ B := fun h1B ↦ h0_not_in_B (hBneg.1 h1B)
    have h1_in_AB : (1 : Fin 2) ∈ A ⊔ B := by
      rw [hAB]
      trivial
    exact h1_in_AB.elim h1_not_in_A h1_not_in_B

end Papers.arxiv_0906_0147
