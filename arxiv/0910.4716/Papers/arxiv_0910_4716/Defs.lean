module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rashid Rezaei, Francesco G. Russo, "Bounds
   for the relative n-th nilpotency degree in compact groups", arXiv:0910.4716 (v4),
   https://arxiv.org/abs/0910.4716, DOI: https://doi.org/10.1142/S1793557111000411. Original
   paper copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Commutator.RelativeProbability
public import PaperLib.MeasureTheory.Group.CompactQuotient
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.RepresentationTheory.Compact.Finite

/-!
# Relative Nilpotency Degrees and Foundational Integral-Index Lemmas on Compact Groups

Foundational definitions and preparatory lemmas on compact topological groups and their closed
subgroups: commutator maps, commuting tuple sets, commutativity and `n`-th nilpotency degrees
`d(G)` and `d^{(n)}(G)`, relative degrees `d(H, G)` and `d^{(n)}(H, G)` for closed subgroups
`H ≤ G`, isomorphism and finite discrete bridges, closedness and quotient helpers, iterated Fubini
centralizer-volume formulas, and closed-subgroup index-measure relations. All results are proved
under standard Lean axioms.

## Main declarations

- Commutator, closedness, and quotient API: `leftIteratedComm_snoc_eq_iteratedElemCommutator`,
  `isClosed_map_continuousMulEquiv`, `isClosed_subgroupOf`, `isClosed_centralizer_singleton`,
  `isClosed_centralizer`, `isClosed_center`, `isClosed_upperCentralSeries`, `t2Space_quotient`,
  `isClosed_map_quotientMk`, `quotientSubgroupOfContinuousMulEquivMap`,
  `coe_quotientSubgroupOfContinuousMulEquivMap_mk`, `measurable_centralizer_measure`.

## Source correspondence

`main.tex` (arXiv:0910.4716v4, lines 91–197):
- Section 1 (lines 99–133): `commutatorPairMap`, `commutingPairs`, `commutingTuples`,
  `commutativityDegree`, `nilpotencyDegree`, `nilpotencyDegree_eq_ncard_div`,
  `commutativityDegree_eq_commProb`, `relCommutatorPairMap`, `relCommutingPairs`,
  `relCommutingTuples`, `relCommutativityDegree`, `relNilpotencyDegree`,
  `relCommutativityDegree_eq_relCommProb`, `relNilpotencyDegree_eq_multRelCommProb`.
- Section 2, Lemma 2.1 (lines 143–163): `centralizer_measure_eq_integral_indicator`,
  `relNilpotencyDegree_succ_eq_integral_centralizer`,
  `relNilpotencyDegree_succ_eq_iteratedIntegral_centralizer`,
  `relCommutativityDegree_eq_integral_centralizer_left`,
  `relCommutativityDegree_eq_integral_centralizer_right`,
  `commutativityDegree_eq_integral_centralizer`, `nilpotencyDegree_succ_eq_integral_centralizer`,
  `nilpotencyDegree_succ_eq_iteratedIntegral_centralizer`.
- Section 2, Lemmas 2.2–2.3 (lines 169–196): `closedSubgroup_measure_eq_inv_of_index_eq`,
  `closedSubgroup_measure_eq_inv_index`, `closedSubgroup_measure_eq_zero_of_infinite_index`,
  `closedSubgroup_measure_eq_zero_of_infinite_quotient`,
  `closedSubgroup_measure_le_inv_of_le_index`, `inv_le_closedSubgroup_measure_of_index_le`,
  `closedSubgroup_index_eq_iff_measure_eq_inv`, `closedSubgroup_measure_eq_one_iff`,
  `closedSubgroup_measure_le_half_of_ne_top`.
-/

public section
namespace Papers.arxiv_0910_4716
open MeasureTheory Set
open scoped commutatorElement ENNReal

/-! ### 1. Commutator maps, commuting sets, continuity, and compactness -/

section AbsGroup
variable (G : Type*) [Group G]
/-- Binary commutator map `(x, y) ↦ ⁅x, y⁆` on `G × G`. -/
def commutatorPairMap (p : G × G) : G := ⁅p.1, p.2⁆
/-- Unapplied definitional equation for `commutatorPairMap`. -/
theorem commutatorPairMap_def : commutatorPairMap G = fun p : G × G ↦ ⁅p.1, p.2⁆ := by rfl
/-- Set of commuting pairs `{(x, y) ∈ G × G | ⁅x, y⁆ = 1}`. -/
def commutingPairs : Set (G × G) := {p : G × G | ⁅p.1, p.2⁆ = 1}
/-- Definitional equation for `commutingPairs`. -/
theorem commutingPairs_def : commutingPairs G = {p : G × G | ⁅p.1, p.2⁆ = 1} := by rfl
/-- `commutingPairs G` is the preimage of `{1}` under `commutatorPairMap G`. -/
theorem commutingPairs_eq_preimage : commutingPairs G = commutatorPairMap G ⁻¹' {1} := by rfl
end AbsGroup

section AbsTupleGroup
variable (n : ℕ) (G : Type*) [Group G]
/-- Set of `(n + 1)`-tuples in `G` whose left-normed iterated commutator equals `1`. -/
def commutingTuples : Set (Fin (n + 1) → G) := {x | Group.leftIteratedComm n x = 1}
/-- Definitional equation for `commutingTuples`. -/
theorem commutingTuples_def : commutingTuples n G = {x | Group.leftIteratedComm n x = 1} := by rfl
/-- `commutingTuples n G` is the preimage of `{1}` under `Group.leftIteratedComm n`. -/
theorem commutingTuples_eq_preimage :
    commutingTuples n G = (Group.leftIteratedComm n : (Fin (n + 1) → G) → G) ⁻¹' {1} := by rfl
end AbsTupleGroup

section RelGroup
variable {G : Type*} [Group G]
/-- Evaluation of `commutatorPairMap` on `p : G × G`. -/
@[simp] theorem commutatorPairMap_apply (p : G × G) : commutatorPairMap G p = ⁅p.1, p.2⁆ := by rfl
/-- Membership characterization for `commutingPairs`. -/
@[simp] theorem mem_commutingPairs_iff {p : G × G} :
    p ∈ commutingPairs G ↔ ⁅p.1, p.2⁆ = 1 := by rfl
/-- Membership characterization for `commutingTuples`. -/
@[simp] theorem mem_commutingTuples_iff {n : ℕ} {x : Fin (n + 1) → G} :
    x ∈ commutingTuples n G ↔ Group.leftIteratedComm n x = 1 := by rfl
/-- Restricted commutator map `(h, g) ↦ ⁅(h : G), g⁆` on `H × G` for `H ≤ G`. -/
def relCommutatorPairMap (H : Subgroup G) (p : H × G) : G := ⁅(p.1 : G), p.2⁆
/-- Unapplied definitional equation for `relCommutatorPairMap`. -/
theorem relCommutatorPairMap_def (H : Subgroup G) :
    relCommutatorPairMap H = fun p : H × G ↦ ⁅(p.1 : G), p.2⁆ := by rfl
/-- Evaluation of `relCommutatorPairMap` on `p : H × G`. -/
@[simp] theorem relCommutatorPairMap_apply (H : Subgroup G) (p : H × G) :
    relCommutatorPairMap H p = ⁅(p.1 : G), p.2⁆ := by rfl
/-- `relCommutatorPairMap H` is the restriction of `commutatorPairMap G` to `H × G`. -/
theorem relCommutatorPairMap_eq_restrict (H : Subgroup G) :
    relCommutatorPairMap H = fun p : H × G ↦ commutatorPairMap G ((p.1 : G), p.2) := by rfl
/-- Set of relative commuting pairs `{(h, g) ∈ H × G | ⁅(h : G), g⁆ = 1}`. -/
def relCommutingPairs (H : Subgroup G) : Set (H × G) := {p : H × G | ⁅(p.1 : G), p.2⁆ = 1}
/-- Definitional equation for `relCommutingPairs`. -/
theorem relCommutingPairs_def (H : Subgroup G) :
    relCommutingPairs H = {p : H × G | ⁅(p.1 : G), p.2⁆ = 1} := by rfl
/-- Membership characterization for `relCommutingPairs`. -/
@[simp] theorem mem_relCommutingPairs_iff {H : Subgroup G} {p : H × G} :
    p ∈ relCommutingPairs H ↔ ⁅(p.1 : G), p.2⁆ = 1 := by rfl
/-- `relCommutingPairs H` is the preimage of `{1}` under `relCommutatorPairMap H`. -/
theorem relCommutingPairs_eq_preimage (H : Subgroup G) :
    relCommutingPairs H = relCommutatorPairMap H ⁻¹' {1} := by rfl
/-- Set of tuples `((h_0, ..., h_{n-1}), g) ∈ (Fin n → H) × G` with trivial commutator. -/
def relCommutingTuples (n : ℕ) (H : Subgroup G) : Set ((Fin n → H) × G) :=
  {p | Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1}
/-- Definitional equation for `relCommutingTuples`. -/
theorem relCommutingTuples_def (n : ℕ) (H : Subgroup G) :
    relCommutingTuples n H =
      {p | Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1} := by rfl
/-- Membership characterization for `relCommutingTuples`. -/
@[simp] theorem mem_relCommutingTuples_iff {n : ℕ} {H : Subgroup G} {p : (Fin n → H) × G} :
    p ∈ relCommutingTuples n H ↔
      Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2 = 1 := by rfl
/-- Appending `g` via `Fin.snoc` identifies `leftIteratedComm` with `iteratedElemCommutator`. -/
theorem leftIteratedComm_snoc_eq_iteratedElemCommutator (n : ℕ) (f : Fin n → G) (g : G) :
    Group.leftIteratedComm n (Fin.snoc f g) = Group.iteratedElemCommutator n f g := by
  cases n with
  | zero => rw [Group.leftIteratedComm_zero, Group.iteratedElemCommutator_zero, ← Fin.last_zero,
      Fin.snoc_last]
  | succ m => rw [Group.leftIteratedComm_snoc, Group.iteratedElemCommutator_succ]
end RelGroup

private lemma measurableSet_borel_of_isClosed {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsClosed s) : @MeasurableSet X (borel X) s := by
  let _ : MeasurableSpace X := borel X; have : BorelSpace X := ⟨rfl⟩; exact hs.measurableSet
private lemma compactSpace_of_isClosed {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {H : Subgroup G} (hH : IsClosed (H : Set G)) : CompactSpace H :=
  isCompact_iff_compactSpace.mp hH.isCompact

/-- Continuity of `commutatorPairMap G` on a topological group `G`. -/
theorem continuous_commutatorPairMap (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Continuous (commutatorPairMap G) := by
  simp only [commutatorPairMap_def, commutatorElement_def]
  exact ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv
/-- Continuity of `Group.leftIteratedComm n : (Fin (n + 1) → G) → G` on a topological group. -/
theorem continuous_leftIteratedComm (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Continuous (Group.leftIteratedComm n : (Fin (n + 1) → G) → G) := by
  induction n with
  | zero => exact continuous_apply 0
  | succ n ih =>
    have hinit : Continuous (Fin.init : (Fin (n + 2) → G) → Fin (n + 1) → G) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    exact (continuous_commutatorPairMap G).comp
      ((ih.comp hinit).prodMk (continuous_apply (Fin.last (n + 1))))
section RelTopGroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- Continuity of `relCommutatorPairMap H` on `H × G`. -/
theorem continuous_relCommutatorPairMap (H : Subgroup G) : Continuous (relCommutatorPairMap H) :=
  (continuous_commutatorPairMap G).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
/-- Continuity of the relative iterated commutator map `((Fin n → H) × G) → G`. -/
theorem continuous_iteratedElemCommutator (n : ℕ) (H : Subgroup G) :
    Continuous (fun p : (Fin n → H) × G ↦
      Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) p.2) := by
  cases n with
  | zero => exact continuous_snd
  | succ m =>
    have hcoe : Continuous (fun p : (Fin (m + 1) → H) × G ↦ fun i ↦ (p.1 i : G)) :=
      continuous_pi fun i ↦ continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    exact (continuous_commutatorPairMap G).comp
      (((continuous_leftIteratedComm m G).comp hcoe).prodMk continuous_snd)
end RelTopGroup
section AbsHausdorff
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- In a Hausdorff topological group `G`, `commutingPairs G` is closed in `G × G`. -/
theorem isClosed_commutingPairs : IsClosed (commutingPairs G) :=
  isClosed_singleton.preimage (continuous_commutatorPairMap G)
/-- In a compact Hausdorff group `G`, `commutingPairs G` is compact. -/
theorem isCompact_commutingPairs [CompactSpace G] : IsCompact (commutingPairs G) :=
  (isClosed_commutingPairs G).isCompact
/-- In a Hausdorff topological group `G`, `commutingPairs G` is Borel measurable. -/
theorem measurableSet_commutingPairs :
    @MeasurableSet (G × G) (borel (G × G)) (commutingPairs G) :=
  measurableSet_borel_of_isClosed (isClosed_commutingPairs G)
end AbsHausdorff
section AbsTupleHausdorff
variable (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- In a Hausdorff topological group `G`, `commutingTuples n G` is closed. -/
theorem isClosed_commutingTuples : IsClosed (commutingTuples n G) :=
  isClosed_singleton.preimage (continuous_leftIteratedComm n G)
/-- In a compact Hausdorff group `G`, `commutingTuples n G` is compact. -/
theorem isCompact_commutingTuples [CompactSpace G] : IsCompact (commutingTuples n G) :=
  (isClosed_commutingTuples n G).isCompact
/-- In a Hausdorff topological group `G`, `commutingTuples n G` is Borel measurable. -/
theorem measurableSet_commutingTuples :
    @MeasurableSet (Fin (n + 1) → G) (borel (Fin (n + 1) → G)) (commutingTuples n G) :=
  measurableSet_borel_of_isClosed (isClosed_commutingTuples n G)
end AbsTupleHausdorff
section RelHausdorff
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- In a Hausdorff topological group `G`, `relCommutingPairs H` is closed in `H × G`. -/
theorem isClosed_relCommutingPairs (H : Subgroup G) : IsClosed (relCommutingPairs H) :=
  isClosed_singleton.preimage (continuous_relCommutatorPairMap H)
/-- Compactness of `relCommutingPairs H` for closed `H` in a compact Hausdorff group. -/
theorem isCompact_relCommutingPairs [CompactSpace G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : IsCompact (relCommutingPairs H) := by
  let _ := compactSpace_of_isClosed hH; exact (isClosed_relCommutingPairs H).isCompact
/-- In a Hausdorff topological group `G`, `relCommutingPairs H` is Borel measurable in `H × G`. -/
theorem measurableSet_relCommutingPairs (H : Subgroup G) :
    @MeasurableSet (H × G) (borel (H × G)) (relCommutingPairs H) :=
  measurableSet_borel_of_isClosed (isClosed_relCommutingPairs H)
/-- In a Hausdorff topological group `G`, `relCommutingTuples n H` is closed. -/
theorem isClosed_relCommutingTuples (n : ℕ) (H : Subgroup G) :
    IsClosed (relCommutingTuples n H) :=
  isClosed_singleton.preimage (continuous_iteratedElemCommutator n H)
/-- Compactness of `relCommutingTuples n H` for closed `H` in a compact Hausdorff group. -/
theorem isCompact_relCommutingTuples [CompactSpace G] (n : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : IsCompact (relCommutingTuples n H) := by
  let _ := compactSpace_of_isClosed hH; exact (isClosed_relCommutingTuples n H).isCompact
/-- In a Hausdorff topological group `G`, `relCommutingTuples n H` is Borel measurable. -/
theorem measurableSet_relCommutingTuples (n : ℕ) (H : Subgroup G) :
    @MeasurableSet ((Fin n → H) × G) (borel ((Fin n → H) × G)) (relCommutingTuples n H) :=
  measurableSet_borel_of_isClosed (isClosed_relCommutingTuples n H)
end RelHausdorff

/-! ### 2. Degrees `d(G)`, `d^{(n)}(G)`, `d(H, G)`, `d^{(n)}(H, G)` and canonical bridges -/

private def finTwoContinuousMulEquiv (A : Type*) [Group A] [TopologicalSpace A] :
    (Fin 2 → A) ≃ₜ* A × A where
  toFun f := (f 0, f 1); invFun p := Fin.cases p.1 fun _ ↦ p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl; map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_fst, continuous_snd]
private def finOneContinuousMulEquiv (A : Type*) [Group A] [TopologicalSpace A] :
    (Fin 1 → A) ≃ₜ* A where
  toFun f := f 0; invFun a _ := a; right_inv _ := rfl; map_mul' _ _ := rfl
  left_inv f := by ext i; rw [Fin.eq_zero i]
  continuous_toFun := continuous_apply 0; continuous_invFun := continuous_pi fun _ ↦ continuous_id
private def prodCongrContinuousMulEquiv {A A' B B' : Type*} [Group A] [TopologicalSpace A]
    [Group A'] [TopologicalSpace A'] [Group B] [TopologicalSpace B] [Group B']
    [TopologicalSpace B'] (e₁ : A ≃ₜ* A') (e₂ : B ≃ₜ* B') : (A × B) ≃ₜ* (A' × B') :=
  { MulEquiv.prodCongr e₁.toMulEquiv e₂.toMulEquiv with
    continuous_toFun := e₁.continuous.prodMap e₂.continuous
    continuous_invFun := e₁.symm.continuous.prodMap e₂.symm.continuous }
private def piCongrRightContinuousMulEquiv (n : ℕ) {A A' : Type*} [Group A] [TopologicalSpace A]
    [Group A'] [TopologicalSpace A'] (e : A ≃ₜ* A') : (Fin n → A) ≃ₜ* (Fin n → A') :=
  { MulEquiv.piCongrRight fun _ ↦ e.toMulEquiv with
    continuous_toFun := continuous_pi fun i ↦ e.continuous.comp (continuous_apply i)
    continuous_invFun := continuous_pi fun i ↦ e.symm.continuous.comp (continuous_apply i) }
private def topContinuousMulEquiv (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G) ≃ₜ* G :=
  { Subgroup.topEquiv with continuous_toFun := continuous_subtype_val
                           continuous_invFun := continuous_id.subtype_mk fun _ ↦ trivial }
private def snocPiContinuousMulEquiv (n : ℕ) (A : Type*) [Group A] [TopologicalSpace A] :
    ((Fin n → A) × A) ≃ₜ* (Fin (n + 1) → A) where
  toFun p := Fin.snoc p.1 p.2; invFun f := (Fin.init f, f (Fin.last n))
  left_inv := fun ⟨_, _⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last]
  right_inv := Fin.snoc_init_self
  map_mul' _ _ := by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  continuous_toFun := continuous_pi fun i ↦ Fin.lastCases (by simpa using continuous_snd)
    (fun j ↦ by simpa [Function.comp_def] using (continuous_apply j).comp continuous_fst) i
  continuous_invFun := (continuous_pi fun j ↦ continuous_apply j.castSucc).prodMk
    (continuous_apply (Fin.last n))

section AbsDegrees
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
/-- Commutativity degree `d(G)` of a compact topological group `G`. -/
noncomputable def commutativityDegree : ℝ := (borelHaar (G × G)).real (commutingPairs G)
/-- Definitional equation for `commutativityDegree`. -/
theorem commutativityDegree_def :
    commutativityDegree G = (borelHaar (G × G)).real (commutingPairs G) := by rfl
/-- `commutativityDegree G` is nonnegative. -/
theorem commutativityDegree_nonneg : 0 ≤ commutativityDegree G := borelHaar_real_nonneg _
/-- `commutativityDegree G` is at most `1`. -/
theorem commutativityDegree_le_one : commutativityDegree G ≤ 1 := borelHaar_real_le_one _
/-- In a commutative compact group `G`, `commutativityDegree G = 1`. -/
theorem commutativityDegree_eq_one_of_isMulCommutative [IsMulCommutative G] :
    commutativityDegree G = 1 := by
  rw [commutativityDegree_def, show commutingPairs G = Set.univ by
    ext p; simp [commutatorElement_eq_one_iff_mul_comm, mul_comm'], borelHaar_real_univ]
/-- Product-measure bridge for `commutativityDegree` on a second-countable compact group. -/
theorem commutativityDegree_eq_haarProb_prod [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] : commutativityDegree G =
      ((TauCeti.haarProb G).prod (TauCeti.haarProb G)).real (commutingPairs G) := by
  have : BorelSpace (G × G) := Prod.borelSpace
  rw [commutativityDegree_def, borelHaar_real_apply_eq_haarProb, ← haarProb_prod_eq]
end AbsDegrees
section AbsNilpotencyDegrees
variable (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G]
/-- The `n`-th nilpotency degree `d^{(n)}(G)` of a compact topological group `G`. -/
noncomputable def nilpotencyDegree : ℝ := (borelHaar (Fin (n + 1) → G)).real (commutingTuples n G)
/-- Definitional equation for `nilpotencyDegree`. -/
theorem nilpotencyDegree_def :
    nilpotencyDegree n G = (borelHaar (Fin (n + 1) → G)).real (commutingTuples n G) := by rfl
/-- `nilpotencyDegree n G` is nonnegative. -/
theorem nilpotencyDegree_nonneg : 0 ≤ nilpotencyDegree n G := borelHaar_real_nonneg _
/-- `nilpotencyDegree n G` is at most `1`. -/
theorem nilpotencyDegree_le_one : nilpotencyDegree n G ≤ 1 := borelHaar_real_le_one _
end AbsNilpotencyDegrees
section RelDegrees
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
/-- Relative commutativity degree `d(H, G)` of a closed subgroup `H` of a compact group `G`. -/
noncomputable def relCommutativityDegree (H : Subgroup G) (hH : IsClosed (H : Set G)) : ℝ :=
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  (borelHaar (H × G)).real (relCommutingPairs H)
/-- Definitional equation for `relCommutativityDegree`. -/
theorem relCommutativityDegree_def (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relCommutativityDegree H hH = (borelHaar (H × G)).real (relCommutingPairs H) := by rfl
/-- `relCommutativityDegree H hH` is nonnegative. -/
theorem relCommutativityDegree_nonneg (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    0 ≤ relCommutativityDegree H hH := by
  let _ := compactSpace_of_isClosed hH; exact borelHaar_real_nonneg _
/-- `relCommutativityDegree H hH` is at most `1`. -/
theorem relCommutativityDegree_le_one (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    relCommutativityDegree H hH ≤ 1 := by
  let _ := compactSpace_of_isClosed hH; exact borelHaar_real_le_one _
/-- Product-measure bridge for `relCommutativityDegree` on a second-countable compact group. -/
theorem relCommutativityDegree_eq_borelHaar_prod [SecondCountableTopology G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    let _ : MeasurableSpace H := borel H; let _ : MeasurableSpace G := borel G
    relCommutativityDegree H hH =
      ((borelHaar H).prod (borelHaar G)).real (relCommutingPairs H) := by
  let _ := compactSpace_of_isClosed hH
  simp [relCommutativityDegree_def, Measure.real, borelHaar_prod_eq_prod_apply]
end RelDegrees
section RelNilpotencyDegrees
variable (n : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G] [CompactSpace G]
/-- Relative `n`-th nilpotency degree `d^{(n)}(H, G)` of a closed subgroup `H` of `G`. -/
noncomputable def relNilpotencyDegree (H : Subgroup G) (hH : IsClosed (H : Set G)) : ℝ :=
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  (borelHaar ((Fin n → H) × G)).real (relCommutingTuples n H)
/-- Definitional equation for `relNilpotencyDegree`. -/
theorem relNilpotencyDegree_def (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relNilpotencyDegree n H hH =
      (borelHaar ((Fin n → H) × G)).real (relCommutingTuples n H) := by rfl
/-- `relNilpotencyDegree n H hH` is nonnegative. -/
theorem relNilpotencyDegree_nonneg (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    0 ≤ relNilpotencyDegree n H hH := by
  let _ := compactSpace_of_isClosed hH; exact borelHaar_real_nonneg _
/-- `relNilpotencyDegree n H hH` is at most `1`. -/
theorem relNilpotencyDegree_le_one (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    relNilpotencyDegree n H hH ≤ 1 := by
  let _ := compactSpace_of_isClosed hH; exact borelHaar_real_le_one _
end RelNilpotencyDegrees
section DegreeSpecializations
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
/-- At `n = 1`, `relNilpotencyDegree 1 H hH` coincides with `relCommutativityDegree H hH`. -/
@[simp] theorem relNilpotencyDegree_one (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    relNilpotencyDegree 1 H hH = relCommutativityDegree H hH := by
  let _ := compactSpace_of_isClosed hH
  let e := prodCongrContinuousMulEquiv (finOneContinuousMulEquiv H) (.refl G)
  rw [relNilpotencyDegree_def, relCommutativityDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv e]; rfl
variable (G)
/-- At `n = 1`, `nilpotencyDegree 1 G` coincides with `commutativityDegree G`. -/
@[simp] theorem nilpotencyDegree_one : nilpotencyDegree 1 G = commutativityDegree G := by
  rw [nilpotencyDegree_def, commutativityDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv (finTwoContinuousMulEquiv G)]; rfl
/-- At `H = ⊤`, `relCommutativityDegree ⊤ isClosed_univ` equals `commutativityDegree G`. -/
@[simp] theorem relCommutativityDegree_top :
    relCommutativityDegree (⊤ : Subgroup G) isClosed_univ = commutativityDegree G := by
  let _ := compactSpace_of_isClosed (H := (⊤ : Subgroup G)) isClosed_univ
  let e := prodCongrContinuousMulEquiv (topContinuousMulEquiv G) (.refl G)
  rw [relCommutativityDegree_def, commutativityDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv e]; rfl
end DegreeSpecializations
/-- At `H = ⊤`, `relNilpotencyDegree n ⊤ isClosed_univ` equals `nilpotencyDegree n G`. -/
@[simp] theorem relNilpotencyDegree_top (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] :
    relNilpotencyDegree n (⊤ : Subgroup G) isClosed_univ = nilpotencyDegree n G := by
  let _ := compactSpace_of_isClosed (H := (⊤ : Subgroup G)) isClosed_univ
  let e := (prodCongrContinuousMulEquiv
    (piCongrRightContinuousMulEquiv n (topContinuousMulEquiv G)) (.refl G)).trans
      (snocPiContinuousMulEquiv n G)
  rw [relNilpotencyDegree_def, nilpotencyDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv e]
  congr 1; symm; ext ⟨f, g⟩; change Group.leftIteratedComm n (Fin.snoc (fun i ↦ ↑(f i)) g) = 1 ↔ _
  rw [leftIteratedComm_snoc_eq_iteratedElemCommutator, mem_relCommutingTuples_iff]
/-- In a commutative compact group `G`, `nilpotencyDegree n G = 1` for every `1 ≤ n`. -/
theorem nilpotencyDegree_eq_one_of_isMulCommutative {n : ℕ} (hn : 1 ≤ n) (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G] :
    nilpotencyDegree n G = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [nilpotencyDegree_def, show commutingTuples (m + 1) G = Set.univ by
    ext x; simp [Group.leftIteratedComm_succ, commutatorElement_eq_one_iff_mul_comm, mul_comm'],
    borelHaar_real_univ]
section Isomorphism
variable {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
/-- Topological group isomorphisms preserve `commutativityDegree`. -/
theorem commutativityDegree_congr (e : G ≃ₜ* G') :
    commutativityDegree G = commutativityDegree G' := by
  rw [commutativityDegree_def, commutativityDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv (prodCongrContinuousMulEquiv e e)]
  congr 1; symm; ext p; change ⁅e p.1, e p.2⁆ = 1 ↔ ⁅p.1, p.2⁆ = 1
  rw [← map_commutatorElement e, ← map_one e, e.injective.eq_iff]
/-- Topological group isomorphisms preserve `nilpotencyDegree n`. -/
theorem nilpotencyDegree_congr (n : ℕ) (e : G ≃ₜ* G') :
    nilpotencyDegree n G = nilpotencyDegree n G' := by
  rw [nilpotencyDegree_def, nilpotencyDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv (piCongrRightContinuousMulEquiv (n + 1) e)]
  congr 1; symm; ext x; change Group.leftIteratedComm n (fun i ↦ e (x i)) = 1 ↔ _
  rw [← MonoidHom.map_leftIteratedComm e, ← map_one e, e.injective.eq_iff,
    mem_commutingTuples_iff]
private def subgroupMapContinuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G) :
    H ≃ₜ* H.map e.toMonoidHom :=
  { e.toMulEquiv.subgroupMap H with
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
/-- Topological group isomorphisms preserve `relCommutativityDegree` via `Subgroup.map`. -/
theorem relCommutativityDegree_map_continuousMulEquiv (e : G ≃ₜ* G') (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hH' : IsClosed (H.map e.toMonoidHom : Set G')) :
    relCommutativityDegree (H.map e.toMonoidHom) hH' = relCommutativityDegree H hH := by
  let _ := compactSpace_of_isClosed hH; let _ := compactSpace_of_isClosed hH'
  rw [relCommutativityDegree_def, relCommutativityDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv
      (prodCongrContinuousMulEquiv (subgroupMapContinuousMulEquiv e H) e)]
  congr 1; ext p; change ⁅e (p.1 : G), e p.2⁆ = 1 ↔ ⁅(p.1 : G), p.2⁆ = 1
  rw [← map_commutatorElement e, ← map_one e, e.injective.eq_iff]
/-- Topological group isomorphisms preserve `relNilpotencyDegree n` via `Subgroup.map`. -/
theorem relNilpotencyDegree_map_continuousMulEquiv (n : ℕ) (e : G ≃ₜ* G') (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hH' : IsClosed (H.map e.toMonoidHom : Set G')) :
    relNilpotencyDegree n (H.map e.toMonoidHom) hH' = relNilpotencyDegree n H hH := by
  let _ := compactSpace_of_isClosed hH; let _ := compactSpace_of_isClosed hH'
  let en := prodCongrContinuousMulEquiv
    (piCongrRightContinuousMulEquiv n (subgroupMapContinuousMulEquiv e H)) e
  rw [relNilpotencyDegree_def, relNilpotencyDegree_def,
    ← borelHaar_real_preimage_continuousMulEquiv en]
  congr 1; ext p; change Group.iteratedElemCommutator n (fun i ↦ e ↑(p.1 i)) (e p.2) = 1 ↔ _
  rw [← MonoidHom.map_iteratedElemCommutator e, ← map_one e, e.injective.eq_iff,
    mem_relCommutingTuples_iff]
end Isomorphism
/-- Topological group isomorphisms preserve closedness of subgroups under `Subgroup.map`. -/
theorem isClosed_map_continuousMulEquiv {G G' : Type*} [Group G] [TopologicalSpace G]
    [Group G'] [TopologicalSpace G'] (e : G ≃ₜ* G') {H : Subgroup G}
    (hH : IsClosed (H : Set G)) : IsClosed (H.map e.toMonoidHom : Set G') := by
  rw [Subgroup.coe_map]; exact e.toHomeomorph.isClosed_image.mpr hH
section FiniteDiscrete
/-- On a finite discrete group, `nilpotencyDegree n G` is the counting ratio on `G^(n + 1)`. -/
theorem nilpotencyDegree_eq_ncard_div (n : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] : nilpotencyDegree n G =
      ((commutingTuples n G).ncard : ℝ) / (Nat.card G : ℝ) ^ (n + 1) := by
  rw [nilpotencyDegree_def, borelHaar_real_apply_of_discrete, Nat.card_fun, Nat.card_fin,
    Nat.cast_pow]
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]
/-- Finite discrete bridge identifying `relNilpotencyDegree` with `multRelCommProb`. -/
theorem relNilpotencyDegree_eq_multRelCommProb (n : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    relNilpotencyDegree n H hH = (Group.multRelCommProb n H ⊤ : ℝ) := by
  let _ := compactSpace_of_isClosed hH
  have hnum : (relCommutingTuples n H).ncard = Nat.card {p : (Fin n → H) × (⊤ : Subgroup G) //
      Group.iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_congr
      { toFun := fun p ↦ ⟨(p.1.1, ⟨p.1.2, trivial⟩), p.2⟩
        invFun := fun q ↦ ⟨(q.1.1, (q.1.2 : G)), q.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hden : Nat.card ((Fin n → H) × G) = Nat.card H ^ n * Nat.card (⊤ : Subgroup G) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv]
  rw [relNilpotencyDegree_def, borelHaar_real_apply_of_discrete, hnum, hden,
    Group.multRelCommProb_def]; push_cast; rfl
/-- On a finite discrete group `G`, `relCommutativityDegree H hH` equals `relCommProb H ⊤`. -/
theorem relCommutativityDegree_eq_relCommProb (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    relCommutativityDegree H hH = (Group.relCommProb H ⊤ : ℝ) := by
  rw [← relNilpotencyDegree_one, relNilpotencyDegree_eq_multRelCommProb,
    Group.multRelCommProb_one_eq_relCommProb]
variable (G) in
/-- On a finite discrete group `G`, `commutativityDegree G` coincides with `(commProb G : ℝ)`. -/
theorem commutativityDegree_eq_commProb : commutativityDegree G = (commProb G : ℝ) := by
  rw [← relCommutativityDegree_top, relCommutativityDegree_eq_relCommProb,
    Group.relCommProb_top_top_eq_commProb]
end FiniteDiscrete

/-! ### 3. Topological closedness helpers for subgroups and quotients -/

/-- Restricting a closed subgroup `K ≤ G` to `H ≤ G` yields a closed subgroup of `H`. -/
theorem isClosed_subgroupOf {G : Type*} [Group G] [TopologicalSpace G] {H K : Subgroup G}
    (hK : IsClosed (K : Set G)) : IsClosed (K.subgroupOf H : Set H) :=
  hK.preimage continuous_subtype_val
section T2Subgroups
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
/-- In a Hausdorff topological group `G`, the centralizer of any singleton `{x}` is closed. -/
theorem isClosed_centralizer_singleton (x : G) :
    IsClosed (Subgroup.centralizer ({x} : Set G) : Set G) := by
  convert isClosed_eq (continuous_mul_const x) (continuous_const_mul x) using 1
  ext g; simp [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
/-- In a Hausdorff topological group `G`, the centralizer of any subset `S ⊆ G` is closed. -/
theorem isClosed_centralizer (S : Set G) : IsClosed (Subgroup.centralizer S : Set G) := by
  convert isClosed_biInter fun x (_ : x ∈ S) ↦ isClosed_centralizer_singleton x using 1
  ext g; simp [Subgroup.mem_centralizer_iff, eq_comm]
variable (G)
/-- In a Hausdorff topological group `G`, the center `Subgroup.center G` is closed. -/
theorem isClosed_center : IsClosed (Subgroup.center G : Set G) := by
  convert isClosed_centralizer (Set.univ : Set G) using 1
  ext g; simp [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]
/-- In a Hausdorff topological group `G`, every upper central series term is closed. -/
theorem isClosed_upperCentralSeries (n : ℕ) :
    IsClosed (Subgroup.upperCentralSeries G n : Set G) := by
  induction n with
  | zero =>
    rw [show (Subgroup.upperCentralSeries G 0 : Set G) = {1} by
      rw [Subgroup.upperCentralSeries_zero]; rfl]; exact isClosed_singleton
  | succ n ih =>
    convert isClosed_iInter fun y : G ↦ ih.preimage
      ((continuous_commutatorPairMap G).comp (continuous_id.prodMk (continuous_const (y := y))))
      using 1
    ext x; simp [Subgroup.mem_upperCentralSeries_succ_iff]
end T2Subgroups
section NormalQuotient
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
/-- Quotient `G ⧸ N` of a topological group `G` by a closed normal subgroup `N` is Hausdorff. -/
theorem t2Space_quotient {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G)) :
    T2Space (G ⧸ N) :=
  have : T1Space (G ⧸ N) := QuotientGroup.t1Space_iff.mpr hN
  IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
variable [CompactSpace G] {H N : Subgroup G} [N.Normal]
/-- Image `H.map (QuotientGroup.mk' N)` is closed in `G ⧸ N` when `H` and `N` are closed. -/
theorem isClosed_map_quotientMk (hH : IsClosed (H : Set G)) (hN : IsClosed (N : Set G)) :
    IsClosed (H.map (QuotientGroup.mk' N) : Set (G ⧸ N)) := by
  have : T2Space (G ⧸ N) := t2Space_quotient hN; rw [Subgroup.coe_map]
  exact (hH.isCompact.image (QuotientGroup.continuous_mk (N := N))).isClosed
/-- Canonical continuous multiplicative isomorphism `H ⧸ N.subgroupOf H ≃ₜ* H.map (mk' N)`. -/
noncomputable def quotientSubgroupOfContinuousMulEquivMap (hH : IsClosed (H : Set G))
    (hN : IsClosed (N : Set G)) : H ⧸ N.subgroupOf H ≃ₜ* H.map (QuotientGroup.mk' N) := by
  let _ := compactSpace_of_isClosed hH; have : T2Space (G ⧸ N) := t2Space_quotient hN
  let ψ : H →* H.map (QuotientGroup.mk' N) :=
    { toFun := fun h ↦ ⟨QuotientGroup.mk' N (h : G), ⟨(h : G), h.2, rfl⟩⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hψ_surj : Function.Surjective ψ := fun ⟨_, h, hh, rfl⟩ ↦ ⟨⟨h, hh⟩, rfl⟩
  have hker : N.subgroupOf H = ψ.ker := by
    ext h; simp [ψ, Subgroup.mem_subgroupOf, Subtype.ext_iff, QuotientGroup.eq_one_iff]
  let eAlg : H ⧸ N.subgroupOf H ≃* H.map (QuotientGroup.mk' N) :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  have he_cont : Continuous eAlg := by
    rw [(QuotientGroup.isQuotientMap_mk (N.subgroupOf H)).continuous_iff]
    exact ((QuotientGroup.continuous_mk (N := N)).comp continuous_subtype_val).subtype_mk _
  exact { eAlg with continuous_toFun := he_cont, continuous_invFun :=
    (he_cont.homeoOfEquivCompactToT2 (f := eAlg.toEquiv)).symm.continuous }
/-- Action of `quotientSubgroupOfContinuousMulEquivMap` on a coset `QuotientGroup.mk h`. -/
@[simp] theorem coe_quotientSubgroupOfContinuousMulEquivMap_mk (hH : IsClosed (H : Set G))
    (hN : IsClosed (N : Set G)) (h : H) :
    ((quotientSubgroupOfContinuousMulEquivMap hH hN (QuotientGroup.mk h) :
        H.map (QuotientGroup.mk' N)) : G ⧸ N) = QuotientGroup.mk' N (h : G) := by rfl
end NormalQuotient

/-! ### 4. Fubini and centralizer integral representations -/

private lemma slice_commutingPairs_eq_centralizer {G : Type*} [Group G] (x : G) :
    {g : G | (x, g) ∈ commutingPairs G} = (Subgroup.centralizer ({x} : Set G) : Set G) := by
  ext g
  simp [commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_centralizer_singleton_iff,
    commute_iff_eq, eq_comm]
private lemma slice_relCommutingTuples_eq_centralizer {G : Type*} [Group G] (H : Subgroup G)
    (m : ℕ) (h : Fin (m + 1) → H) : {g : G | (h, g) ∈ relCommutingTuples (m + 1) H} =
      ↑(Subgroup.centralizer ({Group.leftIteratedComm m fun i ↦ (h i : G)} : Set G)) := by
  ext g
  change Group.iteratedElemCommutator (m + 1) (fun i ↦ (h i : G)) g = 1 ↔
    g ∈ Subgroup.centralizer ({Group.leftIteratedComm m fun i ↦ (h i : G)} : Set G)
  rw [Group.iteratedElemCommutator_succ, commutatorElement_eq_one_iff_mul_comm,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]
section CentralizerIntegrals
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G]
omit [T2Space G] in
private lemma centralizer_measure_norm_le_one (x : G) :
    ‖(borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (borelHaar_real_nonneg _)]; exact borelHaar_real_le_one _
variable (G) in
/-- Borel measurability on `G` of `x ↦ (borelHaar G).real (C_G(x))`. -/
theorem measurable_centralizer_measure : @Measurable G ℝ (borel G) _
    (fun x : G ↦ (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G)) := by
  simpa only [slice_commutingPairs_eq_centralizer] using
    measurable_borelHaar_real_prod_mk_left (measurableSet_commutingPairs G)
/-- Indicator integral identity for `(borelHaar G).real (C_G([h_0, ..., h_m]))`. -/
theorem centralizer_measure_eq_integral_indicator (H : Subgroup G) (m : ℕ)
    (h : Fin (m + 1) → H) :
    (borelHaar G).real
        (Subgroup.centralizer ({Group.leftIteratedComm m (fun i ↦ (h i : G))} : Set G) : Set G) =
      ∫ g : G, (relCommutingTuples (m + 1) H).indicator
        (1 : ((Fin (m + 1) → H) × G) → ℝ) (h, g) ∂borelHaar G := by
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  let S : Set G := ↑(Subgroup.centralizer ({Group.leftIteratedComm m fun i ↦ (h i : G)} : Set G))
  have hind : (fun g : G ↦ (relCommutingTuples (m + 1) H).indicator
      (1 : ((Fin (m + 1) → H) × G) → ℝ) (h, g)) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext g; have hmem : (h, g) ∈ relCommutingTuples (m + 1) H ↔ g ∈ S := by
      change g ∈ {g : G | (h, g) ∈ relCommutingTuples (m + 1) H} ↔ g ∈ S
      rw [slice_relCommutingTuples_eq_centralizer H m h]
    by_cases hg : g ∈ S <;> simp [S, hg, hmem]
  rw [hind, integral_indicator_const (1 : ℝ) (isClosed_centralizer_singleton _).measurableSet,
    smul_eq_mul, mul_one]
/-- Integral representation of `relNilpotencyDegree (m + 1) H hH` over `Fin (m + 1) → H`. -/
theorem relNilpotencyDegree_succ_eq_integral_centralizer (m : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relNilpotencyDegree (m + 1) H hH =
      ∫ h : Fin (m + 1) → H, (borelHaar G).real
        (Subgroup.centralizer ({Group.leftIteratedComm m (fun i ↦ (h i : G))} : Set G) : Set G)
        ∂borelHaar (Fin (m + 1) → H) := by
  let _ := compactSpace_of_isClosed hH
  rw [relNilpotencyDegree_def, borelHaar_real_prod_apply (measurableSet_relCommutingTuples _ H)]
  simp only [slice_relCommutingTuples_eq_centralizer]
/-- Iterated `(m + 1)`-fold Borel Haar integral formula for `relNilpotencyDegree (m + 1) H hH`. -/
theorem relNilpotencyDegree_succ_eq_iteratedIntegral_centralizer (m : ℕ) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relNilpotencyDegree (m + 1) H hH =
      iteratedBorelHaarIntegral H (m + 1) (fun h ↦ (borelHaar G).real
        (Subgroup.centralizer ({Group.leftIteratedComm m (fun i ↦ (h i : G))} : Set G) :
          Set G)) := by
  let _ := compactSpace_of_isClosed hH; let _ : MeasurableSpace G := borel G
  let _ : MeasurableSpace (Fin (m + 1) → H) := borel _
  have : BorelSpace (Fin (m + 1) → H) := ⟨rfl⟩; have : BorelSpace G := ⟨rfl⟩
  have hcont : Continuous (fun h : Fin (m + 1) → H ↦
      Group.leftIteratedComm m (fun i ↦ (h i : G))) :=
    (continuous_leftIteratedComm m G).comp
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))
  exact (relNilpotencyDegree_succ_eq_integral_centralizer m H hH).trans
    (integral_borelHaar_pi_eq_iterated ((measurable_centralizer_measure G).comp hcont.measurable)
      ⟨1, fun _ ↦ centralizer_measure_norm_le_one _⟩)
/-- Left-slice centralizer integral formula `d(H, G) = ∫ h : H, μ_G(C_G(h)) dμ_H(h)`. -/
theorem relCommutativityDegree_eq_integral_centralizer_left (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relCommutativityDegree H hH =
      ∫ h : H, (borelHaar G).real (Subgroup.centralizer ({(h : G)} : Set G) : Set G)
        ∂borelHaar H := by
  let _ := compactSpace_of_isClosed hH
  rw [← relNilpotencyDegree_one, relNilpotencyDegree_succ_eq_iteratedIntegral_centralizer,
    iteratedBorelHaarIntegral_one]; rfl
/-- Right-slice centralizer integral formula `d(H, G) = ∫ g : G, μ_H(C_H(g)) dμ_G(g)`. -/
theorem relCommutativityDegree_eq_integral_centralizer_right (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    let _ : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    relCommutativityDegree H hH =
      ∫ g : G, (borelHaar H).real ((Subgroup.centralizer ({g} : Set G)).subgroupOf H : Set H)
        ∂borelHaar G := by
  let _ := compactSpace_of_isClosed hH
  rw [relCommutativityDegree_def,
    borelHaar_real_prod_apply_symm (measurableSet_relCommutingPairs H)]
  congr with g; congr 1; ext h
  simp [commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_subgroupOf,
    Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
variable (G) in
/-- Centralizer integral formula `d(G) = ∫ x : G, μ_G(C_G(x)) dμ_G(x)`. -/
theorem commutativityDegree_eq_integral_centralizer : commutativityDegree G =
    ∫ x : G, (borelHaar G).real (Subgroup.centralizer ({x} : Set G) : Set G) ∂borelHaar G := by
  rw [commutativityDegree_def, borelHaar_real_prod_apply (measurableSet_commutingPairs G)]
  simp only [slice_commutingPairs_eq_centralizer]
end CentralizerIntegrals
section AbsCentralizerIntegrals
variable (m : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]
/-- Integral representation of `nilpotencyDegree (m + 1) G` over `Fin (m + 1) → G`. -/
theorem nilpotencyDegree_succ_eq_integral_centralizer : nilpotencyDegree (m + 1) G =
    ∫ x : Fin (m + 1) → G,
      (borelHaar G).real (Subgroup.centralizer ({Group.leftIteratedComm m x} : Set G) : Set G)
      ∂borelHaar (Fin (m + 1) → G) := by
  let _ := compactSpace_of_isClosed (H := (⊤ : Subgroup G)) isClosed_univ
  let e := piCongrRightContinuousMulEquiv (m + 1) (topContinuousMulEquiv G)
  rw [← relNilpotencyDegree_top, relNilpotencyDegree_succ_eq_integral_centralizer,
    ← integral_borelHaar_comp_continuousMulEquiv e]; rfl
/-- Iterated `(m + 1)`-fold Borel Haar integral representation of `nilpotencyDegree (m + 1) G`. -/
theorem nilpotencyDegree_succ_eq_iteratedIntegral_centralizer : nilpotencyDegree (m + 1) G =
    iteratedBorelHaarIntegral G (m + 1) (fun x ↦ (borelHaar G).real
      (Subgroup.centralizer ({Group.leftIteratedComm m x} : Set G) : Set G)) := by
  let _ : MeasurableSpace (Fin (m + 1) → G) := borel _
  have : BorelSpace (Fin (m + 1) → G) := ⟨rfl⟩
  let _ : MeasurableSpace G := borel G; have : BorelSpace G := ⟨rfl⟩
  have hmeas :=
    (measurable_centralizer_measure G).comp (continuous_leftIteratedComm m G).measurable
  exact (nilpotencyDegree_succ_eq_integral_centralizer m G).trans
    (integral_borelHaar_pi_eq_iterated hmeas ⟨1, fun _ ↦ centralizer_measure_norm_le_one _⟩)
end AbsCentralizerIntegrals

/-! ### 5. Closed-subgroup index and Haar measure relations -/

section IndexMeasure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
/-- If a closed subgroup `H ≤ G` has finite index `n ≠ 0`, then `(borelHaar G).real H = 1 / n`. -/
theorem closedSubgroup_measure_eq_inv_of_index_eq (H : Subgroup G) (hH : IsClosed (H : Set G))
    {n : ℕ} (hn : n ≠ 0) (hidx : ENat.card (G ⧸ H) = (n : ℕ∞)) :
    (borelHaar G).real (H : Set G) = 1 / (n : ℝ) :=
  (enatCard_quotient_eq_iff_borelHaar_real_eq_inv H hH hn).mp hidx
/-- Finite-index closed subgroup measure formula `(borelHaar G).real H = 1 / (H.index : ℝ)`. -/
theorem closedSubgroup_measure_eq_inv_index (H : Subgroup G) (hH : IsClosed (H : Set G))
    [H.FiniteIndex] : (borelHaar G).real (H : Set G) = 1 / (H.index : ℝ) := by
  rw [one_div, borelHaar_real_subgroup_of_finiteIndex H hH]
/-- If a closed subgroup `H ≤ G` has `ENat.card (G ⧸ H) = ⊤`, then `(borelHaar G).real H = 0`. -/
theorem closedSubgroup_measure_eq_zero_of_infinite_index (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hinf : ENat.card (G ⧸ H) = ⊤) :
    (borelHaar G).real (H : Set G) = 0 := by
  simp [Measure.real, borelHaar_subgroup_eq_inv_enatCard H hH, hinf]
/-- If `G ⧸ H` is infinite for a closed subgroup `H ≤ G`, then `(borelHaar G).real H = 0`. -/
theorem closedSubgroup_measure_eq_zero_of_infinite_quotient (H : Subgroup G)
    (hH : IsClosed (H : Set G)) [Infinite (G ⧸ H)] : (borelHaar G).real (H : Set G) = 0 :=
  borelHaar_real_subgroup_of_infinite_quotient H hH
/-- If `(n : ℕ∞) ≤ ENat.card (G ⧸ H)` with `n ≠ 0`, then `(borelHaar G).real H ≤ 1 / n`. -/
theorem closedSubgroup_measure_le_inv_of_le_index (H : Subgroup G) (hH : IsClosed (H : Set G))
    {n : ℕ} (hn : n ≠ 0) (hle : (n : ℕ∞) ≤ ENat.card (G ⧸ H)) :
    (borelHaar G).real (H : Set G) ≤ 1 / (n : ℝ) :=
  borelHaar_real_subgroup_le_inv_of_le_enatCard H hH hn hle
/-- If `ENat.card (G ⧸ H) ≤ (n : ℕ∞)`, then `1 / n ≤ (borelHaar G).real H`. -/
theorem inv_le_closedSubgroup_measure_of_index_le (H : Subgroup G) (hH : IsClosed (H : Set G))
    {n : ℕ} (hle : ENat.card (G ⧸ H) ≤ (n : ℕ∞)) : 1 / (n : ℝ) ≤ (borelHaar G).real (H : Set G) :=
  inv_le_borelHaar_real_subgroup_of_enatCard_le H hH hle
/-- For `n ≠ 0` and closed `H ≤ G`, `ENat.card (G ⧸ H) = n` iff `(borelHaar G).real H = 1 / n`. -/
theorem closedSubgroup_index_eq_iff_measure_eq_inv (H : Subgroup G) (hH : IsClosed (H : Set G))
    {n : ℕ} (hn : n ≠ 0) :
    ENat.card (G ⧸ H) = (n : ℕ∞) ↔ (borelHaar G).real (H : Set G) = 1 / (n : ℝ) :=
  enatCard_quotient_eq_iff_borelHaar_real_eq_inv H hH hn
/-- A closed subgroup `H` of a compact group `G` has Haar measure `1` if and only if `H = ⊤`. -/
theorem closedSubgroup_measure_eq_one_iff (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    (borelHaar G).real (H : Set G) = 1 ↔ H = ⊤ := by
  have h1 := (closedSubgroup_index_eq_iff_measure_eq_inv H hH one_ne_zero).symm
  simp only [Nat.cast_one, div_one] at h1; rw [h1, ENat.card_eq_one_iff_unique]
  refine ⟨fun ⟨huniq⟩ ↦ ?_, fun htop ↦ ?_⟩
  · have : Unique (G ⧸ H) := huniq; exact QuotientGroup.subsingleton_iff.mp inferInstance
  · have : Subsingleton (G ⧸ H) := QuotientGroup.subsingleton_iff.mpr htop; exact ⟨Unique.mk' _⟩
/-- Any proper closed subgroup `H ≠ ⊤` of `G` satisfies `(borelHaar G).real H ≤ 1 / 2`. -/
theorem closedSubgroup_measure_le_half_of_ne_top (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hne : H ≠ ⊤) : (borelHaar G).real (H : Set G) ≤ 1 / 2 := by
  have hnsub : ¬ Subsingleton (G ⧸ H) := mt QuotientGroup.subsingleton_iff.mp hne
  obtain ⟨x, y, hxy⟩ := not_subsingleton_iff_nontrivial.mp hnsub
  have hinj : Function.Injective (fun b : Bool ↦ if b then x else y) := by
    intro a b hab; cases a <;> cases b <;> simp [hxy, hxy.symm] at hab ⊢
  have hle : (2 : ℕ∞) ≤ ENat.card (G ⧸ H) := by simpa using ENat.card_le_card_of_injective hinj
  simpa using closedSubgroup_measure_le_inv_of_le_index H hH two_ne_zero hle
end IndexMeasure

end Papers.arxiv_0910_4716
