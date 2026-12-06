module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Chiniforooshan, Vašek Chvátal, "A de
   Bruijn - Erdős theorem and metric spaces", arXiv:0906.0123 (v1),
   https://arxiv.org/abs/0906.0123. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_0123.Graph
public import Papers.arxiv_0906_0123.OneTwo
import Mathlib.Tactic.FinCases

/-!
# Non-vacuity witnesses

- `lemma_2_1_hyps`: for the empty hypergraph on `Fin 4`, `x = 0` and `T = {1, 2, 3}` satisfy the
  hypotheses of `lemma_2_1`.
- `theorem_3_1_hyps`: the discrete metric on `Fin 2` with `δ = D = 1` satisfies the hypotheses of
  `theorem_3_1`.
- `theorem_4_1_hyps`: the complete graph on `Fin 3` is connected, has `3 ≥ 2` vertices, and no
  line equals the whole vertex set, as required by `theorem_4_1` and `corollary_4_2`.
- `lemma_5_2_iii_hyps`, `lemma_5_2_iv_hyps`, `lemma_5_2_v_hyps`: `1`-`2` metric spaces satisfying
  the hypotheses of Lemma 5.2 (iii)–(v), including the twin conditions. The metric `grp` on
  `Fin 6` is the construction of the proof of Theorem 5.1 with the two groups `{0, 1, 2}` and
  `{3, 4, 5}`.
-/

public section

open Finset

namespace Papers.arxiv_0906_0123

/-- The discrete metric. -/
noncomputable def discrete (X : Type*) [DecidableEq X] (x y : X) : ℝ := if x = y then 0 else 1

theorem isOneTwo_discrete (X : Type*) [DecidableEq X] : IsOneTwo (discrete X) :=
  isOneTwo_of (fun x ↦ by simp [discrete]) (fun x y h ↦ Or.inl (by simp [discrete, h]))
    (fun x y ↦ by unfold discrete; split_ifs with h1 h2 h2 <;> simp_all)

/-- The `1`-`2` metric on `Fin 6` with groups `{0, 1, 2}` and `{3, 4, 5}`: distance `2` inside a
group and `1` across groups. -/
noncomputable def grp (x y : Fin 6) : ℝ :=
  if x = y then 0 else if x.val / 3 = y.val / 3 then 2 else 1

theorem isOneTwo_grp : IsOneTwo grp :=
  isOneTwo_of (fun x ↦ by simp [grp])
    (fun x y h ↦ by unfold grp; split_ifs <;> simp_all)
    (fun x y ↦ by unfold grp; split_ifs <;> simp_all [eq_comm])

/-- **Non-vacuity of `lemma_2_1`.** -/
theorem lemma_2_1_hyps :
    let E : Fin 4 → Fin 4 → Fin 4 → Prop := fun _ _ _ ↦ False
    (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4)) ∧
      ∀ u ∈ ({1, 2, 3} : Finset (Fin 4)), ∀ v ∈ ({1, 2, 3} : Finset (Fin 4)),
        ∀ w ∈ ({1, 2, 3} : Finset (Fin 4)), u ≠ v → u ≠ w → v ≠ w →
          ¬(E 0 u v ∧ E 0 u w ∧ E 0 v w ∧ E u v w) :=
  ⟨by decide, fun _ _ _ _ _ _ _ _ _ h ↦ h.1⟩

/-- **Non-vacuity of `theorem_3_1`.** -/
theorem theorem_3_1_hyps :
    IsMetric (discrete (Fin 2)) ∧ 2 ≤ Fintype.card (Fin 2) ∧
      (∀ x y : Fin 2, x ≠ y → (1 : ℝ) ≤ discrete (Fin 2) x y) ∧
      ∀ x y : Fin 2, discrete (Fin 2) x y ≤ 1 :=
  ⟨(isOneTwo_discrete _).isMetric, by simp, fun x y h ↦ by simp [discrete, h],
    fun x y ↦ by unfold discrete; split_ifs <;> norm_num⟩

/-- **Non-vacuity of `theorem_4_1` and `corollary_4_2`.** -/
theorem theorem_4_1_hyps :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ 2 ≤ Fintype.card (Fin 3) ∧
      ∀ L ∈ lines (metricE fun a b ↦ ((⊤ : SimpleGraph (Fin 3)).dist a b : ℝ)), L ≠ univ := by
  refine ⟨SimpleGraph.connected_top, by simp, fun L hL hLu ↦ ?_⟩
  obtain ⟨u, v, huv, rfl⟩ := mem_lines.mp hL
  have hd : ∀ a b : Fin 3, a ≠ b → ((⊤ : SimpleGraph (Fin 3)).dist a b : ℝ) = 1 := by
    intro a b hab
    rw [SimpleGraph.dist_top_of_ne hab, Nat.cast_one]
  have key : ∀ u v : Fin 3, ∃ w, w ≠ u ∧ w ≠ v := by decide
  obtain ⟨w, hwu, hwv⟩ := key u v
  have hw : w ∈ line (metricE fun a b ↦ ((⊤ : SimpleGraph (Fin 3)).dist a b : ℝ)) u v :=
    hLu ▸ mem_univ w
  rcases mem_line.mp hw with h | h | h
  · exact hwu h
  · exact hwv h
  · rcases metricE_iff.mp h with h | h | h <;> obtain ⟨h1, h2, h3, h4⟩ := btw_iff.mp h <;>
      rw [hd _ _ h1, hd _ _ h2, hd _ _ h3] at h4 <;> norm_num at h4

/-- **Non-vacuity of `lemma_5_2_iii`.** In `grp`, `d(0,1) = d(3,4) = 2` and `5` is a twin of `4`
other than `3`. -/
theorem lemma_5_2_iii_hyps :
    IsOneTwo grp ∧ grp 0 1 = 2 ∧ grp 3 4 = 2 ∧ ∃ z, z ≠ 3 ∧ IsTwin grp 4 z := by
  refine ⟨isOneTwo_grp, by norm_num [grp], by norm_num [grp], 5, by decide,
    isTwin_iff.mpr ⟨by norm_num [grp], fun w hw4 hw5 ↦ ?_⟩⟩
  fin_cases w <;> simp_all [grp]

/-- **Non-vacuity of `lemma_5_2_iv`.** In the discrete metric on `Fin 3`, `0` and `2` are not
twins. -/
theorem lemma_5_2_iv_hyps :
    IsOneTwo (discrete (Fin 3)) ∧ discrete (Fin 3) 0 1 = 1 ∧ discrete (Fin 3) 1 2 = 1 ∧
      ¬IsTwin (discrete (Fin 3)) 0 2 :=
  ⟨isOneTwo_discrete _, by norm_num [discrete], by norm_num [discrete],
    fun h ↦ by rw [isTwin_iff] at h; norm_num [discrete] at h⟩

/-- **Non-vacuity of `lemma_5_2_v`.** In `grp`, `d(0,3) = 1`, `d(3,4) = 2` and `5` is a twin of
`4` other than `3`. -/
theorem lemma_5_2_v_hyps :
    IsOneTwo grp ∧ grp 0 3 = 1 ∧ grp 3 4 = 2 ∧ ∃ z, z ≠ 3 ∧ IsTwin grp 4 z := by
  obtain ⟨h1, -, h3, h4⟩ := lemma_5_2_iii_hyps
  exact ⟨h1, by norm_num [grp], h3, h4⟩

end Papers.arxiv_0906_0123
