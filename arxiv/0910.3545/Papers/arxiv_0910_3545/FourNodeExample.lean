module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Zlatanov, Ljupco Kocarev, "Random
   walks on networks: cumulative distribution of cover time", arXiv:0910.3545 (v1),
   https://arxiv.org/abs/0910.3545, DOI: https://doi.org/10.1103/PhysRevE.80.041102. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0910_3545.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import TauCeti.Probability.Process.MarkovChain

/-!
# Four-Node Diamond Graph Example (`arXiv:0910.3545v1`, Section 2.4)

Exact analytical formulas for the four-node diamond graph `diamondGraph` (`Fin 4`, mapping
1-indexed nodes `{1, 2, 3, 4}` to `{0, 1, 2, 3}`), matching Figures 1–4 and all matrix-power
formulas in Section 2.4 of Zlatanov & Kocarev (`cov-time-final.tex:276-399`), together with
their `t → ∞` limits and the `t = 2` counterexample to the paper's `κ_{14} - 1` indexing claim.

## Main declarations

* `Papers.«arxiv-0910.3545».diamondGraph`, `Papers.«arxiv-0910.3545».connected_diamondGraph`,
  `Papers.«arxiv-0910.3545».not_isBipartite_diamondGraph`: the 4-node diamond graph and its
  connectivity and non-bipartiteness.
* `Papers.«arxiv-0910.3545».walkMatrix_diamondGraph_eq`,
  `Papers.«arxiv-0910.3545».absorbingMatrix_diamondGraph_three_eq`,
  `Papers.«arxiv-0910.3545».commuteBlockMatrix_diamondGraph_zero_three_eq`,
  `Papers.«arxiv-0910.3545».absorbingMatrix_diamondGraph_one_three_eq`: exact matrices `M`,
  `D_4`, `C`, and `D_{4;2}`.
* `Papers.«arxiv-0910.3545».walkMatrix_diamondGraph_pow_zero_three`,
  `Papers.«arxiv-0910.3545».hittingCdfMatrix_diamondGraph_three_zero`,
  `Papers.«arxiv-0910.3545».commuteBlockMatrix_diamondGraph_pow_inl_inr`,
  `Papers.«arxiv-0910.3545».commuteBlockMatrix_diamondGraph_pow_inl_inr_rpow`,
  `Papers.«arxiv-0910.3545».hittingCdfMatrix_diamondGraph_one_three_zero`: exact closed-form
  formulas for `m_{14}^t`, `d_{14}^t`, `c_{15}^t`, and `d̃_{12}^t + d̃_{14}^t`, plus limits.
* `Papers.«arxiv-0910.3545».diamondGraph_commuteBlockMatrix_t2_counterexample`: explicit `t = 2`
  counterexample showing `c_{15}^2 = 0 ≠ P_0(κ_{03} ≤ 3) ≥ 1 / 6`.

## Source correspondence

* `cov-time-final.tex:276-399`, Figures 1–4 (`slika_1`–`slika_4`): Section 2.4 example.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_0910_3545

section DiamondGraph

/-- Four-node diamond graph on `Fin 4` (1-indexed nodes `{1, 2, 3, 4}` correspond to
`{0, 1, 2, 3}`): complete graph `K_4` minus the edge between `1` (node 2) and `3` (node 4). -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h13 ↦ h.2 (h13.elim (fun p ↦ Or.inr p.symm)
    (fun p ↦ Or.inl p.symm))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma diamondGraph_adj_iff (u v : Fin 4) :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) :=
  Iff.rfl

lemma diamondGraph_def :
    diamondGraph =
      { Adj := fun u v ↦ u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h13 ↦ h.2 (h13.elim (fun p ↦ Or.inr p.symm)
          (fun p ↦ Or.inl p.symm))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  ext u v
  exact diamondGraph_adj_iff u v

/-- Decidable adjacency relation on `diamondGraph`. -/
scoped instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ¬ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)))
    (diamondGraph_adj_iff u v).symm

lemma diamondGraph_degree_zero : diamondGraph.degree 0 = 3 := by decide

lemma diamondGraph_degree_one : diamondGraph.degree 1 = 2 := by decide

lemma diamondGraph_degree_two : diamondGraph.degree 2 = 3 := by decide

lemma diamondGraph_degree_three : diamondGraph.degree 3 = 2 := by decide

/-- `diamondGraph` is connected. -/
theorem connected_diamondGraph : diamondGraph.Connected := by
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 4, diamondGraph.Reachable 0 w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
  exact (h0 u).symm.trans (h0 v)

/-- `diamondGraph` is not bipartite because `{0, 1, 2}` forms a triangle. -/
theorem not_isBipartite_diamondGraph : ¬ diamondGraph.IsBipartite := by
  intro hbip
  obtain ⟨c⟩ := hbip
  have h01 : (c 0).val ≠ (c 1).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h12 : (c 1).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
  have h02 : (c 0).val ≠ (c 2).val := Fin.val_ne_of_ne (c.valid (by decide))
  omega

end DiamondGraph

section MatrixIdentities

/-- Exact transition matrix `M` of the simple random walk on `diamondGraph`
(`cov-time-final.tex:288-296`, Fig. 1). -/
theorem walkMatrix_diamondGraph_eq :
    walkMatrix diamondGraph =
      !![(0 : ℝ), 1 / 3, 1 / 3, 1 / 3;
         1 / 2, 0, 1 / 2, 0;
         1 / 3, 1 / 3, 0, 1 / 3;
         1 / 2, 0, 1 / 2, 0] := by
  ext i j
  rw [walkMatrix_def, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [diamondGraph_degree_zero, diamondGraph_degree_one,
      diamondGraph_degree_two, diamondGraph_degree_three]

/-- Exact absorbing transition matrix `D_4` at target node `4` (index `3`)
(`cov-time-final.tex:314-322`, Fig. 2). -/
theorem absorbingMatrix_diamondGraph_three_eq :
    absorbingMatrix (walkMatrix diamondGraph) {3} =
      !![(0 : ℝ), 1 / 3, 1 / 3, 1 / 3;
         1 / 2, 0, 1 / 2, 0;
         1 / 3, 1 / 3, 0, 1 / 3;
         0, 0, 0, 1] := by
  ext i j
  rw [absorbingMatrix_apply, walkMatrix_diamondGraph_eq]
  fin_cases i <;> fin_cases j <;> simp

/-- Exact two-copy commute block matrix `C` for commute time between node `1` (`0`) and node `4`
(`3`) (`cov-time-final.tex:334-347`, Fig. 3). -/
theorem commuteBlockMatrix_diamondGraph_zero_three_eq :
    commuteBlockMatrix (walkMatrix diamondGraph) 0 3 =
      Matrix.fromBlocks
        !![(0 : ℝ), 1 / 3, 1 / 3, 1 / 3;
           1 / 2, 0, 1 / 2, 0;
           1 / 3, 1 / 3, 0, 1 / 3;
           0, 0, 0, 0]
        !![(0 : ℝ), 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 1]
        (0 : Matrix (Fin 4) (Fin 4) ℝ)
        !![(1 : ℝ), 0, 0, 0;
           1 / 2, 0, 1 / 2, 0;
           1 / 3, 1 / 3, 0, 1 / 3;
           1 / 2, 0, 1 / 2, 0] := by
  rw [commuteBlockMatrix_def]
  congr 1
  · ext i j
    rw [zeroRowMatrix_apply, walkMatrix_diamondGraph_eq]
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    rw [singleOneMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp
  · ext i j
    rw [absorbingMatrix_apply, walkMatrix_diamondGraph_eq]
    fin_cases i <;> fin_cases j <;> simp

/-- Exact absorbing transition matrix `D_{4;2}` at target set `{2, 4}` (indices `{1, 3}`)
(`cov-time-final.tex:364-372`, Fig. 4). -/
theorem absorbingMatrix_diamondGraph_one_three_eq :
    absorbingMatrix (walkMatrix diamondGraph) {1, 3} =
      !![(0 : ℝ), 1 / 3, 1 / 3, 1 / 3;
         0, 1, 0, 0;
         1 / 3, 1 / 3, 0, 1 / 3;
         0, 0, 0, 1] := by
  ext i j
  rw [absorbingMatrix_apply, walkMatrix_diamondGraph_eq]
  fin_cases i <;> fin_cases j <;> simp

end MatrixIdentities

section WalkMatrixClosedForm

private lemma mul_walkMatrix_zero_one (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * walkMatrix diamondGraph) 0 1 = (1 / 3) * A 0 0 + (1 / 3) * A 0 2 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, walkMatrix_diamondGraph_eq]
  simp
  ring

private lemma mul_walkMatrix_zero_three (A : Matrix (Fin 4) (Fin 4) ℝ) :
    (A * walkMatrix diamondGraph) 0 3 = (1 / 3) * A 0 0 + (1 / 3) * A 0 2 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, walkMatrix_diamondGraph_eq]
  simp
  ring

private lemma walkMatrix_diamondGraph_pow_zero_one_eq_three (t : ℕ) :
    (walkMatrix diamondGraph ^ t) 0 1 = (walkMatrix diamondGraph ^ t) 0 3 := by
  cases t with
  | zero => simp
  | succ t =>
    rw [pow_succ, mul_walkMatrix_zero_one, mul_walkMatrix_zero_three]

/-- Exact closed form for `m_{14}^t = (M^t)_{0,3}` on `diamondGraph`
(`cov-time-final.tex:299`). -/
theorem walkMatrix_diamondGraph_pow_zero_three (t : ℕ) :
    (walkMatrix diamondGraph ^ t) 0 3 = (1 - (-1 : ℝ) ^ t * (2 / 3 : ℝ) ^ t) / 5 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsum : ∑ j : Fin 4, (walkMatrix diamondGraph ^ t) 0 j = 1 :=
      ((isStochasticMatrix_walkMatrix diamondGraph).pow t).row_sum 0
    rw [Fin.sum_univ_four, walkMatrix_diamondGraph_pow_zero_one_eq_three] at hsum
    rw [pow_succ, mul_walkMatrix_zero_three]
    have hstep : (1 / 3) * (walkMatrix diamondGraph ^ t) 0 0 +
        (1 / 3) * (walkMatrix diamondGraph ^ t) 0 2 =
        (1 - 2 * (walkMatrix diamondGraph ^ t) 0 3) / 3 := by
      linarith
    rw [hstep, ih, pow_succ (-1 : ℝ), pow_succ (2 / 3 : ℝ)]
    ring

/-- Asymptotic stationary entry `lim_{t → ∞} m_{14}^t = 1 / 5` (`cov-time-final.tex:301`). -/
theorem tendsto_walkMatrix_diamondGraph_pow_zero_three :
    Tendsto (fun t ↦ (walkMatrix diamondGraph ^ t) 0 3) atTop (𝓝 (1 / 5)) := by
  simp_rw [walkMatrix_diamondGraph_pow_zero_three, ← mul_pow]
  have h0 : Tendsto (fun t : ℕ ↦ ((-1 : ℝ) * (2 / 3 : ℝ)) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).div_const 5
  simpa using h1

end WalkMatrixClosedForm

section HittingThreeClosedForm

private lemma absorbingMatrix_three_mul_row0 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {3} * A) 0 j =
      (1 / 3) * A 1 j + (1 / 3) * A 2 j + (1 / 3) * A 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_three_eq]
  simp [add_assoc]

private lemma absorbingMatrix_three_mul_row1 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {3} * A) 1 j =
      (1 / 2) * A 0 j + (1 / 2) * A 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_three_eq]
  simp

private lemma absorbingMatrix_three_mul_row2 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {3} * A) 2 j =
      (1 / 3) * A 0 j + (1 / 3) * A 1 j + (1 / 3) * A 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_three_eq]
  simp [add_assoc]

private lemma absorbingMatrix_three_mul_row3 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {3} * A) 3 j = A 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_three_eq]
  simp

private lemma absorbingMatrix_three_pow_entries (t : ℕ) :
    (absorbingMatrix (walkMatrix diamondGraph) {3} ^ t) 3 3 = 1 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {3} ^ t) 0 3 =
      1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
        ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3)) ∧
    (absorbingMatrix (walkMatrix diamondGraph) {3} ^ t) 2 3 =
      1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
        ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3)) ∧
    (absorbingMatrix (walkMatrix diamondGraph) {3} ^ t) 1 3 =
      1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
        ((1 - √13) ^ t * (√13 - 5) + (1 + √13) ^ t * (√13 + 5)) := by
  have hs13 : √13 ≠ 0 := by positivity
  have hsq : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  induction t with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, one_mul, true_and]
    refine ⟨?_, ?_, ?_⟩ <;>
    · field_simp [hs13]
      ring
  | succ t ih =>
    rcases ih with ⟨ih3, ih0, ih2, ih1⟩
    have hm : (1 - √13) * (√13 - 3) = 2 * ((√13 - 3) + (√13 - 5)) := by nlinarith [hsq]
    have hp : (1 + √13) * (√13 + 3) = 2 * ((√13 + 3) + (√13 + 5)) := by nlinarith [hsq]
    have hm1 : (1 - √13) * (√13 - 5) = 6 * (√13 - 3) := by nlinarith [hsq]
    have hp1 : (1 + √13) * (√13 + 5) = 6 * (√13 + 3) := by nlinarith [hsq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pow_succ', absorbingMatrix_three_mul_row3, ih3]
    · rw [pow_succ', absorbingMatrix_three_mul_row0, ih1, ih2, ih3,
        pow_succ (6 : ℝ)⁻¹, pow_succ (1 - √13), pow_succ (1 + √13)]
      calc
        1 / 3 * (1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
            ((1 - √13) ^ t * (√13 - 5) + (1 + √13) ^ t * (√13 + 5))) +
          1 / 3 * (1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
            ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3))) +
          1 / 3 * 1
            = 1 - (6 : ℝ)⁻¹ ^ t * (6 : ℝ)⁻¹ / (2 * √13) *
                ((1 - √13) ^ t * (2 * ((√13 - 3) + (√13 - 5))) +
                 (1 + √13) ^ t * (2 * ((√13 + 3) + (√13 + 5)))) := by ring
        _ = 1 - (6 : ℝ)⁻¹ ^ t * (6 : ℝ)⁻¹ / (2 * √13) *
              ((1 - √13) ^ t * ((1 - √13) * (√13 - 3)) +
               (1 + √13) ^ t * ((1 + √13) * (√13 + 3))) := by rw [← hm, ← hp]
        _ = _ := by ring
    · rw [pow_succ', absorbingMatrix_three_mul_row2, ih0, ih1, ih3,
        pow_succ (6 : ℝ)⁻¹, pow_succ (1 - √13), pow_succ (1 + √13)]
      calc
        1 / 3 * (1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
            ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3))) +
          1 / 3 * (1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
            ((1 - √13) ^ t * (√13 - 5) + (1 + √13) ^ t * (√13 + 5))) +
          1 / 3 * 1
            = 1 - (6 : ℝ)⁻¹ ^ t * (6 : ℝ)⁻¹ / (2 * √13) *
                ((1 - √13) ^ t * (2 * ((√13 - 3) + (√13 - 5))) +
                 (1 + √13) ^ t * (2 * ((√13 + 3) + (√13 + 5)))) := by ring
        _ = 1 - (6 : ℝ)⁻¹ ^ t * (6 : ℝ)⁻¹ / (2 * √13) *
              ((1 - √13) ^ t * ((1 - √13) * (√13 - 3)) +
               (1 + √13) ^ t * ((1 + √13) * (√13 + 3))) := by rw [← hm, ← hp]
        _ = _ := by ring
    · rw [pow_succ', absorbingMatrix_three_mul_row1, ih0, ih2,
        pow_succ (6 : ℝ)⁻¹, pow_succ (1 - √13), pow_succ (1 + √13)]
      calc
        1 / 2 * (1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
            ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3))) +
          1 / 2 * (1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
            ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3)))
            = 1 - (6 : ℝ)⁻¹ ^ t * (6 : ℝ)⁻¹ / (2 * √13) *
                ((1 - √13) ^ t * (6 * (√13 - 3)) +
                 (1 + √13) ^ t * (6 * (√13 + 3))) := by ring
        _ = 1 - (6 : ℝ)⁻¹ ^ t * (6 : ℝ)⁻¹ / (2 * √13) *
              ((1 - √13) ^ t * ((1 - √13) * (√13 - 5)) +
               (1 + √13) ^ t * ((1 + √13) * (√13 + 5))) := by rw [← hm1, ← hp1]
        _ = _ := by ring

/-- Exact closed form for `d_{14}^t`, the hitting-time CDF from node `1` (`0`) to node `4` (`3`)
on `diamondGraph` (`cov-time-final.tex:325-328`). -/
theorem hittingCdfMatrix_diamondGraph_three_zero (t : ℕ) :
    hittingCdfMatrix (walkMatrix diamondGraph) {3} 0 t =
      1 - (6 : ℝ)⁻¹ ^ t / (2 * √13) *
        ((1 - √13) ^ t * (√13 - 3) + (1 + √13) ^ t * (√13 + 3)) := by
  rw [hittingCdfMatrix_singleton]
  exact (absorbingMatrix_three_pow_entries t).2.1

private lemma three_lt_sqrt13 : (3 : ℝ) < √13 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt13_lt_four : √13 < 4 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma abs_one_sub_sqrt13_div_six_lt_one : |(1 - √13) / 6| < 1 := by
  have h1 := three_lt_sqrt13
  have h2 := sqrt13_lt_four
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_one_add_sqrt13_div_six_lt_one : |(1 + √13) / 6| < 1 := by
  have h1 := three_lt_sqrt13
  have h2 := sqrt13_lt_four
  rw [abs_lt]
  constructor <;> linarith

/-- Almost-sure hitting limit `lim_{t → ∞} d_{14}^t = 1` (`cov-time-final.tex:329`). -/
theorem tendsto_hittingCdfMatrix_diamondGraph_three_zero :
    Tendsto (fun t ↦ hittingCdfMatrix (walkMatrix diamondGraph) {3} 0 t) atTop (𝓝 1) := by
  have heq : ∀ t : ℕ, hittingCdfMatrix (walkMatrix diamondGraph) {3} 0 t =
      1 - (((1 - √13) / 6) ^ t * ((√13 - 3) / (2 * √13)) +
           ((1 + √13) / 6) ^ t * ((√13 + 3) / (2 * √13))) := by
    intro t
    rw [hittingCdfMatrix_diamondGraph_three_zero]
    have hp1 : ((1 - √13) / 6) ^ t = (6 : ℝ)⁻¹ ^ t * (1 - √13) ^ t := by
      rw [div_eq_mul_inv, mul_pow, mul_comm]
    have hp2 : ((1 + √13) / 6) ^ t = (6 : ℝ)⁻¹ ^ t * (1 + √13) ^ t := by
      rw [div_eq_mul_inv, mul_pow, mul_comm]
    rw [hp1, hp2]
    ring
  simp_rw [heq]
  have hm : Tendsto (fun t : ℕ ↦ ((1 - √13) / 6) ^ t * ((√13 - 3) / (2 * √13)))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      abs_one_sub_sqrt13_div_six_lt_one).mul_const _
  have hp : Tendsto (fun t : ℕ ↦ ((1 + √13) / 6) ^ t * ((√13 + 3) / (2 * √13)))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      abs_one_add_sqrt13_div_six_lt_one).mul_const _
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hm.add hp)
  simpa using hsub

end HittingThreeClosedForm

section CommuteBlockClosedForm

private noncomputable def pSeq (t : ℕ) : ℝ :=
  ((2 + √3) / 4) * (√3 / 3) ^ t + ((2 - √3) / 4) * (-√3 / 3) ^ t

private noncomputable def qSeq (t : ℕ) : ℝ :=
  ((3 + 2 * √3) / 6) * (√3 / 3) ^ t + ((3 - 2 * √3) / 6) * (-√3 / 3) ^ t

private lemma pSeq_zero : pSeq 0 = 1 := by
  simp [pSeq]
  ring

private lemma qSeq_zero : qSeq 0 = 1 := by
  simp [qSeq]
  ring

private lemma pSeq_succ (t : ℕ) : pSeq (t + 1) = (1 / 2) * qSeq t := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : ((2 + √3) / 4) * (√3 / 3) = (1 / 2) * ((3 + 2 * √3) / 6) := by nlinarith [hsq]
  have hb : ((2 - √3) / 4) * (-√3 / 3) = (1 / 2) * ((3 - 2 * √3) / 6) := by nlinarith [hsq]
  simp only [pSeq, qSeq, pow_succ]
  calc
    (2 + √3) / 4 * ((√3 / 3) ^ t * (√3 / 3)) +
        (2 - √3) / 4 * ((-√3 / 3) ^ t * (-√3 / 3))
      = ((2 + √3) / 4 * (√3 / 3)) * (√3 / 3) ^ t +
        ((2 - √3) / 4 * (-√3 / 3)) * (-√3 / 3) ^ t := by ring
    _ = (1 / 2 * ((3 + 2 * √3) / 6)) * (√3 / 3) ^ t +
        (1 / 2 * ((3 - 2 * √3) / 6)) * (-√3 / 3) ^ t := by rw [ha, hb]
    _ = _ := by ring

private lemma qSeq_succ (t : ℕ) : qSeq (t + 1) = (2 / 3) * pSeq t := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : ((3 + 2 * √3) / 6) * (√3 / 3) = (2 / 3) * ((2 + √3) / 4) := by nlinarith [hsq]
  have hb : ((3 - 2 * √3) / 6) * (-√3 / 3) = (2 / 3) * ((2 - √3) / 4) := by nlinarith [hsq]
  simp only [pSeq, qSeq, pow_succ]
  calc
    (3 + 2 * √3) / 6 * ((√3 / 3) ^ t * (√3 / 3)) +
        (3 - 2 * √3) / 6 * ((-√3 / 3) ^ t * (-√3 / 3))
      = ((3 + 2 * √3) / 6 * (√3 / 3)) * (√3 / 3) ^ t +
        ((3 - 2 * √3) / 6 * (-√3 / 3)) * (-√3 / 3) ^ t := by ring
    _ = (2 / 3 * ((2 + √3) / 4)) * (√3 / 3) ^ t +
        (2 / 3 * ((2 - √3) / 4)) * (-√3 / 3) ^ t := by rw [ha, hb]
    _ = _ := by ring

private lemma commuteBlock_mul_inr0 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inr 0) j = A (Sum.inr 0) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp

private lemma commuteBlock_mul_inr1 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inr 1) j =
      (1 / 2) * A (Sum.inr 0) j + (1 / 2) * A (Sum.inr 2) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp

private lemma commuteBlock_mul_inr3 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inr 3) j =
      (1 / 2) * A (Sum.inr 0) j + (1 / 2) * A (Sum.inr 2) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp

private lemma commuteBlock_mul_inr2 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inr 2) j =
      (1 / 3) * A (Sum.inr 0) j + (1 / 3) * A (Sum.inr 1) j + (1 / 3) * A (Sum.inr 3) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp [add_assoc]

private lemma commuteBlock_mul_inl0 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inl 0) j =
      (1 / 3) * A (Sum.inl 1) j + (1 / 3) * A (Sum.inl 2) j + (1 / 3) * A (Sum.inl 3) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp [add_assoc]

private lemma commuteBlock_mul_inl2 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inl 2) j =
      (1 / 3) * A (Sum.inl 0) j + (1 / 3) * A (Sum.inl 1) j + (1 / 3) * A (Sum.inl 3) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp [add_assoc]

private lemma commuteBlock_mul_inl1 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inl 1) j =
      (1 / 2) * A (Sum.inl 0) j + (1 / 2) * A (Sum.inl 2) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp

private lemma commuteBlock_mul_inl3 (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)
    (j : Fin 4 ⊕ Fin 4) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 * A) (Sum.inl 3) j = A (Sum.inr 3) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four,
    commuteBlockMatrix_diamondGraph_zero_three_eq]
  simp

private lemma commuteBlockMatrix_pow_inr_col (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inr 0) (Sum.inr 0) = 1 ∧
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inr 1) (Sum.inr 0) =
      1 - pSeq t ∧
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inr 3) (Sum.inr 0) =
      1 - pSeq t ∧
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inr 2) (Sum.inr 0) =
      1 - qSeq t := by
  induction t with
  | zero =>
    simp [pSeq_zero, qSeq_zero]
  | succ t ih =>
    rcases ih with ⟨ih0, ih1, ih3, ih2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pow_succ', commuteBlock_mul_inr0, ih0]
    · rw [pow_succ', commuteBlock_mul_inr1, ih0, ih2, pSeq_succ]
      ring
    · rw [pow_succ', commuteBlock_mul_inr3, ih0, ih2, pSeq_succ]
      ring
    · rw [pow_succ', commuteBlock_mul_inr2, ih0, ih1, ih3, qSeq_succ]
      ring

private lemma commuteBlockMatrix_pow_inl0_eq_inl2 (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0) =
      (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 2) (Sum.inr 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', commuteBlock_mul_inl0, commuteBlock_mul_inl2, ih]
    ring

private lemma commuteBlockMatrix_pow_inl1_succ (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ (t + 1)) (Sum.inl 1) (Sum.inr 0) =
      (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0) := by
  rw [pow_succ', commuteBlock_mul_inl1, ← commuteBlockMatrix_pow_inl0_eq_inl2 t]
  ring

private lemma commuteBlockMatrix_pow_inl3_succ (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ (t + 1)) (Sum.inl 3) (Sum.inr 0) =
      1 - pSeq t := by
  rw [pow_succ', commuteBlock_mul_inl3]
  exact (commuteBlockMatrix_pow_inr_col t).2.2.1

private lemma commuteBlockMatrix_pow_inl0_recurrence (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ (t + 2)) (Sum.inl 0) (Sum.inr 0) =
      (1 / 3) *
          (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ (t + 1)) (Sum.inl 0) (Sum.inr 0) +
        (1 / 3) *
          (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0) +
        (1 / 3) * (1 - pSeq t) := by
  rw [show t + 2 = t + 1 + 1 from rfl, pow_succ', commuteBlock_mul_inl0,
    commuteBlockMatrix_pow_inl1_succ, ← commuteBlockMatrix_pow_inl0_eq_inl2 (t + 1),
    commuteBlockMatrix_pow_inl3_succ]
  ring

private noncomputable def c15Formula (t : ℕ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ (t + 2) * (3 : ℝ)⁻¹ ^ t / 13) *
    (13 * (2 : ℝ) ^ t * (√3) ^ t * (3 + 2 * √3 + 4 * (√3) ^ t) -
      (1 + √13) ^ t * (65 + 19 * √13) +
      (1 - √13) ^ t * (-65 + 19 * √13) +
      (-2 : ℝ) ^ t * (√3) ^ t * (39 - 26 * √3))

private lemma c15Formula_eq_linear (t : ℕ) :
    c15Formula t =
      1 + ((3 + 2 * √3) / 4) * (√3 / 3) ^ t + ((3 - 2 * √3) / 4) * (-√3 / 3) ^ t -
        ((65 + 19 * √13) / 52) * ((1 + √13) / 6) ^ t +
        ((-65 + 19 * √13) / 52) * ((1 - √13) / 6) ^ t := by
  have h2 : (2 : ℝ)⁻¹ ^ t * (2 : ℝ) ^ t = 1 := by rw [← mul_pow]; norm_num
  have h3 : (3 : ℝ)⁻¹ ^ t * ((√3) ^ t * (√3) ^ t) = 1 := by
    calc
      (3 : ℝ)⁻¹ ^ t * ((√3) ^ t * (√3) ^ t)
        = ((3 : ℝ)⁻¹ * (√3 * √3)) ^ t := by simp only [mul_pow]
      _ = 1 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs3 : (3 : ℝ)⁻¹ ^ t * (√3) ^ t = (√3 / 3) ^ t := by
    rw [← mul_pow, div_eq_inv_mul]
  have hms3 : (2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * ((-2 : ℝ) ^ t * (√3) ^ t) = (-√3 / 3) ^ t := by
    calc
      (2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * ((-2 : ℝ) ^ t * (√3) ^ t)
        = ((2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ * (-2 * √3)) ^ t := by simp only [mul_pow]
      _ = (-√3 / 3) ^ t := by congr 1; ring
  have hp13 : (2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * (1 + √13) ^ t = ((1 + √13) / 6) ^ t := by
    calc
      (2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * (1 + √13) ^ t
        = ((2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ * (1 + √13)) ^ t := by simp only [mul_pow]
      _ = ((1 + √13) / 6) ^ t := by congr 1; ring
  have hm13 : (2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * (1 - √13) ^ t = ((1 - √13) / 6) ^ t := by
    calc
      (2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * (1 - √13) ^ t
        = ((2 : ℝ)⁻¹ * (3 : ℝ)⁻¹ * (1 - √13)) ^ t := by simp only [mul_pow]
      _ = ((1 - √13) / 6) ^ t := by congr 1; ring
  have h2p : (2 : ℝ)⁻¹ ^ (t + 2) = (2 : ℝ)⁻¹ ^ t * (1 / 4) := by
    rw [pow_add]
    norm_num
  simp only [c15Formula, h2p]
  calc
    ((2 : ℝ)⁻¹ ^ t * (1 / 4) * (3 : ℝ)⁻¹ ^ t / 13) *
        (13 * (2 : ℝ) ^ t * (√3) ^ t * (3 + 2 * √3 + 4 * (√3) ^ t) -
          (1 + √13) ^ t * (65 + 19 * √13) +
          (1 - √13) ^ t * (-65 + 19 * √13) +
          (-2 : ℝ) ^ t * (√3) ^ t * (39 - 26 * √3))
      = ((2 : ℝ)⁻¹ ^ t * (2 : ℝ) ^ t) * ((3 : ℝ)⁻¹ ^ t * ((√3) ^ t * (√3) ^ t)) +
        ((3 + 2 * √3) / 4) * ((2 : ℝ)⁻¹ ^ t * (2 : ℝ) ^ t) * ((3 : ℝ)⁻¹ ^ t * (√3) ^ t) +
        ((3 - 2 * √3) / 4) * ((2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * ((-2 : ℝ) ^ t * (√3) ^ t)) -
        ((65 + 19 * √13) / 52) * ((2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * (1 + √13) ^ t) +
        ((-65 + 19 * √13) / 52) * ((2 : ℝ)⁻¹ ^ t * (3 : ℝ)⁻¹ ^ t * (1 - √13) ^ t) := by ring
    _ = _ := by rw [h2, h3, hs3, hms3, hp13, hm13]; ring

private lemma c15Formula_zero : c15Formula 0 = 0 := by
  rw [c15Formula_eq_linear]
  simp
  ring

private lemma c15Formula_one : c15Formula 1 = 0 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  rw [c15Formula_eq_linear]
  simp only [pow_one]
  nlinarith [h3, h13]

private lemma c15Formula_recurrence (t : ℕ) :
    c15Formula (t + 2) =
      (1 / 3) * c15Formula (t + 1) + (1 / 3) * c15Formula t + (1 / 3) * (1 - pSeq t) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3c : √3 ^ 3 = 3 * √3 := by rw [pow_succ, h3]
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hc : ((1 + √13) / 6) ^ 2 - (1 / 3) * ((1 + √13) / 6) - 1 / 3 = 0 := by
    ring_nf; rw [h13]; ring
  have hd : ((1 - √13) / 6) ^ 2 - (1 / 3) * ((1 - √13) / 6) - 1 / 3 = 0 := by
    ring_nf; rw [h13]; ring
  have he1 : ((3 + 2 * √3) / 4) * ((√3 / 3) ^ 2 - (1 / 3) * (√3 / 3) - 1 / 3) =
      -(1 / 3) * ((2 + √3) / 4) := by
    ring_nf; simp only [h3, h3c]; ring
  have he2 : ((3 - 2 * √3) / 4) * ((-√3 / 3) ^ 2 - (1 / 3) * (-√3 / 3) - 1 / 3) =
      -(1 / 3) * ((2 - √3) / 4) := by
    ring_nf; simp only [h3, h3c]; ring
  apply sub_eq_zero.mp
  simp only [c15Formula_eq_linear, pSeq, pow_add]
  calc
    1 + (3 + 2 * √3) / 4 * ((√3 / 3) ^ t * (√3 / 3) ^ 2) +
        (3 - 2 * √3) / 4 * ((-√3 / 3) ^ t * (-√3 / 3) ^ 2) -
        (65 + 19 * √13) / 52 * (((1 + √13) / 6) ^ t * ((1 + √13) / 6) ^ 2) +
        (-65 + 19 * √13) / 52 * (((1 - √13) / 6) ^ t * ((1 - √13) / 6) ^ 2) -
      (1 / 3 * (1 + (3 + 2 * √3) / 4 * ((√3 / 3) ^ t * (√3 / 3) ^ 1) +
        (3 - 2 * √3) / 4 * ((-√3 / 3) ^ t * (-√3 / 3) ^ 1) -
        (65 + 19 * √13) / 52 * (((1 + √13) / 6) ^ t * ((1 + √13) / 6) ^ 1) +
        (-65 + 19 * √13) / 52 * (((1 - √13) / 6) ^ t * ((1 - √13) / 6) ^ 1)) +
       1 / 3 * (1 + (3 + 2 * √3) / 4 * (√3 / 3) ^ t +
        (3 - 2 * √3) / 4 * (-√3 / 3) ^ t -
        (65 + 19 * √13) / 52 * ((1 + √13) / 6) ^ t +
        (-65 + 19 * √13) / 52 * ((1 - √13) / 6) ^ t) +
       1 / 3 * (1 - ((2 + √3) / 4 * (√3 / 3) ^ t + (2 - √3) / 4 * (-√3 / 3) ^ t)))
      = (√3 / 3) ^ t *
          (((3 + 2 * √3) / 4) * ((√3 / 3) ^ 2 - (1 / 3) * (√3 / 3) - 1 / 3) +
            (1 / 3) * ((2 + √3) / 4)) +
        (-√3 / 3) ^ t *
          (((3 - 2 * √3) / 4) * ((-√3 / 3) ^ 2 - (1 / 3) * (-√3 / 3) - 1 / 3) +
            (1 / 3) * ((2 - √3) / 4)) -
        (65 + 19 * √13) / 52 * ((1 + √13) / 6) ^ t *
          (((1 + √13) / 6) ^ 2 - (1 / 3) * ((1 + √13) / 6) - 1 / 3) +
        (-65 + 19 * √13) / 52 * ((1 - √13) / 6) ^ t *
          (((1 - √13) / 6) ^ 2 - (1 / 3) * ((1 - √13) / 6) - 1 / 3) := by ring
    _ = 0 := by rw [he1, he2, hc, hd]; ring

private lemma commuteBlockMatrix_pow_inl_inr_pair (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0) =
        c15Formula t ∧
      (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ (t + 1)) (Sum.inl 0) (Sum.inr 0) =
        c15Formula (t + 1) := by
  induction t with
  | zero =>
    constructor
    · simp [c15Formula_zero]
    · rw [pow_one, commuteBlockMatrix_diamondGraph_zero_three_eq]
      simp [c15Formula_one]
  | succ t ih =>
    refine ⟨ih.2, ?_⟩
    rw [show t + 1 + 1 = t + 2 from rfl, commuteBlockMatrix_pow_inl0_recurrence,
      c15Formula_recurrence, ih.1, ih.2]

/-- Exact closed form for `c_{15}^t = (C^t)_{(inl 0, inr 0)}` on `diamondGraph`
(`cov-time-final.tex:350-354`). -/
theorem commuteBlockMatrix_diamondGraph_pow_inl_inr (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0) =
      ((2 : ℝ)⁻¹ ^ (t + 2) * (3 : ℝ)⁻¹ ^ t / 13) *
        (13 * (2 : ℝ) ^ t * (√3) ^ t * (3 + 2 * √3 + 4 * (√3) ^ t) -
          (1 + √13) ^ t * (65 + 19 * √13) +
          (1 - √13) ^ t * (-65 + 19 * √13) +
          (-2 : ℝ) ^ t * (√3) ^ t * (39 - 26 * √3)) :=
  (commuteBlockMatrix_pow_inl_inr_pair t).1

private lemma sqrt_three_pow_eq_rpow (t : ℕ) : (√3) ^ t = (3 : ℝ) ^ ((t : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- Equivalent `Real.rpow` form of `c_{15}^t` using `3 ^ ((t : ℝ) / 2)` for `3^{t/2}`
(`cov-time-final.tex:350-354`). -/
theorem commuteBlockMatrix_diamondGraph_pow_inl_inr_rpow (t : ℕ) :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0) =
      ((2 : ℝ)⁻¹ ^ (t + 2) * (3 : ℝ)⁻¹ ^ t / 13) *
        (13 * (2 : ℝ) ^ t * (3 : ℝ) ^ ((t : ℝ) / 2) *
            (3 + 2 * √3 + 4 * (3 : ℝ) ^ ((t : ℝ) / 2)) -
          (1 + √13) ^ t * (65 + 19 * √13) +
          (1 - √13) ^ t * (-65 + 19 * √13) +
          (-2 : ℝ) ^ t * (3 : ℝ) ^ ((t : ℝ) / 2) * (39 - 26 * √3)) := by
  rw [commuteBlockMatrix_diamondGraph_pow_inl_inr, ← sqrt_three_pow_eq_rpow]

private lemma abs_sqrt3_div_three_lt_one : |√3 / 3| < 1 := by
  have hs_pos : 0 < √3 := by positivity
  have hs_lt : √3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

private lemma abs_neg_sqrt3_div_three_lt_one : |-√3 / 3| < 1 := by
  rw [neg_div, abs_neg]
  exact abs_sqrt3_div_three_lt_one

/-- Almost-sure commute limit `lim_{t → ∞} c_{15}^t = 1` (`cov-time-final.tex:356`). -/
theorem tendsto_commuteBlockMatrix_diamondGraph_pow_inl_inr :
    Tendsto
      (fun t ↦ (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0))
      atTop (𝓝 1) := by
  have heq : (fun t ↦
      (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ t) (Sum.inl 0) (Sum.inr 0)) =
      fun t ↦ c15Formula t := by
    ext t
    exact commuteBlockMatrix_diamondGraph_pow_inl_inr t
  rw [heq]
  simp_rw [c15Formula_eq_linear]
  have h1 : Tendsto (fun t : ℕ ↦ ((3 + 2 * √3) / 4) * (√3 / 3) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      abs_sqrt3_div_three_lt_one).const_mul _
  have h2 : Tendsto (fun t : ℕ ↦ ((3 - 2 * √3) / 4) * (-√3 / 3) ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      abs_neg_sqrt3_div_three_lt_one).const_mul _
  have h3 : Tendsto (fun t : ℕ ↦ ((65 + 19 * √13) / 52) * ((1 + √13) / 6) ^ t)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      abs_one_add_sqrt13_div_six_lt_one).const_mul _
  have h4 : Tendsto (fun t : ℕ ↦ ((-65 + 19 * √13) / 52) * ((1 - √13) / 6) ^ t)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      abs_one_sub_sqrt13_div_six_lt_one).const_mul _
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2).sub h3 |>.add h4
  simpa using hlim

end CommuteBlockClosedForm

section AbsorbingOneThreeClosedForm

private lemma absorbingMatrix_one_three_mul_row0 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} * A) 0 j =
      (1 / 3) * A 1 j + (1 / 3) * A 2 j + (1 / 3) * A 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_one_three_eq]
  simp [add_assoc]

private lemma absorbingMatrix_one_three_mul_row1 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} * A) 1 j = A 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_one_three_eq]
  simp

private lemma absorbingMatrix_one_three_mul_row2 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} * A) 2 j =
      (1 / 3) * A 0 j + (1 / 3) * A 1 j + (1 / 3) * A 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_one_three_eq]
  simp [add_assoc]

private lemma absorbingMatrix_one_three_mul_row3 (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} * A) 3 j = A 3 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, absorbingMatrix_diamondGraph_one_three_eq]
  simp

private lemma absorbingMatrix_one_three_pow_col_one (t : ℕ) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 1 1 = 1 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 3 1 = 0 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 0 1 = 1 / 2 - (3 : ℝ)⁻¹ ^ t / 2 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 2 1 = 1 / 2 - (3 : ℝ)⁻¹ ^ t / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨ih1, ih3, ih0, ih2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pow_succ', absorbingMatrix_one_three_mul_row1, ih1]
    · rw [pow_succ', absorbingMatrix_one_three_mul_row3, ih3]
    · rw [pow_succ', absorbingMatrix_one_three_mul_row0, ih1, ih2, ih3, pow_succ (3 : ℝ)⁻¹]
      ring
    · rw [pow_succ', absorbingMatrix_one_three_mul_row2, ih0, ih1, ih3, pow_succ (3 : ℝ)⁻¹]
      ring

private lemma absorbingMatrix_one_three_pow_col_three (t : ℕ) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 1 3 = 0 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 3 3 = 1 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 0 3 = 1 / 2 - (3 : ℝ)⁻¹ ^ t / 2 ∧
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 2 3 = 1 / 2 - (3 : ℝ)⁻¹ ^ t / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨ih1, ih3, ih0, ih2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pow_succ', absorbingMatrix_one_three_mul_row1, ih1]
    · rw [pow_succ', absorbingMatrix_one_three_mul_row3, ih3]
    · rw [pow_succ', absorbingMatrix_one_three_mul_row0, ih1, ih2, ih3, pow_succ (3 : ℝ)⁻¹]
      ring
    · rw [pow_succ', absorbingMatrix_one_three_mul_row2, ih0, ih1, ih3, pow_succ (3 : ℝ)⁻¹]
      ring

/-- Exact closed form for `\tilde{d}_{12}^t` in `D_{4;2}^t` (`cov-time-final.tex:375`). -/
theorem absorbingMatrix_diamondGraph_one_three_pow_zero_one (t : ℕ) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 0 1 = 1 / 2 - (3 : ℝ)⁻¹ ^ t / 2 :=
  (absorbingMatrix_one_three_pow_col_one t).2.2.1

/-- Exact closed form for `\tilde{d}_{14}^t` in `D_{4;2}^t` (`cov-time-final.tex:375`). -/
theorem absorbingMatrix_diamondGraph_one_three_pow_zero_three (t : ℕ) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 0 3 = 1 / 2 - (3 : ℝ)⁻¹ ^ t / 2 :=
  (absorbingMatrix_one_three_pow_col_three t).2.2.1

/-- Symmetry `\tilde{d}_{12}^t = \tilde{d}_{14}^t` in `D_{4;2}^t` (`cov-time-final.tex:375`). -/
theorem absorbingMatrix_diamondGraph_one_three_pow_zero_one_eq_three (t : ℕ) :
    (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 0 1 =
      (absorbingMatrix (walkMatrix diamondGraph) {1, 3} ^ t) 0 3 := by
  rw [absorbingMatrix_diamondGraph_one_three_pow_zero_one,
    absorbingMatrix_diamondGraph_one_three_pow_zero_three]

/-- Exact union hitting-time CDF `F_{2,4}(t) = \tilde{d}_{12}^t + \tilde{d}_{14}^t = 1 - 3^{-t}`
from node `1` (`0`) to `{2, 4}` (`{1, 3}`) (`cov-time-final.tex:375-377`). -/
theorem hittingCdfMatrix_diamondGraph_one_three_zero (t : ℕ) :
    hittingCdfMatrix (walkMatrix diamondGraph) {1, 3} 0 t = 1 - (3 : ℝ)⁻¹ ^ t := by
  rw [hittingCdfMatrix_def, Finset.sum_pair (by decide),
    absorbingMatrix_diamondGraph_one_three_pow_zero_one,
    absorbingMatrix_diamondGraph_one_three_pow_zero_three]
  ring

/-- Almost-sure hitting limit `lim_{t → ∞} F_{2,4}(t) = 1`. -/
theorem tendsto_hittingCdfMatrix_diamondGraph_one_three_zero :
    Tendsto (fun t ↦ hittingCdfMatrix (walkMatrix diamondGraph) {1, 3} 0 t) atTop (𝓝 1) := by
  simp_rw [hittingCdfMatrix_diamondGraph_one_three_zero]
  have h0 : Tendsto (fun t : ℕ ↦ (3 : ℝ)⁻¹ ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

end AbsorbingOneThreeClosedForm

section CommuteShiftCounterexample

/-- At `t = 2`, the `(inl 0, inr 0)` entry `c_{15}^2` of `C^2` vanishes. -/
theorem commuteBlockMatrix_diamondGraph_pow_two_inl_inr :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 2) (Sum.inl 0) (Sum.inr 0) = 0 := by
  have h1 : (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 1) (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [pow_one, commuteBlockMatrix_diamondGraph_zero_three_eq]
    simp
  rw [commuteBlockMatrix_pow_inl0_recurrence 0, h1]
  simp [pSeq_zero]

/-- At `t = 3`, the `(inl 0, inr 0)` entry `c_{15}^3` of `C^3` equals `1 / 6`, matching the
probability of the 2-step commute path `0 → 3 → 0`. -/
theorem commuteBlockMatrix_diamondGraph_pow_three_inl_inr :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 3) (Sum.inl 0) (Sum.inr 0) = 1 / 6 := by
  have h1 : (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 1) (Sum.inl 0) (Sum.inr 0) = 0 := by
    rw [pow_one, commuteBlockMatrix_diamondGraph_zero_three_eq]
    simp
  have hp1 : pSeq 1 = 1 / 2 := by
    rw [pSeq_succ, qSeq_zero]
    ring
  rw [commuteBlockMatrix_pow_inl0_recurrence 1, commuteBlockMatrix_diamondGraph_pow_two_inl_inr,
    h1, hp1]
  ring

private lemma randomWalkKernel_diamondGraph_apply_singleton (x y : Fin 4) :
    diamondGraph.randomWalkKernel x {y} = ENNReal.ofReal (walkMatrix diamondGraph x y) := by
  rw [← rowStochastic_walkMatrix_toKernel_eq diamondGraph,
    Matrix.rowStochastic.toKernel_apply_singleton, ← ENNReal.ofReal_coe_nnreal,
    IsStochasticMatrix.coe_toRowStochastic_apply]

private lemma walkLaw_diamondGraph_zero_three_zero :
    walkLaw diamondGraph 0 {ω : ℕ → Fin 4 | ω 0 = 0 ∧ ω 1 = 3 ∧ ω 2 = 0} =
      ENNReal.ofReal (1 / 6) := by
  let w : Fin 3 → Fin 4 := ![0, 3, 0]
  have hm : Measurable (fun (x : ℕ → Fin 4) (i : Fin 3) ↦ x i.1) := by fun_prop
  have hpre : (fun (x : ℕ → Fin 4) (i : Fin 3) ↦ x i.1) ⁻¹' {w} =
      {ω : ℕ → Fin 4 | ω 0 = 0 ∧ ω 1 = 3 ∧ ω 2 = 0} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_ofPred_eq, funext_iff,
      Fin.forall_fin_succ, Fin.isValue]
    simp [w]
  rw [walkLaw_def, ← hpre, ← Measure.map_apply hm (measurableSet_singleton w),
    markovChainLaw_map_prefix_apply_singleton (Measure.dirac (0 : Fin 4))
      diamondGraph.randomWalkKernel 2 w]
  have hdirac : (Measure.dirac (0 : Fin 4)) {w 0} = 1 :=
    Measure.dirac_apply_of_mem rfl
  rw [hdirac, one_mul, Fin.prod_univ_two]
  simp only [w, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rw [randomWalkKernel_diamondGraph_apply_singleton,
    randomWalkKernel_diamondGraph_apply_singleton, walkMatrix_diamondGraph_eq]
  norm_num [← ENNReal.ofReal_mul]

/-- The exact probability under `walkLaw diamondGraph 0` that the commute time `κ_{03}` is at
most `2` is `1 / 6` (from the unique 2-step round-trip `0 → 3 → 0`). -/
theorem walkLaw_diamondGraph_commuteTime_le_two :
    (walkLaw diamondGraph 0 {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ (2 : WithTop ℕ)}).toReal =
      1 / 6 := by
  rw [show (2 : WithTop ℕ) = ((2 : ℕ) : WithTop ℕ) from rfl]
  have hae : {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ ((2 : ℕ) : WithTop ℕ)} =ᵐ[walkLaw diamondGraph 0]
      {ω : ℕ → Fin 4 | ω 0 = 0 ∧ ω 1 = 3 ∧ ω 2 = 0} := by
    filter_upwards [walkLaw_ae_zero diamondGraph 0] with ω h0
    constructor
    · intro hle
      obtain ⟨t₁, ht₁, hhit, hafter⟩ := commuteTime_le_coe_iff.mp hle
      obtain ⟨ht1_eq, _⟩ := hittingTime_eq_coe_iff.mp hhit
      obtain ⟨k, ⟨hk1, hk2⟩, hk0⟩ := hittingAfter_coord_le_iff.mp hafter
      have ht1_val : t₁ = 1 := by
        rcases Nat.lt_trichotomy t₁ 1 with ht_lt | rfl | ht_gt
        · have : t₁ = 0 := by omega
          subst this
          simp_all
        · rfl
        · have : t₁ = 2 := by omega
          subst this
          have hk2eq : k = 2 := by omega
          subst hk2eq
          simp_all
      subst ht1_val
      have hk_val : k = 2 := by
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · simp_all
        · omega
      subst hk_val
      exact ⟨h0, ht1_eq, hk0⟩
    · rintro ⟨h0', h1, h2⟩
      have hhit : hittingTime {(3 : Fin 4)} ω = ((1 : ℕ) : WithTop ℕ) := by
        refine hittingTime_eq_coe_iff.mpr ⟨h1, fun r hr ↦ ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0
        simp [h0']
      exact commuteTime_le_coe_iff.mpr ⟨1, by omega, hhit,
        hittingAfter_coord_le_iff.mpr ⟨2, ⟨by omega, by omega⟩, h2⟩⟩
  rw [measure_congr hae, walkLaw_diamondGraph_zero_three_zero, ENNReal.toReal_ofReal (by norm_num)]

/-- Explicit 4-node `t = 2` counterexample to the paper's claim (`cov-time-final.tex:228, 348`)
that `c_{15}^t` is the CDF of `κ_{14} - 1`: at `t = 2`, `c_{15}^2 = 0`, whereas
`P_0(κ_{03} - 1 ≤ 2) = P_0(κ_{03} ≤ 3) ≥ 1 / 6 > 0`. -/
theorem diamondGraph_commuteBlockMatrix_t2_counterexample :
    (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 2) (Sum.inl 0) (Sum.inr 0) = 0 ∧
      1 / 6 ≤
        (walkLaw diamondGraph 0
          {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ ((2 + 1 : ℕ) : WithTop ℕ)}).toReal ∧
      (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 2) (Sum.inl 0) (Sum.inr 0) ≠
        (walkLaw diamondGraph 0
          {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ ((2 + 1 : ℕ) : WithTop ℕ)}).toReal := by
  have hc0 :
      (commuteBlockMatrix (walkMatrix diamondGraph) 0 3 ^ 2) (Sum.inl 0) (Sum.inr 0) = 0 :=
    commuteBlockMatrix_diamondGraph_pow_two_inl_inr
  have hsub :
      {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ (2 : WithTop ℕ)} ⊆
        {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ ((2 + 1 : ℕ) : WithTop ℕ)} := by
    intro ω hω
    have hω' : commuteTime 0 3 ω ≤ ((2 : ℕ) : WithTop ℕ) := hω
    exact le_trans hω' (WithTop.coe_le_coe.mpr (by omega))
  have hle :
      (1 : ℝ) / 6 ≤
        (walkLaw diamondGraph 0
          {ω : ℕ → Fin 4 | commuteTime 0 3 ω ≤ ((2 + 1 : ℕ) : WithTop ℕ)}).toReal := by
    rw [← walkLaw_diamondGraph_commuteTime_le_two]
    exact ENNReal.toReal_mono (walkLaw_measure_ne_top _ _ _) (measure_mono hsub)
  refine ⟨hc0, hle, ?_⟩
  intro hEq
  rw [hc0] at hEq
  rw [← hEq] at hle
  norm_num at hle

end CommuteShiftCounterexample

end Papers.arxiv_0910_3545
