module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Hirsch, Dmitry Itsykson, "On
   optimal heuristic randomized semidecision procedures, with application to proof complexity",
   arXiv:0908.2707, https://arxiv.org/abs/0908.2707. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0908_2707.Defs
import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
import CslibFrontier.Foundations.Data.Nat.LogStar
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_0908_2707.Amplification
import Papers.arxiv_0908_2707.Certification
import Papers.arxiv_0908_2707.MachineTools
import Papers.arxiv_0908_2707.OptimalAutomatizerAux
import Papers.arxiv_0908_2707.OptimalAutomatizerMachine

/-!
# Existence of an Optimal Automatizer (Theorem 3.4)

This module proves **Theorem 3.4** (`hirsch.tex:546-841`, `th:opt`) of `arXiv:0908.2707`:
for every distributional proving problem `(D, L)` with recursively enumerable language `L` and
polynomial-time samplable distribution ensemble `D`, there exists an optimal automatizer `U`.
-/

public section

namespace Papers.arxiv_0908_2707

open Cslib Cslib.Probability Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal

private theorem tsum_eq_sum_add_tail (f : ℕ → ℝ≥0∞) (N : ℕ) :
    (∑' u, f u) = (∑ u ∈ Finset.range N, f u) + ∑' u, f (u + N) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun m => le_iSup_of_le m ?_
    calc ∑ i ∈ Finset.range m, f i
        ≤ ∑ i ∈ Finset.range (N + m), f i :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left m N))
      _ = (∑ i ∈ Finset.range N, f i) + ∑ i ∈ Finset.range m, f (i + N) := by
          rw [Finset.sum_range_add]
          congr 1; exact Finset.sum_congr rfl fun i _ => by rw [add_comm]
  · refine iSup_le fun m => le_iSup_of_le (N + m) ?_
    rw [Finset.sum_range_add]
    exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [add_comm]))

private theorem opt_soundness {kL : ℕ} {StateL : Type} (tmL : MultiTapeTM kL Bool StateL)
    (P : DistProvingProblem) (htmL : ∀ x : List Bool, x ∈ P.lang ↔ tmL.Halts x)
    (S_D : ℕ → ProbComp (List Bool)) (hSD_eval : ∀ n, ProbComp.eval (S_D n) = P.ens.dist n)
    (U : RandTM)
    (hupperU : ∀ x : List Bool, ∀ d : ℕ, (∀ t, ¬ (tmL.runFrom (tmL.initCfg x) t).Halted) →
      acceptProb U x d ≤ ∑ j : Fin (optS x.length),
        ∑' u : ℕ, condFirstHit j.val (autInput (x, optD' x.length d)) [] u *
          cSched S_D x.length d j.val (u + 1)) :
    ∀ n d, 0 < d →
      ((P.ens.dist n).toOuterMeasure {x | (1 / 4 : ℝ) < (acceptProb U x d).toReal}).toReal <
        1 / (1 * (d : ℝ)) := by
      classical
      intro n d hd
      let s := optS n
      let d' := optD' n d
      let f := optF n d
      let k := optK n d
      let l := optL n d
      have hs_pos : 0 < s := optS_pos n
      have hd'_pos : 0 < d' := optD'_pos n hd
      have hf_pos : 0 < f := optF_pos n hd
      have hk_pos : 0 < k := optK_pos n hd
      have hl_pos : 0 < l := optL_pos n hd
      let uVal (j : ℕ) (x : List Bool) : ℝ≥0∞ :=
        ∑' u : ℕ, condFirstHit j (autInput (x, d')) [] u * cSched S_D n d j (u + 1)
      have huVal_le_one (j : ℕ) (x : List Bool) : uVal j x ≤ 1 := by
        calc uVal j x ≤ ∑' u : ℕ, condFirstHit j (autInput (x, d')) [] u * 1 :=
              tsum_le_tsum fun u => mul_le_mul_of_nonneg_left (cSched_le_one S_D _ _ _ _) zero_le
          _ = ∑' u : ℕ, condFirstHit j (autInput (x, d')) [] u := by simp only [mul_one]
          _ ≤ 1 := tsum_condFirstHit_le_one j _
      have haccU_le_sum (x : List Bool) (hx_sup : x ∈ (P.ens.dist n).support) :
          acceptProb U x d ≤ ∑ j : Fin s, uVal j.val x := by
        have hx_len : x.length = n := P.ens.length_eq n x hx_sup
        have hx_notL : x ∉ P.lang := P.support_not_mem n x hx_sup
        have hnohalt : ∀ t, ¬ (tmL.runFrom (tmL.initCfg x) t).Halted := fun t hh =>
          hx_notL ((htmL x).mpr ⟨t, hh⟩)
        have h := hupperU x d hnohalt
        rw [hx_len] at h
        exact h
      -- Each slice `E j = {x | 1 / (4 * s) ≤ (uVal j x).toReal}` has `D_n`-measure `< 1 / (d * s)`.
      let E (j : Fin s) : Set (List Bool) := {x | 1 / (4 * (s : ℝ)) ≤ (uVal j.val x).toReal}
      have hE_lt (j : Fin s) :
          ((P.ens.dist n).toOuterMeasure (E j)).toReal < 1 / ((d : ℝ) * (s : ℝ)) := by
        by_contra hge
        push Not at hge
        let err_acc : ℝ :=
          Real.exp (-(k : ℝ) / (8 * (d' : ℝ))) +
            (k : ℝ) * Real.exp (-(l : ℝ) / (20000 * (f : ℝ)))
        have hE_lower : 1 / (4 * (d : ℝ) * (s : ℝ) ^ 2) ≤
            (∑' x : List Bool, (P.ens.dist n) x * uVal j.val x).toReal := by
          have hne_tot : (∑' x : List Bool, (P.ens.dist n) x * uVal j.val x) ≠ ⊤ := by
            refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
            calc ∑' x, (P.ens.dist n) x * uVal j.val x
                ≤ ∑' x, (P.ens.dist n) x * 1 :=
                  tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (huVal_le_one _ _) zero_le
              _ = 1 := by simp [PMF.tsum_coe]
          have h1 : ENNReal.ofReal (1 / (4 * (s : ℝ))) * (P.ens.dist n).toOuterMeasure (E j) ≤
              ∑' x : List Bool, (P.ens.dist n) x * uVal j.val x := by
            rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
            refine tsum_le_tsum fun x => ?_
            by_cases hx : x ∈ E j
            · rw [Set.indicator_of_mem hx, mul_comm]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              rw [← ENNReal.ofReal_toReal
                (ne_top_of_le_ne_top ENNReal.one_ne_top (huVal_le_one j.val x))]
              exact ENNReal.ofReal_le_ofReal hx
            · rw [Set.indicator_of_notMem hx, mul_zero]; exact zero_le
          have h2 := ENNReal.toReal_mono hne_tot h1
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
          have h3 : 1 / (4 * (d : ℝ) * (s : ℝ) ^ 2) =
              1 / (4 * (s : ℝ)) * (1 / ((d : ℝ) * (s : ℝ))) := by field_simp
          have h4 : 1 / (4 * (s : ℝ)) * (1 / ((d : ℝ) * (s : ℝ))) ≤
              1 / (4 * (s : ℝ)) * ((P.ens.dist n).toOuterMeasure (E j)).toReal :=
            mul_le_mul_of_nonneg_left hge (by positivity)
          linarith
        have htrunc_le (T : ℕ) (hcT : err_acc ≤ (cSched S_D n d j.val T).toReal) :
            (∑' x : List Bool, (P.ens.dist n) x *
              ∑ u ∈ Finset.range T, condFirstHit j.val (autInput (x, d')) [] u).toReal ≤
            1 / ((99 / 100 : ℝ) * (f : ℝ)) + 1 / (d' : ℝ) := by
          let bad : Set (List Bool) :=
            {x | 1 / ((99 / 100 : ℝ) * (f : ℝ)) <
              (ProbComp.eval (trialDesc j.val d' T x) true).toReal}
          have hbad_lt : ((P.ens.dist n).toOuterMeasure bad).toReal < 1 / (d' : ℝ) := by
            by_contra hbad_ge
            push Not at hbad_ge
            have hlt := certifyProg_accept_lt (S_D n) (trialDesc j.val d' T)
              hd'_pos hk_pos hl_pos hf_pos (by rwa [hSD_eval])
            exact not_lt_of_ge hcT hlt
          have hbound_e :
              ∑' x : List Bool, (P.ens.dist n) x *
                ∑ u ∈ Finset.range T, condFirstHit j.val (autInput (x, d')) [] u ≤
              ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ))) +
                (P.ens.dist n).toOuterMeasure bad := by
            have hsplit_e (x : List Bool) :
                (P.ens.dist n) x *
                  ∑ u ∈ Finset.range T, condFirstHit j.val (autInput (x, d')) [] u ≤
                (P.ens.dist n) x * ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ))) +
                bad.indicator (P.ens.dist n) x := by
              rw [sum_condFirstHit_nil_eq_trialDesc]
              by_cases hx : x ∈ bad
              · rw [Set.indicator_of_mem hx]
                exact (mul_le_of_le_one_right' (PMF.coe_le_one _ _)).trans le_add_self
              · rw [Set.indicator_of_notMem hx, add_zero]
                have hle_r : (ProbComp.eval (trialDesc j.val d' T x) true).toReal ≤
                    1 / ((99 / 100 : ℝ) * (f : ℝ)) := not_lt.mp hx
                refine mul_le_mul_of_nonneg_left ?_ zero_le
                rw [← ENNReal.ofReal_toReal
                  (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))]
                exact ENNReal.ofReal_le_ofReal hle_r
            calc ∑' x, (P.ens.dist n) x *
                  ∑ u ∈ Finset.range T, condFirstHit j.val (autInput (x, d')) [] u
                ≤ ∑' x, ((P.ens.dist n) x * ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ))) +
                    bad.indicator (P.ens.dist n) x) := tsum_le_tsum hsplit_e
              _ = (∑' x, (P.ens.dist n) x) * ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ))) +
                    (P.ens.dist n).toOuterMeasure bad := by
                  rw [tsum_add, ENNReal.tsum_mul_right, PMF.toOuterMeasure_apply]
              _ = ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ))) +
                    (P.ens.dist n).toOuterMeasure bad := by rw [PMF.tsum_coe, one_mul]
          have hreal := ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, PMF.toOuterMeasure_ne_top _ _⟩)
            hbound_e
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (PMF.toOuterMeasure_ne_top _ _),
            ENNReal.toReal_ofReal (by positivity)] at hreal
          linarith
        have hopt_lt := opt_err_acc_lt n hd
        by_cases hex : ∃ T : ℕ, (cSched S_D n d j.val T).toReal < err_acc
        · let Tstar := Nat.find hex
          have hTstar_lt : (cSched S_D n d j.val Tstar).toReal < err_acc := Nat.find_spec hex
          have hupper_tot :
              (∑' x : List Bool, (P.ens.dist n) x * uVal j.val x).toReal ≤
                1 / ((99 / 100 : ℝ) * (f : ℝ)) + 1 / (d' : ℝ) + err_acc := by
            have hpoint (x : List Bool) :
                uVal j.val x ≤
                  (∑ u ∈ Finset.range (Tstar - 1), condFirstHit j.val (autInput (x, d')) [] u) +
                    ENNReal.ofReal err_acc := by
              have hsplit_u : uVal j.val x =
                  (∑ u ∈ Finset.range (Tstar - 1),
                    condFirstHit j.val (autInput (x, d')) [] u * cSched S_D n d j.val (u + 1)) +
                  ∑' u : ℕ, condFirstHit j.val (autInput (x, d')) [] (u + (Tstar - 1)) *
                    cSched S_D n d j.val (u + (Tstar - 1) + 1) := by
                simpa only [uVal] using tsum_eq_sum_add_tail
                  (fun u => condFirstHit j.val (autInput (x, d')) [] u *
                    cSched S_D n d j.val (u + 1)) (Tstar - 1)
              rw [hsplit_u]
              refine add_le_add ?_ ?_
              · refine Finset.sum_le_sum fun u _ =>
                  mul_le_of_le_one_right' (cSched_le_one S_D _ _ _ _)
              · have hc_tail (u : ℕ) :
                    cSched S_D n d j.val (u + (Tstar - 1) + 1) ≤ ENNReal.ofReal err_acc := by
                  have hgeT : Tstar ≤ u + (Tstar - 1) + 1 := by omega
                  have hanti := cSched_anti S_D n d j.val hgeT
                  refine hanti.trans ?_
                  rw [← ENNReal.ofReal_toReal
                    (ne_top_of_le_ne_top ENNReal.one_ne_top (cSched_le_one S_D _ _ _ _))]
                  exact ENNReal.ofReal_le_ofReal hTstar_lt.le
                calc ∑' u, condFirstHit j.val (autInput (x, d')) [] (u + (Tstar - 1)) *
                      cSched S_D n d j.val (u + (Tstar - 1) + 1)
                    ≤ ∑' u, condFirstHit j.val (autInput (x, d')) [] (u + (Tstar - 1)) *
                        ENNReal.ofReal err_acc :=
                      tsum_le_tsum fun u => mul_le_mul_of_nonneg_left (hc_tail u) zero_le
                  _ = (∑' u, condFirstHit j.val (autInput (x, d')) [] (u + (Tstar - 1))) *
                        ENNReal.ofReal err_acc := ENNReal.tsum_mul_right
                  _ ≤ 1 * ENNReal.ofReal err_acc := by
                      refine mul_le_mul_of_nonneg_right ?_ zero_le
                      calc ∑' u, condFirstHit j.val (autInput (x, d')) [] (u + (Tstar - 1))
                          ≤ ∑' u, condFirstHit j.val (autInput (x, d')) [] u := by
                            rw [tsum_eq_sum_add_tail
                              (fun u => condFirstHit j.val (autInput (x, d')) [] u) (Tstar - 1)]
                            exact le_add_self
                        _ ≤ 1 := tsum_condFirstHit_le_one _ _
                  _ = ENNReal.ofReal err_acc := one_mul _
            have hsum_e :
                ∑' x : List Bool, (P.ens.dist n) x * uVal j.val x ≤
                  (∑' x : List Bool, (P.ens.dist n) x *
                    ∑ u ∈ Finset.range (Tstar - 1), condFirstHit j.val (autInput (x, d')) [] u) +
                  ENNReal.ofReal err_acc := by
              calc ∑' x, (P.ens.dist n) x * uVal j.val x
                  ≤ ∑' x, ((P.ens.dist n) x *
                      (∑ u ∈ Finset.range (Tstar - 1), condFirstHit j.val (autInput (x, d')) [] u) +
                      (P.ens.dist n) x * ENNReal.ofReal err_acc) :=
                    tsum_le_tsum fun x => by
                      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hpoint x) zero_le
                _ = (∑' x, (P.ens.dist n) x *
                      ∑ u ∈ Finset.range (Tstar - 1), condFirstHit j.val (autInput (x, d')) [] u) +
                      (∑' x, (P.ens.dist n) x) * ENNReal.ofReal err_acc := by
                    rw [tsum_add, ENNReal.tsum_mul_right]
                _ = _ := by rw [PMF.tsum_coe, one_mul]
            have hne1 : (∑' x : List Bool, (P.ens.dist n) x *
                ∑ u ∈ Finset.range (Tstar - 1),
                  condFirstHit j.val (autInput (x, d')) [] u) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc _ ≤ ∑' x, (P.ens.dist n) x * 1 := tsum_le_tsum fun x => by
                    rw [sum_condFirstHit_nil_eq_trialDesc]
                    exact mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
                _ = 1 := by simp [PMF.tsum_coe]
            have hreal := ENNReal.toReal_mono
              (ENNReal.add_ne_top.mpr ⟨hne1, ENNReal.ofReal_ne_top⟩) hsum_e
            rw [ENNReal.toReal_add hne1 ENNReal.ofReal_ne_top,
              ENNReal.toReal_ofReal (by dsimp only [err_acc]; positivity)] at hreal
            have hhead : (∑' x : List Bool, (P.ens.dist n) x *
                ∑ u ∈ Finset.range (Tstar - 1), condFirstHit j.val (autInput (x, d')) [] u).toReal ≤
                1 / ((99 / 100 : ℝ) * (f : ℝ)) + 1 / (d' : ℝ) := by
              by_cases h0 : Tstar = 0
              · simp only [h0, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, mul_zero,
                  tsum_zero, ENNReal.toReal_zero]
                positivity
              · exact htrunc_le (Tstar - 1) (not_lt.mp (Nat.find_min hex (by omega)))
            linarith
          linarith
        · push Not at hex
          have hfin (N : ℕ) :
              (∑' x : List Bool, (P.ens.dist n) x *
                ∑ u ∈ Finset.range N, condFirstHit j.val (autInput (x, d')) [] u *
                  cSched S_D n d j.val (u + 1)) ≤
              ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ)) + 1 / (d' : ℝ)) := by
            have h1 : (∑' x : List Bool, (P.ens.dist n) x *
                  ∑ u ∈ Finset.range N, condFirstHit j.val (autInput (x, d')) [] u *
                    cSched S_D n d j.val (u + 1)) ≤
                ∑' x : List Bool, (P.ens.dist n) x *
                  ∑ u ∈ Finset.range N, condFirstHit j.val (autInput (x, d')) [] u :=
              tsum_le_tsum fun x => mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun u _ => mul_le_of_le_one_right' (cSched_le_one S_D _ _ _ _))
                zero_le
            have hneN : (∑' x : List Bool, (P.ens.dist n) x *
                ∑ u ∈ Finset.range N, condFirstHit j.val (autInput (x, d')) [] u) ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc _ ≤ ∑' x, (P.ens.dist n) x * 1 := tsum_le_tsum fun x => by
                    rw [sum_condFirstHit_nil_eq_trialDesc]
                    exact mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
                _ = 1 := by simp [PMF.tsum_coe]
            refine h1.trans ?_
            rw [← ENNReal.ofReal_toReal hneN]
            exact ENNReal.ofReal_le_ofReal (htrunc_le N (hex N))
          have hswap_fin (N : ℕ) :
              (∑ u ∈ Finset.range N, ∑' x : List Bool,
                (P.ens.dist n) x * (condFirstHit j.val (autInput (x, d')) [] u *
                  cSched S_D n d j.val (u + 1))) =
              ∑' x : List Bool, (P.ens.dist n) x *
                ∑ u ∈ Finset.range N, condFirstHit j.val (autInput (x, d')) [] u *
                  cSched S_D n d j.val (u + 1) := by
            induction N with
            | zero => simp
            | succ N ih =>
              rw [Finset.sum_range_succ, ih, ← tsum_add]
              refine tsum_congr fun x => by rw [Finset.sum_range_succ, mul_add]
          have htot_le : (∑' x : List Bool, (P.ens.dist n) x * uVal j.val x) ≤
              ENNReal.ofReal (1 / ((99 / 100 : ℝ) * (f : ℝ)) + 1 / (d' : ℝ)) := by
            have hswap : (∑' x : List Bool, (P.ens.dist n) x * uVal j.val x) =
                ⨆ N : ℕ, ∑' x : List Bool, (P.ens.dist n) x *
                  ∑ u ∈ Finset.range N, condFirstHit j.val (autInput (x, d')) [] u *
                    cSched S_D n d j.val (u + 1) := by
              simp only [uVal, ← ENNReal.tsum_mul_left]
              rw [tsum_comm, ENNReal.tsum_eq_iSup_nat]
              exact iSup_congr hswap_fin
            rw [hswap]
            exact iSup_le hfin
          have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_le
          rw [ENNReal.toReal_ofReal (by positivity)] at hreal
          have herr_pos : (0 : ℝ) < err_acc := by dsimp only [err_acc]; positivity
          linarith
      -- Union bound over `j : Fin s`.
      have hsub_u : ({x | (1 / 4 : ℝ) < (acceptProb U x d).toReal} ∩ (P.ens.dist n).support) ⊆
          ⋃ j ∈ (Finset.univ : Finset (Fin s)), E j := by
        intro x ⟨hx_gt, hx_sup⟩
        by_contra hnot
        simp only [Set.mem_iUnion, Finset.mem_univ, not_exists, E, Set.mem_ofPred_eq,
          not_le] at hnot
        have hsum_le : (acceptProb U x d).toReal ≤ ∑ j : Fin s, (uVal j.val x).toReal := by
          have h1 := ENNReal.toReal_mono
            (ENNReal.sum_ne_top.mpr fun j _ =>
              ne_top_of_le_ne_top ENNReal.one_ne_top (huVal_le_one j.val x))
            (haccU_le_sum x hx_sup)
          rwa [ENNReal.toReal_sum fun j _ =>
            ne_top_of_le_ne_top ENNReal.one_ne_top (huVal_le_one j.val x)] at h1
        have hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
        have hlt_q : ∑ j : Fin s, (uVal j.val x).toReal < (1 / 4 : ℝ) := by
          calc ∑ j : Fin s, (uVal j.val x).toReal
              < ∑ _j : Fin s, (1 / (4 * (s : ℝ))) :=
                Finset.sum_lt_sum_of_nonempty hne_s fun j _ => hnot j trivial
            _ = (s : ℝ) * (1 / (4 * (s : ℝ))) := by simp
            _ = 1 / 4 := by have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'; field_simp
        simp only [Set.mem_ofPred_eq] at hx_gt
        linarith
      have hmeas_sup : (P.ens.dist n).toOuterMeasure {x | (1 / 4 : ℝ) < (acceptProb U x d).toReal} =
          (P.ens.dist n).toOuterMeasure
            ({x | (1 / 4 : ℝ) < (acceptProb U x d).toReal} ∩ (P.ens.dist n).support) := by
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
        refine tsum_congr fun r => ?_
        by_cases hsup : r ∈ (P.ens.dist n).support
        · simp [Set.indicator_apply, hsup]
        · have hz := (PMF.apply_eq_zero_iff _ _).mpr hsup
          simp [Set.indicator_apply, hz]
      have hne_s : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos⟩, Finset.mem_univ _⟩
      calc ((P.ens.dist n).toOuterMeasure {x | (1 / 4 : ℝ) < (acceptProb U x d).toReal}).toReal
          = ((P.ens.dist n).toOuterMeasure
              ({x | (1 / 4 : ℝ) < (acceptProb U x d).toReal} ∩ (P.ens.dist n).support)).toReal := by
            rw [hmeas_sup]
        _ ≤ ((P.ens.dist n).toOuterMeasure
              (⋃ j ∈ (Finset.univ : Finset (Fin s)), E j)).toReal :=
            ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub_u)
        _ ≤ ∑ j : Fin s, ((P.ens.dist n).toOuterMeasure (E j)).toReal :=
            PMF.toOuterMeasure_toReal_biUnion_finset_le _ Finset.univ E
        _ < ∑ _j : Fin s, (1 / ((d : ℝ) * (s : ℝ))) :=
            Finset.sum_lt_sum_of_nonempty hne_s fun j _ => hE_lt j
        _ = (s : ℝ) * (1 / ((d : ℝ) * (s : ℝ))) := by simp
        _ = 1 / (1 * (d : ℝ)) := by
            have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'; field_simp

private theorem opt_simulates {kL : ℕ} {StateL : Type} (tmL : MultiTapeTM kL Bool StateL)
    (P : DistProvingProblem) (htmL : ∀ x : List Bool, x ∈ P.lang ↔ tmL.Halts x)
    (S_D : ℕ → ProbComp (List Bool)) (hSD_eval : ∀ n, ProbComp.eval (S_D n) = P.ens.dist n)
    (U : RandTM) (TpolyU : Polynomial ℕ)
    (hhaltedU : ∀ x : List Bool, ∀ d t : ℕ, (tmL.runFrom (tmL.initCfg x) t).Halted →
      acceptProbLe U x d (TpolyU.eval ((autInput (x, d)).length + (t + 1))) = 1)
    (hlowerU : ∀ x : List Bool, ∀ d i₀ T₀ : ℕ, i₀ < optS x.length →
      ∑ u ∈ Finset.range T₀,
        condFirstHit i₀ (autInput (x, optD' x.length d)) [] u *
          cSched S_D x.length d i₀ (u + 1) ≤
      acceptProbLe U x d (TpolyU.eval ((autInput (x, d)).length + optS x.length * T₀)))
    (W : RandTM) (hW : IsAutomatizer P W) :
    Simulates P U W := by
    classical
    let mAmp : ℕ → ℕ → ℕ := fun _ dtilde => 64 * (Nat.clog 2 (16 * dtilde) + 1)
    have hmAmp_pos : ∀ n dtilde, 0 < dtilde → 0 < mAmp n dtilde := fun _ _ _ => by
      dsimp only [mAmp]; positivity
    have hmAmp_pt : ComputableInPolyTime (fun p : ℕ × ℕ => mAmp p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      have hd := ComputableInPolyTime.snd encUnary encUnary
      exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 64)
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.unary_clog_const 2).comp
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 16) hd))
          (ComputableInPolyTime.const 1))
    obtain ⟨A, pA, qA, hA_corr, _, hA_strong⟩ := lem_amplification P W hW mAmp hmAmp_pos hmAmp_pt
    rw [isCorrectAutomatizer_iff] at hA_corr
    -- Linear-time universal description of `replayTagOutput A.machine`.
    obtain ⟨bA, kA, StateA, hfinA, tmA, htmA⟩ :=
      ComputableInDegree.one_one_iff.mp (computableInDegree_replayTagOutput A.machine)
    let instFA : Fintype StateA := Fintype.ofFinite StateA
    let eSA : StateA ↪ ℕ := (@Fintype.equivFin StateA instFA).toEmbedding.trans Fin.valEmbedding
    let dA : Universal.Desc :=
      @Universal.desc kA Bool StateA instFA inferInstance eSA Universal.eBit tmA
    let i₀ : ℕ := Ladner.index (Universal.eDesc dA)
    have hdec_i0 : Universal.decodeDesc (Ladner.word i₀) = dA := by
      rw [Ladner.word_index, Universal.decodeDesc_eDesc]
    have hraw_imp_A (coins w : List Bool) (h : rawAccept i₀ coins w = true) :
        replayHaltedAccept A.machine coins w = true := by
      rw [rawAccept_eq_true_iff, hdec_i0, @Universal.runWord_desc kA StateA instFA eSA tmA] at h
      split_ifs at h with hhalt
      rw [Option.some.injEq] at h
      obtain ⟨⟨t', ht'_h, ht'_out⟩, _, _⟩ := htmA (coins, w)
      have h1 := runFrom_eq_of_halt tmA (tmA.initCfg (encPair encBits encBits (coins, w)))
        (le_max_left ((coins.length + w.length + 1) ^ 2) t') hhalt
      have h2 := runFrom_eq_of_halt tmA (tmA.initCfg (encPair encBits encBits (coins, w)))
        (le_max_right ((coins.length + w.length + 1) ^ 2) t') ht'_h
      have hout : replayTagOutput A.machine coins w = [true, true] := by
        have : (tmA.runFrom (tmA.initCfg (encPair encBits encBits (coins, w)))
            ((coins.length + w.length + 1) ^ 2)).output =
          (tmA.runFrom (tmA.initCfg (encPair encBits encBits (coins, w))) t').output := by
          rw [← h1, ← h2]
        simpa only [encBits_apply] using ht'_out.symm.trans (this.symm.trans h)
      rw [replayHaltedAccept_iff_replayTagOutput, decide_eq_true_eq]
      exact hout
    have hA_imp_raw (coins w : List Bool) (hc : 3 * bA ≤ coins.length)
        (h : replayHaltedAccept A.machine coins w = true) :
        rawAccept i₀ coins w = true := by
      have hout : replayTagOutput A.machine coins w = [true, true] := by
        rwa [replayHaltedAccept_iff_replayTagOutput, decide_eq_true_eq] at h
      have hcomp := htmA (coins, w)
      have hlen_pair : (encPair encBits encBits (coins, w)).length =
          2 * coins.length + 1 + w.length := by
        simp [encBits]
      have htime_le : bA * ((encPair encBits encBits (coins, w)).length + 1) ≤
          (coins.length + w.length + 1) ^ 2 := by
        rw [hlen_pair]; nlinarith
      have hrun := hcomp.runFrom_of_le htime_le
      rw [rawAccept_eq_true_iff, hdec_i0, @Universal.runWord_desc kA StateA instFA eSA tmA,
        ite_eq_left hrun.1, hrun.2]
      simpa only [encBits_apply] using congrArg some hout
    have htrial_le_A (d' T : ℕ) (r : List Bool) :
        ProbComp.eval (trialDesc i₀ d' T r) true ≤ acceptProbLe A r d' T := by
      rw [acceptProbLe_eq_uniform_replayHaltedAccept, eval_trialDesc]
      have hsing : ((BitString.uniformList T).map
          (fun cs => procAccept i₀ cs (autInput (r, d')))) true =
          ((BitString.uniformList T).map
            (fun cs => procAccept i₀ cs (autInput (r, d')))).toOuterMeasure {true} := by simp
      rw [hsing, PMF.toOuterMeasure_map_apply]
      refine PMF.toOuterMeasure_mono _ fun cs ⟨hmem, hsup⟩ => ?_
      have hlen := BitString.length_of_mem_support_uniformList hsup
      simp only [Set.mem_preimage, Set.mem_singleton_iff, procAccept_eq_true_iff] at hmem
      obtain ⟨u, hu, hraw⟩ := hmem
      have hacc_take := hraw_imp_A _ _ hraw
      have hsplit : cs.take (u + 1) ++ cs.drop (u + 1) = cs := List.take_append_drop (u + 1) cs
      rw [← hsplit]
      exact replayHaltedAccept_append_of_eq_true A.machine _ _ _ hacc_take
    have hA_le_trial (d' T : ℕ) (hT : max 1 (3 * bA) ≤ T) (r : List Bool) :
        acceptProbLe A r d' T ≤ ProbComp.eval (trialDesc i₀ d' T r) true := by
      rw [acceptProbLe_eq_uniform_replayHaltedAccept, eval_trialDesc]
      have hsing : ((BitString.uniformList T).map
          (fun cs => procAccept i₀ cs (autInput (r, d')))) true =
          ((BitString.uniformList T).map
            (fun cs => procAccept i₀ cs (autInput (r, d')))).toOuterMeasure {true} := by simp
      rw [hsing, PMF.toOuterMeasure_map_apply]
      refine PMF.toOuterMeasure_mono _ fun cs ⟨hmem, hsup⟩ => ?_
      have hlen := BitString.length_of_mem_support_uniformList hsup
      simp only [Set.mem_preimage, Set.mem_singleton_iff, procAccept_eq_true_iff]
      refine ⟨T - 1, by omega, ?_⟩
      have htake : cs.take (T - 1 + 1) = cs := by
        rw [show T - 1 + 1 = cs.length by omega, List.take_length]
      rw [htake]
      exact hA_imp_raw cs _ (by omega) hmem
    -- Certification of process `i₀` succeeds with probability `≥ 31/32` for every `n, d > 0, T`.
    have hc_i0_ge (n d T : ℕ) (hd : 0 < d) : (31 / 32 : ℝ) ≤ (cSched S_D n d i₀ T).toReal := by
      let d' := optD' n d
      let f := optF n d
      have hd'_pos : 0 < d' := optD'_pos n hd
      have hf_pos : 0 < f := optF_pos n hd
      have hk_pos : 0 < optK n d := optK_pos n hd
      have hl_pos : 0 < optL n d := optL_pos n hd
      have hexp_lt : Real.exp (-(mAmp n d' : ℝ) / 48) < 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) := by
        have h1 : Real.exp (-(mAmp n d' : ℝ) / 48) ≤
            Real.exp (-((Nat.clog 2 (16 * d') + 1 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          dsimp only [mAmp]; push_cast
          have : (0 : ℝ) ≤ (Nat.clog 2 (16 * d') + 1 : ℕ) := Nat.cast_nonneg _
          push_cast at this; linarith
        have h2 : Real.exp (-((Nat.clog 2 (16 * d') + 1 : ℕ) : ℝ)) < 1 / ((16 * d' : ℕ) : ℝ) :=
          exp_neg_clog_add_one_lt (by positivity)
        have h3 : 1 / ((16 * d' : ℕ) : ℝ) < 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
          exact optF_mul_lt_sixteen_optD' n hd
        exact (h1.trans_lt h2).trans h3
      have hbad_lt : ((ProbComp.eval (S_D n)).toOuterMeasure
            {r | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) <
              (ProbComp.eval (trialDesc i₀ d' T r) true).toReal}).toReal <
          1 / (4 * (d' : ℝ)) := by
        rw [hSD_eval]
        have hsub : {r | 1 / ((1011 / 1000 : ℝ) * (f : ℝ)) <
              (ProbComp.eval (trialDesc i₀ d' T r) true).toReal} ⊆
            {r | Real.exp (-(mAmp n d' : ℝ) / 48) < (acceptProb A r d').toReal} := by
          intro r hr
          simp only [Set.mem_ofPred_eq] at hr ⊢
          have hle1 : (ProbComp.eval (trialDesc i₀ d' T r) true).toReal ≤
              (acceptProb A r d').toReal :=
            ENNReal.toReal_mono (acceptProb_ne_top A r d')
              ((htrial_le_A d' T r).trans (acceptProbLe_le_acceptProb A r d' T))
          exact hexp_lt.trans (hr.trans_le hle1)
        exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          (MeasureTheory.measure_mono hsub)).trans_lt (hA_corr.2.2.2.2 n d' hd'_pos)
      have hrej := certifyProg_reject_lt (S_D n) (trialDesc i₀ d' T) hd'_pos hk_pos hl_pos hf_pos
        hbad_lt
      have hrej_lt := hrej.trans (opt_err_rej_lt n hd)
      have hsum1 : (cSched S_D n d i₀ T).toReal +
          (ProbComp.eval (certifyProg (S_D n) (trialDesc i₀ d' T) d' (optK n d) (optL n d) f)
            false).toReal = 1 := by
        have h1 : cSched S_D n d i₀ T +
            ProbComp.eval (certifyProg (S_D n) (trialDesc i₀ d' T) d' (optK n d) (optL n d) f)
              false = 1 := by
          have := (ProbComp.eval (certifyProg (S_D n) (trialDesc i₀ d' T) d' (optK n d)
            (optL n d) f)).tsum_coe
          rwa [tsum_fintype, Fintype.sum_bool] at this
        have := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (cSched_le_one S_D _ _ _ _))
          (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)), ENNReal.toReal_one] at this
        exact this
      linarith
    -- Small-input bound for all `x ∈ P.lang` with `x.length ≤ Nat.twoTower i₀`.
    obtain ⟨C₀, hC₀⟩ := exists_halting_bound_le_len tmL P.lang htmL (Nat.twoTower i₀)
    -- Construct simulation polynomials `qU` and `pU`.
    let qU : Polynomial ℕ :=
      qA.comp (Polynomial.C 64 * (Polynomial.X + Polynomial.C 1) ^ 3) + Polynomial.C 1
    let pStep : Polynomial ℕ :=
      Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) *
        (pA.comp (Polynomial.C 64 * (Polynomial.X + Polynomial.C 1) ^ 3) +
          Polynomial.C (max 1 (3 * bA) + C₀ + 1))
    let pU : Polynomial ℕ :=
      TpolyU.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 2 + pStep)
    rw [simulates_iff]
    refine ⟨pU, qU, fun x hx d hd => ?_⟩
    have hx1 : 1 ≤ x.length := P.one_le_length_of_mem hx
    have haut_le : (autInput (x, d)).length ≤ 3 * (x.length * d) + 2 := by
      have : (autInput (x, d)).length = 2 * x.length + 1 + d := autInput_length x d
      nlinarith
    by_cases hsmall : optS x.length ≤ i₀
    · -- Small input case: `tmL` halts within `C₀` steps.
      have hlen_le : x.length ≤ Nat.twoTower i₀ :=
        Nat.logStar_le_iff.mp ((le_max_right 1 (Nat.logStar x.length)).trans hsmall)
      have hacc1 := hhaltedU x d C₀ (hC₀ x hx hlen_le)
      have hstop1 : (1 / 2 : ℝ) ≤
          (stopProbLe U x d (TpolyU.eval ((autInput (x, d)).length + (C₀ + 1)))).toReal := by
        have h1 : (1 : ℝ≥0∞) ≤
            stopProbLe U x d (TpolyU.eval ((autInput (x, d)).length + (C₀ + 1))) :=
          hacc1.symm.trans_le (acceptProbLe_le_stopProbLe _ _ _ _)
        have h2 := ENNReal.toReal_mono (stopProbLe_ne_top U x d _) h1
        rw [ENNReal.toReal_one] at h2; linarith
      have hmed_le : medianTime U x d ≤ TpolyU.eval ((autInput (x, d)).length + (C₀ + 1)) :=
        medianTime_le_of_le hstop1
      have h1_mem : 1 ∈ Finset.Icc 1 (qU.eval (d * x.length)) := by
        refine Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩
        dsimp only [qU]; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega
      refine (hmed_le.trans ?_).trans
        (Finset.le_sup (f := fun d'' => pU.eval (medianTime W x d'' * x.length * d)) h1_mem)
      dsimp only [pU]
      rw [Polynomial.eval_comp]
      refine polynomial_nat_eval_mono TpolyU ?_
      have h1m : 1 ≤ medianTime W x 1 := by
        by_contra h0
        have hm0 : medianTime W x 1 = 0 := by omega
        have hW_acc := (isCorrectAutomatizer_iff.mp (isAutomatizer_iff.mp hW)).2.2.2.1
          x hx 1 Nat.zero_lt_one
        have hspec := medianTime_spec hW_acc
        rw [hm0, stopProbLe_zero, ENNReal.toReal_zero] at hspec
        norm_num at hspec
      have hxd_le : x.length * d ≤ medianTime W x 1 * x.length * d := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1m
      have hstep_ge : C₀ + 1 ≤ pStep.eval (medianTime W x 1 * x.length * d) := by
        dsimp only [pStep]
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        have h1 : 1 ≤ 2 * (medianTime W x 1 * x.length * d + 1) := by omega
        have h2 : C₀ + 1 ≤ (pA.comp (Polynomial.C 64 * (Polynomial.X + Polynomial.C 1) ^ 3)).eval
            (medianTime W x 1 * x.length * d) + (max 1 (3 * bA) + C₀ + 1) := by omega
        exact (Nat.one_mul (C₀ + 1)).symm.trans_le (Nat.mul_le_mul h1 h2)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · -- Large input case (`i₀ < optS x.length`): process `i₀` runs and gets certified.
      push Not at hsmall
      let d' := optD' x.length d
      have hd'_pos : 0 < d' := optD'_pos x.length hd
      let pThresh : ℝ := 1 - Real.exp (-(mAmp x.length d' : ℝ) / 64)
      let T₀ : ℕ := max (max 1 (3 * bA)) (probTime A pThresh x d')
      have hT₀_ge : max 1 (3 * bA) ≤ T₀ := le_max_left _ _
      have hexp64_lt : Real.exp (-(mAmp x.length d' : ℝ) / 64) < 1 / 16 := by
        have harg : -(mAmp x.length d' : ℝ) / 64 =
            -((Nat.clog 2 (16 * d') + 1 : ℕ) : ℝ) := by
          dsimp only [mAmp]; push_cast; field_simp
        rw [harg]
        have hlt := exp_neg_clog_add_one_lt (M := 16 * d') (by positivity)
        have h16 : (16 : ℝ) ≤ ((16 * d' : ℕ) : ℝ) := by
          have : 16 ≤ 16 * d' := by nlinarith
          exact_mod_cast this
        have hinv : 1 / ((16 * d' : ℕ) : ℝ) ≤ 1 / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        exact hlt.trans_le hinv
      have hA_T0_ge : (15 / 16 : ℝ) ≤ (ProbComp.eval (trialDesc i₀ d' T₀ x) true).toReal := by
        have haccA : acceptProb A x d' = 1 := hA_corr.2.2.2.1 x hx d' hd'_pos
        have hspec := probTime_spec haccA (p := pThresh) (by
          dsimp only [pThresh]; have := Real.exp_pos (-(mAmp x.length d' : ℝ) / 64); linarith)
        have hmono : stopProbLe A x d' (probTime A pThresh x d') ≤ stopProbLe A x d' T₀ :=
          stopProbLe_mono A x d' (le_max_right _ _)
        rw [← acceptProbLe_eq_stopProbLe hA_corr.2.2.1 x hd'_pos T₀] at hmono
        have h1 : pThresh ≤ (ProbComp.eval (trialDesc i₀ d' T₀ x) true).toReal :=
          hspec.trans (ENNReal.toReal_mono
            (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
            (hmono.trans (hA_le_trial d' T₀ hT₀_ge x)))
        dsimp only [pThresh] at h1; linarith
      have hstop_half : (1 / 2 : ℝ) ≤
          (stopProbLe U x d
            (TpolyU.eval ((autInput (x, d)).length + optS x.length * T₀))).toReal := by
        have hanti_sum :
            ProbComp.eval (trialDesc i₀ d' T₀ x) true * cSched S_D x.length d i₀ T₀ ≤
            ∑ u ∈ Finset.range T₀,
              condFirstHit i₀ (autInput (x, d')) [] u * cSched S_D x.length d i₀ (u + 1) := by
          rw [← sum_condFirstHit_nil_eq_trialDesc, Finset.sum_mul]
          refine Finset.sum_le_sum fun u hu => ?_
          have hu' : u + 1 ≤ T₀ := by rw [Finset.mem_range] at hu; omega
          exact mul_le_mul_of_nonneg_left (cSched_anti S_D _ _ _ hu') zero_le
        have hprod := ENNReal.toReal_mono (stopProbLe_ne_top U x d _)
          ((hanti_sum.trans (hlowerU x d i₀ T₀ hsmall)).trans (acceptProbLe_le_stopProbLe _ _ _ _))
        rw [ENNReal.toReal_mul] at hprod
        have hc_ge := hc_i0_ge x.length d T₀ hd
        nlinarith
      have hmed_le : medianTime U x d ≤
          TpolyU.eval ((autInput (x, d)).length + optS x.length * T₀) :=
        medianTime_le_of_le hstop_half
      -- Bound `d'` and apply `hA_strong` at `d'`.
      have hd'x_le : d' * x.length ≤ 64 * (d * x.length + 1) ^ 3 := by
        have hs_le := optS_le x.length
        have h2 : optS x.length ≤ 2 * x.length := by omega
        have hx_le : x.length ≤ d * x.length := Nat.le_mul_of_pos_left _ hd
        have h3 : d * x.length * (x.length * x.length) ≤ (d * x.length + 1) ^ 3 := by
          calc d * x.length * (x.length * x.length)
              ≤ d * x.length * (d * x.length * (d * x.length)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hx_le hx_le)
            _ = (d * x.length) ^ 3 := by ring
            _ ≤ (d * x.length + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ _) 3
        have hsq : optS x.length * optS x.length ≤ 4 * (x.length * x.length) := by
          calc optS x.length * optS x.length
              ≤ (2 * x.length) * (2 * x.length) := Nat.mul_le_mul h2 h2
            _ = 4 * (x.length * x.length) := by ring
        calc d' * x.length = 16 * d * (optS x.length * optS x.length) * x.length := rfl
          _ ≤ 16 * d * (4 * (x.length * x.length)) * x.length :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
          _ = 64 * (d * x.length * (x.length * x.length)) := by ring
          _ ≤ 64 * (d * x.length + 1) ^ 3 := Nat.mul_le_mul_left 64 h3
      have hqA_le : qA.eval (d' * x.length) ≤ qU.eval (d * x.length) := by
        dsimp only [qU]
        simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        exact (polynomial_nat_eval_mono qA hd'x_le).trans (Nat.le_succ _)
      have hstrong := hA_strong x hx d' hd'_pos
      have hpt_le : ∃ d'' ∈ Finset.Icc 1 (qU.eval (d * x.length)),
          probTime A pThresh x d' ≤ pA.eval (medianTime W x d'' * x.length * d') := by
        rcases (Finset.Icc 1 (qA.eval (d' * x.length))).eq_empty_or_nonempty with hemp | hne
        · rw [hemp, Finset.sup_empty] at hstrong
          refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by
            dsimp only [qU]; simp only [Polynomial.eval_add, Polynomial.eval_C]; omega⟩, ?_⟩
          exact hstrong.trans (Nat.zero_le _)
        · obtain ⟨d'', hd''_mem, hd''_eq⟩ :=
            Finset.exists_mem_eq_sup _ hne (fun d'' => pA.eval (medianTime W x d'' * x.length * d'))
          refine ⟨d'', Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd''_mem).1,
            (Finset.mem_Icc.mp hd''_mem).2.trans hqA_le⟩, ?_⟩
          exact hstrong.trans_eq hd''_eq
      obtain ⟨d'', hd''_mem, hpt_d''⟩ := hpt_le
      have hmedW_pos : 1 ≤ medianTime W x d'' := by
        by_contra h0
        have hm0 : medianTime W x d'' = 0 := by omega
        have hd''_pos : 0 < d'' := (Finset.mem_Icc.mp hd''_mem).1
        have hW_acc := (isCorrectAutomatizer_iff.mp (isAutomatizer_iff.mp hW)).2.2.2.1
          x hx d'' hd''_pos
        have hspec := medianTime_spec hW_acc
        rw [hm0, stopProbLe_zero, ENNReal.toReal_zero] at hspec
        norm_num at hspec
      let M : ℕ := medianTime W x d'' * x.length * d
      have hxd_le_M : x.length * d ≤ M := by
        dsimp only [M]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hmedW_pos
      have hx_le_M : x.length ≤ M :=
        (Nat.le_mul_of_pos_right x.length hd).trans hxd_le_M
      have hargA_le : medianTime W x d'' * x.length * d' ≤ 64 * (M + 1) ^ 3 := by
        have h2 : optS x.length ≤ 2 * x.length := by have := optS_le x.length; omega
        have hsq : optS x.length * optS x.length ≤ 4 * (x.length * x.length) := by
          calc optS x.length * optS x.length
              ≤ (2 * x.length) * (2 * x.length) := Nat.mul_le_mul h2 h2
            _ = 4 * (x.length * x.length) := by ring
        have hprod : M * (x.length * x.length) ≤ (M + 1) ^ 3 := by
          calc M * (x.length * x.length)
              ≤ M * (M * M) := Nat.mul_le_mul_left M (Nat.mul_le_mul hx_le_M hx_le_M)
            _ = M ^ 3 := by ring
            _ ≤ (M + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ M) 3
        calc medianTime W x d'' * x.length * d'
            = medianTime W x d'' * x.length * (16 * d * (optS x.length * optS x.length)) := rfl
          _ ≤ medianTime W x d'' * x.length * (16 * d * (4 * (x.length * x.length))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsq)
          _ = 64 * (M * (x.length * x.length)) := by dsimp only [M]; ring
          _ ≤ 64 * (M + 1) ^ 3 := Nat.mul_le_mul_left 64 hprod
      have hT0_le : T₀ ≤ pA.eval (64 * (M + 1) ^ 3) + (max 1 (3 * bA) + C₀ + 1) := by
        have h1 : probTime A pThresh x d' ≤ pA.eval (64 * (M + 1) ^ 3) :=
          hpt_d''.trans (polynomial_nat_eval_mono pA hargA_le)
        dsimp only [T₀]; omega
      have hsT0_le : optS x.length * T₀ ≤ pStep.eval M := by
        have hs_le : optS x.length ≤ 2 * (M + 1) := by
          have := optS_le x.length; omega
        have hstep_eq : pStep.eval M =
            2 * (M + 1) * (pA.eval (64 * (M + 1) ^ 3) + (max 1 (3 * bA) + C₀ + 1)) := by
          dsimp only [pStep]
          simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_comp,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
        rw [hstep_eq]
        exact Nat.mul_le_mul hs_le hT0_le
      have hfin_le : (autInput (x, d)).length + optS x.length * T₀ ≤
          3 * M + 2 + pStep.eval M := by omega
      have hU_le_M : TpolyU.eval ((autInput (x, d)).length + optS x.length * T₀) ≤ pU.eval M := by
        dsimp only [pU]
        rw [Polynomial.eval_comp]
        refine polynomial_nat_eval_mono TpolyU ?_
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        exact hfin_le
      exact (hmed_le.trans hU_le_M).trans
        (Finset.le_sup (f := fun d'' => pU.eval (medianTime W x d'' * x.length * d)) hd''_mem)

/-- **Theorem 3.4** (`hirsch.tex:546-555`, `th:opt`): every distributional proving problem `(D, L)`
with recursively enumerable language `L` and polynomial-time samplable distribution ensemble `D`
admits an optimal automatizer. -/
theorem thm_optimal_automatizer (P : DistProvingProblem)
    (hL : IsRecursivelyEnumerable P.lang) (hD : P.ens.PSamp) :
    ∃ U : RandTM, IsOptimalAutomatizer P U := by
  classical
  obtain ⟨kL, StateL, hfinL, tmL, htmL⟩ := isRecursivelyEnumerable_iff.mp hL
  obtain ⟨S_D, hSD_ppt, hSD_eval⟩ := hD
  obtain ⟨U, TpolyU, hdivU, hhaltedU, hupperU, hlowerU⟩ :=
    exists_universal_automatizer tmL S_D hSD_ppt
  refine ⟨U, ?_⟩
  rw [isOptimalAutomatizer_iff]
  refine ⟨?_, fun W hW => opt_simulates tmL P htmL S_D hSD_eval U TpolyU hhaltedU hlowerU W hW⟩
  rw [isAutomatizer_iff, isCorrectAutomatizer_iff]
  refine ⟨by norm_num, fun _ _ _ => by norm_num, hdivU, ?_,
    opt_soundness tmL P htmL S_D hSD_eval U hupperU⟩
  intro x hx d _
  obtain ⟨t₀, ht₀⟩ := (htmL x).mp hx
  refine le_antisymm (acceptProb_le_one U x d) ?_
  exact (hhaltedU x d t₀ ht₀).symm.trans_le (acceptProbLe_le_acceptProb U x d _)

end Papers.arxiv_0908_2707
