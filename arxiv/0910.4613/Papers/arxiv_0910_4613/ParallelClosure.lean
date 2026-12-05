module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoheng Liu, Yingbin Liang, H. Vincent
   Poor, "Fading Cognitive Multiple-Access Channels With Confidential Messages", arXiv:0910.4613
   (v1), https://arxiv.org/abs/0910.4613. Original paper copyright (c) 2009 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_0910_4613.DegradedChannel

/-!
# Closedness of the Parallel and Degraded CMAC-CM Secrecy Capacity Regions

Proves that the single-letter parallel CMAC-CM secrecy capacity region
`parallelSecrecyCapacityRegion W` (**Theorem 1**, Eq. 3) and the degraded parallel
CMAC-CM secrecy capacity region `degradedSecrecyCapacityRegion A W` (**Theorem 2**,
Eq. 7) of Ruoheng Liu, Yingbin Liang, and H. Vincent Poor, *"Fading Cognitive
Multiple-Access Channels With Confidential Messages"* (`arXiv:0910.4613v1`), are closed subsets
of `ℝ × ℝ` under standard Lean axioms.

## Main declarations

- `isClosed_parallelSecrecyCapacityRegion`: `IsClosed (parallelSecrecyCapacityRegion W)` via
  two-stage Carathéodory cardinality reduction on `(Q_j, U_j)` and compactness/continuity of the
  bounded-alphabet single-letter rate functional over products of probability simplices.
- `isClosed_degradedSecrecyCapacityRegion`: `IsClosed (degradedSecrecyCapacityRegion A W)` under
  conditional degradedness (`IsCondDegradedUser2` on `A` and `IsCondDegradedDest` on `Aᶜ`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open InformationTheory MeasureTheory ProbabilityTheory Set Filter
namespace Papers.arxiv_0910_4613

/-! ### Algebraic Entropy, Probability Simplex & Elementary Carathéodory Utilities -/
section EntropyUtilities
private lemma continuous_finset_sum' {Θ ι : Type*} [TopologicalSpace Θ] (s : Finset ι)
    (f : ι → Θ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun θ : Θ ↦ ∑ i ∈ s, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma negMulLog_mul_nonneg {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    Real.negMulLog (c * x) = c * Real.negMulLog x + x * Real.negMulLog c := by
  rcases hc.eq_or_lt with rfl | hc'; · simp
  rcases hx.eq_or_lt with rfl | hx'; · simp
  simp only [Real.negMulLog, Real.log_mul hc'.ne' hx'.ne']; ring
private def entSum {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := ∑ a : α, Real.negMulLog (f a)
private lemma entSum_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    entSum (f ∘ e) = entSum f := e.sum_comp (fun b ↦ Real.negMulLog (f b))
private lemma entSum_mul_prod {ι α : Type*} [Fintype ι] [Fintype α] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ι → α → ℝ) (hp_nn : ∀ i a, 0 ≤ p i a) (hp_sum : ∀ i, ∑ a : α, p i a = 1) :
    entSum (fun z : ι × α ↦ w z.1 * p z.1 z.2) = entSum w + ∑ i : ι, w i * entSum (p i) := by
  simp only [entSum, Fintype.sum_prod_type]
  calc ∑ i : ι, ∑ a : α, Real.negMulLog (w i * p i a)
      = ∑ i : ι, ∑ a : α, (w i * Real.negMulLog (p i a) + p i a * Real.negMulLog (w i)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
            negMulLog_mul_nonneg (hw i) (hp_nn i a)
    _ = (∑ i : ι, w i * ∑ a : α, Real.negMulLog (p i a)) +
          ∑ i : ι, (∑ a : α, p i a) * Real.negMulLog (w i) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : ι, Real.negMulLog (w i)) + ∑ i : ι, w i * ∑ a : α, Real.negMulLog (p i a) := by
          simp_rw [hp_sum, one_mul]; rw [add_comm]
private lemma pmf_toReal_sum {α : Type*} [Fintype α] (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  have h := p.tsum_coe; rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a, h, ENNReal.toReal_one]
private def probSimplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  {v | (∀ a, 0 ≤ v a) ∧ ∑ a : α, v a = 1}
private lemma isCompact_probSimplex (α : Type*) [Fintype α] : IsCompact (probSimplex α) := by
  have hsub : probSimplex α ⊆ Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1 := fun _ hv a _ ↦
    ⟨hv.1 a, hv.2 ▸ Finset.single_le_sum (fun b _ ↦ hv.1 b) (Finset.mem_univ a)⟩
  have hclosed : IsClosed (probSimplex α) := by
    rw [show probSimplex α = (⋂ a : α, {v : α → ℝ | 0 ≤ v a}) ∩ {v : α → ℝ | ∑ a : α, v a = 1}
      from Set.ext fun _ ↦ by simp [probSimplex]]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finset_sum' _ _ fun a _ ↦ continuous_apply a) continuous_const)
  exact (isCompact_univ_pi fun _ : α ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
private def pmfOfSimplex {α : Type*} [Fintype α] (v : ↥(probSimplex α)) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (v.1 a))
    (by rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ v.2.1 a, v.2.2, ENNReal.ofReal_one])
private lemma pmfOfSimplex_toReal {α : Type*} [Fintype α] (v : ↥(probSimplex α)) (a : α) :
    (pmfOfSimplex v a).toReal = v.1 a := by
  rw [pmfOfSimplex, PMF.ofFintype_apply, ENNReal.toReal_ofReal (v.2.1 a)]
private def simplexOfPMF {α : Type*} [Fintype α] (p : PMF α) : ↥(probSimplex α) :=
  ⟨fun a ↦ (p a).toReal, fun _ ↦ ENNReal.toReal_nonneg, pmf_toReal_sum p⟩
private lemma pmfOfSimplex_simplexOfPMF {α : Type*} [Fintype α] (p : PMF α) :
    pmfOfSimplex (simplexOfPMF p) = p := by
  ext a; rw [pmfOfSimplex, PMF.ofFintype_apply]; exact ENNReal.ofReal_toReal (p.apply_ne_top a)
private lemma exists_nontrivial_lin_comb_zero :
    ∀ {d n : ℕ}, d < n → ∀ (A : Fin d → Fin n → ℝ),
      ∃ c : Fin n → ℝ, (∃ j, c j ≠ 0) ∧ ∀ i : Fin d, ∑ j : Fin n, A i j * c j = 0
  | 0, n, hn, _ => by
      classical
      exact ⟨fun j ↦ if j = ⟨0, hn⟩ then 1 else 0, ⟨⟨0, hn⟩, by simp⟩, fun i ↦ Fin.elim0 i⟩
  | d + 1, 0, hn, _ => False.elim (Nat.not_lt_zero _ hn)
  | d + 1, m + 1, hn, A => by
      classical
      by_cases hrow : ∀ j : Fin (m + 1), A 0 j = 0
      · obtain ⟨c', ⟨k₀, hk₀⟩, hc'⟩ := exists_nontrivial_lin_comb_zero (Nat.lt_of_succ_lt_succ hn)
          (fun (i : Fin d) (k : Fin m) ↦ A i.succ k.castSucc)
        refine ⟨Fin.snoc c' 0, ⟨k₀.castSucc, by simpa using hk₀⟩, fun i ↦
          Fin.cases (by simp [hrow]) (fun i' ↦ by
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]; exact hc' i') i⟩
      · push Not at hrow; obtain ⟨j₀, hj₀⟩ := hrow
        let A' : Fin d → Fin m → ℝ := fun i k ↦
          A i.succ (j₀.succAbove k) - (A i.succ j₀ / A 0 j₀) * A 0 (j₀.succAbove k)
        obtain ⟨c', ⟨k₀, hk₀⟩, hc'⟩ :=
          exists_nontrivial_lin_comb_zero (Nat.lt_of_succ_lt_succ hn) A'
        let S : ℝ := ∑ k : Fin m, A 0 (j₀.succAbove k) * c' k
        let c : Fin (m + 1) → ℝ := j₀.insertNth (α := fun _ ↦ ℝ) (-S / A 0 j₀) c'
        have hc_j₀ : c j₀ = -S / A 0 j₀ := Fin.insertNth_apply_same (α := fun _ ↦ ℝ) ..
        have hc_succ : ∀ k : Fin m, c (j₀.succAbove k) = c' k :=
          fun k ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) _ _ _ k
        refine ⟨c, ⟨j₀.succAbove k₀, by rw [hc_succ]; exact hk₀⟩, fun i ↦ ?_⟩
        rw [Fin.sum_univ_succAbove _ j₀]; simp_rw [hc_j₀, hc_succ]
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · change A 0 j₀ * (-S / A 0 j₀) + S = 0; rw [mul_div_cancel₀ _ hj₀]; ring
        · have hsub := hc' i'
          simp only [A', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hsub
          have hmul : A i'.succ j₀ * (-S / A 0 j₀) = -(A i'.succ j₀ / A 0 j₀ * S) := by ring
          linarith
private lemma exists_support_le_convex_comb {α : Type*} [Fintype α] {d : ℕ} (Φ : α → Fin d → ℝ) :
    ∀ (m : ℕ) (w : α → ℝ), (Finset.univ.filter fun a : α ↦ w a ≠ 0).card ≤ m →
      (∀ a, 0 ≤ w a) → (∑ a : α, w a = 1) →
      ∃ w' : α → ℝ, (Finset.univ.filter fun a : α ↦ w' a ≠ 0).card ≤ d + 1 ∧
        (∀ a, 0 ≤ w' a) ∧ (∑ a : α, w' a = 1) ∧
        (∀ i : Fin d, ∑ a : α, w' a * Φ a i = ∑ a : α, w a * Φ a i) := by
  classical
  intro m; induction m with
  | zero => intro w hm hw_nn hw_sum; exact ⟨w, hm.trans (Nat.zero_le _), hw_nn, hw_sum, fun _ ↦ rfl⟩
  | succ m ih =>
    intro w hm hw_nn hw_sum
    let s : Finset α := Finset.univ.filter fun a : α ↦ w a ≠ 0
    by_cases hle : s.card ≤ d + 1
    · exact ⟨w, hle, hw_nn, hw_sum, fun _ ↦ rfl⟩
    · let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      let A : Fin (d + 1) → Fin s.card → ℝ := Fin.cons (fun _ ↦ 1) (fun i j ↦ Φ (e j).1 i)
      obtain ⟨c, ⟨j₁, hj₁⟩, hc⟩ := exists_nontrivial_lin_comb_zero (Nat.lt_of_not_le hle) A
      have hc0 : ∑ j : Fin s.card, c j = 0 := by simpa only [A, Fin.cons_zero, one_mul] using hc 0
      have hci : ∀ i : Fin d, ∑ j : Fin s.card, Φ (e j).1 i * c j = 0 := fun i ↦ by
        simpa only [A, Fin.cons_succ] using hc i.succ
      let sPos : Finset (Fin s.card) := Finset.univ.filter fun j ↦ 0 < c j
      have hsPos : sPos.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hle0 : ∀ j : Fin s.card, c j ≤ 0 := fun j ↦ by
          by_contra hgt
          have hmem : j ∈ sPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hgt⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        have hj₁_lt : c j₁ < 0 := lt_of_le_of_ne (hle0 j₁) hj₁
        have hsum_neg : ∑ j : Fin s.card, c j < 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)]
          linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ.erase j₁) ↦ hle0 j]
        linarith
      obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image sPos (fun j ↦ w (e j).1 / c j) hsPos
      have hj₀_pos : 0 < c j₀ := (Finset.mem_filter.mp hj₀_mem).2
      have hwj₀_pos : 0 < w (e j₀).1 :=
        lt_of_le_of_ne (hw_nn _) (Ne.symm (Finset.mem_filter.mp (e j₀).2).2)
      let t : ℝ := w (e j₀).1 / c j₀
      let w₁ : α → ℝ := fun a ↦ if h : a ∈ s then w a - t * c (e.symm ⟨a, h⟩) else 0
      have hw₁_nn : ∀ a, 0 ≤ w₁ a := fun a ↦ by
        dsimp only [w₁]; split_ifs with ha
        · let j : Fin s.card := e.symm ⟨a, ha⟩
          have hej : (e j).1 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
          by_cases hcj : 0 < c j
          · have hmul := (le_div_iff₀ hcj).mp
              (hj₀_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcj⟩))
            rw [hej] at hmul; linarith
          · linarith [hw_nn a,
              mul_nonpos_of_nonneg_of_nonpos (div_pos hwj₀_pos hj₀_pos).le (le_of_not_gt hcj)]
        · exact le_rfl
      have hsum_s : ∀ F : α → ℝ, (∑ a : α, w₁ a * F a) =
          (∑ a : α, w a * F a) - t * ∑ j : Fin s.card, F (e j).1 * c j := fun F ↦ by
        have h1 : (∑ a : α, w₁ a * F a) = ∑ a ∈ s, w₁ a * F a :=
          (Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ by simp [w₁, ha]).symm
        have h2 : (∑ a : α, w a * F a) = ∑ a ∈ s, w a * F a :=
          (Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ by
            have hwa : w a = 0 := by
              by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            rw [hwa, zero_mul]).symm
        rw [h1, h2, ← Finset.sum_coe_sort s, ← e.sum_comp, ← Finset.sum_coe_sort s, ← e.sum_comp]
        have hterm : ∀ j : Fin s.card,
            w₁ (e j).1 * F (e j).1 = w (e j).1 * F (e j).1 - t * (F (e j).1 * c j) := fun j ↦ by
          have hj : (e j).1 ∈ s := (e j).2
          simp only [w₁, hj, ↓reduceDIte]; rw [Subtype.eta (e j) hj, e.symm_apply_apply]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hw₁_j₀ : w₁ (e j₀).1 = 0 := by
        have hj : (e j₀).1 ∈ s := (e j₀).2
        simp only [w₁, hj, ↓reduceDIte]; rw [Subtype.eta (e j₀) hj, e.symm_apply_apply]
        simp only [t, div_mul_cancel₀ _ hj₀_pos.ne', sub_self]
      have hcard : (Finset.univ.filter fun a : α ↦ w₁ a ≠ 0).card ≤ m := by
        have h1 := Finset.card_le_card (s := Finset.univ.filter fun a : α ↦ w₁ a ≠ 0)
          (t := s.erase (e j₀).1) fun a ha ↦ by
            have hne : w₁ a ≠ 0 := (Finset.mem_filter.mp ha).2
            have has : a ∈ s := by by_contra hna; exact hne (by simp [w₁, hna])
            exact Finset.mem_erase.mpr ⟨fun heq ↦ hne (heq ▸ hw₁_j₀), has⟩
        have hs_le : s.card ≤ m + 1 := hm
        rw [Finset.card_erase_of_mem (e j₀).2] at h1; omega
      obtain ⟨w', hcard', hw'_nn, hw'_sum, hw'_phi⟩ := ih w₁ hcard hw₁_nn
        (by simpa only [mul_one, one_mul, hc0, mul_zero, sub_zero, hw_sum] using hsum_s (fun _ ↦ 1))
      exact ⟨w', hcard', hw'_nn, hw'_sum, fun i ↦
        (hw'_phi i).trans (by simpa only [hci i, mul_zero, sub_zero] using hsum_s (fun a ↦ Φ a i))⟩
private lemma exists_fin_convex_comb_vec {α : Type*} [Fintype α] {d : ℕ}
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1) (Φ : α → Fin d → ℝ) :
    ∃ (idx : Fin (d + 1) → α) (v : Fin (d + 1) → ℝ), (∀ k, 0 ≤ v k) ∧ (∑ k, v k = 1) ∧
      (∀ i : Fin d, ∑ k, v k * Φ (idx k) i = ∑ a : α, w a * Φ a i) := by
  classical
  have hne : Nonempty α := by
    by_contra h; rw [not_nonempty_iff] at h; simp [Finset.univ_eq_empty] at hw_sum
  obtain ⟨w', hcard', hw'_nn, hw'_sum, hw'_phi⟩ :=
    exists_support_le_convex_comb Φ _ w le_rfl hw_nn hw_sum
  let s : Finset α := Finset.univ.filter fun a : α ↦ w' a ≠ 0
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥s ≤ Fintype.card (Fin (d + 1)) by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hcard')
  let idx : Fin (d + 1) → α := fun k ↦
    if h : ∃ a : ↥s, e a = k then h.choose.1 else Classical.arbitrary α
  let v : Fin (d + 1) → ℝ := fun k ↦ if h : ∃ a : ↥s, e a = k then w' h.choose.1 else 0
  have hv_e : ∀ a : ↥s, v (e a) = w' a.1 := fun a ↦ by
    have hex : ∃ b : ↥s, e b = e a := ⟨a, rfl⟩
    simp only [v, hex, ↓reduceDIte, e.injective hex.choose_spec]
  have hidx_e : ∀ a : ↥s, idx (e a) = a.1 := fun a ↦ by
    have hex : ∃ b : ↥s, e b = e a := ⟨a, rfl⟩
    simp only [idx, hex, ↓reduceDIte, e.injective hex.choose_spec]
  have hsum_v : ∀ F : α → ℝ, (∑ k : Fin (d + 1), v k * F (idx k)) = ∑ a : α, w' a * F a :=
    fun F ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) fun k _ hk ↦ by
            have hnot : ¬∃ a : ↥s, e a = k :=
              fun ⟨a, ha⟩ ↦ hk (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
            simp only [v, hnot, ↓reduceDIte, zero_mul],
        Finset.sum_image fun a _ b _ hab ↦ e.injective hab]
      simp_rw [hv_e, hidx_e]; rw [Finset.sum_coe_sort s fun a ↦ w' a * F a]
      refine Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ ?_
      have hwa : w' a = 0 := by
        by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hwa, zero_mul]
  refine ⟨idx, v, fun k ↦ by dsimp only [v]; split_ifs; exacts [hw'_nn _, le_rfl], ?_,
    fun i ↦ (hsum_v (fun a ↦ Φ a i)).trans (hw'_phi i)⟩
  have h1 := hsum_v (fun _ ↦ 1); simp only [mul_one] at h1; exact h1.trans hw'_sum
end EntropyUtilities

/-! ### Explicit `entSum` Representations of Subchannel Rates -/
section SubchannelFormulas
section
variable {Q U X₁ X₂ Y Y₂ : Type*}
private lemma rvQ_mk (q : Q) (r : U × X₁ × X₂ × Y × Y₂) : rvQ (q, r) = q := rfl
private lemma rvU_mk (q : Q) (u : U) (r : X₁ × X₂ × Y × Y₂) : rvU (q, u, r) = u := rfl
private lemma rvX₂_mk (q : Q) (u : U) (x₁ : X₁) (x₂ : X₂) (r : Y × Y₂) :
    rvX₂ (q, u, x₁, x₂, r) = x₂ := rfl
private lemma rvY_mk (q : Q) (u : U) (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂) :
    rvY (q, u, x₁, x₂, y, y₂) = y := rfl
private lemma rvY₂_mk (q : Q) (u : U) (x₁ : X₁) (x₂ : X₂) (y : Y) (y₂ : Y₂) :
    rvY₂ (q, u, x₁, x₂, y, y₂) = y₂ := rfl
private def margDestReal [Fintype Y₂] (W : X₁ × X₂ → PMF (Y × Y₂)) (x₁ : X₁) (x₂ : X₂) (y : Y) :
    ℝ := ∑ y₂ : Y₂, (W (x₁, x₂) (y, y₂)).toReal
private def margUser2Real [Fintype Y] (W : X₁ × X₂ → PMF (Y × Y₂)) (x₁ : X₁) (x₂ : X₂) (y₂ : Y₂) :
    ℝ := ∑ y : Y, (W (x₁, x₂) (y, y₂)).toReal
private lemma margDestReal_nonneg [Fintype Y₂] (W : X₁ × X₂ → PMF (Y × Y₂)) (x₁ : X₁) (x₂ : X₂)
    (y : Y) : 0 ≤ margDestReal W x₁ x₂ y := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
private lemma margUser2Real_nonneg [Fintype Y] (W : X₁ × X₂ → PMF (Y × Y₂)) (x₁ : X₁) (x₂ : X₂)
    (y₂ : Y₂) : 0 ≤ margUser2Real W x₁ x₂ y₂ := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
private lemma sum_margDestReal [Fintype Y] [Fintype Y₂] (W : X₁ × X₂ → PMF (Y × Y₂)) (x₁ : X₁)
    (x₂ : X₂) : ∑ y : Y, margDestReal W x₁ x₂ y = 1 := by
  dsimp only [margDestReal]
  rw [← Fintype.sum_prod_type (f := fun z : Y × Y₂ ↦ (W (x₁, x₂) z).toReal)]; exact pmf_toReal_sum _
private lemma sum_margUser2Real [Fintype Y] [Fintype Y₂] (W : X₁ × X₂ → PMF (Y × Y₂)) (x₁ : X₁)
    (x₂ : X₂) : ∑ y₂ : Y₂, margUser2Real W x₁ x₂ y₂ = 1 := by
  dsimp only [margUser2Real]; rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type (f := fun z : Y × Y₂ ↦ (W (x₁, x₂) z).toReal)]; exact pmf_toReal_sum _
private lemma sum_eq_single_univ {α : Type*} [Fintype α] {f : α → ℝ} (a : α)
    (h : ∀ x : α, x ≠ a → f x = 0) : ∑ x : α, f x = f a :=
  Finset.sum_eq_single a (fun x _ hx ↦ h x hx) (fun ha ↦ False.elim (ha (Finset.mem_univ a)))
private lemma shannonEntropyRVReal_subchannel_eq_entSum {α : Type*} [Fintype α]
    [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂]
    [MeasurableSpace Y] [MeasurableSpace Y₂] [MeasurableSpace α] [MeasurableSingletonClass α]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : X₁ × X₂ → PMF (Y × Y₂))
    (f : Q × U × X₁ × X₂ × Y × Y₂ → α) (hf : Measurable f) :
    shannonEntropyRVReal f (subchannelJointMeasure pQX₂ pU pX₁ W) =
      entSum fun a : α ↦ (((subchannelJointPMF pQX₂ pU pX₁ W).map f) a).toReal := by
  rw [shannonEntropyRVReal_def, subchannelJointMeasure_def, PMF.toMeasure_map _ _ hf,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, entSum]
end
section SubchannelMaps
variable {Q U X₁ X₂ Y Y₂ : Type*}
  (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : X₁ × X₂ → PMF (Y × Y₂))
private lemma subchannelJointPMF_map_toReal [Fintype Q] [Fintype U] [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] {α : Type*} [DecidableEq α]
    (f : Q × U × X₁ × X₂ × Y × Y₂ → α) (a : α) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map f) a).toReal =
      ∑ q : Q, ∑ x₂ : X₂, (pQX₂ (q, x₂)).toReal *
        ∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal *
          ∑ y : Y, ∑ y₂ : Y₂,
            if a = f (q, u, x₁, x₂, y, y₂) then (W (x₁, x₂) (y, y₂)).toReal else 0 := by
  rw [subchannelJointPMF_def, PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
  rw [ENNReal.toReal_mul]; congr 1
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [ENNReal.toReal_mul]; congr 1
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_; rw [ENNReal.toReal_mul]; congr 1
  rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ ↦ by
      by_cases h : a = f (q, u, x₁, x₂, z.1, z.2)
      · simp [h, (W (x₁, x₂)).apply_ne_top]
      · simp [h], Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
  by_cases h : a = f (q, u, x₁, x₂, y, y₂) <;> simp [h]
private lemma map_QX₂_toReal [Finite Q] [Finite U] [Finite X₁] [Finite X₂] [Finite Y] [Finite Y₂]
    (qx₂ : Q × X₂) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ (rvQ ω, rvX₂ ω)) qx₂).toReal =
      (pQX₂ qx₂).toReal := by
  classical
  have _ := Fintype.ofFinite Q; have _ := Fintype.ofFinite U; have _ := Fintype.ofFinite X₁
  have _ := Fintype.ofFinite X₂; have _ := Fintype.ofFinite Y; have _ := Fintype.ofFinite Y₂
  rcases qx₂ with ⟨q, x₂⟩
  rw [subchannelJointPMF_map_toReal]; simp only [rvQ_mk, rvX₂_mk, Prod.mk.injEq]
  rw [sum_eq_single_univ q fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ x₂ fun _ h ↦ by simp [h.symm]]; simp only [and_self, ↓reduceIte]
  have hW : ∀ x₁ : X₁, (∑ y : Y, ∑ y₂ : Y₂, (W (x₁, x₂) (y, y₂)).toReal) = 1 := fun x₁ ↦ by
    rw [← Fintype.sum_prod_type (f := fun z : Y × Y₂ ↦ (W (x₁, x₂) z).toReal)]
    exact pmf_toReal_sum _
  simp_rw [hW, mul_one, pmf_toReal_sum, mul_one]; rw [pmf_toReal_sum, mul_one]
private lemma map_Y_toReal [Fintype Q] [Fintype U] [Fintype X₁] [Fintype X₂] [Finite Y]
    [Fintype Y₂] (y : Y) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map rvY) y).toReal =
      ∑ q : Q, ∑ x₂ : X₂, (pQX₂ (q, x₂)).toReal *
        ∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ x₂ y := by
  classical
  have _ := Fintype.ofFinite Y
  rw [subchannelJointPMF_map_toReal]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_))
  rw [sum_eq_single_univ y fun _ h ↦ by simp [rvY_mk, h.symm]]; simp [rvY_mk, margDestReal]
private lemma map_YX₂Q_toReal [Finite Q] [Fintype U] [Fintype X₁] [Finite X₂] [Finite Y]
    [Fintype Y₂] (y : Y) (x₂ : X₂) (q : Q) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ (rvY ω, rvX₂ ω, rvQ ω)) (y, x₂, q)).toReal =
      (pQX₂ (q, x₂)).toReal *
        ∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ x₂ y := by
  classical
  have _ := Fintype.ofFinite Q; have _ := Fintype.ofFinite X₂; have _ := Fintype.ofFinite Y
  rw [subchannelJointPMF_map_toReal]; simp only [rvQ_mk, rvX₂_mk, rvY_mk, Prod.mk.injEq]
  rw [sum_eq_single_univ q fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ x₂ fun _ h ↦ by simp [h.symm]]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_))
  rw [sum_eq_single_univ y fun _ h ↦ by simp [h.symm]]; simp [margDestReal]
private lemma map_Y₂X₂Q_toReal [Finite Q] [Fintype U] [Fintype X₁] [Finite X₂] [Fintype Y]
    [Finite Y₂] (y₂ : Y₂) (x₂ : X₂) (q : Q) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ (rvY₂ ω, rvX₂ ω, rvQ ω)) (y₂, x₂, q)).toReal =
      (pQX₂ (q, x₂)).toReal *
        ∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * margUser2Real W x₁ x₂ y₂ := by
  classical
  have _ := Fintype.ofFinite Q; have _ := Fintype.ofFinite X₂; have _ := Fintype.ofFinite Y₂
  rw [subchannelJointPMF_map_toReal]; simp only [rvQ_mk, rvX₂_mk, rvY₂_mk, Prod.mk.injEq]
  rw [sum_eq_single_univ q fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ x₂ fun _ h ↦ by simp [h.symm]]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ ?_)))
  rw [sum_eq_single_univ y₂ fun _ h ↦ by simp [h.symm]]; simp
private lemma map_UYX₂Q_toReal [Finite Q] [Finite U] [Fintype X₁] [Finite X₂] [Finite Y]
    [Fintype Y₂] (u : U) (y : Y) (x₂ : X₂) (q : Q) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ ((rvU ω, rvY ω), rvX₂ ω, rvQ ω))
        ((u, y), x₂, q)).toReal =
      (pQX₂ (q, x₂)).toReal * (pU q u).toReal *
        ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ x₂ y := by
  classical
  have _ := Fintype.ofFinite Q; have _ := Fintype.ofFinite U
  have _ := Fintype.ofFinite X₂; have _ := Fintype.ofFinite Y
  rw [subchannelJointPMF_map_toReal]; simp only [rvQ_mk, rvU_mk, rvX₂_mk, rvY_mk, Prod.mk.injEq]
  rw [sum_eq_single_univ q fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ x₂ fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ u fun _ h ↦ by simp [h.symm], mul_assoc]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ congrArg _ ?_))
  rw [sum_eq_single_univ y fun _ h ↦ by simp [h.symm]]; simp [margDestReal]
private lemma map_UY₂X₂Q_toReal [Finite Q] [Finite U] [Fintype X₁] [Finite X₂] [Fintype Y]
    [Finite Y₂] (u : U) (y₂ : Y₂) (x₂ : X₂) (q : Q) :
    (((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ ((rvU ω, rvY₂ ω), rvX₂ ω, rvQ ω))
        ((u, y₂), x₂, q)).toReal =
      (pQX₂ (q, x₂)).toReal * (pU q u).toReal *
        ∑ x₁ : X₁, (pX₁ u x₁).toReal * margUser2Real W x₁ x₂ y₂ := by
  classical
  have _ := Fintype.ofFinite Q; have _ := Fintype.ofFinite U
  have _ := Fintype.ofFinite X₂; have _ := Fintype.ofFinite Y₂
  rw [subchannelJointPMF_map_toReal]; simp only [rvQ_mk, rvU_mk, rvX₂_mk, rvY₂_mk, Prod.mk.injEq]
  rw [sum_eq_single_univ q fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ x₂ fun _ h ↦ by simp [h.symm],
    sum_eq_single_univ u fun _ h ↦ by simp [h.symm], mul_assoc]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ congrArg _
    (Finset.sum_congr rfl fun _ _ ↦ ?_)))
  rw [sum_eq_single_univ y₂ fun _ h ↦ by simp [h.symm]]; simp
private lemma subchannelCommonRate_eq_entSum [Fintype Q] [Fintype U] [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Y₂] :
    subchannelCommonRate pQX₂ pU pX₁ W =
      entSum (fun qx₂ : Q × X₂ ↦ (pQX₂ qx₂).toReal) +
      entSum (fun y : Y ↦ ∑ q : Q, ∑ x₂ : X₂, (pQX₂ (q, x₂)).toReal *
        ∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ x₂ y) -
      entSum (fun z : Y × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal *
        ∑ u : U, (pU z.2.2 u).toReal *
          ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ z.2.1 z.1) := by
  have hmQX₂ : Measurable (fun ω : Q × U × X₁ × X₂ × Y × Y₂ ↦ (rvQ ω, rvX₂ ω)) :=
    measurable_rvQ.prodMk measurable_rvX₂
  rw [subchannelCommonRate_def,
    toReal_mutualInfoRV_eq_add_sub_joint hmQX₂.aemeasurable measurable_rvY.aemeasurable,
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _ hmQX₂,
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _ measurable_rvY,
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _ (hmQX₂.prodMk measurable_rvY)]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun qx₂ _ ↦ by dsimp only; rw [map_QX₂_toReal]
    · exact Finset.sum_congr rfl fun y _ ↦ by dsimp only; rw [map_Y_toReal]
  · let e : Y × X₂ × Q ≃ (Q × X₂) × Y :=
      ⟨fun z ↦ ((z.2.2, z.2.1), z.1), fun z ↦ (z.2, z.1.2, z.1.1), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← entSum_comp_equiv e]
    refine Finset.sum_congr rfl fun ⟨y, x₂, q⟩ _ ↦ ?_
    have hmap : ((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ ((rvQ ω, rvX₂ ω), rvY ω))
        (e (y, x₂, q)) = ((subchannelJointPMF pQX₂ pU pX₁ W).map fun ω ↦ (rvY ω, rvX₂ ω, rvQ ω))
        (y, x₂, q) := by
      have hcomp : (fun ω : Q × U × X₁ × X₂ × Y × Y₂ ↦ ((rvQ ω, rvX₂ ω), rvY ω)) =
          e ∘ (fun ω ↦ (rvY ω, rvX₂ ω, rvQ ω)) := rfl
      rw [hcomp, ← PMF.map_comp, PMF.map_apply,
        tsum_eq_single (y, x₂, q) fun z hz ↦ by simp [e.injective.ne hz.symm]]; simp
    dsimp only [Function.comp_apply]; rw [hmap, map_YX₂Q_toReal]
private lemma subchannelSecrecyRate_eq_entSum [Fintype Q] [Fintype U] [Fintype X₁] [Fintype X₂]
    [Fintype Y] [Fintype Y₂] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂] :
    subchannelSecrecyRate pQX₂ pU pX₁ W =
      entSum (fun z : Y × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal *
        ∑ u : U, (pU z.2.2 u).toReal *
          ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ z.2.1 z.1) -
      entSum (fun z : (U × Y) × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal * (pU z.2.2 z.1.1).toReal *
        ∑ x₁ : X₁, (pX₁ z.1.1 x₁).toReal * margDestReal W x₁ z.2.1 z.1.2) -
      entSum (fun z : Y₂ × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal *
        ∑ u : U, (pU z.2.2 u).toReal *
          ∑ x₁ : X₁, (pX₁ u x₁).toReal * margUser2Real W x₁ z.2.1 z.1) +
      entSum (fun z : (U × Y₂) × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal * (pU z.2.2 z.1.1).toReal *
        ∑ x₁ : X₁, (pX₁ z.1.1 x₁).toReal * margUser2Real W x₁ z.2.1 z.1.2) := by
  have hmX₂Q : Measurable (fun ω : Q × U × X₁ × X₂ × Y × Y₂ ↦ (rvX₂ ω, rvQ ω)) :=
    measurable_rvX₂.prodMk measurable_rvQ
  rw [subchannelSecrecyRate_def,
    condMutualInfoRVReal_eq_joint measurable_rvU.aemeasurable measurable_rvY.aemeasurable
      hmX₂Q.aemeasurable,
    condMutualInfoRVReal_eq_joint measurable_rvU.aemeasurable measurable_rvY₂.aemeasurable
      hmX₂Q.aemeasurable,
    show ∀ a b c d e f : ℝ, (a + b - c - d) - (a + e - f - d) = b - c - e + f from
      fun _ _ _ _ _ _ ↦ by ring,
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _ (measurable_rvY.prodMk hmX₂Q),
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _
      ((measurable_rvU.prodMk measurable_rvY).prodMk hmX₂Q),
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _ (measurable_rvY₂.prodMk hmX₂Q),
    shannonEntropyRVReal_subchannel_eq_entSum pQX₂ pU pX₁ W _
      ((measurable_rvU.prodMk measurable_rvY₂).prodMk hmX₂Q)]
  congr 1
  · congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun ⟨_, _, _⟩ _ ↦ by dsimp only; rw [map_YX₂Q_toReal]
      · exact Finset.sum_congr rfl fun ⟨⟨_, _⟩, _, _⟩ _ ↦ by dsimp only; rw [map_UYX₂Q_toReal]
    · exact Finset.sum_congr rfl fun ⟨_, _, _⟩ _ ↦ by dsimp only; rw [map_Y₂X₂Q_toReal]
  · exact Finset.sum_congr rfl fun ⟨⟨_, _⟩, _, _⟩ _ ↦ by dsimp only; rw [map_UY₂X₂Q_toReal]
end SubchannelMaps
end SubchannelFormulas

/-! ### Conditional-Law Decomposition & Two-Stage Carathéodory Cardinality Reduction -/
section CardinalityReduction
section
variable {X₁ X₂ Z : Type*}
private def condJoint [Fintype X₁] (K : X₁ → X₂ → Z → ℝ) (r : X₂ → ℝ) (px₁ : X₁ → ℝ)
    (z : Z × X₂) : ℝ := r z.2 * ∑ x₁ : X₁, px₁ x₁ * K x₁ z.2 z.1
private lemma condJoint_nonneg [Fintype X₁] {K : X₁ → X₂ → Z → ℝ} (hK : ∀ x₁ x₂ z, 0 ≤ K x₁ x₂ z)
    {r : X₂ → ℝ} {px₁ : X₁ → ℝ} (hr : ∀ x₂, 0 ≤ r x₂) (hpx : ∀ x₁, 0 ≤ px₁ x₁) (z : Z × X₂) :
    0 ≤ condJoint K r px₁ z :=
  mul_nonneg (hr z.2) (Finset.sum_nonneg fun x₁ _ ↦ mul_nonneg (hpx x₁) (hK _ _ _))
private lemma sum_condJoint [Fintype X₁] [Fintype X₂] [Fintype Z] {K : X₁ → X₂ → Z → ℝ}
    (hK : ∀ x₁ x₂, ∑ z : Z, K x₁ x₂ z = 1) {r : X₂ → ℝ} {px₁ : X₁ → ℝ} (hr : ∑ x₂, r x₂ = 1)
    (hpx : ∑ x₁, px₁ x₁ = 1) : ∑ z : Z × X₂, condJoint K r px₁ z = 1 := by
  simp only [condJoint, Fintype.sum_prod_type]; rw [Finset.sum_comm]
  have h1 : ∀ x₂ : X₂, (∑ z : Z, r x₂ * ∑ x₁ : X₁, px₁ x₁ * K x₁ x₂ z) = r x₂ := fun x₂ ↦ by
    rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum, hK, mul_one, hpx, mul_one]
  simp_rw [h1, hr]
end
private lemma entSum_ZX₂Q_decomp {Q U X₁ X₂ Z : Type*} [Fintype Q] [Fintype U] [Fintype X₁]
    [Fintype X₂] [Fintype Z] {K : X₁ → X₂ → Z → ℝ} (hK_nn : ∀ x₁ x₂ z, 0 ≤ K x₁ x₂ z)
    (hK_sum : ∀ x₁ x₂, ∑ z : Z, K x₁ x₂ z = 1) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (pX₁ : U → PMF X₁) (wQ : Q → ℝ) (hwQ_nn : ∀ q, 0 ≤ wQ q) (rX₂ : Q → X₂ → ℝ)
    (hr_nn : ∀ q x₂, 0 ≤ rX₂ q x₂) (hr_sum : ∀ q, ∑ x₂, rX₂ q x₂ = 1)
    (hfac : ∀ q x₂, (pQX₂ (q, x₂)).toReal = wQ q * rX₂ q x₂) :
    let px₁Q : Q → X₁ → ℝ := fun q x₁ ↦ ∑ u : U, (pU q u).toReal * (pX₁ u x₁).toReal
    entSum (fun z : Z × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal *
      ∑ u : U, (pU z.2.2 u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * K x₁ z.2.1 z.1) =
      entSum wQ + ∑ q : Q, wQ q * entSum (condJoint K (rX₂ q) (px₁Q q)) ∧
    entSum (fun z : (U × Z) × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal * (pU z.2.2 z.1.1).toReal *
      ∑ x₁ : X₁, (pX₁ z.1.1 x₁).toReal * K x₁ z.2.1 z.1.2) =
      entSum wQ + ∑ q : Q, wQ q * (entSum (fun u ↦ (pU q u).toReal) +
        ∑ u : U, (pU q u).toReal *
          entSum (condJoint K (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal))) := by
  intro px₁Q
  have hpx_nn : ∀ q x₁, 0 ≤ px₁Q q x₁ := fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpx_sum : ∀ q, ∑ x₁ : X₁, px₁Q q x₁ = 1 := fun q ↦ by
    simp only [px₁Q]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, pmf_toReal_sum, mul_one]; exact pmf_toReal_sum (pU q)
  have hmix : ∀ q x₂ z, (∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * K x₁ x₂ z) =
      ∑ x₁ : X₁, px₁Q q x₁ * K x₁ x₂ z := fun _ _ _ ↦ by
    simp only [px₁Q, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
  refine ⟨?_, ?_⟩
  · let e : Q × (Z × X₂) ≃ Z × X₂ × Q :=
      ⟨fun z ↦ (z.2.1, z.2.2, z.1), fun z ↦ (z.2.2, (z.1, z.2.1)), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← entSum_comp_equiv e, show ((fun z : Z × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal *
        ∑ u : U, (pU z.2.2 u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * K x₁ z.2.1 z.1) ∘ e) =
        fun z : Q × (Z × X₂) ↦ wQ z.1 * condJoint K (rX₂ z.1) (px₁Q z.1) z.2 from
          funext fun ⟨_, _, _⟩ ↦ by
            simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hfac, hmix, condJoint, mul_assoc],
      entSum_mul_prod wQ hwQ_nn _ (fun q z ↦ condJoint_nonneg hK_nn (hr_nn q) (hpx_nn q) z)
        (fun q ↦ sum_condJoint hK_sum (hr_sum q) (hpx_sum q))]
  · let e : Q × (U × (Z × X₂)) ≃ (U × Z) × X₂ × Q :=
      ⟨fun z ↦ ((z.2.1, z.2.2.1), z.2.2.2, z.1),
       fun z ↦ (z.2.2, (z.1.1, (z.1.2, z.2.1))), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← entSum_comp_equiv e]
    let g : Q → U × (Z × X₂) → ℝ := fun q z ↦
      (pU q z.1).toReal * condJoint K (rX₂ q) (fun x₁ ↦ (pX₁ z.1 x₁).toReal) z.2
    rw [show ((fun z : (U × Z) × X₂ × Q ↦ (pQX₂ (z.2.2, z.2.1)).toReal * (pU z.2.2 z.1.1).toReal *
        ∑ x₁ : X₁, (pX₁ z.1.1 x₁).toReal * K x₁ z.2.1 z.1.2) ∘ e) =
        fun z : Q × (U × (Z × X₂)) ↦ wQ z.1 * g z.1 z.2 from funext fun ⟨_, _, _, _⟩ ↦ by
          simp only [Function.comp_apply, e, Equiv.coe_fn_mk, g, condJoint, hfac]; ring,
      entSum_mul_prod wQ hwQ_nn g (fun q ⟨_, z⟩ ↦ mul_nonneg ENNReal.toReal_nonneg
        (condJoint_nonneg hK_nn (hr_nn q) (fun _ ↦ ENNReal.toReal_nonneg) z)) fun q ↦ by
          rw [Fintype.sum_prod_type]
          have hg_u : ∀ u : U, (∑ z : Z × X₂, g q (u, z)) = (pU q u).toReal := fun u ↦ by
            simp only [g, ← Finset.mul_sum, sum_condJoint hK_sum (hr_sum q) (pmf_toReal_sum _),
              mul_one]
          simp_rw [hg_u]; exact pmf_toReal_sum (pU q)]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [entSum_mul_prod (fun u ↦ (pU q u).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (fun u z ↦ condJoint K (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal) z)
      (fun _ z ↦ condJoint_nonneg hK_nn (hr_nn q) (fun _ ↦ ENNReal.toReal_nonneg) z)
      (fun _ ↦ sum_condJoint hK_sum (hr_sum q) (pmf_toReal_sum _))]
private lemma subchannelRates_linear_decomp {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype U]
    [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : X₁ × X₂ → PMF (Y × Y₂))
    (wQ : Q → ℝ) (hwQ_nn : ∀ q, 0 ≤ wQ q) (rX₂ : Q → X₂ → ℝ) (hr_nn : ∀ q x₂, 0 ≤ rX₂ q x₂)
    (hr_sum : ∀ q, ∑ x₂, rX₂ q x₂ = 1) (hfac : ∀ q x₂, (pQX₂ (q, x₂)).toReal = wQ q * rX₂ q x₂) :
    let px₁Q : Q → X₁ → ℝ := fun q x₁ ↦ ∑ u : U, (pU q u).toReal * (pX₁ u x₁).toReal
    subchannelCommonRate pQX₂ pU pX₁ W =
      entSum (fun y : Y ↦ ∑ q : Q, wQ q *
        ∑ x₂ : X₂, condJoint (margDestReal W) (rX₂ q) (px₁Q q) (y, x₂)) +
      ∑ q : Q, wQ q * (entSum (rX₂ q) - entSum (condJoint (margDestReal W) (rX₂ q) (px₁Q q))) ∧
    subchannelSecrecyRate pQX₂ pU pX₁ W =
      ∑ q : Q, wQ q * ((entSum (condJoint (margDestReal W) (rX₂ q) (px₁Q q)) -
          entSum (condJoint (margUser2Real W) (rX₂ q) (px₁Q q))) -
        ∑ u : U, (pU q u).toReal *
          (entSum (condJoint (margDestReal W) (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal)) -
           entSum (condJoint (margUser2Real W) (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal)))) := by
  intro px₁Q
  have hY_d := entSum_ZX₂Q_decomp (margDestReal_nonneg W) (sum_margDestReal W)
    pQX₂ pU pX₁ wQ hwQ_nn rX₂ hr_nn hr_sum hfac
  have hY₂_d := entSum_ZX₂Q_decomp (margUser2Real_nonneg W) (sum_margUser2Real W)
    pQX₂ pU pX₁ wQ hwQ_nn rX₂ hr_nn hr_sum hfac
  refine ⟨?_, ?_⟩
  · have hQX₂ : entSum (fun qx₂ : Q × X₂ ↦ (pQX₂ qx₂).toReal) =
        entSum wQ + ∑ q : Q, wQ q * entSum (rX₂ q) := by
      rw [show (fun qx₂ : Q × X₂ ↦ (pQX₂ qx₂).toReal) = fun z ↦ wQ z.1 * rX₂ z.1 z.2 from
        funext fun ⟨q, x₂⟩ ↦ hfac q x₂, entSum_mul_prod wQ hwQ_nn rX₂ hr_nn hr_sum]
    have hY : entSum (fun y : Y ↦ ∑ q : Q, ∑ x₂ : X₂, (pQX₂ (q, x₂)).toReal *
        ∑ u : U, (pU q u).toReal * ∑ x₁ : X₁, (pX₁ u x₁).toReal * margDestReal W x₁ x₂ y) =
        entSum (fun y : Y ↦ ∑ q : Q, wQ q *
          ∑ x₂ : X₂, condJoint (margDestReal W) (rX₂ q) (px₁Q q) (y, x₂)) := by
      congr 1; funext y; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      simp only [condJoint, px₁Q, hfac, mul_assoc]; congr 2
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    rw [subchannelCommonRate_eq_entSum, hQX₂, hY, hY_d.1]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  · rw [subchannelSecrecyRate_eq_entSum, hY_d.1, hY_d.2, hY₂_d.1, hY₂_d.2]; dsimp only [px₁Q]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
private lemma exists_condFactor_pQX₂ {Q X₂ : Type*} [Fintype Q] [Fintype X₂] [Nonempty X₂]
    (pQX₂ : PMF (Q × X₂)) :
    ∃ (wQ : Q → ℝ) (rX₂ : Q → X₂ → ℝ), (∀ q, 0 ≤ wQ q) ∧ (∑ q : Q, wQ q = 1) ∧
      (∀ q x₂, 0 ≤ rX₂ q x₂) ∧ (∀ q, ∑ x₂ : X₂, rX₂ q x₂ = 1) ∧
      (∀ q x₂, (pQX₂ (q, x₂)).toReal = wQ q * rX₂ q x₂) := by
  classical
  let wQ : Q → ℝ := fun q ↦ ∑ x₂ : X₂, (pQX₂ (q, x₂)).toReal
  let rX₂ : Q → X₂ → ℝ := fun q x₂ ↦
    if wQ q = 0 then (if x₂ = Classical.arbitrary X₂ then 1 else 0)
    else (pQX₂ (q, x₂)).toReal / wQ q
  have hwQ_nn : ∀ q, 0 ≤ wQ q := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  refine ⟨wQ, rX₂, hwQ_nn, by
      dsimp only [wQ]; rw [← Fintype.sum_prod_type (f := fun z : Q × X₂ ↦ (pQX₂ z).toReal)]
      exact pmf_toReal_sum pQX₂,
    fun q x₂ ↦ by
      dsimp only [rX₂]; split_ifs
      · exact zero_le_one
      · exact le_rfl
      · exact div_nonneg ENNReal.toReal_nonneg (hwQ_nn q),
    fun q ↦ by
      dsimp only [rX₂]; by_cases hq : wQ q = 0; · simp [hq]
      simp only [hq, ↓reduceIte, ← Finset.sum_div]; exact div_self hq,
    fun q x₂ ↦ by
      dsimp only [rX₂]; by_cases hq : wQ q = 0
      · simp [hq, (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp hq x₂
          (Finset.mem_univ _)]
      · simp only [hq, ↓reduceIte, mul_div_cancel₀ _ hq]⟩

universe u in
private abbrev BoundQ (Y : Type u) [Fintype Y] : Type u := ULift.{u} (Fin (Fintype.card Y + 3))
universe u in
private abbrev BoundU (X₁ Y : Type u) [Fintype X₁] [Fintype Y] : Type u :=
  ULift.{u} (Fin (Fintype.card Y + 3) × Fin (Fintype.card X₁ + 2))
section TwoStageReduction
universe u
variable {U X₁ X₂ Y Y₂ : Type u} [Fintype U] [Fintype X₂] [Nonempty X₂] [Fintype Y]
  [Fintype Y₂] [MeasurableSpace U] [MeasurableSingletonClass U] [MeasurableSpace X₁]
  [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
private lemma subchannel_reduce_Q [Finite X₁] {Q : Type u} [Fintype Q] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : X₁ × X₂ → PMF (Y × Y₂)) :
    let _ : MeasurableSpace (BoundQ Y) := ⊤
    let _ : MeasurableSingletonClass (BoundQ Y) := ⟨fun _ ↦ trivial⟩
    ∃ (pQX₂' : PMF (BoundQ Y × X₂)) (pU' : BoundQ Y → PMF U),
      subchannelCommonRate pQX₂' pU' pX₁ W = subchannelCommonRate pQX₂ pU pX₁ W ∧
      subchannelSecrecyRate pQX₂' pU' pX₁ W = subchannelSecrecyRate pQX₂ pU pX₁ W := by
  have _ : Fintype X₁ := Fintype.ofFinite X₁
  let _ : MeasurableSpace (BoundQ Y) := ⊤
  let _ : MeasurableSingletonClass (BoundQ Y) := ⟨fun _ ↦ trivial⟩
  obtain ⟨wQ, rX₂, hwQ_nn, hwQ_sum, hr_nn, hr_sum, hfac⟩ := exists_condFactor_pQX₂ pQX₂
  let px₁Q : Q → X₁ → ℝ := fun q x₁ ↦ ∑ u : U, (pU q u).toReal * (pX₁ u x₁).toReal
  let f1 : Q → Y → ℝ := fun q y ↦ ∑ x₂ : X₂, condJoint (margDestReal W) (rX₂ q) (px₁Q q) (y, x₂)
  let f2 : Q → ℝ := fun q ↦ entSum (rX₂ q) - entSum (condJoint (margDestReal W) (rX₂ q) (px₁Q q))
  let f3 : Q → ℝ := fun q ↦ (entSum (condJoint (margDestReal W) (rX₂ q) (px₁Q q)) -
      entSum (condJoint (margUser2Real W) (rX₂ q) (px₁Q q))) - ∑ u : U, (pU q u).toReal *
        (entSum (condJoint (margDestReal W) (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal)) -
         entSum (condJoint (margUser2Real W) (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal)))
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let Φ : Q → Fin (Fintype.card Y + 2) → ℝ := fun q ↦
    Fin.snoc (Fin.snoc (fun i : Fin (Fintype.card Y) ↦ f1 q (eY.symm i)) (f2 q)) (f3 q)
  obtain ⟨idx, v, hv_nn, hv_sum, hv_eq⟩ := exists_fin_convex_comb_vec wQ hwQ_nn hwQ_sum Φ
  let pQX₂' : PMF (BoundQ Y × X₂) :=
    PMF.ofFintype (fun z ↦ ENNReal.ofReal (v z.1.down * rX₂ (idx z.1.down) z.2)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ mul_nonneg (hv_nn _) (hr_nn _ _),
        Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, hr_sum, mul_one]
      have hv_u : (∑ q : BoundQ Y, v q.down) = ∑ k, v k := Equiv.ulift.sum_comp v
      rw [hv_u, hv_sum, ENNReal.ofReal_one])
  have hfac' : ∀ (q : BoundQ Y) (x₂ : X₂), (pQX₂' (q, x₂)).toReal =
    v q.down * rX₂ (idx q.down) x₂ :=
    fun _ _ ↦ by rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (mul_nonneg (hv_nn _) (hr_nn _ _))]
  have hdecomp := subchannelRates_linear_decomp pQX₂ pU pX₁ W wQ hwQ_nn rX₂ hr_nn hr_sum hfac
  have hdecomp' := subchannelRates_linear_decomp pQX₂' (fun q ↦ pU (idx q.down)) pX₁ W
    (fun q ↦ v q.down) (fun q ↦ hv_nn q.down) (fun q ↦ rX₂ (idx q.down))
    (fun q x₂ ↦ hr_nn (idx q.down) x₂) (fun q ↦ hr_sum (idx q.down)) hfac'
  refine ⟨pQX₂', fun q ↦ pU (idx q.down), ?_, ?_⟩
  · rw [hdecomp'.1, hdecomp.1]; congr 1
    · congr 1; funext y
      exact (Equiv.ulift.sum_comp (fun k ↦ v k * f1 (idx k) y)).trans
        (by simpa only [Φ, Fin.snoc_castSucc, Equiv.symm_apply_apply] using
          hv_eq (eY y).castSucc.castSucc)
    · exact (Equiv.ulift.sum_comp (fun k ↦ v k * f2 (idx k))).trans
        (by simpa only [Φ, Fin.snoc_castSucc, Fin.snoc_last] using
          hv_eq (Fin.last (Fintype.card Y)).castSucc)
  · rw [hdecomp'.2, hdecomp.2]
    exact (Equiv.ulift.sum_comp (fun k ↦ v k * f3 (idx k))).trans
      (by simpa only [Φ, Fin.snoc_last] using hv_eq (Fin.last (Fintype.card Y + 1)))
private lemma subchannel_reduce_U [Fintype X₁] (pQX₂ : PMF (BoundQ Y × X₂)) (pU : BoundQ Y → PMF U)
    (pX₁ : U → PMF X₁) (W : X₁ × X₂ → PMF (Y × Y₂)) :
    let _ : MeasurableSpace (BoundQ Y) := ⊤
    let _ : MeasurableSingletonClass (BoundQ Y) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (BoundU X₁ Y) := ⊤
    let _ : MeasurableSingletonClass (BoundU X₁ Y) := ⟨fun _ ↦ trivial⟩
    ∃ (pU' : BoundQ Y → PMF (BoundU X₁ Y)) (pX₁' : BoundU X₁ Y → PMF X₁),
      subchannelCommonRate pQX₂ pU' pX₁' W = subchannelCommonRate pQX₂ pU pX₁ W ∧
      subchannelSecrecyRate pQX₂ pU' pX₁' W = subchannelSecrecyRate pQX₂ pU pX₁ W := by
  classical
  let _ : MeasurableSpace (BoundQ Y) := ⊤
  let _ : MeasurableSingletonClass (BoundQ Y) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (BoundU X₁ Y) := ⊤
  let _ : MeasurableSingletonClass (BoundU X₁ Y) := ⟨fun _ ↦ trivial⟩
  obtain ⟨wQ, rX₂, hwQ_nn, _, hr_nn, hr_sum, hfac⟩ := exists_condFactor_pQX₂ pQX₂
  let eX₁ : X₁ ≃ Fin (Fintype.card X₁) := Fintype.equivFin X₁
  let Ψ : Fin (Fintype.card Y + 3) → U → Fin (Fintype.card X₁ + 1) → ℝ := fun k u ↦
    Fin.snoc (fun i : Fin (Fintype.card X₁) ↦ (pX₁ u (eX₁.symm i)).toReal)
      (entSum (condJoint (margDestReal W) (rX₂ ⟨k⟩) (fun x₁ ↦ (pX₁ u x₁).toReal)) -
       entSum (condJoint (margUser2Real W) (rX₂ ⟨k⟩) (fun x₁ ↦ (pX₁ u x₁).toReal)))
  choose uIdx vU hvU_nn hvU_sum hvU_eq using fun k : Fin (Fintype.card Y + 3) ↦
    exists_fin_convex_comb_vec (fun u ↦ (pU ⟨k⟩ u).toReal)
      (fun _ ↦ ENNReal.toReal_nonneg) (pmf_toReal_sum (pU ⟨k⟩)) (Ψ k)
  let pU_fin : Fin (Fintype.card Y + 3) → PMF (Fin (Fintype.card X₁ + 2)) := fun k ↦
    PMF.ofFintype (fun m ↦ ENNReal.ofReal (vU k m))
      (by rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hvU_nn k m, hvU_sum k, ENNReal.ofReal_one])
  let pU' : BoundQ Y → PMF (BoundU X₁ Y) := fun q ↦ (pU_fin q.down).map fun m ↦ ULift.up (q.down, m)
  let pX₁' : BoundU X₁ Y → PMF X₁ := fun u ↦ pX₁ (uIdx u.down.1 u.down.2)
  have hsum_pU' : ∀ (q : BoundQ Y) (F : BoundU X₁ Y → ℝ),
      (∑ u : BoundU X₁ Y, (pU' q u).toReal * F u) =
        ∑ m : Fin (Fintype.card X₁ + 2), vU q.down m * F ⟨(q.down, m)⟩ := fun q F ↦ by
    have hval : ∀ u : BoundU X₁ Y, (pU' q u).toReal =
        if u.down.1 = q.down then vU q.down u.down.2 else 0 := fun ⟨⟨k', m⟩⟩ ↦ by
      simp only [pU', PMF.map_apply, tsum_fintype]
      by_cases hk : k' = q.down
      · subst hk; rw [Finset.sum_eq_single m (fun _ _ h ↦ by simp [h.symm])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [pU_fin, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hvU_nn _ _)]
      · simp only [ULift.up.injEq, Prod.mk.injEq, hk, false_and, ↓reduceIte,
          Finset.sum_const_zero, ENNReal.toReal_zero]
    rw [← Equiv.ulift.symm.sum_comp (fun u : BoundU X₁ Y ↦ (pU' q u).toReal * F u),
      Fintype.sum_prod_type, sum_eq_single_univ q.down fun k' hne ↦ Finset.sum_eq_zero fun m _ ↦ by
        change (pU' q ⟨(k', m)⟩).toReal * F ⟨(k', m)⟩ = 0; rw [hval]; simp [hne]]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change (pU' q ⟨(q.down, m)⟩).toReal * F ⟨(q.down, m)⟩ = vU q.down m * F ⟨(q.down, m)⟩
    rw [hval]; simp
  have hpx_fun : ∀ q : BoundQ Y,
      (fun x₁ : X₁ ↦ ∑ u : BoundU X₁ Y, (pU' q u).toReal * (pX₁' u x₁).toReal) =
        fun x₁ : X₁ ↦ ∑ u : U, (pU q u).toReal * (pX₁ u x₁).toReal := fun q ↦ funext fun x₁ ↦ by
    rw [hsum_pU' q (fun u ↦ (pX₁' u x₁).toReal)]
    simpa only [Ψ, Fin.snoc_castSucc, Equiv.symm_apply_apply, pX₁'] using
      hvU_eq q.down (eX₁ x₁).castSucc
  have hdiff_eq : ∀ q : BoundQ Y,
      (∑ u : BoundU X₁ Y, (pU' q u).toReal *
        (entSum (condJoint (margDestReal W) (rX₂ q) (fun x₁ ↦ (pX₁' u x₁).toReal)) -
         entSum (condJoint (margUser2Real W) (rX₂ q) (fun x₁ ↦ (pX₁' u x₁).toReal)))) =
      ∑ u : U, (pU q u).toReal *
        (entSum (condJoint (margDestReal W) (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal)) -
         entSum (condJoint (margUser2Real W) (rX₂ q) (fun x₁ ↦ (pX₁ u x₁).toReal))) := fun q ↦ by
    rw [hsum_pU' q (fun u ↦
      entSum (condJoint (margDestReal W) (rX₂ q) (fun x₁ ↦ (pX₁' u x₁).toReal)) -
      entSum (condJoint (margUser2Real W) (rX₂ q) (fun x₁ ↦ (pX₁' u x₁).toReal)))]
    simpa only [Ψ, Fin.snoc_last, pX₁'] using hvU_eq q.down (Fin.last (Fintype.card X₁))
  have hdecomp := subchannelRates_linear_decomp pQX₂ pU pX₁ W wQ hwQ_nn rX₂ hr_nn hr_sum hfac
  have hdecomp' := subchannelRates_linear_decomp pQX₂ pU' pX₁' W wQ hwQ_nn rX₂ hr_nn hr_sum hfac
  exact ⟨pU', pX₁', by rw [hdecomp'.1, hdecomp.1]; simp_rw [hpx_fun],
    by rw [hdecomp'.2, hdecomp.2]; simp_rw [hpx_fun, hdiff_eq]⟩
end TwoStageReduction
end CardinalityReduction

/-! ### Continuity on Compact Products of Probability Simplices & Closedness -/
section ContinuityAndClosedness
private abbrev SubchannelParam (Q U X₁ X₂ : Type*) [Fintype Q] [Fintype U]
    [Fintype X₁] [Fintype X₂] :=
  ↥(probSimplex (Q × X₂)) × (Q → ↥(probSimplex U)) × (U → ↥(probSimplex X₁))
private lemma continuous_entSum {Θ α : Type*} [TopologicalSpace Θ] [Fintype α]
    (f : α → Θ → ℝ) (hf : ∀ a, Continuous (f a)) : Continuous fun θ : Θ ↦ entSum (fun a ↦ f a θ) :=
  continuous_finset_sum' _ _ fun a _ ↦ Real.continuous_negMulLog.comp (hf a)
private lemma continuous_subchannelRates {Q U X₁ X₂ Y Y₂ : Type*} [Fintype Q] [Fintype U]
    [Fintype X₁] [Fintype X₂] [Fintype Y] [Fintype Y₂] [MeasurableSpace Q]
    [MeasurableSingletonClass Q] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₂] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [MeasurableSpace Y₂] [MeasurableSingletonClass Y₂]
    (W : X₁ × X₂ → PMF (Y × Y₂)) :
    Continuous (fun θ : SubchannelParam Q U X₁ X₂ ↦
      (subchannelCommonRate (pmfOfSimplex θ.1) (fun q ↦ pmfOfSimplex (θ.2.1 q))
         (fun u ↦ pmfOfSimplex (θ.2.2 u)) W,
       subchannelSecrecyRate (pmfOfSimplex θ.1) (fun q ↦ pmfOfSimplex (θ.2.1 q))
         (fun u ↦ pmfOfSimplex (θ.2.2 u)) W)) := by
  have hcQX₂ : ∀ qx₂ : Q × X₂, Continuous fun θ : SubchannelParam Q U X₁ X₂ ↦ θ.1.1 qx₂ :=
    fun qx₂ ↦ (continuous_apply qx₂).comp (continuous_subtype_val.comp continuous_fst)
  have hcU : ∀ (q : Q) (u : U), Continuous fun θ : SubchannelParam Q U X₁ X₂ ↦ (θ.2.1 q).1 u :=
    fun q u ↦ (continuous_apply u).comp
      (continuous_subtype_val.comp ((continuous_apply q).comp (continuous_fst.comp continuous_snd)))
  have hcX₁ : ∀ (u : U) (x₁ : X₁), Continuous fun θ : SubchannelParam Q U X₁ X₂ ↦ (θ.2.2 u).1 x₁ :=
    fun u x₁ ↦ (continuous_apply x₁).comp
      (continuous_subtype_val.comp ((continuous_apply u).comp (continuous_snd.comp continuous_snd)))
  have hc_ku : ∀ (K : X₁ → ℝ) (u : U),
      Continuous fun θ : SubchannelParam Q U X₁ X₂ ↦ ∑ x₁ : X₁, (θ.2.2 u).1 x₁ * K x₁ :=
    fun _ u ↦ continuous_finset_sum' _ _ fun x₁ _ ↦ (hcX₁ u x₁).mul continuous_const
  have hc_kq : ∀ (K : X₁ → ℝ) (q : Q), Continuous fun θ : SubchannelParam Q U X₁ X₂ ↦
      ∑ u : U, (θ.2.1 q).1 u * ∑ x₁ : X₁, (θ.2.2 u).1 x₁ * K x₁ :=
    fun K q ↦ continuous_finset_sum' _ _ fun u _ ↦ (hcU q u).mul (hc_ku K u)
  refine Continuous.prodMk ?_ ?_
  · simp_rw [subchannelCommonRate_eq_entSum, pmfOfSimplex_toReal]
    exact ((continuous_entSum _ hcQX₂).add (continuous_entSum _ fun y : Y ↦
      continuous_finset_sum' _ _ fun q _ ↦ continuous_finset_sum' _ _ fun x₂ _ ↦
        (hcQX₂ (q, x₂)).mul (hc_kq (fun x₁ ↦ margDestReal W x₁ x₂ y) q))).sub
      (continuous_entSum _ fun z : Y × X₂ × Q ↦
        (hcQX₂ (z.2.2, z.2.1)).mul (hc_kq (fun x₁ ↦ margDestReal W x₁ z.2.1 z.1) z.2.2))
  · simp_rw [subchannelSecrecyRate_eq_entSum, pmfOfSimplex_toReal]
    exact (((continuous_entSum _ fun z : Y × X₂ × Q ↦
      (hcQX₂ (z.2.2, z.2.1)).mul (hc_kq (fun x₁ ↦ margDestReal W x₁ z.2.1 z.1) z.2.2)).sub
      (continuous_entSum _ fun z : (U × Y) × X₂ × Q ↦
        ((hcQX₂ (z.2.2, z.2.1)).mul (hcU z.2.2 z.1.1)).mul
          (hc_ku (fun x₁ ↦ margDestReal W x₁ z.2.1 z.1.2) z.1.1))).sub
      (continuous_entSum _ fun z : Y₂ × X₂ × Q ↦
        (hcQX₂ (z.2.2, z.2.1)).mul (hc_kq (fun x₁ ↦ margUser2Real W x₁ z.2.1 z.1) z.2.2))).add
      (continuous_entSum _ fun z : (U × Y₂) × X₂ × Q ↦
        ((hcQX₂ (z.2.2, z.2.1)).mul (hcU z.2.2 z.1.1)).mul
          (hc_ku (fun x₁ ↦ margUser2Real W x₁ z.2.1 z.1.2) z.1.1))
private lemma isClosed_downward_nonneg_of_isCompact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsClosed {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ p ∈ K, R.1 ≤ p.1 ∧ R.2 ≤ p.2} := by
  refine IsSeqClosed.isClosed fun u R hu hlim ↦ ?_
  choose p hpK hp1 hp2 using fun n ↦ (hu n).2.2
  obtain ⟨p₀, hp₀K, φ, hφ, hp_lim⟩ := hK.isSeqCompact hpK
  have hu_sub : Tendsto (u ∘ φ) atTop (𝓝 R) := hlim.comp hφ.tendsto_atTop
  exact ⟨ge_of_tendsto (continuous_fst.continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun n ↦ (hu n).1),
    ge_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim)
      (Filter.Eventually.of_forall fun n ↦ (hu n).2.1), p₀, hp₀K,
    le_of_tendsto_of_tendsto' (continuous_fst.continuousAt.tendsto.comp hu_sub)
      (continuous_fst.continuousAt.tendsto.comp hp_lim) (fun n ↦ hp1 (φ n)),
    le_of_tendsto_of_tendsto' (continuous_snd.continuousAt.tendsto.comp hu_sub)
      (continuous_snd.continuousAt.tendsto.comp hp_lim) (fun n ↦ hp2 (φ n))⟩

universe u in
/-- **Closedness of the Parallel CMAC-CM Secrecy Capacity Region** (**Theorem 1**, Eq. 3):
for finite subchannel alphabets, `parallelSecrecyCapacityRegion W` is a closed subset of `ℝ × ℝ`.
Proved under standard Lean axioms by two-stage Carathéodory cardinality reduction on `(Q_j, U_j)`
and compactness of the continuous image of products of probability simplices. -/
theorem isClosed_parallelSecrecyCapacityRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Finite (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j))) :
    IsClosed (parallelSecrecyCapacityRegion W) := by
  classical
  have _ : ∀ j, Fintype (X₁ j) := fun j ↦ Fintype.ofFinite (X₁ j)
  by_cases hne : ∀ j : Fin L, Nonempty (X₁ j) ∧ Nonempty (X₂ j)
  · have _ : ∀ j, Nonempty (X₂ j) := fun j ↦ (hne j).2
    let _ : ∀ j, MeasurableSpace (BoundQ (Y j)) := fun _ ↦ ⊤
    let _ : ∀ j, MeasurableSingletonClass (BoundQ (Y j)) := fun _ ↦ ⟨fun _ ↦ trivial⟩
    let _ : ∀ j, MeasurableSpace (BoundU (X₁ j) (Y j)) := fun _ ↦ ⊤
    let _ : ∀ j, MeasurableSingletonClass (BoundU (X₁ j) (Y j)) := fun _ ↦ ⟨fun _ ↦ trivial⟩
    let Θ := ∀ j : Fin L, SubchannelParam (BoundQ (Y j)) (BoundU (X₁ j) (Y j)) (X₁ j) (X₂ j)
    have hcomp_simp : ∀ {α : Type u} [Fintype α], CompactSpace ↥(probSimplex α) :=
      fun {α _} ↦ isCompact_iff_compactSpace.mp (isCompact_probSimplex α)
    have _ : CompactSpace Θ := by
      have _ : ∀ j, CompactSpace (SubchannelParam (BoundQ (Y j)) (BoundU (X₁ j) (Y j))
          (X₁ j) (X₂ j)) := fun j ↦ by
        have _ : CompactSpace ↥(probSimplex (BoundQ (Y j) × X₂ j)) := hcomp_simp
        have _ : CompactSpace ↥(probSimplex (BoundU (X₁ j) (Y j))) := hcomp_simp
        have _ : CompactSpace ↥(probSimplex (X₁ j)) := hcomp_simp; infer_instance
      infer_instance
    let Φj (j : Fin L) (θ : SubchannelParam (BoundQ (Y j)) (BoundU (X₁ j) (Y j)) (X₁ j) (X₂ j)) :
        ℝ × ℝ :=
      (subchannelCommonRate (pmfOfSimplex θ.1) (fun q ↦ pmfOfSimplex (θ.2.1 q))
         (fun u ↦ pmfOfSimplex (θ.2.2 u)) (W j),
       subchannelSecrecyRate (pmfOfSimplex θ.1) (fun q ↦ pmfOfSimplex (θ.2.1 q))
         (fun u ↦ pmfOfSimplex (θ.2.2 u)) (W j))
    let Φ : Θ → ℝ × ℝ := fun θ ↦ (∑ j : Fin L, (Φj j (θ j)).1, ∑ j : Fin L, (Φj j (θ j)).2)
    have hΦ_cont : Continuous Φ := Continuous.prodMk
      (continuous_finset_sum' _ _ fun j _ ↦
        (continuous_fst.comp (continuous_subchannelRates (W j))).comp (continuous_apply j))
      (continuous_finset_sum' _ _ fun j _ ↦
        (continuous_snd.comp (continuous_subchannelRates (W j))).comp (continuous_apply j))
    have hEq : parallelSecrecyCapacityRegion W =
        {R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ ∃ p ∈ Set.range Φ, R.1 ≤ p.1 ∧ R.2 ≤ p.2} := by
      ext R; constructor
      · rintro ⟨hR1, hR2, Q, U, hFQ, hFU, hMQ, hSQ, hMU, hSU, pQX₂, pU, pX₁, hsec, hcom⟩
        have hred : ∀ j : Fin L, ∃ (pQX₂' : PMF (BoundQ (Y j) × X₂ j))
            (pU' : BoundQ (Y j) → PMF (BoundU (X₁ j) (Y j)))
            (pX₁' : BoundU (X₁ j) (Y j) → PMF (X₁ j)),
            subchannelCommonRate pQX₂' pU' pX₁' (W j) =
              subchannelCommonRate (pQX₂ j) (pU j) (pX₁ j) (W j) ∧
            subchannelSecrecyRate pQX₂' pU' pX₁' (W j) =
              subchannelSecrecyRate (pQX₂ j) (pU j) (pX₁ j) (W j) := fun j ↦ by
          obtain ⟨pQX₂', pU₁, hc1, hs1⟩ := subchannel_reduce_Q (pQX₂ j) (pU j) (pX₁ j) (W j)
          obtain ⟨pU', pX₁', hc2, hs2⟩ := subchannel_reduce_U pQX₂' pU₁ (pX₁ j) (W j)
          exact ⟨pQX₂', pU', pX₁', hc2.trans hc1, hs2.trans hs1⟩
        choose pQX₂' pU' pX₁' hc_eq hs_eq using hred
        let θ : Θ := fun j ↦ (simplexOfPMF (pQX₂' j), fun q ↦ simplexOfPMF (pU' j q),
          fun u ↦ simplexOfPMF (pX₁' j u))
        refine ⟨hR1, hR2, Φ θ, ⟨θ, rfl⟩,
          hcom.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [Φ, Φj, θ]; simp only [pmfOfSimplex_simplexOfPMF]; exact (hc_eq j).symm)),
          hsec.trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [Φ, Φj, θ]; simp only [pmfOfSimplex_simplexOfPMF]; exact (hs_eq j).symm))⟩
      · rintro ⟨hR1, hR2, _, ⟨θ, rfl⟩, hcom, hsec⟩
        exact ⟨hR1, hR2, fun j ↦ BoundQ (Y j), fun j ↦ BoundU (X₁ j) (Y j),
          inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
          fun j ↦ pmfOfSimplex (θ j).1, fun j q ↦ pmfOfSimplex ((θ j).2.1 q),
          fun j u ↦ pmfOfSimplex ((θ j).2.2 u), hsec, hcom⟩
    rw [hEq]; exact isClosed_downward_nonneg_of_isCompact (isCompact_range hΦ_cont)
  · push Not at hne; obtain ⟨j₀, hj₀⟩ := hne
    rw [show parallelSecrecyCapacityRegion W = ∅ from Set.eq_empty_of_forall_notMem fun R hR ↦ by
      rcases hR with ⟨_, _, Q, U, _, _, _, _, _, _, pQX₂, pU, pX₁, _, _⟩
      obtain ⟨⟨q₀, x₂₀⟩, _⟩ := (pQX₂ j₀).support_nonempty
      obtain ⟨u₀, _⟩ := (pU j₀ q₀).support_nonempty
      obtain ⟨x₁₀, _⟩ := (pX₁ j₀ u₀).support_nonempty
      exact (hj₀ ⟨x₁₀⟩).false x₂₀]
    exact isClosed_empty

universe u in
/-- **Closedness of the Degraded Parallel CMAC-CM Secrecy Capacity Region** (**Theorem 2**,
Eq. 7): under conditional degradedness (`IsCondDegradedUser2` on `A` and
`IsCondDegradedDest` on `Aᶜ`), `degradedSecrecyCapacityRegion A W` is a closed subset of `ℝ × ℝ`.
-/
theorem isClosed_degradedSecrecyCapacityRegion
    {L : ℕ} {X₁ X₂ Y Y₂ : Fin L → Type u}
    [∀ j, Fintype (X₁ j)] [∀ j, Fintype (X₂ j)] [∀ j, Fintype (Y j)] [∀ j, Fintype (Y₂ j)]
    [∀ j, MeasurableSpace (X₁ j)] [∀ j, MeasurableSingletonClass (X₁ j)]
    [∀ j, MeasurableSpace (X₂ j)] [∀ j, MeasurableSingletonClass (X₂ j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
    [∀ j, MeasurableSpace (Y₂ j)] [∀ j, MeasurableSingletonClass (Y₂ j)]
    (A : Finset (Fin L)) (W : ∀ j : Fin L, (X₁ j × X₂ j → PMF (Y j × Y₂ j)))
    (hA : ∀ j ∈ A, IsCondDegradedUser2 (W j)) (hAc : ∀ j ∈ Aᶜ, IsCondDegradedDest (W j)) :
    IsClosed (degradedSecrecyCapacityRegion A W) := by
  rw [degradedSecrecyCapacityRegion_eq_parallelSecrecyCapacityRegion A W hA hAc]
  exact isClosed_parallelSecrecyCapacityRegion W
end ContinuityAndClosedness
end Papers.arxiv_0910_4613
end
