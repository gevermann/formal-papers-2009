module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Moradi, A. Beiranvand, "A Fixed-Point
   Theorem For Mapping Satisfying a General Contractive Condition Of Integral Type Depended an
   Another Function", arXiv:0903.1569 (v1), https://arxiv.org/abs/0903.1569. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0903_1569.Examples
public import Papers.arxiv_0903_1569.MainTheorem

/-!
# Example 3.5 (Part 2: $T$-Properties, Cases 1–5, and Fixed-Point Conclusion) (`arXiv:0903.1569v1`)

Completion of Example 3.5 from S. Moradi and A. Beiranvand, *"A Fixed-Point Theorem For Mapping
Satisfying a General Contractive Condition Of Integral Type Depended an Another Function"*
(`arXiv:0903.1569v1`), proving that $T$ is involutive, injective, continuous, and sequentially
convergent, establishing Cases 1–5 of Equation (2.13) with $\alpha = 1/2$, and concluding that
$f$ has a unique fixed point by Theorem 2.5.

## Main declarations

- `example35T_involutive`, `injective_example35T`, `continuous_example35T`,
  `isSequentiallyConvergent_example35T`: topological and convergence properties of $T$.
- `integral_example35Phi_pair_le_half`, `integral_example35Phi_zero_le_half`: master integral
  inequalities for nonzero pairs and pairs involving $0$.
- `example35_case1`, `example35_case2`, `example35_case3`, `example35_case4`, `example35_case5`:
  all five cases of Equation (2.13).
- `isTIntegralContractionWith_example35`, `example35_existsUnique_fixedPt`: verification of
  Theorem 2.5's hypotheses and unique fixed point conclusion for Example 3.5.

## Source correspondence

- Source file: `main.tex` (`arXiv:0903.1569v1`, Section 3)
- `main.tex:442-443`: `example35T_involutive`, `injective_example35T`, `continuous_example35T`,
  `isSequentiallyConvergent_example35T`.
- `main.tex:451-504`: `example35_case1`, `example35_case2`, `example35_case3`, `example35_case4`,
  `example35_case5`, `isTIntegralContractionWith_example35`, `example35_existsUnique_fixedPt`.

## Formalization notes

See `Papers/arxiv-0903.1569/README.md` (`## Formalization Notes`) for the sign behavior of
$\phi_{\mathrm{raw}}(t)$ for $t > e$, addressed via `example35Phi`.
-/

@[expose] public section

namespace Papers.arxiv_0903_1569

open Filter MeasureTheory Metric Topology

section Example35TProperties

/-- $T$ in Example 3.5 is an involution ($T(T(x)) = x$ for all $x \in X$). -/
theorem example35T_involutive : Function.Involutive example35T := by
  intro x
  rcases x.2 with hx0 | ⟨n, hn1, hxn⟩
  · have hx_eq : x = ⟨0, zero_mem_example35Set⟩ := Subtype.ext hx0
    subst hx_eq
    apply Subtype.ext
    have ht0 : example35T ⟨0, zero_mem_example35Set⟩ = ⟨0, zero_mem_example35Set⟩ :=
      Subtype.ext coe_example35T_zero
    rw [ht0, coe_example35T_zero]
  · have hx_eq : x = ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ := Subtype.ext hxn
    subst hx_eq
    apply Subtype.ext
    rcases Nat.even_or_odd n with hne | ⟨k, hk_eq⟩
    · have hk1 : 1 ≤ n - 1 := sub_one_ge_one_of_even hn1 hne
      have hno : ¬ Even (n - 1) := by
        rcases hne with ⟨m, hm⟩
        rintro ⟨r, hr⟩
        omega
      have hsub : n - 1 + 1 = n := by omega
      have hteq : example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ =
          ⟨1 / ((n - 1 : ℕ) : ℝ), one_div_nat_mem_example35Set hk1⟩ :=
        Subtype.ext (coe_example35T_inv_even hn1 hne)
      rw [hteq, coe_example35T_inv_odd hk1 hno, hsub]
    · subst hk_eq
      have hk1 : 1 ≤ 2 * k + 1 + 1 := by omega
      have hne : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      have hsub : 2 * k + 1 + 1 - 1 = 2 * k + 1 := by omega
      have hteq : example35T ⟨1 / ((2 * k + 1 : ℕ) : ℝ), one_div_nat_mem_example35Set hn1⟩ =
          ⟨1 / ((2 * k + 1 + 1 : ℕ) : ℝ), one_div_nat_mem_example35Set hk1⟩ :=
        Subtype.ext (coe_example35T_inv_odd hn1 (by rintro ⟨m, hm⟩; omega))
      rw [hteq, coe_example35T_inv_even hk1 hne, hsub]

/-- $T$ in Example 3.5 is injective (`main.tex:442`). -/
theorem injective_example35T : Function.Injective example35T :=
  example35T_involutive.injective

private lemma sub_one_ge_half_of_two_le {n : ℕ} (hn2 : 2 ≤ n) :
    (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  rw [Nat.cast_sub hn1, Nat.cast_one]
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  linarith

private lemma coe_example35T_le_two_mul {x : example35Set} (hx : x.1 ≤ 1 / 2) :
    (example35T x : ℝ) ≤ 2 * x.1 := by
  rcases x.2 with hx0 | ⟨n, hn1, hxn⟩
  · have hx_eq : x = ⟨0, zero_mem_example35Set⟩ := Subtype.ext hx0
    subst hx_eq
    simp [coe_example35T_zero]
  · have hx_eq : x = ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ := Subtype.ext hxn
    subst hx_eq
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    have hn2 : 2 ≤ n := by
      have h2le : (2 : ℝ) ≤ n := by
        rw [one_div_le_one_div hn_pos (by norm_num)] at hx
        exact hx
      exact_mod_cast h2le
    rcases Nat.even_or_odd n with hne | ⟨k, hk_eq⟩
    · rw [coe_example35T_inv_even hn1 hne]
      have hhalf := sub_one_ge_half_of_two_le hn2
      have hhalf_pos : (0 : ℝ) < (n : ℝ) / 2 := by linarith
      have hinv : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) / 2) :=
        one_div_le_one_div_of_le hhalf_pos hhalf
      have heq : 1 / ((n : ℝ) / 2) = 2 * (1 / (n : ℝ)) := by field_simp
      linarith
    · subst hk_eq
      rw [coe_example35T_inv_odd hn1 (by rintro ⟨m, hm⟩; omega)]
      have hle : (2 * k + 1 : ℕ) ≤ 2 * k + 1 + 1 := by omega
      have hle_real : ((2 * k + 1 : ℕ) : ℝ) ≤ ((2 * k + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hinv : 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) ≤ 1 / ((2 * k + 1 : ℕ) : ℝ) :=
        one_div_le_one_div_of_le hn_pos hle_real
      have hnonneg : (0 : ℝ) ≤ 1 / ((2 * k + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- $T$ in Example 3.5 is continuous on $X$ (`main.tex:442-443`). -/
theorem continuous_example35T : Continuous example35T := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases x.2 with hx0 | ⟨n, hn1, hxn⟩
  · have hx_eq : x = ⟨0, zero_mem_example35Set⟩ := Subtype.ext hx0
    subst hx_eq
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), fun y hy ↦ ?_⟩
    simp only [Subtype.dist_eq, Real.dist_eq, sub_zero, coe_example35T_zero] at hy ⊢
    have hy0 : 0 ≤ y.1 := (example35Set_subset_Icc y.2).1
    rw [abs_of_nonneg hy0] at hy
    have hy_half : y.1 ≤ 1 / 2 := le_of_lt (lt_of_lt_of_le hy (min_le_right _ _))
    have ht_nonneg : 0 ≤ (example35T y : ℝ) := (example35Set_subset_Icc (example35T y).2).1
    rw [abs_of_nonneg ht_nonneg]
    have h2 := coe_example35T_le_two_mul hy_half
    have hy_eps : y.1 < ε / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    linarith
  · have hx_eq : x = ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ := Subtype.ext hxn
    subst hx_eq
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    let δ : ℝ := 1 / ((n : ℝ) * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hyx : y = ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ := by
      rcases y.2 with hy0 | ⟨m, hm1, hym⟩
      · exfalso
        simp only [Subtype.dist_eq, hy0, Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos (one_div_pos.mpr hn_pos), δ] at hy
        rw [div_lt_div_iff₀ hn_pos (mul_pos hn_pos hn1_pos)] at hy
        nlinarith
      · apply Subtype.ext
        rw [hym]
        by_contra hne
        have hmn : m ≠ n := fun h ↦ hne (by rw [h])
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt hm1)
        simp only [Subtype.dist_eq, hym, Real.dist_eq, δ] at hy
        have hdiff_ge : (1 : ℝ) ≤ |(n : ℝ) - (m : ℝ)| := by
          have hne_int : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast Ne.symm hmn
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne_int)
        have hsub : 1 / (m : ℝ) - 1 / (n : ℝ) =
            ((n : ℝ) - (m : ℝ)) / ((m : ℝ) * (n : ℝ)) := by field_simp
        rw [hsub, abs_div, abs_of_pos (mul_pos hm_pos hn_pos)] at hy
        have hprod_le : (m : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
          rcases lt_or_gt_of_ne hmn with hlt | hgt
          · have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlt.le
            nlinarith
          · have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
            have habs_eq : |(n : ℝ) - (m : ℝ)| = (m : ℝ) - (n : ℝ) := by
              rw [abs_sub_comm]
              exact abs_of_pos (sub_pos.mpr (by exact_mod_cast hgt))
            exfalso
            rw [div_lt_div_iff₀ (mul_pos hm_pos hn_pos) (mul_pos hn_pos hn1_pos), habs_eq] at hy
            nlinarith [sq_nonneg (n : ℝ)]
        rw [div_lt_div_iff₀ (mul_pos hm_pos hn_pos) (mul_pos hn_pos hn1_pos)] at hy
        nlinarith [mul_pos hn_pos hn1_pos]
    rw [hyx, dist_self]
    exact hε

/-- $T$ in Example 3.5 is sequentially convergent (`main.tex:442`). -/
theorem isSequentiallyConvergent_example35T : IsSequentiallyConvergent example35T := by
  intro u ⟨y, hu⟩
  refine ⟨example35T y, ?_⟩
  have hcomp := (continuous_example35T.tendsto y).comp hu
  simpa [Function.comp_def, example35T_involutive _] using hcomp

end Example35TProperties

section Example35Inequalities

private lemma one_div_sub_one_div_eq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) :
    |1 / (M : ℝ) - 1 / (N : ℝ)| = |(N : ℝ) - (M : ℝ)| / ((M : ℝ) * (N : ℝ)) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_lt_of_lt hM)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hsub : 1 / (M : ℝ) - 1 / (N : ℝ) =
      ((N : ℝ) - (M : ℝ)) / ((M : ℝ) * (N : ℝ)) := by field_simp
  rw [hsub, abs_div, abs_of_pos (mul_pos hMp hNp)]

private lemma pair_diff_bounds {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hMN : M ≠ N) :
    let d : ℝ := |(N : ℝ) - (M : ℝ)|
    let p : ℝ := (M : ℝ) * (N : ℝ)
    let q : ℝ := ((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)
    0 < d ∧ 0 < q ∧ q < p ∧ d ≤ q ∧ d ≤ p - q ∧ d / p ≤ 1 / 2 := by
  intro d p q
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hM_real : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hq_eq : q = ((M : ℝ) - 1) * ((N : ℝ) - 1) := by
    dsimp [q]
    rw [Nat.cast_sub hM1, Nat.cast_sub hN1, Nat.cast_one]
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hMN))
  have hq_pos : 0 < q := by rw [hq_eq]; nlinarith
  have hpq : q < p := by dsimp [p]; rw [hq_eq]; nlinarith
  have hq_ge1 : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M - 1 by omega)
  have hq_ge2 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
  rcases lt_or_gt_of_ne hMN with hlt | hgt
  · have hlt_r : (M : ℝ) < N := by exact_mod_cast hlt
    have hd_eq : d = (N : ℝ) - (M : ℝ) := abs_of_pos (sub_pos.mpr hlt_r)
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
    refine ⟨hd_pos, hq_pos, hpq, ?_, ?_, ?_⟩
    · have : (N : ℝ) - (M : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hN1, Nat.cast_one]; linarith
      nlinarith
    · dsimp [p]; rw [hq_eq, hd_eq]; linarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < p), hd_eq]
      dsimp [p]; nlinarith
  · have hgt_r : (N : ℝ) < M := by exact_mod_cast hgt
    have hd_eq : d = (M : ℝ) - (N : ℝ) := by
      dsimp [d]; rw [abs_sub_comm]; exact abs_of_pos (sub_pos.mpr hgt_r)
    have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast (show 3 ≤ M by omega)
    refine ⟨hd_pos, hq_pos, hpq, ?_, ?_, ?_⟩
    · have : (M : ℝ) - (N : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hM1, Nat.cast_one]; linarith
      nlinarith
    · dsimp [p]; rw [hq_eq, hd_eq]; linarith
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < p), hd_eq]
      dsimp [p]; nlinarith

/-- Master integral inequality for pairs of distinct nonzero points in Example 3.5:
for $M, N \ge 2$ with $M \ne N$,
$\int_0^{|1/M - 1/N|} \phi(t)\,dt \le \frac{1}{2} \int_0^{|1/(M-1) - 1/(N-1)|} \phi(t)\,dt$
(`main.tex:458-483`). -/
theorem integral_example35Phi_pair_le_half {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) (hMN : M ≠ N) :
    (∫ t in (0 : ℝ)..|1 / (M : ℝ) - 1 / (N : ℝ)|, example35Phi t) ≤
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..|1 / ((M - 1 : ℕ) : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)|, example35Phi t) := by
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := by omega
  have hMs1 : 1 ≤ M - 1 := by omega
  have hNs1 : 1 ≤ N - 1 := by omega
  set d : ℝ := |(N : ℝ) - (M : ℝ)|
  set p : ℝ := (M : ℝ) * (N : ℝ)
  set q : ℝ := ((M - 1 : ℕ) : ℝ) * ((N - 1 : ℕ) : ℝ)
  obtain ⟨hd_pos, hq_pos, hpq, hd_le_q, hd_le_pq, hdp_half⟩ := pair_diff_bounds hM hN hMN
  have hp_pos : 0 < p := lt_trans hq_pos hpq
  have ha_eq : |1 / (M : ℝ) - 1 / (N : ℝ)| = d / p := one_div_sub_one_div_eq hM1 hN1
  have hb_eq : |1 / ((M - 1 : ℕ) : ℝ) - 1 / ((N - 1 : ℕ) : ℝ)| = d / q := by
    have h1 := one_div_sub_one_div_eq hMs1 hNs1
    have hsub : ((N - 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := by
      rw [Nat.cast_sub hN1, Nat.cast_sub hM1, Nat.cast_one]; ring
    rw [h1, hsub]
  have ha_pos : 0 < d / p := div_pos hd_pos hp_pos
  have hb_pos : 0 < d / q := div_pos hd_pos hq_pos
  have hb_le1 : d / q ≤ 1 := (div_le_one hq_pos).mpr hd_le_q
  have ha_le1 : d / p ≤ 1 := by linarith
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [ha_eq, hb_eq,
    integral_example35Phi_eq_rpow_inv ha_pos (ha_le1.trans he1),
    integral_example35Phi_eq_rpow_inv hb_pos (hb_le1.trans he1)]
  have hinv_a : 1 / (d / p) = p / d := one_div_div d p
  have hinv_b : 1 / (d / q) = q / d := one_div_div d q
  rw [hinv_a, hinv_b]
  have hexp_split : p / d = q / d + (p - q) / d := by ring
  have hbase_split : d / p = (q / p) * (d / q) := by
    rw [mul_comm, div_mul_div_cancel₀ hq_pos.ne']
  rw [hexp_split, Real.rpow_add ha_pos]
  nth_rw 1 [hbase_split]
  rw [Real.mul_rpow (div_nonneg hq_pos.le hp_pos.le) hb_pos.le]
  have h1 : (q / p) ^ (q / d) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hq_pos.le hp_pos.le)
      ((div_le_one hp_pos).mpr hpq.le) (div_nonneg hq_pos.le hd_pos.le)
  have h2 : (d / p) ^ ((p - q) / d) ≤ 1 / 2 := by
    have he_ge1 : 1 ≤ (p - q) / d := (one_le_div hd_pos).mpr hd_le_pq
    calc (d / p) ^ ((p - q) / d) ≤ (d / p) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le1 he_ge1
      _ = d / p := Real.rpow_one _
      _ ≤ 1 / 2 := hdp_half
  have h3 : 0 ≤ (d / q) ^ (q / d) := Real.rpow_nonneg hb_pos.le _
  have h4 : 0 ≤ (d / p) ^ ((p - q) / d) := Real.rpow_nonneg ha_pos.le _
  have hmul12 : (q / p) ^ (q / d) * (d / p) ^ ((p - q) / d) ≤ 1 / 2 := by nlinarith
  nlinarith

/-- Master integral inequality for pairs $(0, 1/N)$ in Example 3.5: for $N \ge 2$,
$\int_0^{1/N} \phi(t)\,dt \le \frac{1}{2} \int_0^{1/(N-1)} \phi(t)\,dt$ (`main.tex:485-501`). -/
theorem integral_example35Phi_zero_le_half {N : ℕ} (hN : 2 ≤ N) :
    (∫ t in (0 : ℝ)..(1 / (N : ℝ)), example35Phi t) ≤
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / ((N - 1 : ℕ) : ℝ)), example35Phi t) := by
  have hN1 : 1 ≤ N := by omega
  have hNs1 : 1 ≤ N - 1 := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hNsp : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hNs1)
  have ha_pos : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNp
  have hb_pos : (0 : ℝ) < 1 / ((N - 1 : ℕ) : ℝ) := one_div_pos.mpr hNsp
  have ha_le1 : (1 : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hNp).mpr (by exact_mod_cast hN1)
  have hb_le1 : (1 : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hNsp).mpr (by exact_mod_cast hNs1)
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [integral_example35Phi_eq_rpow_inv ha_pos (ha_le1.trans he1),
    integral_example35Phi_eq_rpow_inv hb_pos (hb_le1.trans he1)]
  have hinv_a : (1 : ℝ) / (1 / (N : ℝ)) = (N : ℝ) := one_div_one_div (N : ℝ)
  have hinv_b : (1 : ℝ) / (1 / ((N - 1 : ℕ) : ℝ)) = ((N - 1 : ℕ) : ℝ) :=
    one_div_one_div ((N - 1 : ℕ) : ℝ)
  rw [hinv_a, hinv_b, Real.rpow_natCast, Real.rpow_natCast]
  rw [one_div_pow, one_div_pow, one_div_mul_one_div]
  have hnat : 2 * (N - 1) ^ (N - 1) ≤ N ^ N := by
    have hpow : (N - 1) ^ (N - 1) ≤ N ^ (N - 1) := Nat.pow_le_pow_left (by omega) (N - 1)
    have hmul : 2 * (N - 1) ^ (N - 1) ≤ N * N ^ (N - 1) := Nat.mul_le_mul hN hpow
    have hsucc : N - 1 + 1 = N := by omega
    calc 2 * (N - 1) ^ (N - 1) ≤ N * N ^ (N - 1) := hmul
      _ = N ^ (N - 1 + 1) := (pow_succ' N (N - 1)).symm
      _ = N ^ N := by rw [hsucc]
  have hreal : (2 : ℝ) * (((N - 1 : ℕ) : ℝ) ^ (N - 1)) ≤ (N : ℝ) ^ N := by exact_mod_cast hnat
  exact one_div_le_one_div_of_le (by positivity) hreal

end Example35Inequalities

section Example35Cases

/-- Case 1 of Eq. (2.13) in Example 3.5 (`main.tex:455-475`): $x = 1/m$, $y = 1/n$ with $m, n$
even. -/
theorem example35_case1 {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hme : Even m) (hne : Even n) :
    (∫ t in (0 : ℝ)..dist (example35T (example35F ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩))
      (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩)), example35Phi t) ≤
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..dist (example35T ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩)
          (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩), example35Phi t) := by
  simp only [Subtype.dist_eq, example35TF_formula.2.1 hm1 hme, example35TF_formula.2.1 hn1 hne,
    coe_example35T_inv_even hm1 hme, coe_example35T_inv_even hn1 hne, Real.dist_eq]
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · have hm2 : 2 ≤ m := by rcases hme with ⟨k, rfl⟩; omega
    have hn2 : 2 ≤ n := by rcases hne with ⟨k, rfl⟩; omega
    exact integral_example35Phi_pair_le_half hm2 hn2 hmn

/-- Case 2 of Eq. (2.13) in Example 3.5 (`main.tex:477-483`): $x = 1/m$, $y = 1/n$ with $m, n$
odd. -/
theorem example35_case2 {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hmo : ¬ Even m) (hno : ¬ Even n) :
    (∫ t in (0 : ℝ)..dist (example35T (example35F ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩))
      (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩)), example35Phi t) ≤
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..dist (example35T ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩)
          (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩), example35Phi t) := by
  simp only [Subtype.dist_eq, example35TF_formula.2.2 hm1 hmo, example35TF_formula.2.2 hn1 hno,
    coe_example35T_inv_odd hm1 hmo, coe_example35T_inv_odd hn1 hno, Real.dist_eq]
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · have hm2 : 2 ≤ m + 2 := by omega
    have hn2 : 2 ≤ n + 2 := by omega
    have hmn2 : m + 2 ≠ n + 2 := by omega
    have hm_sub : m + 2 - 1 = m + 1 := by omega
    have hn_sub : n + 2 - 1 = n + 1 := by omega
    have h := integral_example35Phi_pair_le_half hm2 hn2 hmn2
    rwa [hm_sub, hn_sub] at h

/-- Case 3 of Eq. (2.13) in Example 3.5 (`main.tex:480-483`): $x = 1/m$ with $m$ even and
$y = 1/n$ with $n$ odd. -/
theorem example35_case3 {m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (hme : Even m) (hno : ¬ Even n) :
    (∫ t in (0 : ℝ)..dist (example35T (example35F ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩))
      (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩)), example35Phi t) ≤
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..dist (example35T ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩)
          (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩), example35Phi t) := by
  simp only [Subtype.dist_eq, example35TF_formula.2.1 hm1 hme, example35TF_formula.2.2 hn1 hno,
    coe_example35T_inv_even hm1 hme, coe_example35T_inv_odd hn1 hno, Real.dist_eq]
  have hm2 : 2 ≤ m := by rcases hme with ⟨k, rfl⟩; omega
  have hn2 : 2 ≤ n + 2 := by omega
  have hmn2 : m ≠ n + 2 := by
    rcases hme with ⟨k, rfl⟩
    intro heq
    apply hno
    exact ⟨k - 1, by omega⟩
  have hn_sub : n + 2 - 1 = n + 1 := by omega
  have h := integral_example35Phi_pair_le_half hm2 hn2 hmn2
  rwa [hn_sub] at h

/-- Case 4 of Eq. (2.13) in Example 3.5 (`main.tex:485-498`): $x = 0$ and $y = 1/n$ with $n$
even. -/
theorem example35_case4 {n : ℕ} (hn1 : 1 ≤ n) (hne : Even n) :
    (∫ t in (0 : ℝ)..dist (example35T (example35F ⟨0, zero_mem_example35Set⟩))
      (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩)), example35Phi t) ≤
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..dist (example35T ⟨0, zero_mem_example35Set⟩)
          (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩), example35Phi t) := by
  simp only [Subtype.dist_eq, example35TF_formula.1, example35TF_formula.2.1 hn1 hne,
    coe_example35T_zero, coe_example35T_inv_even hn1 hne, Real.dist_eq, zero_sub, abs_neg]
  have hn2 : 2 ≤ n := by rcases hne with ⟨k, rfl⟩; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have hns_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (sub_one_ge_one_of_even hn1 hne))
  rw [abs_of_pos (one_div_pos.mpr hn_pos), abs_of_pos (one_div_pos.mpr hns_pos)]
  exact integral_example35Phi_zero_le_half hn2

/-- Case 5 of Eq. (2.13) in Example 3.5 (`main.tex:499-501`): $x = 0$ and $y = 1/n$ with $n$
odd. -/
theorem example35_case5 {n : ℕ} (hn1 : 1 ≤ n) (hno : ¬ Even n) :
    (∫ t in (0 : ℝ)..dist (example35T (example35F ⟨0, zero_mem_example35Set⟩))
      (example35T (example35F ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩)), example35Phi t) ≤
      (1 / 2 : ℝ) *
        (∫ t in (0 : ℝ)..dist (example35T ⟨0, zero_mem_example35Set⟩)
          (example35T ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩), example35Phi t) := by
  simp only [Subtype.dist_eq, example35TF_formula.1, example35TF_formula.2.2 hn1 hno,
    coe_example35T_zero, coe_example35T_inv_odd hn1 hno, Real.dist_eq, zero_sub, abs_neg]
  have hn2 : 2 ≤ n + 2 := by omega
  have hn_sub : n + 2 - 1 = n + 1 := by omega
  have hnp2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_of_pos (one_div_pos.mpr hnp2_pos), abs_of_pos (one_div_pos.mpr hnp1_pos)]
  have h := integral_example35Phi_zero_le_half hn2
  rwa [hn_sub] at h

/-- Eq. (2.13) in Example 3.5 (`main.tex:451-502`): $f$ is a $T_{\int\phi}$-contraction with
constant $\alpha = 1/2$. -/
theorem isTIntegralContractionWith_example35 :
    IsTIntegralContractionWith example35Phi (1 / 2 : ℝ) example35T example35F := by
  refine ⟨by norm_num, by norm_num, isPositiveIntegralKernel_example35Phi, fun x y ↦ ?_⟩
  rcases x.2 with hx0 | ⟨m, hm1, hxm⟩
  · have hx_eq : x = ⟨0, zero_mem_example35Set⟩ := Subtype.ext hx0
    subst hx_eq
    rcases y.2 with hy0 | ⟨n, hn1, hyn⟩
    · have hy_eq : y = ⟨0, zero_mem_example35Set⟩ := Subtype.ext hy0
      subst hy_eq
      simp
    · have hy_eq : y = ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ := Subtype.ext hyn
      subst hy_eq
      rcases Nat.even_or_odd n with hne | ⟨k, hk_eq⟩
      · exact example35_case4 hn1 hne
      · subst hk_eq
        exact example35_case5 hn1 (by rintro ⟨r, hr⟩; omega)
  · have hx_eq : x = ⟨1 / (m : ℝ), one_div_nat_mem_example35Set hm1⟩ := Subtype.ext hxm
    subst hx_eq
    rcases y.2 with hy0 | ⟨n, hn1, hyn⟩
    · have hy_eq : y = ⟨0, zero_mem_example35Set⟩ := Subtype.ext hy0
      subst hy_eq
      nth_rw 1 [dist_comm]
      nth_rw 2 [dist_comm]
      rcases Nat.even_or_odd m with hme | ⟨k, hk_eq⟩
      · exact example35_case4 hm1 hme
      · subst hk_eq
        exact example35_case5 hm1 (by rintro ⟨r, hr⟩; omega)
    · have hy_eq : y = ⟨1 / (n : ℝ), one_div_nat_mem_example35Set hn1⟩ := Subtype.ext hyn
      subst hy_eq
      rcases Nat.even_or_odd m with hme | ⟨km, hkm⟩
      · rcases Nat.even_or_odd n with hne | ⟨kn, hkn⟩
        · exact example35_case1 hm1 hn1 hme hne
        · subst hkn
          exact example35_case3 hm1 hn1 hme (by rintro ⟨r, hr⟩; omega)
      · subst hkm
        rcases Nat.even_or_odd n with hne | ⟨kn, hkn⟩
        · nth_rw 1 [dist_comm]
          nth_rw 2 [dist_comm]
          exact example35_case3 hn1 hm1 hne (by rintro ⟨r, hr⟩; omega)
        · subst hkn
          exact example35_case2 hm1 hn1 (by rintro ⟨r, hr⟩; omega) (by rintro ⟨r, hr⟩; omega)

/-- Conclusion of Example 3.5 (`main.tex:502-503`): by Theorem 2.5, $f$ has a unique fixed point
in $X$ (namely $0$). -/
theorem example35_existsUnique_fixedPt : ∃! x : example35Set, Function.IsFixedPt example35F x := by
  have : CompleteSpace example35Set := isClosed_example35Set.completeSpace_coe
  have : Nonempty example35Set := ⟨⟨0, zero_mem_example35Set⟩⟩
  exact (theorem_2_5 continuous_example35T injective_example35T
    isSequentiallyConvergent_example35T.isSubsequentiallyConvergent
    isTIntegralContractionWith_example35).1

end Example35Cases

end Papers.arxiv_0903_1569
