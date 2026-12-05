module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José R. Morales and Edixon Rojas,
   "T-Zamfirescu and T-weak contraction mappings on cone metric spaces", arXiv:0909.1255v1,
   https://arxiv.org/abs/0909.1255 (Notas de Matemática 5(1) (2009), 64–71). Original paper
   copyright (c) 2009 José R. Morales and Edixon Rojas, licensed under Creative Commons
   Attribution 3.0 Unported (CC BY 3.0, https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5–6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0909_1255.Defs

/-!
# Fixed-Point Theorems and Picard Asymptotics for $T$-Zamfirescu and $T$-Weak Contractions

Main fixed-point existence, uniqueness, and Picard-iteration convergence results on complete normal
cone metric spaces from Section 3 of Morales and Rojas, *"T-Zamfirescu and T-weak contraction
mappings on cone metric spaces"* (`arXiv:0909.1255v1`), together with the unit-interval infinite
fixed-point example for $T$-weak contractions.

## Main declarations

All declarations live in `namespace Papers.«arxiv-0909.1255»`.

- `Papers.«arxiv-0909.1255».IsTWeakContraction.tendsto_dist_iterate_succ_zero`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.isCauchySeq_map_iterate`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_convergesTo_map_iterate`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_subseq_convergesTo_iterate`: shared
  Picard-orbit step decay, cone Cauchyness, $T$-orbit convergence, and subsequential convergence
  for $T$-weak contractions.
- `Papers.«arxiv-0909.1255».IsTWeakContraction.isFixedPt_of_subseq_convergesTo`,
  `Papers.«arxiv-0909.1255».eq_of_isFixedPt_of_coneLe_add_left`: continuity-free fixed-point
  extraction from any convergent Picard subsequence and fixed-point uniqueness under the auxiliary
  $(\theta, L_1)$ contractive estimate.
- `Papers.«arxiv-0909.1255».IsTZamfirescu.tendsto_dist_iterate_succ_zero`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_convergesTo_map_iterate`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_subseq_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.eq_of_isFixedPt`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.existsUnique_fixedPt`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.existsUnique_fixedPt_and_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».tZamfirescu_fixedPoint_characteristics`: asymptotic behavior and unique
  fixed-point theorem for $T$-Zamfirescu mappings.
- `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_fixedPt`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_fixedPt_and_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».tWeakContraction_fixedPoint_characteristics`: asymptotic behavior and
  fixed-point theorem for continuous $T$-weak contractions.
- `Papers.«arxiv-0909.1255».dist_id_unitInterval_le_add`,
  `Papers.«arxiv-0909.1255».isTWeakContractionWith_id_unitInterval`,
  `Papers.«arxiv-0909.1255».isTWeakContraction_id_unitInterval`,
  `Papers.«arxiv-0909.1255».fixedPoints_id_unitInterval`,
  `Papers.«arxiv-0909.1255».infinite_fixedPoints_id_unitInterval`: unit-interval identity $T$-weak
  contraction having infinitely many fixed points.
- `Papers.«arxiv-0909.1255».existsUnique_fixedPt_of_isTWeakContraction_of_coneLe_add_left`,
  `Papers.«arxiv-0909.1255».existsUnique_fixedPt_and_convergesTo_of_isTWeakContraction`,
  `Papers.«arxiv-0909.1255».tWeakContraction_unique_fixedPoint_characteristics`: unique fixed-point
  theorem for (not necessarily continuous) $T$-weak contractions satisfying the auxiliary
  $(\theta, L_1)$ condition.

## Source correspondence

- Source file: `main.tex` (`arXiv:0909.1255v1`)
- Theorem 3.2 (`main.tex:280-301`):
  `Papers.«arxiv-0909.1255».IsTZamfirescu.tendsto_dist_iterate_succ_zero`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_convergesTo_map_iterate`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.exists_subseq_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.eq_of_isFixedPt`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.existsUnique_fixedPt`,
  `Papers.«arxiv-0909.1255».IsTZamfirescu.existsUnique_fixedPt_and_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».tZamfirescu_fixedPoint_characteristics`
- Theorem 3.4 (`main.tex:412-435`):
  `Papers.«arxiv-0909.1255».IsTWeakContraction.tendsto_dist_iterate_succ_zero`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_convergesTo_map_iterate`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_subseq_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_fixedPt`,
  `Papers.«arxiv-0909.1255».IsTWeakContraction.exists_fixedPt_and_convergesTo_iterate`,
  `Papers.«arxiv-0909.1255».tWeakContraction_fixedPoint_characteristics`
- Example 1 (`main.tex:442-454`):
  `Papers.«arxiv-0909.1255».dist_id_unitInterval_le_add`,
  `Papers.«arxiv-0909.1255».isTWeakContractionWith_id_unitInterval`,
  `Papers.«arxiv-0909.1255».isTWeakContraction_id_unitInterval`,
  `Papers.«arxiv-0909.1255».fixedPoints_id_unitInterval`,
  `Papers.«arxiv-0909.1255».infinite_fixedPoints_id_unitInterval`
- Theorem 3.5 (`main.tex:458-485`):
  `Papers.«arxiv-0909.1255».eq_of_isFixedPt_of_coneLe_add_left`,
  `Papers.«arxiv-0909.1255».existsUnique_fixedPt_of_isTWeakContraction_of_coneLe_add_left`,
  `Papers.«arxiv-0909.1255».existsUnique_fixedPt_and_convergesTo_of_isTWeakContraction`,
  `Papers.«arxiv-0909.1255».tWeakContraction_unique_fixedPoint_characteristics`

## Formalization Notes

1. In part (iv) of Theorem 3.2 (`main.tex:296`), Theorem 3.4 (`main.tex:427-430`), and
   Theorem 3.5 (`main.tex:477-480`), existence of a fixed point $z_0 \in M$ requires the
   hypothesis that $T$ is cone-subsequentially convergent (which is used in the source proof at
   `main.tex:354-358` via part (iii) and holds automatically under part (v)); without it,
   $T(x) = e^{-x}$ and $S(x) = x + 1$ on $M = \mathbb{R}$ give a fixed-point-free counterexample
   (uniqueness in Theorems 3.2 and 3.5 still holds unconditionally).
2. In Theorem 3.4(v) (`main.tex:432-434`), because a $T$-weak contraction may have multiple fixed
   points (as shown by Example 1 on $[0, 1]$ right below), the fixed point $z_0$ to which
   $(S^n x_0)$ converges depends on the initial point $x_0 \in M$.
See `Papers/arxiv-0909.1255/README.md` (`## Formalization Notes`) and
`Papers/arxiv-0909.1255/Benchmarks.lean`.
-/

public section

namespace Papers.arxiv_0909_1255

open Filter Set PaperLib.ConeMetric
open scoped Topology

/-! ### Shared Picard-Orbit Engine for $T$-Weak Contractions -/

section TWeakOrbitEngine

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : M → M → E}

/-- Graphic one-step cone estimate $d(TSx, TS^2x) \le_P \delta \, d(Tx, TSx)$ for a $T$-weak
contraction with parameters $(\delta, L)$. -/
theorem IsTWeakContractionWith.step_coneLe (hd : IsConeMetric P d) {δ L : ℝ} {T S : M → M}
    (hS : IsTWeakContractionWith P d δ L T S) (x : M) :
    coneLe P (d (T (S x)) (T (S (S x)))) (δ • d (T x) (T (S x))) := by
  have h := (isTWeakContractionWith_iff.mp hS).2.2.2 x (S x)
  simpa only [hd.self (T (S x)), smul_zero, add_zero] using h

/-- Geometric step bound $d(TS^n x_0, TS^{n+1} x_0) \le_P \delta^n d(Tx_0, TSx_0)$ along any
Picard orbit of a $T$-weak contraction. -/
theorem IsTWeakContractionWith.iterate_step_coneLe (hP : IsCone P) (hd : IsConeMetric P d)
    {δ L : ℝ} {T S : M → M} (hS : IsTWeakContractionWith P d δ L T S) (x₀ : M) (n : ℕ) :
    coneLe P (d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) ((δ ^ n) • d (T x₀) (T (S x₀))) := by
  have hδ0 := (isTWeakContractionWith_iff.mp hS).1.le
  induction n with
  | zero => simp [hP.zero_mem]
  | succ n ih =>
    have h1 : coneLe P (d (T (S^[n + 1] x₀)) (T (S^[n + 1 + 1] x₀)))
        (δ • d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) := by
      simpa only [Function.iterate_succ_apply'] using hS.step_coneLe hd (S^[n] x₀)
    have h2 := hP.coneLe_smul hδ0 ih
    rw [smul_smul, ← pow_succ'] at h2
    exact hP.coneLe_trans h1 h2

/-- Tail cone estimate $d(TS^n x_0, TS^{n+k} x_0) \le_P \frac{\delta^n}{1 - \delta} d(Tx_0, TSx_0)$
along a Picard orbit of a $T$-weak contraction. -/
theorem IsTWeakContractionWith.iterate_tail_coneLe (hP : IsCone P) (hd : IsConeMetric P d)
    {δ L : ℝ} {T S : M → M} (hS : IsTWeakContractionWith P d δ L T S) (x₀ : M) (n k : ℕ) :
    coneLe P (d (T (S^[n] x₀)) (T (S^[n + k] x₀)))
      ((δ ^ n / (1 - δ)) • d (T x₀) (T (S x₀))) := by
  obtain ⟨hδ0, hδ1, _, _⟩ := isTWeakContractionWith_iff.mp hS
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  induction k generalizing n with
  | zero =>
    simp only [Nat.add_zero, hd.self]
    exact coneLe_zero_left.mpr
      (hP.smul_mem (div_nonneg (pow_nonneg hδ0.le n) h1δ.le) (hd.mem_cone _ _))
  | succ k ih =>
    have hadd_eq : n + (k + 1) = (n + 1) + k := by omega
    rw [hadd_eq]
    have htri := hd.triangle (T (S^[n] x₀)) (T (S^[(n + 1) + k] x₀)) (T (S^[n + 1] x₀))
    have hstep := hS.iterate_step_coneLe hP hd x₀ n
    have htail := ih (n + 1)
    have hsum := hP.coneLe_trans htri (hP.coneLe_add_add hstep htail)
    rw [← add_smul] at hsum
    have hcoef : δ ^ n + δ ^ (n + 1) / (1 - δ) = δ ^ n / (1 - δ) := by
      have hne : 1 - δ ≠ 0 := h1δ.ne'
      field_simp [hne]
      ring
    rwa [hcoef] at hsum

/-- Over a normal cone $P$, any $T$-weak contraction satisfies
$\lim_{n \to \infty} d(TS^n x_0, TS^{n+1} x_0) = 0$ in $E$ for every $x_0 \in M$. -/
theorem IsTWeakContraction.tendsto_dist_iterate_succ_zero (hP : IsCone P) (hd : IsConeMetric P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hS : IsTWeakContraction P d T S) (x₀ : M) :
    Tendsto (fun n : ℕ ↦ d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hnorm
  obtain ⟨δ, L, hδL⟩ := isTWeakContraction_iff.mp hS
  obtain ⟨hδ0, hδ1, _, _⟩ := isTWeakContractionWith_iff.mp hδL
  have hbound : ∀ n : ℕ,
      ‖d (T (S^[n] x₀)) (T (S^[n + 1] x₀))‖ ≤ K * (δ ^ n * ‖d (T x₀) (T (S x₀))‖) := fun n ↦ by
    have hle := hK.norm_le (hd.coneLe_zero _ _) (hδL.iterate_step_coneLe hP hd x₀ n)
    rwa [norm_smul, Real.norm_of_nonneg (pow_nonneg hδ0.le n)] at hle
  have hzero : Tendsto (fun n : ℕ ↦ K * (δ ^ n * ‖d (T x₀) (T (S x₀))‖)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1
    simpa using (hpow.mul_const ‖d (T x₀) (T (S x₀))‖).const_mul K
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)

/-- Over a normal cone $P$, the transformed Picard sequence $(TS^n x_0)_{n \in \mathbb{N}}$ of any
$T$-weak contraction is a Cauchy sequence in $(M, d)$. -/
theorem IsTWeakContraction.isCauchySeq_map_iterate (hP : IsCone P) (hd : IsConeMetric P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hS : IsTWeakContraction P d T S) (x₀ : M) :
    IsCauchySeq P d (fun n : ℕ ↦ T (S^[n] x₀)) := by
  obtain ⟨K, hK⟩ := hnorm
  obtain ⟨δ, L, hδL⟩ := isTWeakContraction_iff.mp hS
  obtain ⟨hδ0, hδ1, _, _⟩ := isTWeakContractionWith_iff.mp hδL
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  refine isCauchySeq_of_tendsto_dist_zero ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hdecay : Tendsto (fun N : ℕ ↦ K * ((δ ^ N / (1 - δ)) * ‖d (T x₀) (T (S x₀))‖))
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hδ0.le hδ1
    simpa using ((hpow.div_const (1 - δ)).mul_const ‖d (T x₀) (T (S x₀))‖).const_mul K
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdecay ε hε
  rw [Filter.Eventually, Filter.mem_prod_iff]
  refine ⟨Set.Ici N, Filter.mem_atTop N, Set.Ici N, Filter.mem_atTop N, ?_⟩
  rintro ⟨i, j⟩ ⟨hi, hj⟩
  rw [Set.mem_ofPred_eq, dist_zero_right]
  have hcone_ij : coneLe P (d (T (S^[i] x₀)) (T (S^[j] x₀)))
      ((δ ^ min i j / (1 - δ)) • d (T x₀) (T (S x₀))) := by
    rcases le_total i j with hij | hji
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
      simpa only [Nat.min_eq_left hij] using hδL.iterate_tail_coneLe hP hd x₀ i k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [hd.symm (T (S^[j + k] x₀)) (T (S^[j] x₀))]
      simpa only [Nat.min_eq_right hji] using hδL.iterate_tail_coneLe hP hd x₀ j k
  have hnorm_ij := hK.norm_le (hd.coneLe_zero _ _) hcone_ij
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg hδ0.le _) h1δ.le)] at hnorm_ij
  have hN_lt : K * ((δ ^ N / (1 - δ)) * ‖d (T x₀) (T (S x₀))‖) < ε := by
    have hdist := hN N le_rfl
    rw [dist_zero_right, Real.norm_of_nonneg
      (mul_nonneg hK.pos.le (mul_nonneg (div_nonneg (pow_nonneg hδ0.le N) h1δ.le)
        (norm_nonneg _)))] at hdist
    exact hdist
  have hpow_le : δ ^ min i j ≤ δ ^ N :=
    pow_le_pow_of_le_one hδ0.le hδ1.le (le_min hi hj)
  have hmono : K * ((δ ^ min i j / (1 - δ)) * ‖d (T x₀) (T (S x₀))‖) ≤
      K * ((δ ^ N / (1 - δ)) * ‖d (T x₀) (T (S x₀))‖) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le h1δ.le) (norm_nonneg _))
      hK.pos.le
  exact hnorm_ij.trans_lt (hmono.trans_lt hN_lt)

/-- On a complete normal cone metric space, for every $x_0 \in M$ there exists $y_0 \in M$ such
that $\lim_{n \to \infty} TS^n x_0 = y_0$ in $(M, d)$ for any $T$-weak contraction $S$. -/
theorem IsTWeakContraction.exists_convergesTo_map_iterate (hP : IsCone P) (hd : IsConeMetric P d)
    (hcomplete : IsComplete P d) (hnorm : IsNormalCone P) {T S : M → M}
    (hS : IsTWeakContraction P d T S) (x₀ : M) :
    ∃ y₀ : M, ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀ :=
  isComplete_iff.mp hcomplete _ (hS.isCauchySeq_map_iterate hP hd hnorm x₀)

/-- If $T$ is cone-subsequentially convergent on a complete normal cone metric space, then for
every $x_0 \in M$ the Picard sequence $(S^n x_0)_{n \in \mathbb{N}}$ of a $T$-weak contraction has
a cone-convergent subsequence. -/
theorem IsTWeakContraction.exists_subseq_convergesTo_iterate (hP : IsCone P)
    (hd : IsConeMetric P d) (hcomplete : IsComplete P d) (hnorm : IsNormalCone P)
    {T S : M → M} (hT_subseq : IsConeSubsequentiallyConvergent P d T)
    (hS : IsTWeakContraction P d T S) (x₀ : M) :
    ∃ z₀ : M, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀ :=
  isConeSubsequentiallyConvergent_iff.mp hT_subseq (fun n ↦ S^[n] x₀)
    (hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀)

/-- Continuity-free fixed-point extraction: over a solid normal cone $P$, if $(TS^n x_0)$ converges
in $(M, d)$ and a Picard subsequence $(S^{\varphi(k)} x_0)$ converges to $z_0 \in M$ where $T$ is
cone-sequentially continuous and injective, then $S z_0 = z_0$ (without assuming continuity of
$S$). -/
theorem IsTWeakContraction.isFixedPt_of_subseq_convergesTo (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hnorm : IsNormalCone P)
    {T S : M → M} (hT_cont : IsConeSeqContinuous P d T) (hT_inj : Function.Injective T)
    (hS : IsTWeakContraction P d T S) {x₀ y₀ z₀ : M} {φ : ℕ → ℕ}
    (hy₀ : ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀) (hφ : StrictMono φ)
    (hz₀ : ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀) :
    Function.IsFixedPt S z₀ := by
  obtain ⟨K, hK⟩ := hnorm
  obtain ⟨δ, L, hδL⟩ := isTWeakContraction_iff.mp hS
  obtain ⟨_, _, _, hTW⟩ := isTWeakContractionWith_iff.mp hδL
  have hT_sub : ConvergesTo P d (fun k : ℕ ↦ T (S^[φ k] x₀)) (T z₀) :=
    isConeSeqContinuous_iff.mp hT_cont (fun k ↦ S^[φ k] x₀) z₀ hz₀
  have hy_eq : y₀ = T z₀ :=
    convergesTo_unique hP hsolid ⟨K, hK⟩ hd (hy₀.comp_strictMono hφ) hT_sub
  subst hy_eq
  have hφ1 : StrictMono (fun k : ℕ ↦ φ k + 1) := fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) 1
  have ht0 := tendsto_dist_zero_of_convergesTo hP hsolid hd hK hT_sub
  have ht1 := tendsto_dist_zero_of_convergesTo hP hsolid hd hK (hy₀.comp_strictMono hφ1)
  have hbound : ∀ k : ℕ, ‖d (T z₀) (T (S z₀))‖ ≤
      K * ‖(1 + L) • d (T (S^[φ k + 1] x₀)) (T z₀) + δ • d (T (S^[φ k] x₀)) (T z₀)‖ := fun k ↦ by
    have htri := hd.triangle (T z₀) (T (S z₀)) (T (S^[φ k + 1] x₀))
    rw [hd.symm (T z₀) (T (S^[φ k + 1] x₀))] at htri
    have htw := hTW (S^[φ k] x₀) z₀
    rw [← Function.iterate_succ_apply' S (φ k), hd.symm (T z₀) (T (S^[φ k + 1] x₀))] at htw
    have hcomb := hP.coneLe_trans htri (hP.coneLe_add_add (hP.coneLe_refl _) htw)
    have hrew : d (T (S^[φ k + 1] x₀)) (T z₀) +
        (δ • d (T (S^[φ k] x₀)) (T z₀) + L • d (T (S^[φ k + 1] x₀)) (T z₀)) =
        (1 + L) • d (T (S^[φ k + 1] x₀)) (T z₀) + δ • d (T (S^[φ k] x₀)) (T z₀) := by
      module
    rw [hrew] at hcomb
    exact hK.norm_le (hd.coneLe_zero _ _) hcomb
  have hzero : Tendsto (fun k : ℕ ↦
      K * ‖(1 + L) • d (T (S^[φ k + 1] x₀)) (T z₀) + δ • d (T (S^[φ k] x₀)) (T z₀)‖)
      atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦
        (1 + L) • d (T (S^[φ k + 1] x₀)) (T z₀) + δ • d (T (S^[φ k] x₀)) (T z₀))
        atTop (𝓝 0) := by
      simpa using (ht1.const_smul (1 + L)).add (ht0.const_smul δ)
    simpa using hlin.norm.const_mul K
  have hnorm_zero : ‖d (T z₀) (T (S z₀))‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Eventually.of_forall hbound)
  have hT_eq : T z₀ = T (S z₀) := hd.eq_zero_iff.mp (norm_le_zero_iff.mp hnorm_zero)
  exact hT_inj hT_eq.symm

/-- Continuous-$S$ fixed-point extraction: over a solid normal cone $P$, if $(TS^n x_0) \to y_0$
and $(S^{\varphi(k)} x_0) \to z_0$ with both $T$ and $S$ cone-sequentially continuous and $T$
injective, then $S z_0 = z_0$. -/
private lemma isFixedPt_of_subseq_of_seqContinuous (hP : IsCone P) (hsolid : (interior P).Nonempty)
    (hd : IsConeMetric P d) (hnorm : IsNormalCone P) {T S : M → M}
    (hT_cont : IsConeSeqContinuous P d T) (hT_inj : Function.Injective T)
    (hS_cont : IsConeSeqContinuous P d S) {x₀ y₀ z₀ : M} {φ : ℕ → ℕ}
    (hy₀ : ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀) (hφ : StrictMono φ)
    (hz₀ : ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀) :
    Function.IsFixedPt S z₀ := by
  have hTz : ConvergesTo P d (fun k : ℕ ↦ T (S^[φ k] x₀)) (T z₀) :=
    isConeSeqContinuous_iff.mp hT_cont _ z₀ hz₀
  have hSz : ConvergesTo P d (fun k : ℕ ↦ S^[φ k + 1] x₀) (S z₀) := by
    have h := isConeSeqContinuous_iff.mp hS_cont _ z₀ hz₀
    simpa only [Function.iterate_succ_apply'] using h
  have hTSz : ConvergesTo P d (fun k : ℕ ↦ T (S^[φ k + 1] x₀)) (T (S z₀)) :=
    isConeSeqContinuous_iff.mp hT_cont _ (S z₀) hSz
  have hφ1 : StrictMono (fun k : ℕ ↦ φ k + 1) := fun _ _ hab ↦ Nat.add_lt_add_right (hφ hab) 1
  have h1 : T z₀ = y₀ :=
    convergesTo_unique hP hsolid hnorm hd hTz (hy₀.comp_strictMono hφ)
  have h2 : T (S z₀) = y₀ :=
    convergesTo_unique hP hsolid hnorm hd hTSz (hy₀.comp_strictMono hφ1)
  exact hT_inj (h2.trans h1.symm)

/-- Fixed-point uniqueness under the auxiliary left contractive estimate
$d(TSx, TSy) \le_P \theta \, d(Tx, Ty) + L_1 \, d(Tx, TSx)$ with $\theta < 1$ and injective $T$. -/
theorem eq_of_isFixedPt_of_coneLe_add_left (hP : IsCone P) (hd : IsConeMetric P d)
    {T S : M → M} (hT_inj : Function.Injective T) {θ L₁ : ℝ} (hθ : θ < 1)
    (hcond : ∀ x y : M,
      coneLe P (d (T (S x)) (T (S y))) (θ • d (T x) (T y) + L₁ • d (T x) (T (S x))))
    {z₀ z₁ : M} (hz₀ : Function.IsFixedPt S z₀) (hz₁ : Function.IsFixedPt S z₁) :
    z₀ = z₁ := by
  have h := hcond z₀ z₁
  rw [hz₀.eq, hz₁.eq, hd.self (T z₀), smul_zero, add_zero, coneLe_iff] at h
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hpos : (1 - θ) • d (T z₀) (T z₁) ∈ P := hP.smul_mem h1θ.le (hd.mem_cone _ _)
  have hneg : -((1 - θ) • d (T z₀) (T z₁)) ∈ P := by
    convert h using 1
    module
  have hzero := hP.eq_zero_of_neg_mem hpos hneg
  rcases smul_eq_zero.mp hzero with h1θ0 | hd0
  · exact False.elim (h1θ.ne' h1θ0)
  · exact hT_inj (hd.eq_zero_iff.mp hd0)

end TWeakOrbitEngine

/-! ### $T$-Zamfirescu Fixed-Point Theorem and Picard Characteristics -/

section TZamfirescuMainTheorem

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : M → M → E}

/-- Over a normal cone $P$, any $T$-Zamfirescu mapping satisfies
$\lim_{n \to \infty} d(TS^n x_0, TS^{n+1} x_0) = 0$ in $E$ for every $x_0 \in M$. -/
theorem IsTZamfirescu.tendsto_dist_iterate_succ_zero (hP : IsCone P) (hd : IsConeMetric P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hS : IsTZamfirescu P d T S) (x₀ : M) :
    Tendsto (fun n : ℕ ↦ d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) atTop (𝓝 0) :=
  (hS.isTWeakContraction hP hd).tendsto_dist_iterate_succ_zero hP hd hnorm x₀

/-- On a complete normal cone metric space, for every $x_0 \in M$ and any $T$-Zamfirescu mapping
$S$ there exists $y_0 \in M$ with $\lim_{n \to \infty} TS^n x_0 = y_0$. -/
theorem IsTZamfirescu.exists_convergesTo_map_iterate (hP : IsCone P) (hd : IsConeMetric P d)
    (hcomplete : IsComplete P d) (hnorm : IsNormalCone P) {T S : M → M}
    (hS : IsTZamfirescu P d T S) (x₀ : M) :
    ∃ y₀ : M, ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀ :=
  (hS.isTWeakContraction hP hd).exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀

/-- On a complete normal cone metric space, if $T$ is cone-subsequentially convergent and $S$ is a
$T$-Zamfirescu mapping, then for every $x_0 \in M$ the Picard sequence $(S^n x_0)$ has a
cone-convergent subsequence. -/
theorem IsTZamfirescu.exists_subseq_convergesTo_iterate (hP : IsCone P) (hd : IsConeMetric P d)
    (hcomplete : IsComplete P d) (hnorm : IsNormalCone P) {T S : M → M}
    (hT_subseq : IsConeSubsequentiallyConvergent P d T) (hS : IsTZamfirescu P d T S) (x₀ : M) :
    ∃ z₀ : M, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀ :=
  (hS.isTWeakContraction hP hd).exists_subseq_convergesTo_iterate hP hd hcomplete hnorm hT_subseq
    x₀

/-- Unconditional fixed-point uniqueness for a $T$-Zamfirescu mapping when $T$ is injective. -/
theorem IsTZamfirescu.eq_of_isFixedPt (hP : IsCone P) (hd : IsConeMetric P d) {T S : M → M}
    (hT_inj : Function.Injective T) (hS : IsTZamfirescu P d T S) {z₀ z₁ : M}
    (hz₀ : Function.IsFixedPt S z₀) (hz₁ : Function.IsFixedPt S z₁) :
    z₀ = z₁ := by
  obtain ⟨δ, _, hδ1, hleft⟩ := hS.exists_coneLe_add_two_mul_left hP hd
  exact eq_of_isFixedPt_of_coneLe_add_left hP hd hT_inj hδ1 hleft hz₀ hz₁

/-- Unique fixed-point theorem for $T$-Zamfirescu mappings: on a nonempty complete cone metric
space over a solid normal cone $P$, if $T$ is cone-sequentially continuous, injective, and
cone-subsequentially convergent and $S$ is a cone-sequentially continuous $T$-Zamfirescu mapping,
then $S$ has a unique fixed point $z_0 \in M$. -/
theorem IsTZamfirescu.existsUnique_fixedPt [Nonempty M] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hT_subseq : IsConeSubsequentiallyConvergent P d T)
    (hS : IsTZamfirescu P d T S) (hS_cont : IsConeSeqContinuous P d S) :
    ∃! z₀ : M, Function.IsFixedPt S z₀ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀, hy₀⟩ := hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀
  obtain ⟨z₀, φ, hφ, hz₀⟩ :=
    isConeSubsequentiallyConvergent_iff.mp hT_subseq (fun n ↦ S^[n] x₀) ⟨y₀, hy₀⟩
  have hfix : Function.IsFixedPt S z₀ :=
    isFixedPt_of_subseq_of_seqContinuous hP hsolid hd hnorm hT_cont hT_inj hS_cont hy₀ hφ hz₀
  exact ⟨z₀, hfix, fun z₁ hz₁ ↦ hS.eq_of_isFixedPt hP hd hT_inj hz₁ hfix⟩

/-- Global Picard convergence for $T$-Zamfirescu mappings: on a nonempty complete cone metric space
over a solid normal cone $P$, when $T$ is cone-sequentially continuous, injective, and
cone-sequentially convergent and $S$ is a cone-sequentially continuous $T$-Zamfirescu mapping, $S$
has a unique fixed point $z_0 \in M$ and for every $x_0 \in M$ the Picard sequence $(S^n x_0)$
converges to $z_0$. -/
theorem IsTZamfirescu.existsUnique_fixedPt_and_convergesTo_iterate [Nonempty M] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hT_seq : IsConeSequentiallyConvergent P d T)
    (hS : IsTZamfirescu P d T S) (hS_cont : IsConeSeqContinuous P d S) :
    ∃! z₀ : M, Function.IsFixedPt S z₀ ∧
      ∀ x₀ : M, ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀ := by
  obtain ⟨z₀, hz₀_fix, hz₀_uniq⟩ :=
    hS.existsUnique_fixedPt hP hsolid hd hcomplete hnorm hT_cont hT_inj
      hT_seq.isConeSubsequentiallyConvergent hS_cont
  refine ⟨z₀, ⟨hz₀_fix, fun x₀ ↦ ?_⟩, fun z₁ hz₁ ↦ hz₀_uniq z₁ hz₁.1⟩
  obtain ⟨y₀, hy₀⟩ := hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀
  obtain ⟨w, hw⟩ := isConeSequentiallyConvergent_iff.mp hT_seq (fun n ↦ S^[n] x₀) ⟨y₀, hy₀⟩
  have hw_fix : Function.IsFixedPt S w :=
    isFixedPt_of_subseq_of_seqContinuous hP hsolid hd hnorm hT_cont hT_inj hS_cont hy₀
      strictMono_id hw
  rwa [hz₀_uniq w hw_fix] at hw

/-- Five-part fixed-point and Picard-iteration characterization for cone-sequentially continuous
$T$-Zamfirescu mappings on a nonempty complete cone metric space over a solid normal cone $P$,
establishing step norm decay, $T$-orbit convergence, subsequential Picard convergence, unique
fixed-point existence under subsequential convergence of $T$, and global Picard convergence to that
unique fixed point under sequential convergence of $T$. -/
theorem tZamfirescu_fixedPoint_characteristics [Nonempty M] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hS : IsTZamfirescu P d T S)
    (hS_cont : IsConeSeqContinuous P d S) :
    (∀ x₀ : M, Tendsto (fun n : ℕ ↦ d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) atTop (𝓝 0)) ∧
    (∀ x₀ : M, ∃ y₀ : M, ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀) ∧
    (IsConeSubsequentiallyConvergent P d T →
      ∀ x₀ : M, ∃ z₀ : M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀) ∧
    (IsConeSubsequentiallyConvergent P d T → ∃! z₀ : M, Function.IsFixedPt S z₀) ∧
    (IsConeSequentiallyConvergent P d T →
      ∃! z₀ : M, Function.IsFixedPt S z₀ ∧
        ∀ x₀ : M, ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀) :=
  ⟨hS.tendsto_dist_iterate_succ_zero hP hd hnorm,
   hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm,
   fun hsub ↦ hS.exists_subseq_convergesTo_iterate hP hd hcomplete hnorm hsub,
   fun hsub ↦ hS.existsUnique_fixedPt hP hsolid hd hcomplete hnorm hT_cont hT_inj hsub hS_cont,
   fun hseq ↦ hS.existsUnique_fixedPt_and_convergesTo_iterate hP hsolid hd hcomplete hnorm hT_cont
     hT_inj hseq hS_cont⟩

end TZamfirescuMainTheorem

/-! ### Continuous $T$-Weak Contraction Fixed-Point Theorem -/

section TWeakMainTheorem

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : M → M → E}

/-- Fixed-point existence for continuous $T$-weak contractions: on a nonempty complete cone metric
space over a solid normal cone $P$, if $T$ is cone-sequentially continuous, injective, and
cone-subsequentially convergent and $S$ is a cone-sequentially continuous $T$-weak contraction,
then $S$ admits at least one fixed point $z_0 \in M$. -/
theorem IsTWeakContraction.exists_fixedPt [Nonempty M] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hT_subseq : IsConeSubsequentiallyConvergent P d T)
    (hS : IsTWeakContraction P d T S) (hS_cont : IsConeSeqContinuous P d S) :
    ∃ z₀ : M, Function.IsFixedPt S z₀ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀, hy₀⟩ := hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀
  obtain ⟨z₀, φ, hφ, hz₀⟩ :=
    isConeSubsequentiallyConvergent_iff.mp hT_subseq (fun n ↦ S^[n] x₀) ⟨y₀, hy₀⟩
  exact ⟨z₀, isFixedPt_of_subseq_of_seqContinuous hP hsolid hd hnorm hT_cont hT_inj hS_cont hy₀ hφ
    hz₀⟩

/-- Initial-point-dependent Picard convergence for continuous $T$-weak contractions: on a complete
cone metric space over a solid normal cone $P$, when $T$ is cone-sequentially continuous,
injective, and cone-sequentially convergent and $S$ is a cone-sequentially continuous $T$-weak
contraction, for each initial point $x_0 \in M$ there exists a fixed point $z_0 \in M$ of $S$ to
which $(S^n x_0)$ converges. -/
theorem IsTWeakContraction.exists_fixedPt_and_convergesTo_iterate (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hT_seq : IsConeSequentiallyConvergent P d T)
    (hS : IsTWeakContraction P d T S) (hS_cont : IsConeSeqContinuous P d S) (x₀ : M) :
    ∃ z₀ : M, Function.IsFixedPt S z₀ ∧ ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀ := by
  obtain ⟨y₀, hy₀⟩ := hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀
  obtain ⟨z₀, hz₀⟩ := isConeSequentiallyConvergent_iff.mp hT_seq (fun n ↦ S^[n] x₀) ⟨y₀, hy₀⟩
  exact ⟨z₀,
    isFixedPt_of_subseq_of_seqContinuous hP hsolid hd hnorm hT_cont hT_inj hS_cont hy₀
      strictMono_id hz₀,
    hz₀⟩

/-- Five-part fixed-point and Picard-iteration characterization for cone-sequentially continuous
$T$-weak contractions on a nonempty complete cone metric space over a solid normal cone $P$,
establishing step norm decay, $T$-orbit convergence, subsequential Picard convergence, fixed-point
existence under subsequential convergence of $T$, and initial-point-dependent Picard convergence to
a fixed point under sequential convergence of $T$. -/
theorem tWeakContraction_fixedPoint_characteristics [Nonempty M] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hS : IsTWeakContraction P d T S)
    (hS_cont : IsConeSeqContinuous P d S) :
    (∀ x₀ : M, Tendsto (fun n : ℕ ↦ d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) atTop (𝓝 0)) ∧
    (∀ x₀ : M, ∃ y₀ : M, ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀) ∧
    (IsConeSubsequentiallyConvergent P d T →
      ∀ x₀ : M, ∃ z₀ : M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀) ∧
    (IsConeSubsequentiallyConvergent P d T → ∃ z₀ : M, Function.IsFixedPt S z₀) ∧
    (IsConeSequentiallyConvergent P d T →
      ∀ x₀ : M, ∃ z₀ : M, Function.IsFixedPt S z₀ ∧
        ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀) :=
  ⟨hS.tendsto_dist_iterate_succ_zero hP hd hnorm,
   hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm,
   fun hsub ↦ hS.exists_subseq_convergesTo_iterate hP hd hcomplete hnorm hsub,
   fun hsub ↦ hS.exists_fixedPt hP hsolid hd hcomplete hnorm hT_cont hT_inj hsub hS_cont,
   fun hseq ↦ hS.exists_fixedPt_and_convergesTo_iterate hP hsolid hd hcomplete hnorm hT_cont hT_inj
     hseq hS_cont⟩

end TWeakMainTheorem

/-! ### Unit-Interval $T$-Weak Contraction with Infinitely Many Fixed Points -/

section UnitIntervalExample

/-- On the unit interval $M = [0, 1]$ with $T = S = \mathrm{id}$, whenever $1 - a \le L$ every
$x, y \in [0, 1]$ satisfies $|x - y| \le a |x - y| + L |y - x|$. -/
theorem dist_id_unitInterval_le_add {a L : ℝ} (hL : 1 - a ≤ L) (x y : Set.Icc (0 : ℝ) 1) :
    dist ((id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) (id x)) (id (id y)) ≤
      a * dist (id x) (id y) + L * dist (id y) (id (id x)) := by
  dsimp only [id]
  rw [dist_comm y x]
  nlinarith [dist_nonneg (x := x) (y := y)]

/-- On $M = [0, 1]$ over $(\mathbb{R}, [0, \infty))$, the identity map $S = \mathrm{id}$ is a
$T$-weak contraction with parameters $(a, L)$ with respect to $T = \mathrm{id}$ for every
$a \in (0, 1)$ and $L \ge 1 - a$. -/
theorem isTWeakContractionWith_id_unitInterval {a L : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hL : 1 - a ≤ L) :
    IsTWeakContractionWith (Set.Ici (0 : ℝ)) (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      a L id id := by
  rw [isTWeakContractionWith_iff]
  refine ⟨ha0, ha1, by linarith, fun x y ↦ ?_⟩
  rw [coneLe_iff, Set.mem_Ici, sub_nonneg]
  simpa only [smul_eq_mul] using dist_id_unitInterval_le_add hL x y

/-- On $M = [0, 1]$ over $(\mathbb{R}, [0, \infty))$, the identity map $S = \mathrm{id}$ is a
$T$-weak contraction with respect to $T = \mathrm{id}$. -/
theorem isTWeakContraction_id_unitInterval :
    IsTWeakContraction (Set.Ici (0 : ℝ)) (dist : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      id id :=
  ⟨1 / 2, 1 / 2, isTWeakContractionWith_id_unitInterval (by norm_num) (by norm_num) (by norm_num)⟩

/-- The fixed-point set $F_S = \{x \in [0, 1] \mid S x = x\}$ of $S = \mathrm{id}_{[0, 1]}$ is the
entire unit interval $[0, 1]$. -/
theorem fixedPoints_id_unitInterval :
    Function.fixedPoints (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) = Set.univ :=
  Function.fixedPoints_id

/-- The fixed-point set of the $T$-weak contraction $S = \mathrm{id}_{[0, 1]}$ is infinite. -/
theorem infinite_fixedPoints_id_unitInterval :
    (Function.fixedPoints (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)).Infinite := by
  rw [fixedPoints_id_unitInterval, Set.infinite_univ_iff]
  let f : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have heq : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) := congrArg Subtype.val hmn
  have hm_pos : (m : ℝ) + 1 ≠ 0 := by positivity
  have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcast : (m : ℝ) = (n : ℝ) := by
    field_simp [hm_pos, hn_pos] at heq
    linarith
  exact Nat.cast_inj.mp hcast

end UnitIntervalExample

/-! ### Unique Fixed Point for $T$-Weak Contractions under Auxiliary Estimate -/

section TWeakUniqueMainTheorem

variable {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {d : M → M → E}

/-- Unique fixed-point theorem for $T$-weak contractions satisfying the auxiliary contractive
condition $d(TSx, TSy) \le_P \theta \, d(Tx, Ty) + L_1 \, d(Tx, TSx)$ with $\theta < 1$: on a
nonempty complete cone metric space over a solid normal cone $P$, when $T$ is cone-sequentially
continuous, injective, and cone-subsequentially convergent, $S$ admits a unique fixed point
$z_0 \in M$ (without requiring continuity of $S$). -/
theorem existsUnique_fixedPt_of_isTWeakContraction_of_coneLe_add_left [Nonempty M]
    (hP : IsCone P) (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomplete : IsComplete P d) (hnorm : IsNormalCone P) {T S : M → M}
    (hT_cont : IsConeSeqContinuous P d T) (hT_inj : Function.Injective T)
    (hT_subseq : IsConeSubsequentiallyConvergent P d T) (hS : IsTWeakContraction P d T S)
    {θ L₁ : ℝ} (hθ1 : θ < 1)
    (hcond : ∀ x y : M,
      coneLe P (d (T (S x)) (T (S y))) (θ • d (T x) (T y) + L₁ • d (T x) (T (S x)))) :
    ∃! z₀ : M, Function.IsFixedPt S z₀ := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀, hy₀⟩ := hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀
  obtain ⟨z₀, φ, hφ, hz₀⟩ :=
    isConeSubsequentiallyConvergent_iff.mp hT_subseq (fun n ↦ S^[n] x₀) ⟨y₀, hy₀⟩
  have hfix : Function.IsFixedPt S z₀ :=
    hS.isFixedPt_of_subseq_convergesTo hP hsolid hd hnorm hT_cont hT_inj hy₀ hφ hz₀
  exact ⟨z₀, hfix, fun z₁ hz₁ ↦ eq_of_isFixedPt_of_coneLe_add_left hP hd hT_inj hθ1 hcond hz₁
    hfix⟩

/-- Global Picard convergence for $T$-weak contractions satisfying the auxiliary contractive
condition $d(TSx, TSy) \le_P \theta \, d(Tx, Ty) + L_1 \, d(Tx, TSx)$ with $\theta < 1$: on a
nonempty complete cone metric space over a solid normal cone $P$, when $T$ is cone-sequentially
continuous, injective, and cone-sequentially convergent, $S$ has a unique fixed point $z_0 \in M$
and for every $x_0 \in M$ the Picard sequence $(S^n x_0)$ converges to $z_0$ (without requiring
continuity of $S$). -/
theorem existsUnique_fixedPt_and_convergesTo_of_isTWeakContraction [Nonempty M]
    (hP : IsCone P) (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d)
    (hcomplete : IsComplete P d) (hnorm : IsNormalCone P) {T S : M → M}
    (hT_cont : IsConeSeqContinuous P d T) (hT_inj : Function.Injective T)
    (hT_seq : IsConeSequentiallyConvergent P d T) (hS : IsTWeakContraction P d T S)
    {θ L₁ : ℝ} (hθ1 : θ < 1)
    (hcond : ∀ x y : M,
      coneLe P (d (T (S x)) (T (S y))) (θ • d (T x) (T y) + L₁ • d (T x) (T (S x)))) :
    ∃! z₀ : M, Function.IsFixedPt S z₀ ∧
      ∀ x₀ : M, ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀ := by
  obtain ⟨z₀, hz₀_fix, hz₀_uniq⟩ :=
    existsUnique_fixedPt_of_isTWeakContraction_of_coneLe_add_left hP hsolid hd hcomplete hnorm
      hT_cont hT_inj hT_seq.isConeSubsequentiallyConvergent hS hθ1 hcond
  refine ⟨z₀, ⟨hz₀_fix, fun x₀ ↦ ?_⟩, fun z₁ hz₁ ↦ hz₀_uniq z₁ hz₁.1⟩
  obtain ⟨y₀, hy₀⟩ := hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm x₀
  obtain ⟨w, hw⟩ := isConeSequentiallyConvergent_iff.mp hT_seq (fun n ↦ S^[n] x₀) ⟨y₀, hy₀⟩
  have hw_fix : Function.IsFixedPt S w :=
    hS.isFixedPt_of_subseq_convergesTo hP hsolid hd hnorm hT_cont hT_inj hy₀ strictMono_id hw
  rwa [hz₀_uniq w hw_fix] at hw

/-- Five-part fixed-point and Picard-iteration characterization for $T$-weak contractions
satisfying the auxiliary $(\theta, L_1)$ uniqueness condition ($\exists \theta \in (0, 1),\;
\exists L_1 \ge 0,\; d(TSx, TSy) \le_P \theta \, d(Tx, Ty) + L_1 \, d(Tx, TSx)$) on a nonempty
complete cone metric space over a solid normal cone $P$, without continuity assumptions on $S$. -/
theorem tWeakContraction_unique_fixedPoint_characteristics [Nonempty M] (hP : IsCone P)
    (hsolid : (interior P).Nonempty) (hd : IsConeMetric P d) (hcomplete : IsComplete P d)
    (hnorm : IsNormalCone P) {T S : M → M} (hT_cont : IsConeSeqContinuous P d T)
    (hT_inj : Function.Injective T) (hS : IsTWeakContraction P d T S)
    (haux : ∃ θ L₁ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ L₁ ∧
      ∀ x y : M,
        coneLe P (d (T (S x)) (T (S y))) (θ • d (T x) (T y) + L₁ • d (T x) (T (S x)))) :
    (∀ x₀ : M, Tendsto (fun n : ℕ ↦ d (T (S^[n] x₀)) (T (S^[n + 1] x₀))) atTop (𝓝 0)) ∧
    (∀ x₀ : M, ∃ y₀ : M, ConvergesTo P d (fun n : ℕ ↦ T (S^[n] x₀)) y₀) ∧
    (IsConeSubsequentiallyConvergent P d T →
      ∀ x₀ : M, ∃ z₀ : M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ConvergesTo P d (fun k : ℕ ↦ S^[φ k] x₀) z₀) ∧
    (IsConeSubsequentiallyConvergent P d T → ∃! z₀ : M, Function.IsFixedPt S z₀) ∧
    (IsConeSequentiallyConvergent P d T →
      ∃! z₀ : M, Function.IsFixedPt S z₀ ∧
        ∀ x₀ : M, ConvergesTo P d (fun n : ℕ ↦ S^[n] x₀) z₀) := by
  obtain ⟨θ, L₁, _, hθ1, _, hcond⟩ := haux
  exact ⟨hS.tendsto_dist_iterate_succ_zero hP hd hnorm,
    hS.exists_convergesTo_map_iterate hP hd hcomplete hnorm,
    fun hsub ↦ hS.exists_subseq_convergesTo_iterate hP hd hcomplete hnorm hsub,
    fun hsub ↦ existsUnique_fixedPt_of_isTWeakContraction_of_coneLe_add_left hP hsolid hd
      hcomplete hnorm hT_cont hT_inj hsub hS hθ1 hcond,
    fun hseq ↦ existsUnique_fixedPt_and_convergesTo_of_isTWeakContraction hP hsolid hd hcomplete
      hnorm hT_cont hT_inj hseq hS hθ1 hcond⟩

end TWeakUniqueMainTheorem

end Papers.arxiv_0909_1255
