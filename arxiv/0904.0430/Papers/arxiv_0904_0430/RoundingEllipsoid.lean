module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elmar Diederichs, Anatoli Juditsky,
   Vladimir Spokoiny, Christof Schuette, "Sparse NonGaussian Component Analysis",
   arXiv:0904.0430 (v1), https://arxiv.org/abs/0904.0430. Public domain dedication under CC Public
   Domain (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_0904_0430.TargetSubspace
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Convex.Gauge
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid

/-!
# Rounding Ellipsoids and Subspace Recovery

This module formalizes the Fritz John rounding-ellipsoid subspace recovery theory of Diederichs,
Juditsky, Spokoiny, and Schuette, *Sparse NonGaussian Component Analysis* (`arXiv:0904.0430v1`),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-0904.0430».quadEllipsoid`, `Papers.«arxiv-0904.0430».IsRoundingEllipsoid`,
  `Papers.«arxiv-0904.0430».IsJohnRoundingEllipsoid`, `Papers.«arxiv-0904.0430».symmConvexHull`:
  concentric quadratic ellipsoids $\mathcal{E}_r(B) = \{x \in \mathbb{R}^d \mid x^\top B x \le
  r^2\}$, $\alpha$-rounding ellipsoids, $\sqrt{d}$-rounding ellipsoids, and symmetric convex hulls
  of estimated target vectors $\{\pm \hat{\beta}_j\}_{j=1}^J$.
* `Papers.«arxiv-0904.0430».exists_isJohnRoundingEllipsoid_symmConvexHull`: Fritz John existence
  of a positive-definite $\sqrt{d}$-rounding ellipsoid for `symmConvexHull` whenever the vectors
  span $\mathbb{R}^d$.
* `Papers.«arxiv-0904.0430».sSup_inner_quadEllipsoid` and
  `Papers.«arxiv-0904.0430».le_max_abs_inner_of_quadEllipsoid_subset_symmConvexHull`: exact
  support-function formula $\sup_{s \in \mathcal{E}_r(B)} \langle v, s \rangle =
  r \sqrt{\langle v, B^{-1} v \rangle}$ and majorization by
  $\max_j |\langle v, \hat{\beta}_j \rangle|^2$.
* `Papers.«arxiv-0904.0430».inner_inv_le_sq_of_mem_orthogonal`: orthogonal-direction bound
  $v^\top B^{-1} v \le \varrho^2$ for unit vectors $v \perp \mathcal{I}$.
* `Papers.«arxiv-0904.0430».rankOneOuter`, `Papers.«arxiv-0904.0430».weightedOuterSum`,
  `Papers.«arxiv-0904.0430».isSymmetric_toEuclideanLin_of_isSymm`,
  `Papers.«arxiv-0904.0430».principalEigenvalue`, `Papers.«arxiv-0904.0430».topEigenSubspace`,
  `Papers.«arxiv-0904.0430».topEigenProjector`: rank-one outer sums $\sum_j \mu_j \beta_j
  \beta_j^\top$, symmetric Euclidean operators, decreasingly sorted eigenvalues $\lambda_k(A)$,
  and principal eigenspace projectors $\hat{\Pi} = \hat{\Gamma}_m \hat{\Gamma}_m^\top$.
* `Papers.«arxiv-0904.0430».principalEigenvalue_inv_ge` and
  `Papers.«arxiv-0904.0430».principalEigenvalue_inv_ge_weighted`: sharp lower bounds
  $\lambda_m(B^{-1}) \ge (\lambda^* - 2\varrho^2) / (2d)$ and
  $\lambda_k(B^{-1}) \ge ((m - k + 1)\lambda^* - 2\varrho^2) / (2d)$ for $1 \le k \le m$.
* `Papers.«arxiv-0904.0430».exists_counterexample_lambdam_sqrt_bound`: explicit nine-dimensional
  counterexample ($d = 9$, $m = 1$) refuting the unscaled $2\sqrt{d}$ denominator in the source
  display for $\lambda_m(B^{-1})$.
* `Papers.«arxiv-0904.0430».frobenius_sq_topEigenProjector_sub_le`: exact subspace projector
  Frobenius error bound
  $\|\hat{\Pi} - \Pi^*\|_F^2 \le 4\varrho^2 d\sqrt{d} / (\lambda^* - 2\varrho^2)$ proved
  unconditionally via harmonic eigenvalue summation, together with the dimension-refined bound
  `frobenius_sq_topEigenProjector_sub_le_four_mul_sq` with factor
  $4\varrho^2 (d - m) d / (\lambda^* - 2\varrho^2)$ and non-vacuous witness
  `exists_nonvacuous_theorem3_witness`.

## Source correspondence

* Section 2.2 (lines 797–863) and Appendix B.2 (lines 1715–1813): `quadEllipsoid`,
  `IsRoundingEllipsoid`, `IsJohnRoundingEllipsoid`, `exists_isJohnRoundingEllipsoid_symmConvexHull`,
  Theorem 3 (Eq. (2.11)) Claims 1–3 (`inner_inv_le_sq_of_mem_orthogonal`,
  `principalEigenvalue_inv_ge`, `principalEigenvalue_inv_ge_weighted`,
  `frobenius_sq_topEigenProjector_sub_le`, `frobenius_sq_topEigenProjector_sub_le_four_mul_sq`).

## Formalization notes

* In Section 2.2, Eq. (2.11) (Theorem 3, Claim 2, line 851), scaling the inscribed
  ellipsoid $\mathcal{E}_1(B) \subseteq \mathcal{S}$ to the covering ellipsoid
  $\mathcal{E}_{\sqrt{d}}(B) = \sqrt{d}\,\mathcal{E}_1(B)$ scales the squared support function
  $x^\top B^{-1} x$ by $(\sqrt{d})^2 = d$ rather than $\sqrt{d}$. The sharp lower bound on
  $\lambda_m(B^{-1})$ has denominator $2d$ (`principalEigenvalue_inv_ge`), and the printed
  denominator $2\sqrt{d}$ fails for $d = 9, m = 1$ (`exists_counterexample_lambdam_sqrt_bound`).
  Remarkably, Claim 3 (line 859,
  $\|\hat{\Pi} - \Pi^*\|_F^2 \le 4\varrho^2 d\sqrt{d}/(\lambda^* - 2\varrho^2)$) remains valid
  verbatim as stated in the paper (`frobenius_sq_topEigenProjector_sub_le`), because the ordered
  eigenvalues of $B^{-1}$ satisfy $\lambda_k(B^{-1}) \ge (m - k + 1)(\lambda^* - 2\varrho^2)/(2d)$
  and $\sum_{r=1}^m r^{-1} \le \sqrt{d}$ whenever $1 \le m < d$.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Pointwise Topology

namespace Papers.arxiv_0904_0430

/-! ### Quadratic ellipsoids, support functions, and Fritz John rounding -/

/-- The concentric quadratic ellipsoid $\mathcal{E}_r(B) = \{x \in \mathbb{R}^d \mid
\langle x, B x \rangle \le r^2\}$ associated with a matrix $B$ and radius parameter $r$. -/
def quadEllipsoid {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ⟪x, B.toEuclideanLin x⟫_ℝ ≤ r ^ 2}

theorem quadEllipsoid_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    quadEllipsoid B r = {x | ⟪x, B.toEuclideanLin x⟫_ℝ ≤ r ^ 2} := by rfl

@[simp, grind =]
theorem mem_quadEllipsoid {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ quadEllipsoid B r ↔ ⟪x, B.toEuclideanLin x⟫_ℝ ≤ r ^ 2 := by rfl

theorem zero_mem_quadEllipsoid {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (r : ℝ) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ quadEllipsoid B r := by simp [quadEllipsoid, sq_nonneg]

theorem neg_mem_quadEllipsoid {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} : -x ∈ quadEllipsoid B r ↔ x ∈ quadEllipsoid B r := by
  simp [quadEllipsoid]

/-- An $\alpha$-rounding ellipsoid for a set $S \subseteq \mathbb{R}^d$, requiring $B$ to be
positive definite, $0 < \alpha \le 1$, and $\mathcal{E}_1(B) \subseteq S \subseteq
\mathcal{E}_{1/\alpha}(B)$. -/
def IsRoundingEllipsoid {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  B.PosDef ∧ 0 < α ∧ α ≤ 1 ∧ quadEllipsoid B 1 ⊆ S ∧ S ⊆ quadEllipsoid B (1 / α)

theorem isRoundingEllipsoid_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsRoundingEllipsoid B α S ↔
      B.PosDef ∧ 0 < α ∧ α ≤ 1 ∧ quadEllipsoid B 1 ⊆ S ∧ S ⊆ quadEllipsoid B (1 / α) := by rfl

/-- A Fritz John $\sqrt{d}$-rounding ellipsoid for $S \subseteq \mathbb{R}^d$, meaning $B$ is
positive definite and $\mathcal{E}_1(B) \subseteq S \subseteq \mathcal{E}_{\sqrt{d}}(B)$. -/
def IsJohnRoundingEllipsoid {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  B.PosDef ∧ quadEllipsoid B 1 ⊆ S ∧ S ⊆ quadEllipsoid B (Real.sqrt d)

theorem isJohnRoundingEllipsoid_def {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsJohnRoundingEllipsoid B S ↔
      B.PosDef ∧ quadEllipsoid B 1 ⊆ S ∧ S ⊆ quadEllipsoid B (Real.sqrt d) := by rfl

theorem IsJohnRoundingEllipsoid.posDef {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (h : IsJohnRoundingEllipsoid B S) : B.PosDef := h.1

/-- For $1 \le d$, a $\sqrt{d}$-rounding ellipsoid is equivalently a $(1/\sqrt{d})$-rounding
ellipsoid. -/
theorem isRoundingEllipsoid_inv_sqrt_iff {d : ℕ} (hd : 1 ≤ d)
    (B : Matrix (Fin d) (Fin d) ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsRoundingEllipsoid B (1 / Real.sqrt d) S ↔ IsJohnRoundingEllipsoid B S := by
  have hd_pos : 0 < d := by omega
  have hsqrt_ge : 1 ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hinv_le : (Real.sqrt d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_ge
  simp [IsRoundingEllipsoid, IsJohnRoundingEllipsoid, hd_pos, hinv_le]

/-- The origin-symmetric convex hull $\mathrm{conv}\{\pm \hat{\beta}_j \mid j \in \mathrm{Fin}\,J\}$
of a finite family of vectors in $\mathbb{R}^d$. -/
def symmConvexHull {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (⋃ j : Fin J, ({β_hat j, -β_hat j} : Set (EuclideanSpace ℝ (Fin d))))

theorem symmConvexHull_def {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) :
    symmConvexHull β_hat =
      convexHull ℝ (⋃ j : Fin J, ({β_hat j, -β_hat j} : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

theorem convex_symmConvexHull {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (symmConvexHull β_hat) := convex_convexHull ℝ _

theorem mem_symmConvexHull_self {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) (j : Fin J) :
    β_hat j ∈ symmConvexHull β_hat := subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨j, by simp⟩)

theorem neg_mem_symmConvexHull_self {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d))
    (j : Fin J) : -β_hat j ∈ symmConvexHull β_hat :=
  subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨j, by simp⟩)

@[simp]
theorem neg_mem_symmConvexHull_iff {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} : -x ∈ symmConvexHull β_hat ↔ x ∈ symmConvexHull β_hat := by
  have hsub : symmConvexHull β_hat ⊆ -symmConvexHull β_hat := by
    refine convexHull_min ?_ (convex_symmConvexHull β_hat).neg
    intro z hz; rw [Set.mem_neg]; rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    rcases Set.mem_insert_iff.mp hj with rfl | hj'
    · exact neg_mem_symmConvexHull_self β_hat j
    · rw [Set.mem_singleton_iff.mp hj', neg_neg]; exact mem_symmConvexHull_self β_hat j
  exact ⟨fun h ↦ by simpa using hsub h, fun h ↦ hsub h⟩

/-- Compactness of `symmConvexHull` in $\mathbb{R}^d$. -/
theorem isCompact_symmConvexHull {d J : ℕ} (β_hat : Fin J → EuclideanSpace ℝ (Fin d)) :
    IsCompact (symmConvexHull β_hat) :=
  (Set.finite_iUnion fun _ ↦ (Set.finite_singleton _).insert _).isCompact.convexHull

/-- If `1 ≤ d` and `β_hat` spans $\mathbb{R}^d$, then `symmConvexHull β_hat` is a neighborhood of
zero. -/
private theorem symmConvexHull_mem_nhds_zero {d J : ℕ} (hd : 1 ≤ d)
    {β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hspan : Submodule.span ℝ (Set.range β_hat) = ⊤) :
    symmConvexHull β_hat ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨s, hs_sub, hspan_s, hlin_s⟩ := exists_linearIndependent ℝ (Set.range β_hat)
  rw [hspan] at hspan_s
  have hfin_s : s.Finite := (Set.finite_range β_hat).subset hs_sub
  let ι := hfin_s.toFinset
  let f : ι → s := fun i ↦ ⟨i.1, hfin_s.mem_toFinset.mp i.2⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : s → _) h)
  let b : Module.Basis ι ℝ (EuclideanSpace ℝ (Fin d)) :=
    Module.Basis.mk (hlin_s.comp f hf_inj) (by
      have hr : Set.range ((Subtype.val : s → _) ∘ f) = s := by
        ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hfin_s.mem_toFinset.mp i.2,
          fun hx ↦ ⟨⟨x, hfin_s.mem_toFinset.mpr hx⟩, rfl⟩⟩
      rw [hr, hspan_s])
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) := b.equivFun.symm.toContinuousLinearEquiv
  have hl1 : {c : ι → ℝ | ∑ i : ι, |c i| ≤ 1} ∈ 𝓝 (0 : ι → ℝ) := by
    have hopen : IsOpen {c : ι → ℝ | ∑ i : ι, |c i| < 1} := isOpen_lt (by fun_prop) continuous_const
    exact Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun c hc ↦
      Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hc))
  have himg : e '' {c : ι → ℝ | ∑ i : ι, |c i| ≤ 1} ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) := by
    simpa using e.toHomeomorph.isOpenMap.image_mem_nhds hl1
  refine Filter.mem_of_superset himg ?_; rintro _ ⟨c, hc, rfl⟩
  have hb_mem : ∀ i : ι, b i ∈ symmConvexHull β_hat ∧ -b i ∈ symmConvexHull β_hat := fun i ↦ by
    obtain ⟨j, hj⟩ := hs_sub (hfin_s.mem_toFinset.mp i.2)
    have hbi : b i = β_hat j := by simp [b, f, hj]
    rw [hbi]; exact ⟨mem_symmConvexHull_self β_hat j, neg_mem_symmConvexHull_self β_hat j⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ symmConvexHull β_hat := by
    have hcard : Fintype.card ι = d := by simpa using (Module.finrank_eq_card_basis b).symm
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    rw [show (0 : EuclideanSpace ℝ (Fin d)) = (1 / 2 : ℝ) • b i₀ + (1 / 2 : ℝ) • (-b i₀) by simp]
    exact (convex_symmConvexHull β_hat) (hb_mem i₀).1 (hb_mem i₀).2
      (by positivity) (by positivity) (by ring)
  have hec : e c = (1 - ∑ i : ι, |c i|) • (0 : EuclideanSpace ℝ (Fin d)) +
      ∑ i : ι, |c i| • (if 0 ≤ c i then b i else -b i) := by
    simp only [smul_zero, zero_add]
    have hrepr : e c = ∑ i : ι, c i • b i := by
      change b.equivFun.symm c = ∑ i : ι, c i • b i; rw [Module.Basis.equivFun_symm_apply]
    rw [hrepr]; refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hci
    · rw [abs_of_nonneg hci]
    · rw [abs_of_neg (lt_of_not_ge hci), smul_neg, neg_smul, neg_neg]
  rw [hec]
  let w : Option ι → ℝ := Option.elim' (1 - ∑ i : ι, |c i|) (fun i ↦ |c i|)
  let z : Option ι → EuclideanSpace ℝ (Fin d) :=
    Option.elim' 0 (fun i ↦ if 0 ≤ c i then b i else -b i)
  have hsum_eq : (1 - ∑ i : ι, |c i|) • (0 : EuclideanSpace ℝ (Fin d)) +
      ∑ i : ι, |c i| • (if 0 ≤ c i then b i else -b i) = ∑ o : Option ι, w o • z o := by
    simp [w, z, Fintype.sum_option]
  rw [hsum_eq]; refine (convex_symmConvexHull β_hat).sum_mem ?_ ?_ ?_
  · rintro (_ | i) -
    · exact sub_nonneg.mpr (Set.mem_ofPred_eq.mp hc)
    · exact abs_nonneg _
  · simp [w, Fintype.sum_option]
  · rintro (_ | i) -
    · exact h0_mem
    · dsimp [z]; split_ifs
      · exact (hb_mem i).1
      · exact (hb_mem i).2

@[ext]
private structure GaugeCopy (d : ℕ) where
  val : EuclideanSpace ℝ (Fin d)

private def gaugeCopyEquiv (d : ℕ) : GaugeCopy d ≃ EuclideanSpace ℝ (Fin d) where
  toFun := GaugeCopy.val; invFun := GaugeCopy.mk; left_inv := fun ⟨_⟩ ↦ rfl; right_inv _ := rfl

private instance gaugeCopyAddCommGroup (d : ℕ) : AddCommGroup (GaugeCopy d) :=
  (gaugeCopyEquiv d).addCommGroup

private instance gaugeCopyModule (d : ℕ) : Module ℝ (GaugeCopy d) :=
  AddEquiv.module ℝ (gaugeCopyEquiv d).addEquiv

private def gaugeCopyLinearEquiv (d : ℕ) : GaugeCopy d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  AddEquiv.linearEquiv ℝ (gaugeCopyEquiv d).addEquiv

/-- **Fritz John existence for symmetric convex hulls.** Whenever $1 \le d$ and the vectors
$\{\hat{\beta}_j\}_{j=1}^J$ span $\mathbb{R}^d$, their symmetric convex hull admits a
positive-definite $\sqrt{d}$-rounding ellipsoid $\mathcal{E}_1(B) \subseteq \mathcal{S} \subseteq
\mathcal{E}_{\sqrt{d}}(B)$. -/
theorem exists_isJohnRoundingEllipsoid_symmConvexHull {d J : ℕ} (hd : 1 ≤ d)
    {β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hspan : Submodule.span ℝ (Set.range β_hat) = ⊤) :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, IsJohnRoundingEllipsoid B (symmConvexHull β_hat) := by
  set S := symmConvexHull β_hat
  have hS_compact : IsCompact S := isCompact_symmConvexHull β_hat
  have hS_closed : IsClosed S := hS_compact.isClosed
  have hS_conv : Convex ℝ S := convex_symmConvexHull β_hat
  have hS_nhds : S ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d)) := symmConvexHull_mem_nhds_zero hd hspan
  have hS_abs : Absorbent ℝ S := absorbent_nhds_zero hS_nhds
  have hS_bdd : Bornology.IsVonNBounded ℝ S :=
    (NormedSpace.isVonNBounded_iff ℝ).mpr hS_compact.isBounded
  have hS_bal : Balanced ℝ S := fun a ha y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy; change a • x ∈ S
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ S := mem_of_mem_nhds hS_nhds
    have habs : |a| ≤ 1 := by simpa [Real.norm_eq_abs] using ha
    by_cases ha0 : 0 ≤ a
    · exact hS_conv.smul_mem_of_zero_mem h0 hx ⟨ha0, by linarith [abs_of_nonneg ha0]⟩
    · rw [show a • x = (-a) • (-x) by simp]
      exact hS_conv.smul_mem_of_zero_mem h0 ((neg_mem_symmConvexHull_iff β_hat).mpr hx)
        ⟨by linarith, by linarith [abs_of_neg (lt_of_not_ge ha0)]⟩
  let p : Seminorm ℝ (EuclideanSpace ℝ (Fin d)) := gaugeSeminorm hS_bal hS_conv hS_abs
  let N : AddGroupNorm (GaugeCopy d) :=
    { toFun := fun x ↦ p x.val, map_zero' := map_zero p,
      add_le' := fun x y ↦ map_add_le_add p x.val y.val, neg' := fun x ↦ map_neg_eq_map p x.val,
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        cases x; exact congrArg GaugeCopy.mk ((gauge_eq_zero hS_abs hS_bdd).mp hx) }
  let _instNACG : NormedAddCommGroup (GaugeCopy d) := N.toNormedAddCommGroup
  let _instNS : NormedSpace ℝ (GaugeCopy d) :=
    { norm_smul_le := fun r x ↦ le_of_eq (map_smul_eq_mul p r x.val) }
  let linEqv := gaugeCopyLinearEquiv d
  have _instFD : FiniteDimensional ℝ (GaugeCopy d) :=
    Module.Finite.of_injective linEqv.toLinearMap linEqv.injective
  obtain ⟨T, hT⟩ := TauCeti.exists_isMaxVolumeEllipsoid (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin d)) (F := GaugeCopy d) linEqv.symm.finrank_eq
  let CLE_inv : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (linEqv.symm.trans T.symm.toLinearEquiv).toContinuousLinearEquiv
  let A_inv_gl : Matrix.GeneralLinearGroup (Fin d) ℝ :=
    Matrix.GeneralLinearGroup.ofEuclideanCLE CLE_inv
  let A_inv : Matrix (Fin d) (Fin d) ℝ := A_inv_gl
  let B : Matrix (Fin d) (Fin d) ℝ := A_invᵀ * A_inv
  have hB_posDef : B.PosDef := by
    have hconj : B = A_invᴴ * A_inv := by simp [B, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hconj]; exact Matrix.PosDef.conjTranspose_mul_self A_inv
      (Matrix.mulVec_injective_of_isUnit A_inv_gl.isUnit)
  have hquad : ∀ x : EuclideanSpace ℝ (Fin d), ⟪x, B.toEuclideanLin x⟫_ℝ = ‖T.symm ⟨x⟩‖ ^ 2 := by
    intro x
    have hquad1 : ⟪x, B.toEuclideanLin x⟫_ℝ = ‖A_inv.toEuclideanLin x‖ ^ 2 := by
      have h := Matrix.inner_toEuclideanLin_toEuclideanLin A_inv (1 : Matrix (Fin d) (Fin d) ℝ) x
      simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
        Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq] at h
      exact h.symm
    have hAinv_eq : A_inv.toEuclideanLin x = T.symm ⟨x⟩ := by
      have hcle : Matrix.toEuclideanCLM (𝕜 := ℝ) A_inv = (CLE_inv : _ →L[ℝ] _) :=
        Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE CLE_inv
      have hlin : linEqv.symm x = ⟨x⟩ := linEqv.injective (linEqv.apply_symm_apply x)
      simpa [CLE_inv, hlin] using congrArg (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] _ ↦ f x) hcle
    rw [hquad1, hAinv_eq]
  refine ⟨B, hB_posDef, ?_, ?_⟩
  · intro x hx
    rw [mem_quadEllipsoid, one_pow, hquad] at hx
    have hnorm_symm : ‖T.symm ⟨x⟩‖ ≤ 1 := by nlinarith [norm_nonneg (T.symm ⟨x⟩)]
    have hnorm_x : ‖(⟨x⟩ : GaugeCopy d)‖ ≤ 1 := by
      calc ‖(⟨x⟩ : GaugeCopy d)‖ = ‖T (T.symm ⟨x⟩)‖ := congrArg norm (T.apply_symm_apply ⟨x⟩).symm
        _ ≤ ‖(T : EuclideanSpace ℝ (Fin d) →L[ℝ] GaugeCopy d)‖ * ‖T.symm ⟨x⟩‖ :=
            (T : EuclideanSpace ℝ (Fin d) →L[ℝ] GaugeCopy d).le_opNorm _
        _ ≤ 1 * 1 := mul_le_mul hT.norm_le_one hnorm_symm (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hgauge : gauge S x ≤ 1 := hnorm_x
    rwa [gauge_le_one_iff_mem_closure hS_conv hS_nhds, hS_closed.closure_eq] at hgauge
  · intro x hx
    rw [mem_quadEllipsoid, hquad, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hbound := hT.norm_symm_le_sqrt_finrank; rw [finrank_euclideanSpace_fin] at hbound
    have hsymm_bound : ‖T.symm ⟨x⟩‖ ≤ Real.sqrt d := by
      calc ‖T.symm ⟨x⟩‖ ≤ ‖(T.symm : GaugeCopy d →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
            ‖(⟨x⟩ : GaugeCopy d)‖ :=
            (T.symm : GaugeCopy d →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm _
        _ ≤ Real.sqrt d * 1 :=
            mul_le_mul hbound (gauge_le_one_of_mem hx) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt d := mul_one _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hsymm_bound 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at hsq

/-! ### Support functions and orthogonal-complement quadratic bound -/

/-- Cauchy–Schwarz inequality pairing $B$ and $B^{-1}$ for a positive-definite matrix $B$:
$\langle v, s \rangle^2 \le \langle v, B^{-1} v \rangle \langle s, B s \rangle$. -/
theorem sq_inner_le_inner_inv_mul_inner {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (v s : EuclideanSpace ℝ (Fin d)) :
    ⟪v, s⟫_ℝ ^ 2 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ * ⟪s, B.toEuclideanLin s⟫_ℝ := by
  obtain ⟨C, hC⟩ := hB.exists_generalLinearGroup_mul_transpose_eq
  set M : Matrix (Fin d) (Fin d) ℝ := (C : Matrix (Fin d) (Fin d) ℝ)
  have hB_eq : B = M * Mᵀ := hC.symm
  have hquad_s : ⟪s, B.toEuclideanLin s⟫_ℝ = ‖(Mᵀ).toEuclideanLin s‖ ^ 2 := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin Mᵀ (1 : Matrix (Fin d) (Fin d) ℝ) s
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq] at h
    rw [hB_eq]; exact h.symm
  have hquad_v : ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ = ‖(M⁻¹).toEuclideanLin v‖ ^ 2 := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin M⁻¹ (1 : Matrix (Fin d) (Fin d) ℝ) v
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq] at h
    rw [hB_eq, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]; exact h.symm
  have hinner_eq : ⟪v, s⟫_ℝ = ⟪(M⁻¹).toEuclideanLin v, (Mᵀ).toEuclideanLin s⟫_ℝ := by
    have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint Mᵀ
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at hadj
    rw [← LinearMap.adjoint_inner_left, ← hadj]
    have hmul : (Matrix.toLpLin 2 2 M) ((Matrix.toLpLin 2 2 M⁻¹) v) =
        (Matrix.toLpLin 2 2 (M * M⁻¹)) v := by rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hmul, Matrix.mul_nonsing_inv M C.det_ne_zero.isUnit, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [hinner_eq, hquad_v, hquad_s, ← mul_pow, ← sq_abs ⟪(M⁻¹).toEuclideanLin v, _⟫_ℝ]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- Nonnegativity of $\langle v, B^{-1} v \rangle$ for positive-definite $B$. -/
theorem inner_inv_nonneg {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (v : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
  obtain ⟨C, hC⟩ := hB.exists_generalLinearGroup_mul_transpose_eq
  set M : Matrix (Fin d) (Fin d) ℝ := (C : Matrix (Fin d) (Fin d) ℝ)
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin M⁻¹ (1 : Matrix (Fin d) (Fin d) ℝ) v
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, real_inner_self_eq_norm_sq] at h
  rw [← hC, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, ← h]; exact sq_nonneg _

/-- **Support function of a quadratic ellipsoid.** For positive-definite $B$ and $r > 0$,
$\sup_{s \in \mathcal{E}_r(B)} \langle v, s \rangle = r \sqrt{\langle v, B^{-1} v \rangle}$. -/
theorem sSup_inner_quadEllipsoid {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin d)) :
    sSup ((fun s ↦ ⟪v, s⟫_ℝ) '' quadEllipsoid B r) =
      r * Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
  have hinv_nn : 0 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := inner_inv_nonneg hB v
  have hupper : ∀ y ∈ (fun s ↦ ⟪v, s⟫_ℝ) '' quadEllipsoid B r,
      y ≤ r * Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
    rintro _ ⟨s, hs, rfl⟩; rw [mem_quadEllipsoid] at hs
    have hbound : ⟪v, s⟫_ℝ ^ 2 ≤ (r * Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ) ^ 2 := by
      calc ⟪v, s⟫_ℝ ^ 2 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ * ⟪s, B.toEuclideanLin s⟫_ℝ :=
            sq_inner_le_inner_inv_mul_inner hB v s
        _ ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ * r ^ 2 := mul_le_mul_of_nonneg_left hs hinv_nn
        _ = (r * Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hinv_nn, mul_comm]
    exact (abs_le_of_sq_le_sq' hbound (by positivity)).2
  have hne : ((fun s ↦ ⟪v, s⟫_ℝ) '' quadEllipsoid B r).Nonempty :=
    ⟨0, 0, zero_mem_quadEllipsoid B r, inner_zero_right v⟩
  have hbdd : BddAbove ((fun s ↦ ⟪v, s⟫_ℝ) '' quadEllipsoid B r) :=
    ⟨r * Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ, hupper⟩
  refine le_antisymm (csSup_le hne hupper) ?_
  by_cases h0 : ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ = 0
  · rw [h0, Real.sqrt_zero, mul_zero]
    exact le_csSup hbdd ⟨0, zero_mem_quadEllipsoid B r, inner_zero_right v⟩
  · have hsqrt_pos : 0 < Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne hinv_nn (Ne.symm h0))
    let s₀ : EuclideanSpace ℝ (Fin d) :=
      (r / Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ) • (B⁻¹.toEuclideanLin v)
    have hBBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin v) = v := by
      have hmul : B.toEuclideanLin (B⁻¹.toEuclideanLin v) = (B * B⁻¹).toEuclideanLin v := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hmul, Matrix.mul_nonsing_inv B hB.det_pos.ne'.isUnit, Matrix.toLpLin_one,
        LinearMap.id_apply]
    have hsq := Real.sq_sqrt hinv_nn
    have hs₀_mem : s₀ ∈ quadEllipsoid B r := by
      rw [mem_quadEllipsoid]; dsimp only [s₀]
      rw [map_smul, hBBinv, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm v (B⁻¹.toEuclideanLin v)]
      exact le_of_eq (by field_simp [hsqrt_pos.ne']; linarith)
    have hs₀_val : ⟪v, s₀⟫_ℝ = r * Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := by
      simp only [s₀, inner_smul_right]; field_simp [hsqrt_pos.ne']; linarith
    rw [← hs₀_val]; exact le_csSup hbdd ⟨s₀, hs₀_mem, rfl⟩

/-- Every point of `symmConvexHull β_hat` pairs with $v$ by at most
$\max_j |\langle v, \hat{\beta}_j \rangle|$. -/
theorem inner_le_sup_abs_of_mem_symmConvexHull {d J : ℕ} [Nonempty (Fin J)]
    {β_hat : Fin J → EuclideanSpace ℝ (Fin d)} (v : EuclideanSpace ℝ (Fin d))
    {s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ symmConvexHull β_hat) :
    ⟪v, s⟫_ℝ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |⟪v, β_hat j⟫_ℝ|) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |⟪v, β_hat j⟫_ℝ|)
  have hsub : symmConvexHull β_hat ⊆ {x | ⟪v, x⟫_ℝ ≤ M} := by
    refine convexHull_min ?_ ?_
    · intro x hx; rw [Set.mem_ofPred_eq]; rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
      have hj_le : |⟪v, β_hat j⟫_ℝ| ≤ M :=
        Finset.le_sup' (fun k ↦ |⟪v, β_hat k⟫_ℝ|) (Finset.mem_univ j)
      rcases Set.mem_insert_iff.mp hj with rfl | hj'
      · exact (le_abs_self _).trans hj_le
      · rw [Set.mem_singleton_iff.mp hj', inner_neg_right]; exact (neg_le_abs _).trans hj_le
    · intro x hx y hy a b ha hb hab
      rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, inner_smul_right]
      calc a * ⟪v, x⟫_ℝ + b * ⟪v, y⟫_ℝ ≤ a * M + b * M :=
            add_le_add (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hx) ha)
              (mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hy) hb)
        _ = (a + b) * M := (add_mul a b M).symm
        _ = M := by rw [hab, one_mul]
  exact Set.mem_ofPred_eq.mp (hsub hs)

/-- If $\mathcal{E}_1(B) \subseteq \mathrm{conv}\{\pm \hat{\beta}_j\}$, then
$\langle v, B^{-1} v \rangle \le \max_j \langle v, \hat{\beta}_j \rangle^2$. -/
theorem le_max_abs_inner_of_quadEllipsoid_subset_symmConvexHull {d J : ℕ} [Nonempty (Fin J)]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hin : quadEllipsoid B 1 ⊆ symmConvexHull β_hat) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ⟪v, β_hat j⟫_ℝ ^ 2) := by
  have hinv_nn : 0 ≤ ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := inner_inv_nonneg hB v
  have hsup_eq := sSup_inner_quadEllipsoid hB one_pos v; rw [one_mul] at hsup_eq
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |⟪v, β_hat j⟫_ℝ|)
  have hsqrt_le : Real.sqrt ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤ M := by
    rw [← hsup_eq]; refine csSup_le ⟨0, 0, zero_mem_quadEllipsoid B 1, inner_zero_right v⟩ ?_
    rintro _ ⟨s, hs, rfl⟩; exact inner_le_sup_abs_of_mem_symmConvexHull v (hin hs)
  have hsq_le : ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤ M ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2; rwa [Real.sq_sqrt hinv_nn] at h
  refine hsq_le.trans ?_
  obtain ⟨j_max, _, hj_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |⟪v, β_hat j⟫_ℝ|)
  rw [show M = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |⟪v, β_hat j⟫_ℝ|) from rfl,
    hj_max, sq_abs]
  exact Finset.le_sup' (fun j ↦ ⟪v, β_hat j⟫_ℝ ^ 2) (Finset.mem_univ j_max)

/-- **Orthogonal-complement bound for an inscribed ellipsoid.** If $\mathcal{E}_1(B)$ is inscribed
in $\mathrm{conv}\{\pm \hat{\beta}_j\}_{j=1}^J$ where each $\hat{\beta}_j$ lies within Euclidean
distance $\varrho$ of a vector $\beta_j \in \mathcal{I}$, then every unit vector
$v \in \mathcal{I}^\perp$ satisfies $\langle v, B^{-1} v \rangle \le \varrho^2$. -/
theorem inner_inv_le_sq_of_mem_orthogonal {d J : ℕ} [Nonempty (Fin J)]
    {ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} {B : Matrix (Fin d) (Fin d) ℝ}
    {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)} {ϱ : ℝ}
    (hβ : ∀ j, β j ∈ ℐ) (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ)
    (hB : B.PosDef) (hin : quadEllipsoid B 1 ⊆ symmConvexHull β_hat)
    {v : EuclideanSpace ℝ (Fin d)} (hv_orth : v ∈ ℐᗮ) (hv_norm : ‖v‖ = 1) :
    ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤ ϱ ^ 2 := by
  refine (le_max_abs_inner_of_quadEllipsoid_subset_symmConvexHull hB hin v).trans ?_
  rw [Finset.sup'_le_iff]; intro j _
  have hvβ : ⟪v, β j⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal (hβ j) hv_orth
  rw [show ⟪v, β_hat j⟫_ℝ = ⟪v, β_hat j - β j⟫_ℝ by rw [inner_sub_right, hvβ, sub_zero]]
  have habs : |⟪v, β_hat j - β j⟫_ℝ| ≤ ϱ := by
    calc |⟪v, β_hat j - β j⟫_ℝ| ≤ ‖v‖ * ‖β_hat j - β j‖ := abs_real_inner_le_norm _ _
      _ = ‖β_hat j - β j‖ := by rw [hv_norm, one_mul]
      _ ≤ ϱ := herr j
  exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)

/-- Convexity of the quadratic ellipsoid $\mathcal{E}_r(B)$ for positive-definite $B$. -/
theorem convex_quadEllipsoid {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (r : ℝ) :
    Convex ℝ (quadEllipsoid B r) := by
  obtain ⟨C, hC⟩ := hB.exists_generalLinearGroup_mul_transpose_eq
  set M : Matrix (Fin d) (Fin d) ℝ := (C : Matrix (Fin d) (Fin d) ℝ)
  have hquad : ∀ s : EuclideanSpace ℝ (Fin d),
      ⟪s, B.toEuclideanLin s⟫_ℝ = ‖(Mᵀ).toEuclideanLin s‖ ^ 2 := fun s ↦ by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin Mᵀ (1 : Matrix (Fin d) (Fin d) ℝ) s
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      real_inner_self_eq_norm_sq] at h
    rw [hC.symm]; exact h.symm
  intro x hx y hy a b ha hb hab; rw [mem_quadEllipsoid, hquad] at hx hy ⊢
  have hx' : ‖(Mᵀ).toEuclideanLin x‖ ≤ |r| := by
    have h := sq_le_sq.mp hx; rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hy' : ‖(Mᵀ).toEuclideanLin y‖ ≤ |r| := by
    have h := sq_le_sq.mp hy; rwa [abs_of_nonneg (norm_nonneg _)] at h
  have hcomb : ‖(Mᵀ).toEuclideanLin (a • x + b • y)‖ ≤ |r| := by
    calc ‖(Mᵀ).toEuclideanLin (a • x + b • y)‖
        = ‖a • (Mᵀ).toEuclideanLin x + b • (Mᵀ).toEuclideanLin y‖ := by
          rw [map_add, map_smul, map_smul]
      _ ≤ ‖a • (Mᵀ).toEuclideanLin x‖ + ‖b • (Mᵀ).toEuclideanLin y‖ := norm_add_le _ _
      _ = a * ‖(Mᵀ).toEuclideanLin x‖ + b * ‖(Mᵀ).toEuclideanLin y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * |r| + b * |r| :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = |r| := by rw [← add_mul, hab, one_mul]
  exact (sq_abs r) ▸ pow_le_pow_left₀ (norm_nonneg _) hcomb 2

/-! ### Rank-one outer sums, sorted principal eigenvalues, and top eigenspace projectors -/

/-- Rank-one outer-product matrix $u u^\top \in \mathbb{R}^{d \times d}$ with $(i, j)$ entry
$u_i u_j$. -/
def rankOneOuter {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ u i * u j

theorem rankOneOuter_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    rankOneOuter u = Matrix.of fun i j ↦ u i * u j := by rfl

@[simp, grind =]
theorem rankOneOuter_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    rankOneOuter u i j = u i * u j := by rfl

/-- Every rank-one outer product $u u^\top$ is symmetric. -/
theorem isSymm_rankOneOuter {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : (rankOneOuter u).IsSymm := by
  ext i j; simp [Matrix.transpose_apply, mul_comm]

/-- Action of $u u^\top$ on $\mathbb{R}^d$: $(u u^\top) x = \langle u, x \rangle u$. -/
@[simp, grind =]
theorem toEuclideanLin_rankOneOuter {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    (rankOneOuter u).toEuclideanLin x = ⟪u, x⟫_ℝ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, rankOneOuter_apply,
    PiLp.smul_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Quadratic form of $u u^\top$: $\langle x, (u u^\top) x \rangle = \langle x, u \rangle^2$. -/
theorem inner_toEuclideanLin_rankOneOuter {d : ℕ} (u x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (rankOneOuter u).toEuclideanLin x⟫_ℝ = ⟪x, u⟫_ℝ ^ 2 := by
  rw [toEuclideanLin_rankOneOuter, real_inner_smul_right, real_inner_comm u x, sq]

/-- Weighted sum $\sum_{j} \mu_j \beta_j \beta_j^\top$ of rank-one outer products in
$\mathbb{R}^{d \times d}$. -/
def weightedOuterSum {d J : ℕ} (μ : Fin J → ℝ)
    (β : Fin J → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j : Fin J, μ j • rankOneOuter (β j)

theorem weightedOuterSum_def {d J : ℕ} (μ : Fin J → ℝ) (β : Fin J → EuclideanSpace ℝ (Fin d)) :
    weightedOuterSum μ β = ∑ j : Fin J, μ j • rankOneOuter (β j) := by rfl

@[simp, grind =]
theorem weightedOuterSum_apply {d J : ℕ} (μ : Fin J → ℝ)
    (β : Fin J → EuclideanSpace ℝ (Fin d)) (i k : Fin d) :
    weightedOuterSum μ β i k = ∑ j : Fin J, μ j * (β j i * β j k) := by
  simp [weightedOuterSum, Matrix.sum_apply]

/-- Symmetry of the weighted rank-one outer sum $\sum_{j} \mu_j \beta_j \beta_j^\top$. -/
theorem isSymm_weightedOuterSum {d J : ℕ} (μ : Fin J → ℝ) (β : Fin J → EuclideanSpace ℝ (Fin d)) :
    (weightedOuterSum μ β).IsSymm := by
  rw [Matrix.IsSymm, weightedOuterSum_def, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Matrix.transpose_smul, (isSymm_rankOneOuter _).eq]

/-- Quadratic form of $\sum_{j} \mu_j \beta_j \beta_j^\top$:
$\langle x, (\sum_{j} \mu_j \beta_j \beta_j^\top) x \rangle = \sum_{j} \mu_j \langle x, \beta_j
\rangle^2$. -/
theorem inner_weightedOuterSum_eq {d J : ℕ} (μ : Fin J → ℝ)
    (β : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (weightedOuterSum μ β).toEuclideanLin x⟫_ℝ = ∑ j : Fin J, μ j * ⟪x, β j⟫_ℝ ^ 2 := by
  have hlin : (weightedOuterSum μ β).toEuclideanLin x =
      ∑ j : Fin J, μ j • (rankOneOuter (β j)).toEuclideanLin x := by
    rw [← Matrix.toEuclideanCLM_apply, weightedOuterSum_def, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, smul_apply, Matrix.toEuclideanCLM_apply]
  rw [hlin, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, inner_toEuclideanLin_rankOneOuter]

/-- A symmetric real $d \times d$ matrix induces a symmetric linear operator on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isSymmetric_toEuclideanLin_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : A.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA)

/-- The $k$-th principal (decreasingly sorted) eigenvalue $\lambda_0(A) \ge \lambda_1(A) \ge \dots
\ge \lambda_{d-1}(A)$ of a symmetric real $d \times d$ matrix $A$. For $1 \le m \le d$, the $m$-th
principal eigenvalue in one-based indexing is `principalEigenvalue hA ⟨m - 1, by omega⟩`. -/
def principalEigenvalue {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (k : Fin d) : ℝ :=
  (isSymmetric_toEuclideanLin_of_isSymm hA).eigenvalues
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) k

theorem principalEigenvalue_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (k : Fin d) :
    principalEigenvalue hA k = (isSymmetric_toEuclideanLin_of_isSymm hA).eigenvalues
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)) k := by rfl

/-- Principal eigenvalues are ordered decreasingly: $k_1 \le k_2 \implies \lambda_{k_2}(A) \le
\lambda_{k_1}(A)$. -/
theorem principalEigenvalue_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    Antitone (principalEigenvalue hA) :=
  (isSymmetric_toEuclideanLin_of_isSymm hA).eigenvalues_antitone
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))

/-- Every principal eigenvalue of a positive-definite real matrix is strictly positive. -/
theorem principalEigenvalue_pos_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (k : Fin d) : 0 < principalEigenvalue hA.isHermitian.isSymm k := by
  let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  refine eigenvalue_pos_of_pos ((isSymmetric_toEuclideanLin_of_isSymm
    hA.isHermitian.isSymm).hasEigenvalue_eigenvalues hn k) fun x hx ↦ ?_
  have hpos := hA.re_dotProduct_pos (fun h0 ↦ hx (WithLp.ofLp_injective 2 h0))
  rw [RCLike.re_to_real, real_inner_comm]
  simpa [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, dotProduct, Matrix.mulVec]
    using hpos

/-- The subspace of $\mathbb{R}^d$ spanned by the top $m$ orthonormal eigenvectors of a symmetric
matrix $A$ (ordered by decreasing eigenvalue). -/
def topEigenSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (m : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  ((isSymmetric_toEuclideanLin_of_isSymm hA).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).spanIndices {k : Fin d | (k : ℕ) < m}

theorem topEigenSubspace_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (m : ℕ) :
    topEigenSubspace hA m = ((isSymmetric_toEuclideanLin_of_isSymm hA).eigenvectorBasis
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))).spanIndices {k : Fin d | (k : ℕ) < m} := by
  rfl

/-- Whenever $m \le d$, `topEigenSubspace hA m` has dimension $m$. -/
theorem finrank_topEigenSubspace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    {m : ℕ} (hm : m ≤ d) : Module.finrank ℝ (topEigenSubspace hA m) = m := by
  let b := (isSymmetric_toEuclideanLin_of_isSymm hA).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  have hset : ({k : Fin d | (k : ℕ) < m} : Set (Fin d)) =
      ↑(Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < m)) := by ext k; simp
  change Module.finrank ℝ (b.spanIndices {k : Fin d | (k : ℕ) < m}) = m
  rw [hset, b.finrank_spanIndices, Fin.card_filter_val_lt, Nat.min_eq_right hm]

/-- Orthogonal projection onto `b.spanIndices {k | p k}` expands as the partial Fourier sum over
selected basis vectors. -/
private theorem starProjection_spanIndices_eq_sum {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (p : Fin d → Prop) [DecidablePred p] (x : EuclideanSpace ℝ (Fin d)) :
    (b.spanIndices {k : Fin d | p k}).starProjection x =
      ∑ k ∈ Finset.univ.filter p, ⟪b k, x⟫_ℝ • b k := by
  set K := b.spanIndices {k : Fin d | p k}; set u := ∑ k ∈ Finset.univ.filter p, ⟪b k, x⟫_ℝ • b k
  set w := ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ ¬ p k), ⟪b k, x⟫_ℝ • b k
  have hdecomp : x = u + w := by
    conv_lhs => rw [← b.sum_repr' x]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ p _).symm
  have hu : u ∈ K := Submodule.sum_mem K fun k hk ↦
    Submodule.smul_mem K _ (b.mem_spanIndices_of_mem (by simpa using hk))
  have hw : w ∈ Kᗮ := by
    rw [b.orthogonal_spanIndices]; exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem (by simpa using hk))
  have hw_proj : K.starProjection w = 0 := by
    have hadd := eq_starProjection_add_orthogonal K w
    rw [Kᗮ.starProjection_eq_self_iff.mpr hw] at hadd
    exact add_right_cancel (b := w) (by simpa [zero_add] using hadd.symm)
  rw [hdecomp, map_add, K.starProjection_eq_self_iff.mpr hu, hw_proj, add_zero]

/-- Orthogonal projection matrix $\hat{\Pi} = \hat{\Gamma}_m \hat{\Gamma}_m^\top$ onto the top
$m$-dimensional eigenspace `topEigenSubspace hA m` of a symmetric matrix $A$. -/
def topEigenProjector {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (m : ℕ) :
    Matrix (Fin d) (Fin d) ℝ := orthoProjMatrix (topEigenSubspace hA m)

theorem topEigenProjector_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (m : ℕ) :
    topEigenProjector hA m = orthoProjMatrix (topEigenSubspace hA m) := by rfl

/-- Outer-product expansion $\hat{\Pi} = \hat{\Gamma}_m \hat{\Gamma}_m^\top =
\sum_{k < m} u_k u_k^\top$ of `topEigenProjector` in the sorted orthonormal eigenbasis of $A$. -/
theorem topEigenProjector_eq_sum_rankOneOuter {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (m : ℕ) :
    topEigenProjector hA m =
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < m),
        rankOneOuter (((isSymmetric_toEuclideanLin_of_isSymm hA).eigenvectorBasis
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))) k) := by
  let b := (isSymmetric_toEuclideanLin_of_isSymm hA).eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) ?_; ext x : 1
  rw [Matrix.toEuclideanCLM_apply, topEigenProjector_def, toEuclideanLin_orthoProjMatrix,
    topEigenSubspace_def, starProjection_spanIndices_eq_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_rankOneOuter]

/-! ### Sharp principal eigenvalue lower bounds for $B^{-1}$ -/

/-- Dual covering inequality: if $\mathrm{conv}\{\pm \hat{\beta}_j\} \subseteq
\mathcal{E}_{\sqrt{d}}(B)$ for positive-definite $B$, then
$\langle x, \hat{\beta}_j \rangle^2 \le d \langle x, B^{-1} x \rangle$. -/
theorem sq_inner_le_mul_inner_inv_of_subset_quadEllipsoid {d J : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hcov : symmConvexHull β_hat ⊆ quadEllipsoid B (Real.sqrt d))
    (j : Fin J) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, β_hat j⟫_ℝ ^ 2 ≤ (d : ℝ) * ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ := by
  have hj_mem : β_hat j ∈ quadEllipsoid B (Real.sqrt d) := hcov (mem_symmConvexHull_self β_hat j)
  rw [mem_quadEllipsoid, Real.sq_sqrt (Nat.cast_nonneg d)] at hj_mem
  calc ⟪x, β_hat j⟫_ℝ ^ 2
      ≤ ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ * ⟪β_hat j, B.toEuclideanLin (β_hat j)⟫_ℝ :=
        sq_inner_le_inner_inv_mul_inner hB x (β_hat j)
    _ ≤ ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hj_mem (inner_inv_nonneg hB x)
    _ = (d : ℝ) * ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ := mul_comm _ _

/-- Perturbation lower bound on squared inner products: whenever $\|\hat{\beta} - \beta\| \le
\varrho$, $\frac{1}{2} \langle x, \beta \rangle^2 - \varrho^2 \|x\|^2 \le \langle x, \hat{\beta}
\rangle^2$. -/
theorem half_sq_inner_sub_le_sq_inner {d : ℕ}
    {β_vec β_hat_vec : EuclideanSpace ℝ (Fin d)} {ϱ : ℝ}
    (herr : ‖β_hat_vec - β_vec‖ ≤ ϱ) (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * ⟪x, β_vec⟫_ℝ ^ 2 - ϱ ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, β_hat_vec⟫_ℝ ^ 2 := by
  have hdiff : ⟪x, β_vec⟫_ℝ = ⟪x, β_hat_vec⟫_ℝ - ⟪x, β_hat_vec - β_vec⟫_ℝ := by
    rw [inner_sub_right, sub_sub_cancel]
  have herr_sq : ⟪x, β_hat_vec - β_vec⟫_ℝ ^ 2 ≤ ϱ ^ 2 * ‖x‖ ^ 2 := by
    have habs : |⟪x, β_hat_vec - β_vec⟫_ℝ| ≤ ϱ * ‖x‖ := by
      calc |⟪x, β_hat_vec - β_vec⟫_ℝ| ≤ ‖x‖ * ‖β_hat_vec - β_vec‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖x‖ * ϱ := mul_le_mul_of_nonneg_left herr (norm_nonneg x)
        _ = ϱ * ‖x‖ := mul_comm _ _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rwa [sq_abs, mul_pow] at hsq
  rw [hdiff]; nlinarith [sq_nonneg (⟪x, β_hat_vec⟫_ℝ + ⟪x, β_hat_vec - β_vec⟫_ℝ)]

/-- **Weighted principal eigenvalue lower bound for $B^{-1}$.** If $\mathrm{conv}\{\pm
\hat{\beta}_j\} \subseteq \mathcal{E}_{\sqrt{d}}(B)$ with $\|\hat{\beta}_j - \beta_j\| \le \varrho$
and convex weights $\mu_j \ge 0$, $\sum_j \mu_j = 1$ satisfy
$\lambda_m(\sum_j \mu_j \beta_j \beta_j^\top) \ge \lambda^*$, then for every $k < m$,
$\lambda_k(B^{-1}) \ge ((m - k)\lambda^* - 2\varrho^2) / (2d)$. -/
theorem principalEigenvalue_inv_ge_weighted {d J m : ℕ} [Nonempty (Fin J)]
    (hm_pos : 1 ≤ m) (hm : m ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)} {ϱ : ℝ}
    (hcov : symmConvexHull β_hat ⊆ quadEllipsoid B (Real.sqrt d))
    (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ)
    {μ : Fin J → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1)
    {lam_star : ℝ}
    (hlam : lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨m - 1, by omega⟩)
    (k : Fin d) (hk : (k : ℕ) < m) :
    (((m - (k : ℕ) : ℕ) : ℝ) * lam_star - 2 * ϱ ^ 2) / (2 * (d : ℝ)) ≤
      principalEigenvalue hB.inv.isHermitian.isSymm k := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let hBinv := hB.inv.isHermitian.isSymm
  by_cases hlam_pos : 0 < lam_star
  · let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d); set M := weightedOuterSum μ β
    let hM_sym := isSymmetric_toEuclideanLin_of_isSymm (isSymm_weightedOuterSum μ β)
    obtain ⟨W, hW_dim_raw, hW_low_raw⟩ :=
      hM_sym.exists_submodule_forall_unit_eigenvalue_le_re_inner hn ⟨m - 1, by omega⟩
    have hW_dim : Module.finrank ℝ W = m :=
      hW_dim_raw.trans (by dsimp; omega : (⟨m - 1, by omega⟩ : Fin d).1 + 1 = m)
    have hW_low : ∀ x ∈ W, ‖x‖ = 1 → lam_star ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := fun x hx hnx ↦ by
      have hre := hW_low_raw x hx hnx; rw [RCLike.re_to_real, real_inner_comm] at hre
      exact hlam.trans hre
    let hBinv_sym := isSymmetric_toEuclideanLin_of_isSymm hBinv
    set U := (hBinv_sym.eigenvectorBasis hn).spanIndices ↑(Finset.Ici k)
    have hU_dim : Module.finrank ℝ U = d - (k : ℕ) := by
      rw [(hBinv_sym.eigenvectorBasis hn).finrank_spanIndices, Fin.card_Ici]
    have hU_up : ∀ x ∈ U, ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ ≤ principalEigenvalue hBinv k * ‖x‖ ^ 2 :=
      fun x hxU ↦ by
        have hre := hBinv_sym.re_inner_apply_self_le_of_mem_spanIndices hn
          (fun _ hik ↦ hBinv_sym.eigenvalues_antitone hn (by simpa using hik)) hxU
        rwa [RCLike.re_to_real, real_inner_comm] at hre
    set V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := W ⊓ U
    have hV_dim_ge : m - (k : ℕ) ≤ Module.finrank ℝ V := by
      have hgrass :
          Module.finrank ℝ (W ⊔ U : Submodule ℝ _) + Module.finrank ℝ V = m + (d - k.1) := by
        rw [← hW_dim, ← hU_dim]; exact Submodule.finrank_sup_add_finrank_inf_eq W U
      have hsup_le : Module.finrank ℝ (W ⊔ U : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤ d := by
        simpa [hn] using Submodule.finrank_le (W ⊔ U)
      omega
    let bV := stdOrthonormalBasis ℝ V
    have hsum_low : ((m - (k : ℕ) : ℕ) : ℝ) * lam_star ≤ ∑ s : Fin (Module.finrank ℝ V),
        ⟪(bV s : EuclideanSpace ℝ (Fin d)),
          M.toEuclideanLin (bV s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      calc ((m - (k : ℕ) : ℕ) : ℝ) * lam_star
          ≤ (Module.finrank ℝ V : ℝ) * lam_star :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hV_dim_ge) hlam_pos.le
        _ = ∑ _ : Fin (Module.finrank ℝ V), lam_star := by simp
        _ ≤ ∑ s : Fin (Module.finrank ℝ V), ⟪(bV s : EuclideanSpace ℝ (Fin d)),
              M.toEuclideanLin (bV s : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
            refine Finset.sum_le_sum fun s _ ↦ hW_low _ (bV s).2.1 ?_
            rw [Submodule.norm_coe, bV.orthonormal.1 s]
    have hparseval : ∀ y : EuclideanSpace ℝ (Fin d), ∑ s : Fin (Module.finrank ℝ V),
        ⟪(bV s : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ^ 2 = ‖V.starProjection y‖ ^ 2 := fun y ↦ by
      let py : V := ⟨V.starProjection y, Submodule.starProjection_apply_mem V y⟩
      have hterm : ∀ s : Fin (Module.finrank ℝ V),
          ⟪(bV s : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ^ 2 = ‖⟪bV s, py⟫_ℝ‖ ^ 2 := fun s ↦ by
        have horth : ⟪(bV s : EuclideanSpace ℝ (Fin d)), Vᗮ.starProjection y⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal (bV s).2 (Submodule.starProjection_apply_mem Vᗮ y)
        have heq : ⟪(bV s : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = ⟪bV s, py⟫_ℝ := by
          conv_lhs => rw [eq_starProjection_add_orthogonal V y]
          rw [inner_add_right, horth, add_zero]; rfl
        rw [heq, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm]; exact bV.sum_sq_norm_inner_right py
    have hsum_eq : ∑ s : Fin (Module.finrank ℝ V), ⟪(bV s : EuclideanSpace ℝ (Fin d)),
          M.toEuclideanLin (bV s : EuclideanSpace ℝ (Fin d))⟫_ℝ =
        ∑ j : Fin J, μ j * ‖V.starProjection (β j)‖ ^ 2 := by
      simp_rw [M, inner_weightedOuterSum_eq]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.mul_sum, hparseval (β j)]
    obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin J ↦ ‖V.starProjection (β j)‖ ^ 2)
    have hconv_le : ∑ j : Fin J, μ j * ‖V.starProjection (β j)‖ ^ 2 ≤
        ‖V.starProjection (β j₀)‖ ^ 2 := by
      calc ∑ j : Fin J, μ j * ‖V.starProjection (β j)‖ ^ 2
          ≤ ∑ j : Fin J, μ j * ‖V.starProjection (β j₀)‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hμ_nn j)
            rw [← hj₀_max]
            exact Finset.le_sup' (fun l : Fin J ↦ ‖V.starProjection (β l)‖ ^ 2) (Finset.mem_univ j)
        _ = (∑ j : Fin J, μ j) * ‖V.starProjection (β j₀)‖ ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ‖V.starProjection (β j₀)‖ ^ 2 := by rw [hμ_sum, one_mul]
    set w₀ : EuclideanSpace ℝ (Fin d) := V.starProjection (β j₀)
    have hw₀_sq : ((m - (k : ℕ) : ℕ) : ℝ) * lam_star ≤ ‖w₀‖ ^ 2 :=
      hsum_low.trans (hsum_eq.trans_le hconv_le)
    have hmk_pos : 0 < ((m - (k : ℕ) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - k.1)
    have hw₀_pos : 0 < ‖w₀‖ :=
      by have : 0 < ‖w₀‖ ^ 2 := lt_of_lt_of_le (mul_pos hmk_pos hlam_pos) hw₀_sq
         nlinarith [norm_nonneg w₀]
    set x : EuclideanSpace ℝ (Fin d) := ‖w₀‖⁻¹ • w₀
    have hxU : x ∈ U := (V.smul_mem _ (Submodule.starProjection_apply_mem V (β j₀))).2
    have hnx : ‖x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw₀_pos, inv_mul_cancel₀ hw₀_pos.ne']
    have hx_inner : ⟪x, β j₀⟫_ℝ = ‖w₀‖ := by
      have horth : ⟪w₀, Vᗮ.starProjection (β j₀)⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem V (β j₀))
          (Submodule.starProjection_apply_mem Vᗮ (β j₀))
      have hw₀_inner : ⟪w₀, β j₀⟫_ℝ = ‖w₀‖ ^ 2 := by
        conv_lhs => rw [eq_starProjection_add_orthogonal V (β j₀)]
        rw [inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
      rw [real_inner_smul_left, hw₀_inner, sq, ← mul_assoc, inv_mul_cancel₀ hw₀_pos.ne', one_mul]
    have hstep1 : (1 / 2 : ℝ) * (((m - (k : ℕ) : ℕ) : ℝ) * lam_star) - ϱ ^ 2 ≤
        ⟪x, β_hat j₀⟫_ℝ ^ 2 := by
      have h := half_sq_inner_sub_le_sq_inner (herr j₀) x
      rw [hx_inner, hnx, one_pow, mul_one] at h; linarith
    have hstep2 : ⟪x, β_hat j₀⟫_ℝ ^ 2 ≤ (d : ℝ) * principalEigenvalue hBinv k := by
      calc ⟪x, β_hat j₀⟫_ℝ ^ 2 ≤ (d : ℝ) * ⟪x, B⁻¹.toEuclideanLin x⟫_ℝ :=
            sq_inner_le_mul_inner_inv_of_subset_quadEllipsoid hB hcov j₀ x
        _ ≤ (d : ℝ) * (principalEigenvalue hBinv k * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hU_up x hxU) hd_pos.le
        _ = (d : ℝ) * principalEigenvalue hBinv k := by rw [hnx, one_pow, mul_one]
    rw [div_le_iff₀ (by positivity)]; linarith
  · have hnum_np : ((m - (k : ℕ) : ℕ) : ℝ) * lam_star - 2 * ϱ ^ 2 ≤ 0 := by
      have h1 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (m - k.1)) (not_lt.mp hlam_pos)
      nlinarith [sq_nonneg ϱ]
    exact (div_nonpos_of_nonpos_of_nonneg hnum_np (by positivity)).trans
      (principalEigenvalue_pos_of_posDef hB.inv k).le

/-- **Sharp lower bound on the $m$-th principal eigenvalue of $B^{-1}$.** Specializing
`principalEigenvalue_inv_ge_weighted` to $k = m - 1$ (zero-indexed) yields
$\lambda_m(B^{-1}) \ge (\lambda^* - 2\varrho^2) / (2d)$. -/
theorem principalEigenvalue_inv_ge {d J m : ℕ} [Nonempty (Fin J)]
    (hm_pos : 1 ≤ m) (hm : m ≤ d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)} {ϱ : ℝ}
    (hcov : symmConvexHull β_hat ⊆ quadEllipsoid B (Real.sqrt d))
    (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ) {μ : Fin J → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_sum : ∑ j, μ j = 1) {lam_star : ℝ}
    (hlam : lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨m - 1, by omega⟩) :
    (lam_star - 2 * ϱ ^ 2) / (2 * (d : ℝ)) ≤
      principalEigenvalue hB.inv.isHermitian.isSymm ⟨m - 1, by omega⟩ := by
  have h := principalEigenvalue_inv_ge_weighted hm_pos hm hB hcov herr hμ_nn hμ_sum hlam
    ⟨m - 1, by omega⟩ (by dsimp; omega)
  simpa [show m - (⟨m - 1, by omega⟩ : Fin d).1 = 1 by dsimp; omega] using h

/-! ### Explicit nine-dimensional counterexample to the unscaled $2\sqrt{d}$ denominator -/

private theorem inner_diagonal_self {d : ℕ} (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (Matrix.diagonal w).toEuclideanLin x⟫_ℝ = ∑ i : Fin d, (x i) ^ 2 * w i := by
  have h := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) w x
  rw [RCLike.re_to_real, real_inner_comm] at h
  exact h.trans (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs])

private theorem principalEigenvalue_diagonal {d : ℕ} {w : Fin d → ℝ} (hw : Antitone w) :
    principalEigenvalue (Matrix.diagonal_transpose w) = w := by
  let hS := isSymmetric_toEuclideanLin_of_isSymm (Matrix.diagonal_transpose w)
  let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  refine hS.eigenvalues_eq_of_eigenbasis hn (EuclideanSpace.basisFun (Fin d) ℝ) hw fun i ↦ ?_
  ext k; simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.toLpLin_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = k <;> [ (subst h; simp); simp [Ne.symm h] ]
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem isJohnRoundingEllipsoid_diagonal_crossPolytope {d : ℕ} (hd : 1 ≤ d)
    {a : Fin d → ℝ} (ha : ∀ j, 0 < a j) :
    IsJohnRoundingEllipsoid (Matrix.diagonal fun j ↦ (d : ℝ) / (a j) ^ 2)
      (symmConvexHull fun j ↦ EuclideanSpace.single j (a j)) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set B := Matrix.diagonal fun j : Fin d ↦ (d : ℝ) / (a j) ^ 2
  set β_hat : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦ EuclideanSpace.single j (a j)
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr fun j ↦ div_pos hd_pos (sq_pos_of_pos (ha j))
  refine ⟨hB, ?_, ?_⟩
  · intro x hx; rw [mem_quadEllipsoid, one_pow, inner_diagonal_self] at hx
    have hsq_sum : ∑ j : Fin d, (|x j| / a j) ^ 2 ≤ 1 / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; refine (le_of_eq ?_).trans hx
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_pow, sq_abs]; ring
    have hl1 : ∑ j : Fin d, |x j| / a j ≤ 1 := by
      have hnn : 0 ≤ ∑ j : Fin d, (|x j| / a j - 1 / (d : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ j : Fin d, (|x j| / a j - 1 / (d : ℝ)) ^ 2 =
          (∑ j : Fin d, (|x j| / a j) ^ 2) - 2 * (1 / (d : ℝ)) * (∑ j : Fin d, |x j| / a j) +
            1 / (d : ℝ) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm1 : ∑ j : Fin d, 2 * (|x j| / a j) * (1 / (d : ℝ)) =
            2 * (1 / (d : ℝ)) * ∑ j : Fin d, |x j| / a j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        have hm2 : (d : ℝ) * (1 / (d : ℝ)) ^ 2 = 1 / (d : ℝ) := by field_simp [hd_pos.ne']
        rw [hm1, hm2]
      have hmul : 2 * (1 / (d : ℝ)) * (∑ j : Fin d, |x j| / a j) ≤ 2 * (1 / (d : ℝ)) := by linarith
      exact le_of_mul_le_mul_left (hmul.trans_eq (mul_one _).symm) (by positivity)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ symmConvexHull β_hat := by
      let j₀ : Fin d := ⟨0, by omega⟩
      rw [show (0 : EuclideanSpace ℝ (Fin d)) = (1 / 2 : ℝ) • β_hat j₀ + (1 / 2 : ℝ) • (-β_hat j₀)
        by simp]
      exact (convex_symmConvexHull β_hat) (mem_symmConvexHull_self β_hat j₀)
        (neg_mem_symmConvexHull_self β_hat j₀) (by positivity) (by positivity) (by ring)
    let c : Fin d → ℝ := fun j ↦ x j / a j
    have hc_abs : ∑ j : Fin d, |c j| ≤ 1 := by
      refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans hl1
      rw [abs_div, abs_of_pos (ha j)]
    have hx_eq : x = ∑ o : Option (Fin d),
        (Option.elim' (1 - ∑ j : Fin d, |c j|) (fun j ↦ |c j|) o) •
          (Option.elim' 0 (fun j ↦ if 0 ≤ c j then β_hat j else -β_hat j) o) := by
      rw [Fintype.sum_option, Option.elim'_none, Option.elim'_none, smul_zero, zero_add]
      have hx_sum : x = ∑ j : Fin d, c j • β_hat j := by
        ext i
        have hcomp : ∀ y : Fin d → EuclideanSpace ℝ (Fin d),
            (∑ j, y j) i = ∑ j, y j i := fun y ↦ by
          induction (Finset.univ : Finset (Fin d)) using Finset.induction with
          | empty => simp
          | insert k s hk ih => simp [hk, ih]
        rw [hcomp]
        have hterm : ∀ j : Fin d, (c j • β_hat j) i = if j = i then x i else 0 := fun j ↦ by
          rw [PiLp.smul_apply, smul_eq_mul]; by_cases hj : j = i
          · subst hj; simp [β_hat, c, EuclideanSpace.single, (ha j).ne']
          · simp [β_hat, EuclideanSpace.single, hj]
        simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hx_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [Option.elim'_some]
      split_ifs with hcj
      · rw [abs_of_nonneg hcj]
      · rw [abs_of_neg (lt_of_not_ge hcj), smul_neg, neg_smul, neg_neg]
    rw [hx_eq]; refine (convex_symmConvexHull β_hat).sum_mem ?_ (by simp [Fintype.sum_option]) ?_
    · rintro (_ | j) -
      · exact sub_nonneg.mpr hc_abs
      · exact abs_nonneg _
    · rintro (_ | j) -
      · exact h0_mem
      · dsimp; split_ifs
        · exact mem_symmConvexHull_self β_hat j
        · exact neg_mem_symmConvexHull_self β_hat j
  · refine convexHull_min ?_ (convex_quadEllipsoid hB (Real.sqrt d))
    intro z hz; rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    suffices hmem : β_hat j ∈ quadEllipsoid B (Real.sqrt d) by
      rcases Set.mem_insert_iff.mp hj with rfl | hj'
      · exact hmem
      · rw [Set.mem_singleton_iff.mp hj', neg_mem_quadEllipsoid]; exact hmem
    rw [mem_quadEllipsoid, Real.sq_sqrt (Nat.cast_nonneg d), inner_diagonal_self]
    have hsingle : ∑ i : Fin d, (β_hat j i) ^ 2 * ((d : ℝ) / (a i) ^ 2) = (d : ℝ) := by
      rw [Finset.sum_eq_single j]
      · have hval : β_hat j j = a j := by simp [β_hat, EuclideanSpace.single]
        rw [hval]; field_simp [(ha j).ne']
      · intro i _ hij; simp [β_hat, EuclideanSpace.single, hij]
      · intro hj_abs; exact absurd (Finset.mem_univ j) hj_abs
    exact hsingle.le

/-- **Nine-dimensional counterexample to the unscaled $2\sqrt{d}$ eigenvalue denominator.** In
dimension $d = 9$ with target dimension $m = 1$ and $J = 9$ spanning vectors, there exist a
one-dimensional subspace $\mathcal{I} \subseteq \mathbb{R}^9$, vectors $\beta_j \in \mathcal{I}$
and $\hat{\beta}_j \in \mathbb{R}^9$, a Fritz John $\sqrt{9}$-rounding ellipsoid $B$ for
$\mathrm{conv}\{\pm \hat{\beta}_j\}$, convex weights $\mu$, and parameters $\varrho = 1$,
$\lambda^* = 100 > 2\varrho^2$ satisfying every assumption of the rounding theorem while
$\lambda_1(B^{-1}) = 100 / 9 < 49 / 3 = (\lambda^* - 2\varrho^2) / (2\sqrt{9})$. -/
theorem exists_counterexample_lambdam_sqrt_bound :
    ∃ (ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin 9))) (B : Matrix (Fin 9) (Fin 9) ℝ)
      (β β_hat : Fin 9 → EuclideanSpace ℝ (Fin 9)) (μ : Fin 9 → ℝ) (ϱ lam_star : ℝ)
      (hJohn : IsJohnRoundingEllipsoid B (symmConvexHull β_hat)),
      Module.finrank ℝ ℐ = 1 ∧ Submodule.span ℝ (Set.range β_hat) = ⊤ ∧ (∀ j, β j ∈ ℐ) ∧
      0 < ϱ ∧ (∀ j, ‖β_hat j - β j‖ ≤ ϱ) ∧ (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧
      2 * ϱ ^ 2 < lam_star ∧
      lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨0, by decide⟩ ∧
      principalEigenvalue hJohn.posDef.inv.isHermitian.isSymm ⟨0, by decide⟩ <
        (lam_star - 2 * ϱ ^ 2) / (2 * Real.sqrt 9) := by
  let e₀ : EuclideanSpace ℝ (Fin 9) := EuclideanSpace.single 0 1
  let ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin 9)) := Submodule.span ℝ {e₀}
  let a : Fin 9 → ℝ := fun j ↦ if j = 0 then 10 else 1
  let B : Matrix (Fin 9) (Fin 9) ℝ := Matrix.diagonal fun j ↦ (9 : ℝ) / (a j) ^ 2
  let β : Fin 9 → EuclideanSpace ℝ (Fin 9) :=
    fun j ↦ if j = 0 then EuclideanSpace.single 0 10 else 0
  let β_hat : Fin 9 → EuclideanSpace ℝ (Fin 9) := fun j ↦ EuclideanSpace.single j (a j)
  let μ : Fin 9 → ℝ := Pi.single 0 1
  have ha : ∀ j : Fin 9, 0 < a j := fun j ↦ by dsimp [a]; split_ifs <;> norm_num
  have hJohn := isJohnRoundingEllipsoid_diagonal_crossPolytope (by decide) ha
  refine ⟨ℐ, B, β, β_hat, μ, 1, 100, hJohn, ?_, ?_, ?_, by norm_num, ?_, ?_, ?_, by norm_num,
    ?_, ?_⟩
  · exact finrank_span_singleton fun h0 ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 9) ↦ v 0) h0; simp [e₀] at this
  · rw [eq_top_iff]; intro x _; rw [← (EuclideanSpace.basisFun (Fin 9) ℝ).sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hbasis : (EuclideanSpace.basisFun (Fin 9) ℝ) j = (a j)⁻¹ • β_hat j := by
      ext i; simp [EuclideanSpace.basisFun_apply, β_hat, EuclideanSpace.single, (ha j).ne']
    rw [hbasis]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro j; dsimp [β]; split_ifs with hj
    · rw [show EuclideanSpace.single (0 : Fin 9) (10 : ℝ) = (10 : ℝ) • e₀ by
        ext i; simp [e₀, EuclideanSpace.single, mul_ite]]
      exact Submodule.smul_mem ℐ 10 (Submodule.subset_span rfl)
    · exact Submodule.zero_mem ℐ
  · intro j; dsimp [β_hat, β, a]; split_ifs with hj
    · subst hj; simp
    · simp only [sub_zero]
      rw [← EuclideanSpace.basisFun_apply, (EuclideanSpace.basisFun (Fin 9) ℝ).orthonormal.1 j]
  · intro j; by_cases hj : j = 0 <;> simp [μ, hj]
  · simp [μ]
  · let wM : Fin 9 → ℝ := fun j ↦ if j = 0 then 100 else 0
    have hM_eq : weightedOuterSum μ β = Matrix.diagonal wM := by
      ext i k; rw [weightedOuterSum_apply, Finset.sum_eq_single 0]
      · by_cases hi : i = 0 <;> by_cases hk : k = 0 <;>
          simp [μ, β, wM, EuclideanSpace.single, hi, hk, Matrix.diagonal_apply, eq_comm]
        norm_num
      · intro j _ hj0; simp [μ, Pi.single_eq_of_ne hj0]
      · simp
    have hanti_M : Antitone wM := fun i k hik ↦ by
      dsimp [wM]; by_cases hi : i = 0 <;> by_cases hk : k = 0 <;> [simp [hi, hk]; simp [hi, hk];
        exact absurd (Fin.le_zero_iff.mp (hk ▸ hik)) hi; simp [hi, hk]]
    have heig := LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin hM_eq)
      (isSymmetric_toEuclideanLin_of_isSymm (isSymm_weightedOuterSum μ β))
      (isSymmetric_toEuclideanLin_of_isSymm (Matrix.diagonal_transpose wM))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 9))
    have hval := congrFun (heig.trans (principalEigenvalue_diagonal hanti_M)) ⟨0, by decide⟩
    dsimp [principalEigenvalue] at hval ⊢; rw [hval]; norm_num [wM]
  · let winv : Fin 9 → ℝ := fun j ↦ if j = 0 then (100 / 9 : ℝ) else (1 / 9 : ℝ)
    have hBinv_eq : B⁻¹ = Matrix.diagonal winv := by
      refine Matrix.inv_eq_left_inv ?_; dsimp [B, winv, a]; rw [Matrix.diagonal_mul_diagonal]
      ext i k; by_cases hik : i = k
      · subst hik; by_cases hi : i = 0
        · simp [hi]; norm_num
        · simp [hi]
      · simp [hik]
    have hanti_inv : Antitone winv := fun i k hik ↦ by
      dsimp [winv]; by_cases hi : i = 0 <;> by_cases hk : k = 0 <;>
        [simp [hi, hk]; (simp only [hi, hk, ↓reduceIte]; norm_num);
          exact absurd (Fin.le_zero_iff.mp (hk ▸ hik)) hi; simp [hi, hk]]
    have heig := LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin hBinv_eq)
      (isSymmetric_toEuclideanLin_of_isSymm hJohn.posDef.inv.isHermitian.isSymm)
      (isSymmetric_toEuclideanLin_of_isSymm (Matrix.diagonal_transpose winv))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 9))
    have hval :
        principalEigenvalue hJohn.posDef.inv.isHermitian.isSymm ⟨0, by decide⟩ = 100 / 9 := by
      have h0 := congrFun (heig.trans (principalEigenvalue_diagonal hanti_inv)) ⟨0, by decide⟩
      simpa [principalEigenvalue, winv] using h0
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hval, hsqrt9]; norm_num

/-! ### Subspace projector Frobenius error bounds and non-vacuous instantiation -/

private theorem trace_orthoProjMatrix_mul_rankOneOuter {d : ℕ}
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d)) :
    (orthoProjMatrix K * rankOneOuter u).trace = ‖K.starProjection u‖ ^ 2 := by
  have htr : (orthoProjMatrix K * rankOneOuter u).trace =
      ⟪u, (orthoProjMatrix K).toEuclideanLin u⟫_ℝ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneOuter_apply,
      Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr, toEuclideanLin_orthoProjMatrix]
  have horth : ⟪Kᗮ.starProjection u, K.starProjection u⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem K u)
      (Submodule.starProjection_apply_mem Kᗮ u)
  conv_lhs => lhs; rw [eq_starProjection_add_orthogonal K u]
  rw [inner_add_left, horth, add_zero, real_inner_self_eq_norm_sq]

/-- Outer-product decomposition of `orthoProjMatrix` in any orthonormal basis of $K$. -/
theorem orthoProjMatrix_eq_sum_rankOneOuter {d : ℕ} {ι : Type*} [Fintype ι]
    {K : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (b : OrthonormalBasis ι ℝ K) :
    orthoProjMatrix K = ∑ s : ι, rankOneOuter (b s : EuclideanSpace ℝ (Fin d)) := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) ?_; ext x : 1
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_orthoProjMatrix, map_sum, sum_apply]
  let px : K := ⟨K.starProjection x, Submodule.starProjection_apply_mem K x⟩
  have hpx : K.starProjection x = ∑ s : ι, ⟪b s, px⟫_ℝ • (b s : EuclideanSpace ℝ (Fin d)) := by
    have h := congrArg (Submodule.subtype K) (b.sum_repr' px).symm
    simpa [map_sum, map_smul] using h
  rw [hpx]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, toEuclideanLin_rankOneOuter]
  have horth : ⟪(b s : EuclideanSpace ℝ (Fin d)), Kᗮ.starProjection x⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (b s).2 (Submodule.starProjection_apply_mem Kᗮ x)
  have heq : ⟪b s, px⟫_ℝ = ⟪(b s : EuclideanSpace ℝ (Fin d)), x⟫_ℝ := by
    conv_rhs => rw [eq_starProjection_add_orthogonal K x]
    rw [inner_add_right, horth, add_zero]; rfl
  rw [heq]

/-- Trace identity $\mathrm{Tr}[(\hat{\Pi} - \Pi^*)^2] = 2\,\mathrm{Tr}[(I - \Pi^*) \hat{\Pi}]$ for
equidimensional subspaces. -/
theorem subspaceError_eq_two_mul_trace_orthogonal_mul {d m : ℕ}
    {ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hℐ : Module.finrank ℝ ℐ = m) (hℐ_hat : Module.finrank ℝ ℐ_hat = m) :
    subspaceError ℐ ℐ_hat = 2 * (orthoProjMatrix ℐᗮ * orthoProjMatrix ℐ_hat).trace := by
  set P := orthoProjMatrix ℐ; set P_hat := orthoProjMatrix ℐ_hat
  have hsq : (P_hat - P) ^ 2 = P_hat - P_hat * P - P * P_hat + P := by
    rw [sq, sub_mul, mul_sub, mul_sub, orthoProjMatrix_mul_self, orthoProjMatrix_mul_self]; abel
  rw [subspaceError_eq_trace_sq, hsq, orthoProjMatrix_orthogonal, sub_mul, one_mul,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_mul_comm P_hat P, trace_orthoProjMatrix, trace_orthoProjMatrix, hℐ, hℐ_hat]; ring

/-- Orthonormal-basis residual representation of `subspaceError` along $\hat{\mathcal{I}}$. -/
theorem subspaceError_eq_two_mul_sum_sq_norm_orthogonal {d m : ℕ} {ι : Type*} [Fintype ι]
    {ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hℐ : Module.finrank ℝ ℐ = m) (hℐ_hat : Module.finrank ℝ ℐ_hat = m)
    (b : OrthonormalBasis ι ℝ ℐ_hat) :
    subspaceError ℐ ℐ_hat = 2 * ∑ s : ι, ‖ℐᗮ.starProjection (b s)‖ ^ 2 := by
  rw [subspaceError_eq_two_mul_trace_orthogonal_mul hℐ hℐ_hat,
    orthoProjMatrix_eq_sum_rankOneOuter b, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [trace_orthoProjMatrix_mul_rankOneOuter]

/-- Dual orthonormal-basis residual representation of `subspaceError` along $\mathcal{I}^\perp$. -/
theorem subspaceError_eq_two_mul_sum_sq_norm_proj {d m : ℕ} {κ : Type*} [Fintype κ]
    {ℐ ℐ_hat : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (hℐ : Module.finrank ℝ ℐ = m) (hℐ_hat : Module.finrank ℝ ℐ_hat = m)
    (b_orth : OrthonormalBasis κ ℝ ℐᗮ) :
    subspaceError ℐ ℐ_hat = 2 * ∑ t : κ, ‖ℐ_hat.starProjection (b_orth t)‖ ^ 2 := by
  rw [subspaceError_eq_two_mul_trace_orthogonal_mul hℐ hℐ_hat, Matrix.trace_mul_comm,
    orthoProjMatrix_eq_sum_rankOneOuter b_orth, Matrix.mul_sum, Matrix.trace_sum]
  simp_rw [trace_orthoProjMatrix_mul_rankOneOuter]

private theorem norm_orthogonal_eigenvector_sq_le {d J : ℕ} [Nonempty (Fin J)]
    {ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)} {ϱ : ℝ}
    (hβ : ∀ j, β j ∈ ℐ) (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ)
    (hin : quadEllipsoid B 1 ⊆ symmConvexHull β_hat) (k : Fin d) :
    ‖ℐᗮ.starProjection (((isSymmetric_toEuclideanLin_of_isSymm
        hB.inv.isHermitian.isSymm).eigenvectorBasis
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))) k)‖ ^ 2 ≤
      ϱ ^ 2 / principalEigenvalue hB.inv.isHermitian.isSymm k := by
  let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  let hBinv := hB.inv.isHermitian.isSymm
  let hBinv_sym := isSymmetric_toEuclideanLin_of_isSymm hBinv
  set u := (hBinv_sym.eigenvectorBasis hn) k; set lam := principalEigenvalue hBinv k
  have hlam_pos : 0 < lam := principalEigenvalue_pos_of_posDef hB.inv k
  set w := ℐᗮ.starProjection u
  by_cases hw : w = 0
  · rw [hw, norm_zero, zero_pow two_ne_zero]; exact div_nonneg (sq_nonneg ϱ) hlam_pos.le
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set v : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
    have hv_orth : v ∈ ℐᗮ := ℐᗮ.smul_mem _ (Submodule.starProjection_apply_mem ℐᗮ u)
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    have hv_inv : ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤ ϱ ^ 2 :=
      inner_inv_le_sq_of_mem_orthogonal hβ herr hB hin hv_orth hv_norm
    have hu_eig : B⁻¹.toEuclideanLin u = lam • u := hBinv_sym.apply_eigenvectorBasis hn k
    have hvu : ⟪v, u⟫_ℝ = ‖w‖ := by
      have horth : ⟪w, ℐ.starProjection u⟫_ℝ = 0 :=
        Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem ℐ u)
          (Submodule.starProjection_apply_mem ℐᗮ u)
      have hwu : ⟪w, u⟫_ℝ = ‖w‖ ^ 2 := by
        conv_lhs => rhs; rw [eq_starProjection_add_orthogonal ℐ u]
        rw [inner_add_right, horth, zero_add, real_inner_self_eq_norm_sq]
      rw [real_inner_smul_left, hwu, sq, ← mul_assoc, inv_mul_cancel₀ hw_pos.ne', one_mul]
    have hpair : ⟪v, B⁻¹.toEuclideanLin u⟫_ℝ = lam * ‖w‖ := by
      rw [hu_eig, real_inner_smul_right, hvu]
    have hBBinv : B.toEuclideanLin (B⁻¹.toEuclideanLin u) = u := by
      have hunit : IsUnit B.det := hB.det_pos.ne'.isUnit
      have hmul : B.toEuclideanLin (B⁻¹.toEuclideanLin u) = (B * B⁻¹).toEuclideanLin u := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      rw [hmul, Matrix.mul_nonsing_inv B hunit, Matrix.toLpLin_one, LinearMap.id_apply]
    have hu_inv : ⟪B⁻¹.toEuclideanLin u, u⟫_ℝ = lam := by
      rw [hu_eig, real_inner_smul_left, real_inner_self_eq_norm_sq,
        (hBinv_sym.eigenvectorBasis hn).orthonormal.1 k, one_pow, mul_one]
    have hcs := sq_inner_le_inner_inv_mul_inner hB v (B⁻¹.toEuclideanLin u)
    rw [hpair, hBBinv, hu_inv] at hcs
    have hprod : (lam * ‖w‖) ^ 2 ≤ ϱ ^ 2 * lam :=
      hcs.trans (mul_le_mul_of_nonneg_right hv_inv hlam_pos.le)
    rw [le_div_iff₀ hlam_pos]; nlinarith

private theorem harmonicSum_le_sqrt_succ :
    ∀ m : ℕ, 1 ≤ m → ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ ≤ Real.sqrt ((m : ℝ) + 1)
  | 0, hm => by omega
  | n + 1, _ => by
    by_cases hn4 : n < 4
    · interval_cases n
      · simp [Real.le_sqrt_of_sq_le]
      · rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
          Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; exact Real.le_sqrt_of_sq_le (by norm_num)
      · rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; exact Real.le_sqrt_of_sq_le (by norm_num)
      · rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
          Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]; exact Real.le_sqrt_of_sq_le (by norm_num)
    · have hn_ge : 4 ≤ n := not_lt.mp hn4; have ih := harmonicSum_le_sqrt_succ n (by omega)
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]; set K : ℝ := (n : ℝ) + 1
      have hK5 : 5 ≤ K := by
        have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
        linarith
      rw [show ((n + 1 : ℕ) : ℝ) = K by push_cast; rfl]
      have hsqK : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith)
      have hsqK1 : Real.sqrt (K + 1) ^ 2 = K + 1 := Real.sq_sqrt (by linarith)
      have hprod : Real.sqrt K * Real.sqrt (K + 1) ≤ K + 1 := by
        have hp_sq : (Real.sqrt K * Real.sqrt (K + 1)) ^ 2 ≤ (K + 1) ^ 2 := by
          rw [mul_pow, hsqK, hsqK1]; nlinarith
        nlinarith [Real.sqrt_nonneg K, Real.sqrt_nonneg (K + 1)]
      have hsum_le : Real.sqrt (K + 1) + Real.sqrt K ≤ K := by
        have hs_sq : (Real.sqrt (K + 1) + Real.sqrt K) ^ 2 ≤ K ^ 2 := by
          nlinarith [sq_nonneg (K - 5)]
        nlinarith [Real.sqrt_nonneg K, Real.sqrt_nonneg (K + 1)]
      have hstep : K⁻¹ ≤ Real.sqrt (K + 1) - Real.sqrt K := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        calc (1 : ℝ) = (Real.sqrt (K + 1) - Real.sqrt K) * (Real.sqrt (K + 1) + Real.sqrt K) := by
              nlinarith
          _ ≤ (Real.sqrt (K + 1) - Real.sqrt K) * K :=
              mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
      linarith

/-- For $1 \le m < d$, the harmonic sum $\sum_{r=1}^m r^{-1}$ is at most $\sqrt{d}$. -/
theorem harmonicSum_le_sqrt {m d : ℕ} (hm_pos : 1 ≤ m) (hm_lt : m < d) :
    ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ ≤ Real.sqrt d :=
  (harmonicSum_le_sqrt_succ m hm_pos).trans
    (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + 1 ≤ d)))

/-- **Subspace projector Frobenius error bound.** Under a Fritz John $\sqrt{d}$-rounding ellipsoid
for $\mathrm{conv}\{\pm \hat{\beta}_j\}$ with $\|\hat{\beta}_j - \beta_j\| \le \varrho$,
$\beta_j \in \mathcal{I}$, $\dim \mathcal{I} = m$, and convex weights $\mu$ satisfying
$\lambda_m(\sum_j \mu_j \beta_j \beta_j^\top) \ge \lambda^* > 2\varrho^2$, the top-$m$ eigenspace
estimator of $B^{-1}$ satisfies
$\|\hat{\Pi} - \Pi^*\|_F^2 \le 4 \varrho^2 d \sqrt{d} / (\lambda^* - 2\varrho^2)$. -/
theorem frobenius_sq_topEigenProjector_sub_le {d J m : ℕ} [Nonempty (Fin J)]
    (hm_pos : 1 ≤ m) (hm : m ≤ d)
    {ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ ℐ = m)
    {B : Matrix (Fin d) (Fin d) ℝ} {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hJohn : IsJohnRoundingEllipsoid B (symmConvexHull β_hat))
    {ϱ : ℝ} (hβ : ∀ j, β j ∈ ℐ) (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ)
    {μ : Fin J → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1) {lam_star : ℝ}
    (hlam : lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨m - 1, by omega⟩)
    (hlam_gt : 2 * ϱ ^ 2 < lam_star) :
    subspaceError ℐ (topEigenSubspace hJohn.posDef.inv.isHermitian.isSymm m) ≤
      4 * ϱ ^ 2 * (d : ℝ) * Real.sqrt d / (lam_star - 2 * ϱ ^ 2) := by
  let hBinv := hJohn.posDef.inv.isHermitian.isSymm
  have hgap : 0 < lam_star - 2 * ϱ ^ 2 := sub_pos.mpr hlam_gt
  rcases Nat.lt_or_eq_of_le hm with hm_lt | rfl
  · have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
    let b := (isSymmetric_toEuclideanLin_of_isSymm hBinv).eigenvectorBasis hn
    let S_fin : Finset (Fin d) := Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < m)
    have herr_sum : subspaceError ℐ (topEigenSubspace hBinv m) =
        2 * ∑ k ∈ S_fin, ‖ℐᗮ.starProjection (b k)‖ ^ 2 := by
      rw [subspaceError_eq_two_mul_trace_orthogonal_mul hdim (finrank_topEigenSubspace hBinv hm),
        ← topEigenProjector_def, topEigenProjector_eq_sum_rankOneOuter, Matrix.mul_sum,
        Matrix.trace_sum]; simp_rw [trace_orthoProjMatrix_mul_rankOneOuter]; rfl
    have hterm_le : ∀ k ∈ S_fin, ‖ℐᗮ.starProjection (b k)‖ ^ 2 ≤
        (2 * ϱ ^ 2 * (d : ℝ) / (lam_star - 2 * ϱ ^ 2)) * ((m - (k : ℕ) : ℕ) : ℝ)⁻¹ := by
      intro k hk; have hk_lt : (k : ℕ) < m := (Finset.mem_filter.mp hk).2
      have hmk_ge_r : (1 : ℝ) ≤ ((m - (k : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m - k.1)
      have hmk_pos : 0 < ((m - (k : ℕ) : ℕ) : ℝ) := by linarith
      have heig_ge := principalEigenvalue_inv_ge_weighted hm_pos hm hJohn.posDef hJohn.2.2 herr
        hμ_nn hμ_sum hlam k hk_lt
      have hnum_ge : ((m - (k : ℕ) : ℕ) : ℝ) * (lam_star - 2 * ϱ ^ 2) ≤
          ((m - (k : ℕ) : ℕ) : ℝ) * lam_star - 2 * ϱ ^ 2 := by nlinarith [sq_nonneg ϱ]
      have hlow : ((m - (k : ℕ) : ℕ) : ℝ) * (lam_star - 2 * ϱ ^ 2) / (2 * (d : ℝ)) ≤
          principalEigenvalue hBinv k :=
        (div_le_div_of_nonneg_right hnum_ge (by positivity)).trans heig_ge
      have hlow_pos : 0 < ((m - (k : ℕ) : ℕ) : ℝ) * (lam_star - 2 * ϱ ^ 2) / (2 * (d : ℝ)) :=
        div_pos (mul_pos hmk_pos hgap) (by positivity)
      refine (norm_orthogonal_eigenvector_sq_le hJohn.posDef hβ herr hJohn.2.1 k).trans
        ((div_le_div_of_nonneg_left (sq_nonneg ϱ) hlow_pos hlow).trans_eq ?_)
      field_simp [hgap.ne', hd_pos.ne', hmk_pos.ne']
    have hbij : ∑ k ∈ S_fin, ((m - (k : ℕ) : ℕ) : ℝ)⁻¹ = ∑ r ∈ Finset.Icc 1 m, (r : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun (k : Fin d) (_ : k ∈ S_fin) ↦ m - (k : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro k hk
        have := (Finset.mem_filter.mp hk).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro r hr; obtain ⟨hr1, hrm⟩ := Finset.mem_Icc.mp hr
        refine ⟨⟨m - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
          [ (dsimp; omega); (dsimp; omega) ]
    rw [herr_sum]
    calc 2 * ∑ k ∈ S_fin, ‖ℐᗮ.starProjection (b k)‖ ^ 2
        ≤ 2 * ∑ k ∈ S_fin,
            (2 * ϱ ^ 2 * (d : ℝ) / (lam_star - 2 * ϱ ^ 2)) * ((m - (k : ℕ) : ℕ) : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = 2 * ((2 * ϱ ^ 2 * (d : ℝ) / (lam_star - 2 * ϱ ^ 2)) *
            ∑ k ∈ S_fin, ((m - (k : ℕ) : ℕ) : ℝ)⁻¹) := by rw [← Finset.mul_sum]
      _ ≤ 2 * ((2 * ϱ ^ 2 * (d : ℝ) / (lam_star - 2 * ϱ ^ 2)) * Real.sqrt d) := by
          rw [hbij]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (harmonicSum_le_sqrt hm_pos hm_lt) (by positivity))
            (by positivity)
      _ = 4 * ϱ ^ 2 * (d : ℝ) * Real.sqrt d / (lam_star - 2 * ϱ ^ 2) := by ring
  · have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m :=
      finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m)
    have hℐ_top : ℐ = ⊤ := Submodule.eq_top_of_finrank_eq (hdim.trans hE.symm)
    have hhat_top : topEigenSubspace hBinv m = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_topEigenSubspace hBinv le_rfl).trans hE.symm)
    rw [hℐ_top, hhat_top, subspaceError_self]; positivity

/-- Matrix Frobenius-norm form of `frobenius_sq_topEigenProjector_sub_le` in terms of
`topEigenProjector` and `orthoProjMatrix`. -/
theorem norm_topEigenProjector_sub_orthoProjMatrix_sq_le {d J m : ℕ} [Nonempty (Fin J)]
    (hm_pos : 1 ≤ m) (hm : m ≤ d)
    {ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ ℐ = m)
    {B : Matrix (Fin d) (Fin d) ℝ} {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hJohn : IsJohnRoundingEllipsoid B (symmConvexHull β_hat))
    {ϱ : ℝ} (hβ : ∀ j, β j ∈ ℐ) (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ)
    {μ : Fin J → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1) {lam_star : ℝ}
    (hlam : lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨m - 1, by omega⟩)
    (hlam_gt : 2 * ϱ ^ 2 < lam_star) :
    ‖topEigenProjector hJohn.posDef.inv.isHermitian.isSymm m - orthoProjMatrix ℐ‖ ^ 2 ≤
      4 * ϱ ^ 2 * (d : ℝ) * Real.sqrt d / (lam_star - 2 * ϱ ^ 2) := by
  simpa only [topEigenProjector_def, ← subspaceError_def] using
    frobenius_sq_topEigenProjector_sub_le hm_pos hm hdim hJohn hβ herr hμ_nn hμ_sum hlam hlam_gt

/-- **Dimension-refined subspace projector Frobenius error bound** with $(d - m) d$ scaling:
$\|\hat{\Pi} - \Pi^*\|_F^2 \le 4 \varrho^2 (d - m) d / (\lambda^* - 2\varrho^2)$. -/
theorem frobenius_sq_topEigenProjector_sub_le_four_mul_sq {d J m : ℕ} [Nonempty (Fin J)]
    (hm_pos : 1 ≤ m) (hm : m ≤ d)
    {ℐ : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hdim : Module.finrank ℝ ℐ = m)
    {B : Matrix (Fin d) (Fin d) ℝ} {β β_hat : Fin J → EuclideanSpace ℝ (Fin d)}
    (hJohn : IsJohnRoundingEllipsoid B (symmConvexHull β_hat))
    {ϱ : ℝ} (hβ : ∀ j, β j ∈ ℐ) (herr : ∀ j, ‖β_hat j - β j‖ ≤ ϱ)
    {μ : Fin J → ℝ} (hμ_nn : ∀ j, 0 ≤ μ j) (hμ_sum : ∑ j, μ j = 1) {lam_star : ℝ}
    (hlam : lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨m - 1, by omega⟩)
    (hlam_gt : 2 * ϱ ^ 2 < lam_star) :
    subspaceError ℐ (topEigenSubspace hJohn.posDef.inv.isHermitian.isSymm m) ≤
      4 * ϱ ^ 2 * ((d - m : ℕ) : ℝ) * (d : ℝ) / (lam_star - 2 * ϱ ^ 2) := by
  let hBinv := hJohn.posDef.inv.isHermitian.isSymm
  let hn := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)
  let hBinv_sym := isSymmetric_toEuclideanLin_of_isSymm hBinv
  let b := hBinv_sym.eigenvectorBasis hn
  have hgap : 0 < lam_star - 2 * ϱ ^ 2 := sub_pos.mpr hlam_gt
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let k_m : Fin d := ⟨m - 1, by omega⟩
  have hlam_m_ge :=
    principalEigenvalue_inv_ge hm_pos hm hJohn.posDef hJohn.2.2 herr hμ_nn hμ_sum hlam
  have hlow_pos : 0 < (lam_star - 2 * ϱ ^ 2) / (2 * (d : ℝ)) := div_pos hgap (by positivity)
  have hlam_m_pos : 0 < principalEigenvalue hBinv k_m := lt_of_lt_of_le hlow_pos hlam_m_ge
  let b_orth := stdOrthonormalBasis ℝ ℐᗮ
  have horth_dim : Module.finrank ℝ ℐᗮ = d - m := by
    have h := ℐ.finrank_add_finrank_orthogonal; rw [hdim, hn] at h; omega
  rw [subspaceError_eq_two_mul_sum_sq_norm_proj hdim (finrank_topEigenSubspace hBinv hm) b_orth]
  have hunit_bound : ∀ t : Fin (Module.finrank ℝ ℐᗮ),
      ‖(topEigenSubspace hBinv m).starProjection (b_orth t)‖ ^ 2 ≤
        2 * ϱ ^ 2 * (d : ℝ) / (lam_star - 2 * ϱ ^ 2) := fun t ↦ by
    set v : EuclideanSpace ℝ (Fin d) := (b_orth t : EuclideanSpace ℝ (Fin d))
    have hv_norm : ‖v‖ = 1 := by rw [Submodule.norm_coe, b_orth.orthonormal.1 t]
    have hv_inv : ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ ≤ ϱ ^ 2 :=
      inner_inv_le_sq_of_mem_orthogonal hβ herr hJohn.posDef hJohn.2.1 (b_orth t).2 hv_norm
    let S_fin := Finset.univ.filter (fun k : Fin d ↦ (k : ℕ) < m)
    have hproj_sq : ‖(topEigenSubspace hBinv m).starProjection v‖ ^ 2 =
        ∑ k ∈ S_fin, ‖b.repr v k‖ ^ 2 := by
      rw [topEigenSubspace_def, starProjection_spanIndices_eq_sum, ← real_inner_self_eq_norm_sq,
        b.orthonormal.inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, RCLike.conj_to_real, sq]
    have hquad := hBinv_sym.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hn v
    rw [RCLike.re_to_real, real_inner_comm] at hquad
    have hmul_le : principalEigenvalue hBinv k_m *
          ‖(topEigenSubspace hBinv m).starProjection v‖ ^ 2 ≤ ϱ ^ 2 := by
      rw [hproj_sq, Finset.mul_sum]
      calc ∑ k ∈ S_fin, principalEigenvalue hBinv k_m * ‖b.repr v k‖ ^ 2
          ≤ ∑ k ∈ S_fin, principalEigenvalue hBinv k * ‖b.repr v k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hk_lt : (k : ℕ) < m := (Finset.mem_filter.mp hk).2
            refine principalEigenvalue_antitone hBinv ?_; rw [Fin.le_def]; dsimp [k_m]; omega
        _ ≤ ∑ k : Fin d, principalEigenvalue hBinv k * ‖b.repr v k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦
              mul_nonneg (principalEigenvalue_pos_of_posDef hJohn.posDef.inv k).le (sq_nonneg _)
        _ = ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ := hquad.symm
        _ ≤ ϱ ^ 2 := hv_inv
    have hdiv1 : ‖(topEigenSubspace hBinv m).starProjection v‖ ^ 2 ≤
        ϱ ^ 2 / principalEigenvalue hBinv k_m := (le_div_iff₀ hlam_m_pos).mpr (by linarith)
    refine hdiv1.trans ((div_le_div_of_nonneg_left (sq_nonneg ϱ) hlow_pos hlam_m_ge).trans_eq ?_)
    field_simp [hgap.ne', hd_pos.ne']
  calc 2 * ∑ t : Fin (Module.finrank ℝ ℐᗮ),
          ‖(topEigenSubspace hBinv m).starProjection (b_orth t)‖ ^ 2
      ≤ 2 * ∑ _ : Fin (Module.finrank ℝ ℐᗮ), (2 * ϱ ^ 2 * (d : ℝ) / (lam_star - 2 * ϱ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hunit_bound t) (by positivity)
    _ = 4 * ϱ ^ 2 * ((d - m : ℕ) : ℝ) * (d : ℝ) / (lam_star - 2 * ϱ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, horth_dim, nsmul_eq_mul]; ring

/-- **Non-vacuous intended-domain witness** in $\mathbb{R}^3$ ($d = 3$, $m = 2$, $J = 3$) with
genuine positive perturbation radius $\varrho > 0$, non-trivial two-dimensional target subspace
`targetSubspace T`, and explicit Fritz John $\sqrt{3}$-rounding ellipsoid satisfying all hypotheses
and conclusions of `frobenius_sq_topEigenProjector_sub_le`. -/
theorem exists_nonvacuous_theorem3_witness :
    ∃ (T : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
      (β β_hat : Fin 3 → EuclideanSpace ℝ (Fin 3)) (μ : Fin 3 → ℝ) (ϱ lam_star : ℝ)
      (hJohn : IsJohnRoundingEllipsoid B (symmConvexHull β_hat)),
      Module.finrank ℝ (targetSubspace T) = 2 ∧ Submodule.span ℝ (Set.range β_hat) = ⊤ ∧
      (∀ j, β j ∈ targetSubspace T) ∧ 0 < ϱ ∧ (∃ j, β_hat j ≠ β j) ∧ (∀ j, ‖β_hat j - β j‖ ≤ ϱ) ∧
      (∀ j, 0 ≤ μ j) ∧ ∑ j, μ j = 1 ∧ 2 * ϱ ^ 2 < lam_star ∧
      lam_star ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨1, by decide⟩ ∧
      subspaceError (targetSubspace T) (topEigenSubspace hJohn.posDef.inv.isHermitian.isSymm 2) ≤
        4 * ϱ ^ 2 * (3 : ℝ) * Real.sqrt 3 / (lam_star - 2 * ϱ ^ 2) := by
  let T : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  let a : Fin 3 → ℝ := fun j ↦ if (j : ℕ) < 2 then 10 else 1
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal fun j ↦ (3 : ℝ) / (a j) ^ 2
  let β : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ if (j : ℕ) < 2 then EuclideanSpace.single j 10 else 0
  let β_hat : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j ↦ EuclideanSpace.single j (a j)
  let μ : Fin 3 → ℝ := fun j ↦ if (j : ℕ) < 2 then 1 / 2 else 0
  have ha : ∀ j : Fin 3, 0 < a j := fun j ↦ by dsimp [a]; split_ifs <;> norm_num
  have hJohn := isJohnRoundingEllipsoid_diagonal_crossPolytope (by decide) ha
  have hT_eq : targetSubspace T =
      (EuclideanSpace.basisFun (Fin 3) ℝ).spanIndices {k : Fin 3 | (k : ℕ) < 2} := by
    apply le_antisymm
    · intro x hx; rw [mem_targetSubspace_iff] at hx; obtain ⟨u, rfl⟩ := hx
      rw [OrthonormalBasis.mem_spanIndices_iff]; intro k hk
      have hk2 : k = 2 := by
        have hk_not : ¬ (k : ℕ) < 2 := by simpa using hk
        omega
      subst hk2; simp [T, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · rw [OrthonormalBasis.spanIndices_eq_span, Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
      have hk_lt : (k : ℕ) < 2 := hk; rw [SetLike.mem_coe, mem_targetSubspace_iff]
      refine ⟨EuclideanSpace.single ⟨k.1, hk_lt⟩ 1, ?_⟩; ext j
      simp only [T, EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.toLpLin_apply,
        PiLp.toLp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨k.1, hk_lt⟩]
      · by_cases hjk : (k : ℕ) = (j : ℕ)
        · have hj_eq : j = k := Fin.ext hjk.symm; subst hj_eq; simp
        · simp [hjk, show j ≠ k from fun h ↦ hjk (congrArg Fin.val h.symm)]
      · intro i _ hik; simp [hik]
      · intro hi; exact absurd (Finset.mem_univ _) hi
  have hdim : Module.finrank ℝ (targetSubspace T) = 2 := by
    have hset : ({k : Fin 3 | (k : ℕ) < 2} : Set (Fin 3)) =
        ↑(Finset.univ.filter (fun k : Fin 3 ↦ (k : ℕ) < 2)) := by ext k; simp
    rw [hT_eq, hset, (EuclideanSpace.basisFun (Fin 3) ℝ).finrank_spanIndices,
      Fin.card_filter_val_lt]; decide
  have hβ : ∀ j, β j ∈ targetSubspace T := fun j ↦ by
    rw [hT_eq]; dsimp [β]; split_ifs with hj
    · rw [show EuclideanSpace.single j (10 : ℝ) = (10 : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ) j
        by ext i; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, mul_ite]]
      exact Submodule.smul_mem _ 10 ((EuclideanSpace.basisFun (Fin 3) ℝ).mem_spanIndices_of_mem hj)
    · exact Submodule.zero_mem _
  have herr : ∀ j, ‖β_hat j - β j‖ ≤ (1 : ℝ) := fun j ↦ by
    dsimp [β_hat, β, a]; split_ifs with hj
    · simp
    · simp only [sub_zero]
      rw [← EuclideanSpace.basisFun_apply, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 j]
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hμ_sum : ∑ j : Fin 3, μ j = 1 := by rw [Fin.sum_univ_three]; norm_num [μ]
  have hlam : (50 : ℝ) ≤ principalEigenvalue (isSymm_weightedOuterSum μ β) ⟨1, by decide⟩ := by
    let wM : Fin 3 → ℝ := fun j ↦ if (j : ℕ) < 2 then 50 else 0
    have hM_eq : weightedOuterSum μ β = Matrix.diagonal wM := by
      ext i k; rw [weightedOuterSum_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases k <;> simp [μ, β, wM, EuclideanSpace.single] <;> norm_num
    have hanti : Antitone wM := fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all [wM]
    have heig := LinearMap.IsSymmetric.eigenvalues_congr (congrArg Matrix.toEuclideanLin hM_eq)
      (isSymmetric_toEuclideanLin_of_isSymm (isSymm_weightedOuterSum μ β))
      (isSymmetric_toEuclideanLin_of_isSymm (Matrix.diagonal_transpose wM))
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
    have hval := congrFun (heig.trans (principalEigenvalue_diagonal hanti)) ⟨1, by decide⟩
    simpa [principalEigenvalue, wM] using hval.ge
  refine ⟨T, B, β, β_hat, μ, 1, 50, hJohn, hdim, ?_, hβ, by norm_num, ?_, herr, hμ_nn,
    hμ_sum, by norm_num, hlam,
    frobenius_sq_topEigenProjector_sub_le (by decide) (by decide) hdim hJohn hβ herr hμ_nn hμ_sum
      hlam (by norm_num)⟩
  · rw [eq_top_iff]; intro x _; rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hbasis : (EuclideanSpace.basisFun (Fin 3) ℝ) j = (a j)⁻¹ • β_hat j := by
      ext i; simp [EuclideanSpace.basisFun_apply, β_hat, EuclideanSpace.single, (ha j).ne']
    rw [hbasis]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · refine ⟨2, fun h ↦ ?_⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [β_hat, β, a, EuclideanSpace.single] at this

end Papers.arxiv_0904_0430
