module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gady Kozma, "The triangle and the open triangle", arXiv:0907.1959 (v1),
https://arxiv.org/abs/0907.1959v1. Original paper copyright (c) 2009 Gady Kozma, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Isometries of `ℓ²(G)` Induced by Graph Automorphisms and Almost-Orthogonality

Given a graph isomorphism `φ : G ≃g H` between simple graphs on vertex types `V` and `W`,
precomposition with `φ.symm` induces a linear isometric equivalence
`l2Isometry φ : lp (fun _ : V ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : W ↦ ℝ) 2` sending each standard basis
vector `lp.single 2 v c` to `lp.single 2 (φ v) c` and mapping the support of `f` to `φ '' supp(f)`.

For endomorphisms `φ : G ≃g G`, any vector `f : lp (fun _ : V ↦ ℝ) 2` whose support is reachable
from a base vertex `v` is almost orthogonal to its translates `l2Isometry φ f` whenever `φ v` lies
sufficiently far from `v` in the extended graph metric `G.edist`. When `G` is connected, this holds
for all `f : lp (fun _ : V ↦ ℝ) 2`. A disconnected vertex-transitive counterexample on
`⊥ : SimpleGraph (Fin 3)` shows that connectedness (or support reachability from `v`) cannot be
omitted.

## Main declarations

- `Papers.arxiv_0907_1959.l2Isometry`: linear isometric equivalence
  `lp (fun _ : V ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : W ↦ ℝ) 2` induced by `φ : G ≃g H` via
  `(l2Isometry φ f) u = f (φ.symm u)`.
- `Papers.arxiv_0907_1959.l2Isometry_apply`, `Papers.arxiv_0907_1959.l2Isometry_symm`,
  `Papers.arxiv_0907_1959.l2Isometry_refl`, `Papers.arxiv_0907_1959.l2Isometry_trans`:
  algebraic and evaluation properties of `l2Isometry`.
- `Papers.arxiv_0907_1959.adjoint_l2Isometry`, `Papers.arxiv_0907_1959.star_l2Isometry`,
  `Papers.arxiv_0907_1959.inner_l2Isometry_left`,
  `Papers.arxiv_0907_1959.inner_l2Isometry_right`: Hilbert-space adjoint and inner-product shift
  identities for `l2Isometry`.
- `Papers.arxiv_0907_1959.l2Isometry_single`, `Papers.arxiv_0907_1959.support_l2Isometry`:
  action of `l2Isometry` on basis vectors `lp.single 2 v c` and on `Function.support`.
- `Papers.arxiv_0907_1959.exists_radius_abs_inner_l2Isometry_lt_of_support_reachable`:
  almost-orthogonality of `l2Isometry φ f` and `f` at large graph distance when
  `Function.support f` is reachable from `v`.
- `Papers.arxiv_0907_1959.exists_radius_abs_inner_l2Isometry_lt`: specialization of
  almost-orthogonality to connected graphs `G`, phrased both via `w ∉ G.ball v R` and via
  `(R : ℕ∞) < G.edist v w`.
- `Papers.arxiv_0907_1959.exists_disconnected_counterexample_abs_inner_l2Isometry`: sharpness
  witness on the disconnected vertex-transitive graph `⊥ : SimpleGraph (Fin 3)` demonstrating that
  almost orthogonality fails without connectedness or support reachability.

## Source correspondence

`main.tex` (`arXiv:0907.1959v1`):
- Section 2, Definition, eq. (4): `l2Isometry`, `l2Isometry_def`, `l2Isometry_apply`,
  `l2Isometry_single`, `support_l2Isometry`.
- Section 2, Lemma, eq. (5) and eq. (6):
  `exists_radius_abs_inner_l2Isometry_lt_of_support_reachable`,
  `exists_radius_abs_inner_l2Isometry_lt`.
-/

public section

namespace Papers.arxiv_0907_1959

open SimpleGraph
open scoped ENNReal InnerProduct InnerProductSpace

/-! ### Linear isometry on `ℓ²` induced by a graph isomorphism -/

section L2Isometry

private lemma memℓp_comp_equiv_symm {V W : Type*} (e : V ≃ W)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    Memℓp (fun u : W ↦ (f : V → ℝ) (e.symm u)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  apply memℓp_gen
  exact (e.symm.summable_iff (f := fun x : V ↦ ‖(f : V → ℝ) x‖ ^ (2 : ℝ≥0∞).toReal)).mpr
    ((lp.memℓp f).summable hp)

private lemma norm_comp_equiv_symm {V W : Type*} (e : V ≃ W)
    (f : lp (fun _ : V ↦ ℝ) 2) :
    ‖(⟨fun u : W ↦ (f : V → ℝ) (e.symm u), memℓp_comp_equiv_symm e f⟩ :
      lp (fun _ : W ↦ ℝ) 2)‖ = ‖f‖ := by
  let g : lp (fun _ : W ↦ ℝ) 2 :=
    ⟨fun u : W ↦ (f : V → ℝ) (e.symm u), memℓp_comp_equiv_symm e f⟩
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  refine Real.rpow_left_injOn hp.ne' (norm_nonneg g) (norm_nonneg f) ?_
  dsimp only
  rw [lp.norm_rpow_eq_tsum hp g, lp.norm_rpow_eq_tsum hp f]
  exact e.symm.tsum_eq (fun x : V ↦ ‖(f : V → ℝ) x‖ ^ (2 : ℝ≥0∞).toReal)

variable {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph X}

/-- The linear isometric equivalence `ℓ²(V, ℝ) ≃ₗᵢ[ℝ] ℓ²(W, ℝ)` induced by a graph isomorphism
`φ : G ≃g H`, defined by `(l2Isometry φ f) u = f (φ.symm u)`. -/
noncomputable def l2Isometry (φ : G ≃g H) :
    lp (fun _ : V ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : W ↦ ℝ) 2 where
  toFun f := ⟨fun u : W ↦ (f : V → ℝ) (φ.symm u), memℓp_comp_equiv_symm φ.toEquiv f⟩
  invFun g := ⟨fun v : V ↦ (g : W → ℝ) (φ v), memℓp_comp_equiv_symm φ.symm.toEquiv g⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv f := by ext v; exact congrArg (f : V → ℝ) (φ.symm_apply_apply v)
  right_inv g := by ext u; exact congrArg (g : W → ℝ) (φ.apply_symm_apply u)
  norm_map' f := norm_comp_equiv_symm φ.toEquiv f

/-- Underlying function description of `l2Isometry`. -/
theorem l2Isometry_def (φ : G ≃g H) (f : lp (fun _ : V ↦ ℝ) 2) :
    (l2Isometry φ f : W → ℝ) = fun u ↦ (f : V → ℝ) (φ.symm u) := by
  rfl

@[simp, grind =]
theorem l2Isometry_apply (φ : G ≃g H) (f : lp (fun _ : V ↦ ℝ) 2) (u : W) :
    (l2Isometry φ f : W → ℝ) u = (f : V → ℝ) (φ.symm u) := by
  rfl

@[simp, grind =]
theorem l2Isometry_symm (φ : G ≃g H) :
    (l2Isometry φ).symm = l2Isometry φ.symm := by
  ext g v
  rfl

/-- Evaluation of the inverse of `l2Isometry`. -/
theorem l2Isometry_symm_apply (φ : G ≃g H) (g : lp (fun _ : W ↦ ℝ) 2) (v : V) :
    ((l2Isometry φ).symm g : V → ℝ) v = (g : W → ℝ) (φ v) := by
  rfl

@[simp]
theorem l2Isometry_refl :
    l2Isometry (Iso.refl : G ≃g G) = LinearIsometryEquiv.refl ℝ (lp (fun _ : V ↦ ℝ) 2) := by
  ext f v
  rfl

/-- Functoriality of `l2Isometry` under composition of graph isomorphisms. -/
theorem l2Isometry_trans (φ : G ≃g H) (ψ : H ≃g K) :
    l2Isometry (φ.trans ψ) = (l2Isometry φ).trans (l2Isometry ψ) := by
  ext f u
  rfl

/-- The Hilbert-space adjoint of the continuous linear operator induced by `l2Isometry φ` is the
continuous linear operator induced by `l2Isometry φ.symm`. -/
theorem adjoint_l2Isometry (φ : G ≃g H) :
    (l2Isometry φ : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : W ↦ ℝ) 2)† =
      (l2Isometry φ.symm : lp (fun _ : W ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) := by
  simp

/-- On graph automorphisms `φ : G ≃g G`, the C*-algebraic involution `star` of `l2Isometry φ` as a
bounded operator on `ℓ²(V, ℝ)` equals `l2Isometry φ.symm`. -/
theorem star_l2Isometry (φ : G ≃g G) :
    star (l2Isometry φ : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) =
      (l2Isometry φ.symm : lp (fun _ : V ↦ ℝ) 2 →L[ℝ] lp (fun _ : V ↦ ℝ) 2) := by
  simp

/-- Shifting `l2Isometry φ` from the left slot of the `ℓ²` inner product to the right slot replaces
`φ` by `φ.symm`. -/
theorem inner_l2Isometry_left (φ : G ≃g H)
    (f : lp (fun _ : V ↦ ℝ) 2) (g : lp (fun _ : W ↦ ℝ) 2) :
    ⟪l2Isometry φ f, g⟫_ℝ = ⟪f, l2Isometry φ.symm g⟫_ℝ := by
  rw [← l2Isometry_symm, ← (l2Isometry φ).inner_map_map f ((l2Isometry φ).symm g),
    (l2Isometry φ).apply_symm_apply]

/-- Shifting `l2Isometry φ` from the right slot of the `ℓ²` inner product to the left slot replaces
`φ` by `φ.symm`. -/
theorem inner_l2Isometry_right (φ : G ≃g H)
    (f : lp (fun _ : W ↦ ℝ) 2) (g : lp (fun _ : V ↦ ℝ) 2) :
    ⟪f, l2Isometry φ g⟫_ℝ = ⟪l2Isometry φ.symm f, g⟫_ℝ := by
  rw [real_inner_comm, inner_l2Isometry_left, real_inner_comm]

@[simp, grind =]
theorem l2Isometry_single [DecidableEq V] [DecidableEq W] (φ : G ≃g H) (v : V) (c : ℝ) :
    l2Isometry φ (lp.single 2 v c) = lp.single 2 (φ v) c := by
  ext u
  rw [l2Isometry_apply, lp.single_apply, lp.single_apply]
  by_cases hu : u = φ v
  · subst hu
    simp
  · have hsymm : φ.symm u ≠ v := fun h ↦ hu (by rw [← h, φ.apply_symm_apply])
    rw [Pi.single_eq_of_ne hsymm, Pi.single_eq_of_ne hu]

@[simp]
theorem support_l2Isometry (φ : G ≃g H) (f : lp (fun _ : V ↦ ℝ) 2) :
    Function.support (l2Isometry φ f : W → ℝ) = φ '' Function.support (f : V → ℝ) := by
  ext u
  simp only [Function.mem_support, l2Isometry_apply, Set.mem_image]
  refine ⟨fun hu ↦ ⟨φ.symm u, hu, φ.apply_symm_apply u⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

end L2Isometry

/-! ### Almost-orthogonality of distant automorphism translates in `ℓ²` -/

section AlmostOrthogonality

/-- If every vertex in the support of `f : lp (fun _ : V ↦ ℝ) 2` is reachable in `G` from `v`,
then for every `δ > 0` there exists a graph-distance radius `R : ℕ` such that
`|⟪l2Isometry φ f, f⟫_ℝ| < δ` whenever `(R : ℕ∞) ≤ G.edist v w` and `φ : G ≃g G` maps `v` to
`w`. -/
theorem exists_radius_abs_inner_l2Isometry_lt_of_support_reachable
    {V : Type*} (G : SimpleGraph V) (f : lp (fun _ : V ↦ ℝ) 2) (v : V)
    (hf : ∀ x : V, (f : V → ℝ) x ≠ 0 → G.Reachable v x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ w : V, (R : ℕ∞) ≤ G.edist v w → ∀ φ : G ≃g G, φ v = w →
      |⟪l2Isometry φ f, f⟫_ℝ| < δ := by
  classical
  let η : ℝ := min 1 (δ / (3 * (‖f‖ + 1)))
  have hdenom : 0 < 3 * (‖f‖ + 1) := by positivity
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hδ hdenom)
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_mul : 3 * (‖f‖ + 1) * η ≤ δ := by
    have hle : η ≤ δ / (3 * (‖f‖ + 1)) := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hle hdenom.le).trans_eq (mul_div_cancel₀ δ hdenom.ne')
  have hsum : HasSum (fun x : V ↦ lp.single 2 x ((f : V → ℝ) x)) f :=
    lp.hasSum_single (by simp) f
  obtain ⟨A₀, hA₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hsum η hη_pos)
  let A : Finset V := A₀.filter (fun x ↦ (f : V → ℝ) x ≠ 0)
  let fLoc : lp (fun _ : V ↦ ℝ) 2 := ∑ x ∈ A, lp.single 2 x ((f : V → ℝ) x)
  have hfLoc_eq : fLoc = ∑ x ∈ A₀, lp.single 2 x ((f : V → ℝ) x) := by
    refine Finset.sum_subset (Finset.filter_subset _ A₀) fun x hxA₀ hxA ↦ ?_
    have hfx : (f : V → ℝ) x = 0 := by
      simpa [A, hxA₀] using hxA
    simp [hfx]
  let fGlob : lp (fun _ : V ↦ ℝ) 2 := f - fLoc
  have hf_decomp : f = fLoc + fGlob := (add_sub_cancel fLoc f).symm
  have hfGlob_norm : ‖fGlob‖ ≤ η := by
    have hdist : Dist.dist (∑ x ∈ A₀, lp.single 2 x ((f : V → ℝ) x)) f < η := hA₀ A₀ le_rfl
    rw [← hfLoc_eq, _root_.dist_comm, dist_eq_norm] at hdist
    exact hdist.le
  have hfLoc_norm : ‖fLoc‖ ≤ ‖f‖ := by
    refine lp.norm_mono (by simp) fun y ↦ ?_
    simp only [fLoc, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs
    · exact le_rfl
    · simp
  let M : ℕ := A.sup (G.dist v)
  refine ⟨2 * M + 1, fun w hw φ hφv ↦ ?_⟩
  have hdisj : ∀ x ∈ A, ∀ y ∈ A, φ x ≠ y := by
    intro x hx y hy hxy
    have hx_ne : (f : V → ℝ) x ≠ 0 := (Finset.mem_filter.mp hx).2
    have hy_ne : (f : V → ℝ) y ≠ 0 := (Finset.mem_filter.mp hy).2
    have hx_edist : G.edist v x ≤ (M : ℕ∞) := by
      rw [← (hf x hx_ne).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (Finset.le_sup (f := G.dist v) hx)
    have hy_edist : G.edist v (φ x) ≤ (M : ℕ∞) := by
      rw [hxy, ← (hf y hy_ne).coe_dist_eq_edist]
      exact Nat.cast_le.mpr (Finset.le_sup (f := G.dist v) hy)
    have hφx_w : G.edist (φ x) w = G.edist v x := by
      rw [← hφv, φ.edist_eq, edist_comm]
    have hvw_le : G.edist v w ≤ ((2 * M : ℕ) : ℕ∞) := by
      calc
        G.edist v w ≤ G.edist v (φ x) + G.edist (φ x) w := SimpleGraph.edist_triangle
        _ ≤ (M : ℕ∞) + (M : ℕ∞) := by
          rw [hφx_w]
          exact add_le_add hy_edist hx_edist
        _ = ((2 * M : ℕ) : ℕ∞) := by
          norm_cast
          omega
    have hcontra : 2 * M + 1 ≤ 2 * M :=
      Nat.cast_le.mp (hw.trans hvw_le)
    omega
  have hinner_loc : ⟪l2Isometry φ fLoc, fLoc⟫_ℝ = 0 := by
    simp only [fLoc, map_sum, l2Isometry_single, sum_inner, inner_sum]
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    rw [lp.inner_single_left]
    simp only [lp.single_apply, Pi.single_eq_of_ne (hdisj y hy x hx), inner_zero_right]
  have hexpand : ⟪l2Isometry φ f, f⟫_ℝ =
      ⟪l2Isometry φ fLoc, fLoc⟫_ℝ + ⟪l2Isometry φ fLoc, fGlob⟫_ℝ +
        ⟪l2Isometry φ fGlob, fLoc⟫_ℝ + ⟪l2Isometry φ fGlob, fGlob⟫_ℝ := by
    conv_lhs => rw [hf_decomp]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have hterm1 : |⟪l2Isometry φ fLoc, fGlob⟫_ℝ| ≤ ‖f‖ * η := by
    calc
      |⟪l2Isometry φ fLoc, fGlob⟫_ℝ| ≤ ‖l2Isometry φ fLoc‖ * ‖fGlob‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖fLoc‖ * ‖fGlob‖ := by rw [(l2Isometry φ).norm_map]
      _ ≤ ‖f‖ * η := mul_le_mul hfLoc_norm hfGlob_norm (norm_nonneg _) (norm_nonneg _)
  have hterm2 : |⟪l2Isometry φ fGlob, fLoc⟫_ℝ| ≤ η * ‖f‖ := by
    calc
      |⟪l2Isometry φ fGlob, fLoc⟫_ℝ| ≤ ‖l2Isometry φ fGlob‖ * ‖fLoc‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖fGlob‖ * ‖fLoc‖ := by rw [(l2Isometry φ).norm_map]
      _ ≤ η * ‖f‖ := mul_le_mul hfGlob_norm hfLoc_norm (norm_nonneg _) hη_pos.le
  have hterm3 : |⟪l2Isometry φ fGlob, fGlob⟫_ℝ| ≤ η ^ 2 := by
    calc
      |⟪l2Isometry φ fGlob, fGlob⟫_ℝ| ≤ ‖l2Isometry φ fGlob‖ * ‖fGlob‖ :=
        abs_real_inner_le_norm _ _
      _ = ‖fGlob‖ * ‖fGlob‖ := by rw [(l2Isometry φ).norm_map]
      _ ≤ η * η := mul_le_mul hfGlob_norm hfGlob_norm (norm_nonneg _) hη_pos.le
      _ = η ^ 2 := (sq η).symm
  have hη_sq : η ^ 2 ≤ η := by nlinarith
  have hnorm_nn : 0 ≤ ‖f‖ := norm_nonneg f
  calc
    |⟪l2Isometry φ f, f⟫_ℝ|
      = |⟪l2Isometry φ fLoc, fGlob⟫_ℝ + ⟪l2Isometry φ fGlob, fLoc⟫_ℝ +
          ⟪l2Isometry φ fGlob, fGlob⟫_ℝ| := by
        rw [hexpand, hinner_loc, zero_add]
    _ ≤ |⟪l2Isometry φ fLoc, fGlob⟫_ℝ + ⟪l2Isometry φ fGlob, fLoc⟫_ℝ| +
          |⟪l2Isometry φ fGlob, fGlob⟫_ℝ| := abs_add_le _ _
    _ ≤ |⟪l2Isometry φ fLoc, fGlob⟫_ℝ| + |⟪l2Isometry φ fGlob, fLoc⟫_ℝ| +
          |⟪l2Isometry φ fGlob, fGlob⟫_ℝ| := by
        gcongr
        exact abs_add_le _ _
    _ ≤ ‖f‖ * η + η * ‖f‖ + η ^ 2 := by gcongr
    _ < δ := by nlinarith

/-- On a connected graph `G`, for every `f : lp (fun _ : V ↦ ℝ) 2`, vertex `v : V`, and `δ > 0`,
there exists a radius `R : ℕ` such that `|⟪l2Isometry φ f, f⟫_ℝ| < δ` for every `w ∉ G.ball v R`
(and hence also for every `w` with `(R : ℕ∞) < G.edist v w`) and every automorphism `φ : G ≃g G`
satisfying `φ v = w`. -/
theorem exists_radius_abs_inner_l2Isometry_lt
    {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (f : lp (fun _ : V ↦ ℝ) 2) (v : V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ,
      (∀ w ∉ G.ball v R, ∀ φ : G ≃g G, φ v = w → |⟪l2Isometry φ f, f⟫_ℝ| < δ) ∧
      (∀ w : V, (R : ℕ∞) < G.edist v w → ∀ φ : G ≃g G, φ v = w →
        |⟪l2Isometry φ f, f⟫_ℝ| < δ) := by
  obtain ⟨R, hR⟩ :=
    exists_radius_abs_inner_l2Isometry_lt_of_support_reachable G f v (fun x _ ↦ hconn v x) hδ
  refine ⟨R, fun w hw φ hφ ↦ ?_, fun w hw φ hφ ↦ hR w hw.le φ hφ⟩
  rw [mem_ball, edist_comm, not_lt] at hw
  exact hR w hw φ hφ

/-- Sharpness witness on the disconnected vertex-transitive graph `⊥ : SimpleGraph (Fin 3)`:
without connectedness (or reachability of the support of `f` from `v`), taking
`f = lp.single 2 (2 : Fin 3) 1`, `v = 0`, and `δ = 1 / 2`, for every `R : ℕ` there exist `w = 1`
outside `(⊥ : SimpleGraph (Fin 3)).ball 0 R` with `(R : ℕ∞) < (⊥ : SimpleGraph (Fin 3)).edist 0 w`
and an automorphism `φ : (⊥ : SimpleGraph (Fin 3)) ≃g ⊥` mapping `0` to `w` such that
`|⟪l2Isometry φ f, f⟫_ℝ| = 1 ≥ 1 / 2`. -/
theorem exists_disconnected_counterexample_abs_inner_l2Isometry :
    (∀ u u' : Fin 3, ∃ ψ : (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3)), ψ u = u') ∧
    ∀ R : ℕ, ∃ (w : Fin 3) (φ : (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3))),
      w ∉ (⊥ : SimpleGraph (Fin 3)).ball 0 R ∧
      (R : ℕ∞) < (⊥ : SimpleGraph (Fin 3)).edist 0 w ∧
      φ 0 = w ∧
      |⟪l2Isometry φ (lp.single 2 (2 : Fin 3) (1 : ℝ)),
        lp.single 2 (2 : Fin 3) (1 : ℝ)⟫_ℝ| = 1 ∧
      (1 / 2 : ℝ) ≤
        |⟪l2Isometry φ (lp.single 2 (2 : Fin 3) (1 : ℝ)),
          lp.single 2 (2 : Fin 3) (1 : ℝ)⟫_ℝ| := by
  refine ⟨fun u u' ↦ ⟨{ toEquiv := Equiv.swap u u', map_rel_iff' := by simp },
    Equiv.swap_apply_left u u'⟩, fun R ↦ ?_⟩
  let φ : (⊥ : SimpleGraph (Fin 3)) ≃g (⊥ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.swap (0 : Fin 3) 1, map_rel_iff' := by simp }
  have hed : (⊥ : SimpleGraph (Fin 3)).edist 0 1 = ⊤ := edist_bot_of_ne (by decide)
  have hlt : (R : ℕ∞) < (⊥ : SimpleGraph (Fin 3)).edist 0 1 := by
    rw [hed]
    exact ENat.natCast_lt_top R
  have hball : (1 : Fin 3) ∉ (⊥ : SimpleGraph (Fin 3)).ball 0 R := by
    rw [mem_ball, edist_comm, not_lt]
    exact hlt.le
  have hφ0 : φ 0 = 1 := Equiv.swap_apply_left (0 : Fin 3) 1
  have hφ2 : φ 2 = 2 := by decide
  have hinner :
      |⟪l2Isometry φ (lp.single 2 (2 : Fin 3) (1 : ℝ)),
        lp.single 2 (2 : Fin 3) (1 : ℝ)⟫_ℝ| = 1 := by
    rw [l2Isometry_single, hφ2, lp.inner_single_left, lp.single_apply_self]
    norm_num
  refine ⟨1, φ, hball, hlt, hφ0, hinner, ?_⟩
  linarith

end AlmostOrthogonality

end Papers.arxiv_0907_1959
