module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Gekhtman, Michael Shapiro,
   Alexander Stolin, Alek Vainshtein, "Poisson structures compatible with the cluster algebra
   structure in Grassmannians", arXiv:0909.0361 (arXiv:0909.0361v1),
   https://arxiv.org/abs/0909.0361, DOI: https://doi.org/10.1007/s11005-012-0547-8. Original paper
   copyright (c) 2009 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6 of
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_0909_0361.GrassmannianGridQuiver

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Cartan Torus $\mathcal{H}$-Invariance and Full-Rank Weight Action on $\mathcal{A}_{G_k^0(n)}$

This module formalizes the diagonal Cartan torus action on the Grassmannian open Schubert cell
$G_k^0(n)$ for $1 \le k < n$, the integer torus-weight matrix $C$ and its exact orthogonality
$\widetilde{B} C = 0$, $\mathcal{H}$-invariance of the $\tau$-cluster rational functions, and the
reduced $(k(n - k)) \times (n - 1)$ weight matrix $C_{\mathrm{red}}$ for
$\mathcal{H} \cong (K^\times)^{n - 1}$ together with its full column rank $n - 1$ over any
characteristic-zero field, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-0909.0361».pluckerMinor_mul_diagonal`, `Papers.«arxiv-0909.0361».torusPrefixProd`,
  `Papers.«arxiv-0909.0361».prod_grassmannianClusterIndexSet_eq`,
  `Papers.«arxiv-0909.0361».prod_grassmannianClusterIndexSet_eq_of_prod_eq_one`: Plücker diagonal
  scaling and two-case prefix-product formulas for $d^{I_{ij}}$.
- `Papers.«arxiv-0909.0361».torusWeightMatrix`,
  `Papers.«arxiv-0909.0361».grassmannianTau_torusWeight_eq_zero`,
  `Papers.«arxiv-0909.0361».torusScalePolyEquiv`, `Papers.«arxiv-0909.0361».torusScaleRatEquiv`,
  `Papers.«arxiv-0909.0361».torusScalePolyEquiv_initClusterPoly`,
  `Papers.«arxiv-0909.0361».grassmannianTau_torusScale_eq`,
  `Papers.«arxiv-0909.0361».grassmannianTauEval`,
  `Papers.«arxiv-0909.0361».grassmannianTauEval_mul_diagonal`: integer torus-weight matrix $C$,
  orthogonality $\widetilde{B} C = 0$, open-cell torus automorphisms, and $\mathcal{H}$-invariance.
- `Papers.«arxiv-0909.0361».reducedTorusWeightMatrix`,
  `Papers.«arxiv-0909.0361».grassmannianTau_reducedTorusWeight_eq_zero`,
  `Papers.«arxiv-0909.0361».prod_torusWeightMatrix_eq_reduced`,
  `Papers.«arxiv-0909.0361».torusScaleRatEquiv_initClusterPoly_of_prod_eq_one`,
  `Papers.«arxiv-0909.0361».linearIndependent_cols_reducedTorusWeightMatrix`: reduced
  $(n - 1)$-column $\mathcal{H}$-weight matrix, kernel relation $\widetilde{B} C_{\mathrm{red}} =
  0$, Cartan character reduction, and full column rank $n - 1$.

## Source correspondence

- `poisongrass2.tex`:
  - Lemma 4.2: `Papers.«arxiv-0909.0361».pluckerMinor_mul_diagonal`,
    `Papers.«arxiv-0909.0361».torusPrefixProd`,
    `Papers.«arxiv-0909.0361».prod_grassmannianClusterIndexSet_eq`,
    `Papers.«arxiv-0909.0361».prod_grassmannianClusterIndexSet_eq_of_prod_eq_one`,
    `Papers.«arxiv-0909.0361».torusWeightMatrix`,
    `Papers.«arxiv-0909.0361».grassmannianTau_torusWeight_eq_zero`,
    `Papers.«arxiv-0909.0361».torusScalePolyEquiv`, `Papers.«arxiv-0909.0361».torusScaleRatEquiv`,
    `Papers.«arxiv-0909.0361».torusScalePolyEquiv_initClusterPoly`,
    `Papers.«arxiv-0909.0361».grassmannianTau_torusScale_eq`,
    `Papers.«arxiv-0909.0361».grassmannianTauEval`,
    `Papers.«arxiv-0909.0361».grassmannianTauEval_mul_diagonal`.
  - Section 4.2, proof of Theorem 4.3 (lines 791–797):
    `Papers.«arxiv-0909.0361».reducedTorusWeightMatrix`,
    `Papers.«arxiv-0909.0361».grassmannianTau_reducedTorusWeight_eq_zero`,
    `Papers.«arxiv-0909.0361».prod_torusWeightMatrix_eq_reduced`,
    `Papers.«arxiv-0909.0361».torusScaleRatEquiv_initClusterPoly_of_prod_eq_one`,
    `Papers.«arxiv-0909.0361».linearIndependent_cols_reducedTorusWeightMatrix`.
-/

public section

namespace Papers.arxiv_0909_0361

/-! ### Diagonal torus scaling of Plücker minors and weight orthogonality $\widetilde{B} C = 0$ -/

section TorusInvariance

/-- Right multiplication of $X \in \mathrm{Matrix}\, (\mathrm{Fin}\, k)\, (\mathrm{Fin}\, n)\, R$
by $\mathrm{diag}(d_0, \dots, d_{n - 1})$ scales the $I$-th Plücker minor by
$\prod_{r \in I} d_r$. -/
theorem pluckerMinor_mul_diagonal {R : Type*} [CommRing R] {k n : ℕ}
    (X : Matrix (Fin k) (Fin n) R) (d : Fin n → R) (I : Fin k ↪o Fin n) :
    (X * Matrix.diagonal d).pluckerMinor I =
      X.pluckerMinor I * ∏ r ∈ Finset.univ.map I.toEmbedding, d r := by
  have hsub : (X * Matrix.diagonal d).pluckerSubmatrix I =
      X.pluckerSubmatrix I * Matrix.diagonal (fun c ↦ d (I c)) := by
    ext r c; simp [Matrix.pluckerSubmatrix_apply, Matrix.mul_diagonal]
  rw [Matrix.pluckerMinor_def, hsub, Matrix.det_mul, Matrix.det_diagonal,
    ← Matrix.pluckerMinor_def, Finset.prod_map]
  rfl

/-- Prefix product $d^{[m]} = \prod_{r < m} d_r$ of the first $m$ entries of $d : \mathrm{Fin}\, n
\to M$. -/
def torusPrefixProd {M : Type*} [CommMonoid M] {n : ℕ} (d : Fin n → M) (m : ℕ) : M :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m), d r

/-- Definitional equation for `torusPrefixProd`. -/
theorem torusPrefixProd_def {M : Type*} [CommMonoid M] {n : ℕ} (d : Fin n → M) (m : ℕ) :
    torusPrefixProd d m = ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m), d r := by
  rfl

@[simp]
theorem torusPrefixProd_zero {M : Type*} [CommMonoid M] {n : ℕ} (d : Fin n → M) :
    torusPrefixProd d 0 = 1 := by
  simp [torusPrefixProd_def]

@[simp]
theorem torusPrefixProd_self {M : Type*} [CommMonoid M] {n : ℕ} (d : Fin n → M) :
    torusPrefixProd d n = ∏ r : Fin n, d r := by
  rw [torusPrefixProd_def]; congr 1; ext r; simp

private theorem torusPrefixProd_div_eq_filter {G : Type*} [CommGroup G] {n : ℕ}
    (d : Fin n → G) {a b : ℕ} (hab : a ≤ b) :
    torusPrefixProd d b / torusPrefixProd d a =
      ∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ a ≤ r.1 ∧ r.1 < b), d r := by
  rw [div_eq_iff_eq_mul, mul_comm, torusPrefixProd_def, torusPrefixProd_def, ← Finset.prod_union]
  · congr 1; ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_filter]; intro r _ ha hb; omega

/-- Two-case Plücker torus-weight identity for $d^{I_{ij}} = \prod_{r \in I_{ij}} d_r$ in terms of
prefix products $d^{[m]}$ over any commutative group $G$. -/
theorem prod_grassmannianClusterIndexSet_eq {G : Type*} [CommGroup G] {k n : ℕ}
    (_hk : 1 ≤ k) (hkn : k < n) (d : Fin n → G) (i : Fin k) (j : Fin (n - k)) :
    ∏ r ∈ grassmannianClusterIndexSet k n i j, d r =
      if i.1 + j.1 < n - k then
        (torusPrefixProd d k * torusPrefixProd d (i.1 + j.1 + k + 1)) /
          (torusPrefixProd d (i.1 + 1) * torusPrefixProd d (j.1 + k))
      else
        (torusPrefixProd d k * torusPrefixProd d n *
            torusPrefixProd d (i.1 + j.1 + 1 - (n - k))) /
          (torusPrefixProd d (i.1 + 1) * torusPrefixProd d (j.1 + k)) := by
  have hi := i.2
  have hj := j.2
  rw [grassmannianClusterIndexSet_def]
  split_ifs with h
  · have h1 := torusPrefixProd_div_eq_filter d (show i.1 + 1 ≤ k by omega)
    have h2 := torusPrefixProd_div_eq_filter d (show j.1 + k ≤ i.1 + j.1 + k + 1 by omega)
    rw [mul_div_mul_comm, h1, h2, ← Finset.prod_union]
    · congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    · rw [Finset.disjoint_filter]; intro r _ hr1 hr2; omega
  · have h1 := torusPrefixProd_div_eq_filter d (show i.1 + 1 ≤ k by omega)
    have h2 := torusPrefixProd_div_eq_filter d (show j.1 + k ≤ n by omega)
    have heq : (torusPrefixProd d k * torusPrefixProd d n *
          torusPrefixProd d (i.1 + j.1 + 1 - (n - k))) /
        (torusPrefixProd d (i.1 + 1) * torusPrefixProd d (j.1 + k)) =
        (torusPrefixProd d (i.1 + j.1 + 1 - (n - k)) *
          (torusPrefixProd d k / torusPrefixProd d (i.1 + 1))) *
        (torusPrefixProd d n / torusPrefixProd d (j.1 + k)) := by
      simp only [div_eq_mul_inv, mul_inv]; ac_rfl
    rw [heq, h1, h2, torusPrefixProd_def, ← Finset.prod_union]
    · have hdisj : Disjoint
          (Finset.univ.filter (fun r : Fin n ↦ r.1 < i.1 + j.1 + 1 - (n - k)) ∪
            Finset.univ.filter (fun r : Fin n ↦ i.1 + 1 ≤ r.1 ∧ r.1 < k))
          (Finset.univ.filter (fun r : Fin n ↦ j.1 + k ≤ r.1 ∧ r.1 < n)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
        omega
      rw [← Finset.prod_union hdisj]
      congr 1; ext r; have hr := r.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    · rw [Finset.disjoint_filter]; intro r _ hr1 hr2; omega

/-- Specialization of `prod_grassmannianClusterIndexSet_eq` to the Cartan subgroup
$\mathcal{H} = \{ \mathrm{diag}(d_0, \dots, d_{n - 1}) : \prod_r d_r = 1 \}$, where
$d^{[n]} = 1$. -/
theorem prod_grassmannianClusterIndexSet_eq_of_prod_eq_one {G : Type*} [CommGroup G] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {d : Fin n → G} (hd : ∏ r : Fin n, d r = 1)
    (i : Fin k) (j : Fin (n - k)) :
    ∏ r ∈ grassmannianClusterIndexSet k n i j, d r =
      if i.1 + j.1 < n - k then
        (torusPrefixProd d k * torusPrefixProd d (i.1 + j.1 + k + 1)) /
          (torusPrefixProd d (i.1 + 1) * torusPrefixProd d (j.1 + k))
      else
        (torusPrefixProd d k * torusPrefixProd d (i.1 + j.1 + 1 - (n - k))) /
          (torusPrefixProd d (i.1 + 1) * torusPrefixProd d (j.1 + k)) := by
  rw [prod_grassmannianClusterIndexSet_eq hk hkn d i j, torusPrefixProd_self, hd, mul_one]

/-- Integer torus-weight matrix $C$ of the normalized initial cluster variables
$x(i, j) / x_{[k]}$ with respect to diagonal right multiplication, with entries
$c_{(i, j), r} = \mathbf{1}_{r \in I_{ij}} - \mathbf{1}_{r < k}$. -/
def torusWeightMatrix (k n : ℕ) : Matrix (Fin k × Fin (n - k)) (Fin n) ℤ :=
  Matrix.of fun p r ↦
    (if r ∈ grassmannianClusterIndexSet k n p.1 p.2 then 1 else 0) -
      (if r.1 < k then 1 else 0)

/-- Definitional equation for `torusWeightMatrix`. -/
theorem torusWeightMatrix_def (k n : ℕ) :
    torusWeightMatrix k n =
      Matrix.of fun p r ↦
        (if r ∈ grassmannianClusterIndexSet k n p.1 p.2 then 1 else 0) -
          (if r.1 < k then 1 else 0) := by
  rfl

@[simp, grind =]
theorem torusWeightMatrix_apply (k n : ℕ) (p : Fin k × Fin (n - k)) (r : Fin n) :
    torusWeightMatrix k n p r =
      (if r ∈ grassmannianClusterIndexSet k n p.1 p.2 then 1 else 0) -
        (if r.1 < k then 1 else 0) := by
  rfl

private lemma torusWeightMatrix_eq_sub (k n : ℕ) (p : Fin k × Fin (n - k)) (r : Fin n) :
    torusWeightMatrix k n p r =
      (if p.1.1 + p.2.1 < n - k then
        (if (p.1.1 < r.1 ∧ r.1 < k) ∨ (p.2.1 + k ≤ r.1 ∧ r.1 ≤ p.1.1 + p.2.1 + k) then 1 else 0)
      else
        (if (r.1 < k ∧ ¬ (p.1.1 + p.2.1 + 1 - (n - k) ≤ r.1 ∧ r.1 ≤ p.1.1)) ∨
            p.2.1 + k ≤ r.1 then 1 else 0)) -
      (if r.1 < k then 1 else 0) := by
  rw [torusWeightMatrix_apply]; congr 1
  simp only [mem_grassmannianClusterIndexSet_iff]; split_ifs <;> rfl

private lemma torusWeightMatrix_lt_eq {k n : ℕ} (p : Fin k × Fin (n - k)) (r : Fin n)
    (hlt : r.1 < k) :
    torusWeightMatrix k n p r =
      (if r.1 ≤ p.1.1 then -1 else 0) +
        if r.1 + (n - k) ≤ p.1.1 + p.2.1 then 1 else 0 := by
  rw [torusWeightMatrix_eq_sub, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
  have hp1 := p.1.2; have hp2 := p.2.2; split_ifs <;> omega

private lemma torusWeightMatrix_ge_eq {k n : ℕ} (p : Fin k × Fin (n - k)) (r : Fin n)
    (hge : k ≤ r.1) :
    torusWeightMatrix k n p r =
      if p.2.1 + k ≤ r.1 ∧ (r.1 ≤ p.1.1 + p.2.1 + k ∨ n - k ≤ p.1.1 + p.2.1) then 1 else 0 := by
  have hrk : (if r.1 < k then (1 : ℤ) else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hge)
  rw [torusWeightMatrix_eq_sub, hrk]
  have hp1 := p.1.2; have hp2 := p.2.2; have hr := r.2; split_ifs <;> omega

private lemma torusWeight_lt_cancel {k n i j r : ℕ} (hj0 : 0 < j) (hj : j < n - k) :
    let f₁ : ℕ → ℤ := fun a ↦ if r ≤ a then -1 else 0
    let f₂ : ℕ → ℤ := fun s ↦ if r + (n - k) ≤ s then 1 else 0
    (f₁ (i + 1) + f₂ (i + 1 + (j - 1)) +
      (if j + 1 < n - k then f₁ i + f₂ (i + (j + 1)) else 0) +
      (if 0 < i then f₁ (i - 1) + f₂ (i - 1 + j) else 0)) -
    ((if 0 < i ∧ j + 1 < n - k then f₁ (i - 1) + f₂ (i - 1 + (j + 1)) else 0) +
      (f₁ i + f₂ (i + (j - 1))) + (f₁ (i + 1) + f₂ (i + 1 + j))) = 0 := by
  intro f₁ f₂
  by_cases hj1 : j + 1 < n - k
  · by_cases hi0 : 0 < i
    · simp only [hj1, hi0, and_self, ↓reduceIte]
      rw [show i + 1 + (j - 1) = i + j by omega, show i - 1 + j = i + j - 1 by omega,
        show i - 1 + (j + 1) = i + j by omega, show i + (j - 1) = i + j - 1 by omega,
        show i + 1 + j = i + (j + 1) by omega]; ring
    · have hi0' : i = 0 := by omega
      subst hi0'; dsimp only [f₁, f₂]
      simp only [hj1, lt_self_iff_false, false_and, ↓reduceIte]; split_ifs <;> omega
  · have hf₁ : (if 0 < i then f₁ (i - 1) else 0) - f₁ i = if r = i then 1 else 0 := by
      dsimp only [f₁]
      by_cases hi0 : 0 < i <;> by_cases hre : r = i <;>
        simp only [hi0, hre, ↓reduceIte] <;> split_ifs <;> omega
    have hf₂_eq : (if 0 < i then f₂ (i - 1 + j) else 0) - f₂ (i + (j - 1)) = 0 := by
      dsimp only [f₂]; by_cases hi0 : 0 < i <;> simp only [hi0, ↓reduceIte] <;> split_ifs <;> omega
    have hf₂_diff : f₂ (i + 1 + (j - 1)) - f₂ (i + 1 + j) = if r = i then -1 else 0 := by
      dsimp only [f₂]; by_cases hre : r = i <;> split_ifs <;> omega
    simp only [hj1, and_false, ↓reduceIte, add_zero, zero_add]
    by_cases hi0 : 0 < i <;> by_cases hre : r = i <;>
      simp only [hi0, hre, ↓reduceIte] at hf₁ hf₂_eq hf₂_diff ⊢ <;> linarith

private lemma torusWeight_ge_cancel {k n i j r : ℕ}
    (hj0 : 0 < j) (_hge : k ≤ r) (hr : r < n) :
    let f : ℕ → ℕ → ℤ := fun a b ↦
      if b + k ≤ r ∧ (r ≤ a + b + k ∨ n - k ≤ a + b) then 1 else 0
    (f (i + 1) (j - 1) +
      (if j + 1 < n - k then f i (j + 1) else 0) +
      (if 0 < i then f (i - 1) j else 0)) -
    ((if 0 < i ∧ j + 1 < n - k then f (i - 1) (j + 1) else 0) +
      f i (j - 1) + f (i + 1) j) = 0 := by
  intro f
  have hf_simp : ∀ a b, f a b = if b + k ≤ r ∧ r ≤ a + b + k then 1 else 0 := fun a b ↦ by
    dsimp only [f]
    refine if_congr (and_congr_right fun _ ↦ ⟨?_, Or.inl⟩) rfl rfl
    rintro (h | h) <;> [exact h; omega]
  simp only [hf_simp]
  rcases lt_trichotomy r (j + k) with hrl | rfl | hrg
  · have hfa : ∀ a b, j ≤ b → (if b + k ≤ r ∧ r ≤ a + b + k then (1 : ℤ) else 0) = 0 :=
      fun a b hb ↦ ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hfa _ _ (Nat.le_succ j), hfa _ _ le_rfl, hfa _ _ (Nat.le_succ j), hfa _ _ le_rfl]
    split_ifs <;> omega
  · by_cases hj1 : j + 1 < n - k <;> by_cases hi : 0 < i <;>
      simp only [hj1, hi, and_self, and_false, false_and, ↓reduceIte] <;> split_ifs <;> omega
  · have hj1 : j + 1 < n - k := by omega
    simp only [hj1, and_true, ↓reduceIte]
    have hb : ∀ a b, b ≤ j + 1 →
        (if b + k ≤ r ∧ r ≤ a + b + k then (1 : ℤ) else 0) =
          if r ≤ a + b + k then 1 else 0 :=
      fun a b _ ↦ if_congr ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩ rfl rfl
    rw [hb _ _ (by omega), hb _ _ le_rfl, hb _ _ (by omega), hb _ _ le_rfl,
      hb _ _ (by omega), hb _ _ (by omega)]
    by_cases hi0 : 0 < i
    · simp only [hi0, ↓reduceIte]
      rw [show i + 1 + (j - 1) + k = i + j + k by omega,
        show i - 1 + j + k = i + j - 1 + k by omega,
        show i - 1 + (j + 1) + k = i + j + k by omega,
        show i + (j - 1) + k = i + j - 1 + k by omega,
        show i + 1 + j + k = i + (j + 1) + k by omega]; ring
    · have hi0' : i = 0 := by omega
      subst hi0'; simp only [lt_self_iff_false, ↓reduceIte]; split_ifs <;> omega

/-- Exact matrix orthogonality $\widetilde{B} C = 0$ between the Grassmannian exchange matrix
`grassmannianExchangeMatrix k n` and `torusWeightMatrix k n`. -/
theorem grassmannianTau_torusWeight_eq_zero (k n : ℕ) :
    grassmannianExchangeMatrix k n * torusWeightMatrix k n = 0 := by
  ext u r
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum := sum_grassmannianExchangeMatrix_zsmul u (fun v ↦ torusWeightMatrix k n v r)
  have hsum_mul : (∑ v : Fin k × Fin (n - k),
      grassmannianExchangeMatrix k n u v * torusWeightMatrix k n v r) =
      ∑ v : Fin k × Fin (n - k),
        grassmannianExchangeMatrix k n u v • torusWeightMatrix k n v r :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum_mul, hsum]
  have hj0 : 0 < u.1.2.1 := (isMutableGridVertex_iff.mp u.2).2
  by_cases hlt : r.1 < k
  · simp_rw [torusWeightMatrix_lt_eq _ r hlt]
    exact torusWeight_lt_cancel hj0 u.1.2.2
  · have hge : k ≤ r.1 := by omega
    simp_rw [torusWeightMatrix_ge_eq _ r hge]
    exact torusWeight_ge_cancel hj0 hge r.2

/-! ### Open-cell torus automorphisms and $\tau$-cluster $\mathcal{H}$-invariance -/

private noncomputable def torusScalePolyHom {K : Type*} [Field K] {k n : ℕ}
    (c : Fin k × Fin (n - k) → K) : OpenCellPoly K k n →ₐ[K] OpenCellPoly K k n :=
  MvPolynomial.aeval fun p ↦ MvPolynomial.C (c p) * MvPolynomial.X p

private lemma torusScalePolyHom_comp_eq_id {K : Type*} [Field K] {k n : ℕ}
    {c₁ c₂ : Fin k × Fin (n - k) → K} (hc : ∀ p, c₁ p * c₂ p = 1) :
    (torusScalePolyHom c₁).comp (torusScalePolyHom c₂) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro p
  simp only [torusScalePolyHom, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
    map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one]
  rw [← mul_assoc, ← MvPolynomial.C_mul, mul_comm (c₂ p) (c₁ p), hc p, MvPolynomial.C_1, one_mul]

/-- $K$-algebra automorphism of `OpenCellPoly K k n` induced by the right torus action
$[I_k \mid Y] \cdot \mathrm{diag}(d_0, \dots, d_{n - 1}) \sim [I_k \mid \widetilde{Y}]$ with
$\tilde{y}_{rc} = y_{rc} d_{c + k} / d_r$. -/
noncomputable def torusScalePolyEquiv {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) : OpenCellPoly K k n ≃ₐ[K] OpenCellPoly K k n :=
  AlgEquiv.ofAlgHom
    (torusScalePolyHom fun p ↦ (d ⟨p.2.1 + k, by omega⟩ : K) / (d ⟨p.1.1, by omega⟩ : K))
    (torusScalePolyHom fun p ↦ ((d ⟨p.2.1 + k, by omega⟩ : K))⁻¹ / ((d ⟨p.1.1, by omega⟩ : K))⁻¹)
    (torusScalePolyHom_comp_eq_id fun _ ↦ by field_simp [Units.ne_zero])
    (torusScalePolyHom_comp_eq_id fun _ ↦ by field_simp [Units.ne_zero])

@[simp, grind =]
theorem torusScalePolyEquiv_X {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (p : Fin k × Fin (n - k)) :
    torusScalePolyEquiv hkn d (MvPolynomial.X p) =
      MvPolynomial.C ((d ⟨p.2.1 + k, by omega⟩ : K) / (d ⟨p.1.1, by omega⟩ : K)) *
        MvPolynomial.X p := by
  rw [torusScalePolyEquiv, AlgEquiv.ofAlgHom_apply, torusScalePolyHom, MvPolynomial.aeval_X]

@[simp, grind =]
theorem torusScalePolyEquiv_symm_X {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (p : Fin k × Fin (n - k)) :
    (torusScalePolyEquiv hkn d).symm (MvPolynomial.X p) =
      MvPolynomial.C ((d ⟨p.1.1, by omega⟩ : K) / (d ⟨p.2.1 + k, by omega⟩ : K)) *
        MvPolynomial.X p := by
  rw [torusScalePolyEquiv, AlgEquiv.ofAlgHom_symm_apply, torusScalePolyHom, MvPolynomial.aeval_X]
  congr 1; field_simp [Units.ne_zero]

private noncomputable def liftOpenCellPolyEquivHom {K : Type*} [Field K] {k n : ℕ}
    (φ : OpenCellPoly K k n ≃ₐ[K] OpenCellPoly K k n) :
    GrassmannianRatField K k n →ₐ[K] GrassmannianRatField K k n :=
  IsFractionRing.liftAlgHom (K := GrassmannianRatField K k n)
    (g := (IsScalarTower.toAlgHom K (OpenCellPoly K k n)
      (GrassmannianRatField K k n)).comp φ.toAlgHom)
    ((IsFractionRing.injective (OpenCellPoly K k n) (GrassmannianRatField K k n)).comp
      φ.injective)

private lemma liftOpenCellPolyEquivHom_algebraMap {K : Type*} [Field K] {k n : ℕ}
    (φ : OpenCellPoly K k n ≃ₐ[K] OpenCellPoly K k n) (f : OpenCellPoly K k n) :
    liftOpenCellPolyEquivHom φ
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) f) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (φ f) :=
  IsLocalization.lift_eq _ f

/-- $K$-algebra automorphism of `GrassmannianRatField K k n` induced by the right torus action
$[I_k \mid Y] \cdot \mathrm{diag}(d_0, \dots, d_{n - 1}) \sim [I_k \mid \widetilde{Y}]$ with
$\tilde{y}_{rc} = y_{rc} d_{c + k} / d_r$. -/
noncomputable def torusScaleRatEquiv {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) : GrassmannianRatField K k n ≃ₐ[K] GrassmannianRatField K k n :=
  AlgEquiv.ofAlgHom
    (liftOpenCellPolyEquivHom (torusScalePolyEquiv hkn d))
    (liftOpenCellPolyEquivHom (torusScalePolyEquiv hkn d).symm)
    (by
      apply IsLocalization.algHom_ext (nonZeroDivisors (OpenCellPoly K k n))
      apply MvPolynomial.algHom_ext; intro p
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change liftOpenCellPolyEquivHom (torusScalePolyEquiv hkn d)
          (liftOpenCellPolyEquivHom (torusScalePolyEquiv hkn d).symm
            (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p))) =
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p)
      rw [liftOpenCellPolyEquivHom_algebraMap, liftOpenCellPolyEquivHom_algebraMap,
        (torusScalePolyEquiv hkn d).apply_symm_apply])
    (by
      apply IsLocalization.algHom_ext (nonZeroDivisors (OpenCellPoly K k n))
      apply MvPolynomial.algHom_ext; intro p
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      change liftOpenCellPolyEquivHom (torusScalePolyEquiv hkn d).symm
          (liftOpenCellPolyEquivHom (torusScalePolyEquiv hkn d)
            (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p))) =
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p)
      rw [liftOpenCellPolyEquivHom_algebraMap, liftOpenCellPolyEquivHom_algebraMap,
        (torusScalePolyEquiv hkn d).symm_apply_apply])

@[simp, grind =]
theorem torusScaleRatEquiv_algebraMap {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (f : OpenCellPoly K k n) :
    torusScaleRatEquiv hkn d (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) f) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        (torusScalePolyEquiv hkn d f) := by
  exact liftOpenCellPolyEquivHom_algebraMap _ f

@[simp, grind =]
theorem torusScaleRatEquiv_symm_algebraMap {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (f : OpenCellPoly K k n) :
    (torusScaleRatEquiv hkn d).symm
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) f) =
      algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
        ((torusScalePolyEquiv hkn d).symm f) := by
  exact liftOpenCellPolyEquivHom_algebraMap _ f

@[grind =]
theorem torusScaleRatEquiv_algebraMap_X {K : Type*} [Field K] {k n : ℕ} (hkn : k ≤ n)
    (d : Fin n → Kˣ) (p : Fin k × Fin (n - k)) :
    torusScaleRatEquiv hkn d
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p)) =
      algebraMap K (GrassmannianRatField K k n)
          ((d ⟨p.2.1 + k, by omega⟩ : K) / (d ⟨p.1.1, by omega⟩ : K)) *
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n) (MvPolynomial.X p) := by
  rw [torusScaleRatEquiv_algebraMap, torusScalePolyEquiv_X, map_mul,
    MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K (OpenCellPoly K k n)
    (GrassmannianRatField K k n)]

private lemma zpow_sum_fin {G ι : Type*} [CommGroup G]
    (a : G) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, zpow_add, Finset.prod_insert hx, ih]

private lemma prod_div_eq_prod_torusWeightMatrix {K : Type*} [Field K] {k n : ℕ}
    {d : Fin n → K} (hd : ∀ r, d r ≠ 0) (i : Fin k) (j : Fin (n - k)) :
    (∏ r ∈ grassmannianClusterIndexSet k n i j, d r) /
        (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), d r) =
      ∏ r : Fin n, d r ^ torusWeightMatrix k n (i, j) r := by
  have h1 : (∏ r ∈ grassmannianClusterIndexSet k n i j, d r) =
      ∏ r : Fin n, if r ∈ grassmannianClusterIndexSet k n i j then d r else 1 := by
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : (∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), d r) =
      ∏ r : Fin n, if r.1 < k then d r else 1 := Finset.prod_filter _ _
  rw [h1, h2, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [torusWeightMatrix_apply]; split_ifs <;> simp [div_self (hd r)]

private lemma prod_torusWeightMatrix_zpow_exchange_eq_one {K : Type*} [Field K] {k n : ℕ}
    (d : Fin n → Kˣ) (u : MutableGridIndex k n) :
    (∏ v : Fin k × Fin (n - k),
      (∏ r : Fin n, (d r : K) ^ torusWeightMatrix k n v r) ^
        grassmannianExchangeMatrix k n u v) = 1 := by
  simp_rw [← Finset.prod_zpow]
  rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  have hzpow : ∀ v : Fin k × Fin (n - k),
      ((d r : K) ^ torusWeightMatrix k n v r) ^ grassmannianExchangeMatrix k n u v =
        ((d r ^ (grassmannianExchangeMatrix k n u v * torusWeightMatrix k n v r) : Kˣ) : K) :=
    fun v ↦ by rw [← Units.val_zpow_eq_zpow_val, ← Units.val_zpow_eq_zpow_val, ← zpow_mul, mul_comm]
  simp_rw [hzpow, ← Units.coe_prod, ← zpow_sum_fin]
  have hzero : (∑ v : Fin k × Fin (n - k),
      grassmannianExchangeMatrix k n u v * torusWeightMatrix k n v r) = 0 := by
    simpa [Matrix.mul_apply] using
      congrFun (congrFun (grassmannianTau_torusWeight_eq_zero k n) u) r
  rw [hzero, zpow_zero, Units.val_one]

/-- Diagonal torus scaling of each initial cluster polynomial `initClusterPoly K hk hkn i j` by
the character $\prod_r d_r^{C((i, j), r)}$. -/
theorem torusScalePolyEquiv_initClusterPoly {K : Type*} [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (d : Fin n → Kˣ) (i : Fin k) (j : Fin (n - k)) :
    torusScalePolyEquiv hkn.le d (initClusterPoly K hk hkn i j) =
      MvPolynomial.C (∏ r : Fin n, ((d r : K) ^ torusWeightMatrix k n (i, j) r)) *
        initClusterPoly K hk hkn i j := by
  let φ := (torusScalePolyEquiv hkn.le d).toAlgHom.toRingHom
  change φ (initClusterPoly K hk hkn i j) = _
  conv_lhs =>
    rw [initClusterPoly_def, openCellPlucker_def, ← Matrix.pluckerMinor_map,
      genericOpenCellMatrix_def, openCellLift_map]
  let D_left : Matrix (Fin k) (Fin k) (OpenCellPoly K k n) :=
    Matrix.diagonal fun r ↦ MvPolynomial.C (((d ⟨r.1, by omega⟩ : K))⁻¹)
  let D_right : Matrix (Fin n) (Fin n) (OpenCellPoly K k n) :=
    Matrix.diagonal fun c ↦ MvPolynomial.C (d c : K)
  have hmat : openCellLift ((Matrix.of fun r c ↦ MvPolynomial.X (r, c)).map φ) =
      D_left * (genericOpenCellMatrix K k n hkn.le * D_right) := by
    ext r c
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · simp only [D_left, D_right, Matrix.diagonal_apply_eq, Matrix.mul_diagonal,
        openCellLift_apply, genericOpenCellMatrix_apply, Matrix.map_apply, Matrix.of_apply]
      split_ifs with hck hrc
      · have hrc_eq : (⟨r.1, by omega⟩ : Fin n) = c := Fin.ext hrc
        rw [hrc_eq, one_mul, ← MvPolynomial.C_mul, inv_mul_cancel₀ (Units.ne_zero _),
          MvPolynomial.C_1]
      · simp
      · have hφX : φ (MvPolynomial.X (r, ⟨c.1 - k, by omega⟩)) =
            MvPolynomial.C ((d ⟨(⟨c.1 - k, by omega⟩ : Fin (n - k)).1 + k, by omega⟩ : K) /
              (d ⟨r.1, by omega⟩ : K)) * MvPolynomial.X (r, ⟨c.1 - k, by omega⟩) :=
          torusScalePolyEquiv_X hkn.le d (r, ⟨c.1 - k, by omega⟩)
        have hc : (⟨(⟨c.1 - k, by omega⟩ : Fin (n - k)).1 + k, by omega⟩ : Fin n) = c :=
          Fin.ext (by dsimp; omega)
        rw [hc] at hφX
        rw [hφX, div_eq_inv_mul, MvPolynomial.C_mul, mul_assoc,
          mul_comm (MvPolynomial.C (d c : K))]
    · intro r' _ hr'; simp [D_left, Matrix.diagonal_apply_ne _ hr'.symm]
    · simp
  rw [hmat, Matrix.pluckerMinor_mul, pluckerMinor_mul_diagonal, map_grassmannianClusterEmb,
    ← openCellPlucker_def, ← initClusterPoly_def]
  have hdetL : D_left.det =
      MvPolynomial.C ((∏ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < k), (d r : K))⁻¹) := by
    rw [Matrix.det_diagonal, ← map_prod, ← Finset.prod_inv_distrib]; congr 1
    refine Finset.prod_nbij (fun r : Fin k ↦ (⟨r.1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro r _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩
    · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
    · intro r hr; exact ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  have hprodR : (∏ r ∈ grassmannianClusterIndexSet k n i j, MvPolynomial.C (d r : K)) =
      MvPolynomial.C (∏ r ∈ grassmannianClusterIndexSet k n i j, (d r : K)) :=
    (map_prod (MvPolynomial.C : K →+* OpenCellPoly K k n) _ _).symm
  rw [hdetL, hprodR, mul_left_comm, ← MvPolynomial.C_mul, mul_comm _ (∏ r ∈ _, (d r : K)),
    ← div_eq_mul_inv, prod_div_eq_prod_torusWeightMatrix (fun r ↦ (d r).ne_zero) i j, mul_comm]

/-- Invariance of the Grassmannian $\tau$-cluster functions under the torus action
`torusScaleRatEquiv` induced by $X \mapsto X \cdot \mathrm{diag}(d_0, \dots, d_{n - 1})$ (valid
for all diagonal matrices in $(K^\times)^n$, and in particular on the Cartan subgroup
$\mathcal{H}$). -/
theorem grassmannianTau_torusScale_eq (K : Type*) [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (d : Fin n → Kˣ) (u : MutableGridIndex k n) :
    torusScaleRatEquiv hkn.le d (grassmannianTauRat K hk hkn u) =
      grassmannianTauRat K hk hkn u := by
  rw [grassmannianTauRat_def, map_prod]
  have hfactor : ∀ v : Fin k × Fin (n - k),
      torusScaleRatEquiv hkn.le d
        ((algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn v.1 v.2)) ^ grassmannianExchangeMatrix k n u v) =
      algebraMap K (GrassmannianRatField K k n)
          ((∏ r : Fin n, (d r : K) ^ torusWeightMatrix k n v r) ^
            grassmannianExchangeMatrix k n u v) *
      (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn v.1 v.2)) ^ grassmannianExchangeMatrix k n u v := fun v ↦ by
    rw [map_zpow₀, torusScaleRatEquiv_algebraMap,
      torusScalePolyEquiv_initClusterPoly hk hkn d v.1 v.2, map_mul,
      MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply K
      (OpenCellPoly K k n) (GrassmannianRatField K k n), mul_zpow, map_zpow₀]
  simp_rw [hfactor, Finset.prod_mul_distrib, ← map_prod,
    prod_torusWeightMatrix_zpow_exchange_eq_one d u, map_one, one_mul]

/-- Concrete matrix-level evaluation of the homogeneous $\tau$-coordinate on any
$X \in \mathrm{Matrix}\, (\mathrm{Fin}\, k)\, (\mathrm{Fin}\, n)\, K$ over a field $K$. -/
noncomputable def grassmannianTauEval {K : Type*} [Field K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (X : Matrix (Fin k) (Fin n) K) (u : MutableGridIndex k n) : K :=
  ∏ v : Fin k × Fin (n - k),
    (X.pluckerMinor (grassmannianClusterEmb hk hkn v.1 v.2) /
      X.pluckerMinor (stdPluckerEmb hkn.le)) ^ grassmannianExchangeMatrix k n u v

/-- Definitional equation for `grassmannianTauEval`. -/
theorem grassmannianTauEval_def {K : Type*} [Field K] {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (X : Matrix (Fin k) (Fin n) K) (u : MutableGridIndex k n) :
    grassmannianTauEval hk hkn X u =
      ∏ v : Fin k × Fin (n - k),
        (X.pluckerMinor (grassmannianClusterEmb hk hkn v.1 v.2) /
          X.pluckerMinor (stdPluckerEmb hkn.le)) ^ grassmannianExchangeMatrix k n u v := by
  rfl

/-- Matrix-level $\mathcal{H}$-invariance of $\tau_{ij}$: for any $X \in \mathrm{Matrix}\,
(\mathrm{Fin}\, k)\, (\mathrm{Fin}\, n)\, K$ and any nowhere-vanishing diagonal vector $d :
\mathrm{Fin}\, n \to K$, right multiplication $X \mapsto X \cdot \mathrm{diag}(d)$ leaves
`grassmannianTauEval hk hkn X u` invariant. -/
theorem grassmannianTauEval_mul_diagonal {K : Type*} [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (X : Matrix (Fin k) (Fin n) K)
    {d : Fin n → K} (hd : ∀ r, d r ≠ 0) (u : MutableGridIndex k n) :
    grassmannianTauEval hk hkn (X * Matrix.diagonal d) u = grassmannianTauEval hk hkn X u := by
  rw [grassmannianTauEval_def, grassmannianTauEval_def]
  have hterm : ∀ v : Fin k × Fin (n - k),
      ((X * Matrix.diagonal d).pluckerMinor (grassmannianClusterEmb hk hkn v.1 v.2) /
        (X * Matrix.diagonal d).pluckerMinor (stdPluckerEmb hkn.le)) =
      (X.pluckerMinor (grassmannianClusterEmb hk hkn v.1 v.2) /
        X.pluckerMinor (stdPluckerEmb hkn.le)) *
      (∏ r : Fin n, d r ^ torusWeightMatrix k n v r) := fun v ↦ by
    rw [pluckerMinor_mul_diagonal, pluckerMinor_mul_diagonal, map_grassmannianClusterEmb,
      map_stdPluckerEmb, mul_div_mul_comm, prod_div_eq_prod_torusWeightMatrix hd v.1 v.2]
  simp_rw [hterm, mul_zpow]
  rw [Finset.prod_mul_distrib]
  let dUnit : Fin n → Kˣ := fun r ↦ Units.mk0 (d r) (hd r)
  have h1 : (∏ v : Fin k × Fin (n - k),
      (∏ r : Fin n, d r ^ torusWeightMatrix k n v r) ^
        grassmannianExchangeMatrix k n u v) = 1 :=
    prod_torusWeightMatrix_zpow_exchange_eq_one dUnit u
  rw [h1, mul_one]

end TorusInvariance

/-! ### Reduced $\mathcal{H}$-weight matrix and full column rank $n - 1$ -/

section ReducedTorusWeight

/-- Reduced integer torus-weight matrix $C_{\mathrm{red}}$ of size
$(k(n - k)) \times (n - 1)$ for the Cartan subgroup $\mathcal{H} \cong (K^\times)^{n - 1}$
parameterized by $d_a = t_a$ ($a < n - 1$) and $d_{n - 1} = (\prod_{a < n - 1} t_a)^{-1}$. -/
def reducedTorusWeightMatrix (k n : ℕ) :
    Matrix (Fin k × Fin (n - k)) (Fin (n - 1)) ℤ :=
  Matrix.of fun p a ↦
    torusWeightMatrix k n p ⟨a.1, by have := a.2; omega⟩ -
      torusWeightMatrix k n p ⟨n - 1, by have := a.2; omega⟩

/-- Definitional equation for `reducedTorusWeightMatrix`. -/
theorem reducedTorusWeightMatrix_def (k n : ℕ) :
    reducedTorusWeightMatrix k n =
      Matrix.of fun p a ↦
        torusWeightMatrix k n p ⟨a.1, by have := a.2; omega⟩ -
          torusWeightMatrix k n p ⟨n - 1, by have := a.2; omega⟩ := by
  rfl

@[simp, grind =]
theorem reducedTorusWeightMatrix_apply (k n : ℕ)
    (p : Fin k × Fin (n - k)) (a : Fin (n - 1)) :
    reducedTorusWeightMatrix k n p a =
      torusWeightMatrix k n p ⟨a.1, by have := a.2; omega⟩ -
        torusWeightMatrix k n p ⟨n - 1, by have := a.2; omega⟩ := by
  rfl

/-- Exact matrix orthogonality $\widetilde{B} C_{\mathrm{red}} = 0$ between
`grassmannianExchangeMatrix k n` and `reducedTorusWeightMatrix k n`. -/
@[simp]
theorem grassmannianTau_reducedTorusWeight_eq_zero (k n : ℕ) :
    grassmannianExchangeMatrix k n * reducedTorusWeightMatrix k n = 0 := by
  ext u a
  rw [Matrix.mul_apply, Matrix.zero_apply]
  simp only [reducedTorusWeightMatrix_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 := congrFun (congrFun (grassmannianTau_torusWeight_eq_zero k n) u)
    ⟨a.1, by have := a.2; omega⟩
  have h2 := congrFun (congrFun (grassmannianTau_torusWeight_eq_zero k n) u)
    ⟨n - 1, by have := a.2; omega⟩
  simp only [Matrix.mul_apply, Matrix.zero_apply] at h1 h2
  rw [h1, h2, sub_self]

/-- On the Cartan subgroup $\prod_{r < n} d_r = 1$, the full $n$-torus character weight
$\prod_{r < n} d_r^{C(p, r)}$ reduces to the $(n - 1)$-parameter character weight
$\prod_{a < n - 1} d_a^{C_{\mathrm{red}}(p, a)}$. -/
theorem prod_torusWeightMatrix_eq_reduced {K : Type*} [Field K] {k n : ℕ}
    {d : Fin n → Kˣ} (hd : ∏ r : Fin n, d r = 1) (p : Fin k × Fin (n - k)) :
    ∏ r : Fin n, (d r : K) ^ torusWeightMatrix k n p r =
      ∏ a : Fin (n - 1),
        (d ⟨a.1, by have := a.2; omega⟩ : K) ^ reducedTorusWeightMatrix k n p a := by
  have hn1 : 1 ≤ n := by have := p.2.2; omega
  let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr (by omega)
  suffices hU : (∏ r : Fin n, d r ^ torusWeightMatrix k n p r) =
      ∏ a : Fin (n - 1),
        d ⟨a.1, by have := a.2; omega⟩ ^ reducedTorusWeightMatrix k n p a by
    have hcast := congrArg (Units.val : Kˣ → K) hU
    simpa only [Units.coe_prod, Units.val_zpow_eq_zpow_val] using hcast
  have hd_split : (∏ a : Fin (n - 1), d (e a.castSucc)) * d (e (Fin.last (n - 1))) = 1 := by
    rw [← Fin.prod_univ_castSucc (fun m ↦ d (e m)), Equiv.prod_comp e]; exact hd
  have hd_last : d (e (Fin.last (n - 1))) = (∏ a : Fin (n - 1), d (e a.castSucc))⁻¹ :=
    eq_inv_of_mul_eq_one_right hd_split
  let w : Fin n → ℤ := fun r ↦ torusWeightMatrix k n p r
  rw [show (∏ r : Fin n, d r ^ torusWeightMatrix k n p r) = ∏ r : Fin n, d r ^ w r from rfl,
    ← Equiv.prod_comp e (fun r ↦ d r ^ w r), Fin.prod_univ_castSucc,
    hd_last, inv_zpow, ← zpow_neg, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have he_cast : e a.castSucc = ⟨a.1, by have := a.2; omega⟩ := rfl
  have he_last : e (Fin.last (n - 1)) = ⟨n - 1, by have := a.2; omega⟩ := rfl
  rw [← zpow_add, ← sub_eq_add_neg]
  simp only [w, he_cast, he_last, reducedTorusWeightMatrix_apply]

/-- Action of `torusScaleRatEquiv` on the initial cluster variables over the Cartan subgroup
$\prod_r d_r = 1$ in terms of `reducedTorusWeightMatrix`. -/
theorem torusScaleRatEquiv_initClusterPoly_of_prod_eq_one {K : Type*} [Field K] {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) {d : Fin n → Kˣ} (hd : ∏ r : Fin n, d r = 1)
    (i : Fin k) (j : Fin (n - k)) :
    torusScaleRatEquiv hkn.le d
        (algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn i j)) =
      algebraMap K (GrassmannianRatField K k n)
          (∏ a : Fin (n - 1),
            (d ⟨a.1, by have := a.2; omega⟩ : K) ^
              reducedTorusWeightMatrix k n (i, j) a) *
        algebraMap (OpenCellPoly K k n) (GrassmannianRatField K k n)
          (initClusterPoly K hk hkn i j) := by
  rw [torusScaleRatEquiv_algebraMap, torusScalePolyEquiv_initClusterPoly hk hkn d i j,
    prod_torusWeightMatrix_eq_reduced hd (i, j), map_mul, MvPolynomial.C_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply K (OpenCellPoly K k n) (GrassmannianRatField K k n)]

private lemma reducedTorusWeightMatrix_last_col {k n : ℕ} (hkn : k < n)
    (i : Fin k) (a : Fin (n - 1)) :
    reducedTorusWeightMatrix k n (i, ⟨n - k - 1, by omega⟩) a =
      (if a.1 = i.1 then -1 else 0) - 1 := by
  have hl : solidMinorSize k n i ⟨n - k - 1, by omega⟩ = 1 := by
    rw [solidMinorSize_def]; dsimp; omega
  rw [reducedTorusWeightMatrix_apply, torusWeightMatrix_apply, torusWeightMatrix_apply]
  dsimp only
  simp only [mem_grassmannianClusterIndexSet_iff_solid hkn, hl]
  have hi := i.2; have ha := a.2; split_ifs <;> omega

private lemma reducedTorusWeightMatrix_top_row {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (j : Fin (n - k)) (hj : j.1 + k < n - 1) (a : Fin (n - 1)) :
    reducedTorusWeightMatrix k n (⟨0, hk⟩, j) a =
      (if a.1 = j.1 + k then 1 else 0) - (if a.1 = 0 then 1 else 0) := by
  have hl : solidMinorSize k n ⟨0, hk⟩ j = 1 := by
    rw [solidMinorSize_def]; dsimp; have := j.2; omega
  rw [reducedTorusWeightMatrix_apply, torusWeightMatrix_apply, torusWeightMatrix_apply]
  dsimp only
  simp only [mem_grassmannianClusterIndexSet_iff_solid hkn, hl]
  have ha := a.2; split_ifs <;> omega

private lemma sum_ite_fin_val_mul {K : Type*} [Semiring K] {m : ℕ}
    (v : Fin m → K) (c : K) (idx : Fin m) :
    (∑ a : Fin m, (if a.1 = idx.1 then c else 0) * v a) = c * v idx := by
  rw [Finset.sum_eq_single idx]
  · simp
  · intro a _ ha; simp [Fin.val_ne_of_ne ha]
  · simp

/-- Full column rank $n - 1$ of `reducedTorusWeightMatrix k n` over any characteristic-zero
field $K$ for $1 \le k < n$. -/
theorem linearIndependent_cols_reducedTorusWeightMatrix (K : Type*) [Field K] [CharZero K]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    LinearIndependent K
      (fun a : Fin (n - 1) ↦
        ((reducedTorusWeightMatrix k n).map (Int.cast : ℤ → K)).transpose a) := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hrow : ∀ p : Fin k × Fin (n - k),
      ∑ a : Fin (n - 1), (reducedTorusWeightMatrix k n p a : K) * v a = 0 := fun p ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hv p
  let a₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hpi : ∀ i : Fin k, v ⟨i.1, by omega⟩ = -(∑ a : Fin (n - 1), v a) := fun i ↦ by
    have hp := hrow (i, ⟨n - k - 1, by omega⟩)
    simp_rw [reducedTorusWeightMatrix_last_col hkn i] at hp
    have hsum_ite : (∑ a : Fin (n - 1),
        (((if a.1 = i.1 then (-1 : ℤ) else 0) - 1 : ℤ) : K) * v a) =
        -v ⟨i.1, by omega⟩ - ∑ a : Fin (n - 1), v a := by
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, sub_mul,
        one_mul, Finset.sum_sub_distrib]
      simpa using sum_ite_fin_val_mul v (-1 : K) ⟨i.1, by omega⟩
    rw [hsum_ite] at hp; linear_combination -hp
  have hpi0 : ∀ i : Fin k, v ⟨i.1, by omega⟩ = v a₀ := fun i ↦
    (hpi i).trans (hpi ⟨0, hk⟩).symm
  have hqj : ∀ (j : Fin (n - k)) (hj : j.1 + k < n - 1), v ⟨j.1 + k, hj⟩ = v a₀ := fun j hj ↦ by
    have hq := hrow (⟨0, hk⟩, j)
    simp_rw [reducedTorusWeightMatrix_top_row hk hkn j hj] at hq
    have hsum_ite : (∑ a : Fin (n - 1),
        (((if a.1 = j.1 + k then (1 : ℤ) else 0) -
          (if a.1 = 0 then (1 : ℤ) else 0) : ℤ) : K) * v a) =
        v ⟨j.1 + k, hj⟩ - v a₀ := by
      simp only [Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, sub_mul,
        Finset.sum_sub_distrib]
      have h1 := sum_ite_fin_val_mul v (1 : K) ⟨j.1 + k, hj⟩
      have h2 := sum_ite_fin_val_mul v (1 : K) a₀
      dsimp [a₀] at h1 h2 ⊢
      rw [h1, h2, one_mul, one_mul]
    rw [hsum_ite] at hq; exact sub_eq_zero.mp hq
  have hall : ∀ a : Fin (n - 1), v a = v a₀ := fun a ↦ by
    by_cases hak : a.1 < k
    · exact hpi0 ⟨a.1, hak⟩
    · have hjk : (⟨a.1 - k, by omega⟩ : Fin (n - k)).1 + k < n - 1 := by dsimp; omega
      have h := hqj ⟨a.1 - k, by omega⟩ hjk
      have ha_eq : (⟨(⟨a.1 - k, by omega⟩ : Fin (n - k)).1 + k, hjk⟩ : Fin (n - 1)) = a :=
        Fin.ext (by dsimp; omega)
      rwa [ha_eq] at h
  have hsum_v : (∑ a : Fin (n - 1), v a) = ((n - 1 : ℕ) : K) * v a₀ := by
    simp_rw [hall]; simp [Finset.sum_const, nsmul_eq_mul]
  have hv0_eq : (n : K) * v a₀ = 0 := by
    have h0 := hpi ⟨0, hk⟩
    change v a₀ = -∑ a : Fin (n - 1), v a at h0
    rw [hsum_v] at h0
    have hn_cast : ((n - 1 : ℕ) : K) + 1 = (n : K) := by
      exact_mod_cast (show n - 1 + 1 = n by omega)
    calc (n : K) * v a₀ = (((n - 1 : ℕ) : K) + 1) * v a₀ := by rw [hn_cast]
      _ = ((n - 1 : ℕ) : K) * v a₀ + v a₀ := by ring
      _ = 0 := by linear_combination h0
  have hv0 : v a₀ = 0 :=
    (mul_eq_zero.mp hv0_eq).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  intro a; rw [hall a, hv0]

end ReducedTorusWeight

end Papers.arxiv_0909_0361
