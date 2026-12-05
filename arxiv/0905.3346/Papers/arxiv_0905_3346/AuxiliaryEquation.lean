module

/- Source paper attribution (adapted work):
   Adapted from: Konstantine Zelator, "A family of diophantine equations of the form
   x^4 + 2nx^2y^2 + my^4 = z^2 with no solutions in (Z+)^3", arXiv:0905.3346 (v1),
   https://arxiv.org/abs/0905.3346. Copyright (c) 2009 Konstantine Zelator, licensed under
   CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/,
   https://creativecommons.org/licenses/by/3.0/legalcode), provided without warranties
   (see Sections 5-6 of CC BY 3.0). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Solutions of $x^2 + \ell y^2 = z^2$

This module formalizes the positive-integer parametric description of the auxiliary Diophantine
equation $x^2 + \ell y^2 = z^2$ ($\ell > 0$), its specialization to coprime solutions satisfying
$\gcd(x, y) = 1$, the sharp bidirectional gcd criterion for coprime parametric solutions, and
elementary parity and coprime-power descent lemmas used in biquadratic descent arguments.

## Main declarations

- `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_pos_iff`: characterization of positive integer
  solutions $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^2 + \ell y^2 = z^2$ ($\ell > 0$) via rational
  half-integer parametric formulas over $\mathbb{Q}$.
- `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_pos_iff_two_mul`: cleared-denominator $\mathbb{Z}$
  form of `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_pos_iff`.
- `Papers.«arxiv-0905.3346».exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq`: necessity of the
  $d \in \{1, 2\}$ parametric representation over $\mathbb{Q}$ for positive solutions with
  $\gcd(x, y) = 1$.
- `Papers.«arxiv-0905.3346».exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq`: cleared-denominator
  $\mathbb{Z}$ form of
  `Papers.«arxiv-0905.3346».exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq`.
- `Papers.«arxiv-0905.3346».exists_pos_sq_add_mul_sq_eq_sq_e2_params_gcd_ne_one`: positive-integer
  witness showing that $d \in \{1, 2\}$ alone does not force $\gcd(x, y) = 1$ in the converse
  direction.
- `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_and_gcd_eq_one_iff`: exact bidirectional
  characterization of positive integer solutions to $x^2 + \ell y^2 = z^2$ with $\gcd(x, y) = 1$
  via the additional condition $d \cdot \gcd(\rho_1 k^2 - \rho_2 \lambda^2, 2 k \lambda) = 2$.
- `Papers.«arxiv-0905.3346».eq_two_of_odd_mul_aux_two_mul`: parity elimination of $d = 1$ when
  $\ell$ is odd and $y = 2 w$ is even.
- `Papers.«arxiv-0905.3346».exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one`: coprime positive-integer
  factorization of $a b = c^2$ into squares $a = a_1^2$, $b = b_1^2$ with $c = a_1 b_1$.
- `Papers.«arxiv-0905.3346».exists_pos_fourth_of_mul_eq_fourth_of_gcd_eq_one`: coprime
  positive-integer factorization of $a b = c^4$ into fourth powers $a = a_1^4$, $b = b_1^4$ with
  $c = a_1 b_1$.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:0905.3346v1`,
`main.tex:49-82`):
- Unconstrained positive-integer parametrization (`main.tex:52-63`):
  `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_pos_iff`,
  `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_pos_iff_two_mul`.
- Coprime $(x, y) = 1$ parametrization, Equation `(2)` (`main.tex:63-77`):
  `Papers.«arxiv-0905.3346».exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq`,
  `Papers.«arxiv-0905.3346».exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq`,
  `Papers.«arxiv-0905.3346».exists_pos_sq_add_mul_sq_eq_sq_e2_params_gcd_ne_one`,
  `Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_and_gcd_eq_one_iff`.
- Downstream parity and coprime-power descent steps (`main.tex:215-230`, `main.tex:268-305`,
  `main.tex:385-428`): `Papers.«arxiv-0905.3346».eq_two_of_odd_mul_aux_two_mul`,
  `Papers.«arxiv-0905.3346».exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one`,
  `Papers.«arxiv-0905.3346».exists_pos_fourth_of_mul_eq_fourth_of_gcd_eq_one`.

## Formalization notes

- **Statement note on Equation `(2)` (`main.tex:63-77`, `arXiv:0905.3346v1`)**: Restricting the
  scaling parameter $d$ to $\{1, 2\}$ is necessary for $\gcd(x, y) = 1$ (which is the sole
  direction invoked in Section 3), while the converse direction additionally requires
  $d \cdot \gcd(\rho_1 k^2 - \rho_2 \lambda^2, 2 k \lambda) = 2$, as witnessed on positive integers
  by $\ell = 3, d = 2, k = 3, \lambda = 1, \rho_1 = 3, \rho_2 = 1 \mapsto (x, y, z) = (26, 6, 28)
  \in (\mathbb{Z}^+)^3$ with $\gcd(26, 6) = 2 \neq 1$
  (`Papers.«arxiv-0905.3346».exists_pos_sq_add_mul_sq_eq_sq_e2_params_gcd_ne_one`). Both the
  verbatim necessity implication
  (`Papers.«arxiv-0905.3346».exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq`) and the exact
  bidirectional characterization
  (`Papers.«arxiv-0905.3346».sq_add_mul_sq_eq_sq_and_gcd_eq_one_iff`) are formalized below.
-/

@[expose] public section

namespace Papers.arxiv_0905_3346

private lemma rat_eq_div_two_iff {a b : ℤ} : (a : ℚ) = (b : ℚ) / 2 ↔ 2 * a = b := by
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
  exact_mod_cast Iff.rfl

private lemma exists_mul_sq_of_coprime_mul_eq_mul_sq {u v l y : ℕ}
    (hl : 0 < l) (hy : 0 < y) (huv : Nat.Coprime u v) (heq : u * v = l * y ^ 2) :
    ∃ k lam r₁ r₂ : ℕ,
      0 < k ∧ 0 < lam ∧ 0 < r₁ ∧ 0 < r₂ ∧
      Nat.Coprime k lam ∧ r₁ * r₂ = l ∧
      y = k * lam ∧ v = r₁ * k ^ 2 ∧ u = r₂ * lam ^ 2 := by
  let k : ℕ := Nat.gcd v y
  let lam : ℕ := Nat.gcd u y
  have hk_cop_lam : Nat.Coprime k lam :=
    (huv.symm.coprime_dvd_left (Nat.gcd_dvd_left v y)).coprime_dvd_right (Nat.gcd_dvd_left u y)
  have hy_uv : y ∣ u * v := ⟨l * y, by rw [heq]; ring⟩
  have hy_uk : y ∣ u * k := by
    have h1 : y ∣ Nat.gcd (u * v) (u * y) := Nat.dvd_gcd hy_uv (dvd_mul_left y u)
    rwa [Nat.gcd_mul_left] at h1
  have hy_klam : y ∣ k * lam := by
    have h2 : y ∣ Nat.gcd (u * k) (y * k) := Nat.dvd_gcd hy_uk (dvd_mul_right y k)
    rw [Nat.gcd_mul_right, mul_comm] at h2
    exact h2
  have hklam_y : k * lam ∣ y :=
    hk_cop_lam.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right v y) (Nat.gcd_dvd_right u y)
  have hy_eq : y = k * lam := Nat.dvd_antisymm hy_klam hklam_y
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, zero_mul] at hy_eq
    exact hy.ne' hy_eq
  have hlam_pos : 0 < lam := Nat.pos_of_ne_zero fun hlam0 ↦ by
    rw [hlam0, mul_zero] at hy_eq
    exact hy.ne' hy_eq
  have hk2_dvd_v : k ^ 2 ∣ v := by
    have hcop_k2 : Nat.Coprime (k ^ 2) u :=
      (huv.symm.coprime_dvd_left (Nat.gcd_dvd_left v y)).pow_left 2
    refine hcop_k2.dvd_of_dvd_mul_left ⟨l * lam ^ 2, ?_⟩
    rw [heq, hy_eq]
    ring
  have hlam2_dvd_u : lam ^ 2 ∣ u := by
    have hcop_lam2 : Nat.Coprime (lam ^ 2) v :=
      (huv.coprime_dvd_left (Nat.gcd_dvd_left u y)).pow_left 2
    refine hcop_lam2.dvd_of_dvd_mul_left ⟨l * k ^ 2, ?_⟩
    rw [mul_comm, heq, hy_eq]
    ring
  obtain ⟨r₁, hr₁⟩ := hk2_dvd_v
  obtain ⟨r₂, hr₂⟩ := hlam2_dvd_u
  have hr₁_eq : v = r₁ * k ^ 2 := by rw [hr₁, mul_comm]
  have hr₂_eq : u = r₂ * lam ^ 2 := by rw [hr₂, mul_comm]
  have hr_mul_y2 : r₁ * r₂ * y ^ 2 = l * y ^ 2 := by
    calc
      r₁ * r₂ * y ^ 2 = r₁ * r₂ * (k * lam) ^ 2 := by rw [hy_eq]
      _ = r₂ * lam ^ 2 * (r₁ * k ^ 2) := by ring
      _ = u * v := by rw [← hr₂_eq, ← hr₁_eq]
      _ = l * y ^ 2 := heq
  have hr_mul : r₁ * r₂ = l := Nat.mul_right_cancel (pow_pos hy 2) hr_mul_y2
  have hr₁_pos : 0 < r₁ := Nat.pos_of_ne_zero fun hr0 ↦ by
    rw [hr0, zero_mul] at hr_mul
    exact hl.ne' hr_mul.symm
  have hr₂_pos : 0 < r₂ := Nat.pos_of_ne_zero fun hr0 ↦ by
    rw [hr0, mul_zero] at hr_mul
    exact hl.ne' hr_mul.symm
  exact ⟨k, lam, r₁, r₂, hk_pos, hlam_pos, hr₁_pos, hr₂_pos, hk_cop_lam, hr_mul, hy_eq, hr₁_eq,
    hr₂_eq⟩

/-- Every positive integer solution $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^2 + \ell y^2 = z^2$
($\ell > 0$) with $\gcd(x, y) = 1$ admits positive integer parameters $d, k, \lambda, \rho_1,
\rho_2$ with $\gcd(k, \lambda) = 1$, $\rho_1 \rho_2 = \ell$, $d \in \{1, 2\}$,
$\rho_1 k^2 - \rho_2 \lambda^2 > 0$, $2 x = d (\rho_1 k^2 - \rho_2 \lambda^2)$,
$y = d k \lambda$, and $2 z = d (\rho_1 k^2 + \rho_2 \lambda^2)$. -/
theorem exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq {ℓ x y z : ℤ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x ^ 2 + ℓ * y ^ 2 = z ^ 2) (hcop : Int.gcd x y = 1) :
    ∃ d k lam ρ₁ ρ₂ : ℤ,
      0 < d ∧ 0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
      Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = ℓ ∧ (d = 1 ∨ d = 2) ∧
      0 < ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 ∧
      2 * x = d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) ∧
      y = d * k * lam ∧
      2 * z = d * (ρ₁ * k ^ 2 + ρ₂ * lam ^ 2) := by
  have hfac : (z - x) * (z + x) = ℓ * y ^ 2 := by linear_combination -heq
  have hzx_pos : 0 < z + x := add_pos hz hx
  have hzmx_pos : 0 < z - x := by
    have hprod_pos : 0 < (z - x) * (z + x) := by
      rw [hfac]
      positivity
    exact pos_of_mul_pos_left hprod_pos hzx_pos.le
  let xn : ℕ := x.natAbs
  let yn : ℕ := y.natAbs
  let zn : ℕ := z.natAbs
  let ln : ℕ := ℓ.natAbs
  let A : ℕ := (z - x).natAbs
  let B : ℕ := (z + x).natAbs
  have hx_eq : (xn : ℤ) = x := Int.natAbs_of_nonneg hx.le
  have hy_eq : (yn : ℤ) = y := Int.natAbs_of_nonneg hy.le
  have hz_eq : (zn : ℤ) = z := Int.natAbs_of_nonneg hz.le
  have hℓ_eq : (ln : ℤ) = ℓ := Int.natAbs_of_nonneg hℓ.le
  have hA_eq : (A : ℤ) = z - x := Int.natAbs_of_nonneg hzmx_pos.le
  have hB_eq : (B : ℤ) = z + x := Int.natAbs_of_nonneg hzx_pos.le
  have hyn_pos : 0 < yn := Int.natAbs_pos.mpr hy.ne'
  have hln_pos : 0 < ln := Int.natAbs_pos.mpr hℓ.ne'
  have hA_pos : 0 < A := Int.natAbs_pos.mpr hzmx_pos.ne'
  have hAB_diff : A + 2 * xn = B := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    linarith [hA_eq, hB_eq, hx_eq]
  have hAB_sum : A + B = 2 * zn := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    linarith [hA_eq, hB_eq, hz_eq]
  have hAB_mul : A * B = ln * yn ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [hA_eq, hB_eq, hℓ_eq, hy_eq]
    exact hfac
  let g : ℕ := Nat.gcd A B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
  obtain ⟨u, hAu⟩ : g ∣ A := Nat.gcd_dvd_left A B
  obtain ⟨v, hBv⟩ : g ∣ B := Nat.gcd_dvd_right A B
  have huv_cop : Nat.Coprime u v := by
    apply Nat.mul_left_cancel hg_pos
    rw [mul_one, ← Nat.gcd_mul_left, ← hAu, ← hBv]
  have hg_dvd_2x : g ∣ 2 * xn :=
    (Nat.dvd_add_right ⟨u, hAu⟩).mp (hAB_diff.symm ▸ ⟨v, hBv⟩)
  let d : ℕ := Nat.gcd g yn
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left yn hg_pos
  have hd_dvd_two : d ∣ 2 := by
    have hd_2x : d ∣ 2 * xn := dvd_trans (Nat.gcd_dvd_left g yn) hg_dvd_2x
    have hd_2y : d ∣ 2 * yn := dvd_mul_of_dvd_right (Nat.gcd_dvd_right g yn) 2
    have hd_gcd : d ∣ Nat.gcd (2 * xn) (2 * yn) := Nat.dvd_gcd hd_2x hd_2y
    rw [Nat.gcd_mul_left] at hd_gcd
    have hcop_nat : Nat.gcd xn yn = 1 := hcop
    rwa [hcop_nat, mul_one] at hd_gcd
  have hd_one_two : (d : ℤ) = 1 ∨ (d : ℤ) = 2 := by
    have hd_le : d ≤ 2 := Nat.le_of_dvd (by decide) hd_dvd_two
    omega
  obtain ⟨h, hgh⟩ : d ∣ g := Nat.gcd_dvd_left g yn
  obtain ⟨yn', hyn'⟩ : d ∣ yn := Nat.gcd_dvd_right g yn
  have hh_pos : 0 < h := Nat.pos_of_ne_zero fun hh0 ↦ by
    rw [hh0, mul_zero] at hgh
    exact hg_pos.ne' hgh
  have hyn'_pos : 0 < yn' := Nat.pos_of_ne_zero fun hyn0 ↦ by
    rw [hyn0, mul_zero] at hyn'
    exact hyn_pos.ne' hyn'
  have hh_cop_yn' : Nat.Coprime h yn' := by
    apply Nat.mul_left_cancel hd_pos
    rw [mul_one, ← Nat.gcd_mul_left, ← hgh, ← hyn']
  have hh2_uv_eq : h ^ 2 * (u * v) = ln * yn' ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hd_pos 2)
    calc
      d ^ 2 * (h ^ 2 * (u * v)) = d * h * u * (d * h * v) := by ring
      _ = A * B := by rw [← hgh, ← hAu, ← hBv]
      _ = ln * yn ^ 2 := hAB_mul
      _ = ln * (d * yn') ^ 2 := by rw [← hyn']
      _ = d ^ 2 * (ln * yn' ^ 2) := by ring
  have hh2_dvd_ln : h ^ 2 ∣ ln := by
    have hcop_sq : Nat.Coprime (h ^ 2) (yn' ^ 2) := (hh_cop_yn'.pow_left 2).pow_right 2
    refine hcop_sq.dvd_of_dvd_mul_left ⟨u * v, ?_⟩
    rw [mul_comm, ← hh2_uv_eq]
  obtain ⟨ln', hln'⟩ := hh2_dvd_ln
  have hln'_pos : 0 < ln' := Nat.pos_of_ne_zero fun hln0 ↦ by
    rw [hln0, mul_zero] at hln'
    exact hln_pos.ne' hln'
  have huv_eq : u * v = ln' * yn' ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hh_pos 2)
    rw [hh2_uv_eq, hln', mul_assoc]
  obtain ⟨kn, lamn, r₁, r₂, hkn_pos, hlamn_pos, hr₁_pos, hr₂_pos, hklam_cop, hr_mul, hyn'_eq,
      hv_eq, hu_eq⟩ :=
    exists_mul_sq_of_coprime_mul_eq_mul_sq hln'_pos hyn'_pos huv_cop huv_eq
  let ρ₁n : ℕ := h * r₁
  let ρ₂n : ℕ := h * r₂
  have hρ₁_pos : 0 < ρ₁n := mul_pos hh_pos hr₁_pos
  have hρ₂_pos : 0 < ρ₂n := mul_pos hh_pos hr₂_pos
  have hA_param : A = d * (ρ₂n * lamn ^ 2) := by
    calc
      A = d * h * (r₂ * lamn ^ 2) := by rw [hAu, hgh, hu_eq]
      _ = d * (h * r₂ * lamn ^ 2) := by ring
  have hB_param : B = d * (ρ₁n * kn ^ 2) := by
    calc
      B = d * h * (r₁ * kn ^ 2) := by rw [hBv, hgh, hv_eq]
      _ = d * (h * r₁ * kn ^ 2) := by ring
  have h2x_eq : 2 * x = (d : ℤ) * ((ρ₁n : ℤ) * (kn : ℤ) ^ 2 - (ρ₂n : ℤ) * (lamn : ℤ) ^ 2) := by
    have hdiff_int : (A : ℤ) + 2 * (xn : ℤ) = (B : ℤ) := by exact_mod_cast hAB_diff
    have hA_int : (A : ℤ) = (d : ℤ) * ((ρ₂n : ℤ) * (lamn : ℤ) ^ 2) := by exact_mod_cast hA_param
    have hB_int : (B : ℤ) = (d : ℤ) * ((ρ₁n : ℤ) * (kn : ℤ) ^ 2) := by exact_mod_cast hB_param
    rw [hx_eq, hA_int, hB_int] at hdiff_int
    linarith
  have hy_param : y = (d : ℤ) * (kn : ℤ) * (lamn : ℤ) := by
    have hy_nat : yn = d * kn * lamn := by
      rw [hyn', hyn'_eq, mul_assoc]
    rw [← hy_eq]
    exact_mod_cast hy_nat
  have h2z_eq : 2 * z = (d : ℤ) * ((ρ₁n : ℤ) * (kn : ℤ) ^ 2 + (ρ₂n : ℤ) * (lamn : ℤ) ^ 2) := by
    have hsum_int : (A : ℤ) + (B : ℤ) = 2 * (zn : ℤ) := by exact_mod_cast hAB_sum
    have hA_int : (A : ℤ) = (d : ℤ) * ((ρ₂n : ℤ) * (lamn : ℤ) ^ 2) := by exact_mod_cast hA_param
    have hB_int : (B : ℤ) = (d : ℤ) * ((ρ₁n : ℤ) * (kn : ℤ) ^ 2) := by exact_mod_cast hB_param
    rw [hz_eq, hA_int, hB_int] at hsum_int
    linarith
  have hρ_prod : (ρ₁n : ℤ) * (ρ₂n : ℤ) = ℓ := by
    have hρ_nat : ρ₁n * ρ₂n = ln := by
      calc
        h * r₁ * (h * r₂) = h ^ 2 * (r₁ * r₂) := by ring
        _ = h ^ 2 * ln' := by rw [hr_mul]
        _ = ln := hln'.symm
    rw [← hℓ_eq]
    exact_mod_cast hρ_nat
  have hd_int_pos : 0 < (d : ℤ) := Nat.cast_pos.mpr hd_pos
  have hsub_pos : 0 < (ρ₁n : ℤ) * (kn : ℤ) ^ 2 - (ρ₂n : ℤ) * (lamn : ℤ) ^ 2 := by
    have h2x_pos : 0 < (d : ℤ) * ((ρ₁n : ℤ) * (kn : ℤ) ^ 2 - (ρ₂n : ℤ) * (lamn : ℤ) ^ 2) := by
      rw [← h2x_eq]
      linarith
    exact pos_of_mul_pos_right h2x_pos hd_int_pos.le
  refine ⟨d, kn, lamn, ρ₁n, ρ₂n, hd_int_pos, Nat.cast_pos.mpr hkn_pos,
    Nat.cast_pos.mpr hlamn_pos, Nat.cast_pos.mpr hρ₁_pos, Nat.cast_pos.mpr hρ₂_pos, ?_,
    hρ_prod, hd_one_two, hsub_pos, h2x_eq, hy_param, h2z_eq⟩
  exact hklam_cop

/-- Every positive integer solution $(x, y, z) \in (\mathbb{Z}^+)^3$ to $x^2 + \ell y^2 = z^2$
($\ell > 0$) with $\gcd(x, y) = 1$ admits positive integer parameters $d, k, \lambda, \rho_1,
\rho_2$ with $\gcd(k, \lambda) = 1$, $\rho_1 \rho_2 = \ell$, $d \in \{1, 2\}$,
$\rho_1 k^2 - \rho_2 \lambda^2 > 0$, $x = d (\rho_1 k^2 - \rho_2 \lambda^2) / 2$ in $\mathbb{Q}$,
$y = d k \lambda$, and $z = d (\rho_1 k^2 + \rho_2 \lambda^2) / 2$ in $\mathbb{Q}$. -/
theorem exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq {ℓ x y z : ℤ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : x ^ 2 + ℓ * y ^ 2 = z ^ 2) (hcop : Int.gcd x y = 1) :
    ∃ d k lam ρ₁ ρ₂ : ℤ,
      0 < d ∧ 0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
      Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = ℓ ∧ (d = 1 ∨ d = 2) ∧
      0 < ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 ∧
      (x : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 - (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 ∧
      y = d * k * lam ∧
      (z : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 + (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 := by
  obtain ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hd12, hsub, hx2, hy2, hz2⟩ :=
    exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq hℓ hx hy hz heq hcop
  refine ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hd12, hsub, ?_, hy2, ?_⟩
  · exact_mod_cast rat_eq_div_two_iff.mpr hx2
  · exact_mod_cast rat_eq_div_two_iff.mpr hz2

/-- Positive integers $(x, y, z) \in (\mathbb{Z}^+)^3$ satisfy $x^2 + \ell y^2 = z^2$ ($\ell > 0$)
if and only if there exist positive integers $d, k, \lambda, \rho_1, \rho_2$ with
$\gcd(k, \lambda) = 1$, $\rho_1 \rho_2 = \ell$, $\rho_1 k^2 - \rho_2 \lambda^2 > 0$,
$2 x = d (\rho_1 k^2 - \rho_2 \lambda^2)$, $y = d k \lambda$, and
$2 z = d (\rho_1 k^2 + \rho_2 \lambda^2)$. -/
theorem sq_add_mul_sq_eq_sq_pos_iff_two_mul {ℓ x y z : ℤ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + ℓ * y ^ 2 = z ^ 2 ↔
      ∃ d k lam ρ₁ ρ₂ : ℤ,
        0 < d ∧ 0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
        Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = ℓ ∧ 0 < ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 ∧
        2 * x = d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) ∧
        y = d * k * lam ∧
        2 * z = d * (ρ₁ * k ^ 2 + ρ₂ * lam ^ 2) := by
  constructor
  · intro heq
    let g₀n : ℕ := Int.gcd x y
    let g₀ : ℤ := g₀n
    have hg₀n_pos : 0 < g₀n := Int.gcd_pos_of_ne_zero_left y hx.ne'
    have hg₀_pos : 0 < g₀ := Nat.cast_pos.mpr hg₀n_pos
    obtain ⟨x₁, hx₁_eq⟩ := Int.gcd_dvd_left (a := x) (b := y)
    obtain ⟨y₁, hy₁_eq⟩ := Int.gcd_dvd_right (a := x) (b := y)
    have hx₁_pos : 0 < x₁ := pos_of_mul_pos_right (hx₁_eq ▸ hx) hg₀_pos.le
    have hy₁_pos : 0 < y₁ := pos_of_mul_pos_right (hy₁_eq ▸ hy) hg₀_pos.le
    have hcop₁ : Int.gcd x₁ y₁ = 1 := by
      apply Nat.mul_left_cancel hg₀n_pos
      have hmul : Int.gcd (g₀ * x₁) (g₀ * y₁) = g₀.natAbs * Int.gcd x₁ y₁ :=
        Int.gcd_mul_left g₀ x₁ y₁
      rw [← hx₁_eq, ← hy₁_eq] at hmul
      simpa [g₀, g₀n] using hmul.symm
    have hg₀_sq_dvd : g₀ ^ 2 ∣ z ^ 2 := by
      refine ⟨x₁ ^ 2 + ℓ * y₁ ^ 2, ?_⟩
      calc
        z ^ 2 = x ^ 2 + ℓ * y ^ 2 := heq.symm
        _ = (g₀ * x₁) ^ 2 + ℓ * (g₀ * y₁) ^ 2 := by rw [← hx₁_eq, ← hy₁_eq]
        _ = g₀ ^ 2 * (x₁ ^ 2 + ℓ * y₁ ^ 2) := by ring
    have hg₀_dvd_z : g₀ ∣ z := by
      have hnat_sq : g₀n ^ 2 ∣ z.natAbs ^ 2 := by
        obtain ⟨q, hq⟩ := hg₀_sq_dvd
        have hq_nat : z.natAbs ^ 2 = g₀n ^ 2 * q.natAbs := by
          have habs := congrArg Int.natAbs hq
          simpa [Int.natAbs_mul, Int.natAbs_pow, g₀] using habs
        exact ⟨q.natAbs, hq_nat⟩
      let m : ℕ := Nat.gcd g₀n z.natAbs
      have hm_pos : 0 < m := Nat.gcd_pos_of_pos_left z.natAbs hg₀n_pos
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left g₀n z.natAbs
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right g₀n z.natAbs
      have hab'_cop : Nat.Coprime (a' ^ 2) (b' ^ 2) := by
        have hcop_ab : Nat.Coprime a' b' := by
          apply Nat.mul_left_cancel hm_pos
          rw [mul_one, ← Nat.gcd_mul_left, ← ha', ← hb']
        exact (hcop_ab.pow_left 2).pow_right 2
      have ha'2_dvd_b'2 : a' ^ 2 ∣ b' ^ 2 := by
        apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hm_pos 2)
        have hm2_eq : m ^ 2 * a' ^ 2 = g₀n ^ 2 ∧ m ^ 2 * b' ^ 2 = z.natAbs ^ 2 := by
          constructor <;> [rw [ha']; rw [hb']] <;> ring
        rwa [hm2_eq.1, hm2_eq.2]
      have ha'2_one : a' ^ 2 = 1 :=
        Nat.eq_one_of_dvd_one (hab'_cop.dvd_of_dvd_mul_left (by simpa using ha'2_dvd_b'2))
      have ha'_one : a' = 1 :=
        Nat.eq_one_of_dvd_one ⟨a', by simpa [sq] using ha'2_one.symm⟩
      have hg₀n_dvd : g₀n ∣ z.natAbs := by
        rw [ha'_one, mul_one] at ha'
        rw [ha']
        exact Nat.gcd_dvd_right g₀n z.natAbs
      exact Int.natAbs_dvd_natAbs.mp (by simpa [g₀] using hg₀n_dvd)
    obtain ⟨z₁, hz₁_eq⟩ := hg₀_dvd_z
    have hz₁_pos : 0 < z₁ := pos_of_mul_pos_right (hz₁_eq ▸ hz) hg₀_pos.le
    have heq₁ : x₁ ^ 2 + ℓ * y₁ ^ 2 = z₁ ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hg₀_pos.ne')
      calc
        g₀ ^ 2 * (x₁ ^ 2 + ℓ * y₁ ^ 2) = (g₀ * x₁) ^ 2 + ℓ * (g₀ * y₁) ^ 2 := by ring
        _ = x ^ 2 + ℓ * y ^ 2 := by rw [← hx₁_eq, ← hy₁_eq]
        _ = z ^ 2 := heq
        _ = (g₀ * z₁) ^ 2 := by rw [← hz₁_eq]
        _ = g₀ ^ 2 * z₁ ^ 2 := by ring
    obtain ⟨d₁, k, lam, ρ₁, ρ₂, hd₁, hk, hlam, hρ₁, hρ₂, hklam, hρ, _, hsub, hx₁_p, hy₁_p,
        hz₁_p⟩ :=
      exists_coprime_aux_two_mul_of_sq_add_mul_sq_eq_sq hℓ hx₁_pos hy₁_pos hz₁_pos heq₁ hcop₁
    refine ⟨g₀ * d₁, k, lam, ρ₁, ρ₂, mul_pos hg₀_pos hd₁, hk, hlam, hρ₁, hρ₂, hklam, hρ, hsub,
      ?_, ?_, ?_⟩
    · linear_combination 2 * hx₁_eq + g₀ * hx₁_p
    · linear_combination hy₁_eq + g₀ * hy₁_p
    · linear_combination 2 * hz₁_eq + g₀ * hz₁_p
  · rintro ⟨d, k, lam, ρ₁, ρ₂, -, -, -, -, -, -, hρ, -, hx2, hy2, hz2⟩
    have h4 : 4 * (x ^ 2 + ℓ * y ^ 2) = 4 * z ^ 2 := by
      calc
        4 * (x ^ 2 + ℓ * y ^ 2) = (2 * x) ^ 2 + 4 * ℓ * y ^ 2 := by ring
        _ = (d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2)) ^ 2 + 4 * (ρ₁ * ρ₂) * (d * k * lam) ^ 2 := by
          rw [hx2, hy2, ← hρ]
        _ = (d * (ρ₁ * k ^ 2 + ρ₂ * lam ^ 2)) ^ 2 := by ring
        _ = (2 * z) ^ 2 := by rw [← hz2]
        _ = 4 * z ^ 2 := by ring
    linarith

/-- Positive integers $(x, y, z) \in (\mathbb{Z}^+)^3$ satisfy $x^2 + \ell y^2 = z^2$ ($\ell > 0$)
if and only if there exist positive integers $d, k, \lambda, \rho_1, \rho_2$ with
$\gcd(k, \lambda) = 1$, $\rho_1 \rho_2 = \ell$, $\rho_1 k^2 - \rho_2 \lambda^2 > 0$,
$x = d (\rho_1 k^2 - \rho_2 \lambda^2) / 2$ in $\mathbb{Q}$, $y = d k \lambda$, and
$z = d (\rho_1 k^2 + \rho_2 \lambda^2) / 2$ in $\mathbb{Q}$. -/
theorem sq_add_mul_sq_eq_sq_pos_iff {ℓ x y z : ℤ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + ℓ * y ^ 2 = z ^ 2 ↔
      ∃ d k lam ρ₁ ρ₂ : ℤ,
        0 < d ∧ 0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
        Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = ℓ ∧ 0 < ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 ∧
        (x : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 - (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 ∧
        y = d * k * lam ∧
        (z : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 + (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 := by
  rw [sq_add_mul_sq_eq_sq_pos_iff_two_mul hℓ hx hy hz]
  constructor
  · rintro ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hsub, hx2, hy2, hz2⟩
    refine ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hsub, ?_, hy2, ?_⟩
    · exact_mod_cast rat_eq_div_two_iff.mpr hx2
    · exact_mod_cast rat_eq_div_two_iff.mpr hz2
  · rintro ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hsub, hxq, hy2, hzq⟩
    refine ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hsub, ?_, hy2, ?_⟩
    · exact rat_eq_div_two_iff.mp (by exact_mod_cast hxq)
    · exact rat_eq_div_two_iff.mp (by exact_mod_cast hzq)

/-- There exist positive integers $\ell, x, y, z, d, k, \lambda, \rho_1, \rho_2$ (specifically
$\ell = 3$, $d = 2$, $k = 3$, $\lambda = 1$, $\rho_1 = 3$, $\rho_2 = 1$, $x = 26$, $y = 6$,
$z = 28$) satisfying $\gcd(k, \lambda) = 1$, $\rho_1 \rho_2 = \ell$, $d \in \{1, 2\}$,
$\rho_1 k^2 - \rho_2 \lambda^2 > 0$, $x = d (\rho_1 k^2 - \rho_2 \lambda^2) / 2$,
$y = d k \lambda$, $z = d (\rho_1 k^2 + \rho_2 \lambda^2) / 2$, and $x^2 + \ell y^2 = z^2$, yet
$\gcd(x, y) = 2 \neq 1$. -/
theorem exists_pos_sq_add_mul_sq_eq_sq_e2_params_gcd_ne_one :
    ∃ ℓ x y z d k lam ρ₁ ρ₂ : ℤ,
      0 < ℓ ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      0 < d ∧ 0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
      Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = ℓ ∧ (d = 1 ∨ d = 2) ∧
      0 < ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 ∧
      (x : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 - (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 ∧
      y = d * k * lam ∧
      (z : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 + (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 ∧
      x ^ 2 + ℓ * y ^ 2 = z ^ 2 ∧
      Int.gcd x y = 2 ∧ Int.gcd x y ≠ 1 := by
  refine ⟨3, 26, 6, 28, 2, 3, 1, 3, 1, ?_⟩
  norm_num
  decide

/-- Positive integers $(x, y, z) \in (\mathbb{Z}^+)^3$ satisfy $x^2 + \ell y^2 = z^2$ ($\ell > 0$)
and $\gcd(x, y) = 1$ if and only if there exist positive integers $d, k, \lambda, \rho_1, \rho_2$
with $\gcd(k, \lambda) = 1$, $\rho_1 \rho_2 = \ell$, $d \in \{1, 2\}$,
$\rho_1 k^2 - \rho_2 \lambda^2 > 0$,
$d \cdot \gcd(\rho_1 k^2 - \rho_2 \lambda^2, 2 k \lambda) = 2$,
$x = d (\rho_1 k^2 - \rho_2 \lambda^2) / 2$ in $\mathbb{Q}$, $y = d k \lambda$, and
$z = d (\rho_1 k^2 + \rho_2 \lambda^2) / 2$ in $\mathbb{Q}$. -/
theorem sq_add_mul_sq_eq_sq_and_gcd_eq_one_iff {ℓ x y z : ℤ}
    (hℓ : 0 < ℓ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 2 + ℓ * y ^ 2 = z ^ 2 ∧ Int.gcd x y = 1 ↔
      ∃ d k lam ρ₁ ρ₂ : ℤ,
        0 < d ∧ 0 < k ∧ 0 < lam ∧ 0 < ρ₁ ∧ 0 < ρ₂ ∧
        Int.gcd k lam = 1 ∧ ρ₁ * ρ₂ = ℓ ∧ (d = 1 ∨ d = 2) ∧
        0 < ρ₁ * k ^ 2 - ρ₂ * lam ^ 2 ∧
        d.natAbs * Int.gcd (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) (2 * k * lam) = 2 ∧
        (x : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 - (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 ∧
        y = d * k * lam ∧
        (z : ℚ) = (d : ℚ) * ((ρ₁ : ℚ) * (k : ℚ) ^ 2 + (ρ₂ : ℚ) * (lam : ℚ) ^ 2) / 2 := by
  constructor
  · rintro ⟨heq, hcop⟩
    obtain ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hd12, hsub, hxq, hy2, hzq⟩ :=
      exists_coprime_aux_params_of_sq_add_mul_sq_eq_sq hℓ hx hy hz heq hcop
    have hx2 : 2 * x = d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) :=
      rat_eq_div_two_iff.mp (by exact_mod_cast hxq)
    have hy_two : 2 * y = d * (2 * k * lam) := by linear_combination 2 * hy2
    have hgcd_two : d.natAbs * Int.gcd (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) (2 * k * lam) = 2 := by
      calc
        d.natAbs * Int.gcd (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) (2 * k * lam) =
            Int.gcd (d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2)) (d * (2 * k * lam)) :=
          (Int.gcd_mul_left d _ _).symm
        _ = Int.gcd (2 * x) (2 * y) := by rw [← hx2, ← hy_two]
        _ = (2 : ℤ).natAbs * Int.gcd x y := Int.gcd_mul_left 2 x y
        _ = 2 := by rw [hcop]; rfl
    exact ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hd12, hsub, hgcd_two, hxq, hy2,
      hzq⟩
  · rintro ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, -, hsub, hgcd_two, hxq, hy2,
        hzq⟩
    have heq : x ^ 2 + ℓ * y ^ 2 = z ^ 2 :=
      (sq_add_mul_sq_eq_sq_pos_iff hℓ hx hy hz).mpr
        ⟨d, k, lam, ρ₁, ρ₂, hd, hk, hlam, hρ₁, hρ₂, hklam, hρ, hsub, hxq, hy2, hzq⟩
    have hx2 : 2 * x = d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) :=
      rat_eq_div_two_iff.mp (by exact_mod_cast hxq)
    have hy_two : 2 * y = d * (2 * k * lam) := by linear_combination 2 * hy2
    have h2gcd : 2 * Int.gcd x y = 2 := by
      calc
        2 * Int.gcd x y = (2 : ℤ).natAbs * Int.gcd x y := rfl
        _ = Int.gcd (2 * x) (2 * y) := (Int.gcd_mul_left 2 x y).symm
        _ = Int.gcd (d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2)) (d * (2 * k * lam)) := by rw [hx2, hy_two]
        _ = d.natAbs * Int.gcd (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) (2 * k * lam) :=
          Int.gcd_mul_left d _ _
        _ = 2 := hgcd_two
    exact ⟨heq, by omega⟩

/-- If $\ell = \rho_1 \rho_2$ is odd, $\gcd(k, \lambda) = 1$, $d \in \{1, 2\}$, $2 w = d k \lambda$,
and $2 s = d (\rho_1 k^2 \pm \rho_2 \lambda^2)$, then $d = 2$. -/
theorem eq_two_of_odd_mul_aux_two_mul {ℓ d k lam ρ₁ ρ₂ w s : ℤ}
    (hℓ : Odd ℓ) (hρ : ρ₁ * ρ₂ = ℓ) (hcop : Int.gcd k lam = 1) (hd : d = 1 ∨ d = 2)
    (hw : 2 * w = d * k * lam)
    (hs : 2 * s = d * (ρ₁ * k ^ 2 + ρ₂ * lam ^ 2) ∨ 2 * s = d * (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2)) :
    d = 2 := by
  rcases hd with rfl | rfl
  · exfalso
    have hρ_odd : Odd (ρ₁ * ρ₂) := hρ ▸ hℓ
    have hρ₁_odd : Odd ρ₁ := (Int.odd_mul.mp hρ_odd).1
    have hρ₂_odd : Odd ρ₂ := (Int.odd_mul.mp hρ_odd).2
    have hklam_even : Even (k * lam) := ⟨w, by linarith⟩
    have hnot_both_even : ¬ (Even k ∧ Even lam) := by
      rintro ⟨hk_ev, hlam_ev⟩
      have h2k : (2 : ℤ) ∣ k := even_iff_two_dvd.mp hk_ev
      have h2lam : (2 : ℤ) ∣ lam := even_iff_two_dvd.mp hlam_ev
      have h2gcd : 2 ∣ Int.gcd k lam := Int.dvd_gcd h2k h2lam
      rw [hcop] at h2gcd
      norm_num at h2gcd
    have hsum_odd : Odd (ρ₁ * k ^ 2 + ρ₂ * lam ^ 2) ∧ Odd (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) := by
      rcases Int.even_mul.mp hklam_even with hk_ev | hlam_ev
      · have hlam_odd : Odd lam := Int.not_even_iff_odd.mp fun hlam_ev ↦
          hnot_both_even ⟨hk_ev, hlam_ev⟩
        have ht1 : Even (ρ₁ * k ^ 2) := hk_ev.pow_of_ne_zero (by decide) |>.mul_left ρ₁
        have ht2 : Odd (ρ₂ * lam ^ 2) := hρ₂_odd.mul (hlam_odd.pow)
        exact ⟨ht1.add_odd ht2, ht1.sub_odd ht2⟩
      · have hk_odd : Odd k := Int.not_even_iff_odd.mp fun hk_ev ↦
          hnot_both_even ⟨hk_ev, hlam_ev⟩
        have ht1 : Odd (ρ₁ * k ^ 2) := hρ₁_odd.mul (hk_odd.pow)
        have ht2 : Even (ρ₂ * lam ^ 2) := hlam_ev.pow_of_ne_zero (by decide) |>.mul_left ρ₂
        exact ⟨ht1.add_even ht2, ht1.sub_even ht2⟩
    rcases hs with hs_add | hs_sub
    · have hev : Even (ρ₁ * k ^ 2 + ρ₂ * lam ^ 2) := ⟨s, by linarith⟩
      exact (Int.not_odd_iff_even.mpr hev) hsum_odd.1
    · have hev : Even (ρ₁ * k ^ 2 - ρ₂ * lam ^ 2) := ⟨s, by linarith⟩
      exact (Int.not_odd_iff_even.mpr hev) hsum_odd.2
  · rfl

private lemma exists_pos_pow_of_mul_eq_pow_of_gcd_eq_one {a b c : ℤ} {n : ℕ}
    (hn : n ≠ 0) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcop : Int.gcd a b = 1) (heq : a * b = c ^ n) :
    ∃ a₁ b₁ : ℤ, 0 < a₁ ∧ 0 < b₁ ∧ Int.gcd a₁ b₁ = 1 ∧
      a = a₁ ^ n ∧ b = b₁ ^ n ∧ c = a₁ * b₁ := by
  let an : ℕ := a.natAbs
  let bn : ℕ := b.natAbs
  let cn : ℕ := c.natAbs
  have ha_eq : (an : ℤ) = a := Int.natAbs_of_nonneg ha.le
  have hb_eq : (bn : ℤ) = b := Int.natAbs_of_nonneg hb.le
  have hc_eq : (cn : ℤ) = c := Int.natAbs_of_nonneg hc.le
  have hcn_pos : 0 < cn := Int.natAbs_pos.mpr hc.ne'
  have heq_nat : an * bn = cn ^ n := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [ha_eq, hb_eq, hc_eq]
    exact heq
  have hcop_nat : Nat.Coprime an bn := hcop
  have hunit_ab : IsUnit (GCDMonoid.gcd an bn) := by
    rw [gcd_eq_nat_gcd, hcop_nat]
    exact isUnit_one
  have hunit_ba : IsUnit (GCDMonoid.gcd bn an) := by
    rw [gcd_eq_nat_gcd, hcop_nat.symm]
    exact isUnit_one
  obtain ⟨an₁, han₁⟩ := exists_eq_pow_of_mul_eq_pow hunit_ab heq_nat
  obtain ⟨bn₁, hbn₁⟩ := exists_eq_pow_of_mul_eq_pow hunit_ba (mul_comm an bn ▸ heq_nat)
  have hmul_pow : (an₁ * bn₁) ^ n = cn ^ n := by
    rw [mul_pow, ← han₁, ← hbn₁, heq_nat]
  have hmul_cn : an₁ * bn₁ = cn :=
    (pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hn).mp hmul_pow
  have han₁_pos : 0 < an₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_mul] at hmul_cn
    exact hcn_pos.ne' hmul_cn.symm
  have hbn₁_pos : 0 < bn₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul_cn
    exact hcn_pos.ne' hmul_cn.symm
  have hcop₁ : Nat.Coprime an₁ bn₁ := by
    rw [han₁, hbn₁] at hcop_nat
    exact (hcop_nat.coprime_dvd_left (dvd_pow_self an₁ hn)).coprime_dvd_right
      (dvd_pow_self bn₁ hn)
  refine ⟨an₁, bn₁, Nat.cast_pos.mpr han₁_pos, Nat.cast_pos.mpr hbn₁_pos, hcop₁, ?_, ?_, ?_⟩
  · rw [← ha_eq, han₁]
    push_cast
    rfl
  · rw [← hb_eq, hbn₁]
    push_cast
    rfl
  · rw [← hc_eq, ← hmul_cn]
    push_cast
    rfl

/-- If positive integers $a, b, c$ satisfy $\gcd(a, b) = 1$ and $a b = c^2$, then there exist
positive integers $a_1, b_1$ with $\gcd(a_1, b_1) = 1$, $a = a_1^2$, $b = b_1^2$, and
$c = a_1 b_1$. -/
theorem exists_pos_sq_of_mul_eq_sq_of_gcd_eq_one {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Int.gcd a b = 1) (heq : a * b = c ^ 2) :
    ∃ a₁ b₁ : ℤ, 0 < a₁ ∧ 0 < b₁ ∧ Int.gcd a₁ b₁ = 1 ∧
      a = a₁ ^ 2 ∧ b = b₁ ^ 2 ∧ c = a₁ * b₁ :=
  exists_pos_pow_of_mul_eq_pow_of_gcd_eq_one (by decide) ha hb hc hcop heq

/-- If positive integers $a, b, c$ satisfy $\gcd(a, b) = 1$ and $a b = c^4$, then there exist
positive integers $a_1, b_1$ with $\gcd(a_1, b_1) = 1$, $a = a_1^4$, $b = b_1^4$, and
$c = a_1 b_1$. -/
theorem exists_pos_fourth_of_mul_eq_fourth_of_gcd_eq_one {a b c : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hcop : Int.gcd a b = 1) (heq : a * b = c ^ 4) :
    ∃ a₁ b₁ : ℤ, 0 < a₁ ∧ 0 < b₁ ∧ Int.gcd a₁ b₁ = 1 ∧
      a = a₁ ^ 4 ∧ b = b₁ ^ 4 ∧ c = a₁ * b₁ :=
  exists_pos_pow_of_mul_eq_pow_of_gcd_eq_one (by decide) ha hb hc hcop heq

end Papers.arxiv_0905_3346

end
