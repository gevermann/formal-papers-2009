module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_0908_3416.ConstCoeff
public import Papers.arxiv_0908_3416.Setup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Ray-Centered PDE-to-ODE Derivation and Residual Bounds

Formalization of the ray-centered PDE-to-ODE derivation and converse Taylor-ansatz residual
characterization in Section 5 of Motamed and Runborg (2010), `arXiv:0908.3416v2`.

Starting from the ray-centered eikonal equation $\phi_t^2 + \phi_n^2 = 1$ and transport equation
$2 \nabla A \cdot \nabla \phi + A \Delta \phi = 0$ with $\phi(t, 0) = t$, we derive all
central-ray mixed-partial identities and the six ODEs for
$(\phi^{(2)}, \phi^{(3)}, \phi^{(4)}, A^{(0)}, A^{(1)}, A^{(2)})$. Conversely, substituting the
truncated Taylor ansätze into the ray-centered PDEs shows that vanishing of the $n$-jets up to
orders $4$ and $2$ is equivalent to the six ODEs, and instantiating on `phi2Sol`–`a2Sol` yields
explicit $O(n^5)$ eikonal and $O(n^3)$ transport residual factorizations.

## Main declarations

* `Papers.«arxiv-0908.3416».rayCenteredEikonalRes`, `rayCenteredEikonalRes_def`,
  `Papers.«arxiv-0908.3416».rayCenteredTransportRes`, `rayCenteredTransportRes_def`,
  `Papers.«arxiv-0908.3416».rayCenteredTaylorCoeff`, `rayCenteredTaylorCoeff_def`.
* `Papers.«arxiv-0908.3416».rayCentered_phi_coeff_zero`, `rayCentered_partialFst_zero`,
  `rayCentered_iteratedDeriv_fst_zero`, `rayCentered_phi_coeff_one`,
  `rayCentered_iteratedDeriv_phi_coeff_one`, `rayCentered_phi2_ode`,
  `rayCentered_phi2_second_deriv`, `rayCentered_phi3_ode`, `rayCentered_phi3_deriv_eq_zero`,
  `rayCentered_phi4_ode`, `rayCentered_a0_ode`, `rayCentered_a0_second_deriv`,
  `rayCentered_a1_ode`, `rayCentered_a1_deriv_eq_zero`, `rayCentered_a2_ode`,
  `Papers.«arxiv-0908.3416».rayCentered_pde_implies_taylor_odes`.
* `Papers.«arxiv-0908.3416».rayCenteredPhiApprox`, `rayCenteredPhiApprox_def`,
  `Papers.«arxiv-0908.3416».rayCenteredAApprox`, `rayCenteredAApprox_def`,
  `Papers.«arxiv-0908.3416».rayCenteredApprox_jets_zero_iff_odes`,
  `Papers.«arxiv-0908.3416».rayCenteredSol_jets_zero`,
  `Papers.«arxiv-0908.3416».rayCenteredSol_pde_residuals`.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §5, lines 1362–1403):
  Eqs. (49)–(52) and the six ray-centered Taylor ODEs.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

open Filter Set Real Complex
open scoped Real Topology

/-! ### 1. Ray-Centered PDE Operators and Taylor Coefficients -/

/-- Ray-centered eikonal residual $\phi_t^2 + \phi_n^2 - 1$ (`\label{OR:eq:eikonal_rayc}`). -/
def rayCenteredEikonalRes (ϕ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  partialFst ϕ p ^ 2 + partialSnd ϕ p ^ 2 - 1

/-- Definitional unfolding of `rayCenteredEikonalRes`. -/
theorem rayCenteredEikonalRes_def (ϕ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rayCenteredEikonalRes ϕ p = partialFst ϕ p ^ 2 + partialSnd ϕ p ^ 2 - 1 := rfl

/-- Ray-centered transport residual $2 (\nabla A \cdot \nabla \phi) + A \Delta \phi$
(`\label{OR:eq:transport_rayc}`). -/
def rayCenteredTransportRes (A ϕ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  2 * (partialFst A p * partialFst ϕ p + partialSnd A p * partialSnd ϕ p) + A p * laplacian2D ϕ p

/-- Definitional unfolding of `rayCenteredTransportRes`. -/
theorem rayCenteredTransportRes_def (A ϕ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    rayCenteredTransportRes A ϕ p =
      2 * (partialFst A p * partialFst ϕ p + partialSnd A p * partialSnd ϕ p) +
        A p * laplacian2D ϕ p := rfl

/-- Transverse Taylor coefficient $f^{(j)}(t) := \partial_n^j f(t, 0)$ along the central ray. -/
def rayCenteredTaylorCoeff (f : ℝ × ℝ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  iteratedDeriv j (fun n ↦ f (t, n)) 0

/-- Definitional unfolding of `rayCenteredTaylorCoeff`. -/
theorem rayCenteredTaylorCoeff_def (f : ℝ × ℝ → ℂ) (j : ℕ) (t : ℝ) :
    rayCenteredTaylorCoeff f j t = iteratedDeriv j (fun n ↦ f (t, n)) 0 := rfl

/-! ### 2. Private Planar-Calculus and Polynomial-Jet Helpers -/

private lemma iteratedDeriv_snd_eq_iterate (f : ℝ × ℝ → ℂ) (j : ℕ) (t n : ℝ) :
    iteratedDeriv j (fun m ↦ f (t, m)) n = (partialSnd^[j] f) (t, n) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ', Function.iterate_succ_apply]; exact ih (partialSnd f)

private lemma contDiff_partialFst {f : ℝ × ℝ → ℂ} {m : ℕ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (partialFst f) := by
  rw [← contDiffOn_univ] at hf ⊢
  have hf' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f univ := by push_cast at hf; exact hf
  exact contDiffOn_partialFst hf' isOpen_univ

private lemma contDiff_partialSnd {f : ℝ × ℝ → ℂ} {m : ℕ}
    (hf : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (partialSnd f) := by
  rw [← contDiffOn_univ] at hf ⊢
  have hf' : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) f univ := by push_cast at hf; exact hf
  exact contDiffOn_partialSnd hf' isOpen_univ

private lemma contDiff_partialSnd_iterate {f : ℝ × ℝ → ℂ} {j m : ℕ}
    (hf : ContDiff ℝ ((j + m : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (partialSnd^[j] f) := by
  induction j generalizing f with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (contDiff_partialSnd (by convert hf using 2; omega))

private lemma partialFst_partialSnd_iterate {f : ℝ × ℝ → ℂ} {j : ℕ}
    (hf : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f) :
    partialFst (partialSnd^[j] f) = partialSnd^[j] (partialFst f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih (contDiff_partialSnd (by convert hf using 2))]
    exact congr_arg (partialSnd^[j]) (funext fun p ↦
      partialFst_partialSnd_eq_partialSnd_partialFst isOpen_univ
        (hf.of_le (by exact_mod_cast (by omega : 2 ≤ j + 1 + 1))).contDiffOn (mem_univ p))

private lemma contDiff_rayCenteredTaylorCoeff {f : ℝ × ℝ → ℂ} {j m : ℕ}
    (hf : ContDiff ℝ ((j + m : ℕ) : WithTop ℕ∞) f) :
    ContDiff ℝ (m : WithTop ℕ∞) (rayCenteredTaylorCoeff f j) := by
  rw [show rayCenteredTaylorCoeff f j = fun t ↦ (partialSnd^[j] f) (t, 0) from
    funext fun t ↦ iteratedDeriv_snd_eq_iterate f j t 0]
  exact (contDiff_partialSnd_iterate hf).comp (contDiff_id.prodMk contDiff_const)

private lemma iteratedDeriv_partialSnd_zero (f : ℝ × ℝ → ℂ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun n ↦ partialSnd f (t, n)) 0 = rayCenteredTaylorCoeff f (j + 1) t := by
  rw [rayCenteredTaylorCoeff_def, iteratedDeriv_succ']; rfl

private lemma iteratedDeriv_partialSnd_sq_zero (f : ℝ × ℝ → ℂ) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun n ↦ partialSnd (partialSnd f) (t, n)) 0 =
      rayCenteredTaylorCoeff f (j + 2) t := by
  rw [iteratedDeriv_snd_eq_iterate, rayCenteredTaylorCoeff_def, iteratedDeriv_snd_eq_iterate,
    Function.iterate_succ_apply, Function.iterate_succ_apply]

private lemma iteratedDeriv_partialFst_zero {f : ℝ × ℝ → ℂ} {j : ℕ}
    (hf : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f) (t : ℝ) :
    iteratedDeriv j (fun n ↦ partialFst f (t, n)) 0 = deriv (rayCenteredTaylorCoeff f j) t := by
  rw [iteratedDeriv_snd_eq_iterate, ← partialFst_partialSnd_iterate hf, partialFst_def]
  congr 1; ext s; exact (iteratedDeriv_snd_eq_iterate f j s 0).symm

private lemma iteratedDeriv_partialFst_sq_zero {f : ℝ × ℝ → ℂ} {j : ℕ}
    (hf : ContDiff ℝ ((j + 2 : ℕ) : WithTop ℕ∞) f) (t : ℝ) :
    iteratedDeriv j (fun n ↦ partialFst (partialFst f) (t, n)) 0 =
      deriv (deriv (rayCenteredTaylorCoeff f j)) t := by
  rw [iteratedDeriv_partialFst_zero (contDiff_partialFst (by convert hf using 2)) t]
  congr 1; ext s
  exact iteratedDeriv_partialFst_zero (hf.of_le (by exact_mod_cast (by omega : j + 1 ≤ j + 2))) s

private lemma contDiff_slice {f : ℝ × ℝ → ℂ} (j : ℕ) {m : ℕ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) (hj : j ≤ m) (t : ℝ) :
    ContDiff ℝ (j : WithTop ℕ∞) (fun n ↦ f (t, n)) :=
  (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact_mod_cast hj)

private lemma iteratedDeriv_const_succ (k : ℕ) (c : ℂ) (x : ℝ) :
    iteratedDeriv (k + 1) (fun _ : ℝ ↦ c) x = 0 := by rw [iteratedDeriv_succ']; simp

private lemma iteratedDeriv_eikonal_zero {ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) (t : ℝ) :
    iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 =
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * deriv (rayCenteredTaylorCoeff ϕ i) t *
          deriv (rayCenteredTaylorCoeff ϕ (j - i)) t) +
      (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * rayCenteredTaylorCoeff ϕ (i + 1) t *
          rayCenteredTaylorCoeff ϕ (j - i + 1) t) := by
  have hfst := contDiff_slice j (contDiff_partialFst (m := 4) hϕ) hj4 t
  have hsnd := contDiff_slice j (contDiff_partialSnd (m := 4) hϕ) hj4 t
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [show (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) = fun n ↦
      (partialFst ϕ (t, n) * partialFst ϕ (t, n) + partialSnd ϕ (t, n) * partialSnd ϕ (t, n)) -
        (1 : ℂ) by ext n; simp [rayCenteredEikonalRes_def, sq],
    iteratedDeriv_fun_sub ((hfst.mul hfst).add (hsnd.mul hsnd)).contDiffAt contDiffAt_const,
    iteratedDeriv_const_succ, sub_zero,
    iteratedDeriv_fun_add (hfst.mul hfst).contDiffAt (hsnd.mul hsnd).contDiffAt,
    iteratedDeriv_fun_mul hfst.contDiffAt hfst.contDiffAt,
    iteratedDeriv_fun_mul hsnd.contDiffAt hsnd.contDiffAt]
  congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
  · have hi' : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_partialFst_zero (hϕ.of_le (by exact_mod_cast (by omega : i + 1 ≤ 5))) t,
      iteratedDeriv_partialFst_zero (hϕ.of_le (by exact_mod_cast (by omega : k + 1 - i + 1 ≤ 5))) t]
  · rw [iteratedDeriv_partialSnd_zero ϕ i t, iteratedDeriv_partialSnd_zero ϕ (k + 1 - i) t]

private lemma iteratedDeriv_transport_zero {A ϕ : ℝ × ℝ → ℂ}
    (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A) {j : ℕ} (hj2 : j ≤ 2) (t : ℝ) :
    iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 =
      2 * ((∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * deriv (rayCenteredTaylorCoeff A i) t *
            deriv (rayCenteredTaylorCoeff ϕ (j - i)) t) +
        (∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * rayCenteredTaylorCoeff A (i + 1) t *
            rayCenteredTaylorCoeff ϕ (j - i + 1) t)) +
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℂ) * rayCenteredTaylorCoeff A i t *
          (deriv (deriv (rayCenteredTaylorCoeff ϕ (j - i))) t +
            rayCenteredTaylorCoeff ϕ (j - i + 2) t) := by
  have hAfst := contDiff_slice j (contDiff_partialFst (m := 2) hA) hj2 t
  have hAsnd := contDiff_slice j (contDiff_partialSnd (m := 2) hA) hj2 t
  have hA0 := contDiff_slice j (m := 3) hA (by omega) t
  have hϕfst := contDiff_slice j (contDiff_partialFst (m := 4) hϕ) (by omega) t
  have hϕsnd := contDiff_slice j (contDiff_partialSnd (m := 4) hϕ) (by omega) t
  have hϕff := contDiff_slice j (contDiff_partialFst (m := 3) (contDiff_partialFst (m := 4) hϕ))
    (by omega) t
  have hϕss := contDiff_slice j (contDiff_partialSnd (m := 3) (contDiff_partialSnd (m := 4) hϕ))
    (by omega) t
  have hlap : ContDiff ℝ (j : WithTop ℕ∞) (fun n ↦ laplacian2D ϕ (t, n)) := hϕff.add hϕss
  rw [show (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) = fun n ↦
      2 * (partialFst A (t, n) * partialFst ϕ (t, n) +
        partialSnd A (t, n) * partialSnd ϕ (t, n)) + A (t, n) * laplacian2D ϕ (t, n) from rfl,
    iteratedDeriv_fun_add
      (contDiff_const.mul ((hAfst.mul hϕfst).add (hAsnd.mul hϕsnd))).contDiffAt
      (hA0.mul hlap).contDiffAt, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_add (hAfst.mul hϕfst).contDiffAt (hAsnd.mul hϕsnd).contDiffAt,
    iteratedDeriv_fun_mul hAfst.contDiffAt hϕfst.contDiffAt,
    iteratedDeriv_fun_mul hAsnd.contDiffAt hϕsnd.contDiffAt,
    iteratedDeriv_fun_mul hA0.contDiffAt hlap.contDiffAt]
  congr 1
  · congr 1; congr 1 <;> refine Finset.sum_congr rfl fun i hi ↦ ?_
    · have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedDeriv_partialFst_zero (hA.of_le (by exact_mod_cast (by omega : i + 1 ≤ 3))) t,
        iteratedDeriv_partialFst_zero (hϕ.of_le (by exact_mod_cast (by omega : j - i + 1 ≤ 5))) t]
    · rw [iteratedDeriv_partialSnd_zero A i t, iteratedDeriv_partialSnd_zero ϕ (j - i) t]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show (fun n ↦ laplacian2D ϕ (t, n)) =
        fun n ↦ partialFst (partialFst ϕ) (t, n) + partialSnd (partialSnd ϕ) (t, n) from rfl,
      iteratedDeriv_fun_add (hϕff.of_le (by exact_mod_cast (by omega : j - i ≤ j))).contDiffAt
        (hϕss.of_le (by exact_mod_cast (by omega : j - i ≤ j))).contDiffAt,
      iteratedDeriv_partialFst_sq_zero
        (hϕ.of_le (by exact_mod_cast (by omega : j - i + 2 ≤ 5))) t,
      iteratedDeriv_partialSnd_sq_zero ϕ (j - i) t]; rfl

private lemma iteratedDeriv_ofReal_pow_zero (k m : ℕ) :
    iteratedDeriv k (fun n : ℝ ↦ (n : ℂ) ^ m) 0 = if k = m then (m.factorial : ℂ) else 0 := by
  rw [show (fun n : ℝ ↦ (n : ℂ) ^ m) = fun n : ℝ ↦ (n ^ m : ℝ) • (1 : ℂ) from
      funext fun n ↦ by simp [Complex.real_smul],
    iteratedDeriv_smul_const (contDiff_id.pow m).contDiffAt, iteratedDeriv_fun_pow_zero]
  split_ifs <;> simp

private lemma iteratedDeriv_poly_zero {N k : ℕ} (c : ℕ → ℂ) (hk : k < N) :
    iteratedDeriv k (fun n : ℝ ↦ ∑ m ∈ Finset.range N, (n : ℂ) ^ m * c m) 0 =
      (k.factorial : ℂ) * c k := by
  have hsm : ∀ m ∈ Finset.range N, ContDiffAt ℝ k (fun n : ℝ ↦ (n : ℂ) ^ m * c m) 0 := fun m _ ↦ by
    change ContDiffAt ℝ k (fun n : ℝ ↦ Complex.ofRealCLM n ^ m * c m) 0
    exact ((Complex.ofRealCLM.contDiff.pow m).mul contDiff_const).contDiffAt
  rw [iteratedDeriv_fun_sum hsm]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_ofReal_pow_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp [hk]

private lemma deriv_neg_sq {g : ℝ → ℂ} (hg : Differentiable ℝ g)
    (hode : ∀ s, deriv g s + g s ^ 2 = 0) (t : ℝ) : deriv (deriv g) t = 2 * g t ^ 3 := by
  have heq : deriv g = fun s ↦ -(g s ^ 2) := funext fun s ↦ eq_neg_of_add_eq_zero_left (hode s)
  have hd : HasDerivAt (fun s ↦ -(g s ^ 2)) (-(2 * g t ^ (2 - 1) * deriv g t)) t := by
    simpa using ((hg t).hasDerivAt.fun_pow 2).fun_neg
  rw [heq, hd.deriv, heq]; ring

/-! ### 3. Central-Ray Identities and PDE-to-ODE Derivation -/

/-- Central-ray value $\phi^{(0)}(t) = t$ (`gb_arXiv2.tex:1371`). -/
theorem rayCentered_phi_coeff_zero {ϕ : ℝ × ℝ → ℂ} (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ)) (t : ℝ) :
    rayCenteredTaylorCoeff ϕ 0 t = (t : ℂ) := by simpa [rayCenteredTaylorCoeff_def] using hϕ0 t

/-- Central-ray first $t$-derivative $\partial_t \phi(t, 0) = 1$ (`gb_arXiv2.tex:1371`). -/
theorem rayCentered_partialFst_zero {ϕ : ℝ × ℝ → ℂ} (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ)) (t : ℝ) :
    partialFst ϕ (t, 0) = 1 := by
  rw [partialFst_def, show (fun s ↦ ϕ (s, 0)) = fun s : ℝ ↦ (s : ℂ) from funext hϕ0]
  exact (Complex.ofRealCLM.hasDerivAt (x := t)).deriv

/-- Higher central-ray $t$-derivatives $\partial_t^j \phi(t, 0) = 0$ for $j \ge 2$
(`gb_arXiv2.tex:1371`). -/
theorem rayCentered_iteratedDeriv_fst_zero {ϕ : ℝ × ℝ → ℂ} (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    {j : ℕ} (hj : 2 ≤ j) (t : ℝ) : iteratedDeriv j (fun s ↦ ϕ (s, 0)) t = 0 := by
  rw [show (fun s ↦ ϕ (s, 0)) = fun s : ℝ ↦ (s : ℂ) from funext hϕ0]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show k + 2 = (k + 1) + 1 by omega, iteratedDeriv_succ',
    show deriv (fun s : ℝ ↦ (s : ℂ)) = fun _ ↦ (1 : ℂ) from
      funext fun s ↦ (Complex.ofRealCLM.hasDerivAt (x := s)).deriv,
    iteratedDeriv_const_succ]

/-- Vanishing of $\phi^{(1)}(t) = 0$ from the eikonal equation on the central ray
(`gb_arXiv2.tex:1375`). -/
theorem rayCentered_phi_coeff_one {ϕ : ℝ × ℝ → ℂ} (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik0 : ∀ t, rayCenteredEikonalRes ϕ (t, 0) = 0) (t : ℝ) :
    rayCenteredTaylorCoeff ϕ 1 t = 0 := by
  have h0 := heik0 t; rw [rayCenteredEikonalRes_def, rayCentered_partialFst_zero hϕ0 t] at h0
  rw [rayCenteredTaylorCoeff_def, iteratedDeriv_one]
  exact sq_eq_zero_iff.mp (by linear_combination h0 : partialSnd ϕ (t, 0) ^ 2 = 0)

/-- All $t$-derivatives of $\phi^{(1)}(t)$ vanish along the central ray (`gb_arXiv2.tex:1375`). -/
theorem rayCentered_iteratedDeriv_phi_coeff_one {ϕ : ℝ × ℝ → ℂ} (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik0 : ∀ t, rayCenteredEikonalRes ϕ (t, 0) = 0) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (rayCenteredTaylorCoeff ϕ 1) t = 0 := by
  rw [show rayCenteredTaylorCoeff ϕ 1 = fun _ ↦ (0 : ℂ) from
    funext (rayCentered_phi_coeff_one hϕ0 heik0)]
  cases k with
  | zero => simp
  | succ k => exact iteratedDeriv_const_succ k 0 t

private lemma central_ray_low_derivs {ϕ : ℝ × ℝ → ℂ} (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (t : ℝ) :
    rayCenteredTaylorCoeff ϕ 1 t = 0 ∧ deriv (rayCenteredTaylorCoeff ϕ 0) t = 1 ∧
      deriv (rayCenteredTaylorCoeff ϕ 1) t = 0 ∧
      deriv (deriv (rayCenteredTaylorCoeff ϕ 0)) t = 0 ∧
      deriv (deriv (rayCenteredTaylorCoeff ϕ 1)) t = 0 := by
  have h0 : ∀ s, rayCenteredEikonalRes ϕ (s, 0) = 0 := fun s ↦ by simpa using heik 0 (by omega) s
  refine ⟨rayCentered_phi_coeff_one hϕ0 h0 t, rayCentered_partialFst_zero hϕ0 t,
    by simpa [iteratedDeriv_one] using rayCentered_iteratedDeriv_phi_coeff_one hϕ0 h0 1 t,
    by rw [show rayCenteredTaylorCoeff ϕ 0 = fun s ↦ ϕ (s, 0) from funext fun s ↦ rfl]
       simpa [iteratedDeriv_succ, iteratedDeriv_one] using
         rayCentered_iteratedDeriv_fst_zero hϕ0 (j := 2) (by omega) t,
    by simpa [iteratedDeriv_succ, iteratedDeriv_one] using
      rayCentered_iteratedDeriv_phi_coeff_one hϕ0 h0 2 t⟩

/-- Riccati ODE `\label{phi2}`: $\frac{d}{dt}\phi^{(2)} + (\phi^{(2)})^2 = 0$. -/
theorem rayCentered_phi2_ode {ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (rayCenteredTaylorCoeff ϕ 2) t + rayCenteredTaylorCoeff ϕ 2 t ^ 2 = 0 := by
  obtain ⟨h1, hd0, hd1, _, _⟩ := central_ray_low_derivs hϕ0 heik t
  have hj2 := heik 2 (by omega) t; rw [iteratedDeriv_eikonal_zero hϕ (by omega) (by omega) t] at hj2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hj2
  norm_num [hd0, hd1, h1] at hj2; linear_combination hj2 / 2

/-- Mixed-partial identity $\partial_t^2 \partial_n^2 \phi(t, 0) = 2 (\phi^{(2)}(t))^3$
(`gb_arXiv2.tex:1377`). -/
theorem rayCentered_phi2_second_deriv {ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (deriv (rayCenteredTaylorCoeff ϕ 2)) t = 2 * rayCenteredTaylorCoeff ϕ 2 t ^ 3 :=
  deriv_neg_sq ((contDiff_rayCenteredTaylorCoeff (j := 2) (m := 3) hϕ).differentiable
    (by norm_num)) (rayCentered_phi2_ode hϕ hϕ0 heik) t

/-- Third-order phase ODE `\label{phi3}`: $\frac{d}{dt}\phi^{(3)} + 3\phi^{(2)}\phi^{(3)} = 0$. -/
theorem rayCentered_phi3_ode {ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (rayCenteredTaylorCoeff ϕ 3) t +
      3 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff ϕ 3 t = 0 := by
  obtain ⟨h1, hd0, hd1, _, _⟩ := central_ray_low_derivs hϕ0 heik t
  have hj3 := heik 3 (by omega) t; rw [iteratedDeriv_eikonal_zero hϕ (by omega) (by omega) t] at hj3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hj3
  norm_num [hd0, hd1, h1] at hj3; linear_combination hj3 / 2

/-- When $\phi^{(3)}(t) = 0$, `\label{phi3}` yields $\partial_t \partial_n^3 \phi(t, 0) = 0$
(`gb_arXiv2.tex:1376`). -/
theorem rayCentered_phi3_deriv_eq_zero {ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    {t : ℝ} (h3 : rayCenteredTaylorCoeff ϕ 3 t = 0) : deriv (rayCenteredTaylorCoeff ϕ 3) t = 0 := by
  have h := rayCentered_phi3_ode hϕ hϕ0 heik t; rw [h3] at h; linear_combination h

/-- Fourth-order phase ODE `\label{phi4}`:
$\frac{d}{dt}\phi^{(4)} + 4\phi^{(2)}\phi^{(4)} + 3(\phi^{(2)})^4 + 3(\phi^{(3)})^2 = 0$. -/
theorem rayCentered_phi4_ode {ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (rayCenteredTaylorCoeff ϕ 4) t +
      4 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff ϕ 4 t +
      3 * rayCenteredTaylorCoeff ϕ 2 t ^ 4 + 3 * rayCenteredTaylorCoeff ϕ 3 t ^ 2 = 0 := by
  obtain ⟨h1, hd0, hd1, _, _⟩ := central_ray_low_derivs hϕ0 heik t
  have hd2 := eq_neg_of_add_eq_zero_left (rayCentered_phi2_ode hϕ hϕ0 heik t)
  have hj4 := heik 4 (by omega) t; rw [iteratedDeriv_eikonal_zero hϕ (by omega) (by omega) t] at hj4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hj4
  have hc42 : Nat.choose 4 2 = 6 := by decide
  norm_num [hc42, hd0, hd1, hd2, h1] at hj4; linear_combination hj4 / 2

/-- Zeroth-order transport ODE `\label{A0}`:
$\frac{d}{dt}A^{(0)} + \frac{1}{2}\phi^{(2)} A^{(0)} = 0$. -/
theorem rayCentered_a0_ode {A ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (htrans : ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (rayCenteredTaylorCoeff A 0) t +
      1 / 2 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff A 0 t = 0 := by
  obtain ⟨h1, hd0, _, hdd0, _⟩ := central_ray_low_derivs hϕ0 heik t
  have hj0 := htrans 0 (by omega) t; rw [iteratedDeriv_transport_zero hϕ hA (by omega) t] at hj0
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hj0
  norm_num [hd0, hdd0, h1] at hj0; linear_combination hj0 / 2

/-- Mixed-partial identity $\partial_t^2 A(t, 0) = \frac{3}{4} A^{(0)}(t) (\phi^{(2)}(t))^2$
(`gb_arXiv2.tex:1378`). -/
theorem rayCentered_a0_second_deriv {A ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (htrans : ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (deriv (rayCenteredTaylorCoeff A 0)) t =
      3 / 4 * rayCenteredTaylorCoeff A 0 t * rayCenteredTaylorCoeff ϕ 2 t ^ 2 := by
  have ha0_ode : deriv (rayCenteredTaylorCoeff A 0) =
      fun s ↦ -(1 / 2 : ℂ) * (rayCenteredTaylorCoeff ϕ 2 s * rayCenteredTaylorCoeff A 0 s) :=
    funext fun s ↦ by linear_combination rayCentered_a0_ode hϕ hA hϕ0 heik htrans s
  have hϕ2_ode := eq_neg_of_add_eq_zero_left (rayCentered_phi2_ode hϕ hϕ0 heik t)
  have hdϕ2 := (contDiff_rayCenteredTaylorCoeff (j := 2) (m := 3) hϕ).differentiable (by norm_num) t
  have hda0 := (contDiff_rayCenteredTaylorCoeff (j := 0) (m := 3) hA).differentiable (by norm_num) t
  rw [ha0_ode, ((hdϕ2.hasDerivAt.fun_mul hda0.hasDerivAt).const_mul (-(1 / 2 : ℂ))).deriv,
    hϕ2_ode, ha0_ode]; ring

/-- First-order transport ODE `\label{A1}`:
$\frac{d}{dt}A^{(1)} + \frac{3}{2}\phi^{(2)} A^{(1)} + \frac{1}{2}\phi^{(3)} A^{(0)} = 0$. -/
theorem rayCentered_a1_ode {A ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (htrans : ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (rayCenteredTaylorCoeff A 1) t +
      3 / 2 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff A 1 t +
      1 / 2 * rayCenteredTaylorCoeff ϕ 3 t * rayCenteredTaylorCoeff A 0 t = 0 := by
  obtain ⟨h1, hd0, hd1, hdd0, hdd1⟩ := central_ray_low_derivs hϕ0 heik t
  have hj1 := htrans 1 (by omega) t; rw [iteratedDeriv_transport_zero hϕ hA (by omega) t] at hj1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hj1
  norm_num [hd0, hd1, hdd0, hdd1, h1] at hj1; linear_combination hj1 / 2

/-- When $\phi^{(3)}(t) = 0$ and $A^{(1)}(t) = 0$, `\label{A1}` yields
$\partial_t \partial_n A(t, 0) = 0$ (`gb_arXiv2.tex:1378`). -/
theorem rayCentered_a1_deriv_eq_zero {A ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (htrans : ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 = 0)
    {t : ℝ} (hϕ3 : rayCenteredTaylorCoeff ϕ 3 t = 0) (ha1 : rayCenteredTaylorCoeff A 1 t = 0) :
    deriv (rayCenteredTaylorCoeff A 1) t = 0 := by
  have h := rayCentered_a1_ode hϕ hA hϕ0 heik htrans t; rw [hϕ3, ha1] at h; linear_combination h

/-- Second-order transport ODE `\label{A2}`:
$\frac{d}{dt}A^{(2)} + \frac{5}{2}\phi^{(2)} A^{(2)} + 2\phi^{(3)} A^{(1)} +
\frac{1}{2}\phi^{(4)} A^{(0)} + \frac{3}{2}(\phi^{(2)})^3 A^{(0)} = 0$. -/
theorem rayCentered_a2_ode {A ϕ : ℝ × ℝ → ℂ} (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A)
    (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (htrans : ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 = 0)
    (t : ℝ) : deriv (rayCenteredTaylorCoeff A 2) t +
      5 / 2 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff A 2 t +
      2 * rayCenteredTaylorCoeff ϕ 3 t * rayCenteredTaylorCoeff A 1 t +
      1 / 2 * rayCenteredTaylorCoeff ϕ 4 t * rayCenteredTaylorCoeff A 0 t +
      3 / 2 * rayCenteredTaylorCoeff ϕ 2 t ^ 3 * rayCenteredTaylorCoeff A 0 t = 0 := by
  obtain ⟨h1, hd0, hd1, hdd0, hdd1⟩ := central_ray_low_derivs hϕ0 heik t
  have hd2 := eq_neg_of_add_eq_zero_left (rayCentered_phi2_ode hϕ hϕ0 heik t)
  have hdd2 := rayCentered_phi2_second_deriv hϕ hϕ0 heik t
  have hda0 := eq_neg_of_add_eq_zero_left (rayCentered_a0_ode hϕ hA hϕ0 heik htrans t)
  have hj2 := htrans 2 (by omega) t; rw [iteratedDeriv_transport_zero hϕ hA (by omega) t] at hj2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hj2
  norm_num [hd0, hd1, hd2, hdd0, hdd1, hdd2, hda0, h1] at hj2; linear_combination hj2 / 2

/-- **Ray-centered PDE-to-ODE derivation** (`gb_arXiv2.tex:1370-1402`): vanishing of the eikonal
jets up to order `4` and transport jets up to order `2` along `n = 0`, together with
`ϕ (t, 0) = t`, implies all central-ray mixed-partial identities and the six ODEs
`\label{phi2}`–`\label{A2}`. -/
theorem rayCentered_pde_implies_taylor_odes {A ϕ : ℝ × ℝ → ℂ}
    (hϕ : ContDiff ℝ 5 ϕ) (hA : ContDiff ℝ 3 A) (hϕ0 : ∀ t, ϕ (t, 0) = (t : ℂ))
    (heik : ∀ j ≤ 4, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes ϕ (t, n)) 0 = 0)
    (htrans : ∀ j ≤ 2, ∀ t, iteratedDeriv j (fun n ↦ rayCenteredTransportRes A ϕ (t, n)) 0 = 0) :
    (∀ t, rayCenteredTaylorCoeff ϕ 0 t = (t : ℂ)) ∧ (∀ t, partialFst ϕ (t, 0) = 1) ∧
    (∀ j ≥ 2, ∀ t, iteratedDeriv j (fun s ↦ ϕ (s, 0)) t = 0) ∧
    (∀ t, rayCenteredTaylorCoeff ϕ 1 t = 0) ∧ (∀ t, deriv (rayCenteredTaylorCoeff ϕ 1) t = 0) ∧
    (∀ t, deriv (rayCenteredTaylorCoeff ϕ 2) t + rayCenteredTaylorCoeff ϕ 2 t ^ 2 = 0) ∧
    (∀ t, deriv (deriv (rayCenteredTaylorCoeff ϕ 2)) t = 2 * rayCenteredTaylorCoeff ϕ 2 t ^ 3) ∧
    (∀ t, deriv (rayCenteredTaylorCoeff ϕ 3) t +
      3 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff ϕ 3 t = 0) ∧
    (∀ t, deriv (rayCenteredTaylorCoeff ϕ 4) t +
      4 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff ϕ 4 t +
      3 * rayCenteredTaylorCoeff ϕ 2 t ^ 4 + 3 * rayCenteredTaylorCoeff ϕ 3 t ^ 2 = 0) ∧
    (∀ t, deriv (rayCenteredTaylorCoeff A 0) t +
      1 / 2 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff A 0 t = 0) ∧
    (∀ t, deriv (deriv (rayCenteredTaylorCoeff A 0)) t =
      3 / 4 * rayCenteredTaylorCoeff A 0 t * rayCenteredTaylorCoeff ϕ 2 t ^ 2) ∧
    (∀ t, deriv (rayCenteredTaylorCoeff A 1) t +
      3 / 2 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff A 1 t +
      1 / 2 * rayCenteredTaylorCoeff ϕ 3 t * rayCenteredTaylorCoeff A 0 t = 0) ∧
    (∀ t, deriv (rayCenteredTaylorCoeff A 2) t +
      5 / 2 * rayCenteredTaylorCoeff ϕ 2 t * rayCenteredTaylorCoeff A 2 t +
      2 * rayCenteredTaylorCoeff ϕ 3 t * rayCenteredTaylorCoeff A 1 t +
      1 / 2 * rayCenteredTaylorCoeff ϕ 4 t * rayCenteredTaylorCoeff A 0 t +
      3 / 2 * rayCenteredTaylorCoeff ϕ 2 t ^ 3 * rayCenteredTaylorCoeff A 0 t = 0) :=
  ⟨rayCentered_phi_coeff_zero hϕ0, rayCentered_partialFst_zero hϕ0,
    fun _ hj ↦ rayCentered_iteratedDeriv_fst_zero hϕ0 hj,
    fun t ↦ (central_ray_low_derivs hϕ0 heik t).1,
    fun t ↦ (central_ray_low_derivs hϕ0 heik t).2.2.1,
    rayCentered_phi2_ode hϕ hϕ0 heik, rayCentered_phi2_second_deriv hϕ hϕ0 heik,
    rayCentered_phi3_ode hϕ hϕ0 heik, rayCentered_phi4_ode hϕ hϕ0 heik,
    rayCentered_a0_ode hϕ hA hϕ0 heik htrans, rayCentered_a0_second_deriv hϕ hA hϕ0 heik htrans,
    rayCentered_a1_ode hϕ hA hϕ0 heik htrans, rayCentered_a2_ode hϕ hA hϕ0 heik htrans⟩

/-! ### 4. Truncated Ray-Centered Ansätze, Converse Characterization, and Solution Residuals -/

/-- Fourth-order truncated ray-centered phase ansatz (`\label{OR:eq:phi-approx}`). -/
def rayCenteredPhiApprox (ϕ2 ϕ3 ϕ4 : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) ^ 2 * ϕ2 p.1 / 2 + (p.2 : ℂ) ^ 3 * ϕ3 p.1 / 6 +
    (p.2 : ℂ) ^ 4 * ϕ4 p.1 / 24

/-- Definitional unfolding of `rayCenteredPhiApprox`. -/
theorem rayCenteredPhiApprox_def (ϕ2 ϕ3 ϕ4 : ℝ → ℂ) (p : ℝ × ℝ) :
    rayCenteredPhiApprox ϕ2 ϕ3 ϕ4 p =
      (p.1 : ℂ) + (p.2 : ℂ) ^ 2 * ϕ2 p.1 / 2 + (p.2 : ℂ) ^ 3 * ϕ3 p.1 / 6 +
        (p.2 : ℂ) ^ 4 * ϕ4 p.1 / 24 := rfl

/-- Second-order truncated ray-centered amplitude ansatz (`\label{OR:eq:A-approx}`). -/
def rayCenteredAApprox (a0 a1 a2 : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  a0 p.1 + (p.2 : ℂ) * a1 p.1 + (p.2 : ℂ) ^ 2 * a2 p.1 / 2

/-- Definitional unfolding of `rayCenteredAApprox`. -/
theorem rayCenteredAApprox_def (a0 a1 a2 : ℝ → ℂ) (p : ℝ × ℝ) :
    rayCenteredAApprox a0 a1 a2 p =
      a0 p.1 + (p.2 : ℂ) * a1 p.1 + (p.2 : ℂ) ^ 2 * a2 p.1 / 2 := rfl

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) x :=
  Complex.ofRealCLM.hasDerivAt (x := x)

private lemma differentiable_deriv_of_contDiff2 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mp hf).2.2.differentiable (by norm_num)

private lemma partialFst_rayCenteredPhiApprox {ϕ2 ϕ3 ϕ4 : ℝ → ℂ}
    (hϕ2 : Differentiable ℝ ϕ2) (hϕ3 : Differentiable ℝ ϕ3) (hϕ4 : Differentiable ℝ ϕ4)
    (p : ℝ × ℝ) : partialFst (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) p =
      1 + (p.2 : ℂ) ^ 2 * deriv ϕ2 p.1 / 2 + (p.2 : ℂ) ^ 3 * deriv ϕ3 p.1 / 6 +
        (p.2 : ℂ) ^ 4 * deriv ϕ4 p.1 / 24 := by
  have hd := (((hasDerivAt_ofReal p.1).fun_add
    (((hϕ2 p.1).hasDerivAt.const_mul ((p.2 : ℂ) ^ 2)).div_const (2 : ℂ))).fun_add
    (((hϕ3 p.1).hasDerivAt.const_mul ((p.2 : ℂ) ^ 3)).div_const (6 : ℂ))).fun_add
    (((hϕ4 p.1).hasDerivAt.const_mul ((p.2 : ℂ) ^ 4)).div_const (24 : ℂ))
  simpa [partialFst_def, rayCenteredPhiApprox_def] using hd.deriv

private lemma partialFst_sq_rayCenteredPhiApprox {ϕ2 ϕ3 ϕ4 : ℝ → ℂ}
    (hϕ2 : ContDiff ℝ 2 ϕ2) (hϕ3 : ContDiff ℝ 2 ϕ3) (hϕ4 : ContDiff ℝ 2 ϕ4) (p : ℝ × ℝ) :
    partialFst (partialFst (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4)) p =
      (p.2 : ℂ) ^ 2 * deriv (deriv ϕ2) p.1 / 2 + (p.2 : ℂ) ^ 3 * deriv (deriv ϕ3) p.1 / 6 +
        (p.2 : ℂ) ^ 4 * deriv (deriv ϕ4) p.1 / 24 := by
  rw [funext (partialFst_rayCenteredPhiApprox (hϕ2.differentiable (by norm_num))
      (hϕ3.differentiable (by norm_num)) (hϕ4.differentiable (by norm_num))), partialFst_def]
  have hd := (((hasDerivAt_const p.1 (1 : ℂ)).fun_add
    ((((differentiable_deriv_of_contDiff2 hϕ2) p.1).hasDerivAt.const_mul
      ((p.2 : ℂ) ^ 2)).div_const (2 : ℂ))).fun_add
    ((((differentiable_deriv_of_contDiff2 hϕ3) p.1).hasDerivAt.const_mul
      ((p.2 : ℂ) ^ 3)).div_const (6 : ℂ))).fun_add
    ((((differentiable_deriv_of_contDiff2 hϕ4) p.1).hasDerivAt.const_mul
      ((p.2 : ℂ) ^ 4)).div_const (24 : ℂ))
  simpa using hd.deriv

private lemma partialSnd_rayCenteredPhiApprox (ϕ2 ϕ3 ϕ4 : ℝ → ℂ) (p : ℝ × ℝ) :
    partialSnd (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) p =
      (p.2 : ℂ) * ϕ2 p.1 + (p.2 : ℂ) ^ 2 * ϕ3 p.1 / 2 + (p.2 : ℂ) ^ 3 * ϕ4 p.1 / 6 := by
  have hid := hasDerivAt_ofReal p.2
  have hd := (((hasDerivAt_const p.2 (p.1 : ℂ)).fun_add
    (((hid.fun_pow 2).mul_const (ϕ2 p.1)).div_const (2 : ℂ))).fun_add
    (((hid.fun_pow 3).mul_const (ϕ3 p.1)).div_const (6 : ℂ))).fun_add
    (((hid.fun_pow 4).mul_const (ϕ4 p.1)).div_const (24 : ℂ))
  rw [partialSnd_def, show (fun m ↦ rayCenteredPhiApprox ϕ2 ϕ3 ϕ4 (p.1, m)) =
      fun m : ℝ ↦ (p.1 : ℂ) + (m : ℂ) ^ 2 * ϕ2 p.1 / 2 + (m : ℂ) ^ 3 * ϕ3 p.1 / 6 +
        (m : ℂ) ^ 4 * ϕ4 p.1 / 24 from rfl, hd.deriv]
  norm_num; ring

private lemma partialSnd_sq_rayCenteredPhiApprox (ϕ2 ϕ3 ϕ4 : ℝ → ℂ) (p : ℝ × ℝ) :
    partialSnd (partialSnd (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4)) p =
      ϕ2 p.1 + (p.2 : ℂ) * ϕ3 p.1 + (p.2 : ℂ) ^ 2 * ϕ4 p.1 / 2 := by
  have hid := hasDerivAt_ofReal p.2
  have hd := ((hid.mul_const (ϕ2 p.1)).fun_add
    (((hid.fun_pow 2).mul_const (ϕ3 p.1)).div_const (2 : ℂ))).fun_add
    (((hid.fun_pow 3).mul_const (ϕ4 p.1)).div_const (6 : ℂ))
  rw [funext (partialSnd_rayCenteredPhiApprox ϕ2 ϕ3 ϕ4), partialSnd_def,
    show (fun y : ℝ ↦ (y : ℂ) * ϕ2 p.1 + (y : ℂ) ^ 2 * ϕ3 p.1 / 2 +
      (y : ℂ) ^ 3 * ϕ4 p.1 / 6) = _ from rfl, hd.deriv]
  norm_num; ring

private lemma partialFst_rayCenteredAApprox {a0 a1 a2 : ℝ → ℂ}
    (ha0 : Differentiable ℝ a0) (ha1 : Differentiable ℝ a1) (ha2 : Differentiable ℝ a2)
    (p : ℝ × ℝ) : partialFst (rayCenteredAApprox a0 a1 a2) p =
      deriv a0 p.1 + (p.2 : ℂ) * deriv a1 p.1 + (p.2 : ℂ) ^ 2 * deriv a2 p.1 / 2 := by
  simpa [partialFst_def, rayCenteredAApprox_def] using
    ((((ha0 p.1).hasDerivAt.fun_add ((ha1 p.1).hasDerivAt.const_mul (p.2 : ℂ))).fun_add
      (((ha2 p.1).hasDerivAt.const_mul ((p.2 : ℂ) ^ 2)).div_const (2 : ℂ)))).deriv

private lemma partialSnd_rayCenteredAApprox (a0 a1 a2 : ℝ → ℂ) (p : ℝ × ℝ) :
    partialSnd (rayCenteredAApprox a0 a1 a2) p = a1 p.1 + (p.2 : ℂ) * a2 p.1 := by
  have hid := hasDerivAt_ofReal p.2
  have hd := ((hasDerivAt_const p.2 (a0 p.1)).fun_add (hid.mul_const (a1 p.1))).fun_add
    (((hid.fun_pow 2).mul_const (a2 p.1)).div_const (2 : ℂ))
  rw [partialSnd_def, show (fun m ↦ rayCenteredAApprox a0 a1 a2 (p.1, m)) =
      fun m : ℝ ↦ a0 p.1 + (m : ℂ) * a1 p.1 + (m : ℂ) ^ 2 * a2 p.1 / 2 from rfl, hd.deriv]
  norm_num; ring

private def eikApproxCoeff (ϕ2 ϕ3 ϕ4 : ℝ → ℂ) (t : ℝ) : ℕ → ℂ
  | 2 => deriv ϕ2 t + ϕ2 t ^ 2
  | 3 => (deriv ϕ3 t + 3 * ϕ2 t * ϕ3 t) / 3
  | 4 => (deriv ϕ4 t + 4 * ϕ2 t * ϕ4 t + 3 * deriv ϕ2 t ^ 2 + 3 * ϕ3 t ^ 2) / 12
  | 5 => (deriv ϕ2 t * deriv ϕ3 t + ϕ3 t * ϕ4 t) / 6
  | 6 => deriv ϕ2 t * deriv ϕ4 t / 24 + (deriv ϕ3 t ^ 2 + ϕ4 t ^ 2) / 36
  | 7 => deriv ϕ3 t * deriv ϕ4 t / 72
  | 8 => deriv ϕ4 t ^ 2 / 576
  | _ => 0

private lemma rayCenteredEikonalRes_approx_eq {ϕ2 ϕ3 ϕ4 : ℝ → ℂ}
    (hϕ2 : Differentiable ℝ ϕ2) (hϕ3 : Differentiable ℝ ϕ3) (hϕ4 : Differentiable ℝ ϕ4)
    (t n : ℝ) : rayCenteredEikonalRes (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n) =
      ∑ m ∈ Finset.range 9, (n : ℂ) ^ m * eikApproxCoeff ϕ2 ϕ3 ϕ4 t m := by
  rw [rayCenteredEikonalRes_def, partialFst_rayCenteredPhiApprox hϕ2 hϕ3 hϕ4,
    partialSnd_rayCenteredPhiApprox]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, eikApproxCoeff]; ring

private def transApproxCoeff (ϕ2 ϕ3 ϕ4 a0 a1 a2 : ℝ → ℂ) (t : ℝ) : ℕ → ℂ
  | 0 => 2 * (deriv a0 t + 1 / 2 * ϕ2 t * a0 t)
  | 1 => 2 * (deriv a1 t + 3 / 2 * ϕ2 t * a1 t + 1 / 2 * ϕ3 t * a0 t)
  | 2 => deriv a2 t + 5 / 2 * ϕ2 t * a2 t + 2 * ϕ3 t * a1 t + 1 / 2 * ϕ4 t * a0 t +
      deriv a0 t * deriv ϕ2 t + 1 / 2 * deriv (deriv ϕ2) t * a0 t
  | 3 => deriv a0 t * deriv ϕ3 t / 3 + deriv a1 t * deriv ϕ2 t + a1 t * ϕ4 t / 3 +
      a2 t * ϕ3 t + a0 t * deriv (deriv ϕ3) t / 6 +
      a1 t * (deriv (deriv ϕ2) t + ϕ4 t) / 2 + a2 t * ϕ3 t / 2
  | 4 => deriv a0 t * deriv ϕ4 t / 12 + deriv a1 t * deriv ϕ3 t / 3 +
      deriv a2 t * deriv ϕ2 t / 2 + a2 t * ϕ4 t / 3 + a0 t * deriv (deriv ϕ4) t / 24 +
      a1 t * deriv (deriv ϕ3) t / 6 + a2 t * (deriv (deriv ϕ2) t + ϕ4 t) / 4
  | 5 => deriv a1 t * deriv ϕ4 t / 12 + deriv a2 t * deriv ϕ3 t / 6 +
      a1 t * deriv (deriv ϕ4) t / 24 + a2 t * deriv (deriv ϕ3) t / 12
  | 6 => deriv a2 t * deriv ϕ4 t / 24 + a2 t * deriv (deriv ϕ4) t / 48
  | _ => 0

private lemma rayCenteredTransportRes_approx_eq {ϕ2 ϕ3 ϕ4 a0 a1 a2 : ℝ → ℂ}
    (hϕ2 : ContDiff ℝ 2 ϕ2) (hϕ3 : ContDiff ℝ 2 ϕ3) (hϕ4 : ContDiff ℝ 2 ϕ4)
    (ha0 : Differentiable ℝ a0) (ha1 : Differentiable ℝ a1) (ha2 : Differentiable ℝ a2)
    (t n : ℝ) :
    rayCenteredTransportRes (rayCenteredAApprox a0 a1 a2) (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n) =
      ∑ m ∈ Finset.range 7, (n : ℂ) ^ m * transApproxCoeff ϕ2 ϕ3 ϕ4 a0 a1 a2 t m := by
  rw [rayCenteredTransportRes_def, laplacian2D_def,
    partialFst_rayCenteredAApprox ha0 ha1 ha2, partialSnd_rayCenteredAApprox,
    partialFst_rayCenteredPhiApprox (hϕ2.differentiable (by norm_num))
      (hϕ3.differentiable (by norm_num)) (hϕ4.differentiable (by norm_num)),
    partialSnd_rayCenteredPhiApprox,
    partialFst_sq_rayCenteredPhiApprox hϕ2 hϕ3 hϕ4, partialSnd_sq_rayCenteredPhiApprox,
    rayCenteredAApprox_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, transApproxCoeff]; ring

/-- **Bidirectional ray-centered ansatz characterization** (`gb_arXiv2.tex:1381-1402`):
for `C²` phase coefficients `(ϕ2, ϕ3, ϕ4)` and differentiable amplitude coefficients `(a0, a1, a2)`,
all transverse jets at `n = 0` of `rayCenteredEikonalRes (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4)` up to
order `4` and `rayCenteredTransportRes (rayCenteredAApprox a0 a1 a2)
(rayCenteredPhiApprox ϕ2 ϕ3 ϕ4)` up to order `2` vanish for every `t : ℝ` if and only if
`(ϕ2, ϕ3, ϕ4, a0, a1, a2)` solve the six ODEs `\label{phi2}`–`\label{A2}` for every `t : ℝ`. -/
theorem rayCenteredApprox_jets_zero_iff_odes {ϕ2 ϕ3 ϕ4 a0 a1 a2 : ℝ → ℂ}
    (hϕ2 : ContDiff ℝ 2 ϕ2) (hϕ3 : ContDiff ℝ 2 ϕ3) (hϕ4 : ContDiff ℝ 2 ϕ4)
    (ha0 : Differentiable ℝ a0) (ha1 : Differentiable ℝ a1) (ha2 : Differentiable ℝ a2) :
    ((∀ j ≤ 4, ∀ t : ℝ, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes
          (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n)) 0 = 0) ∧
      (∀ j ≤ 2, ∀ t : ℝ, iteratedDeriv j (fun n ↦ rayCenteredTransportRes
          (rayCenteredAApprox a0 a1 a2) (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n)) 0 = 0)) ↔
    ((∀ t : ℝ, deriv ϕ2 t + ϕ2 t ^ 2 = 0) ∧
      (∀ t : ℝ, deriv ϕ3 t + 3 * ϕ2 t * ϕ3 t = 0) ∧
      (∀ t : ℝ, deriv ϕ4 t + 4 * ϕ2 t * ϕ4 t + 3 * ϕ2 t ^ 4 + 3 * ϕ3 t ^ 2 = 0) ∧
      (∀ t : ℝ, deriv a0 t + 1 / 2 * ϕ2 t * a0 t = 0) ∧
      (∀ t : ℝ, deriv a1 t + 3 / 2 * ϕ2 t * a1 t + 1 / 2 * ϕ3 t * a0 t = 0) ∧
      (∀ t : ℝ, deriv a2 t + 5 / 2 * ϕ2 t * a2 t + 2 * ϕ3 t * a1 t +
        1 / 2 * ϕ4 t * a0 t + 3 / 2 * ϕ2 t ^ 3 * a0 t = 0)) := by
  have hd2 := hϕ2.differentiable (by norm_num)
  have hd3 := hϕ3.differentiable (by norm_num)
  have hd4 := hϕ4.differentiable (by norm_num)
  have heik_jet : ∀ j ≤ 4, ∀ t : ℝ,
      iteratedDeriv j (fun n ↦ rayCenteredEikonalRes (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n)) 0 =
        (j.factorial : ℂ) * eikApproxCoeff ϕ2 ϕ3 ϕ4 t j := fun j hj t ↦ by
    rw [show (fun n : ℝ ↦ rayCenteredEikonalRes (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n)) =
        fun n : ℝ ↦ ∑ m ∈ Finset.range 9, (n : ℂ) ^ m * eikApproxCoeff ϕ2 ϕ3 ϕ4 t m from
      funext (rayCenteredEikonalRes_approx_eq hd2 hd3 hd4 t)]
    exact iteratedDeriv_poly_zero _ (by omega)
  have htrans_jet : ∀ j ≤ 2, ∀ t : ℝ,
      iteratedDeriv j (fun n ↦ rayCenteredTransportRes (rayCenteredAApprox a0 a1 a2)
          (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n)) 0 =
        (j.factorial : ℂ) * transApproxCoeff ϕ2 ϕ3 ϕ4 a0 a1 a2 t j := fun j hj t ↦ by
    rw [show (fun n : ℝ ↦ rayCenteredTransportRes (rayCenteredAApprox a0 a1 a2)
            (rayCenteredPhiApprox ϕ2 ϕ3 ϕ4) (t, n)) =
        fun n : ℝ ↦ ∑ m ∈ Finset.range 7, (n : ℂ) ^ m * transApproxCoeff ϕ2 ϕ3 ϕ4 a0 a1 a2 t m from
      funext (rayCenteredTransportRes_approx_eq hϕ2 hϕ3 hϕ4 ha0 ha1 ha2 t)]
    exact iteratedDeriv_poly_zero _ (by omega)
  constructor
  · rintro ⟨heik, htrans⟩
    have h2 : ∀ t, deriv ϕ2 t + ϕ2 t ^ 2 = 0 := fun t ↦ by
      have h := heik 2 (by omega) t; rw [heik_jet 2 (by omega) t] at h
      simp only [eikApproxCoeff, Nat.factorial] at h; norm_num at h; exact h
    have h3 : ∀ t, deriv ϕ3 t + 3 * ϕ2 t * ϕ3 t = 0 := fun t ↦ by
      have h := heik 3 (by omega) t; rw [heik_jet 3 (by omega) t] at h
      simp only [eikApproxCoeff, Nat.factorial] at h; norm_num at h; exact h
    have h4 : ∀ t, deriv ϕ4 t + 4 * ϕ2 t * ϕ4 t + 3 * ϕ2 t ^ 4 + 3 * ϕ3 t ^ 2 = 0 := fun t ↦ by
      have h := heik 4 (by omega) t; rw [heik_jet 4 (by omega) t] at h
      simp only [eikApproxCoeff, Nat.factorial] at h; norm_num at h
      rw [eq_neg_of_add_eq_zero_left (h2 t)] at h; linear_combination h
    have ha0_ode : ∀ t, deriv a0 t + 1 / 2 * ϕ2 t * a0 t = 0 := fun t ↦ by
      have h := htrans 0 (by omega) t; rw [htrans_jet 0 (by omega) t] at h
      simp only [transApproxCoeff, Nat.factorial] at h; norm_num at h; linear_combination h
    have ha1_ode : ∀ t, deriv a1 t + 3 / 2 * ϕ2 t * a1 t + 1 / 2 * ϕ3 t * a0 t = 0 := fun t ↦ by
      have h := htrans 1 (by omega) t; rw [htrans_jet 1 (by omega) t] at h
      simp only [transApproxCoeff, Nat.factorial] at h; norm_num at h; linear_combination h
    have ha2_ode : ∀ t, deriv a2 t + 5 / 2 * ϕ2 t * a2 t + 2 * ϕ3 t * a1 t +
        1 / 2 * ϕ4 t * a0 t + 3 / 2 * ϕ2 t ^ 3 * a0 t = 0 := fun t ↦ by
      have h := htrans 2 (by omega) t; rw [htrans_jet 2 (by omega) t] at h
      simp only [transApproxCoeff, Nat.factorial] at h; norm_num at h
      rw [eq_neg_of_add_eq_zero_left (h2 t), deriv_neg_sq hd2 h2 t,
        eq_neg_of_add_eq_zero_left (ha0_ode t)] at h; linear_combination h
    exact ⟨h2, h3, h4, ha0_ode, ha1_ode, ha2_ode⟩
  · rintro ⟨h2, h3, h4, ha0_ode, ha1_ode, ha2_ode⟩
    refine ⟨fun j hj t ↦ ?_, fun j hj t ↦ ?_⟩
    · rw [heik_jet j hj t]
      match j with
      | 0 | 1 => simp [eikApproxCoeff]
      | 2 => simp [eikApproxCoeff, h2 t]
      | 3 => simp [eikApproxCoeff, h3 t]
      | 4 =>
        simp only [eikApproxCoeff, Nat.factorial]; norm_num
        rw [eq_neg_of_add_eq_zero_left (h2 t)]; linear_combination h4 t
      | _ + 5 => omega
    · rw [htrans_jet j hj t]
      match j with
      | 0 => simp only [transApproxCoeff, Nat.factorial]; norm_num; linear_combination ha0_ode t
      | 1 => simp only [transApproxCoeff, Nat.factorial]; norm_num; linear_combination ha1_ode t
      | 2 =>
        simp only [transApproxCoeff, Nat.factorial]; norm_num
        rw [eq_neg_of_add_eq_zero_left (h2 t), deriv_neg_sq hd2 h2 t,
          eq_neg_of_add_eq_zero_left (ha0_ode t)]; linear_combination ha2_ode t
      | _ + 3 => omega

private lemma qAddIt_ne_zero' {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t : ℝ) :
    (Q₀ : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
  intro h; have hre := congr_arg Complex.re h; simp at hre; linarith

private lemma contDiff_phi2Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : ContDiff ℝ 2 (phi2Sol Q₀) := by
  have hden : ContDiff ℝ 2 (fun t : ℝ ↦ (Q₀ : ℂ) + Complex.I * (t : ℂ)) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  rw [show phi2Sol Q₀ = fun t : ℝ ↦ Complex.I * ((Q₀ : ℂ) + Complex.I * (t : ℂ))⁻¹ from
    funext fun t ↦ by simp [phi2Sol_def, div_eq_mul_inv]]
  exact contDiff_const.mul (hden.inv (qAddIt_ne_zero' hQ₀))

private lemma contDiff_phi4Sol {Q₀ : ℝ} (hQ₀ : 0 < Q₀) : ContDiff ℝ 2 (phi4Sol Q₀) := by
  have hnum : ContDiff ℝ 2 (fun t : ℝ ↦ -3 * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hden : ContDiff ℝ 2 (fun t : ℝ ↦ ((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ 4) :=
    (contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)).pow 4
  rw [show phi4Sol Q₀ = fun t : ℝ ↦ (-3 * (t : ℂ)) * (((Q₀ : ℂ) + Complex.I * (t : ℂ)) ^ 4)⁻¹ from
    funext fun t ↦ by simp [phi4Sol_def, div_eq_mul_inv]]
  exact hnum.mul (hden.inv fun t ↦ pow_ne_zero 4 (qAddIt_ne_zero' hQ₀ t))

/-- Vanishing of all eikonal jets (`j ≤ 4`) and transport jets (`j ≤ 2`) for the explicit
constant-coefficient ODE solutions `(phi2Sol Q₀, ..., a2Sol Q₀)` when `Q₀ > 0`. -/
theorem rayCenteredSol_jets_zero {Q₀ : ℝ} (hQ₀ : 0 < Q₀) :
    (∀ j ≤ 4, ∀ t : ℝ, iteratedDeriv j (fun n ↦ rayCenteredEikonalRes
        (rayCenteredPhiApprox (phi2Sol Q₀) (phi3Sol Q₀) (phi4Sol Q₀)) (t, n)) 0 = 0) ∧
    (∀ j ≤ 2, ∀ t : ℝ, iteratedDeriv j (fun n ↦ rayCenteredTransportRes
        (rayCenteredAApprox (a0Sol Q₀) (a1Sol Q₀) (a2Sol Q₀))
        (rayCenteredPhiApprox (phi2Sol Q₀) (phi3Sol Q₀) (phi4Sol Q₀)) (t, n)) 0 = 0) :=
  (rayCenteredApprox_jets_zero_iff_odes (contDiff_phi2Sol hQ₀) contDiff_const
    (contDiff_phi4Sol hQ₀) (fun t ↦ (hasDerivAt_a0Sol hQ₀ t).differentiableAt)
    (fun t ↦ (hasDerivAt_a1Sol Q₀ t).differentiableAt)
    (fun t ↦ (hasDerivAt_a2Sol hQ₀ t).differentiableAt)).mpr
    ⟨phi2Sol_ode hQ₀, phi3Sol_ode Q₀, phi4Sol_ode hQ₀,
      a0Sol_ode hQ₀, a1Sol_ode Q₀, a2Sol_ode hQ₀⟩

/-- Explicit $O(n^5)$ eikonal and $O(n^3)$ transport polynomial residual factorizations for the
truncated ray-centered Taylor ansätze built from `(phi2Sol Q₀, ..., a2Sol Q₀)`. -/
theorem rayCenteredSol_pde_residuals {Q₀ : ℝ} (hQ₀ : 0 < Q₀) (t n : ℝ) :
    rayCenteredEikonalRes
        (rayCenteredPhiApprox (phi2Sol Q₀) (phi3Sol Q₀) (phi4Sol Q₀)) (t, n) =
      (n : ℂ) ^ 5 *
        ((n : ℂ) * (deriv (phi2Sol Q₀) t * deriv (phi4Sol Q₀) t / 24 + phi4Sol Q₀ t ^ 2 / 36) +
          (n : ℂ) ^ 3 * (deriv (phi4Sol Q₀) t ^ 2 / 576)) ∧
    rayCenteredTransportRes
        (rayCenteredAApprox (a0Sol Q₀) (a1Sol Q₀) (a2Sol Q₀))
        (rayCenteredPhiApprox (phi2Sol Q₀) (phi3Sol Q₀) (phi4Sol Q₀)) (t, n) =
      (n : ℂ) ^ 3 *
        ((n : ℂ) * (deriv (a0Sol Q₀) t * deriv (phi4Sol Q₀) t / 12 +
            deriv (a2Sol Q₀) t * deriv (phi2Sol Q₀) t / 2 +
            a0Sol Q₀ t * deriv (deriv (phi4Sol Q₀)) t / 24 +
            a2Sol Q₀ t * deriv (deriv (phi2Sol Q₀)) t / 4 +
            7 * a2Sol Q₀ t * phi4Sol Q₀ t / 12) +
          (n : ℂ) ^ 3 * (deriv (a2Sol Q₀) t * deriv (phi4Sol Q₀) t / 24 +
            a2Sol Q₀ t * deriv (deriv (phi4Sol Q₀)) t / 48)) := by
  have hϕ2 := contDiff_phi2Sol hQ₀; have hϕ3 : ContDiff ℝ 2 (phi3Sol Q₀) := contDiff_const
  have hϕ4 := contDiff_phi4Sol hQ₀
  have hd3 : Differentiable ℝ (phi3Sol Q₀) := differentiable_const 0
  have hd2 := hϕ2.differentiable (by norm_num); have hd4 := hϕ4.differentiable (by norm_num)
  have h3_zero : ∀ s, phi3Sol Q₀ s = 0 := fun _ ↦ rfl
  have hd3_zero : deriv (phi3Sol Q₀) = fun _ ↦ 0 := funext fun s ↦ by
    change deriv (fun _ : ℝ ↦ (0 : ℂ)) s = 0; simp
  have hdd3_zero : deriv (deriv (phi3Sol Q₀)) t = 0 := by rw [hd3_zero]; simp
  have ha1_zero : ∀ s, a1Sol Q₀ s = 0 := fun _ ↦ rfl
  have hda1_zero : deriv (a1Sol Q₀) t = 0 := by change deriv (fun _ : ℝ ↦ (0 : ℂ)) t = 0; simp
  have h2t := eq_neg_of_add_eq_zero_left (phi2Sol_ode hQ₀ t)
  have h4t : deriv (phi4Sol Q₀) t = -(4 * phi2Sol Q₀ t * phi4Sol Q₀ t + 3 * phi2Sol Q₀ t ^ 4) := by
    have h := phi4Sol_ode hQ₀ t; rw [h3_zero] at h; linear_combination h
  have ha2t : deriv (a2Sol Q₀) t = -(5 / 2 * phi2Sol Q₀ t * a2Sol Q₀ t +
      1 / 2 * phi4Sol Q₀ t * a0Sol Q₀ t + 3 / 2 * phi2Sol Q₀ t ^ 3 * a0Sol Q₀ t) := by
    have h := a2Sol_ode hQ₀ t; rw [h3_zero, ha1_zero] at h; linear_combination h
  constructor
  · rw [rayCenteredEikonalRes_approx_eq hd2 hd3 hd4 t n]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, eikApproxCoeff]
    have h40 : deriv (phi4Sol Q₀) t + 4 * phi2Sol Q₀ t * phi4Sol Q₀ t +
        3 * deriv (phi2Sol Q₀) t ^ 2 + 3 * phi3Sol Q₀ t ^ 2 = 0 := by rw [h2t, h3_zero, h4t]; ring
    rw [phi2Sol_ode hQ₀ t, h40, h3_zero, congr_fun hd3_zero t]; ring
  · rw [rayCenteredTransportRes_approx_eq hϕ2 hϕ3 hϕ4
      (fun s ↦ (hasDerivAt_a0Sol hQ₀ s).differentiableAt)
      (fun s ↦ (hasDerivAt_a1Sol Q₀ s).differentiableAt)
      (fun s ↦ (hasDerivAt_a2Sol hQ₀ s).differentiableAt) t n]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, transApproxCoeff]
    have ht2 : deriv (a2Sol Q₀) t + 5 / 2 * phi2Sol Q₀ t * a2Sol Q₀ t +
        2 * phi3Sol Q₀ t * a1Sol Q₀ t + 1 / 2 * phi4Sol Q₀ t * a0Sol Q₀ t +
        deriv (a0Sol Q₀) t * deriv (phi2Sol Q₀) t +
        1 / 2 * deriv (deriv (phi2Sol Q₀)) t * a0Sol Q₀ t = 0 := by
      rw [h3_zero, ha1_zero, eq_neg_of_add_eq_zero_left (a0Sol_ode hQ₀ t), h2t,
        deriv_neg_sq hd2 (phi2Sol_ode hQ₀) t, ha2t]; ring
    rw [a0Sol_ode hQ₀ t, ht2, h3_zero, congr_fun hd3_zero t, hdd3_zero, ha1_zero, hda1_zero]; ring

end Papers.arxiv_0908_3416
