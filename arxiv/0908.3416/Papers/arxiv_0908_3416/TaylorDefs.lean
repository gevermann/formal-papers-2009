module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Motamed, Olof Runborg, "Taylor
   Expansion and Discretization Errors in Gaussian Beam Superposition", arXiv:0908.3416v2,
   https://arxiv.org/abs/0908.3416. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0908_3416.Prelims
public import Papers.arxiv_0908_3416.Setup

/-!
# Taylor Expansion Error Coefficients, Approximants, and Residuals

Definitions and definitional unfolding theorems (`_def`) for the central-ray Taylor expansion
coefficients, leading-order approximants, scaled residuals, Gaussian-moment error terms, and the
single-term Taylor expansion error $\bar{E}^T$ in Section 4.1 of Motamed and Runborg (2010).

## Main declarations

* `Papers.«arxiv-0908.3416».aTilde`, `Papers.«arxiv-0908.3416».aTilde_def`,
  `Papers.«arxiv-0908.3416».bTilde`, `Papers.«arxiv-0908.3416».bTilde_def`,
  `Papers.«arxiv-0908.3416».pTilde`, `Papers.«arxiv-0908.3416».pTilde_def`,
  `Papers.«arxiv-0908.3416».rTilde`, `Papers.«arxiv-0908.3416».rTilde_def`:
  central-ray Taylor expansion coefficients along $x$-slices and $z$-graphs.
* `Papers.«arxiv-0908.3416».coeffA1`, `Papers.«arxiv-0908.3416».coeffA1_def`,
  `Papers.«arxiv-0908.3416».coeffA2`, `Papers.«arxiv-0908.3416».coeffA2_def`,
  `Papers.«arxiv-0908.3416».coeffB1`, `Papers.«arxiv-0908.3416».coeffB1_def`,
  `Papers.«arxiv-0908.3416».coeffB2`, `Papers.«arxiv-0908.3416».coeffB2_def`,
  `Papers.«arxiv-0908.3416».coeffC1`, `Papers.«arxiv-0908.3416».coeffC1_def`,
  `Papers.«arxiv-0908.3416».sigmaIndicator`, `Papers.«arxiv-0908.3416».sigmaIndicator_def`,
  `Papers.«arxiv-0908.3416».coeffC2`, `Papers.«arxiv-0908.3416».coeffC2_def`:
  leading-order expansion coefficients $a_1, a_2, b_1, b_2, c_1, \sigma, c_2$.
* `Papers.«arxiv-0908.3416».DApproxA`, `Papers.«arxiv-0908.3416».DApproxA_def`,
  `Papers.«arxiv-0908.3416».BApprox`, `Papers.«arxiv-0908.3416».BApprox_def`,
  `Papers.«arxiv-0908.3416».CApprox`, `Papers.«arxiv-0908.3416».CApprox_def`,
  `Papers.«arxiv-0908.3416».AApprox`, `Papers.«arxiv-0908.3416».AApprox_def`,
  `Papers.«arxiv-0908.3416».mApprox`, `Papers.«arxiv-0908.3416».mApprox_def`,
  `Papers.«arxiv-0908.3416».residA`, `Papers.«arxiv-0908.3416».residA_def`,
  `Papers.«arxiv-0908.3416».residB`, `Papers.«arxiv-0908.3416».residB_def`,
  `Papers.«arxiv-0908.3416».residC`, `Papers.«arxiv-0908.3416».residC_def`:
  Taylor approximants $\tilde{D}_A, \tilde{B}, \tilde{C}, \tilde{A}, \tilde{m}$ and residuals.
* `Papers.«arxiv-0908.3416».termE11`, `Papers.«arxiv-0908.3416».termE11_def`,
  `Papers.«arxiv-0908.3416».termE12`, `Papers.«arxiv-0908.3416».termE12_def`,
  `Papers.«arxiv-0908.3416».termE21`, `Papers.«arxiv-0908.3416».termE21_def`,
  `Papers.«arxiv-0908.3416».termE22`, `Papers.«arxiv-0908.3416».termE22_def`,
  `Papers.«arxiv-0908.3416».qBar`, `Papers.«arxiv-0908.3416».qBar_def`,
  `Papers.«arxiv-0908.3416».cBar`, `Papers.«arxiv-0908.3416».cBar_def`,
  `Papers.«arxiv-0908.3416».cStar`, `Papers.«arxiv-0908.3416».cStar_def`,
  `Papers.«arxiv-0908.3416».barTaylorError`, `Papers.«arxiv-0908.3416».barTaylorError_def`:
  Gaussian-moment error coefficients $e_{11}, e_{12}, e_{21}, e_{22}$, $\bar{q}$, $\bar{C}$, $C^*$,
  and single-term Taylor error $\bar{E}^T$.

## Source correspondence

* `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1):
  * Eq. (27): `barTaylorError`.
  * Eq. (30): `aTilde`, `bTilde`, `pTilde`, `rTilde`.
  * Eqs. (34), (36), (37), and (39): `termE11`, `termE12`, `termE21`, `termE22`, `qBar`, `cBar`,
    `cStar`.

## Formalization notes

* In `gb_arXiv2.tex` (`arXiv:0908.3416v2`, §4.1, Eq. (37)), the text
  states that $\bar{C}(x)$ is independent of $\omega$ and $h$. However, $\bar{C}(x)$ contains the
  factor $\exp(i \omega \phi(x, m(x)))$, so $\bar{C}(x)$ depends on $\omega$ whenever
  $\phi(x, m(x)) \neq 0$; it is instead $\exp(-i \omega \phi(x, m(x))) \bar{C}(x)$ and
  $\|\bar{C}(x)\|$ that are independent of $\omega$ and $h$ (verified counterexample in
  `ConstCoeffModel.lean`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0908_3416

/-- Central-ray $x$-Taylor coefficient
$\tilde{a}_j(x) = ((-1)^j / j!) \partial_x^j A(x, m(x))$. -/
def aTilde (A : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun u ↦ A (u, m x)) x

/-- Definitional unfolding of `aTilde`. -/
theorem aTilde_def (A : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    aTilde A m j x =
      ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun u ↦ A (u, m x)) x := rfl

/-- Central-ray $z$-Taylor coefficient
$\tilde{b}_j(x) = (1 / j!) (d^j/dz^j)|_{z=0} A(x, m(x+z))$. -/
def bTilde (A : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (1 / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun z ↦ A (x, m (x + z))) 0

/-- Definitional unfolding of `bTilde`. -/
theorem bTilde_def (A : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    bTilde A m j x =
      (1 / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun z ↦ A (x, m (x + z))) 0 := rfl

/-- Central-ray $x$-Taylor phase coefficient
$\tilde{p}_j(x) = ((-1)^j / j!) \partial_x^j \phi(x, m(x))$. -/
def pTilde (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun u ↦ ϕ (u, m x)) x

/-- Definitional unfolding of `pTilde`. -/
theorem pTilde_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    pTilde ϕ m j x =
      ((-1 : ℂ) ^ j / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun u ↦ ϕ (u, m x)) x := rfl

/-- Central-ray $z$-Taylor phase coefficient
$\tilde{r}_j(x) = (1 / j!) (d^j/dz^j)|_{z=0} \phi(x, m(x+z))$. -/
def rTilde (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (1 / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun z ↦ ϕ (x, m (x + z))) 0

/-- Definitional unfolding of `rTilde`. -/
theorem rTilde_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    rTilde ϕ m j x =
      (1 / (Nat.factorial j : ℂ)) * iteratedDeriv j (fun z ↦ ϕ (x, m (x + z))) 0 := rfl

/-- Leading amplitude error coefficient $a_1(x) = \tilde{a}_{q_a+1}(x)$. -/
def coeffA1 (Ak : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (x : ℝ) : ℂ :=
  aTilde Ak m (qa + 1) x

/-- Definitional unfolding of `coeffA1`. -/
theorem coeffA1_def (Ak : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (x : ℝ) :
    coeffA1 Ak m qa x = aTilde Ak m (qa + 1) x := rfl

/-- Next-order amplitude error coefficient
$a_2(x) = \tilde{a}_{q_a+2}(x) + \tilde{a}'_{q_a+1}(x)$. -/
def coeffA2 (Ak : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (x : ℝ) : ℂ :=
  aTilde Ak m (qa + 2) x + deriv (aTilde Ak m (qa + 1)) x

/-- Definitional unfolding of `coeffA2`. -/
theorem coeffA2_def (Ak : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (x : ℝ) :
    coeffA2 Ak m qa x = aTilde Ak m (qa + 2) x + deriv (aTilde Ak m (qa + 1)) x := rfl

/-- Leading phase-error coefficient
$b_1(x) = i \tilde{p}_{q+3}(x) / \mathrm{Im}\,\phi_{xx}(x, m(x))$. -/
def coeffB1 (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) : ℂ :=
  Complex.I * pTilde ϕ m (q + 3) x / (imPhiXX ϕ m x : ℂ)

/-- Definitional unfolding of `coeffB1`. -/
theorem coeffB1_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    coeffB1 ϕ m q x = Complex.I * pTilde ϕ m (q + 3) x / (imPhiXX ϕ m x : ℂ) := rfl

/-- Next-order phase-error coefficient
$b_2(x) = i (\tilde{p}_{q+4}(x) + \tilde{p}'_{q+3}(x)) / \mathrm{Im}\,\phi_{xx}(x, m(x))$. -/
def coeffB2 (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) : ℂ :=
  Complex.I * (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x) / (imPhiXX ϕ m x : ℂ)

/-- Definitional unfolding of `coeffB2`. -/
theorem coeffB2_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    coeffB2 ϕ m q x =
      Complex.I * (pTilde ϕ m (q + 4) x + deriv (pTilde ϕ m (q + 3)) x) /
        (imPhiXX ϕ m x : ℂ) := rfl

/-- Quadratic phase real coefficient
$c_1(x) = \mathrm{Re}(\tilde{r}_2(x)) / \mathrm{Im}\,\phi_{xx}(x, m(x))$. -/
def coeffC1 (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (x : ℝ) : ℝ :=
  (rTilde ϕ m 2 x).re / imPhiXX ϕ m x

/-- Definitional unfolding of `coeffC1`. -/
theorem coeffC1_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (x : ℝ) :
    coeffC1 ϕ m x = (rTilde ϕ m 2 x).re / imPhiXX ϕ m x := rfl

/-- Indicator $\sigma = 1$ for $q = 0$ and $\sigma = 0$ for $q > 0$. -/
def sigmaIndicator (q : ℕ) : ℂ :=
  if q = 0 then 1 else 0

/-- Definitional unfolding of `sigmaIndicator`. -/
theorem sigmaIndicator_def (q : ℕ) :
    sigmaIndicator q = if q = 0 then 1 else 0 := rfl

/-- Cubic phase correction coefficient
$c_2(x) = i (\tilde{r}_3(x) - \sigma \tilde{p}_3(x)) / \mathrm{Im}\,\phi_{xx}(x, m(x))$. -/
def coeffC2 (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) : ℂ :=
  Complex.I * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x) / (imPhiXX ϕ m x : ℂ)

/-- Definitional unfolding of `coeffC2`. -/
theorem coeffC2_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    coeffC2 ϕ m q x =
      Complex.I * (rTilde ϕ m 3 x - sigmaIndicator q * pTilde ϕ m 3 x) /
        (imPhiXX ϕ m x : ℂ) := rfl

/-- Leading amplitude-difference approximant
$\tilde{D}_A(x, z) = z^{q_a+1} a_1(x) + \eta z^{q_a+2} a_2(x)$. -/
def DApproxA (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (ω x z : ℝ) : ℂ :=
  (z : ℂ) ^ (qa + 1) * coeffA1 Ak m qa x +
    (beamWidth ϕ m ω x : ℂ) * (z : ℂ) ^ (qa + 2) * coeffA2 Ak m qa x

/-- Definitional unfolding of `DApproxA`. -/
theorem DApproxA_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (ω x z : ℝ) :
    DApproxA Ak ϕ m qa ω x z =
      (z : ℂ) ^ (qa + 1) * coeffA1 Ak m qa x +
        (beamWidth ϕ m ω x : ℂ) * (z : ℂ) ^ (qa + 2) * coeffA2 Ak m qa x := rfl

/-- Leading phase-residual exponential approximant $\tilde{B}(x, z)$. -/
def BApprox (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) : ℂ :=
  coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3) +
    (beamWidth ϕ m ω x : ℂ) *
      (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4) +
        sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2)

/-- Definitional unfolding of `BApprox`. -/
theorem BApprox_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) :
    BApprox ϕ m q ω x z =
      coeffB1 ϕ m q x * (z : ℂ) ^ (q + 3) +
        (beamWidth ϕ m ω x : ℂ) *
          (coeffB2 ϕ m q x * (z : ℂ) ^ (q + 4) +
            sigmaIndicator q * coeffB1 ϕ m q x ^ 2 * (z : ℂ) ^ (2 * q + 6) / 2) := rfl

/-- Leading Gaussian-phase approximant
$\tilde{C}(x, z) = e^{i \omega \phi(x, m(x)) + i z^2 c_1(x) - z^2/2} (1 + c_2(x) \eta z^3)$. -/
def CApprox (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) : ℂ :=
  Complex.exp
      (Complex.I * (ω : ℂ) * ϕ (x, m x) + Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) -
        (z : ℂ) ^ 2 / 2) *
    (1 + coeffC2 ϕ m q x * (beamWidth ϕ m ω x : ℂ) * (z : ℂ) ^ 3)

/-- Definitional unfolding of `CApprox`. -/
theorem CApprox_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) :
    CApprox ϕ m q ω x z =
      Complex.exp
          (Complex.I * (ω : ℂ) * ϕ (x, m x) + Complex.I * (z : ℂ) ^ 2 * (coeffC1 ϕ m x : ℂ) -
            (z : ℂ) ^ 2 / 2) *
        (1 + coeffC2 ϕ m q x * (beamWidth ϕ m ω x : ℂ) * (z : ℂ) ^ 3) := rfl

/-- First-order amplitude approximant $\tilde{A}(x, z) = A_k(x, m(x)) + \eta z \tilde{b}_1(x)$. -/
def AApprox (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x z : ℝ) : ℂ :=
  Ak (x, m x) + (beamWidth ϕ m ω x : ℂ) * (z : ℂ) * bTilde Ak m 1 x

/-- Definitional unfolding of `AApprox`. -/
theorem AApprox_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x z : ℝ) :
    AApprox Ak ϕ m ω x z =
      Ak (x, m x) + (beamWidth ϕ m ω x : ℂ) * (z : ℂ) * bTilde Ak m 1 x := rfl

/-- First-order Jacobian approximant $\tilde{m}(x, z) = m'(x) + \eta z m''(x)$. -/
def mApprox (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x z : ℝ) : ℝ :=
  deriv m x + beamWidth ϕ m ω x * z * deriv (deriv m) x

/-- Definitional unfolding of `mApprox`. -/
theorem mApprox_def (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (ω x z : ℝ) :
    mApprox ϕ m ω x z = deriv m x + beamWidth ϕ m ω x * z * deriv (deriv m) x := rfl

/-- Scaled amplitude Taylor residual $R_A(x, z)$. -/
def residA (Ak ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (qa : ℕ) (ω x z : ℝ) : ℂ :=
  let η : ℝ := beamWidth ϕ m ω x
  ((Ak (x, m (x + η * z)) - ATildeTerm Ak X qa x (m (x + η * z))) -
    (η : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z) / (η : ℂ) ^ (qa + 3)

/-- Definitional unfolding of `residA`. -/
theorem residA_def (Ak ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (qa : ℕ) (ω x z : ℝ) :
    residA Ak ϕ X m qa ω x z =
      ((Ak (x, m (x + beamWidth ϕ m ω x * z)) -
          ATildeTerm Ak X qa x (m (x + beamWidth ϕ m ω x * z))) -
        (beamWidth ϕ m ω x : ℂ) ^ (qa + 1) * DApproxA Ak ϕ m qa ω x z) /
        (beamWidth ϕ m ω x : ℂ) ^ (qa + 3) := rfl

/-- Scaled phase-difference exponential residual $R_B(x, z)$. -/
def residB (ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) : ℂ :=
  let η : ℝ := beamWidth ϕ m ω x
  (Complex.exp
      (Complex.I * (ω : ℂ) * (ϕ (x, m (x + η * z)) - phiTilde ϕ X q x (m (x + η * z)))) -
    1 - (η : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z) / (η : ℂ) ^ (q + 3)

/-- Definitional unfolding of `residB`. -/
theorem residB_def (ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) :
    residB ϕ X m q ω x z =
      (Complex.exp
          (Complex.I * (ω : ℂ) *
            (ϕ (x, m (x + beamWidth ϕ m ω x * z)) -
              phiTilde ϕ X q x (m (x + beamWidth ϕ m ω x * z)))) -
        1 - (beamWidth ϕ m ω x : ℂ) ^ (q + 1) * BApprox ϕ m q ω x z) /
        (beamWidth ϕ m ω x : ℂ) ^ (q + 3) := rfl

/-- Scaled Gaussian-phase Taylor residual $R_C(x, z)$. -/
def residC (ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) : ℂ :=
  let η : ℝ := beamWidth ϕ m ω x
  (Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x (m (x + η * z))) -
    CApprox ϕ m q ω x z) / (η : ℂ) ^ 2

/-- Definitional unfolding of `residC`. -/
theorem residC_def (ϕ : ℝ × ℝ → ℂ) (X m : ℝ → ℝ) (q : ℕ) (ω x z : ℝ) :
    residC ϕ X m q ω x z =
      (Complex.exp (Complex.I * (ω : ℂ) *
          phiTilde ϕ X q x (m (x + beamWidth ϕ m ω x * z))) -
        CApprox ϕ m q ω x z) / (beamWidth ϕ m ω x : ℂ) ^ 2 := rfl

/-- Leading Gaussian-moment term $e_{11} = d_{q_a+1} a_1 m'$. -/
def termE11 (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (x : ℝ) : ℂ :=
  gaussianMoment (qa + 1) (coeffC1 ϕ m x) * coeffA1 Ak m qa x * ((deriv m x : ℝ) : ℂ)

/-- Definitional unfolding of `termE11`. -/
theorem termE11_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (qa : ℕ) (x : ℝ) :
    termE11 Ak ϕ m qa x =
      gaussianMoment (qa + 1) (coeffC1 ϕ m x) * coeffA1 Ak m qa x *
        ((deriv m x : ℝ) : ℂ) := rfl

/-- Next-order Gaussian-moment term $e_{12}$ from the amplitude difference integral. -/
def termE12 (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q qa : ℕ) (x : ℝ) : ℂ :=
  coeffA2 Ak m qa x * ((deriv m x : ℝ) : ℂ) * gaussianMoment (qa + 2) (coeffC1 ϕ m x) +
    coeffA1 Ak m qa x * ((deriv (deriv m) x : ℝ) : ℂ) *
      gaussianMoment (qa + 2) (coeffC1 ϕ m x) +
    coeffA1 Ak m qa x * coeffC2 ϕ m q x * ((deriv m x : ℝ) : ℂ) *
      gaussianMoment (qa + 4) (coeffC1 ϕ m x)

/-- Definitional unfolding of `termE12`. -/
theorem termE12_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q qa : ℕ) (x : ℝ) :
    termE12 Ak ϕ m q qa x =
      coeffA2 Ak m qa x * ((deriv m x : ℝ) : ℂ) * gaussianMoment (qa + 2) (coeffC1 ϕ m x) +
        coeffA1 Ak m qa x * ((deriv (deriv m) x : ℝ) : ℂ) *
          gaussianMoment (qa + 2) (coeffC1 ϕ m x) +
        coeffA1 Ak m qa x * coeffC2 ϕ m q x * ((deriv m x : ℝ) : ℂ) *
          gaussianMoment (qa + 4) (coeffC1 ϕ m x) := rfl

/-- Leading Gaussian-moment term $e_{21} = A b_1 d_{q+3} m'$. -/
def termE21 (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) : ℂ :=
  Ak (x, m x) * coeffB1 ϕ m q x * gaussianMoment (q + 3) (coeffC1 ϕ m x) *
    ((deriv m x : ℝ) : ℂ)

/-- Definitional unfolding of `termE21`. -/
theorem termE21_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    termE21 Ak ϕ m q x =
      Ak (x, m x) * coeffB1 ϕ m q x * gaussianMoment (q + 3) (coeffC1 ϕ m x) *
        ((deriv m x : ℝ) : ℂ) := rfl

/-- Next-order Gaussian-moment term $e_{22}$ from the phase difference integral. -/
def termE22 (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) : ℂ :=
  bTilde Ak m 1 x * coeffB1 ϕ m q x * gaussianMoment (q + 4) (coeffC1 ϕ m x) *
      ((deriv m x : ℝ) : ℂ) +
    Ak (x, m x) *
      (coeffB2 ϕ m q x * gaussianMoment (q + 4) (coeffC1 ϕ m x) +
        (sigmaIndicator q / 2) * coeffB1 ϕ m q x ^ 2 *
          gaussianMoment (2 * q + 6) (coeffC1 ϕ m x)) * ((deriv m x : ℝ) : ℂ) +
    Ak (x, m x) * coeffB1 ϕ m q x * gaussianMoment (q + 6) (coeffC1 ϕ m x) *
      coeffC2 ϕ m q x * ((deriv m x : ℝ) : ℂ) +
    Ak (x, m x) * coeffB1 ϕ m q x * gaussianMoment (q + 4) (coeffC1 ϕ m x) *
      ((deriv (deriv m) x : ℝ) : ℂ)

/-- Definitional unfolding of `termE22`. -/
theorem termE22_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (x : ℝ) :
    termE22 Ak ϕ m q x =
      bTilde Ak m 1 x * coeffB1 ϕ m q x * gaussianMoment (q + 4) (coeffC1 ϕ m x) *
          ((deriv m x : ℝ) : ℂ) +
        Ak (x, m x) *
          (coeffB2 ϕ m q x * gaussianMoment (q + 4) (coeffC1 ϕ m x) +
            (sigmaIndicator q / 2) * coeffB1 ϕ m q x ^ 2 *
              gaussianMoment (2 * q + 6) (coeffC1 ϕ m x)) * ((deriv m x : ℝ) : ℂ) +
        Ak (x, m x) * coeffB1 ϕ m q x * gaussianMoment (q + 6) (coeffC1 ϕ m x) *
          coeffC2 ϕ m q x * ((deriv m x : ℝ) : ℂ) +
        Ak (x, m x) * coeffB1 ϕ m q x * gaussianMoment (q + 4) (coeffC1 ϕ m x) *
          ((deriv (deriv m) x : ℝ) : ℂ) := rfl

/-- Single-term leading exponent $\bar{q} = q_a + 2$ ($q_a$ even) or $q_a + 1$ ($q_a$ odd). -/
def qBar (qa : ℕ) : ℕ :=
  if Even qa then qa + 2 else qa + 1

/-- Definitional unfolding of `qBar`. -/
theorem qBar_def (qa : ℕ) : qBar qa = if Even qa then qa + 2 else qa + 1 := rfl

/-- Single-term leading Taylor error coefficient $\bar{C}(x)$. -/
def cBar (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q qa : ℕ) (ω x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
    if Even qa then
      if q = qa then termE12 Ak ϕ m q qa x + termE22 Ak ϕ m q x
      else termE12 Ak ϕ m q qa x
    else
      if q = qa then termE11 Ak ϕ m qa x + termE21 Ak ϕ m q x
      else termE11 Ak ϕ m qa x

/-- Definitional unfolding of `cBar`. -/
theorem cBar_def (Ak ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q qa : ℕ) (ω x : ℝ) :
    cBar Ak ϕ m q qa ω x =
      Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, m x)) *
        if Even qa then
          if q = qa then termE12 Ak ϕ m q qa x + termE22 Ak ϕ m q x
          else termE12 Ak ϕ m q qa x
        else
          if q = qa then termE11 Ak ϕ m qa x + termE21 Ak ϕ m q x
          else termE11 Ak ϕ m qa x := rfl

/-- Total leading Taylor error coefficient
$C^*(x) = \sum_{k=0}^{\lfloor q/2 \rfloor} (i \omega \eta^2)^{-k} \bar{C}_k(x)$. -/
def cStar (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (q / 2 + 1),
    (Complex.I * (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2) ^ (-(k : ℤ)) *
      cBar (A k) ϕ m q (q - 2 * k) ω x

/-- Definitional unfolding of `cStar`. -/
theorem cStar_def (A : ℕ → ℝ × ℝ → ℂ) (ϕ : ℝ × ℝ → ℂ) (m : ℝ → ℝ) (q : ℕ) (ω x : ℝ) :
    cStar A ϕ m q ω x =
      ∑ k ∈ Finset.range (q / 2 + 1),
        (Complex.I * (ω : ℂ) * (beamWidth ϕ m ω x : ℂ) ^ 2) ^ (-(k : ℤ)) *
          cBar (A k) ϕ m q (q - 2 * k) ω x := rfl

/-- Single WKBJ term Taylor expansion error $\bar{E}^T$. -/
def barTaylorError (Ak ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ) (q qa : ℕ) (ω x : ℝ) : ℂ :=
  (Real.sqrt ω : ℂ) *
    ∫ s : ℝ, (cutoff (X s - x) : ℂ) *
      (Ak (x, s) * Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s)) -
        ATildeTerm Ak X qa x s * Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s))

/-- Definitional unfolding of `barTaylorError`. -/
theorem barTaylorError_def (Ak ϕ : ℝ × ℝ → ℂ) (X cutoff : ℝ → ℝ) (q qa : ℕ) (ω x : ℝ) :
    barTaylorError Ak ϕ X cutoff q qa ω x =
      (Real.sqrt ω : ℂ) *
        ∫ s : ℝ, (cutoff (X s - x) : ℂ) *
          (Ak (x, s) * Complex.exp (Complex.I * (ω : ℂ) * ϕ (x, s)) -
            ATildeTerm Ak X qa x s *
              Complex.exp (Complex.I * (ω : ℂ) * phiTilde ϕ X q x s)) := rfl

end Papers.arxiv_0908_3416
