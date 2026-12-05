# Taylor Expansion and Discretization Errors in Gaussian Beam Superposition (`arXiv:0908.3416v2`)

Complete Lean 4 formalization of Mohammad Motamed and Olof Runborg, *"Taylor Expansion and Discretization Errors in Gaussian Beam Superposition"* (`arXiv:0908.3416v2`, submitted 2010-02-04; source file `gb_arXiv2.tex`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero additional axioms, and zero unproved hypothesis assumptions.

## Formalization Notes

Target source inspected: `gb_arXiv2.tex` (`arXiv:0908.3416v2`,
dated 2010-02-04; compiled document ending at `\end{document}` on line 1670).

All formal counterexamples and corrected statements below are proved under standard Lean axioms in
`Papers/arxiv-0908.3416/` (`namespace Papers.arxiv_0908_3416`).

---

### Substantive Mathematical Discrepancies

#### 1. Claimed $\omega$-independence of $\bar{C}(x)$ (Eq. (37), lines 1067–1080)
- **Source statement**: After defining
  $$\bar{C}(x) = e^{i\omega\phi(x, m(x))} \times \begin{cases} e_{11}+e_{21}, & \dots \\ e_{12}+e_{22}, & \dots \end{cases}$$
  the paper states on lines 1079–1080: *"Moreover, $\bar{C}(x)$ is independent of $\omega$ and $h$
  and can be bounded by a constant independent of $x$."*
- **Issue**: Because $\bar{C}(x)$ explicitly includes the phase factor
  $\exp(i\omega\phi(x, m(x)))$ (and similarly $C^*(x)$ inherits $\exp(i\omega\phi(x, m(x)))$
  from $\bar{C}_k(x)$), $\bar{C}(x)$ oscillates with $\omega$ whenever $\phi(x, m(x)) \neq 0$
  (for example, $\phi(0, m(0)) = y^* > 0$ in Section 5). It is the phase-stripped coefficient
  $\exp(-i\omega\phi(x, m(x)))\,\bar{C}(x)$ (and the modulus $|\bar{C}(x)|$, as well as
  $\exp(-i\omega\phi(x, m(x)))\,C^*(x)$ and $|C^*(x)|$ when $\omega\eta^2\Im\phi_{xx} = 1$)
  that is independent of $\omega$ and $h$.
- **Formal verification**:
  - Counterexample: [`erratum_cBar_omega_dependent`](Papers/arxiv_0908_3416/ConstCoeffModel.lean) constructs an explicit
    smooth constant-coefficient model (`constLineAmp 1 1`, `constLinePhase 1 1`, `X = id`,
    `p = 2`, `q = 0`) satisfying all hypotheses `(A1)`–`(A5)` and central-ray conditions, with
    $\bar{C}(0)|_{\omega=1} \neq \bar{C}(0)|_{\omega=1+\pi}$ and
    $C^*(0)|_{\omega=1} \neq C^*(0)|_{\omega=1+\pi}$.
  - Corrected invariance: [`cBar_div_cexp_omega_indep`](Papers/arxiv_0908_3416/TaylorBounds.lean) and
    [`cStar_div_cexp_omega_indep`](Papers/arxiv_0908_3416/TaylorBounds.lean).

#### 2. Opposite phase sign $e^{-i\omega y^*}$ in $C^*_{\rm l}(0)$ and $C^*_{\rm c}(0)$ (Eqs. (58) and (59), lines 1435–1458)
- **Source statement**: On line 1435, using $\phi(0, m(0)) = y^*$, the paper states
  $e_{12}(0) + e_{22}(0) = e^{-i\omega y^*} C^*(0)$, which gives
  $C^*(0) = e^{+i\omega y^*}(e_{12}(0) + e_{22}(0))$ in agreement with Eqs. (37) and (39).
  However, Eqs. (58) (line 1448) and (59) (lines 1454–1456) instead write $e^{-i\omega y^*}$ in
  front of the straight-line and circle leading coefficients:
  $$C^*_{\rm l}(0) = e^{-i\omega y^*} \frac{n_0\,y^*\,Q_0^2}{(Q_0+iy^*)^2(Q_0^2+{y^*}^2)^{3/2}}, \qquad C^*_{\rm c}(0) = e^{-i\omega y^*} \cdots$$
- **Issue**: With the paper's own definition of $C^*(x)$ in Eqs. (37) and (39)
  (and positive-phase convention $\phi(0, m(0)) = y^* > 0$), the phase
  prefactor on $C^*(0)$ is $e^{+i\omega y^*}$, differing from $e^{-i\omega y^*}$ by $e^{2i\omega y^*}$
  with non-zero $n_0, n_4$.
- **Formal verification**:
  - Counterexamples: [`erratum_E_even_1_phase_sign`](Papers/arxiv_0908_3416/ConstCoeffModel.lean),
    [`erratum_E_even_2_phase_sign`](Papers/arxiv_0908_3416/ConstCoeffModel.lean), and the genuine curved-source
    carrier disproof [`constCurved_erratum_E_even_2_phase_sign`](Papers/arxiv_0908_3416/ConstCoeffCurvedModel.lean)
    disprove the existence of any nonzero leading factor with $e^{-i\omega y^*}$ for all
    $\omega \ge 1$.
  - Corrected identities: [`constCoeffCStar_line`](Papers/arxiv_0908_3416/ConstCoeff.lean),
    [`constLine_cStar`](Papers/arxiv_0908_3416/ConstCoeffModel.lean), [`constCurved_cStar`](Papers/arxiv_0908_3416/ConstCoeffCurvedModel.lean),
    and [`constCoeff_circle_tendsto_atTop`](Papers/arxiv_0908_3416/ConstCoeff.lean).

#### 3. Missing modulus bars in $|E_{\rm rel}^{\rm c}|$ (Section 5, lines 1472–1479)
- **Source statement**: For the curved source $y_0''(0) = -1$, lines 1473–1479 display
  $$|E_{\rm rel}^{\rm c}| = \omega^{-1}\,\frac{n_1+n_2 y^*+n_3{y^*}^2}{y^*}\sqrt{Q_0} + \mathcal{O}(\omega^{-1}Q_0^{3/2}), \qquad |E_{\rm rel}^{\rm c}| = \omega^{-1}\,\frac{n_4}{Q_0} + \mathcal{O}(\omega^{-1}Q_0^{-2})$$
  without absolute value / modulus bars around the complex coefficients, whereas the straight-line
  equation (line 1469) writes $\left|\frac{n_0 y^* Q_0^{1/2}}{(Q_0+iy^*)^2}\right|$.
- **Issue**: Direct computation gives
  $n_1 = -\frac{3i\sqrt{\pi}}{4\sqrt{2}}$, $n_2 = -i\sqrt{2\pi}$,
  $n_3 = -\frac{9i\sqrt{\pi}}{4\sqrt{2}}$, and $n_4 = \frac{\sqrt{\pi}}{2}(1-i)$, so
  $\operatorname{Im}(n_1 + n_2 y^* + n_3 {y^*}^2) < 0$ for all $y^* > 0$ and
  $\operatorname{Im}(n_4) = -\sqrt{\pi}/2 < 0$. Hence the un-modulused right-hand sides are
  strictly non-real complex numbers (with strictly negative imaginary part for $\omega, Q_0 > 0$)
  and cannot equal the non-negative real quantity $|E_{\rm rel}^{\rm c}|$.
- **Formal verification**:
  - Counterexamples: [`erratum_E_rel_c_missing_modulus`](Papers/arxiv_0908_3416/ConstCoeffModel.lean) and the genuine
    curved-source carrier disproof
    [`constCurved_erratum_E_rel_c_missing_modulus`](Papers/arxiv_0908_3416/ConstCoeffCurvedModel.lean).
  - Corrected asymptotics with norms: [`constRelError_circle_small_Q0`](Papers/arxiv_0908_3416/ConstCoeffModel.lean),
    [`constRelError_circle_large_Q0`](Papers/arxiv_0908_3416/ConstCoeffModel.lean), and
    [`constCurved_relError`](Papers/arxiv_0908_3416/ConstCoeffCurvedModel.lean).

---

### Minor Notation & Presentation Clarifications

1. **Missing modulus bars in `(A2)` (line 544)**: The text writes
   $\partial_x^{p_1}\partial_s^{p_2}\phi(x, s) \le C(1 + |x - X(s)|^{\bar{p}})$ without $|\cdot|$
   for the complex-valued phase $\phi$. Formalized faithfully using the norm
   `‖iteratedFDeriv ℝ j ϕ (x, s)‖ ≤ C * (1 + |x - X s| ^ pbar)` in [`AssumpA2`](Papers/arxiv_0908_3416/Setup.lean).
2. **Implicit uniform boundedness of higher $X$-derivatives in `(A1)` (lines 539, 1260)**:
   Assumption `(A1)` states $\mathbf{X}(t, s) \in C^{p+1}$, and the discretization proof (line 1260)
   uses uniform boundedness of derivatives of $m'(x+\eta z)$ up to order $p$ uniformly in $x$,
   which requires uniform bounds on $X^{(j)}$ for $1 \le j \le p + 1$ (since $0 < c_0 \le X' \le c_1$
   only bounds $j = 1$). Explicitly included in [`AssumpA1`](Papers/arxiv_0908_3416/Setup.lean).
3. **Cutoff width variable typo in Eq. (29) (line 804) and stray bar (line 885)**:
   Line 804 prints $|z| \le \alpha / w$ instead of $\alpha / \eta$ (stale symbol $w$ for beam
   width $\eta$), and line 885 prints $|\eta z|^{q+3}|$ with an extraneous vertical bar.
4. **Implicit bound $\omega^{1/2}\eta(x) \le c_0^{-1/2}$ (line 1310)**: In the final estimate
   $|E^D| = \omega^{1/2} h |\sum_{k\neq 0} \hat{f}(k)| \le C' \omega^{1/2} \eta (h/\eta)^p$,
   removing $\omega^{1/2}\eta$ into $C'$ for Eq. (23) (Theorem 1, line 599) relies
   on $\omega^{1/2}\eta(x) = (\operatorname{Im}\phi_{xx}(x, m(x)))^{-1/2} \le c_0^{-1/2}$ from `(A4)`.
   Explicitly proved in [`th_e2`](Papers/arxiv_0908_3416/DiscretizationError.lean).
5. **Section 5 minor notation**: Lines 1418–1422 write $\frac{d}{ds}\theta(y^*)$ to mean
   $\theta_0'(0) = y_0''(0)$ along the constant-coefficient ray $\theta(t, s) \equiv \theta_0(s)$,
   and line 1505 prints `y*\gg 1` missing the braces around `*` (`{y^*} \gg 1`).

## Source & Attribution

- **Title**: *Taylor Expansion and Discretization Errors in Gaussian Beam Superposition*
- **Author(s)**: Mohammad Motamed, Olof Runborg
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Dedication and Certification.
- **Source**: https://arxiv.org/abs/0908.3416 (`arXiv:0908.3416v2`, submitted 2010-02-04); arXiv math.NA (2010)
- **Source Paper License**: Creative Commons Public Domain Dedication and Certification (https://creativecommons.org/licenses/publicdomain/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/licenses/publicdomain/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled mathematical statements in `gb_arXiv2.tex` (Sections 2–5) are formalized inside `namespace Papers.arxiv_0908_3416` under standard Lean axioms, building on canonical `Mathlib` and `TauCeti` (Sobolev spaces $W^{p,1}(\mathbb{R})$ and smooth inverse function theorem) carriers:

- **Gaussian beam superposition & assumptions (§2–§3)**: WKBJ Helmholtz residual (`wkbj_helmholtz_residual`), ray tracing ODEs (`rayeqs2_implies_rayeqs`, `rayeqs_norm_p_const`), dynamic ray tracing matrix and Popov's non-degeneracy invariant (`popov_invariant_and_nondegenerate`), plane-wave Gaussian superposition via Poisson summation (`hill_planewave_error_bound`), central-ray orthogonality (`phiy0_of_orthog`), standing assumptions `(A1)`–`(A5)`, and a concrete non-degenerate witness (`intendedDomain_witness`).
- **Taylor expansion error (§4.1)**: exponential composition lemma (`lemCompo`), complex Gaussian moments (`gaussianMoment`), residual estimates (`aux_k0`), cutoff integral reduction (`est1`), whole-line extension (`est1_univ`), single-term asymptotic expansion (`barTaylorError_asymptotic`), WKBJ decomposition (`taylorError_eq_sum_barTaylorError`), parity invariance $q^*(2k+1) = q^*(2k)$ (`qStar_two_mul_add_one`), and $O(\omega^{-q^*/2})$ bound (`th_e1_asymptotic`, `th_e1`).
- **Discretization error (§4.2)**: $W^{p,1}$ non-stationary phase lemma (`lem3`) adapted via weak Sobolev integration by parts, uniform derivative estimates (`aux_k`), scaled Poisson summation, and $O((h/\eta)^p)$ bound (`th_e2`).
- **Main Theorem (§3.2)**: unified superposition bound (`main_thm`), Remark 1 first-order specialization (`main_thm_firstOrder`), Remark 2 even/odd parity equivalence (`main_thm_even_odd_rate`), and joint non-vacuity (`main_thm_intendedDomain_nonvacuous`).
- **Constant-coefficient case, ray-centered PDEs, curved-source carrier & formalization notes (§5)**: straight-line rays, ray-centered eikonal/transport PDE-to-ODE derivation and $O(n^5)/O(n^3)$ residuals (`rayCentered_pde_implies_taylor_odes`, `rayCenteredApprox_jets_zero_iff_odes`, `rayCenteredSol_pde_residuals`), ray-centered-to-receiver `(x, s)` coordinate transformation and central-ray jet derivation (`rayCentered_coeffA1`–`rayCentered_cStar`), closed-form Taylor error coefficients (`constCoeff_line_e12_add_e22`, `constCoeffCStar_line`), curved-source small- and large-$Q_0$ asymptotics (`constCoeff_circle_tendsto_zero`, `constCoeff_circle_tendsto_atTop`), relative errors and optimal beam width at $Q_0 = y^*$ (`constRelError_line`, `constRelError_circle_small_Q0`, `constRelError_circle_large_Q0`, `constCoeffBeamWidth_min_at_yStar`, `constRelError_line_at_yStar`, `constRelError_circle_at_yStar_tendsto`), genuine straight-line (`constLineAmp`, `constLinePhase`) and globally valid curved-source (`constCurvedY0`, `constCurvedPhase`, `constCurvedAmp`, `constCurved_intendedDomain_witness`, `constCurved_main_thm_nonvacuous`) carriers, and formal counterexamples to the three substantive source discrepancies documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_0908_3416`](Papers/arxiv_0908_3416/) | Public umbrella re-exporting all 16 paper modules |
| [`Prelims.lean`](Papers/arxiv_0908_3416/Prelims.lean) | Taylor integral remainder, global 1D inverse regularity, planar partial derivatives, `lemCompo`, Gaussian moments |
| [`NonStationaryPhase.lean`](Papers/arxiv_0908_3416/NonStationaryPhase.lean) | Weak $W^{p,1}$ integration by parts, `lem3`, scaled Poisson summation |
| [`Setup.lean`](Papers/arxiv_0908_3416/Setup.lean) | Ray tracing, Popov invariant, `(A1)`–`(A5)`, `intendedDomain_witness` |
| [`TaylorDefs.lean`](Papers/arxiv_0908_3416/TaylorDefs.lean) | Central-ray Taylor coefficients, approximants, residuals, `barTaylorError`, `cBar`, `cStar` |
| [`TaylorBounds.lean`](Papers/arxiv_0908_3416/TaylorBounds.lean) | Central-ray identities, uniform bounds, $\omega$-factorization of $\bar{C}, C^*$ |
| [`TaylorResiduals.lean`](Papers/arxiv_0908_3416/TaylorResiduals.lean) | Residual bounds `aux_k0` and Gaussian phase decay |
| [`DiscretizationError.lean`](Papers/arxiv_0908_3416/DiscretizationError.lean) | Uniform derivative estimates `aux_k` and discretization error theorem `th_e2` |
| [`TaylorReduction.lean`](Papers/arxiv_0908_3416/TaylorReduction.lean) | Cutoff change-of-variables reduction `est1` |
| [`TaylorAsymptotic.lean`](Papers/arxiv_0908_3416/TaylorAsymptotic.lean) | Whole-line reduction `est1_univ` and `barTaylorError_asymptotic` |
| [`TaylorError.lean`](Papers/arxiv_0908_3416/TaylorError.lean) | Full WKBJ decomposition, `qStar_two_mul_add_one`, `th_e1_asymptotic`, `th_e1` |
| [`ConstCoeff.lean`](Papers/arxiv_0908_3416/ConstCoeff.lean) | Section 5 rays, ray-centered ODEs, closed-form coefficients, small-/large-$Q_0$ limits |
| [`ConstCoeffODE.lean`](Papers/arxiv_0908_3416/ConstCoeffODE.lean) | Ray-centered eikonal/transport PDE-to-ODE derivation and $O(n^5)/O(n^3)$ residuals |
| [`ConstCoeffCurved.lean`](Papers/arxiv_0908_3416/ConstCoeffCurved.lean) | Ray-centered `(t, n)` to receiver `(x, s)` coordinate transformation and jet derivation |
| [`ConstCoeffModel.lean`](Papers/arxiv_0908_3416/ConstCoeffModel.lean) | Relative errors, minimal width at $Q_0 = y^*$, straight-line carrier, and formalization notes |
| [`ConstCoeffCurvedModel.lean`](Papers/arxiv_0908_3416/ConstCoeffCurvedModel.lean) | Globally valid curved-source model, error bridges, formalization notes, and `main_thm` witness |
| [`MainTheorem.lean`](Papers/arxiv_0908_3416/MainTheorem.lean) | Unified `main_thm`, Remarks 1–2, and `main_thm_intendedDomain_nonvacuous` |
