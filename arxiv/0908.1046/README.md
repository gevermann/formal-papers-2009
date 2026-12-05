# Pairing and Quantum Double of Finite Hopf C*-Algebras

## Source & Attribution

- **Title**: *Pairing and Quantum Double of Finite Hopf C*-Algebras*
- **Author(s)**: Ming Liu, Li Ning Jiang, Guo Sheng Zhang
- **Copyright**: Copyright © 2009 Ming Liu, Li Ning Jiang, Guo Sheng Zhang (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0908.1046 (`arXiv:0908.1046v1`); arXiv math.QA (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, remarks, and examples in Sections 1–3 of `arXiv:0908.1046v1` (`main.tex`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

All declarations live in `namespace Papers.arxiv_0908_1046` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`HopfAlgebra ℂ`, `CStarAlgebra`, `TauCeti.StarCoalgebra`, `TauCeti.StarPositiveFunctional`, `TauCeti.ConvolutionDual`, `Bialgebra.tensorPairing`, `Coalgebra.Coop`, `HopfAlgebra.TwoCocycle` / `CocycleDeform`, and `HopfAlgebra.finiteHaarState` / `HopfAlgebra.IsKacAntipode` from `PaperLib.Analysis.CStarAlgebra.FiniteHopfHaar`).

Four statement discrepancies in Section 3 of `arXiv:0908.1046v1` (the mutual-action formula on line 258 of Definition 3.1, the coproduct and antipode formulas before Theorem 3.6 on lines 380–385, and the $C^*$-norm / pure-generator norm multiplicativity formulas in the proof of Theorem 3.8 and Remark 3.9 on lines 473–474 and 479–480) are repaired in the main theorems and accompanied by compiling genuine-carrier counterexamples; see `## Formalization Notes` below.

## Module Map

- [`Papers/arxiv_0908_1046.lean`](Papers/arxiv_0908_1046/): Top-level umbrella importing all modules below.
- [`Papers/arxiv_0908_1046/HopfStarAlgebra.lean`](Papers/arxiv_0908_1046/HopfStarAlgebra.lean): Section 1 (Definition 1.1, involutive antipode $S^2 = \mathrm{id}$, unique faithful invariant Haar state) and finite-dimensional GNS $C^*$-algebra structures on `TauCeti.ConvolutionDual ℂ H` and `MonoidAlgebra ℂ G` with non-commutative / non-cocommutative benchmarks on $S_3$.
- [`Papers/arxiv_0908_1046/Pairing.lean`](Papers/arxiv_0908_1046/Pairing.lean): Section 2 (Definitions 2.1–2.2, mutual actions $\mu_{A,B}^{l,r}$ and $\mu_{B,A}^{l,r}$, Proposition 2.3, Lemma 2.4, Proposition 2.5, Remark 2.6(1)).
- [`Papers/arxiv_0908_1046/PairingDual.lean`](Papers/arxiv_0908_1046/PairingDual.lean): Section 2 Remark 2.6(2) (Hopf–Galois adjointness and redundancy of the unit-counit and antipode axioms under non-degeneracy) and canonical evaluation pairing on `TauCeti.ConvolutionDual ℂ H`.
- [`Papers/arxiv_0908_1046/QuantumDouble.lean`](Papers/arxiv_0908_1046/QuantumDouble.lean): Section 3 Part 1 (Definition 3.1 via Doi–Takeuchi $2$-cocycle deformation of $A \otimes B^{\mathrm{cop}}$, Proposition 3.2, involution $*_D$, Lemmas 3.3–3.4, Proposition 3.5, structure maps $\Delta_D, \varepsilon_D, S_D$, Theorem 3.6).
- [`Papers/arxiv_0908_1046/QuantumDoubleCStar.lean`](Papers/arxiv_0908_1046/QuantumDoubleCStar.lean): Section 3 Part 2 (Lemma 3.7 faithful product integral $\theta = \varphi_A \otimes \varphi_B$, Theorem 3.8 GNS $C^*$-algebra structure, Remark 3.9 Haar invariance, isometric factor embeddings $i_A, i_B$, sharp $C^*$-norm submultiplicativity, and $L^2(\theta)$-norm multiplicativity).
- [`Papers/arxiv_0908_1046/DrinfeldDouble.lean`](Papers/arxiv_0908_1046/DrinfeldDouble.lean): Section 3 Example 3.10 (Drinfeld's quantum double $D(H) = D(H, H')$, group-algebra multiplication laws in $D(\mathbb{C}[G])$, and $36$-dimensional non-commutative, non-cocommutative benchmark on $D(\mathbb{C}[S_3])$).
- [`Papers/arxiv_0908_1046/ErrataHopfCounterexamples.lean`](Papers/arxiv_0908_1046/ErrataHopfCounterexamples.lean): Genuine-carrier counterexamples on $(\mathbb{C}[S_3], (\mathbb{C}[S_3])^*)$ for Definition 3.1 line 258 and the printed antipode in Theorem 3.6.
- [`Papers/arxiv_0908_1046/ErrataCounterexamples.lean`](Papers/arxiv_0908_1046/ErrataCounterexamples.lean): Genuine-carrier counterexamples on $(D(\mathbb{C}[S_3]), D(\mathbb{C}[S_3])^*)$ and $D(\mathbb{C}[S_3])$ for the unflipped coproduct in Theorem 3.6 and the norm claims in Theorem 3.8 / Remark 3.9.
- [`PaperLib/Analysis/CStarAlgebra/FiniteHopfHaar.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CStarAlgebra/FiniteHopfHaar.lean): Supporting library module proving Van Daele's (1997) existence and uniqueness of the faithful Haar state, $S^2 = \mathrm{id}$, and tensor products of positive $*$-functionals on finite Hopf $C^*$-algebras.

## Source Correspondence (`arXiv:0908.1046v1`)

| Source item (`main.tex`) | Main Lean declarations (`namespace Papers.arxiv_0908_1046`) |
| :--- | :--- |
| Definition 1.1 (L85–99) | `comulStarAlgHom`, `counitStarAlgHom`, `hopfStarAlgebra_axioms`, `ofStarAxioms`, `exists_hopfAlgebra_starCoalgebra_iff` |
| Finite Hopf $C^*$-algebra properties (L101–107) | `antipode_comp_antipode_eq_id`, `antipode_sq_apply`, `existsUnique_haarState_and_invariance`, `eq_finiteHaarState_of_invariance` |
| Definition 2.1 (L129–141) | `IsStarPairing`, `isStarPairing_iff`, `IsStarPairing.toIsSkewPairing_coop` |
| Definition 2.2 (L143–148) | `IsNondegenerateStarPairing`, `isNondegenerateStarPairing_iff` |
| Mutual actions & Proposition 2.3 (L151–186) | `leftActAB`, `rightActAB`, `leftActBA`, `rightActBA`, `muLeftAB`, `muRightAB`, `muLeftBA`, `muRightBA`, `IsStarPairing.{left,right}Module{AB,BA}` |
| Lemma 2.4 (L188–195) | `IsStarPairing.pair_{left,right}Act{BA,AB}` |
| Proposition 2.5 (L199–210) | `rightActBA_leftActBA`, `rightActAB_leftActAB`, `IsNondegenerateStarPairing.rightAct{BA,AB}_leftAct{BA,AB}`, `IsStarPairing.smulCommClass_{BA,AB}` |
| Remark 2.6(1) (L216–222) | `IsStarPairing.pair_star_right`, `IsStarPairing.flip`, `inverseAntipode_star` |
| Remark 2.6(2) (L223–236) | `tensorPairing_galoisMapT2_eq_galoisMapT1`, `IsStarPairing.of_nondegenerate`, `IsNondegenerateStarPairing.of_nondegenerate` |
| Definition 3.1 (L251–271) | `QuantumDouble`, `mkD`, `QuantumDouble.instRing`, `QuantumDouble.instAlgebra`, `mkD_mul_mkD_eq_sum`, `mkD_mul_mkD_eq_act` *(repaired; see `## Formalization Notes`)* |
| Proposition 3.2 (L273–283) | `QuantumDouble.mul_left_eq_zero_iff`, `QuantumDouble.mul_right_eq_zero_iff`, `QuantumDouble.forall_mkD_mul_eq_zero_iff`, `QuantumDouble.forall_mul_mkD_eq_zero_iff` |
| Involution $*_D$ & Lemma 3.3 (L286–323) | `QuantumDouble.instStar`, `star_mkD`, `star_mkD_eq_sum`, `QuantumDouble.star_star` |
| Lemma 3.4 & Proposition 3.5 (L325–375) | `star_one_mkD_mul_mkD`, `QuantumDouble.star_mul`, `QuantumDouble.instStarRing`, `quantumDouble_nondegenerate_starAlgebra`, `QuantumDouble.inl`, `QuantumDouble.inr` |
| Theorem 3.6 (L376–422) | `counit_mkD`, `comul_mkD_eq_sum`, `antipode_mkD`, `antipode_mkD_eq_sum`, `QuantumDouble.instHopfAlgebra`, `QuantumDouble.instStarCoalgebra`, `quantumDouble_hopfStarAlgebra` *(repaired; see `## Formalization Notes`)* |
| Lemma 3.7 (L426–455) | `quantumDoubleFunctional`, `quantumDoublePositiveFunctional`, `nullSubmodule_quantumDoublePositiveFunctional`, `quantumDoubleHaarFunctional`, `nullSubmodule_quantumDoubleHaarFunctional` |
| Theorem 3.8 (L457–474) | `quantumDoubleHaarState`, `quantumDoubleGNSRep`, `quantumDoubleGNSRep_injective`, `QuantumDouble.instCStarAlgebra`, `QuantumDouble.norm_eq_gnsRep`, `quantumDouble_finiteHopfCStarAlgebra` *(norm formula repaired; see `## Formalization Notes`)* |
| Remark 3.9 (L476–482) | `isTwoSidedInvariantIntegral_quantumDoubleFunctional`, `QuantumDouble.isometry_inl`, `QuantumDouble.isometry_inr`, `QuantumDouble.norm_mkD_one`, `QuantumDouble.norm_one_mkD`, `QuantumDouble.norm_mkD_le`, `norm_hilbertClassMap_quantumDoubleHaarState_mkD` *(norm multiplicativity repaired; see `## Formalization Notes`)* |
| Example 3.10 (L484–491) | `DrinfeldDouble`, `DrinfeldDouble.finrank_eq`, `DrinfeldDouble.finiteHaarState_mkD`, `drinfeldDouble_finiteHopfCStarAlgebra`, `drinfeldDouble_permFin3_benchmark` |

## Formalization Notes

The following statement discrepancies were identified when formalizing Ming Liu, Li Ning Jiang, and Guo Sheng Zhang, *Pairing and Quantum Double of Finite Hopf C*-Algebras* (`arXiv:0908.1046v1`, `main.tex`) under all standing finite Hopf $C^*$-algebra and non-degenerate pairing assumptions. Each substantive discrepancy is verified by a compiling counterexample on genuine finite Hopf $C^*$-algebra carriers under standard Lean axioms, and the formalization proves the sharp repaired statements and all downstream results.

### 1. Definition 3.1 (`main.tex:258` vs. `main.tex:259–260`): Order of Sweedler indices in the mutual-action product

- **Printed statement**: Definition 3.1 (`main.tex:257–260`, `arXiv:0908.1046v1`) writes
  $$m_D((a, b)(a', b')) = \sum_{(b)} \bigl(a(b_{(3)} \triangleright a' \triangleleft S_B^{-1} b_{(1)}),\, b_{(2)} b'\bigr)$$
  on line 258, followed immediately on lines 259–260 by
  $$= \sum_{(a')(b)} (a a'_{(2)},\, b_{(2)} b') \langle a'_{(1)}, S_B^{-1}(b_{(3)}) \rangle \langle a'_{(3)}, b_{(1)} \rangle.$$
- **Discrepancy**: By the definitions of the mutual actions (`main.tex:156–157`),
  $$b_{(1)} \triangleright a' \triangleleft S_B^{-1} b_{(3)} = \sum_{(a')} a'_{(2)} \langle a'_{(1)}, S_B^{-1}(b_{(3)}) \rangle \langle a'_{(3)}, b_{(1)} \rangle,$$
  so lines 259–260 correspond to $b_{(1)} \triangleright a' \triangleleft S_B^{-1} b_{(3)}$ rather than $b_{(3)} \triangleright a' \triangleleft S_B^{-1} b_{(1)}$. Moreover, the swapped expression on line 258 disagrees with lines 259–260 and fails associativity on non-cocommutative finite Hopf $C^*$-algebras $B$.
- **Compiling counterexample**: `Papers.arxiv_0908_1046.errata_def3_1_swappedAction_discrepancy` (`Papers/arxiv_0908_1046/ErrataHopfCounterexamples.lean`) exhibits $x, y, z \in D(\mathbb{C}[S_3])$ (for the canonical non-degenerate finite Hopf $C^*$-algebra pairing between $\mathbb{C}[S_3]$ and $(\mathbb{C}[S_3])^*$) such that `swappedMul P x y ≠ x * y` and `swappedMul P (swappedMul P x y) z ≠ swappedMul P x (swappedMul P y z)`.
- **Repair**: Using the associative multiplication of lines 259–260 (`Papers.arxiv_0908_1046.mkD_mul_mkD_eq_sum`), the mutual-action identity is proved as `Papers.arxiv_0908_1046.mkD_mul_mkD_eq_act` (`Papers/arxiv_0908_1046/QuantumDouble.lean`).

### 2. Section 3, before Theorem 3.6 (`main.tex:380`): Coproduct $\Delta_D$ of $D(A, B)$

- **Printed statement**: Before Theorem 3.6 (`main.tex:380`, `arXiv:0908.1046v1`), the comultiplication on $D(A, B)$ is written as the unflipped tensor coproduct
  $$\Delta_D(a, b) = \sum_{(a)(b)} (a_{(1)}, b_{(1)}) \otimes (a_{(2)}, b_{(2)}).$$
- **Discrepancy**: With the multiplication $m_D$ from Definition 3.1 (lines 259–260), $D(A, B)$ is isomorphic as a bialgebra to the Doi–Takeuchi $2$-cocycle deformation of $A \otimes B^{\mathrm{cop}}$, so the coalgebra structure compatible with $m_D$ carries the coopposite coproduct on the second factor:
  $$\Delta_D(a, b) = \sum_{(a)(b)} (a_{(1)}, b_{(2)}) \otimes (a_{(2)}, b_{(1)}).$$
  When both $A$ and $B$ are non-cocommutative, the unflipped map fails to be an algebra homomorphism.
- **Compiling counterexample**: `Papers.arxiv_0908_1046.errata_thm3_6_unflippedComul_discrepancy` (`Papers/arxiv_0908_1046/ErrataCounterexamples.lean`) on the canonical non-degenerate finite Hopf $C^*$-algebra pairing $(D(\mathbb{C}[S_3]), D(\mathbb{C}[S_3])^*)$ exhibits $x, y \in D(D(\mathbb{C}[S_3]))$ such that `unflippedComul Q (x * y) ≠ unflippedComul Q x * unflippedComul Q y`.
- **Repair**: The coopposite-factor coproduct is formalized in `Papers.arxiv_0908_1046.comul_mkD_eq_sum`, `Papers.arxiv_0908_1046.QuantumDouble.instHopfAlgebra`, and `Papers.arxiv_0908_1046.quantumDouble_hopfStarAlgebra` (`Papers/arxiv_0908_1046/QuantumDouble.lean`).

### 3. Section 3, before Theorem 3.6 (`main.tex:382–383`): Sweedler expansion of the antipode $S_D$

- **Printed statement**: Before Theorem 3.6 (`main.tex:382–383`, `arXiv:0908.1046v1`), the antipode is written as
  $$S_D(a, b) = \sum_{(a)(b)} (S_A a_{(2)}, S_B b_{(2)}) \langle a_{(1)}, S_B b_{(3)} \rangle \langle a_{(3)}, b_{(1)} \rangle.$$
- **Discrepancy**: As noted in part (2) of the proof of Theorem 3.6 (`main.tex:409`), the antipode satisfies $S_D(a, b) = (1_A, S_B b)(S_A a, 1_B)$ when $S_B^2 = \mathrm{id}$ (and $(1_A, S_B^{-1} b)(S_A a, 1_B)$ for general complex Hopf $*$-algebras). Expanding this product via lines 259–260 gives
  $$S_D(a, b) = \sum_{(a)(b)} (S_A a_{(2)}, S_B^{-1} b_{(2)}) \langle a_{(1)}, b_{(3)} \rangle \langle a_{(3)}, S_B^{-1} b_{(1)} \rangle,$$
  placing the antipode factor on $b_{(1)}$ rather than $b_{(3)}$. The printed formula disagrees with $S_D$ and fails the Hopf-algebra antipode convolution axiom under both the repaired coproduct and the unflipped coproduct.
- **Compiling counterexample**: `Papers.arxiv_0908_1046.errata_thm3_6_printedAntipode_discrepancy` (`Papers/arxiv_0908_1046/ErrataHopfCounterexamples.lean`) on $(\mathbb{C}[S_3], (\mathbb{C}[S_3])^*)$ exhibits $x \in D(\mathbb{C}[S_3])$ for which `printedAntipode P x ≠ HopfAlgebra.antipode ℂ x` and `m_D ∘ (printedAntipode P ⊗ id) ∘ Δ(x) ≠ ε(x) 1` for both `Δ = Coalgebra.comul` and `Δ = unflippedComul P`.
- **Repair**: `Papers.arxiv_0908_1046.antipode_mkD`, `Papers.arxiv_0908_1046.antipode_mkD_eq_sum`, `Papers.arxiv_0908_1046.antipode_mkD_of_isKacAntipode`, and `Papers.arxiv_0908_1046.antipode_mkD_eq_sum_of_isKacAntipode` (`Papers/arxiv_0908_1046/QuantumDouble.lean`).

### 4. Theorem 3.8 proof (`main.tex:473–474`) and Remark 3.9 (`main.tex:479–480`): GNS $C^*$-norm formula and pure-generator norm multiplicativity

- **Printed statement**: At the end of the proof of Theorem 3.8 (`main.tex:473–474`, `arXiv:0908.1046v1`), the $C^*$-norm on $D(A, B)$ is written as $\|(a, b)\| = (\theta((a, b)(a, b)^*))^{1/2}$. Remark 3.9 (`main.tex:478–480`) then uses $\theta((a, b)(a, b)^*) = \varphi_A(a a^*) \varphi_B(b b^*)$ to deduce $\|(a, b)\| = \|a\|\|b\|$.
- **Discrepancy**:
  1. The $C^*$-norm induced by the faithful left-regular GNS $*$-representation $\pi : D(A, B) \to B(K)$ is the operator norm $\|d\| = \|\pi(d)\|$, whereas $(\theta(d d^*))^{1/2}$ is the $L^2(\theta)$ GNS Hilbert-space vector norm, which does not satisfy the $C^*$-identity on non-trivial finite Hopf $C^*$-algebras.
  2. For the $C^*$-norm, pure generators satisfy sharp submultiplicativity $\|(a, b)\| \le \|a\|\|b\|$, which can be strict; exact multiplicativity holds for the $L^2(\theta)$ vector norm $\|(a, b)\|_{L^2(\theta)} = \|a\|_{L^2(\varphi_A)} \|b\|_{L^2(\varphi_B)}$. The isometric embedding conclusions of Remark 3.9 ($\|(a, 1_B)\| = \|a\|$, $\|(1_A, b)\| = \|b\|$, and isometry of $i_A, i_B$) nevertheless hold unconditionally because $i_A$ and $i_B$ are injective $*$-homomorphisms between $C^*$-algebras.
- **Compiling counterexample**: `Papers.arxiv_0908_1046.errata_thm3_8_rem3_9_norm_discrepancy` (`Papers/arxiv_0908_1046/ErrataCounterexamples.lean`) on the $36$-dimensional finite Hopf $C^*$-algebra $D(\mathbb{C}[S_3])$ constructs:
  - $d = (p, 1)$ (with $p = \frac{1}{6}\sum_{g \in S_3} g$) satisfying $\|d\| = 1$ yet $\theta(d d^*) = 1/6 \ne 1 = \|d\|^2$;
  - $a = p$ and $b = \delta_{(0\,1)}$ satisfying $\|a\| = 1$, $\|b\| = 1$, and $\|(a, b)\|^2 = 1/3 < 1 = (\|a\|\|b\|)^2$.
- **Repair**: `Papers.arxiv_0908_1046.QuantumDouble.norm_eq_gnsRep`, `Papers.arxiv_0908_1046.QuantumDouble.norm_mkD_le`, `Papers.arxiv_0908_1046.QuantumDouble.isometry_inl`, `Papers.arxiv_0908_1046.QuantumDouble.isometry_inr`, `Papers.arxiv_0908_1046.quantumDoubleHaarState_star_mkD_mul_self`, and `Papers.arxiv_0908_1046.norm_hilbertClassMap_quantumDoubleHaarState_mkD` (`Papers/arxiv_0908_1046/QuantumDoubleCStar.lean`).

### Typographical Note

- **Section 2 (`main.tex:157`)**: The codomain of $\mu_{B,A}^r$ is printed as $B$ ($\mu_{B,A}^r : A \otimes B \to B$), whereas the formula $\sum_{(a)} \langle a_{(1)}, b \rangle a_{(2)}$ and Proposition 2.3 specify an action of $B$ on $A$, i.e., codomain $A$ (`Papers.arxiv_0908_1046.muRightBA` in `Papers/arxiv_0908_1046/Pairing.lean`).
