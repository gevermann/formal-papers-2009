# Bounds for the Relative $n$-th Nilpotency Degree in Compact Groups

Lean 4 formalization of Rashid Rezaei and Francesco G. Russo, *"Bounds for the relative n-th nilpotency degree in compact groups"* (`arXiv:0910.4716v4`, `main.tex`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies found while formalizing Rashid Rezaei and Francesco G. Russo, *"Bounds for the relative n-th nilpotency degree in compact groups"* (`arXiv:0910.4716v4`, `main.tex`) under standard Lean axioms.

### 1. Theorem 4.3 (iii) at $n = 1$

- **Source location**: `main.tex`, Section 4, Theorem 4.3 (iii) (lines 514–522; proof lines 533–538).
- **Compiled statement**: Assuming $H$ is a proper closed subgroup of a nonabelian compact group $G$, $n \ge 1$, $K = Z(G) \cap H$, $H \not\le Z(G)$, and "$H/K$ is a nonnilpotent group of class at most $n - 1$" (applied in the proof as "not nilpotent of class at most $n - 1$"), the theorem claims
  $$d^{(n)}(H, G) \le \frac{2^{n+2} - 3}{2^{n+2}}.$$
- **Note**: At $n = 1$, the bound evaluates to $\frac{2^{1+2} - 3}{2^{1+2}} = \frac{5}{8}$, and the proof (lines 533–538) applies Corollary 4.1 to $H/K$ at $n - 1 = 0$ to write $d^{(n-1)}(H/K) \le \frac{2^{n+1}-3}{2^{n+1}}$. However, Corollary 4.1 only holds for degree $\ge 1$, and a group is nilpotent of class at most $0$ if and only if it is trivial. Thus whenever $H$ is a proper closed **abelian** subgroup with $H \not\le Z(G)$, the quotient $H/K$ is nontrivial (hence not nilpotent of class $\le 0$), yet Corollary 2.8 (ii) gives the sharp upper bound $\frac{3}{4}$ rather than $\frac{5}{8}$.
- **Compiling counterexamples** (`Papers/arxiv-0910.4716/WeakenedBounds.lean`, proved under standard Lean axioms):
  - `dihedralFour_zpowers_r_counterexample_thm43_iii`: on the finite nonabelian compact Hausdorff group $G = D_4$ with $H = \langle r \rangle$, all standing hypotheses hold ($H \ne G$, $H$ is closed, $H \not\le Z(D_4)$, and $Z_0(H/K) \ne H/K$), yet $d^{(1)}(H, D_4) = \frac{3}{4} > \frac{5}{8}$.
  - `dihedralThree_zpowers_sr_counterexample_thm43_iii`: on the trivial-center group $G = D_3$ with $H = \langle sr \rangle$, all standing hypotheses hold, yet $d^{(1)}(H, D_3) = \frac{2}{3} > \frac{5}{8}$.
  - `circle_prod_dihedralFour_counterexample_thm43_iii`: on the infinite nonabelian compact Hausdorff group $G = \mathbb{T} \times D_4$ with $H = \mathbb{T} \times \langle r \rangle$, all standing hypotheses hold, yet $d^{(1)}(H, G) = \frac{3}{4} > \frac{5}{8}$.
- **Verified repairs** (`Papers/arxiv-0910.4716/WeakenedBounds.lean`):
  - `relNilpotencyDegree_le_of_quotient_upperCentralSeries_ne_top`: holds as stated for all $2 \le n$ when $Z_{n-1}(H/K) \ne H/K$.
  - `relNilpotencyDegree_le_of_not_isMulCommutative_or_quotient`: holds for all $1 \le n$ by requiring $H$ to be noncommutative when $n = 1$ (matching Corollary 2.8 (iii)) and $Z_{n-1}(H/K) \ne H/K$ when $2 \le n$.
  - `relNilpotencyDegree_le_of_not_isNilpotent_quotient`: holds for all $1 \le n$ when $H/K$ is genuinely nonnilpotent (`¬ Group.IsNilpotent (H ⧸ K)`), witnessed on the infinite group $\mathbb{T} \times D_3 \times D_3$ by `circle_prod_dihedralThree_thm43_iii_witness`.

### 2. Corollary 4.2 Proof Step $\mu_G(Z(G)) = 0$

- **Source location**: `main.tex`, Section 4, Corollary 4.2 proof (lines 506–509).
- **Note**: In proving $d^{(n)}(G) \le \frac{2^n - 1}{2^n}$ for a nontrivial compact group $G$ with trivial center, line 507 asserts: *"In particular $\mu_G(Z(G)) = 0$ so Theorem 2.7 (i) implies $d(G) \le \frac{1}{2}$."* This holds whenever $G$ is infinite, since $|G : Z(G)| = |G| = \infty$. However, for finite nontrivial groups with trivial center, $\mu_G(Z(G)) = 1/|G| > 0$, so Theorem 2.7 (i) alone yields $\frac{1}{2} + \frac{1}{2|G|} > \frac{1}{2}$.
- **Compiling witness** (`Papers/arxiv-0910.4716/WeakenedBounds.lean`):
  - `dihedralThree_center_measure_ne_zero`: verifies that $G = D_3$ is nontrivial and compact Hausdorff with $Z(D_3) = \bot$, yet $\mu_{D_3}(Z(D_3)) = \frac{1}{6} \ne 0$, while $d(D_3) = \frac{1}{2}$.
- **Resolution**: Corollary 4.2 itself remains valid for all nontrivial compact Hausdorff groups with trivial center (`commutativityDegree_le_half_of_nontrivial_of_center_eq_bot`, `nilpotencyDegree_le_of_nontrivial_of_center_eq_bot`): when $G$ is infinite, $\mu_G(Z(G)) = 0$ applies; when $G$ is finite of even order, $2 k(G) \le |G| + |Z(G)| = |G| + 1$ forces $2 k(G) \le |G|$; and when $G$ is finite of odd order, $G$ is nonabelian and satisfies $d(G) \le \frac{11}{27} < \frac{1}{2}$.

### 3. Corollary 2.8 (ii) Intermediate Estimate $\mu_H(K) \le \frac{1}{4}$

- **Source location**: `main.tex`, Section 2, Corollary 2.8 (ii) proof (lines 302–305).
- **Note**: For a closed abelian subgroup $H$ with $H \not\le Z(G)$ and $K = H \cap Z(G)$, lines 303–305 state *"we have $\mu_H(K) \le \frac{1}{4}$. Theorem 2.5 (ii) [Theorem 2.7 (ii)] implies $d(H, G) \le \frac{1}{2} + \frac{1}{2}(\frac{1}{4}) = \frac{3}{4}$."* Both the bound $\mu_H(K) \le \frac{1}{4}$ and the evaluation $\frac{1}{2} + \frac{1}{2}(\frac{1}{4}) = \frac{3}{4}$ (which equals $\frac{5}{8}$) are incorrect: $|H : K| \ge 2$ only guarantees $\mu_H(K) \le \frac{1}{2}$, which via Theorem 2.7 (ii) gives $\frac{1}{2} + \frac{1}{2}(\frac{1}{2}) = \frac{3}{4}$.
- **Compiling witness** (`Papers/arxiv-0910.4716/WeakenedBounds.lean`):
  - `dihedralFour_zpowers_r_cor28_proof_witness`: on $G = D_4$ with $H = \langle r \rangle$, $H$ is closed and abelian with $H \not\le Z(D_4)$, yet $\mu_H(Z(D_4) \cap H) = \frac{1}{2} > \frac{1}{4}$, attaining $d(H, D_4) = \frac{3}{4}$.
- **Resolution**: Replacing $\frac{1}{4}$ with $\frac{1}{2}$ makes the proof valid and keeps Corollary 2.8 (ii) sharp (`relCommutativityDegree_le_three_fourths_of_not_le_center`).

## Source & Attribution

- **Title**: *Bounds for the relative n-th nilpotency degree in compact groups*
- **Author(s)**: Rashid Rezaei, Francesco G. Russo
- **Copyright**: Copyright © 2009 Rashid Rezaei, Francesco G. Russo (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0910.4716 (`arXiv:0910.4716v4`); DOI: https://doi.org/10.1142/S1793557111000411; Asian-European Journal of Mathematics, Vol. 4, No. 3 (2011), 495-506
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, repair, counterexample, and infinite non-vacuity witness in `Papers.arxiv_0910_4716` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no conjectural hypotheses.

All results in Sections 1–4 of `arXiv:0910.4716v4` are formalized faithfully on canonical compact topological group carriers (`[Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]`, adding `[T2Space G]` where Hewitt–Ross Hausdorff hypotheses enter for closedness of centralizers, upper central series, and quotients). Discrepancies uncovered during formalization—specifically the failure of Theorem 4.3 (iii) at $n = 1$ (with compiling counterexamples and adjusted formulations) and two intermediate proof-step slips in Corollary 2.8 (ii) and Corollary 4.2—are documented in `## Formalization Notes`.

## Mathematical Design Notes

- **Canonical Borel Haar probability measure (`MeasureTheory.borelHaar`)**: Rather than assuming `[SecondCountableTopology G]` to force `borel (A × B) = (borel A).prod (borel B)` or `borel (G ⧸ N) = Quotient.measurableSpace`, normalized Haar probability measures on `G`, closed subgroups `H ≤ G`, product spaces `H × G`, finite powers `(Fin n → H) × G`, and compact quotients `G ⧸ N` are packaged on `(·, borel ·)` in `PaperLib/MeasureTheory/Group/CompactQuotient.lean`, with full Radon Fubini and Weil quotient disintegration formulas.
- **Guard against totalized Lean defaults**:
  - Subgroup index $|G : H| \in \mathbb{N} \cup \{\infty\}$ is represented via `ENat.card (G ⧸ H)` rather than `Subgroup.index` (which defaults to `0` on infinite-index subgroups).
  - Nilpotency of class at most $n$ is represented via `Subgroup.upperCentralSeries G n = ⊤` (proved equivalent to `Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ n`, avoiding the totalized `Group.nilpotencyClass = 0` value on non-nilpotent groups).
- **Namespace isolation**: All paper-specific declarations reside inside `namespace Papers.arxiv_0910_4716`.

## Module Map

### Paper Modules (`Papers/arxiv-0910.4716/`)

- `Papers/arxiv-0910.4716.lean`: top-level public export importing all four submodules.
- `Papers/arxiv-0910.4716/Defs.lean`: definitions of `commutativityDegree`, `nilpotencyDegree`, `relCommutativityDegree`, and `relNilpotencyDegree`; finite counting bridges; continuity/closedness/compactness of commutator loci; Fubini centralizer integral formulas (Lemma 2.1); closed-subgroup index–volume relations (Lemmas 2.2–2.3).
- `Papers/arxiv-0910.4716/RelativeCommutativity.lean`: Section 2 rigidity and relative commutativity bounds (Theorem 2.4, Lemma 2.5, Theorem 2.6, Theorem 2.7, Gustafson's $5/8$ compact theorem, Corollaries 2.8–2.9, Lemma 2.10, and Theorem 2.11).
- `Papers/arxiv-0910.4716/NilpotencyDegree.lean`: Section 3 relative $n$-th nilpotency degree bounds, monotonicity in $n$, upper central series bounds, quotient monotonicity, commutator-disjoint invariance, and product formulas (Theorems 3.1, 3.2, 3.4, 3.5; Corollaries 3.3, 3.6; `Circle × DihedralGroup 4` witness).
- `Papers/arxiv-0910.4716/WeakenedBounds.lean`: Section 4 upper central series bounds for non-nilpotent and trivial-center compact groups (Corollaries 4.1–4.2), Theorem 4.3 (i)–(iii), adjusted formulations and compiling counterexamples for Theorem 4.3 (iii) at $n = 1$, witnesses for Corollary 2.8 (ii) and Corollary 4.2 proof remarks, and infinite non-vacuity witnesses (`ℕ → DihedralGroup 3`, `Circle × DihedralGroup 8`, `Circle × DihedralGroup 3 × DihedralGroup 3`).
- `## Formalization Notes`: statement and proof discrepancies in `arXiv:0910.4716v4`, compiling counterexamples, and verified repairs.

### Shared Library Dependencies (`PaperLib/`)

- `PaperLib/MeasureTheory/Group/CompactQuotient.lean`: `MeasureTheory.borelHaar`, subgroup index–volume formulas, surjective homomorphism pushforward, Radon Fubini disintegration on products and `Fin n → A`, and Weil's quotient disintegration along compact normal subgroups.
- `PaperLib/GroupTheory/Commutator/RelativeProbability.lean`: left-normed iterated commutators and finite relative commuting probabilities.
- `PaperLib/GroupTheory/Commutator/CommutingProbability.lean`: finite commuting probability, class-equation bound, and odd-order $11/27$ bound.
- `PaperLib/GroupTheory/PGroup/ElemAbelian.lean`: elementary abelian subgroups `Subgroup.IsElemAbelian` and rank `Subgroup.elemAbelianRank`.

## Source Correspondence

| Source Result (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1 (`L99–L133`): degrees $d(G)$, $d^{(n)}(G)$, $d(H, G)$, $d^{(n)}(H, G)$ | `commutativityDegree`, `nilpotencyDegree`, `relCommutativityDegree`, `relNilpotencyDegree`, `nilpotencyDegree_eq_ncard_div`, `relNilpotencyDegree_eq_multRelCommProb`, `commutativityDegree_eq_commProb` |
| Lemma 2.1 (`L143–L163`) | `relNilpotencyDegree_succ_eq_integral_centralizer`, `relNilpotencyDegree_succ_eq_iteratedIntegral_centralizer`, `relCommutativityDegree_eq_integral_centralizer_left`, `relCommutativityDegree_eq_integral_centralizer_right`, `commutativityDegree_eq_integral_centralizer`, `nilpotencyDegree_succ_eq_iteratedIntegral_centralizer` |
| Lemmas 2.2–2.3 (`L169–L196`) | `closedSubgroup_measure_eq_inv_of_index_eq`, `closedSubgroup_measure_eq_zero_of_infinite_index`, `closedSubgroup_measure_le_inv_of_le_index`, `inv_le_closedSubgroup_measure_of_index_le`, `closedSubgroup_index_eq_iff_measure_eq_inv` |
| Theorem 2.4 (`L204–L234`) | `isCyclic_and_card_quotient_eq_two_of_relCommutativityDegree_eq_three_fourths`, `card_quotient_eq_four_and_not_isCyclic_of_relCommutativityDegree_eq_five_eighths`, `isElemAbelian_two_rank_two_of_relCommutativityDegree_eq_five_eighths` |
| Lemma 2.5 (`L241–L248`) & Theorem 2.6 (`L251–L261`) | `centralizer_measure_le_subgroup`, `commutativityDegree_le_relCommutativityDegree`, `relCommutativityDegree_le_commutativityDegree_subgroup`, `commutativityDegree_le_rel_and_le_subgroup` |
| Theorem 2.7 (`L263–L284`) & Gustafson `5/8` (Gustafson 1973) | `commutativityDegree_le_half_add_half_center`, `relCommutativityDegree_le_half_add_half_inf_center`, `commutativityDegree_le_five_eighths_of_not_isMulCommutative` |
| Corollary 2.8 (`L291–L308`) | `relCommutativityDegree_eq_one_of_le_center`, `relCommutativityDegree_le_three_fourths_of_not_le_center`, `relCommutativityDegree_le_five_eighths_of_not_isMulCommutative` (and proof witness `dihedralFour_zpowers_r_cor28_proof_witness`) |
| Corollary 2.9 (`L313–L324`) | `relCommutativityDegree_le_of_le`, `relCommutativityDegree_le_subgroupOf`, `relCommutativityDegree_antitone_chain` |
| Lemma 2.10 (`L330–L333`) & Theorem 2.11 (`L338–L373`) | `centralizer_inf_map_quotientMk_le`, `centralizer_inf_map_quotientMk_eq_of_inf_commutator_eq_bot`, `relCommutativityDegree_le_quotient_mul`, `relCommutativityDegree_eq_quotient_mul_of_inf_commutator_eq_bot` |
| Theorem 3.1 (`L382–L393`) & monotonicity (`L395–L397`) | `relNilpotencyDegree_le_nilpotencyDegree_subgroup`, `relNilpotencyDegree_le_succ`, `relNilpotencyDegree_mono`, `nilpotencyDegree_le_succ`, `nilpotencyDegree_mono` |
| Theorem 3.2 (`L403–L417`), Corollary 3.3 (`L426–L431`), Theorem 3.4 (`L435–L443`) | `relNilpotencyDegree_succ_le_half_add_quotient`, `nilpotencyDegree_succ_le_half_add_quotient_center`, `nilpotencyDegree_succ_le_quotient_upperCentralSeries`, `circle_prod_dihedralFour_upperCentralSeries_bound` |
| Theorem 3.5 (`L451–L473`) & Corollary 3.6 (`L477–L482`) | `relNilpotencyDegree_le_quotient`, `relNilpotencyDegree_eq_quotient_of_inf_iteratedCommutator_eq_bot`, `nilpotencyDegree_le_quotient` |
| Corollary 4.1 (`L490–L497`) | `nilpotencyDegree_le_of_upperCentralSeries_ne_top`, `nilpotencyDegree_le_of_not_nilpotent_class_le` |
| Corollary 4.2 (`L502–L509`) | `commutativityDegree_le_half_of_nontrivial_of_center_eq_bot`, `nilpotencyDegree_le_of_nontrivial_of_center_eq_bot`, `dihedralThree_center_measure_ne_zero`, `pi_nat_dihedralThree_cor42_witness` |
| Theorem 4.3 (i)–(ii) (`L517–L519`, `L525–L531`) | `relNilpotencyDegree_eq_one_of_le_upperCentralSeries`, `relNilpotencyDegree_eq_one_of_quotient_upperCentralSeries_eq_top`, `circle_prod_dihedralEight_thm43_ii_witness` |
| Theorem 4.3 (iii) (`L520–L522`, `L533–L538`, repaired) | `relNilpotencyDegree_le_of_quotient_upperCentralSeries_ne_top`, `relNilpotencyDegree_le_of_not_isMulCommutative_or_quotient`, `relNilpotencyDegree_le_of_not_isNilpotent_quotient`, `dihedralFour_zpowers_r_counterexample_thm43_iii`, `dihedralThree_zpowers_sr_counterexample_thm43_iii`, `circle_prod_dihedralFour_counterexample_thm43_iii`, `circle_prod_dihedralThree_thm43_iii_witness` |
