# Spectral Representation of Infimum of Bounded Quantum Observables (`arXiv:0906.1028v1`)

Complete Lean 4 formalization of Shen Jun and Wu Junde, *Spectral representation of infimum of bounded quantum observables* (`arXiv:0906.1028v1`, *J. Math. Phys.* 50, 113501, 2009), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or conjectures.

## Source & Attribution

- **Title**: *Spectral representation of infimum of bounded quantum observables*
- **Author(s)**: Shen Jun, Wu Junde
- **Copyright**: Copyright © 2009 Shen Jun, Wu Junde (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0906.1028 (`arXiv:0906.1028v1`); DOI: https://doi.org/10.1063/1.3253609; J. Math. Phys. 50, 113501, 2009
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Let $H$ be a complex Hilbert space, $S(H)$ the set of bounded self-adjoint operators on $H$, and $P(H)$ the lattice of orthogonal projections on $H$. For $A, B \in S(H)$, Gudder's logic order $A \preceq B$ holds when there exists $C \in S(H)$ with $AC = 0$ and $A + C = B$; equivalently, $P^A(\Delta) \le P^B(\Delta)$ for every Borel set $\Delta \subseteq \mathbb{R}$ with $0 \notin \Delta$.

For any nonempty family $\{A_\alpha\}_\alpha \subseteq S(H)$, define $G : \mathcal{B}(\mathbb{R}) \to P(H)$ by:
- $G(\Delta) = \bigwedge_{\gamma \in \Gamma(\Delta)} \sum_{\Delta' \in \gamma} \bigwedge_\alpha P^{A_\alpha}(\Delta')$ if $0 \notin \Delta$ (where $\Gamma(\Delta)$ is the set of finite Borel partitions of $\Delta$), and
- $G(\Delta) = I - G(\mathbb{R} \setminus \Delta)$ if $0 \in \Delta$.

The paper proves two main results:
1. **Theorem 1**: $G : \mathcal{B}(\mathbb{R}) \to P(H)$ is a spectral projection-valued measure on $(\mathbb{R}, \mathcal{B}(\mathbb{R}))$.
2. **Theorem 2**: The spectral integral $C = \int_{\mathbb{R}} \lambda \, dG(\lambda)$ is a bounded self-adjoint operator with $P^C = G$ and equals the unique Gudder logic infimum $\bigwedge_\alpha A_\alpha$ in $S(H)$.

## Module Map

### Paper Modules (`namespace Papers.arxiv_0906_1028`)

- `Papers/arxiv_0906_1028.lean`: Top-level export module.
- `Papers/arxiv_0906_1028/Defs.lean`: Loewner numerical order characterizations (`numericalOrder_iff_inner_le`, `numericalOrder_iff_inner_re_le`, `numericalOrder_iff_exists_pos_add`), Gudder logic infimum (`IsLogicInfimum`, `isLogicInfimum_iff_isGLB`), coincidence of numerical and logic orders/infima on orthogonal projections (`proj_logicLe_iff_le`, `proj_isLogicInfimum_iff_isGLB`, `proj_inf_coincide`), finite Borel partitions (`BorelPartition`), family projection infima (`infFamilyProj`), and the candidate spectral projection map (`infSpectralCandidate`).
- `Papers/arxiv_0906_1028/SpectralMeasure.lean`: **Theorem 1** — finite additivity away from `0` (`infSpectralCandidate_union_of_notMem`), general finite additivity (`infSpectralCandidate_union`), strong tail decay (`tendsto_infSpectralCandidate_iUnion_tail`), and construction of the spectral projection-valued measure `infSpectralPVM : TauCeti.ProjValMeasure ℝ H` with strong countable additivity (`infSpectralPVM_hasSum_proj`).
- `Papers/arxiv_0906_1028/Infimum.lean`: **Theorem 2** — compact spectral support (`infSpectralPVM_proj_compl_Icc_norm_eq_zero`, `infSpectralPVM_proj_compl_Icc_iInf_eq_zero`), the spectral integral `infOperator`, cutoff independence (`infOperator_eq_integral_realIdCutoff`), spectral measure recovery (`realSpectralPVM_infOperator`), the main representation theorem (`isLogicInfimum_infOperator`), existence/uniqueness and subset corollaries (`existsUnique_isLogicInfimum`, `isGLB_infOperator_gudderPartialOrder`, `existsUnique_isLogicInfimum_set`), and a concrete non-degenerate witness on `EuclideanSpace ℂ (Fin 2)` (`exists_nontrivial_infOperator_fin2`).

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/Analysis/Spectral/RealSpectralMeasure.lean`: Bridge between Loewner order, range inclusion, and `StarProjection.ProjLe` for Hilbert-space projections; arbitrary projection infima `StarProjection.projInf` and `StarProjection.projSInf`; bounded Borel real identity cutoff `ContinuousLinearMap.realIdCutoff` and spectral PVM uniqueness; and the finitely additive weak-limit PVM constructor `OperatorDilation.projValMeasureOfFiniteAdditive`.
- `PaperLib/Analysis/Spectral/GudderLogicOrder.lean`: Gudder's logic order `ContinuousLinearMap.LogicLe`, partial order `ContinuousLinearMap.gudderPartialOrder`, restriction to orthogonal projections, and Gudder's spectral characterization `ContinuousLinearMap.logicLe_iff_realSpectralPVM_le`.

## Correspondence to Compiled Source (`main.tex`)

| Paper Result (`main.tex`) | Lean Declaration |
| --- | --- |
| Section 1: Numerical order (`≤`) characterizations (`main.tex:82-88`) | `Papers.arxiv_0906_1028.numericalOrder_iff_inner_le`, `numericalOrder_iff_exists_pos_add`, `numericalOrder_iff_inner_re_le` |
| Section 1: Gudder logic order (`⪯`) & spectral characterization (`main.tex:90-100`) | `ContinuousLinearMap.LogicLe`, `ContinuousLinearMap.gudderPartialOrder`, `ContinuousLinearMap.logicLe_iff_realSpectralPVM_le` |
| Section 1: Logic infimum & projection order/infimum coincidence (`main.tex:102-114`) | `Papers.arxiv_0906_1028.IsLogicInfimum`, `proj_logicLe_iff_le`, `proj_inf_coincide` |
| Section 2: Borel partitions $\Gamma(\Delta)$ & candidate $G(\Delta)$ (`main.tex:153-179`) | `Papers.arxiv_0906_1028.BorelPartition`, `infFamilyProj`, `infSpectralCandidate` |
| **Theorem 1** (`main.tex:183-297`): $G$ is a spectral measure | `Papers.arxiv_0906_1028.infSpectralPVM`, `infSpectralPVM_proj`, `infSpectralPVM_hasSum_proj` |
| **Theorem 2** (`main.tex:301-333`): $\bigwedge_\alpha A_\alpha = \int_{\mathbb{R}} \lambda \, dG$ | `Papers.arxiv_0906_1028.infOperator`, `realSpectralPVM_infOperator`, `isLogicInfimum_infOperator`, `existsUnique_isLogicInfimum`, `existsUnique_isLogicInfimum_set` |

## Formalization Notes

- **Section 2, Theorems 1–2 (Nonempty family assumption)**: In the formalization, the family $\{A_\alpha\}_\alpha \subseteq S(H)$ (and subset $\mathcal{D} \subseteq S(H)$) is taken to be nonempty (`[Nonempty ι]` / `𝒟.Nonempty`), matching the paper's proof where a representative operator $A_\alpha$ is chosen to bound the tail projections in Theorem 1 and the spectral support radius $\|A_\alpha\|$ in Theorem 2. For any nontrivial complex Hilbert space $H \neq \{0\}$, $(S(H), \preceq)$ has no greatest element (for instance, $I$ and $2I$ admit no common upper bound under Gudder's logic order), so the empty family has no logic infimum in $S(H)$; likewise, an empty family yields $\bigwedge_\alpha P^{A_\alpha}(\Delta') = I \neq 0$, breaking disjointness of partition sums in Theorem 1.
