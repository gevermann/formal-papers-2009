# On a curious property of 3435 (`arXiv:0911.3038v1`)

Lean 4 formalization of Daan van Berkel, *On a curious property of 3435* (`arXiv:0911.3038v1`),
covering the definition of Munchausen numbers, the analytic upper bound and finiteness proof for
every base $b \ge 2$, the GAP search utilities (`next` and `munchausen`), and complete verified
classifications of all Munchausen numbers in bases $2$ through $10$ (including that $1$ and $3435$
are the only base-$10$ Munchausen numbers).

All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Source: Daan van Berkel, *On a curious property of 3435* (`arXiv:0911.3038v1`).

None.

## Source & Attribution

- **Title**: *On a curious property of 3435*
- **Author(s)**: Daan van Berkel
- **Copyright**: Copyright © 2009 Daan van Berkel (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0911.3038 (`arXiv:0911.3038v1`); arXiv math.HO (2009)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv-0911.3038.lean](Papers/arxiv_0911_3038/): Root export module re-exporting all submodules.
- [Basic.lean](Papers/arxiv_0911_3038/Basic.lean): Base-$b$ digit self-power sum `munchausenSum` ($\theta_b(n)$ with
  $0^0 = 1$ and $0 = [0]_b$), predicate `IsMunchausen`, canonical `Nat.digits` / `Nat.ofDigits`
  compatibility, and verification of $1 = 1^1$ and $3435 = 3^3 + 4^4 + 3^3 + 5^5$.
- [Bounds.lean](Papers/arxiv_0911_3038/Bounds.lean): Derivative and monotonicity of $x \mapsto x^x$ on $[\exp(-1), \infty)$
  and $x \mapsto x / \log_b x$ on $(\exp 1, \infty)$, Lemma 1 (`munchausenSum_le` on `0 < n`
  together with `munchausenSum_zero_le_pow` at `n = 0` to guard the real logarithm domain), Lemma 2
  (`gt_sub_one_pow_of_two_mul_pow_lt`), the explicit bound `n ≤ 2 * b ^ b`
  (`munchausen_le_two_mul_pow`), and finiteness (`finite_isMunchausen`, `munchausenFinset`).
- [Search.lean](Papers/arxiv_0911_3038/Search.lean): Formalized GAP utilities (`nextDigits` and `munchausenDigits` with
  `digits_succ_eq_nextDigits` and `munchausenDigits_digits`), verified casting-out-$(b-1)$
  digit-multiset pruning search, complete classifications `munchausen_base_two` through
  `munchausen_base_ten` matching Figure 1, big-endian representations
  (`figure_munchausen_representations`), base-4 palindromic symmetry (`munchausen_base_four_symm`),
  and `not_isMunchausen_20082009`.
- `## Formalization Notes`: Source discrepancy log (`None.`).

## Key Formalized Results

- `Papers.arxiv_0911_3038.isMunchausen_3435`: $3435$ is a Munchausen number in base $10$.
- `Papers.arxiv_0911_3038.munchausenSum_le` & `Papers.arxiv_0911_3038.munchausenSum_zero_le_pow`:
  $\theta_b(n) \le (\log_b n + 1)(b - 1)^{b - 1}$ for $n > 0$ and $\theta_b(0) = 1 \le (b - 1)^{b - 1}$
  for $b \ge 2$ (Lemma 1).
- `Papers.arxiv_0911_3038.gt_sub_one_pow_of_two_mul_pow_lt`: $(b - 1)^{b - 1} < n / (\log_b n + 1)$
  for $b \ge 2$ and $n > 2b^b$ (Lemma 2).
- `Papers.arxiv_0911_3038.munchausen_le_two_mul_pow` &
  `Papers.arxiv_0911_3038.finite_isMunchausen`: every Munchausen number in base $b$ satisfies
  $1 \le n \le 2b^b$, and there are only finitely many Munchausen numbers in every base $b$.
- `Papers.arxiv_0911_3038.munchausen_base_two` – `Papers.arxiv_0911_3038.munchausen_base_ten`:
  exact characterizations of all Munchausen numbers in bases $2 \le b \le 10$ (in particular,
  `IsMunchausen 10 n ↔ n = 1 ∨ n = 3435`).
