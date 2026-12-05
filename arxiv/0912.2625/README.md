# Is Ramsey's Theorem ω-Automatic? (`arXiv:0912.2625`)

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Dietrich Kuske, *"Is Ramsey's theorem
$\omega$-automatic?"* (`arXiv:0912.2625`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorem axioms.

## Overview

Kuske investigates whether Ramsey's theorem admits effective ("$\omega$-automatic") witnesses:
given an $\omega$-automatic presentation $(L, h)$ of a $(k, \ell)$-partition
$G = (V, E_1, \dots, E_\ell)$, when does there exist a large homogeneous subset $h(H) \subseteq V$
whose representing $\omega$-language $H \subseteq L$ belongs to a simple formal language class
($\omega\mathrm{REG}$, $\omega\mathrm{CF}$, $\mathrm{co}\text{-}\omega\mathrm{erCF}$,
$\mathrm{LANG}^*$, or $\omega\mathrm{LANG}$)?

This formalization proves every result in `main.tex` — including the
background results cited in the proofs (Ramsey's theorem, Sierpiński's theorem, the finite
$\omega$-semigroup characterization of $\omega$-regular languages, the Bárány–Kaiser–Rubin
uncountable equivalence dichotomy and countable automaticity theorem, and Delhommé's
characterization of automatic ordinals $\alpha < \omega^\omega$) — completely from first
principles on top of `Mathlib` and `Cslib`.

## Source-to-Lean Coverage Map

All declarations live inside `namespace Papers.arxiv_0912_2625` and are re-exported by
`Papers/arxiv_0912_2625.lean`.

| Source item (`main.tex`) | Lean declaration(s) | Module | Notes |
| :--- | :--- | :--- | :--- |
| Ramsey's Theorem (`main.tex:166-168`, `[Ram30]`) | `ramsey_theorem`, `infinite_hypergraph_ramsey` | `RamseyBasic.lean` | Proved for all `k : ℕ`, `1 ≤ ℓ` (generalizing `k, ℓ ≥ 2`). |
| Sierpiński's Theorem (`main.tex:175-178`, `T-S`, `[Sie33]`) | `sierpinski_theorem` | `RamseyBasic.lean` | `¬ PartitionArrow 𝔠 (aleph 1) k ℓ ∧ ¬ PartitionArrow 𝔠 𝔠 k ℓ` for `k, ℓ ≥ 2`. |
| $\omega$-Semigroup Proposition (`main.tex:255-260`) | `isRegular_iff_omegaSemigroup` | `OmegaSemigroup.lean` | `L.IsRegular` iff recognized by a finite `OmegaSemigroup`. |
| Remark on saturated preimages (`main.tex:341-355`) | `preimage_image_eq_relImage`, `preimage_image_isRegular` | `UncountableRamsey.lean` | `L ∩ h⁻¹(h(H)) = R_≈(H)`, preserving `ω`-regularity. |
| Theorem `T-countable` (`main.tex:404-414`) | `theorem_countable`, `theorem_countable_a`, `theorem_countable_b`, `theorem_countable_c` | `CountableRamseyPos.lean`, `CountableRamsey.lean` | Parts (a), (b), and (c) (including `LANG*`, `ωCF`, and `ωREG` consequences). |
| Theorem `T-uncountable` (`main.tex:467-470`) | `theorem_uncountable` | `UncountableRamsey.lean` | `(𝔠, ωA) → (𝔠, co-ωerCF ∩ Λ)^2_ℓ` for all `ℓ : ℕ` (generalizing `ℓ ≥ 2`). |
| Lemma `L-almost-disjoint` (`main.tex:487-491`) | `languageN`, `lemma_almost_disjoint` | `AlmostDisjoint.lean` | `N ⊆ (1^+ 0^+)^ω`, `N ∈ co-ωerCF ∩ Λ`, pairwise finite support intersection. |
| Lemma `L-listing` (`main.tex:534-541`) | `listing_lemma`, `listing_lemma_fin` | `RamseyBasic.lean` | Transfinite extraction `(x_α)_{α < 𝔠}` with `[x_α]_{R₁} ∩ [x_β]_{R₂} = ∅` for `α < β`. |
| Definition `D-H` (`main.tex:562-571`) | `chiMap`, `languageH` | `AlmostDisjoint.lean` | Morphism `χ(x) = u · h(x)` and image `H_{u,v,w} = χ(N)`. |
| Lemma `L-H` (`main.tex:573-577`) | `lemma_H`, `languageH_mem_cerCF_inter_lambda_list` | `AlmostDisjoint.lean` | `H_{u,v,w} ∈ co-ωerCF ∩ Λ`. |
| Proposition `P-ramsey` (`main.tex:607-616`) | `prop_ramsey` | `UncountableRamsey.lean` | Homogeneous `H_{u,v,w}` for color `i ≥ 1` via `bkr_core` (`BKRCore.lean`). |
| Proposition `P-ramsey2` (`main.tex:681-686`) | `prop_ramsey2` | `UncountableRamsey.lean` | Explicitly carries the standing `#V = 𝔠` assumption of Section 2.1. |
| Corollary 1 (`main.tex:757-764`, `[BarKR08]`) | `omegaAutomatic_partialOrder_uncountable` | `PartialOrders.lean` | Uncountable `ω`-automatic poset embeds `(ℝ, ≤)` or a size-`𝔠` antichain. |
| Corollary 2 (`main.tex:796-805`, `[BarKR08]`, `[Del04]`) | `scattered_omegaAutomatic_linearOrder_countable`, `scattered_linearOrder_omegaAutomatic_iff_automatic`, `ordinal_isScattered`, `ordinal_isOmegaAutomatic_iff_lt_omega_pow_omega` | `PartialOrders.lean`, `CountableAutomatic.lean`, `OrdinalAutomatic.lean` | Scattered `ω`-automatic linear orders are countable and automatic; `ω`-automatic ordinals are exactly `α < ω ^ ω`. |
| Lemma `L-S2` (`main.tex:833-835`) | `lemma_sierpinski_ternary` | `NegativeSierpinski.lean` | `(𝔠, ωiA) ↛ (ℵ₁, ωLANG)^3_2`. |
| Theorem `T-S2` (`main.tex:880-883`) | `theorem_sierpinski_hypergraph` | `NegativeSierpinski.lean` | `(𝔠, ωiA) ↛ (λ, ωLANG)^k_ℓ` for all `k ≥ 3`, `ℓ ≥ 2`, `λ > ℵ₀`. |
| Unnumbered Lemma (`main.tex:939-942`) | `not_homogeneous_of_inLangStar`, `sec33_two_homogeneous_cerCF` | `NegativeComplexity.lean` | No uncountable `H ∈ LANG*` is homogeneous in the Section 3.3 `(2, 2)`-partition (while both colors have size-`𝔠` `co-ωerCF` homogeneous sets). |
| Theorem `T-complexity` (`main.tex:982-986`) | `theorem_complexity`, `theorem_complexity_langStar` | `NegativeComplexity.lean` | `(𝔠, ωiA) ↛ (λ, ωCF)^k_ℓ` and `(𝔠, ωiA) ↛ (λ, ωREG)^k_ℓ` for `k, ℓ ≥ 2`, `λ > ℵ₀`. |

## Modules

- `Defs.lean` — Core definitions: `(k, ℓ)`-partitions, `PartitionArrow`, `OmegaAutoPartitionArrow`,
  `InjOmegaAutoPartitionArrow`, `OmegaSemigroup`, `BuchiPDA`, `IsOmegaCF`, `IsEventuallyRegCF`,
  `IsCoEventuallyRegCF`, `InLangStar`, `InLambda`, `OmegaLex`, `padConvolve`,
  `OmegaAutomaticPresentation`, `OmegaAutomaticPartialOrderPresentation`,
  `AutomaticPartialOrderPresentation`, and `IsScattered`.
- `RamseyBasic.lean` — Hypergraph Ramsey theorem, `ramsey_theorem`, `sierpinski_theorem`, and
  `listing_lemma`.
- `OmegaSemigroup.lean` — Finite `ω`-semigroup characterization of `ω`-regular languages, Büchi
  complementation/closure, and `ω`-automatic binary/n-ary relation combinators.
- `LanguageClasses.lean` — Inclusions `ωREG ⊆ ωerCF ⊆ ωCF ⊆ LANG*` and closure lemmas.
- `AlmostDisjoint.lean` — Order embedding `(ℝ, ≤) ↪o ({0,1}^ω, ≤_lex)`, almost-disjoint language
  `languageN`, morphism `chiMap`, and `languageH`.
- `BKRCore.lean` — Finite `ω`-semigroup pumping core (`bkr_core`) for uncountable equivalence
  relations.
- `UncountableRamsey.lean` — Equivalence dichotomy, `prop_ramsey`, `prop_ramsey2`,
  `theorem_uncountable`, and saturated-preimage remark.
- `CountableInj.lean` — Ultimately periodic normal form and injective `ω`-automatic presentation
  for countable `ω`-automatic structures.
- `NegativeSierpinski.lean` — Lemma `L-S2` and Theorem `T-S2`.
- `NegativeComplexity.lean` — Section 3.3 `(2, 2)`-partition, unnumbered `LANG*` lemma, and
  Theorem `T-complexity`.
- `CountableRamseyPos.lean` — Theorem `T-countable` part (a).
- `CountableRamsey.lean` — Theorem `T-countable` parts (b), (c), and combined statement.
- `AutomaticRel.lean` — Finite-word padded convolution and Boolean/slice/projection closure of
  automatic binary relations.
- `CountableAutomatic.lean` — Equivalence of automatic and `ω`-automatic presentations for
  countable partial orders (Blumensath 1999; Bárány–Kaiser–Rubin 2008).
- `OrdinalAutomatic.lean` — Delhommé's theorem (`Del04`): an ordinal `α : Ordinal.{0}` is
  automatic iff `α < ω ^ ω`.
- `PartialOrders.lean` — Corollaries 1 and 2 (`main.tex:757-805`).
- `Witnesses.lean` — Non-degenerate intended-domain ground witnesses for partitions, partial
  orders, automatic ordinals, `languageN`/`languageH`, and `IsOmegaCF`/`InLangStar`.

## Upstream Libraries Used

- **Cslib**: `Cslib.Foundations.Data.OmegaSequence`, `Cslib.Computability.Automata.NA.Buchi`,
  `Cslib.Computability.Automata.NA.Pair`, `Cslib.Computability.Automata.DA.FinAcc`,
  `Cslib.Computability.Languages.RegularLanguage`,
  `Cslib.Computability.Languages.OmegaRegularLanguage`.
- **Mathlib**: `Mathlib.SetTheory.Cardinal.*`, `Mathlib.SetTheory.Ordinal.*`,
  `Mathlib.Computability.Language`, `Mathlib.Data.List.Lex`, `Mathlib.Order.Antichain`,
  `Mathlib.Analysis.Real.Cardinality`.

## Source & Attribution

- **Title**: *Is Ramsey's theorem omega-automatic?*
- **Author(s)**: Dietrich Kuske
- **Copyright**: Copyright © 2009 Dietrich Kuske (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/0912.2625 (`arXiv:0912.2625`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
