module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanbo Li, "Centers of symmetric cellular
   algebras", arXiv:0911.4576 (v1), https://arxiv.org/abs/0911.4576. Original paper copyright (c)
   2009 the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_0911_4576.ZigzagQuiver
public import TauCeti.Algebra.Cellular.Basic

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Cellular Basis of the Linear-Quiver Zigzag Algebra

Construction of the Graham–Lehrer cellular basis for the linear-quiver zigzag algebra ($n \ge 2$)
from Section 3, Example 1 of Yanbo Li, *Centers of symmetric cellular algebras*
(`arXiv:0911.4576v1`, `main.tex` lines 521–532):

* Cell index set `pathCellIdx n μ` over $\Lambda = (\mathrm{Fin}\, (n + 1))^{\mathrm{op}}$, of
  cardinality $1$ at the boundary cells $0, n$ and $2$ at the interior cells $1, \dots, n - 1$.
* Explicit bijection `pathCellToZigzagIndex n hn` identifying the cellular basis indices with
  `ZigzagBasisIndex (SimpleGraph.pathGraph n)`.
* Proof of the cellular multiplication ideal property (`pathCellularBasis_exists_mul`) and the
  resulting `TauCeti.CellularBasis` structure `pathCellularBasis K hn`, together with boundary and
  interior evaluation formulas.

## Main declarations

* `Papers.«arxiv-0911.4576».pathCellIdx`, `Papers.«arxiv-0911.4576».pathCellIdxZero`,
  `Papers.«arxiv-0911.4576».pathCellIdxOne`: cell-row and column index sets $M(\mu)$.
* `Papers.«arxiv-0911.4576».pathCellToZigzagIndex`: equivalence between cellular indices and
  zigzag basis indices.
* `Papers.«arxiv-0911.4576».pathCellularBasis`: cellular basis of
  `nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n)`.
* `Papers.«arxiv-0911.4576».pathCellularBasis_basis_zero`,
  `Papers.«arxiv-0911.4576».pathCellularBasis_basis_last`,
  `Papers.«arxiv-0911.4576».pathCellularBasis_basis_mid`: explicit block entries matching
  `main.tex` lines 523–532.

## Source correspondence

* `main.tex` (`arXiv:0911.4576v1`):
  * Section 3, Example 1 cellular basis (lines 521–532): `pathCellIdx`,
    `pathCellToZigzagIndex`, `pathCellularBasis`, `pathCellularBasis_basis_zero`,
    `pathCellularBasis_basis_last`, `pathCellularBasis_basis_mid`.
-/

public section

namespace Papers.arxiv_0911_4576

open Module Submodule TauCeti

/-! ### 1. Cell Index Sets and Equivalence with Zigzag Basis Indices -/

/-- Cell-row/column index set $M(\mu)$ for the cellular basis of the linear-quiver zigzag algebra:
size $1$ at the top ($\mu = \mathrm{toDual}\, 0$) and bottom ($\mu = \mathrm{toDual}\, n$) cells,
and size $2$ at the intermediate cells $1, \dots, n - 1$. -/
abbrev pathCellIdx (n : ℕ) (μ : (Fin (n + 1))ᵒᵈ) : Type :=
  { s : Fin 2 // ((OrderDual.ofDual μ).1 = 0 ∨ (OrderDual.ofDual μ).1 = n) → s = 0 }

theorem nonempty_pathCellIdx (n : ℕ) (μ : (Fin (n + 1))ᵒᵈ) :
    Nonempty (pathCellIdx n μ) :=
  ⟨⟨0, fun _ ↦ rfl⟩⟩

/-- Canonical `0` index in `pathCellIdx n μ` (the unique index at the boundary cells). -/
def pathCellIdxZero {n : ℕ} (μ : (Fin (n + 1))ᵒᵈ) : pathCellIdx n μ :=
  ⟨0, fun _ ↦ rfl⟩

/-- Canonical `1` index in `pathCellIdx n μ` at an interior cell $0 < \mu < n$. -/
def pathCellIdxOne {n : ℕ} {μ : (Fin (n + 1))ᵒᵈ}
    (h0 : (OrderDual.ofDual μ).1 ≠ 0) (hn : (OrderDual.ofDual μ).1 ≠ n) : pathCellIdx n μ :=
  ⟨1, fun h ↦ by rcases h with h | h <;> exact absurd h (by assumption)⟩

@[simp]
theorem pathCellIdxZero_val {n : ℕ} (μ : (Fin (n + 1))ᵒᵈ) :
    (pathCellIdxZero μ).1 = 0 := (rfl)

@[simp]
theorem pathCellIdxOne_val {n : ℕ} {μ : (Fin (n + 1))ᵒᵈ}
    (h0 : (OrderDual.ofDual μ).1 ≠ 0) (hn : (OrderDual.ofDual μ).1 ≠ n) :
    (pathCellIdxOne h0 hn).1 = 1 := (rfl)

private lemma pathCellSigma_ext {n : ℕ} {μ ν : (Fin (n + 1))ᵒᵈ}
    {s₁ t₁ : pathCellIdx n μ} {s₂ t₂ : pathCellIdx n ν}
    (hμ : (OrderDual.ofDual μ).1 = (OrderDual.ofDual ν).1)
    (hs : s₁.1 = s₂.1) (ht : t₁.1 = t₂.1) :
    (⟨μ, s₁, t₁⟩ : Σ α, pathCellIdx n α × pathCellIdx n α) = ⟨ν, s₂, t₂⟩ := by
  have hμ' : μ = ν := OrderDual.ofDual.injective (Fin.ext hμ)
  subst hμ'
  exact congrArg (Sigma.mk _) (Prod.ext (Subtype.ext hs) (Subtype.ext ht))

private def pathCellToIdxFun (n : ℕ) (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    ZigzagBasisIndex (SimpleGraph.pathGraph n) :=
  let k := (OrderDual.ofDual p.1).1
  if hk0 : k = 0 then .inl ⟨0, by omega⟩
  else if hkn : k = n then .inr (.inr ⟨n - 1, by omega⟩)
  else if p.2.1.1 = 0 then
    if p.2.2.1 = 0 then .inr (.inr ⟨k - 1, by omega⟩)
    else .inr (.inl (pathFwdDart n ⟨k - 1, by omega⟩))
  else
    if p.2.2.1 = 0 then .inr (.inl (pathBwdDart n ⟨k - 1, by omega⟩))
    else .inl ⟨k, by omega⟩

private def pathCellInvIdxFun (n : ℕ)
    (b : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ :=
  match b with
  | .inl j =>
    if hj : j.1 = 0 then ⟨OrderDual.toDual 0, pathCellIdxZero _, pathCellIdxZero _⟩
    else ⟨OrderDual.toDual ⟨j.1, by omega⟩,
      pathCellIdxOne (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; exact hj h)
        (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega),
      pathCellIdxOne (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; exact hj h)
        (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega)⟩
  | .inr (.inl d) =>
    if hd : d.snd.1 + 1 = d.fst.1 then
      ⟨OrderDual.toDual ⟨d.snd.1 + 1, by omega⟩,
        pathCellIdxZero _,
        pathCellIdxOne (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega)
          (fun h ↦ by
            simp only [OrderDual.ofDual_toDual] at h
            have := SimpleGraph.pathGraph_adj.mp d.adj
            omega)⟩
    else
      ⟨OrderDual.toDual ⟨d.fst.1 + 1, by omega⟩,
        pathCellIdxOne (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega)
          (fun h ↦ by
            simp only [OrderDual.ofDual_toDual] at h
            have := SimpleGraph.pathGraph_adj.mp d.adj
            omega),
        pathCellIdxZero _⟩
  | .inr (.inr j) =>
    if hj : j.1 + 1 = n then
      ⟨OrderDual.toDual (Fin.last n), pathCellIdxZero _, pathCellIdxZero _⟩
    else
      ⟨OrderDual.toDual ⟨j.1 + 1, by omega⟩, pathCellIdxZero _, pathCellIdxZero _⟩

private lemma pathCellToIdxFun_zero {n : ℕ} (_hn : 2 ≤ n)
    {k : Fin (n + 1)} (hk0 : k.1 = 0) (s t : pathCellIdx n (OrderDual.toDual k)) :
    pathCellToIdxFun n _hn ⟨OrderDual.toDual k, s, t⟩ = .inl ⟨0, by omega⟩ := by
  rw [pathCellToIdxFun]
  exact dite_eq_left (by simp [hk0])

private lemma pathCellToIdxFun_last {n : ℕ} (_hn : 2 ≤ n)
    {k : Fin (n + 1)} (hkn : k.1 = n) (s t : pathCellIdx n (OrderDual.toDual k)) :
    pathCellToIdxFun n _hn ⟨OrderDual.toDual k, s, t⟩ = .inr (.inr ⟨n - 1, by omega⟩) := by
  rw [pathCellToIdxFun, dite_eq_right (by simp [hkn]; omega), dite_eq_left (by simp [hkn])]

private lemma pathCellToIdxFun_mid {n : ℕ} (hn : 2 ≤ n)
    {k : Fin (n + 1)} (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ n)
    (i : Fin (n - 1)) (hi : k.1 = i.1 + 1) (s t : pathCellIdx n (OrderDual.toDual k)) :
    pathCellToIdxFun n hn ⟨OrderDual.toDual k, s, t⟩ =
      if s.1 = 0 then
        if t.1 = 0 then .inr (.inr ⟨i.1, by omega⟩)
        else .inr (.inl (pathFwdDart n i))
      else
        if t.1 = 0 then .inr (.inl (pathBwdDart n i))
        else .inl ⟨i.1 + 1, by omega⟩ := by
  rw [pathCellToIdxFun, dite_eq_right (by simp [hk0]), dite_eq_right (by simp [hkn])]
  simp only [OrderDual.ofDual_toDual]
  have hk_idx : (⟨k.1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by dsimp; omega)
  have hk_fin : (⟨k.1, by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; exact hi)
  have hi_fin : (⟨k.1 - 1, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := Fin.ext (by dsimp; omega)
  by_cases hs : s.1 = 0 <;> by_cases ht : t.1 = 0
  · simp only [hs, ht, ↓reduceIte]
    exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) hi_fin
  · simp only [hs, ht, ↓reduceIte]
    exact congrArg (fun x ↦ Sum.inr (Sum.inl (pathFwdDart n x))) hk_idx
  · simp only [hs, ht, ↓reduceIte]
    exact congrArg (fun x ↦ Sum.inr (Sum.inl (pathBwdDart n x))) hk_idx
  · simp only [hs, ht, ↓reduceIte]
    exact congrArg Sum.inl hk_fin

/-- Equivalence between cellular basis indices on `(Fin (n + 1))ᵒᵈ` and
`ZigzagBasisIndex (SimpleGraph.pathGraph n)` for $2 \le n$. -/
def pathCellToZigzagIndex (n : ℕ) (hn : 2 ≤ n) :
    (Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) ≃
      ZigzagBasisIndex (SimpleGraph.pathGraph n) where
  toFun := pathCellToIdxFun n hn
  invFun := pathCellInvIdxFun n
  left_inv p := by
    rcases p with ⟨μ, s, t⟩
    revert s t
    obtain ⟨k, hμ⟩ : ∃ k : Fin (n + 1), μ = OrderDual.toDual k := ⟨OrderDual.ofDual μ, rfl⟩
    subst μ
    intro s t
    by_cases hk0 : k.1 = 0
    · rw [pathCellToIdxFun_zero hn hk0, pathCellInvIdxFun, dite_eq_left rfl]
      exact pathCellSigma_ext (by simp [hk0])
        (by rw [pathCellIdxZero_val, s.2 (Or.inl hk0)])
        (by rw [pathCellIdxZero_val, t.2 (Or.inl hk0)])
    · by_cases hkn : k.1 = n
      · rw [pathCellToIdxFun_last hn hkn, pathCellInvIdxFun, dite_eq_left (by simp; omega)]
        exact pathCellSigma_ext (by simp [hkn])
          (by rw [pathCellIdxZero_val, s.2 (Or.inr hkn)])
          (by rw [pathCellIdxZero_val, t.2 (Or.inr hkn)])
      · have h0k : 0 < k.1 := Nat.pos_of_ne_zero hk0
        obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), k.1 = i.1 + 1 :=
          ⟨⟨k.1 - 1, by omega⟩, (Nat.sub_add_cancel h0k).symm⟩
        rw [pathCellToIdxFun_mid hn hk0 hkn i hi]
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
        rcases hfin2 s.1 with hs | hs <;> rcases hfin2 t.1 with ht | ht
        · rw [ite_eq_left hs, ite_eq_left ht, pathCellInvIdxFun, dite_eq_right (by simp; omega)]
          exact pathCellSigma_ext (by simp [hi]) (by rw [pathCellIdxZero_val, hs])
            (by rw [pathCellIdxZero_val, ht])
        · rw [ite_eq_left hs, ite_eq_right (by rw [ht]; exact one_ne_zero), pathCellInvIdxFun,
            dite_eq_left (by simp [pathFwdDart_snd, pathFwdDart_fst])]
          exact pathCellSigma_ext (by simp [pathFwdDart_snd, hi])
            (by rw [pathCellIdxZero_val, hs]) (by exact ht.symm)
        · rw [ite_eq_right (by rw [hs]; exact one_ne_zero), ite_eq_left ht, pathCellInvIdxFun,
            dite_eq_right (by simp [pathBwdDart_snd, pathBwdDart_fst]; omega)]
          exact pathCellSigma_ext (by simp [pathBwdDart_fst, hi])
            (by exact hs.symm) (by rw [pathCellIdxZero_val, ht])
        · rw [ite_eq_right (by rw [hs]; exact one_ne_zero),
            ite_eq_right (by rw [ht]; exact one_ne_zero),
            pathCellInvIdxFun, dite_eq_right (by simp)]
          exact pathCellSigma_ext (by simp [hi]) (by exact hs.symm) (by exact ht.symm)
  right_inv b := by
    rcases b with j | d | j
    · by_cases hj : j.1 = 0
      · rw [pathCellInvIdxFun, dite_eq_left hj, pathCellToIdxFun_zero hn rfl]
        exact congrArg Sum.inl (Fin.ext hj.symm)
      · have hj' : j.1 ≠ n := by omega
        obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), j.1 = i.1 + 1 :=
          ⟨⟨j.1 - 1, by omega⟩, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)).symm⟩
        rw [pathCellInvIdxFun, dite_eq_right hj, pathCellToIdxFun_mid hn (by simp [hj])
          (by simp [hj']) i (by simp [hi])]
        simp only [pathCellIdxOne_val, one_ne_zero, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext hi.symm)
    · have hadj := SimpleGraph.pathGraph_adj.mp d.adj
      rcases hadj with hlt | hgt
      · have hne : ¬ d.snd.1 + 1 = d.fst.1 := by omega
        have hlt_n : d.fst.1 + 1 ≠ n := by have := d.snd.isLt; omega
        rw [pathCellInvIdxFun, dite_eq_right hne,
          pathCellToIdxFun_mid hn (by simp) (by simp [hlt_n]) ⟨d.fst.1, by omega⟩ (by simp)]
        simp only [pathCellIdxOne_val, one_ne_zero, ↓reduceIte, pathCellIdxZero_val]
        refine congrArg (fun x ↦ Sum.inr (Sum.inl x)) ?_
        ext <;> simp [pathBwdDart_fst, pathBwdDart_snd, hlt]
      · have hgt_n : d.snd.1 + 1 ≠ n := by have := d.fst.isLt; omega
        rw [pathCellInvIdxFun, dite_eq_left hgt,
          pathCellToIdxFun_mid hn (by simp) (by simp [hgt_n]) ⟨d.snd.1, by omega⟩ (by simp)]
        simp only [pathCellIdxZero_val, ↓reduceIte, pathCellIdxOne_val, one_ne_zero]
        refine congrArg (fun x ↦ Sum.inr (Sum.inl x)) ?_
        ext <;> simp [pathFwdDart_fst, pathFwdDart_snd, hgt]
    · by_cases hj : j.1 + 1 = n
      · rw [pathCellInvIdxFun, dite_eq_left hj, pathCellToIdxFun_last hn (by simp)]
        exact congrArg (fun x ↦ Sum.inr (Sum.inr x)) (Fin.ext (by dsimp; omega))
      · rw [pathCellInvIdxFun, dite_eq_right hj, pathCellToIdxFun_mid hn (by simp) (by simp [hj])
          ⟨j.1, by omega⟩ (by simp)]
        simp [pathCellIdxZero_val]

private lemma pathCellToZigzagIndex_of_fst_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {k : Fin (n + 1)} (hk0 : k.1 = 0) (s t : pathCellIdx n (OrderDual.toDual k)) :
    pathCellToZigzagIndex n hn ⟨OrderDual.toDual k, s, t⟩ = .inl ⟨0, by omega⟩ :=
  pathCellToIdxFun_zero hn hk0 s t

private lemma pathCellToZigzagIndex_of_fst_eq_last {n : ℕ} (hn : 2 ≤ n)
    {k : Fin (n + 1)} (hkn : k.1 = n) (s t : pathCellIdx n (OrderDual.toDual k)) :
    pathCellToZigzagIndex n hn ⟨OrderDual.toDual k, s, t⟩ = .inr (.inr ⟨n - 1, by omega⟩) :=
  pathCellToIdxFun_last hn hkn s t

private lemma pathCellToZigzagIndex_of_mid {n : ℕ} (hn : 2 ≤ n)
    {k : Fin (n + 1)} (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ n)
    (i : Fin (n - 1)) (hi : k.1 = i.1 + 1) (s t : pathCellIdx n (OrderDual.toDual k)) :
    pathCellToZigzagIndex n hn ⟨OrderDual.toDual k, s, t⟩ =
      if s.1 = 0 then
        if t.1 = 0 then .inr (.inr ⟨i.1, by omega⟩)
        else .inr (.inl (pathFwdDart n i))
      else
        if t.1 = 0 then .inr (.inl (pathBwdDart n i))
        else .inl ⟨i.1 + 1, by omega⟩ :=
  pathCellToIdxFun_mid hn hk0 hkn i hi s t

theorem pathCellToZigzagIndex_zero {n : ℕ} (hn : 2 ≤ n)
    (s t : pathCellIdx n (OrderDual.toDual 0)) :
    pathCellToZigzagIndex n hn ⟨OrderDual.toDual 0, s, t⟩ = .inl ⟨0, by omega⟩ :=
  pathCellToIdxFun_zero hn rfl s t

theorem pathCellToZigzagIndex_last {n : ℕ} (hn : 2 ≤ n)
    (s t : pathCellIdx n (OrderDual.toDual (Fin.last n))) :
    pathCellToZigzagIndex n hn ⟨OrderDual.toDual (Fin.last n), s, t⟩ =
      .inr (.inr ⟨n - 1, by omega⟩) :=
  pathCellToIdxFun_last hn (Fin.val_last n) s t

theorem pathCellToZigzagIndex_mid {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (s t : pathCellIdx n (OrderDual.toDual ⟨i.1 + 1, by omega⟩)) :
    pathCellToZigzagIndex n hn ⟨OrderDual.toDual ⟨i.1 + 1, by omega⟩, s, t⟩ =
      if s.1 = 0 then
        if t.1 = 0 then .inr (.inr ⟨i.1, by omega⟩)
        else .inr (.inl (pathFwdDart n i))
      else
        if t.1 = 0 then .inr (.inl (pathBwdDart n i))
        else .inl ⟨i.1 + 1, by omega⟩ :=
  pathCellToIdxFun_mid hn (Nat.add_one_ne_zero i.1) (by have := i.isLt; simp; omega) i rfl s t

/-! ### 2. Cellular Multiplication Property and Cellular Basis -/

private lemma zigzagBasis_mul_zigzagBasis_eq {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (b c : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn) b *
        zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn) c =
      (zigzagBasisMul (SimpleGraph.pathGraph n) b c).elim 0
        (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)) :=
  zigzagBasis_mul (pathGraph_noIsolated hn) b c

private lemma pathCellReindex_apply (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (ν : (Fin (n + 1))ᵒᵈ) (u v : pathCellIdx n ν) :
    ((zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
      (pathCellToZigzagIndex n hn).symm) ⟨ν, u, v⟩ =
      zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (pathCellToZigzagIndex n hn ⟨ν, u, v⟩) := by
  simp only [Basis.reindex_apply, Equiv.symm_symm]

private lemma zigzagBasis_pathCell_mem_lowerSpan (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n + 1)) (ν : (Fin (n + 1))ᵒᵈ) (hν : ν < OrderDual.toDual k)
    (u v : pathCellIdx n ν) :
    zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (pathCellToZigzagIndex n hn ⟨ν, u, v⟩) ∈
      span K (((zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
        (pathCellToZigzagIndex n hn).symm) '' {i | i.1 < OrderDual.toDual k}) := by
  rw [← pathCellReindex_apply K hn ν u v]
  exact subset_span ⟨⟨ν, u, v⟩, hν, rfl⟩

private lemma pathCellIdx_sum_pair {n : ℕ} {k : Fin (n + 1)}
    (u0 u1 : pathCellIdx n (OrderDual.toDual k)) (hu0 : u0.1 = 0) (hu1 : u1.1 = 1)
    {M : Type*} [AddCommMonoid M] (f : pathCellIdx n (OrderDual.toDual k) → M) :
    (∑ u, f u) = f u0 + f u1 := by
  let e : pathCellIdx n (OrderDual.toDual k) ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun m ↦ ⟨m, fun h ↦ False.elim (by
        have hu := u1.2 h
        rw [hu1] at hu
        exact one_ne_zero hu)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he0 : e.symm 0 = u0 := Subtype.ext hu0.symm
  have he1 : e.symm 1 = u1 := Subtype.ext hu1.symm
  refine (Fintype.sum_equiv e f (fun m ↦ f (e.symm m)) fun _ ↦ rfl).trans ?_
  rw [Fin.sum_univ_two, he0, he1]

private lemma pathCellReindex_mid_apply (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    {k : Fin (n + 1)} (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ n) (i : Fin (n - 1)) (hki : k.1 = i.1 + 1)
    (u v : pathCellIdx n (OrderDual.toDual k)) :
    ((zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
        (pathCellToZigzagIndex n hn).symm) ⟨OrderDual.toDual k, u, v⟩ =
      zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (if u.1 = 0 then
          if v.1 = 0 then .inr (.inr ⟨i.1, by omega⟩) else .inr (.inl (pathFwdDart n i))
        else
          if v.1 = 0 then .inr (.inl (pathBwdDart n i)) else .inl ⟨i.1 + 1, by omega⟩) := by
  rw [pathCellReindex_apply, pathCellToZigzagIndex_of_mid hn hk0 hkn i hki]

private lemma zigzagBasis_nextVol_mem_lowerSpan (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    {k : Fin (n + 1)} (i : Fin (n - 1)) (hki : k.1 = i.1 + 1) :
    zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (.inr (.inr ⟨i.1 + 1, by omega⟩)) ∈
      span K (((zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
        (pathCellToZigzagIndex n hn).symm) '' {x | x.1 < OrderDual.toDual k}) := by
  by_cases hi1 : i.1 + 1 + 1 = n
  · have hlast : OrderDual.toDual (Fin.last n) < OrderDual.toDual k :=
      OrderDual.toDual_lt_toDual.mpr (by simp [Fin.lt_def, Fin.last]; omega)
    have hmem := zigzagBasis_pathCell_mem_lowerSpan K hn k (OrderDual.toDual (Fin.last n)) hlast
      (pathCellIdxZero _) (pathCellIdxZero _)
    rw [pathCellToZigzagIndex_last hn] at hmem
    have hfin : (⟨n - 1, by omega⟩ : Fin n) = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [← hfin]
  · have hmem := zigzagBasis_pathCell_mem_lowerSpan K hn k
      (OrderDual.toDual ⟨i.1 + 2, by omega⟩)
      (OrderDual.toDual_lt_toDual.mpr (by simp [Fin.lt_def, hki]))
      (pathCellIdxZero _) (pathCellIdxZero _)
    rw [pathCellToZigzagIndex_mid hn ⟨i.1 + 1, by omega⟩] at hmem
    simpa [pathCellIdxZero_val] using hmem

private lemma pathCellularBasis_exists_mul_zero (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n + 1)) (hk0 : k.1 = 0)
    (s t : pathCellIdx n (OrderDual.toDual k)) (b : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    let B := (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
      (pathCellToZigzagIndex n hn).symm
    let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
    Z b * B ⟨OrderDual.toDual k, s, t⟩ -
        ∑ u, Z.coord (.inl ⟨0, by omega⟩) (Z b) • B ⟨OrderDual.toDual k, u, t⟩ ∈
      span K (B '' {i | i.1 < OrderDual.toDual k}) := by
  intro B Z
  have hZ_lower := zigzagBasis_pathCell_mem_lowerSpan K hn k
  have hs0 : s.1 = 0 := s.2 (Or.inl hk0)
  have hcard : ∀ u : pathCellIdx n (OrderDual.toDual k), u = s := fun u ↦
    Subtype.ext (by rw [hs0]; exact u.2 (Or.inl hk0))
  have hsum : (∑ u, Z.coord (.inl ⟨0, by omega⟩) (Z b) • B ⟨OrderDual.toDual k, u, t⟩) =
      Z.coord (.inl ⟨0, by omega⟩) (Z b) • Z (.inl ⟨0, by omega⟩) := by
    rw [Finset.sum_eq_single s]
    · rw [pathCellReindex_apply, pathCellToZigzagIndex_of_fst_eq_zero hn hk0]
    · intro u _ hus; exact absurd (hcard u) hus
    · intro h; exact absurd (Finset.mem_univ s) h
  have hBt : B ⟨OrderDual.toDual k, s, t⟩ = Z (.inl ⟨0, by omega⟩) := by
    rw [pathCellReindex_apply, pathCellToZigzagIndex_of_fst_eq_zero hn hk0]
  rw [hsum, hBt, zigzagBasis_mul_zigzagBasis_eq hn, Module.Basis.coord_apply, Z.repr_self,
    Finsupp.single_apply]
  have hlt : OrderDual.toDual (⟨1, by omega⟩ : Fin (n + 1)) < OrderDual.toDual k :=
    OrderDual.toDual_lt_toDual.mpr (by simp [Fin.lt_def, hk0])
  have h0lt : 0 < n - 1 := by omega
  rcases b with j | d | j <;>
    simp only [zigzagBasisMul_vertex_vertex, zigzagBasisMul_dart_vertex,
      zigzagBasisMul_volume_vertex]
  · by_cases hj : j = ⟨0, by omega⟩
    · subst hj; simp [Z, -zigzagBasis_apply]
    · simp [Z, -zigzagBasis_apply, hj]
  · by_cases hd : d.fst = ⟨0, by omega⟩
    · have hd1 : d = pathBwdDart n ⟨0, h0lt⟩ := by
        have hadj := SimpleGraph.pathGraph_adj.mp d.adj
        rw [hd] at hadj
        have hfst' : d.toProd.1 = ⟨0, by omega⟩ := hd
        have hsnd' : d.toProd.2 = ⟨1, by omega⟩ := Fin.ext (by dsimp at hadj ⊢; omega)
        ext <;> simp [hfst', hsnd']
      rw [hd1]
      have hne : (Sum.inr (Sum.inl (pathBwdDart n ⟨0, h0lt⟩)) :
          ZigzagBasisIndex (SimpleGraph.pathGraph n)) ≠ Sum.inl ⟨0, by omega⟩ := by simp
      simp only [pathBwdDart_fst, ↓reduceIte, Option.elim_some, hne, zero_smul, sub_zero]
      have hmem := hZ_lower (OrderDual.toDual ⟨1, by omega⟩) hlt
        (pathCellIdxOne
          (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; exact one_ne_zero h)
          (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega))
        (pathCellIdxZero _)
      rw [pathCellToZigzagIndex_mid hn ⟨0, h0lt⟩] at hmem
      simp only [pathCellIdxOne_val, pathCellIdxZero_val, one_ne_zero, ↓reduceIte] at hmem
      exact hmem
    · have hne : (Sum.inr (Sum.inl d) :
          ZigzagBasisIndex (SimpleGraph.pathGraph n)) ≠ Sum.inl ⟨0, by omega⟩ := by simp
      simp [Z, -zigzagBasis_apply, Ne.symm hd, hne]
  · by_cases hj : j = ⟨0, by omega⟩
    · subst hj
      have hne : (Sum.inr (Sum.inr ⟨0, by omega⟩) :
          ZigzagBasisIndex (SimpleGraph.pathGraph n)) ≠ Sum.inl ⟨0, by omega⟩ := by simp
      simp only [↓reduceIte, Option.elim_some, hne, zero_smul, sub_zero]
      have hmem := hZ_lower (OrderDual.toDual ⟨1, by omega⟩) hlt
        (pathCellIdxZero _) (pathCellIdxZero _)
      rw [pathCellToZigzagIndex_mid hn ⟨0, h0lt⟩] at hmem
      simp only [pathCellIdxZero_val, ↓reduceIte] at hmem
      exact hmem
    · have hne : (Sum.inr (Sum.inr j) :
          ZigzagBasisIndex (SimpleGraph.pathGraph n)) ≠ Sum.inl ⟨0, by omega⟩ := by simp
      simp [Z, -zigzagBasis_apply, hj, hne]

private lemma pathCellularBasis_exists_mul_last (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n + 1)) (hkn : k.1 = n)
    (s t : pathCellIdx n (OrderDual.toDual k)) (b : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    let B := (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
      (pathCellToZigzagIndex n hn).symm
    let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
    Z b * B ⟨OrderDual.toDual k, s, t⟩ -
        ∑ u, Z.coord (.inl ⟨n - 1, by omega⟩) (Z b) • B ⟨OrderDual.toDual k, u, t⟩ ∈
      span K (B '' {i | i.1 < OrderDual.toDual k}) := by
  intro B Z
  have hs0 : s.1 = 0 := s.2 (Or.inr hkn)
  have hcard : ∀ u : pathCellIdx n (OrderDual.toDual k), u = s := fun u ↦
    Subtype.ext (by rw [hs0]; exact u.2 (Or.inr hkn))
  have hsum : (∑ u, Z.coord (.inl ⟨n - 1, by omega⟩) (Z b) • B ⟨OrderDual.toDual k, u, t⟩) =
      Z.coord (.inl ⟨n - 1, by omega⟩) (Z b) • Z (.inr (.inr ⟨n - 1, by omega⟩)) := by
    rw [Finset.sum_eq_single s]
    · rw [pathCellReindex_apply, pathCellToZigzagIndex_of_fst_eq_last hn hkn]
    · intro u _ hus; exact absurd (hcard u) hus
    · intro h; exact absurd (Finset.mem_univ s) h
  have hBt : B ⟨OrderDual.toDual k, s, t⟩ = Z (.inr (.inr ⟨n - 1, by omega⟩)) := by
    rw [pathCellReindex_apply, pathCellToZigzagIndex_of_fst_eq_last hn hkn]
  rw [hsum, hBt, zigzagBasis_mul_zigzagBasis_eq hn, Module.Basis.coord_apply, Z.repr_self,
    Finsupp.single_apply]
  rcases b with j | d | j <;>
    simp only [zigzagBasisMul_vertex_volume, zigzagBasisMul_dart_volume,
      zigzagBasisMul_volume_volume, Option.elim_none, zero_sub]
  · by_cases hj : j = ⟨n - 1, by omega⟩
    · subst hj; simp [Z, -zigzagBasis_apply]
    · simp [Z, -zigzagBasis_apply, hj]
  · simp [Z, -zigzagBasis_apply]
  · simp [Z, -zigzagBasis_apply]

private lemma pathCellularBasis_exists_mul_mid_s0 (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n + 1)) (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ n) (i : Fin (n - 1)) (hki : k.1 = i.1 + 1)
    (s t : pathCellIdx n (OrderDual.toDual k)) (hs : s.1 = 0)
    (b : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    let B := (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
      (pathCellToZigzagIndex n hn).symm
    let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
    Z b * B ⟨OrderDual.toDual k, s, t⟩ -
        ∑ u, (if u.1 = 0 then Z.coord (.inl ⟨i.1, by omega⟩) else 0) (Z b) •
          B ⟨OrderDual.toDual k, u, t⟩ ∈
      span K (B '' {x | x.1 < OrderDual.toDual k}) := by
  intro B Z
  let u0 : pathCellIdx n (OrderDual.toDual k) := pathCellIdxZero _
  let u1 : pathCellIdx n (OrderDual.toDual k) := pathCellIdxOne hk0 hkn
  have hu0_val : u0.1 = 0 := rfl
  have hu1_val : u1.1 = 1 := rfl
  have hB_mid := pathCellReindex_mid_apply K hn hk0 hkn i hki
  have hvol_next : Z (.inr (.inr ⟨i.1 + 1, by omega⟩)) ∈
      span K (B '' {x | x.1 < OrderDual.toDual k}) :=
    zigzagBasis_nextVol_mem_lowerSpan K hn i hki
  rw [pathCellIdx_sum_pair u0 u1 hu0_val hu1_val, hB_mid s t, hB_mid u0 t, hB_mid u1 t,
    zigzagBasis_mul_zigzagBasis_eq hn]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin2 t.1 with ht | ht
  · simp only [hs, ht, hu0_val, hu1_val, ↓reduceIte, one_ne_zero, LinearMap.zero_apply,
      zero_smul, add_zero, Module.Basis.coord_apply, Z.repr_self, Finsupp.single_apply]
    rcases b with j | d | j <;>
      simp only [zigzagBasisMul_vertex_volume, zigzagBasisMul_dart_volume,
        zigzagBasisMul_volume_volume, Option.elim_none]
    · by_cases hj : j = ⟨i.1, by omega⟩
      · subst hj; simp [-zigzagBasis_apply]
      · simp [-zigzagBasis_apply, hj]
    · simp [-zigzagBasis_apply]
    · simp [-zigzagBasis_apply]
  · simp only [hs, ht, hu0_val, hu1_val, ↓reduceIte, one_ne_zero, LinearMap.zero_apply,
      zero_smul, add_zero, Module.Basis.coord_apply, Z.repr_self, Finsupp.single_apply]
    rcases b with j | d | j <;>
      simp only [zigzagBasisMul_vertex_dart, zigzagBasisMul_dart_dart,
        zigzagBasisMul_volume_dart, Option.elim_none]
    · by_cases hj : j = ⟨i.1, by omega⟩
      · subst hj; simp [-zigzagBasis_apply, pathFwdDart_snd]
      · simp [-zigzagBasis_apply, hj, pathFwdDart_snd]
    · by_cases hd : d = pathBwdDart n i
      · subst hd
        have hbs : (pathBwdDart n i).toProd.2 = ⟨i.1 + 1, by omega⟩ := pathBwdDart_snd i
        simp only [pathBwdDart_symm, ↓reduceIte, Option.elim_some, reduceCtorEq, zero_smul,
          sub_zero, hbs]
        exact hvol_next
      · have hne1 : pathFwdDart n i ≠ d.symm := fun h ↦
          hd (by have h' := congrArg SimpleGraph.Dart.symm h; simpa using h'.symm)
        simp [-zigzagBasis_apply, hne1]
    · simp [-zigzagBasis_apply]

private lemma pathCellularBasis_exists_mul_mid_s1 (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (n + 1)) (hk0 : k.1 ≠ 0) (hkn : k.1 ≠ n) (i : Fin (n - 1)) (hki : k.1 = i.1 + 1)
    (s t : pathCellIdx n (OrderDual.toDual k)) (hs : s.1 = 1)
    (b : ZigzagBasisIndex (SimpleGraph.pathGraph n)) :
    let B := (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
      (pathCellToZigzagIndex n hn).symm
    let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
    Z b * B ⟨OrderDual.toDual k, s, t⟩ -
        ∑ u, (if u.1 = 0 then Z.coord (.inr (.inl (pathFwdDart n i)))
          else Z.coord (.inl ⟨i.1 + 1, by omega⟩)) (Z b) • B ⟨OrderDual.toDual k, u, t⟩ ∈
      span K (B '' {x | x.1 < OrderDual.toDual k}) := by
  intro B Z
  let u0 : pathCellIdx n (OrderDual.toDual k) := pathCellIdxZero _
  let u1 : pathCellIdx n (OrderDual.toDual k) := pathCellIdxOne hk0 hkn
  have hu0_val : u0.1 = 0 := rfl
  have hu1_val : u1.1 = 1 := rfl
  have hB_mid := pathCellReindex_mid_apply K hn hk0 hkn i hki
  have hvol_next : Z (.inr (.inr ⟨i.1 + 1, by omega⟩)) ∈
      span K (B '' {x | x.1 < OrderDual.toDual k}) :=
    zigzagBasis_nextVol_mem_lowerSpan K hn i hki
  have hbwd_next : ∀ (hnext : i.1 + 1 < n - 1),
      Z (.inr (.inl (pathBwdDart n ⟨i.1 + 1, hnext⟩))) ∈
        span K (B '' {x | x.1 < OrderDual.toDual k}) := fun hnext ↦ by
    have hmem := zigzagBasis_pathCell_mem_lowerSpan K hn k
      (OrderDual.toDual ⟨i.1 + 2, by omega⟩)
      (OrderDual.toDual_lt_toDual.mpr (by simp [Fin.lt_def, hki]))
      (pathCellIdxOne
        (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega)
        (fun h ↦ by simp only [OrderDual.ofDual_toDual] at h; omega))
      (pathCellIdxZero _)
    rw [pathCellToZigzagIndex_mid hn ⟨i.1 + 1, hnext⟩] at hmem
    simp only [pathCellIdxOne_val, pathCellIdxZero_val, one_ne_zero, ↓reduceIte] at hmem
    exact hmem
  rw [pathCellIdx_sum_pair u0 u1 hu0_val hu1_val, hB_mid s t, hB_mid u0 t, hB_mid u1 t,
    zigzagBasis_mul_zigzagBasis_eq hn]
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin2 t.1 with ht | ht
  · simp only [hs, ht, hu0_val, hu1_val, one_ne_zero, ↓reduceIte,
      Module.Basis.coord_apply, Z.repr_self, Finsupp.single_apply]
    rcases b with j | d | j <;>
      simp only [zigzagBasisMul_vertex_dart, zigzagBasisMul_dart_dart,
        zigzagBasisMul_volume_dart, Option.elim_none]
    · by_cases hj : j = ⟨i.1 + 1, by omega⟩
      · subst hj; simp [-zigzagBasis_apply]
      · simp [-zigzagBasis_apply, hj]
    · by_cases hdf : d = pathFwdDart n i
      · subst hdf; simp [-zigzagBasis_apply]
      · have hne1 : pathBwdDart n i ≠ d.symm := fun h ↦
          hdf (by have h' := congrArg SimpleGraph.Dart.symm h; simpa using h'.symm)
        simp [-zigzagBasis_apply, hne1, hdf]
    · simp [-zigzagBasis_apply]
  · simp only [hs, ht, hu0_val, hu1_val, one_ne_zero, ↓reduceIte,
      Module.Basis.coord_apply, Z.repr_self, Finsupp.single_apply]
    rcases b with j | d | j <;>
      simp only [zigzagBasisMul_vertex_vertex, zigzagBasisMul_dart_vertex,
        zigzagBasisMul_volume_vertex]
    · by_cases hj : j = ⟨i.1 + 1, by omega⟩
      · subst hj; simp [-zigzagBasis_apply]
      · simp [-zigzagBasis_apply, hj]
    · by_cases hdf : d = pathFwdDart n i
      · subst hdf; simp [-zigzagBasis_apply]
      · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, hdf, ↓reduceIte,
          zero_smul, zero_add, sub_zero]
        by_cases hfst : d.fst = ⟨i.1 + 1, by omega⟩
        · have hadj := SimpleGraph.pathGraph_adj.mp d.adj
          rw [hfst] at hadj
          dsimp only [Fin.val_mk] at hadj
          have hdsnd := d.snd.isLt
          have hi_lt := i.isLt
          rcases hadj with hlt | hgt
          · have hnext : i.1 + 1 < n - 1 := by omega
            have hfst' : d.toProd.1 = ⟨i.1 + 1, by omega⟩ := hfst
            have hsnd' : d.toProd.2 = ⟨i.1 + 2, by omega⟩ :=
              Fin.ext (by dsimp at hlt ⊢; omega)
            have hd_bwd : d = pathBwdDart n ⟨i.1 + 1, hnext⟩ := by
              ext <;> simp [hfst', hsnd']
            rw [ite_eq_left hfst.symm, Option.elim_some, hd_bwd]
            exact hbwd_next hnext
          · exfalso; apply hdf
            have hfst' : d.toProd.1 = ⟨i.1 + 1, by omega⟩ := hfst
            have hsnd' : d.toProd.2 = ⟨i.1, by omega⟩ := Fin.ext (by dsimp at hgt ⊢; omega)
            ext <;> simp [hfst', hsnd']
        · rw [ite_eq_right (Ne.symm hfst), Option.elim_none]
          exact Submodule.zero_mem _
    · simp only [Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_smul, zero_add, sub_zero]
      by_cases hj : j = ⟨i.1 + 1, by omega⟩
      · subst hj
        rw [ite_eq_left rfl, Option.elim_some]
        exact hvol_next
      · rw [ite_eq_right hj, Option.elim_none]
        exact Submodule.zero_mem _

private lemma pathCellularBasis_exists_mul (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    let B := (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
      (pathCellToZigzagIndex n hn).symm
    ∀ (a : nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n))
      (μ : (Fin (n + 1))ᵒᵈ) (s : pathCellIdx n μ), ∃ r : pathCellIdx n μ → K,
      ∀ t : pathCellIdx n μ,
        a * B ⟨μ, s, t⟩ - ∑ u, r u • B ⟨μ, u, t⟩ ∈
          span K (B '' {i | i.1 < μ}) := by
  intro B a μ s
  revert s
  obtain ⟨k, hμ⟩ : ∃ k : Fin (n + 1), μ = OrderDual.toDual k := ⟨OrderDual.ofDual μ, rfl⟩
  subst μ
  intro s
  let Z := zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  let rLin : pathCellIdx n (OrderDual.toDual k) →
      (nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) →ₗ[K] K) :=
    fun u ↦
      if hk0 : k.1 = 0 then Z.coord (.inl ⟨0, by omega⟩)
      else if hkn : k.1 = n then Z.coord (.inl ⟨n - 1, by omega⟩)
      else
        if s.1 = 0 then
          if u.1 = 0 then Z.coord (.inl ⟨k.1 - 1, by omega⟩) else 0
        else
          if u.1 = 0 then Z.coord (.inr (.inl (pathFwdDart n ⟨k.1 - 1, by omega⟩)))
          else Z.coord (.inl ⟨k.1, by omega⟩)
  refine ⟨fun u ↦ rLin u a, fun t ↦ ?_⟩
  let err : nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) →ₗ[K]
      nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n) :=
    { toFun := fun x ↦
        x * B ⟨OrderDual.toDual k, s, t⟩ - ∑ u, rLin u x • B ⟨OrderDual.toDual k, u, t⟩
      map_add' := fun x y ↦ by
        simp only [add_mul, map_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x ↦ by
        simp only [smul_mul_assoc, map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_sub,
          RingHom.id_apply] }
  change err a ∈ span K (B '' {i | i.1 < OrderDual.toDual k})
  have hmem_span : a ∈ span K (Set.range Z) := by
    rw [Z.span_eq]; exact Submodule.mem_top
  induction hmem_span using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    change Z b * B ⟨OrderDual.toDual k, s, t⟩ -
        ∑ u, rLin u (Z b) • B ⟨OrderDual.toDual k, u, t⟩ ∈
      span K (B '' {i | i.1 < OrderDual.toDual k})
    by_cases hk0 : k.1 = 0
    · simpa only [rLin, hk0, ↓reduceDIte] using
        pathCellularBasis_exists_mul_zero K hn k hk0 s t b
    · by_cases hkn : k.1 = n
      · have hr : ∀ u, rLin u (Z b) = Z.coord (.inl ⟨n - 1, by omega⟩) (Z b) := fun u ↦ by
          dsimp only [rLin]
          rw [dite_eq_right hk0, dite_eq_left hkn]
        simp_rw [hr]
        exact pathCellularBasis_exists_mul_last K hn k hkn s t b
      · have h0lt : 0 < k.1 := Nat.pos_of_ne_zero hk0
        obtain ⟨i, hki⟩ : ∃ i : Fin (n - 1), k.1 = i.1 + 1 :=
          ⟨⟨k.1 - 1, by omega⟩, (Nat.sub_add_cancel h0lt).symm⟩
        have hki1 : k.1 - 1 = i.1 := by rw [hki, Nat.add_sub_cancel]
        have hi_fin : (⟨k.1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext hki1
        have hk_fin : (⟨k.1, lt_of_le_of_ne (by have := k.isLt; omega) hkn⟩ : Fin n) =
            ⟨i.1 + 1, by omega⟩ := Fin.ext hki
        have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
        rcases hfin2 s.1 with hs | hs
        · simpa only [rLin, hk0, hkn, hs, hki1, ↓reduceDIte, ↓reduceIte] using
            pathCellularBasis_exists_mul_mid_s0 K hn k hk0 hkn i hki s t hs b
        · simpa only [rLin, hk0, hkn, hs, hi_fin, hk_fin, ↓reduceDIte, ↓reduceIte,
              one_ne_zero] using
            pathCellularBasis_exists_mul_mid_s1 K hn k hk0 hkn i hki s t hs b
  | zero =>
    change 0 * B ⟨OrderDual.toDual k, s, t⟩ -
      ∑ u, rLin u 0 • B ⟨OrderDual.toDual k, u, t⟩ ∈ _
    simp
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    simpa [err, map_add] using this
  | smul c x _ hx =>
    have := Submodule.smul_mem _ c hx
    simpa [err, map_smul] using this

/-- The Graham–Lehrer cellular basis of the linear-quiver zigzag algebra ($n \ge 2$) from
Example 1 (`main.tex` lines 521–532), indexed by $\Lambda = (\mathrm{Fin}\, (n + 1))^{\mathrm{op}}$.
-/
noncomputable def pathCellularBasis (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) :
    CellularBasis K (nonisolatedZigzagQuotient K (SimpleGraph.pathGraph n))
      (pathCellIdx n) where
  basis := (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)).reindex
    (pathCellToZigzagIndex n hn).symm
  antiInvolution := zigzagAntiInvolution K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
  unop_antiInvolution_basis μ s t := by
    simp only [Basis.reindex_apply, Equiv.symm_symm]
    change (zigzagAntiInvolution K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
      (zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (pathCellToZigzagIndex n hn ⟨μ, s, t⟩))).unop =
      zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (pathCellToZigzagIndex n hn ⟨μ, t, s⟩)
    rw [unop_zigzagAntiInvolution_zigzagBasis]
    congr 1
    revert s t
    obtain ⟨k, hμ⟩ : ∃ k : Fin (n + 1), μ = OrderDual.toDual k := ⟨OrderDual.ofDual μ, rfl⟩
    subst μ
    intro s t
    by_cases hk0 : k.1 = 0
    · rw [pathCellToZigzagIndex_of_fst_eq_zero hn hk0, pathCellToZigzagIndex_of_fst_eq_zero hn hk0]
      rfl
    · by_cases hkn : k.1 = n
      · rw [pathCellToZigzagIndex_of_fst_eq_last hn hkn,
          pathCellToZigzagIndex_of_fst_eq_last hn hkn]
        rfl
      · have h0k : 0 < k.1 := Nat.pos_of_ne_zero hk0
        obtain ⟨i, hi⟩ : ∃ i : Fin (n - 1), k.1 = i.1 + 1 :=
          ⟨⟨k.1 - 1, by omega⟩, (Nat.sub_add_cancel h0k).symm⟩
        rw [pathCellToZigzagIndex_of_mid hn hk0 hkn i hi,
          pathCellToZigzagIndex_of_mid hn hk0 hkn i hi]
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
        rcases hfin2 s.1 with hs | hs <;> rcases hfin2 t.1 with ht | ht <;>
          simp [hs, ht]
  exists_mul_basis a μ s := pathCellularBasis_exists_mul K hn a μ s

theorem pathCellularBasis_basis_apply (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (p : Σ μ : (Fin (n + 1))ᵒᵈ, pathCellIdx n μ × pathCellIdx n μ) :
    (pathCellularBasis K hn).basis p =
      zigzagBasis K (SimpleGraph.pathGraph n) (pathGraph_noIsolated hn)
        (pathCellToZigzagIndex n hn p) := by
  rw [pathCellularBasis]
  simp only [Basis.reindex_apply, Equiv.symm_symm]

theorem pathCellularBasis_basis_zero (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (s t : pathCellIdx n (OrderDual.toDual 0)) :
    (pathCellularBasis K hn).basis ⟨OrderDual.toDual 0, s, t⟩ =
      pathIdempotent K n ⟨0, by omega⟩ := by
  rw [pathCellularBasis_basis_apply, pathCellToZigzagIndex_zero hn s t, zigzagBasis_apply,
    zigzagBasisFun_inl, pathIdempotent_def]

@[simp]
theorem pathCellularBasis_basis_last (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n)
    (s t : pathCellIdx n (OrderDual.toDual (Fin.last n))) :
    (pathCellularBasis K hn).basis ⟨OrderDual.toDual (Fin.last n), s, t⟩ =
      pathVolume K n ⟨n - 1, by omega⟩ := by
  rw [pathCellularBasis_basis_apply, pathCellToZigzagIndex_last hn s t, zigzagBasis_apply,
    zigzagBasisFun_inr_inr, pathVolume_def]

theorem pathCellularBasis_basis_mid (K : Type*) [Field K] {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (s t : pathCellIdx n (OrderDual.toDual ⟨i.1 + 1, by omega⟩)) :
    (pathCellularBasis K hn).basis ⟨OrderDual.toDual ⟨i.1 + 1, by omega⟩, s, t⟩ =
      if s.1 = 0 then
        if t.1 = 0 then pathVolume K n ⟨i.1, by omega⟩
        else pathFwdArrow K i
      else
        if t.1 = 0 then pathBwdArrow K i
        else pathIdempotent K n ⟨i.1 + 1, by omega⟩ := by
  rw [pathCellularBasis_basis_apply, pathCellToZigzagIndex_mid hn i s t, zigzagBasis_apply]
  split_ifs <;>
    simp [zigzagBasisFun_inl, zigzagBasisFun_inr_inl, zigzagBasisFun_inr_inr,
      pathIdempotent_def, pathFwdArrow_def, pathBwdArrow_def, pathVolume_def]

end Papers.arxiv_0911_4576
