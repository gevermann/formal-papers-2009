module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifang Zhang and Junde Wu,
   "The Drazin inverse of the linear combinations of two idempotents in the Banach algebra",
   arXiv:0906.1406 (v1), https://arxiv.org/abs/0906.1406. Original paper copyright (c) 2009 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Concrete Operator-Algebra Models for Combinations of Two Idempotents

This module constructs genuine bounded linear operator models on complex Hilbert spaces for the
examples and algebraic regimes studied in Shifang Zhang and Junde Wu, *The Drazin inverse of the
linear combinations of two idempotents in the Banach algebra* (`arXiv:0906.1406v1`).

First, we build an API `ContinuousLinearMap.prodLpBlock` for bounded $2 \times 2$ block operators
$\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ acting on the $L^2$ direct sum `WithLp 2 (E × F)`
of normed spaces, establishing coordinate evaluation, extensionality, and ring-operation formulas.

Second, on the infinite-dimensional complex Hilbert space `ell2Space` ($\ell_2(\mathbb{N},
\mathbb{C})$) and its iterated $L^2$ direct sums `ell2Pair` ($H_2 = \ell_2 \oplus_2 \ell_2$) and
`ell2Quad` ($H_4 = H_2 \oplus_2 H_2$), whose bounded operator algebras carry Mathlib's unital
complex Banach-$*$ / $C^*$-algebra structure, we formalize both the literal printed operator
`ContinuousLinearMap.zeroCornerBlock` and the repaired idempotent operator
`ContinuousLinearMap.nilpotentCornerBlock`.

Third, we formalize the $5 \times 5$ complex matrix idempotents `Matrix.fin5DiagTwoIdempotent` and
`Matrix.fin5SubabsorberIdempotent` together with their bounded-operator lifts
`ContinuousLinearMap.fin5DiagTwoOp` and `ContinuousLinearMap.fin5SubabsorberOp` on
`EuclideanSpace ℂ (Fin 5)` via the algebra equivalence `Matrix.toEuclideanCLM`.

Finally, we construct infinite-dimensional idempotent operator pairs on `ell2Pair` witnessing all
remaining algebraic regimes in the paper ($PQP = 0$ with $PQ \neq QP$, $PQ = QP$ and $PQP = Q$,
and $PQP = PQ$ with $PQ \neq QPQ$).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_0906_1406`.

* `ContinuousLinearMap.prodLpBlock`: bounded $2 \times 2$ block operator on `WithLp 2 (E × F)`,
  with `prodLpBlock_eq_iff`, `prodLpBlock_one`, `prodLpBlock_add`, and `prodLpBlock_mul`.
* `ell2Space`, `ell2Pair`, `ell2Quad`, `one_ne_zero_ell2Space`: complex Hilbert spaces
  $\ell_2(\mathbb{N}, \mathbb{C})$, $H_2 = \ell_2 \oplus_2 \ell_2$, and $H_4 = H_2 \oplus_2 H_2$.
* `ContinuousLinearMap.zeroCornerBlock`, `ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock`,
  `ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock_one`: literal block operator with zero
  $(2, 2)$ corner and proof that it is non-idempotent whenever $TS \neq 0$.
* `ContinuousLinearMap.fstBlockProj`, `ContinuousLinearMap.nilpotentCornerBlock`,
  `ContinuousLinearMap.fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj`,
  `ContinuousLinearMap.fstBlockProj_add_qpq_ne_pq_add_qp`,
  `ContinuousLinearMap.fstBlockProj_ne_qpq_nilpotentCornerBlock`: repaired $4 \times 4$ block
  idempotents on `ell2Quad` satisfying $P^2 = P$, $Q^2 = Q$, $PQP = P$, $P + QPQ \neq PQ + QP$,
  and $P \neq QPQ$.
* `Matrix.fin5DiagTwoIdempotent`, `Matrix.fin5SubabsorberIdempotent`, `Matrix.toEuclideanCLM`,
  `ContinuousLinearMap.fin5DiagTwoOp`, `ContinuousLinearMap.fin5SubabsorberOp`: $5 \times 5$
  idempotent matrices and bounded operators on $\mathbb{C}^5$ satisfying $pq = p$, $pqp = p$,
  $qpq - q \neq p - q$, and $p \neq qpq$.
* `ContinuousLinearMap.sndBlockProj`, `ContinuousLinearMap.upperShearProj`,
  `ContinuousLinearMap.lowerShearProj`, `ContinuousLinearMap.fstPairProj`: infinite-dimensional
  idempotent witnesses on `ell2Pair` for the $PQP = 0$, commuting, and $PQP = PQ \neq QPQ$ regimes.

## Source correspondence

* Example 2.7 (`arXiv:0906.1406v1`, `main.tex` lines 373–395): `ContinuousLinearMap.upperLeftBlock`,
  `ContinuousLinearMap.lowerLeftBlock`, `ContinuousLinearMap.fstBlockProj`,
  `ContinuousLinearMap.zeroCornerBlock`, `ContinuousLinearMap.nilpotentCornerBlock`,
  `ContinuousLinearMap.fstBlockProj_add_qpq_sub_pq_add_qp`,
  `ContinuousLinearMap.fstBlockProj_add_qpq_ne_pq_add_qp`.
* Example 2.8 (`arXiv:0906.1406v1`, `main.tex` lines 397–410): `Matrix.fin5DiagTwoIdempotent`,
  `Matrix.fin5SubabsorberIdempotent`, `ContinuousLinearMap.fin5DiagTwoOp`,
  `ContinuousLinearMap.fin5SubabsorberOp`,
  `ContinuousLinearMap.fin5SubabsorberOp_mul_fin5DiagTwoOp_mul_fin5SubabsorberOp_sub`,
  `ContinuousLinearMap.fin5SubabsorberOp_qpq_sub_ne_sub`.
* Infinite-dimensional Hilbert-space witnesses for Theorem 2.1 (`main.tex` lines 119–126),
  Theorem 2.4 & Corollary 2.5 (`main.tex` lines 288–348), and Theorem 3.3$'$ (`main.tex` lines
  445–451): `ContinuousLinearMap.sndBlockProj_mul_upperShearProj_mul_sndBlockProj`,
  `ContinuousLinearMap.commute_fstPairProj_sndBlockProj`,
  `ContinuousLinearMap.lowerShearProj_mul_fstPairProj_ne_qpq`.

## Formalization notes

* **Example 2.7 (`arXiv:0906.1406v1`, `main.tex` lines 382–387)**: On line 382, the block operator
  on $H_2 \oplus H_2$ is written as $Q = \begin{pmatrix} I & A \\ B & 0 \end{pmatrix}$ with zero
  $(2, 2)$ entry, where $A = \begin{pmatrix} S & 0 \\ 0 & 0 \end{pmatrix}$,
  $B = \begin{pmatrix} 0 & 0 \\ T & 0 \end{pmatrix}$, and $TS \neq 0$, and line 387 states
  $Q^2 = Q$. Because $AB = 0$ and $BA = \begin{pmatrix} 0 & 0 \\ TS & 0 \end{pmatrix} \neq 0$, the
  square of the printed operator is $\begin{pmatrix} I & A \\ B & BA \end{pmatrix} \neq Q$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.zeroCornerBlock_sq`,
  `Papers.arxiv_0906_1406.ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock`, and the
  concrete specialization
  `Papers.arxiv_0906_1406.ContinuousLinearMap.not_isIdempotentElem_zeroCornerBlock_one` at
  $S = T = I$). Setting the $(2, 2)$ entry to $BA$, i.e.
  $Q = \begin{pmatrix} I & A \\ B & BA \end{pmatrix}$
  (`Papers.arxiv_0906_1406.ContinuousLinearMap.nilpotentCornerBlock`), yields $Q^2 = Q$ via
  $(BA)^2 = 0$ and preserves all subsequent identities on lines 387–395, including $PQP = P$ and
  $P + QPQ - (PQ + QP) = \begin{pmatrix} 0 & 0 \\ 0 & BA \end{pmatrix} \neq 0$.
-/

public section

namespace Papers.arxiv_0906_1406

/-! ### Bounded $2 \times 2$ block operators on $L^2$ direct sums -/

namespace ContinuousLinearMap

private theorem ext_withLp_prod {E F : Type*} {x y : WithLp 2 (E × F)}
    (hfst : x.fst = y.fst) (hsnd : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (E × F)).injective (Prod.ext hfst hsnd)

section ProdLpBlock

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The bounded $2 \times 2$ block operator $\begin{pmatrix} A & B \\ C & D \end{pmatrix}$ acting
on the $L^2$ product space `WithLp 2 (E × F)` by $(x, y) \mapsto (Ax + By, Cx + Dy)$. -/
@[expose] noncomputable def prodLpBlock
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F) :
    WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 𝕜 E F) + B.comp (WithLp.sndL 2 𝕜 E F)).prod
      (C.comp (WithLp.fstL 2 𝕜 E F) + D.comp (WithLp.sndL 2 𝕜 E F)))

/-- Explicit composite definition of `ContinuousLinearMap.prodLpBlock` in terms of coordinate
projections and `WithLp.prodContinuousLinearEquiv`. -/
theorem prodLpBlock_def
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F) :
    prodLpBlock A B C D =
      (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap.comp
        ((A.comp (WithLp.fstL 2 𝕜 E F) + B.comp (WithLp.sndL 2 𝕜 E F)).prod
          (C.comp (WithLp.fstL 2 𝕜 E F) + D.comp (WithLp.sndL 2 𝕜 E F))) :=
  rfl

@[simp, grind =]
theorem prodLpBlock_apply_fst
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F)
    (x : WithLp 2 (E × F)) :
    (prodLpBlock A B C D x).fst = A x.fst + B x.snd :=
  rfl

@[simp, grind =]
theorem prodLpBlock_apply_snd
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F)
    (x : WithLp 2 (E × F)) :
    (prodLpBlock A B C D x).snd = C x.fst + D x.snd :=
  rfl

/-- Two $2 \times 2$ block operators on `WithLp 2 (E × F)` are equal if and only if all four block
entries are equal. -/
@[simp]
theorem prodLpBlock_eq_iff
    {A₁ A₂ : E →L[𝕜] E} {B₁ B₂ : F →L[𝕜] E}
    {C₁ C₂ : E →L[𝕜] F} {D₁ D₂ : F →L[𝕜] F} :
    prodLpBlock A₁ B₁ C₁ D₁ = prodLpBlock A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext e
      have he := congrArg WithLp.fst (DFunLike.congr_fun h (WithLp.toLp 2 (e, 0)))
      simpa using he
    · ext f
      have hf := congrArg WithLp.fst (DFunLike.congr_fun h (WithLp.toLp 2 (0, f)))
      simpa using hf
    · ext e
      have he := congrArg WithLp.snd (DFunLike.congr_fun h (WithLp.toLp 2 (e, 0)))
      simpa using he
    · ext f
      have hf := congrArg WithLp.snd (DFunLike.congr_fun h (WithLp.toLp 2 (0, f)))
      simpa using hf
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

@[simp]
theorem prodLpBlock_zero :
    prodLpBlock (0 : E →L[𝕜] E) (0 : F →L[𝕜] E) (0 : E →L[𝕜] F) (0 : F →L[𝕜] F) = 0 := by
  ext x : 1
  apply ext_withLp_prod <;> simp

@[simp]
theorem prodLpBlock_eq_zero_iff
    {A : E →L[𝕜] E} {B : F →L[𝕜] E} {C : E →L[𝕜] F} {D : F →L[𝕜] F} :
    prodLpBlock A B C D = 0 ↔ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  rw [← prodLpBlock_zero (𝕜 := 𝕜) (E := E) (F := F), prodLpBlock_eq_iff]

@[simp]
theorem prodLpBlock_one :
    prodLpBlock (1 : E →L[𝕜] E) (0 : F →L[𝕜] E) (0 : E →L[𝕜] F) (1 : F →L[𝕜] F) = 1 := by
  ext x : 1
  apply ext_withLp_prod <;> simp

@[simp]
theorem prodLpBlock_add
    (A₁ : E →L[𝕜] E) (B₁ : F →L[𝕜] E) (C₁ : E →L[𝕜] F) (D₁ : F →L[𝕜] F)
    (A₂ : E →L[𝕜] E) (B₂ : F →L[𝕜] E) (C₂ : E →L[𝕜] F) (D₂ : F →L[𝕜] F) :
    prodLpBlock A₁ B₁ C₁ D₁ + prodLpBlock A₂ B₂ C₂ D₂ =
      prodLpBlock (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext x : 1
  apply ext_withLp_prod <;> simp [add_add_add_comm]

@[simp]
theorem prodLpBlock_sub
    (A₁ : E →L[𝕜] E) (B₁ : F →L[𝕜] E) (C₁ : E →L[𝕜] F) (D₁ : F →L[𝕜] F)
    (A₂ : E →L[𝕜] E) (B₂ : F →L[𝕜] E) (C₂ : E →L[𝕜] F) (D₂ : F →L[𝕜] F) :
    prodLpBlock A₁ B₁ C₁ D₁ - prodLpBlock A₂ B₂ C₂ D₂ =
      prodLpBlock (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext x : 1
  apply ext_withLp_prod <;> simp [sub_add_sub_comm]

@[simp]
theorem prodLpBlock_neg
    (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F) :
    -prodLpBlock A B C D = prodLpBlock (-A) (-B) (-C) (-D) := by
  ext x : 1
  apply ext_withLp_prod <;> simp [neg_add_rev, add_comm]

@[simp]
theorem prodLpBlock_smul
    (c : 𝕜) (A : E →L[𝕜] E) (B : F →L[𝕜] E) (C : E →L[𝕜] F) (D : F →L[𝕜] F) :
    c • prodLpBlock A B C D = prodLpBlock (c • A) (c • B) (c • C) (c • D) := by
  ext x : 1
  apply ext_withLp_prod <;> simp [smul_add]

/-- Composition of two $2 \times 2$ block operators on `WithLp 2 (E × F)` follows $2 \times 2$
operator matrix multiplication. -/
theorem prodLpBlock_comp
    (A₁ : E →L[𝕜] E) (B₁ : F →L[𝕜] E) (C₁ : E →L[𝕜] F) (D₁ : F →L[𝕜] F)
    (A₂ : E →L[𝕜] E) (B₂ : F →L[𝕜] E) (C₂ : E →L[𝕜] F) (D₂ : F →L[𝕜] F) :
    (prodLpBlock A₁ B₁ C₁ D₁).comp (prodLpBlock A₂ B₂ C₂ D₂) =
      prodLpBlock (A₁.comp A₂ + B₁.comp C₂) (A₁.comp B₂ + B₁.comp D₂)
        (C₁.comp A₂ + D₁.comp C₂) (C₁.comp B₂ + D₁.comp D₂) := by
  ext x : 1
  apply ext_withLp_prod <;> simp [add_add_add_comm]

end ProdLpBlock

section ProdLpBlockSame

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Multiplication of $2 \times 2$ block operators on `WithLp 2 (E × E)` is given by $2 \times 2$
block matrix multiplication in the endomorphism algebra `E →L[𝕜] E`. -/
@[simp]
theorem prodLpBlock_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : E →L[𝕜] E) :
    prodLpBlock A₁ B₁ C₁ D₁ * prodLpBlock A₂ B₂ C₂ D₂ =
      prodLpBlock (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) :=
  prodLpBlock_comp A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂

end ProdLpBlockSame

end ContinuousLinearMap

/-! ### Hilbert spaces $\ell_2$, $H_2 = \ell_2 \oplus_2 \ell_2$, and $H_4 = H_2 \oplus_2 H_2$ -/

/-- The infinite-dimensional complex sequence Hilbert space $\ell_2(\mathbb{N}, \mathbb{C})$. -/
abbrev ell2Space : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The $L^2$ direct sum $H_2 = \ell_2 \oplus_2 \ell_2$ of two copies of `ell2Space`. -/
abbrev ell2Pair : Type := WithLp 2 (ell2Space × ell2Space)

/-- The $L^2$ direct sum $H_4 = H_2 \oplus_2 H_2$ of two copies of `ell2Pair`. -/
abbrev ell2Quad : Type := WithLp 2 (ell2Pair × ell2Pair)

/-- The identity bounded linear operator on `ell2Space` is nonzero. -/
theorem one_ne_zero_ell2Space : (1 : ell2Space →L[ℂ] ell2Space) ≠ 0 := by
  intro h
  have heval :
      ((1 : ell2Space →L[ℂ] ell2Space) (lp.single 2 0 (1 : ℂ))) 0 =
        ((0 : ell2Space →L[ℂ] ell2Space) (lp.single 2 0 (1 : ℂ))) 0 := by
    rw [h]
  simp at heval

namespace ContinuousLinearMap

/-- The identity bounded linear operator on `ell2Pair` is nonzero. -/
theorem one_ne_zero_ell2Pair : (1 : ell2Pair →L[ℂ] ell2Pair) ≠ 0 := by
  intro h
  rw [← prodLpBlock_one, prodLpBlock_eq_zero_iff] at h
  exact one_ne_zero_ell2Space h.1

/-- The upper-left $2 \times 2$ block operator $\begin{pmatrix} S & 0 \\ 0 & 0 \end{pmatrix}$ on
`ell2Pair`. -/
@[expose] noncomputable def upperLeftBlock (S : ell2Space →L[ℂ] ell2Space) :
    ell2Pair →L[ℂ] ell2Pair :=
  prodLpBlock S 0 0 0

/-- Explicit block formula for `ContinuousLinearMap.upperLeftBlock`. -/
theorem upperLeftBlock_def (S : ell2Space →L[ℂ] ell2Space) :
    upperLeftBlock S = prodLpBlock S 0 0 0 :=
  rfl

/-- The lower-left $2 \times 2$ block operator $\begin{pmatrix} 0 & 0 \\ T & 0 \end{pmatrix}$ on
`ell2Pair`. -/
@[expose] noncomputable def lowerLeftBlock (T : ell2Space →L[ℂ] ell2Space) :
    ell2Pair →L[ℂ] ell2Pair :=
  prodLpBlock 0 0 T 0

/-- Explicit block formula for `ContinuousLinearMap.lowerLeftBlock`. -/
theorem lowerLeftBlock_def (T : ell2Space →L[ℂ] ell2Space) :
    lowerLeftBlock T = prodLpBlock 0 0 T 0 :=
  rfl

/-- The projection $\begin{pmatrix} I & 0 \\ 0 & 0 \end{pmatrix}$ onto the first $H_2$ summand of
`ell2Quad`. -/
@[expose] noncomputable def fstBlockProj : ell2Quad →L[ℂ] ell2Quad :=
  prodLpBlock 1 0 0 0

/-- Explicit block formula for `ContinuousLinearMap.fstBlockProj`. -/
theorem fstBlockProj_def : fstBlockProj = prodLpBlock 1 0 0 0 :=
  rfl

/-- The literal $2 \times 2$ block operator $\begin{pmatrix} I & A \\ B & 0 \end{pmatrix}$ on
`ell2Quad` with zero $(2, 2)$ block entry, where $A = \mathrm{upperLeftBlock}(S)$ and
$B = \mathrm{lowerLeftBlock}(T)$. -/
@[expose] noncomputable def zeroCornerBlock (S T : ell2Space →L[ℂ] ell2Space) :
    ell2Quad →L[ℂ] ell2Quad :=
  prodLpBlock 1 (upperLeftBlock S) (lowerLeftBlock T) 0

/-- Explicit block formula for `ContinuousLinearMap.zeroCornerBlock`. -/
theorem zeroCornerBlock_def (S T : ell2Space →L[ℂ] ell2Space) :
    zeroCornerBlock S T = prodLpBlock 1 (upperLeftBlock S) (lowerLeftBlock T) 0 :=
  rfl

/-- The repaired idempotent $2 \times 2$ block operator
$\begin{pmatrix} I & A \\ B & BA \end{pmatrix}$ on `ell2Quad`, where
$A = \mathrm{upperLeftBlock}(S)$ and $B = \mathrm{lowerLeftBlock}(T)$. -/
@[expose] noncomputable def nilpotentCornerBlock (S T : ell2Space →L[ℂ] ell2Space) :
    ell2Quad →L[ℂ] ell2Quad :=
  prodLpBlock 1 (upperLeftBlock S) (lowerLeftBlock T) (lowerLeftBlock T * upperLeftBlock S)

/-- Explicit block formula for `ContinuousLinearMap.nilpotentCornerBlock`. -/
theorem nilpotentCornerBlock_def (S T : ell2Space →L[ℂ] ell2Space) :
    nilpotentCornerBlock S T =
      prodLpBlock 1 (upperLeftBlock S) (lowerLeftBlock T) (lowerLeftBlock T * upperLeftBlock S) :=
  rfl

/-- The product $\mathrm{lowerLeftBlock}(T) \cdot \mathrm{upperLeftBlock}(S)$ places $TS$ in the
lower-left corner of `ell2Pair`. -/
@[simp]
theorem lowerLeftBlock_mul_upperLeftBlock (S T : ell2Space →L[ℂ] ell2Space) :
    lowerLeftBlock T * upperLeftBlock S = prodLpBlock 0 0 (T * S) 0 := by
  simp [lowerLeftBlock_def, upperLeftBlock_def]

/-- Whenever $TS \neq 0$ on `ell2Space`, the product
$\mathrm{lowerLeftBlock}(T) \cdot \mathrm{upperLeftBlock}(S)$ is nonzero. -/
theorem lowerLeftBlock_mul_upperLeftBlock_ne_zero
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    lowerLeftBlock T * upperLeftBlock S ≠ 0 := by
  simp [hTS]

/-- The product $\mathrm{lowerLeftBlock}(T) \cdot \mathrm{upperLeftBlock}(S)$ has square zero. -/
theorem lowerLeftBlock_mul_upperLeftBlock_sq (S T : ell2Space →L[ℂ] ell2Space) :
    (lowerLeftBlock T * upperLeftBlock S) ^ 2 = 0 := by
  rw [sq]
  simp [lowerLeftBlock_def, upperLeftBlock_def]

/-- The reverse product $\mathrm{upperLeftBlock}(S) \cdot \mathrm{lowerLeftBlock}(T)$ vanishes. -/
@[simp]
theorem upperLeftBlock_mul_lowerLeftBlock (S T : ell2Space →L[ℂ] ell2Space) :
    upperLeftBlock S * lowerLeftBlock T = 0 := by
  simp [upperLeftBlock_def, lowerLeftBlock_def]

/-- Squaring `zeroCornerBlock S T` yields `nilpotentCornerBlock S T`, acquiring the $(2, 2)$ block
entry $\mathrm{lowerLeftBlock}(T) \cdot \mathrm{upperLeftBlock}(S)$. -/
theorem zeroCornerBlock_sq (S T : ell2Space →L[ℂ] ell2Space) :
    zeroCornerBlock S T ^ 2 = nilpotentCornerBlock S T := by
  rw [sq, zeroCornerBlock_def, nilpotentCornerBlock_def, prodLpBlock_mul]
  simp

/-- Whenever $TS \neq 0$, the block operator `zeroCornerBlock S T` with zero $(2, 2)$ entry is not
idempotent on `ell2Quad`. -/
theorem not_isIdempotentElem_zeroCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    ¬ IsIdempotentElem (zeroCornerBlock S T) := by
  rw [IsIdempotentElem, ← sq, zeroCornerBlock_sq, zeroCornerBlock_def, nilpotentCornerBlock_def,
    prodLpBlock_eq_iff]
  rintro ⟨-, -, -, hcorner⟩
  exact lowerLeftBlock_mul_upperLeftBlock_ne_zero hTS hcorner

/-- The product $1 \cdot 1$ in `ell2Space →L[ℂ] ell2Space` is nonzero. -/
theorem mul_self_one_ne_zero_ell2Space : (1 : ell2Space →L[ℂ] ell2Space) * 1 ≠ 0 := by
  simpa using one_ne_zero_ell2Space

/-- Concrete specialization at $S = T = 1$: `zeroCornerBlock 1 1` is not idempotent on
`ell2Quad`. -/
theorem not_isIdempotentElem_zeroCornerBlock_one :
    ¬ IsIdempotentElem (zeroCornerBlock 1 1) :=
  not_isIdempotentElem_zeroCornerBlock mul_self_one_ne_zero_ell2Space

/-- The block projection `fstBlockProj` on `ell2Quad` is idempotent. -/
theorem isIdempotentElem_fstBlockProj : IsIdempotentElem fstBlockProj := by
  rw [IsIdempotentElem, fstBlockProj_def, prodLpBlock_mul]
  simp

/-- For any bounded operators $S, T$ on `ell2Space`, `nilpotentCornerBlock S T` is idempotent on
`ell2Quad`. -/
theorem isIdempotentElem_nilpotentCornerBlock (S T : ell2Space →L[ℂ] ell2Space) :
    IsIdempotentElem (nilpotentCornerBlock S T) := by
  rw [IsIdempotentElem]
  simp [nilpotentCornerBlock_def, upperLeftBlock_def, lowerLeftBlock_def]

/-- The block idempotents `P = fstBlockProj` and `Q = nilpotentCornerBlock S T` satisfy
$PQP = P$. -/
theorem fstBlockProj_mul_nilpotentCornerBlock_mul_fstBlockProj
    (S T : ell2Space →L[ℂ] ell2Space) :
    fstBlockProj * nilpotentCornerBlock S T * fstBlockProj = fstBlockProj := by
  simp [fstBlockProj_def, nilpotentCornerBlock_def]

/-- For `P = fstBlockProj` and `Q = nilpotentCornerBlock S T`, the difference
$P + QPQ - (PQ + QP)$ concentrates `lowerLeftBlock T * upperLeftBlock S` in the $(2, 2)$ block. -/
theorem fstBlockProj_add_qpq_sub_pq_add_qp (S T : ell2Space →L[ℂ] ell2Space) :
    fstBlockProj + nilpotentCornerBlock S T * fstBlockProj * nilpotentCornerBlock S T -
        (fstBlockProj * nilpotentCornerBlock S T + nilpotentCornerBlock S T * fstBlockProj) =
      prodLpBlock 0 0 0 (lowerLeftBlock T * upperLeftBlock S) := by
  simp [fstBlockProj_def, nilpotentCornerBlock_def]

/-- Whenever $TS \neq 0$, `P = fstBlockProj` and `Q = nilpotentCornerBlock S T` satisfy
$P + QPQ \neq PQ + QP$. -/
theorem fstBlockProj_add_qpq_ne_pq_add_qp
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    fstBlockProj + nilpotentCornerBlock S T * fstBlockProj * nilpotentCornerBlock S T ≠
      fstBlockProj * nilpotentCornerBlock S T + nilpotentCornerBlock S T * fstBlockProj := by
  rw [← sub_ne_zero, fstBlockProj_add_qpq_sub_pq_add_qp]
  simp [hTS]

/-- Whenever $TS \neq 0$, `P = fstBlockProj` and `Q = nilpotentCornerBlock S T` satisfy
$P \neq QPQ$. -/
theorem fstBlockProj_ne_qpq_nilpotentCornerBlock
    {S T : ell2Space →L[ℂ] ell2Space} (hTS : T * S ≠ 0) :
    fstBlockProj ≠ nilpotentCornerBlock S T * fstBlockProj * nilpotentCornerBlock S T := by
  intro h
  have h' :
      prodLpBlock (1 : ell2Pair →L[ℂ] ell2Pair) 0 0 0 =
        prodLpBlock 1 (upperLeftBlock S) (lowerLeftBlock T)
          (lowerLeftBlock T * upperLeftBlock S) := by
    simpa [fstBlockProj_def, nilpotentCornerBlock_def] using h
  rw [prodLpBlock_eq_iff] at h'
  exact lowerLeftBlock_mul_upperLeftBlock_ne_zero hTS h'.2.2.2.symm

end ContinuousLinearMap

/-! ### $5 \times 5$ idempotent matrices and bounded operators on $\mathbb{C}^5$ -/

namespace Matrix

/-- The $5 \times 5$ complex idempotent matrix with $1$ at $(0, 0)$ and $(1, 1)$ and $0$
elsewhere. -/
@[expose] def fin5DiagTwoIdempotent : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0

/-- Explicit entrywise definition of `Matrix.fin5DiagTwoIdempotent`. -/
theorem fin5DiagTwoIdempotent_def :
    fin5DiagTwoIdempotent =
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0 :=
  rfl

@[simp]
theorem fin5DiagTwoIdempotent_apply (i j : Fin 5) :
    fin5DiagTwoIdempotent i j = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0 :=
  rfl

/-- The $5 \times 5$ complex idempotent matrix with $1$ at $(0, 0)$, $(1, 1)$, $(3, 1)$, and
$(4, 4)$, and $0$ elsewhere. -/
@[expose] def fin5SubabsorberIdempotent : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.of fun i j ↦
    if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 4) then 1 else 0

/-- Explicit entrywise definition of `Matrix.fin5SubabsorberIdempotent`. -/
theorem fin5SubabsorberIdempotent_def :
    fin5SubabsorberIdempotent =
      Matrix.of fun i j ↦
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 4) then 1 else 0 :=
  rfl

@[simp]
theorem fin5SubabsorberIdempotent_apply (i j : Fin 5) :
    fin5SubabsorberIdempotent i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) ∨ (i = 3 ∧ j = 1) ∨ (i = 4 ∧ j = 4) then 1 else 0 :=
  rfl

/-- `Matrix.fin5DiagTwoIdempotent` is idempotent in `Matrix (Fin 5) (Fin 5) ℂ`. -/
theorem isIdempotentElem_fin5DiagTwoIdempotent : IsIdempotentElem fin5DiagTwoIdempotent := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Square identity `p ^ 2 = p` for `Matrix.fin5DiagTwoIdempotent`. -/
@[simp]
theorem fin5DiagTwoIdempotent_sq : fin5DiagTwoIdempotent ^ 2 = fin5DiagTwoIdempotent := by
  rw [sq, isIdempotentElem_fin5DiagTwoIdempotent.eq]

/-- `Matrix.fin5SubabsorberIdempotent` is idempotent in `Matrix (Fin 5) (Fin 5) ℂ`. -/
theorem isIdempotentElem_fin5SubabsorberIdempotent :
    IsIdempotentElem fin5SubabsorberIdempotent := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

/-- Square identity `q ^ 2 = q` for `Matrix.fin5SubabsorberIdempotent`. -/
@[simp]
theorem fin5SubabsorberIdempotent_sq :
    fin5SubabsorberIdempotent ^ 2 = fin5SubabsorberIdempotent := by
  rw [sq, isIdempotentElem_fin5SubabsorberIdempotent.eq]

/-- Right-absorption identity `p * q = p` for `Matrix.fin5DiagTwoIdempotent` and
`Matrix.fin5SubabsorberIdempotent`. -/
@[simp]
theorem fin5DiagTwoIdempotent_mul_fin5SubabsorberIdempotent :
    fin5DiagTwoIdempotent * fin5SubabsorberIdempotent = fin5DiagTwoIdempotent := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five]

/-- Sandwich identity `p * q * p = p` for `Matrix.fin5DiagTwoIdempotent` and
`Matrix.fin5SubabsorberIdempotent`. -/
theorem fin5DiagTwo_mul_fin5Subabsorber_mul_fin5DiagTwo :
    fin5DiagTwoIdempotent * fin5SubabsorberIdempotent * fin5DiagTwoIdempotent =
      fin5DiagTwoIdempotent := by
  rw [fin5DiagTwoIdempotent_mul_fin5SubabsorberIdempotent,
    isIdempotentElem_fin5DiagTwoIdempotent.eq]

/-- For `p = fin5DiagTwoIdempotent` and `q = fin5SubabsorberIdempotent`, the matrix
`q * p * q - q` has `-1` at `(4, 4)` and `0` elsewhere. -/
theorem fin5Subabsorber_mul_fin5DiagTwo_mul_fin5Subabsorber_sub :
    fin5SubabsorberIdempotent * fin5DiagTwoIdempotent * fin5SubabsorberIdempotent -
        fin5SubabsorberIdempotent =
      Matrix.single 4 4 (-1) := by
  rw [mul_assoc, fin5DiagTwoIdempotent_mul_fin5SubabsorberIdempotent]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- For `p = fin5DiagTwoIdempotent` and `q = fin5SubabsorberIdempotent`, `q * p * q - q ≠ p - q`. -/
theorem fin5Subabsorber_qpq_sub_ne_sub :
    fin5SubabsorberIdempotent * fin5DiagTwoIdempotent * fin5SubabsorberIdempotent -
        fin5SubabsorberIdempotent ≠
      fin5DiagTwoIdempotent - fin5SubabsorberIdempotent := by
  rw [fin5Subabsorber_mul_fin5DiagTwo_mul_fin5Subabsorber_sub]
  intro h
  have h31 := congrFun (congrFun h 3) 1
  simp at h31

/-- For `p = fin5DiagTwoIdempotent` and `q = fin5SubabsorberIdempotent`, `p ≠ q * p * q`. -/
theorem fin5DiagTwoIdempotent_ne_qpq :
    fin5DiagTwoIdempotent ≠
      fin5SubabsorberIdempotent * fin5DiagTwoIdempotent * fin5SubabsorberIdempotent := by
  intro h
  apply fin5Subabsorber_qpq_sub_ne_sub
  rw [← h]

/-- The algebra equivalence sending an $n \times n$ matrix over `𝕜` to its bounded linear operator
on `EuclideanSpace 𝕜 n`. -/
@[expose] noncomputable def toEuclideanCLM {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    Matrix n n 𝕜 ≃ₐ[𝕜] (EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n) :=
  (Matrix.toLpLinAlgEquiv 2).trans (Module.End.toContinuousLinearMap (EuclideanSpace 𝕜 n))

@[simp]
theorem toEuclideanCLM_apply {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    toEuclideanCLM A = A.toEuclideanLin.toContinuousLinearMap :=
  rfl

end Matrix

namespace ContinuousLinearMap

/-- Bounded linear operator on `EuclideanSpace ℂ (Fin 5)` induced by
`Matrix.fin5DiagTwoIdempotent`. -/
@[expose] noncomputable def fin5DiagTwoOp :
    EuclideanSpace ℂ (Fin 5) →L[ℂ] EuclideanSpace ℂ (Fin 5) :=
  Matrix.fin5DiagTwoIdempotent.toEuclideanLin.toContinuousLinearMap

/-- Explicit definition of `ContinuousLinearMap.fin5DiagTwoOp` from `Matrix.toEuclideanCLM`. -/
theorem fin5DiagTwoOp_def :
    fin5DiagTwoOp = Matrix.toEuclideanCLM Matrix.fin5DiagTwoIdempotent :=
  rfl

/-- Bounded linear operator on `EuclideanSpace ℂ (Fin 5)` induced by
`Matrix.fin5SubabsorberIdempotent`. -/
@[expose] noncomputable def fin5SubabsorberOp :
    EuclideanSpace ℂ (Fin 5) →L[ℂ] EuclideanSpace ℂ (Fin 5) :=
  Matrix.fin5SubabsorberIdempotent.toEuclideanLin.toContinuousLinearMap

/-- Explicit definition of `ContinuousLinearMap.fin5SubabsorberOp` from `Matrix.toEuclideanCLM`. -/
theorem fin5SubabsorberOp_def :
    fin5SubabsorberOp = Matrix.toEuclideanCLM Matrix.fin5SubabsorberIdempotent :=
  rfl

/-- `ContinuousLinearMap.fin5DiagTwoOp` is idempotent in $B(\mathbb{C}^5)$. -/
theorem isIdempotentElem_fin5DiagTwoOp : IsIdempotentElem fin5DiagTwoOp :=
  Matrix.isIdempotentElem_fin5DiagTwoIdempotent.map Matrix.toEuclideanCLM

/-- Square identity `p ^ 2 = p` for `ContinuousLinearMap.fin5DiagTwoOp`. -/
@[simp]
theorem fin5DiagTwoOp_sq : fin5DiagTwoOp ^ 2 = fin5DiagTwoOp := by
  rw [sq, isIdempotentElem_fin5DiagTwoOp.eq]

/-- `ContinuousLinearMap.fin5SubabsorberOp` is idempotent in $B(\mathbb{C}^5)$. -/
theorem isIdempotentElem_fin5SubabsorberOp : IsIdempotentElem fin5SubabsorberOp :=
  Matrix.isIdempotentElem_fin5SubabsorberIdempotent.map Matrix.toEuclideanCLM

/-- Square identity `q ^ 2 = q` for `ContinuousLinearMap.fin5SubabsorberOp`. -/
@[simp]
theorem fin5SubabsorberOp_sq : fin5SubabsorberOp ^ 2 = fin5SubabsorberOp := by
  rw [sq, isIdempotentElem_fin5SubabsorberOp.eq]

/-- Right-absorption identity `p * q = p` for `fin5DiagTwoOp` and `fin5SubabsorberOp` in
$B(\mathbb{C}^5)$. -/
@[simp]
theorem fin5DiagTwoOp_mul_fin5SubabsorberOp :
    fin5DiagTwoOp * fin5SubabsorberOp = fin5DiagTwoOp := by
  rw [fin5DiagTwoOp_def, fin5SubabsorberOp_def, ← map_mul,
    Matrix.fin5DiagTwoIdempotent_mul_fin5SubabsorberIdempotent]

/-- Sandwich identity `p * q * p = p` for `fin5DiagTwoOp` and `fin5SubabsorberOp` in
$B(\mathbb{C}^5)$. -/
theorem fin5DiagTwoOp_mul_fin5SubabsorberOp_mul_fin5DiagTwoOp :
    fin5DiagTwoOp * fin5SubabsorberOp * fin5DiagTwoOp = fin5DiagTwoOp := by
  rw [fin5DiagTwoOp_mul_fin5SubabsorberOp, isIdempotentElem_fin5DiagTwoOp.eq]

/-- For `p = fin5DiagTwoOp` and `q = fin5SubabsorberOp` in $B(\mathbb{C}^5)$, `q * p * q - q` is
the bounded operator whose matrix has `-1` at `(4, 4)` and `0` elsewhere. -/
theorem fin5SubabsorberOp_mul_fin5DiagTwoOp_mul_fin5SubabsorberOp_sub :
    fin5SubabsorberOp * fin5DiagTwoOp * fin5SubabsorberOp - fin5SubabsorberOp =
      (Matrix.single 4 4 (-1 : ℂ)).toEuclideanLin.toContinuousLinearMap := by
  rw [fin5DiagTwoOp_def, fin5SubabsorberOp_def, ← map_mul, ← map_mul, ← map_sub,
    Matrix.fin5Subabsorber_mul_fin5DiagTwo_mul_fin5Subabsorber_sub, Matrix.toEuclideanCLM_apply]

/-- In $B(\mathbb{C}^5)$, for `p = fin5DiagTwoOp` and `q = fin5SubabsorberOp`,
`q * p * q - q ≠ p - q`. -/
theorem fin5SubabsorberOp_qpq_sub_ne_sub :
    fin5SubabsorberOp * fin5DiagTwoOp * fin5SubabsorberOp - fin5SubabsorberOp ≠
      fin5DiagTwoOp - fin5SubabsorberOp := by
  rw [fin5DiagTwoOp_def, fin5SubabsorberOp_def, ← map_mul, ← map_mul, ← map_sub, ← map_sub]
  exact Matrix.toEuclideanCLM.injective.ne Matrix.fin5Subabsorber_qpq_sub_ne_sub

/-- In $B(\mathbb{C}^5)$, for `p = fin5DiagTwoOp` and `q = fin5SubabsorberOp`, `p ≠ q * p * q`. -/
theorem fin5DiagTwoOp_ne_qpq :
    fin5DiagTwoOp ≠ fin5SubabsorberOp * fin5DiagTwoOp * fin5SubabsorberOp := by
  rw [fin5DiagTwoOp_def, fin5SubabsorberOp_def, ← map_mul, ← map_mul]
  exact Matrix.toEuclideanCLM.injective.ne Matrix.fin5DiagTwoIdempotent_ne_qpq

/-! ### Infinite-dimensional idempotent operator witnesses on `ell2Pair` -/

/-- The coordinate projection $\begin{pmatrix} 0 & 0 \\ 0 & I \end{pmatrix}$ onto the second
`ell2Space` summand of `ell2Pair`. -/
@[expose] noncomputable def sndBlockProj : ell2Pair →L[ℂ] ell2Pair :=
  prodLpBlock (0 : ell2Space →L[ℂ] ell2Space) 0 0 1

/-- Explicit block formula for `ContinuousLinearMap.sndBlockProj`. -/
theorem sndBlockProj_def :
    sndBlockProj = prodLpBlock (0 : ell2Space →L[ℂ] ell2Space) 0 0 1 :=
  rfl

/-- The upper-triangular shear idempotent $\begin{pmatrix} I & I \\ 0 & 0 \end{pmatrix}$ on
`ell2Pair`. -/
@[expose] noncomputable def upperShearProj : ell2Pair →L[ℂ] ell2Pair :=
  prodLpBlock (1 : ell2Space →L[ℂ] ell2Space) 1 0 0

/-- Explicit block formula for `ContinuousLinearMap.upperShearProj`. -/
theorem upperShearProj_def :
    upperShearProj = prodLpBlock (1 : ell2Space →L[ℂ] ell2Space) 1 0 0 :=
  rfl

/-- The lower-triangular shear idempotent $\begin{pmatrix} I & 0 \\ I & 0 \end{pmatrix}$ on
`ell2Pair`. -/
@[expose] noncomputable def lowerShearProj : ell2Pair →L[ℂ] ell2Pair :=
  prodLpBlock (1 : ell2Space →L[ℂ] ell2Space) 0 1 0

/-- Explicit block formula for `ContinuousLinearMap.lowerShearProj`. -/
theorem lowerShearProj_def :
    lowerShearProj = prodLpBlock (1 : ell2Space →L[ℂ] ell2Space) 0 1 0 :=
  rfl

/-- The coordinate projection $\begin{pmatrix} I & 0 \\ 0 & 0 \end{pmatrix}$ onto the first
`ell2Space` summand of `ell2Pair`. -/
@[expose] noncomputable def fstPairProj : ell2Pair →L[ℂ] ell2Pair :=
  prodLpBlock (1 : ell2Space →L[ℂ] ell2Space) 0 0 0

/-- Explicit block formula for `ContinuousLinearMap.fstPairProj`. -/
theorem fstPairProj_def :
    fstPairProj = prodLpBlock (1 : ell2Space →L[ℂ] ell2Space) 0 0 0 :=
  rfl

/-- `ContinuousLinearMap.sndBlockProj` is idempotent on `ell2Pair`. -/
theorem isIdempotentElem_sndBlockProj : IsIdempotentElem sndBlockProj := by
  rw [IsIdempotentElem, sndBlockProj_def, prodLpBlock_mul]
  simp

/-- `ContinuousLinearMap.upperShearProj` is idempotent on `ell2Pair`. -/
theorem isIdempotentElem_upperShearProj : IsIdempotentElem upperShearProj := by
  rw [IsIdempotentElem, upperShearProj_def, prodLpBlock_mul]
  simp

/-- `ContinuousLinearMap.lowerShearProj` is idempotent on `ell2Pair`. -/
theorem isIdempotentElem_lowerShearProj : IsIdempotentElem lowerShearProj := by
  rw [IsIdempotentElem, lowerShearProj_def, prodLpBlock_mul]
  simp

/-- `ContinuousLinearMap.fstPairProj` is idempotent on `ell2Pair`. -/
theorem isIdempotentElem_fstPairProj : IsIdempotentElem fstPairProj := by
  rw [IsIdempotentElem, fstPairProj_def, prodLpBlock_mul]
  simp

/-- `ContinuousLinearMap.fstPairProj` is nonzero on `ell2Pair`. -/
theorem fstPairProj_ne_zero : fstPairProj ≠ 0 := by
  simp [fstPairProj_def, one_ne_zero_ell2Space]

/-- `ContinuousLinearMap.fstPairProj` is distinct from the identity on `ell2Pair`. -/
theorem fstPairProj_ne_one : fstPairProj ≠ 1 := by
  intro h
  rw [fstPairProj_def, ← prodLpBlock_one, prodLpBlock_eq_iff] at h
  exact one_ne_zero_ell2Space h.2.2.2.symm

/-- The product `sndBlockProj * upperShearProj` vanishes on `ell2Pair`. -/
@[simp]
theorem sndBlockProj_mul_upperShearProj : sndBlockProj * upperShearProj = 0 := by
  simp [sndBlockProj_def, upperShearProj_def]

/-- The reverse product `upperShearProj * sndBlockProj` is nonzero on `ell2Pair`, showing
`sndBlockProj` and `upperShearProj` do not commute. -/
theorem upperShearProj_mul_sndBlockProj_ne_zero : upperShearProj * sndBlockProj ≠ 0 := by
  simp [upperShearProj_def, sndBlockProj_def, one_ne_zero_ell2Space]

/-- `sndBlockProj * upperShearProj * sndBlockProj = 0` on `ell2Pair`. -/
theorem sndBlockProj_mul_upperShearProj_mul_sndBlockProj :
    sndBlockProj * upperShearProj * sndBlockProj = 0 := by
  simp

/-- `upperShearProj * sndBlockProj * upperShearProj = 0` on `ell2Pair`. -/
@[simp]
theorem upperShearProj_mul_sndBlockProj_mul_upperShearProj :
    upperShearProj * sndBlockProj * upperShearProj = 0 := by
  simp [upperShearProj_def, sndBlockProj_def]

/-- For `P = sndBlockProj` and `Q = upperShearProj` on `ell2Pair`,
$P + Q + QPQ = 1 + PQ + QP$. -/
theorem sndBlockProj_add_upperShearProj_add_qpq :
    sndBlockProj + upperShearProj + upperShearProj * sndBlockProj * upperShearProj =
      1 + sndBlockProj * upperShearProj + upperShearProj * sndBlockProj := by
  rw [sndBlockProj_def, upperShearProj_def]
  ext x : 1
  apply ext_withLp_prod <;> simp

/-- The orthogonal coordinate projections `fstPairProj` and `sndBlockProj` commute on `ell2Pair`. -/
theorem commute_fstPairProj_sndBlockProj : Commute fstPairProj sndBlockProj := by
  rw [commute_iff_eq]
  simp [fstPairProj_def, sndBlockProj_def]

/-- `fstPairProj` and `sndBlockProj` are distinct idempotents on `ell2Pair`. -/
theorem fstPairProj_ne_sndBlockProj : fstPairProj ≠ sndBlockProj := by
  intro h
  rw [fstPairProj_def, sndBlockProj_def, prodLpBlock_eq_iff] at h
  exact one_ne_zero_ell2Space h.1

/-- With `P = 1` and `Q = fstPairProj` on `ell2Pair`, the sandwich relation $PQP = Q$ holds for a
nontrivial idempotent $Q \notin \{0, 1\}$. -/
theorem one_mul_fstPairProj_mul_one :
    (1 : ell2Pair →L[ℂ] ell2Pair) * fstPairProj * 1 = fstPairProj := by
  simp

/-- Right-absorption `lowerShearProj * fstPairProj = lowerShearProj` on `ell2Pair`. -/
@[simp]
theorem lowerShearProj_mul_fstPairProj : lowerShearProj * fstPairProj = lowerShearProj := by
  simp [lowerShearProj_def, fstPairProj_def]

/-- For `P = lowerShearProj` and `Q = fstPairProj` on `ell2Pair`, $PQP = PQ$. -/
theorem lowerShearProj_mul_fstPairProj_mul_lowerShearProj :
    lowerShearProj * fstPairProj * lowerShearProj = lowerShearProj * fstPairProj := by
  rw [lowerShearProj_mul_fstPairProj, isIdempotentElem_lowerShearProj.eq]

/-- For `P = lowerShearProj` and `Q = fstPairProj` on `ell2Pair`, $PQ \neq QPQ$. -/
theorem lowerShearProj_mul_fstPairProj_ne_qpq :
    lowerShearProj * fstPairProj ≠ fstPairProj * lowerShearProj * fstPairProj := by
  have hqpq : fstPairProj * lowerShearProj * fstPairProj = fstPairProj := by
    simp [fstPairProj_def, lowerShearProj_def]
  intro h
  rw [lowerShearProj_mul_fstPairProj, hqpq, lowerShearProj_def, fstPairProj_def,
    prodLpBlock_eq_iff] at h
  exact one_ne_zero_ell2Space h.2.2.1

end ContinuousLinearMap

end Papers.arxiv_0906_1406
