module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Erlangen Program at
   Large-2.5: Induced Representations and Hypercomplex Numbers", arXiv:0909.4464,
   https://arxiv.org/abs/0909.4464, DOI: https://doi.org/10.1007/s00006-012-0373-1. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_0909_4464.ParabolicGeometry

/-!
# Homogeneous Polar Coordinate Algebra and Exotic Parabolic Vector Spaces

Section 6.2 of Vladimir V. Kisil, *Erlangen Program at Large—2 1/2: Induced Representations and
Hypercomplex Numbers* (`arXiv:0909.4464`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_0909_4464.instCommRingHomogPolar`, `instAlgebraRealHomogPolar`,
  `homogPolarAlgEquivDual`: commutative $\mathbb{R}$-algebra structure on `HomogPolar` and its
  explicit $\mathbb{R}$-algebra isomorphism `HomogPolar ≃ₐ[ℝ] DualNumber ℝ`.
* `Papers.arxiv_0909_4464.homogRot`, `toHomogPolarN_intertwines`,
  `toHomogPolarNPrime_intertwines`: linearization of geometric parabolic rotations and products in
  homogeneous polar coordinates.
* `Papers.arxiv_0909_4464.parabolicRotN_add`, `parabolicAddN_comm`, `parabolicAddN_assoc`,
  `parabolicSMulN_add`, `parabolicNegN`, `parabolicZeroNegN_properties`, and $N'$-counterparts:
  exotic parabolic addition, distributivity, rotational invariance, zero, and additive inverses.

## Source correspondence

* `eph-wheel-mi.tex`, `arXiv:0909.4464`, Section 6.2
  (`\label{sec:exotic-form}`, `\eqref{eq:p-add-arg-exotic}`,
  `\eqref{eq:p-add-norm-exotic}`, Propositions 22 and 23, lines 992–1230).

## Formalization Notes

* Proposition 23 ($N'$, lines 1091–1098): for any family approaching $(\infty, -1)$ in the domain
  $v + 1 \ne 0$, $|(u, v)|' = \frac{u^2}{v + 1}$ diverges in magnitude rather than tending to $0$
  (`printed_parabolicZeroNPrime_disproof`); the homogeneous-zero family $(t, t^3 - 1)$
  ($t \to +\infty$, tending to $(\infty, +\infty)$) has $\arg' \to 0$, $|\cdot|' \to 0$, and acts
  asymptotically as additive zero (`parabolicZeroNegNPrime_properties`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_0909_4464

open DualNumber TrivSqZeroExt Topology

private lemma tendsto_dualNumber_iff {α : Type*} {l : Filter α} {f : α → DualNumber ℝ}
    {w : DualNumber ℝ} :
    Filter.Tendsto f l (nhds w) ↔
      Filter.Tendsto (fun x ↦ (f x).fst) l (nhds w.fst) ∧
        Filter.Tendsto (fun x ↦ (f x).snd) l (nhds w.snd) := by
  refine ⟨fun h ↦ ⟨TrivSqZeroExt.continuous_fst.continuousAt.tendsto.comp h,
    TrivSqZeroExt.continuous_snd.continuousAt.tendsto.comp h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have h := (TrivSqZeroExt.continuous_inl.continuousAt.tendsto.comp h₁).add
    (TrivSqZeroExt.continuous_inr.continuousAt.tendsto.comp h₂)
  have heq : ∀ z : DualNumber ℝ, TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr z.snd = z :=
    TrivSqZeroExt.inl_fst_add_inr_snd_eq
  simp only [Function.comp_apply, heq] at h
  exact h


/-! ### 5. Homogeneous polar coordinate algebra and exotic vector-space laws -/

/-- Zero $[0, 0]$ in `HomogPolar`. -/
instance instZeroHomogPolar : Zero HomogPolar := ⟨⟨0, 0⟩⟩

/-- Multiplicative unit $[0, 1]$ in `HomogPolar`. -/
instance instOneHomogPolar : One HomogPolar := ⟨⟨0, 1⟩⟩

/-- Componentwise addition $[a_1 + a_2, r_1 + r_2]$ on `HomogPolar`. -/
instance instAddHomogPolar : Add HomogPolar :=
  ⟨fun p q ↦ ⟨p.angProd + q.angProd, p.modCoord + q.modCoord⟩⟩

/-- Componentwise negation $[-a, -r]$ on `HomogPolar`. -/
instance instNegHomogPolar : Neg HomogPolar := ⟨fun p ↦ ⟨-p.angProd, -p.modCoord⟩⟩

/-- Componentwise subtraction $[a_1 - a_2, r_1 - r_2]$ on `HomogPolar`. -/
instance instSubHomogPolar : Sub HomogPolar :=
  ⟨fun p q ↦ ⟨p.angProd - q.angProd, p.modCoord - q.modCoord⟩⟩

/-- Homogeneous polar multiplication $[a_1 r_2 + a_2 r_1, r_1 r_2]$ on `HomogPolar`. -/
instance instMulHomogPolar : Mul HomogPolar :=
  ⟨fun p q ↦ ⟨p.angProd * q.modCoord + q.angProd * p.modCoord, p.modCoord * q.modCoord⟩⟩

@[simp] theorem angProd_zero : (0 : HomogPolar).angProd = 0 := rfl
@[simp] theorem modCoord_zero : (0 : HomogPolar).modCoord = 0 := rfl
@[simp] theorem angProd_one : (1 : HomogPolar).angProd = 0 := rfl
@[simp] theorem modCoord_one : (1 : HomogPolar).modCoord = 1 := rfl
@[simp] theorem angProd_add (p q : HomogPolar) : (p + q).angProd = p.angProd + q.angProd := rfl
@[simp] theorem modCoord_add (p q : HomogPolar) : (p + q).modCoord = p.modCoord + q.modCoord := rfl
@[simp] theorem angProd_neg (p : HomogPolar) : (-p).angProd = -p.angProd := rfl
@[simp] theorem modCoord_neg (p : HomogPolar) : (-p).modCoord = -p.modCoord := rfl
@[simp] theorem angProd_sub (p q : HomogPolar) : (p - q).angProd = p.angProd - q.angProd := rfl
@[simp] theorem modCoord_sub (p q : HomogPolar) : (p - q).modCoord = p.modCoord - q.modCoord := rfl
@[simp] theorem angProd_mul (p q : HomogPolar) :
    (p * q).angProd = p.angProd * q.modCoord + q.angProd * p.modCoord := rfl
@[simp] theorem modCoord_mul (p q : HomogPolar) :
    (p * q).modCoord = p.modCoord * q.modCoord := rfl

/-- Commutative ring structure on `HomogPolar` with $[a_1, r_1] + [a_2, r_2] = [a_1 + a_2,
r_1 + r_2]$, $[a_1, r_1] \cdot [a_2, r_2] = [a_1 r_2 + a_2 r_1, r_1 r_2]$, $0 = [0, 0]$, and
$1 = [0, 1]$. -/
instance instCommRingHomogPolar : CommRing HomogPolar where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

/-- Real module structure $c \cdot [a, r] = [c a, c r]$ on `HomogPolar`. -/
instance instModuleRealHomogPolar : Module ℝ HomogPolar where
  smul c p := ⟨c * p.angProd, c * p.modCoord⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

@[simp] theorem angProd_smul (c : ℝ) (p : HomogPolar) : (c • p).angProd = c * p.angProd := rfl
@[simp] theorem modCoord_smul (c : ℝ) (p : HomogPolar) : (c • p).modCoord = c * p.modCoord := rfl

/-- $\mathbb{R}$-algebra structure on `HomogPolar` with scalar embedding $c \mapsto [0, c]$. -/
instance instAlgebraRealHomogPolar : Algebra ℝ HomogPolar where
  algebraMap :=
    { toFun c := ⟨0, c⟩
      map_one' := rfl
      map_mul' _ _ := by ext <;> simp
      map_zero' := rfl
      map_add' _ _ := by ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := by ext <;> simp [mul_comm]

/-- $\mathbb{R}$-algebra isomorphism `HomogPolar ≃ₐ[ℝ] DualNumber ℝ` sending $[a, r] \mapsto
r + \varepsilon a$. -/
def homogPolarAlgEquivDual : HomogPolar ≃ₐ[ℝ] DualNumber ℝ where
  toFun p := TrivSqZeroExt.inl p.modCoord + TrivSqZeroExt.inr p.angProd
  invFun w := ⟨w.snd, w.fst⟩
  left_inv _ := by ext <;> simp
  right_inv w := TrivSqZeroExt.inl_fst_add_inr_snd_eq w
  map_mul' _ _ := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring
  map_add' _ _ := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  commutes' _ := by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugation $[a, r] \mapsto [-a, r]$ on homogeneous polar coordinates. -/
def homogConj (p : HomogPolar) : HomogPolar := ⟨-p.angProd, p.modCoord⟩

/-- Parabolic rotation $[a, r] \mapsto [a + t r, r] = [a, r] \cdot [t, 1]$ on `HomogPolar`. -/
def homogRot (t : ℝ) (p : HomogPolar) : HomogPolar := ⟨p.angProd + t * p.modCoord, p.modCoord⟩

@[simp] theorem angProd_homogConj (p : HomogPolar) : (homogConj p).angProd = -p.angProd := rfl
@[simp] theorem modCoord_homogConj (p : HomogPolar) : (homogConj p).modCoord = p.modCoord := rfl
@[simp] theorem angProd_homogRot (t : ℝ) (p : HomogPolar) :
    (homogRot t p).angProd = p.angProd + t * p.modCoord := rfl
@[simp] theorem modCoord_homogRot (t : ℝ) (p : HomogPolar) :
    (homogRot t p).modCoord = p.modCoord := rfl

/-- `homogRot t` is multiplication by $[t, 1]$ in `HomogPolar`, hence $\mathbb{R}$-linear and
norm-preserving, and satisfies $(p \bar{p}).\mathrm{modCoord} = p.\mathrm{modCoord}^2$. -/
theorem homogPolar_algebraic_properties (t c : ℝ) (p q : HomogPolar) :
    homogRot t p = p * ⟨t, 1⟩ ∧
      homogRot t (p + q) = homogRot t p + homogRot t q ∧
      homogRot t (c • p) = c • homogRot t p ∧
      homogRot t p * homogConj (homogRot t q) = p * homogConj q ∧
      (p * homogConj p).modCoord = p.modCoord ^ 2 := by
  refine ⟨by ext <;> simp, ?_, ?_, ?_, by simp [sq]⟩
  · ext <;> simp; ring
  · ext <;> simp; ring
  · ext <;> simp; ring

/-- Partial inverse from `HomogPolar` to $N$-coordinates $(u, v) = (a / r, (a / r)^2 - r)$. -/
def ofHomogPolarN (p : HomogPolar) : DualNumber ℝ :=
  ⟨p.angProd / p.modCoord, (p.angProd / p.modCoord) ^ 2 - p.modCoord⟩

/-- Partial inverse from `HomogPolar` to $N'$-coordinates
$(u, v) = \left(\frac{1}{a / r}, \frac{u^2}{r} - 1\right)$. -/
def ofHomogPolarNPrime (p : HomogPolar) : DualNumber ℝ :=
  let arg := p.angProd / p.modCoord
  let u := 1 / arg
  ⟨u, u ^ 2 / p.modCoord - 1⟩

@[simp] theorem fst_ofHomogPolarN (p : HomogPolar) :
    (ofHomogPolarN p).fst = p.angProd / p.modCoord := rfl
@[simp] theorem snd_ofHomogPolarN (p : HomogPolar) :
    (ofHomogPolarN p).snd = (p.angProd / p.modCoord) ^ 2 - p.modCoord := rfl
@[simp] theorem fst_ofHomogPolarNPrime (p : HomogPolar) :
    (ofHomogPolarNPrime p).fst = p.modCoord / p.angProd := by
  change 1 / (p.angProd / p.modCoord) = _; exact one_div_div _ _
@[simp] theorem snd_ofHomogPolarNPrime (p : HomogPolar) :
    (ofHomogPolarNPrime p).snd = (p.modCoord / p.angProd) ^ 2 / p.modCoord - 1 := by
  change (1 / (p.angProd / p.modCoord)) ^ 2 / p.modCoord - 1 = _
  rw [one_div_div]

private lemma parabolicAddN_eq_ofHomogPolarN (w₁ w₂ : DualNumber ℝ) :
    parabolicAddN w₁ w₂ = ofHomogPolarN (toHomogPolarN w₁ + toHomogPolarN w₂) := by
  rw [parabolicAddN_def, ofHomogPolarN, angProd_add, modCoord_add, toHomogPolarN_def,
    toHomogPolarN_def]

private lemma parabolicAddNPrime_eq_ofHomogPolarNPrime (w₁ w₂ : DualNumber ℝ) :
    parabolicAddNPrime w₁ w₂ =
      ofHomogPolarNPrime (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂) := by
  rw [parabolicAddNPrime_def, ofHomogPolarNPrime, angProd_add, modCoord_add, toHomogPolarNPrime_def,
    toHomogPolarNPrime_def]

@[simp]
theorem angProd_toHomogPolarN (w : DualNumber ℝ) :
    (toHomogPolarN w).angProd = w.fst * parabolicModN w := by
  rw [toHomogPolarN_def, parabolicArgN_apply]

@[simp]
theorem modCoord_toHomogPolarN (w : DualNumber ℝ) :
    (toHomogPolarN w).modCoord = parabolicModN w := by rw [toHomogPolarN_def]

@[simp]
theorem angProd_toHomogPolarNPrime (w : DualNumber ℝ) :
    (toHomogPolarNPrime w).angProd = w.fst / (w.snd + 1) := by
  rw [toHomogPolarNPrime_def, parabolicArgNPrime_apply, parabolicModNPrime_apply]
  rcases eq_or_ne w.fst 0 with h | h
  · simp [h]
  · rw [mul_div_assoc', sq, ← mul_assoc, one_div_mul_cancel h, one_mul]

@[simp]
theorem modCoord_toHomogPolarNPrime (w : DualNumber ℝ) :
    (toHomogPolarNPrime w).modCoord = parabolicModNPrime w := by rw [toHomogPolarNPrime_def]

/-- Right inverse `toHomogPolarN (ofHomogPolarN p) = p` when $r \ne 0$. -/
theorem toHomogPolarN_ofHomogPolarN {p : HomogPolar} (hr : p.modCoord ≠ 0) :
    toHomogPolarN (ofHomogPolarN p) = p := by
  ext
  · simp [div_mul_cancel₀ _ hr]
  · simp

/-- Left inverse `ofHomogPolarN (toHomogPolarN w) = w` when $|w| \ne 0$. -/
theorem ofHomogPolarN_toHomogPolarN {w : DualNumber ℝ} (hw : parabolicModN w ≠ 0) :
    ofHomogPolarN (toHomogPolarN w) = w := by
  have hw' : w.fst ^ 2 - w.snd ≠ 0 := hw
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp [mul_div_cancel_right₀ _ hw']

/-- `toHomogPolarN` maps `parabolicAddN w₁ w₂` to `toHomogPolarN w₁ + toHomogPolarN w₂` when
$|w_1| + |w_2| \ne 0$. -/
theorem toHomogPolarN_add {w₁ w₂ : DualNumber ℝ} (hr : parabolicModN w₁ + parabolicModN w₂ ≠ 0) :
    toHomogPolarN (parabolicAddN w₁ w₂) = toHomogPolarN w₁ + toHomogPolarN w₂ :=
  toHomogPolarN_ofHomogPolarN (p := toHomogPolarN w₁ + toHomogPolarN w₂) hr

/-- `toHomogPolarN` intertwines `parabolicMulN`, `parabolicConj`, `parabolicRotN`, and
`parabolicSMulN` globally, and `parabolicAddN` whenever $|w_1| + |w_2| \ne 0$. -/
theorem toHomogPolarN_intertwines (t a : ℝ) (w w₁ w₂ : DualNumber ℝ) :
    toHomogPolarN (parabolicMulN w₁ w₂) = toHomogPolarN w₁ * toHomogPolarN w₂ ∧
      toHomogPolarN (parabolicConj w) = homogConj (toHomogPolarN w) ∧
      toHomogPolarN (parabolicRotN t w) = homogRot t (toHomogPolarN w) ∧
      toHomogPolarN (parabolicSMulN a w) = a • toHomogPolarN w ∧
      (parabolicModN w₁ + parabolicModN w₂ ≠ 0 →
        toHomogPolarN (parabolicAddN w₁ w₂) = toHomogPolarN w₁ + toHomogPolarN w₂) := by
  refine ⟨?_, by ext <;> simp, ?_, ?_, fun hr ↦ toHomogPolarN_add hr⟩
  · ext <;> simp; ring
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring

/-- Right inverse `toHomogPolarNPrime (ofHomogPolarNPrime p) = p` when $a \ne 0$ and $r \ne 0$. -/
theorem toHomogPolarNPrime_ofHomogPolarNPrime {p : HomogPolar}
    (ha : p.angProd ≠ 0) (hr : p.modCoord ≠ 0) :
    toHomogPolarNPrime (ofHomogPolarNPrime p) = p := by
  ext
  · simp only [angProd_toHomogPolarNPrime, fst_ofHomogPolarNPrime, snd_ofHomogPolarNPrime,
      sub_add_cancel]
    field_simp [ha, hr]
  · simp only [modCoord_toHomogPolarNPrime, parabolicModNPrime_apply, fst_ofHomogPolarNPrime,
      snd_ofHomogPolarNPrime, sub_add_cancel]
    field_simp [ha, hr]

/-- Left inverse `ofHomogPolarNPrime (toHomogPolarNPrime w) = w` when $u \ne 0$ and $v + 1 \ne 0$.
-/
theorem ofHomogPolarNPrime_toHomogPolarNPrime {w : DualNumber ℝ}
    (hu : w.fst ≠ 0) (hv : w.snd + 1 ≠ 0) :
    ofHomogPolarNPrime (toHomogPolarNPrime w) = w := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_ofHomogPolarNPrime, angProd_toHomogPolarNPrime, modCoord_toHomogPolarNPrime,
      parabolicModNPrime_apply]
    field_simp [hu, hv]
  · simp only [snd_ofHomogPolarNPrime, angProd_toHomogPolarNPrime, modCoord_toHomogPolarNPrime,
      parabolicModNPrime_apply]
    field_simp [hu, hv]
    ring

/-- `toHomogPolarNPrime` maps `parabolicAddNPrime w₁ w₂` to the homogeneous sum when $a_1 + a_2
\ne 0$ and $r_1 + r_2 \ne 0$. -/
theorem toHomogPolarNPrime_add {w₁ w₂ : DualNumber ℝ}
    (ha : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0) :
    toHomogPolarNPrime (parabolicAddNPrime w₁ w₂) =
      toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂ :=
  toHomogPolarNPrime_ofHomogPolarNPrime (p := toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂) ha hr

/-- `toHomogPolarNPrime` intertwines `parabolicConj` and `parabolicSMulNPrime` globally, and
`parabolicMulNPrime`, `parabolicRotNPrime`, and `parabolicAddNPrime` away from denominator zeros.
-/
theorem toHomogPolarNPrime_intertwines (t a : ℝ) (w w₁ w₂ : DualNumber ℝ) :
    toHomogPolarNPrime (parabolicConj w) = homogConj (toHomogPolarNPrime w) ∧
      toHomogPolarNPrime (parabolicSMulNPrime a w) = a • toHomogPolarNPrime w ∧
      (w₁.fst + w₂.fst ≠ 0 →
        toHomogPolarNPrime (parabolicMulNPrime w₁ w₂) =
          toHomogPolarNPrime w₁ * toHomogPolarNPrime w₂) ∧
      (1 + t * w.fst ≠ 0 →
        toHomogPolarNPrime (parabolicRotNPrime t w) = homogRot t (toHomogPolarNPrime w)) ∧
      ((toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0 →
        parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0 →
        toHomogPolarNPrime (parabolicAddNPrime w₁ w₂) =
          toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂) := by
  refine ⟨by ext <;> simp [neg_div], ?_, fun hu ↦ ?_, fun h ↦ ?_,
    fun ha hr ↦ toHomogPolarNPrime_add ha hr⟩
  · ext
    · simp [div_div_eq_mul_div, mul_div_assoc', mul_comm]
    · simp only [modCoord_toHomogPolarNPrime, parabolicModNPrime_smul, modCoord_smul]
  · ext
    · simp only [angProd_toHomogPolarNPrime, modCoord_toHomogPolarNPrime, parabolicModNPrime_apply,
        fst_parabolicMulNPrime, snd_parabolicMulNPrime, sub_add_cancel, angProd_mul]
      have hnum : w₁.fst * w₂.fst / (w₁.fst + w₂.fst) =
          w₁.fst * w₂.fst * (w₁.fst + w₂.fst) / (w₁.fst + w₂.fst) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 hu), sq, ← mul_assoc, div_mul_cancel₀ _ hu]
      rw [hnum, div_div_div_cancel_right₀ (pow_ne_zero 2 hu)]
      rcases eq_or_ne (w₁.snd + 1) 0 with hv₁ | hv₁
      · simp [hv₁]
      · rcases eq_or_ne (w₂.snd + 1) 0 with hv₂ | hv₂
        · simp [hv₂]
        · rw [div_mul_div_comm, div_mul_div_comm, mul_comm (w₂.snd + 1), ← add_div]
          congr 1; ring
    · exact parabolicModNPrime_mul hu
  · ext
    · simp only [angProd_toHomogPolarNPrime, modCoord_toHomogPolarNPrime, parabolicModNPrime_apply,
        fst_parabolicRotNPrime, snd_parabolicRotNPrime_add_one h, angProd_homogRot]
      have hnum : w.fst / (1 + t * w.fst) = w.fst * (1 + t * w.fst) / (1 + t * w.fst) ^ 2 := by
        rw [eq_div_iff (pow_ne_zero 2 h), sq, ← mul_assoc, div_mul_cancel₀ _ h]
      rw [hnum, div_div_div_cancel_right₀ (pow_ne_zero 2 h), mul_add, mul_one, add_div]
      ring
    · exact parabolicModNPrime_rot h

/-- Both $N$- and $N'$-homogeneous polar norms satisfy $|w \bar{w}| = |w|^2$ unconditionally. -/
theorem modCoord_toHomogPolar_mul_conj (w : DualNumber ℝ) :
    (toHomogPolarN w * homogConj (toHomogPolarN w)).modCoord = parabolicModN w ^ 2 ∧
      (toHomogPolarNPrime w * homogConj (toHomogPolarNPrime w)).modCoord =
        parabolicModNPrime w ^ 2 := by simp [sq]

/-- Defining modulus law for `parabolicAddN`. -/
theorem parabolicModN_add (w₁ w₂ : DualNumber ℝ) :
    parabolicModN (parabolicAddN w₁ w₂) = parabolicModN w₁ + parabolicModN w₂ := by
  rw [parabolicAddN_eq_ofHomogPolarN]; simp

/-- Defining argument formula for `parabolicAddN`. -/
theorem parabolicArgN_add (w₁ w₂ : DualNumber ℝ) :
    parabolicArgN (parabolicAddN w₁ w₂) =
      (parabolicArgN w₁ * parabolicModN w₁ + parabolicArgN w₂ * parabolicModN w₂) /
        (parabolicModN w₁ + parabolicModN w₂) := rfl

/-- Defining modulus and argument laws for `parabolicAddNPrime` when $a_1 + a_2 \ne 0$ and
$r_1 + r_2 \ne 0$. -/
theorem parabolicModArgNPrime_add {w₁ w₂ : DualNumber ℝ}
    (ha : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0) :
    parabolicModNPrime (parabolicAddNPrime w₁ w₂) =
        parabolicModNPrime w₁ + parabolicModNPrime w₂ ∧
      parabolicArgNPrime (parabolicAddNPrime w₁ w₂) =
        (parabolicArgNPrime w₁ * parabolicModNPrime w₁ +
          parabolicArgNPrime w₂ * parabolicModNPrime w₂) /
          (parabolicModNPrime w₁ + parabolicModNPrime w₂) := by
  refine ⟨?_, ?_⟩
  · have h := congr_arg HomogPolar.modCoord (toHomogPolarNPrime_add ha hr)
    simpa only [modCoord_toHomogPolarNPrime, modCoord_add] using h
  · rw [parabolicAddNPrime_eq_ofHomogPolarNPrime, parabolicArgNPrime_apply, fst_ofHomogPolarNPrime,
      one_div_div, angProd_add, modCoord_add, toHomogPolarNPrime_def, toHomogPolarNPrime_def]

/-- Commutativity of `parabolicAddN`. -/
theorem parabolicAddN_comm (w₁ w₂ : DualNumber ℝ) :
    parabolicAddN w₁ w₂ = parabolicAddN w₂ w₁ := by
  rw [parabolicAddN_eq_ofHomogPolarN, parabolicAddN_eq_ofHomogPolarN, add_comm]

/-- Associativity of `parabolicAddN` when $|w_1| + |w_2| \ne 0$ and $|w_2| + |w_3| \ne 0$. -/
theorem parabolicAddN_assoc {w₁ w₂ w₃ : DualNumber ℝ}
    (h12 : parabolicModN w₁ + parabolicModN w₂ ≠ 0)
    (h23 : parabolicModN w₂ + parabolicModN w₃ ≠ 0) :
    parabolicAddN (parabolicAddN w₁ w₂) w₃ = parabolicAddN w₁ (parabolicAddN w₂ w₃) := by
  rw [parabolicAddN_eq_ofHomogPolarN (parabolicAddN w₁ w₂), toHomogPolarN_add h12, add_assoc,
    ← toHomogPolarN_add h23, ← parabolicAddN_eq_ofHomogPolarN]

/-- Distributivity of `parabolicMulN` over `parabolicAddN` when $|w| \ne 0$ and
$|w_1| + |w_2| \ne 0$. -/
theorem parabolicMulN_add {w w₁ w₂ : DualNumber ℝ} (hw : parabolicModN w ≠ 0)
    (h12 : parabolicModN w₁ + parabolicModN w₂ ≠ 0) :
    parabolicMulN w (parabolicAddN w₁ w₂) =
      parabolicAddN (parabolicMulN w w₁) (parabolicMulN w w₂) := by
  have hmul : parabolicModN (parabolicMulN w (parabolicAddN w₁ w₂)) ≠ 0 := by
    rw [parabolicModN_mul, parabolicModN_add]; exact mul_ne_zero hw h12
  rw [← ofHomogPolarN_toHomogPolarN hmul, (toHomogPolarN_intertwines 0 0 w w _).1,
    toHomogPolarN_add h12, mul_add, ← (toHomogPolarN_intertwines 0 0 w w w₁).1,
    ← (toHomogPolarN_intertwines 0 0 w w w₂).1, ← parabolicAddN_eq_ofHomogPolarN]

/-- Rotational equivariance of `parabolicAddN` under `parabolicRotN t` when
$|w_1| + |w_2| \ne 0$. -/
theorem parabolicRotN_add {w₁ w₂ : DualNumber ℝ} (t : ℝ)
    (hr : parabolicModN w₁ + parabolicModN w₂ ≠ 0) :
    parabolicRotN t (parabolicAddN w₁ w₂) =
      parabolicAddN (parabolicRotN t w₁) (parabolicRotN t w₂) := by
  rw [parabolicRotN_eq_mul, parabolicRotN_eq_mul t w₁, parabolicRotN_eq_mul t w₂,
    parabolicMulN_comm _ (parabolicUnitN t), parabolicMulN_comm w₁ _, parabolicMulN_comm w₂ _]
  exact parabolicMulN_add (by simp) hr

/-- Left scalar distributivity $a \cdot (w_1 + w_2) = a \cdot w_1 + a \cdot w_2$ for
`parabolicSMulN` when $a \ne 0$. -/
theorem parabolicSMulN_add {a : ℝ} (ha : a ≠ 0) (w₁ w₂ : DualNumber ℝ) :
    parabolicSMulN a (parabolicAddN w₁ w₂) =
      parabolicAddN (parabolicSMulN a w₁) (parabolicSMulN a w₂) := by
  rw [parabolicAddN_eq_ofHomogPolarN, parabolicAddN_eq_ofHomogPolarN,
    (toHomogPolarN_intertwines 0 a w₁ w₁ w₂).2.2.2.1,
    (toHomogPolarN_intertwines 0 a w₂ w₁ w₂).2.2.2.1, ← smul_add]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_parabolicSMulN, fst_ofHomogPolarN, fst_ofHomogPolarN, angProd_smul, modCoord_smul,
      mul_div_mul_left _ _ ha]
  · rw [snd_parabolicSMulN, fst_ofHomogPolarN, snd_ofHomogPolarN, snd_ofHomogPolarN, angProd_smul,
      modCoord_smul, mul_div_mul_left _ _ ha]
    ring

/-- Right scalar distributivity $(a + b) \cdot w = a \cdot w + b \cdot w$ for `parabolicSMulN`
when $a + b \ne 0$ and $|w| \ne 0$. -/
theorem add_parabolicSMulN {a b : ℝ} {w : DualNumber ℝ} (hab : a + b ≠ 0)
    (hw : parabolicModN w ≠ 0) :
    parabolicSMulN (a + b) w = parabolicAddN (parabolicSMulN a w) (parabolicSMulN b w) := by
  have hne : parabolicModN (parabolicSMulN (a + b) w) ≠ 0 := by
    rw [parabolicModN_smul]; exact mul_ne_zero hab hw
  rw [← ofHomogPolarN_toHomogPolarN hne, (toHomogPolarN_intertwines 0 (a + b) w w w).2.2.2.1,
    add_smul, ← (toHomogPolarN_intertwines 0 a w w w).2.2.2.1,
    ← (toHomogPolarN_intertwines 0 b w w w).2.2.2.1, ← parabolicAddN_eq_ofHomogPolarN]

/-- Commutativity of `parabolicAddNPrime`. -/
theorem parabolicAddNPrime_comm (w₁ w₂ : DualNumber ℝ) :
    parabolicAddNPrime w₁ w₂ = parabolicAddNPrime w₂ w₁ := by
  rw [parabolicAddNPrime_eq_ofHomogPolarNPrime, parabolicAddNPrime_eq_ofHomogPolarNPrime, add_comm]

/-- Associativity of `parabolicAddNPrime` away from intermediate homogeneous polar zeros. -/
theorem parabolicAddNPrime_assoc {w₁ w₂ w₃ : DualNumber ℝ}
    (ha12 : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr12 : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0)
    (ha23 : (toHomogPolarNPrime w₂ + toHomogPolarNPrime w₃).angProd ≠ 0)
    (hr23 : parabolicModNPrime w₂ + parabolicModNPrime w₃ ≠ 0) :
    parabolicAddNPrime (parabolicAddNPrime w₁ w₂) w₃ =
      parabolicAddNPrime w₁ (parabolicAddNPrime w₂ w₃) := by
  rw [parabolicAddNPrime_eq_ofHomogPolarNPrime (parabolicAddNPrime w₁ w₂),
    toHomogPolarNPrime_add ha12 hr12, add_assoc, ← toHomogPolarNPrime_add ha23 hr23,
    ← parabolicAddNPrime_eq_ofHomogPolarNPrime]

private lemma fst_snd_parabolicAddNPrime_ne_zero {w₁ w₂ : DualNumber ℝ}
    (ha : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0) :
    (parabolicAddNPrime w₁ w₂).fst ≠ 0 ∧ (parabolicAddNPrime w₁ w₂).snd + 1 ≠ 0 := by
  have hr' : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).modCoord ≠ 0 := hr
  have hu : (parabolicAddNPrime w₁ w₂).fst ≠ 0 := by
    rw [parabolicAddNPrime_eq_ofHomogPolarNPrime, fst_ofHomogPolarNPrime]
    exact div_ne_zero hr' ha
  refine ⟨hu, ?_⟩
  rw [parabolicAddNPrime_eq_ofHomogPolarNPrime, snd_ofHomogPolarNPrime, sub_add_cancel,
    ← fst_ofHomogPolarNPrime, ← parabolicAddNPrime_eq_ofHomogPolarNPrime]
  exact div_ne_zero (pow_ne_zero 2 hu) hr'

/-- Distributivity of `parabolicMulNPrime` over `parabolicAddNPrime` on the nonvanishing domain. -/
theorem parabolicMulNPrime_add {w w₁ w₂ : DualNumber ℝ}
    (hw_u : w.fst ≠ 0) (hw_v : w.snd + 1 ≠ 0)
    (ha12 : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr12 : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0)
    (hu₁ : w.fst + w₁.fst ≠ 0) (hu₂ : w.fst + w₂.fst ≠ 0)
    (hu : w.fst + (parabolicAddNPrime w₁ w₂).fst ≠ 0) :
    parabolicMulNPrime w (parabolicAddNPrime w₁ w₂) =
      parabolicAddNPrime (parabolicMulNPrime w w₁) (parabolicMulNPrime w w₂) := by
  obtain ⟨hs_u, hs_v⟩ := fst_snd_parabolicAddNPrime_ne_zero ha12 hr12
  have hprod_u : (parabolicMulNPrime w (parabolicAddNPrime w₁ w₂)).fst ≠ 0 :=
    div_ne_zero (mul_ne_zero hw_u hs_u) hu
  have hprod_v : (parabolicMulNPrime w (parabolicAddNPrime w₁ w₂)).snd + 1 ≠ 0 := by
    rw [snd_parabolicMulNPrime, sub_add_cancel]
    exact div_ne_zero (mul_ne_zero hw_v hs_v) (pow_ne_zero 2 hu)
  rw [← ofHomogPolarNPrime_toHomogPolarNPrime hprod_u hprod_v,
    (toHomogPolarNPrime_intertwines 0 0 w w _).2.2.1 hu,
    toHomogPolarNPrime_add ha12 hr12, mul_add,
    ← (toHomogPolarNPrime_intertwines 0 0 w w w₁).2.2.1 hu₁,
    ← (toHomogPolarNPrime_intertwines 0 0 w w w₂).2.2.1 hu₂,
    ← parabolicAddNPrime_eq_ofHomogPolarNPrime]

/-- Rotational equivariance of `parabolicAddNPrime` under `parabolicRotNPrime t` on the
nonvanishing domain. -/
theorem parabolicRotNPrime_add {t : ℝ} {w₁ w₂ : DualNumber ℝ}
    (ha : (toHomogPolarNPrime w₁ + toHomogPolarNPrime w₂).angProd ≠ 0)
    (hr : parabolicModNPrime w₁ + parabolicModNPrime w₂ ≠ 0)
    (h₁ : 1 + t * w₁.fst ≠ 0) (h₂ : 1 + t * w₂.fst ≠ 0)
    (hz : 1 + t * (parabolicAddNPrime w₁ w₂).fst ≠ 0) :
    parabolicRotNPrime t (parabolicAddNPrime w₁ w₂) =
      parabolicAddNPrime (parabolicRotNPrime t w₁) (parabolicRotNPrime t w₂) := by
  obtain ⟨hs_u, hs_v⟩ := fst_snd_parabolicAddNPrime_ne_zero ha hr
  have hrot_u : (parabolicRotNPrime t (parabolicAddNPrime w₁ w₂)).fst ≠ 0 := by
    rw [fst_parabolicRotNPrime]; exact div_ne_zero hs_u hz
  have hrot_v : (parabolicRotNPrime t (parabolicAddNPrime w₁ w₂)).snd + 1 ≠ 0 := by
    rw [snd_parabolicRotNPrime_add_one hz]; exact div_ne_zero hs_v (pow_ne_zero 2 hz)
  rw [← ofHomogPolarNPrime_toHomogPolarNPrime hrot_u hrot_v,
    (toHomogPolarNPrime_intertwines t 0 _ w₁ w₂).2.2.2.1 hz,
    toHomogPolarNPrime_add ha hr, (homogPolar_algebraic_properties t 0 _ _).2.1,
    ← (toHomogPolarNPrime_intertwines t 0 w₁ w₁ w₂).2.2.2.1 h₁,
    ← (toHomogPolarNPrime_intertwines t 0 w₂ w₁ w₂).2.2.2.1 h₂,
    ← parabolicAddNPrime_eq_ofHomogPolarNPrime]

/-- Left scalar distributivity $a \cdot (w_1 + w_2) = a \cdot w_1 + a \cdot w_2$ for
`parabolicSMulNPrime` when $a \ne 0$. -/
theorem parabolicSMulNPrime_add {a : ℝ} (ha : a ≠ 0) (w₁ w₂ : DualNumber ℝ) :
    parabolicSMulNPrime a (parabolicAddNPrime w₁ w₂) =
      parabolicAddNPrime (parabolicSMulNPrime a w₁) (parabolicSMulNPrime a w₂) := by
  rw [parabolicAddNPrime_eq_ofHomogPolarNPrime, parabolicAddNPrime_eq_ofHomogPolarNPrime,
    (toHomogPolarNPrime_intertwines 0 a w₁ w₁ w₂).2.1,
    (toHomogPolarNPrime_intertwines 0 a w₂ w₁ w₂).2.1, ← smul_add]
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_parabolicSMulNPrime, fst_ofHomogPolarNPrime, fst_ofHomogPolarNPrime, angProd_smul,
      modCoord_smul, mul_div_mul_left _ _ ha]
  · rw [snd_parabolicSMulNPrime, snd_ofHomogPolarNPrime, snd_ofHomogPolarNPrime, sub_add_cancel,
      angProd_smul, modCoord_smul, mul_div_mul_left _ _ ha, div_div, mul_comm a]

/-- Right scalar distributivity $(a + b) \cdot w = a \cdot w + b \cdot w$ for
`parabolicSMulNPrime` when $a + b \ne 0$, $u \ne 0$, and $v + 1 \ne 0$. -/
theorem add_parabolicSMulNPrime {a b : ℝ} {w : DualNumber ℝ} (hab : a + b ≠ 0)
    (hu : w.fst ≠ 0) (hv : w.snd + 1 ≠ 0) :
    parabolicSMulNPrime (a + b) w =
      parabolicAddNPrime (parabolicSMulNPrime a w) (parabolicSMulNPrime b w) := by
  have hsmul_v : (parabolicSMulNPrime (a + b) w).snd + 1 ≠ 0 := by
    rw [snd_parabolicSMulNPrime, sub_add_cancel]; exact div_ne_zero hv hab
  rw [← ofHomogPolarNPrime_toHomogPolarNPrime (w := parabolicSMulNPrime (a + b) w) hu hsmul_v,
    (toHomogPolarNPrime_intertwines 0 (a + b) w w w).2.1, add_smul,
    ← (toHomogPolarNPrime_intertwines 0 a w w w).2.1,
    ← (toHomogPolarNPrime_intertwines 0 b w w w).2.1, ← parabolicAddNPrime_eq_ofHomogPolarNPrime]

/-- Exotic additive inverse $(u, 2 u^2 - v)$ for subgroup $N$. -/
def parabolicNegN (w : DualNumber ℝ) : DualNumber ℝ := ⟨w.fst, 2 * w.fst ^ 2 - w.snd⟩

/-- Exotic additive inverse $(u, -v - 2)$ for subgroup $N'$. -/
def parabolicNegNPrime (w : DualNumber ℝ) : DualNumber ℝ := ⟨w.fst, -w.snd - 2⟩

/-- Repaired ideal-zero family $(t, t^3 - 1)$ ($t \to +\infty$, tending to $(\infty, +\infty)$
rather than $(\infty, -1)$) representing $[0, 0]$ in homogeneous polar coordinates for $N'$. -/
def parabolicIdealZeroNPrime (t : ℝ) : DualNumber ℝ := ⟨t, t ^ 3 - 1⟩

@[simp] theorem fst_parabolicNegN (w : DualNumber ℝ) : (parabolicNegN w).fst = w.fst := rfl
@[simp] theorem snd_parabolicNegN (w : DualNumber ℝ) :
    (parabolicNegN w).snd = 2 * w.fst ^ 2 - w.snd := rfl
@[simp] theorem fst_parabolicNegNPrime (w : DualNumber ℝ) :
    (parabolicNegNPrime w).fst = w.fst := rfl
@[simp] theorem snd_parabolicNegNPrime (w : DualNumber ℝ) :
    (parabolicNegNPrime w).snd = -w.snd - 2 := rfl
@[simp] theorem fst_parabolicIdealZeroNPrime (t : ℝ) :
    (parabolicIdealZeroNPrime t).fst = t := rfl
@[simp] theorem snd_parabolicIdealZeroNPrime (t : ℝ) :
    (parabolicIdealZeroNPrime t).snd = t ^ 3 - 1 := rfl

@[simp] theorem parabolicArgN_neg (w : DualNumber ℝ) :
    parabolicArgN (parabolicNegN w) = parabolicArgN w := rfl

/-- `parabolicNegN` negates `parabolicModN`. -/
theorem parabolicModN_neg (w : DualNumber ℝ) :
    parabolicModN (parabolicNegN w) = -parabolicModN w := by simp; ring

@[simp] theorem parabolicArgNPrime_neg (w : DualNumber ℝ) :
    parabolicArgNPrime (parabolicNegNPrime w) = parabolicArgNPrime w := rfl

/-- `parabolicNegNPrime` negates `parabolicModNPrime`. -/
theorem parabolicModNPrime_neg (w : DualNumber ℝ) :
    parabolicModNPrime (parabolicNegNPrime w) = -parabolicModNPrime w := by
  rw [parabolicModNPrime_apply, fst_parabolicNegNPrime, snd_parabolicNegNPrime,
    show -w.snd - 2 + 1 = -(w.snd + 1) by ring, div_neg, ← parabolicModNPrime_apply]

/-- Zero vector $(0, 0)$ and additive inverse properties for `parabolicAddN` and `parabolicNegN`. -/
theorem parabolicZeroNegN_properties (w : DualNumber ℝ) :
    toHomogPolarN 0 = 0 ∧
      (parabolicModN w ≠ 0 → parabolicAddN w 0 = w ∧ parabolicAddN 0 w = w) ∧
      parabolicNegN w = parabolicSMulN (-1) w ∧
      toHomogPolarN (parabolicNegN w) = -toHomogPolarN w ∧
      parabolicModN (parabolicAddN w (parabolicNegN w)) = 0 := by
  have h0 : toHomogPolarN 0 = 0 := by ext <;> simp
  refine ⟨h0, fun hw ↦ ?_, ?_, ?_, by rw [parabolicModN_add, parabolicModN_neg, add_neg_cancel]⟩
  · exact ⟨by rw [parabolicAddN_eq_ofHomogPolarN, h0, add_zero, ofHomogPolarN_toHomogPolarN hw],
      by rw [parabolicAddN_eq_ofHomogPolarN, h0, zero_add, ofHomogPolarN_toHomogPolarN hw]⟩
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring
  · ext <;> simp <;> ring

/-- Additive inverse and ideal-zero properties for `parabolicAddNPrime` and `parabolicNegNPrime`:
`parabolicNegNPrime w` equals $(-1) \cdot w$ and maps to `-toHomogPolarNPrime w`, while
`parabolicIdealZeroNPrime t` $= (t, t^3 - 1)$ as $t \to +\infty$ has $u \to +\infty$,
$\arg' \to 0$, $|\cdot|' \to 0$, and acts asymptotically as additive identity for
`parabolicAddNPrime`. -/
theorem parabolicZeroNegNPrime_properties (w : DualNumber ℝ) :
    parabolicNegNPrime w = parabolicSMulNPrime (-1) w ∧
      toHomogPolarNPrime (parabolicNegNPrime w) = -toHomogPolarNPrime w ∧
      Filter.Tendsto (fun t : ℝ ↦ parabolicArgNPrime (parabolicIdealZeroNPrime t))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t : ℝ ↦ parabolicModNPrime (parabolicIdealZeroNPrime t))
        Filter.atTop (nhds 0) ∧
      (w.fst ≠ 0 → w.snd + 1 ≠ 0 →
        Filter.Tendsto (fun t : ℝ ↦ parabolicAddNPrime w (parabolicIdealZeroNPrime t))
          Filter.atTop (nhds w)) := by
  refine ⟨?_, ?_, ?_, ?_, fun hu hv ↦ ?_⟩
  · refine TrivSqZeroExt.ext ?_ ?_ <;> simp; ring
  · ext
    · rw [angProd_toHomogPolarNPrime, fst_parabolicNegNPrime, snd_parabolicNegNPrime,
        show -w.snd - 2 + 1 = -(w.snd + 1) by ring, div_neg, angProd_neg,
        angProd_toHomogPolarNPrime]
    · simp only [modCoord_toHomogPolarNPrime, parabolicModNPrime_neg, modCoord_neg]
  · simpa [parabolicArgNPrime_apply, one_div] using tendsto_inv_atTop_zero
  · have hev : (fun t : ℝ ↦ t⁻¹) =ᶠ[Filter.atTop]
        fun t : ℝ ↦ parabolicModNPrime (parabolicIdealZeroNPrime t) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      rw [parabolicModNPrime_apply, fst_parabolicIdealZeroNPrime, snd_parabolicIdealZeroNPrime,
        sub_add_cancel, eq_div_iff (pow_ne_zero 3 ht.ne')]
      have hmul : t⁻¹ * t ^ 3 = (t⁻¹ * t) * t ^ 2 := by ring
      rw [hmul, inv_mul_cancel₀ ht.ne', one_mul]
    exact Filter.Tendsto.congr' hev tendsto_inv_atTop_zero
  · have ha : (toHomogPolarNPrime w).angProd ≠ 0 := by simp [div_ne_zero hu hv]
    have hr : (toHomogPolarNPrime w).modCoord ≠ 0 := by simp [div_ne_zero (pow_ne_zero 2 hu) hv]
    have hA : Filter.Tendsto
        (fun t : ℝ ↦
          (toHomogPolarNPrime w + toHomogPolarNPrime (parabolicIdealZeroNPrime t)).angProd)
        Filter.atTop (nhds (toHomogPolarNPrime w).angProd) := by
      have hev : (fun t : ℝ ↦ (toHomogPolarNPrime w).angProd + t⁻¹ * t⁻¹) =ᶠ[Filter.atTop]
          fun t : ℝ ↦
            (toHomogPolarNPrime w + toHomogPolarNPrime (parabolicIdealZeroNPrime t)).angProd := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [angProd_add, angProd_toHomogPolarNPrime (parabolicIdealZeroNPrime t),
          fst_parabolicIdealZeroNPrime, snd_parabolicIdealZeroNPrime, sub_add_cancel]
        congr 1
        rw [eq_div_iff (pow_ne_zero 3 ht.ne')]
        have hmul : t⁻¹ * t⁻¹ * t ^ 3 = (t⁻¹ * t) * (t⁻¹ * t) * t := by ring
        rw [hmul, inv_mul_cancel₀ ht.ne', one_mul, one_mul]
      refine Filter.Tendsto.congr' hev ?_
      have h0 := (tendsto_const_nhds (x := (toHomogPolarNPrime w).angProd)).add
        (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero)
      simpa using h0
    have hR : Filter.Tendsto
        (fun t : ℝ ↦
          (toHomogPolarNPrime w + toHomogPolarNPrime (parabolicIdealZeroNPrime t)).modCoord)
        Filter.atTop (nhds (toHomogPolarNPrime w).modCoord) := by
      have hev : (fun t : ℝ ↦ (toHomogPolarNPrime w).modCoord + t⁻¹) =ᶠ[Filter.atTop]
          fun t : ℝ ↦
            (toHomogPolarNPrime w + toHomogPolarNPrime (parabolicIdealZeroNPrime t)).modCoord := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
        rw [modCoord_add, modCoord_toHomogPolarNPrime (parabolicIdealZeroNPrime t),
          parabolicModNPrime_apply, fst_parabolicIdealZeroNPrime, snd_parabolicIdealZeroNPrime,
          sub_add_cancel]
        congr 1
        rw [eq_div_iff (pow_ne_zero 3 ht.ne')]
        have hmul : t⁻¹ * t ^ 3 = (t⁻¹ * t) * t ^ 2 := by ring
        rw [hmul, inv_mul_cancel₀ ht.ne', one_mul]
      refine Filter.Tendsto.congr' hev ?_
      have h0 := (tendsto_const_nhds (x := (toHomogPolarNPrime w).modCoord)).add
        tendsto_inv_atTop_zero
      simpa using h0
    have hw_eq := ofHomogPolarNPrime_toHomogPolarNPrime hu hv
    have hw_fst : w.fst = (toHomogPolarNPrime w).modCoord / (toHomogPolarNPrime w).angProd := by
      simpa using (congr_arg TrivSqZeroExt.fst hw_eq).symm
    have hw_snd : w.snd =
        ((toHomogPolarNPrime w).modCoord / (toHomogPolarNPrime w).angProd) ^ 2 /
          (toHomogPolarNPrime w).modCoord - 1 := by
      simpa using (congr_arg TrivSqZeroExt.snd hw_eq).symm
    rw [tendsto_dualNumber_iff, hw_fst, hw_snd]
    simp only [parabolicAddNPrime_eq_ofHomogPolarNPrime, fst_ofHomogPolarNPrime,
      snd_ofHomogPolarNPrime]
    exact ⟨hR.div hA ha, (((hR.div hA ha).pow 2).div hR hr).sub tendsto_const_nhds⟩

/-- Disproof of the printed $(\infty, -1)$ zero vector in Proposition 23 ($N'$): for any family
$z(t) \in \mathbb{R}[\varepsilon]$ with $|z(t)_1| \to +\infty$, $z(t)_2 \to -1$, and
$z(t)_2 + 1 \ne 0$ eventually, $|z(t)|'$ fails to converge to $0$ and $1 +_{N'} z(t)$ (where
$1 = (1, 0) \in \mathbb{R}[\varepsilon]$) fails to converge to $1$. -/
theorem printed_parabolicZeroNPrime_disproof {z : ℝ → DualNumber ℝ}
    (hu : Filter.Tendsto (fun t ↦ |(z t).fst|) Filter.atTop Filter.atTop)
    (hv : Filter.Tendsto (fun t ↦ (z t).snd) Filter.atTop (nhds (-1)))
    (hdom : ∀ᶠ t in Filter.atTop, (z t).snd + 1 ≠ 0) :
    ¬ Filter.Tendsto (fun t ↦ parabolicModNPrime (z t)) Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun t ↦ parabolicAddNPrime 1 (z t)) Filter.atTop (nhds 1) := by
  have hd0 : Filter.Tendsto (fun t ↦ (z t).snd + 1) Filter.atTop (nhds 0) := by
    have h := hv.add (tendsto_const_nhds (x := (1 : ℝ))); norm_num at h; exact h
  have hd_lt : ∀ᶠ t in Filter.atTop, |(z t).snd + 1| < 1 :=
    (hd0.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).mono
      fun _ ht ↦ abs_lt.mpr ht
  have hu_ge : ∀ᶠ t in Filter.atTop, 4 ≤ |(z t).fst| :=
    hu.eventually (Filter.eventually_ge_atTop 4)
  refine ⟨fun hmod ↦ ?_, fun hadd ↦ ?_⟩
  · have hm_lt : ∀ᶠ t in Filter.atTop, |parabolicModNPrime (z t)| < 1 :=
      (hmod.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one)).mono
        fun _ ht ↦ abs_lt.mpr ht
    rcases ((hdom.and hd_lt).and (hu_ge.and hm_lt)).exists with ⟨t, ⟨hd_ne, hd1⟩, hu4, hm1⟩
    rw [parabolicModNPrime_apply, abs_div, abs_pow] at hm1
    have hgt : 1 < |(z t).fst| ^ 2 / |(z t).snd + 1| :=
      (one_lt_div (abs_pos.mpr hd_ne)).mpr (by nlinarith)
    linarith
  · have h1 : Filter.Tendsto (fun t ↦ (parabolicAddNPrime 1 (z t)).fst) Filter.atTop (nhds 1) := by
      simpa using (tendsto_dualNumber_iff.mp hadd).1
    have hfst_lt : ∀ᶠ t in Filter.atTop, |(parabolicAddNPrime 1 (z t)).fst| < 2 :=
      (h1.eventually (Ioo_mem_nhds (by norm_num : (-2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))).mono
        fun _ ht ↦ abs_lt.mpr ht
    rcases ((hdom.and hd_lt).and (hu_ge.and hfst_lt)).exists with ⟨t, ⟨hd_ne, hd1⟩, hu4, hf2⟩
    set u := (z t).fst
    set d := (z t).snd + 1
    have hdu_abs : |d + u| < |u| + 1 := by linarith [abs_add_le d u]
    have hdu_ne : d + u ≠ 0 := fun h0 ↦ by
      have h1 : |u| = |-d| := congrArg abs (by linarith : u = -d)
      rw [abs_neg] at h1; linarith
    have hf_eq : (parabolicAddNPrime 1 (z t)).fst = (d + u ^ 2) / (d + u) := by
      rw [parabolicAddNPrime_eq_ofHomogPolarNPrime, fst_ofHomogPolarNPrime, modCoord_add,
        angProd_add, modCoord_toHomogPolarNPrime, angProd_toHomogPolarNPrime,
        modCoord_toHomogPolarNPrime, angProd_toHomogPolarNPrime, parabolicModNPrime_apply,
        parabolicModNPrime_apply, TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one]
      change ((1 : ℝ) ^ 2 / ((0 : ℝ) + 1) + u ^ 2 / d) / ((1 : ℝ) / ((0 : ℝ) + 1) + u / d) = _
      field_simp [hd_ne, hdu_ne]; ring
    have hnum_pos : 0 < d + u ^ 2 := by
      have hdb := (abs_lt.mp hd1).1
      have husq : 4 * |u| ≤ u ^ 2 := by have := sq_abs u; nlinarith
      linarith
    rw [hf_eq, abs_div, abs_of_pos hnum_pos, div_lt_iff₀ (abs_pos.mpr hdu_ne)] at hf2
    have hdb := (abs_lt.mp hd1).1
    have husq : 4 * |u| ≤ u ^ 2 := by have := sq_abs u; nlinarith
    linarith

end Papers.arxiv_0909_4464

end
