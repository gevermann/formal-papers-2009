module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhang Shifang, Zhong Huaijie, Wu Junde,
   "Spectra of Upper-triangular Operator Matrix", arXiv:0906.5055,
   https://arxiv.org/abs/0906.5055. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0906_5055.Defs

import PaperLib.Algebra.Module.AscentDescent
import PaperLib.Analysis.Fredholm.EssentialSpectrum
import PaperLib.Analysis.Fredholm.SemiFredholm
import Mathlib.Algebra.Module.LinearMap.FiniteRange
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.Fredholm.Transpose
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.Topology.Algebra.Module.Complement

/-!
# Semi-Fredholm, Weyl, and Invertibility Theory for Upper-Triangular Block Operators

Finite-rank parametrix characterizations, composition and direct-sum stability, Fredholm extended
index additivity, corner necessary conditions, diagonal-to-block spectral inclusions, and §2
Lemmas 2.4(i)–(iii), 2.7(v)–(xii), and 2.8 for $2 \times 2$ upper-triangular operator matrices
$M_C = \begin{pmatrix} A & C \\ 0 & B \end{pmatrix}$ on complex Banach spaces, formalized under
standard Lean axioms.

## Source correspondence (`main.tex` §2)

* Finite-rank parametrix criteria, Fredholm composition stability, `prodMap` characterizations,
  and factorization inclusions from `upperTriangularBlock_factor`.
* Lemma 2.4(i)–(iii) (`main.tex:432-437`): `lemma2_4_i`, `lemma2_4_ii`,
  `index_upperTriangularBlock`, `lemma2_4_iii`.
* Lemma 2.7(v)–(xii) (`main.tex:592-600`, paper labels `(v)`–`(vvii)`): `lemma2_7_v` through
  `lemma2_7_xii`.
* Lemma 2.8(i)–(iv) (`main.tex:625-630`): `lemma2_8_i` through `lemma2_8_iv`.
-/

namespace Papers.arxiv_0906_5055

open ContinuousLinearMap Set Module.End
open scoped Topology ENNReal

public noncomputable section

/-! ### 1. Finite-Rank Parametrix Criteria, Composition Stability, and Extended Index -/

section ParametrixAndComp

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private lemma closedComplemented_sup_of_finiteDimensional [CompleteSpace Y]
    {p w : Submodule ℂ Y} (hp : p.ClosedComplemented) [FiniteDimensional ℂ w] :
    (p ⊔ w).ClosedComplemented := by
  obtain ⟨b, hpb⟩ := hp.exists_isTopCompl; have hb_closed : IsClosed (b : Set Y) := hpb.isClosed'
  let v : Submodule ℂ b := (p ⊔ w).comap b.subtype
  let φ : w →ₗ[ℂ] b := (b.projectionOnto p hpb.isCompl.symm).comp w.subtype
  have hv_le : v ≤ φ.range := by
    rintro ⟨y, hyb⟩ hyv; obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hyv
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    have h1 : b.projectionL p hpb.symm (u + z) = u + z :=
      (b.projectionL_eq_self_iff hpb.symm (u + z)).mpr hyb
    have h2 : b.projectionL p hpb.symm u = 0 :=
      (b.projectionL_apply_eq_zero_iff hpb.symm).mpr hu
    change (b.projectionOnto p hpb.isCompl.symm z : Y) = u + z
    rw [← b.coe_projectionOntoL hpb.symm, b.coe_projectionOntoL_apply hpb.symm]
    rw [map_add, h2, zero_add] at h1; exact h1
  have : FiniteDimensional ℂ φ.range := Module.Finite.range φ
  have : FiniteDimensional ℂ v := Submodule.finiteDimensional_of_le hv_le
  obtain ⟨c₀, hc₀⟩ := (Submodule.ClosedComplemented.of_finiteDimensional v).exists_isTopCompl
  let c : Submodule ℂ Y := c₀.map b.subtype
  have hc_closed : IsClosed (c : Set Y) :=
    hb_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hc₀.isClosed'
  have hcompl : IsCompl (p ⊔ w) c := by
    refine ⟨Submodule.disjoint_def.mpr fun y hypw hyc ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun y _ ↦ ?_)⟩
    · obtain ⟨⟨y', hyb⟩, hyc₀, rfl⟩ := Submodule.mem_map.mp hyc
      have hyv : (⟨y', hyb⟩ : b) ∈ v := hypw
      exact congrArg Subtype.val (Submodule.disjoint_def.mp hc₀.isCompl.disjoint _ hyv hyc₀)
    · have htop1 : y ∈ p ⊔ b := hpb.isCompl.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp htop1
      have htop2 : (⟨y₂, hy₂⟩ : b) ∈ v ⊔ c₀ := hc₀.isCompl.sup_eq_top ▸ Submodule.mem_top
      obtain ⟨v₀, hv₀, c₁, hc₁, hvc⟩ := Submodule.mem_sup.mp htop2
      rw [show y₂ = (v₀ : Y) + (c₁ : Y) from congrArg Subtype.val hvc.symm, ← add_assoc]
      exact Submodule.add_mem_sup ((p ⊔ w).add_mem (Submodule.mem_sup_left hy₁) hv₀)
        (Submodule.mem_map_of_mem hc₁)
  exact Submodule.ClosedComplemented.of_isCompl_isClosed hcompl
    (Submodule.isClosed_sup_finiteDimensional p w hp.isClosed) hc_closed

private def complRangeEquiv [CompleteSpace X] [CompleteSpace Y] (T : X →L[ℂ] Y)
    (hclosed : IsClosed (T.range : Set Y)) {M : Submodule ℂ X}
    (hker : T.ker.IsTopCompl M) : M ≃L[ℂ] T.range :=
  let _ : CompleteSpace M := hker.isClosed'.completeSpace_coe
  let _ : CompleteSpace T.range := hclosed.completeSpace_coe
  ContinuousLinearEquiv.ofBijective
    (T.codRestrict T.range (fun x ↦ ⟨x, rfl⟩) |>.comp M.subtypeL)
    (LinearMap.ker_eq_bot.mpr fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h ↦ Subtype.ext <| sub_eq_zero.mp <| by
      have hm : m₁ - m₂ ∈ T.ker := by
        change T (m₁ - m₂) = 0; rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      exact Submodule.disjoint_def.mp hker.isCompl.disjoint _ hm (M.sub_mem hm₁ hm₂))
    (LinearMap.range_eq_top.mpr fun ⟨_, x, rfl⟩ ↦ by
      refine ⟨⟨M.projectionL T.ker hker.symm x, M.projectionL_apply_mem hker.symm x⟩,
        Subtype.ext ?_⟩
      have hsum := congrArg T (T.ker.projectionL_add_projectionL_eq_self hker x)
      have hk : T (T.ker.projectionL M hker x) = 0 := T.ker.projectionL_apply_mem hker x
      rw [map_add, hk, zero_add] at hsum; exact hsum)

/-- On complex Banach spaces, $T \in \Phi_l(X, Y)$ iff $T$ admits a bounded left parametrix
modulo finite-rank operators. -/
theorem isLeftSemiFredholm_iff_exists_leftParametrix [CompleteSpace X] [CompleteSpace Y]
    {T : X →L[ℂ] Y} :
    IsLeftSemiFredholm T ↔ ∃ S : Y →L[ℂ] X,
      LinearMap.HasFiniteRange (S.comp T - ContinuousLinearMap.id ℂ X).toLinearMap := by
  rw [isLeftSemiFredholm_iff]; constructor
  · rintro ⟨hran, hker⟩; have : FiniteDimensional ℂ T.ker := hker
    obtain ⟨M, hM⟩ := (Submodule.ClosedComplemented.of_finiteDimensional T.ker).exists_isTopCompl
    obtain ⟨N, hN⟩ := hran.exists_isTopCompl; let e := complRangeEquiv T hran.isClosed hM
    let S : Y →L[ℂ] X :=
      M.subtypeL.comp ((e.symm : T.range →L[ℂ] M).comp (T.range.projectionOntoL N hN))
    refine ⟨S, ?_⟩
    have heq : S.comp T - ContinuousLinearMap.id ℂ X = -T.ker.projectionL M hM := by
      ext x; have hsum := T.ker.projectionL_add_projectionL_eq_self hM x
      have hk : T (T.ker.projectionL M hM x) = 0 := T.ker.projectionL_apply_mem hM x
      set m : M := ⟨M.projectionL T.ker hM.symm x, M.projectionL_apply_mem hM.symm x⟩
      have hTx : T x = T m := by
        have h1 := congrArg T hsum; rw [map_add, hk, zero_add] at h1; exact h1.symm
      have hproj : T.range.projectionOntoL N hN (T x) = e m := by
        rw [hTx]; exact T.range.projectionOntoL_apply_left hN ⟨T m, ⟨m, rfl⟩⟩
      have hST : S (T x) = (m : X) := by
        change (e.symm (T.range.projectionOntoL N hN (T x)) : X) = (m : X)
        rw [hproj, e.symm_apply_apply]
      change S (T x) - x = -(T.ker.projectionL M hM x); conv_lhs => rw [hST, ← hsum]
      abel
    rw [heq, toLinearMap_neg]
    refine LinearMap.HasFiniteRange.neg (LinearMap.hasFiniteRange_iff_range.mpr ?_)
    rw [Submodule.toLinearMap_projectionL, Submodule.range_projection]; exact Submodule.FG.of_finite
  · rintro ⟨S, hR⟩; let F : X →L[ℂ] X := S.comp T
    have hF_eq : F = ContinuousLinearMap.id ℂ X + (S.comp T - ContinuousLinearMap.id ℂ X) := by
      ext x; simp [F]
    have hF : F.IsFredholm := hF_eq ▸ IsFredholm.id.add_hasFiniteRange hR
    have : FiniteDimensional ℂ F.ker := hF.finite_ker
    have hkerT : FiniteDimensional ℂ T.ker :=
      Submodule.finiteDimensional_of_le (S₂ := F.ker) fun x hx ↦ by
        change S (T x) = 0; rw [show T x = 0 from hx, map_zero]
    obtain ⟨M, hM⟩ := hF.closedComplemented_ker.exists_isTopCompl
    obtain ⟨N, hN⟩ := hF.closedComplemented_range.exists_isTopCompl
    let e := complRangeEquiv F hF.isClosed_range hM
    let π : X →L[ℂ] F.range := F.range.projectionOntoL N hN
    let Q : Y →L[ℂ] Y := T.comp (M.subtypeL.comp ((e.symm : F.range →L[ℂ] M).comp (π.comp S)))
    have hQTm (m : M) : Q (T m) = T m := by
      have hFm : π (S (T m)) = e m := F.range.projectionOntoL_apply_left hN ⟨F m, ⟨m, rfl⟩⟩
      change T (e.symm (π (S (T m))) : X) = T m; rw [hFm, e.symm_apply_apply]
    have hQ_idem : IsIdempotentElem Q := ContinuousLinearMap.ext fun y ↦ by
      change Q (T (e.symm (π (S y)) : X)) = T (e.symm (π (S y)) : X); exact hQTm (e.symm (π (S y)))
    have hQ_range : Q.range = M.map (T : X →ₗ[ℂ] Y) := by
      ext y; exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ ⟨e.symm (π (S z)), (e.symm (π (S z))).2, rfl⟩,
        fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨T x, hQTm ⟨x, hx⟩⟩⟩
    let W : Submodule ℂ Y := F.ker.map (T : X →ₗ[ℂ] Y)
    have : FiniteDimensional ℂ W := Module.Finite.map F.ker (T : X →ₗ[ℂ] Y)
    have hran_eq : T.range = Q.range ⊔ W := by
      have htop := congrArg (Submodule.map (T : X →ₗ[ℂ] Y)) hM.isCompl.sup_eq_top
      rw [Submodule.map_sup, Submodule.map_top] at htop
      change W ⊔ M.map (T : X →ₗ[ℂ] Y) = T.range at htop
      rw [← hQ_range, sup_comm] at htop; exact htop.symm
    exact ⟨hran_eq ▸ closedComplemented_sup_of_finiteDimensional
      hQ_idem.isTopCompl.closedComplemented, hkerT⟩

/-- On complex Banach spaces, $T \in \Phi_r(X, Y)$ (`IsLowerSemiFredholm`) iff $T$ admits a
bounded right parametrix modulo finite-rank operators. -/
theorem isLowerSemiFredholm_iff_exists_rightParametrix [CompleteSpace X] [CompleteSpace Y]
    {T : X →L[ℂ] Y} :
    T.IsLowerSemiFredholm ↔ ∃ S : Y →L[ℂ] X,
      LinearMap.HasFiniteRange (T.comp S - ContinuousLinearMap.id ℂ Y).toLinearMap := by
  rw [isLowerSemiFredholm_iff_closedComplemented_ker_and_cofg_range]; constructor
  · rintro ⟨hker, hcoker⟩
    have hc : T.HasClosedFiniteCoker := .of_cofg_range T hcoker
    have : FiniteDimensional ℂ (Y ⧸ T.range) := hcoker
    have hran : T.range.ClosedComplemented :=
      Submodule.ClosedComplemented.of_finiteDimensional_quotient hc.isClosed_range
    obtain ⟨M, hM⟩ := hker.exists_isTopCompl; obtain ⟨N, hN⟩ := hran.exists_isTopCompl
    have : FiniteDimensional ℂ N :=
      (Submodule.quotientEquivOfIsCompl T.range N hN.isCompl).finiteDimensional
    let e := complRangeEquiv T hc.isClosed_range hM
    let S : Y →L[ℂ] X :=
      M.subtypeL.comp ((e.symm : T.range →L[ℂ] M).comp (T.range.projectionOntoL N hN))
    refine ⟨S, ?_⟩
    have heq : T.comp S - ContinuousLinearMap.id ℂ Y = -N.projectionL T.range hN.symm := by
      ext y; set p : T.range := T.range.projectionOntoL N hN y
      have hTS : T (S y) = (p : Y) := by
        change (e (e.symm p) : Y) = (p : Y); rw [e.apply_symm_apply]
      have hsum := T.range.projectionL_add_projectionL_eq_self hN y
      have hp : (p : Y) = T.range.projectionL N hN y :=
        (T.range.coe_projectionOntoL_apply hN y).symm
      change T (S y) - y = -(N.projectionL T.range hN.symm y)
      rw [hTS, hp]; nth_rw 2 [← hsum]; abel
    rw [heq, toLinearMap_neg]
    refine LinearMap.HasFiniteRange.neg (LinearMap.hasFiniteRange_iff_range.mpr ?_)
    rw [Submodule.toLinearMap_projectionL, Submodule.range_projection]; exact Submodule.FG.of_finite
  · rintro ⟨S, hR⟩; let F : Y →L[ℂ] Y := T.comp S
    have hF_eq : F = ContinuousLinearMap.id ℂ Y + (T.comp S - ContinuousLinearMap.id ℂ Y) := by
      ext y; simp [F]
    have hF : F.IsFredholm := hF_eq ▸ IsFredholm.id.add_hasFiniteRange hR
    have hcokerT : T.range.CoFG :=
      Submodule.CoFG.of_le (LinearMap.range_comp_le_range (S : Y →ₗ[ℂ] X) (T : X →ₗ[ℂ] Y))
        hF.finite_coker
    obtain ⟨M, hM⟩ := hF.closedComplemented_ker.exists_isTopCompl
    obtain ⟨N, hN⟩ := hF.closedComplemented_range.exists_isTopCompl
    have : FiniteDimensional ℂ (Y ⧸ F.range) := hF.finite_coker
    have : FiniteDimensional ℂ N :=
      (Submodule.quotientEquivOfIsCompl F.range N hN.isCompl).finiteDimensional
    let e := complRangeEquiv F hF.isClosed_range hM
    let π : Y →L[ℂ] F.range := F.range.projectionOntoL N hN
    let Q : X →L[ℂ] X := S.comp (M.subtypeL.comp ((e.symm : F.range →L[ℂ] M).comp (π.comp T)))
    have hQSm (m : M) : Q (S m) = S m := by
      have hFm : π (T (S m)) = e m := F.range.projectionOntoL_apply_left hN ⟨F m, ⟨m, rfl⟩⟩
      change S (e.symm (π (T (S m))) : Y) = S m; rw [hFm, e.symm_apply_apply]
    have hQ_idem : IsIdempotentElem Q := ContinuousLinearMap.ext fun x ↦ by
      change Q (S (e.symm (π (T x)) : Y)) = S (e.symm (π (T x)) : Y); exact hQSm (e.symm (π (T x)))
    have hS_inj_M {m : M} (hSm : S m = 0) : m = 0 := by
      have hFm : (m : Y) ∈ F.ker := by change T (S m) = 0; rw [hSm, map_zero]
      exact Subtype.ext (Submodule.disjoint_def.mp hM.isCompl.disjoint _ hFm m.2)
    have hQ_ker : Q.ker = N.comap (T : X →ₗ[ℂ] Y) := by
      ext x; rw [LinearMap.mem_ker, Submodule.mem_comap]
      change S (e.symm (π (T x)) : Y) = 0 ↔ T x ∈ N
      rw [← F.range.projectionOntoL_apply_eq_zero_iff hN]
      exact ⟨fun h ↦ e.symm.injective ((hS_inj_M h).trans (map_zero e.symm).symm),
        fun h ↦ by rw [h]; simp⟩
    obtain ⟨W₀, hW₀⟩ := (T.ker.comap Q.ker.subtype).exists_isCompl
    have hmemN (x : X) (hx : x ∈ Q.ker) : T x ∈ N := by rw [hQ_ker] at hx; exact hx
    let ψ : W₀ →ₗ[ℂ] N :=
      LinearMap.codRestrict N ((T : X →ₗ[ℂ] Y).comp (Q.ker.subtype.comp W₀.subtype))
        fun w ↦ hmemN (w.1 : X) w.1.2
    have hψ_inj : Function.Injective ψ := fun w₁ w₂ hw ↦ Subtype.ext <| sub_eq_zero.mp <| by
      have hsub : w₁.1 - w₂.1 ∈ T.ker.comap Q.ker.subtype := by
        change T ((w₁.1 : X) - (w₂.1 : X)) = 0
        rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hw
      exact Submodule.disjoint_def.mp hW₀.disjoint _ hsub (W₀.sub_mem w₁.2 w₂.2)
    have : FiniteDimensional ℂ W₀ := FiniteDimensional.of_injective ψ hψ_inj
    let W : Submodule ℂ X := W₀.map Q.ker.subtype
    have : FiniteDimensional ℂ W := Module.Finite.map W₀ Q.ker.subtype
    have hker_le : T.ker ≤ Q.ker := fun x hx ↦ by
      rw [hQ_ker, Submodule.mem_comap]; have hx0 : T x = 0 := hx
      change T x ∈ N; rw [hx0]; exact N.zero_mem
    have hQker_eq : Q.ker = T.ker ⊔ W := by
      have htop := congrArg (Submodule.map Q.ker.subtype) hW₀.sup_eq_top
      rw [Submodule.map_sup, Submodule.map_top, Submodule.range_subtype,
        Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hker_le] at htop
      exact htop.symm
    have hcompl : IsCompl T.ker (Q.range ⊔ W) := by
      refine ⟨Submodule.disjoint_def.mpr fun x hxk hxrw ↦ ?_,
        codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
      · obtain ⟨r, hr, w, hw, rfl⟩ := Submodule.mem_sup.mp hxrw
        have hwQ : w ∈ Q.ker := by rw [hQker_eq]; exact Submodule.mem_sup_right hw
        have hrk : r ∈ Q.ker := by have := Q.ker.sub_mem (hker_le hxk) hwQ; simpa using this
        have hr0 : r = 0 := Submodule.disjoint_def.mp hQ_idem.isTopCompl.isCompl.disjoint _ hr hrk
        subst hr0; rw [zero_add] at hxk ⊢; obtain ⟨w₀, hw₀, rfl⟩ := Submodule.mem_map.mp hw
        simp [Submodule.disjoint_def.mp hW₀.disjoint _ hxk hw₀]
      · have htop : x ∈ Q.range ⊔ Q.ker :=
          hQ_idem.isTopCompl.isCompl.sup_eq_top ▸ Submodule.mem_top
        rw [hQker_eq] at htop; obtain ⟨r, hr, kw, hkw, rfl⟩ := Submodule.mem_sup.mp htop
        obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp hkw
        rw [show r + (k + w) = k + (r + w) by abel]
        exact Submodule.add_mem_sup hk (Submodule.add_mem_sup hr hw)
    exact ⟨Submodule.ClosedComplemented.of_isCompl_isClosed hcompl T.isClosed_ker
      (Submodule.isClosed_sup_finiteDimensional Q.range W
        hQ_idem.isTopCompl.closedComplemented.isClosed), hcokerT⟩

/-- Left semi-Fredholm operators are stable under finite-rank perturbations. -/
theorem IsLeftSemiFredholm.add_hasFiniteRange [CompleteSpace X] [CompleteSpace Y]
    {T R : X →L[ℂ] Y} (hT : IsLeftSemiFredholm T)
    (hR : LinearMap.HasFiniteRange R.toLinearMap) : IsLeftSemiFredholm (T + R) := by
  obtain ⟨S, hS⟩ := isLeftSemiFredholm_iff_exists_leftParametrix.mp hT
  refine isLeftSemiFredholm_iff_exists_leftParametrix.mpr ⟨S, ?_⟩
  have heq : (S.comp (T + R) - ContinuousLinearMap.id ℂ X).toLinearMap =
      (S.comp T - ContinuousLinearMap.id ℂ X).toLinearMap + S.toLinearMap.comp R.toLinearMap := by
    ext x; simp [add_sub_right_comm]
  rw [heq]; exact hS.add (hR.comp_left S.toLinearMap)
/-- Right semi-Fredholm (`IsLowerSemiFredholm`) operators are stable under finite-rank
perturbations. -/
theorem isLowerSemiFredholm_add_hasFiniteRange [CompleteSpace X] [CompleteSpace Y]
    {T R : X →L[ℂ] Y} (hT : T.IsLowerSemiFredholm)
    (hR : LinearMap.HasFiniteRange R.toLinearMap) : (T + R).IsLowerSemiFredholm := by
  obtain ⟨S, hS⟩ := isLowerSemiFredholm_iff_exists_rightParametrix.mp hT
  refine isLowerSemiFredholm_iff_exists_rightParametrix.mpr ⟨S, ?_⟩
  have heq : ((T + R).comp S - ContinuousLinearMap.id ℂ Y).toLinearMap =
      (T.comp S - ContinuousLinearMap.id ℂ Y).toLinearMap + R.toLinearMap.comp S.toLinearMap := by
    ext y; simp [add_sub_right_comm]
  rw [heq]; exact hS.add (hR.comp_right S.toLinearMap)
/-- Left semi-Fredholm operators between complex Banach spaces are closed under composition. -/
theorem IsLeftSemiFredholm.comp [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {S : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hS : IsLeftSemiFredholm S) (hT : IsLeftSemiFredholm T) :
    IsLeftSemiFredholm (S.comp T) := by
  obtain ⟨U₂, hU₂⟩ := isLeftSemiFredholm_iff_exists_leftParametrix.mp hS
  obtain ⟨U₁, hU₁⟩ := isLeftSemiFredholm_iff_exists_leftParametrix.mp hT
  refine isLeftSemiFredholm_iff_exists_leftParametrix.mpr ⟨U₁.comp U₂, ?_⟩
  have heq : ((U₁.comp U₂).comp (S.comp T) - ContinuousLinearMap.id ℂ X).toLinearMap =
      U₁.toLinearMap.comp ((U₂.comp S - ContinuousLinearMap.id ℂ Y).toLinearMap.comp
        T.toLinearMap) + (U₁.comp T - ContinuousLinearMap.id ℂ X).toLinearMap := by
    ext x; simp [sub_eq_add_neg, add_assoc]
  rw [heq]; exact ((hU₂.comp_right T.toLinearMap).comp_left U₁.toLinearMap).add hU₁
/-- First-factor inheritance for $\Phi_l$: if $S \circ T \in \Phi_l$, then $T \in \Phi_l$. -/
theorem IsLeftSemiFredholm.of_comp [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {S : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hST : IsLeftSemiFredholm (S.comp T)) :
    IsLeftSemiFredholm T := by
  obtain ⟨U, hU⟩ := isLeftSemiFredholm_iff_exists_leftParametrix.mp hST
  exact isLeftSemiFredholm_iff_exists_leftParametrix.mpr
    ⟨U.comp S, by simpa [comp_assoc] using hU⟩
/-- Right semi-Fredholm (`IsLowerSemiFredholm`) operators between complex Banach spaces are closed
under composition. -/
theorem IsLowerSemiFredholm.comp_banach [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {S : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hS : S.IsLowerSemiFredholm) (hT : T.IsLowerSemiFredholm) :
    (S.comp T).IsLowerSemiFredholm := by
  obtain ⟨U₂, hU₂⟩ := isLowerSemiFredholm_iff_exists_rightParametrix.mp hS
  obtain ⟨U₁, hU₁⟩ := isLowerSemiFredholm_iff_exists_rightParametrix.mp hT
  refine isLowerSemiFredholm_iff_exists_rightParametrix.mpr ⟨U₁.comp U₂, ?_⟩
  have heq : ((S.comp T).comp (U₁.comp U₂) - ContinuousLinearMap.id ℂ Z).toLinearMap =
      S.toLinearMap.comp ((T.comp U₁ - ContinuousLinearMap.id ℂ Y).toLinearMap.comp
        U₂.toLinearMap) + (S.comp U₂ - ContinuousLinearMap.id ℂ Z).toLinearMap := by
    ext z; simp [sub_eq_add_neg, add_assoc]
  rw [heq]; exact ((hU₁.comp_right U₂.toLinearMap).comp_left S.toLinearMap).add hU₂
/-- Second-factor inheritance for $\Phi_r$: if $S \circ T \in \Phi_r$, then $S \in \Phi_r$. -/
theorem IsLowerSemiFredholm.of_comp [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {S : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hST : (S.comp T).IsLowerSemiFredholm) :
    S.IsLowerSemiFredholm := by
  obtain ⟨U, hU⟩ := isLowerSemiFredholm_iff_exists_rightParametrix.mp hST
  exact isLowerSemiFredholm_iff_exists_rightParametrix.mpr
    ⟨T.comp U, by simpa [comp_assoc] using hU⟩

/-- First-factor inheritance for $\Phi_+$: if $S \circ T \in \Phi_+$, then $T \in \Phi_+$. -/
theorem IsUpperSemiFredholm.of_comp [CompleteSpace X] [CompleteSpace Y] [CompleteSpace Z]
    {S : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hST : (S.comp T).IsUpperSemiFredholm) :
    T.IsUpperSemiFredholm := by
  have : FiniteDimensional ℂ (S.comp T).ker := hST.finite_ker
  have hkerT : FiniteDimensional ℂ T.ker :=
    Submodule.finiteDimensional_of_le (S₂ := (S.comp T).ker) fun x hx ↦ by
      change S (T x) = 0; rw [show T x = 0 from hx, map_zero]
  obtain ⟨M, hM⟩ := hST.closedComplemented_ker.exists_isTopCompl
  obtain ⟨c, hc, hbound⟩ := (S.comp T).exists_norm_le_mul_norm_of_mem hST.isClosed_range hM
  let _ : CompleteSpace M := hM.isClosed'.completeSpace_coe
  let K : ℝ := c * max ‖S‖ 1
  have hK : 0 ≤ K := mul_nonneg hc.le (le_trans zero_le_one (le_max_right _ _))
  let A : M →L[ℂ] Y := T.comp M.subtypeL
  have hanti : AntilipschitzWith (Real.toNNReal K) A :=
    AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal K hK]
      calc ‖(x₁ : X) - (x₂ : X)‖
          ≤ c * ‖(S.comp T) ((x₁ : X) - (x₂ : X))‖ := hbound _ (M.sub_mem x₁.2 x₂.2)
        _ ≤ c * (‖S‖ * ‖T ((x₁ : X) - (x₂ : X))‖) :=
            mul_le_mul_of_nonneg_left (S.le_opNorm _) hc.le
        _ ≤ K * ‖A (x₁ - x₂)‖ := by
            change c * (‖S‖ * ‖T ((x₁ : X) - (x₂ : X))‖) ≤
              (c * max ‖S‖ 1) * ‖T ((x₁ : X) - (x₂ : X))‖
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hc.le
  have hMA_closed : IsClosed ((M.map (T : X →ₗ[ℂ] Y) : Submodule ℂ Y) : Set Y) := by
    convert hanti.isClosed_range A.uniformContinuous using 1; ext y; simp [A]
  let W : Submodule ℂ Y := (S.comp T).ker.map (T : X →ₗ[ℂ] Y)
  have : FiniteDimensional ℂ W := Module.Finite.map (S.comp T).ker (T : X →ₗ[ℂ] Y)
  have hran_eq : T.range = M.map (T : X →ₗ[ℂ] Y) ⊔ W := by
    have htop := congrArg (Submodule.map (T : X →ₗ[ℂ] Y)) hM.isCompl.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_top] at htop
    change W ⊔ M.map (T : X →ₗ[ℂ] Y) = T.range at htop; rw [sup_comm] at htop; exact htop.symm
  exact .of_isClosed_range_of_finite_ker T
    (hran_eq ▸ Submodule.isClosed_sup_finiteDimensional _ W hMA_closed) hkerT

/-- Second-factor inheritance for $\Phi_-$: if $S \circ T \in \Phi_-$, then $S \in \Phi_-$. -/
theorem HasClosedFiniteCoker.of_comp [CompleteSpace Y] [CompleteSpace Z]
    {S : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hST : (S.comp T).HasClosedFiniteCoker) :
    S.HasClosedFiniteCoker :=
  .of_cofg_range S (Submodule.CoFG.of_le
    (LinearMap.range_comp_le_range (T : X →ₗ[ℂ] Y) (S : Y →ₗ[ℂ] Z)) hST.finite_coker)

/-- Fredholm right composition stability for `IsLeftSemiFredholm`. -/
theorem IsLeftSemiFredholm.comp_isFredholm_right_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {T : Y →L[ℂ] Z} {F : X →L[ℂ] Y} (hF : F.IsFredholm) :
    IsLeftSemiFredholm (T.comp F) ↔ IsLeftSemiFredholm T := by
  refine ⟨fun hTF ↦ ?_, fun hT ↦ hT.comp
    (isLeftSemiFredholm_iff.mpr ⟨hF.closedComplemented_range, hF.finite_ker⟩)⟩
  obtain ⟨G, hGF⟩ := hF.exists_isQuasiInverse
  have hG : G.IsFredholm := .of_isQuasiInverse hGF.symm
  have hFG : LinearMap.HasFiniteRange (F.comp G - ContinuousLinearMap.id ℂ Y).toLinearMap :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hGF.2.equiv
  have heq : T = (T.comp F).comp G + (-T.comp (F.comp G - ContinuousLinearMap.id ℂ Y)) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]
  exact (hTF.comp (isLeftSemiFredholm_iff.mpr ⟨hG.closedComplemented_range, hG.finite_ker⟩))
    |>.add_hasFiniteRange ((hFG.comp_left T.toLinearMap).neg)

/-- Fredholm left composition stability for `IsLeftSemiFredholm`. -/
theorem IsLeftSemiFredholm.comp_isFredholm_left_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hF : F.IsFredholm) :
    IsLeftSemiFredholm (F.comp T) ↔ IsLeftSemiFredholm T :=
  ⟨IsLeftSemiFredholm.of_comp, fun hT ↦ IsLeftSemiFredholm.comp
    (isLeftSemiFredholm_iff.mpr ⟨hF.closedComplemented_range, hF.finite_ker⟩) hT⟩
/-- Combined Fredholm composition equivalences for `IsLeftSemiFredholm`. -/
theorem IsLeftSemiFredholm.comp_isFredholm_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Y} (hF : F.IsFredholm) (T₁ : Y →L[ℂ] Z) (T₂ : X →L[ℂ] Y) :
    (IsLeftSemiFredholm (T₁.comp F) ↔ IsLeftSemiFredholm T₁) ∧
      (IsLeftSemiFredholm (F.comp T₂) ↔ IsLeftSemiFredholm T₂) :=
  ⟨IsLeftSemiFredholm.comp_isFredholm_right_iff hF,
    IsLeftSemiFredholm.comp_isFredholm_left_iff hF⟩
/-- Fredholm right composition stability for `IsLowerSemiFredholm`. -/
theorem IsLowerSemiFredholm.comp_isFredholm_right_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {T : Y →L[ℂ] Z} {F : X →L[ℂ] Y} (hF : F.IsFredholm) :
    (T.comp F).IsLowerSemiFredholm ↔ T.IsLowerSemiFredholm :=
  ⟨IsLowerSemiFredholm.of_comp,
    fun hT ↦ IsLowerSemiFredholm.comp_banach hT hF.isLowerSemiFredholm⟩
/-- Fredholm left composition stability for `IsLowerSemiFredholm`. -/
theorem IsLowerSemiFredholm.comp_isFredholm_left_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hF : F.IsFredholm) :
    (F.comp T).IsLowerSemiFredholm ↔ T.IsLowerSemiFredholm := by
  refine ⟨fun hFT ↦ ?_, fun hT ↦ IsLowerSemiFredholm.comp_banach hF.isLowerSemiFredholm hT⟩
  obtain ⟨G, hGF⟩ := hF.exists_isQuasiInverse; have hG : G.IsFredholm := .of_isQuasiInverse hGF.symm
  have hGF' : LinearMap.HasFiniteRange (G.comp F - ContinuousLinearMap.id ℂ Y).toLinearMap :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hGF.1.equiv
  have heq : T = G.comp (F.comp T) + (-(G.comp F - ContinuousLinearMap.id ℂ Y).comp T) := by
    ext x; simp [sub_eq_add_neg]
  rw [heq]; exact isLowerSemiFredholm_add_hasFiniteRange
    (IsLowerSemiFredholm.comp_banach hG.isLowerSemiFredholm hFT)
    ((hGF'.comp_right T.toLinearMap).neg)
/-- Combined Fredholm composition equivalences for `IsLowerSemiFredholm`. -/
theorem IsLowerSemiFredholm.comp_isFredholm_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Y} (hF : F.IsFredholm) (T₁ : Y →L[ℂ] Z) (T₂ : X →L[ℂ] Y) :
    ((T₁.comp F).IsLowerSemiFredholm ↔ T₁.IsLowerSemiFredholm) ∧
      ((F.comp T₂).IsLowerSemiFredholm ↔ T₂.IsLowerSemiFredholm) :=
  ⟨IsLowerSemiFredholm.comp_isFredholm_right_iff hF,
    IsLowerSemiFredholm.comp_isFredholm_left_iff hF⟩
/-- Fredholm right composition stability for `IsUpperSemiFredholm`. -/
theorem IsUpperSemiFredholm.comp_isFredholm_right_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {T : Y →L[ℂ] Z} {F : X →L[ℂ] Y} (hF : F.IsFredholm) :
    (T.comp F).IsUpperSemiFredholm ↔ T.IsUpperSemiFredholm := by
  refine ⟨fun hTF ↦ ?_, fun hT ↦ hT.comp hF.isUpperSemiFredholm⟩
  obtain ⟨G, hGF⟩ := hF.exists_isQuasiInverse
  have hFG : LinearMap.HasFiniteRange (F.comp G - ContinuousLinearMap.id ℂ Y).toLinearMap :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hGF.2.equiv
  have heq : T = (T.comp F).comp G + (-T.comp (F.comp G - ContinuousLinearMap.id ℂ Y)) := by
    ext y; simp [sub_eq_add_neg]
  rw [heq]; exact (hTF.comp (IsFredholm.of_isQuasiInverse hGF.symm).isUpperSemiFredholm)
    |>.add_of_isCompactOperator ((hFG.comp_left T.toLinearMap).neg).isCompactOperator
/-- Fredholm left composition stability for `IsUpperSemiFredholm`. -/
theorem IsUpperSemiFredholm.comp_isFredholm_left_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hF : F.IsFredholm) :
    (F.comp T).IsUpperSemiFredholm ↔ T.IsUpperSemiFredholm :=
  ⟨IsUpperSemiFredholm.of_comp, fun hT ↦ hF.isUpperSemiFredholm.comp hT⟩
/-- Combined Fredholm composition equivalences for `IsUpperSemiFredholm`. -/
theorem IsUpperSemiFredholm.comp_isFredholm_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Y} (hF : F.IsFredholm) (T₁ : Y →L[ℂ] Z) (T₂ : X →L[ℂ] Y) :
    ((T₁.comp F).IsUpperSemiFredholm ↔ T₁.IsUpperSemiFredholm) ∧
      ((F.comp T₂).IsUpperSemiFredholm ↔ T₂.IsUpperSemiFredholm) :=
  ⟨IsUpperSemiFredholm.comp_isFredholm_right_iff hF,
    IsUpperSemiFredholm.comp_isFredholm_left_iff hF⟩
/-- Fredholm right composition stability for `HasClosedFiniteCoker`. -/
theorem HasClosedFiniteCoker.comp_isFredholm_right_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {T : Y →L[ℂ] Z} {F : X →L[ℂ] Y} (hF : F.IsFredholm) :
    (T.comp F).HasClosedFiniteCoker ↔ T.HasClosedFiniteCoker :=
  ⟨HasClosedFiniteCoker.of_comp, fun hT ↦ hT.comp hF.hasClosedFiniteCoker⟩
/-- Fredholm left composition stability for `HasClosedFiniteCoker`. -/
theorem HasClosedFiniteCoker.comp_isFredholm_left_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hF : F.IsFredholm) :
    (F.comp T).HasClosedFiniteCoker ↔ T.HasClosedFiniteCoker := by
  refine ⟨fun hFT ↦ ?_, fun hT ↦ hF.hasClosedFiniteCoker.comp hT⟩
  obtain ⟨G, hGF⟩ := hF.exists_isQuasiInverse
  have hGF' : LinearMap.HasFiniteRange (G.comp F - ContinuousLinearMap.id ℂ Y).toLinearMap :=
    LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.mp hGF.1.equiv
  have heq : T = G.comp (F.comp T) + (-(G.comp F - ContinuousLinearMap.id ℂ Y).comp T) := by
    ext x; simp [sub_eq_add_neg]
  rw [heq]; exact ((IsFredholm.of_isQuasiInverse hGF.symm).hasClosedFiniteCoker.comp hFT)
    |>.add_of_isCompactOperator ((hGF'.comp_right T.toLinearMap).neg).isCompactOperator
/-- Combined Fredholm composition equivalences for `HasClosedFiniteCoker`. -/
theorem HasClosedFiniteCoker.comp_isFredholm_iff [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Y} (hF : F.IsFredholm) (T₁ : Y →L[ℂ] Z) (T₂ : X →L[ℂ] Y) :
    ((T₁.comp F).HasClosedFiniteCoker ↔ T₁.HasClosedFiniteCoker) ∧
      ((F.comp T₂).HasClosedFiniteCoker ↔ T₂.HasClosedFiniteCoker) :=
  ⟨HasClosedFiniteCoker.comp_isFredholm_right_iff hF,
    HasClosedFiniteCoker.comp_isFredholm_left_iff hF⟩

private lemma extendedIndex_eq_bot_of [CompleteSpace X] [CompleteSpace Y] {T : X →L[ℂ] Y}
    (hu : T.IsUpperSemiFredholm) (hF : ¬ T.IsFredholm) : T.extendedIndex = ⊥ :=
  (extendedIndex_eq_bot_iff T).mpr ⟨hu.finite_ker, fun hc ↦
    hF ((isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker T).mpr
      ⟨hu, .of_cofg_range T hc⟩)⟩
private lemma extendedIndex_eq_top_of [CompleteSpace X] [CompleteSpace Y] {T : X →L[ℂ] Y}
    (hc : T.HasClosedFiniteCoker) (hF : ¬ T.IsFredholm) : T.extendedIndex = ⊤ :=
  (extendedIndex_eq_top_iff T).mpr ⟨fun hk ↦
    hF ((isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker T).mpr
      ⟨.of_isClosed_range_of_finite_ker T hc.isClosed_range hk, hc⟩), hc.finite_coker⟩

/-- Additivity of `extendedIndex` when precomposing a semi-Fredholm operator with a Fredholm
operator. -/
theorem extendedIndex_comp_of_isFredholm_right [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {T : Y →L[ℂ] Z} {F : X →L[ℂ] Y} (hF : F.IsFredholm)
    (hT : T.IsUpperSemiFredholm ∨ T.HasClosedFiniteCoker) :
    (T.comp F).extendedIndex = T.extendedIndex + F.extendedIndex := by
  by_cases hTF : T.IsFredholm
  · have hidx : (T.comp F).index = T.index + F.index := by
      simpa only [index_def, toLinearMap_comp] using hTF.index_comp hF
    rw [extendedIndex_of_isFredholm (hTF.comp hF), extendedIndex_of_isFredholm hTF,
      extendedIndex_of_isFredholm hF, hidx]; push_cast; rfl
  · have hnot : ¬ (T.comp F).IsFredholm := mt hF.comp_iff_left.mp hTF
    rw [extendedIndex_of_isFredholm hF]; rcases hT with hu | hc
    · rw [extendedIndex_eq_bot_of hu hTF,
        extendedIndex_eq_bot_of (hu.comp hF.isUpperSemiFredholm) hnot, EReal.bot_add]
    · rw [extendedIndex_eq_top_of hc hTF,
        extendedIndex_eq_top_of (hc.comp hF.hasClosedFiniteCoker) hnot, EReal.top_add_coe]
/-- Additivity of `extendedIndex` when postcomposing a semi-Fredholm operator with a Fredholm
operator. -/
theorem extendedIndex_comp_of_isFredholm_left [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace Z] {F : Y →L[ℂ] Z} {T : X →L[ℂ] Y} (hF : F.IsFredholm)
    (hT : T.IsUpperSemiFredholm ∨ T.HasClosedFiniteCoker) :
    (F.comp T).extendedIndex = F.extendedIndex + T.extendedIndex := by
  by_cases hTF : T.IsFredholm
  · have hidx : (F.comp T).index = F.index + T.index := by
      simpa only [index_def, toLinearMap_comp] using hF.index_comp hTF
    rw [extendedIndex_of_isFredholm (hF.comp hTF), extendedIndex_of_isFredholm hF,
      extendedIndex_of_isFredholm hTF, hidx]; push_cast; rfl
  · have hnot : ¬ (F.comp T).IsFredholm := mt hF.comp_iff_right.mp hTF
    rw [extendedIndex_of_isFredholm hF]; rcases hT with hu | hc
    · rw [extendedIndex_eq_bot_of hu hTF,
        extendedIndex_eq_bot_of (hF.isUpperSemiFredholm.comp hu) hnot, EReal.add_bot]
    · rw [extendedIndex_eq_top_of hc hTF,
        extendedIndex_eq_top_of (hF.hasClosedFiniteCoker.comp hc) hnot, EReal.coe_add_top]

end ParametrixAndComp

/-! ### 2. Direct-Sum (`prodMap`) Criteria, Corner Conditions, and Block Inclusions -/

section ProdMapAndFactorization

variable {X₁ X₂ Y₁ Y₂ X Y : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private lemma isClosed_range_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    IsClosed ((A.prodMap B).range : Set (X₂ × Y₂)) ↔
      IsClosed (A.range : Set X₂) ∧ IsClosed (B.range : Set Y₂) := by
  have hran : ((A.prodMap B).range : Set (X₂ × Y₂)) =
      (A.range : Set X₂) ×ˢ (B.range : Set Y₂) := by ext ⟨x, y⟩; simp [LinearMap.mem_range]
  rw [hran]; refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hB⟩ ↦ hA.prod hB⟩
  · convert h.preimage (Continuous.prodMk_left (0 : Y₂)) using 1
    ext x; simp [show (0 : Y₂) ∈ B.range from B.range.zero_mem]
  · convert h.preimage (Continuous.prodMk_right (0 : X₂)) using 1
    ext y; simp [show (0 : X₂) ∈ A.range from A.range.zero_mem]
private lemma finiteDimensional_ker_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    FiniteDimensional ℂ (A.prodMap B).ker ↔
      FiniteDimensional ℂ A.ker ∧ FiniteDimensional ℂ B.ker := by
  have hker : (A.prodMap B).ker = A.ker.prod B.ker := LinearMap.ker_prodMap _ _
  rw [hker]; let e := Submodule.prodEquiv A.ker B.ker
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ let _ := hA; let _ := hB; Module.Finite.equiv e.symm⟩
  have : FiniteDimensional ℂ (A.ker × B.ker) := Module.Finite.equiv e
  exact ⟨Module.Finite.of_surjective (LinearMap.fst ℂ A.ker B.ker) Prod.fst_surjective,
    Module.Finite.of_surjective (LinearMap.snd ℂ A.ker B.ker) Prod.snd_surjective⟩
private lemma cofg_range_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).range.CoFG ↔ A.range.CoFG ∧ B.range.CoFG := by
  have hran : (A.prodMap B).range = A.range.prod B.range := LinearMap.range_prodMap _ _
  rw [Submodule.CoFG, Submodule.CoFG, Submodule.CoFG, hran]
  let e := Submodule.quotientProdEquiv A.range B.range
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ let _ := hA; let _ := hB; Module.Finite.equiv e.symm⟩
  have : Module.Finite ℂ ((X₂ ⧸ A.range) × (Y₂ ⧸ B.range)) := Module.Finite.equiv e
  exact ⟨Module.Finite.of_surjective (LinearMap.fst ℂ (X₂ ⧸ A.range) (Y₂ ⧸ B.range))
    Prod.fst_surjective, Module.Finite.of_surjective
      (LinearMap.snd ℂ (X₂ ⧸ A.range) (Y₂ ⧸ B.range)) Prod.snd_surjective⟩

theorem isUpperSemiFredholm_prodMap_iff [CompleteSpace X₁] [CompleteSpace X₂]
    [CompleteSpace Y₁] [CompleteSpace Y₂] (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).IsUpperSemiFredholm ↔ A.IsUpperSemiFredholm ∧ B.IsUpperSemiFredholm := by
  rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isUpperSemiFredholm_iff_isClosed_range_and_finite_ker,
    isClosed_range_prodMap_iff, finiteDimensional_ker_prodMap_iff]; tauto
theorem hasClosedFiniteCoker_prodMap_iff [CompleteSpace X₁] [CompleteSpace X₂]
    [CompleteSpace Y₁] [CompleteSpace Y₂] (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).HasClosedFiniteCoker ↔ A.HasClosedFiniteCoker ∧ B.HasClosedFiniteCoker := by
  rw [hasClosedFiniteCoker_iff_cofg_range, hasClosedFiniteCoker_iff_cofg_range,
    hasClosedFiniteCoker_iff_cofg_range, cofg_range_prodMap_iff]
theorem isLeftSemiFredholm_prodMap_iff [CompleteSpace X₁] [CompleteSpace X₂]
    [CompleteSpace Y₁] [CompleteSpace Y₂] (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    IsLeftSemiFredholm (A.prodMap B) ↔ IsLeftSemiFredholm A ∧ IsLeftSemiFredholm B := by
  simp only [isLeftSemiFredholm_iff_exists_leftParametrix]; constructor
  · rintro ⟨S, hS⟩; refine ⟨⟨(fst ℂ X₁ Y₁).comp (S.comp (inl ℂ X₂ Y₂)), ?_⟩,
      ⟨(snd ℂ X₁ Y₁).comp (S.comp (inr ℂ X₂ Y₂)), ?_⟩⟩
    · have heq : (((fst ℂ X₁ Y₁).comp (S.comp (inl ℂ X₂ Y₂))).comp A -
          ContinuousLinearMap.id ℂ X₁).toLinearMap = (fst ℂ X₁ Y₁).toLinearMap.comp
          ((S.comp (A.prodMap B) - ContinuousLinearMap.id ℂ (X₁ × Y₁)).toLinearMap.comp
            (inl ℂ X₁ Y₁).toLinearMap) := by ext x; simp
      rw [heq]; exact (hS.comp_right _).comp_left _
    · have heq : (((snd ℂ X₁ Y₁).comp (S.comp (inr ℂ X₂ Y₂))).comp B -
          ContinuousLinearMap.id ℂ Y₁).toLinearMap = (snd ℂ X₁ Y₁).toLinearMap.comp
          ((S.comp (A.prodMap B) - ContinuousLinearMap.id ℂ (X₁ × Y₁)).toLinearMap.comp
            (inr ℂ X₁ Y₁).toLinearMap) := by ext y; simp
      rw [heq]; exact (hS.comp_right _).comp_left _
  · rintro ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩; refine ⟨S₁.prodMap S₂, ?_⟩
    have heq : ((S₁.prodMap S₂).comp (A.prodMap B) -
        ContinuousLinearMap.id ℂ (X₁ × Y₁)).toLinearMap =
        (inl ℂ X₁ Y₁).toLinearMap.comp ((S₁.comp A - ContinuousLinearMap.id ℂ X₁).toLinearMap.comp
          (fst ℂ X₁ Y₁).toLinearMap) +
        (inr ℂ X₁ Y₁).toLinearMap.comp ((S₂.comp B - ContinuousLinearMap.id ℂ Y₁).toLinearMap.comp
          (snd ℂ X₁ Y₁).toLinearMap) := by ext p <;> simp
    rw [heq]; exact ((hS₁.comp_right _).comp_left _).add ((hS₂.comp_right _).comp_left _)
theorem isLowerSemiFredholm_prodMap_iff [CompleteSpace X₁] [CompleteSpace X₂]
    [CompleteSpace Y₁] [CompleteSpace Y₂] (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).IsLowerSemiFredholm ↔ A.IsLowerSemiFredholm ∧ B.IsLowerSemiFredholm := by
  simp only [isLowerSemiFredholm_iff_exists_rightParametrix]; constructor
  · rintro ⟨S, hS⟩; refine ⟨⟨(fst ℂ X₁ Y₁).comp (S.comp (inl ℂ X₂ Y₂)), ?_⟩,
      ⟨(snd ℂ X₁ Y₁).comp (S.comp (inr ℂ X₂ Y₂)), ?_⟩⟩
    · have heq : (A.comp ((fst ℂ X₁ Y₁).comp (S.comp (inl ℂ X₂ Y₂))) -
          ContinuousLinearMap.id ℂ X₂).toLinearMap = (fst ℂ X₂ Y₂).toLinearMap.comp
          (((A.prodMap B).comp S - ContinuousLinearMap.id ℂ (X₂ × Y₂)).toLinearMap.comp
            (inl ℂ X₂ Y₂).toLinearMap) := by ext x; simp
      rw [heq]; exact (hS.comp_right _).comp_left _
    · have heq : (B.comp ((snd ℂ X₁ Y₁).comp (S.comp (inr ℂ X₂ Y₂))) -
          ContinuousLinearMap.id ℂ Y₂).toLinearMap = (snd ℂ X₂ Y₂).toLinearMap.comp
          (((A.prodMap B).comp S - ContinuousLinearMap.id ℂ (X₂ × Y₂)).toLinearMap.comp
            (inr ℂ X₂ Y₂).toLinearMap) := by ext y; simp
      rw [heq]; exact (hS.comp_right _).comp_left _
  · rintro ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩; refine ⟨S₁.prodMap S₂, ?_⟩
    have heq : ((A.prodMap B).comp (S₁.prodMap S₂) -
        ContinuousLinearMap.id ℂ (X₂ × Y₂)).toLinearMap =
        (inl ℂ X₂ Y₂).toLinearMap.comp ((A.comp S₁ - ContinuousLinearMap.id ℂ X₂).toLinearMap.comp
          (fst ℂ X₂ Y₂).toLinearMap) +
        (inr ℂ X₂ Y₂).toLinearMap.comp ((B.comp S₂ - ContinuousLinearMap.id ℂ Y₂).toLinearMap.comp
          (snd ℂ X₂ Y₂).toLinearMap) := by ext p <;> simp
    rw [heq]; exact ((hS₁.comp_right _).comp_left _).add ((hS₂.comp_right _).comp_left _)
theorem isFredholm_prodMap_iff' (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).IsFredholm ↔ A.IsFredholm ∧ B.IsFredholm :=
  ContinuousLinearMap.isFredholm_prodMap_iff
theorem hasLeftInverse_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).HasLeftInverse ↔ A.HasLeftInverse ∧ B.HasLeftInverse :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨⟨(fst ℂ X₁ Y₁).comp (S.comp (inl ℂ X₂ Y₂)),
    fun x ↦ by simpa using congrArg Prod.fst (hS (x, 0))⟩,
    ⟨(snd ℂ X₁ Y₁).comp (S.comp (inr ℂ X₂ Y₂)),
      fun y ↦ by simpa using congrArg Prod.snd (hS (0, y))⟩⟩, fun ⟨hA, hB⟩ ↦ hA.prodMap hB⟩
theorem hasRightInverse_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    (A.prodMap B).HasRightInverse ↔ A.HasRightInverse ∧ B.HasRightInverse :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨⟨(fst ℂ X₁ Y₁).comp (S.comp (inl ℂ X₂ Y₂)),
    fun x ↦ by simpa using congrArg Prod.fst (hS (x, 0))⟩,
    ⟨(snd ℂ X₁ Y₁).comp (S.comp (inr ℂ X₂ Y₂)),
      fun y ↦ by simpa using congrArg Prod.snd (hS (0, y))⟩⟩, fun ⟨hA, hB⟩ ↦ hA.prodMap hB⟩
private lemma injective_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    Function.Injective (A.prodMap B) ↔ Function.Injective A ∧ Function.Injective B :=
  ⟨fun h ↦ ⟨fun x₁ x₂ hx ↦ congrArg Prod.fst
      (h (show A.prodMap B (x₁, 0) = A.prodMap B (x₂, 0) from Prod.ext hx rfl)),
    fun y₁ y₂ hy ↦ congrArg Prod.snd
      (h (show A.prodMap B (0, y₁) = A.prodMap B (0, y₂) from Prod.ext rfl hy))⟩,
    fun ⟨hA, hB⟩ ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (hA (congrArg Prod.fst h)) (hB (congrArg Prod.snd h))⟩
theorem isBoundedBelowOp_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    IsBoundedBelowOp (A.prodMap B) ↔ IsBoundedBelowOp A ∧ IsBoundedBelowOp B := by
  rw [isBoundedBelowOp_iff, isBoundedBelowOp_iff, isBoundedBelowOp_iff,
    isClosed_range_prodMap_iff, injective_prodMap_iff]; tauto
theorem surjective_prodMap_iff (A : X₁ →L[ℂ] X₂) (B : Y₁ →L[ℂ] Y₂) :
    Function.Surjective (A.prodMap B) ↔ Function.Surjective A ∧ Function.Surjective B := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩,
    fun ⟨hA, hB⟩ ⟨x, y⟩ ↦ let ⟨x₀, hx⟩ := hA x; let ⟨y₀, hy⟩ := hB y; ⟨(x₀, y₀), Prod.ext hx hy⟩⟩
  · obtain ⟨p, hp⟩ := h (x, 0); exact ⟨p.1, congrArg Prod.fst hp⟩
  · obtain ⟨p, hp⟩ := h (0, y); exact ⟨p.2, congrArg Prod.snd hp⟩
theorem isUnit_prodMap_iff (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) :
    IsUnit (A.prodMap B) ↔ IsUnit A ∧ IsUnit B := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : (↑u⁻¹ : (X × Y) →L[ℂ] (X × Y)).comp (A.prodMap B) =
        ContinuousLinearMap.id ℂ (X × Y) := by
      rw [← hu, ← ContinuousLinearMap.mul_def, Units.inv_mul, ContinuousLinearMap.one_def]
    have h2 : (A.prodMap B).comp (↑u⁻¹ : (X × Y) →L[ℂ] (X × Y)) =
        ContinuousLinearMap.id ℂ (X × Y) := by
      rw [← hu, ← ContinuousLinearMap.mul_def, Units.mul_inv, ContinuousLinearMap.one_def]
    let IA : X →L[ℂ] X := (fst ℂ X Y).comp ((↑u⁻¹ : (X × Y) →L[ℂ] (X × Y)).comp (inl ℂ X Y))
    let IB : Y →L[ℂ] Y := (snd ℂ X Y).comp ((↑u⁻¹ : (X × Y) →L[ℂ] (X × Y)).comp (inr ℂ X Y))
    refine ⟨⟨⟨A, IA, ContinuousLinearMap.ext fun x ↦ ?_,
        ContinuousLinearMap.ext fun x ↦ ?_⟩, rfl⟩,
      ⟨⟨B, IB, ContinuousLinearMap.ext fun y ↦ ?_,
        ContinuousLinearMap.ext fun y ↦ ?_⟩, rfl⟩⟩
    · simpa [IA, ContinuousLinearMap.mul_def] using
        congrArg Prod.fst (DFunLike.congr_fun h2 (x, 0))
    · simpa [IA, ContinuousLinearMap.mul_def] using
        congrArg Prod.fst (DFunLike.congr_fun h1 (x, 0))
    · simpa [IB, ContinuousLinearMap.mul_def] using
        congrArg Prod.snd (DFunLike.congr_fun h2 (0, y))
    · simpa [IB, ContinuousLinearMap.mul_def] using
        congrArg Prod.snd (DFunLike.congr_fun h1 (0, y))
  · rintro ⟨⟨uA, rfl⟩, ⟨uB, rfl⟩⟩
    exact ⟨⟨(uA : X →L[ℂ] X).prodMap (uB : Y →L[ℂ] Y),
      (↑uA⁻¹ : X →L[ℂ] X).prodMap (↑uB⁻¹ : Y →L[ℂ] Y),
      ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (DFunLike.congr_fun (Units.mul_inv uA) x) (DFunLike.congr_fun (Units.mul_inv uB) y),
      ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
        (DFunLike.congr_fun (Units.inv_mul uA) x) (DFunLike.congr_fun (Units.inv_mul uB) y)⟩, rfl⟩

private lemma extendedIndex_eq_of_equiv {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (L : E₁ →L[ℂ] E₂) (B : F₁ →L[ℂ] F₂)
    (eKer : L.ker ≃ₗ[ℂ] B.ker) (eCoker : (E₂ ⧸ L.range) ≃ₗ[ℂ] (F₂ ⧸ B.range)) :
    L.extendedIndex = B.extendedIndex := by
  classical
  have hk_iff : FiniteDimensional ℂ L.ker ↔ FiniteDimensional ℂ B.ker :=
    ⟨fun _ ↦ .equiv eKer, fun _ ↦ .equiv eKer.symm⟩
  have hc_iff : L.range.CoFG ↔ B.range.CoFG :=
    ⟨fun _ ↦ .equiv eCoker, fun _ ↦ .equiv eCoker.symm⟩
  by_cases hk : FiniteDimensional ℂ B.ker <;> by_cases hc : B.range.CoFG
  · rw [extendedIndex_of_finite_ker_coker (hk_iff.mpr hk) (hc_iff.mpr hc),
      extendedIndex_of_finite_ker_coker hk hc]
    congr 2; rw [index_eq_finrank_sub, index_eq_finrank_sub, eKer.finrank_eq, eCoker.finrank_eq]
  · rw [(extendedIndex_eq_bot_iff _).mpr ⟨hk_iff.mpr hk, mt hc_iff.mp hc⟩,
      (extendedIndex_eq_bot_iff _).mpr ⟨hk, hc⟩]
  · rw [(extendedIndex_eq_top_iff _).mpr ⟨mt hk_iff.mp hk, hc_iff.mpr hc⟩,
      (extendedIndex_eq_top_iff _).mpr ⟨hk, hc⟩]
  · have hkL : ¬ FiniteDimensional ℂ L.ker := mt hk_iff.mp hk
    have hcL : ¬ L.range.CoFG := mt hc_iff.mp hc
    rw [extendedIndex_def, extendedIndex_def]; split_ifs <;> first | contradiction | rfl
theorem extendedIndex_id_prodMap (B : Y₁ →L[ℂ] Y₂) :
    ((ContinuousLinearMap.id ℂ X).prodMap B).extendedIndex = B.extendedIndex := by
  let L := (ContinuousLinearMap.id ℂ X).prodMap B
  let φ : (X × Y₂) →ₗ[ℂ] Y₂ ⧸ B.range := B.range.mkQ.comp (LinearMap.snd ℂ X Y₂)
  have hkerφ : LinearMap.ker φ = L.range := by
    ext ⟨x, y⟩; simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨fun ⟨y₀, hy₀⟩ ↦ ⟨(x, y₀), Prod.ext rfl hy₀⟩, fun ⟨p, hp⟩ ↦ ⟨p.2, congrArg Prod.snd hp⟩⟩
  have hsurjφ : Function.Surjective φ := fun q ↦
    let ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ q; ⟨(0, y), hy⟩
  exact extendedIndex_eq_of_equiv L B
    { toFun := fun p ↦ ⟨p.1.2, (congrArg Prod.snd p.2 : B p.1.2 = 0)⟩
      invFun := fun y ↦ ⟨(0, y.1), Prod.ext rfl y.2⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext (congrArg Prod.fst h).symm rfl)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((Submodule.quotEquivOfEq _ _ hkerφ.symm).trans (φ.quotKerEquivOfSurjective hsurjφ))
theorem extendedIndex_prodMap_id (A : X₁ →L[ℂ] X₂) :
    (A.prodMap (ContinuousLinearMap.id ℂ Y)).extendedIndex = A.extendedIndex := by
  let R := A.prodMap (ContinuousLinearMap.id ℂ Y)
  let φ : (X₂ × Y) →ₗ[ℂ] X₂ ⧸ A.range := A.range.mkQ.comp (LinearMap.fst ℂ X₂ Y)
  have hkerφ : LinearMap.ker φ = R.range := by
    ext ⟨x, y⟩; simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    exact ⟨fun ⟨x₀, hx₀⟩ ↦ ⟨(x₀, y), Prod.ext hx₀ rfl⟩, fun ⟨p, hp⟩ ↦ ⟨p.1, congrArg Prod.fst hp⟩⟩
  have hsurjφ : Function.Surjective φ := fun q ↦
    let ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q; ⟨(x, 0), hx⟩
  exact extendedIndex_eq_of_equiv R A
    { toFun := fun p ↦ ⟨p.1.1, (congrArg Prod.fst p.2 : A p.1.1 = 0)⟩
      invFun := fun x ↦ ⟨(x.1, 0), Prod.ext x.2 rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl (congrArg Prod.snd h).symm)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((Submodule.quotEquivOfEq _ _ hkerφ.symm).trans (φ.quotKerEquivOfSurjective hsurjφ))

/-! #### Necessary Corner Conditions from `upperTriangularBlock_factor` -/

theorem isUpperSemiFredholm_left_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : (upperTriangularBlock A B C).IsUpperSemiFredholm) : A.IsUpperSemiFredholm := by
  rw [upperTriangularBlock_factor, ← comp_assoc] at h
  exact ((isUpperSemiFredholm_prodMap_iff _ _).mp (IsUpperSemiFredholm.of_comp h)).1
theorem isLeftSemiFredholm_left_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : IsLeftSemiFredholm (upperTriangularBlock A B C)) : IsLeftSemiFredholm A := by
  rw [upperTriangularBlock_factor, ← comp_assoc] at h
  exact ((isLeftSemiFredholm_prodMap_iff _ _).mp (IsLeftSemiFredholm.of_comp h)).1
theorem isBoundedBelowOp_left_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : IsBoundedBelowOp (upperTriangularBlock A B C)) : IsBoundedBelowOp A := by
  obtain ⟨c, hc, hbound⟩ := isBoundedBelowOp_iff_exists_pos_norm_le.mp h
  exact isBoundedBelowOp_iff_exists_pos_norm_le.mpr ⟨c, hc,
    fun x ↦ by simpa [upperTriangularBlock_inl] using hbound (x, 0)⟩
theorem hasLeftInverse_left_of_upperTriangularBlock
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : (upperTriangularBlock A B C).HasLeftInverse) : A.HasLeftInverse := by
  rw [upperTriangularBlock_factor, ← comp_assoc] at h
  exact ((hasLeftInverse_prodMap_iff _ _).mp h.of_comp).1
theorem hasClosedFiniteCoker_right_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : (upperTriangularBlock A B C).HasClosedFiniteCoker) : B.HasClosedFiniteCoker := by
  rw [upperTriangularBlock_factor] at h
  exact ((hasClosedFiniteCoker_prodMap_iff _ _).mp (HasClosedFiniteCoker.of_comp h)).2
theorem isLowerSemiFredholm_right_of_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : (upperTriangularBlock A B C).IsLowerSemiFredholm) : B.IsLowerSemiFredholm := by
  rw [upperTriangularBlock_factor] at h
  exact ((isLowerSemiFredholm_prodMap_iff _ _).mp (IsLowerSemiFredholm.of_comp h)).2
theorem surjective_right_of_upperTriangularBlock
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : Function.Surjective (upperTriangularBlock A B C)) : Function.Surjective B :=
  fun y ↦ let ⟨p, hp⟩ := h (0, y)
    ⟨p.2, by simpa [upperTriangularBlock_snd] using congrArg Prod.snd hp⟩
theorem hasRightInverse_right_of_upperTriangularBlock
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : (upperTriangularBlock A B C).HasRightInverse) : B.HasRightInverse := by
  rw [upperTriangularBlock_factor] at h
  exact ((hasRightInverse_prodMap_iff _ _).mp h.of_comp).2

theorem hasLeftInverse_and_hasRightInverse_of_isUnit_upperTriangularBlock
    {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : IsUnit (upperTriangularBlock A B C)) : A.HasLeftInverse ∧ B.HasRightInverse := by
  obtain ⟨u, hu⟩ := h
  have h1 := Units.inv_mul u; rw [hu] at h1
  have h2 := Units.mul_inv u; rw [hu] at h2
  exact ⟨hasLeftInverse_left_of_upperTriangularBlock
      ⟨(↑u⁻¹ : (X × Y) →L[ℂ] (X × Y)), DFunLike.congr_fun h1⟩,
    hasRightInverse_right_of_upperTriangularBlock
      ⟨(↑u⁻¹ : (X × Y) →L[ℂ] (X × Y)), DFunLike.congr_fun h2⟩⟩

theorem isLeftSemiFredholm_and_isLowerSemiFredholm_of_isFredholm_upperTriangularBlock
    [CompleteSpace X] [CompleteSpace Y] {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} {C : Y →L[ℂ] X}
    (h : (upperTriangularBlock A B C).IsFredholm) :
    IsLeftSemiFredholm A ∧ B.IsLowerSemiFredholm :=
  ⟨isLeftSemiFredholm_left_of_upperTriangularBlock
    (isLeftSemiFredholm_iff.mpr ⟨h.closedComplemented_range, h.finite_ker⟩),
    isLowerSemiFredholm_right_of_upperTriangularBlock h.isLowerSemiFredholm⟩

/-! #### Sufficient Diagonal-to-Block Closure and Spectral Inclusions -/

private lemma isBoundedBelowOp_comp [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁]
    {S : X₂ →L[ℂ] Y₁} {T : X₁ →L[ℂ] X₂} (hS : IsBoundedBelowOp S) (hT : IsBoundedBelowOp T) :
    IsBoundedBelowOp (S.comp T) := by
  obtain ⟨cS, hcS, hbS⟩ := isBoundedBelowOp_iff_exists_pos_norm_le.mp hS
  obtain ⟨cT, hcT, hbT⟩ := isBoundedBelowOp_iff_exists_pos_norm_le.mp hT
  refine isBoundedBelowOp_iff_exists_pos_norm_le.mpr ⟨cS * cT, mul_pos hcS hcT, fun x ↦ ?_⟩
  calc (cS * cT) * ‖x‖ = cS * (cT * ‖x‖) := mul_assoc _ _ _
    _ ≤ cS * ‖T x‖ := mul_le_mul_of_nonneg_left (hbT x) hcS.le
    _ ≤ ‖S (T x)‖ := hbS (T x)

private lemma isUpperSemiWeyl_comp [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁]
    {S : X₂ →L[ℂ] Y₁} {T : X₁ →L[ℂ] X₂} (hS : IsUpperSemiWeyl S) (hT : IsUpperSemiWeyl T) :
    IsUpperSemiWeyl (S.comp T) := by
  rw [isUpperSemiWeyl_iff] at hS hT ⊢; refine ⟨hS.1.comp hT.1, ?_⟩
  by_cases hF : (S.comp T).IsFredholm
  · have hSF : S.IsFredholm := (isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker S).mpr
      ⟨hS.1, HasClosedFiniteCoker.of_comp hF.hasClosedFiniteCoker⟩
    rw [extendedIndex_comp_of_isFredholm_right (hSF.comp_iff_right.mp hF) (Or.inl hS.1)]
    exact add_nonpos hS.2 hT.2
  · rw [extendedIndex_eq_bot_of (hS.1.comp hT.1) hF]; exact bot_le

private lemma isLowerSemiWeyl_comp [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁]
    {S : X₂ →L[ℂ] Y₁} {T : X₁ →L[ℂ] X₂} (hS : IsLowerSemiWeyl S) (hT : IsLowerSemiWeyl T) :
    IsLowerSemiWeyl (S.comp T) := by
  rw [isLowerSemiWeyl_iff] at hS hT ⊢; refine ⟨hS.1.comp hT.1, ?_⟩
  by_cases hF : (S.comp T).IsFredholm
  · have hTF : T.IsFredholm := (isFredholm_iff_isUpperSemiFredholm_and_hasClosedFiniteCoker T).mpr
      ⟨IsUpperSemiFredholm.of_comp hF.isUpperSemiFredholm, hT.1⟩
    rw [extendedIndex_comp_of_isFredholm_right hTF (Or.inr hS.1)]; exact add_nonneg hS.2 hT.2
  · rw [extendedIndex_eq_top_of (hS.1.comp hT.1) hF]; exact le_top
private lemma isUnit_unipotentEquiv (C : Y →L[ℂ] X) :
    IsUnit (unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)) :=
  ⟨⟨(unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)), ((unipotentEquiv C).symm : (X × Y) →L[ℂ] (X × Y)),
    ContinuousLinearMap.ext (unipotentEquiv C).right_inv,
    ContinuousLinearMap.ext (unipotentEquiv C).left_inv⟩, rfl⟩
private lemma isBoundedBelowOp_equiv (e : X₁ ≃L[ℂ] X₂) : IsBoundedBelowOp (e : X₁ →L[ℂ] X₂) :=
  isBoundedBelowOp_iff.mpr ⟨e.injective, by
    rw [LinearMap.coe_range ((e : X₁ →L[ℂ] X₂) : X₁ →ₗ[ℂ] X₂)]
    exact e.surjective.range_eq ▸ isClosed_univ⟩

theorem spec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    spec (upperTriangularBlock A B C) ⊆ spec A ∪ spec B := by
  intro μ hμ; rw [mem_spec_iff] at hμ; rw [mem_union, mem_spec_iff, mem_spec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((isUnit_prodMap_iff _ _).mpr ⟨isUnit_one, h.2⟩).mul
    ((isUnit_unipotentEquiv C).mul ((isUnit_prodMap_iff _ _).mpr ⟨h.1, isUnit_one⟩))
theorem approxPointSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    approxPointSpec (upperTriangularBlock A B C) ⊆ approxPointSpec A ∪ approxPointSpec B := by
  intro μ hμ; rw [mem_approxPointSpec_iff] at hμ
  rw [mem_union, mem_approxPointSpec_iff, mem_approxPointSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact isBoundedBelowOp_comp
    ((isBoundedBelowOp_prodMap_iff _ _).mpr ⟨isBoundedBelowOp_equiv (.refl ℂ X), h.2⟩)
    (isBoundedBelowOp_comp (isBoundedBelowOp_equiv (unipotentEquiv C))
      ((isBoundedBelowOp_prodMap_iff _ _).mpr ⟨h.1, isBoundedBelowOp_equiv (.refl ℂ Y)⟩))
theorem defectSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    defectSpec (upperTriangularBlock A B C) ⊆ defectSpec A ∪ defectSpec B := by
  intro μ hμ; rw [mem_defectSpec_iff] at hμ; rw [mem_union, mem_defectSpec_iff, mem_defectSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((surjective_prodMap_iff _ _).mpr ⟨Function.surjective_id, h.2⟩).comp
    ((unipotentEquiv C).surjective.comp
      ((surjective_prodMap_iff _ _).mpr ⟨h.1, Function.surjective_id⟩))
theorem leftSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSpec (upperTriangularBlock A B C) ⊆ leftSpec A ∪ leftSpec B := by
  intro μ hμ; rw [mem_leftSpec_iff] at hμ; rw [mem_union, mem_leftSpec_iff, mem_leftSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((ContinuousLinearEquiv.refl ℂ X).hasLeftInverse.prodMap h.2).comp
    ((unipotentEquiv C).hasLeftInverse.comp
      (h.1.prodMap (ContinuousLinearEquiv.refl ℂ Y).hasLeftInverse))
theorem rightSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSpec (upperTriangularBlock A B C) ⊆ rightSpec A ∪ rightSpec B := by
  intro μ hμ; rw [mem_rightSpec_iff] at hμ; rw [mem_union, mem_rightSpec_iff, mem_rightSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((ContinuousLinearEquiv.refl ℂ X).hasRightInverse.prodMap h.2).comp
    ((unipotentEquiv C).hasRightInverse.comp
      (h.1.prodMap (ContinuousLinearEquiv.refl ℂ Y).hasRightInverse))
theorem essentialSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    essentialSpec (upperTriangularBlock A B C) ⊆ essentialSpec A ∪ essentialSpec B := by
  intro μ hμ; rw [mem_essentialSpec_iff] at hμ
  rw [mem_union, mem_essentialSpec_iff, mem_essentialSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact (IsFredholm.id.prodMap h.2).comp
    ((unipotentEquiv C).isFredholm.comp (h.1.prodMap IsFredholm.id))
theorem upperSemiFredholmSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperSemiFredholmSpec (upperTriangularBlock A B C) ⊆
      upperSemiFredholmSpec A ∪ upperSemiFredholmSpec B := by
  intro μ hμ; rw [mem_upperSemiFredholmSpec_iff] at hμ
  rw [mem_union, mem_upperSemiFredholmSpec_iff, mem_upperSemiFredholmSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((isUpperSemiFredholm_prodMap_iff _ _).mpr ⟨IsFredholm.id.isUpperSemiFredholm, h.2⟩).comp
    ((unipotentEquiv C).isFredholm.isUpperSemiFredholm.comp
      ((isUpperSemiFredholm_prodMap_iff _ _).mpr ⟨h.1, IsFredholm.id.isUpperSemiFredholm⟩))
theorem lowerSemiFredholmSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lowerSemiFredholmSpec (upperTriangularBlock A B C) ⊆
      lowerSemiFredholmSpec A ∪ lowerSemiFredholmSpec B := by
  intro μ hμ; rw [mem_lowerSemiFredholmSpec_iff] at hμ
  rw [mem_union, mem_lowerSemiFredholmSpec_iff, mem_lowerSemiFredholmSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((hasClosedFiniteCoker_prodMap_iff _ _).mpr
      ⟨IsFredholm.id.hasClosedFiniteCoker, h.2⟩).comp
    ((unipotentEquiv C).isFredholm.hasClosedFiniteCoker.comp
      ((hasClosedFiniteCoker_prodMap_iff _ _).mpr ⟨h.1, IsFredholm.id.hasClosedFiniteCoker⟩))
theorem leftSemiFredholmSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSemiFredholmSpec (upperTriangularBlock A B C) ⊆
      leftSemiFredholmSpec A ∪ leftSemiFredholmSpec B := by
  intro μ hμ; rw [mem_leftSemiFredholmSpec_iff] at hμ
  rw [mem_union, mem_leftSemiFredholmSpec_iff, mem_leftSemiFredholmSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact ((isLeftSemiFredholm_prodMap_iff _ _).mpr
      ⟨isLeftSemiFredholm_iff.mpr ⟨IsFredholm.id.closedComplemented_range,
        IsFredholm.id.finite_ker⟩, h.2⟩).comp
    ((isLeftSemiFredholm_iff.mpr ⟨(unipotentEquiv C).isFredholm.closedComplemented_range,
        (unipotentEquiv C).isFredholm.finite_ker⟩).comp
      ((isLeftSemiFredholm_prodMap_iff _ _).mpr ⟨h.1, isLeftSemiFredholm_iff.mpr
        ⟨IsFredholm.id.closedComplemented_range, IsFredholm.id.finite_ker⟩⟩))
theorem rightSemiFredholmSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSemiFredholmSpec (upperTriangularBlock A B C) ⊆
      rightSemiFredholmSpec A ∪ rightSemiFredholmSpec B := by
  intro μ hμ; rw [mem_rightSemiFredholmSpec_iff] at hμ
  rw [mem_union, mem_rightSemiFredholmSpec_iff, mem_rightSemiFredholmSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact IsLowerSemiFredholm.comp_banach
    ((isLowerSemiFredholm_prodMap_iff _ _).mpr ⟨IsFredholm.id.isLowerSemiFredholm, h.2⟩)
    (IsLowerSemiFredholm.comp_banach (unipotentEquiv C).isFredholm.isLowerSemiFredholm
      ((isLowerSemiFredholm_prodMap_iff _ _).mpr ⟨h.1, IsFredholm.id.isLowerSemiFredholm⟩))
theorem weylSpec_upperTriangularBlock_subset (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    weylSpec (upperTriangularBlock A B C) ⊆ weylSpec A ∪ weylSpec B := by
  intro μ hμ; rw [mem_weylSpec_iff] at hμ; rw [mem_union, mem_weylSpec_iff, mem_weylSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  exact (IsWeyl.id.prodMap h.2).comp ((unipotentEquiv C).isWeyl.comp (h.1.prodMap IsWeyl.id))
theorem upperSemiWeylSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperSemiWeylSpec (upperTriangularBlock A B C) ⊆
      upperSemiWeylSpec A ∪ upperSemiWeylSpec B := by
  intro μ hμ; rw [mem_upperSemiWeylSpec_iff] at hμ
  rw [mem_union, mem_upperSemiWeylSpec_iff, mem_upperSemiWeylSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  refine isUpperSemiWeyl_comp
    (isUpperSemiWeyl_iff.mpr ⟨(isUpperSemiFredholm_prodMap_iff _ _).mpr
      ⟨IsFredholm.id.isUpperSemiFredholm, (isUpperSemiWeyl_iff.mp h.2).1⟩,
      (extendedIndex_id_prodMap _).trans_le (isUpperSemiWeyl_iff.mp h.2).2⟩)
    (isUpperSemiWeyl_comp (isUpperSemiWeyl_iff.mpr
      ⟨(unipotentEquiv C).isFredholm.isUpperSemiFredholm,
      by rw [extendedIndex_of_isFredholm (unipotentEquiv C).isFredholm,
        (unipotentEquiv C).index_eq_zero]; simp⟩)
      (isUpperSemiWeyl_iff.mpr ⟨(isUpperSemiFredholm_prodMap_iff _ _).mpr
        ⟨(isUpperSemiWeyl_iff.mp h.1).1, IsFredholm.id.isUpperSemiFredholm⟩,
        (extendedIndex_prodMap_id _).trans_le (isUpperSemiWeyl_iff.mp h.1).2⟩))
theorem lowerSemiWeylSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lowerSemiWeylSpec (upperTriangularBlock A B C) ⊆
      lowerSemiWeylSpec A ∪ lowerSemiWeylSpec B := by
  intro μ hμ; rw [mem_lowerSemiWeylSpec_iff] at hμ
  rw [mem_union, mem_lowerSemiWeylSpec_iff, mem_lowerSemiWeylSpec_iff]
  by_contra! h; refine hμ ?_; rw [upperTriangularBlock_sub_smul_id, upperTriangularBlock_factor]
  refine isLowerSemiWeyl_comp
    (isLowerSemiWeyl_iff.mpr ⟨(hasClosedFiniteCoker_prodMap_iff _ _).mpr
      ⟨IsFredholm.id.hasClosedFiniteCoker, (isLowerSemiWeyl_iff.mp h.2).1⟩,
      (isLowerSemiWeyl_iff.mp h.2).2.trans_eq (extendedIndex_id_prodMap _).symm⟩)
    (isLowerSemiWeyl_comp (isLowerSemiWeyl_iff.mpr
      ⟨(unipotentEquiv C).isFredholm.hasClosedFiniteCoker,
      by rw [extendedIndex_of_isFredholm (unipotentEquiv C).isFredholm,
        (unipotentEquiv C).index_eq_zero]; simp⟩)
      (isLowerSemiWeyl_iff.mpr ⟨(hasClosedFiniteCoker_prodMap_iff _ _).mpr
        ⟨(isLowerSemiWeyl_iff.mp h.1).1, IsFredholm.id.hasClosedFiniteCoker⟩,
        (isLowerSemiWeyl_iff.mp h.1).2.trans_eq (extendedIndex_prodMap_id _).symm⟩))
theorem leftSemiWeylSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSemiWeylSpec (upperTriangularBlock A B C) ⊆
      leftSemiWeylSpec A ∪ leftSemiWeylSpec B := by
  intro μ hμ; rw [mem_leftSemiWeylSpec_iff] at hμ
  rw [mem_union, mem_leftSemiWeylSpec_iff, mem_leftSemiWeylSpec_iff]; by_contra! h
  have h1 : μ ∉ leftSemiFredholmSpec (upperTriangularBlock A B C) := fun hm ↦
    (leftSemiFredholmSpec_upperTriangularBlock_subset A B C hm).elim
      (fun hA ↦ mem_leftSemiFredholmSpec_iff.mp hA (isLeftSemiWeyl_iff.mp h.1).1)
      (fun hB ↦ mem_leftSemiFredholmSpec_iff.mp hB (isLeftSemiWeyl_iff.mp h.2).1)
  have h2 : μ ∉ upperSemiWeylSpec (upperTriangularBlock A B C) := fun hm ↦
    (upperSemiWeylSpec_upperTriangularBlock_subset A B C hm).elim
      (fun hA ↦ mem_upperSemiWeylSpec_iff.mp hA (isUpperSemiWeyl_iff.mpr
        ⟨(isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp
          (isLeftSemiWeyl_iff.mp h.1).1).1, (isLeftSemiWeyl_iff.mp h.1).2⟩))
      (fun hB ↦ mem_upperSemiWeylSpec_iff.mp hB (isUpperSemiWeyl_iff.mpr
        ⟨(isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp
          (isLeftSemiWeyl_iff.mp h.2).1).1, (isLeftSemiWeyl_iff.mp h.2).2⟩))
  rw [mem_leftSemiFredholmSpec_iff, not_not] at h1
  rw [mem_upperSemiWeylSpec_iff, not_not, isUpperSemiWeyl_iff] at h2
  exact hμ (isLeftSemiWeyl_iff.mpr ⟨h1, h2.2⟩)
theorem rightSemiWeylSpec_upperTriangularBlock_subset [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSemiWeylSpec (upperTriangularBlock A B C) ⊆
      rightSemiWeylSpec A ∪ rightSemiWeylSpec B := by
  intro μ hμ; rw [mem_rightSemiWeylSpec_iff] at hμ
  rw [mem_union, mem_rightSemiWeylSpec_iff, mem_rightSemiWeylSpec_iff]; by_contra! h
  have h1 : μ ∉ rightSemiFredholmSpec (upperTriangularBlock A B C) := fun hm ↦
    (rightSemiFredholmSpec_upperTriangularBlock_subset A B C hm).elim
      (fun hA ↦ mem_rightSemiFredholmSpec_iff.mp hA (isRightSemiWeyl_iff.mp h.1).1)
      (fun hB ↦ mem_rightSemiFredholmSpec_iff.mp hB (isRightSemiWeyl_iff.mp h.2).1)
  have h2 : μ ∉ lowerSemiWeylSpec (upperTriangularBlock A B C) := fun hm ↦
    (lowerSemiWeylSpec_upperTriangularBlock_subset A B C hm).elim
      (fun hA ↦ mem_lowerSemiWeylSpec_iff.mp hA (isLowerSemiWeyl_iff.mpr
        ⟨(isRightSemiWeyl_iff.mp h.1).1.hasClosedFiniteCoker, (isRightSemiWeyl_iff.mp h.1).2⟩))
      (fun hB ↦ mem_lowerSemiWeylSpec_iff.mp hB (isLowerSemiWeyl_iff.mpr
        ⟨(isRightSemiWeyl_iff.mp h.2).1.hasClosedFiniteCoker, (isRightSemiWeyl_iff.mp h.2).2⟩))
  rw [mem_rightSemiFredholmSpec_iff, not_not] at h1
  rw [mem_lowerSemiWeylSpec_iff, not_not, isLowerSemiWeyl_iff] at h2
  exact hμ (isRightSemiWeyl_iff.mpr ⟨h1, h2.2⟩)

/-! #### Corner-to-Block Spectral Inclusions -/

theorem defectSpec_right_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) : defectSpec B ⊆ defectSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_defectSpec_iff.mpr fun hm ↦ mem_defectSpec_iff.mp hμ
    (surjective_right_of_upperTriangularBlock (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem rightSpec_right_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) : rightSpec B ⊆ rightSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_rightSpec_iff.mpr fun hm ↦ mem_rightSpec_iff.mp hμ
    (hasRightInverse_right_of_upperTriangularBlock (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem lowerSemiFredholmSpec_right_subset_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    lowerSemiFredholmSpec B ⊆ lowerSemiFredholmSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_lowerSemiFredholmSpec_iff.mpr fun hm ↦ mem_lowerSemiFredholmSpec_iff.mp hμ
    (hasClosedFiniteCoker_right_of_upperTriangularBlock
      (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem rightSemiFredholmSpec_right_subset_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    rightSemiFredholmSpec B ⊆ rightSemiFredholmSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_rightSemiFredholmSpec_iff.mpr fun hm ↦ mem_rightSemiFredholmSpec_iff.mp hμ
    (isLowerSemiFredholm_right_of_upperTriangularBlock
      (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem approxPointSpec_left_subset_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    approxPointSpec A ⊆ approxPointSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_approxPointSpec_iff.mpr fun hm ↦ mem_approxPointSpec_iff.mp hμ
    (isBoundedBelowOp_left_of_upperTriangularBlock
      (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem leftSpec_left_subset_upperTriangularBlock (A : X →L[ℂ] X) (B : Y →L[ℂ] Y)
    (C : Y →L[ℂ] X) : leftSpec A ⊆ leftSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_leftSpec_iff.mpr fun hm ↦ mem_leftSpec_iff.mp hμ
    (hasLeftInverse_left_of_upperTriangularBlock (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem upperSemiFredholmSpec_left_subset_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperSemiFredholmSpec A ⊆ upperSemiFredholmSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_upperSemiFredholmSpec_iff.mpr fun hm ↦ mem_upperSemiFredholmSpec_iff.mp hμ
    (isUpperSemiFredholm_left_of_upperTriangularBlock
      (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
theorem leftSemiFredholmSpec_left_subset_upperTriangularBlock [CompleteSpace X] [CompleteSpace Y]
    (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    leftSemiFredholmSpec A ⊆ leftSemiFredholmSpec (upperTriangularBlock A B C) := fun μ hμ ↦
  mem_leftSemiFredholmSpec_iff.mpr fun hm ↦ mem_leftSemiFredholmSpec_iff.mp hμ
    (isLeftSemiFredholm_left_of_upperTriangularBlock
      (upperTriangularBlock_sub_smul_id A B C μ ▸ hm))
end ProdMapAndFactorization

/-! ### 3. Lemmas 2.4(i)–(iii) and 2.7(v)–(xii) (`main.tex:432-437, 592-600`) -/

section Lemma2_4And2_7
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private def equivOfIsUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E →L[ℂ] E} (hU : IsUnit U) : E ≃L[ℂ] E :=
  ContinuousLinearEquiv.equivOfInverse U (↑hU.unit⁻¹ : E →L[ℂ] E)
    (fun x ↦ by have h := DFunLike.congr_fun (Units.inv_mul hU.unit) x; rwa [hU.unit_spec] at h)
    (fun x ↦ by have h := DFunLike.congr_fun (Units.mul_inv hU.unit) x; rwa [hU.unit_spec] at h)
private lemma coe_equivOfIsUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E →L[ℂ] E} (hU : IsUnit U) : (equivOfIsUnit hU : E →L[ℂ] E) = U := by ext x; rfl
private lemma isUnit_id (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsUnit (ContinuousLinearMap.id ℂ E) := by
  rw [← ContinuousLinearMap.one_def]; exact isUnit_one

/-- Two-out-of-three invertibility for $A$, $B$, and $M_C$. -/
theorem lemma2_4_i (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (IsUnit A → IsUnit B → IsUnit (upperTriangularBlock A B C)) ∧
      (IsUnit A → IsUnit (upperTriangularBlock A B C) → IsUnit B) ∧
      (IsUnit B → IsUnit (upperTriangularBlock A B C) → IsUnit A) := by
  have hU : IsUnit (unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)) := isUnit_unipotentEquiv C
  refine ⟨fun hA hB ↦ ?_, fun hA hM ↦ ?_, fun hB hM ↦ ?_⟩
  · rw [upperTriangularBlock_factor]
    exact ((isUnit_prodMap_iff _ _).mpr ⟨isUnit_id X, hB⟩).mul
      (hU.mul ((isUnit_prodMap_iff _ _).mpr ⟨hA, isUnit_id Y⟩))
  · rw [upperTriangularBlock_factor, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def] at hM
    obtain ⟨u, hu⟩ := hU.mul ((isUnit_prodMap_iff _ _).mpr ⟨hA, isUnit_id Y⟩)
    have hm := hM.mul u⁻¹.isUnit; rw [← hu, mul_assoc, Units.mul_inv, mul_one] at hm
    exact ((isUnit_prodMap_iff _ _).mp hm).2
  · rw [upperTriangularBlock_factor, ← ContinuousLinearMap.mul_def,
      ← ContinuousLinearMap.mul_def, ← mul_assoc] at hM
    obtain ⟨u, hu⟩ := ((isUnit_prodMap_iff _ _).mpr ⟨isUnit_id X, hB⟩).mul hU
    have hm := u⁻¹.isUnit.mul hM; rw [← hu, ← mul_assoc, Units.inv_mul, one_mul] at hm
    exact ((isUnit_prodMap_iff _ _).mp hm).1
/-- Two-out-of-three Fredholmness for $A$, $B$, and $M_C$. -/
theorem lemma2_4_ii (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (A.IsFredholm → B.IsFredholm → (upperTriangularBlock A B C).IsFredholm) ∧
      (A.IsFredholm → (upperTriangularBlock A B C).IsFredholm → B.IsFredholm) ∧
      (B.IsFredholm → (upperTriangularBlock A B C).IsFredholm → A.IsFredholm) := by
  refine ⟨fun hA hB ↦ ?_, fun hA hM ↦ ?_, fun hB hM ↦ ?_⟩
  · rw [upperTriangularBlock_factor]
    exact (IsFredholm.id.prodMap hB).comp
      ((unipotentEquiv C).isFredholm.comp (hA.prodMap IsFredholm.id))
  · rw [upperTriangularBlock_factor] at hM
    exact (ContinuousLinearMap.isFredholm_prodMap_iff.mp
      (((unipotentEquiv C).isFredholm.comp (hA.prodMap IsFredholm.id)).comp_iff_left.mp hM)).2
  · rw [upperTriangularBlock_factor, ← comp_assoc] at hM
    exact (ContinuousLinearMap.isFredholm_prodMap_iff.mp
      (((IsFredholm.id.prodMap hB).comp (unipotentEquiv C).isFredholm).comp_iff_right.mp hM)).1
/-- Fredholm index additivity $\mathrm{ind}(M_C) = \mathrm{ind}(A) + \mathrm{ind}(B)$ when $A$ and
$B$ are Fredholm. -/
theorem index_upperTriangularBlock {A : X →L[ℂ] X} {B : Y →L[ℂ] Y} (hA : A.IsFredholm)
    (hB : B.IsFredholm) (C : Y →L[ℂ] X) :
    (upperTriangularBlock A B C).index = A.index + B.index := by
  have := hA.finite_ker; have := hA.finite_coker; have := hB.finite_ker; have := hB.finite_coker
  have hX : (ContinuousLinearMap.id ℂ X).IsFredholm := IsFredholm.id
  have hY : (ContinuousLinearMap.id ℂ Y).IsFredholm := IsFredholm.id
  have := hX.finite_ker; have := hX.finite_coker; have := hY.finite_ker; have := hY.finite_coker
  have h1 : (upperTriangularBlock A B C).index =
      ((ContinuousLinearMap.id ℂ X).prodMap B).index +
        ((unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)).comp
          (A.prodMap (ContinuousLinearMap.id ℂ Y))).index := by
    rw [upperTriangularBlock_factor]
    simpa only [index_def, toLinearMap_comp] using
      (hX.prodMap hB).index_comp ((unipotentEquiv C).isFredholm.comp (hA.prodMap hY))
  rw [h1, index_equiv_comp, index_prodMap, index_id, zero_add, index_prodMap, index_id,
    add_zero, add_comm]
/-- Two-out-of-three Weyl property for $A$, $B$, and $M_C$. -/
theorem lemma2_4_iii (A : X →L[ℂ] X) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (A.IsWeyl → B.IsWeyl → (upperTriangularBlock A B C).IsWeyl) ∧
      (A.IsWeyl → (upperTriangularBlock A B C).IsWeyl → B.IsWeyl) ∧
      (B.IsWeyl → (upperTriangularBlock A B C).IsWeyl → A.IsWeyl) := by
  obtain ⟨hF1, hF2, hF3⟩ := lemma2_4_ii A B C
  refine ⟨fun hA hB ↦ isWeyl_iff.mpr ⟨hF1 hA.isFredholm hB.isFredholm, ?_⟩,
    fun hA hM ↦ ?_, fun hB hM ↦ ?_⟩
  · rw [index_upperTriangularBlock hA.isFredholm hB.isFredholm C,
      hA.index_eq_zero, hB.index_eq_zero, add_zero]
  · have hBF := hF2 hA.isFredholm hM.isFredholm
    have hidx := index_upperTriangularBlock hA.isFredholm hBF C
    have hA0 := hA.index_eq_zero; have hM0 := hM.index_eq_zero; exact isWeyl_iff.mpr ⟨hBF, by omega⟩
  · have hAF := hF3 hB.isFredholm hM.isFredholm
    have hidx := index_upperTriangularBlock hAF hB.isFredholm C
    have hB0 := hB.index_eq_zero; have hM0 := hM.index_eq_zero; exact isWeyl_iff.mpr ⟨hAF, by omega⟩
/-- Semi-Fredholm equivalences and extended index additivity between $M_C$ and $B$ when $A$ is
Fredholm. -/
theorem lemma2_7_v [CompleteSpace X] [CompleteSpace Y] {A : X →L[ℂ] X} (hA : A.IsFredholm)
    (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (IsLeftSemiFredholm (upperTriangularBlock A B C) ↔ IsLeftSemiFredholm B) ∧
      ((upperTriangularBlock A B C).IsLowerSemiFredholm ↔ B.IsLowerSemiFredholm) ∧
      ((upperTriangularBlock A B C).IsUpperSemiFredholm ↔ B.IsUpperSemiFredholm) ∧
      ((upperTriangularBlock A B C).HasClosedFiniteCoker ↔ B.HasClosedFiniteCoker) ∧
      ((B.IsUpperSemiFredholm ∨ B.HasClosedFiniteCoker) →
        (upperTriangularBlock A B C).extendedIndex =
          ((A.index : ℝ) : EReal) + B.extendedIndex) := by
  let UR := (unipotentEquiv C : (X × Y) →L[ℂ] (X × Y)).comp
    (A.prodMap (ContinuousLinearMap.id ℂ Y))
  have hUR : UR.IsFredholm := (unipotentEquiv C).isFredholm.comp (hA.prodMap IsFredholm.id)
  have hidX : IsLeftSemiFredholm (ContinuousLinearMap.id ℂ X) :=
    isLeftSemiFredholm_iff.mpr ⟨IsFredholm.id.closedComplemented_range, IsFredholm.id.finite_ker⟩
  have hfac : upperTriangularBlock A B C = ((ContinuousLinearMap.id ℂ X).prodMap B).comp UR :=
    upperTriangularBlock_factor A B C
  refine ⟨?_, ?_, ?_, ?_, fun hB ↦ ?_⟩
  · rw [hfac, IsLeftSemiFredholm.comp_isFredholm_right_iff hUR, isLeftSemiFredholm_prodMap_iff,
      and_iff_right hidX]
  · rw [hfac, IsLowerSemiFredholm.comp_isFredholm_right_iff hUR, isLowerSemiFredholm_prodMap_iff,
      and_iff_right IsFredholm.id.isLowerSemiFredholm]
  · rw [hfac, IsUpperSemiFredholm.comp_isFredholm_right_iff hUR, isUpperSemiFredholm_prodMap_iff,
      and_iff_right IsFredholm.id.isUpperSemiFredholm]
  · rw [hfac, HasClosedFiniteCoker.comp_isFredholm_right_iff hUR,
      hasClosedFiniteCoker_prodMap_iff, and_iff_right IsFredholm.id.hasClosedFiniteCoker]
  · have := hA.finite_ker; have := hA.finite_coker
    have := (IsFredholm.id (𝕜 := ℂ) (E := Y)).finite_ker
    have := (IsFredholm.id (𝕜 := ℂ) (E := Y)).finite_coker
    have hL : ((ContinuousLinearMap.id ℂ X).prodMap B).IsUpperSemiFredholm ∨
        ((ContinuousLinearMap.id ℂ X).prodMap B).HasClosedFiniteCoker :=
      hB.imp (fun h ↦ (isUpperSemiFredholm_prodMap_iff _ _).mpr
        ⟨IsFredholm.id.isUpperSemiFredholm, h⟩)
        (fun h ↦ (hasClosedFiniteCoker_prodMap_iff _ _).mpr
          ⟨IsFredholm.id.hasClosedFiniteCoker, h⟩)
    have hUR_idx : UR.index = A.index := by
      dsimp [UR]; rw [index_equiv_comp, index_prodMap, index_id, add_zero]
    rw [hfac, extendedIndex_comp_of_isFredholm_right hUR hL, extendedIndex_id_prodMap,
      extendedIndex_of_isFredholm hUR, hUR_idx, add_comm]
/-- Semi-Fredholm equivalences and extended index additivity between $M_C$ and $A$ when $B$ is
Fredholm. -/
theorem lemma2_7_vi [CompleteSpace X] [CompleteSpace Y] {B : Y →L[ℂ] Y} (A : X →L[ℂ] X)
    (hB : B.IsFredholm) (C : Y →L[ℂ] X) :
    (IsLeftSemiFredholm (upperTriangularBlock A B C) ↔ IsLeftSemiFredholm A) ∧
      ((upperTriangularBlock A B C).IsLowerSemiFredholm ↔ A.IsLowerSemiFredholm) ∧
      ((upperTriangularBlock A B C).IsUpperSemiFredholm ↔ A.IsUpperSemiFredholm) ∧
      ((upperTriangularBlock A B C).HasClosedFiniteCoker ↔ A.HasClosedFiniteCoker) ∧
      ((A.IsUpperSemiFredholm ∨ A.HasClosedFiniteCoker) →
        (upperTriangularBlock A B C).extendedIndex =
          A.extendedIndex + ((B.index : ℝ) : EReal)) := by
  let LU := ((ContinuousLinearMap.id ℂ X).prodMap B).comp
    (unipotentEquiv C : (X × Y) →L[ℂ] (X × Y))
  have hLU : LU.IsFredholm := (IsFredholm.id.prodMap hB).comp (unipotentEquiv C).isFredholm
  have hidY : IsLeftSemiFredholm (ContinuousLinearMap.id ℂ Y) :=
    isLeftSemiFredholm_iff.mpr ⟨IsFredholm.id.closedComplemented_range, IsFredholm.id.finite_ker⟩
  have hfac : upperTriangularBlock A B C = LU.comp (A.prodMap (ContinuousLinearMap.id ℂ Y)) := by
    rw [upperTriangularBlock_factor, ← comp_assoc]
  refine ⟨?_, ?_, ?_, ?_, fun hA ↦ ?_⟩
  · rw [hfac, IsLeftSemiFredholm.comp_isFredholm_left_iff hLU, isLeftSemiFredholm_prodMap_iff,
      and_iff_left hidY]
  · rw [hfac, IsLowerSemiFredholm.comp_isFredholm_left_iff hLU, isLowerSemiFredholm_prodMap_iff,
      and_iff_left IsFredholm.id.isLowerSemiFredholm]
  · rw [hfac, IsUpperSemiFredholm.comp_isFredholm_left_iff hLU, isUpperSemiFredholm_prodMap_iff,
      and_iff_left IsFredholm.id.isUpperSemiFredholm]
  · rw [hfac, HasClosedFiniteCoker.comp_isFredholm_left_iff hLU, hasClosedFiniteCoker_prodMap_iff,
      and_iff_left IsFredholm.id.hasClosedFiniteCoker]
  · have := hB.finite_ker; have := hB.finite_coker
    have := (IsFredholm.id (𝕜 := ℂ) (E := X)).finite_ker
    have := (IsFredholm.id (𝕜 := ℂ) (E := X)).finite_coker
    have hR : (A.prodMap (ContinuousLinearMap.id ℂ Y)).IsUpperSemiFredholm ∨
        (A.prodMap (ContinuousLinearMap.id ℂ Y)).HasClosedFiniteCoker :=
      hA.imp (fun h ↦ (isUpperSemiFredholm_prodMap_iff _ _).mpr
        ⟨h, IsFredholm.id.isUpperSemiFredholm⟩)
        (fun h ↦ (hasClosedFiniteCoker_prodMap_iff _ _).mpr
          ⟨h, IsFredholm.id.hasClosedFiniteCoker⟩)
    have hLU_idx : LU.index = B.index := by
      dsimp [LU]; rw [index_comp_equiv, index_prodMap, index_id, zero_add]
    rw [hfac, extendedIndex_comp_of_isFredholm_left hLU hR, extendedIndex_prodMap_id,
      extendedIndex_of_isFredholm hLU, hLU_idx, add_comm]
/-- Semi-Weyl equivalences between $M_C$ and $B$ when $A$ is Weyl. -/
theorem lemma2_7_vii [CompleteSpace X] [CompleteSpace Y] {A : X →L[ℂ] X} (hA : A.IsWeyl)
    (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (IsLeftSemiWeyl (upperTriangularBlock A B C) ↔ IsLeftSemiWeyl B) ∧
      (IsRightSemiWeyl (upperTriangularBlock A B C) ↔ IsRightSemiWeyl B) ∧
      (IsUpperSemiWeyl (upperTriangularBlock A B C) ↔ IsUpperSemiWeyl B) ∧
      (IsLowerSemiWeyl (upperTriangularBlock A B C) ↔ IsLowerSemiWeyl B) := by
  obtain ⟨hl, hr, hu, hc, hidx⟩ := lemma2_7_v hA.isFredholm B C
  have hidx0 (h : B.IsUpperSemiFredholm ∨ B.HasClosedFiniteCoker) :
      (upperTriangularBlock A B C).extendedIndex = B.extendedIndex := by
    rw [hidx h, hA.index_eq_zero]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLeftSemiWeyl_iff, isLeftSemiWeyl_iff, hl]; exact and_congr_right fun h ↦ by
      rw [hidx0 (Or.inl
        (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp h).1)]
  · rw [isRightSemiWeyl_iff, isRightSemiWeyl_iff, hr]
    exact and_congr_right fun h ↦ by rw [hidx0 (Or.inr h.hasClosedFiniteCoker)]
  · rw [isUpperSemiWeyl_iff, isUpperSemiWeyl_iff, hu]
    exact and_congr_right fun h ↦ by rw [hidx0 (Or.inl h)]
  · rw [isLowerSemiWeyl_iff, isLowerSemiWeyl_iff, hc]
    exact and_congr_right fun h ↦ by rw [hidx0 (Or.inr h)]
/-- Semi-Weyl equivalences between $M_C$ and $A$ when $B$ is Weyl. -/
theorem lemma2_7_viii [CompleteSpace X] [CompleteSpace Y] {B : Y →L[ℂ] Y} (A : X →L[ℂ] X)
    (hB : B.IsWeyl) (C : Y →L[ℂ] X) :
    (IsLeftSemiWeyl (upperTriangularBlock A B C) ↔ IsLeftSemiWeyl A) ∧
      (IsRightSemiWeyl (upperTriangularBlock A B C) ↔ IsRightSemiWeyl A) ∧
      (IsUpperSemiWeyl (upperTriangularBlock A B C) ↔ IsUpperSemiWeyl A) ∧
      (IsLowerSemiWeyl (upperTriangularBlock A B C) ↔ IsLowerSemiWeyl A) := by
  obtain ⟨hl, hr, hu, hc, hidx⟩ := lemma2_7_vi A hB.isFredholm C
  have hidx0 (h : A.IsUpperSemiFredholm ∨ A.HasClosedFiniteCoker) :
      (upperTriangularBlock A B C).extendedIndex = A.extendedIndex := by
    rw [hidx h, hB.index_eq_zero]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLeftSemiWeyl_iff, isLeftSemiWeyl_iff, hl]; exact and_congr_right fun h ↦ by
      rw [hidx0 (Or.inl
        (isLeftSemiFredholm_iff_isUpperSemiFredholm_and_closedComplemented_range.mp h).1)]
  · rw [isRightSemiWeyl_iff, isRightSemiWeyl_iff, hr]
    exact and_congr_right fun h ↦ by rw [hidx0 (Or.inr h.hasClosedFiniteCoker)]
  · rw [isUpperSemiWeyl_iff, isUpperSemiWeyl_iff, hu]
    exact and_congr_right fun h ↦ by rw [hidx0 (Or.inl h)]
  · rw [isLowerSemiWeyl_iff, isLowerSemiWeyl_iff, hc]
    exact and_congr_right fun h ↦ by rw [hidx0 (Or.inr h)]

private lemma injective_comp_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (e : E ≃L[ℂ] E) :
    Function.Injective (T.comp (e : E →L[ℂ] E)) ↔ Function.Injective T :=
  ⟨fun h p q hpq ↦ e.symm.injective (h (by
    change T (e (e.symm p)) = T (e (e.symm q))
    rw [e.apply_symm_apply, e.apply_symm_apply, hpq])), fun h ↦ h.comp e.injective⟩
private lemma injective_equiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃L[ℂ] E) (T : E →L[ℂ] E) :
    Function.Injective ((e : E →L[ℂ] E).comp T) ↔ Function.Injective T :=
  ⟨fun h _ _ hpq ↦ h (congrArg e hpq), fun h ↦ e.injective.comp h⟩
private lemma surjective_comp_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (e : E ≃L[ℂ] E) :
    Function.Surjective (T.comp (e : E →L[ℂ] E)) ↔ Function.Surjective T :=
  ⟨fun h z ↦ let ⟨p, hp⟩ := h z; ⟨e p, hp⟩, fun h z ↦ let ⟨q, hq⟩ := h z
    ⟨e.symm q, by change T (e (e.symm q)) = z; rwa [e.apply_symm_apply]⟩⟩
private lemma surjective_equiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃L[ℂ] E) (T : E →L[ℂ] E) :
    Function.Surjective ((e : E →L[ℂ] E).comp T) ↔ Function.Surjective T :=
  ⟨fun h z ↦ let ⟨p, hp⟩ := h (e z); ⟨p, e.injective hp⟩, fun h ↦ e.surjective.comp h⟩
private lemma isBoundedBelowOp_comp_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (e : E ≃L[ℂ] E) :
    IsBoundedBelowOp (T.comp (e : E →L[ℂ] E)) ↔ IsBoundedBelowOp T := by
  rw [isBoundedBelowOp_iff, isBoundedBelowOp_iff, injective_comp_equiv]
  refine and_congr_right fun _ ↦ ?_
  have hran : ((T.comp (e : E →L[ℂ] E)).range : Set E) = (T.range : Set E) := by
    ext z; refine ⟨fun ⟨p, hp⟩ ↦ ⟨e p, hp⟩, fun ⟨q, hq⟩ ↦ ⟨e.symm q, ?_⟩⟩
    change T (e (e.symm q)) = z; rwa [e.apply_symm_apply]
  rw [hran]
private lemma isBoundedBelowOp_equiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃L[ℂ] E) (T : E →L[ℂ] E) :
    IsBoundedBelowOp ((e : E →L[ℂ] E).comp T) ↔ IsBoundedBelowOp T := by
  rw [isBoundedBelowOp_iff, isBoundedBelowOp_iff, injective_equiv_comp]
  refine and_congr_right fun _ ↦ ?_
  have hran : (((e : E →L[ℂ] E).comp T).range : Set E) = e.toHomeomorph '' (T.range : Set E) := by
    ext z; exact ⟨fun ⟨p, hp⟩ ↦ ⟨T p, ⟨p, rfl⟩, hp⟩, fun ⟨_, ⟨p, rfl⟩, hp⟩ ↦ ⟨p, hp⟩⟩
  rw [hran, e.toHomeomorph.isClosed_image]
private lemma hasLeftInverse_comp_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (e : E ≃L[ℂ] E) :
    (T.comp (e : E →L[ℂ] E)).HasLeftInverse ↔ T.HasLeftInverse :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨(e : E →L[ℂ] E).comp S, fun q ↦ by
    have h := congrArg e (hS (e.symm q))
    change e (S (T (e (e.symm q)))) = e (e.symm q) at h; rw [e.apply_symm_apply] at h; exact h⟩,
   fun ⟨S, hS⟩ ↦ ⟨(e.symm : E →L[ℂ] E).comp S, fun p ↦ by
    change e.symm (S (T (e p))) = p; rw [hS (e p), e.symm_apply_apply]⟩⟩
private lemma hasRightInverse_comp_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (e : E ≃L[ℂ] E) :
    (T.comp (e : E →L[ℂ] E)).HasRightInverse ↔ T.HasRightInverse :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨(e : E →L[ℂ] E).comp S, fun q ↦ hS q⟩,
   fun ⟨S, hS⟩ ↦ ⟨(e.symm : E →L[ℂ] E).comp S, fun q ↦ by
    change T (e (e.symm (S q))) = q; rw [e.apply_symm_apply]; exact hS q⟩⟩
private lemma hasLeftInverse_equiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃L[ℂ] E) (T : E →L[ℂ] E) :
    ((e : E →L[ℂ] E).comp T).HasLeftInverse ↔ T.HasLeftInverse :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S.comp (e : E →L[ℂ] E), fun p ↦ hS p⟩,
   fun ⟨S, hS⟩ ↦ ⟨S.comp (e.symm : E →L[ℂ] E), fun p ↦ by
    change S (e.symm (e (T p))) = p; rw [e.symm_apply_apply]; exact hS p⟩⟩
private lemma hasRightInverse_equiv_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (e : E ≃L[ℂ] E) (T : E →L[ℂ] E) :
    ((e : E →L[ℂ] E).comp T).HasRightInverse ↔ T.HasRightInverse :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S.comp (e : E →L[ℂ] E), fun p ↦ e.injective (hS (e p))⟩,
   fun ⟨S, hS⟩ ↦ ⟨S.comp (e.symm : E →L[ℂ] E), fun q ↦ by
    change e (T (S (e.symm q))) = q; rw [hS (e.symm q), e.apply_symm_apply]⟩⟩
private def rightFactorEquiv {A : X →L[ℂ] X} (hA : IsUnit A) (C : Y →L[ℂ] X) :
    (X × Y) ≃L[ℂ] (X × Y) :=
  equivOfIsUnit ((isUnit_unipotentEquiv C).mul
    ((isUnit_prodMap_iff _ _).mpr ⟨hA, isUnit_id Y⟩))
private lemma upperTriangularBlock_eq_comp_rightFactorEquiv {A : X →L[ℂ] X} (hA : IsUnit A)
    (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    upperTriangularBlock A B C = ((ContinuousLinearMap.id ℂ X).prodMap B).comp
      (rightFactorEquiv hA C : (X × Y) →L[ℂ] (X × Y)) := by
  rw [rightFactorEquiv, coe_equivOfIsUnit, upperTriangularBlock_factor,
    ContinuousLinearMap.mul_def]
private def leftFactorEquiv {B : Y →L[ℂ] Y} (hB : IsUnit B) (C : Y →L[ℂ] X) :
    (X × Y) ≃L[ℂ] (X × Y) :=
  equivOfIsUnit (((isUnit_prodMap_iff _ _).mpr ⟨isUnit_id X, hB⟩).mul (isUnit_unipotentEquiv C))
private lemma upperTriangularBlock_eq_leftFactorEquiv_comp {B : Y →L[ℂ] Y} (A : X →L[ℂ] X)
    (hB : IsUnit B) (C : Y →L[ℂ] X) :
    upperTriangularBlock A B C = (leftFactorEquiv hB C : (X × Y) →L[ℂ] (X × Y)).comp
      (A.prodMap (ContinuousLinearMap.id ℂ Y)) := by
  rw [leftFactorEquiv, coe_equivOfIsUnit, upperTriangularBlock_factor,
    ContinuousLinearMap.mul_def, ← comp_assoc]

/-- Bounded-below and surjectivity equivalences between $M_C$ and $B$ when $A$ is invertible. -/
theorem lemma2_7_xi {A : X →L[ℂ] X} (hA : IsUnit A) (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    (IsBoundedBelowOp (upperTriangularBlock A B C) ↔ IsBoundedBelowOp B) ∧
      (Function.Surjective (upperTriangularBlock A B C) ↔ Function.Surjective B) := by
  rw [upperTriangularBlock_eq_comp_rightFactorEquiv hA B C]
  have hidX : IsBoundedBelowOp (ContinuousLinearMap.id ℂ X) := isBoundedBelowOp_equiv (.refl ℂ X)
  exact ⟨(isBoundedBelowOp_comp_equiv _ _).trans
      ((isBoundedBelowOp_prodMap_iff _ _).trans (and_iff_right hidX)),
    (surjective_comp_equiv _ _).trans
      ((surjective_prodMap_iff _ _).trans (and_iff_right Function.surjective_id))⟩
/-- Surjectivity and bounded-below equivalences between $M_C$ and $A$ when $B$ is invertible. -/
theorem lemma2_7_xii {B : Y →L[ℂ] Y} (A : X →L[ℂ] X) (hB : IsUnit B) (C : Y →L[ℂ] X) :
    (Function.Surjective (upperTriangularBlock A B C) ↔ Function.Surjective A) ∧
      (IsBoundedBelowOp (upperTriangularBlock A B C) ↔ IsBoundedBelowOp A) := by
  rw [upperTriangularBlock_eq_leftFactorEquiv_comp A hB C]
  have hidY : IsBoundedBelowOp (ContinuousLinearMap.id ℂ Y) := isBoundedBelowOp_equiv (.refl ℂ Y)
  exact ⟨(surjective_equiv_comp _ _).trans
      ((surjective_prodMap_iff _ _).trans (and_iff_left Function.surjective_id)),
    (isBoundedBelowOp_equiv_comp _ _).trans
      ((isBoundedBelowOp_prodMap_iff _ _).trans (and_iff_left hidY))⟩
/-- One-sided invertibility and $SF_0$ equivalences between $M_C$ and $B$ when $A$ is
invertible. -/
theorem lemma2_7_ix [CompleteSpace X] [CompleteSpace Y] {A : X →L[ℂ] X} (hA : IsUnit A)
    (B : Y →L[ℂ] Y) (C : Y →L[ℂ] X) :
    ((upperTriangularBlock A B C).HasLeftInverse ↔ B.HasLeftInverse) ∧
      ((upperTriangularBlock A B C).HasRightInverse ↔ B.HasRightInverse) ∧
      (IsSF0 (upperTriangularBlock A B C) ↔ IsSF0 B) ∧
      (IsOneSidedInvertible (upperTriangularBlock A B C) ↔ IsOneSidedInvertible B) := by
  have hfac := upperTriangularBlock_eq_comp_rightFactorEquiv hA B C
  have hl : (upperTriangularBlock A B C).HasLeftInverse ↔ B.HasLeftInverse := by
    rw [hfac, hasLeftInverse_comp_equiv, hasLeftInverse_prodMap_iff]
    exact and_iff_right ⟨ContinuousLinearMap.id ℂ X, fun _ ↦ rfl⟩
  have hr : (upperTriangularBlock A B C).HasRightInverse ↔ B.HasRightInverse := by
    rw [hfac, hasRightInverse_comp_equiv, hasRightInverse_prodMap_iff]
    exact and_iff_right ⟨ContinuousLinearMap.id ℂ X, fun _ ↦ rfl⟩
  have hinj : Function.Injective (upperTriangularBlock A B C) ↔ Function.Injective B := by
    rw [hfac, injective_comp_equiv, injective_prodMap_iff]; exact and_iff_right fun _ _ h ↦ h
  obtain ⟨_, _, hu, hc, _⟩ :=
    lemma2_7_v (coe_equivOfIsUnit hA ▸ (equivOfIsUnit hA).isFredholm) B C
  refine ⟨hl, hr, ?_, by rw [isOneSidedInvertible_iff, isOneSidedInvertible_iff, hl, hr]⟩
  rw [isSF0_iff, isSF0_iff, hu, hc, LinearMap.ker_eq_bot, LinearMap.ker_eq_bot,
    LinearMap.range_eq_top, LinearMap.range_eq_top]
  change _ ∧ (Function.Injective (upperTriangularBlock A B C) ∨
    Function.Surjective (upperTriangularBlock A B C)) ↔
    _ ∧ (Function.Injective B ∨ Function.Surjective B)
  rw [hinj, (lemma2_7_xi hA B C).2]
/-- One-sided invertibility and $SF_0$ equivalences between $M_C$ and $A$ when $B$ is
invertible. -/
theorem lemma2_7_x [CompleteSpace X] [CompleteSpace Y] {B : Y →L[ℂ] Y} (A : X →L[ℂ] X)
    (hB : IsUnit B) (C : Y →L[ℂ] X) :
    ((upperTriangularBlock A B C).HasLeftInverse ↔ A.HasLeftInverse) ∧
      ((upperTriangularBlock A B C).HasRightInverse ↔ A.HasRightInverse) ∧
      (IsSF0 (upperTriangularBlock A B C) ↔ IsSF0 A) ∧
      (IsOneSidedInvertible (upperTriangularBlock A B C) ↔ IsOneSidedInvertible A) := by
  have hfac := upperTriangularBlock_eq_leftFactorEquiv_comp A hB C
  have hl : (upperTriangularBlock A B C).HasLeftInverse ↔ A.HasLeftInverse := by
    rw [hfac, hasLeftInverse_equiv_comp, hasLeftInverse_prodMap_iff]
    exact and_iff_left ⟨ContinuousLinearMap.id ℂ Y, fun _ ↦ rfl⟩
  have hr : (upperTriangularBlock A B C).HasRightInverse ↔ A.HasRightInverse := by
    rw [hfac, hasRightInverse_equiv_comp, hasRightInverse_prodMap_iff]
    exact and_iff_left ⟨ContinuousLinearMap.id ℂ Y, fun _ ↦ rfl⟩
  have hinj : Function.Injective (upperTriangularBlock A B C) ↔ Function.Injective A := by
    rw [hfac, injective_equiv_comp, injective_prodMap_iff]; exact and_iff_left fun _ _ h ↦ h
  obtain ⟨_, _, hu, hc, _⟩ :=
    lemma2_7_vi A (coe_equivOfIsUnit hB ▸ (equivOfIsUnit hB).isFredholm) C
  refine ⟨hl, hr, ?_, by rw [isOneSidedInvertible_iff, isOneSidedInvertible_iff, hl, hr]⟩
  rw [isSF0_iff, isSF0_iff, hu, hc, LinearMap.ker_eq_bot, LinearMap.ker_eq_bot,
    LinearMap.range_eq_top, LinearMap.range_eq_top]
  change _ ∧ (Function.Injective (upperTriangularBlock A B C) ∨
    Function.Surjective (upperTriangularBlock A B C)) ↔
    _ ∧ (Function.Injective A ∨ Function.Surjective A)
  rw [hinj, (lemma2_7_xii A hB C).1]

end Lemma2_4And2_7

/-! ### 4. Ascent, Descent, Nullity, and Deficiency (`main.tex:625-630`) -/

section Lemma2_8

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Finite ascent implies $\alpha(T) \le \beta(T)$. -/
theorem lemma2_8_i {T : X →L[ℂ] X} (h : HasFiniteAscent T.toLinearMap) :
    T.nullity ≤ T.deficiency := by
  rw [nullity_def, deficiency_def]; exact LinearMap.nullity_le_deficiency_of_hasFiniteAscent h
/-- Finite descent implies $\beta(T) \le \alpha(T)$. -/
theorem lemma2_8_ii {T : X →L[ℂ] X} (h : HasFiniteDescent T.toLinearMap) :
    T.deficiency ≤ T.nullity := by
  rw [deficiency_def, nullity_def]; exact LinearMap.deficiency_le_nullity_of_hasFiniteDescent h
/-- Equal finite ascent and descent imply $\beta(T) = \alpha(T)$. -/
theorem lemma2_8_iii {T : X →L[ℂ] X}
    (heq : ascent T.toLinearMap = descent T.toLinearMap) (hfin : descent T.toLinearMap < ⊤) :
    T.deficiency = T.nullity :=
  le_antisymm (lemma2_8_ii ((descent_lt_top_iff _).mp hfin))
    (lemma2_8_i ((ascent_lt_top_iff _).mp (heq.trans_lt hfin)))
/-- Finite equal deficiency and nullity together with finite ascent or descent imply
$\mathrm{asc}(T) = \mathrm{des}(T)$. -/
theorem lemma2_8_iv {T : X →L[ℂ] X} (heq : T.deficiency = T.nullity) (hfin : T.nullity < ⊤)
    (h : HasFiniteAscent T.toLinearMap ∨ HasFiniteDescent T.toLinearMap) :
    ascent T.toLinearMap = descent T.toLinearMap := by
  have hk : T.toLinearMap.HasFiniteKernel :=
    (LinearMap.nullity_lt_top_iff _).mp (nullity_def T ▸ hfin)
  have hc : T.toLinearMap.HasFiniteCokernel :=
    (LinearMap.deficiency_lt_top_iff _).mp (deficiency_def T ▸ heq.trans_lt hfin)
  have hW : T.toLinearMap.IsWeylLinearMap :=
    (LinearMap.isWeylLinearMap_iff_nullity_eq_deficiency _).mpr
      ⟨(LinearMap.isFredholmLinearMap_iff _).mpr ⟨hk, hc⟩,
        (nullity_def T).symm.trans (heq.symm.trans (deficiency_def T))⟩
  rcases h with ha | hd
  · exact ascent_eq_descent ha ((descent_lt_top_iff _).mp
      ((hW.isFredholmLinearMap.descent_le_ascent_of_index_nonneg hW.2.ge).trans_lt
        ((ascent_lt_top_iff _).mpr ha)))
  · exact ascent_eq_descent ((ascent_lt_top_iff _).mp
      ((hW.isFredholmLinearMap.ascent_le_descent_of_index_nonpos hW.2.le).trans_lt
        ((descent_lt_top_iff _).mpr hd))) hd

end Lemma2_8

end

end Papers.arxiv_0906_5055
