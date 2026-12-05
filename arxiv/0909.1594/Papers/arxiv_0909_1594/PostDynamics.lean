module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kisil, "Computation and
   Dynamics: Classical and Quantum", arXiv:0909.1594, https://arxiv.org/abs/0909.1594, DOI:
   https://doi.org/10.1063/1.3431506. Original paper copyright (c) 2009 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_0909_1594.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 2: Phase Space Computations and Hamiltonian Dynamics

Formalization of Section 2 of Vladimir V. Kisil's *"Computation and Dynamics: Classical and
Quantum"* (`arXiv:0909.1594`, `comput-dynamics.tex:262-387`):

- Table 1 (`tab:head`) head-action correspondence with `Δ_p H(q₀, p₀)`.
- Table 2 (`tab:instruction`) instruction-pointer correspondence with `Δ_q H(q₀, p₀)`.
- **Theorem 2.2** (`comput-dynamics.tex:354-359`): every single-step and multi-step execution of a
  classical Post machine is described by the discrete Hamiltonian difference equations (1)
  (`eq:hamilton-calc`) in the phase space `𝔻 × ℤ_n`, with faithful state decoding.
- **Formalization Note (Table 2, Row 3, `comput-dynamics.tex:339-344`)**: compiling counterexample
  (`table2_row3_literal_counterexample`) showing that the literal `+1` in the `[q₀] ≠ 1 mod 2`
  branch of Table 2 yields `p_{t+1} = p_0 - 1` (stepping backward instead of advancing to the next
  instruction), together with the repaired `-1` value matching Row 1.
- Concrete non-degenerate multi-step Post machine execution witness (`post_machine_nonvacuity`).
-/

public section

namespace Papers.arxiv_0909_1594

open PaperLib.Computability
open Turing

/-! ### Phase-space encoding bijectivity -/

/-- Decoding is a left inverse to `encodeState`. -/
theorem decodePhasePoint_encodeState (s : PostState) :
    decodePhasePoint (encodeState s)
      (by rw [encodeState_q]; exact tapeToDyadic_nonneg s.tape) = s := by
  ext
  · simp only [decodePhasePoint_tape]
    have hsub : (⟨(encodeState s).q, by rw [encodeState_q]; exact tapeToDyadic_nonneg s.tape⟩ :
        { q : Dyadic // 0 ≤ q }) = tapeToDyadicEquiv s.tape := by
      apply Subtype.ext
      simp only [encodeState_q, tapeToDyadicEquiv_apply]
    rw [hsub, tapeToDyadicEquiv.symm_apply_apply]
  · simp

/-- Encoding is a right inverse to `decodePhasePoint` on nonnegative dyadic coordinates. -/
theorem encodeState_decodePhasePoint (x : PhasePoint) (hq : 0 ≤ x.q) :
    encodeState (decodePhasePoint x hq) = x := by
  ext
  · simp only [encodeState_q, decodePhasePoint_tape]
    exact tapeToDyadic_tapeToDyadicEquiv_symm ⟨x.q, hq⟩
  · simp

/-- `encodeState` is injective on Post machine states. -/
theorem encodeState_injective : Function.Injective encodeState := by
  intro s₁ s₂ h
  have h1 : s₁.tape = s₂.tape :=
    tapeToDyadic_injective (by simpa only [encodeState_q] using congrArg PhasePoint.q h)
  have h2 : s₁.pc = s₂.pc := by
    simpa only [encodeState_p] using congrArg PhasePoint.p h
  exact PostState.ext h1 h2

/-! ### Table 1 and Table 2 step correspondences -/

/-- Table 1 (`tab:head`, `comput-dynamics.tex:274-299`): every valid head action `a` on tape `T`
satisfies `q(a(T)) = q(T) + Δ_p H(q(T), p)`. -/
theorem tapeToDyadic_headAction_apply (a : HeadAction) (T : Tape Bool) (hv : a.validOn T) :
    tapeToDyadic (a.apply T) = tapeToDyadic T + headActionDeltaP a (tapeToDyadic T) := by
  cases a with
  | noop =>
    simp
  | moveLeft =>
    simpa [neg_mul] using tapeToDyadic_move_left_sub T
  | moveRight =>
    simpa using tapeToDyadic_move_right_add T
  | writeOne =>
    simpa using tapeToDyadic_write_true T ((HeadAction.validOn_writeOne T).mp hv)
  | writeZero =>
    simpa [sub_eq_add_neg] using
      tapeToDyadic_write_false T ((HeadAction.validOn_writeZero T).mp hv)

/-- Table 2 (`tab:instruction`, `comput-dynamics.tex:329-352`, repaired Row 3): every flow action
`f` on `(T, p₀)` satisfies `f(T, p₀) = p₀ - Δ_q H(q(T), p₀)`. -/
theorem flowAction_apply_eq_sub_deltaQ (f : FlowAction) (T : Tape Bool) (p₀ : ℤ) :
    f.apply T p₀ = p₀ - flowActionDeltaQ f (tapeToDyadic T) p₀ := by
  cases f with
  | next =>
    simp
  | goto p₁ =>
    simp
  | branchIfOne p₁ =>
    simp only [FlowAction.apply_branchIfOne, flowActionDeltaQ_branchIfOne]
    by_cases h : T.head = true
    · have hmod : ⌊(tapeToDyadic T).toRat⌋ % 2 = 1 :=
        (head_eq_true_iff_floor_mod_two T).mp h
      simp [h, hmod]
    · have hmod : ⌊(tapeToDyadic T).toRat⌋ % 2 ≠ 1 := by
        intro hm
        exact h ((head_eq_true_iff_floor_mod_two T).mpr hm)
      simp [h, hmod]

/-! ### Theorem 2.2: Discrete Hamiltonian dynamics of a Post machine -/

/-- **Theorem 2.2 (single-step form, `comput-dynamics.tex:354-359`)**:
A valid calculation step of a Post machine on programme `prog` is described in phase space
`𝔻 × ℤ_n` by the discrete Hamiltonian difference equations (1) (`eq:hamilton-calc`):
`Δ_t q = Δ_p H(q_t, p_t)` and `Δ_t p = -Δ_q H(q_t, p_t)`. -/
theorem theorem_2_2_step {n : ℕ} (prog : PostProgram n) (s : PostState)
    (hvalid : s.stepValid prog) :
    encodeState (s.step prog) = hamiltonStep (programHamiltonian prog) (encodeState s) := by
  rcases (PostState.stepValid_iff prog s).mp hvalid with ⟨instr, hat, hv⟩
  ext
  · simp only [encodeState_q, encodeState_p, PostState.step_of_some prog s hat, hamiltonStep_q,
      programHamiltonian_deltaP_of_some prog _ _ hat]
    exact tapeToDyadic_headAction_apply instr.headAction s.tape hv
  · simp only [encodeState_q, encodeState_p, PostState.step_of_some prog s hat, hamiltonStep_p,
      programHamiltonian_deltaQ_of_some prog _ _ hat]
    exact flowAction_apply_eq_sub_deltaQ instr.flowAction s.tape s.pc

/-- Finite-difference form of Theorem 2.2 (`eq:hamilton-calc`, `comput-dynamics.tex:308-311`):
`q_{t+1} - q_t = Δ_p H(q_t, p_t)` and `p_{t+1} - p_t = -Δ_q H(q_t, p_t)`. -/
theorem theorem_2_2_finite_differences {n : ℕ} (prog : PostProgram n) (s : PostState)
    (hvalid : s.stepValid prog) :
    (encodeState (s.step prog)).q - (encodeState s).q =
      (programHamiltonian prog).deltaP (encodeState s).q (encodeState s).p ∧
    (encodeState (s.step prog)).p - (encodeState s).p =
      -(programHamiltonian prog).deltaQ (encodeState s).q (encodeState s).p := by
  rw [theorem_2_2_step prog s hvalid]
  simp only [hamiltonStep_q, hamiltonStep_p]
  constructor <;> ring

/-- **Theorem 2.2 (multi-step trajectory form, `comput-dynamics.tex:354-359`)**:
For any `t : ℕ`, if the first `t` steps of a Post machine on programme `prog` from `s₀` are valid,
the `t`-step Post machine state encodes to the `t`-th iterate of the discrete Hamiltonian
dynamics (1) in `𝔻 × ℤ_n`. -/
theorem theorem_2_2_iterate {n : ℕ} (prog : PostProgram n) (s₀ : PostState) :
    ∀ t : ℕ, (∀ k < t, ((PostState.step prog)^[k] s₀).stepValid prog) →
      encodeState ((PostState.step prog)^[t] s₀) =
        (hamiltonStep (programHamiltonian prog))^[t] (encodeState s₀) := by
  intro t
  induction t with
  | zero =>
    intro _
    rfl
  | succ t ih =>
    intro hvalid
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [theorem_2_2_step prog _ (hvalid t (Nat.lt_succ_self t))]
    rw [ih (fun k hk ↦ hvalid k (Nat.lt_trans hk (Nat.lt_succ_self t)))]

/-- Decoding recovers the exact Post machine state from the Hamiltonian phase-space trajectory. -/
theorem theorem_2_2_decode_iterate {n : ℕ} (prog : PostProgram n) (s₀ : PostState) (t : ℕ)
    (hvalid : ∀ k < t, ((PostState.step prog)^[k] s₀).stepValid prog) :
    decodePhasePoint ((hamiltonStep (programHamiltonian prog))^[t] (encodeState s₀))
      (by
        rw [← theorem_2_2_iterate prog s₀ t hvalid, encodeState_q]
        exact tapeToDyadic_nonneg _) =
      (PostState.step prog)^[t] s₀ := by
  have h := theorem_2_2_iterate prog s₀ t hvalid
  exact encodeState_injective (by
    rw [encodeState_decodePhasePoint]
    exact h.symm)

/-! ### Formalization Note: Table 2 Row 3 sign discrepancy (`comput-dynamics.tex:339-344`) -/

/-- **Counterexample to the literal Table 2 Row 3 formula (`comput-dynamics.tex:339-344`)**:
In Table 2 Row 3 (`If cell is 1 go to p₁`), the `else` branch (`[q₀] ≠ 1 mod 2`) is printed as
`Δ_q H(q₀, p₀) = +1` rather than `-1`. Under Equation (1) (`Δ_t p = -Δ_q H`), `+1` yields
`p_{t+1} = p₀ - 1` (stepping backward, and leaving `{1, ..., n}` when `p₀ = 1`), contradicting
both the intended fall-through `p₀ + 1` and Row 1 (`Next Instruction ↦ -1`). -/
theorem table2_row3_literal_counterexample :
    ∃ (n : ℕ) (prog : PostProgram n) (s : PostState),
      s.stepValid prog ∧
      (hamiltonStep (programHamiltonianLiteral prog) (encodeState s)).p ≠
        (encodeState (s.step prog)).p ∧
      (hamiltonStep (programHamiltonianLiteral prog) (encodeState s)).p = s.pc - 1 ∧
      (hamiltonStep (programHamiltonianLiteral prog) (encodeState s)).p < 1 := by
  let prog : PostProgram 2 := fun i ↦
    match i with
    | ⟨0, _⟩ => PostInstruction.branchIfOne 2
    | ⟨1, _⟩ => PostInstruction.moveRight
  let s : PostState := ⟨default, 1⟩
  have hat : postInstructionAt prog s.pc = some (PostInstruction.branchIfOne 2) := by
    simpa [s, prog] using postInstructionAt_of_mem prog (p := 1) (by omega) (by omega)
  have hhead : s.tape.head = false := rfl
  have hmod : ⌊(tapeToDyadic s.tape).toRat⌋ % 2 ≠ 1 := by
    intro hm
    have := (head_eq_true_iff_floor_mod_two s.tape).mpr hm
    rw [hhead] at this
    exact Bool.false_ne_true this
  refine ⟨2, prog, s, ?_, ?_, ?_, ?_⟩
  · exact (PostState.stepValid_iff prog s).mpr
      ⟨PostInstruction.branchIfOne 2, hat, by simp⟩
  · rw [PostState.step_of_some prog s hat]
    simp only [hamiltonStep_p, encodeState_q, encodeState_p,
      programHamiltonianLiteral_deltaQ_of_some prog _ _ hat,
      PostInstruction.flowAction_branchIfOne, flowActionDeltaQLiteral_branchIfOne,
      FlowAction.apply_branchIfOne, hhead, hmod, ↓reduceIte]
    norm_num [s]
  · simp only [hamiltonStep_p, encodeState_q, encodeState_p,
      programHamiltonianLiteral_deltaQ_of_some prog _ _ hat,
      PostInstruction.flowAction_branchIfOne, flowActionDeltaQLiteral_branchIfOne,
      hmod, ↓reduceIte]
  · simp only [hamiltonStep_p, encodeState_q, encodeState_p,
      programHamiltonianLiteral_deltaQ_of_some prog _ _ hat,
      PostInstruction.flowAction_branchIfOne, flowActionDeltaQLiteral_branchIfOne,
      hmod, ↓reduceIte]
    norm_num [s]

/-- **Sharp repair of Table 2 Row 3**: replacing `1` by `-1` in the `[q₀] ≠ 1 mod 2` branch of
`If cell is 1 go to p₁` yields `p_{t+1} = p₀ + 1`, matching Table 2 Row 1 (`Next Instruction`). -/
theorem table2_row3_repaired_step (p₁ : ℤ) (T : Tape Bool) (p₀ : ℤ) (h : T.head = false) :
    p₀ - flowActionDeltaQ (.branchIfOne p₁) (tapeToDyadic T) p₀ = p₀ + 1 := by
  rw [← flowAction_apply_eq_sub_deltaQ]
  simp only [FlowAction.apply_branchIfOne, h, Bool.false_eq_true, ↓reduceIte]

/-- **Sharpness of Table 1 write precondition**: applying `+1` to a tape whose head cell already
holds `1` produces binary carry rather than leaving the head cell `1` without altering other
cells, confirming that `Replace 0 by 1` (`tab:head`, `comput-dynamics.tex:286-287`) is strictly
restricted to `head = false`. -/
theorem table1_writeOne_requires_zero_head :
    ∃ T : Tape Bool, T.head = true ∧
      tapeToDyadic (T.write true) ≠ tapeToDyadic T + 1 := by
  refine ⟨Tape.mk true ∅ ∅, rfl, ?_⟩
  rw [Tape.write_mk]
  intro h
  have := congrArg Dyadic.toRat h
  rw [Dyadic.toRat_add, Dyadic.toRat_one] at this
  linarith

/-! ### Non-degenerate joint-hypothesis witness for Theorem 2.2 -/

/-- Unconditional non-degenerate 4-step Post machine execution witness (non-empty tape, active
programme exercising `writeOne`, `moveLeft`, `branchIfOne`, `moveRight`, and `goto`) matching
the discrete Hamiltonian dynamics in `𝔻 × ℤ_5`. -/
theorem post_machine_nonvacuity :
    ∃ (prog : PostProgram 5) (s₀ : PostState),
      (∀ k < 4, ((PostState.step prog)^[k] s₀).stepValid prog) ∧
      encodeState ((PostState.step prog)^[4] s₀) =
        (hamiltonStep (programHamiltonian prog))^[4] (encodeState s₀) ∧
      (encodeState ((PostState.step prog)^[4] s₀)).q ≠ 0 ∧
      (encodeState ((PostState.step prog)^[4] s₀)).p = 6 := by
  let prog : PostProgram 5 := fun i ↦
    match i with
    | ⟨0, _⟩ => PostInstruction.writeOne
    | ⟨1, _⟩ => PostInstruction.moveLeft
    | ⟨2, _⟩ => PostInstruction.branchIfOne 5
    | ⟨3, _⟩ => PostInstruction.goto 5
    | ⟨4, _⟩ => PostInstruction.moveRight
  let T₀ : Tape Bool := Tape.mk₂ [true] [false, true]
  let s₀ : PostState := ⟨T₀, 1⟩
  have hat0 : postInstructionAt prog 1 = some PostInstruction.writeOne := by
    simpa [prog] using postInstructionAt_of_mem prog (p := 1) (by omega) (by omega)
  have hat1 : postInstructionAt prog 2 = some PostInstruction.moveLeft := by
    simpa [prog] using postInstructionAt_of_mem prog (p := 2) (by omega) (by omega)
  have hat2 : postInstructionAt prog 3 = some (PostInstruction.branchIfOne 5) := by
    simpa [prog] using postInstructionAt_of_mem prog (p := 3) (by omega) (by omega)
  have hat4 : postInstructionAt prog 5 = some PostInstruction.moveRight := by
    simpa [prog] using postInstructionAt_of_mem prog (p := 5) (by omega) (by omega)
  have hv0 : s₀.stepValid prog :=
    (PostState.stepValid_iff prog s₀).mpr
      ⟨PostInstruction.writeOne, hat0, by simp [s₀, T₀, Tape.mk₂]⟩
  have hs1 : PostState.step prog s₀ = ⟨T₀.write true, 2⟩ := by
    rw [PostState.step_of_some prog s₀ hat0]
    simp [s₀]
  have hv1 : (PostState.step prog s₀).stepValid prog := by
    rw [hs1]
    exact (PostState.stepValid_iff prog _).mpr ⟨PostInstruction.moveLeft, hat1, by simp⟩
  have hs2 : (PostState.step prog)^[2] s₀ = ⟨(T₀.write true).move Dir.left, 3⟩ := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hs1, PostState.step_of_some prog _ hat1]
    simp
  have hv2 : ((PostState.step prog)^[2] s₀).stepValid prog := by
    rw [hs2]
    exact (PostState.stepValid_iff prog _).mpr ⟨PostInstruction.branchIfOne 5, hat2, by simp⟩
  have hhead2 : ((T₀.write true).move Dir.left).head = true := by
    simp [T₀, Tape.mk₂, Tape.move, Tape.write]
  have hs3 : (PostState.step prog)^[3] s₀ = ⟨(T₀.write true).move Dir.left, 5⟩ := by
    rw [Function.iterate_succ_apply', hs2, PostState.step_of_some prog _ hat2]
    simp [hhead2]
  have hv3 : ((PostState.step prog)^[3] s₀).stepValid prog := by
    rw [hs3]
    exact (PostState.stepValid_iff prog _).mpr ⟨PostInstruction.moveRight, hat4, by simp⟩
  have hs4 : (PostState.step prog)^[4] s₀ = ⟨T₀.write true, 6⟩ := by
    rw [Function.iterate_succ_apply', hs3, PostState.step_of_some prog _ hat4]
    simp
  have hvalid : ∀ k < 4, ((PostState.step prog)^[k] s₀).stepValid prog := by
    intro k hk
    interval_cases k
    · simpa using hv0
    · simpa using hv1
    · exact hv2
    · exact hv3
  refine ⟨prog, s₀, hvalid, theorem_2_2_iterate prog s₀ 4 hvalid, ?_, ?_⟩
  · rw [hs4, encodeState_q]
    intro h0
    have hfl := floor_tapeToDyadic (T₀.write true)
    rw [h0] at hfl
    have hzero : ⌊(0 : Dyadic).toRat⌋ = 0 := by rfl
    rw [hzero] at hfl
    simp [T₀, Tape.mk₂, Tape.write, listBlankToNat_mk] at hfl
  · rw [hs4, encodeState_p]

end Papers.arxiv_0909_1594
