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

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Dyadic.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Computability.TuringMachine.DyadicEncoding

/-!
# Core Definitions for arXiv:0909.1594

Core mathematical definitions for Vladimir V. Kisil's *"Computation and Dynamics: Classical and
Quantum"* (`arXiv:0909.1594`, Sections 1–3):

- Classical Post machine instructions, programmes on `ℤ_n = {1, ..., n}`, tape-and-pointer states,
  and single-step transition semantics (Section 1–2, `comput-dynamics.tex:212-359`).
- Phase space `𝔻 × ℤ`, discrete Hamiltonian difference pairs `(Δ_p H, Δ_q H)`, discrete
  Hamiltonian step equations (1) (`eq:hamilton-calc`), and Table 1–2 correspondences
  (`tab:head`, `tab:instruction`).
- Quantum propagators `K(q₂, t₂; q₁, t₁)`, unitary quantum evolutions on a configuration space
  `Q`, and multi-step path amplitudes (Section 3, `comput-dynamics.tex:409-447`).
-/

public section

namespace Papers.arxiv_0909_1594

open PaperLib.Computability
open Turing

/-! ### Classical Post machine (Sections 1–2) -/

/-- Elementary reading-head actions on a binary Post machine tape (`tab:head`,
`comput-dynamics.tex:274-299`). -/
inductive HeadAction
  /-- Leave the tape unchanged (used by control-flow instructions). -/
  | noop
  /-- Move the reading head one cell to the left. -/
  | moveLeft
  /-- Move the reading head one cell to the right. -/
  | moveRight
  /-- Replace `0` (`false`) by `1` (`true`) at the observed cell. -/
  | writeOne
  /-- Replace `1` (`true`) by `0` (`false`) at the observed cell. -/
  | writeZero
  deriving DecidableEq, Repr

/-- Control-flow actions on the instruction pointer (`tab:instruction`,
`comput-dynamics.tex:329-352`). -/
inductive FlowAction
  /-- Advance to the next instruction `p₀ + 1`. -/
  | next
  /-- Unconditionally jump to instruction `target`. -/
  | goto (target : ℤ)
  /-- If the observed cell holds `1` (`true`), jump to `target`; otherwise advance to `p₀ + 1`. -/
  | branchIfOne (target : ℤ)
  deriving DecidableEq, Repr

/-- Instructions of a classical Post machine (`fig:post`, `tab:head`, `tab:instruction`). -/
inductive PostInstruction
  /-- Move the reading head one cell left and advance to the next instruction. -/
  | moveLeft
  /-- Move the reading head one cell right and advance to the next instruction. -/
  | moveRight
  /-- Replace `0` by `1` at the observed cell and advance to the next instruction. -/
  | writeOne
  /-- Replace `1` by `0` at the observed cell and advance to the next instruction. -/
  | writeZero
  /-- Unconditionally jump to instruction `target`. -/
  | goto (target : ℤ)
  /-- If the observed cell holds `1`, jump to `target`; otherwise advance to the next
  instruction. -/
  | branchIfOne (target : ℤ)
  deriving DecidableEq, Repr

/-- The reading-head action associated with a Post machine instruction. -/
def PostInstruction.headAction : PostInstruction → HeadAction
  | .moveLeft => .moveLeft
  | .moveRight => .moveRight
  | .writeOne => .writeOne
  | .writeZero => .writeZero
  | .goto _ => .noop
  | .branchIfOne _ => .noop

@[simp]
theorem PostInstruction.headAction_moveLeft : PostInstruction.moveLeft.headAction = .moveLeft := by
  rfl

@[simp]
theorem PostInstruction.headAction_moveRight :
    PostInstruction.moveRight.headAction = .moveRight := by rfl

@[simp]
theorem PostInstruction.headAction_writeOne : PostInstruction.writeOne.headAction = .writeOne := by
  rfl

@[simp]
theorem PostInstruction.headAction_writeZero :
    PostInstruction.writeZero.headAction = .writeZero := by rfl

@[simp]
theorem PostInstruction.headAction_goto (p₁ : ℤ) :
    (PostInstruction.goto p₁).headAction = .noop := by rfl

@[simp]
theorem PostInstruction.headAction_branchIfOne (p₁ : ℤ) :
    (PostInstruction.branchIfOne p₁).headAction = .noop := by rfl

/-- The instruction-pointer flow action associated with a Post machine instruction. -/
def PostInstruction.flowAction : PostInstruction → FlowAction
  | .moveLeft => .next
  | .moveRight => .next
  | .writeOne => .next
  | .writeZero => .next
  | .goto p₁ => .goto p₁
  | .branchIfOne p₁ => .branchIfOne p₁

@[simp]
theorem PostInstruction.flowAction_moveLeft : PostInstruction.moveLeft.flowAction = .next := by
  rfl

@[simp]
theorem PostInstruction.flowAction_moveRight : PostInstruction.moveRight.flowAction = .next := by
  rfl

@[simp]
theorem PostInstruction.flowAction_writeOne : PostInstruction.writeOne.flowAction = .next := by
  rfl

@[simp]
theorem PostInstruction.flowAction_writeZero : PostInstruction.writeZero.flowAction = .next := by
  rfl

@[simp]
theorem PostInstruction.flowAction_goto (p₁ : ℤ) :
    (PostInstruction.goto p₁).flowAction = .goto p₁ := by rfl

@[simp]
theorem PostInstruction.flowAction_branchIfOne (p₁ : ℤ) :
    (PostInstruction.branchIfOne p₁).flowAction = .branchIfOne p₁ := by rfl

/-- A finite Post machine programme of `n` instructions indexed by `ℤ_n = {1, 2, ..., n}`. -/
abbrev PostProgram (n : ℕ) := Fin n → PostInstruction

/-- A full state of a classical Post machine: binary tape (including head position) and integer
instruction pointer (`comput-dynamics.tex:212-225, 301-303`). -/
@[ext]
structure PostState where
  /-- The binary tape with its reading head. -/
  tape : Tape Bool
  /-- The current instruction pointer. -/
  pc : ℤ

/-- Look up the instruction at 1-based address `p ∈ {1, ..., n}` in `prog`. -/
def postInstructionAt {n : ℕ} (prog : PostProgram n) (p : ℤ) : Option PostInstruction :=
  if h : 1 ≤ p ∧ p ≤ n then
    some (prog ⟨(p - 1).toNat, by omega⟩)
  else
    none

theorem postInstructionAt_of_mem {n : ℕ} (prog : PostProgram n) {p : ℤ}
    (h1 : 1 ≤ p) (h2 : p ≤ n) :
    postInstructionAt prog p = some (prog ⟨(p - 1).toNat, by omega⟩) := by
  simp only [postInstructionAt, h1, h2, and_self, ↓reduceDIte]

theorem postInstructionAt_of_not_mem {n : ℕ} (prog : PostProgram n) {p : ℤ}
    (h : ¬ (1 ≤ p ∧ p ≤ n)) : postInstructionAt prog p = none := by
  simp only [postInstructionAt, h, ↓reduceDIte]

/-- Precondition for a head action on tape `T`: `writeOne` requires cell `0`, `writeZero` requires
cell `1` (`tab:head`, `comput-dynamics.tex:286-290`). -/
def HeadAction.validOn : HeadAction → Tape Bool → Prop
  | .writeOne, T => T.head = false
  | .writeZero, T => T.head = true
  | _, _ => True

@[simp]
theorem HeadAction.validOn_noop (T : Tape Bool) : HeadAction.noop.validOn T ↔ True := by rfl

@[simp]
theorem HeadAction.validOn_moveLeft (T : Tape Bool) : HeadAction.moveLeft.validOn T ↔ True := by
  rfl

@[simp]
theorem HeadAction.validOn_moveRight (T : Tape Bool) : HeadAction.moveRight.validOn T ↔ True := by
  rfl

@[simp]
theorem HeadAction.validOn_writeOne (T : Tape Bool) :
    HeadAction.writeOne.validOn T ↔ T.head = false := by rfl

@[simp]
theorem HeadAction.validOn_writeZero (T : Tape Bool) :
    HeadAction.writeZero.validOn T ↔ T.head = true := by rfl

/-- Apply an elementary head action to a binary tape. -/
def HeadAction.apply : HeadAction → Tape Bool → Tape Bool
  | .noop, T => T
  | .moveLeft, T => T.move Dir.left
  | .moveRight, T => T.move Dir.right
  | .writeOne, T => T.write true
  | .writeZero, T => T.write false

@[simp]
theorem HeadAction.apply_noop (T : Tape Bool) : HeadAction.noop.apply T = T := by rfl

@[simp]
theorem HeadAction.apply_moveLeft (T : Tape Bool) :
    HeadAction.moveLeft.apply T = T.move Dir.left := by rfl

@[simp]
theorem HeadAction.apply_moveRight (T : Tape Bool) :
    HeadAction.moveRight.apply T = T.move Dir.right := by rfl

@[simp]
theorem HeadAction.apply_writeOne (T : Tape Bool) :
    HeadAction.writeOne.apply T = T.write true := by rfl

@[simp]
theorem HeadAction.apply_writeZero (T : Tape Bool) :
    HeadAction.writeZero.apply T = T.write false := by rfl

/-- Apply a control-flow action to instruction pointer `p` given tape `T`. -/
def FlowAction.apply (f : FlowAction) (T : Tape Bool) (p : ℤ) : ℤ :=
  match f with
  | .next => p + 1
  | .goto p₁ => p₁
  | .branchIfOne p₁ => if T.head = true then p₁ else p + 1

@[simp]
theorem FlowAction.apply_next (T : Tape Bool) (p : ℤ) : FlowAction.next.apply T p = p + 1 := by
  rfl

@[simp]
theorem FlowAction.apply_goto (p₁ : ℤ) (T : Tape Bool) (p : ℤ) :
    (FlowAction.goto p₁).apply T p = p₁ := by rfl

@[simp]
theorem FlowAction.apply_branchIfOne (p₁ : ℤ) (T : Tape Bool) (p : ℤ) :
    (FlowAction.branchIfOne p₁).apply T p = if T.head = true then p₁ else p + 1 := by rfl

/-- Whether state `s` is an active, precondition-valid configuration for `prog`. -/
def PostState.stepValid {n : ℕ} (prog : PostProgram n) (s : PostState) : Prop :=
  ∃ instr, postInstructionAt prog s.pc = some instr ∧ instr.headAction.validOn s.tape

theorem PostState.stepValid_iff {n : ℕ} (prog : PostProgram n) (s : PostState) :
    s.stepValid prog ↔
      ∃ instr, postInstructionAt prog s.pc = some instr ∧ instr.headAction.validOn s.tape :=
  Iff.rfl

/-- One execution step of a Post machine on programme `prog` (leaving halted states fixed). -/
def PostState.step {n : ℕ} (prog : PostProgram n) (s : PostState) : PostState :=
  match postInstructionAt prog s.pc with
  | none => s
  | some instr =>
    ⟨instr.headAction.apply s.tape, instr.flowAction.apply s.tape s.pc⟩

theorem PostState.step_of_some {n : ℕ} (prog : PostProgram n) (s : PostState)
    {instr : PostInstruction} (h : postInstructionAt prog s.pc = some instr) :
    s.step prog = ⟨instr.headAction.apply s.tape, instr.flowAction.apply s.tape s.pc⟩ := by
  simp only [PostState.step, h]

theorem PostState.step_of_none {n : ℕ} (prog : PostProgram n) (s : PostState)
    (h : postInstructionAt prog s.pc = none) : s.step prog = s := by
  simp only [PostState.step, h]

/-! ### Phase space and discrete Hamiltonian dynamics (Section 2) -/

/-- A point `(q, p)` in the Post machine phase space `𝔻 × ℤ` (`comput-dynamics.tex:301-303`). -/
@[ext]
structure PhasePoint where
  /-- The dyadic coordinate encoding tape contents and reading-head position. -/
  q : Dyadic
  /-- The momentum coordinate encoding the instruction pointer. -/
  p : ℤ

/-- A discrete Hamiltonian difference pair `(Δ_p H, Δ_q H)` on phase space `𝔻 × ℤ`, with
`Δ_p H : 𝔻 × ℤ → 𝔻` and `Δ_q H : 𝔻 × ℤ → ℤ` (`comput-dynamics.tex:312-315`). -/
@[ext]
structure DiscreteHamiltonian where
  /-- The tape-transformation component `Δ_p H(q, p)`. -/
  deltaP : Dyadic → ℤ → Dyadic
  /-- The programme-flow component `Δ_q H(q, p)`. -/
  deltaQ : Dyadic → ℤ → ℤ

/-- Discrete Hamiltonian evolution step defined by Equation (1) (`eq:hamilton-calc`,
`comput-dynamics.tex:308-311`): `q_{t+1} = q_t + Δ_p H(q_t, p_t)` and
`p_{t+1} = p_t - Δ_q H(q_t, p_t)`. -/
def hamiltonStep (H : DiscreteHamiltonian) (x : PhasePoint) : PhasePoint :=
  ⟨x.q + H.deltaP x.q x.p, x.p - H.deltaQ x.q x.p⟩

@[simp]
theorem hamiltonStep_q (H : DiscreteHamiltonian) (x : PhasePoint) :
    (hamiltonStep H x).q = x.q + H.deltaP x.q x.p := by rfl

@[simp]
theorem hamiltonStep_p (H : DiscreteHamiltonian) (x : PhasePoint) :
    (hamiltonStep H x).p = x.p - H.deltaQ x.q x.p := by rfl

/-- Values of `Δ_p H(q₀, p₀)` from Table 1 (`tab:head`, `comput-dynamics.tex:274-299`). -/
def headActionDeltaP : HeadAction → Dyadic → Dyadic
  | .noop, _ => 0
  | .moveLeft, q₀ => -dyadicHalf * q₀
  | .moveRight, q₀ => q₀
  | .writeOne, _ => 1
  | .writeZero, _ => -1

@[simp]
theorem headActionDeltaP_noop (q₀ : Dyadic) : headActionDeltaP .noop q₀ = 0 := by rfl

@[simp]
theorem headActionDeltaP_moveLeft (q₀ : Dyadic) :
    headActionDeltaP .moveLeft q₀ = -dyadicHalf * q₀ := by rfl

@[simp]
theorem headActionDeltaP_moveRight (q₀ : Dyadic) : headActionDeltaP .moveRight q₀ = q₀ := by rfl

@[simp]
theorem headActionDeltaP_writeOne (q₀ : Dyadic) : headActionDeltaP .writeOne q₀ = 1 := by rfl

@[simp]
theorem headActionDeltaP_writeZero (q₀ : Dyadic) : headActionDeltaP .writeZero q₀ = -1 := by rfl

/-- Values of `Δ_q H(q₀, p₀)` from Table 2 (`tab:instruction`, `comput-dynamics.tex:329-352`),
with the sign of the `else` branch of `branchIfOne` repaired to `-1` (matching Row 1). -/
def flowActionDeltaQ : FlowAction → Dyadic → ℤ → ℤ
  | .next, _, _ => -1
  | .goto p₁, _, p₀ => p₀ - p₁
  | .branchIfOne p₁, q₀, p₀ => if ⌊q₀.toRat⌋ % 2 = 1 then p₀ - p₁ else -1

@[simp]
theorem flowActionDeltaQ_next (q₀ : Dyadic) (p₀ : ℤ) : flowActionDeltaQ .next q₀ p₀ = -1 := by rfl

@[simp]
theorem flowActionDeltaQ_goto (p₁ : ℤ) (q₀ : Dyadic) (p₀ : ℤ) :
    flowActionDeltaQ (.goto p₁) q₀ p₀ = p₀ - p₁ := by rfl

@[simp]
theorem flowActionDeltaQ_branchIfOne (p₁ : ℤ) (q₀ : Dyadic) (p₀ : ℤ) :
    flowActionDeltaQ (.branchIfOne p₁) q₀ p₀ = if ⌊q₀.toRat⌋ % 2 = 1 then p₀ - p₁ else -1 := by
  rfl

/-- Exact literal values of `Δ_q H(q₀, p₀)` from Table 2 (`comput-dynamics.tex:339-344`),
retaining `+1` in the `[q₀] ≠ 1 mod 2` branch of `branchIfOne` for the formalization note. -/
def flowActionDeltaQLiteral : FlowAction → Dyadic → ℤ → ℤ
  | .next, _, _ => -1
  | .goto p₁, _, p₀ => p₀ - p₁
  | .branchIfOne p₁, q₀, p₀ => if ⌊q₀.toRat⌋ % 2 = 1 then p₀ - p₁ else 1

@[simp]
theorem flowActionDeltaQLiteral_branchIfOne (p₁ : ℤ) (q₀ : Dyadic) (p₀ : ℤ) :
    flowActionDeltaQLiteral (.branchIfOne p₁) q₀ p₀ =
      if ⌊q₀.toRat⌋ % 2 = 1 then p₀ - p₁ else 1 := by rfl

/-- The discrete Hamiltonian corresponding to a Post machine programme `prog`
(`comput-dynamics.tex:354-359`). -/
def programHamiltonian {n : ℕ} (prog : PostProgram n) : DiscreteHamiltonian where
  deltaP q₀ p₀ :=
    match postInstructionAt prog p₀ with
    | none => 0
    | some instr => headActionDeltaP instr.headAction q₀
  deltaQ q₀ p₀ :=
    match postInstructionAt prog p₀ with
    | none => 0
    | some instr => flowActionDeltaQ instr.flowAction q₀ p₀

theorem programHamiltonian_deltaP_of_some {n : ℕ} (prog : PostProgram n) (q₀ : Dyadic) (p₀ : ℤ)
    {instr : PostInstruction} (h : postInstructionAt prog p₀ = some instr) :
    (programHamiltonian prog).deltaP q₀ p₀ = headActionDeltaP instr.headAction q₀ := by
  simp only [programHamiltonian, h]

theorem programHamiltonian_deltaQ_of_some {n : ℕ} (prog : PostProgram n) (q₀ : Dyadic) (p₀ : ℤ)
    {instr : PostInstruction} (h : postInstructionAt prog p₀ = some instr) :
    (programHamiltonian prog).deltaQ q₀ p₀ = flowActionDeltaQ instr.flowAction q₀ p₀ := by
  simp only [programHamiltonian, h]

/-- The discrete Hamiltonian using the literal (unrepaired) Table 2 Row 3 entry. -/
def programHamiltonianLiteral {n : ℕ} (prog : PostProgram n) : DiscreteHamiltonian where
  deltaP q₀ p₀ :=
    match postInstructionAt prog p₀ with
    | none => 0
    | some instr => headActionDeltaP instr.headAction q₀
  deltaQ q₀ p₀ :=
    match postInstructionAt prog p₀ with
    | none => 0
    | some instr => flowActionDeltaQLiteral instr.flowAction q₀ p₀

theorem programHamiltonianLiteral_deltaQ_of_some {n : ℕ} (prog : PostProgram n) (q₀ : Dyadic)
    (p₀ : ℤ) {instr : PostInstruction} (h : postInstructionAt prog p₀ = some instr) :
    (programHamiltonianLiteral prog).deltaQ q₀ p₀ =
      flowActionDeltaQLiteral instr.flowAction q₀ p₀ := by
  simp only [programHamiltonianLiteral, h]

/-- Encode a Post machine state `(tape, pc)` as a phase-space point `(q, p) ∈ 𝔻 × ℤ`. -/
def encodeState (s : PostState) : PhasePoint :=
  ⟨tapeToDyadic s.tape, s.pc⟩

@[simp]
theorem encodeState_q (s : PostState) : (encodeState s).q = tapeToDyadic s.tape := by rfl

@[simp]
theorem encodeState_p (s : PostState) : (encodeState s).p = s.pc := by rfl

/-- Decode a phase-space point `(q, p)` with `0 ≤ q` back into a Post machine state. -/
noncomputable def decodePhasePoint (x : PhasePoint) (hq : 0 ≤ x.q) : PostState :=
  ⟨tapeToDyadicEquiv.symm ⟨x.q, hq⟩, x.p⟩

@[simp]
theorem decodePhasePoint_tape (x : PhasePoint) (hq : 0 ≤ x.q) :
    (decodePhasePoint x hq).tape = tapeToDyadicEquiv.symm ⟨x.q, hq⟩ := by rfl

@[simp]
theorem decodePhasePoint_pc (x : PhasePoint) (hq : 0 ≤ x.q) :
    (decodePhasePoint x hq).pc = x.p := by rfl

/-! ### Quantum propagators and unitary evolutions (Section 3) -/

/-- A propagator `K(q₂, t₂; q₁, t₁)` on configuration space `Q`
(`comput-dynamics.tex:409-414`). -/
abbrev Propagator (Q : Type*) := Q → ℝ → Q → ℝ → ℂ

/-- A propagator on a finite configuration space `Q` satisfies the Feynman path-composition
(semigroup / Chapman–Kolmogorov) laws. -/
def IsQuantumPropagator {Q : Type*} [Fintype Q] [DecidableEq Q] (K : Propagator Q) : Prop :=
  (∀ (q₂ q₁ : Q) (t : ℝ), K q₂ t q₁ t = if q₂ = q₁ then 1 else 0) ∧
  (∀ (q₂ q₁ : Q) (t₂ tₘ t₁ : ℝ),
    K q₂ t₂ q₁ t₁ = ∑ qₘ : Q, K q₂ t₂ qₘ tₘ * K qₘ tₘ q₁ t₁)

theorem isQuantumPropagator_iff {Q : Type*} [Fintype Q] [DecidableEq Q] (K : Propagator Q) :
    IsQuantumPropagator K ↔
      (∀ (q₂ q₁ : Q) (t : ℝ), K q₂ t q₁ t = if q₂ = q₁ then 1 else 0) ∧
      (∀ (q₂ q₁ : Q) (t₂ tₘ t₁ : ℝ),
        K q₂ t₂ q₁ t₁ = ∑ qₘ : Q, K q₂ t₂ qₘ tₘ * K qₘ tₘ q₁ t₁) :=
  Iff.rfl

/-- A unitary quantum evolution on a finite configuration space `Q`: a family of unitary matrices
`U(t₂, t₁)` obeying `U(t, t) = 1` and `U(t₃, t₂) U(t₂, t₁) = U(t₃, t₁)`. -/
@[ext]
structure QuantumEvolution (Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- The unitary evolution operator from time `t₁` to time `t₂`. -/
  U : ℝ → ℝ → Matrix.unitaryGroup Q ℂ
  /-- Evolution over zero elapsed time is the identity. -/
  unitary_self : ∀ t : ℝ, U t t = 1
  /-- Composition law of time-evolution operators. -/
  unitary_comp : ∀ t₃ t₂ t₁ : ℝ, U t₃ t₂ * U t₂ t₁ = U t₃ t₁

/-- The propagator `K(q₂, t₂; q₁, t₁) = (U(t₂, t₁))_{q₂, q₁}` associated to a unitary quantum
evolution (`comput-dynamics.tex:409-447`). -/
def QuantumEvolution.propagator {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : QuantumEvolution Q) : Propagator Q :=
  fun q₂ t₂ q₁ t₁ ↦ (S.U t₂ t₁ : Matrix Q Q ℂ) q₂ q₁

@[simp]
theorem QuantumEvolution.propagator_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : QuantumEvolution Q) (q₂ : Q) (t₂ : ℝ) (q₁ : Q) (t₁ : ℝ) :
    S.propagator q₂ t₂ q₁ t₁ = (S.U t₂ t₁ : Matrix Q Q ℂ) q₂ q₁ := by rfl

/-- The amplitude of a discrete path `γ : Fin (N + 1) → Q` across time partition
`t : Fin (N + 1) → ℝ` under propagator `K`. -/
def pathAmplitude {Q : Type*} {N : ℕ} (K : Propagator Q) (t : Fin (N + 1) → ℝ)
    (γ : Fin (N + 1) → Q) : ℂ :=
  ∏ j : Fin N, K (γ j.succ) (t j.succ) (γ j.castSucc) (t j.castSucc)

theorem pathAmplitude_eq_prod {Q : Type*} {N : ℕ} (K : Propagator Q) (t : Fin (N + 1) → ℝ)
    (γ : Fin (N + 1) → Q) :
    pathAmplitude K t γ = ∏ j : Fin N, K (γ j.succ) (t j.succ) (γ j.castSucc) (t j.castSucc) := by
  rfl

@[simp]
theorem pathAmplitude_zero {Q : Type*} (K : Propagator Q) (t : Fin 1 → ℝ) (γ : Fin 1 → Q) :
    pathAmplitude K t γ = 1 := by
  simp [pathAmplitude]

end Papers.arxiv_0909_1594
