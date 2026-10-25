import Std

namespace ViveProofs

inductive Side where
  | left | right
  deriving DecidableEq, Repr

/-- A finite portion of a bi-infinite blank-filled binary tape. -/
structure Tape where
  left : List Bool
  cell : Bool
  right : List Bool
  deriving DecidableEq, Repr

def Tape.write (tape : Tape) (bit : Bool) : Tape := {tape with cell := bit}

def Tape.move (tape : Tape) : Side → Tape
  | .left => match tape.left with
    | [] => ⟨[], false, tape.cell :: tape.right⟩
    | bit :: rest => ⟨rest, bit, tape.cell :: tape.right⟩
  | .right => match tape.right with
    | [] => ⟨tape.cell :: tape.left, false, []⟩
    | bit :: rest => ⟨tape.cell :: tape.left, bit, rest⟩

namespace TM

structure Action where
  write : Bool
  move : Side
  next : Nat
  deriving DecidableEq, Repr

structure Row where
  zero : Option Action
  one : Option Action
  deriving DecidableEq, Repr

/-- The source machine has a finite table, not an arbitrary transition oracle. -/
structure Machine where
  rows : List Row
  deriving DecidableEq, Repr

structure Config where
  control : Nat
  running : Bool
  tape : Tape
  deriving DecidableEq, Repr

def lookupFrom (base : Nat) : List Row → Nat → Bool → Option Action
  | [], _, _ => none
  | row :: rows, control, cell =>
    if control = base then (if cell then row.one else row.zero)
    else lookupFrom (base + 1) rows control cell

def perform (action : Action) (state : Config) : Config :=
  {state with control := action.next, tape := (state.tape.write action.write).move action.move}

def performOption (action : Option Action) (state : Config) : Config :=
  match action with
  | none => {state with running := false}
  | some action => perform action state

def Machine.step (machine : Machine) (state : Config) : Config :=
  if state.running then performOption (lookupFrom 0 machine.rows state.control state.tape.cell) state
  else state

end TM

namespace Core

/-- Five ordinary variables: a scalar, two booleans, and two unbounded bit lists. -/
structure Store where
  pc : Nat
  cell : Bool
  running : Bool
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

def Store.stack (store : Store) : Side → List Bool
  | .left => store.left
  | .right => store.right

def Store.setStack (store : Store) (side : Side) (value : List Bool) : Store :=
  match side with
  | .left => {store with left := value}
  | .right => {store with right := value}

inductive BitExpr where
  | literal (bit : Bool)
  | cell
  | peek (side : Side)
  deriving Repr

def BitExpr.eval (expression : BitExpr) (store : Store) : Bool :=
  match expression with
  | .literal bit => bit
  | .cell => store.cell
  | .peek side => (store.stack side).headD false

/-- Finite straight-line blocks: assignments, list operations and conditionals. -/
inductive Block where
  | skip
  | setPC (value : Nat)
  | setCell (value : BitExpr)
  | setRunning (value : Bool)
  | push (side : Side) (value : BitExpr)
  | pop (side : Side)
  | seq (first second : Block)
  | ifCell (yes no : Block)
  | ifPC (value : Nat) (yes no : Block)
  deriving Repr

def Block.eval : Block → Store → Store
  | .skip, store => store
  | .setPC value, store => {store with pc := value}
  | .setCell value, store => {store with cell := value.eval store}
  | .setRunning value, store => {store with running := value}
  | .push side value, store => store.setStack side (value.eval store :: store.stack side)
  | .pop side, store => store.setStack side (store.stack side).tail
  | .seq first second, store => second.eval (first.eval store)
  | .ifCell yes no, store => if store.cell then yes.eval store else no.eval store
  | .ifPC value yes no, store => if store.pc = value then yes.eval store else no.eval store

/-- A structured `while running { body }` program. No built-in TM interpreter. -/
structure Program where
  body : Block
  deriving Repr

def Program.step (program : Program) (store : Store) : Store :=
  if store.running then program.body.eval store else store

end Core

/-- Finite observations of a possibly nonterminating execution. -/
def iterate {α : Type} (step : α → α) : Nat → α → α
  | 0, state => state
  | count + 1, state => iterate step count (step state)

def TM.Machine.run (machine : TM.Machine) := iterate machine.step
def Core.Program.run (program : Core.Program) := iterate program.step

def encode (state : TM.Config) : Core.Store :=
  ⟨state.control, state.tape.cell, state.running, state.tape.left, state.tape.right⟩

def compileMove : Side → Core.Block
  | .left => .seq (.push .right .cell) (.seq (.setCell (.peek .left)) (.pop .left))
  | .right => .seq (.push .left .cell) (.seq (.setCell (.peek .right)) (.pop .right))

def compileAction (action : TM.Action) : Core.Block :=
  .seq (.setCell (.literal action.write)) (.seq (compileMove action.move) (.setPC action.next))

def compileOption : Option TM.Action → Core.Block
  | none => .setRunning false
  | some action => compileAction action

def compileFrom (base : Nat) : List TM.Row → Core.Block
  | [] => .setRunning false
  | row :: rows => .ifPC base
      (.ifCell (compileOption row.one) (compileOption row.zero))
      (compileFrom (base + 1) rows)

def compile (machine : TM.Machine) : Core.Program := ⟨compileFrom 0 machine.rows⟩

theorem action_correct (action : TM.Action) (state : TM.Config) :
    (compileAction action).eval (encode state) = encode (TM.perform action state) := by
  cases state with
  | mk control running tape =>
    cases tape with
    | mk left cell right =>
      cases action with
      | mk bit direction next =>
        cases direction <;> cases left <;> cases right <;> rfl

theorem option_correct (action : Option TM.Action) (state : TM.Config) :
    (compileOption action).eval (encode state) = encode (TM.performOption action state) := by
  cases action with
  | none => rfl
  | some action => exact action_correct action state

theorem dispatch_correct (rows : List TM.Row) (base : Nat) (state : TM.Config) :
    (compileFrom base rows).eval (encode state) =
      encode (TM.performOption (TM.lookupFrom base rows state.control state.tape.cell) state) := by
  induction rows generalizing base with
  | nil => rfl
  | cons row rows ih =>
    by_cases pc : state.control = base
    · cases bit : state.tape.cell
      · simpa [compileFrom, Core.Block.eval, TM.lookupFrom, encode, pc, bit] using
          option_correct row.zero state
      · simpa [compileFrom, Core.Block.eval, TM.lookupFrom, encode, pc, bit] using
          option_correct row.one state
    · simpa [compileFrom, Core.Block.eval, TM.lookupFrom, encode, pc] using ih (base + 1)

theorem compile_step_correct (machine : TM.Machine) (state : TM.Config) :
    (compile machine).step (encode state) = encode (machine.step state) := by
  cases live : state.running
  · simp [Core.Program.step, TM.Machine.step, encode, live]
  · simpa [Core.Program.step, TM.Machine.step, compile, encode, live] using
      dispatch_correct machine.rows 0 state

/-- Every finite prefix is simulated, including all tape contents and control. -/
theorem run_correct (machine : TM.Machine) (state : TM.Config) (count : Nat) :
    (compile machine).run count (encode state) = encode (machine.run count state) := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    change iterate (compile machine).step count ((compile machine).step (encode state)) =
      encode (iterate machine.step count (machine.step state))
    rw [compile_step_correct]
    exact ih (machine.step state)

def TM.Halts (machine : TM.Machine) (state : TM.Config) : Prop :=
  ∃ count, (machine.run count state).running = false

def Core.Halts (program : Core.Program) (store : Core.Store) : Prop :=
  ∃ count, (program.run count store).running = false

theorem compiled_halts_iff (machine : TM.Machine) (state : TM.Config) :
    Core.Halts (compile machine) (encode state) ↔ TM.Halts machine state := by
  constructor
  · intro h
    obtain ⟨count, stopped⟩ := h
    rw [run_correct] at stopped
    exact ⟨count, stopped⟩
  · intro h
    obtain ⟨count, stopped⟩ := h
    refine ⟨count, ?_⟩
    rw [run_correct]
    exact stopped

theorem compiled_diverges_iff (machine : TM.Machine) (state : TM.Config) :
    (∀ count, ((compile machine).run count (encode state)).running = true) ↔
      (∀ count, (machine.run count state).running = true) := by
  constructor
  · intro h count
    have running := h count
    rw [run_correct] at running
    exact running
  · intro h count
    rw [run_correct]
    exact h count

/-- Operational Turing completeness: uniform simulation of every finite binary TM. -/
def TuringCompleteCore : Prop :=
  ∀ machine : TM.Machine, ∃ program : Core.Program,
    ∀ (state : TM.Config) (count : Nat),
      program.run count (encode state) = encode (machine.run count state)

/-- This theorem concerns the idealized stack core, not the current C-bridge frontend. -/
theorem idealized_core_turing_complete : TuringCompleteCore := by
  intro machine
  exact ⟨compile machine, fun state count => run_correct machine state count⟩

end ViveProofs
