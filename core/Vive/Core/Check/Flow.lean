import Vive.ControlFlow
import Vive.Core.Loans.Rebase
import Vive.Analysis.Unseen
import Vive.Core.Check.Flow.Masks
import Vive.Analysis.OrderedWorklist
import Vive.Core.Check.Refusals
import Vive.Core.Requirements.Structural
import Vive.Core.Check.Join
import Vive.Core.Check.LoanLiveness
import Vive.Core.IR.Operands
import Vive.Core.SourceScope
import Vive.Core.VacantSuffix

/-! Propagate slot states through the control flow of a checked procedure. -/
namespace Vive.Core

open Check

/-- A propagation marker occupies the complete continuation. A call
    retains its parsed edge separately from its operand names. -/
def Check.propagationSuffix : Vive.Source.Instruction → Bool
  | .invoke call => (call.edge matches .propagate)
  | .supplied call => call.suffix == ["?"]
  | .text words => words.dropWhile (fun w => !["->","else","?"].contains w) == ["?"]

/-- An operation can use a refusal suffix. Direct control instructions
    carry their complete set of operands, including any named targets. -/
def Check.refusalRequest (line : Line) :=
  match line.words with
  | "return" :: _ | "fault" :: _ | "jump" :: _ | "branch" :: _ => false
  | _ => propagationSuffix line.content

/-- A standalone final `?` branches to an ordinary refusal. Share one return
    block, including an existing source `return err` when one is present. -/
def Check.expandRefusals (d : Proc) : Proc := Id.run do
  let some first := d.body.find? refusalRequest | return d
  let target := d.body.findIdx? (·.words == ["return", "err"])
  let body := d.body.map fun line => if refusalRequest line then
    { line with content := line.words.dropLast ++ ["else", refusalLabel] } else line
  return { d with
    labels := (refusalLabel, target.getD d.body.size) :: d.labels
    body := if target.isSome then body else body.push { location := first.location, content := ["return", "err"] } }

@[inline] def Check.entrySlot (d : Proc) (slot : Slot) : Result SlotState := do
  if !slot.live then return .vacant
  if let some origins := slot.origins then
    let loan ← (declaredLoan d origins).mapError fun e =>
      s!"{slot.location.getD d.location}: {e} (initial loan of '{slot.name}' in procedure '{d.sourceName}')"
    return .loan loan
  return .live

namespace Check.Flow

/-- A named window keeps its immediate loans through the body. When
    intermediate local descriptors expire, transfer their outstanding
    result loans to the nearest surviving parents before ending them. -/
abbrev WindowEdit (f : Live) := Option {out : Live // out.size = f.size}

/-- An ending with no surviving origin retains its old lender here.
    The existing release check then identifies the outstanding loan. -/
def rebaseWindow (live : Live) (ending : List Nat) (updated : WindowEdit live) (i : Nat) : WindowEdit live :=
  if WindowOrigins.active live ending i then
    let source := match WindowOrigins.sources live ending i with
      | [] => live[i]!
      | first :: rest => SlotState.fromOrigins first rest
    let prior := updated.getD ⟨live,rfl⟩
    some ⟨prior.val.set! i source,by simpa [Array.set!] using prior.property⟩
  else updated

def retireWindows (results : List Nat) (live : Live) (op : Op) : WindowEdit live :=
  if results.isEmpty then none else
  match op with
  | .endLoans slots => results.foldl (rebaseWindow live slots) none
  | .drop i => results.foldl (rebaseWindow live [i]) none
  | _ => none

structure Payload where
  live : Live
  occupancy : Occupancy
  cleanup : Occupancy
  loans : PlaceLoans

abbrev Edge := Nat × Payload
abbrev Tables (α : Type) := Array (Option Live) × Array (Option α)
abbrev Summary (α : Type) := Nat → Live → Occupancy → Occupancy → α

def countTargets (code : Array Instr) (counts : Array Nat) (ins : Instr) :=
  let targets := ins.successors
  let out := targets.foldl (fun rows dst => rows.modify dst (·+1)) counts
  -- A back edge on the refusal path can queue a newer success
  -- before the old one is visited, even with just one predecessor.
  match targets with
  | [yes,no] => if code[no]? matches some (.jump _) | some (.step ..) then out.modify yes (·+1) else out
  | _ => out

def predecessors (code : Array Instr) :=
  let counts := code.foldl (countTargets code) (Array.replicate code.size 0)
  if code.isEmpty then counts else counts.modify 0 (·+1)

structure Config where
  code : Array Instr
  slots : Array Slot
  scope : TransferScope
  places : Option Places
  returnedWindows : List Nat
  loanStates : Bool
  predecessors : Array Nat
  materialize : Bool
  possible : Nat → Op → Bool
  order : Thunk (Array Nat) := Thunk.mk fun _ =>
    let edges := code.map Instr.successors
    (ControlFlow.reversePostorder? edges).elim #[] (·.afterPredecessors)
  returnPlan : {plan : ReturnPlan // plan = Check.returnPlan scope.decl} := ⟨_,rfl⟩
  lenders : {names : Std.HashSet String //
    names = WindowOrigins.lenders (fun i => (scope.slot i).origins) returnedWindows} := ⟨_,rfl⟩

theorem Config.returnPlan_eq (c : Config) : c.returnPlan = ⟨_,rfl⟩ :=
  Subtype.ext c.returnPlan.property

/-- Collect the marked descriptors once, without building a list of the
    other frame slots. -/
def namedWindows (slots : Array Slot) := go slots.size []
where
  go : Nat → List Nat → List Nat
    | 0, acc => acc
    | i+1, acc =>
      let s := slots[i]!
      go i (if s.ty.isWindow && s.origins.isSome then i :: acc else acc)

theorem namedWindows_eq (slots : Array Slot) : namedWindows slots =
    (List.range slots.size).filter (fun i => slots[i]!.ty.isWindow && slots[i]!.origins.isSome) := by
  have aux (n acc) : namedWindows.go slots n acc =
      (List.range n).filter (fun i => slots[i]!.ty.isWindow && slots[i]!.origins.isSome) ++ acc := by
    induction n generalizing acc with
    | zero => rfl
    | succ i ih =>
      rw [namedWindows.go,ih,List.range_succ,List.filter_append,List.append_assoc]
      cases h : slots[i]!.ty.isWindow && slots[i]!.origins.isSome <;> simp [h]
  simpa only [namedWindows,List.append_nil] using aux slots.size []

def setup (p : Program) (d : Proc) (code : Array Instr) (slots : Array Slot)
    (withoutErr : Std.HashSet String) (plan : CallFrame.Plan) (materialize : Bool) : Config :=
  let mayRefuse := d.mayRefuse withoutErr.contains
  let vacancies := VacantSuffix.analyze code plan mayRefuse
  { code, slots, materialize
    scope := ⟨p,d,(slots[·]!),LoanLiveness.bindingSites p d code⟩
    places := Places.ofSlots slots
    returnedWindows := namedWindows slots
    loanStates := slots.any fun slot => !slot.ty.isScalar
    predecessors := predecessors code
    possible := VacantSuffix.possible vacancies }

def initial (c : Config) (entry : Live) : Edge :=
  let bits := occupancyOf entry
  let loans := if c.loanStates then PlaceLoans.ofState c.places c.slots entry else {}
  (0,⟨entry,bits,bits,loans⟩)

def empty (size : Nat) : Tables α := (Array.replicate size none, Array.replicate size none)

@[inline] def retains (c : Config) (pc : Nat) := c.materialize || c.predecessors[pc]! > 1

/-- The stored input at a join is the incoming state before any window
    retires. A repeated input that gives the same join stops here. -/
@[inline] def enter (c : Config) (pc : Nat) (prior : Option Live) (incoming : Payload) : Result (Option Payload) := do
  let some old := prior | return some incoming
  let some joined ← c.scope.decl.atInstruction pc (joinLive c.slots old incoming.live) | return none
  let occupancy := occupancyOf joined
  let cleanup := if c.places.isSome then occupancyOf joined true else occupancy
  let loans := if c.loanStates then PlaceLoans.ofState c.places c.slots joined else incoming.loans
  return some ⟨joined,occupancy,cleanup,loans⟩

/-- Retire intermediate descriptors before forming the snapshot or
    sending either successor. -/
@[inline] def promote (c : Config) (ins : Instr) (input : Payload) : Payload :=
  match ins with
  | .step op .. =>
    match retireWindows c.returnedWindows input.live op with
    | some s => { input with live := s.val, loans := PlaceLoans.ofState c.places c.slots s.val }
    | none => input
  | _ => input

theorem promote_width (c : Config) (ins : Instr) (input : Payload) :
    (promote c ins input).live.size = input.live.size := by
  unfold promote
  split
  · split
    · rename_i v _
      exact v.property
    · rfl
  · rfl

/-- In-place partitions keep the same storage. Check reads of their fields,
    including words used as register operands. -/
def inspectionInputs (op : Op) := op.foldOperands [] (fun xs role i => match role with
  | .read | .update | .address | .actual => i :: xs
  | _ => xs) (fun xs w => match w with | .reg i => i :: xs | .lit _ => xs)

@[inline] def checkAnchors (c : Config) (pc : Nat) (s : Live) (op : Op) : Result Unit := do
  if c.returnedWindows.isEmpty then return
  if let some i := WindowOrigins.retained? (fun i => (c.scope.slot i).name)
      (fun i => (c.scope.slot i).origins) s (Typing.endingSlots op) c.returnedWindows c.lenders.val then
    c.scope.decl.atInstruction pc (throw s!"cannot end a named lender of live window '{(c.scope.slot i).name}'")

@[inline] def access (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : Result Unit := do
  let d := c.scope.decl
  checkAnchors c pc s op
  if let some ps := c.places then d.atInstruction pc (checkPlaceAccess c.scope pc ps s loans op)
  -- Reference reconciles typed storage immediately before ending the
  -- whole loan group. Children in that group still retain the view.
  if !loans.mutableRoots.isEmpty && !(op matches .returnOctets .. | .object (.restore ..)) then
    for src in inspectionInputs op do
      if let some i := loans.exclusiveRoot? c.places op src then
        let note := c.scope.loanNote pc s (fun j st => c.slots[j]!.ty.isExclusiveView && st.retains i)
        d.atInstruction pc (throw s!"'{c.slots[i]!.name}' has a live mutable window{note}")

def outcomes (c : Config) (pc : Nat) (s : Live) (loans : PlaceLoans) (op : Op) : Result (Live × Live) := do
  access c pc s loans op
  let d := c.scope.decl
  let held := if c.loanStates then loans.roots.contains else fun _ => false
  let (onYes,onNo) ← d.atInstruction pc (transfer c.scope pc held s op)
  -- A failed window preflight hasn't transferred any arguments. The shared
  -- refusal edge must admit both that state and the callee's declared exit.
  match op with
  | .call _ _ _ (_ :: _) =>
    let joined ← d.atInstruction pc ((joinLive c.slots s onNo).mapError (fun e => "window preflight and call refusal: " ++ e))
    return (onYes,joined.getD s)
  | _ => return (onYes,onNo)

@[inline] def child (c : Config) (input : Payload) (op : Op) (next : Live) : Payload :=
  let ⟨s,occupancy,cleanup,loans⟩ := input
  let bits := afterOccupancy occupancy next op
  let loans := if c.loanStates then loans.after c.places c.slots s next op else loans
  ⟨next,bits,(if c.places.isSome then afterOccupancy cleanup next op true else bits),loans⟩

/-- Issue feasible edges in refusal, success order. The worklist
    preserves this order where their priorities agree. -/
def emit (c : Config) (pc : Nat) (input : Payload) (rest : List Edge) : Result (List Edge) := do
  let d := c.scope.decl
  match c.code[pc]! with
  | .ret ok =>
    d.atInstruction pc (checkReturn d input.live ok c.scope.program.records c.returnPlan)
    return rest
  | .fault => return rest
  | .jump dst => return (dst,input) :: rest
  | .step op yes no =>
    let (onYes,onNo) ← outcomes c pc input.live input.loans op
    let work := (yes,child c input op onYes) :: rest
    if c.possible pc op then
      -- Report an illegal propagated exit at its operation.
      if d.body[pc]!.words.getLast? == some refusalLabel && (c.code[no]? matches some (.ret false)) then
        d.atInstruction pc ((checkReturn d onNo false c.scope.program.records c.returnPlan).mapError fun e =>
          s!"{e} when '?' returns err from procedure '{d.name}'")
      return (no,child c input op onNo) :: work
    return work

private def scalarFrame (c : Config) (occupancy cleanup : Occupancy) (loans : PlaceLoans)
    (i : Nat) (before : SlotState) (next : Live) : Payload :=
  let value := next[i]!
  let loans := if c.loanStates && before != value then
    loans.replaceParents c.places c.slots i before value else loans
  let bits := occupancy.set i (bit false value)
  ⟨next,bits,(if c.places.isSome then cleanup.set i (bit true value) else bits),loans⟩

/-- A scalar write can change the loan index only through its own slot.
    Save that slot before the checked transfer so a unique frame updates in place. -/
private def successState (c : Config) (pc : Nat) (held : Nat → Bool) (input : Payload) (op : Op) : Result Payload :=
  let ⟨s,occupancy,cleanup,loans⟩ := input
  match op with
  | op@(.set i _) | op@(.bin _ i ..) | op@(.scalar i _) | op@(.countZeros _ i _) | op@(.select _ i ..) =>
    let before := if c.loanStates then s[i]?.getD default else default
    (inline (transfer c.scope pc held s op)).map fun r =>
      scalarFrame c occupancy cleanup loans i before r.1
  | op => (transfer c.scope pc held s op).map (fun r => child c input op r.1)

private theorem child_one (c : Config) (row : Live) (writes : PlaceLoans.writes op = [i])
    (bits : ∀ bits p, afterOccupancy bits row op p = bits.set i (bit p row[i]!)) :
    let before := if c.loanStates then s[i]?.getD default else default
    scalarFrame c occupancy cleanup loans i before row = child c ⟨s,occupancy,cleanup,loans⟩ op row := by
  dsimp only [child,scalarFrame]
  rw [loans.after_one writes, bits, bits]
  cases c.loanStates
  · rfl
  · simp [getElem!_def, Option.getD]
    cases s[i]? <;> rfl

private theorem successState_eq (c : Config) (input : Payload) : successState c pc held input op =
    (transfer c.scope pc held input.live op).map (fun r => child c input op r.1) := by
  cases input
  unfold successState
  dsimp only
  split <;> try rfl
  all_goals
    congr 1
    funext r
    apply child_one
  all_goals first | (intros; rfl) | (rename_i expr; cases expr <;> intros <;> rfl)

/-- Calls retain the join with a failed preflight. A possible refusal
    still receives its own outgoing frame. -/
private def singleExit (c : Config) (pc : Nat) (input : Payload) (rest : List Edge) : Result (List Edge) := do
  let .step op yes _ := c.code[pc]! | emit c pc input rest
  if (op matches .call ..) || c.possible pc op then return ← emit c pc input rest
  access c pc input.live input.loans op
  let held := if c.loanStates then input.loans.roots.contains else fun _ => false
  let next ← c.scope.decl.atInstruction pc (successState c pc held input op)
  return (yes,next) :: rest

@[csimp] private theorem emit_singleExit : emit = singleExit := by
  funext c pc input rest
  cases input
  unfold singleExit
  simp only [pure_bind,bind_pure]
  split <;> try rfl
  rename_i op yes no step
  split <;> try rfl
  rename_i noncall
  cases certain : c.possible pc op <;> simp only [Bool.false_or,Bool.false_eq_true,↓reduceIte,pure_bind,bind_pure]
  simp only [emit,step,outcomes,successState_eq,certain,Bool.false_eq_true,↓reduceIte]
  generalize access _ _ _ _ _ = read
  generalize transfer _ _ _ _ _ = moved
  cases read <;> cases moved <;> try rfl
  split
  · exact (noncall _ _ _ _ rfl).elim
  · rfl

open Analysis.Worklist

/-- Process transient inputs while their issuer is current and finish
    terminal visits immediately. Order retained joins by reverse
    postorder, delaying headers so arrivals in a loop can merge
    before the next iteration. -/
def priority (c : Config) (e : Edge) : Nat :=
  if !retains c e.1 || (c.code[e.1]! matches .ret _ | .fault) then 0
  else c.order.get[e.1]?.getD e.1 + 1

abbrev arrange (c : Config) := Ordered.prepend (priority c)

theorem arrange_perm (c : Config) (xs ys : List Edge) : (arrange c xs ys).Perm (xs ++ ys) :=
  Ordered.prepend_perm ..

def expand (c : Config) (summary : Summary α) : Ordered.Expand Edge (Tables α) :=
  fun (pc,incoming) (seen,snapshots) => do
    let some joined ← enter c pc seen[pc]! incoming | return ([],seen,snapshots)
    let seen := if retains c pc then seen.set! pc (some joined.live) else seen
    let current := promote c c.code[pc]! joined
    let rows := snapshots.set! pc (some (summary pc current.live current.occupancy current.cleanup))
    let more ← emit c pc current []
    return (more,seen,rows)

def visit (c : Config) (summary : Summary α) :=
  Ordered.visit (priority c) (expand c summary)

/-- A successful visit either leaves the tables untouched or emits
    successors of the promoted state. The input table records the
    join before retirement and the observation records it afterwards. -/
theorem visit_iff (c : Config) (summary : Summary α) (pc : Nat) (incoming : Payload) (rest : List Edge)
    (seen : Array (Option Live)) (snapshots : Array (Option α)) (pending : List Edge) (out : Tables α) :
    visit c summary (pc,incoming) rest (seen,snapshots) = .ok (pending,out) ↔
      (enter c pc seen[pc]! incoming = .ok none ∧ rest = pending ∧ (seen,snapshots) = out) ∨
      ∃ joined, enter c pc seen[pc]! incoming = .ok (some joined) ∧
        let current := promote c c.code[pc]! joined
        (∃ more, emit c pc current [] = .ok more ∧ arrange c more rest = pending) ∧
          (if retains c pc then seen.set! pc (some joined.live) else seen,
            snapshots.set! pc (some (summary pc current.live current.occupancy current.cleanup))) = out := by
  unfold visit Ordered.visit expand
  cases h : enter c pc seen[pc]! incoming with
  | error _ => simp [h,bind,Except.bind]
  | ok value =>
    cases value with
    | none => simp [Ordered.prepend,h,bind,Except.bind,pure,Except.pure]
    | some joined =>
      cases e : emit c pc (promote c c.code[pc]! joined) [] <;>
        simp [arrange,h,e,bind,Except.bind,pure,Except.pure]

def walkStates (p : Program) (d : Proc) (code : Array Instr) (withoutErr : Std.HashSet String)
    (plan : CallFrame.Plan) (summary : Summary α) (materialize : Bool) : Result (Tables α) := do
  let slots := d.slots.toArray
  let entry ← slots.mapM (entrySlot d)
  let c := setup p d code slots withoutErr plan materialize
  Ordered.run (priority c) (initial c entry) (empty code.size) (expand c summary)

theorem dispatch_eq (c : Config) (summary : Summary α) (first) (state) :
    Ordered.run (priority c) first state (expand c summary) =
    Analysis.Worklist.run [first] state (visit c summary) := Ordered.run_eq _

/-- A successful source pass gives the exact initial inputs and a
    derivation of every popped edge, in order. Both the memoized
    inputs and the snapshots are those returned by the visitor. -/
theorem walkStates_iff :
    walkStates p d code quiet plan summary materialize = .ok out ↔
    let slots := d.slots.toArray
    let c := setup p d code slots quiet plan materialize
    ∃ entry history, slots.mapM (entrySlot d) = .ok entry ∧
      Analysis.Worklist.Run (visit c summary) [initial c entry] (empty code.size) history (.ok out) := by
  unfold walkStates
  cases h : d.slots.toArray.mapM (entrySlot d) <;>
    simp [h,bind,Except.bind,dispatch_eq,Analysis.Worklist.accepts_iff]

end Check.Flow

def Check.flowStates (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) (plan : CallFrame.Plan := {}) : Result (Array (Option Live)) := do
  return (← Flow.walkStates p d code withoutErr plan (fun _ _ _ _ => ()) true).1

def Check.flow (p : Program) (d : Proc) (code : Array Instr)
    (withoutErr : Std.HashSet String := {}) (plan : CallFrame.Plan := {}) : Result Flow.Report := do
  let capture := Flow.capture d.args.length code (Flow.conditions d)
  let (_,snapshot) ← Flow.walkStates p d code withoutErr plan capture false
  return Flow.report d snapshot

/-- Recover the exact worklist result whose summaries supply the output masks. -/
theorem Check.flow_iff :
    flow p d code quiet plan = .ok report ↔
      ∃ rows, Flow.walkStates p d code quiet plan (Flow.capture d.args.length code (Flow.conditions d)) false =
        .ok rows ∧ Flow.report d rows.2 = report := by
  unfold flow
  cases eq : Flow.walkStates p d code quiet plan (Flow.capture d.args.length code (Flow.conditions d)) false <;>
    simp [eq,bind,Except.bind,pure,Except.pure]

end Vive.Core
