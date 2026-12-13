-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Arg
import Vive.Compiler.Correspondence.Observations
import Vive.Compiler.Correspondence.Iteration.Encoding
import Vive.Analysis.Reachable.Certify

/-! Validate the initializer, test and increment against the source command
    schedule. Reachability tracks whether the next legal operation on the
    counter is a test or an increment. A write to either reserved slot
    invalidates that fact until the next initialization. -/

namespace Vive.Compiler.Correspondence.Iteration
open Core.IR.Arg (onRegister)
open Core Reference Frame Frame.Order Analysis.Reachable

abbrev Item := Surface.Frame.RangeItem Nat

def Item.dst : Item → Nat
  | .index dst | .byte dst _ | .word dst _ => dst

def Item.op (counter : Nat) : Item → Op
  | .index dst => .set dst (.reg counter)
  | .byte dst src => .byteLoad dst src (.reg counter) .u8
  | .word dst src => .load dst src (.reg counter)

/-- Choose what counts as delivery during a visit. A counted source
    exposes the counter at entry. A framed binder or designated call
    can receive its item later in the iteration. -/
inductive Delivery where
  | counter
  | item (source : Item)
  | row (source : Row)
  | call (worker : String)
  deriving Repr

def Delivery.watches (worker : Option String) : Delivery → Bool
  | .call name => worker == some name
  | _ => false

@[simp] theorem Delivery.watches_none (d : Delivery) : d.watches none = false := by
  cases d <;> rfl

def targetOp : Op → Option String
  | .call name .. => some name
  | _ => none

def targetEvent : Event → Option String
  | .declined call | .returned call .. => some call.name
  | _ => none

structure Range where
  first : Arg
  limit : Nat
  index : Nat
  test : Nat
  body : Nat
  advance : Nat
  stop : Nat
  delivery : Delivery
  inclusive : Bool
  deriving Repr

/-- The mathematical end can be 2^64. The code compares the original
    words and leaves on the last visit before incrementing the cursor. -/
def endAt (inclusive : Bool) (upper : UInt64) : Nat :=
  if inclusive then upper.toNat + 1 else upper.toNat

def Range.lastTest (r : Range) (pc : Nat) := r.inclusive && pc+1 == r.advance

def Range.item (r : Range) : Option Item :=
  match r.delivery with
  | .item it => some it
  | _ => none

def Range.row (r : Range) : Option Row :=
  match r.delivery with
  | .row row => some row
  | _ => none

def Range.delayed (r : Range) := !(r.delivery matches .counter)

def Range.seed (r : Range) := r.test - 1

/-- Extra local transfers in the order proof handle record fields and loans.
    Neither the counter nor its captured limit may be one of their destinations. -/
def privateSlot (s : Script) (i : Nat) :=
  s.products.products.all (fun p => i != p.parent && !p.fields.contains i) &&
  !transfer s (.endLoans [i]) &&
  s.forms.all fun stmt => match stmt with
    | .effect (.lendOctets _ src) _ | .effect (.object (.lend _ src ..)) _ => src != i
    | _ => true

def Range.reserved (r : Range) (s : Script) (size : Nat) : Prop :=
  r.index < size ∧ r.index ≠ r.limit ∧
  r.seed < r.test ∧ r.test < r.body ∧ r.body ≤ r.advance ∧ r.advance + 1 < r.stop ∧
  (∀ item ∈ r.item.toList, item.dst < size ∧ r.body < r.advance) ∧
  privateSlot s r.index ∧ privateSlot s r.limit

instance : Decidable (Range.reserved r s size) := by unfold Range.reserved; infer_instance

def Range.stable (r : Range) (op : Op) := Homes.stable op r.index && Homes.stable op r.limit

/-- Lexical table names identify their declarations. Calls in a
    specialized worker use the symbol assigned to that closed instance. -/
def Literal.symbol (l : Literal) (named : Selection.Names) :=
  (Selection.symbolOf named ⟨l.name,[]⟩).getD l.name

def Range.rows (r : Range) (s : Order.Program) (size : Nat) : Prop :=
  ∀ row ∈ r.row.toList, row.issued s.script.literals ∧
    row.offsets.matchesWorker s.graph (row.offsets.symbol s.context.named) ∧
    row.payload.matchesWorker s.graph (row.payload.symbol s.context.named) ∧
    row.offsets.words.size < 2^64 ∧ 3 ≤ r.seed ∧ r.body+1 < r.advance ∧
    r.limit < size ∧ row.dst < size ∧
    row.dst ≠ r.index ∧ row.dst ≠ r.limit ∧
    r.first ≠ .reg r.index ∧ r.first ≠ .reg r.limit ∧
    privateSlot s.script row.dst ∧ onRegister (privateSlot s.script) r.first ∧ r.inclusive = false

instance : Decidable (Range.rows r s size) := by unfold Range.rows; infer_instance

/-- The two offset lookups prepare a row. The payload lookup
    follows a successful guard and its operand preparation. -/
inductive RowPhase where
  | lower | successor | upper | fetch
  deriving DecidableEq, Hashable, Repr

/-- Only a successful test enters the body. A fallthrough or continue
    must run the increment before the test is ready again. -/
inductive Phase where
  | outside | ready | binding | running | advancing | row (pending : RowPhase)
  deriving DecidableEq, Hashable, Repr

instance : BEq Phase := instBEqOfDecidableEq

def Range.stableAt (r : Range) (op : Op) (phase : Phase) : Bool :=
  r.stable op && match phase with
  | .row _ => r.row.all (fun row => onRegister (Homes.stable op) r.first && Homes.stable op row.dst)
  | _ => true

inductive RowPoint where
  | start | lower | successor | upper | copy | fetch

def Range.pointAt (r : Range) (pc : Nat) : Option RowPoint := do
  if pc+3 = r.seed then return .start
  if pc+2 = r.seed then return .lower
  if pc+1 = r.seed then return .successor
  if pc = r.seed then return .upper
  if pc = r.body then return .copy
  if pc = r.body+1 then return .fetch
  none

def Range.rowAt (r : Range) (pc : Nat) : Option (Row × RowPoint) := do
  return (← r.row,← r.pointAt pc)

def RowPoint.op (r : Range) (row : Row) (named : Selection.Names) : RowPoint → Op
  | .start => .set r.index r.first
  | .lower => .call (row.offsets.symbol named) [] [r.index] []
  | .successor => .bin .add r.limit r.first (.lit 1)
  | .upper => .call (row.offsets.symbol named) [] [r.limit] []
  | .copy => .set row.dst (.reg r.index)
  | .fetch => .call (row.payload.symbol named) [] [row.dst] []

def RowPoint.entered (phase : Phase) : RowPoint → Bool
  | .start => true
  | .lower => phase == .row .lower
  | .successor => phase == .row .successor
  | .upper => phase == .row .upper
  | .copy => phase == .binding
  | .fetch => phase == .row .fetch

def RowPoint.after (ok : Bool) : RowPoint → Phase
  | .start => .row .lower
  | .lower => if ok then .row .successor else .outside
  | .successor => .row .upper
  | .upper => if ok then .ready else .outside
  | .copy => .row .fetch
  | .fetch => if ok then .running else .outside

def Range.directAfter (r : Range) (pc : Nat) (op : Op) (ok : Bool) (phase : Phase) : Phase :=
  if pc = r.seed then .ready
  else if pc = r.test then if ok then (if r.delayed then .binding else .running) else .outside
  else if pc = r.advance then .ready
  else if r.lastTest pc then if ok then .advancing else .outside
  else if pc = r.body ∧ r.item.isSome then if ok then .running else .outside
  else if r.stableAt op phase then phase else .outside

def Range.normalAfter (r : Range) (pc : Nat) (op : Op) (ok : Bool) (phase : Phase) :=
  match r.rowAt pc with
  | some (_,point) => point.after ok
  | none => r.directAfter pc op ok phase

def Range.after (r : Range) (pc : Nat) (op : Op) (ok : Bool) (phase : Phase) :=
  if r.delivery.watches (targetOp op) then if ok then Phase.running else .outside
  else r.normalAfter pc op ok phase

def Range.binding (r : Range) (s : Order.Program) (phase : Phase) : Prop :=
  ∀ item ∈ r.item.toList, phase = .binding ∧ r.stable (item.op r.index) ∧
    (s.read r.body).bind (fun instr => match instr with | .step op .. => some op | _ => none) = some (item.op r.index)

instance : Decidable (Range.binding r s phase) := by unfold Range.binding; infer_instance

def Range.directControl (r : Range) (s : Order.Program) (pc : Nat) (phase : Phase) : Prop :=
  if pc = r.seed then
    s.read pc = some (.step (.set r.index r.first) r.test r.test)
  else if pc = r.test then
    phase = .ready ∧ s.read pc = some (.step (.cmp (if r.inclusive then .le else .lt) (.reg r.index) (.reg r.limit)) r.body r.stop)
  else if pc = r.advance then
    phase = (if r.inclusive then .advancing else .running) ∧
      s.read pc = some (.step (.bin .add r.index (.reg r.index) (.lit 1)) (pc+1) (pc+1))
  else if r.lastTest pc then
    phase = .running ∧ s.read pc = some (.step (.cmp .lt (.reg r.index) (.reg r.limit)) r.advance r.stop)
  else if pc = r.body then r.binding s phase
  else if pc = r.advance+1 then phase = .ready ∧ s.read pc = some (.jump r.test)
  else True

-- The default decision for an if-expression computes both branches.
-- Inline it here so a PC compares only the instruction for its label.
@[macro_inline] private def decideLabel {c t e : Prop} [d : Decidable c] [y : Decidable t] [n : Decidable e] :
    Decidable (if c then t else e) :=
  match d with
  | isTrue _ => y
  | isFalse _ => n

attribute [local instance] decideLabel in
instance : Decidable (Range.directControl r s pc phase) := by unfold Range.directControl; infer_instance

def instructionOp : Instr → Option Op
  | .step op .. => some op
  | _ => none

def Range.normalControl (r : Range) (s : Order.Program) (pc : Nat) (phase : Phase) : Prop :=
  match r.rowAt pc with
  | some (row,point) => point.entered phase ∧ (s.read pc).bind instructionOp = some (point.op r row s.context.named)
  | none => r.directControl s pc phase

instance : Decidable (Range.normalControl r s pc phase) := by unfold Range.normalControl; split <;> infer_instance

def Range.dispatch (r : Range) (instr : Option Instr) (phase : Phase) : Bool :=
  match instr with
  | some (.step op ..) => !r.delivery.watches (targetOp op) || (phase == .binding && r.stable op)
  | _ => true

def Range.control (r : Range) (s : Order.Program) (pc : Nat) (phase : Phase) : Prop :=
  r.normalControl s pc phase ∧ r.dispatch (s.read pc) phase

instance : Decidable (Range.control r s pc phase) := by unfold Range.control; infer_instance

def Range.at (r : Range) (dst : Nat) (phase : Phase) := if dst = r.stop then Phase.outside else phase

def refuses (g : Checked) (op : Op) := !(op matches .set ..) && Alignment.refusal g g op

def Range.edges (r : Range) (s : Order.Program) (at_ : Nat × Phase) :
    Result (List (Nat × Phase)) := do
  let (pc,phase) := at_
  if !decide (r.control s pc phase) then throw s!"PC {pc}: count loop disagrees with its {repr phase} phase"
  match s.read pc with
  | some (.jump j) => return [(j,r.at j phase)]
  | some (.step op y n) =>
    let yes := (y,r.at y (r.after pc op true phase))
    let no := (n,r.at n (r.after pc op false phase))
    return if refuses s.graph op then [yes,no] else [yes]
  | _ => return []

abbrev Range.reached (r : Range) (s : Order.Program) (pc : Nat) (phase : Phase) :=
  Reach [(0,Phase.outside)] (r.edges s) (pc,phase)

structure Valid (r : Range) (s : Order.Program) (size : Nat) : Prop where
  reserved : r.reserved s.script size
  rows : r.rows s size
  control : ∀ pc phase, r.reached s pc phase → r.control s pc phase

/-- The content in the declared worker is exactly the corresponding
    decoded lexical row for every key. Combine this with `rowPrefix` or
    `rowExact` to identify the delivered words with the source line. -/
theorem Valid.authoredRow (v : Valid r p width) (found : r.row = some row) :
    ∃ d rows, p.script.literals[row.payload.name]? = some d ∧ Row.decode d = .ok rows ∧
      ∀ key, row.contents key = rows[key]? :=
  Row.recovered row (v.rows row (by simp [found])).1

def certify (r : Range) (s : Order.Program) (size : Nat) : Result (PLift (Valid r s size)) := do
  if reserved : r.reserved s.script size ∧ r.rows s size then
    let transitions ← certifyFromRoots [(0,Phase.outside)] (r.edges s)
    return ⟨⟨reserved.1,reserved.2,by
      intro pc phase reached
      obtain ⟨_,ok⟩ := transitions.down reached
      by_cases h : r.control s pc phase
      · exact h
      · simp [Range.edges,h,throw,bind,Except.bind] at ok⟩⟩
  else throw "range labels, reserved slots or declared table contents disagree"

end Vive.Compiler.Correspondence.Iteration
