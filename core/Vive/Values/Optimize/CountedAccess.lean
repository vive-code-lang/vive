import Vive.Values.Optimize.FixedGroups
import Vive.Values.Optimize.IndexedRows
import Vive.Values.StoredWordPlan

namespace Vive.Values.CountedAccess

inductive Need where
  | extent (view bytes : Nat)
  | cursor (view index stride : Nat)
  deriving BEq

/-- Each selected field has either a global word bound or a checked lap whose
    phase and field width fit entirely within one stride. -/
inductive Coverage (p : CheckedProc) (ranges : StoredWord.Plan p) (head finish pc : Nat)
    (index : Arg) (layout : ByteLayout) where
  | fixed (cap : Nat) (known : ranges.upper? pc index = some cap)
  | strided (slot : Nat) (atSlot : index = .reg slot) (lap : FixedGroups.Lap p head finish slot)
      (phase : Nat) (atPC : (lap.phases[pc]?).join = some phase) (fieldFits : phase + layout.bytes ≤ lap.stride)

structure Field (p : CheckedProc) (ranges : StoredWord.Plan p) (head finish : Nat) where
  pc : Nat
  view : Nat
  index : Arg
  layout : ByteLayout
  stable : FixedGroups.stable p head finish view = true
  coverage : Coverage p ranges head finish pc index layout

def Field.need (f : Field p ranges head finish) : Need :=
  match f.coverage with
  | .fixed cap _ => .extent f.view (cap+f.layout.bytes)
  | .strided slot _ lap .. => .cursor f.view slot lap.stride

def stableArg (p : CheckedProc) (head finish : Nat) : Arg → Bool
  | .lit _ => true
  | .reg i => FixedGroups.stable p head finish i

structure Loop (p : CheckedProc) (ranges : StoredWord.Plan p) where
  head : Nat
  finish : Nat
  exit : Nat
  control : Nat
  bound : Arg
  header : p.code[head]? = some (.step (.cmp .lt (.reg control) bound) (head+1) exit)
  nonempty : head+1 < finish
  exitAfter : finish ≤ exit
  boundFrame : stableArg p head finish bound = true
  counter : FixedGroups.Lap p head finish control
  unit : counter.stride = 1
  fields : List (Field p ranges head finish)
  rows : Option IndexedRows.Plan := none

def Loop.body (loop : Loop p ranges) := List.range' (loop.head+1) (loop.finish-(loop.head+1))

private def stride? (p : CheckedProc) (ranges : StoredWord.Plan p) (head finish pc : Nat)
    (idx : Arg) (layout : ByteLayout) : Option (Coverage p ranges head finish pc idx layout) :=
  match idx with
  | .lit _ => none
  | .reg i => do
    let lap ← FixedGroups.readLap? p head finish i
    guard (lap.stride < UInt64.size)
    match atPC : (lap.phases[pc]?).join with
    | some phase =>
      if fits : phase + layout.bytes ≤ lap.stride then return .strided i rfl lap phase atPC fits
      else none
    | none => none

private def coverage? (p : CheckedProc) (ranges : StoredWord.Plan p) (head finish pc : Nat)
    (idx : Arg) (layout : ByteLayout) : Option (Coverage p ranges head finish pc idx layout) :=
  (stride? p ranges head finish pc idx layout).orElse fun _ =>
    match bound : ranges.upper? pc idx with
    | some cap => if cap + layout.bytes < UInt64.size then some (.fixed cap bound) else none
    | none => none

/-- One computed index can amortize its extent test across the loop. Keep
    single strided or literal accesses compact. -/
private def worthwhile (fields : List (Field p ranges head finish)) : Bool :=
  match fields with
  | [] => false
  | [field] => match field.index,field.coverage with
    | .reg _,.fixed .. => true
    | _,_ => false
  | _ => true

private def ordinaryFields? (p : CheckedProc) (ranges : StoredWord.Plan p) (head first finish : Nat) :
    Option (List (Field p ranges head finish)) := do
  let mut fields := []
  for pc in [first:finish-1] do
    let .step op yes _ ← p.code[pc]? | none
    guard (yes == pc+1)
    match op with
    | .set .. | .bin .. | .select .. => pure ()
    | .call _ _ args [] =>
      -- The call keeps its source position. Stability checks include every
      -- actual that the call can write on either return.
      guard (args.all fun i => (p.decl.slots[i]?).any (·.ty == .word))
    | .byteLoad _ view idx layout | .byteStore view idx _ layout =>
      if stable : FixedGroups.stable p head finish view = true then
        let coverage ← coverage? p ranges head finish pc idx layout
        fields := ⟨pc,view,idx,layout,stable,coverage⟩ :: fields
      else return ← none
    | _ => return ← none
  guard (worthwhile fields)
  return fields.reverse

private def bodyEnd? (p : CheckedProc) (head first exit : Nat) : Option Nat := do
  if let some (.jump back) := p.code[exit-1]? then
    if back == head then return exit
  -- A refusal handler can lie between the backedge and the normal exit.
  for pc in [first:exit] do
    match ← p.code[pc]? with
    | .step _ next _ => guard (next == pc+1)
    | .jump back => if back == head then return pc+1 else return ← none
    | _ => return ← none
  none

private def at? (p : CheckedProc) (ranges : StoredWord.Plan p) (head : Nat) : Option (Loop p ranges) := do
  match edge : p.code[head]? with
  | some (.step (.cmp .lt (.reg control) bound) first exit) =>
    guard (head+3 < exit && exit ≤ p.code.size)
    let finish ← bodyEnd? p head first exit
    if shape : first = head+1 ∧ head+1 < finish ∧ finish ≤ exit ∧
        stableArg p head finish bound = true then
      let counter ← FixedGroups.readLap? p head finish control
      if unit : counter.stride = 1 then
        let (fields, rows) ← match ordinaryFields? p ranges head first finish with
          | some fields => some (fields, none)
          | none => (IndexedRows.analyze p head finish control).map (fun plan => ([], some plan))
        return ⟨head,finish,exit,control,bound,by simpa [shape.1] using edge,shape.2.1,
          shape.2.2.1,shape.2.2.2,counter,unit,fields,rows⟩
  | _ => pure ()
  none

def select (p : CheckedProc) (ranges : StoredWord.Plan p) : List (Loop p ranges) :=
  (List.range p.code.size).filterMap (at? p ranges)

end Vive.Values.CountedAccess
