import Vive.Compiler.Load
import ExchangeHistory
import SiblingOrder
import Vive.Core.Check
import Vive.Frontend

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine TypedSplit.MachineWorker

private def ticket (id : Nat) : Value := .record [.word 7, .owner id #[7,7]]
private def ticketId : Value → Option Nat
  | .record [.word 7, .owner id bytes] => if bytes == #[7,7] then some id else none
  | _ => none

private def cases : List (UInt64 × UInt64 × UInt64 × Nat × Bool × List Nat) := [
  (0,2,1,0,true,[1,5,3,4,2,6]), (2,2,2,1,false,[1,5,3,4,2,6]),
  (2,2,0,1,true,[1,5,6,4,2,3]), (0,2,18446744073709551615,1,false,[1,5,6,4,2,3]),
  (2,2,1,0,true,[1,5,6,2,4,3]), (0,2,1,0,true,[1,4,6,2,5,3]),
  (4,0,0,1,false,[1,4,6,2,5,3]), (2,2,0,1,true,[1,4,3,2,5,6])]

private abbrev Request := UInt64 × UInt64 × UInt64

private def exchange (p : Checked) (worker : CheckedProc) (cells : Array Value)
    (request : Request) (offered : Value) (mem : Memory) : IO (Bool × Array Value × Value × Memory) := do
  let (first,count,index) := request
  let (stop,next) ← IO.ofExcept (exec p {denyAttempt := some 7} 8
    (frame worker (arguments 4 cells first count index offered)) [] mem)
  let .returned ok regs := stop | throw (IO.userError "unexpected machine fault")
  let some (.buffer 4 changed) := regs[0]! | throw (IO.userError "missing backing")
  let some displaced := regs[4]! | throw (IO.userError "missing replacement")
  unless next.attempts == 7 && next.owners == 6 && next.held == 16 && next.released.isEmpty &&
      next.hostReleased.isEmpty && next.regions.isEmpty do throw (IO.userError "allocator state changed")
  return (ok, changed, displaced, next)

private def schedule (p : Checked) (worker : CheckedProc) (left right : Request)
    (reversed : Bool) (stopOnRefusal := false) : IO (Array (Option Bool) × List Nat) := do
  let mut cells := #[ticket 1, ticket 2, ticket 3, ticket 4]
  let mut offered := #[ticket 5, ticket 6]
  let mut mem : Memory := {attempts := 7, owners := 6, held := 16}
  let mut statuses : Array (Option Bool) := #[none, none]
  for slot in (if reversed then [1,0] else [0,1]) do
    let (ok,changed,displaced,next) ← exchange p worker cells (if slot == 0 then left else right) offered[slot]! mem
    cells := changed; offered := offered.set! slot displaced; mem := next
    statuses := statuses.set! slot (some ok)
    if stopOnRefusal && !ok then break
  let some ids := (cells.toList ++ offered.toList).mapM ticketId | throw (IO.userError "lost owner identity")
  return (statuses, ids)

private def checkSchedules (p : Checked) (worker : CheckedProc) : IO Unit := do
  let separated : List (Request × Request × Bool × Bool × List Nat) := [
    ((0,2,1),(2,2,0),true,true,[1,5,6,4,2,3]),
    ((0,1,1),(1,3,1),false,true,[1,2,6,4,5,3]),
    ((0,3,2),(3,1,1),true,false,[1,2,5,4,3,6]),
    ((0,2,18446744073709551615),(2,2,18446744073709551615),false,false,[1,2,3,4,5,6]),
    ((0,0,0),(0,4,0),false,true,[6,2,3,4,5,1]),
    ((0,4,3),(4,0,0),true,false,[1,2,3,5,4,6]),
    ((1,1,0),(3,1,0),true,true,[1,5,3,6,2,4])]
  for (left,right,l,r,want) in separated do
    for reversed in [false,true] do
      let got ← schedule p worker left right reversed
      unless got == (#[some l, some r],want) do throw (IO.userError s!"disjoint {reversed}: {got}")
      IO.println s!"disjoint {left} {right} reversed={reversed} {got}"
  for reversed in [false,true] do
    let overlap ← schedule p worker (0,1,0) (0,1,0) reversed
    let expected := if reversed then [5,2,3,4,6,1] else [6,2,3,4,1,5]
    unless overlap == (#[some true, some true],expected) do throw (IO.userError s!"overlap: {overlap}")
    let stopped ← schedule p worker (0,1,1) (1,3,1) reversed true
    let want : Array (Option Bool) × List Nat := if reversed then
      (#[some false,some true],[1,2,6,4,5,3]) else (#[some false,none],[1,2,3,4,5,6])
    unless stopped == want do throw (IO.userError s!"short circuit: {stopped}")
    IO.println s!"overlap reversed={reversed} {overlap}"
    IO.println s!"short circuit reversed={reversed} {stopped}"

def main (files : List String) : IO UInt32 := do
  for file in files do
    let p ← Vive.Compiler.load file
    let [worker] := p.procs.filter (fun d => d.decl.origin == "<mutslice>")
      | throw (IO.userError "expected one generated exchange worker")
    let some ⟨_⟩ := inspect worker.code.toList | throw (IO.userError (reprStr worker.code))
    unless worker.decl.args.length == 5 && decide (Vive.Core.Reference.VacantLocals worker 1) do
      throw (IO.userError "unexpected exchange frame")
    let mut cells := #[ticket 1, ticket 2, ticket 3, ticket 4]
    let mut offered := #[ticket 5, ticket 6]
    let mut mem : Memory := { attempts := 7, owners := 6, held := 16 }
    for (first,count,index,slot,want,ids) in cases do
      let (ok,changed,displaced,next) ← exchange p worker cells (first,count,index) offered[slot]! mem
      cells := changed; offered := offered.set! slot displaced; mem := next
      let observed := (cells.toList ++ offered.toList).mapM ticketId
      unless ok == want && observed == some ids do
        throw (IO.userError s!"unexpected custody {ok} {observed}")
      IO.println s!"{file} {first} {count} {index} {slot} {ok} {ids}"
    checkSchedules p worker
  return 0
