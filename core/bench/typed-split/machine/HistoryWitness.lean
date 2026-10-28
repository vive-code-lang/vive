import ExchangeHistory
import Vive.Values.Check
import Vive.Values.Syntax

open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine TypedSplit.MachineWorker

private def ticket (id : Nat) : Value := .record [.word 7, .owner id #[7,7]]
private def ticketId : Value → Option Nat
  | .record [.word 7, .owner id bytes] => if bytes == #[7,7] then some id else none
  | _ => none

private def cases : List (UInt64 × UInt64 × UInt64 × Nat × Bool × List Nat) := [
  (0,2,1,0,true,[1,5,3,4,2,6]), (2,2,2,1,false,[1,5,3,4,2,6]),
  (2,2,0,1,true,[1,5,6,4,2,3]), (0,2,18446744073709551615,1,false,[1,5,6,4,2,3]),
  (2,2,1,0,true,[1,5,6,2,4,3]), (0,2,1,0,true,[1,4,6,2,5,3]),
  (4,0,0,1,false,[1,4,6,2,5,3]), (2,2,0,1,true,[1,4,3,2,5,6])]

def main (files : List String) : IO UInt32 := do
  for file in files do
    let p ← IO.ofExcept (check (← readProgram file))
    let [worker] := p.procs.filter (fun d => d.decl.origin == "<mutslice>")
      | throw (IO.userError "expected one generated exchange worker")
    let some ⟨_⟩ := inspect worker.code.toList | throw (IO.userError (reprStr worker.code))
    unless worker.decl.args.length == 5 && worker.decl.locals.length == 1 do
      throw (IO.userError "unexpected exchange frame")
    let mut cells := #[ticket 1, ticket 2, ticket 3, ticket 4]
    let mut offered := #[ticket 5, ticket 6]
    let mut mem : Memory := { attempts := 7, owners := 6, held := 16 }
    for (first,count,index,slot,want,ids) in cases do
      let (stop,next) ← IO.ofExcept (exec p {denyAttempt := some 7} 8
        (frame worker (arguments 4 cells first count index offered[slot]!)) [] mem)
      let .returned ok regs := stop | throw (IO.userError "unexpected machine fault")
      let some (.buffer 4 changed) := regs[0]! | throw (IO.userError "missing backing")
      let some displaced := regs[4]! | throw (IO.userError "missing replacement")
      cells := changed; offered := offered.set! slot displaced; mem := next
      let observed := (cells.toList ++ offered.toList).mapM ticketId
      unless ok == want && observed == some ids && mem.attempts == 7 && mem.owners == 6 &&
          mem.held == 16 && mem.released.isEmpty && mem.hostReleased.isEmpty && mem.regions.isEmpty do
        throw (IO.userError s!"unexpected custody {ok} {observed}")
      IO.println s!"{file} {first} {count} {index} {slot} {ok} {ids}"
  return 0
