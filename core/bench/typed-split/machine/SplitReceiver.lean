import Vive.Compiler.Load
import SplitWrapper
import Vive.Core.Check
import Vive.Frontend

open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine TypedSplit.SplitWrapper

#print axioms TypedSplit.SplitWrapper.refuses
#print axioms TypedSplit.SplitWrapper.enters
#print axioms TypedSplit.SplitWrapper.forwards
#print axioms TypedSplit.SplitWrapper.returns
#print axioms TypedSplit.SplitWrapper.returnsForwarded
#print axioms TypedSplit.SplitWrapper.cut_retained
#print axioms TypedSplit.SplitWrapper.returns_checked_cut

private def asWord : Value → Option UInt64 | .word x => some x | _ => none

private structure ExitCase where
  cut : UInt64 := 1
  li : UInt64 := 0
  ri : UInt64 := 0
  order : UInt64 := 0
  ok : Bool := true
  outcome : UInt64 := 0
  cells : Array UInt64
  first : UInt64
  second : UInt64

private def observeExits (p : Checked) (wrapper : CheckedProc) (reversed : Bool) : IO Unit := do
  let original : Array UInt64 := #[11,22,33,44]
  let (left,right) := if reversed then (1,0) else (0,1)
  let leftResident := original[left]!
  let rightResident := original[right]!
  let cases : List ExitCase := [
    {cells := (original.set! left 101).set! right 202, first := leftResident, second := rightResident},
    {ri := 3, ok := false, outcome := 3, cells := original.set! left 101, first := leftResident, second := 202},
    {li := 3, order := 1, ok := false, outcome := 2, cells := original.set! right 202, first := 101, second := rightResident},
    {cut := 5, ok := false, outcome := 91, cells := original, first := 101, second := 202},
    {li := 1, ok := reversed, outcome := if reversed then 0 else 2,
     cells := if reversed then (original.set! 2 101).set! 0 202 else original,
     first := if reversed then 33 else 101, second := if reversed then 11 else 202}]
  for row in cases do
    let args := inputs 4 (original.map Value.word) row.cut ⟨row.li,row.ri,.word 101,.word 202,row.order,91⟩
    let (stop,mem) ← IO.ofExcept (exec p {} 256 (frame wrapper args) [] {attempts := 1, held := 4})
    let .returned ok slots := stop | throw (IO.userError "unexpected callback fault")
    let some (.buffer 4 backing) := slots[0]! | throw (IO.userError "callback did not return the backing")
    let operands := (slots.extract 1 8).toList.mapM (fun slot => slot.bind asWord)
    unless ok == row.ok && backing.toList.mapM asWord == some row.cells.toList &&
        operands == some [row.cut,row.li,row.ri,row.first,row.second,row.order,row.outcome] &&
        mem.attempts == 1 && mem.held == 4 && mem.owners == 0 && mem.released.isEmpty &&
        mem.hostReleased.isEmpty && mem.regions.isEmpty do
      throw (IO.userError s!"unexpected return for {reversed}/{row.cut}/{row.li}/{row.ri}/{row.order}")
    IO.println s!"reversed={reversed} cut={row.cut} li={row.li} ri={row.ri} order={row.order} ok={ok} cells={row.cells} first={row.first} second={row.second} outcome={row.outcome}"

private def inspectFile (path : String) (reversed : Bool) : IO Unit := do
  let p ← Vive.Compiler.load path
  let entry ← IO.ofExcept (findProc p "edit_forwarded_halves")
  let entryOp : Option Instr := entry.code[1]?
  let name ← match entryOp with
    | some (IR.Instruction.step (Op.call name _ [0,1,2,3,4,5,6,7] []) 2 2) => pure name
    | _ => throw (IO.userError "outer split entry differs")
  let wrapper ← IO.ofExcept (findProc p name)
  let some bound := inspectWrapper wrapper.code.toList | throw (IO.userError (reprStr wrapper.code))
  let forwarder ← IO.ofExcept (findProc p bound.target.name)
  let some next := inspectForward reversed forwarder.code.toList | throw (IO.userError (reprStr forwarder.code))
  let callback ← IO.ofExcept (findProc p next.target.name)
  unless wrapper.decl.args.length == 8 && decide (Vive.Core.Reference.VacantLocals wrapper 3) &&
      forwarder.decl.args.length == 11 && forwarder.decl.locals.isEmpty &&
      wrapper.decl.isPrivate && forwarder.decl.isPrivate && callback.decl.isPrivate &&
      forwarder.decl.foreignSymbol.isNone && callback.decl.foreignSymbol.isNone do
    throw (IO.userError "callback or frame layout differs")
  unless ScalarInputs.preserves p forwarder 2 && ScalarInputs.preserves p forwarder 3 do
    throw (IO.userError "the generated repeated cut did not receive both scalar certificates")
  IO.println s!"reversed={reversed}: left count and right start retain the caller cut at every checked history visit"
  observeExits p wrapper reversed
  IO.println s!"reversed={reversed}: {p.procs.length} checked procedures, {wrapper.decl.name} -> {forwarder.decl.name} -> {callback.decl.name}; seven wrapper and three forwarding instructions bound"

def main (args : List String) : IO UInt32 := do
  let [direct, reversed] := args | throw (IO.userError "expected direct and reversed source paths")
  inspectFile direct false
  inspectFile reversed true
  return 0
