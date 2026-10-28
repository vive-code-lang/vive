import SplitWrapper
import Vive.Values.Check
import Vive.Values.Syntax

open Vive.Values Vive.Values.Reference.Machine TypedSplit.SplitWrapper

#print axioms TypedSplit.SplitWrapper.refuses
#print axioms TypedSplit.SplitWrapper.enters
#print axioms TypedSplit.SplitWrapper.forwards

private def inspectFile (path : String) (reversed : Bool) : IO Unit := do
  let p ← IO.ofExcept (check (← readProgram path))
  let entry ← IO.ofExcept (findProc p "edit_forwarded_halves")
  let entryOp : Option Instr := entry.code[1]?
  let name ← match entryOp with
    | some (Instr.step (Op.call name _ [0,1,2,3,4,5,6,7] []) 2 2) => pure name
    | _ => throw (IO.userError "outer split entry differs")
  let wrapper ← IO.ofExcept (findProc p name)
  let some bound := inspectWrapper wrapper.code.toList | throw (IO.userError (reprStr wrapper.code))
  let forwarder ← IO.ofExcept (findProc p bound.target.name)
  let some next := inspectForward reversed forwarder.code.toList | throw (IO.userError (reprStr forwarder.code))
  let callback ← IO.ofExcept (findProc p next.target.name)
  unless wrapper.decl.args.length == 8 && wrapper.decl.locals.length == 3 &&
      forwarder.decl.args.length == 11 && forwarder.decl.locals.isEmpty &&
      wrapper.decl.isPrivate && forwarder.decl.isPrivate && callback.decl.isPrivate &&
      forwarder.decl.foreignSymbol.isNone && callback.decl.foreignSymbol.isNone do
    throw (IO.userError "callback or frame layout differs")
  IO.println s!"reversed={reversed}: {p.procs.length} checked procedures, {wrapper.decl.name} -> {forwarder.decl.name} -> {callback.decl.name}; seven wrapper and three forwarding instructions bound"

def main (args : List String) : IO UInt32 := do
  let [direct, reversed] := args | throw (IO.userError "expected direct and reversed source paths")
  inspectFile direct false
  inspectFile reversed true
  return 0
