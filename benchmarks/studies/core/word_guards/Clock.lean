import Vive.Compiler.Load
import Vive.Core.Optimize.Pipeline

open Vive.Core

@[noinline] private def measureBounds (p : CheckedProc) (force : Bool) : Nat := Id.run do
  let bounds := StoredWord.analyze p force
  let mut proved := 0
  for pc in [:p.code.size] do
    if let .step (.cmp cmp x y) .. := p.code[pc]! then
      if (bounds.comparison? pc cmp x y).isSome then proved := proved + 1
  return proved

def main (args : List String) : IO Unit := do
  let [path,name,mode,count] := args | throw (IO.userError "expected FILE PROCEDURE normal|forced ROUNDS")
  let some rounds := count.toNat? | throw (IO.userError count)
  let graph ← Vive.Compiler.load path
  let plan ← IO.ofExcept (Optimizer.run graph name)
  let some w := plan.procedures.find? (·.proc.decl.name == name) | throw (IO.userError name)
  let proc ← IO.mkRef w.proc
  let mut witness := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do witness := witness + measureBounds (← proc.get) (mode == "forced")
  IO.println s!"{(← IO.monoNanosNow) - start} {witness / rounds}"
