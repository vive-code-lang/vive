import Vive.Values.Check
import Vive.Values.WordNarrow
open Vive.Values

@[noinline] private def score (p : Checked) (proc : CheckedProc) :=
  (WordNarrow.select p proc).length

def main (args : List String) : IO Unit := do
  let [path,name,loops] := args | throw (IO.userError "PATH PROC ROUNDS")
  let some rounds := loops.toNat? | throw (IO.userError loops)
  let p ← IO.ofExcept (check (← readProgram path))
  let some proc := p.procs.find? (·.decl.name == name) | throw (IO.userError name)
  let inputs ← IO.mkRef (p,proc)
  let mut count := 0
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    let (program,worker) ← inputs.get
    count := count + score program worker
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{elapsed} {count} {rounds} {proc.code.size} {proc.decl.locals.length}"
