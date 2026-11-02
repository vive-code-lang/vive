import Vive.Compiler.Load
import Vive.Core.KeyLower

/-- List the concrete checked bodies produced by the same root specialization as export-many. -/
def main (args : List String) : IO UInt32 := do
  let file :: roots := args | throw <| IO.userError "usage: closure_overlap.lean SOURCE ROOT ..."
  let checked ← Vive.Compiler.load file
  let lower := Vive.Core.withCheckedLowering checked (fun _ prepare => prepare) true
  let mut bodies : Array String := #[]
  for root in roots do
    let specialized ← IO.ofExcept (lower root)
    for proc in specialized.procs do
      let body := reprStr (proc.decl, proc.code)
      let id := (bodies.findIdx? (· == body)).getD bodies.size
      if id == bodies.size then bodies := bodies.push body
      IO.println s!"{root}\t{proc.decl.name}\t{id}"
  return 0
