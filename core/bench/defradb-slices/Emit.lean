import Vive.ScopedTraversalRust

open Vive.ScopedTraversal

def main : IO Unit := do
  let some plan := check .write | throw (IO.userError "expected a mutable slice")
  IO.print (plan.emitRust 4096)
