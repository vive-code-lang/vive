import Vive.Cleanup

open Vive.Cleanup

private def cCleanup (policy : Vive.Resource.Policy) (kind : String) : String :=
  match policy with
  | .auto => s!"resource_dispose(fd, {kind});"
  | .mustFinish => s!"if ({kind} == 0) return 3; resource_abort(fd, {kind});"

/-- Only mixed incoming states emit a carry assignment. -/
private def cCarry : (m : Mode) → Carry m → List String
  | .mixed, b => [if unpack .mixed b then "live = 1;" else "live = 0;"]
  | .live, _ | .dead, _ => []

private def cInterrupt (depth : Nat) (indent : String) : String :=
  indent ++ s!"if (choices[{depth}] == 2) goto cleanup;"

private def emitBody (c : Code mode) (depth : Nat) (indent : String) :
    List String :=
  match c with
  | .arrive finish carry =>
    ((if finish then ["resource_finish(fd);"] else []) ++ cCarry mode carry).map (indent ++ ·)
  | .branch l r =>
    [cInterrupt (depth + 1) indent, indent ++ s!"if (choices[{depth}] == 1) " ++ "{"] ++
    emitBody r (depth + 1) (indent ++ "  ") ++ [indent ++ "} else {"] ++
    emitBody l (depth + 1) (indent ++ "  ") ++ [indent ++ "}"]

/-- Emit the small target IR. ABI choices encode left/right/interrupt as 0/1/2.
    The array covers the chosen depth; work returns a normal/failure/cancel
    code 0/1/2. Code 3 denotes an attempted mandatory successful exit. -/
private def render (t : Lowered) (name : String) : String :=
  let header := [
    "extern void resource_finish(unsigned fd);",
    "extern void resource_dispose(unsigned fd, unsigned reason);",
    "extern void resource_abort(unsigned fd, unsigned reason);",
    "extern unsigned resource_work(unsigned result);",
    s!"unsigned {name}(unsigned fd, const unsigned char *choices, unsigned result) " ++ "{"]
  let carry := if t.mode = .mixed then ["  unsigned char live;"] else []
  let bypass := match t.mode with
    | .dead => ["  return out;"]
    | .live => []
    | .mixed => ["  if (!live) return out;"]
  String.intercalate "\n" (header ++ ["  unsigned out = 2;"] ++ carry ++ [cInterrupt 0 "  "] ++
    emitBody t.prefixCode 0 "  " ++ ["  out = resource_work(result);"] ++ bypass ++
    ["cleanup:", "  " ++ cCleanup t.policy "out", "  return out;", "}", ""])

def main : IO Unit := do
  IO.print <| render (compile .auto (.branch .keep .finish)) "cleanup_mixed"
  IO.print <| render (compile .auto (.branch .keep .keep)) "cleanup_live"
  IO.print <| render (compile .mustFinish (.branch .finish .finish)) "cleanup_dead"
