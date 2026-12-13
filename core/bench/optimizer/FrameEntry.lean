-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Compiler.RowAdapter

open Vive.Compiler

def main (args : List String) : IO Unit := do
  let [path,name] := args | throw (IO.userError "usage: optimizerFrame FILE PROC")
  let p ← load path
  let q ← IO.ofExcept (p.entry name)
  let body ← IO.ofExcept (RowAdapter.unit p name "bench_frame" (name == "main"))
  let results := q.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.ty == .word && q.decl.liveOnExit true s then some (toString i) else none
  IO.println RowAdapter.header
  IO.println ("enum { BENCH_SLOTS = " ++ toString q.decl.args.length ++ " };")
  IO.println ("static const size_t bench_outputs[] = {" ++ String.intercalate ", " (if results.isEmpty then ["0"] else results) ++ "};")
  IO.println body
