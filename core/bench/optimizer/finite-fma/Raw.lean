-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Native
import Vive.Values.Run

open Vive.Values

/-- This direct worker caller deliberately supplies overlapping read/write
    descriptors. It supplies the FP environment but no ingress separation. -/
def main (args : List String) : IO Unit := do
  let [path,symbol] := args | throw (IO.userError "expected a source and symbol")
  let checked ← IO.ofExcept (check (← readProgram path))
  let p ← IO.ofExcept (lowerKeys checked "repeat_rows")
  let names := p.procs.map (·.decl.name)
  let layout ← IO.ofExcept (Native.Layout.make p (p.procs.flatMap (·.decl.slots.map (·.ty))))
  let lowering ← IO.ofExcept (Native.Lowering.atLayout p layout (Native.inputPlan p) {} false true false)
  let sections ← IO.ofExcept lowering.definitions
  let target := Native.procName layout.namePrefix names "repeat_rows"
  let wrapper := String.intercalate "\n" [
    s!"bool {symbol}(const uint8_t *x, size_t xn, const uint8_t *y, size_t yn, uint8_t *s, size_t sn,",
    "    uint64_t repeats, uint64_t a, uint64_t b, uint64_t groups, uint64_t *done) {",
    "  vv_bytes xs = {x, xn}, ys = {y, yn}; vv_mutbytes state = {s, sn};",
    s!"  return {target}(xs, ys, state, repeats, a, b, groups, done);", "}"]
  IO.print (String.intercalate "\n\n" (["#include \"values.h\"\n#include \"ieee.h\""] ++ sections ++ [wrapper]))
