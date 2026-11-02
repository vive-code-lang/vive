-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Native
import Vive.Core.Run

open Vive.Core

/-- This direct worker caller deliberately supplies overlapping read/write
    descriptors. It supplies the FP environment but no ingress separation. -/
def main (args : List String) : IO Unit := do
  let [path,symbol] := args | throw (IO.userError "expected a source and symbol")
  let checked ← Vive.Compiler.load path
  let p ← IO.ofExcept (lowerKeys checked "repeat_rows")
  let lowering ← IO.ofExcept (Native.Lowering.prepare p "repeat_rows" "vv_" false)
  let names := lowering.names
  let layout := lowering.layout
  let sections ← IO.ofExcept lowering.definitions
  let target := Native.procName layout.namePrefix names "repeat_rows"
  let wrapper := String.intercalate "\n" [
    s!"bool {symbol}(const uint8_t *x, size_t xn, const uint8_t *y, size_t yn, uint8_t *s, size_t sn,",
    "    uint64_t repeats, uint64_t a, uint64_t b, uint64_t groups, uint64_t *done) {",
    "  vv_bytes xs = {x, xn}, ys = {y, yn}; vv_mutbytes state = {s, sn};",
    s!"  return {target}(xs, ys, state, repeats, a, b, groups, done);", "}"]
  IO.print (String.intercalate "\n\n" (["#include \"vive_core.h\"\n#include \"ieee.h\""] ++ sections ++ [wrapper]))
