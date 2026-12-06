-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Optimize.PackedPredicate
import Vive.C.Statement

namespace Vive.Core.Native

open Vive.C (Statement go)

private def condition (p : PackedPredicate.Plan) (field : String) : String :=
  let value := s!"(VV_LITTLE_WORD({8*p.bytes}, {field}) & UINT64_C({p.mask}))"
  let bound := s!"UINT64_C({p.test.bound})"
  let (a,b) := if p.test.byteOnLeft then (value,bound) else (bound,value)
  let comparison := Vive.C.compare p.test.cmp a b
  (if p.test.onTrue then "(" else "!(") ++ comparison ++ ")"

private def prepare (e : Emitter) (p : PackedPredicate.Plan) : Statement :=
  Statement.text <| String.intercalate "\n" <| p.setup.map fun c =>
    s!"{e.place c.dst} = {Vive.C.binary c.op (e.arg c.left) (e.arg c.right)};"

/-- The two scalar probes can find an early match without computing a batch
    length. Clip the run to complete fields, preserving the original short-read
    edge. A matching batch restores the selected lane for any live destinations. -/
def packedPredicate (e : Emitter) (p : PackedPredicate.Plan) : Statement := Id.run do
  let n := p.bytes
  let view := e.place p.view
  let i := e.place p.cursor
  let limit := e.arg p.limit
  let setup := prepare e p
  let typ := s!"uint{8*n}_t"
  let load := fun j : String => Statement.text s!"(memcpy)(&field, data + ({j}) * {n}, sizeof field);"
  let restore := fun j : String => Statement.join "\n" [
    Statement.text s!"{i} += {j};", setup, load j,
    Statement.text s!"{e.place p.field} = VV_LITTLE_WORD({8*n}, field);",
    Statement.text s!"{e.place p.masked} = {e.place p.field} & UINT64_C({p.mask});"]
  let probe := fun j : String => Statement.join "\n" [
    load j, Statement.text ("if (" ++ condition p "field" ++ ") {"), restore j, go p.found, "}"]
  let start : List Statement := [
    Statement.text ("\n#if defined(VV_LITTLE_WORD) && " ++ Target.speed),
    Statement.text s!"if ({i} < {limit}) " ++ "{", setup,
    Statement.text s!"const uint64_t offset = {e.arg p.offset};",
    Statement.text s!"uint64_t count = {limit} - {i};",
    Statement.text s!"if (offset > {view}.len || {view}.len - offset < {n}) " ++ go p.short,
    Statement.text s!"const uint8_t *data = {view}.data + offset;",
    Statement.text s!"{typ} field;", probe "0",
    Statement.text s!"if (count > 1 && {view}.len - offset >= {n*2}) " ++ "{", probe "1", "}",
    Statement.text s!"const uint64_t available = ({view}.len - offset) / {n};",
    "if (count > available) count = available;",
    "uint64_t pos = 0;"]
  let lanes := toString p.lanes
  let test := condition p "group[k]"
  let grouped : List Statement := [
    Statement.text ("while (count - pos >= " ++ lanes ++ ") {"),
    Statement.text s!"  {typ} group[{lanes}]; (memcpy)(group, data + pos * {n}, sizeof group);",
    Statement.text s!"  {typ} any = 0;",
    Statement.text s!"  for (unsigned k = 0; k < {lanes}; ++k) any |= {test};",
    "  if (any) {",
    "    unsigned k = 0;",
    Statement.text s!"    while (k < {p.lanes - 1} && !({test})) ++k;",
    restore "pos+k", go p.found, "  }",
    Statement.text s!"  pos += {lanes};", "}"]
  let tail : List Statement := [
    "if (pos < 2) pos = 2;",
    "for (; pos < count; ++pos) {", probe "pos", "}",
    restore "count-1", Statement.text s!"++{i};",
    Statement.text s!"if ({i} < {limit}) " ++ "{", setup, go p.short, "}", go p.finish,
    "}\n#endif\n"]
  return Statement.join "\n" (start ++ grouped ++ tail)

end Vive.Core.Native
