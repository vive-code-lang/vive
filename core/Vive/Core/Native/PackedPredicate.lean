-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Native.Target
import Vive.Core.Optimize.PackedPredicate
import Vive.Core.Optimize.PackedPredicate.Mask
import Vive.Core.CByteIO
import Vive.C.Statement

namespace Vive.Core.Native

open Vive.C (Statement go)

private def condition (p : PackedPredicate.Plan) (decoded : String) : String := Id.run do
  -- Equality survives a byte permutation. Convert the constants at compile
  -- time and keep each lane in memory order until the winning lane is known.
  if let some eq := PackedPredicate.equality? p.test (p.mask &&& p.layout.maxValue) then
    if eq.bits ≤ p.layout.maxValue then
      let constant := fun w : UInt64 => orderedWord p.layout s!"UINT64_C({w})"
      let op := if eq.onTrue then "==" else "!="
      return s!"((field & {constant eq.mask}) {op} {constant eq.bits})"
  let value := s!"({decoded} & UINT64_C({p.mask}))"
  let bound := s!"UINT64_C({p.test.bound})"
  let (a,b) := if p.test.byteOnLeft then (value,bound) else (bound,value)
  let comparison := Vive.C.compare p.test.cmp a b
  return (if p.test.onTrue then "(" else "!(") ++ comparison ++ ")"

private def prepare (e : Emitter) (p : PackedPredicate.Plan) : Statement :=
  Statement.text <| String.intercalate "\n" <| p.setup.map fun c =>
    s!"{e.place c.dst} = {Vive.C.binary c.op (e.arg c.left) (e.arg c.right)};"

/-- The two scalar probes can find an early match without computing a batch
    length. Clip the run to complete fields, preserving the original short-read
    edge. A matching batch restores the selected lane for any live destinations. -/
def packedPredicate (e : Emitter) (p : PackedPredicate.Plan) : Statement := Id.run do
  let n := p.layout.bytes
  let decoded := orderedWord p.layout "field"
  let view := e.place p.view
  let i := e.place p.cursor
  let limit := e.arg p.limit
  let setup := prepare e p
  let typ := s!"uint{8*n}_t"
  let load := fun j : String => Statement.text s!"(memcpy)(&field, data + ({j}) * {n}, sizeof field);"
  let restore := fun j : String => Statement.join "\n" [
    Statement.text s!"{i} += {j};", setup, load j,
    Statement.text s!"{e.place p.field} = {decoded};",
    Statement.text s!"{e.place p.masked} = {e.place p.field} & UINT64_C({p.mask});"]
  let test := condition p decoded
  let probe := fun j : String => Statement.join "\n" [
    load j, Statement.text ("if (" ++ test ++ ") {"), restore j, go p.found, "}"]
  let start : List Statement := [
    Statement.text ("\n#if defined(" ++ orderMacro p.layout ++ ") && " ++ Target.speed),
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
  let lanes := p.lanes
  let any := fun (width : Nat) => Statement.join "\n" [
    Statement.text s!"  {typ} any = 0;",
    Statement.text (s!"  for (unsigned k = 0; k < {width}; ++k) " ++ "{"),
    load "pos+k", Statement.text s!"    any |= {test};", "  }"]
  -- A nonzero width records the first matching batch. Keeping this fact
  -- separate from the position lets a status-only exit omit the lane search.
  let grouped : List Statement := [
    "unsigned hit = 0;", "if (count > 2) {",
    Statement.text (s!"while (count - pos >= {lanes}) " ++ "{"),
    any lanes, Statement.text ("  if (any) { hit = " ++ toString lanes ++ "; break; }"),
    Statement.text s!"  pos += {lanes};", "}"]
  let smaller := [lanes / 2, lanes / 4, lanes / 8].map fun width => Statement.join "\n" [
    Statement.text (s!"if (!hit && count - pos >= {width}) " ++ "{"),
    any width, Statement.text s!"  if (any) hit = {width}; else pos += {width};", "}"]
  let tail : List Statement := [
    "if (!hit && pos < count) {", Statement.join "\n" smaller, "}",
    "if (hit) {",
    Statement.text (s!"  if (hit == {lanes}) " ++ "{"),
    any (lanes / 2), Statement.text s!"    if (!any) pos += {lanes / 2};",
    Statement.text s!"    hit = {lanes / 2};", "  }",
    "  for (unsigned k = 1; k < hit; ++k) {",
    load "pos", Statement.text s!"    if ({test}) break;", "    ++pos;", "  }",
    "} else {", "  if (pos < 2) pos = 2;",
    "  for (; pos < count; ++pos) {",
    load "pos", Statement.text (s!"    if ({test}) " ++ "{ hit = 1; break; }"), "  }", "}", "}",
    "if (!hit) pos = count-1;", restore "pos",
    Statement.text "if (hit) " ++ go p.found, Statement.text s!"++{i};",
    Statement.text s!"if ({i} < {limit}) " ++ "{", setup, go p.short, "}", go p.finish,
    "}\n#endif\n"]
  return Statement.join "\n" (start ++ grouped ++ tail)

end Vive.Core.Native
