-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Operands
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.EqualFields

namespace Vive.Core.Native.Scan

inductive Kernel where
  | ascii | equal | find | rfind | finite
  deriving BEq

def Kernel.root : Kernel → String
  | .ascii => "ascii_prefix_length"
  | .equal => "byte_common_prefix"
  | .find => "byte_find"
  | .rfind => "byte_rfind"
  | .finite => "f32_view_finite"

/-- A kernel may contain multiple checked workers. Reserve their entire C namespace. -/
def Kernel.stem (k : Kernel) (m : Module) : String := Id.run do
  let foreigns := m.graph.procs.filterMap (·.decl.foreignSymbol)
  let base := m.layout.namePrefix ++ "scan_" ++ k.root ++ "_"
  for i in [:foreigns.length] do
    let stem := base ++ toString i ++ "_"
    unless foreigns.any (·.startsWith stem) do return stem
  return base ++ toString foreigns.length ++ "_"

def Kernel.symbol (k : Kernel) (m : Module) := k.stem m ++ "entry"

private def subview (data length : String) := "(vv_bytes){" ++ data ++ "," ++ length ++ "}"

private def test (e : Emitter) (t : BytePredicates.Test) : String :=
  let (a,b) := if t.byteOnLeft then ("byte",e.arg t.bound) else (e.arg t.bound,"byte")
  let c := match t.cmp with | .lt => "<" | .le => "<=" | .eq => "=="
  (if t.onTrue then "(" else "!(") ++ a ++ " " ++ c ++ " " ++ b ++ ")"

private def accepts (e : Emitter) : BytePredicates.Predicate → String
  | .atom t => test e t
  | .both t p => "(" ++ test e t ++ " && " ++ accepts e p ++ ")"
  | .either t p => "(" ++ test e t ++ " || " ++ accepts e p ++ ")"

/-- Commit the last load as well as its cursor. The original checked step
    handles the first mismatch, the exhausted view and their distinct exits. -/
def predicate (e : Emitter) (s : BytePredicates.Plan) : String := Id.run do
  let pos := e.place s.cursor
  let view := e.place s.view
  let skip := match s.predicate with
    | .atom ⟨.eq, bound, _, false⟩ =>
      let key := e.arg bound
      s!"size_t n = count; if ({key} <= UINT8_MAX) " ++ "{ " ++
        s!"if (*data == (uint8_t){key}) n=0; else " ++ "{ " ++
        s!"const uint8_t *hit = (const uint8_t *)(memchr)(data+1,(int){key},count-1); " ++
        "if (hit) n = (size_t)((uintptr_t)hit - (uintptr_t)data); } }"
    | _ => if s.predicate.isAscii && e.libraryScans then
      s!"uint64_t n = 0; {Kernel.ascii.symbol e.toModule}({subview "data" "count"}, &n);" else
      "size_t n = 0; for (; n < count; ++n) { const uint64_t byte = data[n]; if (!(" ++
        accepts e s.predicate ++ ")) break; }"
  return String.intercalate "\n" ["{",s!"uint64_t end = {e.arg s.limit};",
    s!"if (end > {view}.len) end = {view}.len;",s!"if ({pos} < end) " ++ "{",
    s!"const uint8_t *data = {view}.data + {pos}; const size_t count = (size_t)(end-{pos});",skip,
    "if (n) { " ++ s!"{e.place s.value} = data[n-1]; {pos} += n;" ++ " }","}","}"]

def equalPrefix (e : Emitter) (s : EqualFields.Prefix e.proc head) : String := Id.run do
  let r := s.loop.reads
  let (a,b,pos) := (e.place r.left,e.place r.right,e.place r.index)
  if let some order := s.order? then
    let limit := e.arg order.limit
    let n := s!"end-{pos}"
    return String.intercalate "\n" ["{",s!"const uint64_t end = {limit};",
      s!"if ({pos} < end && end <= {a}.len && end <= {b}.len) " ++ "{",
      s!"const int cmp = (memcmp)({a}.data+{pos}, {b}.data+{pos}, {n});",
      s!"if (cmp < 0) goto {Vive.C.label order.less}; if (cmp > 0) goto {Vive.C.label order.greater};",
      s!"goto {Vive.C.label order.done_};", "}","}"]
  unless e.libraryScans do return ""
  let n := s!"end-{pos}"
  let left := subview (s!"{a}.data+{pos}") n
  let right := subview (s!"{b}.data+{pos}") n
  let limits := s.loop.latch.bound.limits.map fun n => s!"if (end > {e.arg n}) end = {e.arg n};"
  return String.intercalate "\n" <| ["{",s!"uint64_t end = {a}.len < {b}.len ? {a}.len : {b}.len;"] ++
    limits ++ [s!"if ({pos} < end) " ++ "{",s!"uint64_t n = 0; {Kernel.equal.symbol e.toModule}({left}, {right}, &n);",
    "if (n) { " ++ s!"{pos} += n; {e.place r.a} = {a}.data[{pos}-1]; {e.place r.b} = {e.place r.a};" ++ " }","}","}"]

end Vive.Core.Native.Scan
