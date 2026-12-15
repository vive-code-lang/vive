-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.PackedPredicate
import Vive.Core.Optimize.PrefixScan
import Vive.C.Statement

namespace Vive.Core.Native.Scan

open Vive.C (Statement label go)

inductive Kernel where
  | ascii | equal | find | rfind | finite
  deriving BEq

def Kernel.root : Kernel → String
  | .ascii => "ascii_prefix_length"
  | .equal => "byte_common_prefix"
  | .find => "byte_find"
  | .rfind => "byte_rfind"
  | .finite => "f32_view_finite"

def Kernel.stem (k : Kernel) (m : Module) := m.helperPrefix ++ "scan_" ++ k.root ++ "_"

def Kernel.symbol (k : Kernel) (m : Module) := k.stem m ++ "entry"

private def subview (data length : String) := "VV_LITERAL(vv_bytes){" ++ data ++ "," ++ length ++ "}"

private def test (e : Emitter) (t : BytePredicates.Test) : String :=
  let (a,b) := if t.byteOnLeft then ("byte",e.arg t.bound) else (e.arg t.bound,"byte")
  let c := match t.cmp with | .lt => "<" | .le => "<=" | .eq => "=="
  (if t.onTrue then "(" else "!(") ++ a ++ " " ++ c ++ " " ++ b ++ ")"

private def decisions (e : Emitter) (p : BytePredicates.Predicate) : String :=
  go p.choices ""
where
  go (choices : List (BytePredicates.Test × Bool)) (code : String) : String :=
    let finish := fun pass => code ++ "if (!(" ++ pass ++ ")) break;"
    match choices with
    | [] => finish (test e p.last)
    -- Both success edges advance the loop. Share the final branch.
    | [(t,true)] => finish ("(" ++ test e t ++ " || " ++ test e p.last ++ ")")
    | (t,pass)::rest =>
      go rest (code ++ "if (" ++ test e t ++ ") " ++ (if pass then "continue; " else "break; "))

private def needle (key : String) : String :=
  s!"const uint64_t needle = {key}; const uint8_t *hit = NULL; " ++
  "if (needle <= 255) { if (*data == (uint8_t)needle) hit=data; " ++
  "else if (count > 1 && data[1] == (uint8_t)needle) hit=data+1; " ++
  "else if (count > 2) hit=(const uint8_t *)(memchr)(data,(int)needle,count); }"

/-- Preserve the last byte and both exhausted-range exits. A single
    word comparison can dispatch directly at the first rejected byte. -/
private def predicate (e : Emitter) (pc : Nat) (s : BytePredicates.Plan) (original : Statement) : Statement := Id.run do
  let pos := e.place s.cursor
  let view := e.place s.view
  let value := e.place s.value
  let limit := e.arg s.limit
  let start := "{\n" ++ s!"uint64_t end = {limit};"
  let clip := s!"if (end > {view}.len) end = {view}.len;"
  let span := s!"const uint8_t *data = {view}.data + {pos}; const size_t count = (size_t)(end-{pos});"
  if let some ((key,same),miss) := s.byteRun? (e.loops.info.atHeader? pc) then
    let search :=
      if same then
        s!"uint64_t n; if (vv_byte_mismatch(data,count,{e.arg key},&n)) " ++ "{\n" ++
          s!"{pos} += n; {value} = data[n]; "
      else
        needle (e.arg key) ++ "\nif (hit) {\n" ++
          s!"{pos} = (size_t)((uintptr_t)hit - (uintptr_t){view}.data); {value} = *hit; "
    return Statement.join "\n" [start,
      Statement.text s!"if ({pos} >= end) " ++ go s.finish,
      Statement.text s!"if ({pos} >= {view}.len) " ++ go s.body,clip,span,
      Statement.text search ++ go miss, "}",
      Statement.text s!"{value} = data[count-1];",
      Statement.text s!"if ({limit} <= {view}.len) " ++ "{ " ++ Statement.text s!"{pos} = {limit}; " ++ go s.finish ++ " }",
      Statement.text s!"{pos} = {view}.len;", "}",original]
  let skip := match s.predicate.key? with
    | some (bound,false) => needle (e.arg bound) ++
      " size_t n = hit ? (size_t)((uintptr_t)hit - (uintptr_t)data) : count;"
    | _ => if s.predicate.isAscii && e.libraryScans then
      s!"uint64_t n = 0; {Kernel.ascii.symbol e.toModule}({subview "data" "count"}, &n);" else
      "size_t n = 0; for (; n < count; ++n) { const uint64_t byte = data[n]; " ++
        decisions e s.predicate ++ " }"
  let prelude := String.intercalate "\n" [start,clip,s!"if ({pos} < end) " ++ "{",span,skip,
    "if (n) { " ++ s!"{value} = data[n-1]; {pos} += n;" ++ " }","}","}"]
  return Statement.text prelude ++ "\n" ++ original

private def equalPrefix (e : Emitter) (s : EqualFields.Prefix e.proc head) : String := Id.run do
  let r := s.loop.reads
  let (a,b,pos) := (e.place r.left,e.place r.right,e.place r.index)
  let n := s!"end-{pos}"
  let compare := fun (order : EqualFields.Order) => [
    s!"const int cmp = (memcmp)({a}.data+{pos}, {b}.data+{pos}, {n});",
    s!"if (cmp < 0) goto {label order.less}; if (cmp > 0) goto {label order.greater};"]
  let order := s.order?
  if let some ord := order then
    if let some done_ := ord.done_ then
      return String.intercalate "\n" <| ["{",s!"const uint64_t end = {e.arg s.loop.latch.bound.first};",
        s!"if ({pos} < end && end <= {a}.len && end <= {b}.len) " ++ "{"] ++
        compare ord ++ [s!"goto {label done_};", "}","}"]
  unless order.isSome || e.libraryScans do return ""
  let restore := s!"{e.place r.a} = {a}.data[{pos}-1]; {e.place r.b} = {e.place r.a};"
  let (active,scan) := match order with
    | some ord => (s!"{pos} < end",compare ord ++ [s!"{pos} = end; {restore}"])
    | none =>
      let left := subview (s!"{a}.data+{pos}") n
      let right := subview (s!"{b}.data+{pos}") n
      -- Avoid the helper's scalar path or a call that would skip nothing.
      (s!"{pos} < end && {n} >= 8 && {a}.data[{pos}] == {b}.data[{pos}]",
        [s!"uint64_t n = 0; {Kernel.equal.symbol e.toModule}({left}, {right}, &n);",
          "if (n) { " ++ s!"{pos} += n; {restore}" ++ " }"])
  let limits := s.loop.latch.bound.limits.map fun n => s!"if (end > {e.arg n}) end = {e.arg n};"
  return String.intercalate "\n" <| ["{",s!"uint64_t end = {a}.len < {b}.len ? {a}.len : {b}.len;"] ++
    limits ++ [s!"if ({active}) " ++ "{"] ++ scan ++ ["}","}"]

/-- Probe the first two bytes before reading wide groups. Only the final
    byte remains live on exhaustion. A rejected byte resumes the scalar lap. -/
private def masked (e : Emitter) (p : BytePredicateRun.Plan) : Statement :=
  let pos := e.place p.cursor
  let view := e.place p.view
  let byte := e.place p.value
  let data := s!"{view}.data"
  let mask := p.mask.bits
  let val := p.mask.value
  let test := fun (x op : String) => s!"({x} & UINT64_C({mask.toNat})) {op} UINT64_C({val.toNat})"
  let current := s!"{data}[{pos}]"
  let load := s!"{byte} = {current}; "
  let miss := Statement.text load ++ go p.next
  let second := test s!"{data}[{pos}+1]" "!="
  let wide := fun b => s!"UINT64_C({(BytePredicateRun.broadcast b).toNat})"
  let bits := wide mask
  let value := wide val
  let group := fun (words : Nat) =>
    let lanes := List.range words
    let loads := lanes.map fun i => s!"  uint64_t q{i}; (memcpy)(&q{i}, {data} + {pos} + {8*i}, sizeof q{i});"
    let diff := lanes.map fun i => s!"((q{i} & {bits}) ^ {value})"
    String.intercalate "\n" [
      s!"while (end - {pos} >= {8*words}) " ++ "{",
      String.intercalate "\n" loads,
      "  if (" ++ String.intercalate " | " diff ++ ") break;",
      s!"  {pos} += {8*words};", "}"]
  Statement.join "\n" [
    "{", s!"uint64_t end = {e.arg p.limit};", s!"if (end > {view}.len) end = {view}.len;",
    Statement.text s!"if ({pos} < end) " ++ "{",
    Statement.text s!"{load}if ({test byte "!="}) " ++ go p.next,
    Statement.text s!"if (end - {pos} >= 8) " ++ "{",
    Statement.text s!"if ({second}) " ++ "{ " ++ s!"++{pos}; " ++ miss ++ " }",
    group 8, group 1, "}",
    s!"while ({pos} < end && {test current "=="}) ++{pos};",
    Statement.text s!"if ({pos} < end) " ++ "{ " ++ miss ++ " }",
    s!"{byte} = {data}[{pos}-1];", "}", "}"]

private def literalComparison (e : Emitter) (s : TableScans.Comparison e.proc) (original : Statement) : Statement := Id.run do
  let plan := s.scan
  let (i,stop) := (e.place plan.index, e.arg plan.limit)
  let (pos,view) := (e.place plan.cursor,e.place plan.view)
  let some (src,size) := e.literalBytes plan.accessor | return original
  let writes := [plan.actual, plan.expected] ++ plan.resultCopy.toList
  let assign := String.intercalate " " (writes.map (fun i => e.place i ++ " = value;"))
  let miss := go plan.different
  return Statement.text "{\n" ++
    s!"if ({i} >= {stop}) " ++ go plan.finish ++ "\n" ++
    s!"const uint64_t n = {stop} - {i};\n" ++
    s!"if ({stop} > UINT64_C({size}) || {pos} > {view}.len || n > {view}.len - {pos}) " ++ miss ++ "\n" ++
    s!"if ((memcmp)({view}.data + {pos}, {src} + {i}, (size_t)n)) " ++ miss ++ "\n" ++
    s!"const uint8_t value = {src}[{stop} - 1];\n{assign}\n" ++
    s!"{pos} += n; {i} = {stop};\n" ++ go plan.finish ++ "\n}"

/-- A prefix plan commits the matched bytes before executing the original step. -/
def render (e : Emitter) (pc : Nat) (scan : Optimizer.PrefixScan e.proc) (original : Statement) : Statement :=
  match scan with
  | .packed s => packedPredicate e s ++ original
  | .masked s =>
    let target := label s.head ++ "_predicate"
    original.retarget (label s.head) target ++ "\n" ++ Statement.mark target ++ " " ++ masked e s ++ " " ++ go s.head
  | .predicate s => predicate e pc s original
  | .literal s => literalComparison e s original
  | .equalFields s => Statement.text (equalPrefix e s) ++ "\n" ++ original

def kernel? : Optimizer.PrefixScan p → Option Kernel
  | .predicate s => if s.predicate.isAscii then some .ascii else none
  | .equalFields s => if s.order?.isNone then some .equal else none
  | .masked _ | .packed _ | .literal _ => none

end Vive.Core.Native.Scan
