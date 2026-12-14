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

private def accepts (e : Emitter) : BytePredicates.Predicate → String
  | .atom t => test e t
  | .both t p => "(" ++ test e t ++ " && " ++ accepts e p ++ ")"
  | .either t p => "(" ++ test e t ++ " || " ++ accepts e p ++ ")"

/-- Commit the last load as well as its cursor. The original checked step
    handles the first mismatch, the exhausted view and their distinct exits. -/
private def predicate (e : Emitter) (s : BytePredicates.Plan) : String := Id.run do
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

/-- The prefix worker locates the first differing byte within the
    fitted view. A short read observes the last equal byte, while the
    mismatch edge observes the selected byte and its cursor. -/
private def repeated (e : Emitter) (s : BytePredicates.Plan) (key : Arg) (miss : Nat) : Statement :=
  let pos := e.place s.cursor
  let value := e.place s.value
  let view := e.place s.view
  let limit := e.arg s.limit
  let expected := e.arg key
  Statement.join "\n" [
    Statement.text s!"if ({pos} >= {limit}) " ++ go s.finish,
    Statement.text s!"if ({pos} >= {view}.len) " ++ go s.short, "{",
    Statement.text s!"const uint8_t *data = {view}.data + {pos};",
    Statement.text s!"uint64_t count = ({limit} < {view}.len ? {limit} : {view}.len) - {pos}, n;",
    Statement.text s!"if (vv_byte_mismatch(data,count,{expected},&n)) " ++ "{",
    Statement.text s!"{pos} += n;",Statement.text s!"{value} = data[n];",go miss,"}",
    Statement.text s!"{pos} += count;",Statement.text s!"{value} = {expected};",
    Statement.text s!"if ({pos} < {limit}) " ++ go s.short,go s.finish,"}"]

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

private def masked (e : Emitter) (p : BytePredicateRun.Plan) (original : Statement) : Statement := Id.run do
  let index := e.place p.index
  let view := e.place p.view
  let bound := e.arg p.limit
  let byte := e.place p.byte
  let data := view ++ ".data[(size_t)" ++ index ++ "]"
  let constant := fun (x : Nat) => "UINT64_C(" ++ toString x ++ ")"
  let mask := p.mask.bits
  let val := p.mask.value
  let wide := fun b => constant (BytePredicateRun.broadcast b).toNat
  -- Enter only from the accepting edge. One scalar iteration keeps a lone
  -- accepted byte between two other classes off the wide path.
  let target := label p.head ++ "_predicate"
  let path := original.retarget (label p.head) target ++ "\n" ++ Statement.mark target ++ " {\n"
  let path := path ++ "  if (" ++ index ++ " >= " ++ bound ++ " || " ++ index ++ " >= " ++ view ++ ".len) " ++ go p.head ++ "\n"
  let path := path ++ "  " ++ byte ++ " = " ++ data ++ ";\n"
  let advance : Statement := "  ++" ++ index ++ ";\n"
  let path := if p.bumpFirst then path ++ advance else path
  let path := path ++ "  if ((" ++ byte ++ " & " ++ constant mask.toNat ++ ") != " ++ constant val.toNat ++ ") " ++ go p.mismatch ++ "\n"
  let path := if p.bumpFirst then path else path ++ advance
  let mut path := path ++ "  const uint64_t stop = " ++ bound ++ " < " ++ view ++ ".len ? " ++ bound ++ " : " ++ view ++ ".len;\n"
  for words in [8,1] do
    let bytes := toString (8*words)
    let mismatch := (List.range words).map fun i =>
      "((q[" ++ toString i ++ "] & " ++ wide mask ++ ") ^ " ++ wide val ++ ")"
    let loop := String.intercalate "\n" [
      "  while (stop - " ++ index ++ " >= " ++ bytes ++ ") {",
      "    uint64_t q[" ++ toString words ++ "]; (memcpy)(q, " ++ view ++ ".data + (size_t)" ++ index ++ ", sizeof q);",
      "    if (" ++ String.intercalate " | " mismatch ++ ") break;",
      "    " ++ index ++ " += " ++ bytes ++ "; " ++ byte ++ " = " ++ view ++ ".data[(size_t)" ++ index ++ " - 1];",
      "  }"]
    path := path ++ loop ++ "\n"
  return path ++ "} " ++ go p.head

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

/-- A prefix plan commits the matched bytes before executing the original step.
    The masked plan instead redirects the accepting backedge. -/
def render (e : Emitter) (pc : Nat) (scan : Optimizer.PrefixScan e.proc) (original : Statement) : Statement :=
  match scan with
  | .packed s => packedPredicate e s ++ original
  | .masked s => masked e s original
  | .predicate s => match s.byteRun? (e.loops.info.atHeader? pc) with
    | some (key,miss) => repeated e s key miss
    | none => Statement.text (predicate e s) ++ "\n" ++ original
  | .literal s => literalComparison e s original
  | .equalFields s => Statement.text (equalPrefix e s) ++ "\n" ++ original

def kernel? : Optimizer.PrefixScan p → Option Kernel
  | .predicate s => if s.predicate.isAscii then some .ascii else none
  | .equalFields s => if s.order?.isNone then some .equal else none
  | .masked _ | .packed _ | .literal _ => none

end Vive.Core.Native.Scan
