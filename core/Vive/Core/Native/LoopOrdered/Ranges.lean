-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement
import Vive.Core.CByteIO
import Vive.Core.Optimize.PatternSteps
import Vive.Core.Optimize.Loops.Ordered.Plan

/-! Render entry tests and fitted transfers directly from ordered access plans. -/
namespace Vive.Core.Native.LoopOrdered
open Vive.C (Statement go)
open Loops Ordered

/-- C spellings supplied by the worker. Narrow scalar reads can differ
    from their writable places. -/
structure Operands where
  place : Nat → String
  arg : Arg → String
  ctype : Ty → String
  separate : Array Span → List String
  proc : CheckedProc

def word (n : Nat) := s!"UINT64_C({n})"

private def relation : IR.WordRelation → String
  | .less => "VV_LOOP_LT" | .atMost => "VV_LOOP_LE" | .greater => "VV_LOOP_GT"
  | .atLeast => "VV_LOOP_GE" | .equal => "VV_LOOP_EQ" | .different => "VV_LOOP_NE"

def labels (head version : Nat) := s!"{Vive.C.label head}_ordered_{version}_"

def distanceGuard (limit cursor minimum : String) :=
  s!"(laps = ({limit} > {cursor} ? {limit} - {cursor} : 0), true) && laps >= {minimum}"

private def countGuard (e : Operands) (c : Counted) (minimum : Nat) := Id.run do
  let t := c.trip
  let needed := word (max 1 minimum)
  if c.bulk.isSome && !t.postTest && t.phase == 0 && t.step == -1 &&
      e.proc.zeroBranch? t.test == some (t.counter,t.exit,t.body) then
    return s!"(laps = {e.place t.counter}) && laps >= {needed}"
  if let some (hi,lo) := t.distance? then
    let a := e.arg hi
    let b := e.arg lo
    if let some {transfer := .fill _, destination := dst, ..} := c.bulk then
      if dst.width > 1 then return s!"({a} > {b} && (laps = {a} - {b}) >= {needed})"
    return distanceGuard a b needed
  return s!"vv_rt_loop_count({e.place t.counter}, {e.arg t.limit}, {decide (t.step < 0)}, {word t.step.natAbs}, " ++
  s!"{decide (t.phase < 0)}, {word t.phase.natAbs}, {relation t.relation}, {t.postTest}, &laps) && laps >= {needed}"

def spanGuard (place : Nat → String) (arg : Arg → String) (s : Span) :=
  s!"vv_rt_loop_span(laps, {place s.view}.len, {s.width}, {arg s.base}, {decide (s.scale < 0)}, " ++
  s!"{word s.scale.natAbs}, {decide (s.offset < 0)}, {word s.offset.natAbs}, {decide (s.step < 0)}, {word s.step.natAbs})"

/-- Span fitting has already established that this unsigned expression equals
    its mathematical index at every executed access. -/
def firstIndex (e : Operands) (s : Span) :=
  let base := match s.scale.natAbs with
    | 0 => "0"
    | 1 => e.arg s.base
    | k => s!"({e.arg s.base} * {word k})"
  if s.scale < 0 then s!"({word (s.offset % UInt64.size).toNat} - {base})"
  else if s.offset == 0 then base else
    "(" ++ base ++ (if s.offset < 0 then " - " else " + ") ++ word s.offset.natAbs ++ ")"

private def guarded (test : String) (body : List Statement) : List Statement :=
  Statement.text ("if (" ++ test ++ ") {") :: body ++ [Statement.text "}"]

open FillInput in
/-- Copy a short, repeated field from registers. The last complete chunk
    can overlap the previous stores at a whole-field boundary. -/
private def repeatField (layout : ByteLayout) (dst : String) : Statement :=
  let width := layout.bytes
  let ty := s!"uint{8*width}_t"
  let lanes := String.intercalate ", " (List.replicate (patternBytes/width) "lane")
  let copies := (List.range copiesPerBlock).map fun i =>
    s!"    (memcpy)(target + at + {patternBytes*i}, pattern, sizeof(pattern));"
  let code := [s!"uint8_t *target = {dst};", ty ++ " lane;"] ++
    writeElement layout "((uint8_t *)&lane)" ++ [
    "if (!value) vv_fill_uniform(target, 0, bytes);",
    s!"else if (bytes >= {blockBytes}) " ++ "{",
    "  const " ++ ty ++ " pattern[] = {" ++ lanes ++ "};",
    s!"  size_t at = 0, last = bytes - {blockBytes};",
    "  for (;;) {"] ++ copies ++ [
    "    if (at == last) break;",
    s!"    at = last - at > {blockBytes} ? at + {blockBytes} : last;",
    "  }",
    "} else for (size_t i = 0; i < bytes; i += sizeof(lane)) (memcpy)(target + i, &lane, sizeof(lane));"]
  Statement.text (String.intercalate "\n" code)

/-- Fit the entire source range before replacing any lap. Short views resume the original checked path.
    Fitted overlapping transfers preserve the iteration order of their stores. -/
def bulkTransfer (e : Operands) (t : Trip) (b : Bulk) : Statement := Id.run do
  let count := if b.complete then "laps" else "skip"
  let address := fun (s : Span) (element : String) =>
    let first := firstIndex e s
    let low := if s.step < 0 then s!"({first} - ({count} - 1) * {s.width})" else first
    s!"(({element} *){e.place s.view}.data + (size_t){low})"
  let dst := match b.destination with
    | .view span => address span "uint8_t"
    | .append _ => "dst"
  let recover := fun (homes : List Nat) (value : String) =>
    Statement.text s!"const uint64_t tail = {value};" ::
      homes.map (fun home => Statement.text s!"{e.place home} = tail;")
  let tail := match b.remainder,b.destination with
    | .lastOffset homes zeros,.view span =>
      let op := if span.step < 0 then "-" else "+"
      let offsets := if homes.isEmpty then [] else recover homes s!"{firstIndex e span} {op} (bytes - {span.width})"
      offsets ++ zeros.map (fun home => Statement.text s!"{e.place home} = 0;")
    | .copied layout homes,destination =>
      let reverse := match destination with | .view s => decide (s.step < 0) | .append _ => false
      let last := if reverse then dst else s!"{dst} + (bytes - {layout.bytes})"
      recover homes (readValue layout last)
    | _,_ => []
  let advance := b.advances.map fun (i,step) =>
    Statement.text (e.place i ++ (if step < 0 then " -= " else " += ") ++
      count ++ " * " ++ word step.natAbs ++ ";")
  let finish := tail ++ advance ++ [go (if b.complete then t.exit else t.body)]
  let commit := fun (stmt : Statement) => match b.destination with
    | .append buf => Statement.text s!"{e.place buf}.len += bytes;" :: stmt :: finish
    | .view _ => stmt :: finish
  let action : List Statement := match b.transfer with
    | .copy source =>
      let src := address source "const uint8_t"
      match b.destination with
      | .view _ => commit s!"vv_copy_ordered({dst}, {src}, bytes, {b.destination.width}, {decide (source.step < 0)});"
      | .append _ =>
        let body := commit "vv_copy_disjoint(dst, src, bytes);"
        let body := if b.disjoint then body else guarded "!vv_byte_ranges_overlap(dst, bytes, src, bytes)" body
        Statement.text s!"const uint8_t *src = {src};" :: body
    | .fill (.byte a) =>
      if b.destination.width == 1 then
        guarded (e.arg a ++ " <= UINT8_MAX") (commit s!"memset({dst}, (int){e.arg a}, bytes);")
      else
        commit s!"vv_fill_uniform({dst}, (uint8_t){e.arg a}, bytes);"
    | .fill (.field layout a) =>
      let body := commit (repeatField layout dst)
      let body := if layout.bytes == 8 then body else guarded s!"value <= UINT64_C({layout.maxValue})" body
      Statement.text s!"const uint64_t value = {e.arg a};" :: body
  let copy := Statement.text s!"const size_t bytes = (size_t)({count} * {b.destination.width});" :: action
  let fitted := match b.destination with
    | .append buf =>
      let owner := e.place buf
      guarded s!"{count} <= {owner}.cap - {owner}.len"
        (Statement.text s!"uint8_t *dst = ((uint8_t *){owner}.data + {owner}.len);" :: copy)
    | .view _ => copy
  return Statement.join "\n" (if b.complete then fitted else
    guarded "laps > 1" (Statement.text "const uint64_t skip = laps - 1;" :: fitted))

/-- Run the fitted prefix, then resume at the length read. If an input
    or the capacity ran out, the original first failing lap owns the exit. -/
private def appendObjects (e : Operands) (c : ObjectTransfer) (buf : Nat)
    (input : AppendInput) : Statement := Id.run do
  let dst := e.place buf
  let limit := e.arg c.limit
  let intro : List Statement := [
    .text ("{ const size_t first = " ++ dst ++ ".len;"),
    .text s!"size_t stop = {dst}.cap;",
    .text s!"if ({limit} <= stop) stop = (size_t){limit};"]
  let publish := Statement.text s!"{dst}.len = stop;"
  let ty := e.ctype c.element
  let fill (condition init : String) :=
    let write := if c.shape.layout.size == 1 then
        "memset(data + first, (unsigned char)value, stop - first);"
      else "for (size_t j = first; j < stop; ++j) data[j] = value;"
    guarded condition [.text s!"{ty} *data = ({ty} *){dst}.data;", .text init, .text write, publish]
  let body := match input with
    | .copy source lastIndex =>
      let src := e.place source
      let test := s!"vv_try_copy_range({dst}.data, {dst}.cap, {src}.data, {src}.len, first, stop, {word c.shape.layout.size})"
      let save := lastIndex.toList.map fun i => Statement.text s!"{e.place i} = stop - 1;"
      Statement.text s!"if (stop > {src}.len) stop = {src}.len;" :: guarded test (save ++ [publish])
    | .fill a => fill "first < stop" s!"const {ty} value = {e.arg a};"
    | .singleton source =>
      let src := e.place source
      fill s!"first < stop && stop - first > 1 && {src}.len == 1"
        s!"{ty} value; memcpy(&value, {src}.data, sizeof value);"
  return Statement.join "\n" (intro ++ body ++ [.text "}"])

/-- View writes use the original loop when the entire range does not fit. -/
def transferObjects (e : Operands) (c : ObjectTransfer) (store : String → String) : Statement := Id.run do
  let limit := e.arg c.limit
  match c.destination with
  | .append b src => return appendObjects e c b src
  | .copy view cursor exit source value loan =>
    let dst := e.place view
    let i := e.place cursor
    let src := e.place source
    let width := word c.shape.layout.size
    let test := s!"vv_try_copy_range({dst}.data, {dst}.len, {src}.data, {src}.len, {i}, {limit}, {width})"
    let last := s!"({limit} - UINT64_C(1)) * {width}"
    let snapshot := Statement.text s!"memcpy(&{e.place value}, {dst}.data + {last}, {width});"
    let recover := loan.toList.map fun ref =>
      Statement.text s!"{e.place ref} = (const void *)((const uint8_t *){src}.data + {last});"
    let finish := [Statement.text s!"{i} = {limit};", go exit]
    return Statement.join "\n" (guarded test (recover ++ snapshot :: finish))
  | .fill view cursor exit back item stage =>
    let dst := e.place view
    let i := e.place cursor
    let stop := s!"const uint64_t stop = {limit} <= {dst}.len ? {limit} : {dst}.len;"
    let ty := e.ctype c.element
    let init := s!"const {ty} value = {e.arg item};"
    let write := store s!"{dst}.data + j * sizeof({ty})"
    let fill := s!"for (size_t j = {i}; j < stop; ++j) " ++ "{ " ++ write ++ " }"
    let ready := stage.toList.map fun slot => s!"{e.place slot} = value;"
    let body := ([stop,init,fill] ++ ready ++ [s!"{i} = stop;"]).map Statement.text
    let skip := Statement.join " " [Statement.text s!"if ({i} >= {limit})", go exit]
    return Statement.join "\n" (skip :: guarded s!"{i} < {dst}.len" (body ++ [go back]))

private def windowGuard (e : Operands) (limit : Arg) (w : Ordered.Window) : String := Id.run do
  let len := e.place w.view ++ ".len"
  let base := word w.fixed
  let fits := s!"{len} >= {base}"
  if w.rate == 0 then return fits
  let capacity := if w.fixed == 0 then len else s!"({len} - {base})"
  let limit := s!"{e.arg limit} <= {capacity} / {word w.rate}"
  return if w.fixed == 0 then limit else s!"({fits} && {limit})"

/-- A high bound of the form 2^b-1 lets a single test cover the group. -/
def fitsWords (xs : List String) (high : UInt64) :=
  "(" ++ String.intercalate " | " xs ++ ") <= " ++ word high.toNat

def countedGuard (e : Operands) (c : Counted) (minimum : Nat) (needsCount := true) : String :=
  let t := c.trip
  -- For a host-slice walk that advances by one before comparing, a
  -- positive distance admits the first cell. Other starts use the fallback.
  let post := t.postTest && t.phase == 1 && t.step == 1 && t.relation == .less &&
    !c.fit.separate.isEmpty && c.fit.separate.all fun s =>
      counterCell t.counter s && (e.proc.decl.slots[s.view]!.ty matches .host (.slice _))
  let count := if post then
      [distanceGuard (e.arg t.limit) (e.place t.counter) (word (max 1 minimum))]
    else if needsCount then [countGuard e c minimum] else []
  let separate := if post then
      c.fit.separate.toList.map fun s => windowGuard e t.limit ⟨s.view,0,s.width⟩
    else c.fit.separate.toList.map (spanGuard e.place e.arg)
  let inputs := if c.fields.inputs.isEmpty then [] else [fitsWords (c.fields.inputs.map e.place) c.fields.high]
  let conditions := inputs ++ (c.guards.map fun (i,n) => s!"{e.place i} == {word n.toNat}") ++
    count ++ (if c.arithmetic.bounded then [s!"laps <= {word c.arithmetic.maxLaps}"] else []) ++ c.fit.windows.toList.map (windowGuard e c.trip.limit) ++
    separate.eraseDups ++ e.separate c.spans
  if conditions.isEmpty then "true" else String.intercalate " && " conditions

/-- Each outstanding access is a cell at the same ordinal. Its capacity
    is independent of the requested limit, even at a partial last cell. -/
def clips (c : Counted) : Bool :=
  c.trip.step == 1 && c.trip.distance?.isSome && !c.arithmetic.bounded &&
    c.fields.inputs.isEmpty && c.guards.isEmpty && c.spans.all (counterCell c.trip.counter)

def clippedGuard (e : Operands) (c : Counted) : Array Statement := Id.run do
  let first := e.place c.trip.counter
  let mut start : Array Statement := #[Statement.text ("{ uint64_t stop = " ++ e.arg c.trip.limit ++ ";")]
  for s in c.spans do
    let cap := s!"{e.place s.view}.len / {word s.width}"
    start := start.push s!"if (stop > {cap}) stop = {cap};"
  start := start.push s!"uint64_t laps = stop > {first} ? stop - {first} : 0;"
  return start.push ("if (" ++ String.intercalate " && " ("laps" :: e.separate c.spans) ++ ") {")

end Vive.Core.Native.LoopOrdered
