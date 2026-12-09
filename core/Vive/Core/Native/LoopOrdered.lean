-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.StreamFold
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Native.ByteAccess
import Vive.Core.Native.Instructions
import Vive.Core.Native.Debug
import Vive.Core.Native.LoopLanes

namespace Vive.Core.Native.LoopOrdered

open Vive.C (Statement)
open Instructions Loops Ordered

private def bool (x : Bool) := if x then "true" else "false"
private def word (n : Nat) := s!"UINT64_C({n})"

private def doneElements (e : Emitter) (m : Elements) : Statement :=
  s!"{e.place m.read} = {e.place m.length}; {e.place m.written} = elements * {m.output.bytes}; " ++ go m.finish

private def emitElements (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (r : Region) (m : Elements) (minimum : Nat) : Result Statement := do
  let c := m.invocation
  let invoke ← emitOp e cleanup c.pc c.op c.success c.refusal mode
  let src := e.place m.source
  let dst := e.place m.destination
  let length := e.place m.length
  let iw := m.input.bytes
  let ow := m.output.bytes
  let mut guards := [s!"{e.place m.read} == 0",s!"{e.place m.written} == 0",
    s!"{length} == {src}.len",s!"{length} % {iw} == 0",s!"{length} / {iw} <= {dst}.len / {ow}"]
  if minimum > 1 then guards := s!"{length} / {iw} >= {minimum}" :: guards
  if let some (.word,home) := m.capture then
    if !m.valueFit && m.captureFit && m.overflow.isSome && ow < 8 then
      guards := guards ++ [s!"{e.place home} <= {word m.output.maxValue.toNat}"]
  let mut out : List Statement := [
    "if (" ++ String.intercalate " && " guards ++ ") {",
    s!"const size_t elements = (size_t){length} / {iw};"]
  if m.selectedByte && m.output == .u8 then
    if let some (.word,home) := m.capture then
      let shift := e.place home
      let lane := if m.input.bigEndian then s!"{iw-1} - ({shift} >> 3)" else s!"({shift} >> 3)"
      out := out ++ ([s!"if (({shift} & 7) == 0 && {shift} < {8*iw}) " ++ "{",
        s!"const size_t lane = {lane};",
        s!"for (size_t i = 0; i < elements; ++i) {dst}.data[i] = {src}.data[i * {iw} + lane];",
        doneElements e m,"}"] : List Statement)
  if iw == ow && (m.identity || m.zeroIdentity) then
    let condition := if m.identity then [] else m.capture.toList.map fun (_,home) => s!"{e.place home} == 0"
    let disjoint := m.source == m.destination || e.admittedByteLoans &&
      ByteRanges.separateArgs e.proc.decl m.source m.destination
    let condition := condition ++ (if disjoint then [] else
      [s!"!vv_byte_ranges_overlap({src}.data, {length}, {dst}.data, {length})"])
    out := out ++ [Statement.text (if condition.isEmpty then "{" else
      "if (" ++ String.intercalate " && " condition ++ ") {")]
    if m.input == m.output then
      if m.source != m.destination then
        out := out ++ [Statement.text s!"vv_copy_disjoint({dst}.data, {src}.data, (size_t){length});"]
    else
      out := out ++ [Statement.text "for (size_t i = 0; i < elements; ++i) {"] ++
        (readElement m.input (s!"{src}.data + i * {iw}") ++
         writeElement m.output (s!"{dst}.data + i * {ow}")).map Statement.text ++ [Statement.text "}"]
    out := out ++ [doneElements e m,"}"]
  let store := label r.header ++ "_element_store"
  out := out ++ [Statement.text "for (size_t i = 0; i < elements; ++i) {", "{"] ++
    (readElement m.input (s!"{src}.data + i * {iw}")).map Statement.text ++
    ([s!"{e.place c.sample} = value;", "}"] : List Statement)
  if let some (.word,home) := m.capture then
    if let some target := c.captureHome then out := out ++ [Statement.text s!"{e.place target} = {e.place home};"]
  out := out ++ [invoke.retarget (label c.success) store, Statement.mark store ++ " {",
    s!"const uint64_t value = {e.place c.sample};"]
  if let some failure := m.overflow then
    unless m.captureFit || m.valueFit do
      if let some oversized := oversizedElement m.output then
        out := out ++ ["if (" ++ oversized ++ ") " ++ go failure]
  out := out ++ (writeElement m.output (s!"{dst}.data + i * {ow}")).map Statement.text ++
    (["}", "}", doneElements e m,"}"] : List Statement)
  return Statement.join "\n" out

private def relation : IR.WordRelation → String
  | .less => "VV_LOOP_LT" | .atMost => "VV_LOOP_LE" | .greater => "VV_LOOP_GT"
  | .atLeast => "VV_LOOP_GE" | .equal => "VV_LOOP_EQ" | .different => "VV_LOOP_NE"

private def countGuard (e : Emitter) (c : Counted) (minimum : Nat) := Id.run do
  let t := c.trip
  let needed := word (max 1 minimum)
  if let some (hi,lo) := t.distance? then
    let a := e.arg hi
    let b := e.arg lo
    if let some {transfer := .fill _, destination := dst, ..} := c.bulk then
      if dst.width > 1 then return s!"({a} > {b} && (laps = {a} - {b}) >= {needed})"
    return s!"(laps = ({a} > {b} ? {a} - {b} : 0), true) && laps >= {needed}"
  return s!"vv_loop_count({e.place t.counter}, {e.arg t.limit}, {bool (t.step < 0)}, {word t.step.natAbs}, " ++
  s!"{bool (t.phase < 0)}, {word t.phase.natAbs}, {relation t.relation}, {bool t.postTest}, &laps) && laps >= {needed}"

private def spanGuard (e : Emitter) (s : Span) :=
  s!"vv_loop_span(laps, {e.place s.view}.len, {s.width}, {e.arg s.base}, {bool (s.scale < 0)}, " ++
  s!"{word s.scale.natAbs}, {bool (s.offset < 0)}, {word s.offset.natAbs}, {bool (s.step < 0)}, {word s.step.natAbs})"

/-- Span fitting has already established that this unsigned expression equals
    its mathematical index at every executed access. -/
private def firstIndex (e : Emitter) (s : Span) :=
  let coefficient := s.scale % (UInt64.size : Int)
  let base := if coefficient == 0 then "0" else if coefficient == 1 then e.arg s.base
    else "(" ++ e.arg s.base ++ " * " ++ word coefficient.toNat ++ ")"
  if s.offset == 0 then base else
    "(" ++ base ++ (if s.offset < 0 then " - " else " + ") ++ word s.offset.natAbs ++ ")"

private def initialWord (e : Emitter) (name : Nat → String) (value : Motion.Init) : String :=
  let operand := fun v => match v with
    | Motion.Operand.entry a => e.arg a
    | .temp i => name i
  match value with
  | .binary f x y => binExpr e.layout.namePrefix f (operand x) (operand y)
  | .zeros side x => C.countZeros side false (operand x)
  | .select cmp a b x y => "(" ++ Vive.C.compare cmp (operand a) (operand b) ++
      " ? " ++ operand x ++ " : " ++ operand y ++ ")"
  | .linear base scale offset => "(" ++ e.arg base ++ " * " ++ word scale.toNat ++
      " + " ++ word offset.toNat ++ ")"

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
private def bulkTransfer (e : Emitter) (t : Trip) (b : Bulk) : Statement := Id.run do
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
  let mut finish := match b.remainder,b.destination with
    | .lastOffset homes,.view span =>
      let op := if span.step < 0 then "-" else "+"
      recover homes s!"{firstIndex e span} {op} (bytes - {span.width})"
    | .copied layout homes,destination =>
      let reverse := match destination with | .view s => decide (s.step < 0) | .append _ => false
      let last := if reverse then dst else s!"{dst} + (bytes - {layout.bytes})"
      recover homes (readValue layout last)
    | _,_ => []
  for (i,step) in b.advances do
    finish := finish ++ [Statement.text (e.place i ++ (if step < 0 then " -= " else " += ") ++
      count ++ " * " ++ word step.natAbs ++ ";")]
  finish := finish ++ [go (if b.complete then t.exit else t.body)]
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
private def appendObjects (e : Emitter) (c : ObjectTransfer) (buf : Nat)
    (lastIndex : Option Nat) : Statement := Id.run do
  let dst := e.place buf
  let limit := e.arg c.limit
  let intro : List Statement := [
    .text ("{ const size_t first = " ++ dst ++ ".len;"),
    .text s!"size_t stop = {dst}.cap;",
    .text s!"if ({limit} <= stop) stop = (size_t){limit};"]
  let publish := Statement.text s!"{dst}.len = stop;"
  let body := match c.input with
    | .copy source =>
      let src := e.place source
      let test := s!"vv_try_copy_range({dst}.data, {dst}.cap, {src}.data, {src}.len, first, stop, {word c.shape.layout.size})"
      let save := lastIndex.toList.map fun i => Statement.text s!"{e.place i} = stop - 1;"
      Statement.text s!"if (stop > {src}.len) stop = {src}.len;" :: guarded test (save ++ [publish])
    | .fill a =>
      let ty := e.layout.ctype c.element
      let fill := if c.shape.layout.size == 1 then
          "memset(data + first, (unsigned char)value, stop - first);"
        else "for (size_t j = first; j < stop; ++j) data[j] = value;"
      guarded "first < stop" [.text s!"{ty} *data = ({ty} *){dst}.data;",
        .text s!"const {ty} value = {e.arg a};", .text fill, publish]
  return Statement.join "\n" (intro ++ body ++ [.text "}"])

/-- View writes use the original loop when the entire range does not fit. -/
private def transferObjects (e : Emitter) (c : ObjectTransfer) : Statement := Id.run do
  let (dst,i,exit) ← match c.destination with
    | .append b last => return appendObjects e c b last
    | .indexed v counter exit => pure (e.place v,e.place counter,exit)
  let limit := e.arg c.limit
  let args := s!"{i}, {limit}, {word c.shape.layout.size}"
  let finish := [Statement.text s!"{i} = {limit};", go exit]
  let target := s!"{dst}.data, {dst}.len"
  match c.input with
  | .copy source =>
    let src := e.place source
    let test := s!"vv_try_copy_range({target}, {src}.data, {src}.len, {args})"
    return Statement.join "\n" (guarded test finish)
  | .fill item =>
    let init := s!"const {e.layout.ctype c.element} value = {e.arg item};"
    -- The original store uses memcpy so the caller need not align the view.
    -- Prove the whole byte extent fits before forming any addresses.
    if item matches .lit _ then
      let test := s!"{i} < {limit} && {limit} <= {dst}.len && {limit} <= SIZE_MAX / sizeof({e.layout.ctype c.element})"
      let bytes := s!"uint8_t *bytes = {dst}.data;"
      let fill := s!"for (size_t j = {i}; j < {limit}; ++j) memcpy(bytes + j * sizeof(value), &value, sizeof(value));"
      return Statement.join "\n" (guarded test (Statement.text init :: Statement.text bytes :: Statement.text fill :: finish))
    let test := s!"vv_try_fill_range({target}, &value, {args})"
    return Statement.join "\n" ([Statement.text ("{ " ++ init)] ++ guarded test finish ++ [Statement.text "}"])

private def windowGuard (e : Emitter) (limit : Arg) (w : Ordered.Window) : String := Id.run do
  let len := e.place w.view ++ ".len"
  let base := word w.fixed
  let fits := s!"{len} >= {base}"
  if w.rate == 0 then return fits
  let capacity := if w.fixed == 0 then len else s!"({len} - {base})"
  let limit := s!"{e.arg limit} <= {capacity} / {word w.rate}"
  return if w.fixed == 0 then limit else s!"({fits} && {limit})"

/-- A high bound of the form 2^b-1 lets a single test cover the group. -/
private def fitsWords (xs : List String) (high : UInt64) :=
  "(" ++ String.intercalate " | " xs ++ ") <= " ++ word high.toNat

private def fieldProbe (e : Emitter) (c : Counted) (pc : Nat) (body : Statement) : Statement := Id.run do
  let some probe := c.fields.probes[pc]? | return body
  let fields := probe.fields.toList.map fun i => e.place probe.root ++ "." ++ (e.labels probe.root).field i
  -- Insert after jump renaming. On a miss resume at the original checked PC.
  return "if (!(" ++ fitsWords fields probe.high ++ ")) " ++ go pc ++ " " ++ body

private def countedGuard (e : Emitter) (c : Counted) (minimum : Nat) (needsCount := true) : String :=
  let count := if needsCount || minimum > 1 || c.arithmetic.bounded || !c.fit.separate.isEmpty then
      [countGuard e c minimum] else []
  let inputs := if c.fields.inputs.isEmpty then [] else [fitsWords (c.fields.inputs.map e.place) c.fields.high]
  let conditions := inputs ++ (c.guards.map fun (i,n) => s!"{e.place i} == {word n.toNat}") ++
    count ++ (if c.arithmetic.bounded then [s!"laps <= {word c.arithmetic.maxLaps}"] else []) ++ c.fit.windows.toList.map (windowGuard e c.trip.limit) ++
    (c.fit.separate.toList.map (spanGuard e)).eraseDups
  if conditions.isEmpty then "true" else String.intercalate " && " conditions

private def preflight (e : Emitter) (c : Counted) (flag : String) (minimum : Nat) : Statement :=
  Statement.text ("{ uint64_t laps;\n" ++ flag ++ " = " ++ countedGuard e c minimum ++ ";\n}")

/-- Each outstanding access is a cell at the same ordinal. Its capacity
    is independent of the requested limit, even at a partial last cell. -/
private def clips (c : Counted) : Bool :=
  c.trip.step == 1 && c.trip.distance?.isSome && !c.arithmetic.bounded &&
    c.fields.inputs.isEmpty && c.guards.isEmpty && c.spans.all (counterCell c.trip.counter)

private def clippedGuard (e : Emitter) (c : Counted) : Array Statement := Id.run do
  let first := e.place c.trip.counter
  let mut start : Array Statement := #[Statement.text ("{ uint64_t stop = " ++ e.arg c.trip.limit ++ ";")]
  for s in c.spans do
    let cap := s!"{e.place s.view}.len / {word s.width}"
    start := start.push s!"if (stop > {cap}) stop = {cap};"
  start := start.push s!"uint64_t laps = stop > {first} ? stop - {first} : 0;"
  return start.push "if (laps) {"

/-- Only one instruction writes memory in this fitted loop. Its byte field
    belongs to a caller-supplied descriptor. On entry, establish that the
    descriptor itself lies outside the writable view. The original path
    covers overlap, short windows and all original failures. -/
private def storeDescriptor? (e : Emitter) (region : Region) (c : Counted) : Option Nat := do
  guard (c.spans.size == 1 && !c.motion.items.isEmpty)
  let s := c.spans[0]!
  guard (s.view < e.argumentCount && !e.supplied.val.contains s.view)
  guard (e.slots[s.view]!.ty == .mutbytes && s.step == (s.width : Int))
  let .step (.byteStore view ..) .. := e.proc.code[s.pc]! | none
  guard (s.view == view)
  let localScalar := fun (i : Nat) => i >= e.argumentCount && e.slots[i]!.ty.isScalar &&
    !e.fieldHomes.contains i && (e.sharedInput? i).isNone
  guard (region.members.all fun pc => match e.proc.code[pc]! with
    | .jump _ | .step (.cmp ..) .. => true
    | .step (.set i _) .. | .step (.bin _ i ..) .. => localScalar i
    | .step (.byteStore ..) .. => pc == s.pc
    | _ => false)
  return s.view

private def emitCounted (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (region : Region) (c : Approved e.proc region) (holds : c.supported e.elisions.descriptors)
    (version minimum : Nat) (fold : List Statement) (split : Option (PLift (clips c)) := none) : Result Statement := do
  let t := c.trip
  if let some bulk := c.bulk then
    return Statement.join "\n" ["{ uint64_t laps;", "if (" ++ countedGuard e c minimum ++ ") {",
      bulkTransfer e t bulk, "}", "}"]
  let stem := s!"{label region.header}_ordered_{version}_"
  let block := fun pc : Nat => stem ++ toString pc
  let cached := fun i : Nat => stem ++ "word_" ++ toString i
  let descriptor := if split.isNone && fold.isEmpty then (storeDescriptor? e region c).map e.place else none
  let saved := stem ++ "dst"
  let viewName := descriptor.map fun _ => saved
  let step := fun pc op yes no gate =>
    let reuseDivisor := fun src d =>
      e.invariantRegister pc d && !e.invariantRegister pc (.reg src) &&
        !c.guards.any (fun (slot,_) => d == .reg slot)
    let plan := Instructions.arithmetic op pc yes c.arithmetic.highZero reuseDivisor
    emitOp e cleanup pc op yes no mode gate (arithmetic := plan) (writeView? := viewName)
  if c.motion.items.isEmpty then
    let names := region.members.foldl (init := ({} : Std.HashMap String String)) fun m pc =>
      m.insert (label pc) (block pc)
    let bounded := c.spans.attach.foldl (fun sites s => GuardedAccess.stream sites c holds s) {}
    let body ← region.members.mapM fun pc => do
      let stmt ← match e.proc.code[pc]! with
        | .jump dst => pure (go dst)
        | .step op yes no =>
          if op matches .cmp .. && c.arithmetic.taken pc then pure (go yes)
          else step pc op yes no bounded[pc]?
        | _ => throw "terminal instruction in a counted loop"
      return Statement.mark (block pc) ++ " " ++ fieldProbe e c pc (stmt.mapJumps (fun name => names.getD name name))
    let decl := if minimum > 1 || c.arithmetic.bounded || !c.fit.separate.isEmpty then "{ uint64_t laps;" else "{"
    return Statement.join "\n" ([Statement.text decl, "if (" ++ countedGuard e c minimum false ++ ") {"] ++ fold ++ [
      Statement.jump (block region.header)] ++ body.toList ++ (["}", "}"] : List Statement))
  let next := stem ++ "next"
  let names := region.members.foldl (init := ({} : Std.HashMap String String)) fun m pc =>
    m.insert (label pc) (if pc == region.header then next else block pc)
  let rename := fun name => names.getD name name
  let mut positions : Std.HashMap (Arg × Int × Int × Int) String := {}
  let mut sites : GuardedAccess.Sites e.proc e.elisions.descriptors := {}
  let mut cursors : Array (String × Span) := #[]
  for field in c.spans.attach do
    let s := field.val
    let original := (Optimizer.Access.atInstr e.proc.code[s.pc]!).map (·.index)
    if s.scale == 1 && s.offset == 0 && original == some s.base then
      sites := GuardedAccess.stream sites c holds field (some (e.arg s.base))
      continue
    let key := (s.base,s.scale,s.offset,s.step)
    let position ← match positions[key]? with
      | some name => pure name
      | none => do
        let name := stem ++ "index_" ++ toString cursors.size
        cursors := cursors.push (name,s)
        positions := positions.insert key name
        pure name
    sites := GuardedAccess.stream sites c holds field (some position)
  let disjoint := descriptor.elim "" fun src =>
    s!" && !vv_byte_ranges_overlap(&{src}, sizeof({src}), {src}.data, {src}.len)"
  let mut body : Array Statement := if split.isSome then clippedGuard e c else #[
    "{ uint64_t laps;", "if (" ++ countedGuard e c minimum ++ disjoint ++ ") {"]
  if let some src := descriptor then body := body.push s!"const vv_mutbytes {saved} = {src};"
  body := body ++ fold.toArray
  for (name,s) in cursors do body := body.push s!"uint64_t {name} = {firstIndex e s};"
  for (item,i) in c.motion.items.toList.zipIdx do
    body := body.push s!"uint64_t {cached i} = {initialWord e cached item.init};"
  if split.isSome then body := body ++ (LoopLanes.independence true).map Statement.text
  body := body ++ #[Statement.text "for (uint64_t lap = 0; lap < laps; ++lap) {", Statement.jump (block region.header)]
  for pc in region.members do
    let stmt ← if pc == t.test then do
      let enter := Statement.jump (rename (label t.body))
      pure (if t.postTest then "if (lap + 1 == laps) " ++ go t.exit ++ " " ++ enter else enter)
    else match e.proc.code[pc]! with
      | .jump dst => pure (Statement.jump (rename (label dst)))
      | .step op yes no => do
        let original ← if op matches .cmp .. && c.arithmetic.taken pc then pure (go yes) else if let some (i,item) := c.motion.at? pc then
          pure (Statement.text s!"{e.place item.dst} = {cached i}; " ++ go yes)
        else step pc op yes no sites[pc]?
        pure (original.mapJumps rename)
      | _ => throw "terminal instruction in a counted loop"
    body := body.push (e.atPC pc (Statement.mark (block pc) ++ " " ++ fieldProbe e c pc stmt))
  body := body.push (Statement.mark next ++ " ;")
  for (name,s) in cursors do
    if s.step != 0 then
      body := body.push (name ++ (if s.step < 0 then " -= " else " += ") ++ word s.step.natAbs ++ ";")
  for (item,i) in c.motion.items.toList.zipIdx do
    if item.delta != 0 then body := body.push s!"{cached i} += {word item.delta.toNat};"
  let finish := if split.isSome then Statement.text "" else go t.exit
  return Statement.join "\n" (body.toList ++ ([ "}", finish, "}", "}"] : List Statement))

private def emitMotion (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (region : Region) (motion : Motion.Plan) : Result Statement := do
  let stem := s!"{label region.header}_motion_"
  let cached := fun i : Nat => stem ++ "word_" ++ toString i
  let init := stem ++ "init"
  let advance := stem ++ "advance"
  let block := fun (phase : String) (pc : Nat) => stem ++ phase ++ toString pc
  let lap (phase back : String) (items : Motion.Plan) := do
    let names := region.members.foldl (init := ({} : Std.HashMap String String)) fun m pc =>
      m.insert (label pc) (if pc == region.header then back else block phase pc)
    let body ← region.members.mapM fun pc => do
      let ins := e.proc.code[pc]!
      let stmt ← match ins with
        | .jump dst => pure (go dst)
        | .step op yes no =>
          if let some (i,item) := items.at? pc then
            pure (Statement.text (e.place item.dst ++ " = " ++ cached i ++ "; ") ++ go yes)
          else emitOp e cleanup pc op yes no mode
        | _ => throw "terminal instruction in a motion region"
      return e.atPC pc (Statement.mark (block phase pc) ++ " " ++ stmt.mapJumps (fun s => names.getD s s))
    return Statement.join "\n" body.toList
  let mut body : Array Statement := #["{"]
  let first ← match Motion.entryBody? e.proc region, e.proc.code[region.header]! with
    | some dst, .step op yes no => do
      let test ← emitOp e cleanup region.header op yes no mode
      body := body.push (test.retarget (label dst) init)
      pure dst
    | _,_ => do
      body := body.push (Statement.jump (block "first_" region.header))
      body := body.push (← lap "first_" init {})
      pure region.header
  body := body.push (Statement.mark init ++ " ;")
  for (item,i) in motion.items.toList.zipIdx do
    body := body.push s!"uint64_t {cached i} = {initialWord e cached item.init};"
  body := body.push (Statement.jump (block "lap_" first))
  body := body.push (← lap "lap_" advance motion)
  body := body.push (Statement.mark advance ++ " ;")
  for (item,i) in motion.items.toList.zipIdx do
    if item.delta != 0 then body := body.push s!"{cached i} += {word item.delta.toNat};"
  return Statement.join "\n" (body.toList ++ [Statement.jump (block "lap_" region.header),"}"])

def render (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (plan : Ordered.Plan e.proc) (minimum := 0) : Result Statement :=
  match plan with
  | .shared region c => pure (preflight e c (GuardedAccess.spanFlag region.header) minimum)
  | .motion region scratch => emitMotion e cleanup mode region scratch
  | .objects _ transfer _ => pure (transferObjects e transfer)
  | .elements region m => emitElements e cleanup mode region m minimum
  | .counted region variants => do
    let fold := ((Loops.StreamFold.select? e.effects e.proc region).map (StreamFold.render e)).toList
    let code ← variants.toList.zipIdx.mapM fun (c,i) =>
      if holds : c.supported e.elisions.descriptors then emitCounted e cleanup mode region c holds i minimum (if i == 0 then fold else [])
      else pure (Statement.text "")
    return Statement.join "\n" code

/-- Remember the highest-scoring displaced scalar schedule at each header. -/
def alternatives (choice : Selection p stored) : Std.HashMap Nat Nat := Id.run do
  let mut best : Std.HashMap Nat Nat := {}
  for i in [:choice.offers.size] do
    let o := choice.offers[i]!
    if choice.dispositionAt i == .overlap && o.kind != .lanes &&
        (best[o.entry]?).all (fun j => choice.quotes[i]!.score > choice.quotes[j]!.score) then
      best := best.insert o.entry i
  return best

/-- Use the selected scalar alternative on inputs outside a specialized
    set of lane plans, with its original break-even count. -/
def displaced (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (choice : Selection e.proc e.storedWords) (alternatives : Thunk (Std.HashMap Nat Nat))
    (entry : Nat) : Result Statement := do
  let some i := alternatives.get[entry]? | return .text ""
  let offer := choice.offers[i]!
  let .ordered plan := offer.implementation | return .text ""
  unless offer.kind == .ordered do return .text ""
  let body ← render e cleanup mode plan (offer.minimumTrips choice.prices)
  return Statement.text " else {\n" ++ body ++ "\n}"

/-- Share one counted loop for the full range and a shortened prefix.
    The original header handles the first incomplete row. -/
def planes? (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (choice : Selection e.proc e.storedWords) (alternatives : Thunk (Std.HashMap Nat Nat))
    (plan : Lanes.Plan e.proc) : Option (Result Statement) := do
  guard (plan.splitsWords && plan.expandedInstructions == 0 && !plan.hasGather)
  let i ← alternatives.get[plan.header]?
  let offer := choice.offers[i]!
  let .ordered ordered@(.counted r #[c]) := offer.implementation | none
  guard (offer.cost.trips.isNone && c.bulk.isNone && !c.motion.items.isEmpty &&
    ordered.coversAccesses (fun pc => e.inBounds pc mode))
  guard (plan.independentPlanes e.admittedByteLoans)
  if h : c.supported e.elisions.descriptors ∧ clips c then
    return emitCounted e cleanup mode r c h.1 0 0 [] (some ⟨h.2⟩)
  else none

end Vive.Core.Native.LoopOrdered
