-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Native.LoopLanes
import Vive.Core.Optimize.Loops.Lanes.Pitched

namespace Vive.Core.Native.RepeatedLanes

open Vive.C (Statement)
open Loops.Lanes

private def steps (e : Emitter) (cleanups : List (List Nat)) (mode : Optimizer.Body)
    (header : Nat) (path : Array (Nat × Op × Nat × Nat)) : Result Statement := do
  let mut body := Statement.text ""
  for (pc,op,yes,no) in path do
    let next := s!"repeat{header}_{pc}"
    let step ← Instructions.emitOp e cleanups pc op yes no mode
    body := body ++ "\n" ++ step.retarget (C.label yes) next ++ "\n" ++ Statement.mark next ++ ";"
  return body

/-- Fit each stream at its own pitch. In overlapping views, equal pitches
    preserve the relation between corresponding windows across rows.
    The original row order permits later rows to observe earlier stores. -/
def pitched (e : Emitter) (plan : Plan e.proc) (m : PitchedMap plan)
    (cleanups : List (List Nat)) (mode : Optimizer.Body) (minimum : Nat) : Result Statement := do
  let writes := plan.writebacks.filter fun (slot, _) => !e.discardedDivResults.contains slot
  let place := LoopLanes.boundPlace e plan
  let schedule := LoopLanes.grouping plan
  unless plan.fittedMap && !schedule.effects.mayRefuse do return ""
  let scalar := fun batch => LoopLanes.group? e plan writes batch (place := place) (paired := true) (wholeRows := true)
  let rowPlan := if schedule.direct then {schedule with batch := .fitted "columns"} else schedule
  let some group := scalar rowPlan | return ""
  let row := e.place m.row
  let dst := m.pair.dst
  let bytes := fun (s : Span) => s!"columns * UINT64_C({s.scale})"
  let widest := m.pair.widest
  let output := e.arg m.out
  let mut fits := #[s!"columns <= (uint64_t){place widest.view}.len / UINT64_C({widest.scale})"]
  if plan.hasFloat && !e.admittedFP then fits := fits.push "vv_ieee_admitted()"
  for t in m.tests do fits := fits.push (C.compare t.cmp (e.arg t.left) (e.arg t.right))
  let mut apart := #[]
  for ⟨s,h⟩ in m.pair.spans.attach do
    let (stride,start) := m.origin s h
    let first := e.arg start
    let pitch := if stride == m.pitch then "pitch" else e.arg stride
    let src := place s.view
    fits := fits.push s!"vv_byte_windows_fit((uint64_t){src}.len, {first}, {bytes s}, {pitch}, rows)"
    let relative := fun () =>
      let same := if s.sameStride dst then s!"{first} == {output} || " else ""
      s!"({same}{first} >= {output} + {bytes dst} || {output} >= {first} + {bytes s})"
    if s.view == dst.view then
      if stride != m.pitch then apart := apart.push s!"{pitch} == pitch"
      if start != m.out then apart := apart.push (relative ())
    else if let some choice := plan.selectsOutput? e.admittedByteLoans s.view dst.view then
      let t := choice.test
      let take := C.compare t.cmp (e.arg t.left) (e.arg t.right)
      let separate := if choice.primaryOnTrue then take else s!"!({take})"
      let shared := if stride == m.pitch then relative () else s!"({pitch} == pitch && {relative ()})"
      apart := apart.push s!"({separate} || {shared})"
    else if (plan.disjoint? e.admittedByteLoans s.view dst.view).isNone then
      let target := place dst.view
      let all := s!"!vv_byte_ranges_overlap({src}.data, {src}.len, {target}.data, {target}.len)"
      let one := s!"({src}.data + {first})"
      let two := s!"({target}.data + {output})"
      let same := if s.sameStride dst then s!"{one} == {two} || " else ""
      let current := s!"{same}!vv_byte_ranges_overlap({one}, {bytes s}, {two}, {bytes dst})"
      apart := apart.push s!"({all} || ({pitch} == pitch && ({current})))"
  -- A fitted range consumes a whole row. A fixed batch repeats only
  -- when it divides the row. Otherwise the clipped inner loop handles
  -- full batches and its own tail with the same status observations.
  let advance := fun (n : String) => plan.cursors.map fun i => s!"      {e.place i} += {n};"
  let groups := fun (width : String) (body : Array String) =>
    #["      do {"] ++ body ++ advance width ++
      #["      } while (" ++ e.place plan.counter ++ " < columns);"]
  let width := rowPlan.batch.extent
  let mut exact := if rowPlan.direct then #[] else #[s!"  if (columns % {width} == 0)"]
  let mut lines := if rowPlan.direct then group ++ advance width else groups width group
  if plan.hasFloat then
    let some replay := if rowPlan.direct then scalar schedule.replay else some group | return ""
    let some (target,packed) := PackedLanes.group? plan writes place e.arg (fun () => replay) | return ""
    if rowPlan.direct then
      exact := #["#if " ++ target, "  if (columns % VV_IEEE_LANES == 0)", "#endif"]
    lines := #["#if " ++ target] ++ groups "VV_IEEE_LANES" packed ++ #["#else"] ++ lines ++ #["#endif"]
  let preamble := #[s!"if ({row} < {e.arg m.rows} && {e.arg plan.limit} >= UINT64_C({max 1 minimum})) " ++ "{",
    s!"  const uint64_t rows = {e.arg m.rows}, columns = {e.arg plan.limit}, pitch = {e.arg m.pitch};"] ++ LoopLanes.bindChoices e plan ++ exact ++ #[
    "  if (" ++ String.intercalate " &&\n      " (fits ++ apart).toList ++ ") {",
    s!"    for (; {row} < rows; ++{row}) " ++ "{"]
  let setup ← steps e cleanups mode plan.header m.setup
  return Statement.text (String.intercalate "\n" preamble.toList) ++ setup ++
    "\n" ++ Statement.text (String.intercalate "\n" lines.toList) ++
    "\n    }\n    " ++ Statement.jump (C.label m.exit) ++ "\n  }\n}\n"

/-- A single full group updates the same bytes on every visit. Execute the
    existing group on a private copy and commit it before the next word
    instruction. Recheck all input spans at each visit: a short row resumes
    at the ordinary entry with every earlier store and writeback intact. -/
def render (e : Emitter) (plan : Plan e.proc) (cleanups : List (List Nat))
    (mode : Optimizer.Body) (minimum : Nat) : Result Statement := do
  unless plan.streams.choices.isEmpty && plan.fittedMap && plan.reductions.isEmpty && plan.body.terms.any Term.binary32 &&
      !plan.body.ambient && plan.body.directBinary &&
      !plan.body.terms.any (fun t => t matches .gather ..) do return ""
  let some (dst,_) := plan.body.singleStore? | return ""
  unless dst.contiguous && dst.base.isNone && dst.offset == 0 && dst.cursor == plan.counter &&
      plan.body.reads.contains dst && plan.body.reads.all (fun s => s.view != dst.view || s == dst) &&
      (plan.separationRules e.admittedByteLoans).all (fun (s,rule) =>
        s == dst || rule matches .disjointViews | .admittedLoans) do return ""
  let some path := plan.returnPath? | return ""
  let dest := e.place dst.view
  let place := fun i => if i == dst.view then "tile" else e.place i
  let writes := plan.writebacks.filter fun (slot, _) => !e.discardedDivResults.contains slot
  let some scalar := LoopLanes.group? e plan writes (LoopLanes.grouping plan).replay none place | return ""
  let some (target,packed) := PackedLanes.group? plan writes place e.arg (fun () => scalar) | return ""
  let whole := s!"{e.arg (.reg plan.counter)} == 0 && {e.arg plan.limit} == VV_IEEE_GROUP"
  let bytes := s!"VV_IEEE_GROUP * {dst.layout.bytes}"
  let controls := if e.admittedFP then "" else " && vv_ieee_admitted()"
  let mut lines := #[s!"if ({whole} && VV_IEEE_GROUP >= {minimum} && {dest}.len >= {bytes}{controls}) " ++ "{",
    s!"  uint8_t carry[{bytes}];",
    "  vv_mutbytes tile = {carry, " ++ dest ++ ".len};",
    s!"  (memcpy)(carry, {dest}.data, sizeof carry);",
    "  for (;;) {", s!"    if (!({whole})) break;",
    "    uint64_t lane_count = VV_IEEE_GROUP;"]
  for span in plan.spans do
    lines := lines.push (span.cClipPrefix e.arg (e.place span.view ++ ".len"))
  lines := lines ++ #["    if (lane_count != VV_IEEE_GROUP) break;", "#if " ++ target] ++
    packed ++ #["#else"] ++ scalar ++ #["#endif", s!"    (memcpy)({dest}.data, carry, sizeof carry);"]
  for c in plan.cursors do lines := lines.push s!"    {e.place c} += VV_IEEE_GROUP;"
  let body := Statement.text (String.intercalate "\n" lines.toList)
  return body ++ (← steps e cleanups mode plan.header path) ++ "\n  }\n}\n"

-- Column packs run independent feedback chains. For a short last tile
-- the head and tail overlap. A duplicate cell has the same seed, updates
-- and status flags. Two 8-byte halves share a 16-byte arithmetic pack.
private def tileParts (fmt : IEEE.Precision) (op : IEEE.Binary) (choice : MaskedChoice)
    (lanes : Nat) : Array String := Id.run do
  let bits := fmt.width
  let bytes := bits/8
  let real := if bytes == 4 then "float" else "double"
  let pair := lanes > 1
  let size := lanes * bytes
  let join := pair && size < 16
  let reg := if join then 16 else min size 16
  let wide := size > 16
  let capacity := if wide then "(__alignof__(group) == sizeof(group) ? sizeof(group) : 16)" else toString reg
  let count := (if pair then 2*size else size) / reg
  let vector := if pair then s!" __attribute__((vector_size({capacity})))" else ""
  let constant := fun (n : UInt64) => s!"UINT{bits}_C({n})"
  let test := s!"(v & {constant choice.mask}) > {constant choice.limit}"
  let value := constant choice.replacement
  let select := if pair then s!"word m = (word)({test}); v = (v & ~m) | ({value} & m);"
    else s!"if ({test}) v = {value};"
  let group := if wide then #[s!"typedef {real} group __attribute__((vector_size({size})));"] else #[]
  let mut start := group ++ #[s!"typedef {real} lane{vector};", s!"typedef uint{bits}_t word{vector};", "uint64_t pos = first;"]
  if pair then start := start.push s!"size_t tail = (columns - {lanes}) * {bytes};"
  let mut fold := #["for (uint64_t row = 1; row < rows; ++row) {", "pos += pitch;"]
  let mut finish := #["}"]
  for i in [:count] do
    let offset := (if i*reg < size then "" else " + tail") ++ s!" + {(i*reg)%size}"
    -- A native group can span several naturally aligned subtiles. When
    -- the full-width lane fits, only the first slot in each group remains.
    let present := if wide && (i * reg) % size != 0 then "if (sizeof(lane) == 16) " else ""
    let read := fun (dst : String) => if join then
      #[s!"lane {dst};", "{ uint64_t lo, hi; (memcpy)(&lo, src+pos, 8); (memcpy)(&hi, src+pos+tail, 8);",
        "uint64_t both[2] = {lo,hi}; (memcpy)(&" ++ dst ++ ", both, 16); }"]
      else #[s!"lane {dst}; {present}(memcpy)(&{dst}, src + pos{offset}, sizeof(lane));"]
    let write := if join then #["(memcpy)(dst, &v, 8); (memcpy)(dst + tail, (uint8_t *)&v + 8, 8);"]
      else #[s!"(memcpy)(dst{offset}, &v, sizeof v);"]
    start := start ++ read s!"acc{i}"
    fold := fold ++ read s!"term{i}" ++ #[s!"{present}acc{i} = acc{i} {op.symbol} term{i};"]
    finish := finish ++ #[present ++ "{",s!"word v; (memcpy)(&v, &acc{i}, sizeof v);",select] ++ write ++ #["}"]
  return start ++ fold ++ finish

/-- Fuse the seed, pitched updates and final masked selection. Each
    destination lane sees the same ordered arithmetic, and the payload
    choice becomes private until the final normalization. -/
def seededTile (e : Emitter) (seed update : Plan e.proc) (m : SeededTile seed update)
    (finish : TileFinish) : Statement := Id.run do
  let src := e.place m.src.view
  let dst := e.place m.dst.view
  let bytes := m.precision.width / 8
  let high := 64 / bytes
  let mut test := #[
    s!"{e.place seed.counter} == 0", "rows", "columns",
    s!"columns <= {dst}.len / {bytes}", s!"vv_byte_windows_fit({src}.len, first, columns * {bytes}, pitch, rows)"]
  unless e.admittedFP do test := test.push "vv_ieee_admitted()"
  unless (update.disjoint? e.admittedByteLoans m.src.view m.dst.view).isSome do
    test := test.push s!"!vv_byte_ranges_overlap({src}.data, {src}.len, {dst}.data, {dst}.len)"
  let mut lines := #[
    "\n#if " ++ Target.speed ++ " && defined(VV_IEEE_FLOAT_REGISTER) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__",
    "{", s!"uint64_t columns = {e.arg seed.limit}, first = {e.arg m.first};",
    s!"const uint64_t rows = {e.arg m.rows}, pitch = {e.arg m.pitch};",
    "if (" ++ String.intercalate " && " test.toList ++ ") {", "const uint64_t env = vv_ieee_group();",
    s!"const uint8_t *src = VV_IEEE_CAPTURE(env, {src}.data);",
    s!"uint8_t *dst = VV_IEEE_CAPTURE(env, {dst}.data);",
    "const uint64_t total = columns;", "do {", "const uint64_t left = columns;",
    s!"if (columns > {high*2}) columns = {high*2};"]
  for j in (List.range (high.log2 + 1)).reverse do
    let n := 2 ^ j
    let start := if n == high then "" else "else "
    let compare := if n == 2 then ">=" else ">"
    let branch := if n == 1 then "" else s!"if (columns {compare} {n}) "
    lines := lines ++ #[start ++ branch ++ "{"] ++ tileParts m.precision m.op finish.select n ++ #["}"]
  lines := lines ++ #["VV_IEEE_OBSERVE_BYTES(dst);","if (left == columns) break;",
    s!"first += columns * {bytes}; dst += columns * {bytes};","columns = left - columns;", "} while (1);",
    s!"{e.place seed.counter} = total;",s!"{e.place m.row} = rows;"]
  lines := lines.push s!"{e.place finish.counter} = total;"
  return Statement.text (String.intercalate "\n" lines.toList ++ "\n") ++ Statement.jump (C.label finish.exit) ++ "\n}\n}\n#endif\n"

end Vive.Core.Native.RepeatedLanes
