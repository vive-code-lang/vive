-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneAccess
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.LaneSchedule
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.Core.CByteIO

namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

/-- Declare group state, update it on each lap and publish the result. -/
structure Output where
  init : Array String := #[]
  lap : Array String := #[]
  finish : Array String := #[]

namespace Output

/-- The value contributing one flag may keep selected bits of a cell. -/
private def flagCell? (body : Body) (v : Value) : Option (Span × Option UInt64) := do
  let .term i := v | none
  match ← body.terms[i]? with
  | .read s => return (s, none)
  | .binary .band (.term j) (.literal m) | .binary .band (.literal m) (.term j) =>
    let .read s ← body.terms[j]? | none
    return (s, some m)
  | _ => none

/-- A fitted flag fold reads a full row. Compare at its unsigned cell
    width before narrowing the predicates to bytes for the mask pack.
    Larger batches keep the host's ordinary lane tiling. -/
def comparisonFlags? (plan : Plan p) (mask : Option (Nat × FlagFold))
    (source : Nat → String) (arg : Arg → String) : Option (Array String) := do
  let (n, .pack (.term i)) ← mask | none
  guard (n ≤ 32 && !plan.hasFloat)
  let .select test (.literal yes) (.literal no) ← plan.body.terms[i]? | none
  guard (yes ≤ 1 && no ≤ 1 && yes != no)
  let operands (lane other : Value) (reverse : Bool) := do
    let (span, keep?) ← flagCell? plan.body lane
    let key ← other.arg?
    return (span, keep?, key, reverse)
  let (span, keep?, key, reverse) ← operands test.left test.right false <|> operands test.right test.left true
  guard (span.contiguous && [ByteLayout.u8, .u16le, .u32le, .u64le].contains span.layout)
  if let .reg k := key then guard (!plan.cursors.contains k)
  let cmp (lane key : String) :=
    let both := if reverse then C.compare test.cmp key lane else C.compare test.cmp lane key
    if test.takeTrue == (yes == 1) then "(" ++ both ++ ")" else "!(" ++ both ++ ")"
  let bits := span.layout.bytes * 8
  let ty := s!"uint{bits}_t"
  let lane := match keep? with
    | none => "values"
    | some m => s!"(values & ({ty}){arg (.lit m)})"
  let pred := cmp lane s!"({ty})key"
  let flags := s!"__builtin_convertvector(-(cells)({pred}), octets)"
  -- Every cell is less than an oversized key. The same relation on
  -- 0 and 1 gives the uniform result before narrowing that key.
  let truth := if bits == 64 then flags else s!"key > UINT{bits}_MAX ? (octets)(uint8_t)({cmp "0" "1"}) : {flags}"
  return #[
    s!"        typedef {ty} cells __attribute__((ext_vector_type({n})));",
    s!"        typedef uint8_t octets __attribute__((ext_vector_type({n})));",
    s!"        const uint64_t key = {arg key};",
    "        cells values;",
    s!"        (memcpy)(&values, {span.cAddress source arg}, sizeof values);",
    s!"        octets truth = {truth};",
    "        (memcpy)(flags, &truth, sizeof truth);"]

private def combine (op : Combine) (a b : String) :=
  op.apply (fun bin => C.binary bin a b)
    s!"(({a}) < ({b}) ? ({a}) : ({b}))" s!"(({a}) < ({b}) ? ({b}) : ({a}))"

def registers (frame : LaneFrame p) (exprs : Syntax) (fitted : Bool)
    (mask : Option (Nat × FlagFold)) : Output := Id.run do
  let mut init := frame.writes.map fun (i,_) => s!"      uint64_t last{i} = 0;"
  let mut finish := frame.writes.map fun (i,_) => s!"      {frame.place i} = last{i};"
  let mut lap := #[]
  for r in frame.plan.reductions do
    let dst := frame.place r.slot
    let part := s!"part{r.slot}"
    match mask with
    | some (_, .zero) =>
      finish := finish.push s!"      {dst} = 0;"
      continue
    | some (bits, .pack flag) =>
      init := init.push s!"      uint8_t flags[{bits}];"
      lap := lap.push s!"        flags[lane] = {exprs.value frame.plan flag};"
      finish := finish ++ #[s!"      uint{bits}_t {part};", s!"      VV_PACK_FLAGS({bits}, flags, {part});"]
    | none =>
      let bits := r.partialBits frame.plan fitted
      let value := r.op.identity.toNat % 2^bits
      let seed := if value == 0 then "0" else s!"UINT64_C({value})"
      init := init.push s!"      uint{bits}_t {part} = {seed};"
      lap := lap.push s!"        {part} = {combine r.op part (exprs.value frame.plan r.value)};"
    finish := finish.push s!"      {dst} = {combine r.op (frame.arg (.reg r.slot)) part};"
  return {init, lap, finish}

/-- Staged floating results are observed before checking for refusal.
    Each table result gets its own barrier to preserve row independence. -/
def observations (plan : Plan p) (schedule : Grouping) (minBits : Nat) : Output := Id.run do
  let terms := schedule.effects.observe
  if terms.isEmpty then return {}
  if schedule.direct then
    return {lap := terms.map fun i => s!"        VV_IEEE_OBSERVE(lv{i});"}
  let rows := if plan.tables.isEmpty then terms.size else 1
  let name := fun (i : Nat) => if i == 0 then "observed" else s!"observed{i}"
  let bounds := plan.wordBounds.get
  let bits := terms.foldl (fun w i => max w (storageBits (StoredWord.decode bounds[i]!))) minBits
  let field := s!"uint{bits}_t bits[{rows}][{schedule.batch.capacity}]"
  let zero := if schedule.batch matches .checked _ then " = {0}" else ""
  let mut init := #[]
  let mut finish := #[]
  for i in [:terms.size / rows] do
    init := init.push ("      struct { " ++ field ++ "; } " ++ name i ++ zero ++ ";")
    finish := finish.push s!"      VV_IEEE_OBSERVE_GROUP({name i});"
  let lap := terms.mapIdx fun i term =>
    s!"        {name (i / rows)}.bits[{i % rows}][lane] = lv{term};"
  return {init := init.reverse, lap, finish}

/-- Stage adjacent fields in source order when a group can refuse.
    A fitted, guarded or prechecked group writes directly. -/
def stores (plan : Plan p) (schedule : Grouping) (fields : Array (Span × Value))
    (exprs : Syntax) (source : Nat → String) (paired : Bool) (move : Option FieldMove) : Output := Id.run do
  let some (first,_) := fields[0]? | return {}
  let direct := schedule.direct || (schedule.batch matches .checked _ | .guarded)
  -- When arithmetic needs a separate observer, leave the stores at their
  -- element width so both live vectors can stay in registers.
  let bulk := fields.size == 1 && first.contiguous && schedule.effects.observe.isEmpty
  let address := fun (s : Span) => s.cAddress source exprs.word (some "lane")
  let mut width := 0
  let mut lap := #[]
  let mut copies := #[]
  for (span,v) in fields do
    let offset := width
    width := width + span.layout.bytes
    if !direct && !bulk then
      copies := copies.push s!"        (memcpy)({address span}, lane_bytes[lane] + {offset}, {span.layout.bytes});"
    let out := exprs.value plan v
    if let some (.descending t) := move then
      -- The streams are disjoint and the layouts match, even for partial words.
      lap := lap.push s!"        (memcpy)({address span}, {address t.source}, {span.layout.bytes});"
    else if span.layout == .u8 then
      let dst := if direct then s!"{source span.view}[{exprs.index span (some "lane")}]" else s!"lane_bytes[lane][{offset}]"
      lap := lap.push s!"        {dst} = (uint8_t){out};"
    else
      let dst := if direct then address span else s!"lane_bytes[lane] + {offset}"
      if fields.size > 1 then lap := lap.push "        {"
      if schedule.direct && paired && span.layout != span.paired.layout then
        -- The prefix fits a full little-endian pair. Replace only its low field.
        let pair := span.paired.layout
        let bits := span.layout.bytes * 8
        lap := lap.appendList (readElement pair dst)
        lap := lap.push s!"        value = (value & ~(uint64_t)UINT{bits}_MAX) | (uint{bits}_t)({out});"
        lap := lap.appendList (writeElement pair dst)
      else
        lap := (lap.push s!"        const uint64_t value = {out};").appendList (writeElement span.layout dst)
      if fields.size > 1 then lap := lap.push "        }"
  if direct then return {lap}
  let count := schedule.batch.extent
  -- Keep vector-sized transfers aligned on alternate stacks as well.
  let init := #[s!"      alignas({count} * {width} >= 64 ? 64 : 1) uint8_t lane_bytes[{count}][{width}];"]
  let finish := if bulk then
    #[s!"      (memcpy)({first.cAddress source exprs.word}, lane_bytes, sizeof lane_bytes);"]
    else #[s!"      for (uint64_t lane = 0; lane < {count}; ++lane)" ++ " {"] ++ copies ++ #["      }"]
  return {init, lap, finish}

end Output
end Vive.Core.Native.LoopLanes
