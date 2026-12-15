-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.SignedLanes

namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

/-- Keep staged floating predicates wide enough to vectorize with their operands. -/
def Grouping.predicateBits (g : Grouping) := if g.effects.staged then 32 else 8

namespace Bindings

def prepare (frame : LaneFrame p) (schedule : Grouping) (paired share : Bool) : Bindings p :=
  let plan := frame.plan
  let casts := schedule.speculativeCasts
  let inputs := LaneInputs.bind frame "lane_env" (share && !casts) (schedule.direct && schedule.tables != .indirect)
  {toLaneFrame := frame, schedule, inputs, paired, fields := plan.body.fields,
   narrow := SignedLanes.ranges? plan, facts := plan.castFacts,
   choiceBounds := Thunk.mk fun _ => plan.operandBounds frame.slots frame.storedWords}

/-- Keep a bit field at the width of the operation that consumes it.
    Stop at narrow arithmetic: its smaller lanes can be useful. -/
private def laneWidths (plan : Plan p) (fields : Array (Span × Value))
    (used : Array Bool) (folded : Array (Option String)) : Array Nat := Id.run do
  let terms := plan.body.terms
  if plan.hasGather then
    let mut widths := Array.replicate terms.size 8
    for term in terms do
      if let .gather _ _ (.term j) := term then widths := widths.set! j 64
    return widths
  let some (out,_) := fields[0]? | return #[]
  let bytes := out.layout.bytes
  unless [2,4,8].contains bytes && plan.body.reads.all (·.layout.bytes == bytes) &&
      fields.all (·.1.layout.bytes == bytes) do return #[]
  let bits := bytes * 8
  let demand := fun (widths : Array Nat) (v : Value) => Id.run do
    let .term i := v | return widths
    -- The folded operation already uses 32-bit operands.
    if folded[i]!.isSome then return widths.set! i (min bits 32)
    let .binary op .. := terms[i]! | return widths
    return if op matches .band | .bor | .xor | .shl | .shr then widths.set! i bits else widths
  let mut widths := Array.replicate terms.size 8
  let bounds := plan.wordBounds.get
  for j in [:terms.size] do
    let i := terms.size - 1 - j
    if used[i]! && (widths[i]! == bits || bits ≤ storageBits (StoredWord.decode bounds[i]!)) then
      widths := terms[i]!.operands.foldl demand widths
  return widths

/-- Load a full native cell. A paired prefix may read a wider element
    while binding only the original field's bits. -/
private def cell? (b : Bindings p) : Term → Option (Nat × ByteLayout × String)
  | .read s => do
    guard ([2,4,8].contains s.layout.bytes)
    let layout := if b.paired then s.paired.layout else s.layout
    return (8*s.layout.bytes, layout, s.cAddress b.inputs.source b.arg (some "lane"))
  | .gather view layout index => do
    guard ([2,4,8].contains layout.bytes)
    return (8*layout.bytes, layout, s!"{b.inputs.source view} + {b.value index}")
  | _ => none

def terms? (b : Bindings p) (used : Array Bool) (writes : Array (Nat × Value)) : Option (Array String) := do
  let plan := b.plan
  let cap := plan.operandCap b.storedWords
  let bounds := plan.wordBounds.get
  -- Guarded casts stop at the first failing lap, before any of its effects.
  let check := fun valid => if b.schedule.batch matches .guarded then
    s!"        if (!{valid}) " ++ "{ lane_count = lane; break; }"
    else s!"        lane_ok &= {valid};"
  let (live, folded) := SignedLanes.projections b cap used writes
  let widths := if b.schedule.direct then laneWidths plan b.fields used folded else #[]
  let mut terms := #[]
  for h : i in [:plan.body.terms.size] do
    unless live[i]! do continue
    let node := plan.body.terms[i]
    match node with
    | .fromInt32 _ signed x =>
      if plan.checkConversion node then
        let value := b.value x
        let offset := if signed then signed32Offset value else value
        terms := terms.push (check s!"({offset} <= UINT32_MAX)")
    | .trunc p k x =>
      unless b.schedule.batch matches .checked _ do
        terms := terms.push (check (LaneInputs.validTrunc p k (b.value x)))
    | .imageRead source count dst x =>
      let entry ← b.imageEntry? source count (b.value x)
      terms := terms.push s!"        const {dst.ctype} lv{i} = {entry};"
      continue
    | _ => pure ()
    if let some (bits,layout,src) := b.cell? node then
      terms := (terms.push s!"        uint{bits}_t lv{i};").push "        {"
      terms := terms.appendList (readElement layout src)
      terms := (terms.push s!"          lv{i} = value;").push "        }"
      continue
    let caps := if node matches .select .. then b.choiceBounds.get else bounds
    let bits := max (widths[i]?.getD b.schedule.predicateBits) (storageBits (StoredWord.decode caps[i]!))
    let rep := b.representation i
    let width := match rep with
      | .signed32 => 32
      | .unsigned32 => min bits 32
      | .word => bits
    let expr ← folded[i]!.orElse fun _ => b.expression? cap caps rep node
    let stored := if width < bits then s!"(uint{width}_t)({expr})" else expr
    terms := terms.push s!"        const uint{width}_t lv{i} = {stored};"
  return terms

def save (b : Bindings p) (writes : Array (Nat × Value)) : Array String :=
  writes.map fun (i,v) => s!"        last{i} = {b.value v};"

def lastLane? (b : Bindings p) (slots : Array (Nat × Value)) : Option (Array String) := do
  if slots.isEmpty then return #[]
  let terms ← b.terms? (b.plan.body.liveTerms (slots.toList.map Prod.snd)) slots
  let head := #["      {", s!"        const uint64_t lane = {b.schedule.batch.extent} - 1;"]
  return (head ++ terms ++ b.save slots).push "      }"

end Bindings
end Vive.Core.Native.LoopLanes
