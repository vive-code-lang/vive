-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.LaneAccess
import Vive.Core.Native.LaneInputs
import Vive.Core.Native.LaneSchedule
import Vive.Core.Native.Scalar
import Vive.Core.Native.SignedLanes
import Vive.Core.CByteIO

namespace Vive.Core.Native.LoopLanes

open Loops.Lanes

/-- Casts speculated before validation need safe operands and a saved FP status. -/
def Grouping.speculativeCasts (g : Grouping) :=
  g.effects.mayRefuse && !(g.batch matches .checked _ | .guarded)

/-- Keep staged floating predicates wide enough to vectorize with their operands. -/
def Grouping.predicateBits (g : Grouping) := if g.effects.staged then 32 else 8

/-- The same expressions and captured operands feed preflight, the main
    group and any separately evaluated final lap. -/
structure Bindings (p : CheckedProc) extends LaneFrame p where
  schedule : Grouping
  inputs : LaneInputs
  paired : Bool
  narrow : Option WordRanges
  exprs : Syntax
  floating : Syntax
  fields : Array (Span × Value)
  choiceBounds : Thunk StoredWord.Bounds

namespace Bindings

def prepare (frame : LaneFrame p) (schedule : Grouping) (paired share : Bool) : Bindings p :=
  let plan := frame.plan
  let casts := schedule.speculativeCasts
  let narrow := SignedLanes.ranges? plan
  let inputs := LaneInputs.bind frame "lane_env" (share && !casts) (schedule.direct && schedule.tables != .indirect)
  let facts := plan.castFacts
  let exprs : Syntax := {
    zeros := C.countZeros,
    word := frame.arg,
    binary := fun op x y => C.binary op s!"(uint64_t)({x})" s!"(uint64_t)({y})" frame.namePrefix,
    compare := C.compare,
    choose := fun c x y => s!"{c} ? {x} : {y}",
    narrow := fun width x => s!"(uint{width}_t)({x})",
    magnitude? := fun bits x =>
      let sign := s!"(int64_t)(({x}) >> {bits - 1})"
      let signed := s!"(int{bits}_t)((int64_t)({x}) - ({sign} << {bits}))"
      some s!"({signed} < 0 ? -(int64_t){signed} : (int64_t){signed})",
    read := fun layout view i => if layout == .u8 then s!"(uint64_t){inputs.source view}[{i}]"
      else readValue layout s!"({inputs.source view} + {i})",
    fromInt32 := fun p signed x =>
      scalarExpression id id (.ofWord p (nativeWordOperand (if signed then .i32 else .u32) x)),
    truncWord := fun p k value x =>
      let arg := if casts then s!"{LaneInputs.validTrunc p k x} ? {x} : 0" else x
      let signed := if facts.kind p k value == .u64 then "" else "(int64_t)"
      s!"(uint64_t){signed}vv_ieee_{p.spelling}({arg})",
    scalar := fun op => scalarExpression id id op,
    extent := fun view => s!"(uint64_t){frame.place view}.len",
    term := SignedLanes.word narrow }
  let floating := {exprs with
    word := inputs.word
    term := fun i =>
      let x := exprs.term i
      if LaneInputs.needsMix plan (.term i) then s!"VV_IEEE_MIX(lane_env, {x})" else x}
  {toLaneFrame := frame, schedule, inputs, paired, narrow, exprs, floating, fields := plan.body.fields,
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
    return (8*layout.bytes, layout, s!"{b.inputs.source view} + {b.exprs.value b.plan index}")
  | _ => none

def terms? (b : Bindings p) (used : Array Bool) (writes : Array (Nat × Value)) : Option (Array String) := do
  let plan := b.plan
  let exprs := b.exprs
  let cap := plan.operandCap b.storedWords
  let bounds := plan.wordBounds.get
  -- Guarded casts stop at the first failing lap, before any of its effects.
  let check := fun valid => if b.schedule.batch matches .guarded then
    s!"        if (!{valid}) " ++ "{ lane_count = lane; break; }"
    else s!"        lane_ok &= {valid};"
  let (live, folded) := SignedLanes.projections exprs plan cap used writes
  let widths := if b.schedule.direct then laneWidths plan b.fields used folded else #[]
  let mut terms := #[]
  for h : i in [:plan.body.terms.size] do
    unless live[i]! do continue
    let node := plan.body.terms[i]
    match node with
    | .fromInt32 _ signed x =>
      if plan.checkConversion node then
        let value := exprs.value plan x
        let offset := if signed then signed32Offset value else value
        terms := terms.push (check s!"({offset} <= UINT32_MAX)")
    | .trunc p k x =>
      unless b.schedule.batch matches .checked _ do
        terms := terms.push (check (LaneInputs.validTrunc p k (exprs.value plan x)))
    | .imageRead source count dst x =>
      let entry ← b.imageEntry? source count (exprs.value plan x)
      terms := terms.push s!"        const {dst.ctype} lv{i} = {entry};"
      continue
    | _ => pure ()
    if let some (bits,layout,src) := b.cell? node then
      terms := (terms.push s!"        uint{bits}_t lv{i};").push "        {"
      terms := terms.appendList (readElement layout src)
      terms := (terms.push s!"          lv{i} = value;").push "        }"
      continue
    let bits := widths[i]?.getD b.schedule.predicateBits
    let caps := if node matches .select .. then b.choiceBounds.get else bounds
    let args := if node.changesFPStatus then b.floating else exprs
    let line ← SignedLanes.bind? b.narrow args plan cap caps i node folded[i]! bits
    terms := terms.push line
  return terms

def save (b : Bindings p) (writes : Array (Nat × Value)) : Array String :=
  writes.map fun (i,v) => s!"        last{i} = {b.exprs.value b.plan v};"

def lastLane? (b : Bindings p) (slots : Array (Nat × Value)) : Option (Array String) := do
  if slots.isEmpty then return #[]
  let terms ← b.terms? (b.plan.body.liveTerms (slots.toList.map Prod.snd)) slots
  let head := #["      {", s!"        const uint64_t lane = {b.schedule.batch.extent} - 1;"]
  return (head ++ terms ++ b.save slots).push "      }"

end Bindings
end Vive.Core.Native.LoopLanes
