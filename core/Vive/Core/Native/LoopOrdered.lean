-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Native.StreamFold
import Vive.Core.Native.LoopOrdered.Ranges
import Vive.Core.Native.ByteAccess
import Vive.Core.Native.Instructions
import Vive.Core.Native.Debug
import Vive.Core.Native.LaneSchedule

namespace Vive.Core.Native.LoopOrdered

open Vive.C (Statement label go)
open Instructions Loops Ordered

private def operands (e : Emitter) : Operands :=
  let separate (spans : Array Span) :=
    let writes := spans.toList.filterMap fun s =>
      if e.proc.code[s.pc]! matches .step (.byteStore ..) .. then some s.view else none
    e.separateDescriptors writes (spans.toList.map (·.view))
  ⟨e.place,e.arg,e.layout.ctype,separate,e.proc⟩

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
  let capacity := if iw == ow then s!"{length} <= {dst}.len" else s!"{length} / {iw} <= {dst}.len / {ow}"
  let mut guards := [s!"{e.place m.read} == 0",s!"{e.place m.written} == 0",
    s!"{length} == {src}.len",s!"{length} % {iw} == 0",capacity]
  if minimum > 1 then guards := s!"{length} / {iw} >= {minimum}" :: guards
  if let some home := m.boundedCapture? then
    guards := guards ++ [s!"{e.place home} <= {word m.output.maxValue.toNat}"]
  let mut out : List Statement := [
    "if (" ++ String.intercalate " && " guards ++ ") {",
    s!"const size_t elements = (size_t){length} / {iw};"]
  if let some home := m.byteShift? then
    let shift := e.place home
    let lane := if m.input.bigEndian then s!"{iw-1} - ({shift} >> 3)" else s!"({shift} >> 3)"
    out := out ++ ([s!"if (({shift} & 7) == 0 && {shift} < {8*iw}) " ++ "{",
      s!"const size_t lane = {lane};",
      s!"for (size_t i = 0; i < elements; ++i) {dst}.data[i] = {src}.data[i * {iw} + lane];",
      doneElements e m,"}"] : List Statement)
  if let some arm := m.identityArm? e.proc.decl e.admittedByteLoans then
    let condition := arm.zeroCapture?.toList.map fun home => s!"{e.place home} == 0"
    let condition := if arm.checkSeparation then
      condition ++ [s!"!vv_byte_ranges_overlap({src}.data, {length}, {dst}.data, {length})"] else condition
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
  if let some home := m.wordCapture? then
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

private def initialWord (e : Emitter) (name : Nat → String) (value : Motion.Init) : String :=
  let operand := fun v => match v with
    | Motion.Operand.entry a => e.arg a
    | .temp i => name i
  match value with
  | .binary f x y => C.binary f (operand x) (operand y) e.helperPrefix
  | .zeros side x => C.countZeros side false (operand x)
  | .select cmp a b x y => "(" ++ Vive.C.compare cmp (operand a) (operand b) ++
      " ? " ++ operand x ++ " : " ++ operand y ++ ")"
  | .linear base scale offset => "(" ++ e.arg base ++ " * " ++ word scale.toNat ++
      " + " ++ word offset.toNat ++ ")"

/-- Redirect internal jumps into this copy of the body. Backedges can
    commit a lap while exits continue to the original worker labels. -/
private def jumpNames (region : Region) (block : Nat → String) (back : String) : Std.HashMap String String :=
  region.members.foldl (init := {}) fun m pc =>
    m.insert (label pc) (if pc == region.header then back else block pc)

private def jumpTarget (names : Std.HashMap String String) (name : String) := names.getD name name

private def cachedWords (e : Emitter) (name : Nat → String) (motion : Motion.Plan) :
    Array Statement × Array Statement := Id.run do
  let mut initial := #[]
  let mut advance := #[]
  for h : i in [:motion.items.size] do
    let item := motion.items[i]
    let home := name i
    initial := initial.push (.text s!"uint64_t {home} = {initialWord e name item.init};")
    if item.delta != 0 then advance := advance.push (.text s!"{home} += {word item.delta.toNat};")
  return (initial,advance)

private def fieldProbe (e : Emitter) (c : Counted) (pc : Nat) (body : Statement) : Statement := Id.run do
  let some probe := c.fields.probes[pc]? | return body
  let fields := probe.fields.toList.map fun i => e.place probe.root ++ "." ++ (e.labels probe.root).field i
  -- Insert after jump renaming. On a miss resume at the original checked PC.
  return "if (!(" ++ fitsWords fields probe.high ++ ")) " ++ go pc ++ " " ++ body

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
  let ranges := operands e
  let t := c.trip
  if let some bulk := c.bulk then
    return Statement.join "\n" ["{ uint64_t laps;", "if (" ++ countedGuard ranges c minimum ++ ") {",
      bulkTransfer ranges t bulk, "}", "}"]
  let stem := labels region.header version
  let block := fun pc : Nat => stem ++ toString pc
  let cached := fun i : Nat => stem ++ "word_" ++ toString i
  let descriptor := if split.isNone && fold.isEmpty then (storeDescriptor? e region c).map e.place else none
  let saved := stem ++ "dst"
  let viewName := descriptor.map fun _ => saved
  -- Count a contiguous packed reduction explicitly so the C compiler can
  -- vectorize the fast copy. Keep full product operands until assignment.
  let paired := !e.lowWords.isEmpty && c.spans.size > 1 &&
    c.spans.all fun s => s.base == .reg t.counter && s.width > 1 && s.step == (s.width : Int)
  let step := fun pc op yes no gate =>
    let reuseDivisor := fun src d =>
      e.invariantRegister pc d && !e.invariantRegister pc (.reg src) &&
        !c.guards.any (fun (slot,_) => d == .reg slot)
    let plan := Instructions.arithmetic op pc yes c.arithmetic.highZero reuseDivisor
    let plan := if paired && plan == .scalar && (op matches .bin .mul ..) then .wideProduct else plan
    emitOp e cleanup pc op yes no mode gate (arithmetic := plan) (writeView? := viewName)
  if c.motion.items.isEmpty && !paired then
    let names := jumpNames region block (block region.header)
    let rename := jumpTarget names
    let bounded := c.spans.attach.foldl (fun sites s => GuardedAccess.stream sites c holds s) {}
    let body ← region.members.mapM fun pc => do
      let stmt ← match e.proc.code[pc]! with
        | .jump dst => pure (go dst)
        | .step op yes no =>
          if op matches .cmp .. && c.arithmetic.taken pc then pure (go yes)
          else step pc op yes no bounded[pc]?
        | _ => throw "terminal instruction in a counted loop"
      return Statement.mark (block pc) ++ " " ++ fieldProbe e c pc (stmt.mapJumps rename)
    let needsCount := minimum > 1 || c.arithmetic.bounded || !c.fit.separate.isEmpty
    let decl := if needsCount then "{ uint64_t laps;" else "{"
    return Statement.join "\n" ([Statement.text decl, "if (" ++ countedGuard ranges c minimum needsCount ++ ") {"] ++ fold ++ [
      Statement.jump (block region.header)] ++ body.toList ++ (["}", "}"] : List Statement))
  let next := stem ++ "next"
  let names := jumpNames region block next
  let rename := jumpTarget names
  let mut positions : Std.HashMap (Arg × Int × Int × Int) String := {}
  let mut sites : GuardedAccess.Sites e.proc e.elisions.descriptors := {}
  let mut cursors : Array (String × Span) := #[]
  for field in c.spans.attach do
    let s := field.val
    let original := (Optimizer.Access.atInstr e.proc.code[s.pc]!).map (·.index)
    if !paired && s.scale == 1 && s.offset == 0 && original == some s.base then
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
    let index := if paired then s!"{position} + lap * {word s.width}" else position
    sites := GuardedAccess.stream sites c holds field (some index)
  let mut body : Array Statement := if split.isSome then clippedGuard ranges c else #[
    "{ uint64_t laps;", "if (" ++ countedGuard ranges c minimum ++ ") {"]
  if let some src := descriptor then body := body.push s!"const vv_mutbytes {saved} = {src};"
  body := body ++ fold.toArray
  for (name,s) in cursors do body := body.push s!"uint64_t {name} = {firstIndex ranges s};"
  let (initial,updates) := cachedWords e cached c.motion
  body := body ++ initial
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
    if !paired && s.step != 0 then
      body := body.push (name ++ (if s.step < 0 then " -= " else " += ") ++ word s.step.natAbs ++ ";")
  body := body ++ updates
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
    let names := jumpNames region (block phase) back
    let rename := jumpTarget names
    let body ← region.members.mapM fun pc => do
      let ins := e.proc.code[pc]!
      let stmt ← match ins with
        | .jump dst => pure (go dst)
        | .step op yes no =>
          if let some (i,item) := items.at? pc then
            pure (Statement.text (e.place item.dst ++ " = " ++ cached i ++ "; ") ++ go yes)
          else emitOp e cleanup pc op yes no mode
        | _ => throw "terminal instruction in a motion region"
      return e.atPC pc (Statement.mark (block phase pc) ++ " " ++ stmt.mapJumps rename)
    return Statement.join "\n" body.toList
  let mut body : Array Statement := #["{"]
  let first ← match Motion.entryBody? e.proc region, e.proc.code[region.header]! with
    | some dst, .step op yes no => do
      let test ← emitOp e cleanup region.header op yes no mode
      body := body.push (test.retarget (label dst) init)
      pure dst
    | _,_ => do
      -- Linear initializers use only occupied header words and modular arithmetic.
      -- Start those recurrences immediately to keep one copy of the loop.
      unless motion.items.all (fun item => item.init matches .linear ..) do
        body := body.push (Statement.jump (block "first_" region.header))
        body := body.push (← lap "first_" init {})
      pure region.header
  body := body.push (Statement.mark init ++ " ;")
  let (initial,updates) := cachedWords e cached motion
  body := body ++ initial
  body := body.push (Statement.jump (block "lap_" first))
  body := body.push (← lap "lap_" advance motion)
  body := body.push (Statement.mark advance ++ " ;")
  body := body ++ updates
  return Statement.join "\n" (body.toList ++ [Statement.jump (block "lap_" region.header),"}"])

def render (e : Emitter) (cleanup : List (List Nat)) (mode : Optimizer.Body)
    (plan : Ordered.Plan e.proc) (minimum := 0) : Result Statement :=
  match plan with
  | .motion region scratch => emitMotion e cleanup mode region scratch
  | .objects _ transfer _ =>
    pure <| transferObjects (operands e) transfer fun dst =>
      Object.transfer (e.layout.labels transfer.element) false transfer.shape dst "value"
  | .elements region m => emitElements e cleanup mode region m minimum
  | .counted region variants => do
    let fold := ((Loops.StreamFold.select? e.effects e.proc region).map (StreamFold.render e)).toList
    let code ← variants.toList.zipIdx.mapM fun (c,i) =>
      if holds : c.supported e.elisions.descriptors then emitCounted e cleanup mode region c holds i minimum (if i == 0 then fold else [])
      else pure (Statement.text "")
    return Statement.join "\n" code

/-- A lane schedule can fall back to a scalar plan. An ordered copy can
    still seed a column fold through its displaced lane plan. -/
def alternatives (choice : Selection p stored) : Std.HashMap Nat Nat := Id.run do
  let mut best : Std.HashMap Nat Nat := {}
  for i in [:choice.offers.size] do
    let o := choice.offers[i]!
    unless choice.dispositionAt i == .overlap do continue
    let eligible := match choice.kindAt? o.entry with
      | some .ordered => (o.implementation matches .lanes _)
      | some .lanes => o.kind != .lanes
      | _ => false
    if eligible &&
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
  render e cleanup mode plan (choice.minimumTripsFor i)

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
