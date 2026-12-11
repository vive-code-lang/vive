-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeBindings
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Optimize.Loops.Lanes.Render

namespace Vive.Core.Loops.Lanes

/-- Either orientation of the original unsigned comparison can select an
    extremum. Equal operands produce the same bits for either arm. -/
def Test.cExtremum? (t : Test) (yes no : Value) (ty : String) (operand : Value → String) : Option String := do
  let name ← if t.isMinimum yes no then some "VV_LANE_MIN"
    else if t.isMinimum no yes then some "VV_LANE_MAX" else none
  return s!"{name}({ty}, {operand t.left}, {operand t.right})"

/-- Use the captured base of a view for every indexed load or store. -/
def Span.cAddress (s : Span) (source : Nat → String) (word : Arg → String)
    (lane : Option String := none) : String :=
  s!"{source s.view} + {s.indexExpr word lane}"

/-- Exclusive coordinate bound for a contiguous stream. -/
def Span.cCapacity (s : Span) (word : Arg → String) (extent : String) : String := Id.run do
  -- Count cells before subtracting the origin. A large subscript can
  -- exhaust the stream without ever being multiplied in bytes.
  if let some (.cell slot width) := s.base then
    if s.offset == 0 && s.scale == width.toNat then
      let first := word (.reg slot)
      let cells := s!"({extent} / {word (.lit width)})"
      return s!"({first} < {cells} ? {cells} - {first} : 0)"
  let literal := fun (n : Nat) => word (.lit n.toUInt64)
  let origin := s.base.elim (literal 0) (·.expr word)
  let offset := literal s.offset
  let bytes := if s.base.isNone && s.offset == 0 then extent else
    s!"({origin} < {extent} && {offset} < {extent} - {origin} ? {extent} - {origin} - {offset} : 0)"
  return if s.scale == 1 then bytes else s!"({bytes} / {literal s.scale})"

/-- Clip an iteration count to the maximal non-wrapping prefix whose
    complete elements fit. All capacity calculations subtract before dividing.
    In the clipping branch, the first excluded cursor is at most the last
    requested cursor, so the multiply that reconstructs it also fits. -/
def Span.cClipPrefix (s : Span) (word : Arg → String) (extent : String)
    (count : String := "lane_count") (reverse := false) : String := Id.run do
  if reverse && s.descending then
    let width := s.layout.bytes
    return String.intercalate "\n" ["  {",
      s!"    const uint64_t first = {s.indexExpr word};",
      s!"    const uint64_t available = first <= {extent} && {extent} - first >= {width} ? first / {width} + 1 : 0;",
      s!"    if ({count} > available) {count} = available;", "  }"]
  let cursor := word (.reg s.cursor)
  let literal := fun (n : Nat) => word (.lit n.toUInt64)
  let origin := s.base.elim (literal 0) (·.expr word)
  let divide := fun (x : String) (divisor : Nat) =>
    if divisor == 1 then x else s!"({x} / {literal divisor})"
  if s.contiguous then
    return String.intercalate "\n" ["  {",
      s!"    const uint64_t capacity = {s.cCapacity word extent};",
      s!"    const uint64_t available = {cursor} < capacity ? capacity - {cursor} : 0;",
      s!"    if ({count} > available) {count} = available;", "  }"]
  let tail := literal (s.offset + s.layout.bytes)
  let limit := divide s!"({extent} - {origin} - {tail})" s.scale
  let first := divide cursor s.divisor
  let last := divide s!"({cursor} + ({count} - 1))" s.divisor
  let stop := if s.divisor == 1 then "(last_sample + 1)" else s!"((last_sample + 1) * {literal s.divisor})"
  return String.intercalate "\n" [
    s!"  if ({count} > UINT64_MAX - {cursor}) {count} = UINT64_MAX - {cursor};",
    s!"  if ({count})" ++ " {",
    s!"    if ({origin} > {extent} || {extent} - {origin} < {tail}) {count} = 0;",
    "    else {",
    s!"      const uint64_t last_sample = {limit};",
    s!"      if ({first} > last_sample) {count} = 0;",
    s!"      else if ({last} > last_sample) {count} = {stop} - {cursor};",
    "    }", "  }"]

/-- Intersect the complete records in each stream. If an output starts
    inside an input, process only complete pairs before that byte. The
    original header handles a remaining low field and any refusal. -/
def PairedMap.cPrefix (m : PairedMap plan) (place : Nat → String) (arg : Arg → String) :
    Array String := Id.run do
  let literal := fun (n : Nat) => arg (.lit n.toUInt64)
  let idx := arg (.reg plan.counter)
  let dst := m.dst
  let extent := s!"(uint64_t){place dst.view}.len"
  let base := fun (s : Span) => s.base.elim (literal 0) (·.expr arg)
  let mut lines := #[s!"  uint64_t lane_end = {arg plan.limit};"]
  for s in m.spans do
    let cap := s!"{base s} <= {extent} ? ({extent} - {base s}) / {literal s.scale} : 0"
    lines := lines ++ #["  {", s!"    const uint64_t capacity = {cap};",
      "    if (lane_end > capacity) lane_end = capacity;", "  }"]
  let past := fun (s : Span) => s!"{base s} + lane_end * {literal s.scale}"
  let first := dst.indexExpr arg
  let mut guards := #[s!"{idx} < lane_end"]
  for s in plan.body.reads.toList.eraseDups.map Span.paired do
    if s == dst then continue
    let same := s.sameStep dst
    unless same do
      lines := lines ++ #[s!"  if ({idx} < lane_end && {first} > {s.indexExpr arg} && {first} < {past s})",
        s!"    lane_end = ({first} - {base s}) / {literal s.scale};"]
    let eq := if same then s!"{base s} == {base dst} || " else ""
    guards := guards.push s!"({eq}{s.indexExpr arg} >= {past dst} || {first} >= {past s})"
  let valid := String.intercalate " && " guards.toList
  return lines.push s!"  lane_count = {valid} ? lane_end - {idx} : 0;"

/-- Render the dynamic conditions of the lane plan's separation rules. -/
def Plan.cSeparationTests (plan : Plan p) (count : String) (place : Nat → String)
    (arg : Arg → String) (admitted : Bool) : List String :=
  plan.body.stores.toList.zipIdx.flatMap fun (stores,i) =>
    let dst := stores.window
    let address := fun (s : Span) => s!"{place s.view}.data + {s.indexExpr arg}"
    let apart := fun (src : Span) (n : String) =>
      s!"!vv_byte_ranges_overlap({address src}, {src.envelopeExpr arg n}, {address dst.first}, {dst.envelopeExpr arg n})"
    let width := toString plan.groupWidth
    (plan.separationRules admitted i).filterMap fun (src, rule) => match rule with
      | .disjointViews | .admittedLoans | .sameLane | .forwardOnly | .disjointPlanes _ => none
      | .planePrefix cap => some s!"{count} <= UINT64_C({cap})"
      | .disjointPrefix => some (apart src count)
      | .identicalOrDisjointPrefix =>
        if src.view != dst.first.view then
          some s!"(({address src}) == ({address dst.first}) || {apart src count})"
        else some s!"(({src.indexExpr arg}) == ({dst.first.indexExpr arg}) || {apart src count})"
      | .disjointGroup => some (apart src width)
      | .identicalOrDisjointGroup =>
        some s!"(({address src}) == ({address dst.first}) || {apart src width})"

/-- Check even unused gathers: the scalar access can refuse. A table must
    remain disjoint from the destination for the entire lifted loop. -/
def Plan.cGatherTests (plan : Plan p) (slots : Array Slot) (place : Nat → String)
    (arg : Arg → String) (admitted : Bool) : List String :=
  plan.tables.flatMap fun (view,count) =>
    let src := place view
    let ty := slots[view]!.ty
    let (tests,bytes) := match ty with
      | .array .. | .ref (.array ..) => ([], s!"sizeof({src}.data)")
      | _ =>
        let fits := s!"{src}.len >= {arg (.lit count.toUInt64)}"
        let bytes := match ty.sliceElement?.bind Ty.intDomain? with
          | some elem => arg (.lit (count * (elem.rep.bits / 8)).toUInt64)
          | none => s!"{src}.len"
        ([fits], bytes)
    tests ++ (plan.tableConflicts admitted view).map fun out =>
      let dst := place out
      s!"!vv_byte_ranges_overlap({src}.data, {bytes}, {dst}.data, {dst}.len)"

end Vive.Core.Loops.Lanes
