-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

/-- Either orientation of the original unsigned comparison can select an
    extremum. Equal operands produce the same bits for either arm. -/
def Test.cExtremum? (t : Test) (yes no : Value) (ty : String) (operand : Value → String) : Option String := do
  let name ← if t.isMinimum yes no then some "VV_LANE_MIN"
    else if t.isMinimum no yes then some "VV_LANE_MAX" else none
  return s!"{name}({ty}, {operand t.left}, {operand t.right})"

/-- Clip an iteration count to the maximal non-wrapping prefix whose
    complete elements fit. All capacity calculations subtract before dividing.
    In the clipping branch, the first excluded cursor is at most the last
    requested cursor, so the multiply that reconstructs it also fits. -/
def Span.cClipPrefix (s : Span) (word : Arg → String) (extent : String)
    (count : String := "lane_count") : String := Id.run do
  let cursor := word (.reg s.cursor)
  let literal := fun (n : Nat) => word (.lit n.toUInt64)
  let origin := s.base.elim (literal 0) fun i => word (.reg i)
  let divide := fun (x : String) (divisor : Nat) =>
    if divisor == 1 then x else s!"({x} / {literal divisor})"
  if s.contiguous then
    let offset := literal s.offset
    let bytes := if s.base.isNone && s.offset == 0 then extent else
      s!"({origin} < {extent} && {offset} < {extent} - {origin} ? {extent} - {origin} - {offset} : 0)"
    return String.intercalate "\n" ["  {",
      s!"    const uint64_t capacity = {divide bytes s.scale};",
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

/-- Render the dynamic conditions of the lane plan's separation rules. -/
def Plan.cSeparationTests (plan : Plan p) (count : String) (place : Nat → String)
    (arg : Arg → String) (admitted : Bool) : List String := Id.run do
  let some stores := plan.body.store | return []
  let dst := stores.window
  let address := fun (s : Span) => s!"{place s.view}.data + {s.indexExpr arg}"
  let apart := fun (src : Span) (n : String) =>
    s!"!vv_byte_ranges_overlap({address src}, {src.envelopeExpr arg n}, {address dst.first}, {dst.envelopeExpr arg n})"
  let width := toString plan.groupWidth
  return (plan.separationRules admitted).filterMap fun (src, rule) => match rule with
    | .disjointViews | .admittedLoans | .sameLane | .forwardOnly => none
    | .disjointPrefix => some (apart src count)
    | .identicalOrDisjointPrefix =>
      some s!"(({src.indexExpr arg}) == ({dst.first.indexExpr arg}) || {apart src count})"
    | .disjointGroup => some (apart src width)
    | .identicalOrDisjointGroup =>
      some s!"(({address src}) == ({address dst.first}) || {apart src width})"

/-- Check even unused gathers: the scalar access can refuse. A table must
    remain disjoint from the destination for the entire lifted loop. -/
def Plan.cGatherTests (plan : Plan p) (place : Nat → String) (arg : Arg → String) : List String := Id.run do
  let mut extents : Std.HashMap Nat Nat := {}
  for t in plan.body.terms do
    if let .gather view layout index := t then
      let bytes := gatherExtent plan.wordBounds.get layout index
      extents := extents.insert view (max bytes (extents.getD view 0))
  return extents.toList.flatMap fun (view,bytes) =>
    let src := place view
    let fits := s!"{src}.len >= {arg (.lit bytes.toUInt64)}"
    match plan.body.store with
    | none => [fits]
    | some store =>
      let dst := place store.window.first.view
      [fits, s!"!vv_byte_ranges_overlap({src}.data, {src}.len, {dst}.data, {dst}.len)"]

end Vive.Core.Loops.Lanes
