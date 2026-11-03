-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Render
import Vive.Core.Rust.Primitive

namespace Vive.Core.Rust.LoopLanes

open Loops.Lanes

/-- Form a checked slice for the complete candidate range. Slicing the
    starting suffix first keeps other cursors and nonzero offsets no-wrap. -/
private def fittedSlice (plan : Plan p) (s : Span) : String :=
  let view := s!"v{s.view}"
  let start := s!"v{s.cursor} as usize"
  if s.cursor == plan.counter && s.offset == 0 then
    s!"{view}.get({start}..{arg plan.limit} as usize)"
  else
    let tail := s!"{view}.get({start}..)"
    let tail := if s.offset == 0 then tail else tail ++ s!".and_then(|s| s.get({s.offset}usize..))"
    tail ++ ".and_then(|s| s.get(..lane_count as usize))"

/-- Rust's borrowed view profile can execute read-only grouped scans and
reductions. Slice each fitted window once so iteration inside a group has
the same established bounds as the C lowering. -/
private def renderReads (plan : Plan p) : String := Id.run do
  let groupWidth := plan.groupWidth
  let exprs : Syntax := {
    word := arg, binary := binaryExpr, compare := comparison,
    choose := fun c x y => "if " ++ c ++ " { " ++ x ++ " } else { " ++ y ++ " }",
    narrow := fun width x => s!"({x} as u{width})",
    scalar := fun _ => unreachable!,
    read := fun _ view i => s!"u64::from(v{view}[{i} as usize])", extent := fun view => s!"(v{view}.len() as u64)" }
  let fitted := plan.fittedReduction
  let width := if fitted then "lane_count" else toString groupWidth
  let mutable := if fitted then "" else "mut "
  let mut lines : Array String := #["{", s!"  let {mutable}lane_count = {arg plan.limit}.saturating_sub(v{plan.counter});"]
  let reads := plan.body.reads.toList.zipIdx
  if fitted then
    let slices := String.intercalate ", " (reads.map fun (s,_) => fittedSlice plan s)
    let names := String.intercalate ", " (reads.map fun (_,i) => s!"Some(lane_src{i})")
    lines := lines ++ #[s!"  if let ({names},) = ({slices},)" ++ " {", "  if lane_count != 0 {"]
  else
    for span in plan.spans do
      let cursor := arg (.reg span.cursor)
      let count := s!"{exprs.extent span.view}.saturating_sub({cursor}).saturating_sub({span.offset}u64)"
      lines := lines ++ #[s!"  lane_count = lane_count.min({count});"]
    lines := lines.push (s!"  while lane_count >= {groupWidth}" ++ " {")
    for (span,i) in reads do
      let first := exprs.index span none
      lines := lines ++ #[s!"    let lane_start{i} = {first} as usize;",
        s!"    let lane_src{i} = &v{span.view}[lane_start{i}..lane_start{i} + {groupWidth}];"]
  if !plan.body.tests.isEmpty then lines := lines ++ #["    let mut lane_ok = true;"]
  for (i,_) in plan.writebacks do lines := lines ++ #[s!"    let mut last{i} = 0u64;"]
  for r in plan.reductions do lines := lines ++ #[s!"    let mut part{r.slot} = 0u64;"]
  if fitted then
    lines := lines ++ #["    for (lane, &first_byte) in lane_src0.iter().enumerate() {", "      let lane = lane as u64;"]
  else lines := lines ++ #[s!"    for lane in 0u64..{width}" ++ " {"]
  let used := plan.usedTerms
  let bounds := plan.wordBounds.get
  for (node,i) in plan.body.terms.toList.zipIdx do
    if used[i]! then
      let expr := match node with
        | .read span =>
          let source := plan.body.reads.toList.idxOf span
          if fitted && source == 0 then "u64::from(first_byte)"
          else s!"u64::from(lane_src{source}[lane as usize])"
        | _ => exprs.expression plan bounds node
      lines := lines ++ #[s!"      let lv{i} = {expr};"]
  for t in plan.body.tests do lines := lines ++ #[s!"      lane_ok &= {exprs.test plan bounds t};"]
  for r in plan.reductions do
    lines := lines ++ #[s!"      part{r.slot} = {binaryExpr r.op.binary (s!"part{r.slot}") (exprs.value plan r.value)};"]
  for (i,v) in plan.writebacks do lines := lines ++ #[s!"      last{i} = {exprs.value plan v};"]
  lines := lines ++ #["    }"]
  if !plan.body.tests.isEmpty then lines := lines ++ #["    if !lane_ok { break; }"]
  for (i,_) in plan.writebacks do lines := lines ++ #[s!"    v{i} = last{i};"]
  for r in plan.reductions do
    lines := lines ++ #[s!"    v{r.slot} = {binaryExpr r.op.binary (s!"v{r.slot}") (s!"part{r.slot}")};"]
  for i in plan.cursors do lines := lines ++ #[s!"    v{i} = v{i}.wrapping_add({width});"]
  lines := lines.push (if fitted then "  }" else s!"    lane_count -= {groupWidth};")
  return String.intercalate "\n" (lines ++ #["  }", "}"]).toList

def render (plan : Plan p) (minimum := 0) : Option String := do
  guard plan.supportsRust
  let body := renderReads plan
  if minimum ≤ 1 then return body
  return s!"if {arg plan.limit}.saturating_sub(v{plan.counter}) >= {minimum}u64 " ++ "{\n" ++ body ++ "\n}"

end Vive.Core.Rust.LoopLanes
