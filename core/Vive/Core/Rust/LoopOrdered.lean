-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Blocks
import Vive.Core.Optimize.Loops.Ordered

namespace Vive.Core.Rust.LoopOrdered

open Loops

/-- Widened checked arithmetic implements the plan's mathematical entry
    guards. An unrepresentable endpoint resumes the original checked header. -/
private def tripHelper := r#"#[inline]
fn vive_loop_trip(start: u64, limit: u64, step: i128, phase: i128, relation: u8, post: bool) -> Option<u64> {
    let start = i128::from(start);
    let limit = i128::from(limit);
    let first = start.checked_add(phase)?;
    u64::try_from(first).ok()?;
    let gap = limit - first;
    let distance = match relation {
        0 => if gap == 0 { step.abs() } else { 0 },
        1 => {
            if gap % step != 0 || gap / step < 0 { return None; }
            gap.abs()
        }
        2 if gap > 0 => { if step < 0 { return None; } gap }
        3 if gap >= 0 => { if step < 0 { return None; } gap + 1 }
        4 if gap < 0 => { if step > 0 { return None; } -gap }
        5 if gap <= 0 => { if step > 0 { return None; } 1 - gap }
        _ => 0,
    };
    let k = if distance == 0 { 0 } else { 1 + (distance - 1) / step.abs() };
    let count = k + i128::from(post);
    u64::try_from(first.checked_add(k.checked_mul(step)?)?).ok()?;
    u64::try_from(start.checked_add(count.checked_mul(step)?)?).ok()?;
    u64::try_from(count).ok()
}"#

private def spanHelper := r#"#[inline]
fn vive_span_fits(len: usize, base: u64, scale: i128, offset: i128, step: i128, width: i128, count: u64) -> bool {
    if count == 0 { return true; }
    let Some(first) = i128::from(base).checked_mul(scale).and_then(|x| x.checked_add(offset)) else { return false };
    let Some(last) = i128::from(count - 1).checked_mul(step).and_then(|x| first.checked_add(x)) else { return false };
    first.min(last) >= 0 && first.max(last).checked_add(width).is_some_and(|end| end <= len as i128)
}"#

private def representable (v : Ordered.Counted) : Bool :=
  let small := fun (n : Int) => n.natAbs < 2^127
  small v.trip.step && small v.trip.phase &&
    v.spans.all fun s => small s.scale && small s.step && small s.offset && s.width < 2^127

def supports : Ordered.Plan p → Bool
  | .counted _ variants => variants.any representable
  | .motion .. => true
  | .elements .. => false

private def simpleTrip? (t : Trip) : Option String := do
  let (hi,lo) ← t.distance?
  return s!"Some(({arg hi}).saturating_sub({arg lo}))"

private def tripCount (t : Trip) : String :=
  (simpleTrip? t).getD <| Id.run do
    let relation : Nat := match t.relation with
      | .equal => 0 | .different => 1 | .less => 2 | .atMost => 3 | .greater => 4 | .atLeast => 5
    return s!"vive_loop_trip(v{t.counter}, {arg t.limit}, {t.step}, {t.phase}, {relation}, {t.postTest})"

def helpers (plans : Array (Ordered.Plan p)) : List String := Id.run do
  let variants := plans.flatMap fun
    | .counted _ variants => variants.filter representable
    | .elements .. | .motion .. => #[]
  return (if variants.any (fun v => (simpleTrip? v.trip).isNone) then [tripHelper] else []) ++
    (if variants.any (fun v => !v.fit.separate.isEmpty) then [spanHelper] else [])

private def scratch : Motion.Operand → String
  | .entry a => arg a
  | .temp i => s!"motion{i}"

private def initialValue : Motion.Init → String
  | .binary op a b => binaryExpr op (scratch a) (scratch b)
  | .zeros side a =>
    let count := if side == .high then "leading_zeros" else "trailing_zeros"
    s!"u64::from({scratch a}.{count}())"
  | .select cmp a b yes no =>
    "if " ++ comparison cmp (scratch a) (scratch b) ++ " { " ++ scratch yes ++ " } else { " ++ scratch no ++ " }"
  | .linear base scale offset => s!"({arg base}).wrapping_mul({scale}u64).wrapping_add({offset}u64)"

private def initialWords (motion : Motion.Plan) := motion.items.toList.zipIdx.map fun (item,i) =>
  let mutable := if item.delta == 0 then "" else "mut "
  s!"let {mutable}motion{i}: u64 = {initialValue item.init};"

private def nextLap (motion : Motion.Plan) (header : Nat) : String :=
  let updates := motion.items.toList.zipIdx.filterMap fun (item,i) =>
    if item.delta == 0 then none else some s!"motion{i} = motion{i}.wrapping_add({item.delta}u64);"
  String.intercalate " " (updates ++ [s!"continue 'laps{header};"])

/-- Execute original operations until a backedge or a checked side exit. -/
private def renderLap (e : Emitter) (region : Region) (order : Array Nat)
    (motion : Motion.Plan) (bounded : Std.HashSet Nat) (edge : Edge) (again scope : String)
    (postTest : Option Nat := none) : Result Source := do
  let positions := Std.HashMap.ofList (order.toList.zipIdx)
  let blocks (localEdge : Edge) := order.toList.mapM fun pc => do
    if postTest == some pc then return ⟨again,[],[]⟩
    let next := fun src dst =>
      if dst == region.header then again
      else match positions[dst]? with
        | some dst' => localEdge positions[src]! dst'
        | none => edge src dst
    let ins := e.plan.proc.code[pc]!
    let b ← match motion.at? pc, ins with
      | some (i,item), .step _ yes _ => pure ⟨s!"v{item.dst} = motion{i}; " ++ next pc yes,[yes],[]⟩
      | _, _ => e.original next pc (bounded.contains pc || e.plan.inBounds pc) ins
    let targets := b.targets.filterMap fun dst =>
      if dst == region.header then none else positions[dst]?
    return {b with targets}
  ControlFlow.render blocks none scope

private def lap (e : Emitter) (region : Region) (v : Ordered.Counted) (edge : Edge) : Result Source := do
  let t := v.trip
  let first := if t.postTest then region.header else t.body
  let order := #[first] ++ region.members.filter fun pc => pc != first && (t.postTest || pc != region.header)
  renderLap e region order v.motion (Std.HashSet.ofList (v.spans.toList.map (·.pc))) edge
    (nextLap v.motion region.header) s!"r{region.header}_" (if t.postTest then some t.test else none)

private def motionBody (e : Emitter) (region : Region) (motion : Motion.Plan) (edge : Edge) :
    Result Block := do
  let header := region.header
  let order := #[header] ++ region.members.filter (· != header)
  let first ← match Motion.entryBody? e.plan.proc region with
    | some body => do
      let test ← e.original (fun src dst => if dst == body then "" else edge src dst)
        header (e.plan.inBounds header) e.plan.proc.code[header]!
      pure ({code := test.code, uses := test.uses} : Source)
    | none => do
      let warm ← renderLap e region order {} {} edge s!"break 'first{header};" s!"warm{header}_"
      pure {warm with code := s!"'first{header}: " ++ "{\n" ++ warm.code ++ "\n}"}
  let hot ← renderLap e region order motion {} edge (nextLap motion header) s!"motion{header}_"
  let loopCode := s!"'laps{header}: loop " ++ "{\n" ++ hot.code ++ "\n}"
  let code := String.intercalate "\n" ([first.code] ++ initialWords motion ++ [loopCode])
  return ⟨code,(region.exits.toList.map (·.target)).eraseDups,(first.uses ++ hot.uses).eraseDups⟩

def render (e : Emitter) (plan : Ordered.Plan e.plan.proc) (edge : Edge) (original : Block) (minimum := 0) :
    Result Block := do
  if let .motion region motion := plan then return ← motionBody e region motion edge
  let .counted region variants := plan | return original
  let mut code := []
  let mut uses := original.uses
  for v in variants do
    unless representable v do continue
    let inner ← lap e region v edge
    uses := inner.uses ++ uses
    let guarded := v.guards.map fun (home,value) => s!"v{home} == {value}u64"
    let windows := v.fit.windows.toList.map fun w =>
      let len := s!"(v{w.view}.len() as u64)"
      if w.rate == 0 then s!"{len} >= {w.fixed}u64"
      else if w.fixed == 0 then s!"{arg v.trip.limit} <= {len} / {w.rate}u64"
      else s!"({len} >= {w.fixed}u64 && {arg v.trip.limit} <= ({len} - {w.fixed}u64) / {w.rate}u64)"
    let ranges := windows ++ v.fit.separate.toList.map fun s =>
      s!"vive_span_fits(v{s.view}.len(), {arg s.base}, {s.scale}, {s.offset}, {s.step}, {s.width}, trips)"
    let initialized := initialWords v.motion
    let loopCode := s!"'laps{region.header}: for _ in 0..trips " ++ "{\n" ++ inner.code ++ "\n}"
    let iterations := if initialized.isEmpty then loopCode else
      "if trips != 0 {\n" ++ String.intercalate "\n" (initialized ++ [loopCode]) ++ "\n}"
    let run := iterations ++ "\n" ++ edge v.trip.test v.trip.exit
    let ranges := if minimum > 1 then s!"trips >= {minimum}u64" :: ranges else ranges
    let fitted := if ranges.isEmpty then run else "if " ++ String.intercalate " && " ranges ++ " {\n" ++ run ++ "\n}"
    let body := "if let Some(trips) = " ++ tripCount v.trip ++ " {\n" ++ fitted ++ "\n}"
    code := (if guarded.isEmpty then body else
      "if " ++ String.intercalate " && " guarded ++ " {\n" ++ body ++ "\n}") :: code
  let targets := (original.targets ++ region.exits.toList.map (·.target)).eraseDups
  return ⟨String.intercalate "\n" (code.reverse ++ [original.code]), targets, uses.eraseDups⟩

end Vive.Core.Rust.LoopOrdered
