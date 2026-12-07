-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

/-- Follow scalar setup from the inner exit back to its header. The row
    planner can include checked loads, preserving their original side exits.
    No descriptor, memory or FP control changes on this path. -/
def Plan.returnPath? (plan : Plan p) (loads := false) : Option (Array (Nat × Op × Nat × Nat)) := do
  let .step (.cmp .lt (.reg index) stop) _ done ← p.code[plan.header]? | none
  guard (index == plan.counter && stop == plan.limit)
  let mut pc := done
  let mut steps := #[]
  let mut seen : Std.HashSet Nat := {}
  for _ in [:p.code.size] do
    if pc == plan.header then return steps
    guard (!seen.contains pc)
    seen := seen.insert pc
    match ← p.code[pc]? with
    | .jump next => pc := next
    | .step op yes no =>
      guard ((op matches .set .. | .bin .. | .cmp ..) || (loads && (op matches .byteLoad ..)))
      steps := steps.push (pc,op,yes,no)
      pc := yes
    | _ => return ← none
  none

/-- The enclosing loop's source test and initialization of the inner
    visit. Its only backedge update increments the row counter. -/
structure RowLoop where
  header : Nat
  exit : Nat
  row : Nat
  rows : Arg
  setup : Array (Nat × Op × Nat × Nat)
  tests : Array Condition

/-- Every physical stream starts at a stable origin plus row times pitch. -/
structure PitchedMap (plan : Plan p) extends RowLoop where
  pair : PairedMap plan false
  pitch : Arg
  out : Arg
  origin : (span : Span) → span ∈ pair.spans → Arg × Arg

/-- Recover a pitch and an origin from the scalar setup's symbolic values. -/
private def Lap.coordinates? (lap : Lap) (row : Nat) (s : Span) : Option (Arg × Arg) := do
  let step : Value → Option Arg := fun v => do
    if v == Value.input row then return .lit 1
    let .term k := v | none
    let .binary .mul x y ← lap.body.terms[k]? | none
    if x == .input row then y.arg? else if y == .input row then x.arg? else none
  let base ← s.base
  guard (base.scale == 1 && base.divisor == 1)
  let v ← lap.read (.reg base.axis)
  if let some pitch := step v then return (pitch,.lit 0)
  let .term k := v | none
  let .binary .add x y ← lap.body.terms[k]? | none
  if let some pitch := step x then return (pitch,← y.arg?)
  return (← step y, ← x.arg?)

private def Plan.rowLoop? (plan : Plan p) (parent : Nat) : Option (RowLoop × Lap) := do
  let path ← plan.returnPath? true
  let (_, .bin .add row (.reg prev) (.lit 1), _, _) ← path[0]? | none
  let (header, .cmp .lt (.reg cursor) rows, _, exit) ← path[1]? | none
  guard (header == parent && prev == row && cursor == row)
  let setup := path.extract 2 path.size
  let slots := p.decl.slots.toArray
  let ty := fun (i : Nat) => slots[i]!.ty
  let frame := slots.mapIdx fun i _ => some (.input i)
  let mut lap : Lap := {frame, views := #[], cursors := #[row], mapperSteps := 0}
  let mut tests := #[]
  let mut steps := #[]
  for step in setup do
    let (_,op,yes,no) := step
    match op with
    | .byteLoad dst .. =>
      -- This visit supplies the word. No rectangle bound or branch
      -- condition can assume its value at the outer entry.
      lap := lap.bind dst none
      steps := steps.push step
    | .cmp cmp x y =>
      if yes != no then
        let left ← (← lap.read x).arg?
        let right ← (← lap.read y).arg?
        tests := tests.push ⟨cmp,left,right⟩
    | _ =>
      guard (op matches .set .. | .bin ..)
      lap ← lap.scalar ty op
      steps := steps.push step
  guard (lap.read (.reg plan.counter) == some (.literal 0))
  return (⟨header,exit,row,rows,steps,tests⟩,lap)

private def Plan.unchanged (plan : Plan p) (lap : Lap) (i : Nat) :=
  lap.read (.reg i) == some (.input i) && !plan.cursors.contains i &&
    !plan.writebacks.any (fun w => w.1 == i)

/-- The inner exit increments the row, tests it, rebuilds the
    stream origins and resets the column. A row visit cannot change the
    dimensions, pitch or starting offsets used by the shared preflight. -/
def Plan.pitched? (plan : Plan p) (parent : Nat) : Option (PitchedMap plan) := do
  let pair ← plan.pairedStreams? false
  let (outer,lap) ← plan.rowLoop? parent
  let row := outer.row
  guard (plan.unchanged lap row)
  let fixed : Arg → Bool := fun | .lit _ => true | .reg i => i != row && plan.unchanged lap i
  let (pitch,out) ← lap.coordinates? row pair.dst
  guard ([outer.rows,plan.limit,pitch,out].all fixed)
  let available : Arg → Bool := fun
    | .lit _ => true
    | .reg i => fixed (.reg i) && p.occupiedAt parent i
  for t in outer.tests ++ plan.streams.choices.map ReadChoice.test do
    guard (available t.left && available t.right)
  for c in plan.streams.choices do
    guard (p.occupiedAt parent c.view && p.occupiedAt parent c.alternative)
  let origin : Span → Option (Arg × Arg) := fun s => do
    let (step,base) ← lap.coordinates? row s
    guard (p.occupiedAt parent s.view && available step && available base)
    if s.view == pair.dst.view then guard (base != out || s.sameStride pair.dst)
    return (step,base)
  if found : ∀ s ∈ pair.spans, (origin s).isSome then
    return ⟨outer,pair,pitch,out,fun s h => (origin s).get (found s h)⟩
  none

end Vive.Core.Loops.Lanes
