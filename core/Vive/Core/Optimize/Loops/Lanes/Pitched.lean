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

-- Two adjacent counted loops may share an entry path consisting of
-- direct edges and a single initialization of the next induction slot.
private def nextLoop? (p : CheckedProc) (pc : Nat) (initial : UInt64) : Option Nat := do
  let mut pc := pc
  let mut counter : Option Nat := none
  for _ in [:p.code.size] do
    match ← p.code[pc]? with
    | .jump next => pc := next
    | .step (.set d (.lit n)) next _ =>
      guard (n == initial && counter.isNone)
      counter := some d
      pc := next
    | .step (.cmp .lt (.reg d) _) .. =>
      guard (counter == some d)
      return pc
    | _ => return ← none
  none

private def Plan.exitTest? (plan : Plan p) : Option Nat := do
  let .step (.cmp .lt (.reg column) width) _ done ← p.code[plan.header]? | none
  guard (column == plan.counter && width == plan.limit)
  return done

/-- The first loop copies a complete row into its destination. -/
def Plan.nextRows? (plan : Plan p) : Option Nat := do
  guard plan.body.copiedFields?.isSome
  nextLoop? p (← plan.exitTest?) 1

private def Plan.simpleRow (plan : Plan p) :=
  plan.fittedRow && plan.reductions.isEmpty && plan.writebacks.isEmpty &&
    plan.cursors == #[plan.counter] && plan.streams.choices.isEmpty && plan.body.windows.isEmpty &&
    plan.body.terms.all fun t => t matches .binary .. | .select .. | .read .. | .scalar (.binary ..)

private def Span.sameRow (a b : Span) :=
  a.contiguous && b.contiguous && a.view == b.view && a.layout == b.layout && a.offset == 0 && b.offset == 0

private def Span.rowOrigin? (s : Span) : Option Arg :=
  match s.base with
  | none => some (.lit 0)
  | some c => if c.scale == 1 && c.divisor == 1 then some (.reg c.axis) else none

/-- The seed's column bound counts complete cells in a checked window of
    the same input series. Failures in a clipped row can publish raw cells
    before the normalizing pass, so keep that source on its existing plan. -/
private def Plan.seriesWidth (seed : Plan p) (src : Span) (first pitch rows : Arg) : Bool := Id.run do
  let .reg index := seed.limit | return false
  let some (.result div slot true) := p.graph.valueAt? seed.header index | return false
  let some (.step (.divmod q _ (.reg len) (.lit k)) ..) := p.code[div]? | return false
  unless q == slot && k.toNat == src.layout.bytes do return false
  let some (.result read _ true) := p.graph.valueAt? div len | return false
  let some (.step (.len _ view) ..) := p.code[read]? | return false
  let some (.result site _ true) := p.graph.valueAt? read view | return false
  let some (.step (.openWindow window) ..) := p.code[site]? | return false
  let some series := window.series? | return false
  let valueAt : Nat → Arg → Option SSA.Value := fun pc => fun
    | .reg i => p.graph.valueAt? pc i
    | .lit k => some (.literal k)
  let same := fun x y => let v := valueAt site x; v.isSome && v == valueAt seed.header y
  return same (.reg window.source) (.reg src.view) && same window.start first &&
    same series.pitch pitch && same series.rows rows

private structure RowOperands where
  dst : Span
  src : Span
  precision : IEEE.Precision
  op : IEEE.Binary

private def Plan.rowOperands? (plan : Plan p) : Option RowOperands := do
  let (dst,.term k) ← plan.body.singleStore? | none
  let .scalar (.binary q op (.term x) (.term y)) ← plan.body.terms[k]? | none
  let .read prev ← plan.body.terms[x]? | none
  let .read src ← plan.body.terms[y]? | none
  guard (prev == dst && plan.body.reads.all fun a => a == dst || a == src)
  for h : i in [:plan.body.terms.size] do
    guard (i == k || !plan.body.terms[i].changesFPStatus)
  return ⟨dst,src,q,op⟩

/-- Each destination cell takes its seed from the first row, then visiting
    the source rows in order combines the old destination with the sample. -/
structure SeededTile (seed update : Plan p) extends RowLoop where
  dst : Span
  src : Span
  first : Arg
  pitch : Arg
  precision : IEEE.Precision
  op : IEEE.Binary
  matched : update.rowOperands? = some ⟨dst,src,precision,op⟩

/-- A copy and all updates visit complete contiguous cells in the same
    output. Require every live write to be represented by the row contents
    and the two counters. Bounds and separation are checked before the seed. -/
def Plan.seededTile? (seed update : Plan p) (parent : Nat) : Option (SeededTile seed update) := do
  guard (seed.nextRows? == some parent && seed.limit == update.limit &&
    seed.simpleRow && update.simpleRow && !seed.body.ambient && !update.body.ambient)
  let (outer,lap) ← update.rowLoop? parent
  guard (outer.tests.isEmpty)
  let ⟨origin,initial⟩ ← seed.body.copiedFields?
  match matched : update.rowOperands? with
  | some ⟨dst,src,q,op⟩ =>
    let layout := if q == .binary32 then ByteLayout.u32le else .u64le
    guard (dst.layout == layout && dst.sameRow initial && src.sameRow origin &&
      dst.base.isNone && initial.base.isNone && origin.cursor == seed.counter && initial.cursor == seed.counter &&
      src.cursor == update.counter && dst.cursor == update.counter)
    let (pitch,first) ← lap.coordinates? outer.row src
    guard (origin.rowOrigin? == some first && seed.seriesWidth src first pitch outer.rows)
    let slots := p.decl.slots.toArray
    for (_,ins,_,_) in outer.setup do
      let home ← match ins with
        | .set d _ | .bin _ d .. => some d
        | _ => none
      guard (home >= p.decl.args.length && slots[home]!.placeHome.isNone &&
        !p.occupiedAt parent home && !p.occupiedAt outer.exit home)
    let fixed : Arg → Bool
      | .lit _ => true
      | .reg i => seed.counter != i && outer.row != i &&
          p.occupiedAt seed.header i && update.unchanged lap i
    guard ([first,pitch,outer.rows,seed.limit].all fixed)
    return ⟨outer,dst,src,first,pitch,q,op,matched⟩
  | none => none

def SeededTile.nextMap? {seed update : Plan p} (tile : SeededTile seed update) :=
  nextLoop? p tile.exit 0

/-- The after-pass publishes a literal in place of every possible quiet
    arithmetic NaN. Apply its full test before publishing the packed result. -/
structure TileFinish where
  exit : Nat
  counter : Nat
  select : MaskedChoice

def SeededTile.finish? {seed update : Plan p} (tile : SeededTile seed update) (plan : Plan p) :
    Option TileFinish := do
  guard (tile.nextMap? == some plan.header && plan.limit == seed.limit && plan.simpleRow && !plan.hasFloat)
  let (dst,.term i) ← plan.body.singleStore? | none
  guard (dst.sameRow tile.dst && dst.base.isNone && dst.cursor == plan.counter && plan.body.reads.all (· == dst))
  let choice ← plan.body.maskedChoice? (← plan.body.terms[i]?)
  let .read raw ← plan.body.terms[choice.term]? | none
  guard (raw == dst && choice.other == .term choice.term)
  guard (choice.limit < (quietMask tile.precision &&& choice.mask))
  guard (changesOnlyNaNs tile.precision choice.mask.toNat choice.limit.toNat choice.replacement.toNat)
  return ⟨← plan.exitTest?,plan.counter,choice⟩

end Vive.Core.Loops.Lanes
