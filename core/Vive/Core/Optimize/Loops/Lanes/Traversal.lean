-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Helpers
import Vive.Core.Optimize.Loops.Lanes.PackedWord
import Vive.Core.Optimize.LiteralBranches
import Vive.Core.Optimize.Loops.Info
import Vive.Core.SlotTable

/-! Symbolically execute one path from a loop header to its backedge. A
split retains the lap at each branch so its matching arm can resume there. -/
namespace Vive.Core.Loops.Lanes

/-- An operand that a complete lap can bind at its entry. -/
inductive ConditionInput where
  | word (value : Arg)
  | extent (view : Nat)
  deriving DecidableEq

/-- An unresolved comparison whose operands come directly from the loop
    entry. Both complete laps must return those operand homes intact. -/
structure Condition where
  cmp : Cmp
  left : ConditionInput
  right : ConditionInput
  deriving DecidableEq

/-- A stable branch selects a byte descriptor for a single lane read. -/
structure ReadChoice where
  test : Condition
  view : Nat
  alternative : Nat
  primaryOnTrue : Bool

/-- The selected descriptors in evaluation order and indexed by their
    substituted view. A presence test relies on a fitted read. -/
structure StreamReads where
  fitsPresence : Bool := false
  choices : Array ReadChoice := #[]
  byView : Std.HashMap Nat ReadChoice := {}

private def ConditionInput.ofValue? (body : Body) (v : Value) : Option ConditionInput := do
  if let some arg := v.arg? then return .word arg
  let .term i := v | none
  let .extent view ← body.terms[i]? | none
  return .extent view

def Condition.ofTest? (body : Body) (t : Test) : Option Condition := do
  return ⟨t.cmp, ← ConditionInput.ofValue? body t.left, ← ConditionInput.ofValue? body t.right⟩

private def Condition.agrees (a b : Condition) : Bool :=
  a == b || (a.cmp == .eq && b.cmp == .eq && a.left == b.right && a.right == b.left)

/-- A binary split can use any stable comparison. Additional cases must
    be disjoint equalities on the same entry operand. -/
private def Condition.key? : Condition → Option (ConditionInput × UInt64)
  | ⟨.eq, input, .word (.lit n)⟩ | ⟨.eq, .word (.lit n), input⟩ => some (input,n)
  | _ => none

private def Condition.distinctKey (a b : Condition) : Bool :=
  match a.key?, b.key? with
  | some (x,i), some (y,j) => x == y && i != j
  | _, _ => false

private def Condition.hasExtent (t : Condition) : Bool :=
  (t.left matches .extent _) || (t.right matches .extent _)

/-- Position in a lap and the branch facts accumulated before it. -/
structure LapCursor where
  pc : Nat
  visited : Nat := 0
  present : Array Nat := #[]
  endpoint : Bool := false
  branched : Bool := false

@[inline] private def LapCursor.advance (s : LapCursor) (pc : Nat) :=
  {s with pc, visited := s.visited+1}

/-- Capture the frame at the first comparison or call for each split key.
    During the walk the frame can change independently of the cursor. -/
structure LapEntry extends LapCursor where
  lap : Lap

inductive Arm where
  | fallback
  | matching (test : Condition) (entry : LapEntry)

structure SplitTrace where
  cases : Array (Condition × LapEntry) := #[]
  work : Nat := 0

def SplitTrace.isEmpty (trace : SplitTrace) : Bool := trace.cases.isEmpty

/-- Share the allowance for visiting source operations, expanding calls,
    and inspecting frame slots across the matching and default laps. -/
private def Arm.follow? (arm : Arm) (trace : SplitTrace) (test : Condition)
    (entry : LapEntry) (budget : Nat) : Option (Bool × SplitTrace) := do
  match arm with
  | .matching key _ =>
    if key.agrees test then return (true,trace)
    guard (key.distinctKey test)
    return (false,trace)
  | .fallback =>
    let probes := trace.work + trace.cases.size
    guard (trace.cases.size ≤ 1 || probes ≤ budget)
    if trace.cases.any (fun (key,_) => key.agrees test) then
      return (false,{trace with work := probes})
    if let some (first,_) := trace.cases[0]? then guard (first.distinctKey test)
    -- Each additional plan inspects the scalar frame and the terms in
    -- its retained prefix. Charge before publishing the snapshot.
    let body := entry.lap.body
    let work := probes + entry.lap.frame.size + body.terms.size + body.tests.size +
      body.windows.size + body.stores.size + entry.present.size
    guard (trace.isEmpty || work ≤ budget)
    return (false,⟨trace.cases.push (test,entry),work⟩)

/-- Identify the extent tested against a known word on an equality edge. -/
private def Test.equalExtent? (t : Test) (body : Body) (word : Value) : Option Nat := do
  guard (t.cmp == .eq)
  let .extent view ← body.node? (← word.other? t.left t.right) | none
  return view

/-- A checked read cannot start at the end of its own view. Consume the
    load on the unequal edge only when it uses the exact tested address
    and contributes a span to the fitted prefix (Span.fit_before). -/
private def Lap.endRead? (lap : Lap) (t : Test) (ty : Nat → Ty) (op : Instr) :
    Option (Lap × Nat × Nat) := do
  let .step (.byteLoad dst view index layout) next _ := op | none
  let address ← lap.read index
  guard (address != .literal 0 && t.equalExtent? lap.body address == some view)
  let .whole root ← lap.views[view]?.join | none
  guard (view == root)
  let lap ← lap.primitive ty (.byteLoad dst view index layout)
  let .term i ← lap.read (.reg dst) | none
  let .read _ ← lap.body.terms[i]? | none
  return (lap,next,view)

/-- Both loads write the same slot and reach the same next operation.
    Represent their shared index and layout by a read from the immutable
    slot, bound to the selected descriptor for the fitted prefix. -/
private def Lap.chooseRead? (lap : Lap) (p : CheckedProc) (ty : Nat → Ty)
    (test : Condition) (yes no : Nat) : Option (Lap × ReadChoice × Nat) := do
  let .step (.byteLoad slot first index layout) a _ ← p.code[yes]? | none
  let .step (.byteLoad other second offset kind) b _ ← p.code[no]? | none
  guard (slot == other && kind == layout && offset == index && first != second)
  let finish ← LiteralBranches.join? p a b
  let primary := ty first == .bytes
  let (view,alt) := if primary then (first,second) else (second,first)
  guard (ty view == .bytes && (ty alt == .bytes || ty alt == .mutbytes))
  let .whole v ← lap.views[view]?.join | none
  let .whole a ← lap.views[alt]?.join | none
  guard (v == view && a == alt)
  let lap ← lap.primitive ty (.byteLoad slot view index layout)
  return (lap,⟨test,view,alt,primary⟩,finish.val)

/-- Count reads once. Only a sole read of a view can substitute its
    descriptor without changing the address of an independent read. -/
private def Lap.streamReads? (lap : Lap) (p : CheckedProc) (head : Nat)
    (present : Array Nat) (choices : Array ReadChoice) (endpoint : Bool) : Option StreamReads := do
  if present.isEmpty && choices.isEmpty then return {}
  -- A shifted read from the destination would send overlapping streams
  -- back to scalar execution. Keep their original ordered schedule.
  if endpoint then
    let dst := lap.body.singleStore?
    guard (dst.isSome || lap.body.stores.isEmpty)
    guard (dst.all fun (out,_) => lap.body.reads.all fun src => src.view != out.view || src == out)
  let mut reads : Std.HashMap Nat Nat := {}
  for src in lap.body.reads do reads := reads.insert src.view (reads.getD src.view 0 + 1)
  for view in present do
    let some (.whole root) := lap.views[view]?.join | none
    guard (view == root && p.occupiedAt head view && reads.contains view)
  let mut byView : Std.HashMap Nat ReadChoice := {}
  for c in choices do
    guard (p.occupiedAt head c.view && p.occupiedAt head c.alternative &&
      reads[c.view]? == some 1 && !byView.contains c.view)
    byView := byView.insert c.view c
  return { fitsPresence := !present.isEmpty && !endpoint, choices, byView }

/-- All paths through this lap start at the same edge. Compute joins
    only when an unresolved branch needs them. -/
structure Traversal (p : CheckedProc) where
  effects : EffectPlan
  table : SlotTable p
  region : Region
  first : Nat
  private post : Helpers.Joins := Thunk.mk fun _ => Helpers.lapJoins? p region.contains region.header first

def Traversal.enter (walk : Traversal p) (unitCursors : Array Nat)
    (known : List (Nat × UInt64) := []) : Lap := Id.run do
  let head := walk.region.header
  let slots := walk.table.val
  -- Resume each batch with the scalar homes live at the header.
  -- A formal or addressable place can also be observable by the caller.
  let arity := p.decl.args.length
  let live := p.occupancy[head]?
  let mut initial : Array (Option Value) := slots.mapIdx fun i s =>
    if (inline s.ty.isScalar) && (i < arity || s.placeHome.isSome || live.any (·.contains i))
    then some (Value.input i) else none
  -- A prepared SSA result can dominate this header after removing
  -- an untaken edge from the source graph.
  for (i,v) in p.graph.values[head]! do
    let .result _ home true := v | continue
    if i == home && slots[i]!.ty.isScalar && initial[i]!.isNone then
      initial := initial.set! i (some (Value.input i))
  for (i,n) in known do
    if initial[i]? matches some (some (Value.input _)) then initial := initial.set! i (some (.literal n))
  let views := slots.mapIdx fun i s => if inline s.ty.isByteView then some (ViewBinding.whole i) else none
  -- Bound the expanded callees across the whole lap, including repeated
  -- visits to the same acyclic helper from distinct call sites.
  return {frame := initial, views, cursors := unitCursors, mapperSteps := Lap.allowance walk.region.size}

/-- A source cell read borrows, copies its scalar, and ends the loan. The
    group's table test admits every possible key before it starts. -/
private def Traversal.cellImage? (walk : Traversal p) (lap : Lap)
    (next loan view : Nat) (key : Arg) : Option (Lap × Nat) := do
  guard (p.occupiedAt walk.region.header view)
  let (elem,limit) ← match walk.table.val[view]!.ty with
    | .array n elem | .ref (.array n elem) => some (elem,some n)
    | .slice elem | .buf elem | .ref (.buf elem) => some (elem,none)
    | _ => none
  let rep := (← elem.intDomain?).rep
  guard (!rep.signed && walk.region.contains next)
  let .step (.scalar dst (.project home ⟨true,[]⟩)) dropPC _ ← p.code[next]? | none
  guard (home == loan && walk.region.contains dropPC)
  let .step (.drop released) finish _ ← p.code[dropPC]? | none
  guard (released == loan)
  let lap := lap.withLimits
  let value ← lap.read key
  let count := value.capIn lap.limits [] + 1
  guard (limit.all (count ≤ ·) && count * (rep.bits / 8) < UInt64.size)
  return (lap.load dst (.imageRead (.cells view) count rep value), finish)

/-- Follow one lap and retain each checked exit in source order. -/
def Traversal.run? (walk : Traversal p) (start : Lap) (arm : Option Arm)
    (onCell : Option (Lap → Op → Option Lap) := none)
    (ordinal : Option Nat := none) (joinStore := false) :
    Option (Lap × SplitTrace × StreamReads) := do
  let slots := walk.table.val
  let head := walk.region.header
  let count := walk.region.size
  let inside := walk.region.contains
  let ty := fun (i : Nat) => slots[i]!.ty
  let budget := Lap.allowance (count + slots.size)
  let (entry,trace) : LapEntry × SplitTrace := match arm with
    | some (.matching test atTest) => (atTest,{cases := #[(test,atTest)]})
    | _ => ({lap := start,pc := walk.first},{})
  let origin := entry.visited
  let helpers := entry.lap.mapperSteps
  let mut lap := entry.lap
  let mut cursor := entry.toLapCursor
  let mut choices := #[]
  let mut decision := trace
  for _ in [origin:count] do
    let pc := cursor.pc
    if pc == head then break
    guard (inside pc)
    match ← p.code[pc]? with
    | .jump dst => cursor := cursor.advance dst
    | .step (.cmp c x y) next other =>
      let t := Test.mk c (← lap.read x) (← lap.read y) true
      if let some taken := t.constant? then
        cursor := cursor.advance (if taken then next else other)
        continue
      if next == other then
        cursor := cursor.advance next
        continue
      let success := inside next
      let refusal := inside other
      if success != refusal then
        lap ← lap.test {t with takeTrue := success}
        cursor := cursor.advance (if success then next else other)
      else if ordinal.any t.ordinalZero then
        let (result,finish) ← Helpers.branchAt? walk.effects p slots walk.post pc lap
        guard (inside finish)
        lap := result
        cursor := cursor.advance finish
      else if let some (result,finish,view) := lap.endRead? t ty p.code[other]! then
        guard (success && refusal)
        lap := result
        cursor := {cursor.advance finish with present := cursor.present.push view, endpoint := true}
      -- Select the arm before its first ambient operation. A later
      -- pure branch can join the arithmetic through a selection.
      else if let some test := (Condition.ofTest? lap.body t).filter
          (fun test => if arm.isNone then !test.hasExtent else !lap.body.ambient) then
        if let some path := arm then
          let taken := cursor.advance next
          let (take,tests) ← path.follow? decision test ⟨taken,lap⟩ budget
          decision := tests
          cursor := if take then taken else {taken with pc := other}
        else if let some (result,choice,join) := lap.chooseRead? p ty test next other then
          lap := result
          cursor := cursor.advance join
          choices := choices.push choice
        else
          guard joinStore
          let (result,finish) ← Helpers.branchAt? walk.effects p slots walk.post pc lap true
          guard (inside finish)
          lap := result
          cursor := cursor.advance finish
      else if let some (result,finish) := Helpers.branchAt? walk.effects p slots walk.post pc lap then
        guard (inside finish)
        lap := result
        cursor := cursor.advance finish
      else
        guard (success && refusal)
        let view ← t.equalExtent? lap.body (.literal 0)
        cursor := {cursor.advance other with present := cursor.present.push view, branched := true}
    | .step (.call name _ actuals windows) next _ =>
      if let some expanded := Helpers.expand walk.effects name lap actuals windows (allowAmbient := true) then
        lap := expanded
      else
        let path ← arm
        let want := path matches .matching ..
        let (nextLap,test) ← Helpers.expandEntry? walk.effects name lap actuals windows want
        let condition ← Condition.ofTest? nextLap.body test
        let (take,tests) ← path.follow? decision condition ⟨cursor,lap⟩ budget
        guard (take == want)
        decision := tests
        lap := nextLap
      cursor := cursor.advance next
    | .step op next _ =>
      if let .borrowCell loan view key := op then
        if onCell.isNone then
          let (result,finish) ← walk.cellImage? lap next loan view key
          lap := result
          cursor := cursor.advance finish
          continue
      lap ← (onCell.bind fun f => f lap op) <|> lap.primitive ty op
      cursor := cursor.advance next
    | _ => return ← none
  let ⟨pc,visited,present,endpoint,branched⟩ := cursor
  guard (pc == head && (!lap.body.reads.isEmpty || lap.body.wordStore?.isSome))
  guard (!branched || !lap.body.terms.any Term.changesFPStatus)
  let work := decision.work + (visited-origin) + (helpers-lap.mapperSteps)
  return (lap,{decision with work},← lap.streamReads? p head present choices endpoint)

end Vive.Core.Loops.Lanes
