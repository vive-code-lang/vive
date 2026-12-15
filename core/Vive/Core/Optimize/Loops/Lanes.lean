-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Summary
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

def choice? (effects : EffectPlan) (table : SlotTable p) (region : Region) (facts : Facts p)
    (admit : RowAdmission) (known : List (Nat × UInt64)) (stored : StoredWord.Plan p := none)
    (retained : HeaderBounds := Thunk.pure none) (helperSelected := false) : Option (Choice p) := do
  -- This is only a candidate. The completed lap must advance it by one.
  let cursors := match p.code[region.header]? with
    | some (.step (.scalar _ (.integer ⟨.lt,_,_⟩ (.reg i) _)) ..) => #[i]
    | _ => facts.unitCursors
  guard (!cursors.isEmpty)
  guard (region.members.any fun pc => match p.code[pc]! with
    | .step (.byteLoad ..) .. | .step (.octetLoad ..) .. | .step (.byteStore ..) .. => true
    | .step (.call _ [] args _) .. => args.any fun i => table.val[i]!.ty.isByteView
    | _ => false)
  compileChoice? effects table region cursors known stored retained admit helperSelected

private abbrev Key := Nat × UInt64

private def literalTest? : Instr → Option Key
  | .step (.cmp _ (.reg i) (.lit n)) .. | .step (.cmp _ (.lit n) (.reg i)) .. => some (i,n)
  | _ => none

private structure Helper where
  size : Nat
  keys : Thunk (Array Key)
  forwarded : Thunk (Array Key)

structure SelectorIndex (p : CheckedProc) where
  private mk ::
  table : SlotTable p
  written : Std.HashSet Key
  helpers : Std.HashMap String Helper

/-- Map a direct callee's literal tests to the helper's parameters.
    These values are hints. Each resulting plan must prove stability. -/
private def forwardedKeys (effects : EffectPlan) (q : CheckedProc) (direct : Array Key) : Array Key := Id.run do
  let n := q.decl.args.length
  let mut keys := direct
  let mut room := Lap.allowance q.code.size
  for line in q.code do
    let .step (.call inner [] args _) .. := line | continue
    unless args.any (· < n) do continue
    let some callee := effects.procedure? inner | continue
    if callee.code.size > room then continue
    room := room - callee.code.size
    let actual := args.toArray
    for test in callee.code do
      let some (i,x) := literalTest? test | continue
      if let some src := actual[i]? then
        if src < n then keys := keys.push (src,x)
  return keys

/-- A source-level equality test already selects that value. Prefer
    values introduced by the helper and avoid offering duplicate cases.
    Each callee's comparisons are collected on first use in this worker. -/
def selectorIndex (effects : EffectPlan) (table : SlotTable p) : SelectorIndex p := Id.run do
  let mut chosen : Std.HashSet Key := {}
  let mut helpers : Std.HashMap String Helper := {}
  for line in p.code do
    if line matches .step (.cmp .eq ..) .. then
      if let some pair := literalTest? line then chosen := chosen.insert pair
    if let .step (.call name [] _ _) .. := line then
      if helpers.contains name then continue
      let some q := effects.procedure? name | continue
      let n := q.decl.args.length
      let hints := deferredIndex fun _ => q.code.filterMap (fun op => (literalTest? op).filter (·.1 < n))
      let forwarded := Thunk.mk fun _ => forwardedKeys effects q hints.get
      helpers := helpers.insert name ⟨q.code.size,hints,forwarded⟩
  return ⟨table,chosen,helpers⟩

private def selectorHints (index : Thunk (SelectorIndex p)) (r : Region)
    (known : List Key) (more := false) : Array Key × Nat := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut keys := #[]
  let mut visits := 0
  let limit := Lap.allowance (r.size + p.decl.slotCount)
  for pc in r.members do
    let .step (.call name [] args _) .. := p.code[pc]! | continue
    let sources := index.get
    let some callee := sources.helpers[name]? | continue
    if visits + callee.size > limit then continue
    visits := visits + callee.size
    let actual := args.toArray
    for (i,n) in (if more then callee.forwarded.get else callee.keys.get) do
      let slot := actual[i]!
      let key := (slot,n)
      if sources.written.contains key || seen.contains key then continue
      if sources.table.val[slot]!.ty != .word || !p.occupiedAt r.header slot || known.any (·.1 == slot) then continue
      seen := seen.insert key
      keys := keys.push key
  return (keys,visits)

/-- A singleton between two tested values can be the remaining arm
    of an opcode range. Offer the exact value to the same checked planner. -/
private def withSingletons (keys : Array Key) : Array Key := Id.run do
  let names := Std.HashSet.ofArray keys
  let mut values := keys
  for (slot,x) in keys do
    if x + 2 > x && names.contains (slot,x+2) && !names.contains (slot,x+1) then
      values := values.push (slot,x+1)
  return values

/-- Try literal tests from a helper only after ordinary planning has
    exhausted its facts. All arms must cover this same loop, keep the
    selector and publish a prefix. -/
def callChoices? (index : Thunk (SelectorIndex p)) (r : Region) (known : List (Nat × UInt64))
    (choose : Bool → List (Nat × UInt64) → Option (Choice p)) : Option (CallChoices p) := do
  guard (r.members.any fun pc => p.code[pc]! matches .step (.byteLoad ..) ..)
  guard (r.members.any fun pc => p.code[pc]! matches .step (.byteStore ..) ..)
  let (keys,helperSize) := selectorHints index r known
  guard (!keys.isEmpty)
  let mut budget := Lap.allowance (r.size + p.decl.slotCount + helperSize)
  let mut selector := none
  let mut variants : Array (UInt64 × Choice p) := #[]
  -- Extend only a dispatch that already has a packed arm, preserving
  -- the selected counter, selector and ordinary fallback.
  for ordered in [false,true] do
    if ordered && (selector.isNone || budget < r.size) then break
    let inputs := if ordered then withSingletons (selectorHints index r known true).1 else keys
    let packed := Std.HashSet.ofArray (variants.map Prod.fst)
    for (slot,x) in inputs do
      if ordered && (packed.contains x || index.get.written.contains (slot,x)) then continue
      if selector.any (· != slot) then continue
      if r.size > budget then break
      budget := budget - r.size
      let some plan := choose ordered ((slot,x) :: known) | continue
      let eligible := fun (arm : Plan p) =>
        arm.stableInput slot && arm.storedPrefix.isSome
      let arms := Choice.arms plan
      budget := arms.foldl (fun b a => b - a.expandedInstructions) budget
      unless arms.all eligible do continue
      if ordered && !arms.any (fun a => a.storedPrefix matches some .ordered) then continue
      selector := some slot
      variants := variants.push (x,plan)
  return ⟨← selector, variants⟩

def plan? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let .inl plan ← choice? effects p.slotTable region facts (fun _ _ _ _ _ => false) known | none
  return plan

end Vive.Core.Loops.Lanes
