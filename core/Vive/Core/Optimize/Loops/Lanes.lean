-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.Frontier

namespace Vive.Core.Loops.Lanes

def unitCursors (facts : Facts p) : Array Nat :=
  facts.recurrences.filterMap fun r => if r.step == 1 then some r.home else none

def choice? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (admit : RowAdmission) (known : List (Nat × UInt64)) (stored : StoredWord.Plan p := none)
    (retained : HeaderBounds := Thunk.pure none) : Option (Plan p ⊕ Split p) := do
  let cursors := unitCursors facts
  guard (!cursors.isEmpty)
  let slots := Thunk.mk fun _ => p.decl.slots.toArray
  guard (region.members.any fun pc => match p.code[pc]! with
    | .step (.byteLoad ..) .. | .step (.octetLoad ..) .. | .step (.byteStore ..) .. => true
    | .step (.call _ [] args _) .. => args.any fun i => slots.get[i]!.ty.isByteView
    | _ => false)
  compileChoice? effects p region.header region.members cursors known stored retained admit

/-- Plans for a literal supplied to a helper by an invariant scalar.
    Each option can retain its usual choice of publication expression. -/
structure CallChoices (p : CheckedProc) where
  selector : Nat
  variants : Array (UInt64 × (Plan p ⊕ Split p))

private def branches (v : Plan p ⊕ Split p) := Sum.elim (fun p => [p]) Split.arms v

def CallChoices.arms (choices : CallChoices p) :=
  choices.variants.toList.flatMap (fun v => branches v.2)

def CallChoices.withBacking (choices : CallChoices p) (backing : Backings p) : CallChoices p :=
  {choices with variants := choices.variants.map fun (key,v) =>
    (key, v.map (fun p => p.withBacking backing) (fun s => s.withBacking backing))}

private abbrev Key := Nat × UInt64

private def literalTest? : Instr → Option Key
  | .step (.cmp _ (.reg i) (.lit n)) .. | .step (.cmp _ (.lit n) (.reg i)) .. => some (i,n)
  | _ => none

private structure Helper where
  size : Nat
  keys : Thunk (Array Key)

structure SelectorIndex where
  private mk ::
  slots : Array Slot
  written : Std.HashSet Key
  helpers : Std.HashMap String Helper

/-- A source-level equality test already selects that value. Prefer
    values introduced by the helper and avoid offering duplicate cases.
    Each callee's comparisons are collected on first use in this worker. -/
def selectorIndex (effects : EffectPlan) (p : CheckedProc) : SelectorIndex := Id.run do
  let mut chosen : Std.HashSet Key := {}
  let mut helpers : Std.HashMap String Helper := {}
  for line in p.code do
    if line matches .step (.cmp .eq ..) .. then
      if let some pair := literalTest? line then chosen := chosen.insert pair
    if let .step (.call name [] _ _) .. := line then
      if helpers.contains name then continue
      let some q := effects.procedure? name | continue
      let n := q.decl.args.length
      let hints := Thunk.mk fun _ => q.code.filterMap (fun op => (literalTest? op).filter (·.1 < n))
      helpers := helpers.insert name ⟨q.code.size,hints⟩
  return ⟨p.decl.slots.toArray,chosen,helpers⟩

private def selectorHints (index : Thunk SelectorIndex) (p : CheckedProc) (r : Region)
    (known : List Key) : Array Key × Nat := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut keys := #[]
  let mut visits := 0
  let limit := Lap.allowance (r.members.size + p.decl.slots.length)
  for pc in r.members do
    let .step (.call name [] args _) .. := p.code[pc]! | continue
    let sources := index.get
    let some callee := sources.helpers[name]? | continue
    if visits + callee.size > limit then continue
    visits := visits + callee.size
    let actual := args.toArray
    for (i,n) in callee.keys.get do
      let slot := actual[i]!
      let key := (slot,n)
      if sources.written.contains key || seen.contains key then continue
      if sources.slots[slot]!.ty != .word || !p.occupiedAt r.header slot || known.any (·.1 == slot) then continue
      seen := seen.insert key
      keys := keys.push key
  return (keys,visits)

/-- Try literal tests from a helper only after ordinary planning has
    exhausted its facts. All arms must cover this same loop, keep the
    selector and publish a prefix. -/
def callChoices? (index : Thunk SelectorIndex) (p : CheckedProc) (r : Region) (known : List (Nat × UInt64))
    (choose : List (Nat × UInt64) → Option (Plan p ⊕ Split p)) : Option (CallChoices p) := do
  guard (r.members.any fun pc => p.code[pc]! matches .step (.byteLoad ..) ..)
  guard (r.members.any fun pc => p.code[pc]! matches .step (.byteStore ..) ..)
  let (keys,helperSize) := selectorHints index p r known
  let mut budget := Lap.allowance (r.members.size + p.decl.slots.length + helperSize)
  let mut selector := none
  let mut variants := #[]
  for (slot,x) in keys do
    if selector.any (· != slot) then continue
    if r.members.size > budget then break
    budget := budget - r.members.size
    let some plan := choose ((slot,x) :: known) | continue
    let eligible := fun (arm : Plan p) =>
      arm.stableInput slot && arm.storedPrefix.isSome
    let arms := branches plan
    budget := arms.foldl (fun b a => b - a.expandedInstructions) budget
    unless arms.all eligible do continue
    selector := some slot
    variants := variants.push (x,plan)
  return ⟨← selector, variants⟩

def plan? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let .inl plan ← choice? effects p region facts (fun _ _ _ _ _ => false) known | none
  return plan

end Vive.Core.Loops.Lanes
