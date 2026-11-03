-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Effects
import Vive.Core.Optimize.Loops.Elements
import Vive.Core.Optimize.Loops.Bulk
import Vive.Core.Optimize.Loops.Motion

namespace Vive.Core.Loops.Ordered

/-- A scalar schedule retains all original operations and side exits. Its span
    proofs apply only after the entry tests and this variant's word guards. -/
structure Counted where
  trip : Trip
  spans : Array Span
  guards : List (Nat × UInt64) := []
  bulk : Option Bulk := none
  motion : Motion.Plan := {}
  deriving Inhabited

inductive Plan (p : CheckedProc) where
  | elements (region : Region) (map : Elements)
  | counted (region : Region) (variants : Array Counted)
  | motion (region : Region) (scratch : Motion.Plan)
  deriving Inhabited

def Plan.region : Plan p → Region
  | .elements r _ | .counted r _ | .motion r _ => r

/-- An entry preflight can remove checks while retaining the original loop
    body. Keeping one call site lets the native compiler inline the same
    helper on fitted and short inputs. All external entries refresh the fit. -/
def Plan.sharedSpan? (plan : Plan p) (proved : Nat → Bool) : Option Counted := do
  let .counted r #[c] := plan | none
  guard (c.trip.step.natAbs == 1 && c.bulk.isNone && c.motion.items.isEmpty)
  guard (r.entries.all (·.target == r.header) &&
    r.members.any fun pc => p.code[pc]! matches .step (.call ..) ..)
  let spans := c.spans.filter fun s => !proved s.pc
  guard (!spans.isEmpty && spans.all fun s =>
    s.scale == 1 && s.offset == 0 &&
      (Optimizer.Access.atInstr p.code[s.pc]!).any (·.index == s.base))
  return {c with spans}

private def counted? (p : CheckedProc) (effects : EffectPlan) (r : Region) (f : Facts p) (defs : Definitions p) :
    Option Counted := do
  let trip ← f.trip
  -- A scalar lap starts at the original header. A pre-test with a prologue
  -- must execute that prologue once more before leaving the loop.
  guard (trip.postTest || trip.test == r.header)
  let slots := p.decl.slots.toArray
  let occupied := p.occupied[r.header]?.getD 0
  let available := fun (a : Arg) => match a with
    | .lit _ => true
    | .reg i => occupied.testBit i
  guard (occupied.testBit trip.counter && available trip.limit && f.guards.all fun g => occupied.testBit g.1)
  let observed := effects.region p r.members
  let views := (f.accesses.toList.map (·.view)).eraseDups.filter fun home =>
    let view := (slots[home]?).map (·.ty)
    (view == some .bytes || view == some .mutbytes || view == some (.slice .octet)) &&
      occupied.testBit home && observed.stableExtent home
  let spans := f.accesses.filter fun s => views.contains s.view && available s.base &&
    (p.code[s.pc]! matches .step (.byteLoad ..) .. | .step (.octetLoad ..) .. | .step (.byteStore ..) ..) &&
    s.scale.natAbs < UInt64.size && s.step.natAbs < UInt64.size && s.offset.natAbs < UInt64.size
  let motion := Motion.select defs r f
  guard (!spans.isEmpty || !motion.items.isEmpty)
  return {trip,spans,guards := f.guards,bulk := bulk? p r f trip spans,motion}

private def scalarRegion (p : CheckedProc) (r : Region) : Bool :=
  r.children.isEmpty && r.members.all fun pc => match p.code[pc]! with
    | .jump _ => true
    | .step op .. => !(op matches .bank .. | .protocol .. | .choice | .joinStart)
    | _ => false

def select (program : Checked) (effects : EffectPlan) (p : CheckedProc) (r : Region)
    (f : Facts p) (defs : Definitions p) (ordinary : Thunk (Facts p)) : Option (Plan p) := do
  if let some map := elements? program p r.header then return .elements r map
  guard (scalarRegion p r)
  if let some c := counted? p effects r f defs then
    -- Hoisting total word operations needs no estimated trip count or
    -- duplicated scalar fallback when no fit or specialization test is due.
    if c.guards.isEmpty && c.spans.isEmpty && c.trip.step.natAbs == 1 then
      return .motion r c.motion
    return .counted r #[c]
  let mut variants := #[]
  for choice in (entryGuards p r).toList.take 4 do
    if let some c := counted? p effects r (defs.facts r (choice :: f.guards)) defs then
      variants := variants.push c
  if !variants.isEmpty then return .counted r variants
  let scratch := Motion.select defs r ordinary.get
  guard (!scratch.items.isEmpty)
  return .motion r scratch


/-- Resolve all fresh-buffer copy origins in one demand-driven solve. -/
def withBackings (p : CheckedProc) (effects : EffectPlan) (plans : Array (Plan p)) : Array (Plan p) := Id.run do
  let mut wanted := #[]
  for plan in plans do
    if let .counted _ variants := plan then
      for c in variants do
        if let some (src,dst) := c.bulk.bind Bulk.appendPair? then
          wanted := (wanted.push src).push dst
  if wanted.isEmpty then return plans
  let origins := effects.backings p wanted
  return plans.map fun
    | .counted r variants => .counted r (variants.map fun c =>
      {c with bulk := c.bulk.map (·.withBackings origins r.header)})
    | plan => plan

end Vive.Core.Loops.Ordered
