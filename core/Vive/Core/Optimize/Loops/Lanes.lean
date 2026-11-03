-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Lanes.Body

namespace Vive.Core.Loops.Lanes

def plan? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let cursors := facts.recurrences.filterMap fun recurrence =>
    if recurrence.step == 1 then some recurrence.home else none
  guard (!cursors.isEmpty)
  let slots := Thunk.mk fun _ => p.decl.slots.toArray
  guard (region.members.any fun pc => match p.code[pc]! with
    | .step (.byteLoad ..) .. | .step (.octetLoad ..) .. => true
    | .step (.call _ [] args []) .. => args.any fun i =>
      match slots.get[i]!.ty with | .bytes | .mutbytes => true | _ => false
    | _ => false)
  let plan ← compile? effects p region.header region.members cursors known
  -- A scalar refusal ends the sequence of observable floating-point operations.
  -- A fitted prefix commits every lane whose arithmetic is executed.
  guard (!plan.hasFloat || plan.fittedMap || plan.fittedReduction)
  return plan

/-- All mutating lane plans in this body share one provenance solve. A
service entry can consume unconditional separation, while an admitted C
byte entry also consumes the caller's exclusive borrow guarantee. -/
def withBackings (p : CheckedProc) (effects : EffectPlan) (plans : Array (Plan p)) : Array (Plan p) := Id.run do
  let mut views := #[]
  for plan in plans do
    if plan.needsBacking then
      for span in plan.spans do
        unless views.contains span.view do views := views.push span.view
  if views.isEmpty then return plans
  let backing := effects.backings p views
  return plans.map (·.withBacking backing)

end Vive.Core.Loops.Lanes
