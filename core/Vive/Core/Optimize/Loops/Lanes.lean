-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.Frontier

namespace Vive.Core.Loops.Lanes

def plan? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let cursors := facts.recurrences.filterMap fun recurrence =>
    if recurrence.step == 1 then some recurrence.home else none
  guard (!cursors.isEmpty)
  let slots := Thunk.mk fun _ => p.decl.slots.toArray
  guard (region.members.any fun pc => match p.code[pc]! with
    | .step (.byteLoad ..) .. | .step (.octetLoad ..) .. => true
    | .step (.call _ [] args _) .. => args.any fun i =>
      match slots.get[i]!.ty with | .bytes | .mutbytes => true | _ => false
    | _ => false)
  let plan ← compile? effects p region.header region.members cursors known
  -- A scalar refusal ends the sequence of observable floating-point operations.
  -- A fitted prefix commits every lane whose arithmetic is executed.
  guard (!plan.hasFloat || plan.fittedMap || plan.fittedReduction)
  if plan.body.stores.size > 1 then
    guard (plan.hasFloat && plan.fittedMap && plan.reductions.isEmpty &&
      plan.body.stores.all fun out => out.fields.size == 1 && out.window.first.contiguous)
  if plan.body.ambientBinary then
    -- The caller's controls apply to each binary operation, including
    -- ordered replay when an intervening word expression observes NaN bits.
    guard (plan.fittedMap && plan.reductions.isEmpty &&
      plan.body.terms.all fun t => !t.changesFPStatus || t.binary32)
  return plan

def Plan.backingViews (plan : Plan p) (views : Array Nat) : Array Nat :=
  if plan.needsBacking then plan.spans.foldl (fun vs span => vs.push span.view) views else views

end Vive.Core.Loops.Lanes
