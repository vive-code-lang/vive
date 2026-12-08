-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Facts
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.Frontier

namespace Vive.Core.Loops.Lanes

private def accept (plan : Plan p) : Option Unit := do
  -- A scalar refusal ends the sequence of observable floating-point operations.
  -- A fitted prefix commits every lane whose arithmetic is executed.
  guard (!plan.hasFloat || plan.fittedMap || plan.fittedReduction)
  if plan.body.stores.size > 1 then
    guard ((plan.hasFloat || plan.splitsWords) && plan.fittedMap && plan.reductions.isEmpty &&
      plan.body.stores.all fun out => out.fields.size == 1 && out.window.first.contiguous)
  if plan.body.ambient then
    -- The caller's controls apply to each binary operation, including
    -- ordered replay when an intervening word expression observes NaN bits.
    guard (plan.fittedMap && plan.reductions.isEmpty)
  return ()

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
  let choice ← compileChoice? effects p region.header region.members cursors known stored retained admit
  match choice with
  | .inl plan => accept plan
  | .inr s =>
    accept s.matchArm
    accept s.otherArm
    let a := s.matchArm
    let b := s.otherArm
    guard (!a.hasFloat && !b.hasFloat)
    guard (!a.body.reads.isEqv b.body.reads (fun x y => x.layout == y.layout) || a.body.tests.size != b.body.tests.size ||
      (a.extremumPrefix.isSome && b.extremumPrefix.isSome && a.body.reads != b.body.reads))
  return choice

def plan? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let .inl plan ← choice? effects p region facts (fun _ _ _ _ _ => false) known | none
  return plan

end Vive.Core.Loops.Lanes
