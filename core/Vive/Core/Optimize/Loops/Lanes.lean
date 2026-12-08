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

def plan? (effects : EffectPlan) (p : CheckedProc) (region : Region) (facts : Facts p)
    (known : List (Nat × UInt64) := []) : Option (Plan p) := do
  let .inl plan ← choice? effects p region facts (fun _ _ _ _ _ => false) known | none
  return plan

end Vive.Core.Loops.Lanes
