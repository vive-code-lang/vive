-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Patterns
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Optimize.Loops.Sites
import Vive.Core.Optimize.RecordValidation

/-! Qualify loop exits against the words that the calling convention publishes. -/
namespace Vive.Core.Loops.Observed

def records (outputs : Optimizer.FrameOutputs) (p : CheckedProc) (info : Info p) :=
  if !p.decl.slots.any (·.ty == .bytes) then {} else
    Std.HashMap.ofList <| info.cyclicPCs.toList.filterMap fun pc =>
      (RecordValidation.find? p outputs.results pc).map fun plan => (pc, plan)

/-- A fitted record shortcut removes complete visits to the source body.
    The setup includes the fitted span and, where observable, one replay. -/
def recordOffers (info : Info p) (validation : Std.HashMap Nat RecordValidation.Plan)
    : Array Offer := Id.run do
  let mut offers := #[]
  for (pc,r) in validation do
    let members := info.membersAt pc
    let replay := if r.action.total then 0 else members.size
    let cost : Cost := {scalar := Work.region p members, entry := {branches := 1, calls := 1},
                        recovery := {arithmetic := replay}, addedInstructions := replay}
    offers := offers.push ⟨pc,.record,members,cost,0⟩
  return offers

end Vive.Core.Loops.Observed
