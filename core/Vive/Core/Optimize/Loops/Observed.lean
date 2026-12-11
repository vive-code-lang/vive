-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Selection
import Vive.Core.Optimize.Loops.Sites
import Vive.Core.Optimize.RecordValidation

/-! Qualify loop exits against the words that the calling convention publishes. -/
namespace Vive.Core.Loops.Observed

/-- Keep the frame homes used to qualify a record exit with its replay recipe. -/
def recordOffers (words : List Nat) (p : CheckedProc) (info : Info p) (stored : StoredWord.Plan p) : Array (Offer p stored) := Id.run do
  unless p.decl.slots.any (·.ty.byteCarrier == .bytes) do return #[]
  let mut offers := #[]
  for pc in info.cyclicPCs do
    let some r := RecordValidation.find? p (fun _ => words) pc | continue
    let members := info.membersAt pc
    let replay := if r.action.total then 0 else members.size
    let cost : Cost := {scalar := Work.region p members, entry := {branches := 1, calls := 1},
                        recovery := {arithmetic := replay}, addedInstructions := replay}
    offers := offers.push ⟨pc,.record words r,members,cost,0⟩
  return offers

end Vive.Core.Loops.Observed
