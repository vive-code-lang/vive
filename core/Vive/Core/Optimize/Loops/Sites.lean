-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Loops

/-- Candidate sites in reachable cyclic control flow, in original PC order.
    Each PC occurs once even when it belongs to several nested loops. -/
def Info.cyclicPCs (info : Info p) : Array Nat := Id.run do
  if info.regions.isEmpty && info.irreducible.isEmpty then return #[]
  let mut cyclic := Array.replicate p.code.size false
  for region in info.regions do
    if region.parent.isNone then
      for pc in region.members do cyclic := cyclic.set! pc true
  for component in info.irreducible do
    for pc in component do cyclic := cyclic.set! pc true
  let mut pcs := #[]
  for h : pc in [:cyclic.size] do
    if cyclic[pc] then pcs := pcs.push pc
  return pcs

end Vive.Core.Loops
