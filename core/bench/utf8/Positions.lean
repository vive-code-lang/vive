-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.Reference.Preparation

namespace Vive.Core.BytePositions

/-- Preparing an admitted call supplies the exact original descriptor to a
    position's root. No later restoration substitutes a different parent for it. -/
theorem exact_call_view {d : Proc} {windows : List CallWindow} {root : Slot} {j : Nat}
    (checked : checkPositionWindows d windows = .ok ()) (atRoot : d.args[j]? = some root)
    (held : d.positionUses root.name = true)
    (prepared : Reference.prepareCall slots args windows = .ok (some (actual, kept))) :
    actual[j]? = (args.map (fun i => slots[i]!)).toArray[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j :=
  Reference.prepare_plain prepared (checked_position_unprojected checked atRoot held)

end Vive.Core.BytePositions

#print axioms Vive.Core.BytePositions.exact_call_view
