-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Check.Resolve
import Vive.Values.Reference.Operations

namespace Vive.Values.BytePositions

/-- Preparing an admitted call supplies the exact original descriptor to a
    position's root. No later restoration substitutes a different parent for it. -/
theorem exact_call_view {d : Proc} {windows : List CallWindow} {root : Slot} {j : Nat}
    (checked : checkPositionWindows d windows = .ok ()) (atRoot : d.args[j]? = some root)
    (held : d.positionUses root.name = true)
    (prepared : Reference.prepareCall slots args windows = .ok (some (actual, kept))) :
    actual[j]? = (args.map (fun i => slots[i]!)).toArray[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j :=
  Reference.prepare_plain prepared (checked_position_unprojected checked atRoot held)

end Vive.Values.BytePositions

#print axioms Vive.Values.BytePositions.exact_call_view
