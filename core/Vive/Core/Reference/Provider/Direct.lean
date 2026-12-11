-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Frames

/-! Loan declarations admitted at a direct provider call. -/
namespace Vive.Core.Reference.Provider

open FrameOccupancy.Composition (carries)

def loan (s : Slot) := s.ty.isByteView || (s.ty matches .ref _ | .slice _)

/-- A direct ABI can keep its loans but cannot manufacture a new loan.
    This reader also rules out locals in a native declaration. -/
def direct (d : Proc) := d.locals.isEmpty && d.args.all fun s =>
  (!loan s || (s.origins.isNone && s.live && d.liveOnExit true s && d.liveOnExit false s)) &&
    !(s.exactRoot?.bind fun n => (Check.slotIndex d n).toOption).any (carries d s)

end Vive.Core.Reference.Provider
