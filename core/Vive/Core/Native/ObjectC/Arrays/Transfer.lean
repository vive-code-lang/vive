-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Slice
import Vive.Core.Native.ObjectC.Arrays.Octets
import Vive.Core.Native.ObjectC.Arrays.Incoming
import Vive.Core.Native.ObjectC.Arrays.IncomingWindow
import Vive.Core.Native.ObjectC.Arrays.Exchange

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed Segment)
open Locals (Bound Frozen)
open C.Objects.Arrays (Elements)
open C.Objects.Machine (Loan)
variable {p : Loan} {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {cells next : Subarray Value} {e : Elements}
open Locals (free)

theorem transfer (st : Match ctx base m s c) (pins_ : Frozen passed need ctx c outer pins) (rule : Rule reg ctx op y n b)
    (access : Locals.readable ctx need (Locals.operand op))
    (a : free pins (Machine.writesSlot op)) (other : free pins (second op))
    (ran : runOp policy s m op = .ok out) (safe : b.unchecked → out.ok) : Follows passed need ctx base m c outer pins op b out y n := by
  cases rule with
  | whole shape dst count size => exact whole st pins_ access shape a dst count size ran
  | incomingWindow _ src kind width dst first len => exact incomingWindow st pins_ src kind width a dst first len ran
  | incomingItem _ src kind width dst idx edge =>
    exact incomingItem st pins_ src kind width a dst idx ran (edge.imp_right fun missed => safe (by rw [missed]; rfl))
  | window shape dst first len => exact opening st pins_ access shape a dst first len ran
  | item shape dst idx => exact selecting st pins_ access shape a dst idx ran
  | octets shape _ dst idx => exact octets st pins_ access shape a dst idx ran
  | exchange shape count direct val idx => exact exchanged st pins_ shape count direct val idx a other ran

end Vive.Core.Native.ObjectC.Arrays
