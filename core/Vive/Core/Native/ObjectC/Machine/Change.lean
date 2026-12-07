-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Machine.Scope

namespace Vive.Core.Native.ObjectC.Machine
open C.Objects.Machine (Datum Slots)

/-- The only physical home modified by a primitive in this profile.
    Object stores change the byte table through a descriptor. -/
def writesSlot : Core.Op → Option Nat
  | .set i _ | .move _ i | .countZeros _ i _ | .bin _ i .. | .select _ i .. | .len i _
  | .byteLoad i .. | .octetLoad i .. | .scalar i _ | .pack i _ | .borrow i .. | .borrowCell i ..
  | .openSlice i .. | .exchange i .. | .equalViews i .. => some i
  | .openWindow w => some w.dst
  | .object op => some op.destination
  | _ => none

def introduced (new : Option Nat) (i : Nat) : Datum → Prop
  | .loan _ => new = some i
  | _ => True

inductive Change (old : Slots) : Option Nat → Option Nat → Slots → Prop where
  | same : Change old dst origin old
  | set {v : Datum} {dst : Nat} (src : introduced origin dst v) :
      Change old (some dst) origin (old.set! dst (some v))

theorem assignedObject (item : C.Objects.Assignment Datum) :
    introduced none i (C.Objects.Machine.published vs p item) := by
  cases item <;> try trivial
  simp only [C.Objects.Machine.published,C.Objects.Machine.decode]
  cases C.Objects.Machine.numeric vs p <;> trivial

end Vive.Core.Native.ObjectC.Machine
