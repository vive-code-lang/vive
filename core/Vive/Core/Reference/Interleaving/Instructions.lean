-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ValueInputs.Cleanup
import Vive.Core.WrittenSlots

/-! Instruction bounds and the slot effects used by the scheduler. -/
namespace Vive.Core.Reference.Interleaving

/-- These four instruction families dispatch outside the value machine. -/
def Hosted.special (x : Instr) := x matches .step .joinStart .. | .step .choice .. | .step (.protocol _) .. | .step (.bank _) ..

namespace Schedule

def bounds (size : Nat) : Instr → Bool
  | .jump to => to < size
  | .step _ yes no => yes < size && no < size
  | _ => true

/-- Typed views, byte and word spans are caller-owned descriptors. Transactions can
    write their backing storage, but do not replace the descriptors. -/
abbrev incoming (slot : Slot) := slot.live && (slot.ty.isMemoryView || slot.ty.isTypedView)

def descriptor (q : CheckedProc) (i : Nat) := q.decl.args[i]?.any incoming

def preserves.additional (i : Nat) : Op → Bool
  | .host h => h.destination != some i
  | .boolEq .. => true
  | .openSlice d .. | .releaseEmpty d | .sinit d .. => d != i
  | .cellNew d s | .cellTake d s | .exchangeField d _ _ s
  | .compactClose d s | .compactNext d s | .compactNextBack d s | .compactKeep d s => d != i && s != i
  | _ => false

def preserves (p : Checked) (d : Proc) (i : Nat) : Instr → Bool
  | .step (.bank .cleanup) .. => !(ValueInputs.cleanup d).contains i
  | .step (.bank (.save ..)) .. => true
  | .step (.bank (.restore j ..)) .. | .step (.bank (.views j ..)) .. |
    .step (.bank (.copy j ..)) .. | .step (.protocol (.recvWord _ j)) .. => j != i
  | .step (.protocol _) .. | .step .choice .. | .step .joinStart .. => true
  | .step (.call name _ xs _) .. =>
    xs.zipIdx.all fun (j,k) => j != i || (p.findProc? name).any fun child => descriptor child k
  | .step (.borrowCell dst ..) .. | .step (.borrow dst ..) .. | .step (.init dst _) .. => dst != i
  | .step op .. => Range.preservesSlot i op || preserves.additional i op
  | _ => true

def stable (p : Checked) (q : CheckedProc) (ins : Instr) :=
  (List.range q.decl.args.length).all fun i => !descriptor q i || preserves p q.decl i ins

end Schedule
end Vive.Core.Reference.Interleaving
