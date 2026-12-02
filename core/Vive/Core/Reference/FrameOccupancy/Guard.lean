-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Inventory

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

/-- Transfers whose overwritten positions have no owning occurrences. -/
def safeOp (rs : List Record) (row : Facts) : Op → Bool
  | .alloc d _ | .fromWords d _ | .init d _ | .sinit d _ | .clear d
  | .borrow d .. | .borrowCell d .. | .openWindow ⟨d,_,_,_,_⟩
  | .scalar d _ | .load d .. | .byteLoad d .. | .lookup d _ | .octetLoad d .. | .octetFind d ..
  | .set d _ | .countZeros _ d _ | .bin _ d .. | .select _ d .. | .len d _ | .capacity d _
  | .scap d _ | .slen d _ | .sfind d .. | .smask d .. | .equalViews d .. | .lendOctets d _ =>
      disposable rs row[d]!
  | .divmod q r .. => disposable rs row[q]! && disposable rs row[r]!
  | .move src dst | .take src dst | .stake src _ dst =>
      src != dst && disposable rs row[dst]!
  | .endLoans ids => ids.all (fun i => disposable rs row[i]!)
  | .drop _ | .store .. | .reserve .. | .returnOctets .. | .cmp .. | .boolEq .. | .shas .. | .joinStart
  | .byteStore .. | .smove .. | .smoveWithin .. | .srotate .. => true
  | .releaseEmpty i => (row[i]! matches .data (.indexed _) | .data (.buffer _))
  | .sput i _ j | .put i j | .exchangeField i _ _ j => i != j
  | .pack dst fields | .inject dst _ fields => decide fields.Nodup && disposable rs row[dst]!
  | .unpack src fields | .caseOf src _ fields _ =>
      decide (src :: fields).Nodup && fields.all (fun i => disposable rs row[i]!)
  | .call _ _ ids _ => ids.all (· < row.size)
  | _ => false

def safeAt (rs : List Record) (_d : Proc) (row : Facts) : Instr → Bool
  | .step op .. => safeOp rs row op
  | _ => true

end Vive.Core.Reference.Ownership
