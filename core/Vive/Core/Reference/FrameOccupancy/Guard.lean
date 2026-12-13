-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Facts

namespace Vive.Core.Reference.Ownership
open FrameOccupancy.Composition

/-- Inline dimensions contain only their elements. Keep the traversal
    budget for nominal product and variant definitions. -/
def arrayItem : Ty → Ty
  | .array _ t => arrayItem t
  | t => t

def nonOwning (rs : List Record) : Nat → Layout → Bool
  | _, .word | _, .octet | _, .fp _ | _, .reference _ | _, .span | _, .bytes | _, .text | _, .slice _ => true
  | fuel+1, .product ts => ts.all fun t => nonOwning rs fuel (layout rs (arrayItem t))
  | fuel+1, .choice tags => tags.all fun ts => nonOwning rs fuel (.product ts)
  | _, _ => false

/-- An absent or non-owning value may be overwritten or omitted at return. -/
def disposable (rs : List Record) : Fact → Bool
  | .vacant | .bytes => true
  | .possible k | .data k | .input _ k | .loan _ k => nonOwning rs (2*rs.length+1) k
  | _ => false

/-- Side conditions on pure writes and transfers. The remaining operators
    must establish custody in their own primitive proofs. -/
def safeOp (rs : List Record) (row : Facts) : Op → Bool
  | .alloc d _ | .fromWords d _ | .init d _ | .sinit d _ | .clear d
  | .borrow d .. | .borrowCell d .. | .openWindow ⟨d,_,_,_,_⟩
  | .scalar d _ | .load d .. | .byteLoad d .. | .lookup d _ | .octetLoad d .. | .octetFind d ..
  | .set d _ | .countZeros _ d _ | .bin _ d .. | .select _ d .. | .len d _ | .capacity d _
  | .scap d _ | .slen d _ | .sfind d .. | .smask d .. | .equalViews d .. | .lendOctets d _ =>
      disposable rs row[d]!
  | .protocol (.recvWord _ d) | .bank (.restore d _) => disposable rs row[d]!
  | .divmod q r .. => disposable rs row[q]! && disposable rs row[r]!
  | .move src dst | .take src dst | .stake src _ dst =>
      src != dst && disposable rs row[dst]!
  | .endLoans ids => ids.all (fun i => disposable rs row[i]!)
  | .releaseEmpty i => (row[i]! matches .data (.indexed _) | .data (.buffer _))
  | .sput i _ j | .put i j | .exchangeField i _ _ j => i != j
  | .pack dst fields | .inject dst _ fields => decide fields.Nodup && disposable rs row[dst]!
  | .unpack src fields | .caseOf src _ fields _ =>
      decide (src :: fields).Nodup && fields.all (fun i => disposable rs row[i]!)
  | .call _ _ ids _ => ids.all (· < row.size)
  | _ => true

def safeAt (rs : List Record) (_d : Proc) (row : Facts) : Instr → Bool
  | .step op .. => safeOp rs row op
  | _ => true

end Vive.Core.Reference.Ownership
