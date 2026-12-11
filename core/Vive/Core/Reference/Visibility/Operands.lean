-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Arg
import Vive.Core.IR.Operands

namespace Vive.Core.Reference.Visibility

abbrev Mask := Nat → Bool

def argument (m : Mask) (a : Arg) := a.onRegister m

/-- Variable-length operands use membership over the same position lists as
the interpreter. Other operations share the compiler's operand traversal. -/
def exposed (m : Mask) : Op → Bool
  | .endLoans _ => true
  | .host (.table d home rows) => m d && (m home && rows.all m)
  | .fromWords dst xs => m dst && xs.all (argument m)
  | .pack i xs | .unpack i xs | .inject i _ xs | .caseOf i _ xs _ => m i && xs.all m
  | .call _ _ xs ws => xs.all m && ws.all fun w =>
      m xs[w.position]! && argument m w.start && argument m w.count
  | .openWindow ⟨dst,src,start,count,series⟩ => m dst && m src && argument m start && argument m count &&
      series.all fun v => argument m v.pitch && argument m v.rows && argument m v.index
  | op => op.foldOperands true (fun b _ i => b && m i) (fun b a => b && argument m a)

end Vive.Core.Reference.Visibility
