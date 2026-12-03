-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Agreement.Opening

/-! # Closing a sender after a refused send

    With I/O disabled the sender can see a closed peer or an
    I/O failure. If its failure continuation immediately closes
    the sender, that operation overwrites either local status. -/
namespace Vive.Core.Reference.Interleaving.Agreement

namespace Closure
open Waiting.Network (bodies)

def closeTx : Instr → Bool
  | .step (.protocol (.channel (.close .tx))) .. => true
  | _ => false

def closeRx : Instr → Bool
  | .step (.protocol (.channel (.close .rx))) .. => true
  | _ => false

def sender (q : CheckedProc) (pc : Nat) :=
  match q.code[pc]? with
  | some (.step (.protocol (.sendWord _ _)) _ n) => q.code[n]?.any closeTx
  | _ => false

def receiver (q : CheckedProc) (pc : Nat) := q.code[pc]?.any closeRx

def pending (p : Checked) (f : CheckedProc → Nat → Bool) : Waiting.Network.Cursor → Bool
  | .run name pc .. => (bodies p name).all (f · pc)
  | _ => false

def exchange (p : Checked) (l r : Waiting.Network.Cursor) := pending p sender l && pending p receiver r

def closing (p : Checked) : Waiting.Network.Cursor → Bool
  | .join _ _ _ _ l r => exchange p l r || exchange p r l
  | _ => false

def resolves (p : Checked) (s : Waiting.Network.State) := compatible p s || closing p s.1

end Closure

end Vive.Core.Reference.Interleaving.Agreement
