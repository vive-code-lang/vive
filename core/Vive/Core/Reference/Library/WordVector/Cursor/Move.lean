-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive
import Vive.Core.Reference.Library.Collection.Dense.Move

/-! A reserved receiver has room for the entire unread suffix. The
    move loop appends that suffix in order and closes the donor cursor. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Cursor

namespace Move
open Machine
private abbrev code := Collection.Dense.Move.code
abbrev Certificate (q : CheckedProc) := Body q code 1
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 1
def args (src dst : Buffer) (h xs) := #[some (live src h xs),some dst.owner,none]
def output (src dst : Buffer) := #[none,some dst.owner,some src.owner]
private def buffer (b : Buffer) : Collection.Dense.Buffer := ⟨b.cap,b.data⟩
private theorem extended (v : Buffer) (xs : List UInt64) :
    Collection.Dense.extend (buffer v) (xs.map Value.word)=buffer (v.extend xs) := by
  simp [Collection.Dense.extend,buffer,Buffer.data,Buffer.extend]
variable {src dst : Buffer} {xs : List UInt64}
theorem Certificate.move (c : Certificate q) (spare : dst.len+xs.length ≤ dst.cap) :
    Returns p policy (2*xs.length+3) (frame q (args src dst h xs)) m true (output src (dst.extend xs)) m := by
  have room : (buffer dst).len + (xs.map Value.word).length ≤ (buffer dst).cap := by
    simpa [buffer,Collection.Capacity.State.len,Buffer.len] using spare
  have run_ := Collection.Dense.Move.moved (p:=p) (pol:=policy) (h:=h) (m:=m) (src:=buffer src) c room
  rw [extended,List.length_map] at run_
  exact run_
end Move

end Cursor

end Vive.Core.Reference.Library.WordVector
