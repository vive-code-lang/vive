-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive
import Vive.Core.Reference.Library.Body

/-! A reserved receiver has room for the entire unread suffix. The
    move loop appends that suffix in order and closes the donor cursor. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Cursor

namespace Move
open Machine
private def code : List Instr :=
  [.step (.compactNext 0 3) 1 2,.step (.put 1 3) 0 1,.step (.compactClose 2 0) 3 2,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 1
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 1
def args (src dst : Buffer) (h xs) := #[some (live src h xs),some dst.owner,none]
def output (src dst : Buffer) := #[none,some dst.owner,some src.owner]
private def slots (src dst : Buffer) (h xs) := #[some (live src h xs),some dst.owner,none,none]
private def final (src dst : Buffer) := #[none,some dst.owner,some src.owner,none]
variable {src dst : Buffer} {xs : List UInt64}

private theorem advance (c : Certificate q) (spare : dst.len < dst.cap) :
    run p policy q m (fuel+2) 0 (slots src dst h (x::xs)) = run p policy q m fuel 0 (slots src (dst.push x) (h+1) xs) := by
  let s := slots src dst h (x::xs)
  let held := #[some (live src (h+1) xs),some dst.owner,none,word x]
  have next : runOp policy s m (.compactNext 0 3) = .ok ⟨true,held,m⟩ := take rfl
  have put : runOp policy held m (.put 1 3) = .ok ⟨true,slots src (dst.push x) (h+1) xs,m⟩ := Buffer.put (.inl rfl) rfl spare
  exact (step (c.site 0) next).trans (step (c.site 1) put)

private theorem loop (c : Certificate q) (spare : dst.len+xs.length ≤ dst.cap) :
    Returns p policy (2*xs.length+3) ⟨q,0,slots src dst h xs⟩ m true (output src (dst.extend xs)) m := by
  induction xs generalizing h dst with
  | nil =>
    let s := slots src dst h []
    have done : runOp policy s m (.compactNext 0 3) = .ok ⟨false,s,m⟩ := end_ rfl
    have close : runOp policy s m (.compactClose 2 0) = .ok ⟨true,final src dst,m⟩ := settle rfl
    rw [Buffer.extend_nil]
    exact ⟨final src dst,(step (c.site 0) done).trans ((step (c.site 2) close).trans (ret (c.site 3))),rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at spare
    have rest := ih (h := h+1) (dst := dst.push x) (by simp; omega)
    rw [Buffer.extend_push] at rest
    exact rest.before (advance c (by omega))

theorem Certificate.move (c : Certificate q) (spare : dst.len+xs.length ≤ dst.cap) :
    Returns p policy (2*xs.length+3) (frame q (args src dst h xs)) m true (output src (dst.extend xs)) m := by
  rw [frame,entry_vacant_locals c.vacant]
  exact loop c spare
end Move

end Cursor

end Vive.Core.Reference.Library.WordVector
