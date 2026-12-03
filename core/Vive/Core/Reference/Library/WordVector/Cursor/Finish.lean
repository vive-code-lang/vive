-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive
import Vive.Core.Reference.Library.Body

/-! After a removal, the finish worker transfers each unread word
    into the kept prefix. Adjacent live regions close directly. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Cursor

namespace Finish
open Machine
variable {v : Buffer}
private def code : List Instr :=
  [.step (.compactClose 1 0) 4 1,.step (.compactNext 0 2) 2 3,
   .step (.compactKeep 0 2) 1 2,.step (.compactClose 1 0) 4 3,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 1
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 1

def args (v : Buffer) (h xs) := #[some (live v h xs),none]
def output (v : Buffer) := #[none,some v.owner]
private def slots (v : Buffer) (h xs) := #[some (live v h xs),none,none]
private def final (v : Buffer) := #[none,some v.owner,none]

private theorem advance (c : Certificate q) :
    run p policy q m (fuel+2) 1 (slots v h (x::xs)) = run p policy q m fuel 1 (slots (v.push x) h xs) := by
  let held := #[some (live v (h+1) xs),none,word x]
  have next : runOp policy (slots v h (x::xs)) m (.compactNext 0 2) = .ok ⟨true,held,m⟩ := take rfl
  have save : runOp policy held m (.compactKeep 0 2) = .ok ⟨true,slots (v.push x) h xs,m⟩ := keep rfl rfl
  exact (step (c.site 1) next).trans (step (c.site 2) save)

private theorem loop (c : Certificate q) (v : Buffer) (xs : List UInt64) :
    Returns p policy (2*xs.length+3) ⟨q,1,slots v h xs⟩ m true (output (v.extend xs)) m := by
  induction xs generalizing v with
  | nil =>
    let initial := slots v h []
    have done : runOp policy initial m (.compactNext 0 2) = .ok ⟨false,initial,m⟩ := end_ rfl
    have close : runOp policy initial m (.compactClose 1 0) = .ok ⟨true,final v,m⟩ := settle rfl
    rw [Buffer.extend_nil]
    exact ⟨final v,(step (c.site 1) done).trans ((step (c.site 3) close).trans (ret (c.site 4))),rfl⟩
  | cons x xs ih =>
    have rest := ih (v.push x)
    rw [Buffer.extend_push] at rest
    exact rest.before (advance c)

theorem Certificate.finish (c : Certificate q) (v : Buffer) (h : Nat) (xs : List UInt64) :
    Returns p policy (2*xs.length+4) (frame q (args v h xs)) m true (output (v.extend xs)) m := by
  rw [frame,entry_vacant_locals c.vacant]
  let s := slots v h xs
  have src : liveAt s 0 = .ok (live v h xs) := rfl
  by_cases adjacent : h = 0 ∨ xs = []
  · let dst := final (v.extend xs)
    have ok : runOp policy s m (.compactClose 1 0) = .ok ⟨true,dst,m⟩ := by rw [close src,if_pos adjacent]; rfl
    exact ⟨dst,(step (c.site 0) ok).trans (ret (c.site 4)),rfl⟩
  · have no : runOp policy s m (.compactClose 1 0) = .ok ⟨false,s,m⟩ := by rw [close src,if_neg adjacent]
    exact (loop (p := p) (policy := policy) (m := m) (h := h) c v xs).before (step (c.site 0) no)
end Finish

end Cursor

end Vive.Core.Reference.Library.WordVector
