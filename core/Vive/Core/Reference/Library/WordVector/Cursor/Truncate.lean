-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Cursor.Primitive
import Vive.Core.Reference.Library.Body

/-! The selected truncate loop consumes and disposes every word in the
    suffix, keeping the capacity and the prefix determined by the index. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Cursor

namespace Truncate
open Machine
variable {v : Buffer}
private def code : List Instr :=
  [.step (.compactOpen 2 0 (.reg 1)) 1 5,.step (.compactNext 2 3) 2 4,
   .step (.drop 3) 3 3,.jump 1,.step (.compactClose 0 2) 5 1,.ret true]
abbrev Certificate (q : CheckedProc) := Body q code 2
def certify? [DecidableEq Instr] (proc : CheckedProc) := body? proc code 2
def args (v : Buffer) (i : UInt64) := #[some v.owner,word i]
private def full (v : Buffer) (i : UInt64) := #[some v.owner,word i,none,none]
private def slots (v : Buffer) (i : UInt64) (h xs) := #[none,word i,some (live v h xs),none]

private theorem advance (c : Certificate q) :
    run p policy q m (fuel+3) 1 (slots v i h (x::xs)) = run p policy q m fuel 1 (slots v i (h+1) xs) := by
  let held := #[none,word i,some (live v (h+1) xs),word x]
  have next : runOp policy (slots v i h (x::xs)) m (.compactNext 2 3) = .ok ⟨true,held,m⟩ := take rfl
  have drop : runOp policy held m (.drop 3) = .ok ⟨true,slots v i (h+1) xs,m⟩ := by
    change Except.ok (Effect.mk true _ (release (.word x) m)) = _
    rw [release]; rfl
  exact (step (c.site 1) next).trans ((step (c.site 2) drop).trans (jump (c.site 3)))

private theorem loop (c : Certificate q) (v : Buffer) (h : Nat) (xs : List UInt64) :
    Returns p policy (3*xs.length+3) ⟨q,1,slots v i h xs⟩ m true (args v i) m := by
  induction xs generalizing h with
  | nil =>
    let s := slots v i h []
    have done : runOp policy s m (.compactNext 2 3) = .ok ⟨false,s,m⟩ := end_ rfl
    have close : runOp policy s m (.compactClose 0 2) = .ok ⟨true,full v i,m⟩ := settle rfl
    exact ⟨full v i,(step (c.site 1) done).trans ((step (c.site 4) close).trans (ret (c.site 5))),rfl⟩
  | cons x xs ih => exact (ih (h+1)).before (advance c)

theorem Certificate.truncate (c : Certificate q) (v : Buffer) (i : UInt64) :
    Returns p policy (3*(v.len-i.toNat)+4) (frame q (args v i)) m true (args (v.front i.toNat) i) m := by
  rw [frame,entry_vacant_locals c.vacant]
  let s := full v i
  have begin_ := Cursor.begin_ (policy := policy) (m := m) (j := 2)
    (show liveAt s 0 = .ok v.owner from rfl) (show readArg s (.reg 1) = .ok i from rfl)
  by_cases valid : i.toNat ≤ v.len
  · rw [if_pos valid] at begin_
    have rest := loop (p := p) (policy := policy) (m := m) (i := i) c (v.front i.toNat) 0 (v.tail i.toNat)
    rw [Buffer.tail_length] at rest
    exact rest.before (step (c.site 0) begin_)
  · rw [if_neg valid] at begin_
    rw [Buffer.front_large (by omega)]
    exact ⟨s,(step (c.site 0) begin_).trans (ret (c.site 5)),rfl⟩
end Truncate

end Cursor

end Vive.Core.Reference.Library.WordVector
