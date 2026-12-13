-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Model

/-! The slice borrows exactly the unread interval of the cursor. The
projected cursor reference ends before the slice reaches the caller. -/
namespace Vive.Core.Reference.Library.VectorInto
open Machine

def viewCode : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.object (.reborrow 1 2)) 3 3,
   .ret true,.step (.endLoans [2]) 2 2]

abbrev View (q : CheckedProc) := Body q viewCode 1

theorem View.executes (h : View q) (r : Request) : (slice r).runs p q 4 := by
  let b := some (Value.reference (iterator r.cap r.value))
  let v := some (Value.reference (.compact r.cap r.value))
  let data := some (Value.slice r.value.unread.toArray 0 r.value.unread.length)
  let s := #[b,none,none]
  let t := #[b,none,v]
  let a := #[b,data,v]
  let out := #[b,data,none]
  have borrow : runOp r.policy s r.mem (.borrow 2 0 ⟨true,[0]⟩) = .ok ⟨true,t,r.mem⟩ := rfl
  have view : runOp r.policy t r.mem (.object (.reborrow 1 2)) = .ok ⟨true,a,r.mem⟩ := by
    have n : r.value.pending.size = r.value.unread.length := by simp
    simp only [a,data,←n]; rfl
  have end_ : runOp r.policy a r.mem (.endLoans [2]) = .ok ⟨true,out,r.mem⟩ := rfl
  dsimp only [slice,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  refine ⟨out,?_,rfl⟩
  exact (step (h.site 0) borrow).trans ((step (h.site 1) view).trans
    ((step (h.site 3) end_).trans (ret (h.site 2))))

def view? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation slice p q) := do
  let cert ← body? q viewCode 1
  return ⟨⟨4,0⟩,View.executes cert.down⟩

end Vive.Core.Reference.Library.VectorInto
