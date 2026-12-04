-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorInto.Model

/-! The slice borrows exactly the unread interval of the cursor. The
projected cursor reference ends before the slice reaches the caller. -/
namespace Vive.Core.Reference.Library.VectorInto
open Machine

def viewCode : List Instr :=
  [.step (.borrow 3 0 ⟨true,[0]⟩) 1 1,.step (.len 2 3) 2 2,
   .step (.openSlice 1 3 (.lit 0) (.reg 2)) 5 7,.ret true,.ret false,
   .step (.endLoans [3]) 6 6,.jump 3,.step (.endLoans [3]) 8 8,.jump 4]

abbrev View (q : CheckedProc) := Body q viewCode 2

private theorem project (c : Cursor) (bound : c.pending.size < 2^64)
    (got : liveAt s src = .ok (.reference (.compact cap c)))
    (len : readArg s n = .ok c.pending.size.toUInt64) :
    runOp policy s m (.openSlice dst src (.lit 0) n) =
      .ok ⟨true,s.set! dst (some (.slice c.unread.toArray 0 c.unread.length)),m⟩ := by
  have z : readArg s (.lit 0) = .ok 0 := rfl
  have fit : c.unread.length < 2^64 := by simpa using bound
  simp [runOp,got,len,z,Span.project,UInt64.toNat_ofNat_of_lt' fit,Array.toSubarray,Subarray.size,
    bind,Except.bind,pure,Except.pure]

theorem View.executes (h : View q) (x : Sized) : (slice x).runs p q 6 := by
  let r := x.val
  let b := some (Value.reference (iterator r.cap r.value))
  let v := some (Value.reference (.compact r.cap r.value))
  let n := word r.value.pending.size.toUInt64
  let data := some (Value.slice r.value.unread.toArray 0 r.value.unread.length)
  let s := #[b,none,none,none]
  let t := #[b,none,none,v]
  let u := #[b,none,n,v]
  let a := #[b,data,n,v]
  let out := #[b,data,n,none]
  have borrow : runOp r.policy s r.mem (.borrow 3 0 ⟨true,[0]⟩) = .ok ⟨true,t,r.mem⟩ := rfl
  have count : runOp r.policy t r.mem (.len 2 3) = .ok ⟨true,u,r.mem⟩ := rfl
  have view : runOp r.policy u r.mem (.openSlice 1 3 (.lit 0) (.reg 2)) = .ok ⟨true,a,r.mem⟩ :=
    project r.value x.property (cap := r.cap) rfl rfl
  have end_ : runOp r.policy a r.mem (.endLoans [3]) = .ok ⟨true,out,r.mem⟩ := rfl
  dsimp only [slice,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  refine ⟨out,?_,rfl⟩
  exact (step (h.site 0) borrow).trans ((step (h.site 1) count).trans ((step (h.site 2) view).trans
    ((step (h.site 5) end_).trans ((jump (h.site 6)).trans (ret (h.site 3))))))

def view? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation slice p q) := do
  let cert ← body? q viewCode 2
  return ⟨⟨6,0⟩,View.executes cert.down⟩

end Vive.Core.Reference.Library.VectorInto
