-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Forward
import Vive.Core.Reference.Library.VectorDrain.Model
import Vive.Core.Reference.Library.VectorInto.View

/-! Both observations borrow a nested reference. Temporary loans end
before returning the count or the borrowed contiguous view. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open VectorInto (Request Sized iterator)

def lenCode : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.borrow 3 2 ⟨true,[0]⟩) 2 2,
   .step (.len 1 3) 3 3,.jump 5,.ret true,.step (.endLoans [2,3]) 6 6,.jump 4]

abbrev Measures (q : CheckedProc) := Body q lenCode 2

theorem Measures.executes (h : Measures q) (r : Request) : (length r).runs p q 7 := by
  let a := borrowed r
  let b := some (Value.reference (iterator r.cap r.value))
  let c := some (Value.reference (.compact r.cap r.value))
  let n := word r.value.pending.size.toUInt64
  let s := #[a,none,none,none]
  let t := #[a,none,b,none]
  let v := #[a,none,b,c]
  let w := #[a,n,b,c]
  let z := #[a,n,none,none]
  have first : runOp r.policy s r.mem (.borrow 2 0 ⟨true,[0]⟩) = .ok ⟨true,t,r.mem⟩ := rfl
  have second : runOp r.policy t r.mem (.borrow 3 2 ⟨true,[0]⟩) = .ok ⟨true,v,r.mem⟩ := rfl
  have count : runOp r.policy v r.mem (.len 1 3) = .ok ⟨true,w,r.mem⟩ := rfl
  have end_ : runOp r.policy w r.mem (.endLoans [2,3]) = .ok ⟨true,z,r.mem⟩ := rfl
  dsimp only [length,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.vacant]
  refine ⟨z,?_,rfl⟩
  exact (step (h.site 0) first).trans ((step (h.site 1) second).trans ((step (h.site 2) count).trans
    ((jump (h.site 3)).trans ((step (h.site 5) end_).trans ((jump (h.site 6)).trans (ret (h.site 4)))))))

def measure? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation length p q) := do
  let h ← body? q lenCode 2
  return ⟨⟨7,0⟩,Measures.executes h.down⟩

def viewCode (name : String) : List Instr :=
  [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.call name [] [2,1] []) 4 6,
   .ret true,.ret false,.step (.endLoans [2]) 5 5,.jump 2,.step (.endLoans [2]) 7 7,.jump 3]

structure View (p : Checked) (q : CheckedProc) where
  inner : Worker p (fun u => PLift (VectorInto.View u))
  body : Body q (viewCode inner.name) 1

def View.read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (View p q) := do
  let inner ← Worker.find? p q 1 (fun q => body? q VectorInto.viewCode 2)
  let body ← body? q (viewCode inner.name) 1
  return ⟨inner,body.down⟩

theorem View.executes (h : View p q) (x : Sized) : (slice x).runs p q 11 := by
  let r := x.val
  let a := borrowed r
  let b := some (Value.reference (iterator r.cap r.value))
  let data := some (Value.slice r.value.unread.toArray 0 r.value.unread.length)
  let s := #[a,none,none]
  let t := #[a,none,b]
  let v := #[a,data,b]
  let z := #[a,data,none]
  have first : runOp r.policy s r.mem (.borrow 2 0 ⟨true,[0]⟩) = .ok ⟨true,t,r.mem⟩ := rfl
  have end_ : runOp r.policy v r.mem (.endLoans [2]) = .ok ⟨true,z,r.mem⟩ := rfl
  have tail : Returns p r.policy 3 ⟨q,4,v⟩ r.mem true #[a,data] r.mem :=
    ⟨z,(step (h.body.site 4) end_).trans ((jump (h.body.site 5)).trans (ret (h.body.site 2))),rfl⟩
  have read : Returns p r.policy 6 (frame h.inner.proc #[b,none]) r.mem true #[b,data] r.mem :=
    VectorInto.View.executes h.inner.cert.down x
  have call : Returns p r.policy 10 ⟨q,1,t⟩ r.mem true #[a,data] r.mem :=
    forward (yes := 4) (no := 6) h.inner (h.body.site 1) read tail
  dsimp only [slice,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.body.vacant]
  exact call.before (step (h.body.site 0) first)

def view? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation slice p q) := do
  let h ← View.read? p q
  return ⟨⟨11,0⟩,h.executes⟩

end Vive.Core.Reference.Library.VectorDrain
