-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorDrain.Forward
import Vive.Core.Reference.Library.VectorDrain.Model
import Vive.Core.Reference.Library.VectorInto.Endpoints

/-! A forwarded call to the inner iterator updates both of the public
drain slots. The outer record is restored on both branches. -/
namespace Vive.Core.Reference.Library.VectorDrain
open Machine
open VectorInto (Cursor Request visit iterator)

def popCode (name : String) : List Instr :=
  [.step (.unpack 0 [2]) 1 1,.step (.call name [] [2,1] []) 2 4,
   .step (.pack 0 [2]) 3 3,.ret true,.step (.pack 0 [2]) 5 5,.ret false]

structure Takes (back : Bool) (p : Checked) (q : CheckedProc) where
  next : Worker p (fun u => PLift ((VectorInto.Query.pop back).Certificate u))
  body : Body q (popCode next.name) 1

def Takes.read? [DecidableEq Instr] (back : Bool) (p : Checked) (q : CheckedProc) : Option (Takes back p q) := do
  let next ← Worker.find? p q 1 (fun u => body? u (VectorInto.Query.pop back).code 1)
  let body ← body? q (popCode next.name) 1
  return ⟨next,body.down⟩

def exposed (cap : Nat) (c : Cursor) (item : Option Value) : Slots := #[none,item,some (iterator cap c)]
def covered (cap : Nat) (c : Cursor) (item : Option Value) : Slots := #[some (drain cap c),item,none]

private theorem pack : runOp policy (exposed cap c item) m (.pack 0 [2]) = .ok ⟨true,covered cap c item,m⟩ := rfl

private theorem finishPop (h : Takes back p q) (cap : Nat) (c : Cursor) (item : Option Value) (yes : Bool) :
    Returns p policy 2 ⟨q,if yes then 2 else 4,exposed cap c item⟩ m yes (pair cap c item) m := by
  refine ⟨covered cap c item,?_,rfl⟩
  cases yes
  · exact (step (h.body.site 4) pack).trans (ret (h.body.site 5))
  · exact (step (h.body.site 2) pack).trans (ret (h.body.site 3))

theorem Takes.executes (h : Takes back p q) (r : Request) : (pop back r).runs p q 8 := by
  let v := visit back r.value
  let s := covered r.cap r.value none
  let t := exposed r.cap r.value none
  have open_ : runOp r.policy s r.mem (.unpack 0 [2]) = .ok ⟨true,t,r.mem⟩ := rfl
  have callee : Returns p r.policy 4 (frame h.next.proc (VectorInto.pair r.cap r.value none))
      r.mem v.2.isSome (VectorInto.pair r.cap v.1 v.2) r.mem :=
    VectorInto.Query.Certificate.executes h.next.cert.down r
  have call : Returns p r.policy 7 ⟨q,1,t⟩ r.mem v.2.isSome (pair r.cap v.1 v.2) r.mem :=
    forward (yes := 2) (no := 4) h.next (h.body.site 1) callee (finishPop h r.cap v.1 v.2 v.2.isSome)
  dsimp only [pop,Adapter.Call.runs]
  rw [frame,entry_vacant_locals h.body.vacant]
  exact call.before (step (h.body.site 0) open_)

def pop? [DecidableEq Instr] (back : Bool) (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (pop back) p q) := do
  let reader ← Takes.read? back p q
  return ⟨⟨8,0⟩,reader.executes⟩

end Vive.Core.Reference.Library.VectorDrain
