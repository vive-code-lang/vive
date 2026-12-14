-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VectorSplice.Model
import Vive.Core.Reference.Library.VectorInto.Endpoints
import Vive.Core.Reference.Library.Call

namespace Vive.Core.Reference.Library.VectorSplice.Observe
open Machine
open VectorInto (Query)

def code (worker : String) : Query → List Instr
  | .length =>
    [.step (.borrow 2 0 ⟨true,[0]⟩) 1 1,.step (.call worker [] [2,1] []) 3 3,
     .ret true,.step (.endLoans [2]) 2 2]
  | .pop _ =>
    [.step (.unpack 0 [2,3,4,5]) 1 1,.step (.call worker [] [2,1] []) 2 4,
     .step (.pack 0 [2,3,4,5]) 3 3,.ret true,.step (.pack 0 [2,3,4,5]) 5 5,.ret false]

structure Certificate (k : Query) (p : Checked) (q : CheckedProc) where
  drain : Worker p (fun child => PLift (k.Certificate child))
  body : Body q (code drain.name k) (if k == .length then 1 else 4)

def certify? [DecidableEq Instr] (k : Query) (p : Checked) (q : CheckedProc) :
    Option (Certificate k p q) := do
  let drain ← Worker.find? p q 1 (fun child => body? child k.code 1)
  let body ← body? q (code drain.name k) (if k == .length then 1 else 4)
  return ⟨drain,body.down⟩

private def open_ (cap : Nat) (w : Window) (item : Option Value) : Slots :=
  #[none,item,some (VectorDrain.drain cap w.removed),Collection.Dense.owned w.other,word w.cut,word w.install]

private def closed (cap : Nat) (w : Window) (item : Option Value) : Slots :=
  #[some (w.wrap cap),item,none,none,none,none]

private theorem restore (h : Certificate (.pop back) p q) (w : Window) (item : Option Value) :
    Returns p policy 2 ⟨q,if item.isSome then 2 else 4,open_ cap w item⟩
      m item.isSome (pair cap w item) m := by
  have put : runOp policy (open_ cap w item) m (.pack 0 [2,3,4,5]) =
      .ok ⟨true,closed cap w item,m⟩ := rfl
  cases item
  · exact ⟨_,(step (h.body.site 4) put).trans (ret (h.body.site 5)),rfl⟩
  · exact ⟨_,(step (h.body.site 2) put).trans (ret (h.body.site 3)),rfl⟩

theorem Certificate.executes (h : Certificate k p q) (r : Request) : (observe k r).runs p q 8 := by
  let w := r.value
  let request : VectorInto.Request := ⟨r.cap,w.removed,r.mem,r.policy⟩
  have worker := h.drain.cert.down.executes (p:=p) request
  cases k with
  | length =>
    let v := some (Value.reference (w.wrap r.cap))
    let loan := some (Value.reference (VectorDrain.drain r.cap w.removed))
    let n := word w.removed.pending.size.toUInt64
    let a := #[v,none,none]
    let b := #[v,none,loan]
    let c := #[v,n,loan]
    let t := #[v,n,none]
    have lend : runOp r.policy a r.mem (.borrow 2 0 ⟨true,[0]⟩) = .ok ⟨true,b,r.mem⟩ := rfl
    have drop_ : runOp r.policy c r.mem (.endLoans [2]) = .ok ⟨true,t,r.mem⟩ := rfl
    have count : Returns p r.policy 2 ⟨q,3,c⟩ r.mem true #[v,n] r.mem :=
      ⟨t,(step (h.body.site 3) drop_).trans (ret (h.body.site 2)),rfl⟩
    have read := h.drain.call (s:=b) (h.body.site 1) rfl worker (by exact Nat.le_refl 2) rfl count
    dsimp only [Adapter.Call.runs,observe]
    rw [frame,entry_vacant_locals h.body.vacant]
    exact read.before (step (h.body.site 0) lend)
  | pop back =>
    let a := closed r.cap w none
    let b := open_ r.cap w none
    let outcome := VectorInto.visit back w.removed
    let after := {w with removed:=outcome.1}
    have take : runOp r.policy a r.mem (.unpack 0 [2,3,4,5]) = .ok ⟨true,b,r.mem⟩ := rfl
    have keep := restore (cap:=r.cap) (policy:=r.policy) (m:=r.mem) h after outcome.2
    have read := h.drain.call (s:=b) (h.body.site 1) rfl worker (by exact Nat.le_refl 2) rfl keep
    dsimp only [Adapter.Call.runs,observe]
    rw [frame,entry_vacant_locals h.body.vacant]
    exact read.before (step (h.body.site 0) take)

def read? [DecidableEq Instr] (k : Query) (p : Checked) (q : CheckedProc) :
    Option (Adapter.Implementation (observe k) p q) := do
  let proof ← certify? k p q
  return ⟨⟨8,0⟩,fun r => by simpa [Adapter.Cost.bound] using proof.executes r⟩

end Vive.Core.Reference.Library.VectorSplice.Observe
