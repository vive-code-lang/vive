-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Joined.Phases

/-! Calculate a physical provider effect using the declaration validated by the C parser. Point updates to the two distinct allocations commute, and updates to either cell preserve every other allocation. The query statement identifies both the next table and the recorded reply. -/
namespace Vive.C.Sync.Joined

open Atomic (Heap Request Reply put)
open Scheduled (Step History Note)

def query (h : Heap) (r : Request) := (r.op.expected.eval h r).map fun t => (t.reply,t.heap)

def Sends (h : Heap) (n : Note) (last : Heap) := query h n.call = some (n.reply,last)

theorem received (lib : Atomic.Checked text) (given : Step text h n k) : Sends h n k := by
  obtain ⟨out,_,ran,eq,rfl⟩ := given
  rw [lib.run] at ran
  simp [Sends,query,ran,eq]

theorem Sends.same {n m : Note} (first_ : Sends h n k) (second_ : Sends h m v) (request_ : n.call = m.call) : n = m ∧ k = v := by
  unfold Sends at first_ second_
  rw [request_] at first_
  obtain ⟨reply,rfl⟩ := Prod.mk.inj (Option.some.inj (first_.symm.trans second_))
  exact ⟨by cases n; cases m; cases request_; cases reply; rfl,rfl⟩

@[simp] theorem at_put (h : Heap) : put h k v k = v := by simp [put]
theorem other {h : Heap} (ne : i ≠ k) : put h k v i = h i := by simp [put,ne]
@[simp] theorem twice (h : Heap) : put (put h k x) k y = put h k y := by
  funext i; by_cases eq : i = k <;> simp [put,eq]
theorem erase {h : Heap} (blank : h k = none) : put h k none = h := by
  funext i; by_cases eq : i = k <;> simp [put,eq,blank]
theorem swap (h : Heap) (neq : t ≠ k) : put (put h t x) k y = put (put h k y) t x := by
  funext i; by_cases a : i=t <;> by_cases b : i=k <;> simp [put,a,b,neq,Ne.symm neq]
theorem prior (h : Heap) (ne : t ≠ k) : put (put (put h t x) k y) t z = put (put h t z) k y := by
  rw [swap _ ne.symm,twice]

variable {p : Pair} {h : Heap} {s : Phase}
theorem forecast (ok : p.c.active seed) (different : p.token ≠ p.count)
    (predict_ : predict p seed s side = some (note,t)) :
    Sends (p.scene h seed s) note (p.scene h seed t) := by
  cases s <;> cases side <;> cases predict_
  all_goals
    simp [Sends,query,Pair.scene,Pair.shape,Phase.flag,Phase.refs,Phase.value,Config.final_,
      compared,sent,cloned,added,dropped,loaded,ack,val,Atomic.Code.eval,Request.op,Atomic.Op.expected,
      Atomic.compare,Atomic.post,Atomic.increased,Atomic.decreased,Atomic.Access.writes?,Atomic.Update.apply,
      other different,ok.1,ok.2,prior _ different]

end Vive.C.Sync.Joined
