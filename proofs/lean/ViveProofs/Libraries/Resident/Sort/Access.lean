-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Region
import ViveProofs.Libraries.IndexedSort.Mutable

namespace ViveProofs.Libraries.Resident

open Vive.Core Reference Library IndexedSort

def output (m : Memory) (fields : Storage → Slots) (rule : Bool → Storage → Prop) : Post :=
  fun ok out after => ∃ ys, after = m ∧ out = fields ys ∧ rule ok ys

theorem resumeData {w : Window} (target : Target p) (site : q.code[pc]? = some (.step (.call target.name [] (0::args) []) yes no))
    (worker : Produces p pol (Machine.frame target.proc (fields xs)) m (output m fields rule))
    (passed : ((0::args).map fun i => (packed n s)[i]!).toArray = fields xs)
    (received : ∀ ys, ((0::args).map fun i => (packed n (Bank.set s 0 (w.root ys)))[i]!).toArray = fields ys)
    (next : ∀ ok ys, rule ok ys →
      At p pol q n (if ok then yes else no) m (s.set 0 (w.root ys)) P) : At p pol q n pc m s P := by
  obtain ⟨_,ok,_,_,ran,ys,rfl,rfl,done⟩ := worker
  exact At.call target site (·.set 0 (w.root ys)) ran passed
    (restore_set (received ys)) (next ok ys done)

def Window.receiver (w : Window) := Mutable.Receiver.slice w.first w.n w.policy

def Window.mutable (w : Window) (m : Memory) : Mutable.Range Value Storage :=
  ⟨w.root,fun _ => m,0,w.n,w.sized,w.order,w.read,w.Valid,w.mayRefuse⟩

def Region.mutable (v : Region w) (m : Memory) : Mutable.Range Value Storage :=
  ⟨w.root,fun _ => m,v.base,v.n,v.limit,w.order,v.read,v.ready,w.mayRefuse⟩

theorem Region.access (v : Region w) {e : Engine p} (a : e.Accepts w) :
    Mutable.Access (v.mutable m) w.receiver e.compareAt e.swapAt pol := by
  constructor
  · intro q s P xs n pc yes no i j x y d site valid left right passed received pass fail
    exact a.compare site valid.1 (v.member left) (v.member right) passed received pass fail
  · intro q s P xs n pc yes no i j x y site valid left right passed received pass fail
    refine e.exchange site valid.1 (v.member left) (v.member right) passed received ?_
    intro ys live changed
    obtain ⟨ready,edit⟩ := v.exchanged valid live changed
    exact pass ys ready edit

def Region.exit (v : Region w) (m : Memory) (fields : Storage → Slots) (rule : Bool → Sequence Value → Prop) : Post :=
  output m fields fun ok ys => v.ready ys ∧ (ok = false → w.mayRefuse) ∧ rule ok (v.read ys)

end ViveProofs.Libraries.Resident
