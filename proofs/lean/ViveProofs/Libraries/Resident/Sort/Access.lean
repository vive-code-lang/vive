-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Region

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
  refine At.call target site (·.set 0 (w.root ys)) ran passed ?_ (restore_set (by simp) (received ys)) ?_
  · simp [←received]
  · exact next ok ys done

namespace Region

variable {w : Window} (v : Region w)

theorem index (i : Nat) : (v.pos 0).toUInt64 + i.toUInt64 = (v.pos i).toUInt64 := by simp [pos,UInt64.add_comm]

variable {v} {n : Nat}

abbrev Access (e : Engine p) (_v : Region w) := e.Accepts w

theorem Access.compare {e : Engine p} (accepts : Access e v)
    (site : q.code[pc]? = some (.step (.call e.compareAt.name [] [0,1,2,3,x,y,d] []) yes no))
    (valid : v.ready xs) (left : i < v.n) (right : j < v.n)
    (passed : ([0,1,2,3,x,y,d].map fun k => (packed n s)[k]!).toArray = w.cmpArgs xs (v.pos i) (v.pos j) none)
    (received : ∀ r : Option UInt64, ([0,1,2,3,x,y,d].map fun k =>
      (packed n (s.set d (r.map Value.word)))[k]!).toArray = w.cmpArgs xs (v.pos i) (v.pos j) r)
    (pass : ∀ r, Three w.order (v.read xs i) (v.read xs j) r → At p pol q n yes m (s.put d r) P)
    (fail : w.mayRefuse → At p pol q n no m (s.set d none) P) : At p pol q n pc m s P :=
  Engine.Accepts.compare accepts site valid.1 (v.member left) (v.member right) passed received pass fail

theorem exchange (v : Region w) (e : Engine p)
    (site : q.code[pc]? = some (.step (.call e.swapAt.name [] [0,1,2,x,y] []) yes no))
    (valid : v.ready xs) (left : i < v.n) (right : j < v.n)
    (passed : ([0,1,2,x,y].map fun k => (packed n s)[k]!).toArray = w.swapArgs xs (v.pos i) (v.pos j))
    (received : ∀ ys, ([0,1,2,x,y].map fun k => (packed n (s.set 0 (w.root ys)))[k]!).toArray =
      w.swapArgs ys (v.pos i) (v.pos j))
    (pass : ∀ ys, v.ready ys → v.read ys = swap (v.read xs) i j →
      At p pol q n yes m (s.set 0 (w.root ys)) P) : At p pol q n pc m s P := by
  refine e.exchange site valid.1 (v.member left) (v.member right) passed received ?_
  intro ys live change_
  obtain ⟨ready,edit⟩ := v.exchanged valid live change_
  exact pass ys ready edit

def exit (v : Region w) (m : Memory) (fields : Storage → Slots) (rule : Bool → Sequence Value → Prop) : Post :=
  output m fields fun ok ys => v.ready ys ∧ (ok = false → w.mayRefuse) ∧ rule ok (v.read ys)

end Region

end ViveProofs.Libraries.Resident
