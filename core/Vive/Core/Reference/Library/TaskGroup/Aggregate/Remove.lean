-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.Allocate

/-! A successful indexed take clears one tagged slot. A
    buffer take returns the last unclaimed record and
    restores the shorter prefix. Releasing a drained
    collection retires its entire capacity. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

variable {c : Config} {a : Cells}

def collect (ok : Bool) (code : a.object? i = some (.atom .rows)) (idx : a.number? k = some (.ref .index)) :
    Adapter.Effect (env c (.read ok)) (.stake i k j) a 0 :=
  ⟨true,(a.set! i (o .taken)).set! j (.object (payload ok)),0,fun ⟨s,h⟩ => by
    have got : liveAt (s.view.slots a) i = .ok (s.x.table s.i) := s.view.held code
    have at_ : readArg (s.view.slots a) k = .ok s.i.toUInt64 := s.view.arg idx
    simp only [env,runOp,readIndexed,got,Request.table,bind,Except.bind,pure,Except.pure,at_,s.le h.1,
      s.x.current h.1,Option.join,Request.clear,Adapter.Env.put,Nat.sub_sub]
    have eq : (payload ok).value s.env = s.x.entry s.i := by rw [←h.2]; rfl
    rw [show s.view.value (.object (payload ok)) = some (s.x.entry s.i) from congrArg some eq]
    rfl⟩

def pop (code : a.object? i = some (.atom .jobs)) :
    Adapter.Effect (env c .take) (.take i j) a 0 :=
  ⟨true,(a.set! i (o .popped)).set! j (.object (record (.ref .last))),0,fun ⟨s,ht⟩ => by
    have seen : liveAt (s.view.slots a) i = .ok (s.x.buffer s.i) := s.view.held code
    have nz : s.i ≠ 0 := Nat.ne_zero_of_lt ht
    simp only [env,runOp,readBuffer,seen,Request.buffer,bind,Except.bind,pure,Except.pure,
      s.x.back nz,s.x.pop nz,Adapter.Env.put]
    rfl⟩

def empty (code : a.object? i = some (.atom .jobs)) :
    Adapter.Effect (env c .empty) (.take i j) a 0 :=
  ⟨false,a,0,fun ⟨s,ht⟩ => by
    have seen : liveAt (s.view.slots a) i = .ok (s.x.buffer s.i) := s.view.held code
    simp only [env,runOp,readBuffer,seen,Request.buffer,bind,Except.bind,pure,Except.pure,show s.i = 0 from ht,Request.empty]
    rfl⟩

def releaseJobs (code : a.object? i = some (.atom .jobs)) :
    Adapter.Effect (env c .empty) (.releaseEmpty i) a 0 :=
  ⟨true,a.set! i .vacant,2,fun ⟨s,ht⟩ => by
    have seen : liveAt (s.view.slots a) i = .ok (s.x.buffer s.i) := s.view.held code
    simp only [env,runOp,seen,Request.buffer,bind,Except.bind,pure,Except.pure,Request.jobs_count,
      show s.i = 0 from ht,Adapter.Env.put]
    rfl⟩

def releaseRows (code : a.object? i = some (.atom .rows)) :
    Adapter.Effect (env c .completed) (.releaseEmpty i) a 0 :=
  ⟨true,a.set! i .vacant,2,fun ⟨s,ht⟩ => by
    have seen : liveAt (s.view.slots a) i = .ok (s.x.table s.i) := s.view.held code
    simp only [env,runOp,seen,Request.table,bind,Except.bind,pure,Except.pure,Request.row_count,
      show s.i = c.size from ht,Nat.sub_self,Adapter.Env.put]
    rfl⟩

def measure (code : a.object? i = some (.atom name)) (size_ : Label) (f : State c → Nat)
    (obj : ∀ s : State c, s.object name = s.x.buffer (f s)) (num_ : ∀ s : State c, s.scalar size_ = (f s).toUInt64) :
    Adapter.Effect (env c phase) (.len j i) a 0 :=
  ⟨true,a.set! j (w size_),0,fun ⟨s,_⟩ => by
    have seen : liveAt (s.view.slots a) i = .ok (s.object name) := s.view.held code
    simp only [env,runOp,readLength,seen,obj s,Request.buffer,bind,Except.bind,pure,Except.pure,Request.jobs_count,
      ←num_ s,Adapter.Env.put]
    rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
