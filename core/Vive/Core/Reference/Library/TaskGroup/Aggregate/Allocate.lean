-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Aggregate.State

/-! A successful buffer allocation installs the empty
    prefix. Each producer iteration has space for its
    selected word record, including the exceptional one. -/
namespace Vive.Core.Reference.Library.TaskGroup.Aggregate

variable {c : Config} {a : Cells}

def allocate (b : Bool) (param : a.number? term = some (.lit c.count)) :
    Adapter.Effect (env c (.allocate b)) (.init pos term) a 0 :=
  ⟨b,if b then a.set! pos (o .empty) else a,1,fun ⟨s,yes⟩ => by
    have ok : (Reference.request s.x.policy s.x.mem c.count.toNat).1 = b := yes
    have size : readArg (s.view.slots a) term = .ok c.count := s.view.arg param
    change runOp s.x.policy (s.view.slots a) s.x.mem _ = .ok ⟨b,s.view.slots _,(Reference.request s.x.policy s.x.mem c.count.toNat).2⟩
    simp only [runOp,size,bind,Except.bind,pure,Except.pure]
    generalize Reference.request s.x.policy s.x.mem c.count.toNat = result_ at *
    cases result_ with
    | mk allow mem =>
      change allow = b at ok
      subst allow
      cases b
      · rfl
      simp only [↓reduceIte,Adapter.Env.put]
      rw [show s.view.value (o .empty) = some (Value.buffer c.size (s.x.tasks 0)) from rfl,Request.empty]
      rfl⟩

def put (buf : a.object? i = some (.atom .jobs)) (new_ : a.object? j = some (fresh c spec test)) :
    Adapter.Effect (env c (.building spec test)) (.put i j) a 0 :=
  ⟨true,(a.set! j .vacant).set! i (o .inserted),0,fun ⟨s,has⟩ => by
    let x := s.x
    have seen : liveAt (s.view.slots a) i = .ok (x.buffer s.i) := s.view.held buf
    have data := s.view.held new_
    change liveAt (s.view.slots a) j = .ok ((fresh c spec test).value s.env) at data
    rw [s.item has] at data
    have no : ¬s.i ≥ c.size := Nat.not_le_of_lt has.1
    simp only [env,runOp,readBuffer,seen,Request.buffer,bind,Except.bind,pure,Except.pure,Request.jobs_count,
      if_neg no,data,show s.x = x from rfl,Request.pushed,Adapter.Env.put]
    rfl⟩

end Vive.Core.Reference.Library.TaskGroup.Aggregate
