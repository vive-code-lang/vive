-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.State

/-! Verify the allocation, job insertion and indexed take
    on the logical arrays. The phase conditions prevent
    a full-buffer refusal or a vacant indexed take. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

variable {a : Cells}

def allocate (b : Bool) (param : a.number? arg = some (.ref .count)) :
    Adapter.Effect (env (b := .alloc b)) (.init i arg) a 0 :=
  ⟨b,if b then a.set! i (o .empty) else a,1,fun s => by
    have ok : (Reference.request s.x.policy s.x.mem s.x.size).1 = b := s.valid_
    have size : readArg ((env s).slots a) arg = .ok s.x.count := (env s).arg param
    change runOp s.x.policy _ s.x.mem _ = _
    simp only [runOp,size,bind,Except.bind,pure,Except.pure]
    unfold Request.size at ok
    generalize req : Reference.request s.x.policy s.x.mem s.x.count.toNat = result_ at *
    have eq : (env s).memory 1 = result_.2 := congrArg Prod.snd req
    rw [eq]
    cases result_ with
    | mk allow mem =>
      change allow = b at ok
      subst allow
      cases b
      · rfl
      simp only [↓reduceIte,Adapter.Env.put]
      rw [show (env s).value (o .empty) = some (s.x.buffer 0) from rfl,Request.empty]
      rfl⟩

def put (buf : a.object? i = some (.atom .jobs)) (job_ : a.object? j = some job) :
    Adapter.Effect (env (b := .more)) (.put i j) a 0 :=
  ⟨true,(a.set! j .vacant).set! i (o .inserted),0,fun s => by
    let x := s.x
    have seen : liveAt ((env s).slots a) i = .ok (x.buffer s.i) := (env s).held buf
    have payload : liveAt ((env s).slots a) j = .ok (x.job s.i) := (env s).held job_
    have no : ¬s.i ≥ x.size := Nat.not_le_of_lt s.valid_
    simp only [runOp,readBuffer,seen,Request.buffer,bind,Except.bind,pure,Except.pure,Request.tasks_size,
      if_neg no,payload,Request.pushed,Adapter.Env.put]
    rfl⟩

def take (table : a.object? i = some (.atom .results)) (idx : a.number? k = some (.ref .index)) :
    Adapter.Effect (env (b := .more)) (.stake i k j) a 0 :=
  ⟨true,(a.set! i (o .taken)).set! j (.object result),0,fun s => by
    have got : liveAt ((env s).slots a) i = .ok (s.x.table s.i) := (env s).held table
    have at_ : readArg ((env s).slots a) k = .ok s.i.toUInt64 := (env s).arg idx
    simp only [runOp,readIndexed,got,Request.table,bind,Except.bind,pure,Except.pure,at_,s.bound,
      s.x.current s.valid_,Option.join,Request.cleared,Adapter.Env.put,Nat.sub_sub]
    rfl⟩

private def drop (b : Phase) (obj : Object) (here : a.object? i = some (.atom obj)) (k n : Nat)
    (release_ : ∀ s : Sample b, Reference.release (object s.x s.i obj) (memory s.x k) = memory s.x n) :
    Adapter.Effect (env (b := b)) (.drop i) a k :=
  ⟨true,a.set! i .vacant,n,fun s => by
    have seen : liveAt ((env s).slots a) i = .ok (object s.x s.i obj) := (env s).held here
    simp only [runOp,seen,bind,Except.bind,pure,Except.pure,Adapter.Env.put]
    rw [show (env s).memory k = memory s.x k from rfl,release_ s]
    rfl⟩

def effects (phase : Phase) (op : Op) (a : Cells) (k : Nat) : Option (Adapter.Effect (env (b := phase)) op a k) :=
  match phase,op,k with
  | .alloc b,.init _ arg,0 =>
    if h : a.number? arg = some (.ref .count) then some (allocate b h) else none
  | .more,.put i j,0 =>
    if h : a.object? i = some (.atom .jobs) ∧ a.object? j = some job then some (put h.1 h.2) else none
  | .more,.stake i k _,0 =>
    if h : a.object? i = some (.atom .results) ∧ a.number? k = some (.ref .index) then some (take h.1 h.2) else none
  | .done,.drop i,0 =>
    if h : a.object? i = some (.atom .results) then
      some (drop .done .results h 0 2 (fun s => by
        change Reference.release (s.x.table s.i) s.x.mem = _
        rw [show s.i = s.x.size from s.valid_]
        exact s.x.dropResults))
    else if h : a.object? i = some (.atom .jobs) then some (drop .done .jobs h 0 2 (fun s => s.x.dropJobs)) else none
  | .done,.drop i,2 =>
    if h : a.object? i = some (.atom .empty) then some (drop .done .empty h 2 3 (fun s => s.x.dropJobs)) else none
  | _,_,_ => none

end Vive.Core.Reference.Library.TaskGroup.Checksum
