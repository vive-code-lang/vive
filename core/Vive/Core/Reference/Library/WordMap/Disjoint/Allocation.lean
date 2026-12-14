-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Frames

namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
variable {o : Outcome} {f : Frame}

private theorem empty (α : Type) (n : Nat) :
    Sparse.Occupancy.total (Array.replicate n (none : Option α))=0 := by
  simp [Sparse.Occupancy.total]
private theorem blank (x : Group K (.start o)) :
    x.val.current.tickets=.indexed 0 (Array.replicate x.val.r.n none) ∧
    x.val.current.resultStore=.indexed 0 (Array.replicate x.val.r.n none) := by
  simp [Cursor.current,x.property.1,Input.split,Input.blank,MapDisjoint.Batch.tickets,
    MapDisjoint.Batch.resultStore,empty]
private theorem address (x : Group K (.start o)) : x.val.r.n.toUInt64.toNat=x.val.r.n :=
  UInt64.toNat_ofNat_of_lt' x.val.r.fit

def scratch (dst a) (size : f.number? a=some (.ref .n)) :
    Adapter.Effect (world K (.start o)) (.alloc dst a) f 0 :=
  let ok := o != .scratch
  ⟨ok,if ok then f.set! dst (obj .fresh) else f,if ok then 1 else 5,fun x => by
    let e:=world K (.start o) x
    have n : readArg (e.slots f) a=.ok x.val.r.n.toUInt64 := e.arg size
    have first : Reference.request e.policy (e.memory 0) x.val.r.n=(ok,x.val.first.2) :=
      Prod.ext (x.val.toRequest.scratch.trans (congrArg (· != .scratch) x.property.2)) rfl
    change runOp e.policy (e.slots f) (e.memory 0) _=_
    simp only [runOp,n,address x,newOwner,first,bind,Except.bind]
    cases h:ok <;> simp only [Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,Env.put,pure,Except.pure]
    · have denied : x.val.outcome=.scratch := x.property.2.trans (bne_eq_false_iff_eq.mp h)
      change Except.ok (Reference.Effect.mk false _ x.val.first.2)=.ok ⟨false,_,x.val.memory x.val.outcome⟩
      rw [denied];rfl
    · rfl⟩

private def storage (dst a) (size : f.number? a=some (.ref .n)) (ok : Bool) (m m' : Nat) (data : Data)
    (supply : ∀ x : Group K (.start o), x.val.reserve (x.val.account m)=(ok,x.val.account m'))
    (store : ∀ x : Group K (.start o), (world K _ x).object (.atom data)=.indexed 0 (Array.replicate x.val.r.n none)) :
    Adapter.Effect (world K (.start o)) (.sinit dst a) f m :=
  ⟨ok,if ok then f.set! dst (obj data) else f,m',fun x => by
    let e:=world K (.start o) x
    have n : readArg (e.slots f) a=.ok x.val.r.n.toUInt64 := e.arg size
    have got : Reference.request e.policy (e.memory m) x.val.r.n=(ok,e.memory m') := supply x
    change runOp e.policy (e.slots f) (e.memory m) _=_
    simp only [runOp,n,address x,got,bind,Except.bind]
    cases ok <;> simp only [Bool.false_eq_true,Bool.not_true,Bool.not_false,↓reduceIte,Env.put,pure,Except.pure]
    · rfl
    · simp only [obj,Env.value,store];rfl⟩

def reserveKeys (dst a) (size : f.number? a=some (.ref .n)) (h : o≠.scratch) (b : o≠.conflict) :
    Adapter.Effect (world K (.start o)) (.sinit dst a) f 1 :=
  storage dst a size (o != .tickets) 1 2 .keys (fun x => by
    have t:=x.val.toRequest.tickets (by rw [x.property.2];exact h) (by rw [x.property.2];exact b)
    rw [x.property.2] at t;exact Prod.ext t rfl) (fun x => (blank x).1)

def reserveValues (dst a) (size : f.number? a=some (.ref .n)) (h : o≠.scratch) (b : o≠.conflict)
    (c : o≠.tickets) : Adapter.Effect (world K (.start o)) (.sinit dst a) f 2 :=
  storage dst a size (o != .values) 2 3 .values (fun x => by
    have t:=x.val.toRequest.values (by rw [x.property.2];exact h) (by rw [x.property.2];exact b) (by rw [x.property.2];exact c)
    rw [x.property.2] at t;exact Prod.ext t rfl) (fun x => (blank x).2)

def undo (src) (h : f.object? src=some (.atom .keys)) :
    Adapter.Effect (world K (.start .values)) (.releaseEmpty src) f 3 :=
  ⟨true,f.set! src .vacant,4,fun x => by
    let e:=world K (.start .values) x
    have key : liveAt (e.slots f) src=.ok x.val.current.tickets := e.held h
    rw [(blank x).1] at key
    change runOp _ (e.slots f) _ _=_
    simp only [runOp,key,bind,Except.bind,Env.put,Env.value,pure,Except.pure,Array.size_replicate]
    rfl⟩

end Vive.Core.Reference.Library.WordMap.Disjoint
