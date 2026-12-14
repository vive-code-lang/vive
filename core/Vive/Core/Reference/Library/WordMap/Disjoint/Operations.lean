-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Allocation
import Vive.Core.Reference.Library.WordMap.Disjoint.Transfer

namespace Vive.Core.Reference.Library.WordMap.Disjoint
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K] {f : Frame} {k : Phase}

private def unpack (m src cells hash) (h : f.object? src=some (.atom .map)) :
    Adapter.Effect (world K (.start .accepted)) (.unpack src [cells,hash]) f m :=
  ⟨true,((f.set! src .vacant).set! cells (obj .cells)).set! hash (reg .mask),m,fun x => by
    let e:=world K (.start .accepted) x
    have live : liveAt (e.slots f) src=.ok x.val.r.map := e.held h
    have init : x.val.current=x.val.r.blank := by unfold Cursor.current;rw [x.property.1];rfl
    rw [←x.val.r.initial,←init] at live
    have ht : x.val.current.mask=mask x.val.r.t.width:=(x.val.r.layout x.val.i).2.2.2
    change runOp _ (e.slots f) _ _=_
    simp only [runOp,live,MapDisjoint.Batch.mapOwner,ht,Env.put,bind,Except.bind,pure,Except.pure]
    rfl⟩

private def finish (i m : Nat) (has : f.object? i=some (.atom .scratch))
    (terminal : ∀ x : Group K k, x.val.free (x.val.account m)=x.val.memory x.val.outcome) :
    Adapter.Effect (world K k) (.drop i) f m :=
  ⟨true,f.set! i .vacant,5,fun x => by
    let e:=world K k x
    have src : liveAt (e.slots f) i=.ok x.val.scratch:=e.held has
    have free : Reference.release x.val.scratch (e.memory m)=e.memory 5 := by
      change Reference.release x.val.scratch (x.val.account m)=x.val.memory x.val.outcome
      rw [←terminal x]
      simp only [Cursor.scratch,Plan.Request.owner,Reference.release,Input.width]
      rfl
    change runOp _ (e.slots f) (e.memory m) _=_
    simp only [runOp,src,free,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩

variable (K) in
def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world K k) op f m) :=
  match k,op,m with
  | k,.len j i,m =>
    if h : f.object? i=some (.atom .view) then
      some ⟨true,f.set! j (reg .n),m,fun x => by
        have src : readLength ((world K k x).slots f) i=.ok x.val.r.n := by
          rw [readLength,(world K k x).held h];rfl
        simp only [runOp,src,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .start _,.alloc dst a,0 =>
    if h : f.number? a=some (.ref .n) then some (scratch dst a h) else none
  | .start o,.sinit dst a,1 =>
    if h : f.number? a=some (.ref .n) ∧ o≠.scratch ∧ o≠.conflict then
      some (reserveKeys dst a h.1 h.2.1 h.2.2) else none
  | .start o,.sinit dst a,2 =>
    if h : f.number? a=some (.ref .n) ∧ o≠.scratch ∧ o≠.conflict ∧ o≠.tickets then
      some (reserveValues dst a h.1 h.2.1 h.2.2.1 h.2.2.2) else none
  | .start .values,.releaseEmpty i,3 =>
    if h : f.object? i=some (.atom .keys) then some (undo i h) else none
  | .start .accepted,.unpack src [a,b],m =>
    if h : f.object? src=some (.atom .map) then some (unpack m src a b h) else none
  | .visit b,.load j i a,m =>
    if h : f.object? i=some (.atom .scratch) ∧ f.number? a=some (.ref .i) then
      some (load b m j i a h.1 h.2) else none
  | .visit true,.stake i a j,m =>
    if h : f.object? i=some (.atom .cells) ∧ f.number? a=some (.ref .pos) then
      some (take m i a j h.1 h.2) else none
  | .visit true,.sput i a j,m => do
    let s := if f.object? i=some (.atom .keys) then MapDisjoint.Side.keys else .values
    if h : f.object? i=some (.atom (Store.data s)) ∧ f.number? a=some (.ref .i) ∧ f.object? j=some (Store.part s) then
      return Store.put s m i a j h.1 h.2.1 h.2.2
    none
  | k,.drop i,m =>
    if h : f.object? i=some (.atom .scratch) then match k,m with
      | .start .conflict,1 => some (finish i 1 h (fun x => by rw [x.property.2];rfl))
      | .start .tickets,2 => some (finish i 2 h (fun x => by rw [x.property.2];rfl))
      | .start .values,4 => some (finish i 4 h (fun x => by rw [x.property.2];rfl))
      | .done,3 => some (finish i 3 h (fun x => by rw [x.property.1];rfl))
      | _,_ => none
    else none
  | k,raw,m => structured? (fun x : Group K k => fields x.val (units k x.val)) raw f m

end Vive.Core.Reference.Library.WordMap.Disjoint
