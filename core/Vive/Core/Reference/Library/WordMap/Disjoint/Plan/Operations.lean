-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordMap.Disjoint.Plan.Frames
import Vive.Core.Reference.Library.OwnerKey.Fold

namespace Vive.Core.Reference.Library.WordMap.Disjoint.Plan
open Adapter
variable {K : Type} [KeyForm K] [DecidableEq K] [QueryKey K]
variable {k : Phase} {f : Frame}

private def record (m slot a b) (row : f.object? slot=some .positions)
    (idx : f.number? a=some (.ref .i)) (more : ∀ x : Group K k, x.val.more)
    (val : ∀ x : Group K k, readArg ((world K k x).slots f) b=.ok x.val.marker) :
    Adapter.Effect (world K k) (.store slot a b) f m :=
  ⟨true,f.set! slot (obj .recorded),m,fun x => by
    let e := world K k x
    have ix : readArg (e.slots f) a=.ok x.val.i.toUInt64 := e.arg idx
    have src : liveAt (e.slots f) slot=.ok (x.val.owner x.val.i) := e.held row
    have out : ¬ x.val.i≥x.val.r.n := Nat.not_le.mpr (more x)
    change runOp _ (e.slots f) _ _=_
    have v : readArg (e.slots f) b=.ok x.val.marker := val x
    simp only [runOp,ix,src,v,Request.owner,Input.width,x.val.address,out,↓reduceIte,
      Env.put,bind,Except.bind,pure,Except.pure]
    rfl⟩

private def readPrior (b : Bool) (m j slot a) (row : f.object? slot=some .positions)
    (idx : f.number? a=some (.ref .j)) : Adapter.Effect (world K (.scan b)) (.load j slot a) f m :=
  ⟨true,f.set! j (reg .prior),m,fun x => by
    let e := world K (.scan b) x
    have ix : readArg (e.slots f) a=.ok x.val.j.toUInt64 := e.arg idx
    have src : readWords (e.slots f) slot=.ok (x.val.r.marks x.val.i).toSubarray := by
      rw [readWords,e.held row];rfl
    have le := x.property.2.1
    have small := Nat.lt_trans le (Nat.lt_of_le_of_lt x.val.bound x.val.r.fit)
    change runOp _ (e.slots f) _ _=_
    rw [OwnerKey.loadCell src ix small,x.val.r.seen le x.val.bound,Env.put]
    rfl⟩

private def borrow (b : Bool) (m j slot a) (row : f.object? slot=some .queries)
    (idx : f.number? a=some (.ref .i)) : Adapter.Effect (world K (.lookup b)) (.borrowCell j slot a) f m :=
  ⟨true,f.set! j (obj .query),m,fun x => by
    let e := world K (.lookup b) x
    have ix : readArg (e.slots f) a=.ok x.val.i.toUInt64 := e.arg idx
    have src : liveAt (e.slots f) slot=.ok x.val.r.view := e.held row
    change runOp _ (e.slots f) _ _=_
    simp only [runOp,src,ix,x.val.address,Input.view,Collection.Store.slice,Collection.Store.unpack,
       x.val.r.get x.val.i x.property.1,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩

variable (K) in
def primitive (k : Phase) (op : Op) (f : Frame) (m : Nat) : Option (Adapter.Effect (world K k) op f m) :=
  match k,op with
  | k,.clear i => some ⟨true,f.set! i .vacant,m,fun _ => by simp only [runOp,Env.put,Env.value,pure,Except.pure]⟩
  | k,.endLoans loans => some ⟨true,f.clear loans,m,fun _ => by simp only [runOp,Env.clear,pure,Except.pure];rfl⟩
  | k,.len j i =>
    if h : f.object? i=some .queries then
      some ⟨true,f.set! j (reg .n),m,fun x => by
        have src : readLength ((world K k x).slots f) i=.ok x.val.r.n := by
          rw [readLength,(world K k x).held h];rfl
        simp only [runOp,src,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .lookup hit,.borrowCell j i a =>
    if h : f.object? i=some .queries ∧ f.number? a=some (.ref .i) then
      some (borrow hit m j i a h.1 h.2) else none
  | .scan b,.load j i a =>
    if h : f.object? i=some .positions ∧ f.number? a=some (.ref .j) then
      some (readPrior b m j i a h.1 h.2) else none
  | .lookup false,.store i a b =>
    if h : f.object? i=some .positions ∧ f.number? a=some (.ref .i) ∧ f.number? b=some (.lit 0) then
      some (record m i a b h.1 h.2.1 (fun x => x.property.1) (fun x => by
        simp only [Cursor.marker,Input.marker,x.property.2,Bool.false_eq_true,↓reduceIte]
        exact (world K _ x).arg h.2.2)) else none
  | .write,.store i a b =>
    if h : f.object? i=some .positions ∧ f.number? a=some (.ref .i) ∧ f.number? b=some (.ref .marker) then
      some (record m i a b h.1 h.2.1 (fun x => x.property.1.1) (fun x => (world K _ x).arg h.2.2)) else none
  | _,_ => none
end Vive.Core.Reference.Library.WordMap.Disjoint.Plan
