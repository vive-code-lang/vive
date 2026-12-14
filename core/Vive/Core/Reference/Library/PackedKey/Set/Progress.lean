-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Set.State

namespace Vive.Core.Reference.Library.PackedKey.Set
open Adapter

private theorem policy (x : Cursor) : scheme.invariant.policy (node x)=x.req.r.policy := by
  unfold node;split <;>first | rfl | split <;>rfl
private theorem result (x : Cursor) : scheme.invariant.result (node x)=x.answer := by
  unfold node;split <;>first | rfl | split <;>rfl
private theorem cost (x : Cursor) : scheme.invariant.potential (node x)=x.scan.work := by
  unfold node;split <;>first | rfl | split <;>rfl
private theorem state (x : Cursor) : scheme.invariant.state (node x)=(mid .ptr).eval (values x).structured := by
  unfold node;split <;>first | rfl | split <;>rfl

private theorem render (x y : Cursor) (p : Mark) (s) (eq : y.req=x.req) (save : y.scan.saved=s)
    (ptr : y.scan.at_=(values x).scalar p) :
    scheme.invariant.state (node y)=(mid p).eval ((values x).structured.withSaved s) := by
  rw [state]
  simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil,Env.value,reg,
    Env.number,owner,view,field,values,Env.structured,Env.withSaved,ref,Payload.value,Payload.value_tuple,ptr,save,eq]

private theorem enough (x : Cursor) : x.req.count+1 ≤ x.scan.work := by
  have n : keys.work x.scan.r.key=x.req.count := by rw [x.origin];rfl
  simp only [SetProbe.Cursor.work,n,Nat.mul_succ];omega

theorem sound : scheme.soundFor true := by
  intro k x s
  have h := x.property
  cases k with
  | enter =>
    let y := x.val.save s
    have eq : x.val.scan.ptr=x.val.scan.r.root := h
    refine ⟨node y,policy y,result y,render x.val y .home s rfl rfl ?_,?_⟩
    · change (x.val.scan.ptr.offset x.val.scan.r.cap).toUInt64=_
      rw [eq,x.val.origin];rfl
    · rw [cost];exact Nat.le_refl _
  | empty => exact ⟨x.val.miss h.2,enough x.val⟩
  | stop => exact ⟨x.val.miss h.2,enough x.val⟩
  | visit eq =>
    cases eq
    · let y := x.val.advance h.1 s
      refine ⟨node y,policy y,(result y).trans (x.val.shift h.1 h.2 s),render x.val y .next s rfl rfl ?_,?_⟩
      · change (WordSet.dirs x.val.scan.r.cap+x.val.scan.fst).toUInt64=_
        rw [x.val.origin];rfl
      rw [cost]
      change x.val.req.count+1+y.scan.work ≤ x.val.scan.work
      have less : x.val.scan.target.before.length=y.scan.target.before.length+1 := by
        rw [SetProbe.Cursor.shift h.1 h.2 s];rfl
      have n : keys.work x.val.scan.r.key=x.val.req.count := by rw [x.val.origin];rfl
      unfold SetProbe.Cursor.work
      simp only [less,show y.scan.r=x.val.scan.r from rfl,n,Nat.mul_succ]
      omega
    · exact ⟨x.val.hit h.1 h.2,enough x.val⟩

end Vive.Core.Reference.Library.PackedKey.Set
