-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSet.Rehash.Layout

/-! The prelude either rolls back an unsuccessful allocation
    or enters a scan with an empty accumulator. At every scan
    visit a shorter suffix pays for the next transition. -/
namespace Vive.Core.Reference.Library.WordSet.Rehash

open Adapter
private def case_ (p : Phase) := ∀ x : Group p, ∀ s, scheme.invariant.progress ⟨p,x⟩ 0 ((target p).destination true (fields p x) s)
private theorem positive (p) (x : Group p) : 1 ≤ scheme.invariant.potential ⟨p,x⟩ := by
  cases p
  · change 1 ≤ _+2; omega
  · exact Nat.le_add_left ..
private theorem start_ (k : Mode) : case_ (.enter (.move k)) := by
  intro x s
  let d := k.dense
  let r := x.val
  let y := begin_ r d (ready x) s
  refine ⟨visit y,next_policy y,next_result y,?_,?_⟩
  · change scheme.invariant.state (visit y) = (mid d (if d then .src else .old) .cells .dir zero zero 2).eval ((pre r d).withSaved s)
    rw [state,setup,began]
    cases k <;> rfl
  · rw [next_cost]; change 1+(r.t.top+1) ≤ r.t.top+2; omega
private theorem begin (v) : case_ (.enter v) := by
  cases v <;> first | exact start_ _ | exact fun x _ => ⟨rfl,positive _ x⟩

private theorem finish_ (x : Cursor d) (empty : x.todo=[]) : (local_ x).slots (finish d)=args x.done x.src.cap := by
  rw [Cursor.done,empty,build,args,x.same,x.previous]
  cases d
  · rfl
  · have old := x.kept empty
    change #[some x.orig.storage,some x.acc.dir.owner,word (mask x.src.cap),word x.src.t.top.toUInt64,word (x.src.t.links vacant),word x.src.cap.toUInt64] = _
    rw [old,x.last empty,x.free]
private theorem stop (d) : case_ (.visit d .stop) := by
  intro x _
  rw [target]
  have e := x.val.end_.mp (picked x)
  refine ⟨?_,positive _ x⟩
  change goal x.val = ⟨true,(local_ x.val).slots (finish d),_⟩
  rw [finish_ _ e]; rfl

private theorem goal_step (x : Cursor d) (h : x.todo=v::ys) (s) : goal (x.shift h s)=goal x := by
  rw [goal,Cursor.done_step]; rfl
private theorem paid (x : Cursor d) (h : x.todo=v::ys) (s) :
    1+scheme.invariant.potential (visit (x.shift h s)) ≤ x.todo.length+1 := by
  rw [next_cost]; change 1+(ys.length+1) ≤ x.todo.length+1
  rw [h,List.length_cons]; omega
private theorem gap : case_ (.visit false .gap) := by
  intro a s
  let x := a.val
  have e := x.hole (picked a)
  let y := x.shift e s
  refine ⟨visit y,next_policy y,(next_result y).trans (goal_step x e s),?_,paid x e s⟩
  change scheme.invariant.state (visit y) = (mid false .src .cells .dir (reg .inc) (reg .j) 0).eval ((local_ x).withSaved s)
  rw [state,nextGap,Cursor.holeNext]; rfl

private theorem key (d) : case_ (.visit d .word) := by
  intro a s
  let x := a.val
  rw [target]
  have e := x.word_ (picked a)
  let y := x.shift e s
  refine ⟨visit y,next_policy y,(next_result y).trans (goal_step x e s),?_,paid x e s⟩
  change scheme.invariant.state (visit y) =
    (mid d (if d then .src else .taken) .put .meta (reg .inc) (reg .add) 0).eval ((local_ x).withSaved s)
  have u : y.orig=if d then x.orig else x.orig.take x.i := by
    cases d
    · exact x.taken e s
    · exact x.denseNext e s
  rw [state,nextKey,u,Cursor.put,Cursor.meta,Cursor.top]; rfl

theorem sound : scheme.soundFor true := by
  intro p; cases p with
  | enter v => exact begin v
  | visit d k => cases k with
    | stop => exact stop _
    | gap => exact gap
    | word => exact key _

end Vive.Core.Reference.Library.WordSet.Rehash
