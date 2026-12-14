-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Frames

/-! A failed position check returns both stores intact. A successful
    check buys one more pass over the positions, with no further refusal. -/
namespace Vive.Core.Reference.Library.MapDisjoint
open Adapter
open Sparse.Occupancy (total)
private abbrev inv := scheme.invariant

private theorem checking (x : Cursor) (ok : x.passed) :
    ∃ y, inv.policy y=x.policy ∧ inv.result y=answer x ∧
      inv.state y=(inspect (reg .index)).eval (fields x).structured ∧ inv.potential y=2*x.width-x.i+2 := by
  rcases x.classify with ⟨v,h⟩ | miss
  · exact ⟨⟨.check v,x,ok,h⟩,rfl,rfl,rfl,rfl⟩
  · exact ⟨⟨.missing,x,ok,miss⟩,rfl,rfl,rfl,rfl⟩

private theorem refusal (x : Cursor) (no : x.batch.aligned=false) :
    answer x=⟨false,(fields x).structured.slots args,x.mem⟩ := by
  simp only [answer,spec,no,Bool.false_eq_true,↓reduceIte]
  rfl

private theorem proceed (v : Visit) (item : Group (.check v)) (h : item.val.more) (s : Slots) :
    ∃ y, inv.continues ⟨.check v,item⟩ y 0 ((inspect (reg .next)).eval ((fields item.val).structured.withSaved s)) := by
  let x := item.val
  obtain ⟨y,p,r,f,n⟩ := checking (x.next h s) (x.checked item.property.1 v item.property.2 h s)
  refine ⟨y,p,r,?_,?_⟩
  · rw [f];simp only [Flow.Site.eval,inspect,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
  · rw [n];change 1+(2*x.width-(x.i+1)+2)≤2*x.width-x.i+2
    change x.i<x.width at h;omega

private theorem enter (x : Cursor) (s : Slots) (pass : x.batch.aligned) :
    selected (Cursor.begin_ x.toRequest s)=answer x := by
  simp only [selected,answer,spec,pass,↓reduceIte,Cursor.begin_,Cursor.width,Nat.sub_zero]

private theorem advance (x y : Cursor) (more : x.more) (index : y.i=x.i+1)
    (width : y.width=x.width) (after : y.batch=x.batch.next x.i)
    (memory : y.batch.released y.mem=x.batch.released x.mem) : selected y=selected x := by
  unfold selected
  have fuel : x.width-x.i=(x.width-(x.i+1))+1 := by unfold Cursor.more at more; omega
  rw [memory,index,width,fuel,Batch.refill,after]

theorem sound : scheme.soundFor true := by
  intro k item s
  let x := item.val
  have h : x.matches_ k := item.property
  change inv.progress ⟨k,item⟩ 0 ((target k).destination true (world k item) s)
  cases k with
  | start same =>
    cases same
    · have no : x.batch.aligned=false := by
        change (total x.batch.keys==total x.batch.values)=false at h
        simp [Batch.aligned,h]
      exact ⟨refusal x no,by change 1≤2*x.width+3;omega⟩
    · have pass : (Cursor.begin_ x.toRequest s).passed := ⟨beq_iff_eq.mp h,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      obtain ⟨y,p,r,f,n⟩ := checking _ pass
      refine ⟨y,p,r,?_,?_⟩
      · rw [f];change _ = (inspect (.word (.lit 0))).eval ((fields x).structured.withSaved s)
        simp only [Flow.Site.eval,inspect,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
      · rw [n];change 1+(2*x.width-0+2)≤2*x.width+3;omega
  | missing =>
    exact ⟨refusal x (x.refused h.2.2.1 h.2.2.2),by change 1≤2*x.width-x.i+2;omega⟩
  | check v =>
    cases v
    · have end_ : x.i=x.width := h.2
      have pass : x.batch.aligned := Batch.aligned_iff.mpr ⟨h.1.1,by rw [←show x.i=x.batch.keys.size from end_];exact h.1.2⟩
      let y := Cursor.begin_ x.toRequest s
      obtain ⟨v,e⟩ := y.ready ⟨x.valid,pass,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
      refine ⟨⟨.fill v,y,e⟩,rfl,enter x s pass,?_,by change 1+(x.width-0+1)≤2*x.width-x.i+2;omega⟩
      change (fill (reg .index)).eval (fields y).structured = (fill (.word (.lit 0))).eval ((fields x).structured.withSaved s)
      simp only [Flow.Site.eval,fill,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
    · exact proceed _ item h.2.1 s
    · exact proceed _ item h.2.1 s
  | fill v =>
    cases v
    · have end_ : x.i=x.width := h.2
      refine ⟨?_,by change 1≤x.width-x.i+1;omega⟩
      change selected x=⟨true,x.batch.restored,x.batch.released x.mem⟩
      simp only [selected,end_,Nat.sub_self,Batch.refill]
    · let y := x.next h.2.1 s
      obtain ⟨v,e⟩ := y.ready (h.1.skip h.2.2)
      have a : y.batch=x.batch.next x.i := by simp only [Batch.next,h.2.2];rfl
      refine ⟨⟨.fill v,y,e⟩,rfl,advance x y h.2.1 rfl rfl a rfl,?_,?_⟩
      · change (fill (reg .index)).eval (fields y).structured = (fill (reg .next)).eval ((fields x).structured.withSaved s)
        simp only [Flow.Site.eval,fill,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
      have lt : x.i<x.width := h.2.1
      change 1+(x.width-(x.i+1)+1)≤x.width-x.i+1;omega
    · let y := x.fill h.2 s
      obtain ⟨v,e⟩ := y.ready (h.1.install h.2.2.1 h.2.2.2)
      have width : y.width=x.width := Batch.width
      have a : y.batch=x.batch.next x.i := by
        rw [Batch.next,show x.batch.ticket x.i=some x.ticket from h.2.2.1,
          show x.batch.replacement x.i=some x.value from h.2.2.2];rfl
      have m : y.batch.released y.mem=x.batch.released x.mem := by
        simp [y,Cursor.fill,Batch.released,Batch.install,Array.set!_eq_setIfInBounds]
      refine ⟨⟨.fill v,y,e⟩,rfl,advance x y h.2.1 rfl width a m,?_,?_⟩
      · change (fill (reg .index)).eval (fields y).structured =
          (fill (reg .next) true).eval ((fields x).structured.withSaved s)
        unfold fields;rw [width];simp only [Flow.Site.eval,fill,Env.slots,List.map_toArray,List.map_cons,List.map_nil];rfl
      · have lt : x.i<x.width := h.2.1
        change 1+(y.width-(x.i+1)+1)≤x.width-x.i+1;omega
end Vive.Core.Reference.Library.MapDisjoint
