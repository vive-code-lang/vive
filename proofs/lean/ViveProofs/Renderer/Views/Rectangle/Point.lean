-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Rectangle.Work
import ViveProofs.Renderer.Views.Mapping.Labels

/-! Every admitted point performs a complete sequence of
    ordinary labels. The emitted point has the same effects. -/
namespace ViveProofs.Renderer.Views.Rectangle
open Vive C.Views C.Views.Rectangle C.Views.Program
open Paint (slot)
variable {q : Plan} {j : Job} {x : Point} {orig pre m : Heap} {basis s : Slots}
variable {find : Resolver} {w : Worker} {ks : List Saved}

private theorem label (cmd : Rule q w.vars ctx k raw cold tail) (hit : w.fetch l = some cold)
    (step_ : cold.eval w.vars s m = some (.running ⟨k,t,b⟩)) :
    Passage find Packed.portable 1 (.go w ⟨l,s,m⟩ ks) (.go w ⟨k,t,b⟩ ks) := by
  cases cmd <;> refine .step (Mapping.localRow hit (by simp)) ?_ <;>
    simp only [advance,ordinary,C.Views.step,hit,Option.some_bind,step_,Option.getD_some] <;> exact .done

theorem jump (hit : w.fetch l = some (.jump k)) :
    Passage find Packed.portable 1 (.go w ⟨l,s,m⟩ ks) (.go w ⟨k,s,m⟩ ks) := by
  refine .step (Mapping.localRow hit (by simp)) ?_
  simp [advance,ordinary,C.Views.step,hit,Block.eval]
  exact .done

theorem path {trail : C.Views.Affine.Sequence find w l xs} (span : Span q trail ctx out)
    (entry : Work q w.vars j basis orig x pre out ctx s m) (gap : C.Views.Rectangle.disjoint j.src j.dst) (live : j.grid.bounds x) :
    ∃ t b, Work q w.vars j basis orig x pre out out t b ∧
      trail.run Packed.portable s m = ⟨cost trail,some (.more t b)⟩ ∧
      Passage find Packed.portable (cost trail) (.go w ⟨l,s,m⟩ ks) (.go w ⟨trail.last,t,b⟩ ks) := by
  induction span generalizing s m with
  | done => exact ⟨s,m,entry,rfl,.done⟩
  | skip _ ih =>
    obtain ⟨t,b,h,ran,seg⟩ := ih entry
    exact ⟨t,b,h,by simp [C.Views.Affine.Sequence.run,ran,C.Views.Mapping.Timed.next,cost],(jump (by assumption)).then_ seg⟩
  | keep cmd trail ih =>
    obtain ⟨t,b,hot,cold,h⟩ := row_ok entry (covers trail) gap live cmd
    obtain ⟨u,v,ok,ran,seg⟩ := ih h
    refine ⟨u,v,ok,?_,(label cmd (by assumption) cold).then_ seg⟩
    simp [C.Views.Affine.Sequence.run,C.Views.Affine.Action.run,hot,C.Views.Affine.next,C.Views.Mapping.Timed.bind,
      C.Views.Mapping.Timed.charge,ran,cost]

variable (c : Check find w q)
abbrev edit (j : Job) (orig : Heap) := effect q j orig c.out.edit
abbrev Mark (j : Job) (orig : Heap) (x : Point) (s : Slots) := Aligned q j orig x c.out.slots s

theorem more (b : Board q w.vars j basis s c.out) (heap : Holds q j orig m)
    (h : readWord s c.i = some x.row.toUInt64) (k : readWord s c.k = some x.col.toUInt64)
    (gap : C.Views.Rectangle.disjoint j.src j.dst) (live : j.grid.bounds x) :
    ∃ t, Board q w.vars j basis t c.out ∧ Holds q j orig (edit c j orig m x) ∧ Mark c j orig x t ∧
      c.route.body.run Packed.portable s m = ⟨cost c.route.body,some (.more t (edit c j orig m x))⟩ ∧
      Passage find Packed.portable (cost c.route.body) (.go w ⟨c.route.entry,s,m⟩ ks) (.go w ⟨c.route.header,t,edit c j orig m x⟩ ks) := by
  have at_ : Work q w.vars j basis orig x m c.out (Context.start c.i c.k) s m := ⟨b,heap,aligned h k,rfl⟩
  obtain ⟨u,v,⟨frame,hold,values,rfl⟩,out,seg⟩ := path (ks:=ks) c.code at_ gap live
  rw [c.labels.2.2.2.2.2] at seg
  exact ⟨u,frame,hold,values,out,seg⟩

theorem row_key (b : Board q w.vars j basis s c.out) (v : UInt64) :
    Board q w.vars j basis (slot s c.i v) c.out := b.write c.outer (by simp [c.row_])

theorem col_key (b : Board q w.vars j basis s c.out) (v : UInt64) :
    Board q w.vars j basis (slot s c.k v) c.out := b.write c.inner (by simp [c.next_])

theorem setup (b : Board q w.vars j basis s c.out) (x : Point) :
    ∃ t, q.setup w.vars s x = some t ∧ Board q w.vars j basis t c.out ∧
      readWord t c.i = some x.row.toUInt64 ∧ readWord t c.k = some x.col.toUInt64 := by
  have b1 := row_key c b x.row.toUInt64
  have b2 := col_key c b1 0
  have b3 := col_key c b2 x.col.toUInt64
  have i := bound c.outer b.size
  have k := bound c.inner b1.size
  have k' := bound c.inner b2.size
  refine ⟨_,?_,b3,by rw [other c.distinct.symm,other c.distinct.symm,written i],written k'⟩
  simp only [Plan.setup,Paint.storeSlot (key c.outer) i,Paint.storeSlot (key c.inner) k,
    Paint.storeSlot (key c.inner) k',Option.bind_eq_bind,Option.some_bind]

theorem slot_row (h : Mark c j orig x s) : readWord s c.i = some x.row.toUInt64 := by simpa using h _ _ c.row_
theorem slot_next (h : Mark c j orig x s) : readWord s c.k = some (x.col+1).toUInt64 := by simpa using h _ _ c.next_

end ViveProofs.Renderer.Views.Rectangle
