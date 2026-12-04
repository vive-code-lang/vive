-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Select

/-! Once a slot has been obtained, connecting both neighbors and
    filling the slot succeed. The published directory records
    either the next free link or the new high-water mark. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Install
open Stages
def touch (s : Code.Image) (n : Scalar) (b : Bool) (v : Scalar) :=
  if n=0 then ready (if b then {s with back:=v} else {s with front:=v}) else Code.redirect s n b v
def set (s : Code.Image) (n : Scalar) (b : Bool) (v : Scalar) : Work Code.Image :=
  .branch (.cmp .eq n 0) avoid (Code.write s n b v)
def joinLeft (m : Code.Image) (p n : Scalar) := Stages.step (touch m p false n) fun s => set s n true p
def joinRight (m : Code.Image) (n q : Scalar) := Stages.step (set m n false q) fun s => touch s q true n
def merge (d : Select.Choice) (p q : Scalar) :=
  Stages.step (joinLeft d.image p d.node) fun l =>
  Stages.step (joinRight l d.node q) fun r =>
  Stages.step (Code.occupy r d.node) fun full => ready {full with top:=d.high,free:=d.spare}
variable {x : Context} {s : Code.Image} {a : Arena}
theorem touch_eq (h : Frame x s a) (pos : evaluate x.input n=p) (val : evaluate x.input v=q)
    (fit : a.endPoint p) (b : Bool) : Frame.path x (touch s n b v) (a.connectEnd p b q) := by
  unfold touch; split
  · rename_i h'
    have z : p=0 := by rw [←pos,h']; rfl
    rw [Arena.connectEnd,if_pos z]
    cases b
    · exact supplied ⟨h.rows,h.ptr,val,h.back,h.top,h.free⟩
    · exact supplied ⟨h.rows,h.ptr,h.front,val,h.top,h.free⟩
  · exact h.redirect pos val fit b
theorem set_eq (h : Frame x s a) (pos : evaluate x.input n=p) (val : evaluate x.input v=q)
    (fit : a.Fits p) (b : Bool) : Frame.path x (set s n b v) (a.connectEnd p b q) := by
  apply false_ (by rw [Context.isZero,pos]; exact decide_eq_false fit.valid.1)
  rw [Arena.connectEnd,if_neg fit.valid.1]
  exact h.write pos val fit b
theorem left_eq (h : Frame x s a) (pos : evaluate x.input p=l) (val : evaluate x.input n=i)
    (left : a.endPoint l) (fit : a.Fits i) : Frame.path x (joinLeft s p n) (a.connect l i) :=
  (touch_eq h pos val left false).then_ (fun _ u => set_eq u val pos (fit.same (Arena.link_count ..)) true)
theorem right_eq (h : Frame x s a) (pos : evaluate x.input n=i) (val : evaluate x.input q=k)
    (fit : a.Fits i) (right : a.endPoint k) : Frame.path x (joinRight s n q) (a.connect i k) :=
  (set_eq h pos val fit false).then_ (fun _ u => touch_eq u val pos (Arena.endpoint_same right (Arena.link_count ..)) true)
theorem fill {source : Owned} (plan : Select.approves x source d) (granted : source.available) (eq : source.items=l++r)
    (left : evaluate x.input p=last l) (right : evaluate x.input q=first r) :
    Frame.path x (merge d p q) (source.prepared.placed l r x.incoming) := by
  let t := source.prepared
  have enough := Owned.access source granted
  have fit := t.fits enough
  have free := t.vacant enough
  have live := t.managed.active.chain
  rw [show t.items=l++r from eq] at live
  obtain ⟨lo,hi⟩ := (Arena.join _ _).mp live
  obtain ⟨_,table,_,id,top,spare⟩ := plan
  apply (left_eq table left id (Arena.tailFits lo) fit).then_
  intro m bound
  let a := t.arena.connect (last l) t.handle
  have size : a.links.size=t.arena.links.size := Arena.link_size ..
  apply (right_eq bound id right (fit.same size) (Arena.endpoint_same (Arena.headFits hi) size)).then_
  intro next ok
  have place : (a.connect t.handle (first r)).rows[slot t.handle]?=some none := by
    simp only [a,Arena.rows_]; exact free.empty
  exact (ok.occupy id fit.valid.1 place).then_ (fun _ loaded => supplied (loaded.directory top spare))
end Install
end Linked

end Vive.Core.Reference.Library.Collection
