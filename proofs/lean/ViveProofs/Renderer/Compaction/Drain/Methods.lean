-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Product
import Vive.C.Compaction.Drain.Close
import ViveProofs.Renderer.Compaction.Into

/-! The external descriptor holds two nested records in C. Its cursor
leaf and the Core compaction value describe the same physical interval. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive Core Core.Reference Reference.Library
open VectorInto (Request Sized)
open Compiler.Rendered.Compaction.Drain (Image)
open C.Compaction.Drain (resident Delivers Reads Recovered Retained Publishes destroyed)
open C.Compaction.Into (dst full positionAt advanced)
abbrev Token := C.Compaction.Cursor Value
abbrev State := C.Compaction.State Value

variable (im : Image g l name) {c : Token} {s : State} {layout : C.Compaction.Layout}

def Yield (im : Image g l name) (move : Adapter.Call) (c d : Token) (item : Option Value) :=
  move.ok = item.isSome ∧ move.runs g im.input.proc 4 ∧
    ∀ s : State, s resident = some (.cursor c) →
      Delivers im.worker im.lookup s item.isSome d (item.map C.Compaction.Local.item <|> s dst)

theorem take (kind : im.input.kind = .pop back) (r : Request) (model : c.Models r.cap r.value) (fit : layout.Fits r.cap) :
    let (next,v) := VectorInto.visit back r.value
    ∃ d : Token, d.Models r.cap next ∧ d.storage.base = c.storage.base ∧ d.storage.data = c.storage.data ∧
      Yield im (VectorDrain.pop back r) c d v ∧
      (∀ x, v = some x → layout.Access r.cap (positionAt c back) ∧ c.storage.data (positionAt c back) = some x) := by
  have target := im.implements kind
  have src := VectorInto.Query.Certificate.executes (p:=g) (im.body kind).down r
  cases h : VectorInto.pop back r.value with
  | none =>
    simp only [VectorInto.visit,h]
    have eq : c.read = c.storage.len := by simpa [Into.empty _ h] using model.len_eq.symm
    exact ⟨c,model,rfl,rfl,⟨by simp [VectorDrain.pop,VectorInto.visit,h],src,fun _ arg => C.Compaction.Drain.exhausted target.down arg eq⟩,by simp⟩
  | some pair =>
    obtain ⟨x,v⟩ := pair
    simp only [VectorInto.visit,h]
    obtain ⟨lt,cell,valid⟩ := Into.projected model h
    have access : layout.Access r.cap (positionAt c back) := by
      have := model.order
      apply fit.access
      unfold positionAt; split <;> omega
    refine ⟨advanced c back,valid,?_,?_,⟨by simp [VectorDrain.pop,VectorInto.visit,h],src,?_⟩,?_⟩
    · cases back <;> rfl
    · cases back <;> rfl
    · exact fun _ arg => C.Compaction.Drain.delivers target.down arg lt model.room cell
    · intro y e; cases e; exact ⟨access,cell⟩

theorem length (kind : im.input.kind = .count) (r : Request) (model : c.Models r.cap r.value) (arg : s resident = some (.cursor c)) :
    (VectorDrain.length r).runs g im.input.proc 4 ∧ Reads im.worker im.lookup s 4 (.word r.value.pending.size.toUInt64) := by
  rw [← model.unread]
  exact ⟨(im.body kind).down.executes r,_,(im.implements kind).down.length arg,C.Compaction.Into.reported_places s c⟩

def Projection (layout : C.Compaction.Layout) (r : Request) (c : Token) :=
  (full c).len = r.value.unread.length ∧ ((full c).first = none ↔ r.value.unread = []) ∧
    ∀ i x, r.value.unread[i]? = some x → (full c).first = some ⟨c.storage,c.read⟩ ∧
      c.storage.data (c.read+i) = some x ∧ layout.Access r.cap (c.read+i)

theorem slice (kind : im.input.kind = .view) (r : Request) (model : c.Models r.cap r.value)
    (fit : layout.Fits r.cap) (arg : s resident = some (.cursor c)) :
    (VectorDrain.slice r).runs g im.input.proc 4 ∧ Reads im.worker im.lookup s 4 (.view (full c)) ∧
      Projection layout r c := by
  have held := C.Compaction.Into.borrowed_places s c
  exact ⟨(im.body kind).down.executes r,
    ⟨_,(im.implements kind).down.view arg model.order.2.1,held.1,held.2.1⟩,C.Compaction.Into.view_window model fit⟩

theorem survivors {cur : C.Compaction.Cursor α} (model : cur.Models cap logical) : cur.finish.Models cap logical.kept :=
  ⟨model.cap_eq,model.kept_eq,by have := model.order; change cur.kept ≤ cur.storage.cap; have := model.room; omega,model.front⟩

def Settlement (im : Image g l name) (r : Sized) (c : Token) (s : State) :=
  (VectorDrain.finish r).runs g im.input.proc 5 ∧
    if r.val.value.pending.size = 0 then
      Recovered im.worker im.lookup s c.finish ∧ c.finish.Models r.val.cap r.val.value.kept
    else Retained im.worker im.lookup s

theorem finish (kind : im.input.kind = .finish) (r : Sized) (model : c.Models r.val.cap r.val.value)
    (arg : s resident = some (.cursor c)) : Settlement im r c s := by
  have target := im.implements kind
  have eq : c.count = r.val.value.pending.size := model.unread
  refine ⟨(im.body kind).down.executes r,?_⟩
  split
  · rename_i no
    have := model.order
    unfold C.Compaction.Cursor.count at eq
    exact ⟨C.Compaction.Drain.complete target.down arg model (by omega),survivors model⟩
  · rename_i some_
    exact C.Compaction.Drain.retained target.down arg (eq.symm ▸ some_) (eq.symm ▸ r.property)

def Disposal (im : Image g l name) (kind : im.input.kind = .close) (r : Request) (c : Token) (s : State) :=
  let n := 12+7*r.value.unread.length
  let drop := (im.implements kind).release.callee.symbol
  (VectorDrain.close r).runs g im.input.proc n ∧
    Publishes im.worker im.lookup im.worker.entry s c.finish n (destroyed drop r.value.unread) ∧
      c.finish.Models r.cap r.value.kept

theorem close (kind : im.input.kind = .close) (r : Request) (model : c.Models r.cap r.value) (arg : s resident = some (.cursor c)) :
    Disposal im kind r c s :=
  ⟨(im.body kind).executes r,(im.implements kind).body.complete model arg,survivors model⟩

def Discard (im : Image g l name) (kind : im.input.kind = .discard) (r : Request) (c : Token) (s : State) :=
  let f := im.implements kind
  let n := 15+7*r.value.unread.length
  (VectorDrain.discardAll r).runs g im.input.proc n ∧
    ∃ post, im.worker.Completes im.lookup im.worker.entry s ⟨true,post,n,
      destroyed f.release.callee.symbol r.value.unread ++ [.destroyBuffer f.symbol c.finish]⟩

theorem discard (kind : im.input.kind = .discard) (r : Request) (model : c.Models r.cap r.value)
    (arg : s resident = some (.cursor c)) : Discard im kind r c s :=
  ⟨(im.body kind).executes r,(im.implements kind).body.complete model arg⟩

end ViveProofs.Renderer.Compaction.Drain
