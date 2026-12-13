-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.VectorDrain
import Vive.Core.Reference.Library.VectorInto.Journal

/-! Bind all the operations of a draining session to the same authored
library and type argument. The close and discard workers require disposable
elements. A caller can finish any empty drain, including one whose
elements require explicit settlement. -/
namespace ViveProofs.Libraries.Authored.DrainingVector
open Vive.Core Reference
open Library.VectorDrain
open Library.VectorInto (Cursor Request Event visit walk Partition)
open Library.Rearrange (Input)
variable {lib : Inventory files}

def method (back : Bool) := if back then "vector_drain_next_back" else "vector_drain_next"

structure Family (lib : Inventory files) (ty : Ty) where
  start : Worker lib "vector_drain" [ty] Catalog.VectorDrain.start
  take : (b : Bool) → Worker lib (method b) [ty] (Catalog.VectorDrain.endpoint b)
  count : Worker lib "vector_drain_len" [ty] Catalog.VectorDrain.count
  view : Worker lib "vector_drain_slice" [ty] Catalog.VectorDrain.view
  recover : Worker lib "vector_drain_finish_empty" [ty] Catalog.VectorDrain.recover

def certify (lib : Inventory files) (ty : Ty) : Result (Family lib ty) := do
  let start ← Worker.read lib _ [ty] _
  let take ← Worker.both fun b => Worker.read lib (method b) [ty] (Catalog.VectorDrain.endpoint b)
  let count ← Worker.read lib _ [ty] _
  let view ← Worker.read lib _ [ty] _
  let recover ← Worker.read lib _ [ty] _
  return ⟨start,take,count,view,recover⟩

abbrev Disposable (lib : Inventory files) (ty : Ty) := Worker lib "vector_drain_close" [ty] Catalog.VectorDrain.dispose

def disposable (lib : Inventory files) (ty : Ty) : Result (Disposable lib ty) := Worker.read lib _ [ty] _

abbrev Finalizer (lib : Inventory files) (ty : Ty) := Worker lib "vector_drain_discard" [ty] Catalog.VectorDrain.discard

def response (r : Request) (out : Cursor) (item : Option Value) : Library.Adapter.Call :=
  ⟨pair r.cap r.value,r.mem,r.policy,0,item.isSome,pair r.cap out item,r.mem⟩

def begun (x : Input) : Request := ⟨x.cap,cursor x,x.mem,x.policy⟩

namespace Family
variable (w : Family lib ty)

/-- At any prefix the caller may inspect or try to finish. The close and
discard workers are available for disposable elements. -/
structure Choices (r : Request) : Prop where
  fit : r.value.pending.size < 2^64
  count : w.count.runs (Library.VectorDrain.length r)
  borrow : w.view.runs (slice ⟨r,fit⟩)
  finish : w.recover.runs (Library.VectorDrain.finish ⟨r,fit⟩)
  close : ∀ d : Disposable lib ty, d.runs (Library.VectorDrain.close r)
  discard : ∀ d : Finalizer lib ty, d.runs (Library.VectorDrain.discardAll r)

def Session (r : Request) : List (Event Value) → Cursor → Prop
  | [],out => w.Choices r ∧ out = r.value
  | (b,x)::rest,out => w.Choices r ∧ ∃ c, (w.take b).runs (response r c x) ∧ Session {r with value := c} rest out

private theorem choices (r : Request) (fit : r.value.pending.size < 2^64) : w.Choices r :=
  ⟨fit,w.count.executes r,w.view.executes ⟨r,fit⟩,w.recover.executes ⟨r,fit⟩,
   fun d => d.executes r,fun d => d.executes r⟩

theorem visits (r : Request) (bs : List Bool) (fit : r.value.pending.size < 2^64) :
    let trace := walk r.value bs
    w.Session r trace.events trace.final := by
  induction bs generalizing r with
  | nil => exact ⟨w.choices r fit,rfl⟩
  | cons b bs ih =>
    let next := (visit b r.value).1
    have hi : next.pending.size < 2^64 := by
      rw [Compaction.pending_size,Library.VectorInto.visit_length]
      rw [Compaction.pending_size] at fit
      omega
    exact ⟨w.choices r fit,next,(w.take b).executes r,ih {r with value := next} hi⟩

theorem roundTrip (x : Input) (bs : List Bool) (valid : x.valid) :
    let j := walk (cursor x) bs
    w.start.runs (begin_ x) ∧ w.Session (begun x) j.events j.final ∧ Partition (cursor x) bs j ∧
      j.final.kept = (outside x).toArray ∧
      x.xs = x.xs.take x.first.toNat ++ j.front ++ j.final.unread ++ j.back.reverse ++ x.xs.drop x.stop.toNat ∧
      j.final.unread = ((selected x).drop j.front.length).take (x.stop.toNat-x.first.toNat-bs.length) := by
  intro j
  have span : (cursor x).unread = selected x := by simp [cursor]
  have width : (selected x).length = x.stop.toNat-x.first.toNat := Library.Rearrange.width _ valid.2
  have fit : (cursor x).pending.size < 2^64 := by
    rw [Compaction.pending_size,span,width]
    have h : x.stop.toNat < 2^64 := x.stop.toNat_lt
    omega
  have p : Partition (cursor x) bs j := Library.VectorInto.partition _ _
  refine ⟨w.start.executes x,w.visits _ _ fit,p,p.kept,?_,?_⟩
  · have order := p.order
    rw [span] at order
    have assembled : x.xs.take x.first.toNat ++ selected x ++ x.xs.drop x.stop.toNat = x.xs :=
      Library.Rearrange.divide x.xs valid.1
    rw [order] at assembled
    simpa only [List.append_assoc] using assembled.symm
  · simpa only [span,width] using Library.VectorInto.remaining_interval (cursor x) bs

end Family
end ViveProofs.Libraries.Authored.DrainingVector
