-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.VectorInto
import Vive.Core.Reference.Library.VectorInto.Journal

/-! Bind all seven operations to the same authored library. A session
starts from a vector, observes the remaining interval at each prefix
and consumes elements in the order requested by its caller. -/
namespace ViveProofs.Libraries.Authored.ConsumingVector
open Vive.Core Reference
open Reference.Library.VectorInto
variable {lib : Inventory files}

def method (back : Bool) := if back then "vector_into_next_back" else "vector_into_next"

structure Family (lib : Inventory files) (ty : Ty) where
  start : Worker lib "vector_into_iter" [ty] Catalog.VectorInto.start
  take : (b : Bool) → Worker lib (method b) [ty] (Catalog.VectorInto.endpoint b)
  count : Worker lib "vector_into_len" [ty] Catalog.VectorInto.length
  view : Worker lib "vector_into_slice" [ty] Catalog.VectorInto.borrowed
  finish : Worker lib "vector_into_remaining" [ty] Catalog.VectorInto.recover
  free : Worker lib "vector_into_release_empty" [ty] Catalog.VectorInto.finalize

def certify (lib : Inventory files) (ty : Ty) : Result (Family lib ty) := do
  let start ← Worker.read lib _ [ty] _
  let take ← Worker.both fun b => Worker.read lib (method b) [ty] (Catalog.VectorInto.endpoint b)
  let count ← Worker.read lib _ [ty] _
  let view ← Worker.read lib _ [ty] _
  let finish ← Worker.read lib _ [ty] _
  let free ← Worker.read lib _ [ty] _
  return ⟨start,take,count,view,finish,free⟩

def response (r : Request) (out : Cursor) (item : Option Value) : Library.Adapter.Call :=
  ⟨pair r.cap r.value none,r.mem,r.policy,0,item.isSome,pair r.cap out item,r.mem⟩

namespace Family
variable (w : Family lib ty)

def Observations (r : Request) :=
  w.count.runs (Library.VectorInto.Query.length.call r) ∧
    ∃ bound : r.value.pending.size < 2^64, w.view.runs (slice ⟨r,bound⟩)

def Session (r : Request) : List (Event Value) → Cursor → Prop
  | [],out => w.Observations r ∧ out = r.value
  | (b,x)::rest,out => w.Observations r ∧ ∃ c, (w.take b).runs (response r c x) ∧
      Session {r with value := c} rest out

private theorem observe (r : Request) (fit : r.value.pending.size < 2^64) : w.Observations r :=
  ⟨w.count.executes r,fit,w.view.executes ⟨r,fit⟩⟩

theorem visits (r : Request) (choices : List Bool) (fit : r.value.pending.size < 2^64) :
    let trace := walk r.value choices
    w.Session r trace.events trace.final := by
  induction choices generalizing r with
  | nil => exact ⟨w.observe r fit,rfl⟩
  | cons b bs ih =>
    let next := (visit b r.value).1
    have hi : next.pending.size < 2^64 := by
      rw [Compaction.pending_size,visit_length]
      rw [Compaction.pending_size] at fit
      omega
    exact ⟨w.observe r fit,next,(w.take b).executes r,ih {r with value := next} hi⟩

def begun (r : Start) : Request := ⟨r.cap,.start r.value,r.mem,r.policy⟩

theorem roundTrip (r : Start) (choices : List Bool) (fit : r.value.size < 2^64) :
    let init := begun r
    let j := walk init.value choices
    w.start.runs (begin_ r) ∧ w.Session init j.events j.final ∧
      Partition init.value choices j ∧
      j.final.finish.toList = (r.value.toList.drop j.front.length).take (r.value.size-choices.length) ∧
      ∃ last : Consuming, last.val = {init with value := j.final} ∧
        w.finish.runs (remaining last.val) ∧ w.free.runs (Library.VectorInto.release last) := by
  intro init j
  have full : init.value.unread = r.value.toList := by simp [init,begun,Compaction.start]
  have size : init.value.pending.size < 2^64 := by simpa [full] using fit
  have part : Partition init.value choices j := partition init.value choices
  have empty : j.final.kept = #[] := part.kept
  have bound : j.final.pending.size < 2^64 := by
    rw [Compaction.pending_size,part.length]
    rw [Compaction.pending_size] at size
    omega
  let last : Consuming := ⟨{init with value := j.final},empty,bound⟩
  refine ⟨w.start.executes r,w.visits init choices size,part,?_,last,rfl,w.finish.executes _,w.free.executes _⟩
  have rest := remaining_interval init.value choices
  change j.final.unread = (init.value.unread.drop j.front.length).take (init.value.unread.length-choices.length) at rest
  simpa [Compaction.finish,Compaction.contents,empty,full] using rest

end Family
end ViveProofs.Libraries.Authored.ConsumingVector
