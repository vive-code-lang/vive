-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.VectorSplice
import Vive.Core.Reference.Library.VectorInto.Journal

/-! Taking displaced residents can alternate between both ends and
    continue past exhaustion. At each prefix the caller can inspect,
    try to finish or close if the elements are disposable. -/
namespace ViveProofs.Libraries.Authored.SplicingVector
open Vive.Core Reference
open Library.VectorSplice
open Library.VectorInto (Cursor Event visit walk Partition)
variable {lib : Inventory files}

def method (back : Bool) := if back then "vector_splice_next_back" else "vector_splice_next"

structure Family (lib : Inventory files) (ty : Ty) where
  start : Worker lib "vector_splice" [ty] Catalog.VectorSplice.start
  take : (b : Bool) → Worker lib (method b) [ty] (Catalog.VectorSplice.endpoint b)
  count : Worker lib "vector_splice_len" [ty] Catalog.VectorSplice.count
  recover : Worker lib "vector_splice_finish_empty" [ty] Catalog.VectorSplice.recover

def certify (lib : Inventory files) (ty : Ty) : Result (Family lib ty) := do
  let start ← Worker.read lib _ [ty] _
  let take ← Worker.both fun b => Worker.read lib (method b) [ty] (Catalog.VectorSplice.endpoint b)
  let count ← Worker.read lib _ [ty] _
  let recover ← Worker.read lib _ [ty] _
  return ⟨start,take,count,recover⟩

abbrev Disposable (lib : Inventory files) (ty : Ty) := Worker lib "vector_splice_close" [ty] Catalog.VectorSplice.settle

def disposable (lib : Inventory files) (ty : Ty) : Result (Disposable lib ty) := Worker.read lib _ [ty] _

def atCursor (r : Request) (c : Cursor) : Request := {r with value:={r.value with removed:=c}}

def response (r : Request) (c : Cursor) (item : Option Value) : Library.Adapter.Call :=
  ⟨pair r.cap r.value,r.mem,r.policy,0,item.isSome,pair r.cap (atCursor r c).value item,r.mem⟩

namespace Family
variable (w : Family lib ty)

structure Choices (r : Request) : Prop where
  ready : Ready r.cap r.value
  fits : r.value.removed.pending.size < UInt64.size
  count : w.count.runs (observe .length r)
  finish : w.recover.runs (Library.VectorSplice.finish ⟨r,ready,fits⟩)
  close : ∀ d : Disposable lib ty, d.runs (Library.VectorSplice.close ⟨r,ready⟩)

def Session (r : Request) : List (Event Value) → Cursor → Prop
  | [],out => w.Choices r ∧ out = r.value.removed
  | (b,item)::rest,out => w.Choices r ∧ ∃ c, (w.take b).runs (response r c item) ∧ Session (atCursor r c) rest out

private theorem choices (r : Request) (ready : Ready r.cap r.value)
    (fit : r.value.removed.pending.size < UInt64.size) : w.Choices r :=
  ⟨ready,fit,w.count.executes r,w.recover.executes ⟨r,ready,fit⟩,fun d => d.executes ⟨r,ready⟩⟩

theorem visits (r : Request) (bs : List Bool) (ready : Ready r.cap r.value)
    (fit : r.value.removed.pending.size < UInt64.size) :
    let j := walk r.value.removed bs
    w.Session r j.events j.final := by
  induction bs generalizing r with
  | nil =>
    exact ⟨w.choices r ready fit,rfl⟩
  | cons b bs ih =>
    let next := (visit b r.value.removed).1
    have kept : next.kept=r.value.removed.kept := Library.VectorInto.visit_kept _ _
    have valid : Ready r.cap (atCursor r next).value := by
      refine ⟨ready.other,?_,?_⟩ <;> dsimp only [atCursor] <;> rw [kept]
      · exact ready.installed
      · exact ready.pending
    have smaller : next.pending.size < UInt64.size := by
      rw [Compaction.pending_size,Library.VectorInto.visit_length]
      rw [Compaction.pending_size] at fit
      omega
    exact ⟨w.choices r ready fit,
      next,(w.take b).executes r,ih (atCursor r next) valid smaller⟩

/-- Front replies, the unread interval and reversed back replies exactly
    reconstruct the displaced interval. Either physical route returns
    the requested replacement and recovers the donor's capacity. -/
theorem roundTrip (x : Input) (bs : List Bool) (ok : x.valid) (got : x.allocation.ok) :
    let r := x.session
    let j := walk r.value.removed bs
    let end_ := (atCursor r j.final).value
    w.start.runs (begin_ x) ∧ w.Session r j.events j.final ∧ Partition r.value.removed bs j ∧
      x.removed = j.front ++ j.final.unread ++ j.back.reverse ∧
      end_.result r.cap = x.wanted ∧ ∀ m, end_.free r.cap m = {m with held:=m.held-x.src.cap} := by
  intro r j end_
  obtain ⟨ready,displaced,wanted,free⟩ := x.prepared ok got
  have fit : r.value.removed.pending.size < UInt64.size := by
    rw [Compaction.pending_size,displaced,(x.lengths ok).2.1]
    exact Library.VectorSplice.Open.width_fits x
  have order : Partition r.value.removed bs j := Library.VectorInto.partition _ _
  refine ⟨w.start.executes x,w.visits r bs ready fit,order,displaced.symm.trans order.order,?_,free⟩
  dsimp only [end_,atCursor,Window.result]
  rw [order.kept]
  exact wanted

/-- Invalid bounds leave memory alone. On a reserve failure only the
    attempt count can change, and overflow does not make an attempt. -/
theorem refused (x : Input) (no : (begin_ x).ok=false) :
    w.start.runs (begin_ x) ∧ (begin_ x).out=x.args ∧
      (begin_ x).final={x.mem with attempts:=x.mem.attempts +
        (if x.valid ∧ Library.Collection.Capacity.next x.reserve (.reserve false) ≤ Library.Collection.Dense.limit
          then 1 else 0)} := by
  refine ⟨w.start.executes x,?_,?_⟩
  · change (if (begin_ x).ok then _ else x.args)=x.args
    simp [no]
  by_cases ok : x.valid
  · have denied : x.allocation.ok=false := by
      simpa only [begin_,decide_eq_true ok,Bool.true_and] using no
    simp only [begin_,if_pos ok,and_iff_right ok]
    exact (x.denied denied).2
  · simp [begin_,ok]

end Family
end ViveProofs.Libraries.Authored.SplicingVector
