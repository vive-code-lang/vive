-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Native.Sequence

/-! The concrete sequential provider effects before and after the launch. Two allocation decisions initialize the token and counter. On second-allocation failure only the token needs cleanup. Both successful opening and closing leave every unrelated allocation intact. -/
namespace Vive.C.Sync.Native

open Atomic (Heap put)
open Scheduled (Note)
open Joined (Sends created cloned dropped loaded)
variable {h : Heap} {x : Keys}

def allocations (x : Keys) (t k : Bool) : Choices := [if t then some x.token else none,if k then some x.count else none]
def initial (x : Keys) (c : Joined.Config) (h : Heap) (seed : UInt64) := (x.pair c).scene h seed .entry
def terminal (x : Keys) (c : Joined.Config) (h : Heap) (seed : UInt64) := (x.pair c).scene h seed .done

theorem refusal (h : Heap) : Batch h (allocations x false keep) (notes x Recipe.denial) h := .next rfl rfl .done

private theorem create (h : Heap) (k : UInt64) : Sends h (created n (some k)) (put h k (some ⟨1,n⟩)) := rfl
private theorem failed (h : Heap) : Sends h (created n none) h := rfl

private theorem add (held : h k = some ⟨1,v⟩) : Sends h (cloned k) (put h k (some ⟨2,v⟩)) := by
  simp [Sends,Joined.query,cloned,Joined.ack,Atomic.Request.op,Atomic.Code.eval,Atomic.Op.expected,held,Atomic.increased]

private theorem sub (held : h k = some ⟨2,v⟩) : Sends h (dropped k) (put h k (some ⟨1,v⟩)) := by
  simp [Sends,Joined.query,dropped,Joined.ack,Atomic.Request.op,Atomic.Code.eval,Atomic.Op.expected,held,Atomic.decreased]

private theorem drop (held : h k = some ⟨1,v⟩) : Sends h (dropped k) (put h k none) := by
  simp [Sends,Joined.query,dropped,Joined.ack,Atomic.Request.op,Atomic.Code.eval,Atomic.Op.expected,held,Atomic.decreased]

theorem undo (unused : h x.token = none) : Batch h (allocations x true false) (notes x (Recipe.undo seed)) h := by
  change Batch h _ [created 0 (some x.token),created seed none,dropped x.token] h
  refine .next rfl (create h _) (.next rfl (failed _) (.next True.intro (drop (Joined.at_put _)) ?_))
  simp only [Joined.twice,Joined.erase unused]
  exact .done

theorem opened (diff : x.token ≠ x.count) :
    Batch h (allocations x true true) (notes x (Recipe.opening seed)) (initial x c h seed) := by
  change Batch h _ [created 0 (some x.token),created seed (some x.count),cloned x.token,cloned x.count] _
  refine .next rfl (create h _) (.next rfl (create _ _) ?_)
  refine .next True.intro (add (v := 0) (by simp [Joined.other diff])) ?_
  rw [Joined.prior _ diff]
  refine .next True.intro (add (Joined.at_put _)) ?_
  rw [Joined.twice]
  exact .done

structure Fresh (h : Heap) (x : Keys) : Prop where
  token : h x.token = none
  count : h x.count = none
  different : x.token ≠ x.count

theorem retired (free : Fresh h x) :
    Batch ((x.pair c).shape h 2 bit 2 value) [] (notes x Recipe.closing) h := by
  let a := put h x.token (some ⟨2,bit⟩)
  have empty : a x.count = none := by simp [a,Joined.other free.different.symm,free.count]
  change Batch (put a x.count (some ⟨2,value⟩)) [] [dropped x.count,dropped x.count,dropped x.token,dropped x.token] h
  refine .next True.intro (sub (Joined.at_put _)) ?_
  rw [Joined.twice]
  refine .next True.intro (drop (Joined.at_put _)) ?_
  rw [Joined.twice,Joined.erase empty]
  unfold a
  refine .next True.intro (sub (Joined.at_put _)) ?_
  rw [Joined.twice]
  refine .next True.intro (drop (Joined.at_put _)) ?_
  rw [Joined.twice,Joined.erase free.token]
  exact .done

theorem decline (free : Fresh h x) : Batch (initial x c h seed) [] (notes x Recipe.closing) h :=
  retired (c := c) (bit := 0) (value := seed) free

theorem finish (free : Fresh h x) : Batch (terminal x c h seed) [] (notes x (Recipe.after_ c)) h := by
  change Batch _ [] (loaded x.count c.final_ :: notes x Recipe.closing) h
  have held : terminal x c h seed x.count = some ⟨2,c.final_⟩ := Joined.at_put _
  have read_ : Sends (terminal x c h seed) (loaded x.count c.final_) (terminal x c h seed) := by
    simp [Sends,Joined.query,loaded,Joined.val,Atomic.Request.op,Atomic.Code.eval,Atomic.Op.expected,held,Atomic.post,Atomic.Access.writes?]
  exact .next True.intro read_ (retired (c := c) (bit := 1) (value := c.final_) free)

end Vive.C.Sync.Native
