-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Boundary
import ViveProofs.Renderer.Ordered.Front
import ViveProofs.Renderer.Motion.Batch

/-! Private cached-word updates preserve the source counter, bound
    and lap facts. The actual zero initializer or final increment
    then establishes the invariant for the following condition. -/
namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar Vive.C.Scalar.Ordered
open Renderer.Motion (Ready Hidden get cell Same)
open Vive.C.Scalar.Motion (sources Need Batch)
variable {a : Address} {view : Scoped.View} {keys : List Place} {n d : Need}
variable {s t : Store} {c : Clock} {x y len : UInt64} {i : Nat} {op : Boundary}

def Waiting (op : Boundary) (c : Clock) (a : Address) (s : Store) :=
  match op with
  | .reset => Started c a s
  | .tick => Timed (c.mark .advanced) a s

private theorem state_slots (same : Same a s t c.cells) : Same a s t c.state := by
  obtain ⟨idx,rest⟩ := List.forall_mem_cons.mp same
  obtain ⟨_,rest⟩ := List.forall_mem_cons.mp rest
  obtain ⟨total,end_⟩ := List.forall_mem_cons.mp rest
  exact List.forall_mem_cons.mpr ⟨total,List.forall_mem_cons.mpr ⟨idx,end_⟩⟩

private theorem wait_ (prev : Waiting op c a s) (same : Same a s t c.cells) : Waiting op c a t := by
  cases op with
  | reset =>
    obtain ⟨x,y,n,h⟩ := prev
    exact ⟨x,y,n,h.keep (state_slots same)⟩
  | tick => exact steady prev same

theorem Seed.enter (start : Seed c a s x y len) (init : s (a c.lap) = some (cell 0)) :
    Pace c .test a s x y len 0 := by
  refine ⟨start.count,Nat.zero_le _,fun impossible => (impossible rfl).elim,init,start.laps,?_,start.limit⟩
  simpa [value,at_] using start.index

theorem Pace.next (old : Pace c .advanced a s x y len i) (same : Same a s t c.state)
    (lap : t (a c.lap) = some (cell (i.toUInt64+1))) : Pace c .test a t x y len (i+1) := by
  obtain ⟨total,rest⟩ := List.forall_mem_cons.mp same
  obtain ⟨idx,limit⟩ := List.forall_mem_cons.mp rest
  have inc : (i+1).toUInt64 = i.toUInt64+1 := UInt64.ofNat_add i 1
  exact ⟨old.count,old.inside (by decide),fun impossible => (impossible rfl).elim,
    by rwa [inc],total.trans old.laps,idx.trans old.index,(Motion.expression limit).trans old.limit⟩

private theorem reset (reserved : Motion.Reserved s (a c.lap)) (k : Continuation) :
    c.reset.exec a k (State.enter [] s) = k (State.enter [] (put s (a c.lap) (cell 0))) := by
  obtain ⟨_,here⟩ := reserved
  change ((State.enter [] s).write a (.outer c.lap) (0 : UInt64).toNat).bind k = _
  rw [Motion.wrote here]
  rfl

private theorem following (old : Waiting op c a s) (apart : ApartFrom a c.lap c.state)
    (reserved : Motion.Reserved s (a c.lap)) :
    ∃ v, let t := put s (a c.lap) (cell v)
      Timed (c.mark .test) a t ∧ ∀ k, (op.code c).exec a k (State.enter [] s) = k (State.enter [] t) := by
  cases op with
  | reset =>
    obtain ⟨x,y,n,start⟩ := old
    refine ⟨0,⟨x,y,n,0,?_⟩,reset reserved⟩
    exact (start.keep (detached apart)).enter (by simp [put])
  | tick =>
    obtain ⟨x,y,n,i,pace⟩ := old
    refine ⟨i.toUInt64+1,⟨x,y,n,i+1,?_⟩,Motion.increased pace.lap 1⟩
    exact pace.next (detached apart) (by simp [put])

theorem boundary (ok : BatchSafe c keys view.inner d ops) (wordBatch : Batch keys view.inner d n ops)
    (hidden : Hidden view keys) (prev : Waiting op c view.inner s) (live : Ready keys n view.inner s) :
    ∃ t, view.cut t = view.cut s ∧ Ready keys d view.inner t ∧ Timed (c.mark .test) view.inner t ∧
      ∀ k, execute view.inner (ops ++ [op.code c]) k (State.enter [] s) = k (State.enter [] t) := by
  obtain ⟨key,distinct,frames⟩ := ok
  obtain ⟨clock,clean⟩ := List.forall_mem_append.mp distinct
  obtain ⟨t,same,held,run⟩ := Motion.sequence wordBatch hidden live
  have ran : (Fragment.mk [] ops "").exec view.inner s = some ⟨"",t⟩ := run _
  have time := wait_ prev (fun _ hp => Peeling.preserved (frames _ hp) ran)
  obtain ⟨v,opened,exec⟩ := following time clock (held.1 _ key)
  refine ⟨_,(Scoped.hidden _ _ (hidden _ key)).trans same,update held clean v,opened,?_⟩
  intro k
  rw [execute_append]
  exact (run _).trans (exec k)

end ViveProofs.Renderer.Ordered
