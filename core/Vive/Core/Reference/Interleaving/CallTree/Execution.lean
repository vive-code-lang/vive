-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Visit
import Vive.Core.Reference.Interleaving.CallTree.Flow

/-! Project a completed hosted run onto its invocation tree and
    the chronological effects on memory and provider state.
    Every edge has a concrete scheduler turn at the given tick. -/
namespace Vive.Core.Reference.Interleaving.CallTree

open Machine (Frame Continuation)
open ParallelReturn (resumeCaller)
open Scheduler (Activation Task World)
open Vive.Memory (Interleave)
variable {d : Hosted.Driver σ} {o : Observe α}

inductive Record (o : Observe α) (d : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) :
    Task → World → σ → List Nat → Task → World → σ → List α → Prop where
  | empty : Record o d p cfg policy admit t w h [] t w h []
  | step (actual : Hosted.step d p cfg policy tick (w,h) t (admit tick) = .ok (s,v,k))
      (mark : Edge o d p policy t w.memory h xs s v.memory k)
      (tail : Record o d p cfg policy admit s v k ticks u z after ys) :
    Record o d p cfg policy admit t w h (tick :: ticks) u z after (xs ++ ys)

theorem Record.ran (run : Record o d p cfg policy admit t w h ticks u v k xs) :
    Hosted.run d p cfg policy t (w,h) ticks admit = .ok (u,v,k) := by
  induction run with
  | empty => rfl
  | step actual _ _ ih => simpa only [Hosted.run,actual,bind,Except.bind] using ih

theorem record (o : Observe α) (run : Hosted.run d p cfg policy t (w,h) ticks admit = .ok (u,v,k)) :
    ∃ xs, Record o d p cfg policy admit t w h ticks u v k xs := by
  induction ticks generalizing t w h with
  | nil => cases run; exact ⟨_,.empty⟩
  | cons tick ts ih =>
    obtain ⟨⟨_,_,_⟩,first,more⟩ := Result.bind_ok run
    obtain ⟨_,mark⟩ := visit (o := o) first
    obtain ⟨_,rest⟩ := ih more
    exact ⟨_,.step first mark rest⟩

theorem Record.prefix_ (run : Record o d p cfg policy admit t w h ticks u v k xs) (tail : Forest o d p policy u ys ok slots) :
    Forest o d p policy t (xs++ys) ok slots ∧ Flow o d p policy w.memory h xs v.memory k := by
  induction run with
  | empty => exact ⟨tail,.nil⟩
  | step _ mark _ ih =>
    obtain ⟨tree,chain⟩ := ih tail
    rw [List.append_assoc]
    exact ⟨mark.before tree,(mark.flow tree).append chain⟩

theorem Record.completed {a : Activation} (entry : a.stack = [])
    (run : Record o d p cfg policy admit (.active a) w h ticks (.returned (.returned ok slots) grants banks) v k xs) :
    Eval o d p policy a.frame xs ok slots ∧ Flow o d p policy w.memory h xs v.memory k := by
  obtain ⟨tree,chain⟩ := run.prefix_ .done
  have here := tree.start
  rw [entry,List.append_nil] at here
  exact ⟨here.root,chain⟩

/-- Marking the actual run retains its exact returned frame, memory
    and host. No static typing, liveness or native ABI law is needed. -/
theorem executed {a : Activation} (entry : a.stack = []) (o : Observe α) :
    Hosted.run d p cfg policy (.active a) (w,h) ticks admit = .ok (.returned (.returned ok slots) grants banks,v,k) ↔
      ∃ xs, Record o d p cfg policy admit (.active a) w h ticks (.returned (.returned ok slots) grants banks) v k xs ∧
        Eval o d p policy a.frame xs ok slots ∧ Flow o d p policy w.memory h xs v.memory k := by
  constructor
  · intro run
    obtain ⟨xs,r⟩ := record o run
    exact ⟨xs,r,r.completed entry⟩
  · rintro ⟨_,r,_⟩; exact r.ran

end Vive.Core.Reference.Interleaving.CallTree
