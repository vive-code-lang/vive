-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Confluence.Bytes
import ViveProofs.Concurrency.Confluence.Graph

/-! # Confluence of a Reference fork/join computation

    Given one completed schedule of frame-local instructions and byte
    stores, all schedules need the same number of turns to return the
    same frame. For compatible stores they also produce the same final
    memory. Progress supplies a successful transition at each requested
    tick. The comparison fixes launch policy and branch inputs. -/
namespace ViveProofs.Concurrency.Confluence
open Vive.Core Reference Interleaving

def Compatible (writes : List Field) := ∀ x ∈ writes, ∀ y ∈ writes, x.compatible y

instance (writes) : Decidable (Compatible writes) := by unfold Compatible; infer_instance

private theorem Compatible.mono (c : Compatible xs) (smaller : ys ⊆ xs) : Compatible ys :=
  fun x hx y hy => c x (smaller hx) y (smaller hy)

theorem Compatible.perm (same : xs.Perm ys) (ok : Compatible ys) (m : Memory) :
    perform xs m = perform ys m := by
  induction same generalizing m with
  | nil => rfl
  | cons x _ ih => exact ih (ok.mono (fun _ h => List.mem_cons_of_mem x h)) (x.apply m)
  | swap x y rest =>
    have eq := Field.commute (ok x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self)) m
    simp only [perform,List.foldl_cons,eq]
  | trans a b ia ib => exact (ia (ok.mono (fun _ h => b.mem_iff.mp h)) m).trans (ib ok m)

theorem Converges.identical (c : Converges p cfg policy (job t) k ok slots history)
    (compatible : Compatible (fields history)) (ready : Runnable.Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (budget : k ≤ ticks.length) :
    ∃ hs bs z, Schedule.run p cfg policy t w ticks = .ok (.returned (.returned ok slots) hs bs,z) ∧
      z.memory = perform (fields history) w.memory := by
  obtain ⟨hs,bs,z,ran,perm,mem⟩ := c.run ready budget
  exact ⟨hs,bs,z,ran,mem.trans (compatible.perm (perm.filterMap Thread.write) w.memory)⟩

theorem Witness.run (c : Witness p cfg policy (job t))
    (compatible : Compatible (fields c.history)) (ready : Runnable.Throughout p cfg policy Hosted.closed t w () (fun _ _ => true))
    (budget : c.horizon ≤ ticks.length) :
    ∃ hs bs z, Schedule.run p cfg policy t w ticks = .ok (.returned (.returned c.ok c.slots) hs bs,z) ∧
      z.memory = perform (fields c.history) w.memory := by
  exact c.completion.identical compatible ready budget

/-- The actual stock runner can use any sufficient fuel after completion
    has been witnessed under another scheduling order. -/
theorem Witness.execute (c : Witness p cfg policy (job (Runnable.boot q args m).1))
    (compatible : Compatible (fields c.history))
    (ready : Runnable.Progress p cfg policy q args m Hosted.closed () (fun _ _ => true)) (budget : c.horizon ≤ fuel) :
    ∃ out, Scheduler.execute p q args (Runnable.grants q) cfg policy fuel m = .ok out ∧
      out.stop = .returned c.ok c.slots ∧ out.memory = perform (fields c.history) m := by
  obtain ⟨hs,bs,z,run,mem⟩ := c.run (ticks := List.range fuel) compatible ready (by simpa using budget)
  exact ⟨_,Schedule.executed_iff.mpr ⟨_,_,_,_,run,rfl⟩,rfl,mem⟩

/-- Expose the exact minimum number of turns. Below it, any successful
    schedule is still running. Once it is reached, progress and the
    comparison give an ordinary return for every tick list. -/
theorem independent (first : Schedule.run p cfg policy t w xs = .ok (.returned (.returned ok slots) hs bs,last))
    (eligible : (frames p cfg policy t w xs).all Thread.eligible)
    (compatible : Compatible (fields (frames p cfg policy t w xs)))
    (ready : Runnable.Throughout p cfg policy Hosted.closed t w () (fun _ _ => true)) :
    let k := elapsed p cfg policy t w xs
    ∀ ticks,
      (∀ {s held banks v}, Schedule.run p cfg policy t w ticks = .ok (.returned s held banks,v) → k ≤ ticks.length) ∧
      (k ≤ ticks.length → ∃ held banks v, Schedule.run p cfg policy t w ticks = .ok (.returned (.returned ok slots) held banks,v) ∧
        v.memory = last.memory) := by
  have common := converges first eligible
  have start := ((project (List.all_eq_true.mp eligible) first).2.performs (List.all_eq_true.mp eligible)).symm
  refine fun ticks => ⟨fun ran => common.duration ran,fun h => ?_⟩
  obtain ⟨_,_,_,ran,mem⟩ := common.identical compatible ready h
  exact ⟨_,_,_,ran,mem.trans start⟩

end ViveProofs.Concurrency.Confluence
