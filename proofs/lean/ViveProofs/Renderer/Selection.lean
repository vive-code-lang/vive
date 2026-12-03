-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.WorkerSelection

/-! Selection preserves every ordinary frame and every requested
    dispatch variant except an unused finite-FMA specialization. -/
namespace ViveProofs.Renderer.Selection
open Vive.Core Native
open Optimizer.Workers (WorkerVariant SelectedFrame Frame)

def Has (v : WorkerVariant) (w : WorkerPlan) := ∃ f ∈ w.bodies, f.variant = v

private theorem occurrence {α : Type} (variant : α → WorkerVariant) (v : WorkerVariant)
    (step : WorkerVariant → List α → Id (ForInStep (List α))) (vs : List WorkerVariant) (acc : List α)
    (hit : v ∈ vs ∨ ∃ x ∈ acc, variant x = v)
    (update : ∀ r a, ∃ b, step r a = .yield b ∧
      ((r = v ∨ ∃ x ∈ a, variant x = v) → ∃ x ∈ b, variant x = v)) :
    ∃ x ∈ (Id.run (forIn vs acc step)).reverse, variant x = v := by
  induction vs generalizing acc with
  | nil => simpa using hit
  | cons r tail ih =>
    obtain ⟨b,eq,add⟩ := update r acc
    rw [List.forIn_cons, eq]
    apply ih
    rcases hit with vs|acc
    · exact (List.mem_cons.mp vs).elim (fun e => .inr (add (.inl e.symm))) Or.inl
    · exact .inr (add (.inr acc))

private theorem keep (v : WorkerVariant) (ordinary : v ≠ .finite)
    (r : WorkerVariant) (a : List (SelectedFrame q stored)) (pick : SelectedFrame q stored)
    (picked : pick.variant = r) :
    ∃ b, (if r != .finite || pick.uses .finiteFma then ForInStep.yield (pick :: a) else .yield a) = .yield b ∧
      ((r = v ∨ ∃ x ∈ a, x.variant = v) → ∃ x ∈ b, x.variant = v) := by
  split
  · refine ⟨_,rfl,?_⟩
    rintro (eq | ⟨x,mem,same⟩)
    · exact ⟨_,List.mem_cons_self,picked.trans eq⟩
    · exact ⟨x,List.mem_cons_of_mem _ mem,same⟩
  · rename_i negative
    refine ⟨_,rfl,?_⟩
    rintro (eq | found)
    · have different : (r != WorkerVariant.finite) := by rw [eq]; cases v <;> first | rfl | contradiction
      simp [different] at negative
    · exact found

private theorem assignment (l : Lowering) :
    ∃ select : Frame → WorkerPlan, (l.planWorkers words prepared).workers = l.workerFrames.map select ∧
      ∀ f, (select f).proc = f.proc ∧ ∀ v ∈ f.variants, v ≠ .finite → Has v (select f) := by
  unfold Lowering.planWorkers Optimizer.Workers.select
  simp only [List.map_map]
  refine ⟨_,rfl,fun f => ⟨rfl,?_⟩⟩
  intro v hit ordinary
  unfold Has
  apply occurrence SelectedFrame.variant v _ f.variants [] (.inl hit)
  intro r a
  exact keep v ordinary r a _ rfl

/-- Every requested, non-finite dispatch variant for a frame contributes
    a body to this lowering's selected worker for that procedure. -/
theorem frame (l : Lowering) (member : f ∈ l.workerFrames) :
    ∃ w ∈ (l.planWorkers words prepared).workers, w.proc = f.proc ∧
      ∀ v ∈ f.variants, v ≠ .finite → Has v w := by
  obtain ⟨select,equation,point⟩ := assignment (words := words) (prepared := prepared) l
  rw [equation]
  exact ⟨select f,List.mem_map.mpr ⟨f,member,rfl⟩,point f⟩

/-- The fallback variant uses ordinary bounds, including when a fast
    range-specialized variant is selected alongside it. -/
theorem fallback (f : Frame) : WorkerVariant.ordinary ∈ f.variants ∨ WorkerVariant.checked ∈ f.variants := by
  unfold Frame.variants
  repeat' first | split | simp

theorem active {l : Lowering} (mem : w ∈ (l.planWorkers words prepared).workers) : Has .ordinary w ∨ Has .checked w := by
  obtain ⟨select,equation,point⟩ := assignment (words := words) (prepared := prepared) l
  rw [equation] at mem
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp mem
  have variants := (point f).2
  exact (fallback f).imp (fun h => variants _ h (by intro bad; contradiction))
    (fun h => variants _ h (by intro bad; contradiction))

theorem available {l : Lowering} (mem : w ∈ (l.planWorkers words prepared).workers) : w.bodies ≠ [] := by
  rcases active mem with ⟨f,hit,_⟩ | ⟨f,hit,_⟩ <;> exact List.ne_nil_of_mem hit

theorem procedure (l : Lowering) (member : f ∈ l.workerFrames) :
    ∃ w ∈ (l.planWorkers words prepared).workers, w.proc = f.proc ∧ (Has .ordinary w ∨ Has .checked w) := by
  obtain ⟨w,mem,owner,_⟩ := frame l member (words := words) (prepared := prepared)
  exact ⟨w,mem,owner,active mem⟩

theorem arity {l : Lowering} {w : WorkerPlan} (member : w ∈ (l.planWorkers words prepared).workers) :
    w.argumentCount = w.proc.decl.args.length := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp member
  rfl

end ViveProofs.Renderer.Selection
