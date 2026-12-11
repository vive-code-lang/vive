-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Copies.Visit
import Vive.Core.Reference.Interleaving.Runnable.Certificate

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference

open Scheduler (Activation Task)
open Interleaving

private theorem same {d : Hosted.Driver σ} (eq : ∀ i ∈ ticks, f i = g i) :
    Hosted.run d p cfg pol t w ticks f = Hosted.run d p cfg pol t w ticks g := by
  induction ticks generalizing t w with
  | nil => rfl
  | cons tick ticks ih =>
    simp only [Hosted.run,eq tick List.mem_cons_self]
    congr 1; funext pair; obtain ⟨_,_⟩ := pair
    exact ih (fun i h => eq i (List.mem_cons_of_mem _ h))

theorem Located.entry (found : p.findProc? name = some q) :
    Located p (Runnable.boot q args mem).1 := by
  exact .active (Fault.entry found)

namespace Projection
variable (b : Projection copies original) {d : Hosted.Driver σ}

theorem boot (q : CheckedProc) : Runnable.boot (b.proc q) args mem = b.pair (Runnable.boot q args mem) := by
  simp only [Runnable.boot,Authority.boot,Scheduler.rootBanks,Runnable.grants,b.header,b.entry]
  rfl

abbrev choices (f : Nat → Activation → Bool) := fun tick a => f tick (b.leaf a)

/-- A copied scheduler can use the policy of the original
    activation, including the suspended caller's program state. -/
theorem erase (loc : Located copies t)
    (ran : Hosted.run (b.provider d) copies cfg pol t w ticks (b.choices f) = .ok (u,z)) :
    Hosted.run d original cfg pol (b.task t) w ticks f = .ok (b.task u,z) := by
  induction ticks generalizing t w with
  | nil => cases ran; rfl
  | cons tick ticks ih =>
    obtain ⟨⟨_,_⟩,one,more⟩ := Result.bind_ok ran
    obtain ⟨_,next_⟩ := b.step loc one
    rw [Hosted.run,next_ (f tick) (fun _ _ => rfl)]
    exact ih (loc.next one) more

/-- On a schedule with distinct timestamps any decisions in
    the copies can also be issued by the original host. One bit
    per turn suffices even with identical cloned worker frames. -/
theorem originalRun (loc : Located copies t) (fresh : ticks.Nodup)
    (ran : Hosted.run (b.provider d) copies cfg pol t w ticks g = .ok (u,z)) :
    ∃ bits : Nat → Bool, Hosted.run d original cfg pol (b.task t) w ticks (fun i _ => bits i) = .ok (b.task u,z) := by
  induction ticks generalizing t w with
  | nil => cases ran; exact ⟨fun _ => true,rfl⟩
  | cons tick ticks ih =>
    obtain ⟨⟨v,x⟩,one,more⟩ := Result.bind_ok ran
    obtain ⟨selection,step⟩ := b.step loc one
    obtain ⟨distinct,rest⟩ := List.nodup_cons.mp fresh
    obtain ⟨bits,tail⟩ := ih (loc.next one) rest more
    let votes := fun i => if i = tick then selection.any (g tick) else bits i
    have agree : ∀ i ∈ ticks, (fun _ : Activation => votes i) = fun _ => bits i := by
      intro i h
      have diff : i ≠ tick := fun eq => distinct (eq ▸ h)
      simp [votes,diff]
    refine ⟨votes,?_⟩
    rw [Hosted.run,step _ (fun a eq => by simp [votes,eq])]
    exact (same (f := fun i _ => votes i) (g := fun i _ => bits i) agree).trans tail

end Projection

end ViveProofs.Scheduling.Copies
