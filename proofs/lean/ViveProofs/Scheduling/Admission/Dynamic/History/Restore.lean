-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Physical

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Scheduling (driven turn)
open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp stamp at_leaf child)


private theorem rebuilt (b : Bits) (i : Nat) (t : Task) :
    record i t (fun _ => b 0) (b.next (asked i t)) = b := by
  unfold record asked
  cases pick i t with
  | none => rfl
  | some a =>
    simp only [Option.any_some,Function.comp_apply]
    cases request a.frame
    · rfl
    · funext j; cases j <;> rfl

private theorem permit (run : Script d p cfg policy t s bits ticks u v rest) (fresh : ticks.Nodup) :
    ∃ f : Bits, ∀ g : Bits, (∀ i ∈ ticks, g i = f i) →
      ∃ log, RecordedAt d p cfg policy (timed g) t s ticks log u v ∧ bits = pack (proposals (timed g) ticks log) rest := by
  induction run with
  | nil => exact ⟨fun _ => true,fun _ _ => ⟨[],.nil,rfl⟩⟩
  | @cons i start t b mid x tail last z end_ step _ ih =>
    obtain ⟨unused,distinct⟩ := List.nodup_cons.mp fresh
    obtain ⟨after,done⟩ := ih distinct
    let f := fun j => if i = j then b 0 else after j
    refine ⟨f,fun g same => ?_⟩
    have head : timed g i = fun _ => b 0 := funext fun _ => by
      simpa [timed,f] using same i List.mem_cons_self
    have first_ : Hosted.step d p cfg policy i start t (timed g i) = .ok (mid,x) := by rwa [head]
    have yes : ∀ j ∈ tail, g j = after j := fun j mem => by
      have ne : i ≠ j := fun eq => unused (eq ▸ mem)
      simpa [f,ne] using same j (List.mem_cons_of_mem _ mem)
    obtain ⟨log,seen_,consumed⟩ := done _ yes
    refine ⟨_,.cons first_ seen_,?_⟩
    rw [proposals_cons,pack_append,←consumed,offered first_,head,rebuilt]

theorem recorded (run : Script d p cfg policy t s bits ticks u v rest) (fresh : ticks.Nodup) :
    ∃ f log, RecordedAt d p cfg policy (timed f) t s ticks log u v ∧ bits = pack (proposals (timed f) ticks log) rest := by
  obtain ⟨f,pick_⟩ := permit run fresh
  exact ⟨f,pick_ f (fun _ _ => rfl)⟩

end ViveProofs.Scheduling.Admission.Dynamic.History
