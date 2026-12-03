-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Action
import ViveProofs.Concurrency.Interference.Reduction

namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference
open Confluence (Thread Job thread job)
open Vive.Compiler.Correspondence
open Scheduler (Task World)

theorem phase_job (t : Task) : phase (job t) = Scheduling.phase t := by
  induction t using Scheduling.forms <;> rfl

theorem turn_job (i : Nat) (l r : Task) : turn i (job l) (job r) = Scheduling.turn i l r := by
  simp only [turn,phase_job]

private theorem settled {l r : Task} (wait : ∀ side, Scheduling.turn tick l r ≠ .child side)
    (ok : Clean (job l) ∧ Clean (job r)) (ran : Scheduler.step p cfg policy tick w (.joining a site cut l r) = .ok (u,z)) :
    Move f tick (job (.joining a site cut l r)) w.memory (job u) z.memory := by
  induction l using Scheduling.forms <;> induction r using Scheduling.forms
  all_goals first
    | exact (wait _ rfl).elim
    | exact False.elim ok.1
    | exact False.elim ok.2
    | obtain ⟨_,_,finish⟩ := Result.bind_ok ran; cases finish; exact .collect

def Projects (p : Checked) (cfg : Vive.Runtime.Service.RunOptions) (policy : RunPolicy) (w : World) : Task → Prop
  | .active a => ∀ {u z}, Scheduler.active p cfg policy a w = .ok (u,z) → advance p cfg policy (thread a) w.memory = .ok (job u,z.memory)
  | .returned .. => True
  | .joining _ _ _ l r => Projects p cfg policy w l ∧ Projects p cfg policy w r

theorem projects (valid : ∀ a ∈ leaves (job t), supports a) : Projects p cfg policy w t := by
  induction t with
  | active => exact fun ran => active (valid _ List.mem_cons_self) ran
  | returned => trivial
  | joining _ _ _ _ _ il ir =>
    exact ⟨il (fun f hit => valid f (List.mem_append_left _ hit)),ir (fun f hit => valid f (List.mem_append_right _ hit))⟩

theorem projectWith (live : Scheduling.phase t = .live) (clean : Clean (job t))
    (valid : Projects p cfg policy w t)
    (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    Move (advance p cfg policy) tick (job t) w.memory (job u) z.memory := by
  induction t generalizing tick u with
  | active a => exact .act (valid ran)
  | returned stop _ _ => cases stop <;> contradiction
  | joining a site c l r il ir =>
    cases h : Scheduling.turn tick l r with
    | child side =>
      cases side
      · obtain ⟨child,rfl,step⟩ := Routing.moved ⟨a,site,c,.left,r⟩ h ran
        exact .left ((turn_job ..).trans h)
          (il (Confluence.childLeft h) clean.1 valid.1 step)
      · obtain ⟨child,rfl,step⟩ := Routing.moved ⟨a,site,c,.right,l⟩ h ran
        exact .right ((turn_job ..).trans h)
          (ir (Confluence.childRight h) clean.2 valid.2 step)
    | collect | propagate => exact settled (fun _ => by rw [h]; simp) clean ran

theorem project (live : Scheduling.phase t = .live) (clean : Clean (job t))
    (valid : ∀ a ∈ leaves (job t), supports a)
    (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    Move (advance p cfg policy) tick (job t) w.memory (job u) z.memory :=
  projectWith live clean (projects valid) ran

end ViveProofs.Concurrency.Interference
