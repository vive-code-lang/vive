-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Parallel
import Vive.Core.Reference.Interleaving.Closed

namespace Vive.Core.Reference.Ownership.Arena
open Scheduler (Activation Task World)
open Interleaving

/-- One result for each selectable worker and each conditional launch
    decision. Joined and completed calls have a single successor. -/
def branches (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (state : World × σ) (t : Task) : List (Result (Task × World × σ)) :=
  match t with
  | .active a =>
    let yes := Hosted.select driver p cfg policy (fun _ => true) a state
    if (a.frame.proc.code[a.frame.pc]? matches some (.step .joinStart ..)) && !a.frame.proc.decl.body[a.frame.pc]!.totalFork then
      [yes, Hosted.select driver p cfg policy (fun _ => false) a state]
    else [yes]
  | .returned .. => [.ok (t,state)]
  | .joining a fork cut l r =>
    match l,r with
    | .returned (.fault ..) .., _ | _, .returned (.fault ..) ..
    | .returned (.returned ..) .., .returned (.returned ..) .. => [Hosted.step driver p cfg policy 0 state t]
    | _,_ =>
      let left := if l matches .returned .. then [] else
        (branches driver p cfg policy state l).map fun result => do
          let (child,w) ← result
          return (.joining a fork cut child r,w)
      let right := if r matches .returned .. then [] else
        (branches driver p cfg policy state r).map fun result => do
          let (child,w) ← result
          return (.joining a fork cut l child,w)
      left ++ right

theorem branches_all (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (state : World × σ) (t : Task) (tick : Nat) (admit : Activation → Bool) :
    Hosted.step driver p cfg policy tick state t admit ∈ branches driver p cfg policy state t := by
  induction t generalizing tick with
  | active a =>
    change Hosted.select driver p cfg policy admit a state ∈ _
    rw [branches]
    cases h : admit a <;> simp [Hosted.select,h] <;> split <;> simp_all <;> split <;> simp_all
  | returned => exact List.mem_cons_self
  | joining a fork cut l r il ir =>
    have left := il (tick/2)
    have right := ir (tick/2)
    rw [Hosted.step,Scheduler.visit.eq_def,branches.eq_def]
    cases l
    case' returned s _ _ => cases s
    all_goals
      cases r
      case' returned s _ _ => cases s
    all_goals dsimp only
    all_goals first | (rw [Hosted.step,Scheduler.visit.eq_def]; exact List.mem_cons_self) | skip
    all_goals simp only [Bool.false_eq_true,ite_false,ite_true]
    all_goals try split
    all_goals first
      | exact List.mem_append_left _ (List.mem_map.mpr ⟨_,left,rfl⟩)
      | exact List.mem_append_right _ (List.mem_map.mpr ⟨_,right,rfl⟩)

/-- All lengths, tick choices and launch decisions. Beyond the
    indicated depth the supplied terminal test always succeeds. -/
def All (tags : Tags) (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (post : Machine.Stop → World → σ → Bool) (fuel : Nat) (t : Task) (w : World × σ) :=
  ∀ ticks admit, Authorized tags driver p cfg policy admit t w ticks ∧
    ∃ last, Hosted.run driver p cfg policy t w ticks admit = .ok last ∧
      (fuel ≤ ticks.length → ∃ stop held banks, last.1 = .returned stop held banks ∧ post stop last.2.1 last.2.2)

private theorem complete {post : Machine.Stop → World → σ → Bool}
    (pass : post stop w host = true) : All tags driver p cfg policy post depth (.returned stop held banks) (w,host) := by
  intro ticks admit
  have done : Hosted.run driver p cfg policy (.returned stop held banks) (w,host) ticks admit =
      .ok (.returned stop held banks,w,host) ∧
      Authorized tags driver p cfg policy admit (.returned stop held banks) (w,host) ticks := by
    induction ticks with
    | nil => exact ⟨rfl,trivial⟩
    | cons _ _ ih => exact ⟨ih.1,trivial,fun _ _ eq => by cases eq; exact ih.2⟩
  exact ⟨done.2,_,done.1,fun _ => ⟨_,_,_,rfl,pass⟩⟩

private theorem extend {driver : Hosted.Driver σ} (here : Needs tags w.1.memory t)
    (next : ∀ v ∈ branches driver p cfg policy w t, ∃ x, v = .ok x ∧ All tags driver p cfg policy post n x.1 x.2) :
    All tags driver p cfg policy post (n+1) t w := by
  intro ticks admit
  cases ticks with
  | nil => exact ⟨trivial,_,rfl,by simp⟩
  | cons i rest =>
    obtain ⟨⟨step,world⟩,ran,after⟩ := next _ (branches_all driver p cfg policy w t i (admit i))
    obtain ⟨access,final,done,enough⟩ := after rest admit
    exact ⟨⟨here,fun _ _ hit => by cases ran.symm.trans hit; exact access⟩,final,
      by simpa [Hosted.run,ran,bind,Except.bind] using done,fun len => enough (by simpa using len)⟩

/-- Certify a finite instance by exploring every successor until each
    path returns. Running out of fuel cannot produce an All witness. -/
def explore (tags : Tags) (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (post : Machine.Stop → World → σ → Bool) (fuel : Nat) (t : Task) (w : World × σ) :
    Result (PLift (All tags driver p cfg policy post fuel t w)) :=
  match t with
  | .returned stop _ _ =>
    if pass : post stop w.1 w.2 then .ok ⟨complete pass⟩
    else .error "terminal condition did not hold"
  | t => do
    match fuel with
    | 0 => throw "unable to certify all branches within the supplied depth"
    | n+1 =>
      let here ← checkNeeds tags w.1.memory t
      let all ← Certification.all (P := fun v => ∃ x, v = .ok x ∧ All tags driver p cfg policy post n x.1 x.2)
        (fun v => do
          match v with
          | .error msg => throw msg
          | .ok x =>
            let more ← explore tags driver p cfg policy post n x.1 x.2
            return ⟨x,rfl,more.down⟩) (branches driver p cfg policy w t)
      return ⟨extend here.down all.down⟩

end Vive.Core.Reference.Ownership.Arena
