-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Workers

namespace Vive.Core.Reference.OctetLifetime
open Interleaving
open Hosted (SameSlots Action Event)
open Scheduler (Task Activation)
open Counts
variable {p : Checked} {t u : Task} {a : Activation} {q : CheckedProc} {args s out : Slots}

def Running (p : Checked) (post : Slots → Prop) (base : Counts) (t : Task) (m : Memory) :=
  ∃ held, Tree p post t held ∧ Inventory base m held

theorem Running.activated (session : Session p post base a.frame a.stack m) : Running p post base (.active a) m := by
  obtain ⟨held,frame,inv⟩ := session
  exact ⟨held,.active frame,inv⟩

theorem Running.current (active : Running p post base (.active a) m) : Session p post base a.frame a.stack m := by
  obtain ⟨held,worker,inv⟩ := active
  cases worker with
  | active now => exact ⟨held,now,inv⟩

theorem Running.done (active : Running p post base (.returned (.returned tag slots) held rows) m) :
    post slots ∧ Inventory base m empty := by
  obtain ⟨_,worker,inv⟩ := active
  cases worker with
  | done completed => exact ⟨completed,inv⟩

private theorem exchange (l r u : Counts) : add l (add r u) = add r (add l u) := by rw [←assoc,swap l,assoc]

theorem Running.focus (task : Running p post base t m) (at_ : Hosted.focus path t = some a) :
    ∃ exit spare, Session p exit (add base spare) a.frame a.stack m := by
  induction path generalizing t base post with
  | nil =>
    cases t <;> cases at_
    exact ⟨_,empty,task.current⟩
  | cons bit tail ih =>
    obtain ⟨_,workers,inv⟩ := task
    cases workers <;> try (cases bit <;> contradiction)
    case fork l r resume =>
      cases bit
      · obtain ⟨exit,_,state⟩ := ih ⟨_,l,inv.focus⟩ at_
        rw [assoc] at state
        exact ⟨exit,_,state⟩
      · rw [exchange] at inv
        obtain ⟨exit,_,state⟩ := ih ⟨_,r,inv.focus⟩ at_
        rw [assoc] at state
        exact ⟨exit,_,state⟩

private theorem staticRefusal (h : Provider.canRefuse op) : staticStep op := by
  cases Provider.mayDeny h <;> rfl

private theorem noChange (h : Provider.Observed d op s ok slots) : staticStep op := by cases h <;> rfl

private theorem keepsScheduled (same : stable p q live (.step op y n))
    (update : Provider.Observed q.decl op s ok out) : Same q live s out := by
  intro i member
  have yes := List.all_eq_true.mp same i member
  apply Schedule.scheduled_kept (p := p) (y := y) (n := n) _ update
  cases update <;> exact yes

private theorem processed (plan : Covers p) (current : Running p post base t m)
    (action : Action p policy m t u n) : Running p post base u n := by
  cases action with
  | same => exact current
  | advance run => exact .activated (current.current.machine plan run)
  | stop run =>
    obtain ⟨ret,inv⟩ := current.current.machine plan run
    exact ⟨empty,.done ret,inv⟩
  | launch site lf rf =>
    obtain ⟨credit,here,inv⟩ := current.current
    exact ⟨credit,here.fork plan site lf rf,inv⟩
  | joined =>
    obtain ⟨_,tree,inv⟩ := current
    cases tree with
    | fork l r resume =>
      cases l with
      | done xs =>
        cases r with
        | done ys =>
          rw [empty_add,empty_add] at inv
          exact ⟨_,.active (resume _ _ _ _ xs ys),inv⟩
  | denied site auth =>
    obtain ⟨credit,state,inv⟩ := current.current
    have edge := (steady (staticRefusal auth) (state.1.body.edge site false)).1
    exact ⟨credit,.active (state.keep rfl edge (fun _ _ => rfl)),inv⟩
  | scheduled site observed update _ =>
    obtain ⟨credit,state,inv⟩ := current.current
    obtain ⟨edge,keep⟩ := steady (noChange observed) (state.1.body.edge site _)
    obtain ⟨bytes,marks⟩ := update.backing
    exact ⟨credit,.active (state.keep observed.size edge (keepsScheduled keep observed)),
      inv.preserve (.ofRegions bytes marks)⟩

theorem Running.event (plan : Covers p) (current : Running p post base t w.memory)
    (event : Event driver p cfg policy t w host u z next) : Running p post base u z.memory := by
  induction event generalizing base post with
  | ordinary _ action => exact processed plan current action
  | wait => exact current
  | @call _ _ _ _ _ req receipt =>
    have shape := plan.body (Hosted.found req.found)
    have out := Response.ofContract shape req.native req.typed.arity receipt.contract
    exact .activated (current.current.response req.site req.found req.prepared out)
  | left _ ih =>
    obtain ⟨_,workers,inv⟩ := current
    cases workers with
    | fork left right resume =>
      obtain ⟨_,after,kept⟩ := ih ⟨_,left,inv.focus⟩
      exact ⟨_,.fork after right resume,kept.join⟩
  | right _ ih =>
    obtain ⟨_,workers,inv⟩ := current
    cases workers with
    | fork left right resume =>
      rw [exchange] at inv
      obtain ⟨_,after,kept⟩ := ih ⟨_,right,inv.focus⟩
      have count := kept.join
      rw [exchange] at count
      exact ⟨_,.fork left after resume,count⟩

end Vive.Core.Reference.OctetLifetime
