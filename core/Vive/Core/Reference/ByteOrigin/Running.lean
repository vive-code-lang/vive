-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Signals

namespace Vive.Core.Reference.ByteOrigin
open Scheduler (Task Activation)
open Interleaving
open Hosted (SameSlots Visits Action Event)
open OctetLifetime (Counts Inventory)
open OctetLifetime.Counts (add empty empty_add swap assoc)
variable {p : Checked} {t u : Task} {a : Activation} {q : CheckedProc} {args : Slots}

def Running [Measure] (p : Checked) (outside : Counts) (post : Slots → Prop) (base : Counts) (t : Task) (m : Memory) :=
  ∃ held, Tree p outside post t held ∧ Inventory base m held

theorem Running.activated [Measure] (session : Session p outside post base a.frame a.stack m) :
    Running p outside post base (.active a) m := by
  obtain ⟨held,frame,inv⟩ := session
  exact ⟨held,.active frame,inv⟩

theorem Running.current [Measure] (active : Running p outside post base (.active a) m) :
    Session p outside post base a.frame a.stack m := by
  obtain ⟨held,worker,inv⟩ := active
  cases worker with
  | active now => exact ⟨held,now,inv⟩

theorem Running.done [Measure] (active : Running p outside post base (.returned (.returned tag slots) held rows) m) :
    post slots ∧ Inventory base m empty := by
  obtain ⟨_,worker,inv⟩ := active
  cases worker with
  | done completed => exact ⟨completed,inv⟩

private theorem exchange (l r u : Counts) : add l (add r u) = add r (add l u) := by rw [←assoc,swap l,assoc]

private theorem current (ok : Visits source p names policy q args (.active a)) : Typed p a.frame := by
  cases ok with
  | active here =>
    obtain ⟨_,_,_,_,_,facts⟩ := here.site.typed
    exact fun _ _ at_ => facts.typedSlot at_

private theorem processed [Measure] (plan : Plan p) (now : Running p outside post base t m)
    (action : Action p policy m t u n) (checked : Visits src p names policy q args t) : Running p outside post base u n := by
  cases action with
  | same => exact now
  | advance run => exact .activated (now.current.machine plan (current checked) run)
  | stop run =>
    obtain ⟨ret,inv⟩ := now.current.machine plan (current checked) run
    exact ⟨empty,.done ret,inv⟩
  | launch site lf rf =>
    obtain ⟨credit,here,inv⟩ := now.current
    exact ⟨credit,here.fork plan (current checked) site lf rf,inv⟩
  | joined =>
    obtain ⟨_,tree,inv⟩ := now
    cases tree with
    | fork l r resume =>
      cases l with
      | done xs =>
        cases r with
        | done ys =>
          rw [empty_add,empty_add] at inv
          exact ⟨_,.active (resume _ _ _ _ xs ys),inv⟩
  | denied site auth =>
    obtain ⟨credit,state,inv⟩ := now.current
    exact ⟨credit,.active (state.signal (current checked) site (.denied (Provider.mayDeny auth))),inv⟩
  | scheduled site observed update _ =>
    obtain ⟨credit,state,inv⟩ := now.current
    obtain ⟨bytes,marks⟩ := update.backing
    exact ⟨credit,.active (state.signal (current checked) site (.actual observed)),inv.preserve (.ofRegions bytes marks)⟩

theorem Running.event [Measure] (plan : Plan p) (now : Running p outside post base t w.memory)
    (event : Event driver p cfg policy t w host u z next) (visits : Visits src p names policy q args t) :
    Running p outside post base u z.memory := by
  induction event generalizing outside base post q args with
  | ordinary _ action => exact processed plan now action visits
  | wait => exact now
  | @call _ _ _ _ _ req receipt =>
    have out := plan.answer (Hosted.found req.found) req.native req.typed.arity receipt.contract
    exact .activated (now.current.response (ByteOrigin.current visits) req.site req.found req.prepared out)
  | left _ ih =>
    cases visits with | joining _ _ _ _ x _ =>
      obtain ⟨_,workers,inv⟩ := now
      cases workers with
      | fork left right resume =>
        obtain ⟨_,after,kept⟩ := ih ⟨_,left,inv.focus⟩ x
        exact ⟨_,.fork after right resume,kept.join⟩
  | right _ ih =>
    cases visits with | joining _ _ _ _ _ y =>
      obtain ⟨_,workers,inv⟩ := now
      cases workers with
      | fork left right resume =>
        rw [exchange] at inv
        obtain ⟨_,after,kept⟩ := ih ⟨_,right,inv.focus⟩ y
        have count := kept.join
        rw [exchange] at count
        exact ⟨_,.fork left after resume,count⟩

private theorem siblings (h : Inventory (add outside other) m (add l (add r parent))) :
    Inventory (add (add parent outside) (add other r)) m l := by
  refine ⟨h.packed,?_⟩
  rw [h.accounts]
  funext i k; unfold add; omega

theorem Running.focus [Measure] (task : Running p outside post (add outside other) t m)
    (at_ : Hosted.focus path t = some a) : ∃ pool extra exit, Session p pool exit (add pool extra) a.frame a.stack m := by
  induction path generalizing outside t other post with
  | nil =>
    cases t <;> cases at_
    exact ⟨_,_,_,task.current⟩
  | cons bit tail ih =>
    obtain ⟨_,workers,inv⟩ := task
    cases workers <;> try (cases bit <;> contradiction)
    case fork l r resume =>
      cases bit
      · exact ih ⟨_,l,siblings inv⟩ at_
      · rw [exchange] at inv
        exact ih ⟨_,r,siblings inv⟩ at_

def Seen (p : Checked) (t : Task) := ∀ path a, Hosted.focus path t = some a → Typed p a.frame

theorem typed (visits : Visits src p names policy q args t) : Seen p t := by
  intro path a at_
  induction path generalizing q args t with
  | nil => cases t <;> cases at_; exact current visits
  | cons bit tail ih =>
    cases visits <;> cases bit <;> try contradiction
    all_goals first | exact ih (by assumption) at_

end Vive.Core.Reference.ByteOrigin
