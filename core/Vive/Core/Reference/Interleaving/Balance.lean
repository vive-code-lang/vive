-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Hosted
import Vive.Core.Reference.Interleaving.Holdings
import Vive.Core.Reference.FrameOccupancy.Execution

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open Ownership (Asset Balance)
open FrameOccupancy

private theorem held_active (a : Activation) : held (.active a) = Ownership.assets a.frame a.stack :=
  funext fun asset => heldSlots_weight asset _ _

private theorem Began.machine {a : Activation} (input : Began source p names q args)
    (current : Current p policy q args a.frame a.stack) (funds : held (.active a) .capacity ≤ m.held)
    (ran : Machine.advance p policy a.frame a.stack m = .ok next) :
    Balance (held (.active a)) m (Ownership.remaining next) (Ownership.memory next) := by
  rw [held_active] at funds ⊢
  obtain ⟨_,_,resolved,⟨cert⟩⟩ := input.body
  exact cert.balance resolved input.valid current.typed funds Ownership.Accounted.closed (.ordinary (host := ()) ran)

private theorem Began.scheduled {a : Activation} (input : Began source p names q args)
    (before : Current p policy q args a.frame a.stack) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (change : Provider.Observed a.frame.proc.decl op a.frame.slots ok slots)
    (update : Update op a.frame.slots m slots after) (funded : held (.active a) .capacity ≤ m.held) :
    Balance (fun x => x.frame a.frame.slots) m (fun x => x.frame slots) after := by
  cases update with
  | cleanup effects =>
    apply effects.balance
    simp only [held,contents,heldSlots_weight] at funded
    omega
  | same plain =>
    obtain ⟨_,_,foundRoot,⟨cert⟩⟩ := input.body
    obtain ⟨_,_,_,seen,guard⟩ := cert.transfers foundRoot input.valid before.typed site
    apply Ownership.same
    intro asset
    cases change <;> try rfl
    case cleared => contradiction
    case viewed old extent | copied old extent =>
      symm
      apply asset.replace
      simp [old,extent]
    all_goals rw [asset.replace (v := some (.word _)) (by rw [Ownership.omitted asset (seen.slot _) guard]; simp)]

private theorem Action.balance (action : Action p policy m task next n) (safe : Control p names)
    (live : Forest source p names policy q args task) (funded : held task .capacity ≤ m.held) :
    Balance (held task) m (held next) n := by
  cases action with
  | same | denied => exact Ownership.same (fun _ => rfl)
  | @scheduled _ _ _ _ a _ _ _ _ site change update _ =>
    cases live with | active input before =>
      rw [held_active,held_active]
      exact (input.scheduled before site change update funded).extend (fun x => weight (fun k => x.frame k.caller.slots) a.stack)
  | @advance _ _ b run =>
    cases live with | active input before =>
      rw [held_active b]
      exact input.machine before funded run
  | stop run =>
    cases live with | active input before => exact input.machine before funded run
  | launch site lf rf =>
    cases live with | active input before =>
      refine ⟨Nat.le_refl _,fun a => ?_⟩
      have ready := splitHoldings a _ _ (validArms input safe before site lf rf)
      rw [joining,ready]
      simp only [held,contents,Machine.frame,heldSlots,Asset.entry]
      omega
  | joined =>
    cases live with | joining input prior site _ lf rf left right =>
      refine ⟨Nat.le_refl _,fun a => ?_⟩
      have ready := joinedHoldings (banks := #[]) a _ _ (validArms input safe prior site lf rf) left right
      rw [joining]
      simp only [held,contents,Interleaving.joined,suspend] at ready ⊢
      omega

private theorem Event.balance (step : Event driver p cfg policy t w host u v next) (safe : Control p names)
    (accounted : Accounted driver p bond)
    (live : Forest source p names policy q args t) (funded : total bond t host .capacity ≤ w.memory.held) :
    Balance (total bond t host) w.memory (total bond u next) v.memory := by
  induction step generalizing q args with
  | ordinary _ action =>
    have typed := action.balance safe live (by unfold total at funded; omega)
    exact ⟨typed.1,fun a => by have := typed.2 a; unfold total; omega⟩
  | wait r paused =>
    exact ⟨Nat.le_refl _,fun a => by simp only [total,accounted.wait _ r _ _ _ paused]⟩
  | call receipt =>
    cases live with | active input here => exact receipt.balance input here accounted
  | left _ ih =>
    cases live with | joining _ _ _ _ _ _ left _ =>
      exact extend_left (ih left (by simp only [total,joining] at *; omega))
  | right _ ih =>
    cases live with | joining _ _ _ _ _ _ _ right =>
      exact extend_right (ih right (by simp only [total,joining] at *; omega))

private theorem Forest.balance {w : World} (live : Forest source p names policy q args t) (safe : Control p names)
    (answers : Respondent p names driver) (accounted : Accounted driver p bond)
    (funds : total bond t host .capacity ≤ w.memory.held)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (next,v,after)) :
    Balance (total bond t host) w.memory (total bond next after) v.memory := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨Nat.le_refl _,fun _ => rfl⟩
  | cons tick tail ih =>
    obtain ⟨⟨_,_,_⟩,one,rest⟩ := Result.bind_ok ran
    obtain ⟨next,event⟩ := live.step safe answers one
    have accounted := event.balance safe accounted live funds
    exact accounted.trans (ih next (accounted.funded funds) rest)

private theorem held_start (proc : CheckedProc) (args : Slots) (a : Asset) :
    held (Execution.start proc args banks) a = a.frame args := a.entry proc args

/-- Every successful finite schedule accounts for incoming and created
    owners even while a sibling, caller, or provider holds them. -/
theorem balanced {c : Certificate source p name} {w : World} (typed : Composition.Inputs p.records c.proc.decl args)
    (answers : Respondent p c.frame.names driver) (accounted : Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (ran : run driver p cfg policy (Execution.start c.proc args banks) (w,host) ticks admit = .ok (t,v,next)) :
    Balance (fun a => a.frame args + bond host a) w.memory (total bond t next) v.memory := by
  have initial : total bond (Execution.start c.proc args banks) host = (fun a => a.frame args + bond host a) :=
    funext fun a => by rw [total,held_start]
  have input : Began source p c.frame.names c.proc args := ⟨⟨name,c.frame.root,c.resolved,⟨c.frame⟩⟩,c.ordinary,typed⟩
  rw [← initial]
  exact Forest.balance (.active input ⟨_,.root,.entry⟩) c.control answers accounted (by rwa [initial]) ran

end Vive.Core.Reference.Interleaving.Hosted
