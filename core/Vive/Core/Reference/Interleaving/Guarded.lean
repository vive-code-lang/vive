-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.ByteSteps

namespace Vive.Core.Reference.Interleaving.Hosted
open Scheduler (Activation Task World)
open FrameOccupancy

/-- A resumed frame regains the complete parent descriptor when its
    delegated formals return, including calls with several windows. -/
def Watch.carries (k : Watch rs) (post : Slots → Prop) (q : CheckedProc) (s : Slots) :
    List Machine.Continuation → Prop
  | [] => k.keeps q s ∧ ∀ out, k.returns q s out → post out
  | parent :: rest => k.keeps q s ∧ ∀ out, k.returns q s out →
    k.carries post parent.caller.proc (restoreArgs parent.caller.slots parent.args (restoreParents parent.parents out)) rest

theorem Watch.carries.current {k : Watch rs} (h : k.carries post q s stack) : k.keeps q s := by
  cases stack <;> exact h.1

theorem Watch.carries.next {k : Watch rs} (h : k.carries post q s stack)
    (resume : k.returns q s t) : k.carries post q t stack := by
  cases stack <;> exact ⟨resume.2,fun out before => h.2 out ⟨resume.1.trans before.1,before.2⟩⟩

theorem Watch.carries.stable {k : Watch rs} (h : k.carries post q s stack) (same : Stable q s t) :
    k.carries post q t stack :=
  h.next ⟨same.descriptors,same.keeps h.current⟩

inductive Shield (k : Watch rs) : (Slots → Prop) → Task → Prop where
  | active (here : k.carries post a.frame.proc a.frame.slots a.stack) : Shield k post (.active a)
  | done (valid : post slots) : Shield k post (.returned (.returned tag slots) held banks)
  | fork (left : Shield k lret l) (right : Shield k rret r)
      (join : ∀ xs ys, lret xs → rret ys →
        k.carries post a.frame.proc (restoreArgs (restoreArgs a.frame.slots site.left.slots xs) site.right.slots ys) a.stack) :
      Shield k post (.joining a site cut l r)

theorem startShield {p : Checked} {k : Watch p.records} (bound : input.size = q.decl.args.length)
    (ok : rights p q) (give : ∀ pos, offers p.records q input k.view.region pos → k.writable pos) :
    k.carries (k.returns q input) q (entrySlots q input) [] :=
  ⟨Watch.entry ok bound give,fun _ last => ⟨(SameSlots.entry bound).trans last.1,last.2⟩⟩

private def Watch.after (k : Watch rs) (post : Slots → Prop) (before : Memory) : Machine.Next → Prop
  | .next f stack mem => k.carries post f.proc f.slots stack ∧ k.guards before mem
  | .stop (.returned _ slots) mem => post slots ∧ k.guards before mem
  | .stop (.fault _) _ => True

private theorem Watch.machine {p : Checked} {k : Watch p.records} (authority : k.carries post f.proc f.slots stack)
    (body : Began source p names q args) (safe : Control p names) (grants : permissions p names)
    (here : Current p policy q args f stack) (valid : Interleaving.valid m k.view)
    (ran : Machine.advance p policy f stack m = .ok next) : k.after post m next := by
  have registered := stays safe body.registered here.choose_spec.1
  cases InstructionStep.observed ran with
  | fault => trivial
  | refused | jump => exact ⟨authority,Watch.refl valid⟩
  | ret =>
    cases stack with
    | nil => exact ⟨authority.2 _ ⟨SameSlots.refl,authority.1⟩,Watch.refl valid⟩
    | cons => exact ⟨authority.2 _ ⟨SameSlots.refl,authority.1⟩,Watch.refl valid⟩
  | op site raw =>
    obtain ⟨_,_,_,_,_,values⟩ := (body.frame here).1
    obtain ⟨backed,allowed,kept⟩ := Watch.ordinary grants registered site raw authority.current valid
      (fun _ _ live => values.typedSlot live)
    exact ⟨authority.next ⟨kept,allowed⟩,backed⟩
  | @call name _ _ _ _ _ _ _ child site prepared callee _ =>
    have found : p.findProc? _ = some _ := Checked.findProc?_eq _ _ ▸ callee
    have target : Machine.findProc p name = .ok child := by rw [Machine.findProc,found]
    have typed := body.prepare here site target prepared
    have child := has_rights grants (show Registered p names _ from ⟨_,((safe.body registered).calls site found).1,found⟩)
    have granted := Watch.delegated authority.current (callRights grants registered site target) prepared
    refine ⟨⟨Watch.entry child typed.arity granted,fun out after => ?_⟩,Watch.refl valid⟩
    exact authority.next (Watch.receive grants registered site target prepared authority.current
      ((SameSlots.entry typed.arity).trans after.1) (fun _ => after.2))

private theorem Watch.carries.rejoin {p : Checked} {k : Watch p.records} {arm : Parallel.Arm} {pc : Nat}
    (ready : k.carries post caller slots stack) (known : permissions p names)
    (here : Registered p names caller) (site : caller.code[pc]? = some (.step (.call arm.name ts arm.slots []) y n))
    (resolved : Machine.findProc p arm.name = .ok child) (done : k.returns child (gather slots arm) result) :
    k.carries post caller (restoreArgs (moveArgs slots arm.slots) arm.slots result) stack := by
  have entered : prepareCall slots arm.slots [] = .ok (some (gather slots arm,[])) := prepare_empty slots arm.slots
  have receipt := Watch.receive known here site resolved entered ready.current done.1 (fun _ => done.2)
  simp only [restoreParents,List.foldl_nil] at receipt
  exact ready.next receipt

private theorem Watch.fork {p : Checked} {k : Watch p.records} {a : Activation} (authority : k.carries post a.frame.proc a.frame.slots a.stack)
    (body : Began source p names q args) (safe : Control p names) (grants : permissions p names)
    (here : Current p policy q args a.frame a.stack) (site : Parallel.site a.frame.proc a.frame.pc = .ok gate)
    (left : Machine.findProc p gate.left.name = .ok l) (right : Machine.findProc p gate.right.name = .ok r) :
    Shield k post (.joining (suspend a gate) gate cut
      (.active {frame := Machine.frame l (gather a.frame.slots gate.left),held := lh,banks := lb})
      (.active {frame := Machine.frame r (gather a.frame.slots gate.right),held := rh,banks := rb})) := by
  obtain ⟨li,ri⟩ := body.dispatch safe here site left right
  have atGate := stays safe body.registered here.choose_spec.1
  obtain ⟨_,_,⟨_,ls⟩,⟨_,rs,_⟩⟩ := ParallelReturn.site_calls _ _ _ site
  have enter {c} {arm : Parallel.Arm} {pc : Nat} {ts yes no}
      (child : Began source p names c (gather a.frame.slots arm))
      (atPC : a.frame.proc.code[pc]? = some (.step (.call arm.name ts arm.slots []) yes no))
      (resolved : Machine.findProc p arm.name = .ok c) :
      k.carries (k.returns c (gather a.frame.slots arm)) c (entrySlots c (gather a.frame.slots arm)) [] :=
    startShield child.valid.arity (has_rights grants child.registered)
      (Watch.delegated authority.current (callRights grants atGate atPC resolved) (prepare_empty _ _))
  refine .fork (lret := k.returns l (gather a.frame.slots gate.left))
    (rret := k.returns r (gather a.frame.slots gate.right)) (.active (enter li ls left)) (.active (enter ri rs right)) ?_
  intro xs ys first last
  let s := a.frame.slots
  let after := restoreArgs (moveArgs s gate.left.slots) gate.left.slots xs
  have same : gather after gate.right = gather s gate.right := by
    unfold gather
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i member
    have unchanged := (ParallelReturn.sibling_captures gate s xs ys).1 i member
    simp only [CallInventory.value_eq_join,after,unchanged]
  change k.carries post a.frame.proc (restoreArgs (restoreArgs (moveArgs s _) _ xs) _ ys) a.stack
  rw [ParallelReturn.joined_slots]
  have middle := authority.rejoin (arm := gate.left) grants atGate ls left first
  change k.returns r (gather s gate.right) ys at last
  rw [← same] at last
  exact middle.rejoin (arm := gate.right) grants atGate rs right last

theorem Action.guards {p : Checked} {k : Watch p.records} (action : Action p policy m task next n) (safe : Control p names)
    (grants : permissions p names) (live : Forest source p names policy q args task)
    (ready : Shield k post task) (valid : Interleaving.valid m k.view) :
    Shield k post next ∧ k.guards m n := by
  cases action with
  | same => exact ⟨ready,Watch.refl valid⟩
  | denied => cases ready with | active now => exact ⟨.active now,Watch.refl valid⟩
  | scheduled site change update _ =>
    cases live with | active input here =>
      cases ready with | active now =>
        have known := stays safe input.registered here.choose_spec.1
        refine ⟨.active (now.stable (scheduled_kept grants known site change)),?_⟩
        unfold Watch.guards Interleaving.valid
        rw [update.backing.1,update.backing.2]
        exact ⟨valid,fun _ _ => rfl⟩
  | advance run =>
    cases live with | active input here =>
      cases ready with | active now =>
        obtain ⟨kept,frame⟩ := Watch.machine now input safe grants here valid run
        exact ⟨.active kept,frame⟩
  | stop run =>
    cases live with | active input here =>
      cases ready with | active now =>
        obtain ⟨kept,frame⟩ := Watch.machine now input safe grants here valid run
        exact ⟨.done kept,frame⟩
  | launch site lf rf =>
    cases live with | active input here =>
      cases ready with | active now =>
        exact ⟨Watch.fork now input safe grants here site lf rf,Watch.refl valid⟩
  | joined =>
    cases ready with | fork left right resumes =>
      cases left with | done l =>
        cases right with | done r =>
          exact ⟨.active (resumes _ _ l r),Watch.refl valid⟩

end Vive.Core.Reference.Interleaving.Hosted
