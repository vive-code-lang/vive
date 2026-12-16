-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locality.Grants
import Vive.Core.Reference.Interleaving.Serial

namespace ViveProofs.Concurrency.Locality
open Vive.Core Reference Interleaving Machine FrameOccupancy
open Vive.Core.Reference.Locality

variable {p : Checked} {q : CheckedProc} {policy : RunPolicy} {args : Slots}

private theorem transfer (step : advance p policy f ks m = .ok (.next g ls n))
    (ok : supports p) (member : f.proc ∈ p.procs) (bound : Within b f.proc f.slots)
    (stored : Hosted.Stored p f.proc f.slots) :
    Replays (b false) (b true) (fun a z => advance p policy f ks a = .ok (.next g ls z)) m n := by
  cases ks <;> cases InstructionStep.observed step
  case nil.op hit raw | cons.op hit raw =>
    have rule := (site ok member hit).runs
    obtain ⟨effect,replay⟩ := operation rule bound stored raw
    refine ⟨effect,fun a h => ?_⟩
    obtain ⟨z,entered,change,eq⟩ := replay a h
    exact ⟨z,advance_of_runOp hit entered,change,eq⟩
  case nil.call hit prep found ordinary | cons.call hit prep found ordinary =>
    exact .same (fun _ _ => advance_call hit prep (by simp [findProc,Checked.findProc?_eq,found]) ordinary)
  all_goals apply Replays.same; intro a _; simp_all [advance,pure,Except.pure,bind,Except.bind]

private theorem execute (cert : Composition.Certificate src p name hosted)
    (found : p.findProc? name = some q) (inputs : Composition.Inputs p.records q.decl args) (ok : supports p)
    (path : Current p policy q (entrySlots q args) f ks)
    (live : Provider.Current p policy (Composition.Supply p.records) q (entrySlots q args) f ks)
    (ran : exec p policy fuel f ks m = .ok (.returned tag out,n)) :
    Replays (footprint q args false) (footprint q args true)
      (fun a z => exec p policy fuel f ks a = .ok (.returned tag out,z)) m n := by
  have member : q ∈ p.procs := List.mem_of_find?_eq_some (Checked.findProc?_eq _ _ ▸ found)
  induction fuel generalizing f ks m with
  | zero => contradiction
  | succ fuel ih =>
    obtain ⟨next,step,rest⟩ := Result.bind_ok ran
    cases next with
    | stop o result =>
      cases rest
      cases ks <;> cases InstructionStep.observed step
      rename_i hit
      exact .same (fun _ _ => by simp [exec,advance,hit,pure,Except.pure,bind,Except.bind])
    | next g ls mid =>
      obtain ⟨_,_,_,_,vals⟩ := Composition.suppliedCurrent cert found inputs live
      have action := transfer step ok (path.choose_spec.1.inProgram member) (current ok path member)
        (fun _ _ v => vals.typedSlot v)
      have moved : Provider.Step p policy Provider.closed f ks m () (.next g ls mid) () := .ordinary step
      have nextPath := moved.valid (fun _ _ _ _ _ _ _ _ _ _ h => h.elim) live
      apply action.bind (ih (advance_valid path step) nextPath rest)
      intro start middle after first suffix
      rw [exec,first]
      exact suffix

def Returned (p : Checked) (policy : RunPolicy) (q : CheckedProc) (args : Slots)
    (fuel : Nat) (tag : Bool) (out : Slots) (m n : Memory) :=
  exec p policy fuel (frame q args) [] m = .ok (.returned tag out,n)

/-- Repeating an ordinary serial call with the same readable bytes
    preserves its result, all returned slots and the visible writes. -/
theorem replay (cert : Composition.Certificate src p name hosted)
    (found : p.findProc? name = some q) (inputs : Composition.Inputs p.records q.decl args)
    (ok : supports p) (ran : Returned p policy q args fuel tag out m n) :
    Replays (footprint q args false) (footprint q args true) (Returned p policy q args fuel tag out) m n :=
  execute cert found inputs ok ⟨_,.root,.entry⟩ ⟨_,.root,.entry⟩ ran

/-- If neither caller can edit bytes visible to the other, swapping
    them preserves both replies and the entire final memory. -/
theorem exchange (cert : Composition.Certificate src p name hosted)
    (found : p.findProc? name = some q) (inputs : Composition.Inputs p.records q.decl args)
    (ok : supports p) (cert' : Composition.Certificate src' p' name' hosted')
    (found' : p'.findProc? name' = some q') (inputs' : Composition.Inputs p'.records q'.decl args')
    (ok' : supports p') (left : apart (footprint q args false) (footprint q' args' true))
    (right : apart (footprint q' args' false) (footprint q args true)) :
    (∃ t, Returned p policy q args fuel tag out m t ∧ Returned p' pol q' args' k flag val t n) ↔
    (∃ t, Returned p' pol q' args' k flag val m t ∧ Returned p policy q args fuel tag out t n) := by
  constructor
  · rintro ⟨_,a,b⟩
    exact (replay cert found inputs ok a).exchange (replay cert' found' inputs' ok' b) included included left right
  · rintro ⟨_,b,a⟩
    exact (replay cert' found' inputs' ok' b).exchange (replay cert found inputs ok a) included included right left

end ViveProofs.Concurrency.Locality
