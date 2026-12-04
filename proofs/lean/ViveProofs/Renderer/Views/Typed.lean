-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Workers
import ViveProofs.Renderer.Views.Active

/-! A typed mixed worker is defined for every fuel budget. Its return
    matches the status, live positions and entire byte heap. A live C
    activation at the fuel limit corresponds to Reference exhausting
    its instruction fuel. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open FrameOccupancy.Composition (Inputs)
open C.Views (Worker)
variable {m : Memory} {s : Slots} {c : C.Views.Slots}

def OutcomeFor (store : Memory → Slots → C.Views.Slots → Prop) (p : Checked) (q : CheckedProc) (m : Memory) (rights : Interleaving.Addresses)
    (ran : Result (Machine.Stop × Memory)) : C.Views.Status → Prop
  | .undefined => False
  | .running _ => ran = .error "value execution exhausted its instruction fuel"
  | .returned ok values heap => ∃ slots after, ran = .ok (.returned ok slots,after) ∧
      Typed.Parameters p.records q.decl (q.decl.liveOnExit ok) slots ∧
      heap = after.regions ∧ store after slots values ∧ Interleaving.Confined rights m after

abbrev OutcomeAt (homes : Locations) (p : Checked) (q : CheckedProc) (w : Worker) :=
  OutcomeFor (fun m s c => Storage w.vars.length m s c homes) p q
abbrev Outcome := OutcomeAt none

theorem Outcome.extend (h : Outcome p q w after tail source target) (start : Interleaving.Confined rights m after)
    (sub : ∀ r i, tail r i → rights r i) : Outcome p q w m rights source target := by
  cases target <;> try exact h
  obtain ⟨s,f,run,outputs,heap,storage,writes⟩ := h
  exact ⟨s,f,run,outputs,heap,storage,start.trans (writes.weaken sub)⟩

theorem matching (fit : ViewC.Fits q w) (typed : Vive.Core.Typing.WellTyped p root notes)
    (control : Typed.Dispatch p root notes) (here : Typed.Active p root notes policy q start pc s)
    (h : Storage w.vars.length m s c) (fuel : Nat) :
    Outcome p q w m (footprint w.vars c) (Machine.exec p policy fuel ⟨q,pc,s⟩ [] m) (C.Views.run w fuel ⟨C.label pc,c,m.regions⟩) := by
  induction fuel generalizing pc s c m with
  | zero => rfl
  | succ k ih =>
    obtain ⟨next,go,active⟩ := progress (m := m) fit typed control here
    have match_ := corresponding fit h go
    rw [Machine.exec,go,C.Views.run]
    cases next with
    | stop result final =>
      cases result with
      | fault => contradiction
      | returned ok out =>
        obtain ⟨rfl,rfl,step⟩ := match_
        rw [step]
        exact ⟨_,_,rfl,active,rfl,h,.refl⟩
    | next frame stack final =>
      cases frame
      obtain ⟨rfl,rfl,d,step,state,edit⟩ := match_
      rw [step]
      exact (ih active state).extend edit.bytes edit.permits

theorem validated (im : ViewC.Image graph name symbol unit) (typed : Vive.Core.Typing.WellTyped graph name notes)
    (inputs : Inputs graph.records im.proc.decl s) (h : Storage im.definition.worker.params.length m s c) (fuel : Nat) :
    Outcome graph im.proc im.definition.worker m (footprint im.definition.worker.params c)
      (Machine.exec graph policy fuel (Machine.frame im.proc s) [] m)
      (C.Views.runWorker im.definition.text fuel c m.regions) := by
  have init := h.inherit.enter im.fits.entry.2.2.2.1
  rw [←List.length_append] at init
  simp only [C.Views.runWorker,im.definition.parsed,C.Views.initial,im.fits.entry.1]
  have match_ := matching (policy := policy) im.fits typed (dispatch im) (.enter typed (.enter im.found) inputs) init fuel
  exact match_.extend .refl (fun _ _ hit => inheritedFootprint (initialFootprint h.inherit.size hit))

end ViveProofs.Renderer.Views
