-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Step
import ViveProofs.Renderer.Views.Typed

/-! The entire worker group matches the selected machine in lockstep.
    A completed invocation publishes every required slot, and its
    writes are confined to the initial mutable parameters. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Interleaving (Addresses Confined)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {unit : C.TranslationUnit} {cfg : Fields p root} {im : Image p root sym unit cfg}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

theorem executionWith (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s c)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) (fuel : Nat) :
    Outcome p im.proc im.definition.worker initial scope (ViveProofs.Optimization.BitDemand.exec cfg.read p policy fuel ⟨f.proc,pc,s⟩ ks m)
      (C.Views.Program.execute (C.Views.Program.resolve unit.definitions) fuel f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  induction fuel generalizing f pc start s c ks ls m with
  | zero => rfl
  | succ n ih =>
    obtain ⟨out,source,rel⟩ := selectedStep typed cur stack edits
    rw [ViveProofs.Optimization.BitDemand.exec,source,C.Views.Program.execute]
    generalize C.Views.Program.advance (C.Views.Program.resolve unit.definitions) f.worker ⟨C.label pc,c,m.regions⟩ ls = next at rel ⊢
    cases rel with
    | next next stack edits => exact ih next stack edits
    | done returned held edit => exact ⟨_,_,rfl,returned,rfl,held,edit⟩

theorem validatedWith (im : Image p root sym unit cfg) (typed : Core.Typing.WellTyped p root notes)
    (inputs : Inputs p.records im.proc.decl s) (st : Storage im.definition.worker.params.length m s c) (fuel : Nat) :
    Outcome p im.proc im.definition.worker m (footprint im.definition.worker.params c)
      (ViveProofs.Optimization.BitDemand.exec cfg.read p policy fuel (Machine.frame im.proc s) [] m) (C.Views.Program.invoke unit.definitions sym fuel c m.regions) := by
  obtain ⟨f,member,pick,form,allowed⟩ := choice im im.first im.direct inputs st
  have found : p.findProc? root = some f.proc := by rw [form.proc]; exact im.found
  have valid : Inputs p.records f.proc.decl s := by rwa [form.proc]
  have storage : Storage f.worker.params.length m s c := by rwa [form.params]
  rw [←form.proc] at allowed
  let start := entrySlots f.proc s
  have cur : Current im notes policy (footprint f.worker.params c) m f start 0 start (C.Views.inherit c ++ Array.replicate f.worker.locals.length none) :=
    ⟨member,allowed,startLabel f,.enter typed (.enter found) valid,.entry,Loans.initial _ _ _,C.Views.Normalized.initial f.params storage.inherit.size,
      frameEntry f.layout storage.inherit,fun _ _ h => inheritedFootprint (initialFootprint storage.inherit.size h)⟩
  have done := executionWith typed cur (.root form) .refl fuel
  change Outcome _ _ _ _ _ (ViveProofs.Optimization.BitDemand.exec cfg.read p policy fuel (Machine.frame f.proc s) [] m) _ at done
  rw [form.proc,form.params] at done
  unfold C.Views.Program.resolve at pick
  simp only [C.Views.Program.invoke,C.Views.Program.launch,C.Views.Program.resolved,im.resolved,Option.some_bind,pick]
  simp only [C.Views.initial,f.layout.1]
  exact done

theorem execution {im : Image p root sym unit} (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s c)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) (fuel : Nat) :
    Outcome p im.proc im.definition.worker initial scope (Machine.exec p policy fuel ⟨f.proc,pc,s⟩ ks m)
      (C.Views.Program.execute (C.Views.Program.resolve unit.definitions) fuel f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  simpa only [Fields.read,ViveProofs.Optimization.BitDemand.exec_whole] using executionWith typed cur stack edits fuel

theorem validated (im : Image p root sym unit) (typed : Core.Typing.WellTyped p root notes)
    (inputs : Inputs p.records im.proc.decl s) (st : Storage im.definition.worker.params.length m s c) (fuel : Nat) :
    Outcome p im.proc im.definition.worker m (footprint im.definition.worker.params c)
      (Machine.exec p policy fuel (Machine.frame im.proc s) [] m) (C.Views.Program.invoke unit.definitions sym fuel c m.regions) := by
  simpa only [Fields.read,ViveProofs.Optimization.BitDemand.exec_whole] using validatedWith im typed inputs st fuel

end ViveProofs.Renderer.Views.Group
