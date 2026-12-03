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
variable {p : Checked} {unit : C.TranslationUnit} {im : Image p root sym unit}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

theorem execution (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s c)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) (fuel : Nat) :
    Outcome p im.proc im.definition.worker initial scope (Machine.exec p policy fuel ⟨f.proc,pc,s⟩ ks m)
      (C.Views.Program.execute (C.Views.Program.resolve unit.definitions) fuel f.worker ⟨C.label pc,c,m.regions⟩ ls) := by
  induction fuel generalizing f pc start s c ks ls m with
  | zero => rfl
  | succ n ih =>
    obtain ⟨out,source,rel⟩ := step typed cur stack edits
    rw [Machine.exec,source,C.Views.Program.execute]
    generalize C.Views.Program.advance (C.Views.Program.resolve unit.definitions) f.worker ⟨C.label pc,c,m.regions⟩ ls = next at rel ⊢
    cases rel with
    | next next stack edits => exact ih next stack edits
    | done returned held edit => exact ⟨_,_,rfl,returned,rfl,held,edit⟩

theorem validated (im : Image p root sym unit) (typed : Core.Typing.WellTyped p root notes)
    (inputs : Inputs p.records im.proc.decl s) (st : Storage im.definition.worker.params.length m s c) (fuel : Nat) :
    Outcome p im.proc im.definition.worker m (footprint im.definition.worker.params c)
      (Machine.exec p policy fuel (Machine.frame im.proc s) [] m) (C.Views.Program.invoke unit.definitions sym fuel c m.regions) := by
  let w := im.top.worker
  let start := entrySlots im.proc s
  have cur : Current im notes policy (footprint w.params c) m im.top start 0 start (c ++ Array.replicate w.locals.length none) :=
    ⟨im.first,startLabel im.top,.enter typed (.enter im.found) inputs,.entry,C.Views.Normalized.initial im.top.params st.size,frameEntry im.top.layout st,fun _ _ => initialFootprint st.size⟩
  simp only [C.Views.Program.invoke,C.Views.Program.resolved,im.resolved]
  simp only [C.Views.initial,show im.definition.worker.entry = C.label 0 from im.top.layout.1]
  exact execution typed cur .root .refl fuel

end ViveProofs.Renderer.Views.Group
