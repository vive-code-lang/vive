-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Step

/-! The entire worker group matches the selected machine in lockstep.
    A completed invocation publishes every required slot, and its
    writes are confined to the initial mutable parameters. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open Interleaving (Addresses Confined)
open FrameOccupancy.Composition (Inputs)
variable {p : Checked} {unit : C.TranslationUnit} {cfg : Fields p root} {im : Image p root sym unit cfg}
variable {f : Member p unit.definitions} {scope : Addresses} {m initial : Memory} {pc : Nat}

private def fromSource (cfg : Fields p root) (policy : RunPolicy) (fuel : Nat) : Machine.Next → Result (Machine.Stop × Memory)
  | .stop r m => .ok (r,m)
  | .next frame ks m => ViveProofs.Optimization.BitDemand.exec cfg.read p policy fuel frame ks m

private theorem fromSource_next (step : ViveProofs.Optimization.BitDemand.advance cfg.read p policy frame ks m = .ok next) :
    fromSource cfg policy (fuel+1) (.next frame ks m) = fromSource cfg policy fuel next := by
  rw [fromSource,ViveProofs.Optimization.BitDemand.exec,step]
  cases next <;> rfl

def Outcome (p : Checked) (q : CheckedProc) (w : C.Views.Worker) (m : Memory) (rights : Interleaving.Addresses)
    (ran : Result (Machine.Stop × Memory)) : C.Views.Status → Prop
  | .undefined => False
  | .running _ => ran = .error "value execution exhausted its instruction fuel"
  | .returned ok values heap => ∃ slots after, ran = .ok (.returned ok slots,after) ∧
      Typed.Parameters p.records q.decl (q.decl.liveOnExit ok) slots ∧
      heap = after.regions ∧ Projection.Published w after slots values ∧ Interleaving.Confined rights m after

private theorem fromRelated (typed : Core.Typing.WellTyped p root notes) (rel : Related im notes policy scope initial src tgt) (fuel : Nat) :
    Outcome p im.proc im.definition.worker initial scope (fromSource cfg policy fuel src)
      (C.Views.Program.runFrom (C.Views.Program.resolve unit.definitions) C.Views.Packed.portable fuel tgt) := by
  induction fuel generalizing src tgt with
  | zero =>
    cases rel with
    | done returned held edit => exact ⟨_,_,rfl,returned,rfl,held,edit⟩
    | next | inside | comparing | delayed | writing => rfl
  | succ n ih =>
    cases rel with
    | done returned held edit => exact ⟨_,_,rfl,returned,rfl,held,edit⟩
    | next cur stack edits =>
      obtain ⟨out,step_,follow⟩ := selectedStep typed cur stack edits
      rw [fromSource_next step_]
      exact ih follow
    | inside cur stack edits track =>
      obtain ⟨out,step_,follow⟩ := selectedStep typed cur stack edits
      rw [fromSource_next step_]
      exact ih (follow.follow (CountedLoop.interior track))
    | comparing cur stack edits track =>
      obtain ⟨out,step_,follow⟩ := selectedStep typed cur stack edits
      rw [fromSource_next step_]
      exact ih (follow.scanned stack track)
    | delayed cur stack edits trail finish =>
      obtain ⟨out,step_,follow⟩ := selectedStep typed cur stack edits
      rw [fromSource_next step_]
      exact ih (follow.hold trail.rest finish)
    | writing more follow =>
      rw [fromSource_next more]
      exact ih follow

theorem executionWith (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s c loc)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) (fuel : Nat) :
    Outcome p im.proc im.definition.worker initial scope (ViveProofs.Optimization.BitDemand.exec cfg.read p policy fuel ⟨f.proc,pc,s⟩ ks m)
      (C.Views.Program.execute (C.Views.Program.resolve unit.definitions) fuel f.worker ⟨loc,c,m.regions⟩ ls) := by
  exact fromRelated typed (.next cur stack edits) fuel

theorem beginAt {rule : ExternalRule p unit.definitions} (im : Image p root sym unit cfg rule)
    (typed : Core.Typing.WellTyped p root notes) (ranges : im.ranges s) (inputs : Inputs p.records im.proc.decl s)
    (st : Storage im.definition.worker.params.length m s c) :
    ∃ w, C.Views.Program.select (C.Views.Program.resolve unit.definitions) im.definition.func c = some w ∧
      Related im notes policy (footprint im.definition.worker.params c) m (.next (Machine.frame im.proc s) [] m)
        (.go w (C.Views.initial w c m.regions) []) := by
  obtain ⟨f,member,pick,form,allowed⟩ := choice im im.first im.direct inputs st
  have found : p.findProc? root = some f.proc := by rw [form.proc]; exact im.found
  have valid : Inputs p.records f.proc.decl s := by rwa [form.proc]
  have storage : Storage f.worker.params.length m s c := by rwa [form.params]
  rw [←form.proc] at allowed
  let start := entrySlots f.proc s
  have wide : C.Views.Wide f.worker.params := by rw [form.params]; exact im.params
  have cur : Current im notes policy (footprint f.worker.params c) m f start 0 start (C.Views.inherit c ++ Array.replicate f.worker.locals.length none) f.worker.entry :=
    ⟨member,initialScope allowed,⟨_,valid,rfl⟩,startLabel f,.enter typed (.enter found) valid,.entry,Loans.initial _ _ _,C.Views.Normalized.initial (C.Views.Normalized.wide wide) storage.inherit.size,
      frameEntry f.layout storage.inherit,fun _ _ h => inheritedFootprint (initialFootprint storage.inherit.size h),Renderer.Views.Ordinal.Tracking.begin_ _ _ _ _,Motion.entry f.motion valid storage⟩
  have rel : Related im notes policy (footprint f.worker.params c) m (.next (Machine.frame f.proc s) [] m)
      (.go f.worker (C.Views.initial f.worker c m.regions) []) := .next cur (.root form (by dsimp only [start]; rw [form.proc]; exact ranges)) .refl
  rw [form.proc,form.params] at rel
  exact ⟨_,pick,rel⟩

theorem validatedWith (im : Image p root sym unit cfg) (typed : Core.Typing.WellTyped p root notes)
    (ranges : im.ranges s) (inputs : Inputs p.records im.proc.decl s) (st : Storage im.definition.worker.params.length m s c) (fuel : Nat) :
    Outcome p im.proc im.definition.worker m (footprint im.definition.worker.params c)
      (ViveProofs.Optimization.BitDemand.exec cfg.read p policy fuel (Machine.frame im.proc s) [] m) (C.Views.Program.invoke unit.definitions sym fuel c m.regions) := by
  obtain ⟨w,pick,rel⟩ := beginAt (policy := policy) im typed ranges inputs st
  unfold C.Views.Program.resolve at pick
  simp only [C.Views.Program.invoke,C.Views.Program.launch,C.Views.Program.resolved,im.resolved,Option.some_bind,pick]
  exact fromRelated typed rel fuel

theorem execution {im : Image p root sym unit} (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s c loc)
    (stack : Stack im notes policy scope m f start ks ls) (edits : Confined scope initial m) (fuel : Nat) :
    Outcome p im.proc im.definition.worker initial scope (Machine.exec p policy fuel ⟨f.proc,pc,s⟩ ks m)
      (C.Views.Program.execute (C.Views.Program.resolve unit.definitions) fuel f.worker ⟨loc,c,m.regions⟩ ls) := by
  simpa only [Fields.read,ViveProofs.Optimization.BitDemand.exec_whole] using executionWith typed cur stack edits fuel

theorem validated (im : Image p root sym unit) (typed : Core.Typing.WellTyped p root notes)
    (ranges : im.ranges s) (inputs : Inputs p.records im.proc.decl s) (st : Storage im.definition.worker.params.length m s c) (fuel : Nat) :
    Outcome p im.proc im.definition.worker m (footprint im.definition.worker.params c)
      (Machine.exec p policy fuel (Machine.frame im.proc s) [] m) (C.Views.Program.invoke unit.definitions sym fuel c m.regions) := by
  simpa only [Fields.read,ViveProofs.Optimization.BitDemand.exec_whole] using validatedWith im typed ranges inputs st fuel

end ViveProofs.Renderer.Views.Group
