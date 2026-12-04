-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Simulation
import ViveProofs.Renderer.Views.Providers.Linked

/-!
# All ordinary and accelerated calls in a selected group

The source and target share the checked worker group on a declined
shape. On an accepted shape, the region's whole invocation replaces
the transitions of one frame. The resulting group has the same
completed observations and keeps the ordinary memory confinement
and public parameter layout.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open Native.ViewC.Providers (Workers)
open Native.ViewC.Region (All)
open Group (Related)
open C.Views.Region (dispatch Call Routed route inputs fallback move Trace start)

private theorem picked {worker : C.Views.Worker} {frame_ : C.Views.Frame} {call : C.Views.Region.Call} (hit : C.Views.Region.dispatch u first (.go worker frame_ stack) = some call) :
    ∃ e : Routed u worker.name, C.Views.Region.route u worker.name = some e ∧ frame_.label = worker.entry ∧
      e.routine.admits (inputs frame_.slots frame_.heap) ∧ call = ⟨e.routine,frame_.slots,frame_.heap,stack⟩ := by
  simp only [C.Views.Region.dispatch] at hit
  obtain ⟨_,flag,more⟩ := Option.bind_eq_some.mp hit
  obtain ⟨e,sel,tail⟩ := Option.bind_eq_some.mp more
  obtain ⟨_,ok,eq⟩ := Option.bind_eq_some.mp tail
  unfold guard at flag ok
  split at flag <;> try contradiction
  rename_i seen
  split at ok <;> try contradiction
  rename_i admits_
  exact ⟨e,sel,beq_iff_eq.mp (Bool.and_eq_true_iff.mp seen).2,admits_,(Option.some.inj eq).symm⟩

variable {src p : Checked} {root symbol : String} {u whole : C.TranslationUnit} {policy : RunPolicy}
variable {s : Slots} {values : C.Views.Slots} {m : Memory}
variable {notes : Core.Typing.Notes} {σ : Type} (env : C.Views.Ambient.Services σ)
  (sup : Native.ViewC.Foreign.Supplies (Native.ViewC.Foreign.catalog src) env.external)
  (im : Workers .ambient src p root symbol u) (typed : Core.Typing.WellTyped p root notes)
  (known : All whole im.all) (plain : C.Views.Region.fallback whole = u)

abbrev oracle (src : Checked) (env : C.Views.Ambient.Services σ) := Native.ViewC.Ambient.serve (Native.ViewC.Foreign.catalog src) env

include sup typed known plain in
theorem model : Model p policy (oracle src env) whole env big (Related im notes policy scope before) := by
  constructor
  · rw [C.Views.Region.move,plain,Providers.dispatch_eq]
    exact Providers.simulation im typed (.ambient env sup)
  · intro f ks m t st call first related hit
    cases related with
    | next cur stack area =>
      obtain ⟨e,sel,entered,allowed,rfl⟩ := picked hit
      obtain ⟨ok⟩ := known _ cur.member e sel
      exact activation ok.toCheckedBody typed cur stack area allowed entered
    | _ => contradiction
  · intro r m t flag rel
    cases rel
    rfl

abbrev History (u : C.TranslationUnit) (big : Bool) (env : C.Views.Ambient.Services σ)
    (sym : String) (vals : C.Views.Slots) (m : Memory) :=
  C.Views.Region.Trace u ⟨some big,true⟩ env true (C.Views.Region.start u sym vals m.regions)

variable (ranges : im.ranges s) (args : FrameOccupancy.Composition.Inputs p.records im.proc.decl s)
  (held : Storage im.definition.worker.params.length m s values)
include sup typed known plain ranges args held

omit sup known in
private theorem enter : Related im notes policy (Providers.scope im values) m (.next (Machine.frame im.proc s) [] m)
    (C.Views.Region.start whole symbol values m.regions) := by
  rw [C.Views.Region.start,plain]
  exact Providers.beginAt im typed ranges args held

theorem realizes (source : Provider.Execution p policy (oracle src env) (Machine.frame im.proc s) [] m st r out final) :
    ∃ ok slots c, r = .returned ok slots ∧ History whole big env symbol values m st (.stop ok c out.regions) final ∧
      Providers.Published im values m out ok slots c := by
  obtain ⟨_,trace,rel⟩ := (model (big := big) env sup im typed known plain).realizes source (enter im typed plain ranges args held)
  cases rel with | done t store confined_ => exact ⟨_,_,_,rfl,trace,t,store,confined_⟩

theorem reflects (done : History whole big env symbol values m st (.stop ok c heap) final) :
    ∃ slots out, heap = out.regions ∧ Provider.Execution p policy (oracle src env) (Machine.frame im.proc s) [] m st
      (.returned ok slots) out final ∧ Providers.Published im values m out ok slots c := by
  obtain ⟨_,_,rel,ran⟩ := (model (policy := policy) env sup im typed known plain).expands done (enter im typed plain ranges args held)
  cases rel with | done t store confined_ => exact ⟨_,_,rfl,Compiler.Correspondence.Region.Reference.execution ran,t,store,confined_⟩

theorem safe (tr : History whole big env symbol values m st out last) : out ≠ .undefined := by
  obtain ⟨_,_,rel,_⟩ := (model (policy := {}) env sup im typed known plain).expands tr (enter im typed plain ranges args held)
  exact Providers.defined rel

end ViveProofs.Renderer.Views.Region
