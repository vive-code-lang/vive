-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Step
import ViveProofs.Renderer.Hosted.Simulation

/-! On either return a view worker publishes corresponding results,
    exposes exactly the final byte heap and provider state, and
    confines memory edits to the initial mutable views. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference Native.ViewC.Providers
open Native.ScalarC.Hosted (Supplies oracle)
open FrameOccupancy.Composition (Inputs)
open C.Scalar.Foreign (Trace)
open Interleaving (Confined)
open Group (Related)
variable {p : Checked} {root symbol : String} {u : C.TranslationUnit} {policy : RunPolicy}
variable {s : Slots} {values : C.Views.Slots} {m : Memory}
variable {reg : Native.ScalarC.Hosted.Catalog} {notes : Core.Typing.Notes} {σ : Type} {host : C.Scalar.Foreign.Host σ}
variable (im : Image reg p root symbol u) (typed : Core.Typing.WellTyped p root notes)

abbrev scope (values : C.Views.Slots) := footprint im.definition.worker.params values

abbrev start (ds : List String) (sym : String) (values : C.Views.Slots) (m : Memory) :=
  C.Views.Provider.start ds sym values m.regions

abbrev TraceFrom (u : C.TranslationUnit) (host : C.Scalar.Foreign.Host σ) (sym : String) (vals : C.Views.Slots) (m : Memory) :=
  Trace (C.Views.Provider.dispatch u.definitions) host (start u.definitions sym vals m)

def Published (values : C.Views.Slots) (m out : Memory) (ok : Bool) (slots : Slots) (c : C.Views.Slots) :=
  Typed.Parameters p.records im.proc.decl (im.proc.decl.liveOnExit ok) slots ∧
    Storage im.definition.worker.vars.length out slots c ∧ Confined (scope im values) m out

include typed in
theorem simulation (sup : Supplies reg host) :
    Hosted.Simulation p policy (oracle reg host) (C.Views.Provider.dispatch u.definitions) host (Related im notes policy limit m) :=
  ⟨fun align => step typed sup align,fun h => by cases h; rfl⟩

variable (args : Inputs p.records im.proc.decl s) (held : Storage im.definition.worker.params.length m s values)
include typed args held

theorem beginAt : Related im notes policy (scope im values) m (.next (Machine.frame im.proc s) [] m)
    (start u.definitions symbol values m) := by
  obtain ⟨_,choose,rel⟩ := Group.beginAt (policy := policy) im typed args held
  simp only [start,C.Views.Provider.start,im.resolved,Option.some_bind,choose]
  exact rel

variable (sup : Supplies reg host)
include sup

theorem realizes (source : Provider.Execution p policy (oracle reg host) (Machine.frame im.proc s) [] m st r out final) :
    ∃ ok slots c, r = .returned ok slots ∧ TraceFrom u host symbol values m st (.stop ok c out.regions) final ∧
      Published im values m out ok slots c := by
  obtain ⟨_,trace,rel⟩ := (simulation im typed sup).realizes source (beginAt im typed args held)
  cases rel with | done t store confined_ => exact ⟨_,_,_,rfl,trace,t,store,confined_⟩

theorem reflects (done : TraceFrom u host symbol values m st (.stop ok c heap) final) :
    ∃ slots out, heap = out.regions ∧ Provider.Execution p policy (oracle reg host) (Machine.frame im.proc s) [] m st
      (.returned ok slots) out final ∧ Published im values m out ok slots c := by
  obtain ⟨_,rel,ref⟩ := (simulation (policy := policy) im typed sup).reflects done (beginAt im typed args held)
  cases rel with | done t store confined_ => exact ⟨_,_,rfl,ref rfl,t,store,confined_⟩

theorem safe (done : TraceFrom u host symbol values m st state final) : state ≠ .undefined := by
  obtain ⟨_,rel,_⟩ := (simulation (policy := {}) im typed sup).reflects done (beginAt im typed args held)
  exact defined rel

end ViveProofs.Renderer.Views.Providers
