-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Tuple.Optimizer

/-!
# Observable public delivery and refusal

Each successful source return initializes the values needed by the
wrapper. Its pointer form writes the result cells in order and
preserves other storage. The aggregate form returns the fields by
value. A refused call retains the caller's store, with the initial
service state on preflight refusal or the final state after a worker
refusal. Zero-width results retain their status and supply no fields.
-/

namespace ViveProofs.Exports.Floating.Tuple

open Vive.Core Reference
open Vive.Compiler.RenderedFloating.Hosted (TupleHeader TupleArtifact)
open Vive.Compiler.ValueABI (Words)
open Renderer.Floating.Hosted (Environment SourceRun Compatible)
open Vive.C.Scalar (Store Destinations TupleResult)
open ABI.Tuple (DestinationsOK Objects Delivered declined values Complete)

variable {control : Bool}

theorem delivered {slots : Slots} (h : TupleHeader prod) (objects : Objects h.adapter dst caller) (ok : DestinationsOK h.adapter dst) :
    Delivered h.byValue dst (values h.inputs h.width slots) caller (publish h dst caller true slots) := by
  have sent := ABI.Tuple.publish (style := h.adapter.byValue) (k := h.adapter.count) (values h.inputs h.width slots)
    (by simp [values,h.shape.outputs]) objects (fun flag _ _ hi hj eq => ok.unique flag hi hj eq)
  rw [show h.adapter.byValue = h.byValue from h.shape.resultStyle] at sent
  exact sent

inductive Delivery (c : TupleArtifact p root req) (control : Bool) (policy : RunPolicy) (env : Environment p σ)
    (m : Memory) (xs : Words) (dst : Destinations) (caller : Store) (st : σ) : TupleResult → σ → Prop where
  | rejected (bad : ¬Admitted c.call.header control dst) :
      Delivery c control policy env m xs dst caller st (declined c.call.header.byValue c.call.header.width caller) st
  | refused (admit : Admitted c.call.header control dst)
      (run : SourceRun p root policy env (arguments c.call.header.inputs c.call.header.width xs) m st false fields_ final) :
      Delivery c control policy env m xs dst caller st (declined c.call.header.byValue c.call.header.width caller) final
  | success (admit : Admitted c.call.header control dst)
      (run : SourceRun p root policy env (arguments c.call.header.inputs c.call.header.width xs) m st true fields_ final)
      (complete : Complete c.call.header.inputs c.call.header.width fields_)
      (sent : Delivered c.call.header.byValue dst (values c.call.header.inputs c.call.header.width fields_) caller out) :
      Delivery c control policy env m xs dst caller st out final

theorem delivery (c : TupleArtifact p root req) (objects : Objects c.call.header.adapter dst caller)
    (model : Compatible c.call.image platform) {env : Environment p σ}
    (returned : Emitted req c.call.header.text c.call.header.inputs control platform env xs dst caller st out final) :
    Delivery c control policy env m xs dst caller st out final := by
  have result_ := (artifact_iff (m := m) (policy := policy) c model).mp returned
  unfold Expected at result_
  split at result_
  · rename_i flag
    have admit := (admission_iff c.call.header control dst).mp flag
    obtain ⟨ok,vals,run,rfl⟩ := result_
    cases ok with
    | true => exact .success admit run (source_complete c model run) (delivered _ objects admit.2)
    | false => exact .refused admit run
  · rename_i bad
    obtain ⟨rfl,rfl⟩ := result_
    exact .rejected (fun pass => bad ((admission_iff c.call.header control dst).mpr pass))

end ViveProofs.Exports.Floating.Tuple
