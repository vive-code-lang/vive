-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Profiles

/-!
# Public C functions returning only their status

Both outcomes of the public function preserve the complete caller
store. Its bool result is the return flag of the selected Reference
procedure. There is no caller output address to validate.
-/
namespace ViveProofs.ABI.StatusOnly
open Vive.C.Scalar
open Vive.Core Reference Reference.Machine
open Vive.Compiler.ValueABI (entryArgs Words)
open Vive.Compiler.ValueABI.Rendered (Artifact Profiled)
open Vive.Compiler.Optimization (observed)
open Renderer.Optimization (Completed)
open Tuple (Receipt DestinationsOK Objects)

private theorem ranges (empty : a.count = 0) : DestinationsOK a dst := by
  simp [DestinationsOK,empty]

private theorem objects (empty : a.count = 0) : Objects a dst caller := by
  simp [Objects,Tuple.Writable,empty]

private theorem delivered (h : Receipt false dst caller n 0 actual (some (b,xs))) : actual = .returned b none caller := by
  cases b
  · exact h
  obtain ⟨words,repr,sent⟩ := h
  cases sent with
  | fields no => cases no
  | copied _ writes =>
    have zero := repr.1
    have same : _ = caller := funext fun i => writes.other i (by simp [zero])
    rw [same]

def Finished (p : Checked) (q : CheckedProc) (policy : RunPolicy) (arity : Nat) (w : Words) (m : Memory) (ok : Bool) :=
  ∃ fuel slots, exec p policy fuel (frame q (entryArgs arity arity w)) [] m = .ok (.returned ok slots,m)

section Fixed
variable (c : Artifact (.framed n 0) graph root false action mode)

theorem defined : Tuple.run c.call w dst caller fuel ≠ .undefined := by
  have no := c.call.public_.shape.outputs
  obtain ⟨_,_,_,valid⟩ := Tuple.direct_within (policy := {}) (m := {}) c.call (objects no) (ranges no) fuel
  exact valid.defined

theorem status_iff : (∃ fuel, Tuple.run c.call w dst caller fuel = .returned ok fields store) ↔
    Finished graph c.origin.proc policy n w m ok ∧ fields = none ∧ store = caller := by
  have no := c.call.public_.shape.outputs
  have actual := Tuple.direct_within (policy := policy) (m := m) (w := w) (dst := dst) (caller := caller) c.call
    (objects no) (ranges no)
  constructor
  · rintro ⟨fuel,run_⟩
    obtain ⟨_,_,_,valid⟩ := actual fuel
    obtain ⟨_,⟨k,out,ran,rfl⟩,rec⟩ := Tuple.receipt_reference c.origin c.call.body valid run_
    cases out with
    | fault _ => cases rec
    | returned b slots =>
      obtain ⟨rfl,rfl,rfl⟩ := TupleResult.returned.inj (delivered rec)
      exact ⟨⟨k,slots,ran⟩,rfl,rfl⟩
  · rintro ⟨⟨fuel,slots,run_⟩,rfl,rfl⟩
    let val := observed c.origin.proc.decl.args.length (.returned ok slots)
    have completed : Completed graph c.origin.proc policy (entryArgs n n w) m val m := ⟨fuel,_,run_,rfl⟩
    obtain ⟨_,k,h⟩ := Tuple.delayed_receipt c.origin c.call.body actual completed
    exact ⟨k,delivered h⟩

end Fixed

variable (c : Profiled (.framed n 0) graph root false action mode)

theorem selected_iff : (∃ fuel, Tuple.Profiles.call c macros w dst caller fuel = .returned ok fields store) ↔
    Finished graph c.cold.origin.proc policy n w m ok ∧ fields = none ∧ store = caller :=
  (Tuple.Profiles.returns c macros).trans (status_iff c.cold)

theorem selected_defined : Tuple.Profiles.call c macros w dst caller fuel ≠ .undefined :=
  (Tuple.Profiles.agrees c macros).safe (fun _ => defined c.cold) fuel

end ViveProofs.ABI.StatusOnly
