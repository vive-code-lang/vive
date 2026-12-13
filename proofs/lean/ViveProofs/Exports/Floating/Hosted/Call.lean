-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Floating.Preflight
import ViveProofs.Exports.Floating.Hosted.Worker

/-!
# Public call status, pointer publication, and service state

The equation for the public call uses its actual emitted definition.
Failed interval or control tests preserve the caller store and host
state. After admission the host may evolve through service calls.
Success publishes the staged result to the declared destination.
Refusal preserves the entire caller store.
-/

namespace ViveProofs.Exports.Floating.Hosted

open Vive.Core Reference
open Native.FloatingC.Export (parameters)
open Vive.C.Scalar (Store Status)
open Vive.C.Floating (Platform)
open Vive.C.Floating.Hosted (publicCall invoke)
open Renderer.Floating.Hosted (Environment Compatible)

variable {p : Checked} {c : Public p name u} {policy : RunPolicy} {env : Environment p σ}
variable {xs : List Datum} {caller : Store} {state final : σ}

def run (c : Public p name u) (ctrl : Bool) (env : Environment p σ) (platform : Platform)
    (xs : List Datum) (dst : Nat) (caller : Store) :=
  publicCall u.unit.definitions c.text ctrl platform env.toServices (actuals c.adapter.call.inputs xs) dst caller

def Expected (p : Checked) (q : CheckedProc) (arity : Nat) (policy : RunPolicy) (env : Environment p σ) (m : Memory)
    (xs : List Datum) (dst : Nat) (caller : Store) (admit : Bool) (state : σ) (out : Status) (final : σ) :=
  if admit then ∃ v, WorkerResult p q arity policy env m xs state v final ∧ out = reports caller dst v
  else out = .returned false caller ∧ state = final

theorem equation (legal : Legal c xs) :
    run c ctrl env platform xs dst caller state out final ↔
      if c.adapter.permits ctrl then Completed c env platform xs dst caller state out final
      else out = .returned false caller ∧ state = final := by
  simp only [run,publicCall,c.parsed,Vive.C.Floating.Hosted.invoke,c.image.resolved,Vive.C.Scalar.Adapter.start,
    if_pos c.called,range_pass legal,prepared c legal]
  rfl

theorem public_iff (legal : Legal c xs) (ready : Ready c dst caller) (model : Compatible c.image platform) :
    run c ctrl env platform xs dst caller state out final ↔
      Expected p c.image.proc c.arity policy env m xs dst caller (c.adapter.permits ctrl) state out final := by
  rw [equation legal,Expected]
  split
  · exact completed_iff legal ready model
  · rfl

theorem outside (h : Payloads (parameters c.image.proc.decl c.arity) xs)
    (bad : within (parameters c.image.proc.decl c.arity) xs = false) :
    run c ctrl env platform xs dst caller state out final ↔ out = .returned false caller ∧ state = final := by
  simp only [run,publicCall,c.parsed,Vive.C.Floating.Hosted.invoke,c.image.resolved,
    Vive.C.Scalar.Adapter.start,if_pos c.called,range_test h,bad,ite_self]

theorem rejected (c : Public p name u) (h : ¬c.adapter.permits ctrl) :
    run c ctrl env platform xs dst caller state out final ↔ out = .returned false caller ∧ state = final := by
  simp only [run,publicCall,c.parsed,Vive.C.Floating.Hosted.invoke,if_neg h]

theorem admitted (legal : Legal c xs) (ready : Ready c dst caller) (model : Compatible c.image platform)
    (h : c.adapter.permits ctrl) :
    run c ctrl env platform xs dst caller state out final ↔
      ∃ v, WorkerResult p c.image.proc c.arity policy env m xs state v final ∧ out = reports caller dst v := by
  rw [equation legal,if_pos h]
  exact completed_iff legal ready model

theorem refusal (legal : Legal c xs) (ready : Ready c dst caller) (model : Compatible c.image platform)
    (result_ : run c ctrl env platform xs dst caller state (.returned false ret) final) : ret = caller := by
  have expected := (public_iff (policy := {}) (m := {}) legal ready model).mp result_
  unfold Expected at expected
  split at expected
  · obtain ⟨v,_,eq⟩ := expected
    cases v <;> cases eq
    rfl
  · cases expected.1
    rfl

end ViveProofs.Exports.Floating.Hosted
