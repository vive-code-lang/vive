-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Hosted.Worker
import ViveProofs.Exports.Floating.Arguments
import ViveProofs.Exports.Floating.Publication
import Vive.C.Floating.Hosted.Export

/-!
# Staged result of a mixed worker using synchronous providers

If a call returns in either machine, the corresponding call returns
in the other with the same host state. The C wrapper's status and
complete caller store are determined by the typed result in the
source slot. The two directions cover nondeterministic service
responses as well as deterministic requests.
-/

namespace ViveProofs.Exports.Floating.Hosted

open Vive.Core Reference
open Vive.C.Scalar (Store Status)
open Vive.C.Floating (Platform)
open Renderer.Floating.Hosted (Environment Execution Trace Compatible ReturnedAt)
open Renderer.Floating.Group (begin)
open Native.FloatingC.Hosted (Connects)

abbrev Public (p : Checked) (name : String) (u : Vive.C.Export) := Native.FloatingC.Export.Public p name u Connects

variable {p : Checked} {c : Public p name u} {policy : RunPolicy} {env : Environment p σ}
variable {xs : List Datum} {caller : Store} {state final : σ}

abbrev Legal (c : Public p name u) := Accepted c.image.proc.decl c.arity

def WorkerResult (p : Checked) (q : CheckedProc) (arity : Nat) (policy : RunPolicy) (env : Environment p σ)
    (m : Memory) (xs : List Datum) (st : σ) (val : Option Datum) (next : σ) :=
  ∃ ok values, Execution p policy env (Machine.frame q (slots xs)) [] m st (.returned ok values) m next ∧
    Staged arity values ok val

def Completed (c : Public p name u) (env : Environment p σ) (platform : Platform)
    (xs : List Datum) (dst : Nat) (caller : Store) (st : σ) (result : Status) (next : σ) :=
  ∃ k ok store, Trace u.unit platform env k (Renderer.Floating.Hosted.begin c.image (slots xs)) st (.returned ok store) next ∧
    result = c.adapter.call.finish dst caller (.returned ok store)

theorem published {values : Slots} (ready : Ready c dst caller) (ret : ReturnedAt c.image ok values store) :
    ∃ val, Staged c.arity values ok val ∧ c.adapter.call.finish dst caller (.returned ok store) = reports caller dst val := by
  obtain ⟨pc,hit,here⟩ := ret
  exact forwarded ready here (here.outputs hit)

theorem completed_iff (legal : Legal c xs) (ready : Ready c dst caller) (model : Compatible c.image platform) :
    Completed c env platform xs dst caller state outcome_ final ↔
      ∃ v, WorkerResult p c.image.proc c.arity policy env m xs state v final ∧ outcome_ = reports caller dst v := by
  have inputs : Renderer.Floating.Hosted.Inputs c.image (slots xs) := supplied c.signature legal
  constructor
  · rintro ⟨_,ok,_,trace,rfl⟩
    obtain ⟨out,exec,ret⟩ := Renderer.Floating.Hosted.reverse trace (begin inputs) model policy m
    obtain ⟨val,held,exposed⟩ := published ready ret
    exact ⟨val,⟨ok,out,exec,held⟩,exposed⟩
  · rintro ⟨val,⟨_,_,exec,held⟩,rfl⟩
    obtain ⟨n,ok,_,store,eq,_,trace,ret⟩ := Renderer.Floating.Hosted.forward exec (begin inputs) model
    cases eq
    obtain ⟨v,slot,observed⟩ := published ready ret
    exact ⟨n,_,store,trace,by rw [held.unique slot,observed]⟩

end ViveProofs.Exports.Floating.Hosted
