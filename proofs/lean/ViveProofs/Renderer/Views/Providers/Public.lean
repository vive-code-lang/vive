-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Call

/-! The public return agrees exactly with the source observation
    and final host state. The wrapper retains every edit to a
    mutable view, including edits preceding a refusing return. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open C.Views.Foreign (Protocol)
open Core.Native.ViewC.Providers (contract semantics Covered)
open C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
open Compiler.Optimization (Outcome observed)
open Interleaving (Confined)
variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable {v : Protocol}
variable (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root action v)
variable {σ : Type} {svc : v.Service σ} {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ}

open C.Views (Heap Helpers)
open ABI (Supplied Effect)
variable {hlp : Helpers} {fuel : Nat}

abbrev Returns (v : Protocol) (product : C.Export) (svc : v.Service σ) (h : ABI.Caller) (base : Memory) (st : σ)
    (hlp : Helpers) (reply : ABI.Reply) (heap : Heap) (last : σ) :=
  ∃ fuel, run v product svc h base.regions st fuel hlp = (.returned reply heap,last)

abbrev Agrees (policy : RunPolicy) (svc : v.Service σ) (h : ABI.Caller) (base : Memory) (st : σ)
    (reply : ABI.Reply) (heap : Heap) (last : σ) :=
  ∃ obs after, Source a policy svc h base st obs after last ∧ Effect (wrapper a) h base obs after reply heap

variable (ok : Supplied (wrapper a) h m) (link : Helpers.Linked hlp) (host : contract v src (responses svc))
include ok link host

theorem returns (has : Source a policy svc h m st obs final last) :
    ∃ reply heap, Returns v a.product svc h m st hlp reply heap last ∧ Effect (wrapper a) h m obs final reply heap := by
  obtain ⟨n,flag,slots,done,rep,area⟩ := source_to_worker a ok.args host ok.admitted has
  obtain ⟨reply,heap,result_,match_⟩ := exposure a ok rep area
  exact ⟨reply,heap,⟨n,by rw [entered a ok.admitted link,done,result_]⟩,match_⟩

theorem source_iff : Returns v a.product svc h m st hlp reply heap last ↔ Agrees a policy svc h m st reply heap last := by
  constructor
  · rintro ⟨n,eq⟩
    rw [entered a ok.admitted link] at eq
    cases hit : invocation a svc h m st n with
    | mk worker t =>
      rw [hit] at eq
      obtain ⟨e,rfl⟩ := Prod.mk.inj eq
      cases worker <;> try contradiction
      obtain ⟨seen,final,source,rfl,rep,area⟩ := worker_to_source a ok.args host ok.admitted hit policy
      obtain ⟨_,_,same,effect_⟩ := exposure a ok rep area
      cases same.symm.trans e
      exact ⟨seen,final,source,effect_⟩
  · rintro ⟨obs,out,has,effect_⟩
    obtain ⟨_,_,ret,e⟩ := returns a ok link host has
    obtain ⟨rfl,rfl⟩ := ABI.unique e.publication effect_.publication
    exact ret

theorem public_defined : (run v a.product svc h m.regions st fuel hlp).1 ≠ .undefined := by
  rw [entered a ok.admitted link]
  cases hit : invocation a svc h m st fuel with
  | mk state t =>
    cases state <;> try {intro h; cases h}
    case undefined => exact (worker_defined a ok.args host ok.admitted (by rw [hit])).elim
    case stop =>
      obtain ⟨_,_,_,rfl,rep,area⟩ := worker_to_source a ok.args host ok.admitted hit {}
      obtain ⟨_,_,done,_⟩ := exposure a ok rep area
      rw [done]
      intro neq
      cases neq

end ViveProofs.Renderer.Views.Providers
