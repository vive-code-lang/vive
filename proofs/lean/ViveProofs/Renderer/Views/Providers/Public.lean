-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Call

/-! The public return agrees exactly with the source observation
    and final host state. The wrapper retains every edit to a
    mutable view, including edits preceding a refusing return. -/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open C.Views.Foreign (Protocol)
open Core.Native.ViewC.Providers (Connection Covered)
open C.Scalar.Foreign (Service responses)
open Renderer.Optimization (Observation)
open Compiler.Optimization (Outcome observed)
open Interleaving (Confined)
variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable {v : Protocol}
variable (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root action v)
variable {σ : Type} {logic : Provider.Oracle σ} {host : v.Host σ} {svc : v.Service σ} {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ} {result : ABI.Result}

open C.Views (Heap Helpers)
open ABI (Supplied Effect)
variable {hlp : Helpers} {fuel : Nat}

abbrev Returns (v : Protocol) (product : C.Export) (svc : v.Service σ) (h : ABI.Caller) (base : Memory) (st : σ)
    (hlp : Helpers) (reply : ABI.Reply) (heap : Heap) (last : σ) :=
  ∃ fuel, run v product svc h base.regions st fuel hlp = (.returned reply heap,last)

abbrev Agrees (policy : RunPolicy) (logic : Provider.Oracle σ) (h : ABI.Caller) (base : Memory) (st : σ)
    (reply : ABI.Reply) (heap : Heap) (last : σ) :=
  ∃ obs after, Source a policy logic h base st obs after last ∧ Effect (wrapper a) h base obs after reply heap

variable (ok : Supplied (wrapper a) h m) (link : Helpers.Linked hlp)
include ok link

section Histories
variable (sup : Connection src v logic host)
include sup

theorem visits (has : Source a policy logic h m st obs final last) :
    ∃ reply heap, Visit v a.product host h m.regions st hlp (.returned reply heap) last ∧
      Effect (wrapper a) h m obs final reply heap := by
  obtain ⟨flag,slots,trace,rep,area⟩ := source_to_trace a ok.args sup ok.admitted has
  obtain ⟨reply,heap,result_,match_⟩ := exposure a ok rep area
  exact ⟨reply,heap,(entered a ok.admitted link).mpr ⟨_,trace,result_⟩,match_⟩

theorem history_iff :
    Visit v a.product host h m.regions st hlp (.returned reply heap) last ↔ Agrees a policy logic h m st reply heap last := by
  constructor
  · intro ran
    obtain ⟨worker,hit,e⟩ := (entered a ok.admitted link).mp ran
    cases worker <;> try contradiction
    obtain ⟨seen,final,source,rfl,rep,area⟩ := trace_to_source a ok.args sup ok.admitted hit policy
    obtain ⟨_,_,same,effect_⟩ := exposure a ok rep area
    cases same.symm.trans e
    exact ⟨seen,final,source,effect_⟩
  · rintro ⟨obs,out,has,effect_⟩
    obtain ⟨_,_,ret,e⟩ := visits a ok link sup has
    obtain ⟨rfl,rfl⟩ := ABI.unique e.publication effect_.publication
    exact ret

theorem history_defined (ran : Visit v a.product host h m.regions st hlp result last) : result ≠ .undefined := by
  obtain ⟨state,hit,rfl⟩ := (entered a ok.admitted link).mp ran
  cases state <;> try {intro e; cases e}
  case undefined => exact (trace_defined a ok.args sup ok.admitted hit rfl).elim
  case stop =>
    obtain ⟨_,_,_,rfl,rep,area⟩ := trace_to_source a ok.args sup ok.admitted hit {}
    obtain ⟨_,_,done,_⟩ := exposure a ok rep area
    rw [done]
    intro neq
    cases neq

end Histories

variable (sup : Connection src v logic (responses svc))
include sup

theorem returns (has : Source a policy logic h m st obs final last) :
    ∃ reply heap, Returns v a.product svc h m st hlp reply heap last ∧ Effect (wrapper a) h m obs final reply heap := by
  obtain ⟨reply,heap,trace,match_⟩ := visits a ok link sup has
  exact ⟨reply,heap,(visit_iff a.product).mp trace,match_⟩

theorem source_iff : Returns v a.product svc h m st hlp reply heap last ↔ Agrees a policy logic h m st reply heap last :=
  (visit_iff a.product).symm.trans (history_iff a ok link sup)

theorem public_defined : (run v a.product svc h m.regions st fuel hlp).1 ≠ .undefined :=
  history_defined a ok link sup ((visit_iff a.product).mpr ⟨fuel,rfl⟩)

end ViveProofs.Renderer.Views.Providers
