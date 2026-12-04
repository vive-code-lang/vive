-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Views.Region
import ViveProofs.Renderer.Views.Region.Workers

/-!
# Completed observations of the full accelerated public call

The preflight reads the original public wrapper and checks its
range, result and optional numerical-environment obligations.
The worker trace selects a region or the ordinary body at every
entered invocation. Publication uses the parsed ABI wrapper.
Both success and refusal preserve the original source behavior
even when the shape declines and the checked path later refuses.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views (Heap Helpers)
open C.Views.Ambient (Services)
open Compiler.Rendered.Views.Region (strip)
open Providers (wrapper image Source actual publicResult)
open Compiler.Optimization (observed)
open Native.ViewC.Foreign (Supplies catalog)
variable {req : Compiler.Rendered.Request} {src tgt : Checked} {root : String} {action : Core.Result C.Export}
variable (a : Compiler.Rendered.Views.Region.Artifact req src tgt root action)
variable {σ : Type} (env : Services σ) {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ}
variable {hlp : Helpers}

def Visit (product : C.Export) (env : Services σ) (h : ABI.Caller) (heap : Heap) (st : σ)
    (lib : Helpers) (result : ABI.Result) (last : σ) (arch : C.ByteIO.Host) (control := true) : Prop :=
  match Providers.prepare (strip product) h heap lib control with
  | .inl ret => ret = result ∧ st = last
  | .inr w =>
    let initial := C.Views.Region.start product.unit w.target (h.actuals w.outputs.length) heap
    ∃ next, C.Views.Region.Trace product.unit arch env true initial st next last ∧ publicResult w h next = result

abbrev ActiveTrace (h : ABI.Caller) (m : Memory) :=
  History a.product.unit h.bigEndian env (wrapper a.ordinary).target (actual a.ordinary h) m

variable (ok : ABI.Supplied (wrapper a.ordinary) h m) (link : Helpers.Linked hlp) (sup : Supplies (catalog src) env.external)
include ok

include link in
theorem started : Visit a.product env h m.regions st hlp out last ⟨some h.bigEndian,true⟩ ↔
    ∃ n, ActiveTrace a env h m st n last ∧ publicResult (wrapper a.ordinary) h n = out := by
  simp only [Visit,a.stripped,Providers.ready a.ordinary ok.admitted link]

include sup

private theorem sources (done : ActiveTrace a env h m st (.stop flag dest heap) last) (policy : RunPolicy) :
    ∃ obs out, Source a.ordinary policy (oracle src env) h m st obs out last ∧ heap = out.regions ∧
      Providers.Represents a.ordinary flag dest obs out ∧ Providers.Confines a.ordinary h m out := by
  let b := a.ordinary
  obtain ⟨slots,out,eq,ran,t,store,area⟩ := reflects (policy := policy) env sup (image b) b.chain.target.checked.typed a.regions a.unit
    (ok.args.ranges ok.admitted (ABI.signature b.shape)) (Providers.admit b ok.args) (Providers.initialized b ok.args) done
  refine ⟨observed (image b).proc.decl.args.length (.returned flag slots),out,?_,eq,receive (image b).top rfl t store,area⟩
  exact (Providers.equivalent b ok.args (.ambient env sup)).mpr ⟨_,_,(image b).found,ran,rfl⟩

include link

theorem visits (source : Source a.ordinary policy (oracle src env) h m st obs final last) :
    ∃ reply heap, Visit a.product env h m.regions st hlp (.returned reply heap) last ⟨some h.bigEndian,true⟩ ∧
      ABI.Effect (wrapper a.ordinary) h m obs final reply heap := by
  let b := a.ordinary
  obtain ⟨q,r,found,ran,seen⟩ := (Providers.equivalent b ok.args (.ambient env sup)).mp source
  cases Option.some.inj ((image b).found.symm.trans found)
  obtain ⟨flag,slots,dest,rfl,trace,t,store,area⟩ := realizes (big := h.bigEndian) env sup (image b)
    b.chain.target.checked.typed a.regions a.unit (ok.args.ranges ok.admitted (ABI.signature b.shape))
    (Providers.admit b ok.args) (Providers.initialized b ok.args) ran
  obtain ⟨reply,heap,result_,match_⟩ := Providers.exposure b ok (receive (image b).top seen t store) area
  exact ⟨reply,heap,(started a env ok link).mpr ⟨_,trace,result_⟩,match_⟩

theorem history_iff :
    Visit a.product env h m.regions st hlp (.returned reply heap) last ⟨some h.bigEndian,true⟩ ↔
      Providers.Agrees a.ordinary policy (oracle src env) h m st reply heap last := by
  constructor
  · intro ran
    obtain ⟨worker,hit,e⟩ := (started a env ok link).mp ran
    cases worker <;> try contradiction
    obtain ⟨seen,final,source,rfl,rep,area⟩ := sources a env ok sup hit policy
    obtain ⟨_,_,eq,effect_⟩ := Providers.exposure a.ordinary ok rep area
    cases eq.symm.trans e
    exact ⟨seen,final,source,effect_⟩
  · rintro ⟨obs,out,has,effect_⟩
    obtain ⟨_,_,ret,e⟩ := visits a env ok link sup has
    obtain ⟨rfl,rfl⟩ := ABI.unique e.publication effect_.publication
    exact ret

theorem defined (ran : Visit a.product env h m.regions st hlp out last ⟨some h.bigEndian,true⟩) : out ≠ .undefined := by
  obtain ⟨state,hit,rfl⟩ := (started a env ok link).mp ran
  cases state <;> try {intro e;cases e}
  case undefined =>
    let b := a.ordinary
    exact (safe env sup (image b) b.chain.target.checked.typed a.regions a.unit
      (ok.args.ranges ok.admitted (ABI.signature b.shape)) (Providers.admit b ok.args) (Providers.initialized b ok.args) hit rfl).elim
  case stop =>
    obtain ⟨_,_,_,rfl,rep,area⟩ := sources a env ok sup hit {}
    obtain ⟨_,_,done,_⟩ := Providers.exposure a.ordinary ok rep area
    rw [done]
    intro bad
    cases bad

end ViveProofs.Renderer.Views.Region
