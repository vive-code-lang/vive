-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Execution
import ViveProofs.Renderer.Views.Ambient.Grant
import Vive.Compiler.Rendered.Views.Providers
import ViveProofs.Renderer.Hosted
import ViveProofs.Renderer.Views.ABI.Loans

/-! The candidate graph is linked to the original selected graph and
    the function named by the public C adapter. A completed call
    exposes the final heap and host state of the original execution. -/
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
variable {σ : Type} {logic : Provider.Oracle σ} {host : v.Host σ} {svc : v.Service σ} {h : ABI.Caller} {m final : Memory} {policy : RunPolicy} {st last : σ}

abbrev image := a.chain.image
abbrev wrapper := a.header.wrapper
abbrev count := (wrapper a).outputs.length
abbrev logical (h : ABI.Caller) := h.logical (count a)
abbrev actual (h : ABI.Caller) := h.actuals (count a)
abbrev Represents := WorkerReceipt a.chain.target.graph (image a).proc (image a).definition.worker.vars
abbrev Confines (h : ABI.Caller) := Confined (scope (image a) (actual a h))

abbrev Source (policy : RunPolicy) (logic : Provider.Oracle σ) (h : ABI.Caller) :=
  Compiler.Optimization.Outcome src root policy logic (logical a h)

abbrev invocation (svc : v.Service σ) (h : ABI.Caller) (m : Memory) (st : σ) (fuel : Nat) :=
  v.drive a.product.unit.definitions svc (wrapper a).target (actual a h) m.regions st fuel

abbrev History (host : v.Host σ) (h : ABI.Caller) (m : Memory) :=
  TraceFrom v a.product.unit host (wrapper a).target (actual a h) m

theorem selected : a.chain.original = a.original := Option.some.inj (a.chain.selected.symm.trans a.selected)

theorem supplies (covered : Covered v src) (sup : Connection src v logic host) :
    Provider.Supplies src logic (Compiler.Optimization.Assumptions.byValue.grant src) := by
  cases sup with
  | words ok => exact Hosted.supplies_values covered ok
  | borrowed ok => exact Foreign.supplies_values covered ok
  | ambient env ok => exact Ambient.supplies_values covered env ok

variable (in_ : ABI.Operands (wrapper a) h m)
include in_

theorem admit : FrameOccupancy.Composition.Inputs a.chain.target.graph.records (image a).proc.decl (logical a h) :=
  in_.inputs (ABI.signature a.shape)

theorem initialized : Storage (image a).definition.worker.params.length m (logical a h) (actual a h) := by
  have len := congrArg List.length a.modes
  simp only [C.Views.Public.Wrapper.modes,List.length_append,List.length_replicate,List.length_map] at len
  exact len.symm ▸ in_.storage

variable (sup : Connection src v logic host)
include sup

theorem equivalent : Source a policy logic h m st obs final last ↔
    Compiler.Optimization.Outcome a.chain.target.graph root policy logic (logical a h) m st obs final last := by
  have init : FrameOccupancy.Composition.Inputs src.records a.original.decl (logical a h) := in_.inputs (ABI.signature a.header.layout)
  exact a.chain.optimization.outcomes (a.chain.optimization.requires_of a.selected init (supplies a.covered sup))

variable (ad : C.Views.Admitted h.addresses (wrapper a).regions)
include ad

theorem source_to_trace (has : Source a policy logic h m st obs final last) :
    ∃ ok dest, History a host h m st (.stop ok dest final.regions) last ∧
      Represents a ok dest obs final ∧ Confines a h m final := by
  obtain ⟨q,r,found,ran,seen⟩ := (equivalent a in_ sup).mp has
  cases Option.some.inj ((image a).found.symm.trans found)
  obtain ⟨ok,slots,dest,rfl,trace,t,store,area⟩ :=
    realizes (image a) a.chain.target.checked.typed (in_.ranges ad (ABI.signature a.shape)) (admit a in_) (initialized a in_) sup ran
  exact ⟨ok,dest,trace,receive (image a).top seen t store,area⟩

theorem trace_to_source (done : History a host h m st (.stop ok dest heap) last) (policy : RunPolicy) :
    ∃ obs out, Source a policy logic h m st obs out last ∧ heap = out.regions ∧
      Represents a ok dest obs out ∧ Confines a h m out := by
  obtain ⟨slots,out,eq,ran,t,store,area⟩ := reflects (policy := policy) (image a) a.chain.target.checked.typed
    (in_.ranges ad (ABI.signature a.shape)) (admit a in_) (initialized a in_) sup done
  refine ⟨observed (image a).proc.decl.args.length (.returned ok slots),out,?_,eq,receive (image a).top rfl t store,area⟩
  exact (equivalent a in_ sup).mpr ⟨_,_,(image a).found,ran,rfl⟩

theorem trace_defined (done : History a host h m st target last) : target ≠ .undefined :=
  safe (image a) a.chain.target.checked.typed (in_.ranges ad (ABI.signature a.shape)) (admit a in_) (initialized a in_) sup done

end ViveProofs.Renderer.Views.Providers
