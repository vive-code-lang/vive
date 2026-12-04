-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers.Control
import ViveProofs.Exports.Authority
import Vive.Compiler.Rendered.Views.Profile

/-!
# Public byte calls with synchronous numerical and data providers

The authorized C product and its selected profile carry a checked
worker group, every reached provider adapter, range preflight and
the result publication. Its returned flag, values, byte edits
and host state agree with a retained lexical source execution.
-/
namespace ViveProofs.Renderer.Views.Providers
open Vive Core Reference
open C.Views.Foreign (Protocol)
open Core.Native.ViewC.Providers (Connection)
open Compiler.Rendered.Authority (Preview)
open Compiler.Rendered.Views.Providers (Artifact)
open C.Scalar.Foreign (Service responses)
open C.Views.Runtime (Environment Active)
variable {v : Protocol} {env : Environment} {header : String} {logic : Provider.Oracle σ} {host : v.Host σ} {svc : v.Service σ} {h : ABI.Caller}
variable (s : Surface.Selected input text registry root)

def Meaning (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root action v)
    (policy : RunPolicy) (logic : Provider.Oracle σ) (h : ABI.Caller) (mem : Memory) (st : σ)
    (reply : ABI.Reply) (heap : C.Views.Heap) (last : σ) :=
  ∃ obs after, Exports.Hosted.ObservedWith s a.original.decl.args.length policy logic (logical a h) mem st obs after last ∧
    ABI.Effect (wrapper a) h mem obs after reply heap

variable (rt : C.Views.Runtime.Checked env.clang header) (compiled : Active env h.bigEndian header)
include rt compiled

variable (sup : Connection s.graph v logic host)
include sup in
theorem lexical_history (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root action v)
    (ok : ABI.Supplied (wrapper a) h m) :
    LinkedHistory v a.product host h m.regions st env header macros (.returned reply heap) last ↔
      Meaning s a policy logic h m st reply heap last := by
  unfold Meaning
  rw [Exports.Hosted.retained_with s a.selected rfl]
  exact linked_history a rt compiled ok sup

include sup in
theorem permitted_history {profile : Option Bool} (preview : Preview req input s.graph root) (grants : preview.names ⊆ given)
    (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root
      (Compiler.Rendered.Views.Profile.output profile (.ok preview.product)) v) (ok : ABI.Supplied (wrapper a) h m) :
    Compiler.Rendered.Views.Profile.output profile ((req.withGrants given).emit input root) = .ok a.product ∧
      (LinkedHistory v a.product host h m.regions st env header macros (.returned reply heap) last ↔
        Meaning s a policy logic h m st reply heap last) := by
  refine ⟨?_,lexical_history s rt compiled sup a ok⟩
  rw [Exports.Authority.includes preview s.reachableNamed grants]
  exact a.generated

include sup in
theorem permitted_control {profile : Option Bool} (preview : Preview req input s.graph root) (grants : preview.names ⊆ given)
    (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root
      (Compiler.Rendered.Views.Profile.output profile (.ok preview.product)) v) (ok : ABI.Supplied (wrapper a) h m)
    (cert : C.Floating.Control.Certificate arch ieee registers) (r : C.Floating.Control.Registers) :
    Compiler.Rendered.Views.Profile.output profile ((req.withGrants given).emit input root) = .ok a.product ∧
      (LinkedHistory v a.product host h m.regions st env header macros (.returned reply heap) last (cert.gate.test r) ↔
        if ABI.Eligible (wrapper a) arch.target r then Meaning s a policy logic h m st reply heap last
        else reply = ABI.decline (wrapper a) ∧ heap = m.regions ∧ last = st) := by
  constructor
  · rw [Exports.Authority.includes preview s.reachableNamed grants]
    exact a.generated
  · unfold Meaning
    rw [Exports.Hosted.retained_with s a.selected rfl]
    exact controlled_history a rt compiled cert r ok sup

variable (supplied : Connection s.graph v logic (responses svc))
include supplied

theorem lexical_iff (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root action v)
    (ok : ABI.Supplied (wrapper a) h m) :
    (∃ n, linked v a.product svc h m.regions st n env header macros = (.returned reply heap,last)) ↔
      Meaning s a policy logic h m st reply heap last := by
  unfold Meaning
  rw [Exports.Hosted.retained_with s a.selected rfl]
  exact linked_iff a rt compiled ok supplied

theorem permitted {profile : Option Bool} (preview : Preview req input s.graph root) (grants : preview.names ⊆ given)
    (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root
      (Compiler.Rendered.Views.Profile.output profile (.ok preview.product)) v) (ok : ABI.Supplied (wrapper a) h m) :
    Compiler.Rendered.Views.Profile.output profile ((req.withGrants given).emit input root) = .ok a.product ∧
      ((∃ n, linked v a.product svc h m.regions st n env header macros = (.returned reply heap,last)) ↔
        Meaning s a policy logic h m st reply heap last) := by
  refine ⟨?_,lexical_iff s rt compiled supplied a ok⟩
  rw [Exports.Authority.includes preview s.reachableNamed grants]
  exact a.generated

omit rt compiled supplied in
theorem active (a : Compiler.Rendered.Views.Providers.Artifact req src tgt root
    (Compiler.Rendered.Views.Profile.output (some fast) (.ok raw)) v) (mode : C.Preprocessor.Speed.enabled defs = fast) :
    Compiler.Rendered.Views.Profile.active settings defs raw = some a.product := by
  obtain ⟨_,eq,got⟩ := Compiler.Rendered.Views.Profile.origin a.generated
  cases Except.ok.inj eq
  rw [Compiler.Rendered.Views.Profile.linked settings defs,mode]
  exact got

end ViveProofs.Renderer.Views.Providers
