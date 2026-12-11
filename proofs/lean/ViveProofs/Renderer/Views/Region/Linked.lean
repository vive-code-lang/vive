-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers
import ViveProofs.Renderer.Views.Region.Public

/-!
# An authorized public export with arithmetic regions enabled

The actual runtime header selects the compiler and byte-order
macros, word conversion and ABI range helpers. On admitted
arguments the public call has exactly the lexical program's
observable results and effects. An optional IEEE environment
check can decline before dispatching a worker.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core Reference
open C.Views.Runtime (Environment Active active?)
open C.Views (Heap Helpers)
open C.Views.Ambient (Services)
open Compiler.Rendered.Authority (Preview)
open Compiler.Rendered.Views.Arithmetic (emit configuredEmit)
open Compiler.Rendered.Views.Region (strip)
open Providers (wrapper Meaning)
open Native.ViewC.Foreign (Supplies catalog)
variable {cfg : Environment} {header : String} {σ : Type} {h : ABI.Caller}

def Linked (product : C.Export) (service : Services σ) (h : ABI.Caller) (heap : Heap) (st : σ)
    (cfg : Environment) (header : String) (macros : C.Scalar.Helpers) (out : ABI.Result) (last : σ) (control := true) : Prop :=
  match C.Views.Runtime.Parser.library cfg.clang header,active? cfg h.bigEndian header with
  | some lib,some rt => Visit product service h heap st (lib.link macros) out last rt.host control
  | _,_ => out = .undefined ∧ last = st

variable (service : Services σ) (rt : C.Views.Runtime.Checked cfg.clang header)
  (compiled : Active cfg h.bigEndian header) (active : C.Preprocessor.Arithmetic.enabled compiled.source.macros)
include rt compiled active

theorem linked (product : C.Export) :
    Linked product service h heap st cfg header macros out last ctrl ↔
      Visit product service h heap st (rt.library.link macros) out last ⟨some h.bigEndian,true⟩ ctrl := by
  rw [Linked,rt.parsed,Packed.selected compiled]
  simp only [both_orders compiled active]

variable (s : Surface.Selected input text registry root) (preview : Preview req input s.graph root)
  (grants : preview.names ⊆ given_) (speed : C.Preprocessor.Speed.enabled compiled.source.macros = fast)
  (a : Compiler.Rendered.Views.Region.Artifact req s.graph target root (emit true (some fast) (.ok preview.product)))
  (sup : Supplies (catalog s.graph) service.external)

omit rt in
include grants speed in
theorem issued : configuredEmit cfg.settings compiled.source.macros ((req.withGrants given_).emit input root) = .ok a.product := by
  rw [Exports.Authority.includes preview s.reachableNamed grants,Compiler.Rendered.Views.Arithmetic.issued,active,speed]
  exact a.generated

theorem range_refusal (bad : ¬ C.Views.Admitted h.addresses (wrapper a.ordinary).regions) :
    Linked a.product service h heap st cfg header macros out last ↔
      out = .returned (ABI.decline (wrapper a.ordinary)) heap ∧ last = st := by
  simp only [linked service rt compiled active,Visit,a.stripped,Providers.reject a.ordinary bad (Runtime.linked rt macros)]
  simp [eq_comm]

include sup in
theorem lexical (ok : ABI.Supplied (wrapper a.ordinary) h m) :
    Linked a.product service h m.regions st cfg header macros (.returned reply heap) last ↔
      Meaning s a.ordinary policy (oracle s.graph service) h m st reply heap last := by
  rw [linked service rt compiled active]
  unfold Meaning
  rw [Exports.Hosted.retained_with s a.ordinary.selected rfl]
  exact history_iff a service ok (Runtime.linked rt macros) sup

include sup grants speed in
theorem authorized (ok : ABI.Supplied (wrapper a.ordinary) h m) :
    configuredEmit cfg.settings compiled.source.macros ((req.withGrants given_).emit input root) = .ok a.product ∧
    (Linked a.product service h m.regions st cfg header macros (.returned reply heap) last ↔
      Meaning s a.ordinary policy (oracle s.graph service) h m st reply heap last) :=
  ⟨issued compiled active s preview grants speed a,lexical service rt compiled active s preview a sup ok⟩

include sup grants speed in
theorem authorized_control (ok : ABI.Supplied (wrapper a.ordinary) h m)
    (cert : C.Floating.Control.Certificate arch ieee registers) (r : C.Floating.Control.Registers) :
    configuredEmit cfg.settings compiled.source.macros ((req.withGrants given_).emit input root) = .ok a.product ∧
    (Linked a.product service h m.regions st cfg header macros (.returned reply heap) last (cert.gate.test r) ↔
      if ABI.Eligible (wrapper a.ordinary) arch.target r then
        Meaning s a.ordinary policy (oracle s.graph service) h m st reply heap last
      else reply = ABI.decline (wrapper a.ordinary) ∧ heap = m.regions ∧ last = st) := by
  refine ⟨issued compiled active s preview grants speed a,?_⟩
  have plain := lexical (policy := policy) (st := st) (macros := macros) (reply := reply) (heap := heap)
    (last := last) service rt compiled active s preview a sup ok
  simp only [linked service rt compiled active,Visit,a.stripped,Providers.preflight a.ordinary cert]
  simp only [linked service rt compiled active,Visit,a.stripped] at plain
  by_cases accept : ABI.Eligible (wrapper a.ordinary) arch.target r
  · simp only [accept,↓reduceIte]
    exact plain
  · simp [accept,eq_comm,and_assoc]

end ViveProofs.Renderer.Views.Region
