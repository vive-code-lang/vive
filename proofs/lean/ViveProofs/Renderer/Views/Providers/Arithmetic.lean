-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Providers
import Vive.Compiler.Rendered.Views.Arithmetic

/-!
# Public calls with guarded arithmetic regions

The active runtime header supplies the macros for both arithmetic
regions and speed variants. A successful inspection of those definitions
binds each returned status, byte edit and host effect to the retained
source. When the header lacks either required word macro, the selection
uses the checked worker after the guarded prologue.
-/

namespace ViveProofs.Renderer.Views.Providers

open Vive Core Reference
open Compiler.Rendered.Views.Arithmetic (configuredEmit emit)
open C.Preprocessor.Arithmetic (enabled)
open C.Views.Runtime (Active Environment)
open Compiler.Rendered.Authority (Preview)
open Core.Native.ViewC.Providers (Connection)

variable {v : C.Views.Foreign.Protocol} {env : Environment} {header : String} {logic : Provider.Oracle σ}
  {host : v.Host σ} {h : ABI.Caller} (s : Surface.Selected input text registry root)
  (rt : C.Views.Runtime.Checked env.clang header) (compiled : Active env h.bigEndian header)
  (sup : Connection s.graph v logic host) (preview : Preview req input s.graph root) (grants : preview.names ⊆ given)
  (regions : enabled compiled.source.macros = region) (speed : C.Preprocessor.Speed.enabled compiled.source.macros = fast)
  (a : Compiler.Rendered.Views.Providers.Artifact req s.graph tgt root (emit region (some fast) (.ok preview.product)) v)

include grants regions speed in
theorem region_product :
    configuredEmit env.settings compiled.source.macros ((req.withGrants given).emit input root) = .ok a.product := by
  rw [Exports.Authority.includes preview s.reachableNamed grants,Compiler.Rendered.Views.Arithmetic.issued,regions,speed]
  exact a.generated

include rt sup grants regions speed in
theorem region_history (ok : ABI.Supplied (wrapper a) h m) :
    configuredEmit env.settings compiled.source.macros ((req.withGrants given).emit input root) = .ok a.product ∧
    (LinkedHistory v a.product host h m.regions st env header macros (.returned reply heap) last ↔
      Meaning s a policy logic h m st reply heap last) :=
  ⟨region_product s compiled preview grants regions speed a,lexical_history s rt compiled sup a ok⟩

include rt sup grants regions speed in
theorem region_control (ok : ABI.Supplied (wrapper a) h m)
    (cert : C.Floating.Control.Certificate arch ieee registers) (r : C.Floating.Control.Registers) :
    configuredEmit env.settings compiled.source.macros ((req.withGrants given).emit input root) = .ok a.product ∧
    (LinkedHistory v a.product host h m.regions st env header macros (.returned reply heap) last (cert.gate.test r) ↔
      if ABI.Eligible (wrapper a) arch.target r then Meaning s a policy logic h m st reply heap last
      else reply = ABI.decline (wrapper a) ∧ heap = m.regions ∧ last = st) := by
  refine ⟨region_product s compiled preview grants regions speed a,?_⟩
  unfold Meaning
  rw [Exports.Hosted.retained_with s a.selected rfl]
  exact controlled_history a rt compiled cert r ok sup

end ViveProofs.Renderer.Views.Providers
