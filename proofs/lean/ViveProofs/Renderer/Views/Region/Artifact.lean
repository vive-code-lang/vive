-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Entry
import Vive.Compiler.Rendered.Views.Arithmetic
import ViveProofs.Exports.Authority
import ViveProofs.Renderer.Views.Region.Loop

/-!
# The arithmetic helper in an actual authorized C export

Inspection locates the worker and follows its calls to the shape
and data helpers. The runtime header supplies both its active
directives and its endian conversions. When the shape function
accepts, the requested worker publishes the bits of a stateful
fold over the indicated byte views.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive Core
open C.Views.Region (Entry)
open C.Views.Runtime (Active)
open Compiler.Rendered.Views.Arithmetic (emit configuredEmit)
open Compiler.Rendered.Authority (Preview)
open IEEE.Ambient (wordBits)

variable (s : Surface.Selected input text registry root) (preview : Preview req input s.graph root)
  (grants : preview.names ⊆ given) (rt : Active env big header)
  (active : C.Preprocessor.Arithmetic.enabled rt.source.macros)
  (speed : C.Preprocessor.Speed.enabled rt.source.macros = fast)
  (made : emit true (some fast) (.ok preview.product) = .ok chosen) (e : Entry chosen.unit symbol)
  (supplied : Inputs e.kernel.data args views m) (accepted : e.kernel.shape.admits args)
include grants active speed made supplied accepted

theorem worker {result : UInt64} :
    configuredEmit env.settings rt.source.macros ((req.withGrants given).emit input root) = .ok chosen ∧
    (e.kernel.data.publishes rt.host args host st result last ↔
      ∃ value, reduction e.kernel.data args.values views m host st value last ∧ result = wordBits value) := by
  constructor
  · rw [Exports.Authority.includes preview s.reachableNamed grants,Compiler.Rendered.Views.Arithmetic.issued,active,speed]
    exact made
  · exact output e.agrees supplied accepted rt active

end ViveProofs.Renderer.Views.Region
