-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.FloatingC.Hosted.Inspect
import Vive.Compiler.RenderedFloating.Workers

/-!
# Linking an ambient worker graph to the actual emitted unit

The selected graph supplies the source side of the mixed group
validator. Its C side is read from the prepared lowering's render
result at the root symbol allocated by that lowering.
-/

namespace Vive.Compiler.RenderedFloating.Hosted

open Core

structure Issued (source : Checked) (l : Native.Lowering) (root : String) where
  unit : C.TranslationUnit
  rendered : l.render = .ok unit
  image : Native.FloatingC.Hosted.Image source root (l.toModule.symbol root) unit

def inspect (p : Checked) (l : Native.Lowering) (name : String) (product := Workers.read l) :
    Result (Issued p l name) := do
  let ⟨⟨u,h⟩,bodies⟩ ← product
  return ⟨u,h,← Native.FloatingC.Hosted.inspect p name (l.toModule.symbol name) u bodies⟩

end Vive.Compiler.RenderedFloating.Hosted
