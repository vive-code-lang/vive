-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Emitted
import Vive.Core.Native.FloatingC.Group.Members

namespace Vive.Compiler.RenderedFloating
open Core

/-- One set of parsed definitions for the direct and optimized readings
    of a mixed call group. Its type ties the index to the issued text. -/
structure Workers (l : Native.Lowering) extends Rendered.Emitted l where
  bodies : Native.FloatingC.Group.Member.Index unit.definitions

def Workers.read (l : Native.Lowering) (product := Rendered.Emitted.read l) : Result (Workers l) :=
  product.map fun e => ⟨e, .prepare _ e.unit.definitions⟩

end Vive.Compiler.RenderedFloating
