-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json

namespace Vive.Surface.Operations

structure Options where
  nested : Bool := false
  lexical : Bool := false
  hostProjections : Bool := true
  deriving Inhabited

def Options.ofWire (features providerOptions : Lean.Json) : Options :=
  let enabled := fun (obj : Lean.Json) name => (obj.getObjValAs? Bool name).toOption.getD false
  {nested := enabled features "experimental_nested", lexical := enabled features "experimental_lexical",
   hostProjections := providerOptions == .null || enabled providerOptions "sourceHostBindings"}

end Vive.Surface.Operations
