-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.SignatureJson
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface.Driver.SignatureParameter

def value (name ty : String) (mode : ParamMode) : SignatureParameter :=
  let access := match mode with
    | .value => "val" | .view => "read" | .edit => "edit" | .take => "take"
  { name, type := ty, mode := access }

/-- A package member or a numeric scheme publishes its complete input type. -/
def declared (p : ParamDecl) : SignatureParameter :=
  value p.name.text (p.type.get!.spelling ++ (p.origin.map ("@" ++ ·.text)).getD "") p.mode

end Vive.Surface.Driver.SignatureParameter
