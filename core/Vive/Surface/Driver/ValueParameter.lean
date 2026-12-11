-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.SignatureJson
import Vive.Surface.Syntax.Declarations

namespace Vive.Surface.Driver.SignatureParameter

def value (name ty : String) (mode : ParamMode) : SignatureParameter :=
  let access := match mode with
    | .value => "val" | .view => "read" | .edit => "edit" | .take => "take"
  { name, type := ty, mode := access }

/-- A package member or a numeric scheme publishes its complete input type. -/
def declaredWith (spelling : TypeRef → String) (p : ParamDecl) : SignatureParameter :=
  value p.name.text (spelling p.type.get! ++ (p.origin.map ("@" ++ ·.text)).getD "") p.mode

def declared := declaredWith TypeRef.spelling

end Vive.Surface.Driver.SignatureParameter
