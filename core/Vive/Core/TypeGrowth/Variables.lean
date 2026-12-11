-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core.TypeGrowth

def variables (t : Ty) (wrapped := false) : List (String × Bool) :=
  match t with
  | .var n => [(n, wrapped)]
  | .view _ e | .array _ e | .arrayPrefix _ e | .destinations e | .destination e | .cell e | .buf e | .slots e | .compact e | .ref e | .slice e => variables e true
  | .named _ args => args.flatMap (fun a => variables a true)
  | _ => []

def isGround (t : Ty) : Bool := (variables t).isEmpty

end Vive.Core.TypeGrowth
