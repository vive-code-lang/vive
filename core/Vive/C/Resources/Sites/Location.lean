-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Sites.Parser
import Vive.C.Resources.Types
import Vive.C.Service.Body.Parser.Forwarding

/-! The receiver must be an object of the callee’s C type in the
active formal list or function prologue. A projected field follows
the nominal typedef at each member selector. -/
namespace Vive.C.Resources.Sites

open Scalar (Tokens Place)
open Objects (Variable)

def parameters (signature : String) : Option (List Variable) := do
  let result :: fn :: .symbol "(" :: args ← Scalar.Lexer.tokenize signature | none
  let (_,args) ← Service.Body.Parser.banked args
  let (_,vs,[]) ← Objects.Parser.declarations.signature (result :: fn :: .symbol "(" :: args) | none
  return vs

def variables (signature : String) (fn : WorkerSource.Function) :=
  (parameters signature).getD [] ++ (Objects.Parser.declarations.locals fn.prologue).1

private def room (vs : List Variable) (name : String) (ptr : Bool) : Option String := do
  let v ← vs.find? (·.name == name)
  guard (!v.constant && v.pointer == ptr)
  return v.ty

def field (types : Types) (ty key : String) : Option String := do
  let i ← memberIndex? key
  match ← types.lookup ty with
  | .product xs | .nullable xs => xs[i]?
  | .tagged _ cases => cases.flatten[i]?
  | .arrayPrefix backing => if i == 0 then some backing else none
  | _ => none

def type? (types : Types) (vs : List Variable) : Place → Option String
  | .name id => room vs id false
  | .deref (.name id) => room vs id true
  | .field p name => (type? types vs p).bind fun t => field types t name
  | _ => none

end Vive.C.Resources.Sites
