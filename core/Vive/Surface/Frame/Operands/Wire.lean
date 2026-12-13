-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import Vive.Surface.Frame.CallScope.Index
import Vive.Surface.Frame.Operands.Words

namespace Vive.Surface.Frame.Callables

def byteDeclaration? (s : Callables) (key : String) :=
  (s.typeOrigins.getD key []).find? (·.words.head? == some "bytefields")

/-- The containing file resolves its own operands at admission. A
    template can name a different layout, private to the issuing file. -/
private def wireAt? (s : Callables) (t : Token) : Except String (Option Core.ByteFields) := do
  let some scope := s.scopeAt? t.toSite | return none
  let some (name,_) := Identifier.qualified t.text | return none
  let key := scope.nominals[name]?
  let here := s.nominals.lookup? name
  if key == here then return none
  if let some d := key.bind s.byteDeclaration? then
    let layout ← Core.ByteFields.parse d.words
    return some {layout with name}
  if (here.bind s.byteDeclaration?).isSome then throw s!"unknown byte layout '{name}'"
  return none

def extentAt (s : Callables) (t : Token) : Except String String := do
  unless Core.ByteFields.isExtent t.text do return t.text
  let some layout ← s.wireAt? t | return t.text
  return toString layout.extent

def byteAccess (op : String) := op == "bytes.read" || op == "bytes.write"

def fieldArgs (s : Callables) (op : String) (args : List Token) : Except String (List String) := do
  let words := args.map Token.text
  match op,args with
  | "bytes.read",_::_::t::_ | "bytes.write",_::t::_ =>
    let some layout ← s.wireAt? t | return words
    return (← Core.ByteFields.fieldArgs? [layout] op words).getD words
  | _,_ => return words

def parseFields (s : Callables) (op : String) (operand : Parse String) : Parse (List String) := do
  if s.definitions.isEmpty then return ← parseOperands id operand
  let start ← Surface.peek
  let args ← parseOperands (fun text => {start with text}) do
    let t ← Surface.peek
    return {t with text := ← operand}
  match s.fieldArgs op args with
  | .ok words => return words
  | .error msg => syntaxError start msg

end Vive.Surface.Frame.Callables
