-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import Vive.Surface.Frame.CallScope.Index
import Vive.Surface.Frame.Operands.Words

namespace Vive.Surface.Frame.Callables

def byteDeclaration? (s : Callables) (key : String) :=
  (s.typeOrigins.getD key []).find? (·.words.head? == some "bytefields")

/-- A template's literal layout belongs to its issuer. Resolve a
    layout extent now when no record at this site can supply it. -/
private def wireAt? (s : Callables) (t : Token) (required := false) : Except String (Option Core.ByteFields) := do
  let some (name,_) := Identifier.qualified t.text | return none
  let here := s.nominals.lookup? name <|> if s.knowsType name then some name else none
  let key := (s.scopeAt? t.toSite).elim here (·.nominals[name]?)
  if !required && key == here then return none
  if let some d := key.bind s.byteDeclaration? then
    let layout ← Core.ByteFields.parse d.words
    return some {layout with name}
  if required || (here.bind s.byteDeclaration?).isSome then throw s!"unknown byte layout '{name}'"
  return none

def extentAt (s : Callables) (t : Token) (required := false) : Except String String := do
  unless Core.ByteFields.isExtent t.text do return t.text
  let some layout ← s.wireAt? t required | return t.text
  return toString layout.extent

def byteAccess (op : String) := op == "bytes.read" || op == "bytes.write"

def fieldArgs (s : Callables) (op : String) (args : List Token) : Except String (List String) := do
  let words := args.map Token.text
  match op,args with
  | "bytes.read",_::_::t::_ | "bytes.write",_::t::_ =>
    let some layout ← s.wireAt? t | return words
    return (← Core.ByteFields.fieldArgs? [layout] op words).getD words
  | _,_ => return words

/-- A primitive takes bare operands. Never join a mode and its
    operand into a different place name. -/
def primitiveArguments (s : Callables) (op : String) (operand : Parse String) :
    Parse (List String × List Token) := do
  let bare : Parse String := do
    let t ← Surface.peek
    if transferWord t.text then
      if transferOperand (← Surface.peekAt 1).text then
        Surface.parseError t "S_CALL" s!"'{t.text}' needs a visible procedure signature for '{op}'. Quote a conflicting procedure as `{op}` or pass bare operands to the primitive."
    operand
  let wire := byteAccess op && !s.definitions.isEmpty
  if !wire && s.bodySites.isEmpty then return (← parseOperands id bare,[])
  let start ← Surface.peek
  let args ← parseOperands (fun text => {start with text}) do
    let t ← Surface.peek
    return {t with text := ← bare}
  if !wire then return (args.map Token.text,args)
  match s.fieldArgs op args with
  | .ok words => return (words,args)
  | .error msg => syntaxError start msg

end Vive.Surface.Frame.Callables
