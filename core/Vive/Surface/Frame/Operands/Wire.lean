-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import Vive.Source.Selectors
import Vive.Surface.Frame.CallScope.Index
import Vive.Surface.Frame.Operands.Words

namespace Vive.Surface.Frame.Callables

def byteDeclaration? (s : Callables) (key : String) := s.byteLayouts[key]?

/-- Resolve an issued layout in its defining scope. An ordinary
    selector can wait for Core when both scopes name the same layout. -/
def byteLayoutAt? (s : Callables) (origin : Site) (name : String) (required := false) : Except String (Option Core.ByteFields) := do
  let here := s.visibleType? name
  let key := (s.scopeAt? origin).elim here (·.nominals[name]?)
  if !required && key == here then return none
  if let some d := key.bind s.byteDeclaration? then
    let layout ← Core.ByteFields.parse d.words
    return some {layout with name}
  if required || (here.bind s.byteDeclaration?).isSome then throw s!"unknown byte layout '{name}'"
  return none

def extentAt (s : Callables) (t : Token) (required := false) : Except String String := do
  unless Core.ByteFields.isExtent t.text do return t.text
  let some (name,_) := Identifier.qualified t.text | return t.text
  let some layout ← s.byteLayoutAt? t.toSite name required | return t.text
  return toString layout.extent

def byteAccess (op : String) := op == "bytes.read" || op == "bytes.write"

def fieldArgs (s : Callables) (op : String) (args : List Token) : Except String (List String) := do
  let args := if s.bodySites.isEmpty && !byteAccess op then args else
    let row := op :: args.map Token.text
    args.mapIdx fun i t =>
      if !privateName t.text || Source.operandRole row (i+1) != .selector then t else
        -- A byte field can follow a private layout name in the joined operand.
        let t := match t.role with
          | .spelling key | .groupInput key => {t with role := .qualified t.toSite (some key)}
          | _ => t
        t.callee.operandName.unquoted
  let words := args.map Token.text
  match op,args with
  | "bytes.read",_::_::t::_ | "bytes.write",_::t::_ =>
    let i := if op == "bytes.read" then 3 else 2
    if Source.operandRole (op :: words) i != .selector then return words
    let some (name,_) := Identifier.qualified t.text | return words
    let some layout ← s.byteLayoutAt? t.toSite name | return words
    return (← Core.ByteFields.fieldArgs? [layout] op words).getD words
  | _,_ => return words

/-- A transfer marker always needs a procedure signature. -/
@[inline] def primitiveOperand (op : String) (operand : Parse α) : Parse α := do
  let t ← Surface.peek
  if transferWord t.text then
    if transferOperand (← Surface.peekAt 1).text then
      Surface.parseError t "S_CALL" s!"'{t.text}' needs a visible procedure signature for '{op}'. Quote a conflicting procedure as `{op}` or pass bare operands to the primitive."
  operand

/-- Read the places, selectors and literals of a bare primitive row. -/
def primitiveArguments (s : Callables) (op : String) (operand : Parse String) :
    Parse (List String × List Token) := do
  let place := primitiveOperand op operand
  if op == "field" then
    Surface.expect "("
    let dst ← place <* Surface.expect ","
    let src ← place <* Surface.expect ","
    let site ← Surface.peek
    let selector ← declaredWord [",",")"] <* Surface.expect ")"
    let some (owner,member) := Identifier.qualified selector | return ([dst,src,selector],[])
    let name ← typeSpelling (TypeLookup.bindAt {name? := s.typeAt?} site.toSite owner)
    return ([dst,src,name ++ "." ++ member],[])
  let first := (← get).pos+1
  let bare : Parse String := if (Source.LayoutQuery.fromOp? op).isSome then do
    if (← get).pos == first then place else
      let token ← Surface.peek
      let ty ← typeWord [",",")"]
      return if token.text.front == '`' then SourceSlots.operandName ty else ty
    else if Source.Targets.storageHandler op then do
      if (← get).pos == first then typeWord [",",")"] true else place
    else place
  let wire := byteAccess op && !s.byteLayouts.isEmpty
  if !wire && s.bodySites.isEmpty && op != "pack" && op != "unpack" then return (← parseOperands id bare,[])
  let start ← Surface.peek
  let args ← parseOperands (fun text => {start with text}) do
    let t := (← Surface.peek).placeKey
    return {t with text := ← bare}
  match s.fieldArgs op args with
  | .ok words => return (words,args)
  | .error msg => syntaxError start msg

end Vive.Surface.Frame.Callables
