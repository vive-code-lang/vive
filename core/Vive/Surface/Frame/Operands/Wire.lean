-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import Vive.Source.Selectors
import Vive.Surface.Frame.CallScope.Index
import Vive.Surface.Frame.Operands.Words

namespace Vive.Surface.Frame.Callables

def byteDeclaration? (s : Callables) (key : String) := s.byteLayouts[key]?

/-- Resolve an issued layout in its defining scope. An ordinary
    selector can wait for Core when both scopes name the same layout. -/
def byteLayoutAt? (s : Callables) (origin : Site) (name : String) (required := false) :
    Except String (Option Core.ByteFields) := do
  let here := s.visibleType? name
  let key := (s.scopeAt? origin).elim here (·.nominals[name]?)
  if !required && key == here then return none
  if let some d := key.bind s.byteDeclaration? then
    let layout ← d.get
    return some {layout with name}
  if required || (here.bind s.byteDeclaration?).isSome then throw s!"unknown byte layout '{name}'"
  return none

/-- A bound place can use the same field name as this layout query. -/
def extentAt (s : Callables) (t : Token) (required := false) : Except String (Option UInt64) := do
  unless Core.ByteFields.isExtent t.text do return none
  let some (name,_) := Identifier.qualified t.text | return none
  return (← s.byteLayoutAt? t.toSite name required).map (·.extent)

def byteAccess (op : String) := op == "bytes.read" || op == "bytes.write"

/-- The fourth operand distinguishes an explicit offset and format. -/
private def namedByteField? (op : String) (args : List Token) (words : List String) :
    Option (Token × String) := do
  guard (byteAccess op)
  let slot := if op == "bytes.read" then 3 else 2
  guard (Source.operandRole (op :: words) slot == .selector)
  let field ← args[slot-1]?
  let (name,_) ← Identifier.qualified field.text
  return (field,name)

structure PrimitiveArgs where
  words : List String
  tokens : List Token := []

def fieldArgs (s : Callables) (op : String) (args : List Token) : Except String PrimitiveArgs := do
  let written := args
  let args := if s.bodySites.isEmpty && !byteAccess op then args else
    let row := op :: args.map Token.text
    args.mapIdx fun i t =>
      if !privateName t.text || Source.operandRole row (i+1) != .selector then t else
        -- A byte field can follow a private layout name in the joined operand.
        let t := match t.role with
          | .spelling key | .groupInput key => {t with role := .qualified t.toSite (some key)}
          | _ => t
        t.callee.operandName.unquoted
  let row : PrimitiveArgs := {words := args.map Token.text, tokens := written}
  let some (t,name) := namedByteField? op args row.words | return row
  let some layout ← s.byteLayoutAt? t.toSite name | return row
  return {row with words := (← Core.ByteFields.fieldArgs? [layout] op row.words).getD row.words}

/-- A transfer marker always needs a procedure signature. -/
@[inline] def primitiveOperand (op : String) (operand : Parse α) : Parse α := do
  let t ← Surface.peek
  if transferWord t.text then
    if transferOperand (← Surface.peekAt 1).text then
      Surface.parseError t "S_CALL" s!"'{t.text}' needs a visible procedure signature for '{op}'. Quote a conflicting procedure as `{op}` or pass bare operands to the primitive."
  operand

/-- Read the places, selectors and literals of a bare primitive row. -/
def primitiveArguments (s : Callables) (op : String) (operand : Parse String) : Parse PrimitiveArgs := do
  let place := primitiveOperand op operand
  let located (read : Parse String) : Parse Token := do
    let t := (← Surface.peek).placeKey
    return {t with text := ← read}
  if op == "field" then
    Surface.expect "("
    let dst ← located place <* Surface.expect ","
    let src ← located place <* Surface.expect ","
    let site ← located (declaredWord [",",")"]) <* Surface.expect ")"
    let selector := site.text
    let tokens := [dst,src,site]
    let some (owner,member) := Identifier.qualified selector | return {words := [dst.text,src.text,selector],tokens}
    let name ← typeSpelling (TypeLookup.bindAt {name? := s.typeAt?} site.toSite owner)
    return {words := [dst.text,src.text,name ++ "." ++ member],tokens}
  let first := (← get).pos+1
  let query := (Source.LayoutQuery.fromOp? op).isSome
  let bare : Parse String := if query then do
    if (← get).pos == first then place else
      let token ← Surface.peek
      let ty ← typeWord [",",")"]
      return if token.text.front == '`' then SourceSlots.operandName ty else ty
    else if Source.Targets.storageHandler op then do
      if (← get).pos == first then typeWord [",",")"] true else place
    else place
  let wire := byteAccess op && !s.byteLayouts.isEmpty
  if !wire && !query && s.bodySites.isEmpty && op != "pack" && op != "unpack" then return {words := ← parseOperands id bare}
  let start ← Surface.peek
  let args ← parseOperands (fun text => {start with text}) (located bare)
  match s.fieldArgs op args with
  | .ok row => return row
  | .error msg => syntaxError start msg

end Vive.Surface.Frame.Callables
