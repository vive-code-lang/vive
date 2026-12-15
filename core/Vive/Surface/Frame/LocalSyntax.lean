-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Logical.Normalize
import Vive.Surface.Frame.Operands

/-! Read one lexical group in the enclosing scope. The lowerer and
    correspondence reader each decide how to initialize its places. -/
namespace Vive.Surface.Frame

inductive LocalHead where
  | typed (operator : Nat)
  | tuple
  | store
  | other

/-- A selector needs a subscript. Without one, a width such as `u24`
    can name a procedure in the author's namespace. -/
private def dottedHead (ts : Array Token) (start : Nat) : LocalHead := Id.run do
  let mut i := start + 2
  while ts[i]?.any (·.text == ".") do i := i + 2
  let some t := ts[i]? | return .other
  match t.text with
  | "," => return .tuple
  | "=" | ":=" | "[" => return .store
  | "(" =>
    let indexed := (Logical.afterInputs? ts i).any fun j => ts[j]?.any (·.text == "[")
    return if indexed then .store else .other
  | op => return if ts[i+1]?.any (·.text == "=") && (IntegerOp.parse? op).isSome then .store else .other

/-- Brackets can also introduce an array on an exit or grants on an invocation.
    An assignment selects an indexed place even when its name is a keyword. -/
private def indexedStore (c : Cursor) (name : String) : Bool :=
  if name != "permit" && name != "yield" && !Logical.Layout.Line.exitWord name then true
  else
    let stop := Logical.Calls.through c.tokens.size
      (fun i => ![";", "="].contains c.tokens[i]!.text) (c.pos+2)
    c.tokens[stop]?.any (·.text == "=")

/-- A type after the names shares one initializer. Without a type,
    the names bind successive results. A keyword retains its statement. -/
def localHead (c : Cursor) (word : String) : LocalHead := Id.run do
  let ts := c.tokens
  let next := c.pos+1
  if word == "." then return dottedHead ts next
  if word == "[" then return if indexedStore c ts[c.pos]!.text then .store else .other
  if word == "," then return .tuple
  if word == "=" || word == ":=" then return if expandsAt ts (next+1) then .tuple else .other
  if let some i := Logical.viewInitializer? ts c.pos then return .typed i
  let stop := Logical.Calls.through ts.size (fun j => placeWord ts[j]!.text) next
  let typed := Logical.typedInitializer? ts (stop-1)
  if stop == next then return typed.elim .other .typed
  let tuple := ts[stop]?.any fun t => t.text == "=" || t.text == ":="
  if !tuple && typed.isNone then return .other
  let head := ts[c.pos]!.text
  if !placeWord head || Logical.Calls.reserved.contains head then return .other
  return typed.elim .tuple .typed

def localAnnotation : Parse (Option String) := do
  if ← Surface.accept ":" then some <$> typeWord [",",";","=",":="] else pure none

structure LocalGroup where
  first : Token
  rest : List Token
  ty? : Option String
  initial? : Option Expr
  capture : Bool

open scoped Vive.Surface.Pass.Recursion in
def localNames (key : Parse Token) : Parse (Token × List Token) := do
  let first ← key
  let mut rest := []
  while ![":",",",";","<eof>","="].contains (← Surface.peek).text do rest := (← key) :: rest
  return (first,rest.reverse)

open scoped Vive.Surface.Pass.Recursion in
private def groupLabel (i : Nat) : Parse Bool := do
  repeat
    discard <| localNames Surface.take
    if (← get).pos == i+1 then return true
    discard localAnnotation
    unless ← Surface.accept "," do return false
  return false

/-- A legal header can start with a composed word even inside an
    initializer. Replay the header context across complete words. -/
private def headerAt (ts : Array Token) (i : Nat) (pick : Nat → Nat × String) : Bool := Id.run do
  if i == 0 then return false
  if ts[i-1]!.text == ":=" then return true
  -- Opening the inputs ends any preceding header.
  let marker := ts[:i].findRev? (fun t => t.text matches "(" | "{")
  let composed := marker.any (·.text == "{")
  let mut first := if composed then 0 else i-2
  let mut q := Substitution.Qualifier.bare
  let mut assigned := false
  for j in [first:i] do
    if j < first then continue
    let (next,word) := pick j
    first := next
    if next == i && (word == ":=" || assigned && word == "move") then return true
    assigned := word == ":="
    if composed then
      q := q.after word.front fun _ => word
      if !Template.adjacent ts (next-1) then q := q.after ' ' fun _ => ""
  return q.headerName

/-- A colon can type an initializer or the final name of a declaration group.
    Read the groups before substituting names so an operand label in the
    same row keeps its literal spelling. -/
def localLabel (ts : Array Token) (i : Nat) (keyword : Nat → Nat × String) : Bool := Id.run do
  if headerAt ts i keyword then return true
  let (next,op) := keyword (Logical.Calls.inlineStart ts 0 (ts.size-1))
  let start ← match op with
    | "let" => pure next
    | "edit" =>
      let some arrow := (ts.extract next i).findIdx? (·.text == "->") | return false
      pure (next+arrow+1)
    | "using" => return i == Logical.Layout.Line.usingName ts (next-1)
    | _ => return ts.any (·.text == ":=") (i+2) && (Logical.typedInitializer? ts i).isSome
  return groupLabel i {path := "",tokens := ts,pos := start} matches .ok true _

/-- Names sharing an annotation copy a single initializer. An
    unannotated tuple uses the ordered operands of its own head. -/
def matchDestination : Parse (Token × List Token × Option String × Bool) := do
  let (first,rest) ← if (← Surface.peekAt 1).text == ":=" then do
      pure (← parseName,[])
    else localNames parseName
  let ty ← localAnnotation
  let fresh ← Surface.accept ":="
  unless fresh do Surface.expect "="
  return (first,rest,ty,fresh)

def localGroup (compact : Bool) : Parse LocalGroup := do
  let c ← get
  if compact && (Logical.viewInitializer? c.tokens c.pos).isSome then
    discard Surface.take
    let name ← parseName
    let ty ← localAnnotation
    Surface.expect ":="
    return ⟨name,[],ty,some (← valueExpression),true⟩
  let (first,rest) ← localNames parseName
  let ty ← localAnnotation
  let initial ← if compact then Surface.expect ":=" *> (some <$> valueExpression) else pure none
  return ⟨first,rest,ty,initial,false⟩

end Vive.Surface.Frame
