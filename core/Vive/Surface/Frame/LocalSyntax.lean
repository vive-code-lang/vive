-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.Operands

/-! Read one lexical group in the enclosing scope. The lowerer and
    correspondence reader each decide how to initialize its places. -/
namespace Vive.Surface.Frame

inductive LocalHead where
  | typed (operator : Nat)
  | tuple
  | other

/-- A type after the names shares one initializer. Without a type,
    the names bind successive results. A keyword retains its statement. -/
def localHead (c : Cursor) : LocalHead := Id.run do
  let ts := c.tokens
  if c.logicalFrame then
    if let some i := Logical.viewInitializer? c.tokens c.pos then return .typed i
  let next := c.pos+1
  let stop := Logical.Calls.through ts.size (fun j => placeName ts[j]!.text) next
  let typed := Logical.typedInitializer? ts (stop-1)
  if stop == next then return typed.elim .other .typed
  let tuple := ts[stop]?.any fun t => t.text == "=" || t.text == ":="
  if !tuple && typed.isNone then return .other
  let head := ts[c.pos]!.text
  if !placeName head || Logical.Calls.reserved.contains head then return .other
  return typed.elim .tuple .typed

/-- A physical frame can also declare a local table of byte descriptors. -/
def localInitializer : Parse Expr := do
  if !(← get).logicalFrame && (← peek).text == "[" then
    return ← Surface.Parser.brackets valueExpression
  valueExpression

def localAnnotation : Parse (Option String) := do
  if ← Surface.accept ":" then some <$> declaredWord [",",";","=",":="] else pure none

structure LocalGroup where
  first : Token
  rest : List Token
  ty? : Option String
  initial? : Option Expr
  capture : Bool

open scoped Vive.Surface.Pass.Recursion in
def localNames (key : Parse Token) : Parse (Token × List Token) := do
  let first ← key
  discard <| Surface.accept "?"
  let mut rest := []
  while ![":",",",";","<eof>","="].contains (← Surface.peek).text do rest := (← key) :: rest
  return (first,rest.reverse)

def localGroup (compact : Bool) : Parse LocalGroup := do
  let c ← get
  if compact && c.logicalFrame && (Logical.viewInitializer? c.tokens c.pos).isSome then
    discard Surface.take
    let name ← parseName
    let ty ← localAnnotation
    Surface.expect ":="
    return ⟨name,[],ty,some (← localInitializer),true⟩
  let (first,rest) ← localNames parseName
  let ty ← localAnnotation
  let op := if compact then ":=" else "="
  let initial ← if ← Surface.accept op then some <$> localInitializer else pure none
  return ⟨first,rest,ty,initial,false⟩

end Vive.Surface.Frame
