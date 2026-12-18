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

private def groupLabels (ts : Array Token) (start : Nat) : List Nat := Id.run do
  let mut c : Cursor := {path := "", tokens := ts, pos := start}
  let mut names := []
  for _ in [start:ts.size] do
    let .ok _ next := localNames Surface.take c | break
    names := (next.pos-1) :: names
    let .ok true after_ := (localAnnotation *> Surface.accept ",") next | break
    c := after_
  return names

/-- The enclosing match marks only statement arms, before a static
    selection can separate those rows from their header. -/
def statementArrow? (ts : Array Token) :=
  ts.findIdx? fun t => t.isIntrinsic && t.text == "=>"

def declarationHead (ts : Array Token) :=
  Logical.Calls.inlineStart ts ((statementArrow? ts).elim 0 (·+1)) (ts.size-1)

/-- A colon can type an initializer or the final name of a declaration group.
    Find them once so argument labels in the same row stay literal. -/
def localLabels (ts : Array Token) : List Nat := Id.run do
  unless ts.any (·.text == ":") do return []
  let head := declarationHead ts
  let next := head+1
  let group? := match ts[head]!.text with
    | "let" => some (groupLabels ts next)
    | "edit" =>
      let arrow := Logical.Calls.through ts.size (fun i => ts[i]!.text != "->") next
      some (groupLabels ts (arrow+1))
    | "using" => some [Logical.Layout.Line.usingName ts head]
    | _ => none
  let mut labels := group?.getD []
  let mut initialized := false
  for j in [:ts.size] do
    let i := ts.size-1-j
    if ts[i]!.text == ":=" then
      initialized := true
      labels := (i+1) :: labels
      if ts[i+1]?.any (·.text == "move") then labels := (i+2) :: labels
    else if initialized && group?.isNone && (Logical.typedInitializer? ts i).isSome then
      labels := i :: labels
  return labels.filter fun i => ts[i+1]?.any (·.text == ":")

/-- Names sharing an annotation copy a single initializer. An
    unannotated tuple uses the ordered operands of its own head. -/
def matchDestination : Parse (Token × List Token × Option String × Bool) := do
  let (first,rest) ← if (← Surface.peekAt 1).text == ":=" then do
      pure (← parseName,[])
    else localNames parseName
  let ty ← localAnnotation
  let fresh ← acceptKeyword ":="
  unless fresh do expectKeyword "="
  return (first,rest,ty,fresh)

def localGroup (compact : Bool) : Parse LocalGroup := do
  let c ← get
  if compact && (Logical.viewInitializer? c.tokens c.pos).isSome then
    takeKeyword
    let name ← parseName
    let ty ← localAnnotation
    expectKeyword ":="
    return ⟨name,[],ty,some (← valueExpression),true⟩
  let (first,rest) ← localNames parseName
  let ty ← localAnnotation
  let initial ← if compact then expectKeyword ":=" *> (some <$> valueExpression) else pure none
  return ⟨first,rest,ty,initial,false⟩

end Vive.Surface.Frame
