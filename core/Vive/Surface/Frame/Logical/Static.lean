-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family
import Vive.Surface.Bounds
import Vive.Analysis.ResultOrder

/-! Static directives select a contiguous indented body before
    ordinary layout. An enabled condition translates its children's
    columns into the containing scope. A family substitutes each
    row and expands its nested directives in source order. -/
namespace Vive.Surface.Frame.Logical
namespace Static

inductive Directive
  | condition (enabled : Bool)
  | family (selection : Family)

def compareWords? (path : String) (tokens : Array Token) (i : Nat) : Option Bool := do
  let a ← tokens[i+2]?
  let rel ← tokens[i+3]?
  let b ← tokens[i+4]?
  guard (tokens[i]!.line == a.line && a.line == rel.line && a.line == b.line)
  let cursor : Cursor := { path, tokens, pos := i }
  let (x,_) ← (Pass.finish (number a) cursor).toOption
  let c ← comparison? rel.text
  let (y,_) ← (Pass.finish (number b) cursor).toOption
  guard (x < UInt64.size && y < UInt64.size)
  let x := x.toUInt64
  let y := y.toUInt64
  return (if c.swapped then c.op.eval y x else c.op.eval x y) != c.reversed

def read (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat) : Except String (Directive × Nat) := do
  if tokens[i+1]!.text == "let" then
    let (key,v,next) ← StaticWord.read path tokens i
    return (.family ⟨#[key],#[#[v]]⟩,next)
  if tokens[i+1]!.text == "if" then
    let negated := tokens[i+2]!.text == "!"
    let pos := i + (if negated then 3 else 2)
    let t := tokens[pos]!
    match t.text with
    | "true" => return (.condition (!negated),pos+1)
    | "false" => return (.condition negated,pos+1)
    | _ =>
      let some b := compareWords? path tokens i
        | failAt path t.toSite "S_SYNTAX" "static if expects a Boolean flag or a comparison of word literals"
      return (.condition b,i+5)
  else
    let (f,c) ← Pass.finish (familyHeader (some tables) (tokens[i+1]!.text == "expand")) {path,tokens,pos := i}
    return (.family f,c.pos)

def limit (tokens : Array Token) (column pos : Nat) : Nat :=
  if h : pos+1 < tokens.size then
    if tokens[pos-1].line != tokens[pos].line && tokens[pos].column <= column then pos
    else limit tokens column (pos+1)
  else pos
termination_by tokens.size-pos

structure Region where
  stop : Nat
  shift : Nat

def region (path : String) (tokens : Array Token) (anchor : Token) (first : Nat) : Except String Region := do
  if first+1 ≥ tokens.size || tokens[first]!.column <= anchor.column || tokens[first]!.line == tokens[first-1]!.line then
    failAt path anchor.toSite "S_SYNTAX" "expected an indented static body"
  return ⟨limit tokens anchor.column (first+1),tokens[first]!.column-anchor.column⟩

/-- A local binding applies through the last sibling before the next
    outdent. Its suffix keeps the original indentation. -/
def area (path : String) (tokens : Array Token) (i first : Nat) : Except String Region :=
  if tokens[i+1]!.text == "let" then .ok ⟨limit tokens (tokens[i]!.column-1) first,0⟩
  else region path tokens tokens[i]! first

structure Level where
  column : Nat
  removed : Nat

def scope (tokens : Array Token) (i : Nat) (active : List Level) :=
  if i == 0 || tokens[i-1]!.line != tokens[i]!.line then
    active.dropWhile fun level => tokens[i]!.column <= level.column
  else active

/-- A splice ends a logical line, even when the next copy of a single
    statement has the same source line number. Only `for` opens a scope. -/
def enclose (out : Array Token) (anchor : Token) (splice : Bool) (body : Array Token) :=
  if splice then (out ++ body.pop).push (anchor.toSite.token "\n")
  else ((out.push (anchor.toSite.token "{")) ++ body.pop).push (anchor.toSite.token "}")

open scoped Vive.Analysis.ResultOrder

structure Expanded where
  tokens : Array Token
  queries : Std.HashSet String := {}

def Expanded.merge (w : Expanded) (seen : Std.HashSet String) :=
  {w with queries := w.queries.insertMany seen}

mutual

def expandWithQueries (tables : Family.Scope) (path : String) (tokens : Array Token) : Except String Expanded :=
  if tokens.any (·.text == "static") then walkWithQueries tables path tokens 0 [] #[] else .ok {tokens}
partial_fixpoint

def walkWithQueries (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat)
    (active : List Level) (out : Array Token) : Except String Expanded := do
  if i+1 ≥ tokens.size then return {tokens := out.push tokens.back!}
  let head := tokens[i]!
  let active := scope tokens i active
  let removed := (active.head?.map Level.removed).getD 0
  let anchor := {head with column := head.column-removed}
  if head.text != "static" || !["for","expand","if","let"].contains tokens[i+1]!.text then
    walkWithQueries tables path tokens (i+1) active (out.push anchor)
  else
    let (kind,first) ← read tables path tokens i
    let body ← area path tokens i first
    match kind with
    | .condition true =>
      walkWithQueries tables path tokens first (⟨head.column,removed+body.shift⟩ :: active) out
    | .condition false =>
      walkWithQueries tables path tokens body.stop active out
    | .family selection =>
      let template := rowTemplate (tokens.extract first body.stop)
      -- The final token of a named selection is the provider, after any
      -- enclosing substitution. Lists and ranges end in ']' or a number.
      let queries := if tokens[i+1]!.text == "let" then {} else tables.codes.observe (tokens[first-1]!.text) {}
      let rows ← selection.rows.foldlM (fun (acc : Expanded) row => do
        let bound := bindRow selection.names row (body.shift+removed) template
        let nested ← expandWithQueries tables path (bound.push tokens.back!)
        let tokens := enclose acc.tokens anchor (tokens[i+1]!.text != "for") nested.tokens
        return ({acc with tokens} : Expanded).merge nested.queries) {tokens := out,queries}
      if rows.queries.isEmpty then walkWithQueries tables path tokens body.stop active rows.tokens
      else
        let result ← walkWithQueries tables path tokens body.stop active rows.tokens
        return result.merge rows.queries
partial_fixpoint

end

def walk (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat)
    (active : List Level) (out : Array Token) :=
  Expanded.tokens <$> walkWithQueries tables path tokens i active out

def expand (tables : Family.Scope) (path : String) (tokens : Array Token) :=
  Expanded.tokens <$> expandWithQueries tables path tokens

end Static

def expandStatic (tables : Family.Scope) (path : String) (tokens : Array Token) :=
  Static.expand tables path tokens

end Vive.Surface.Frame.Logical
