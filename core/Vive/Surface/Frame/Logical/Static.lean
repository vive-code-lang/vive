-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Static.Elements
import Vive.Analysis.ResultOrder

/-! Static directives select a contiguous indented body before
    ordinary layout. An enabled condition translates its children's
    columns into the containing scope. A family substitutes each
    row and expands its nested directives in source order. -/
namespace Vive.Surface.Frame.Logical
namespace Static

inductive Directive
  | condition (test : Option Bool)
  | family (selection : Family)

/-- A value named `static` may precede the `else` of an expression. -/
def alternative (tokens : Array Token) (i : Nat) :=
  tokens[i+1]!.text == "else" && tokens[i+1]!.line == tokens[i]!.line &&
    (i == 0 || tokens[i-1]!.line != tokens[i]!.line)

def read (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat) : Except String (Directive × Nat) := do
  if FamilyDirective.operation tokens i == "let" then
    let (key,v,next) ← StaticWord.read (Thunk.pure (.ok tables.codes)) path tokens i
    return (.family ⟨#[key],#[#[v]]⟩,next)
  if tokens[i+1]!.text == "if" then
    let (n,first) ← StaticWord.atLine (Thunk.pure (.ok tables.codes)) path tokens tokens[i]!.toSite (i+2)
    return (.condition (some (n != 0)),first)
  else if tokens[i+1]!.text == "else" then
    return (.condition none,i+2)
  else
    let (f,c) ← Pass.finish (familyHeader (some tables) (tokens[i+1]!.text == "expand")) {path,tokens,pos := i}
    return (.family f,c.pos)

abbrev limit := Rows.indented

structure Region where
  stop : Nat
  shift : Nat

def region (path : String) (tokens : Array Token) (anchor : Token) (first : Nat) : Except String Region := do
  if first+1 ≥ tokens.size || tokens[first]!.column <= anchor.column || tokens[first]!.line == tokens[first-1]!.line then
    failAt path anchor.toSite "S_SYNTAX" "expected an indented static body"
  return ⟨limit tokens anchor.column first,tokens[first]!.column-anchor.column⟩

/-- A local binding applies through the last sibling before the next
    outdent. Its suffix keeps the original indentation. -/
def area (path : String) (tokens : Array Token) (i first : Nat) : Except String Region :=
  if FamilyDirective.operation tokens i == "let" then .ok ⟨limit tokens (tokens[i]!.column-1) first,0⟩
  else region path tokens tokens[i]! first

structure Level where
  column : Nat
  removed : Nat
  stop : Nat
  test : Option Bool

/-- An else can follow several closing levels. Only the if ending here
    at its own column supplies a test. An else itself supplies none. -/
def choose (path : String) (head : Token) (i : Nat) (levels : List Level) : Option Bool → Except String Bool
  | some b => .ok b
  | none =>
    let level := levels.find? fun l => l.column == head.column && l.stop == i
    StaticWord.otherwise path head.toSite (level.bind (·.test))

def scope (i : Nat) (active : List Level) := active.dropWhile (·.stop <= i)

/-- A copy needs new identities only if it contains private bindings.
    Names in scope at the selector still belong to their enclosing invocation. -/
def copyScope (tables : Family.Scope) (line : Nat) (ts : Array Token) : Option PrivateRoots :=
  if ts.any (fun t => privateName t.text || privateMember t) then some (tables.privateRoots line)
  else none

/-- Registered symbols are prefix-free (see `privateIndexed_address`).
    A symbol may have an interpolated suffix, so check its predecessor. -/
def copyName (outer : PrivateRoots) (stamp key : String) : String :=
  if !privateName key || (outer.get.getLE? key).any (fun root => key.startsWith root) then key
  else Identifier.privatePrefix ++ stamp ++ key.drop Identifier.privatePrefix.length

def copyToken (outer : PrivateRoots) (stamp : String) (t : Token) : Token :=
  match t.role with
  | .member key => {t with role := .member (copyName outer stamp key)}
  | _ => {t with text := copyName outer stamp t.text}

def copiedBody (outer : Option PrivateRoots) (line n : Nat) (body : Array Token) :=
  if n == 0 || outer.isNone then body
  else body.map (copyToken (outer.getD (.pure {})) s!"s{line}_{n}_")

/-- A splice ends a logical line, even when the next copy of a single
    statement has the same source line number. Only `for` opens a scope. -/
def enclose (out : Array Token) (anchor : Token) (splice : Bool) (body : Array Token)
    (outer : Option PrivateRoots) (n : Nat) :=
  let body := copiedBody outer anchor.line n body
  if splice then (out ++ body.pop).push (anchor.toSite.token "\n")
  else ((out.push (anchor.toSite.token "{")) ++ body.pop).push (anchor.toSite.token "}")

/-- Parentheses can place an ordinary value named `static` on a fresh
    physical line. Directive recognition resumes at the next logical row. -/
def written (ts : Array Token) (first last removed : Nat) :=
  let row := ts.extract first last
  if removed == 0 then row else row.map fun t => {t with column := t.column-removed}

open scoped Vive.Analysis.ResultOrder

mutual

def expandWithQueries (tables : Family.Scope) (path : String) (tokens : Array Token) : Except String Expanded :=
  if tokens.any (·.text == "static") then walkWithQueries tables path tokens 0 [] #[] else .ok {tokens}
partial_fixpoint

def walkWithQueries (tables : Family.Scope) (path : String) (tokens : Array Token) (i : Nat)
    (levels : List Level) (out : Array Token) : Except String Expanded := do
  if i+1 ≥ tokens.size then return {tokens := out.push tokens.back!}
  let head := tokens[i]!
  let active := scope i levels
  let removed := (active.head?.map Level.removed).getD 0
  let anchor := {head with column := head.column-removed}
  if head.text != "static" || !(["for","expand","if","let"].contains (FamilyDirective.operation tokens i) || alternative tokens i) then
    let last := Rows.stop tokens i
    let row ← Elements.row tables path (written tokens i last removed)
    let out := out ++ row.tokens
    if row.queries.isEmpty then walkWithQueries tables path tokens last active out
    else
      let result ← walkWithQueries tables path tokens last active out
      return result.merge row.queries
  else
    let (kind,first) ← read tables path tokens i
    let body ← area path tokens i first
    let queries := observations tables.codes tokens i first
    match kind with
    | .condition test =>
      let enabled ← choose path head i levels test
      let level := Level.mk head.column (removed+body.shift) body.stop test
      let pos := if enabled then first else body.stop
      if queries.isEmpty then walkWithQueries tables path tokens pos (level :: active) out
      else
        let result ← walkWithQueries tables path tokens pos (level :: active) out
        return result.merge queries
    | .family selection =>
      let source := tokens.extract first body.stop
      -- A loop block already has a new lexical scope on each row.
      let splice := tokens[i+1]!.text != "for"
      let outer := if splice then copyScope tables anchor.line source else none
      let template := rowTemplate source
      let rows ← selection.rows.zipIdx.foldlM (fun (acc : Expanded) (row,n) => do
        let bound := bindRow selection.names row (body.shift+removed) template
        let nested ← expandWithQueries (tables.withRow selection.names row) path (bound.push tokens.back!)
        let tokens := enclose acc.tokens anchor splice nested.tokens outer n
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
