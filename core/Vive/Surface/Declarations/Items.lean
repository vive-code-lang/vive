-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Functions
import Vive.Surface.Frame.Module

namespace Vive.Surface

/-- Value callers can use a place procedure's single-word contract without
    elaborating its body. They materialize detached words for writable inputs. -/
def valueSignature? (d : Source.Declaration) : Option Decl := do
  let p ← d.procedure
  let site := Site.atPosition d.header.number d.header.column
  guard (Identifier.valid p.name)
  let sig ← Frame.valueFunction? p.frame
  let params := (sig.params.zip sig.modes).map fun ((n,ty),mode) =>
    {name := site.token n, mode, type := some (.named (site.token ty.spelling)) : ParamDecl}
  let fn := {params,result := some (.named (site.token sig.result.spelling)),body := .framed p d.body : FunctionDecl}
  return {name := site.token p.name, isPublic := !d.isPrivate, value := .function fn}

namespace Parser
open scoped Pass.Recursion

def framedFunction (path : String) : Parse (Token × DeclValue) := do
  let site ← peek
  let frame ← Frame.parseDeclaration path (some path)
  let d ← liftM <| frame.lower path (some path)
  let some f := valueSignature? d |
    parseError site "S_SIGNATURE" "expected a live word/view frame with one Word result"
  return (f.name,f.value)

def importDecl : Parse ImportDecl := do
  expect "import"
  let path ← reference
  let alias ← if ← accept "as" then identifier else pure {path with text := (path.text.splitOn ".").getLast!}
  expect ";"
  return ⟨path,alias⟩

def parseResource (_ : Token) : Parse DeclValue := do
  let finalizer ← if ← accept "using" then some <$> identifier else pure none
  expect ";"
  return .resource finalizer

def parseProjection : Parse DeclValue := do
  expect "core"; expect "{"
  let members ← commaList identifier
  expect "}"; expect "->"; let ty ← typeRef; expect ";"
  return .projection members ty

def implementation : Parse (Token × DeclValue × Option Token) := do
  expect "implements"
  let n ← identifier
  let ps ← namesInParens
  let opening ← peek
  return (n,.implements ps (← block),some opening)

@[inline] def nominal (reader : Token → Parse DeclValue) : Parse (Token × DeclValue × Option Token) := do
  discard take
  let n ← identifier
  return (n,← reader n,none)

def itemBody (path : String) (role : ModuleRole) (pub : Bool) (start : Nat) : Parse (Token × DeclValue × Option Token) := do
  let head ← peek
  if head.text == "import" then parseError head "S_IMPORT" "imports must precede declarations"
  let next := (← peekAt 1).text
  if head.text == "proc" && next != "(" then
    let (n,v) ← framedFunction path
    return (n,v,none)
  if head.text == "implements" && role == .implementation then return ← implementation
  match head.text with
  | "domain" => nominal parseDomain
  | "record" => nominal parseRecord
  | "sum" => nominal parseSum
  | "resource" => nominal parseResource
  | _ =>
    if head.text == "core" && next == "{" then
      if pub then parseError head "S_UNSUPPORTED" "checked Core projection groups must remain private"
      return (head,← parseProjection,none)
    if reserved head.text then parseError head "S_UNSUPPORTED" "declaration is outside scalar-0"
    let n ← identifier
    return (n,.function (← functionDecl pub start role),none)

def entries (name : Token) : DeclValue → Array Token
  | .projection members _ => members
  | _ => #[name]

def claimNames (seen : Std.HashSet String) (names : Array Token) : Parse (Std.HashSet String) :=
  names.foldlM (init := seen) fun prior name => do
    if prior.contains name.text then duplicate name s!"duplicate declaration {name.text}"
    return prior.insert name.text

def located (start : Nat) (pub : Bool) (n : Token) (value : DeclValue) (opening : Option Token) (after : Cursor) : Decl :=
  let last := after.tokens[after.pos-1]!
  let bodySpan := match value with
    | .function f => f.bodySpan
    | _ => opening.map (·,last)
  {name := n,isPublic := pub,value,span := (after.tokens[start]!,last),bodySpan}

def valueItem (path : String) (role : ModuleRole) (seen : Std.HashSet String) : Parse (Decl × Std.HashSet String) := do
  let start := (← get).pos
  let pub ← accept "pub"
  let (name,value,opening) ← itemBody path role pub start
  let updated ← claimNames seen (entries name value)
  return (located start pub name value opening (← get),updated)

end Parser
end Vive.Surface
