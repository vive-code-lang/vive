-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers
import Vive.Source.Headers.Render
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Family.Render

namespace Vive.Surface.Driver.TemplateDeclarations
open Lean

structure Scope where
  parent : Nat := 0
  indent : Nat
  bindings : Frame.Substitution.Bindings
  selector : String := ""
  rows? : Option (Array (Array String)) := none
  definitions : Array String := #[]
  columns : Std.HashMap String (List String) := {}
  deriving Inhabited

structure Scopes where
  groups : Array Scope := #[]
  sites : Array Nat := #[]

def Scopes.at? (g : Scopes) (i : Nat) := g.sites[i]?.map fun k => g.groups[k]!

private def Scope.loop (g : Scope) (path : String) (tokens : Array Token)
    (catalog : String → Option (Frame.Codes × String)) (needed : Bool) : Option Scope := do
  let (b,c) ← (Pass.finish (Frame.Family.loopHead true false) {path,tokens}).toOption
  let arity := b.fields.size
  let rows? := do
    let (key,_) ← (Pass.finish (reference <* expect "<eof>") c).toOption
    let (codes,name) ← catalog key.text
    (({codes} : Frame.Family.Scope).rows name (b.tuple || arity > 1) arity).toOption
  let mut bindings := g.bindings
  for key in Frame.Family.boundNames true b.names.toList do
    let name := Frame.Family.unbraced key
    bindings := bindings.insert name name
  let mut columns := g.columns
  if needed then
    let rows := rows?.getD <| ((Pass.finish (Frame.Family.literal arity) c).toOption.map (·.1)).getD #[]
    for i in [:arity] do
      let name := Frame.Family.unbraced b.fields[i]!
      if name != "_" then columns := columns.insert name (rows.toList.filterMap (·[i]?))
  return {g with bindings,columns,rows?}

/-- Keep one symbolic copy of each declaration block. A named collection
    contributes the rows it binds without multiplying the emitted headings. -/
def scopes (f : Frame.DeclarationFamily) (identity : Thunk Frame.Substitution.Bindings)
    (needed : Bool) (catalog : String → Option (Frame.Codes × String)) : Scopes := Id.run do
  if f.statements || !f.body.any (fun s => Frame.FamilyDirective.starts (s.toSubstring.drop f.indent) "static") then
    return {}
  let mut groups : Array Scope := #[{indent := f.indent,bindings := identity.get}]
  let mut sites := Array.replicate f.body.size 0
  for i in [:f.body.size] do
    let parent := sites[i]!
    let g := groups[parent]!
    let s := f.body[i]!.toSubstring.drop g.indent
    let some op := Frame.FamilyDirective.control? s | continue
    let (next,.ok raw) := f.selector i | continue
    let tokens := Frame.rowTemplate raw
    let selector := " ".intercalate <| (f.body.extract i next).toList.flatMap Source.tokens
    if op == "let" then
      let .ok (key,_) := Frame.StaticWord.binder f.file tokens 0 | continue
      let name := Frame.Family.unbraced key
      groups := groups.set! parent {g with
        bindings := g.bindings.insert name name
        definitions := g.definitions.push selector}
      continue
    let first := Frame.FamilyBody.next f.body Frame.FamilyBody.content next
    let some line := f.body[first]? | continue
    let indent := Frame.FamilyBody.padding line
    unless indent > g.indent do continue
    let stop := Frame.FamilyBody.nextStart f.body
      (fun row => Frame.FamilyBody.content row && Frame.FamilyBody.padding row < indent) first
    let scope : Scope := {parent,indent,selector,bindings := g.bindings,columns := g.columns}
    let some scope := if op == "for" then scope.loop f.file tokens catalog needed else some scope | continue
    for j in [next:stop] do sites := sites.set! j groups.size
    groups := groups.push scope
  return {groups,sites}

def Scopes.line (g : Scopes) (f : Frame.DeclarationFamily) (identity : Thunk Frame.Substitution.Bindings)
    (i : Nat) (s : String) :=
  let scope := g.at? i
  let indent := scope.elim f.indent (·.indent)
  if s.contains '{' then
    let bindings := scope.elim identity.get (·.bindings)
    (f.row i bindings).text.drop (indent - f.indent)
  else s.drop indent

def dataHead (row : Substring) :=
  Source.Headers.productHead row || Source.codesHead row || Source.staticTable row

/-- Use the same reader as admission for a family whose field groups,
    defaults and code labels are available before instantiation. -/
def dataHeaders (source file : String) (roles : Frame.PlaceTypes) (books : Frame.Codes) :
    Array Source.Declaration := Id.run do
  let ctx : Source.Headers.Context := {file := some file, exportedOnly := false, locate := id, imported := books}
  let mut env : Source.Headers.Scope := {defaults := roles}
  let mut result := #[]
  for row in Source.Rows.all source do
    unless Source.Rows.topLevel row.slice && dataHead row.slice do continue
    let .ok (next,.group _ ds) := ctx.plan env row | continue
    result := result ++ ds
    env := next
  return result

def dataTypes (d : Source.Declaration) : String × List String :=
  match (Source.recordModifiers d.header.words).2.2 with
  | ["type",name,"=",ty] => (name,[ty])
  | ["static","table",name] => (name,[])
  | _ :: name :: rest =>
    let members := Source.recordMembers rest
    let types := members.fields.filterMap fun w =>
      if w.contains ':' then some ((w.dropWhile (· != ':')).drop 1) else none
    (name,members.anchor.toList ++ types)
  | _ => ("",[])

/-- Preserve the boundary in a composed name such as `{op}_bytes`.
    A literal `op_bytes` would publish a different name. -/
private def spelling (row name : String) := Id.run do
  unless row.contains '{' do return name
  let raw := (Source.nominalHeader (Source.nominalTokens row.toSubstring)).2
  let words := (Source.recordModifiers raw).2.2
  let key := words[if words.head?.any (["asm","static"].contains ·) then 2 else 1]?.getD ""
  let key := key.takeWhile fun c => c != '<' && c != ':' && c != '('
  let root := name.takeWhile (· != '<')
  return if key.contains '{' && key != "{" ++ root ++ "}" then key ++ name.drop root.length else name

private def dataText (source : String) (d : Source.Declaration) :=
  let name := (dataTypes d).1
  let words := d.nominalWords.replace name (spelling source name)
  let rows := d.body.toList.map fun line => "  " ++ " ".intercalate line.words
  "\n".intercalate (" ".intercalate words :: rows)

abbrev Heading := Nat × String × Bool × Frame.Logical.Header

private structure Declarations where
  headers : Array Json := #[]
  data : Array String := #[]
  selections : List Json := []
  deriving Inhabited

private def Declarations.addTo (d : Declarations) (row : Json) (defs : Array String) : Json := Id.run do
  let mut out := row
  unless defs.isEmpty do out := out.setObjVal! "bindings" (toJson defs)
  unless d.headers.isEmpty do out := out.setObjVal! "headers" (.arr d.headers)
  unless d.data.isEmpty do out := out.setObjVal! "data" (toJson d.data)
  unless d.selections.isEmpty do out := out.setObjVal! "selections" (toJson d.selections)
  return out

def Scopes.report (g : Scopes) (row : Json) (source : Array String) (spell : Frame.TypeNames) (headers : Array Heading)
    (data : Array Source.Declaration) : Json := Id.run do
  if headers.isEmpty && data.isEmpty then return row
  let mut output : Array Declarations := Array.replicate (max 1 g.groups.size) {}
  for (site,form,visible,h) in headers do
    let .ok (name,fields) := headerFields h spell | continue
    let name := spelling source[site]! name
    let json := Json.mkObj <| [("name",toJson name),("header",toJson form),("public",toJson visible)] ++ fields
    output := output.modify (g.sites[site]?.getD 0) fun d => {d with headers := d.headers.push json}
  for decl in data do
    let site := decl.header.number-1
    let group := g.sites[site]?.getD 0
    output := output.modify group fun d => {d with data := d.data.push (dataText source[site]! decl)}
  for j in [1:g.groups.size] do
    let i := g.groups.size - j
    let scope := g.groups[i]!
    let entry := Json.mkObj <| [("selector",toJson scope.selector)] ++ Json.opt "rows" scope.rows?
    let item := output[i]!.addTo entry scope.definitions
    output := output.modify scope.parent fun d => {d with selections := item :: d.selections}
  return output[0]!.addTo row (g.groups[0]?.elim #[] (·.definitions))

end Vive.Surface.Driver.TemplateDeclarations
