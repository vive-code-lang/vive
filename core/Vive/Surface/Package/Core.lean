-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.ABI
import Vive.Source.Comments
import Vive.Source.Procedure
import Vive.Source.Targets
import Vive.Surface.Frame.CallScope.Index

namespace Vive.Surface.Package

structure SourceInfo where
  disk : String
  origin : String
  functions : List String := []
  privateMembers : List String := []
  authoredSurface : Bool := false
  aliases : Std.HashMap String String := {}
  deriving Inhabited

/-- Install the physical names bound by the source loader. Private declarations
    contribute locations to diagnostics and stay out of the published names. -/
def coreNames (m : Interface) (disk : String) (headers : Frame.Callables) :
    Interface × List (String × Nat) := Id.run do
  let mut m := m
  let mut defs := []
  for (name,call) in headers.own do
    if call.origin.words.head? == some "method" && call.frame.member.isNone then continue
    unless m.members.contains name do
      m := m.noteProcedure name disk (Site.atPosition call.origin.number call.origin.column) false
      m := {m with core := m.core.insert name (memberName m.package m.name name)}
    defs := (name,call.origin.number) :: defs
  for (name,line) in headers.hidden do
    m := m.noteProcedure name disk (Site.atPosition line.number line.column) true
  return (m,defs)

/-- File and package imports share one qualifier space. Only package
    bindings enter the logical scope. File imports stay in the source
    for the file loader to resolve. -/
private structure Imports where
  bindings : Std.HashMap String String
  fileAliases : List String := []
  used : Array String := #[]

private def Imports.modules (s : Imports) := s.fileAliases.foldl (·.erase ·) s.bindings

private def Imports.read (s : Imports) (scope : Scope) (path : String) (site : Site)
    (name : String) (rest : List String) : Result (Imports × Bool) := do
  unless scope.names.contains name do
    let ["as",alias] := rest | return (s,false)
    let bindings ← bindImport path site s.bindings alias name
    return ({s with bindings,fileAliases := alias :: s.fileAliases},false)
  let other ← scope.module? name
  let alias ← match rest with
    | [] => pure (name.splitOn ".").getLast!
    | ["as",n] => pure n
    | _ => failAt path site "S_IMPORT" "expected import MODULE [as ALIAS]"
  let bindings ← bindImport path site s.bindings alias name
  return ({s with bindings,used := s.used.push other.origin},true)

private def checkFrameABI (p : Source.Procedure) (l : ProcedureLayout) (site : String) : Result Unit := do
  let actual := p.frame.formals
  let names := actual.map fun a => if a.live then a.name else a.name ++ "?"
  let "proc" :: _ :: header ← implementationHeader l names site | unreachable!
  let expected ← Source.Signature.parse header
  let slotsMatch := actual.zip expected.formals |>.all fun (a,e) =>
    a.type == e.type && a.byValue == e.byValue
  unless actual.length == p.frame.entry.length && slotsMatch &&
      p.frame.exitFields p.frame.ok == expected.exitFields expected.ok &&
      p.frame.exitFields p.frame.err == expected.exitFields expected.err do
    throw s!"{site}: {p.name} does not implement its declared physical frame"

/-- Physical Surface definitions enter the same package name and refinement
    checks as ordinary physical implementations. File imports remain Core
    dependencies, while logical imports resolve through the package scope. -/
def framedSource (scope : Scope) (m : Interface) (layouts : Std.HashMap String ABI)
    (disk : String) (unit : Source.Module) :
    Result (Source.Module × SourceInfo × List (String × Nat) × List String) := do
  let mut imports : Imports := {bindings := m.imports}
  let mut declarations := #[]
  let mut defs := #[]
  let mut names := #[]
  let mut hidden := #[]
  for d in unit.declarations do
    let site := d.header.location
    if let "import" :: name :: rest := d.header.words then
      let pos := Site.atPosition d.header.number d.header.column
      let (next,resolved) ← imports.read scope disk pos name rest
      imports := next
      if resolved then continue
    declarations := declarations.push d
    let some p := d.procedure | continue
    if d.isPrivate then continue
    let n := Source.Targets.name p.name
    let symbol := memberName m.package m.name n
    if let some abi := layouts[symbol]? then
      checkFrameABI p abi.layout site
      unless m.members[n]!.public do hidden := hidden.push symbol
    defs := defs.push (n,d.header.number)
    names := names.push symbol
  let aliases := imports.modules
  let ctx : Names := ⟨scope,{m with imports := aliases},disk,{}⟩
  declarations := declarations.map ctx.typeNames.declaration
  return ({unit with declarations},⟨disk,m.name,names.toList,hidden.toList,false,aliases⟩,
    defs.toList,imports.used.toList)

/-- Imports and implementations in physical files can be indented. Inside
    a logical body or a catalog, the same words name places or members. -/
private def ownsIndentedRows (row : Source.Rows.Row) :=
  match Source.Comments.enter row with
  | .core => Source.RowHead.begins row.slice ["codes"] &&
      (Source.catalog (Source.lineTokens row.slice)).schema?.isSome
  | _ => true

/-- Only tokenize rows that could be package directives. The common file
    prepass excludes multiline comments and delimited code families. -/
private def directives (src : String) : Array Source.Rows.Row :=
  let select := fun (s : Option Source.Rows.Row × Array Source.Rows.Row) (row : Source.Rows.Row) =>
    let head := row.slice.trimLeft
    if (head.dropPrefix? "import".toSubstring).isSome || (head.dropPrefix? "implements".toSubstring).isSome then
      if row.slice.front.isWhitespace && s.1.any ownsIndentedRows then s else (none,s.2.push row)
    else if Source.Rows.topLevel row.slice then (some row,s.2) else s
  (Source.Rows.foldVisible src select (none,#[])).2

def coreSource (scope : Scope) (m : Interface) (layouts : Std.HashMap String ABI) (disk src : String)
    (defs : List (String × Nat)) : Result (String × SourceInfo × List (String × Nat) × List String) := do
  let mut imports : Imports := {bindings := m.imports}
  let mut claims := #[]
  let mut names := #[]
  let mut hidden := #[]
  for (name,number) in defs do
    if m.members.contains name then throw s!"{disk}:{number}: use implements {name} for its declared shared signature"
    claims := claims.push (name,number)
    names := names.push m.core[name]!
  let mut edited := ""
  let mut start : String.Pos := 0
  for row in directives src do
    let site := s!"{disk}:{row.number}"
    let mut replacement := ""
    match Source.lineTokens row.slice with
    | "import" :: name :: rest =>
      let (next,resolved) ← imports.read scope disk (Site.atPosition row.number 1) name rest
      imports := next
      unless resolved do continue
    | "implements" :: n :: "in" :: actuals =>
      let symbol := memberName m.package m.name n
      let some target := layouts[symbol]? | throw s!"{site}: expected implements MEMBER in FORMALS from {m.name}"
      replacement := String.intercalate " " (← implementationHeader {target.layout with name := n} actuals site)
      claims := claims.push (n,row.number)
      names := names.push symbol
      if !m.members[n]!.public then hidden := hidden.push symbol
    | "implements" :: _ => throw s!"{site}: expected implements MEMBER in FORMALS from {m.name}"
    | _ => continue
    edited := edited ++ src.extract start row.slice.startPos ++ replacement
    start := row.slice.stopPos
  let text := if start == 0 then src else edited ++ src.extract start src.endPos
  return (text,⟨disk,m.name,names.toList,hidden.toList,false,imports.modules⟩,claims.toList,imports.used.toList)

def SourceInfo.names (info : SourceInfo) (scope : Scope) : Result Names := do
  let owner ← scope.module? info.origin
  return ⟨scope,{owner with imports := info.aliases},info.disk,{}⟩

/-- Resolve procedure references after framed bodies have been compiled under their
    authored local names. Both Core instructions and instructions from Surface bodies
    now have the same named callee operands. -/
def linkCore (ctx : Names) (unit : Source.Module) : Result Source.Module := do
  let localNames := Std.HashSet.ofList (unit.declarations.toList.filterMap fun d =>
    if d.isPrivate then d.procedure.map (Source.Targets.name ·.name) else none)
  let calls := fun (line : Source.Line) => do
    let content ← Source.Targets.mapInstruction line.content fun name => do
      if localNames.contains name then return ctx.privateNames.getD name name
      return (← ctx.resolve ((Site.atPosition line.number line.column).token name)).text
    return {line with content}
  let ds ← unit.declarations.mapM fun d => do
    if d.words.head? == some "codes" then return d
    let d ← d.mapCallback fun spec => do
      let n := Source.Targets.name spec
      if localNames.contains n then return spec
      return (← ctx.resolve ((Site.atPosition d.header.number d.header.column).token n)).text ++ spec.drop n.length
    let body ← d.body.mapM calls
    if let some p := d.procedure then
      if d.isPrivate && !ctx.privateNames.contains p.name then return {d with body}
      let n := Source.Targets.name p.name
      let symbol := (ctx.local n) ++ p.name.drop n.length
      return {d.renameProcedure symbol with body, sourceName? := some (ctx.owner.name ++ "." ++ n)}
    return {d with header := ← calls d.header,body}
  return {unit with declarations := ds}

end Vive.Surface.Package
