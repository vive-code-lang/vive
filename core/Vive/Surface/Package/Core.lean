-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.ABI
import Vive.Source.Targets
import Vive.ControlFlow

namespace Vive.Surface.Package

structure SourceInfo where
  disk : String
  origin : String
  functions : List String := []
  privateMembers : List String := []
  authoredSurface : Bool := false
  aliases : Std.HashMap String String := {}
  deriving Inhabited

def coreNames (m : Interface) (src : String) : Interface := Id.run do
  let mut m := m
  for line in src.splitOn "\n" do
    if let "proc" :: n :: _ := Source.tokens line then
      let n := Source.Targets.name n
      m := {m with core := m.core.insert n (memberName m.package m.name n)}
  return m

private def importedModule (scope : Scope) (site name : String) (rest : List String) :
    Result (String × String) := do
  let other ← scope.module? name
  let alias ← match rest with
    | [] => pure (name.splitOn ".").getLast!
    | ["as",n] => pure n
    | _ => throw s!"{site}: expected import MODULE [as ALIAS]"
  return (alias,other.origin)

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
  let mut aliases := m.imports
  let mut declarations := #[]
  let mut defs := #[]
  let mut names := #[]
  let mut hidden := #[]
  let mut imports := #[]
  for d in unit.declarations do
    let site := d.header.location
    if let "import" :: name :: rest := d.header.words then
      if scope.names.contains name then
        let (alias,origin) ← importedModule scope site name rest
        aliases := aliases.insert alias name
        imports := imports.push origin
        continue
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
  return ({unit with declarations},⟨disk,m.name,names.toList,hidden.toList,false,aliases⟩,
    defs.toList,imports.toList)

def coreSource (scope : Scope) (m : Interface) (layouts : Std.HashMap String ABI) (disk src : String) :
    Result (String × SourceInfo × List (String × Nat) × List String) := do
  let mut aliases := m.imports
  let rows := (src.splitOn "\n").toArray
  let mut texts := #[]
  let mut claims := #[]
  let mut used := #[]
  let mut names := #[]
  let mut hidden := #[]
  for (line,idx) in rows.toList.zipIdx do
    let number := idx+1
    let site := s!"{disk}:{number}"
    let words := Source.tokens line
    let mut out := line
    match words with
    | "import" :: name :: rest =>
      if scope.names.contains name then
        let (alias,origin) ← importedModule scope site name rest
        aliases := aliases.insert alias name
        used := used.push origin
        out := ""
    | "implements" :: n :: "in" :: actuals =>
      let symbol := memberName m.package m.name n
      let some target := layouts[symbol]? | throw s!"{site}: expected implements MEMBER in FORMALS from {m.name}"
      out := String.intercalate " " (← implementationHeader {target.layout with name := n} actuals site)
      claims := claims.push (n,number); names := names.push symbol
      if !m.members[n]!.public then hidden := hidden.push symbol
    | "implements" :: _ => throw s!"{site}: expected implements MEMBER in FORMALS from {m.name}"
    | "proc" :: n :: _ =>
      let name := Source.Targets.name n
      if m.members.contains name then throw s!"{site}: use implements {name} for its declared shared signature"
      let symbol := m.core[name]!
      claims := claims.push (name,number); names := names.push symbol
    | _ => pure ()
    texts := texts.push out
  return (String.intercalate "\n" texts.toList,⟨disk,m.name,names.toList,hidden.toList,false,aliases⟩,claims.toList,used.toList)

/-- Resolve procedure references after framed bodies have been compiled under their
    authored local names. Both Core instructions and instructions from Surface bodies
    now have the same named callee operands. -/
def linkCore (scope : Scope) (info : SourceInfo) (unit : Source.Module) : Result Source.Module := do
  let owner ← scope.module? info.origin
  let ctx : Names := ⟨scope,{owner with imports := info.aliases},info.disk,{}⟩
  let localNames := Std.HashSet.ofList (unit.declarations.toList.filterMap fun d =>
    if d.isPrivate then d.procedure.map (Source.Targets.name ·.name) else none)
  let calls := fun (line : Source.Line) => do
    let words ← Source.Targets.mapM line.words fun name => do
      if localNames.contains name then return name
      return (← ctx.resolve ((Site.atPosition line.number line.column).token name)).text
    return {line with words}
  let ds ← unit.declarations.mapM fun d => do
    let body ← d.body.mapM calls
    if let some p := d.procedure then
      if d.isPrivate then return {d with body}
      let n := Source.Targets.name p.name
      let symbol := (ctx.local n) ++ p.name.drop n.length
      return {d with body,procedure := some {p with name := symbol},header := {d.header with words := d.header.words.set (if d.header.words.head? == some "policy" then 2 else 1) symbol}}
    return {d with header := ← calls d.header,body}
  return {unit with declarations := ds}

/-- Detect a mixed recursive component after both sets of implementations have been
    resolved. Core-only cycles continue through Core's normal recursion checks. -/
def checkCycles (files : Array (SourceInfo × Source.Module)) : Result Unit := do
  let mut names := #[]
  let mut ids : Std.HashMap String Nat := {}
  let mut calls : Array (Array String) := #[]
  let mut surface := #[]
  for (info,m) in files do
    let privates := Std.HashSet.ofList (m.declarations.toList.filterMap fun d =>
      if d.isPrivate then d.procedure.map (·.name) else none)
    let key := fun (n : String) => if privates.contains n then info.disk ++ "/" ++ n else n
    for d in m.declarations do
      let some p := d.procedure | continue
      let name := key p.name
      ids := ids.insert name names.size
      names := names.push name
      surface := surface.push info.authoredSurface
      let mut edges := #[]
      for ln in d.body do
        for target in Source.Targets.names ln.words do edges := edges.push (key target)
      calls := calls.push edges
  let graph : Array (List Nat) := calls.map (fun ns => ns.toList.filterMap (fun n => ids[n]?))
  let some groups := Vive.ControlFlow.components? graph | throw "invalid package call graph"
  for group in groups do
    if group.any (surface[·]!) && (group.length > 1 || group.any fun i => graph[i]!.contains i) then
      throw s!"recursive mixed call involving {String.intercalate ", " (group.map (names[·]!))}"

end Vive.Surface.Package
