-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.ABI
import Vive.Source.Syntax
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

private def procName (word : String) := (word.splitOn "<").head!

/-- Call operands have precise grammar positions even on parallel and split edges.
    Never rewrite a data operand, local label, generic parameter or literal text. -/
private def callIndices (body : List String) : List Nat := match body with
    | "call" :: _ | "tail" :: _ | "ranges.call" :: _ | "split.call" :: _ | "edit.call" :: _ => [1]
    | "fork" :: _ | "bind" :: _ => [1,2]
    | "match" :: "call" :: _ => [2]
    | "parallel" :: _ => 1 :: (body.zipIdx.filterMap fun (t,i) => if t == "|" then some (i+1) else none)
    | _ => []

private def mapCalls (words : List String) (resolve : String → Result String) : Result (List String) := do
  let (label,body) := Source.statement words
  let marked := callIndices body
  if marked.isEmpty then return words
  let mut out := body.toArray
  for i in marked do
    let some arg := out[i]? | continue
    let name := procName arg
    out := out.set! i ((← resolve name) ++ arg.drop name.length)
  return (label.map (· ++ ":")).toList ++ out.toList

def coreNames (m : Interface) (src : String) : Interface := Id.run do
  let mut m := m
  for line in src.splitOn "\n" do
    if let "proc" :: n :: _ := Source.tokens line then
      let n := procName n
      m := {m with core := m.core.insert n (memberName m.package m.name n)}
  return m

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
        let other ← scope.module? name
        let alias ← match rest with
          | [] => pure (name.splitOn ".").getLast!
          | ["as",n] => pure n
          | _ => throw s!"{site}: expected import MODULE [as ALIAS]"
        aliases := aliases.insert alias name
        used := used.push other.origin
        out := ""
    | "implements" :: n :: "in" :: actuals =>
      let symbol := memberName m.package m.name n
      let some target := layouts[symbol]? | throw s!"{site}: expected implements MEMBER in FORMALS from {m.name}"
      out := String.intercalate " " (← implementationHeader {target.layout with name := n} actuals site)
      claims := claims.push (n,number); names := names.push symbol
      if !m.members[n]!.public then hidden := hidden.push symbol
    | "implements" :: _ => throw s!"{site}: expected implements MEMBER in FORMALS from {m.name}"
    | "proc" :: n :: _ =>
      let name := procName n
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
    if d.isPrivate then d.procedure.map (procName ·.name) else none)
  let calls := fun (line : Source.Line) => do
    let words ← mapCalls line.words fun name => do
      if localNames.contains name then return name
      if name.startsWith "mixed_" then throw s!"{info.disk}:{line.number}: unknown or private member {owner.name}.{name}"
      return (← ctx.resolve ((Site.atPosition line.number line.column).token name)).text
    return {line with words}
  let ds ← unit.declarations.mapM fun d => do
    let body ← d.body.mapM calls
    if let some p := d.procedure then
      if d.isPrivate then return {d with body}
      let n := procName p.name
      let symbol := (ctx.local n) ++ p.name.drop n.length
      return {d with body,procedure := some {p with name := symbol},header := {d.header with words := d.header.words.set 1 symbol}}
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
        let (_,body) := Source.statement ln.words
        for i in callIndices body do
          if let some arg := body[i]? then edges := edges.push (key (procName arg))
      calls := calls.push edges
  let graph : Array (List Nat) := calls.map (fun ns => ns.toList.filterMap (fun n => ids[n]?))
  let some groups := Vive.ControlFlow.components? graph | throw "invalid package call graph"
  for group in groups do
    if group.any (surface[·]!) && (group.length > 1 || group.any fun i => graph[i]!.contains i) then
      throw s!"recursive mixed call involving {String.intercalate ", " (group.map (names[·]!))}"

end Vive.Surface.Package
