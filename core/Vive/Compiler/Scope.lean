-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.WordCall
import Vive.Std.Manifest

namespace Vive.Compiler

abbrev Origin := String × Nat

structure Scope where
  frame : IR.Frame
  modules : List Source.Module
  instances : Std.HashSet (String × String) := {}

/-- Private declarations with the same spelling are qualified by the storage
    checker. Instance membership follows the authored name and canonical file. -/
def Scope.isInstance (scope : Scope) (origin name : String) : Bool :=
  scope.instances.contains (origin, (name.splitOn "@").head!)

private def reachable (edges : Std.HashMap String (List String)) (roots : List String) : Std.HashSet String := Id.run do
  let mut work := roots
  let mut seen := {}
  while !work.isEmpty do
    let node := work.head!
    work := work.tail!
    if seen.contains node then continue
    seen := seen.insert node
    work := edges[node]?.getD [] ++ work
  return seen

/-- Syntax that requires the storage vocabulary. Linked library files can
    use it without repeating the builtin import. A protocol exit or capability
    still identifies a partitioned frame even in a file with storage declarations. -/
private def storageSyntax (d : Source.Declaration) : Bool :=
  match d.words with
  | "proc" :: name :: "in" :: signature =>
    let (args, exits) := signature.span (· != "ok")
    if signature.any (fun token => token.startsWith "@" || token.startsWith "%") || exits.any (·.contains ':') then false
    else name.contains '<' || args.any (fun a =>
      a == "val" || a.contains '?' || (a.contains ':' && ![":word", ":owner", ":vacant"].any (a.endsWith ·))) ||
      d.body.any (fun ln => match WordCall.instruction ln.words with
        | "locals" :: _ | "parallel" :: _ => true
        | "call" :: _ :: arg :: _ => !["with", "else", "->"].contains arg
        | ws => ws.getLast? == some "?")
  | first :: _ => ["record", "resource", "mobile", "opaque", "type", "layouts", "bytefields",
      "map", "table", "foreign", "method", "bind"].contains first
  | [] => false

/-- A module can import storage through a dependency or supply storage to a
    library it imports. A sibling's imports grant no vocabulary to this file. -/
private def storageModules (modules : List Source.Module) : Std.HashSet String := Id.run do
  unless modules.any (fun m => m.imports.contains "storage") do return {}
  let mut imports := {}
  let mut callers : Std.HashMap String (List String) := {}
  let mut roots := []
  for m in modules do
    let name := m.file.getD ""
    imports := imports.insert name m.dependencies
    if m.imports.contains "storage" || m.declarations.any storageSyntax then roots := name :: roots
    for dep in m.dependencies do
      callers := callers.alter dep fun names => some (name :: names.getD [])
  return (reachable imports roots).union (reachable callers roots)

private def convention (storage protocol : Bool) (d : Source.Declaration) : IR.Frame := Id.run do
  if !storage then return .partitioned
  match d.words with
  | "frame" :: _ | "host" :: _ => return .partitioned
  | "proc" :: _ :: "cold" :: _ => return .partitioned
  | "proc" :: _ :: "in" :: signature =>
    let (args, exits) := signature.span (· != "ok")
    if signature.any (·.startsWith "@") || exits.any (·.contains ':') then return .partitioned
    if args.any (fun a => a.endsWith ":vacant" || (a != "-" && a != "val" && !a.contains ':')) then return .partitioned
    if storageSyntax d then return .localSlots
    let needsPartition := d.body.any fun line => match WordCall.instruction line.words with
      | "branch" :: _ | "fork" :: _ | "tail" :: _ | "dispatch" :: _ | "taildispatch" :: _ => true
      | "call" :: _ :: "with" :: _ => true
      | _ => false
    if protocol || needsPartition then return .partitioned
    return .localSlots
  | _ => return .localSlots

private def visibleImport (frame : IR.Frame) (name : String) : Bool :=
  if name == "storage" then frame == .localSlots
  else if Vive.Std.Library.all.any (·.name == name) then frame == .partitioned
  else true

private structure Binding where
  frame : IR.Frame
  origin : String
  decl : Source.Declaration

private def Binding.site (b : Binding) : Origin := (b.origin, b.decl.header.number)

private def callees (ln : Source.Line) : List String :=
  match WordCall.instruction ln.words with
  | "call" :: name :: _ | ["tail", name] => [name]
  | "fork" :: l :: r :: _ => [l,r]
  | "dispatch" :: _ :: "in" :: rest | "taildispatch" :: _ :: "in" :: rest =>
    rest.takeWhile (fun w => w != "with" && w != "->")
  | _ => []

/-- Resolve module visibility once. A word leaf used with a second calling
    convention is checked with that caller's frame. Its public source name
    continues to denote the original declaration. -/
def scopes (modules : List Source.Module) : Except String (List Scope) := do
  let storage := storageModules modules
  let mut frames : Std.HashMap Origin IR.Frame := {}
  let mut locals : Std.HashMap (String × String) Binding := {}
  let mut publics : Std.HashMap String Binding := {}
  let mut hasPartition := false
  let mut hasSlots := false
  for m in modules do
    let origin := m.file.getD ""
    let imports := m.imports
    let protocol := !imports.contains "storage" && imports.any (fun lib => Vive.Std.Library.all.any (·.name == lib))
    let mut declared := false
    for d in m.declarations do
      if let ["import", lib] := d.header.words then
        if declared && Vive.Std.Library.all.any (·.name == lib) then
          d.header.problem "imports must precede declarations"
        continue
      declared := true
      let frame := convention (storage.contains origin) protocol d
      let binding := {frame, origin, decl := d : Binding}
      frames := frames.insert binding.site frame
      if frame == .partitioned then hasPartition := true else hasSlots := true
      if let "proc" :: name :: _ := d.words then
        if let some prior := locals[(origin, name)]? then
          if prior.frame != frame then d.header.problem s!"duplicate procedure '{name}' in one module"
        locals := locals.insert (origin, name) binding
        if !d.isPrivate then
          if let some prior := publics[name]? then
            if prior.frame != frame then d.header.problem s!"duplicate procedure '{name}'"
          publics := publics.insert name binding
  let mut result := #[]
  for frame in [IR.Frame.partitioned, .localSlots] do
    if hasPartition || hasSlots then
      if frame == .partitioned && !hasPartition || frame == .localSlots && !hasSlots then continue
    else if frame != (if storage.isEmpty then .partitioned else .localSlots) then continue
    let mut specialized : Std.HashMap Origin Source.Declaration := {}
    let mut instances := {}
    if hasPartition && hasSlots then
      for m in modules do
        let origin := m.file.getD ""
        for d in m.declarations do
          if frames[(origin, d.header.number)]? != some frame then continue
          for ln in d.body do
            for name in callees ln do
              let some b := locals[(origin, name)]? <|> publics[name]? | continue
              if b.frame == frame || specialized.contains b.site then continue
              let some body := WordCall.instantiate b.frame frame b.decl |
                ln.problem s!"call to '{name}' requires a word-only leaf or a matching frame for its resources and effects"
              specialized := specialized.insert b.site body
              instances := instances.insert (b.origin, name)
    let selected := modules.map fun m =>
      let origin := m.file.getD ""
      {m with declarations := m.declarations.filterMap fun d =>
        match d.header.words with
        | ["import", name] => if visibleImport frame name then some d else none
        | _ =>
          let site := (origin, d.header.number)
          if frames[site]? == some frame then some d else specialized[site]?}
    result := result.push ⟨frame, selected, instances⟩
  return result.toList

end Vive.Compiler
