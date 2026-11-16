-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Core
import Vive.Surface.Provider.Model
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Resolve.Contracts

namespace Vive.Surface.Package
open Lean

structure ModuleSpec where
  name : String
  «interface» : Option String := none
  core : Option (List String) := none
  surface : Option (List String) := none
  deriving FromJson

structure InputFile where
  disk : String
  module : String
  contents : String
  parsed : Option ParsedModule := none
  deriving Inhabited

structure Inputs where
  scope : Scope
  modules : Array Interface
  units : Array InputFile
  paths : Array String

def Inputs.usesProvider (inputs : Inputs) := inputs.units.any fun unit =>
  unit.parsed.any fun m => m.declarations.any fun d =>
    match d.value with
    | .projection .. | .function {body := .provider ..,..} | .function {body := .operation ..,..} |
      .function {body := .signature,..} => true
    | _ => false

private def readFile (root : System.FilePath) (identity file : String) : IO (String × String) := do
  let path := root / file
  let canonical ← IO.FS.realPath path
  unless canonical.toString.startsWith (root.toString ++ "/") do
    throw (IO.userError s!"{path}: source lies outside package {identity}")
  return (canonical.toString,← IO.FS.readFile canonical)

/-- Parse each manifest unit once, with the authority of its declaring module. Both
    the lexical and canonical file names enter the incremental cache's input set. -/
def inputFiles (root : System.FilePath) (identity : String) (ordinary : List String)
    (specs : List ModuleSpec) (external : List Json) : IO Inputs := do
  let root ← IO.FS.realPath root
  let mut names : Std.HashSet String := {}
  let mut disks := Std.HashSet.ofList ordinary
  let mut modules := #[]
  let mut units := #[]
  let mut paths := #[]
  let mut scope : Scope := {}
  for ext in external do scope := scope.add (← IO.ofExcept (Interface.fromApi ext)) false
  for spec in specs do
    if names.contains spec.name then throw (IO.userError s!"{identity}: duplicate module {spec.name}")
    names := names.insert spec.name
    let mut m : Interface := {package := identity,name := spec.name,path := "vive.toml"}
    if let some filename := spec.interface then
      let (path,src) ← readFile root identity filename
      paths := paths.push (root / filename).toString |>.push path
      let unit ← IO.ofExcept (parseModule filename src .interface)
      m ← IO.ofExcept ({m with path := filename}.collect unit filename false)
    for (isSurface,files) in [(false,spec.core.getD []),(true,spec.surface.getD [])] do
      for filename in files do
        if disks.contains filename then throw (IO.userError s!"{identity}: duplicate source {filename}")
        disks := disks.insert filename
        let (path,src) ← readFile root identity filename
        paths := paths.push (root / filename).toString |>.push path
        if isSurface then
          let unit ← IO.ofExcept (parseModule filename src .implementation)
          m ← IO.ofExcept (m.collect unit filename true)
          units := units.push ⟨filename,spec.name,src,unit⟩
        else
          m := coreNames m src
          units := units.push ⟨filename,spec.name,src,none⟩
    modules := modules.push m
    scope := scope.add m true
  let (closed,publicModules) ← IO.ofExcept (closeExports scope modules)
  return ⟨closed,publicModules,units,paths⟩

structure Prepared where
  scope : Scope := {}
  infos : Array SourceInfo := #[]
  coreText : Array (String × String) := #[]
  compiled : Std.HashMap String Source.Module := {}
  logical : Json := Json.mkObj []
  uses : List String := []
  rules : List Vive.Compiler.Package.CallContract := []
  paths : Array String := #[]

abbrev SourceCompiler := Array (String × ParsedModule) → TypeEnv → Std.HashMap String ProcedureLayout →
    Option Provider.Catalog → Result (Array (String × Source.Module))

private def claim (claims : Std.HashMap String String) (m : Interface) (n file : String) (line : Nat) :
    Result (Std.HashMap String String) := do
  let key := memberName m.package m.name n
  let site := s!"{file}:{line}"
  if let some previous := claims[key]? then
    throw s!"{site}: duplicate implementation of {m.name}.{n}; first at {previous}"
  return claims.insert key site

private def resolveForwards (units : Array (String × ParsedModule)) (scope : Scope) :
    Result (Array (String × ParsedModule)) := do
  let requests := units.flatMap fun (_,m) => m.declarations.filterMap fun d =>
    if d.value matches .function {body := .forwarding ..,..} then some d else none
  if requests.isEmpty then return units
  let mut entries : Resolve.Declarations := {}
  let mut editableBytes := false
  let mut count := false
  for (file,m) in units do
    let owner : Resolve.Scope := ⟨⟨file,file,"",m⟩,{},{}⟩
    for d in m.declarations do entries := entries.insert d.name.text ⟨d,owner⟩
    let facts := Profiles.unitOf file m
    editableBytes := editableBytes || facts.functions.any (fun f => (facts.roots "Bytes" f).any (·.mode == .edit))
    count := count || facts.functions.any (·.facts.count.isSome)
  for (_,m) in scope.modules do
    let owner : Resolve.Scope := ⟨⟨m.path,m.path,"",{name := textToken m.name,imports := #[],declarations := #[]}⟩,{},{}⟩
    for name in m.order do
      let n := memberName m.package m.name name
      unless entries.contains n do
        let member := m.members[name]!
        let f : FunctionDecl := {params := member.params,result := some member.result,effects := some member.effects}
        let fn ← resolvedFn ⟨scope,m,m.path,{}⟩ f
        let d := {name := {member.name with text := n},isPublic := member.public,value := .function fn : Decl}
        entries := entries.insert n ⟨d,owner⟩
  let ctx : Resolve.Forwards := ⟨entries,editableBytes,count⟩
  let mut state : Resolve.ForwardState := {}
  for d in requests do
    if let .function {body := .forwarding t _,..} := d.value then
      unless entries.contains t.text do throw s!"unknown forwarding target {t.text}"
    state := (← (ctx.resolve d.name.text).run state).2
  return units.map fun (file,m) =>
    let declarations := m.declarations.map fun d =>
      match state.resolved[d.name.text]? with
      | some fn => {d with value := .function fn}
      | none => d
    (file,{m with declarations})

def prepare (inputs : Inputs) (compile : SourceCompiler) (provider : Option Provider.Catalog) : Result Prepared := do
  let mut used : Std.HashSet String := {}
  for m in inputs.modules do
    for (_,alias) in m.imports do used := used.insert (← inputs.scope.module? alias).origin
  let mut types := #[]
  for (_,m) in inputs.scope.modules do
    types := types.push (m.path,← typeUnit inputs.scope m)
  let env ← addSignatures inputs.scope (← Elaboration.environment types)
  let mut layouts : Std.HashMap String ABI := {}
  for (_,m) in inputs.scope.modules do
    for n in m.order do
      let ab ← memberABI env m m.members[n]!
      layouts := layouts.insert ab.layout.name ab
  let mut checked : Array (String × ParsedModule) := #[]
  let mut out : Prepared := { scope := inputs.scope,paths := inputs.paths,logical := Json.mkObj <| inputs.modules.toList.map (fun m => (m.origin,m.api)) }
  let mut claims := {}
  for unit in inputs.units do
    let m ← inputs.scope.module? unit.module
    if let some parsed := unit.parsed then
      let resolved ← linked inputs.scope m unit.disk parsed
      checked := checked.push (unit.disk,resolved)
      let mut members := #[]
      let mut hidden := #[]
      for d in parsed.declarations do
        if m.members.contains d.name.text &&
          ((d.value matches .implements ..) || (d.value matches .function {body := .statements ..,..}) ||
           (d.value matches .function {body := .forwarding ..,..})) then
          claims ← claim claims m d.name.text unit.disk d.name.line
          let id := memberName m.package m.name d.name.text
          members := members.push id
          unless m.members[d.name.text]!.public do hidden := hidden.push id
      out := {out with infos := out.infos.push ⟨unit.disk,m.name,members.toList,hidden.toList,true,{}⟩}
    else
      let (text,info,defs,imports) ← coreSource inputs.scope m layouts unit.disk unit.contents
      for (n,line) in defs do claims ← claim claims m n unit.disk line
      for key in imports do used := used.insert key
      out := {out with infos := out.infos.push info, coreText := out.coreText.push (unit.disk,text)}
  for m in inputs.modules do
    for n in m.order do
      let id := memberName m.package m.name n
      unless claims.contains id do throw s!"{m.path}:{m.members[n]!.name.line}: {m.name}.{n}: missing implementation"
  let localNames := Std.HashSet.ofList (inputs.modules.toList.map (·.origin))
  let imports := used.toList.filter (!localNames.contains ·)
  let visible := localNames.union (Std.HashSet.ofList imports)
  let mut rules := #[]
  for k in visible do
    let m := inputs.scope.modules[k]!
    for n in m.order do
      if let some abi := layouts[memberName m.package m.name n]? then rules := rules.push abi.contract
  let frames := Std.HashMap.ofList (layouts.toList.map fun (n,l) => (n,l.layout))
  let compiled ← if checked.isEmpty then pure #[] else do
    let authored := Std.HashSet.ofList (checked.toList.flatMap fun (_,u) => u.declarations.toList.map (·.name.text))
    let supplement := types.filterMap fun (p,u) =>
      let ds := u.declarations.filter (!authored.contains ·.name.text)
      if ds.isEmpty then none else some (p,{u with declarations := ds})
    compile (← resolveForwards (checked ++ supplement) inputs.scope) env frames provider
  return {out with
    compiled := .ofList compiled.toList, rules := rules.toList, uses := imports.map ("module/" ++ ·)}

end Vive.Surface.Package
