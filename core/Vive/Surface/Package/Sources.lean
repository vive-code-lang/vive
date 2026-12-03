-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Core
import Vive.Source.Module
import Vive.Surface.Provider.Model
import Vive.Surface.Elaboration.Environment
import Vive.Surface.Resolve.Contracts
import Vive.Surface.Pipeline
import Vive.Surface.Frame.Module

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
  framed : Option Frame.Pending := none
  definitions : List (String × Nat) := []
  deriving Inhabited

structure Inputs where
  scope : Scope
  modules : Array Interface
  units : Array InputFile
  paths : Array String
  frameCalls : Std.HashMap String Frame.Callable

def Inputs.usesProvider (inputs : Inputs) := inputs.units.any fun unit =>
  unit.parsed.any fun m => m.declarations.any fun d =>
    match d.value with
    | .projection .. | .function {body := .provider ..,..} | .function {body := .operation ..,..} |
      .function {body := .signature,..} => true
    | _ => false

private def readFile (overlay : Std.HashMap String String) (root : System.FilePath) (identity file : String) : IO (String × String) := do
  let path := root / file
  let canonical ← ModuleGraph.overlayPath path
  unless canonical.toString.startsWith (root.toString ++ "/") do
    throw (IO.userError s!"{path}: source lies outside package {identity}")
  let contents ← (overlay[canonical.toString]?).elim (IO.FS.readFile canonical) pure
  return (canonical.toString,contents)

/-- Parse each manifest unit once, with the authority of its declaring module. Both
    the lexical and canonical file names enter the incremental cache's input set. -/
def inputFiles (root : System.FilePath) (identity : String) (ordinary : List String)
    (specs : List ModuleSpec) (external : List Json) (choices : Source.Implementations := {})
    (overlay : Std.HashMap String String := {}) : IO Inputs := do
  let root ← IO.FS.realPath root
  let mut names : Std.HashSet String := {}
  let mut disks := Std.HashSet.ofList ordinary
  let mut modules := #[]
  let mut units := #[]
  let mut paths := #[]
  let mut scope : Scope := {}
  for ext in external do scope := scope.add (← IO.ofExcept (Interface.fromApi ext)) false
  let mut frameCalls : Std.HashMap String Frame.Callable := {}
  let mut physical : Std.HashMap String (String × String) := {}
  let mut sources := []
  for spec in specs do
    for disk in spec.core.getD [] do
      let src ← readFile overlay root identity disk
      physical := physical.insert disk src
      sources := src :: sources
  let headers ← Source.declarationHeaders sources choices
  for spec in specs do
    if names.contains spec.name then throw (IO.userError s!"{identity}: duplicate module {spec.name}")
    names := names.insert spec.name
    let mut m : Interface := {package := identity,name := spec.name,path := "vive.toml"}
    if let some filename := spec.interface then
      let (path,src) ← readFile overlay root identity filename
      paths := paths.push (root / filename).toString |>.push path
      let unit ← IO.ofExcept (parseModule filename src .interface)
      m ← IO.ofExcept ({m with path := filename}.collect unit filename false)
    for (isSurface,files) in [(false,spec.core.getD []),(true,spec.surface.getD [])] do
      for filename in files do
        if disks.contains filename then throw (IO.userError s!"{identity}: duplicate source {filename}")
        disks := disks.insert filename
        let (path,src) ← if isSurface then readFile overlay root identity filename else pure physical[filename]!
        paths := paths.push (root / filename).toString |>.push path
        if isSurface && Frame.isModule src then
          let ⟨values,frame⟩ ← IO.ofExcept (readModuleParts filename src (some path) .implementation)
          let name := values.name.text
          let parsed := if values.declarations.isEmpty then none else some values
          if parsed.isSome then m ← IO.ofExcept (m.collect values filename true src)
          unless name == spec.name do throw <| IO.userError s!"{filename}: expected module {spec.name}, found {name}"
          let env ← IO.ofExcept (Source.FrameInterface.ofModule frame.unit true)
          m := (coreNames m filename env.calls).1
          for (n,c) in env.calls.own do frameCalls := frameCalls.insert (memberName identity name n) c
          for d in frame.unit.declarations do
            if let some n := Frame.TypeNames.declared? d then
              let sym := if frame.ordinary then memberName identity name n else n
              m := {m with nominals := m.nominals.insert n sym}
          units := units.push ⟨filename,spec.name,src,parsed,frame,[]⟩
        else if isSurface then
          let unit ← IO.ofExcept (parseModule filename src .implementation)
          m ← IO.ofExcept (m.collect unit filename true src)
          units := units.push ⟨filename,spec.name,src,unit,none,[]⟩
        else
          let calls := headers[path]!
          let (owner,defs) := coreNames m filename calls
          for (n,c) in calls.own do frameCalls := frameCalls.insert (memberName identity m.name n) c
          m := owner
          units := units.push ⟨filename,spec.name,src,none,none,defs⟩
    let finalizers := Std.HashSet.ofList (m.types.toList.filterMap fun (_,d) =>
      match d.value with | .resource (some f) => if d.isPublic then some f.text else none | _ => none)
    if !finalizers.isEmpty then
      for file in units do
        if file.module != m.name then continue
        let some src := file.parsed | continue
        for d in src.declarations do
          unless finalizers.contains d.name.text && !m.members.contains d.name.text do continue
          let .function f := d.value | continue
          let some result := f.result | IO.ofExcept (failAt file.disk d.name.toSite "S_SIGNATURE" "resource finalizer needs a result contract")
          m ← IO.ofExcept <| m.insertMember ⟨d.name,false,f.params,result,f.effects.getD #[],f.exits⟩
          m := {m with privateFinalizers := m.privateFinalizers.push d.name.text}
    for (name,_) in m.schemes do
      if m.members.contains name || m.types.contains name || m.core.contains name || m.forwards.contains name then
        throw (IO.userError s!"{spec.name}: duplicate shared scheme declaration {name}")
    modules := modules.push m
    scope := scope.add m true
  let (closed,publicModules) ← IO.ofExcept (closeExports scope modules)
  return ⟨closed,publicModules,units,paths,frameCalls⟩

structure SourceIndex where
  units : Array InputFile
  functions : Array CheckedFunction
  types : TypeEnv
  layouts : Std.HashMap String ProcedureLayout := {}
  providers : Provider.Plans := {}
  ownership : Array Ownership.Plan := #[]
  deriving Inhabited

/-- Keep the expanded headers and lexical names. Imported and private
    table declarations distinguish indexed calls from view loads. -/
structure FramedText where
  text : String
  headers : Std.HashMap Nat Frame.Logical.Header
  names : Source.FileNames
  tables : Frame.Tables
  owner? : Option Names := none
  expansion : Option Frame.Expansion := none

def FramedText.ofFile (src : String) (prepared : Source.FrameSource)
    (scope : Source.FileNames) (imports : Frame.Tables) (owner? : Option Names := none) : FramedText :=
  let tables := imports.insertMany prepared.scope.tables.toList
  let types := owner?.elim scope.types fun ctx => scope.types.insertMany ctx.typeNames
  ⟨(prepared.expansion.map (·.source)).getD src, prepared.headers, {scope with types},
    tables.insertMany prepared.privateTables.toList,owner?,prepared.expansion⟩

structure Prepared where
  direct : Std.HashMap String FramedText := {}
  lexical : Std.HashMap String Source.FrameInterface := {}
  index? : Option SourceIndex := none
  scope : Scope := {}
  infos : Array SourceInfo := #[]
  coreText : Array (String × String) := #[]
  frames : Std.HashMap String Frame.Pending := {}
  signatures : Std.HashMap String Frame.Callable := {}
  privateNames : Std.HashMap String (Std.HashMap String String) := {}
  compiled : Std.HashMap String Source.Module := {}
  logical : Json := Json.mkObj []
  uses : List String := []
  rules : List Vive.Compiler.Package.CallContract := []
  paths : Array String := #[]

/-- Resolve the source spelling with the same lexical aliases and visibility
    used to link the emitted call. One signature table serves every file. -/
def Prepared.frameScope (p : Prepared) (ctx : Names) (peers calls : Frame.Callables) : Frame.Callables :=
  let signatures := p.signatures
  let resolve := fun n => do
    let target ← (ctx.resolve (textToken n)).toOption
    signatures[target.text]? <|> peers.find? target.text
  let hidden := fun n => (ctx.hiddenProcedure? n).map fun (path,site) =>
    ({number := site.line,column := site.column,file := some path,content := .text []} : Source.Line)
  {calls.withResolver resolve hidden with nominals := ctx.typeNames}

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
  for (file,m) in units do
    let owner : Resolve.Scope := ⟨⟨file,file,"",m⟩,{},{}⟩
    for d in m.declarations do entries := entries.insert d.name.text ⟨d,owner⟩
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
  let mut state : Resolve.ForwardState := {}
  for d in requests do
    if let .function {body := .forwarding t _,..} := d.value then
      unless entries.contains t.text do throw s!"unknown forwarding target {t.text}"
    state := (← (Resolve.resolveForward entries d.name.text).run state).2
  return units.map fun (file,m) =>
    let declarations := m.declarations.map fun d =>
      match state.resolved[d.name.text]? with
      | some fn => {d with value := .function fn}
      | none => d
    (file,{m with declarations})

/-- Provider bindings are type-checked against the selected native declaration.
    Give an exported binding its own package worker that directly invokes that
    checked plan, including ownership and split-exit projection. -/
private def exportedBinding (f : CheckedFunction) : CheckedFunction := Id.run do
  let .function fn := f.decl.value | return f
  unless fn.body matches .provider .. do return f
  let target := f.decl.name
  let mut info := f.exprs.insert target.toSite.key {type := f.result,call := some (.procedure target.text)}
  let mut args := #[]
  for p in fn.params, (_,ty) in f.params do
    args := args.push (.name p.name)
    info := info.insert p.name.toSite.key {type := ty}
  let body := .statements #[.ret target.toSite (some (.call target args))]
  return {f with exprs := info,decl := {f.decl with value := .function {fn with body}}}

/-- Forward a checked acquisition directly into the caller's vacant
    anchored slot. It cannot be packed in a first-class Result. -/
private def exportedAcquisition (f : CheckedFunction) (l : ProcedureLayout)
    (p : Provider.CallPlan) (loan : Provider.ResidentPlan) : Source.Declaration :=
  let site := f.decl.name.toSite
  let actuals := p.formals.toList.zipIdx.map fun (_,i) =>
    if i == loan.output then l.outputs[0]! else l.inputs[p.inputs.idxOf i]![0]!
  let line := fun (args : List String) =>
    ({number := site.line, column := site.column, file := some f.path, content := .ofWords args} : Source.Line)
  l.declaration f.path site #[line (["call",p.callee] ++ actuals ++ ["?"]),line ["return","ok"]]

/-- A value caller interprets raw word inputs in its own full-word domain.
    The checked frame and target still belong to the defining package. -/
private def valueImports (ctx : Names) (unit : ParsedModule)
    (lookup : String → Option Frame.Callable) : Array (Decl × String) := Id.run do
  let mut imports := #[]
  for n in Std.HashSet.ofList unit.calledValues do
    unless ctx.owner.core.contains n || ctx.privateNames.contains n || (qualified n).isSome do continue
    let some target := (ctx.resolve (textToken n)).toOption | continue
    let some c := lookup target.text | continue
    unless c.typeParams.isEmpty do continue
    let proc : Source.Procedure := ⟨target.text,c.frame,false⟩
    let some d := valueSignature? {procedure := some proc, header := c.origin} | continue
    imports := imports.push ({d with name := {d.name with text := n}, isPublic := false},target.text)
  return imports

def prepare (inputs : Inputs) (provider : Option Provider.Catalog) (retainSyntax := false)
    (dependencies : Frame.Callables := {}) : Result Prepared := do
  let mut used : Std.HashSet String := {}
  for m in inputs.modules do
    for (_,alias) in m.imports do used := used.insert (← inputs.scope.module? alias).origin
  let mut types := #[]
  for (_,m) in inputs.scope.modules do types := types.push (m.path,← typeUnit inputs.scope m)
  let inherited := inputs.scope.modules.fold (init := ({} : Std.HashMap String String)) fun all _ m =>
    m.carriers.fold (init := all) fun acc k v => acc.insert k v
  let imported ← addSignatures inputs.scope (← Elaboration.environment types {ownerTypes := inherited})
  let mut sources := #[]
  let mut infos := #[]
  let mut privateNames : Std.HashMap String (Std.HashMap String String) := {}
  let mut targets : Std.HashMap String String := {}
  let mut claims := {}
  let localModules := Std.HashSet.ofList (inputs.modules.toList.map (·.origin))
  let mut publicSchemes : Std.HashSet String := {}
  for (_,m) in inputs.scope.modules do
    for (name,scheme) in m.schemes do
      publicSchemes := publicSchemes.insert (memberName m.package m.name name)
      unless localModules.contains m.origin do
        let path := m.origin ++ "/" ++ name ++ ".vive"
        sources := sources.push (path,← linked inputs.scope m path scheme.unit)
  for unit in inputs.units do
    let some parsed := unit.parsed | continue
    let m ← inputs.scope.module? unit.module
    let mut localIds := unitNames m unit.disk parsed
    let mut localCalls := inputs.frameCalls
    if let some frame := unit.framed then
      for d in frame.unit.declarations do
        unless d.isPrivate do continue
        let some p := d.procedure | continue
        let (n,c) ← Frame.Callable.ofProcedure d.header p
        let id := unitSymbol m unit.disk n
        localCalls := localCalls.insert id c
        localIds := localIds.insert n id
    privateNames := privateNames.insert unit.disk localIds
    let ctx : Names := ⟨inputs.scope,m,unit.disk,localIds⟩
    let imports := valueImports ctx parsed fun name =>
      if imported.signatures.contains name then none else localCalls[name]? <|> dependencies.find? name
    let mut frameCalls : Std.HashMap String String := {}
    for (d,target) in imports do
      let id := unitSymbol m unit.disk d.name.text
      frameCalls := frameCalls.insert d.name.text id
      targets := targets.insert id target
    let bundle := {parsed with declarations := parsed.declarations ++ imports.map Prod.fst}
    let resolved ← linked inputs.scope m unit.disk bundle frameCalls
    sources := sources.push (unit.disk,resolved)
    let mut members := #[]
    let mut hidden := #[]
    for d in parsed.declarations do
      let some signature := m.members[d.name.text]? | continue
      if d.value matches .implements .. | .function {body := .statements ..,..} | .function {body := .framed ..,..} |
          .function {body := .forwarding ..,..} | .function {body := .provider ..,..} then
        claims ← claim claims m d.name.text unit.disk d.name.line
        let id := memberName m.package m.name d.name.text
        members := members.push id
        -- A private finalizer of a public owner is callable by the consumer's
        -- generated cleanup, even though it is absent from source name lookup.
        unless signature.public || m.privateFinalizers.contains d.name.text do hidden := hidden.push id
    infos := infos.push (⟨unit.disk,m.name,members.toList,hidden.toList,true,{}⟩ : SourceInfo)
  let authored := Std.HashSet.ofList (sources.toList.flatMap fun (_,u) => u.declarations.toList.map (·.name.text))
  let mut externalParams := #[]
  for (_,m) in inputs.scope.modules do
    for n in m.order do
      let symbol := memberName m.package m.name n
      unless authored.contains symbol do
        externalParams := externalParams.push (m.path,symbol,m.members[n]!.params)
  let pipeline ← if sources.isEmpty then pure none else do
    let supplement := types.filterMap fun (p,u) =>
      let ds := u.declarations.filter (!authored.contains ·.name.text)
      if ds.isEmpty then none else some (p,{u with declarations := ds})
    let units ← resolveForwards (sources ++ supplement) inputs.scope
    let mut external := Std.HashSet.ofList (imported.signatures.toList.map Prod.fst)
    for (_,u) in units do
      for d in u.declarations do
        if d.value matches .function {body := .provider ..,..} then external := external.erase d.name.text
    let checked ← Pipeline.checkUnits units imported provider publicSchemes external (externalParams := externalParams)
    for scheme in checked.checked.numericSchemes do
      unless scheme.calls.isEmpty do
        failAt scheme.path scheme.decl.name.toSite "S_UNSUPPORTED" "package schemes cannot depend on helper procedures"
    pure (some checked)
  let env ← match pipeline with
    | some p => pure p.checked.types
    | none => Ownership.Signatures.imported imported externalParams
  let mut signatures : Std.HashMap String Frame.Callable := {}
  let mut layouts : Std.HashMap String ABI := {}
  for (_,m) in inputs.scope.modules do
    for n in m.order do
      let abi ← memberABI env m m.members[n]!
      layouts := layouts.insert abi.layout.name abi
      let (path,site) := m.procedureSite n
      let origin : Source.Line := ⟨site.line,["proc",n],some path,site.column⟩
      let (_,call) ← Frame.Callable.ofProcedure origin ⟨n,abi.layout.frame,false⟩
      signatures := signatures.insert abi.layout.name call
  let mut coreText := #[]
  let mut physicalSources : Std.HashMap String Frame.Pending := {}
  for unit in inputs.units do
    if unit.parsed.isSome && unit.framed.isNone then continue
    let m ← inputs.scope.module? unit.module
    let (text,info,defs,imports) ← match unit.framed with
      | some unitFrame => do
        let (frame,info,defs,imports) ← framedSource inputs.scope m layouts unit.disk unitFrame.unit
        physicalSources := physicalSources.insert frame.file.get! {unitFrame with unit := frame}
        pure (unit.contents,info,defs,imports)
      | none => coreSource inputs.scope m layouts unit.disk unit.contents unit.definitions
    for (n,line) in defs do claims ← claim claims m n unit.disk line
    for key in imports do used := used.insert key
    infos := infos.push info
    coreText := coreText.push (unit.disk,text)
  for m in inputs.modules do
    for n in m.order do
      unless claims.contains (memberName m.package m.name n) do
        throw s!"{m.path}:{m.members[n]!.name.line}: {m.name}.{n}: missing implementation"
  let localNames := Std.HashSet.ofList (inputs.modules.toList.map (·.origin))
  let imports := used.toList.filter (!localNames.contains ·)
  let mut rules := #[]
  for k in localNames.union (Std.HashSet.ofList imports) do
    let m := inputs.scope.modules[k]!
    for n in m.order do
      if let some abi := layouts[memberName m.package m.name n]? then rules := rules.push abi.contract
  let mut exports := #[]
  let mut sealed : Std.HashSet String := {}
  for m in inputs.modules do
    let mut carriers := m.carriers
    let mut publicTypes := m.types.toList.filterMap fun (n,d) =>
      if d.isPublic then some (Ty.named (memberName m.package m.name n)) else none
    let mut residents := m.residents
    for t in publicTypes do
      if let some role := env.residents[t.spelling]? then
        residents := residents.insert t.spelling (role.parent.spelling,role.parentInput)
    let mut members := m.members
    for n in m.order do
      let member := m.members[n]!
      if member.public then
        let symbol := memberName m.package m.name n
        let sig := env.signatures[symbol]!
        publicTypes := sig.result :: sig.params.toList.map Prod.snd ++ publicTypes
        if let some loans := env.residentInputs[symbol]? then
          let mut params := member.params
          for loan in loans do
            let parent := params[loan.parentInput]!.name
            params := params.modify loan.residentInput fun p => {p with origin := some parent}
          members := members.insert n {member with params}
    for t in publicTypes do
      if let some raw := Ownership.coreType? env t then
        carriers := carriers.insert t.spelling raw
        if env.isOutcome t && !env.ownerTypes.contains t.spelling then sealed := sealed.insert raw
    exports := exports.push (m.origin,{m with carriers,residents,members}.api)
  let mut retained : Option SourceIndex := if retainSyntax then
    some {units := inputs.units,functions := #[],types := env} else none
  let mut lowered : Std.HashMap String Source.Module := {}
  if let some p := pipeline then
    let localSymbols := Std.HashSet.ofList (inputs.modules.toList.flatMap fun m =>
      m.order.toList.map (memberName m.package m.name ·))
    let adapters := p.checked.functions.filter fun f =>
      localSymbols.contains f.decl.name.text && p.providers.contains f.decl.name.text
    let mut providers := adapters.foldl (fun ps f => ps.erase f.decl.name.text) p.providers
    for (n,abi) in layouts do
      if let some producer := abi.producer then providers := providers.insert n producer
    let adapterNames := Std.HashSet.ofList (adapters.toList.map (·.decl.name.text))
    -- Source instance identities are deliberately unspellable in authored code.
    -- Only their private physical workers need an injective Core identifier.
    -- Instantiations belong to this consumer, not the archive's original graph.
    -- Two independent consumers must not publish colliding instance workers.
    let consumer := (inputs.modules[0]?.map (·.package)).getD ""
    let symbol := fun f : CheckedFunction =>
      if let some origin := f.templateOrigin then
        let owner := if publicSchemes.contains origin.declaration then Identifier.component consumer ++ "_" else ""
        "mixed_instance_" ++ owner ++ Identifier.component f.decl.name.text
      else targets.getD f.decl.name.text f.decl.name.text
    let mut sourceNames := Std.HashMap.ofList <| inputs.scope.modules.toList.flatMap fun (_,m) =>
      (m.order.toList ++ m.schemes.toList.map Prod.fst).map fun n =>
        (memberName m.package m.name n, m.name ++ "." ++ n)
    for (_,locals) in privateNames do
      for (name,id) in locals do sourceNames := sourceNames.insert id name
    for f in p.checked.functions do
      if let some origin := f.templateOrigin then
        if let some name := sourceNames[origin.declaration]? then
          sourceNames := sourceNames.insert (symbol f) name
    let frames := p.layouts symbol (fun f => layouts.contains f.decl.name.text)
    let frames := layouts.fold (init := frames) fun map name abi => map.insert name abi.layout
    if retainSyntax then
      retained := some {
        units := inputs.units,functions := p.checked.functions,types := env,
        layouts := frames,providers,ownership := p.ownership}
    let mut wrappers : Std.HashMap String (Array Source.Declaration) := {}
    for f in adapters do
      let layout := frames[f.decl.name.text]!
      let plan := p.providers[f.decl.name.text]!
      let ds ← match plan.resident with
        | some loan => pure #[exportedAcquisition f layout plan loan]
        | none => lowerProcedureGroup f.path p.checked.types (exportedBinding f) layout frames p.providers
      wrappers := wrappers.alter f.path fun earlier => some (earlier.getD #[] ++ ds)
    let rest := p.checked.functions.filter fun f =>
      !adapterNames.contains f.decl.name.text && !targets.contains f.decl.name.text
    let p := {p with providers,checked := {p.checked with functions := rest}}
    let localSources := inputs.units.filter (·.parsed.isSome)
    for (authoredPath,ds) in (← p.lowerUnits frames) do
      let ds := (ds ++ wrappers.getD authoredPath #[])
      if ds.isEmpty then continue
      -- Command.loadSources ingests compiled modules only for actual local files.
      -- Required external definitions never become disk paths or file-stamp inputs.
      let path ← if localSources.any (·.disk == authoredPath) then pure authoredPath else do
        let some home := localSources[0]? | throw "a demanded package scheme requires a local Source consumer"
        pure home.disk
      let ds := ds.map fun d =>
        let d := {d with sourceName? := d.procedure.bind fun proc => sourceNames[proc.name]?}
        match d.header.words with
        | "private" :: "variant" :: n :: args =>
          if sealed.contains n then {d with header := {d.header with content := "sealed" :: "variant" :: n :: args}} else d
        | _ => d
      for d in ds do
        if let some p := d.procedure then
          unless signatures.contains p.name do
            let (_,call) ← Frame.Callable.ofProcedure d.header p
            signatures := signatures.insert p.name call
      let previous := (lowered[path]?).map (·.declarations) |>.getD #[]
      lowered := lowered.insert path ⟨some path,previous ++ ds,[]⟩
  return {
    index? := retained
    scope := inputs.scope, infos, coreText, privateNames, frames := physicalSources, signatures, compiled := lowered
    logical := Json.mkObj exports.toList, rules := rules.toList, paths := inputs.paths, uses := imports.map ("module/" ++ ·)
  }

end Vive.Surface.Package
