-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Declarations.Items
import Vive.Surface.Package.Core
import Vive.Surface.Package.Files
import Vive.Surface.Package.Prototypes

/-! Link each local file under its owning module's visibility. Required
    definitions precede local definitions in the elaboration input. -/
namespace Vive.Surface.Package

def claim (claims : Std.HashMap String String) (m : Interface) (n file : String) (line : Nat) :
    Result (Std.HashMap String String) := do
  let key := memberName m.package m.name n
  let site := s!"{file}:{line}"
  if let some previous := claims[key]? then
    throw s!"{site}: duplicate implementation of {m.name}.{n}; first at {previous}"
  return claims.insert key site

/-- A value caller interprets raw word inputs in its own full-word domain.
    The checked frame and target still belong to the defining package. -/
def valueImports (ctx : Names) (unit : ParsedModule)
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

structure LocalUnits where
  sources : Array (String × ParsedModule)
  infos : Array SourceInfo := #[]
  privateNames : Std.HashMap String (Std.HashMap String String) := {}
  targets : Std.HashMap String String := {}
  claims : Std.HashMap String String := {}
  prototypes : Array Prototype := #[]

namespace LocalUnits

structure FileScope where
  names : Names
  calls : Std.HashMap String Frame.Callable

def fileScope (inputs : Inputs) (m : Interface) (unit : InputFile) (parsed : ParsedModule) : Result FileScope := do
  let mut localIds := unitNames m unit.disk parsed
  let mut calls := inputs.frameCalls
  if let some frame := unit.framed then
    for d in frame.unit.declarations do
      unless d.isPrivate do continue
      let some p := d.procedure | continue
      let (n,c) ← Frame.Callable.ofProcedure d.header p
      let id := unitSymbol m unit.disk n
      calls := calls.insert id c
      localIds := localIds.insert n id
  return ⟨⟨inputs.scope,m,unit.disk,localIds⟩,calls⟩

def FileScope.imports (ctx : FileScope) (parsed : ParsedModule) (env : TypeEnv) (deps : Frame.Callables) :=
  valueImports ctx.names parsed fun name =>
    if env.signatures.contains name then none else ctx.calls[name]? <|> deps.find? name

structure Bindings where
  calls : Std.HashMap String String := {}
  targets : Std.HashMap String String

def bindFrame (m : Interface) (file : String) (b : Bindings) (target : Decl × String) : Bindings :=
  let name := target.1.name.text
  let id := unitSymbol m file name
  ⟨b.calls.insert name id,b.targets.insert id target.2⟩

def bindings (m : Interface) (file : String) (imports : Array (Decl × String)) (prior : Std.HashMap String String) :=
  imports.foldl (bindFrame m file) {targets := prior}

structure Definitions where
  claims : Std.HashMap String String
  members : Array String := #[]
  hidden : Array String := #[]
  declarations : Array Decl := #[]
  prototypes : Array Prototype := #[]

def defines (d : Decl) :=
  d.value matches .implements .. | .function {body := .statements ..,..} | .function {body := .framed ..,..} |
    .function {body := .forwarding ..,..} | .function {body := .provider ..,..}

def record (m : Interface) (file : String) (defs : Definitions) (d : Decl) : Result Definitions := do
  if let some fn := Prototype.candidate? m d then
    let member ← declaredMember file d fn
    return {defs with prototypes := defs.prototypes.push ⟨m,file,member⟩}
  let defs := {defs with declarations := defs.declarations.push d}
  let some signature := m.members[d.name.text]? | return defs
  unless defines d do return defs
  let claims ← claim defs.claims m d.name.text file d.name.line
  let id := memberName m.package m.name d.name.text
  -- A private finalizer of a public owner is callable by the consumer's
  -- generated cleanup, even though it is absent from source name lookup.
  let visible := signature.public || m.privateFinalizers.contains d.name.text
  return {defs with claims,members := defs.members.push id,hidden := if visible then defs.hidden else defs.hidden.push id}

def bundle (parsed : ParsedModule) (imports : Array (Decl × String)) :=
  {parsed with declarations := parsed.declarations ++ imports.map Prod.fst}

def append (inputs : Inputs) (env : TypeEnv) (deps : Frame.Callables) (acc : LocalUnits) (unit : InputFile) : Result LocalUnits := do
  let some parsed := unit.parsed | return acc
  let m ← inputs.scope.module? unit.module
  let ctx ← fileScope inputs m unit parsed
  let imports := ctx.imports parsed env deps
  let bound := bindings m unit.disk imports acc.targets
  let defs ← parsed.declarations.foldlM (record m unit.disk) {claims := acc.claims,prototypes := acc.prototypes}
  let bodies := {parsed with declarations := defs.declarations}
  let resolved ← linked inputs.scope m unit.disk (bundle bodies imports) bound.calls
  let info : SourceInfo := ⟨unit.disk,m.name,defs.members.toList,defs.hidden.toList,true,{}⟩
  return {
    sources := acc.sources.push (unit.disk,resolved)
    infos := acc.infos.push info
    privateNames := acc.privateNames.insert unit.disk ctx.names.privateNames
    targets := bound.targets, claims := defs.claims, prototypes := defs.prototypes
  }

def load (inputs : Inputs) (env : TypeEnv) (deps : Frame.Callables) (required : Array (String × ParsedModule)) : Result LocalUnits :=
  inputs.units.foldlM (append inputs env deps) {sources := required}

end LocalUnits
end Vive.Surface.Package
