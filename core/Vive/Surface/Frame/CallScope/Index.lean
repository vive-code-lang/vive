-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Source.Exports.Data
import Vive.Source.Reachable
import Vive.Source.Visibility
import Vive.Source.Word
import Vive.Surface.Frame.Callable
import Vive.Surface.Frame.RecordShapes
import Vive.Surface.Token
import Vive.Surface.Frame.TypeNames

/-! Declarations, imports and the lexical names visible to a caller. -/
namespace Vive.Surface.Frame

/-- The first method names the whole interface under this qualifier. -/
structure InterfaceAlias where
  qualifier : String
  first : String

structure MemberNames where
  protocols : Std.HashMap String (List InterfaceAlias) := {}
  privateProtocols : Std.HashSet String := {}
  deriving Inhabited

def MemberNames.add (ns : MemberNames) (name : String) (c : Callable) : MemberNames := Id.run do
  let some id := c.frame.member | return ns
  if id.siblings.head? != some id.name then return ns
  let qualifier := name.dropRight (id.name.length + 1)
  let names := ns.protocols.getD id.protocol []
  return {ns with protocols := ns.protocols.insert id.protocol (⟨qualifier,id.name⟩ :: names)}

def MemberNames.withLocals (shared own : MemberNames) : MemberNames :=
  let protocols := own.protocols.fold (fun m k names => m.insert k (names ++ m.getD k [])) shared.protocols
  {own with protocols}

/-- Scope updates share the package lookups. A function field
    directly on the scope can capture the previous scope on each update. -/
structure PackageResolver where
  resolve : String → Option Callable
  hidden : String → Option Source.Line
  members : Thunk MemberNames
  qualifier : String → Bool
  typeName? : String → Option String

structure FileScope where
  paths : Source.ImportPaths
  packageTypes : Std.HashMap String (List Source.Line)
  qualifiers : Std.HashMap String String := {}
  names : Std.HashMap String String := {}
  protocols : Std.HashMap String (List String) := {}

/-- Each file has its own declarations, with one immutable index of the public
    procedures in its compilation unit. A package resolves interface names
    through its lexical import map. A private declaration shadows both. -/
structure Callables where
  /-- Each empty-value grant carries the selected provider worker. -/
  emptyOwners : Std.HashMap String String := {}
  /-- Plain products this file can fill directly. An importing peer
      may have access to fewer of their nested fields. -/
  localFills : List String := []
  grants : Std.HashMap String (List (String × Callable)) := {}
  peerCalls : Std.HashMap String (Option Callable) := {}
  own : Std.HashMap String Callable := {}
  shared : Std.HashMap String Callable := {}
  privateCalls : Std.HashMap String Callable := {}
  definitions : Source.ExportIndex := {}
  module? : Site → Option String := fun _ => none
  bindings : Std.HashSet String := {}
  fileScope : Option FileScope := none
  inherent? : String → String → Option String := fun _ _ => none
  hidden : Std.HashMap String Source.Line := {}
  nominals : TypeNames := {}
  methods : Source.Targets.Methods := {}
  reservedWorkers : Thunk (Std.HashSet String) := .pure {}
  typeOrigins : Std.HashMap String (List Source.Line) := {}
  package : Option PackageResolver := none
  members : MemberNames := {}
  associated : Associations := {}
  packetKeys : Std.HashSet String := {}
  packets : Std.HashMap String Core.PackedFields := {}
  aliases : List Source.Line := []
  hostNames : List String := []
  aliasScope : Option (Thunk (Except String Core.TypeScope)) := none
  parameters : List String := []

instance : Inhabited Callables := ⟨{}⟩

namespace Callables

/-- A client can name an opaque type returned by an imported function even
    when the producer keeps its representation private. -/
def withType (s : Callables) (d : Source.Declaration) : Callables := Id.run do
  let declared := TypeNames.declared? d
  let s := match d.emptyValue? with
    | none => s
    | some (raw,fields) =>
      let name := declared.getD (Source.Targets.name raw)
      let localFills := match Source.recordModifiers d.words with
        | (_,_, "record" :: _ :: members) =>
          if fields.isEmpty && (Source.recordMembers members).disposer.isNone then name :: s.localFills else s.localFills
        | _ => s.localFills
      let worker := d.procedure.elim ("__vive_empty_" ++ name) (Source.Targets.name ·.name)
      {s with emptyOwners := s.emptyOwners.insert name worker, localFills}
  let some name := declared | return s
  let origins := s.typeOrigins.getD name []
  -- Sibling binary imports may carry the same transitive type header.
  if origins.any (fun h => h.file == d.header.file && h.number == d.header.number && h.words == d.words) then return s
  let typeOrigins := s.typeOrigins.insert name (d.header :: origins)
  let aliases := if d.words.head? matches some "type" | some "domain" then d.header :: s.aliases else s.aliases
  let hostNames := if d.words.head? == some "host" then name :: s.hostNames else s.hostNames
  return {s with aliases,hostNames,typeOrigins}

def knowsType (s : Callables) (name : String) : Bool :=
  match s.fileScope with
  | none => s.typeOrigins.contains name
  | some scope =>
    scope.packageTypes.contains name ||
      (s.typeOrigins.getD name []).any fun h => scope.paths.contains (h.file.getD "<source>")

/-- All callers share this scope. An ordinary structural match needs no
    alias table and keeps the author's spelling in the inferred place. -/
def bindAliases (s : Callables) : Callables :=
  if s.aliases.isEmpty && s.hostNames.isEmpty then s else
  let definitions := s.aliases
  let hosts := s.hostNames
  let scope := Thunk.mk fun _ => do
    let aliases ← definitions.mapM fun l => Core.parseAlias l.location l.words
    Core.TypeScope.ofHeaders aliases hosts
  definitions.foldl (fun out d => Id.run do
    let "type" :: name :: "packed" :: cells := d.words | return out
    let .ok (id,fields) := Core.packedDeclaration name cells | return out
    let keys := fields.fold (fun keys key _ => keys.insert key) out.packetKeys
    return {out with packetKeys := keys, packets := out.packets.insert id.val fields})
    {s with aliasScope := some scope}

def enter (s : Callables) (name : String) (shapes : RecordShapes) : Callables × RecordShapes := Id.run do
  if !name.contains '<' then return (s,shapes)
  let .ok proc := Core.declaredProc name | return (s,shapes)
  let nominals := proc.params.foldl (fun ns n => ns.erase n) s.nominals
  return ({s with nominals,parameters := proc.params},{shapes with procedure? := some proc})

private def sharedName? (s : Callables) (name : String) :=
  match s.fileScope with
  | none => some name
  | some scope => scope.names[name]? <|>
    if s.bindings.contains name then some name else none

def missingImport? (s : Callables) (name : String) : Option String := do
  guard (!s.own.contains name && (s.sharedName? name).isNone)
  let c ← s.shared[name]?
  return s!"procedure '{name}' requires import of {← c.modulePath}"

private def fromPeer? (s : Callables) (name : String) := (s.peerCalls[name]?).join

/-- Literal type names in a template use the same provider as its calls. -/
def nominalsAt (s : Callables) (site : Site) : TypeNames :=
  ((s.module? site).bind (s.definitions[·]?)).elim s.nominals (fun ns => ns.nominals)

def methodAt? (s : Callables) (file stem : String) : Option String := do
  let scope ← s.definitions[file]?
  return Source.Targets.bound (← scope.methods[stem]?)

def find? (s : Callables) (name : String) : Option Callable :=
  if let some id := Source.Targets.bound? name then s.privateCalls[id]? <|> s.shared[id]? else
  let own := s.own[name]?
  let shared := fun _ : Unit => (s.sharedName? name).bind fun key => s.shared[key]?
  match s.package with
  | none => own <|> shared () <|> s.fromPeer? name
  | some pkg =>
    if own.any (fun c => c.origin.words.head? == some "private") then own
    else pkg.resolve name <|> own <|> shared () <|> s.fromPeer? name

/-- A namespace abbreviates declarations in the author's lexical scope.
    Linking another caller cannot change the expansion of a short name. -/
def lexical (s : Callables) (name : String) :=
  s.own.contains name || s.fileScope.any (·.names.contains name) || s.peerCalls.contains name

def contains (s : Callables) (name : String) := (s.find? name).isSome

def freshWorker (s : Callables) (stem : String) := Id.run do
  let mut name := stem
  while s.reservedWorkers.get.contains name || s.contains name || s.hidden.contains name do name := name.push '_'
  return name

def wordBuiltin (name : String) :=
  ["min","max","clz","ctz","sext","sar","mulhi"].contains name || (Core.IR.LaneOp.parse? name).isSome

def reflectionBuiltin (name : String) := name == "nameof" || name == "maskof"

/-- Builtin operations that produce a value. -/
def reservedValue (name : String) :=
  wordBuiltin name || reflectionBuiltin name || name == "static" || (Source.LayoutQuery.fromCall? name).isSome

def get! (s : Callables) (name : String) := (s.find? name).get!
def hidden? (s : Callables) (name : String) := (s.package.bind fun pkg => pkg.hidden name) <|> s.hidden[name]?

def privateReason? (s : Callables) (name : String) : Option String := do
  let stem := Source.Targets.name name
  if (s.peerCalls[stem]?).any Option.isNone && !s.contains stem then return Source.ambiguousPeerMessage stem
  if let some reason := s.missingImport? stem then return reason
  let origin ← s.hidden? stem
  if s.contains stem then none else
    let location := s!"{origin.file.getD "<source>"}:{origin.number}:{origin.column}"
    if let "private" :: "extern" :: kind :: _ := origin.words then
      some (Source.privateMemberMessage "procedure" stem location
        s!"Use 'pub extern {kind}' to export the binding or expose a public wrapper in the declaring module.")
    else some (Source.privateMemberMessage "procedure" stem location)

def memberTarget? (s : Callables) (name : String) : Option String := do
  let (owner,member,args) ← qualifiedMember? name
  let flat := owner ++ "_" ++ member
  guard ((s.find? flat).any fun c => c.frame.member.any (·.name == member))
  return flat ++ args

/-- An explicit selection or interface member wins over the active namespace.
    Preserve the missing namespace candidate for incremental builds. -/
def resolveTarget (s : Callables) (qualifier spelling : String) : String × Option String := Id.run do
  let name := s.nominals.call spelling
  if let some target := s.memberTarget? name then return (target,none)
  let stem := Source.Targets.name name
  if qualifier.isEmpty || stem.startsWith qualifier || Callable.primitiveConversion name then return (name,none)
  let qualified := qualifier ++ stem
  if s.lexical qualified then return (qualifier ++ name,none)
  return (name,some qualified)

def memberNames (s : Callables) (select : MemberNames → List α) : List α :=
  let names := select s.members
  match s.package with
  | none => names
  | some pkg => names ++ select pkg.members.get

def interfaceNames (s : Callables) (protocol : String) : List InterfaceAlias :=
  s.memberNames (·.protocols.getD protocol [])

def firstMember? (s : Callables) (protocol : String) : Option Callable :=
  let first := s.fileScope.bind fun f => f.protocols[protocol]?.bind List.head?
  first.bind (fun m => s.find? (protocol ++ "_" ++ m)) <|>
  (s.interfaceNames (protocol.splitOn ".").getLast!).findSome? fun entry => do
    guard (entry.qualifier == protocol)
    let c ← s.find? (protocol ++ "_" ++ entry.first)
    guard (c.frame.member.any (·.name == entry.first))
    return c

def lookup (s : Callables) (target : String) : Except String (Option Callable) := do
  if !target.contains '<' then return s.find? target
  let (name,args) ← qualifiedApplication target
  (s.find? name).mapM fun c => c.specialize args name

def insert (s : Callables) (name : String) (c : Callable) :=
  {s with own := s.own.insert name c, members := s.members.add name c}

def hide (s : Callables) (name : String) (line : Source.Line) :=
  {s with hidden := s.hidden.insert name line}

def declare (s : Callables) (name : String) (c : Callable) (exportedOnly : Bool) (peer? : Option String := none) :=
  let s := match c.modulePath,peer? with
    | some file,some peer =>
      let target := Source.peerPath file peer
      {s with grants := s.grants.insert target ((name,c) :: s.grants.getD target [])}
    | _,_ => s
  let private_ := c.origin.words.head? == some "private"
  let s := match c.frame.member with
    | some id =>
      if !private_ then s else
      {s with members := {s.members with privateProtocols := s.members.privateProtocols.insert id.protocol}}
    | none => s
  if exportedOnly && private_ then s.hide name c.origin else s.insert name c

/-- A private grant is usable only if its provider is in this file's import closure. -/
def forFile (s : Callables) (file : String) (scope : FileScope) : Callables := Id.run do
  let s := {s with fileScope := some scope}
  let some requests := s.grants[file]? | return s
  let mut peerCalls := {}
  for (name,c) in requests do
    if scope.names.contains name || !c.modulePath.any scope.paths.contains then continue
    let candidate := if peerCalls.contains name then none else some c
    peerCalls := peerCalls.insert name candidate
  return {s with peerCalls}

def withImplementation (s : Callables) (d : Source.Declaration) : Callables := Id.run do
  let tuple? := match d.words with
    | "impl" :: spec :: receiver :: params => some (spec,receiver,params,false)
    | ["record",receiver,"dynamic",spec] => some (spec,receiver,[],true)
    | _ => none
  let some (spec,receiver,params,bound) := tuple? | return s
  let .ok (name,args) := qualifiedApplication spec | return s
  return {s with associated := s.associated.insert (.group name receiver) {args,params,bound}}

/-- An importer can share a protocol's spelling without owning any of
    its implementations. Private groups belong to the declaring file. -/
def publicBindings (s : Callables) : Associations :=
  if s.members.privateProtocols.isEmpty then s.associated else
  s.associated.entries.fold (fun (out : Associations) key types =>
    match key with
    | .group name _ => if s.members.privateProtocols.contains name then out else out.insert key types
    | _ => out.insert key types) {}

/-- Build the shared index before attaching it to any caller. Keep just the
    declaration site of a private procedure for failed lookups. -/
def publish (scope declarations : Callables) (symbol : String → String := id) : Callables :=
  let typeOrigins := declarations.typeOrigins.fold (fun m n origins => m.insert n (origins ++ m.getD n [])) scope.typeOrigins
  let grants := declarations.grants.fold (fun index file entries =>
    let names := entries.map fun (n,c) => (symbol n,c)
    index.insert file (names ++ index.getD file [])) scope.grants
  let emptyOwners := scope.emptyOwners.insertMany declarations.emptyOwners.toList
  let scope := {scope with grants,typeOrigins,emptyOwners,aliases := declarations.aliases ++ scope.aliases,
                            hostNames := declarations.hostNames ++ scope.hostNames,
                            associated := scope.associated.combine declarations.publicBindings}
  let scope := declarations.hidden.fold (fun s n l => s.hide (symbol n) l) scope
  declarations.own.fold (fun s n c =>
    if c.origin.words.head? == some "private" then s.hide (symbol n) (declarations.hidden[n]?.getD c.origin)
    else
      let target := symbol n
      let members := if c.frame.member.any (fun m => target == m.protocol ++ "_" ++ m.name)
        then s.members.add target c else s.members
      {s with shared := s.shared.insert target c, members}) scope

/-- All siblings share the receiver's associated types. Resolve aliases
    once, after the complete file graph has supplied its type declarations. -/
def indexImplementations (s : Callables) (resolve : String → Option Callable)
    (entries shared : Associations) (symbol : String → String := id) : Associations := Id.run do
  let mut out := shared
  for (key,types) in entries.entries do
    let .group name raw := key | continue
    let some c := resolve name | continue
    let ty := s.aliasScope.bind fun aliases => do
      return (← ((← aliases.get.toOption).resolve types.params raw).toOption).spelling
    let receiver := ty.getD raw
    let receiver := if types.params.isEmpty then receiver else Source.Targets.name receiver
    let methods := if types.bound then
      c.frame.member.get!.siblings.map fun m => (m,symbol (name ++ "_" ++ m))
      else []
    out := out.insert (c.memberKey receiver) types methods
  return out

def withLocals (s declarations : Callables) :=
  let s := if s.aliasScope.isSome then s else
    {s with aliases := declarations.aliases, hostNames := declarations.hostNames}.bindAliases
  let members := s.members.withLocals declarations.members
  let nominals := if declarations.nominals.isEmpty then s.nominals else s.nominals.insertMany declarations.nominals
  let emptyOwners := s.emptyOwners.insertMany declarations.emptyOwners.toList
  let s := {s with own := declarations.own, emptyOwners, localFills := declarations.localFills,
                   bindings := declarations.bindings, members,nominals,
                   methods := declarations.methods, reservedWorkers := declarations.reservedWorkers}
  {s with associated := s.indexImplementations s.firstMember? declarations.associated s.associated}

def toList (s : Callables) : List (String × Callable) :=
  let shared := s.fileScope.elim s.shared.keys (·.names.keys)
  let names := Std.HashSet.ofList (s.own.keys ++ s.peerCalls.keys ++ shared ++ s.bindings.toList)
  names.toList.filterMap fun n => (s.find? n).map (n,·)

/-- Map the locations in a file's declarations after macro expansion. -/
def mapOrigins (s : Callables) (locate : Source.Line → Source.Line) :=
  {s with own := s.own.map fun _ (c : Callable) => {c with origin := locate c.origin},
          hidden := s.hidden.map fun _ line => locate line}

end Callables

end Vive.Surface.Frame
