-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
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

/-- A namespace offers a method under one visible procedure name. -/
structure ProviderAlias where
  name : String
  origin : String

/-- Cache the tables themselves in the thunk. Each alias retains its
    position among the candidates of the same method. -/
structure ProviderIndex where
  exacts : Std.HashMap Core.Ty (List (Nat × ProviderAlias)) := {}
  heads : Std.HashMap UInt64 (List (Nat × ProviderAlias)) := {}
  anyType : List (Nat × ProviderAlias) := []

structure MemberNames where
  protocols : Std.HashMap String (List InterfaceAlias) := {}
  /-- All protocols that declare each spelling, including later members. -/
  declaring : Std.HashMap String (Std.HashSet String) := {}
  providers : Std.HashMap String (List ProviderAlias) := {}
  indexes : Thunk (Std.HashMap String (Thunk ProviderIndex)) := Thunk.pure {}
  privateProtocols : Std.HashSet String := {}

instance : Inhabited MemberNames := ⟨{}⟩

def MemberNames.addProvider (ns : MemberNames) (method name origin : String) : MemberNames :=
  let names := ns.providers.getD method []
  {ns with providers := ns.providers.insert method (⟨name,origin⟩ :: names), indexes := Thunk.pure {}}

def MemberNames.add (ns : MemberNames) (name : String) (c : Callable) : MemberNames := Id.run do
  if let some method := c.frame.providerMethod? then
    return ns.addProvider method name (c.modulePath.getD "")
  let some id := c.frame.member | return ns
  if id.siblings.head? != some id.name then return ns
  let qualifier := name.dropRight (id.name.length + 1)
  let names := ns.protocols.getD id.protocol []
  let declaring := id.siblings.foldl (fun m method =>
    m.insert method ((m.getD method {}).insert id.protocol)) ns.declaring
  return {ns with protocols := ns.protocols.insert id.protocol (⟨qualifier,id.name⟩ :: names), declaring}

/-- Local declarations precede imports. Index the combined method groups
    only after the lexical scope is complete. -/
def MemberNames.withLocals (shared own : MemberNames) : MemberNames :=
  let protocols := own.protocols.fold (fun m k names => m.insert k (names ++ m.getD k [])) shared.protocols
  let providers := own.providers.fold (fun m k names => m.insert k (names ++ m.getD k [])) shared.providers
  let declaring := own.declaring.fold (fun m k names => m.insert k ((m.getD k {}).union names)) shared.declaring
  {protocols,declaring,providers, privateProtocols := own.privateProtocols}

/-- Scope updates share the package lookups. A function field
    directly on the scope can capture the previous scope on each update. -/
structure PackageResolver where
  resolve : String → Option Callable
  hidden : String → Option Source.Line
  members : Thunk MemberNames
  qualifier : String → Bool
  symbol? : String → Option String

/-- A public procedure reached through file paths. Keep the module
    names so a conflicting short call can name its alternatives. -/
inductive FileProcedure where
  | member (owner symbol : String)
  | ambiguous (first second : String)

def FileProcedure.symbol? : FileProcedure → Option String
  | .member _ symbol => some symbol
  | .ambiguous .. => none

/-- Exact names can use the import closure. Namespace shorthand follows
    only public edges after the first import. -/
structure FileScope where
  paths : Source.ImportPaths
  imports : List String
  publicImports : Thunk Source.PublicImports
  packageCalls : Bool
  packageTypes : Std.HashMap String (List Source.Line)
  opened : Std.HashMap String FileProcedure := {}

private def FileScope.namespaceImport (scope : FileScope) (path : String) : Bool :=
  scope.paths.direct.contains path ||
    (!scope.imports.isEmpty && scope.publicImports.get.reexports scope.imports path)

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
  bindings : Std.HashSet String := {}
  fileScope : Option FileScope := none
  hidden : Std.HashMap String Source.Line := {}
  nominals : TypeNames := {}
  localTargets : Source.Targets.Local := {}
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
  deriving Inhabited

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
  let aliases := if d.words.head? == some "type" then d.header :: s.aliases else s.aliases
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

def enter (s : Callables) (name : String) : Callables := Id.run do
  if !name.contains '<' then return s
  let .ok proc := Core.declaredProc name | return s
  let nominals := proc.params.foldl (fun ns n => ns.erase n) s.nominals
  return {s with nominals,parameters := proc.params}

private def visible (s : Callables) (name : String) (c : Callable) : Bool :=
  match s.fileScope, c.modulePath with
  | some scope, some path =>
    scope.packageCalls || s.bindings.contains name || scope.namespaceImport path || scope.paths.reachable.get.contains path
  | _, _ => true

/-- Package lookup may defer a missing procedure to another unit.
    A collision among imported files is already known in this scope. -/
def missingImport? (s : Callables) (name : String) (standalone := true) : Option String := do
  if s.own.contains name then none else
    if let some (.ambiguous a b) := s.fileScope.bind (·.opened[name]?) then
      return s!"ambiguous procedure '{name}' from '{a}' and '{b}'. Use a qualified import."
    guard (standalone && s.package.isNone)
    let c ← s.shared[name]?
    if s.visible name c then none else
      some s!"procedure '{name}' requires import of {← c.modulePath}"

def localTarget? (s : Callables) (name : String) : Option String := do
  if s.localTargets.selected.isEmpty then none else
    let stem := Source.Targets.name name
    let target ← s.localTargets.selected[stem]?
    return target ++ name.drop stem.length

private def fromPeer? (s : Callables) (name : String) := (s.peerCalls[name]?).join

def find? (s : Callables) (name : String) : Option Callable :=
  let own := s.own[name]?
  match s.package with
  | none => own <|> s.shared[name]?.filter (s.visible name) <|> s.fromPeer? name
  | some pkg =>
    if own.any (fun c => c.origin.words.head? == some "private") then own
    else pkg.resolve name <|> own <|> s.shared[name]? <|> s.fromPeer? name

/-- A namespace abbreviates declarations in the author's lexical scope.
    Linking another caller cannot change the expansion of a short name. -/
def lexical (s : Callables) (name : String) :=
  s.own.contains name || s.package.any (fun pkg => (pkg.resolve name).isSome) ||
    s.fileScope.any fun scope =>
      let shared := s.shared[name]? <|> s.fromPeer? name
      shared.any fun c => c.modulePath.any scope.namespaceImport

def contains (s : Callables) (name : String) := (s.find? name).isSome

def wordBuiltin (name : String) :=
  ["min","max","clz","ctz","sext","sar","mulhi"].contains name || (Core.IR.LaneOp.parse? name).isSome

def reflectionBuiltin (name : String) := name == "nameof" || name == "maskof"

/-- Value spellings that keep their meaning when a procedure family is opened. -/
def reservedValue (name : String) :=
  wordBuiltin name || reflectionBuiltin name || name == "static" || (Source.LayoutQuery.fromCall? name).isSome

/-- A bare instruction stays an instruction when a procedure family is
    opened. Explicit selectors keep their ordinary lexical priority. -/
private def intrinsic (stem : String) :=
  Core.reservedTypeName stem || reservedValue stem ||
    (Core.IR.Bin.common? stem).isSome || (Core.IR.Cmp.parse? stem).isSome ||
    ["Word","set","divmod","alloc","grow","release","len","capacity","load","store",
     "field","get","clear","dup","move","drop","pack","unpack","case","inject","call","branch","jump","fault","return"].contains stem

/-- One visible procedure can abbreviate a call. Observe missing candidates so
    adding a declaration invalidates the same short spelling on reload. -/
def prefixTarget (s : Callables) (shapes : RecordShapes) (sig : Source.Signature)
    (name : String) : Except String (String × List String) := do
  if s.localTargets.prefixes.isEmpty then return (name,[])
  let stem := Source.Targets.name name
  if !Surface.validName stem || s.contains stem || intrinsic stem || sig.formals.any (·.name == stem) ||
      s.parameters.contains stem || (shapes.lookup? (s.nominals.resolve stem)).isSome then return (name,[])
  let candidates := s.localTargets.prefixes.map (· ++ stem)
  let (visible,missing) := candidates.partition s.contains
  match visible with
  | [] => return (name,missing)
  | [n] => return (n ++ name.drop stem.length,stem :: missing)
  | a :: b :: _ => throw s!"ambiguous procedure '{stem}' from '{a}' and '{b}'. Use its full name"

def get! (s : Callables) (name : String) := (s.find? name).get!
def hidden? (s : Callables) (name : String) := (s.package.bind fun pkg => pkg.hidden name) <|> s.hidden[name]?

def privateReason? (s : Callables) (name : String) : Option String := do
  let stem := Source.Targets.name name
  if (s.peerCalls[stem]?).any Option.isNone && !s.contains stem then return Source.ambiguousPeerMessage stem
  if let some reason := s.missingImport? stem then return reason
  let origin ← s.hidden? stem
  if s.contains stem then none else
    let location := s!"{origin.file.getD "<source>"}:{origin.number}:{origin.column}"
    if origin.words.head? == some "extern" then
      some (Source.privateMemberMessage "procedure" stem location
        s!"Use 'pub extern {origin.words[1]!}' to export the binding or expose a public wrapper in the declaring module.")
    else some (Source.privateMemberMessage "procedure" stem location)

def memberTarget? (s : Callables) (name : String) : Option String := do
  let (owner,member,args) ← qualifiedMember? name
  let flat := owner ++ "_" ++ member
  guard ((s.find? flat).any fun c => c.frame.member.any (·.name == member))
  return flat ++ args

/-- Missing spellings are dependencies too. Publishing one can change
    the meaning of a short call without editing its caller. -/
structure ResolvedTarget where
  name : String
  missingCalls : List String := []
  missingType? : Option String := none

/-- Explicit bindings and interface members precede the current namespace
    and opened procedure families. Keep type arguments on the chosen name. -/
def resolveTarget (s : Callables) (shapes : RecordShapes) (sig : Source.Signature)
    (qualifier spelling : String) : Except String ResolvedTarget := do
  let name := s.nominals.call spelling
  if let some target := s.localTarget? name <|> s.memberTarget? name then
    return {name := target}
  let mut missing := []
  unless qualifier.isEmpty do
    let stem := Source.Targets.name name
    unless stem.startsWith qualifier do
      let qualified := qualifier ++ stem
      if s.lexical qualified then return {name := qualifier ++ name}
      missing := [qualified]
  if s.localTargets.prefixes.isEmpty then return {name, missingCalls := missing}
  let (target,absent) ← s.prefixTarget shapes sig name
  return ⟨target, missing ++ absent, if target == name then none else some (Source.Targets.name name)⟩

def memberNames (s : Callables) (select : MemberNames → List α) : List α :=
  let names := select s.members
  match s.package with
  | none => names
  | some pkg => names ++ select pkg.members.get

def interfaceNames (s : Callables) (protocol : String) : List InterfaceAlias :=
  s.memberNames (·.protocols.getD protocol [])

def firstMember? (s : Callables) (protocol : String) : Option Callable :=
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
    if s.shared.contains name || !c.modulePath.any scope.paths.contains then continue
    let candidate := if peerCalls.contains name then none else some c
    peerCalls := peerCalls.insert name candidate
  return {s with peerCalls}

def withImplementation (s : Callables) (d : Source.Declaration) : Callables := Id.run do
  match d.words with
  | "impl" :: name :: receiver :: params =>
    let types := d.body.toList.filterMap fun l => match l.words with
      | ["type",n,t] => some (n,t)
      | _ => none
    let key := if params.isEmpty then receiver else Source.Targets.name receiver
    return {s with associated := s.associated.insert (.group name key) (.named types params)}
  | ["dynamic",spec,receiver] | ["record",receiver,"dynamic",spec] =>
    let .ok (name,args) := qualifiedApplication spec | return s
    return {s with associated := s.associated.insert (.group name receiver) (.ordered args)}
  | _ => return s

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
      let members := if c.frame.providerMethod?.isSome || c.frame.member.any (fun m => target == m.protocol ++ "_" ++ m.name)
        then s.members.add target c else s.members
      {s with shared := s.shared.insert target c, members}) scope

/-- Published implementations already have a declaration key. Keep lexical
    hints for local groups that could not be published, including private ones. -/
private def localBindings (s : Callables) (groups : Associations) : Associations :=
  if s.associated.isEmpty then groups else
  groups.entries.fold (fun (out : Associations) key types => Id.run do
    if let .group name receiver := key then
      if let some c := s.firstMember? name then
        if out.entries.contains (c.memberKey receiver) then return out
    return out.insert key types) s.associated

def withLocals (s declarations : Callables) :=
  let s := if s.aliasScope.isSome then s else
    {s with aliases := declarations.aliases, hostNames := declarations.hostNames}.bindAliases
  let members := s.members.withLocals declarations.members
  let nominals := if declarations.nominals.isEmpty then s.nominals else s.nominals.insertMany declarations.nominals
  let emptyOwners := s.emptyOwners.insertMany declarations.emptyOwners.toList
  let s := {s with own := declarations.own, emptyOwners, localFills := declarations.localFills,
                   bindings := declarations.bindings, members,nominals,
                   localTargets := declarations.localTargets}
  {s with associated := s.localBindings declarations.associated}

def toList (s : Callables) : List (String × Callable) :=
  let grants := s.peerCalls.toList.filterMap fun (n,c) =>
    if s.own.contains n || s.shared.contains n then none else c.map (n,·)
  grants ++ s.own.toList ++ s.shared.toList.filter fun (n,c) => !s.own.contains n && s.visible n c

/-- Map the locations in a file's declarations after macro expansion. -/
def mapOrigins (s : Callables) (locate : Source.Line → Source.Line) :=
  {s with own := s.own.map fun _ (c : Callable) => {c with origin := locate c.origin},
          hidden := s.hidden.map fun _ line => locate line}

/-- Retain all spellings that an ordinary call could select. -/
def permitsFragment (s : Callables) (shapes : RecordShapes) (qualifier name : String) : Bool :=
  !intrinsic name && !["isolated","permit","invoke","edit","save","restore","copy","views","cleanup","tabulate"].contains name &&
    !s.contains name && (s.localTarget? name).isNone && (s.memberTarget? name).isNone &&
    (qualifier.isEmpty || !s.lexical (qualifier ++ name)) &&
    !s.localTargets.prefixes.any (fun p => s.contains (p ++ name)) &&
    !s.parameters.contains name &&
    let nominal := s.nominals.resolve name
    -- Package records can shadow a fragment before their fields are imported.
    (shapes.lookup? nominal).isNone && !s.fileScope.any (fun scope =>
      (scope.packageTypes.getD nominal []).any fun h => h.words.head? != some "private")

end Callables

end Vive.Surface.Frame
