-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteFields
import Vive.Frontend.Layouts.Groups
import Vive.Source.Exports.Data
import Vive.Source.Float
import Vive.Source.Reachable
import Vive.Source.Visibility
import Vive.Source.Word
import Vive.Surface.Frame.Callable
import Vive.Surface.Frame.RecordShapes
import Vive.Surface.Frame.Origins
import Vive.Surface.Frame.Tables
import Vive.Surface.Syntax.Scope
import Vive.Surface.Frame.TypeNames

/-! Declarations, imports and the lexical names visible to a caller. -/
namespace Vive.Surface.Frame

private def addProtocol (groups : Source.Protocols) (name : String) (c : Callable) : Source.Protocols := Id.run do
  let some m := c.frame.member | return groups
  if m.siblings.head? != some m.name || name != m.protocol ++ "_" ++ m.name then return groups
  return groups.insert m.protocol m.siblings

/-- Only a visible interface qualifies its members. A procedure alias
    containing an underscore cannot introduce a new interface. -/
def interfaceTarget? (groups : Source.Protocols) (name : String) : Option String := do
  guard (!groups.isEmpty)
  let (owner,member,args) ← qualifiedMember? name
  guard ((groups[owner]?).any (·.contains member))
  return owner ++ "_" ++ member ++ args

structure FileScope extends Source.FileExports where
  paths : Source.ImportPaths
  packageTypes : Std.HashMap String (List Source.Line)
  symbolPrefix : String := ""

structure Implementation where
  protocol : String
  receiver : String
  types : AssociatedTypes
  owner? : Option ModuleSite

inductive WorkerOwner where
  | statement (id : String × Nat)
  | declaration (file : Option String) (instance? : Option FamilyInstance)
  | invocation (root : Nat) (calls : List ((String × Nat) × Nat))
  | operand (id : String × Nat) (slot : String) (offset : Nat)
  deriving DecidableEq

structure WorkerSlot where
  place : String
  line : Nat

/-- Optional, bounded header inventory in declaration order. Unlike lookup,
    a later declaration cannot replace an earlier site. -/
structure DeclarationSites where
  entry : Option String
  limit : Nat
  rows : Array (String × Callable) := #[]
  overflow : Bool := false
  deriving Inhabited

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
  declarationSites? : Option DeclarationSites := none
  shared : Std.HashMap String Callable := {}
  privateCalls : Std.HashMap String Callable := {}
  tables : TableScope := {}
  definitions : Source.ExportIndex := {}
  instances : Thunk (Std.HashMap FamilyInstance Source.FileExports) := .pure {}
  bodySites : Array RowOrigin := #[]
  workerFormals : Std.HashMap String (List (WorkerOwner × WorkerSlot)) := {}
  bindings : Std.HashMap String Source.Line := {}
  fileScope : Option FileScope := none
  inherent? : Option (String → String → Option String) := none
  hidden : Std.HashMap String Source.Line := {}
  nominals : TypeNames := {}
  captured : TypeNames := {}
  methods : Source.Targets.Methods := {}
  reservedWorkers : Thunk (Std.HashSet String) := .pure {}
  typeOrigins : Std.HashMap String (List Source.Line) := {}
  byteLayouts : Std.HashMap String (Thunk (Except String Core.ByteFields)) := {}
  protocols : Source.Protocols := {}
  implementations : List Implementation := []
  associated : Associations := {}
  frames : Std.HashMap String FrameSyntax.Frame := {}
  /-- Declaration rows of exposed fields, keyed by the issued frame name. -/
  frameOrigins : Std.HashMap String Source.Line := {}
  boundFrames : Thunk (Std.HashSet String) := .pure {}
  packetKeys : Std.HashSet String := {}
  packets : Std.HashMap String Core.PackedFields := {}
  aliases : List Source.Line := []
  hostNames : List String := []
  aliasScope : Option AliasScope := none
  parameters : List String := []
  parameterScope? : Option TypeLookup := none

instance : Inhabited Callables := ⟨{}⟩

/-- A parameter binds in the scope that supplied its name. -/
def bindParameter (sites : Array RowOrigin) (known : Site → String → Option String)
    (decl site : Site) (name : String) : Option String :=
  if sameScope sites decl site then some name else
    (known site name).map fun key => if key == name then Core.TypeExpr.nominalPrefix ++ name else key

/-- Keep a lexical function distinct from the declaration selected by
    an interface member, a method, or a namespace abbreviation. -/
def localWorkerKey (name : String) :=
  if privateName name then name else Identifier.privatePrefix ++ "call_" ++ name

def declaresLocal (workers : Std.HashMap String α) (name : String) :=
  !workers.isEmpty && workers.contains (localWorkerKey name)

namespace Callables

@[inline] private def resolveFrame? (frames : Std.HashMap String FrameSyntax.Frame) (nominals : TypeNames)
    (marker : String) : Option (FrameSyntax.Frame × Option String) := do
  let label := marker.drop 1
  let find := fun n => frames[nominals.getD n n]?
  if let some f := find label then return (f,none)
  let (name,state) ← Identifier.qualified label
  return (← find name,some state)

def frame? (s : Callables) (marker : String) := resolveFrame? s.frames s.nominals marker

/-- Resolve written frame identities once per lexical scope, on first use. -/
def bindFrames (s : Callables) (entry : List Source.Field) : Callables := Id.run do
  if s.frames.isEmpty then return s
  let frames := s.frames
  let nominals := s.nominals
  let keys := Thunk.mk fun _ =>
    Std.HashSet.ofList (Frontend.Layouts.frameKeys entry fun n => (resolveFrame? frames nominals n).map (·.1.key))
  return {s with boundFrames := keys}

/-- Bodies see the defining file’s places or the words it exposed.
    Core still checks each state and the identity of every physical slot. -/
def framePlaces (env : Callables) (origin marker : String) : List Source.Formal := Id.run do
  let some (f,_) := env.frame? marker | return []
  if f.origin != origin then return f.exposed.map fun name => {name,type := some "word",live := false}
  return f.fields.map fun x => {name := x.name, type := x.type, live := false}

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
      let worker := d.procedure.elim ("#`zero_" ++ Identifier.component name) (Source.Targets.name ·.name)
      {s with emptyOwners := s.emptyOwners.insert name worker, localFills}
  let some name := declared | return s
  let origins := s.typeOrigins.getD name []
  -- Sibling binary imports may carry the same transitive type header.
  if origins.any (fun h => h.file == d.header.file && h.number == d.header.number && h.words == d.words) then return s
  let typeOrigins := s.typeOrigins.insert name (d.header :: origins)
  let aliases := if d.words.head? matches some "type" | some "domain" then d.header :: s.aliases else s.aliases
  let hostNames := if d.words.head? == some "host" then name :: s.hostNames else s.hostNames
  let words := d.header.words
  let byteLayouts := if words.head? == some "bytefields" then
    s.byteLayouts.insert name (Thunk.mk fun _ => Core.ByteFields.parse words)
    else s.byteLayouts
  return {s with aliases,hostNames,typeOrigins,byteLayouts}

def knowsType (s : Callables) (name : String) : Bool :=
  match s.fileScope with
  | none => s.typeOrigins.contains name
  | some scope =>
    scope.packageTypes.contains name ||
      (s.typeOrigins.getD name []).any fun h => scope.paths.contains (h.file.getD "<source>")

/-- A selected type may belong to another module outside the file's paths. -/
def visibleType? (s : Callables) (name : String) :=
  s.nominals.lookup? name <|> if s.knowsType name then some name else none

/-- Share the resolved type scope across callers. -/
def bindAliases (s : Callables) : Callables :=
  if s.aliases.isEmpty && s.hostNames.isEmpty then s else
  let definitions := s.aliases
  let hosts := s.hostNames
  let parsed := Thunk.mk fun _ => definitions.reverse.mapM fun l =>
    Core.problemAt l.location (Core.parseAlias l.location l.words)
  let records := s.typeOrigins
  let arity? := fun name => do
    let row ← (records[name]?).bind List.head?
    let (_,_,kind :: raw :: _) := Source.recordModifiers row.words | none
    guard (kind == "record" || kind == "resource" || kind == "variant")
    if raw.back != '>' then return 0
    return (← (Core.typeApplication raw).toOption).2.length
  definitions.foldl (fun out d => Id.run do
    let "type" :: name :: "packed" :: cells := d.words | return out
    let .ok (id,fields) := Core.packedDeclaration name cells | return out
    let keys := fields.fold (fun keys key _ => keys.insert key) out.packetKeys
    return {out with packetKeys := keys, packets := out.packets.insert id.val fields})
    {s with aliasScope := some (AliasScope.prepare parsed hosts arity?)}

private def sharedName? (s : Callables) (name : String) :=
  match s.fileScope with
  | none => some name
  | some scope => scope.procedures[name]? <|>
    if s.bindings.contains name then some name else none

def missingImport? (s : Callables) (name : String) : Option String := do
  guard (!s.own.contains name && (s.sharedName? name).isNone)
  let c ← s.shared[name]?
  return s!"procedure '{name}' requires import of {← c.modulePath}"

private def fromPeer? (s : Callables) (name : String) := (s.peerCalls[name]?).join

def issued (s : Callables) (name : String) (owner : ModuleSite) :=
  (s.own[name]?).any fun c => c.origin.file == some owner.file && c.instance? == owner.instance?

/-- Each token belongs to the template or caller that supplied it.
    A receiver and its method can therefore use different scopes. -/
def scopeOf? (s : Callables) (owner : ModuleSite) : Option Source.FileExports :=
  owner.instance?.bind (s.instances.get[·]?) <|> s.definitions[owner.file]?

def owner? (s : Callables) (t : Site) :=
  ownerAt? s.bodySites t

def fragment? (s : Callables) (site : Site) := (s.owner? site).bind (·.inputs?)

def workerOwner? (s : Callables) (site : Site) :=
  s.bodySites[site.line-1]?.bind (·.statement?)

/-- A worker binds names in the fragment or generated declaration that wrote it. -/
def workerScope? (s : Callables) (site : Site) : Option WorkerOwner := do
  let row ← s.bodySites[site.line-1]?
  if let some owner := row.statement? then return .statement owner
  guard (!row.caller.isEmpty)
  return .declaration row.file row.instance?

def workerBinding? (s : Callables) (owner : WorkerOwner) (name : String) :=
  s.workerFormals[name]?.bind (·.lookup owner)

def workerSlot? (s : Callables) (owner : String × Nat) (name : String) :=
  (s.workerBinding? (.statement owner) name).map (·.place)

def workerInput (s : Callables) (owner : String × Nat) (name : String) :=
  (s.workerSlot? owner name).isSome

/-- When an operand supplies a worker label, its sibling operands can
    still refer to a caller place with the same spelling. -/
def workerOperand? (s : Callables) (t : Token) : Option WorkerOwner := do
  let row ← s.bodySites[t.sourceLine-1]?
  let issuer ← row.statement?
  let .bound slot _ i := row.token t.sourceColumn | none
  return .operand issuer (slotName slot) i

/-- A forwarded name retains the input that supplied each whole operand. -/
def workerRelay? (roles : List (WorkerOwner × WorkerSlot)) (uses : List ((String × Nat) × OperandUse)) :=
  uses.findSome? fun (site,role) =>
    if let .supplied key := role then roles.lookup (.operand site (slotName key) 0) else none

def workerSupply? (s : Callables) (t : Token) (roles : List (WorkerOwner × WorkerSlot)) : Option WorkerSlot :=
  (s.workerOperand? t).bind (roles.lookup ·) <|> do
    let row ← s.bodySites[t.sourceLine-1]?
    workerRelay? roles ((row.token t.sourceColumn).uses row)

/-- Keep the grammatical spelling until a reader selects a place. -/
def workerToken (s : Callables) (t : Token) (places : Std.HashSet String := {}) : Token := Id.run do
  let source := if t.role matches .spelling _ | .composed _ then t.operandName else t
  let name := source.unquoted.text
  let some roles := s.workerFormals[name]? | return t
  -- Roles are stored innermost first. A cell supplied by an enclosing
  -- worker can become a new formal without rebinding sibling cells.
  let lexical := (s.fragment? t.toSite).map fun a => WorkerOwner.statement a.definition
  let operand := s.workerOperand? t
  let direct := roles.findSome? fun (owner,slot) =>
    if lexical == some owner || operand == some owner then some slot else none
  let some slot := direct <|> s.workerSupply? t roles | return t
  if t.role matches .privateWord _ none then
    if let some row := s.bodySites[t.sourceLine-1]? then
      if let .bound name (some input) 0 := row.token t.sourceColumn then
        if input.declared && name.front == '{' then return t
  -- Rebind a worker read marked before entering a nested header.
  -- A captured operand keeps its place even if a supplied role has its name.
  if !(t.role matches .privateWord _ (some _)) then
    let place := t.placeKey.unquoted.text
    if slot.place == place || (slot.place == name && places.contains place) then return t
  return {source with role := .privateWord slot.place (some {line := slot.line})}

def workerTokens (s : Callables) (places : Std.HashSet String) (tokens : Array Token) :=
  if s.workerFormals.isEmpty then tokens else tokens.mapIdx fun i t =>
    if i > 0 && [".","::"].contains tokens[i-1]!.text then t else s.workerToken t places

/-- Nested forwarding keeps the activation that supplied the whole root. -/
def invocation? (s : Callables) (line : Nat) (owner? : Option (String × Nat) := none) : Option WorkerOwner := do
  let .fragment root calls := GroupBoundary.at s.bodySites line | none
  let calls := owner?.elim calls fun id => calls.dropWhile (·.1 != id)
  guard (!calls.isEmpty)
  return .invocation root calls

def assembler? (s : Callables) (t : Token) : Option (String × Nat) :=
  match t.role with
  | .rowPlace cell => (s.fragment? cell).map (·.definition) <|> assemblyAt? s.bodySites cell
  | _ => assemblyAt? s.bodySites t.toSite

def introduce? (s : Callables) (t : Token) (supplier? : Option (String × Nat)) : Option Callables := do
  let owner ← s.invocation? t.line
  let slot := WorkerSlot.mk t.text t.line
  let slots := (owner,slot) :: s.workerFormals.getD t.text []
  let issuer? := supplier?.bind fun issuer => s.invocation? t.line (some issuer)
  let slots := (issuer?.filter (· != owner)).elim slots fun issuer => (issuer,slot) :: slots
  return {s with workerFormals := s.workerFormals.insert t.text slots}

/-- A splice preserves the activations enclosing its selector. -/
def atSelector (s : Callables) (line : Nat) : Callables :=
  let workerFormals := s.workerFormals.filterMap fun _ slots =>
    let keep := slots.filter fun slot => match slot.1 with
      | .invocation _ ((issuer,_) :: _) => s.invocation? line (some issuer) == some slot.1
      | _ => true
    if keep.isEmpty then none else some keep
  {s with workerFormals}

/-- A fragment can bind a worker formal even if its label is assembled.
    Access to an existing caller place requires a complete name. -/
def freeInput? (s : Callables) (t : Token) : Option String := do
  guard (!privateName t.text && (!(t.role matches .forwarded | .savedIndex) || t.part matches .assembled ..))
  let site := if let .rowPlace cell := t.role then cell else t.toSite
  let home := s.fragment? site
  let issuer ← home.map (·.definition) <|> assemblyAt? s.bodySites site
  -- An emitted worker can assemble its own local places.
  if let some entry := s.bodySites[t.line-1]?.bind (·.entry?) then
    guard (issuer != entry.1 || s.bodySites[site.sourceLine-1]?.bind (·.entry?) != some entry)
  -- A whole operand can carry the declaration's assembly through
  -- several syntax inputs. Only a statement on this path extended it.
  if home.isNone then
    let calls := (GroupBoundary.at s.bodySites t.line).calls
    guard (calls.isEmpty || calls.any (·.1 == issuer))
  -- A worker can bind a name assembled by an earlier fragment.
  let owner := if home.isNone || (t.role matches .rowPlace ..) then
    (s.bodySites[t.line-1]?.bind (·.statement?)).getD issuer else issuer
  let root := t.text.takeWhile (· != '.')
  if !s.workerFormals.isEmpty then
    guard (s.workerSlot? owner root != some root)
    if let some supplier := s.assembler? t then
      let local_ := (s.invocation? t.line (some supplier)).bind fun scope => s.workerBinding? scope root
      guard local_.isNone
  return root

def placeVisible (s : Callables) (t : Token) := (s.freeInput? t).isNone

def scopeAt? (s : Callables) (site : Site) := (s.owner? site).bind s.scopeOf?

def nominalsAt (s : Callables) (site : Site) : TypeNames :=
  (s.scopeAt? site).elim s.nominals (fun ns => ns.nominals)

def find? (s : Callables) (name : String) : Option Callable :=
  if let some id := Source.Targets.bound? name then s.privateCalls[id]? <|> s.shared[id]? else
  s.own[name]? <|> ((s.sharedName? name).bind fun key => s.shared[key]?) <|> s.fromPeer? name

/-- A namespace abbreviates declarations in the author's lexical scope.
    Linking another caller cannot change the expansion of a short name. -/
def lexical (s : Callables) (name : String) :=
  s.own.contains name || s.fileScope.any (·.procedures.contains name) || s.peerCalls.contains name

def contains (s : Callables) (name : String) := (s.find? name).isSome

def freshWorker (s : Callables) (stem : String) := Id.run do
  let mut name := stem
  while s.reservedWorkers.get.contains name || s.contains name || s.hidden.contains name do name := name.push '_'
  return name

def get! (s : Callables) (name : String) := (s.find? name).get!

def privateReason? (s : Callables) (name : String) : Option String := do
  let stem := Source.Targets.name name
  if (s.peerCalls[stem]?).any Option.isNone && !s.contains stem then return Source.ambiguousPeerMessage stem
  if let some reason := s.missingImport? stem then return reason
  let origin ← s.hidden[stem]?
  if s.contains stem then none else
    let location := s!"{origin.file.getD "<source>"}:{origin.number}:{origin.column}"
    if let "private" :: "extern" :: kind :: _ := origin.words then
      some (Source.privateMemberMessage "procedure" stem location
        s!"Use 'pub extern {kind}' to export the binding or expose a public wrapper in the declaring module.")
    else some (Source.privateMemberMessage "procedure" stem location)

def memberTarget? (s : Callables) (name : String) : Option String :=
  interfaceTarget? s.protocols name

private def ambiguousSibling (name member : String) :=
  s!"ambiguous call '{spellName name}'. Write '{spellName member}' for the namespace procedure, or call '{spellName name}' outside this namespace."

/-- Only the declaring namespace can abbreviate an issued name. -/
def namespaceTarget (s : Callables) (qualifier name : String) : Except String String := do
  let stem := Source.Targets.name name
  if stem.startsWith qualifier || s.fileScope.any (·.selections.contains stem) then return name
  let qualified := qualifier ++ stem
  if (s.own[qualified]?).any (·.qualifier == qualifier) then
    if s.lexical stem || (s.visibleType? stem).isSome then throw (ambiguousSibling stem qualified)
    return Source.Targets.withName name stem qualified
  return name

def resolveTarget (s : Callables) (qualifier spelling : String) (localWorker := false) :
    Except String String := do
  if localWorker then return localWorkerKey spelling
  let name := s.nominals.call spelling
  if let some target := s.memberTarget? name then return target
  if qualifier.isEmpty || Core.primitiveConversion name then return name
  s.namespaceTarget qualifier name

/-- Only an issued sibling or a declaration in the defining scope can
    shadow a built-in operator in a template. -/
def definitionProcedure? (s : Callables) (qualifier name : String) (owner : ModuleSite)
    (scope : Source.FileExports) (localWorker := false) : Except String (Option String) := do
  let shadowed := localWorker && owner.inputs?.isSome && !Identifier.privateName name
  if !localWorker && owner.inputs?.isNone && !name.startsWith qualifier && !scope.selections.contains name then
    let member := qualifier ++ name
    if s.issued member owner && (s.own[member]?).any (·.qualifier == qualifier) then
      if s.issued name owner || scope.procedures.contains name || scope.nominals.contains name then
        throw (ambiguousSibling name member)
      return some member
  let member := if localWorker then localWorkerKey name else (s.memberTarget? name).getD name
  if !shadowed && s.issued member owner then return some member
  return (scope.procedures[name]? <|> (interfaceTarget? scope.protocols name).bind (scope.procedures[·]?)).map Source.Targets.bound

def typeAt? (s : Callables) (site : Site) (name : String) : Option String := do
  if s.parameters.contains name then
    return ← s.parameterScope?.elim (some name) fun scope => scope site name
  let some scope := s.scopeAt? site | return s.nominals.resolve name
  (scope.nominals : TypeNames).literal? s.nominals name

/-- Template arguments use their original lexical scope after substitution.
    Literal applications use only the definition's bindings. -/
def definitionTarget? (s : Callables) (qualifier : String) (t : Token)
    (localWorker := false) : Except String (Option String) := do
  -- A static row carries the type resolved at the initializer.
  if let .integer ty := t.role then return some ty
  if localWorker && privateName t.text then return some t.text
  let parameter := s.parameters.contains t.text && !Core.primitiveConversion t.text
  if parameter then
    -- A supplied nominal can share the parameter’s spelling and keep a distinct key.
    let ty := s.typeAt? t.toSite t.text
    if t.isConstructor || ty.any (· != t.text) then return ty
  let some owner := s.owner? t.toSite | do
    if parameter && !localWorker then
      unless s.contains (← s.resolveTarget qualifier t.text) do
        throw s!"No declared worker or type matches '{t.text}' here. Name the parameter in its declaring body or supply a visible worker or type."
    return none
  let some scope := s.scopeOf? owner | return none
  if Core.primitiveConversion t.text then return some t.text
  -- Recover a declaration name without losing its explicit type arguments.
  let stem := Source.Targets.name t.text
  let name := (t.privateSpelling? stem).getD stem
  let target ← match (← s.definitionProcedure? qualifier name owner scope localWorker) <|> scope.nominals[name]? with
    | some key => pure key
    | none =>
      -- The root may be a receiver. Keep its lexical place when no declaration matches.
      if (t.role matches .qualified ..) && name != stem then return some t.text
      if s.parameters.contains name then
        throw s!"'{name}' is outside this template's scope. Pass {name} as a syntax input for the conversion."
      if s.lexical name || s.nominals.bindings.contains name then throw s!"'{name}' is not in the template's defining scope"
      else pure name
  return some (s.nominals.call (Source.Targets.withName t.text stem target))

/-- Resolve the written operand at its lexical site, including spliced
    operands and targets in a declaration header. -/
def targetAt (s : Callables) (qualifier : String) (t : Token) (localWorker := false) :
    Except String String := do
  if t.isConstructor && t.text.contains '.' then return t.text
  if t.isIntrinsic || t.isReceiver then return s.nominals.call t.text
  if let some target ← s.definitionTarget? qualifier t localWorker then return target
  if localWorker && !s.placeVisible t then
    let target ← s.resolveTarget qualifier t.text
    unless s.contains target do
      throw s!"pass the whole name '{t.text}' as a syntax input to call this local function"
    return target
  -- Standalone source has no file scope to recover a procedure's spelling.
  s.resolveTarget qualifier t.operandName.text localWorker

def protocolMember? (scope? : Option Source.FileExports) (protocol member : String) :=
  let n := protocol ++ "_" ++ member
  scope?.elim (some n) fun ns => ns.procedures[n]?.map Source.Targets.bound

def firstTarget? (s : Callables) (protocol : String) (scope? : Option Source.FileExports) :
    Option (String × Callable) := do
  let protocols := scope?.elim s.protocols (·.protocols)
  let member ← protocols[protocol]?.bind List.head?
  let target ← protocolMember? scope? protocol member
  let c ← s.find? target
  guard (c.frame.member.any (·.name == member))
  return (target,c)

def firstMember? (s : Callables) (protocol : String) : Option Callable :=
  (s.firstTarget? protocol none).map Prod.snd

/-- An instance can use its own interface. Otherwise a literal takes
    all members from the file that supplied the protocol name. -/
def protocolScope? (s : Callables) (protocol : String) (owner? : Option ModuleSite) : Option Source.FileExports := do
  let owner ← owner?
  if (s.firstTarget? protocol none).any (fun (key,_) => s.issued key owner) then none else s.scopeOf? owner

/-- The prepared aliases are shared across callers and provider declarations.
    Each query supplies the type parameters of its own declaration. -/
def typeScope (s : Callables) : Core.TypeScope :=
  (s.aliasScope.bind fun f => f.get.toOption).getD {}

def storageType? (s : Callables) (ty : String) : Option Core.Ty :=
  Core.TypeExpr.builtinAtom ty <|> (s.typeScope.resolve s.parameters (unanchored ty)).toOption

/-- Read aliases symbolically and byte formats in their declaring scope. -/
def writtenType? (s : Callables) (ty : String) : Option Core.Ty :=
  let read := s.aliasScope.elim Core.parseTy (fun a => writtenType a.resolved)
  (read s.parameters ty).toOption

abbrev spelling (s : Callables) := s.captured.spelling

/-- A callee binds its own parameters. Only a local worker can bind
    a parameter from the enclosing procedure. -/
private def scoped? (s : Callables) (name : String) : Option Callable := do
  let c ← s.find? name
  if s.captured.isEmpty || c.lexical then return c
  let names := s.captured.under c.typeParams
  if names.isEmpty then return c
  return c.mapTypes names.resolve

def lookup (s : Callables) (target : String) : Except String (Option Callable) := do
  if target.back != '>' then return s.scoped? target
  let (name,args) ← qualifiedApplication target
  (s.scoped? name).mapM fun c =>
    if args.length < c.typeParams.length then c.specializePrefix name args s.associated s.captured s.storageType?
    else c.specialize args name

def insert (s : Callables) (name : String) (c : Callable) :=
  {s with own := s.own.insert name c, protocols := addProtocol s.protocols name c}

/-- A lexical worker keeps the binding’s provider and instance under
    its private key. -/
def insertLocal (s : Callables) (t : Token) (c : Callable) :=
  let worker := (s.owner? t.toSite).elim c fun owner =>
    {c with origin.file := some owner.file,instance? := owner.instance?}
  s.insert (localWorkerKey t.text) {worker with lexical := true}

def hide (s : Callables) (name : String) (line : Source.Line) :=
  {s with hidden := s.hidden.insert name line}

def declare (s : Callables) (name : String) (c : Callable) (exportedOnly : Bool) (peer? : Option String := none) :=
  let s := match c.modulePath,peer? with
    | some file,some peer =>
      let target := Source.peerPath file peer
      {s with grants := s.grants.insert target ((name,c) :: s.grants.getD target [])}
    | _,_ => s
  if exportedOnly && c.origin.words.head? == some "private" then s.hide name c.origin else
    let s := s.insert name c
    match s.declarationSites? with
    | none => s
    | some sites =>
      if sites.overflow || !sites.entry.all (· == name) then s else
      let sites := if sites.rows.size < sites.limit then {sites with rows := sites.rows.push (name,c)}
        else {sites with overflow := true}
      {s with declarationSites? := some sites}

/-- A private grant is usable only if its provider is in this file's import closure. -/
def forFile (s : Callables) (file : String) (scope : FileScope) : Callables := Id.run do
  let s := {s with fileScope := some scope}
  let some requests := s.grants[file]? | return s
  let mut peerCalls := {}
  for (name,c) in requests do
    if scope.procedures.contains name || !c.modulePath.any scope.paths.contains then continue
    let candidate := if peerCalls.contains name then none else some c
    peerCalls := peerCalls.insert name candidate
  return {s with peerCalls}

def withImplementation (s : Callables) (d : Source.Declaration) (sites : Array RowOrigin := #[]) : Callables := Id.run do
  let tuple? := match d.words with
    | "impl" :: spec :: receiver :: params => some (spec,receiver,params,false)
    | ["record",receiver,"dynamic",spec] => some (spec,receiver,[],true)
    | _ => none
  let some (spec,receiver,params,bound) := tuple? | return s
  let .ok (name,args) := qualifiedApplication spec | return s
  let owner? := sites[d.header.number-1]?.bind (·.owner? d.header.column)
  return {s with implementations := ⟨name,receiver,{args,params,bound},owner?⟩ :: s.implementations}

/-- Build the shared index before attaching it to any caller. Keep just the
    declaration site of a private procedure for failed lookups. -/
def publish (scope declarations : Callables) (symbol : String → String := id) : Callables :=
  let typeOrigins := declarations.typeOrigins.fold (fun m n origins => m.insert n (origins ++ m.getD n [])) scope.typeOrigins
  let grants := declarations.grants.fold (fun index file entries =>
    let names := entries.map fun (n,c) => (symbol n,c)
    index.insert file (names ++ index.getD file [])) scope.grants
  let emptyOwners := scope.emptyOwners.insertMany declarations.emptyOwners.toList
  let byteLayouts := scope.byteLayouts.union declarations.byteLayouts
  let scope := {scope with grants,typeOrigins,byteLayouts,emptyOwners,aliases := declarations.aliases ++ scope.aliases,
                            frameOrigins := scope.frameOrigins.insertMany declarations.frameOrigins,
                            hostNames := declarations.hostNames ++ scope.hostNames,
                            associated := scope.associated.combine declarations.associated}
  let scope := declarations.hidden.fold (fun s n l => s.hide (symbol n) l) scope
  declarations.own.fold (fun s n c =>
    if c.origin.words.head? == some "private" then s.hide (symbol n) (declarations.hidden[n]?.getD c.origin)
    else
      let target := symbol n
      {s with shared := s.shared.insert target c, protocols := addProtocol s.protocols target c}) scope

/-- All siblings share the receiver's associated types. Resolve aliases
    once, after the complete file graph has supplied its type declarations. -/
def indexImplementations (s : Callables) (resolve : String → Option Callable)
    (entries : List Implementation) (shared : Associations)
    (symbol : String → String := id) : Associations := Id.run do
  let mut out := shared
  for ⟨name,raw,types,owner?⟩ in entries do
    let scope? := s.protocolScope? name owner?
    let some c := if scope?.isSome then (s.firstTarget? name scope?).map Prod.snd else resolve name | continue
    let ty := s.aliasScope.bind fun aliases => do
      return (← ((← aliases.get.toOption).resolve types.params raw).toOption).spelling
    let receiver := ty.getD raw
    let receiver := if types.params.isEmpty then receiver else Source.Targets.name receiver
    let methods := if types.bound then
      c.frame.member.get!.siblings.filterMap fun m => do
        let target ← protocolMember? scope? name m
        return (m,if scope?.isSome then target else symbol target)
      else []
    out := out.insert (c.memberKey receiver) types methods
  return out

def withLocals (s declarations : Callables) :=
  let s := if s.aliasScope.isSome then s else
    {s with aliases := declarations.aliases, hostNames := declarations.hostNames}.bindAliases
  let protocols := s.protocols.insertMany declarations.protocols
  let nominals := if declarations.nominals.isEmpty then s.nominals else s.nominals.insertMany declarations.nominals
  let emptyOwners := s.emptyOwners.insertMany declarations.emptyOwners.toList
  let s := {s with own := declarations.own, emptyOwners, localFills := declarations.localFills,
                   bindings := declarations.bindings, protocols,nominals,frames := s.frames.insertMany declarations.frames,
                   methods := declarations.methods, reservedWorkers := declarations.reservedWorkers}
  {s with associated := s.indexImplementations s.firstMember? declarations.implementations s.associated}

def toList (s : Callables) : List (String × Callable) :=
  let shared := s.fileScope.elim s.shared.keys (·.procedures.keys)
  let names := Std.HashSet.ofList (s.own.keys ++ s.peerCalls.keys ++ shared ++ s.bindings.keys)
  names.toList.filterMap fun n => (s.find? n).map (n,·)

/-- Map the locations in a file's declarations after macro expansion. -/
def mapOrigins (s : Callables) (e : Expansion) :=
  let own := s.own.map fun _ c =>
    {c with origin := e.locate c.origin, instance? := (e.site? c.origin.number).bind (·.instance?)}
  let locate := fun (_ : String) line => e.locate line
  {s with own,hidden := s.hidden.map locate,bindings := s.bindings.map locate,
          frameOrigins := s.frameOrigins.map locate}

end Callables

end Vive.Surface.Frame
