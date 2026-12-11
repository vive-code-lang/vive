import Vive.Core.Declarations.Interface
import Vive.Frontend
import Vive.Core.Check
import Vive.Core.Declarations.Requirements
import Vive.JsonOutput

/-! Caller-visible declarations of a checked source program. No native specialization,
    host layout or cleanup policy participates in this projection. -/
namespace Vive.Core.Declarations

open JsonOutput (Value Encode encode object)

private partial def typeJson (t : Ty) : Value := Id.run do
  let unary (name : String) (arg : Ty) :=
    object [("kind", encode name), ("element", typeJson arg)]
  match t with
  | .host (.record name) => return object [("kind", .string "host-record"), ("name", encode name)]
  | .host (.slice elem) => return unary "host-slice" (.host elem.type)
  | .host h => return object [("kind", encode h.spelling)]
  | .var name => return object [("kind", .string "parameter"), ("name", encode name)]
  | .named "mutslice" [e] => return unary "mutslice" e
  | .named name args => return object [("kind", .string "nominal"), ("name", encode name),
      ("arguments", .array (args.map typeJson))]
  | .view w e => return unary (if w then "mutview" else "view") e
  | .array n e => return object [("kind", .string "array"), ("count", encode n), ("element", typeJson e)]
  | .arrayPrefix n e => return object [("kind", .string "arrayPrefix"), ("count", encode n), ("element", typeJson e)]
  | .buf e => return unary "buffer" e
  | .slots e => return unary "slots" e
  | .destinations e => return unary "destinations" e
  | .destination e => return unary "destination" e
  | .cell e => return unary "cell" e
  | .compact e => return unary "compact" e
  | .ref e => return unary "ref" e
  | .slice e => return unary "slice" e
  | .boolean | .word | .octet | .integer _ | .fp _ | .owner | .span | .bytes | .mutbytes | .packedBytes .. =>
    return object [("kind", encode t.spelling)]

private instance : Encode Ty := ⟨typeJson⟩

private def optional [Encode α] (name : String) (value : Option α) : List (String × Value) :=
  value.toList.map fun v => (name, encode v)

instance : Encode Formal := ⟨fun f => object <|
  [("name", encode f.name), ("ty", encode f.ty), ("entry", encode f.entry),
   ("ok", encode f.ok), ("err", encode f.err), ("loanFrom", encode f.loanFrom)] ++
  optional "loanFromAny" f.loanFromAny? ++ optional "pairedFrom" f.pairedFrom? ++
  optional "valueInput" f.valueInput?⟩

def requirement (explain : Bool) (use : Requirements.Use) : Value :=
  let fields := match use.selectedBody with
    | some app => [("kind", encode "selectedCall"), ("procedure", encode app.name), ("types", encode app.types)]
    | none => match use.goal with
      | .property kind t => [("kind", encode kind.name), ("type", encode t)]
      | .bytePlain t => [("kind", encode "bytePlain"), ("type", encode t)]
      | .binding name ts => [("kind", encode "binding"), ("method", encode name), ("types", encode ts)]
      | .restricted app policy =>
        let bound := match policy with
          | .deadlockFree => [("kind", encode "deadlockFree")]
          | .allows ps => [("kind", encode "permitted"),("permissions",encode (ps.map Effects.Permit.spelling))]
        bound ++ [("procedure",encode app.name),("types",encode app.types)]
      | .isolated app => [("kind", encode "isolated"), ("procedure", encode app.name), ("types", encode app.types)]
      | .workerSafe app => [("kind", encode "workerSafe"), ("procedure", encode app.name), ("types", encode app.types)]
      | .sharedBank app i => [("kind", encode "sharedBank"), ("procedure", encode app.name),
          ("types", encode app.types), ("position", encode i)]
      | .disposeOnFault app t => [("kind", encode "dispose"), ("type", encode t),
          ("ifFault", object [("procedure", encode app.name), ("types", encode app.types)])]
  object (fields ++ (if explain then [("operation", encode use.origin.describe), ("location", encode use.location)] else []))

instance : Encode ReceiverBinding := ⟨fun b => object
  [("receiver", encode b.receiver), ("keyParams", encode b.keyParams), ("orderParams", encode b.orderParams)]⟩

instance : Encode Procedure := ⟨fun p => object <|
  [("name", encode p.name), ("params", encode p.params), ("keyParams", encode p.keyParams),
   ("orderParams", encode p.orderParams), ("formals", encode p.formals)] ++
  optional "finiteDomains" (p.floatParam?.map fun name => object [(name, encode (floatFamilyDomain.map (·.spelling)))]) ++
  (if p.deadlockFree then [("deadlockFree",encode true)] else []) ++
  optional "methodBindings" p.methodBindings? ++
  optional "interface" (p.interfaceMember?.map fun m =>
    object [("name",encode m.protocol),("method",encode m.name),("associated",encode (p.params.drop 1))]) ++
  optional "methodFamilies" p.methodFamilies? ++
  optional "methodReceiverBindings" p.methodReceiverBindings? ++
  (if p.defaultOverrides.isEmpty then [] else [("defaultOverrides", encode p.defaultOverrides)]) ++
  (if p.requirements.isEmpty then [] else [("requirements", .array (p.requirements.map (requirement p.explainRequirements)))])⟩

instance : Encode ReadableField := ⟨fun f => object [("name", encode f.name), ("ty", encode f.ty)]⟩

instance : Encode StorageAllocator := ⟨fun a =>
  object [("allocate", encode a.allocate), ("release", encode a.release)]⟩

instance : Encode Nominal := ⟨fun n => object <|
  [("name", encode n.name), ("params", encode n.params), ("resource", encode n.resource),
   ("hostOwned", encode n.hostOwned), ("anchor", encode n.anchor),
   ("constructible", encode n.constructible), ("fields", encode n.fields)] ++
  (if n.reprC then [("repr",encode "C")] else []) ++ optional "alignment" n.alignment ++
  optional "allocator" n.allocator ++ optional "disposer" n.disposer ++
  (if n.openMethods.isEmpty then [] else [("openMethods",encode n.openMethods)]) ++
  (if n.hostView then [("hostView", encode true)] else []) ++
  (if n.alternatives.isEmpty then [] else [("alternatives",.array (n.alternatives.map fun (tag,ts) =>
    object [("name",encode tag),("payload",encode ts)]))]) ++
  (if n.uses.isEmpty then [] else [("derives",encode n.uses)]) ++
  optional "anchorView" n.anchorView? ++ optional "anchorField" n.anchorField? ++
  optional "pairedRoots" n.pairedRoots? ++ optional "pairedFields" n.pairedFields?⟩

instance : Encode ByteField := ⟨fun f => object
  [("name", encode f.name), ("offsetBytes", encode f.offset.toNat), ("widthBytes", encode f.layout.bytes),
   ("byteOrder", encode (if f.layout == .u8 then none else some (if f.layout.bigEndian then "big" else "little"))),
   ("layout", encode f.layout.spelling)]⟩

instance : Encode ByteFields := ⟨fun layout => object
  [("name", encode layout.name), ("sizeBytes", encode layout.extent.toNat), ("fields", encode layout.fields)]⟩

instance : Encode Interface := ⟨fun i => object <|
  [("procedures", encode i.procedures), ("nominals", encode i.nominals)] ++
    (if i.byteLayouts.isEmpty then [] else [("byteLayouts", encode i.byteLayouts)])⟩

private def receiverBinding (params : List String) (procs : Std.HashMap String Proc) (entry : Ty × String) :
    Option ReceiverBinding := do
  let impl ← procs[entry.2]?
  let required := fun (bounds : List String) =>
    (params.zip impl.params).filterMap fun (source, target) => if bounds.contains target then some source else none
  return ⟨entry.1, required impl.keyParams, required impl.orderParams⟩

def procedure (name : String) (d : Proc) (view : RequirementView) (explain : Bool) : Procedure :=
  let methods := view.methods
  let uses := view.forProcedure name d
  let unconditional := fun k n => uses.any fun u => u.selectedBody.isNone && u.goal == .property k (.var n)
  let keys := d.params.filter fun n => d.keyParams.contains n || unconditional .key n
  let orders := d.params.filter fun n => !keys.contains n && (d.orderParams.contains n || unconditional .order n)
  let requirements := uses.filter fun u => match u.selectedBody, u.goal with
    | none, .property .order (.var n) => !keys.contains n
    | _, _ => true
  { name, params := d.params, keyParams := keys, orderParams := orders, requirements, explainRequirements := explain
    deadlockFree := d.deadlockFree
    defaultOverrides := ((methods.lookup d.name).filter (·.hasDefault)).toList.flatMap (fun b => b.targets.reverse.map Prod.fst)
    floatParam? := if d.floatFamily then d.params.head? else none
    methodBindings? := if d.isMethod then (methods.lookup d.name).map fun b => b.targets.reverse.map (·.1) else none
    interfaceMember? := d.interfaceMember
    methodFamilies? := do
      let b ← methods.lookup d.name
      guard (!b.families.isEmpty)
      return b.families.reverse.map fun (name,f) => Ty.named name (f.params.map Ty.var) :: f.associated
    methodReceiverBindings? := do
      let b ← methods.lookup d.name
      guard (!b.receivers.isEmpty)
      return b.receivers.reverse.filterMap (receiverBinding d.params.tail view.procedures)
    formals := d.args.map fun a =>
      let choices := a.origins.bind fun o => if o matches .alternatives .. then some o.roots else none
      ⟨a.name, a.ty, a.live, d.liveOnExit true a, d.liveOnExit false a, a.exactRoot?, choices, a.productRoots?,
       if d.valueInputs.contains a.name then some true else none⟩ }

private def nominal (records : List Record) (origin : Option String) (r : Record) : Nominal :=
  let origin := origin.map fun file => r.layoutAuthority ⟨file,some file⟩
  let fields := r.fields.filterMap fun f =>
    if r.canReadFieldFrom origin f.name then some ⟨f.name, f.ty⟩ else none
  { name := r.name, params := r.params, resource := r.isResource, hostOwned := r.isHostOwned,
    anchor := r.anchor, anchorView? := r.anchor.map Ty.anchorView,
    anchorField? := if r.canOpenFrom origin then r.anchorField else none,
    pairedRoots? := r.pairRoots? records (r.params.map Ty.var),
    pairedFields? := if r.canOpenFrom origin then r.pairedFields else none,
    constructible := r.canOpenFrom origin, fields := if r.cases.isEmpty then fields else []
    alternatives := if r.openCases || r.canOpenFrom origin then
      r.cases.zipIdx.map fun ((name,_),i) => (name,(r.caseFields (r.params.map Ty.var) i).map (·.1.ty))
      else []
    uses := r.derives.map fun use => match use with | .duplicate => "copy" | .forget => "forget" | .share => "share"
    openMethods := r.vtable.map Prod.fst
    hostView := r.isHostView, reprC := r.reprC, alignment := r.alignment, allocator := r.allocator,
    disposer := r.disposer }

/-- Check the whole program. An external client sees public declarations; a supplied
    origin sees that module's lexical scope. Both use original source spellings. -/
def ofProgram (p : Program) (callerOrigin : Option String := none) : Result Interface :=
  withRequirements p fun scope methods _ rows =>
    let byName := if methods.isEmpty then {} else Std.HashMap.ofList (scope.procs.map fun d => (d.name, d))
    let view : RequirementView := ⟨methods, rows, byName, p.records, callerOrigin⟩
    let procedures := (p.procs.zip scope.procs).filterMap fun (source, authored) => do
      let visible ← match callerOrigin with
        | none => scope.publics[source.name]?
        | some origin => (scope.resolveCall ⟨origin,some origin⟩ source.name).toOption
      guard (visible.name == authored.name)
      return procedure source.name authored view (callerOrigin == some authored.origin)
    -- Checking topologically orders records for layout. Preserve declaration order,
    -- including forward references, from the now-checked program.
    ⟨procedures, p.records.map (nominal p.records callerOrigin), []⟩

/-- Project the already admitted package vocabulary for Surface provider bindings. -/
def ofChecked (p : Checked) (rows : Requirements.Table) : Interface := Id.run do
  let procs := p.procs.map (·.decl)
  let view : RequirementView := ⟨p.methods, rows, Std.HashMap.ofList (procs.map fun d => (d.name,d)),
                                  p.records, none⟩
  return ⟨(procs.filter (!·.isPrivate)).map (fun d => procedure d.name d view false),
          p.records.map (nominal p.records none), []⟩

/-- Project the host-visible declarations of the linked source. -/
def ofFiles (input : Vive.Source.Files) (callerOrigin : Option String := none) : Result Interface := do
  let parsed ← Vive.Frontend.fromFiles input
  return { (← ofProgram parsed.program callerOrigin) with byteLayouts := parsed.byteLayouts }

/-- Project supplied module texts without reading the filesystem. -/
def ofSource (sources : Vive.Source.Texts) (callerOrigin : Option String := none) : Result Interface :=
  ofFiles {texts := sources} callerOrigin

/-- Distinguish a checked source refusal from failure to read its files. -/
def queryFile (path : System.FilePath) (within : Bool) : IO (Result Interface) := do
  let origin ← if within then some <$> IO.FS.realPath path else pure none
  let input ← Vive.Source.load (origin.getD path)
  return ofFiles input (origin.map (·.toString))

/-- The public interface of a library and its imports, as seen from outside. -/
def fromFile (path : System.FilePath) : IO Interface := do
  IO.ofExcept (← queryFile path false)

/-- Include declarations accessible to code inside the entry file. -/
def withinFile (path : System.FilePath) : IO Interface := do
  IO.ofExcept (← queryFile path true)

/-- Return the texts loaded by Core. A checked snapshot derives its public
    interface from precisely those texts. -/
def sourceEnvelope (path : System.FilePath) (withInterface : Bool)
    (additional : List System.FilePath := []) : IO (Result Value) := do
  let origin ← IO.FS.realPath path
  let roots := origin :: (← additional.mapM IO.FS.realPath)
  let input ← Vive.Source.loadRoots roots
  let fields := [("version", encode (1 : Nat)), ("entry", encode origin.toString), ("sources", encode input.sourceTexts)]
  let fields := if additional.isEmpty then fields else ("roots", encode (roots.map (·.toString))) :: fields
  return do
    let fields ← if withInterface then do
      let interface ← ofFiles input
      pure (("interface", encode interface) :: fields)
    else pure fields
    return object fields

/-- The native tool and the interpreted script share the refresh-independent query and diagnostics. -/
def command (render : Interface → String) (args : List String) : IO UInt32 := do
  let checked := fun path within => do return (← queryFile path within).map render
  let sources := fun path (rest : List String) withInterface => do
    return (← sourceEnvelope path withInterface (rest.map System.FilePath.mk)).map (·.compress)
  let query : IO (Result String) ← match args with
    | [path] => pure (checked path false)
    | ["--within", path] => pure (checked path true)
    | "--snapshot" :: path :: rest => pure (sources path rest true)
    | "--sources" :: path :: rest => pure (sources path rest false)
    | _ => IO.eprintln "usage: declarations [--within] FILE | declarations (--snapshot | --sources) FILE..."; return 2
  try
    match ← query with
    | .ok output => IO.println output; return (0 : UInt32)
    | .error diagnostic => IO.eprintln diagnostic; return 65
  catch e =>
    IO.eprintln e.toString
    return 1

end Vive.Core.Declarations
