import Vive.Core.Requirements.Structural
import Vive.Core.Check.ByteMap
import Vive.Core.Check.Operands
import Vive.Core.Check.Parameters
import Vive.Core.Check.SlotDeclarations
import Vive.Core.ValueInputs
import Vive.Core.StorageProvider
import Vive.Core.Foreign
import Vive.Core.Foreign.Storage
import Vive.Core.Check.DeclarationOrder

/-! Check record layouts and procedure declarations before resolving instruction bodies. -/
namespace Vive.Core

open Check

def Check.checkHostKind (p : Program) : HostView.Kind → Result Unit
  | .record name | .slice (.record name) => do
    let record ← Check.findRecord p name
    unless record.isHostView do throw s!"'{name}' must name a borrowed host record"
  | .text | .slice .text => pure ()

def Check.checkCaseAnchor (p : Program) (r : Record) (t : Ty) : Result Unit := do
  if !r.cases.isEmpty then
    if let some roots := t.scopedRoots? p.records then
      let .single root := roots | throw "a stored position needs each of its exact roots"
      unless some root == r.anchor do throw "a stored position must share the variant's exact root type"

private def completeType : Ty → Result Unit
  | .arrayPrefix .. => throw "an array prefix must be a local slot"
  | _ => pure ()

def Check.checkField (p : Program) (find : String → Result Record) (r : Record) (f : Field) : Result Unit := do
  completeType f.ty
  let role := r.pairedFields.any (fun (a,b) => f.name == a || f.name == b)
  let position := r.anchorField.isSome || role || r.sameRootField p.records f
  if r.isHostView then
    match f.ty with
    | .word | .boolean => pure ()
    | .host kind => checkHostKind p kind
    | _ => throw "host fields must refer to declared records, supported slices or scalars"
  else if r.anchor.isSome then
    match f.ty with
    | .bytes => pure ()
    | .ref t | .slice t => validType find r.params false t
    | t => do
      checkCaseAnchor p r t
      validType find r.params (position || !r.cases.isEmpty) t
  else validType find r.params position f.ty

private def checkAttributes (find : String → Result Record) (r : Record) : Result Unit := do
  if r.isHostView && !r.params.isEmpty then throw "a host record has no type parameters"
  if r.isHostOwned && (r.isResource || !r.fields.isEmpty || !r.params.isEmpty) then
    throw s!"opaque host type '{r.name}' cannot have fields, parameters or a resource declaration"
  if let some root := r.anchor then
    unless r.isPrivate && !r.isResource && !r.isHostOwned do throw "an anchored record must be private"
    match root with
    | .slice elem => validType find r.params false elem
    | .bytes | .mutbytes | .packedBytes .. => pure ()
    | _ => validType find r.params false root

def Check.checkProjections (p : Program) (r : Record) : Result Unit := do
  if r.anchorField.isSome then
    let [inner] := r.fields | throw "a scoped projection requires one nested position"
    unless r.readableFields.isEmpty do throw "a nested position cannot be exposed as a borrowed field"
    let some (_, field) := r.rootProjection? p.records | throw "unknown or private scoped projection"
    unless inner.ty.scopeRoot? p.records == some field.ty do
      throw "nested position must be scoped to the declared field type"
  if r.pairedFields.isSome then
    unless r.isPrivate && !r.isResource && r.anchor.isNone && r.readableFields.isEmpty do
      throw "a paired position must be private with unexposed fields"
    unless (r.pairRoots? p.records (r.params.map Ty.var)).isSome do
      throw "a paired record requires two distinct fields with single scoped roots"
    unless r.cases.isEmpty do throw "only an ordinary record can pair position fields"

/-- The case table partitions the flattened fields into named payloads. -/
def Check.checkCases (r : Record) : Result Unit := do
  if r.cases.isEmpty then return
  unique s!"case in '{r.name}'" (r.cases.map Prod.fst)
  let total := (r.cases.map Prod.snd).sum
  unless total == r.fields.length do
    throw s!"variant '{r.name}' declares {total} payload fields but contains {r.fields.length}"

def Check.checkRecord (p : Program) (find : String → Result Record) (r : Record) : Result Unit := do
  if reservedTypeName r.name then throw s!"reserved record name '{r.name}'"
  checkParams r.params
  checkAttributes find r
  unique s!"field in '{r.name}'" (r.fields.map (·.name))
  checkProjections p r
  checkCases r
  r.fields.forM fun f => atSource (f.location.getD s!"{r.name}.{f.name}") (checkField p find r f)

def Check.indexedRecord (names : Std.HashMap String Record) (n : String) : Result Record :=
  names[n]?.elim (.error s!"unknown record '{n}'") .ok

def Check.checkRecords (p : Program) : Result (List Record) := do
  unique "record name" (p.records.map (·.name))
  let names := Std.HashMap.ofList (p.records.map fun r => (r.name,r))
  p.records.forM (checkRecord p (indexedRecord names))
  orderRecords p.records names

private theorem checkRecords_perm (checked : checkRecords p = .ok sorted) : sorted.Perm p.records := by
  unfold checkRecords at checked
  obtain ⟨_, _, checked⟩ := Result.bind_ok checked
  obtain ⟨_, _, sorted⟩ := Result.bind_ok checked
  exact orderRecords_perm sorted

/-- Every declared callback names an available target with its full tuple
    of type arguments. Foreign drivers also require the scoped C ABI. -/
def Check.checkCallbackHeader (p : Program) (d : Proc) : Result Unit := do
  if let some (name,types) := d.callback then
    let target ← findProc p name
    if d.foreignSymbol.isSome || d.isRegion then
      types.forM (validTy p d.params false)
      Requirements.checkArguments p.records target (target.params.zip types)
      Foreign.checkDriverCallback d target types p.records
    else Foreign.checkCallbackArity target types
  else if d.callbackLoans then
    throw "a captured prefix requires a scoped callback"
  else if d.foreignMode.lendsControls then
    throw "an ambient driver must bind a scoped callback"
  else if d.foreignMode.scopesControls then
    throw "a control scope must bind a scoped callback"

def Check.checkDecl (p : Program) (d : Proc) (concreteImage : Bool) : Result Unit := do
  checkParams d.params
  unique "type constraint" (d.keyParams ++ d.orderParams)
  for n in d.keyParams ++ d.orderParams do
    unless d.params.contains n do throw s!"unknown constrained type parameter '{n}'"
  unique "slot name" (d.slots.map (·.name))
  checkSlotDeclarations p d
  let formals := Std.HashSet.ofList (d.args.map (·.name))
  for names in [d.yes, d.no] do
    unique "argument in return signature" names
    for name in names do
      unless formals.contains name do throw s!"unknown return argument '{name}'"
  for s in d.args do
    completeType s.ty
    if !s.live && s.ty.isHostBorrow && (d.liveOnExit true s || d.liveOnExit false s) then
      throw "borrowed host values cannot escape as results"
  unique "label" (d.labels.map Prod.fst)
  for (name, pc) in d.labels do
    unless pc < d.body.size do throw s!"label '{name}' has no instruction"
  if d.nativeLeaf matches some (.linked _) then
    unless concreteImage do throw "linked workers are issued after source admission"
  else if d.nativeLeaf matches some (.assembly _) | some (.ambient _) | some (.region ..) then
    Foreign.checkInstruction d p.records
  else if let some symbol := d.foreignSymbol then
    Foreign.checkDeclaration d symbol p.records
  else if d.isMethod then
    if d.params.isEmpty || d.floatFamily then throw "a method needs a nominal policy type parameter"
  else if d.body.isEmpty then throw "empty procedure"
  checkCallbackHeader p d

def Check.checkSlotType (p : Program) (params : List String) : Ty → Result Unit
  | .host kind => checkHostKind p kind
  | .span | .bytes | .mutbytes | .packedBytes .. | .slice .bytes => pure ()
  | .view _ t => do
    validTy p params false t
    ObjectShape.validate p.records t
  | .ref t | .slice t => validTy p params false t
  | t => validTy p params true t

/-- A private input or staged result may change a formal's visible name.
    All working names must be unique and a declared loan must still
    designate its original slot. This also covers reified declarations. -/
def Check.checkWorkingNames (d : Proc) : Result Unit := do
  if d.valueInputs.isEmpty && d.stagedResults.isEmpty then return
  unless ValueInputs.validStaging d do
    throw "staged result conflicts with a retained value parameter"
  let working := ValueInputs.workingNames d
  unique "slot name in procedure body" working
  let roots := d.slots.flatMap Slot.roots
  if roots.isEmpty then return
  let declared := d.slots.map (·.name)
  roots.forM fun parent => do
    unless working.idxOf parent == declared.idxOf parent do
      throw s!"private binding redirects loan origin '{parent}'"

/-- Check declarations introduced while resolving a body. Existing slots
    are in scope for name and origin lookup. -/
def Check.checkIssued (p : Program) (d : Proc) (added : List Slot) : Result Unit := do
  if added.isEmpty then return
  unique "slot name" (d.slots.map (·.name))
  checkWorkingNames d
  checkPositions p d added
  checkInitialLocals p d added
  added.forM fun s => (checkSlotType p d.params s.ty).mapError fun why => s!"generated slot '{s.name}': {why}"

/-- View materialization and restoration are issued by elaboration
    and may be reified by a concrete worker. -/
def Line.callLoanAction (l : Line) : Bool :=
  match l.content with
  | .text ("lend octets" :: _) | .text ("return octets" :: _)
  | .text ("lend elements" :: _) | .text ("return elements" :: _) => true
  | _ => false

def Check.checkCallLoanSource (concreteImage : Bool) (d : Proc) : Result Unit := do
  if !concreteImage then
    if let some l := d.body.find? Line.callLoanAction then
      throw s!"{l.location}: temporary views are issued by call elaboration"

def Check.checkLocal (p : Program) (concreteImage : Bool) (d : Proc) : Result Unit := do
  checkCallLoanSource concreteImage d
  if let some spec := d.byteMap then atSource d.location (spec.checkMapper p)
  atSource d.location (checkDecl p d concreteImage)
  atSource d.location (checkWorkingNames d)
  d.slots.forM fun s => atSource (s.location.getD d.location) (checkSlotType p d.params s.ty)

def Check.methodSlot (p : Program) (records : List Record) (member : String) (ty : Ty) (mode : MethodMode) : Result Unit := do
  if Foreign.isStore ty || (Foreign.receiverStore? (ty,mode)).isSome then
    let store := ty.referent
    validTy p [] false store
    unless (store.dropParams records).isSome do throw s!"'{member}': open stores require disposable residents"
    return ()
  let loan := (Foreign.receiverLoan? (ty,mode)).isSome
  if loan && ty == .slice .bytes then return ()
  if ty.isBorrowed && mode == .output && !loan then
    throw s!"'{member}': return a shared ref<T> or slice<T> borrowed from the receiver"
  let obj := match ty with | .ref e | .slice e | .view true e => e | t => t
  if mode == .edit && !(ty matches .named .. | .view true _) then
    throw s!"'{member}': open edits require a mobile owner, C product, mutable typed view, slot store or buffer"
  if ty.isTypedView && mode != .edit then throw s!"'{member}': an open mutable view requires edit"
  unless ty.isByteView do
    validTy p [] false obj
    if (Foreign.privateCarrier? records (ty,mode)).isSome then
      unless Foreign.admitsOwner records obj && !Foreign.admitsSnapshot records obj do
        throw s!"'{member}': {Foreign.ownerRefusal records obj}"
      return ()
    if Foreign.sharedInterface records ty then return ()
    let unrestricted ← ObjectShape.allBitsValid records obj
    if loan && !unrestricted then throw s!"'{member}': an open loan result requires unrestricted elements"
    if mode == .edit && !unrestricted then throw s!"'{member}': open edits require unrestricted elements"

def Check.checkDisposer (r : Record) : Result Unit := do
  if let some symbol := r.disposer then
    unless (StorageProvider.worker? symbol).isSome || Foreign.isCSymbol (StorageProvider.symbol symbol) do
      throw s!"'{r.name}': dispose requires a C function name"
    unless r.isPrivate && !r.isScoped && !r.isResource && r.derives.isEmpty &&
        !r.fields.isEmpty && r.fields.all (·.ty == .word) do
      throw s!"'{r.name}': dispose requires a private record of words without derive"

def Check.disposalWorker (r : Record) (d : Proc) : Result Unit := do
  unless d.params.isEmpty && !d.isMethod && !d.capabilities.used &&
      d.args.length == r.fields.length &&
      d.args.all (fun s => s.live && s.ty == .word && s.brand.isNone && s.methodMode == .input) do
    throw s!"'{r.name}': disposer '{d.sourceName}' must accept one word per field and return no values"
  if d.isPrivate && d.origin != r.origin then
    throw s!"'{r.name}': private disposer '{d.sourceName}' belongs to another module"

def Check.checkDisposalWorker (p : Program) (r : Record) (concreteImage : Bool) : Result Unit := do
  if !concreteImage then
    if let some target := r.disposer.bind StorageProvider.worker? then
      disposalWorker r (← findProc p target)

def Check.checkDeclarations (p : Program) (localBodies : Option (List Proc) := none) (concreteImage := false) : Result (List Record) := do
  let records ← checkRecords p
  let mut objects := ObjectShape.Admissions.start records
  for r in records do
    checkDisposer r
    checkDisposalWorker p r concreteImage
    if let some a := r.allocator then
      unless Foreign.isCSymbol a.allocate && Foreign.isCSymbol a.release && a.allocate != a.release do
        throw s!"'{r.name}': allocator needs distinct allocation and release symbols valid in C"
    if !r.vtable.isEmpty then
      unique "interface member" (r.vtable.map Prod.fst)
      for (member,slots) in r.vtable do
        unless Identifier.valid member do throw s!"invalid open interface method name '{member}'"
        for (ty,mode) in slots do
          methodSlot p records member ty mode
    if r.reprC then
      if r.isPrivate || r.isScoped || r.isResource then
        throw s!"'{r.name}': repr C requires a public ordinary product"
      objects ← objects.require (.named r.name (r.params.map Ty.var))
    for use in r.derives do
      unless ((Ty.named r.name (r.params.map Ty.var)).useParams records use).isSome do
        throw s!"'{r.name}' cannot derive {repr use} from its fields"
  let declarations := localBodies.getD p.procs
  if let some instances := ObjectShape.instances? records then
    let roots := records.flatMap (fun r => r.fields.map (·.ty)) ++
      declarations.flatMap (fun d => d.slots.map (·.ty))
    for t in ← instances roots do
      objects ← (objects.require t).mapError fun e => s!"{t.spelling}: {e}"
  declarations.forM (checkLocal p concreteImage)
  return records

/-- Declaration checking can reorder nominal types for dependency resolution.
    Every resulting record, including its flags and fields, came from the input. -/
theorem Check.declaration_records (checked : Check.checkDeclarations p locals concrete = .ok rs) : rs.Perm p.records := by
  unfold Check.checkDeclarations at checked
  obtain ⟨ordered, sort, checked⟩ := Result.bind_ok checked
  repeat' first
    | obtain ⟨_, _, checked⟩ := Result.bind_ok checked
    | split at checked
  all_goals cases checked; exact checkRecords_perm sort

end Vive.Core
