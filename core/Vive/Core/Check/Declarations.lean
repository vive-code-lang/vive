-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Core.Requirements.Predicate
import Vive.Core.Check.ByteMap
import Vive.Core.Check.Records
import Vive.Core.Check.WorkingSlots
import Vive.Core.Check.Derivations
import Vive.Core.StorageProvider
import Vive.Core.Foreign
import Vive.Core.Foreign.Storage

/-! Check record layouts and procedure declarations before resolving instruction bodies. -/
namespace Vive.Core

open Check

/-- Every declared callback names an available target with its full tuple
    of type arguments. Foreign drivers also require the scoped C ABI. -/
def Check.checkCallbackHeader (p : Program) (d : Proc) : Result Unit := do
  if let some (name,types) := d.callback then
    let target ← findProc p name
    if d.foreignSymbol.isSome || d.isRegion then
      types.forM (validType (findDecl? p.records Record.name) d.params false)
      Requirements.checkArguments p.records target (target.params.zip types)
      Foreign.checkDriverCallback d target types p.records
    else Foreign.checkCallbackArity target types
  else if d.callbackLoans then
    throw "a captured prefix requires a scoped callback"
  else if d.foreignMode.lendsControls then
    throw "an ambient driver must bind a scoped callback"
  else if d.foreignMode.scopesControls then
    throw "a control scope must bind a scoped callback"

def Check.checkDecl (p : Program) (d : Proc) (concreteImage : Bool)
    (index : RecordIndex p.records := .direct _) : Result Unit := do
  checkParams d.params
  Identifier.distinct "type constraint" (d.keyParams ++ d.orderParams)
  for n in d.keyParams ++ d.orderParams do
    unless d.params.contains n do throw s!"unknown constrained type parameter '{n}'"
  Identifier.distinct "slot name" (d.slots.map (·.name))
  checkSlotDeclarations p d index
  Analysis.withMembers d.args.length (d.args.map (·.name)) fun formal => do
    for names in [d.yes, d.no] do
      Identifier.distinct "argument in return signature" names
      for name in names do
        unless formal name do throw s!"unknown return argument '{name}'"
  for s in d.args do
    completeType s.ty
    if !s.live && s.ty.isHostBorrow && (d.liveOnExit true s || d.liveOnExit false s) then
      throw "borrowed host values cannot escape as results"
  Identifier.distinct "label" (d.labels.map Prod.fst)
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

def Check.checkLocal (p : Program) (concreteImage : Bool) (d : Proc)
    (types : SlotChecks p.records := {}) : Result Unit := do
  checkCallLoanSource concreteImage d
  if let some spec := d.byteMap then atSource d.location (spec.checkMapper p)
  atSource d.location (checkDecl p d concreteImage types.record)
  atSource d.location (checkWorkingNames d)
  d.slots.forM fun s => atSource (s.location.getD d.location) (checkSlotType p d.params s.ty types)

def Check.methodSlot (p : Program) (records : List Record) (member : String) (ty : Ty) (mode : MethodMode) : Result Unit := do
  if Foreign.isStore ty || (Foreign.receiverStore? (ty,mode)).isSome then
    let store := ty.referent
    validType (findDecl? p.records Record.name) [] false store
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
    validType (findDecl? p.records Record.name) [] false obj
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
  let scope ← checkRecords p.records
  let records := scope.ordered
  let mut objects := ObjectShape.Admissions.start (Thunk.pure scope.index)
  let mut derived : Derivations := {}
  for r in records do
    checkDisposer r
    checkDisposalWorker p r concreteImage
    if let some a := r.allocator then
      unless Foreign.isCSymbol a.allocate && Foreign.isCSymbol a.release && a.allocate != a.release do
        throw s!"'{r.name}': allocator needs distinct allocation and release symbols valid in C"
    if !r.vtable.isEmpty then
      Identifier.distinct "interface member" (r.vtable.map Prod.fst)
      for (member,slots) in r.vtable do
        unless Identifier.valid member do throw s!"invalid open interface method name '{member}'"
        for (ty,mode) in slots do
          methodSlot p records member ty mode
    if r.reprC then
      if r.isPrivate || r.isScoped || r.isResource then
        throw s!"'{r.name}': repr C requires a public ordinary product"
      objects ← objects.require (.named r.name (r.params.map Ty.var))
    for use in r.derives do
      derived ← (derived.add scope.index use (.named r.name (r.params.map Ty.var))).mapError
        fun ty => s!"'{r.name}' cannot derive {use.spelling} because '{ty}' lacks that permission"
  let declarations := localBodies.getD p.procs
  if let some instances := ObjectShape.instances? records then
    let roots := records.flatMap (fun r => r.fields.map (·.ty)) ++
      declarations.flatMap (fun d => d.slots.map (·.ty))
    for t in ← instances roots do
      objects ← (objects.require t).mapError fun e => s!"{t.spelling}: {e}"
  let types : SlotChecks p.records := ⟨scope.index,objects.validator⟩
  declarations.forM fun d => checkLocal p concreteImage d types
  return records

theorem Check.records_checked (checked : checkDeclarations p locals concrete = .ok rs) : CheckedRecords p.records rs := by
  unfold checkDeclarations at checked
  obtain ⟨scope, _, checked⟩ := Result.bind_ok checked
  repeat' first
    | obtain ⟨_, _, checked⟩ := Result.bind_ok checked
    | split at checked
  all_goals cases checked; exact scope.checked

/-- Every resulting declaration, including its flags and fields, came from the input. -/
theorem Check.declaration_records (checked : checkDeclarations p locals concrete = .ok rs) : rs.Perm p.records :=
  (records_checked checked).perm

end Vive.Core
