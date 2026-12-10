import Vive.Source.Instruction
import Vive.Core.Result
import Vive.Core.IR.ValueType
import Vive.Core.IR.LoanOrigin
import Vive.Core.IR.Assembly
import Vive.Core.IR.CCall
import Vive.Core.IR.ResourceEffect
import Vive.Core.IR.Grants
import Vive.Core.IR.FieldIdentity
import Vive.Core.IR.Interface
import Vive.Std.Manifest

/-! Source declarations before instruction resolution. -/
namespace Vive.Core

structure Field where
  name : String
  ty : Ty
  location : Option String := none
  isOrderField : Bool := false
  deriving Repr, Inhabited

/-- Geometry and non-unwinding destruction granted by the host's concrete Rust
    type artifact. Source text cannot supply this capability. -/
structure HostOwnedBinding where
  typeIdentity : String
  size : Nat
  alignment : Nat
  dropSymbol : String
  deriving Repr, Inhabited

/-- Uses that need no runtime method or destructor. Each can be exported independently. -/
inductive ValueUse where
  | duplicate | forget | share
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A nominal resident selects both sides of its storage contract. -/
structure StorageAllocator where
  allocate : String
  release : String
  deriving BEq, Repr, Inhabited

inductive MethodMode where
  | input | output | edit
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev MethodSlots := List (Ty × MethodMode)

structure Record where
  name : String
  fields : List Field
  params : List String := []
  origin : String := ""
  isPrivate : Bool := false
  isResource : Bool := false
  isHostOwned : Bool := false
  isHostView : Bool := false
  hostBinding : Option HostOwnedBinding := none
  /-- The declaring module permits this sealed value to cross a worker boundary. -/
  mobile : Bool := false
  /-- Fields clients may project through a shared reference to a private record. -/
  readableFields : List String := []
  /-- A sibling file explicitly authorized to use this product layout. -/
  peer : Option String := none
  issuedIn : Option String := none
  /-- An owned local record can require an exact shared view for its lifetime. -/
  anchor : Option Ty := none
  /-- A scoped wrapper owns the position for this specific field of its root. -/
  anchorField : Option String := none
  /-- Fields that carry two independently scoped positions, in root order. -/
  pairedFields : Option (String × String) := none
  derives : List ValueUse := []
  /-- Variant cases partition the declared fields in order. A product has no cases. -/
  cases : List (String × Nat) := []
  openCases : Bool := false
  /-- A borrowed open interface is opaque to Vive storage. The C ABI
      exposes these ordered callback slots through one shared table. -/
  vtable : List (String × MethodSlots) := []
  reprC : Bool := false
  alignment : Option Nat := none
  allocator : Option StorageAllocator := none
  disposer : Option String := none
  /-- The declaring module's empty constructor and its scalar overrides. -/
  emptyValue? : Option (List (String × Int)) := none
  deriving Repr, Inhabited

def Record.fieldsAt (r : Record) (args : List Ty) : List Field :=
  r.fields.map fun f => { f with ty := f.ty.subst (r.params.zip args) }

/-- The same field indices describe the checker, the reference payload and the native union. -/
def Record.caseFields (r : Record) (args : List Ty) (tag : Nat) : List (Field × Nat) :=
  let first := ((r.cases.take tag).map Prod.snd).sum
  (((r.fieldsAt args).drop first).take (r.cases[tag]!.2)).zipIdx first

/-- A host value has no source representation. Only the declaring module can open
    private records and resources. -/
def Record.canOpenFrom (r : Record) (origin : Option String) : Bool :=
  !r.isHostOwned && r.vtable.isEmpty && (!(r.isPrivate || r.isResource) || origin == some r.origin)

def Record.canReadFieldFrom (r : Record) (origin : Option String) (field : String) : Bool :=
  r.canOpenFrom origin || (!r.isHostOwned && r.readableFields.contains field)

/-- A family can declare a callable in a file that did not author it.
    An additional layout permission requires both identities to agree. -/
structure LayoutSite where
  file : String
  issuedIn : Option String := none

instance : Coe String LayoutSite := ⟨fun file => {file}⟩

def Record.layoutSite (r : Record) : LayoutSite := ⟨r.origin,r.issuedIn⟩

def LayoutSite.grants (owner : LayoutSite) (peer : Option String) (user : LayoutSite) :=
  peer == some user.file && user.issuedIn == some user.file && owner.issuedIn == some owner.file

def Record.layoutAuthority (r : Record) (site : LayoutSite) :=
  if r.layoutSite.grants r.peer site && !r.isResource && !r.isHostView &&
      r.cases.isEmpty && r.allocator.isNone && r.disposer.isNone then r.origin else site.file

abbrev Record.canOpenAt (r : Record) (site : LayoutSite) := r.canOpenFrom (some (r.layoutAuthority site))
abbrev Record.canReadFieldAt (r : Record) (site : LayoutSite) := r.canReadFieldFrom (some (r.layoutAuthority site))

def Record.hasOrderProjection (r : Record) : Bool := r.fields.any (·.isOrderField)

def Record.orderFieldsAt (r : Record) (args : List Ty) : List Field :=
  let fields := r.fieldsAt args
  if r.hasOrderProjection then fields.filter (·.isOrderField) else fields

/-- Program-owned immutable bytes, interned alongside the checked procedures. -/
structure ByteLiteral where
  data : Array UInt8
  region : Nat := 0
  /-- Native relocation. Reference resolves the symbol to its checked bytes
      before interning. An extent of zero is unresolved. -/
  linked : Option (String × Nat) := none
  deriving Repr, Inhabited

/-- Immutable descriptors available in a local slot at procedure entry. -/
inductive ByteSource where
  | literal (value : ByteLiteral)
  | input (index : Nat)
  deriving Repr, Inhabited

/-- A physical formal can back a distinct body-visible binding. This identity
    survives specialization after the entry copy has already been emitted. -/
inductive FormalBinding where
  | value (source : String)
  | edit (source : String)
  | result (source : String)
  deriving Repr, Inhabited

def FormalBinding.name : FormalBinding → String
  | .value source | .edit source | .result source => source

structure Slot extends Field where
  binding : Option FormalBinding := none
  brand : Option Vive.Core.IR.FieldIdentity := none
  live : Bool := false
  origins : Option (LoanOrigin String) := none
  byteSource : Option ByteSource := none
  /-- Resolved from the declared type on every admission, including specialization. -/
  derivedForget : Option (List String) := none
  /-- Parent slot and field index in a product partition issued by the checker. -/
  placeHome : Option (Nat × Nat) := none
  deriving Repr, Inhabited

/-- Byte loans already carry their access mode in the type. -/
def Slot.methodMode (s : Slot) : MethodMode :=
  if !s.live then .output
  else if s.ty.byteCarrier != .mutbytes && (s.binding matches some (.edit _)) then .edit
  else .input

def Slot.roots (s : Slot) := (s.origins.map LoanOrigin.roots).getD []

def Slot.exactRoot? (s : Slot) := s.origins.bind LoanOrigin.exact?

def Slot.productRoots? (s : Slot) := s.origins.bind LoanOrigin.product?

/-- Parents precede their fields, so all physical addresses need a single forward walk. -/
def Slot.addresses (slots : Array Slot) : Array (Nat × List Nat) := Id.run do
  let mut addresses : Array (Nat × List Nat) := #[]
  for (s,i) in slots.toList.zipIdx do
    let address := match s.placeHome with
      | some (parent,field) =>
        let (root,path) := addresses[parent]!
        (root,path ++ [field])
      | none => (i,[])
    addresses := addresses.push address
  return addresses

def Slot.byteLiteral (slot : Slot) : Option ByteLiteral :=
  match slot.byteSource with | some (.literal b) => some b | _ => none

/-- An incoming shared reference cannot be rebound or consumed. Passing its
    pointer by value keeps the address and lifetime of the original object. -/
def Slot.sharedReferenceInput (s : Slot) : Bool :=
  s.live && s.origins.isNone && (s.ty matches .ref _)

def ByteSource.admitted (args : List Slot) : ByteSource → Bool
  | .literal lit => lit.linked.all (fun (_,size) => size > 0)
  | .input i => (args[i]?).any fun s => s.ty == .bytes && s.live

export IR (WordWidth)

/-- Immutable unsigned words supplied by a literal table declaration. -/
structure WordTable where
  width : WordWidth
  words : Array UInt64
  deriving Repr, Inhabited

structure Line where
  location : String
  content : Vive.Source.Instruction
  /-- Type arguments of calls and layout queries, resolved in lexical scope
      before a nominal record and a parameter can share a spelling. -/
  resolvedCall : Option (List Ty) := none
  literalTable : Option WordTable := none
  grantCut : Option IR.GrantCut := none
  isolatedCall : Bool := false
  effectLimit : Option (List Effects.Permit) := none
  totalFork : Bool := false
  tailCall : Bool := false
  /-- Preserve the input home of a key snapshot during worker rechecking. -/
  keySnapshot : Bool := false
  /-- Original file of an ordinary authored header. -/
  issuedIn : Option String := none
  deriving Repr, Inhabited

def Line.words (ln : Line) := ln.content.words

/-- Native code may cache the ordinary result for inputs `0 .. count - 1`.
    Preserve the author’s name and location through private specialization. -/
structure TableSpec where
  count : Nat
  width : Option WordWidth
  sourceName : String := ""
  location : String := ""
  deriving Repr, Inhabited

def TableSpec.maxCount : Nat := 65536

def TableSpec.checkCount (n : Nat) : Result Unit :=
  unless n > 0 && n ≤ maxCount do throw s!"table count must be between 1 and {maxCount}"

inductive MapCapture where
  | word | bytes
  deriving BEq, Repr, Inhabited

def MapCapture.ty : MapCapture → Ty
  | .word => .word
  | .bytes => .bytes

structure MapSpec where
  input : ByteLayout
  /-- Without a separate output view, update each input element in place. -/
  separateOutput : Option ByteLayout
  mapper : String
  capture : Option MapCapture := none
  reverseInput : Bool := false
  deriving Repr, Inhabited

def MapSpec.output (s : MapSpec) := s.separateOutput.getD s.input
def MapSpec.inPlace (s : MapSpec) := s.separateOutput.isNone

/-- A descriptor transport is parametric in its buffer element. The trusted provider moves
    whole descriptors without observing or disposing their elements and may cross threads. -/
inductive ForeignMode where
  | localCall | threadSafe | transport
  /-- A noescape driver that establishes default FP controls for each callback. -/
  | defaultFP (threadSafe : Bool)
  /-- A driver restores incoming controls without supplying defaults. -/
  | savedFP (threadSafe : Bool)
  | noescape (threadSafe : Bool := false) (providerControls : Bool := false)
  deriving Repr, Inhabited, DecidableEq

/-- Private bounds slots for a child of the backing in slot zero. Only
    exclusive-slice lowering installs these on a bounded worker. -/
structure ChildWindow where
  first : Nat
  count : Nat
  deriving Repr, Inhabited

/-- Strict scalar ABI, driver scalar ABI, or a target-evaluated loop region. -/
inductive ExpressionPolicy where | strictCall | nativeCall | region | orderedRegion
  deriving Repr, Inhabited, BEq

/-- Materialize a cast in the floating environment or let the native driver inline it. -/
inductive CastEvaluation where | strict | driverInline
  deriving Repr, Inhabited, BEq

/-- Native IEEE operations that observe the caller's floating controls and flags. -/
inductive AmbientOp where
  | fromU32 (p : IEEE.Precision) | fromI32 (p : IEEE.Precision)
  | fromU64 (p : IEEE.Precision) | fromI64 (p : IEEE.Precision)
  | convert (src dst : IEEE.Precision)
  | fromBinary16Bits (evaluation : CastEvaluation) | toBinary16Bits (evaluation : CastEvaluation)
  | binary (p : IEEE.Precision) (op : IEEE.Binary)
  | compare (p : IEEE.Precision) (op : IEEE.Comparison)
  | expression (p : IEEE.Precision) (formula : IEEE.Expression)
  | expressionCall (p : IEEE.Precision) (formula : IEEE.Expression) (policy : ExpressionPolicy)
  | expressionGroup (p : IEEE.Precision) (first second : IEEE.Expression) (rest : List IEEE.Expression)
  | fma (p : IEEE.Precision) | sqrt (p : IEEE.Precision) | rint (p : IEEE.Precision)
  | truncI32 (p : IEEE.Precision) | truncI64 (p : IEEE.Precision) | truncU32 (p : IEEE.Precision) | truncU64 (p : IEEE.Precision)
  deriving Repr, Inhabited

def AmbientOp.regionExpression? : AmbientOp → Option (IEEE.Precision × IEEE.Expression)
  | .expressionCall p formula .region | .expressionCall p formula .orderedRegion => do
    guard ((← formula.resultType.toOption) == .number)
    return (p,formula)
  | _ => none

/-- A recurrence through this expression requests scalar iteration order. -/
def AmbientOp.orderedRegion : AmbientOp → Bool
  | .expressionCall _ _ .orderedRegion => true
  | _ => false

def AmbientOp.driverInline : AmbientOp → Bool
  | .fromBinary16Bits .driverInline | .toBinary16Bits .driverInline => true
  | _ => false

def AmbientOp.argumentKinds : AmbientOp → Result (Array IEEE.InputKind)
  | .fromBinary16Bits _ => pure #[.u64]
  | .toBinary16Bits _ => pure #[.fp .binary32]
  | .fromU32 _ => pure #[.u32] | .fromI32 _ => pure #[.i32]
  | .fromU64 _ => pure #[.u64] | .fromI64 _ => pure #[.i64]
  | .binary p _ | .compare p _ => pure #[.fp p, .fp p]
  | .expression p e | .expressionCall p e _ => e.argumentKinds p
  | .expressionGroup p first second rest => first.argumentKinds p (second :: rest)
  | .fma p => pure #[.fp p, .fp p, .fp p]
  | .convert p _ | .truncI32 p | .truncI64 p | .truncU32 p | .truncU64 p | .rint p | .sqrt p => pure #[.fp p]

def AmbientOp.inputs (op : AmbientOp) : Result (List Ty) := do
  return (← op.argumentKinds).toList.map fun
    | .fp p => .fp p
    | _ => .word

private def expressionResult (p : IEEE.Precision) (e : IEEE.Expression) : Result Ty := do
  return if (← e.resultType) == .number then .fp p else .word

def AmbientOp.outputs : AmbientOp → Result (List Ty)
  | .fromBinary16Bits _ => pure [.fp .binary32]
  | .toBinary16Bits _ => pure [.word]
  | .expression p e | .expressionCall p e _ => return [← expressionResult p e]
  | .expressionGroup p first second rest => (first :: second :: rest).mapM (expressionResult p)
  | .truncI32 _ | .truncI64 _ | .truncU32 _ | .truncU64 _ | .compare .. => pure [.word]
  | .fromU32 p | .fromI32 p | .fromU64 p | .fromI64 p | .convert _ p | .binary p _ |
    .fma p | .sqrt p | .rint p => pure [.fp p]

def AmbientOp.outputNames : AmbientOp → List String
  | .expressionGroup _ _ _ rest => (List.range (rest.length + 2)).map fun i => s!"result{i}"
  | _ => ["result"]

def AmbientOp.signature (op : AmbientOp) : Result (List String) := do
  return ((← op.inputs).zipIdx.map fun (t,i) => s!"x{i}:{t.spelling}") ++
    (op.outputNames.zip (← op.outputs)).map fun (name, ty) => name ++ "?:" ++ ty.spelling

/-- Internal native call to an independently admitted concrete worker. The
    package linker issues these only after specialization and grant checking. -/
structure LinkedWorker where
  symbol : String
  retained : List Nat
  readOnly : List Nat
  mayFault : Bool
  banks : Bool
  /-- Byte formals whose auxiliary bank can change, independently of writes to the bytes. -/
  byteBankWrites : List Nat
  fp : Bool
  /-- A reachable native call may change the caller's floating-point controls. -/
  clobbersFP : Bool
  parallel : Bool
  workerSafe : Bool
  isolated : Bool
  resourceFlow : Option Effects.Flow
  grants : List String
  deriving Repr, Inhabited

/-- A package call carries the producer's checked outcome even when its body
    is supplied by an object file. -/
structure LinkedCall extends LinkedWorker where
  withoutRefusal : Bool
  deriving Repr, Inhabited

inductive NativeLeaf where
  | linked (worker : LinkedCall)
  | external (symbol : String)
  | indirect (member : String)
  | assembly (variants : List Assembly.Variant)
  | ambient (op : AmbientOp)
  | region (address extent : String)
  deriving Repr, Inhabited

def NativeLeaf.clobbersFP : NativeLeaf → Bool
  | .linked w => w.clobbersFP
  | .external _ | .indirect _ | .assembly _ => true
  | .ambient _ | .region .. => false

structure Proc where
  peer? : Option String := none
  name : String
  /-- Source identity survives lexical binding, instance selection and package renaming. -/
  sourceName : String := name
  sourceSlots : List (String × String) := []
  params : List String
  args : List Slot
  locals : List Slot
  yes : List String
  no : List String
  labels : List (String × Nat)
  body : Array Line
  location : String
  origin : String := ""
  /-- Public package identity when the implementation can move between source files. -/
  linkageOrigin : Option String := none
  /-- Resolved file that wrote this declaration, kept across body relabeling. -/
  issuedIn : Option String := none
  isPrivate : Bool := false
  keyParams : List String := []
  orderParams : List String := []
  tabulate : Option TableSpec := none
  byteMap : Option MapSpec := none
  /-- Live words whose source bindings hold private copies. -/
  valueInputs : List String := []
  /-- Logical ordinary-input positions to validate after concrete scalar resolution.
      These requests never certify readonly effects or alter the calling convention. -/
  requiredReadOnly : List Nat := []
  /-- Fresh scalar formals built in private locals and committed on success. -/
  stagedResults : List String := []
  nativeLeaf : Option NativeLeaf := none
  /-- First private owner lent for editing by an indirect method, counting the receiver. -/
  firstOwnerEdit? : Option Nat := none
  foreignMode : ForeignMode := .localCall
  cCall? : Option Foreign.CCall := none
  providerEffect : Option Effects.Provider := none
  deadlockFree : Bool := false
  /-- The synchronous target of a noescape provider. Its first slot receives the context. -/
  callback : Option (String × List Ty) := none
  /-- Number of explicitly named arguments bound to the synchronous C context. -/
  callbackPrefix : Nat := 0
  /-- Its sole type parameter ranges over the two IEEE precisions. -/
  floatFamily : Bool := false
  /-- A source signature whose implementation is selected by concrete type arguments. -/
  isMethod : Bool := false
  /-- An interface fixes one associated-type tuple per nominal receiver. -/
  interfaceMember : Option IR.InterfaceMember := none
  policyDefault : Bool := false
  childWindows : List ChildWindow := []
  imports : List Vive.Std.Library := []
  capabilities : IR.CapabilityFrame := {}
  cold : Bool := false
  deriving Repr, Inhabited

def Proc.layoutSite (p : Proc) : LayoutSite := ⟨p.origin,p.issuedIn⟩

def Proc.grants (p : Proc) (site : LayoutSite) :=
  p.isPrivate && p.layoutSite.grants p.peer? site

def Proc.foreignSymbol (p : Proc) : Option String :=
  match p.nativeLeaf with
  | some (.external name) | some (.indirect name) => some name
  | _ => none

def Proc.isRegion (p : Proc) : Bool := p.nativeLeaf matches some (.region ..)

def Proc.needsHost (p : Proc) : Bool := p.nativeLeaf matches some (.external _) | some (.indirect _) | some (.ambient _) | some (.region ..)

def Proc.callbackLoans (d : Proc) := d.callbackPrefix != 0

def Proc.callbackWidth (d : Proc) := max 1 d.callbackPrefix

def Proc.acceptsReceiver (d : Proc) (ty : Ty) :=
  (ty matches .var _ | .named .. | .ref _) || (d.callbackLoans && ty.isLoanDescriptor)

def Proc.threadSafeForeign (p : Proc) : Bool := p.foreignMode matches .threadSafe | .noescape true _ | .defaultFP true | .savedFP true | .transport

/-- The scoped callback executes with controls selected by its provider. -/
def ForeignMode.lendsControls (mode : ForeignMode) : Bool :=
  mode matches .noescape _ true

def ForeignMode.establishesDefault (mode : ForeignMode) : Bool :=
  mode matches .defaultFP _

def ForeignMode.scopesControls (mode : ForeignMode) : Bool :=
  mode matches .defaultFP _ | .savedFP _

def ForeignMode.borrowsBytes : ForeignMode → Bool
  | .noescape .. | .defaultFP _ | .savedFP _ => true
  | _ => false

def Proc.slots (p : Proc) := p.args ++ p.locals

/-- Rebase logical obligations when generated wrappers replace argument prefixes.
    Only an erased exclusive-view root may disappear: its fixed non-scalar
    constructor cannot become a scalar under substitution. Other missing binders
    and invalid old positions stay invalid instead of silently losing a request. -/
def Proc.requiredReadOnlyFor (p : Proc) (args : List Slot) : List Nat :=
  p.requiredReadOnly.filterMap fun i => match p.args[i]? with
    | none => some args.length
    | some old => match args.findIdx? (·.name == old.name) with
      | some j => some j
      | none => match old.ty with
        | .named "mutslice" [_] => none
        | _ => some args.length

def floatFamilyDomain : List IEEE.Precision := [.binary32, .binary64]

/-- Source identifiers cannot contain the separator in a concrete private implementation name. -/
def Proc.floatInstanceName (d : Proc) (precision : IEEE.Precision) : String :=
  d.name ++ "@" ++ precision.spelling

/-- Initially vacant formals keep their original parameter indices. -/
def vacantParams (args : List (Slot × Nat)) := args.filter fun (s, _) => !s.live

def Proc.liveOnExit (d : Proc) (ok : Bool) (s : Slot) : Bool :=
  (if ok then d.yes else d.no).contains s.name

/-- Index the authored mask once when visiting every argument of an exit. -/
def Proc.exitNames (d : Proc) (ok : Bool) : Std.HashSet String :=
  .ofList (if ok then d.yes else d.no)

@[simp] theorem Proc.exitNames_contains (d : Proc) (ok : Bool) (slot : Slot) :
    (d.exitNames ok).contains slot.name = d.liveOnExit ok slot := by
  simp [exitNames, liveOnExit, Std.HashSet.contains_ofList]

/-- An initially vacant formal returned on success alone. -/
def Proc.isFreshSuccessResult (d : Proc) (s : Slot) : Bool :=
  !s.live && d.liveOnExit true s && !d.liveOnExit false s

/-- A host can bind only the exposed, unbranded slots of a public procedure. -/
def Proc.checkHostEntry (d : Proc) (exposed : List Slot) : Result Unit := do
  if d.isPrivate then throw s!"'{d.name}': a private procedure cannot be a host entry"
  if exposed.any (·.brand.isSome) then
    throw s!"'{d.name}': host arguments and results must be raw slots; wrap the frame in a public procedure"

/-- The checked exits select results from vacant formal slots in declaration order. -/
def Proc.hostEntryResults (d : Proc) (borrowOwner := false) (objects := false) (byteSlices := false) : Result (List (Slot × Nat)) := do
  d.checkHostEntry d.args
  if d.args.any (fun a => !a.live && a.ty.isHostBorrow) then throw "borrowed host values cannot escape as results"
  unless d.params.isEmpty && d.args.all (fun a => a.ty.intDomain?.isSome || a.ty == .boolean ||
      (objects && (a.ty.isWindow || (a.ty matches .array .. | .named .. | .fp _ | .ref _ | .slice _) ||
        (a.live && (a.ty matches .slots _ | .buf _)))) ||
      ((a.ty.isMemoryView || a.ty.isHostBorrow || (borrowOwner && a.ty == .owner) || (byteSlices && a.ty == .slice .bytes)) && a.live)) do
    throw "host entry requires concrete scalar results and scalar or borrowed inputs"
  return vacantParams d.args.zipIdx

/-- The C status ABI publishes results on success. -/
def Proc.hostSuccessResults (d : Proc) (objects := false) : Result (List (Slot × Nat)) := do
  let outputs ← d.hostEntryResults (objects := objects)
  for (output, _) in outputs do
    unless d.liveOnExit true output do throw s!"value entry result '{output.name}' must be live on success"
  return outputs

def Proc.hostEntryResult (d : Proc) : Result Nat := do
  let [(_, i)] ← d.hostSuccessResults | throw "value entry needs exactly one vacant word result"
  return i

def Proc.wordEntryResult (d : Proc) : Result Nat := do
  let result ← d.hostEntryResult
  unless d.args.all (·.ty == .word) do
    throw "value entry needs a non-generic procedure with only word arguments"
  return result

/-- An exclusive source frame is called through one of its checked entry
    shapes. Only split lowering can resolve these private worker aliases. -/
structure SliceInterface where
  source : Proc
  entries : List (String × String)
  deriving Inhabited

structure MethodBinding where
  method : String
  types : List Ty
  /-- The number of trailing type arguments supplied by a concrete caller. -/
  openArity : Nat := 0
  /-- An interface impl may bind a nominal constructor's parameters. -/
  params : List String := []
  target : String
  origin : String
  location : String
  deriving Repr, Inhabited

/-- An interface implementation for every application of a receiver
    constructor. Its arguments determine the associated types and worker. -/
structure InterfaceImpl where
  params : List String
  associated : List Ty
  target : String
  deriving BEq, Repr, Inhabited

def InterfaceImpl.types (f : InterfaceImpl) (args : List Ty) :=
  f.associated.map (·.subst (f.params.zip args))

/-- A signature requires a binding. An ordinary generic keeps its checked body
    for every tuple without a binding. Exact tuples precede a nominal policy’s open implementation. -/
structure ProcedureBindings where
  hasDefault : Bool
  targets : List (List Ty × String) := []
  receivers : List (Ty × String) := []
  families : List (String × InterfaceImpl) := []
  deriving Repr, Inhabited

/-- Registered implementations in exact-tuple, fixed-receiver and
    generic-family order. An ordinary default retains its own body. -/
def ProcedureBindings.implementations (b : ProcedureBindings) : List String :=
  b.targets.map Prod.snd ++ b.receivers.map Prod.snd ++ b.families.map (·.2.target)

def ProcedureBindings.receiverTarget? (b : ProcedureBindings) (types : List Ty) : Option String :=
  if b.hasDefault then none else types.head?.bind fun receiver => b.receivers.lookup receiver

def ProcedureBindings.familyTarget? (b : ProcedureBindings) (types : List Ty) :
    Option (String × List Ty) := if b.hasDefault then none else do
  let .named n args :: associated := types | none
  let f ← b.families.lookup n
  guard (args.length == f.params.length && f.types args == associated)
  return (f.target,args)

abbrev MethodTable := List (String × ProcedureBindings)

def MethodTable.target? (methods : MethodTable) (name : String) (types : List Ty) : Option String :=
  (methods.lookup name).bind (·.targets.lookup types)

structure Program where
  records : List Record := []
  procs : List Proc := []
  bindings : List MethodBinding := []
  deriving Repr, Inhabited

/-- Find the first named declaration in source order. The concrete name projection
    specializes into the list walk. -/
@[inline] def findDecl? (decls : List α) (nameOf : α → String) (name : String) : Option α :=
  decls.findM? (m := Id) fun decl => nameOf decl == name

theorem findDecl?_eq (xs : List α) (name : α → String) (n : String) :
    findDecl? xs name n = xs.find? (fun x => name x == n) :=
  List.findM?_id _ _

end Vive.Core
