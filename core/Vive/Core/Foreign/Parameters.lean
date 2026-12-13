import Vive.Core.IR.Declarations

namespace Vive.Core.Foreign

/-- A table and its context travel together through a shared loan. Neither
    pointer has a representation in an ordinary C product or a byte view. -/
def isInterface (records : List Record) : Ty → Bool
  | .named n _ => (records.find? (·.name == n)).any fun r => !r.vtable.isEmpty
  | _ => false

def sharedInterface (records : List Record) : Ty → Bool
  | .ref t | .slice t => isInterface records t
  | _ => false

/-- Every register bit pattern must represent a value of the declared type. -/
def assemblyInteger (ty : Ty) := ty.intDomain?.any IntDomain.unrestricted

/-- Assembly receives a checked pointer and element count for these operands. -/
def assemblyView (ty : Ty) := ty.isByteView || (ty matches .slice _)

/-- Private providers take live words and whole buffer descriptors by value.
    Vacant slots point to staged outputs of the declared type. -/
inductive Param where
  | wordIn | wordOut | bufferIn | bufferOut | readBytes | writeBytes
  | objectIn (ty : Ty) | objectOut (ty : Ty)
  | objectRef (ty : Ty) | objectSlice (ty : Ty)
  | recordOut (fields : List String)
  | callback (slots : MethodSlots)
  | objectEdit (ty : Ty) | objectView (ty : Ty)
  | ownerIn (ty : Ty) | ownerOut (ty : Ty) | ownerRead (ty : Ty)
  deriving BEq, Repr

def Param.objectType? : Param → Option Ty
  | .objectView t | .objectEdit t | .objectIn t | .objectOut t | .objectRef t | .objectSlice t => some t
  | _ => none

/-- A provider may construct a monomorphic record it could pack in its own module.
    These fields are plain words with no storage or loan obligation. -/
def recordOutput? (records : List Record) (d : Proc) (s : Slot) : Option (List String) := do
  let .named name [] := s.ty | none
  guard (d.foreignMode == .localCall && d.isFreshSuccessResult s)
  let r ← records.find? (·.name == name)
  guard (!r.reprC && r.canOpenFrom (some d.origin) && r.cases.isEmpty && !r.isResource && r.params.isEmpty &&
    r.anchor.isNone && r.anchorField.isNone && r.pairedFields.isNone &&
    !r.fields.isEmpty && r.fields.all (·.ty == .word))
  return r.fields.map (·.name)

def param (s : Slot) (recordResult : Option (List String) := none) : Param :=
  match s.ty.byteCarrier, recordResult with
  | .buf _, _ => if s.live then .bufferIn else .bufferOut
  | .bytes, _ => .readBytes
  | .mutbytes, _ => .writeBytes
  | .named _ _, some fields => .recordOut fields
  | .word, _ => if s.live then .wordIn else .wordOut
  | .ref e, _ => .objectRef e
  | .slice e, _ => .objectSlice e
  | ty, _ => if s.live then .objectIn ty else .objectOut ty

/-- A table can publish a shared pointer into its receiver or a range of
    such objects. The checked method supplies the lender and the exit. -/
def receiverLoan? : Ty × MethodMode → Option Ty
  | (.ref t, .output) | (.slice t, .output) => some t
  | _ => none

def isStore (ty : Ty) := ty matches .slots _ | .buf _

/-- The table sees the element type when custody of the store changes. -/
def transferStore? (slot : Ty × MethodMode) : Option Ty :=
  if slot.2 != .edit && isStore slot.1 then some slot.1 else none

def receiverStore? : Ty × MethodMode → Option Ty
  | (.ref t, .output) => if isStore t then some t else none
  | _ => none

/-- The caller needs a carrier for private products, including arrays
    whose elements have a private layout. -/
def privateObject (records : List Record) : Ty → Bool
  | .named n _ => (records.find? (·.name == n)).any (fun r => !r.reprC && r.vtable.isEmpty)
  | .array _ e => privateObject records e
  | t => !t.isScalar

/-- The concrete table may own an aggregate directly or lend it to a caller. -/
def privateCarrier? (records : List Record) : Ty × MethodMode → Option Ty
  | (t@(.named ..), .input) | (t@(.array ..), .input)
  | (t@(.named ..), .output) | (t@(.array ..), .output)
  | (t@(.named ..), .edit) => if privateObject records t then some t else none
  | (.ref t, .input) | (.ref t, .output) =>
    if (t matches .named .. | .array ..) && privateObject records t then some t else none
  | _ => none

/-- A reference to a private mobile value travels in its typed reader. -/
def readerInput? (records : List Record) (slot : Ty × MethodMode) : Option Ty :=
  if slot matches (.ref _, .input) then privateCarrier? records slot else none

def receiverHandle? (records : List Record) (slot : Ty × MethodMode) : Option Ty :=
  if (receiverLoan? slot).isSome then receiverStore? slot <|> privateCarrier? records slot else none

def firstOwnerEdit? (records : List Record) (leaf : NativeLeaf) (args : List Slot) : Option Nat :=
  if leaf matches .indirect _ then
    args.findIdx? fun s => s.methodMode == .edit && (privateCarrier? records (s.ty,.edit)).isSome
  else none

/-- Edits which let a host re-enter a checked worker with custody of the value. -/
def editsOwner (records : List Record) (s : Slot) : Bool :=
  s.methodMode == .edit && (isStore s.ty || (privateCarrier? records (s.ty,.edit)).isSome)

/-- An open table needs the same disposer as a host entry for each transferred
    owner or private loan. An edited store already carries its own disposer. -/
private def hostOwner? (records : List Record) (slot : Ty × MethodMode) : Option Ty :=
  transferStore? slot <|> receiverStore? slot <|> privateCarrier? records slot

def takesOwner (records : List Record) (slot : Ty × MethodMode) : Bool :=
  slot.2 == .input && !slot.1.isBorrowed && (hostOwner? records slot).isSome

def givesOwner (records : List Record) (slot : Ty × MethodMode) : Bool :=
  slot.2 == .output && !slot.1.isBorrowed && (hostOwner? records slot).isSome

/-- A scoped input only needs the disposer identity. Calls that lend
    or transfer ownership keep their package-local adapter. -/
def needsOwnerAdapter (records : List Record) (d : Proc) : Bool :=
  (d.nativeLeaf matches some (.indirect _)) && d.args.any fun s =>
    let slot := (s.ty,s.methodMode)
    (hostOwner? records slot).isSome && (readerInput? records slot).isNone

def hostOwners (records : List Record) (d : Proc) : List Ty :=
  if d.nativeLeaf matches some (.indirect _) then
    (d.args.filterMap (fun s => hostOwner? records (s.ty,s.methodMode))).eraseDups
  else []

def methodParam : Ty × MethodMode → Param
  | (.view true t, .edit) => .objectView t
  | (ty, .edit) => .objectEdit ty
  | (ty, .output) => if ty == .word then .wordOut else .objectOut ty
  | (ty, .input) => param {name := "", ty, live := true}

/-- Only an open table can transfer these owners. -/
def tableParam (records : List Record) (slot : Ty × MethodMode) : Param :=
  if let some t := readerInput? records slot then .ownerRead t
  else if takesOwner records slot then .ownerIn slot.1
  else if givesOwner records slot then .ownerOut slot.1
  else methodParam slot

/-- Name the fields of a sealed native allocation in its owning module.
    A wrapper may own the storage through a nested resource. -/
def regionFields (d : Proc) (records : List Record) (address extent : String) : Result (Nat × Nat) := do
  let .named name _ := d.args.head!.ty.referent | throw "a native region needs a named allocation owner"
  let some r := records.find? (·.name == name) | throw s!"unknown allocation owner '{name}'"
  unless r.isPrivate && r.origin == d.origin && r.peer.isNone && !r.derives.contains .duplicate &&
      r.anchor.isNone && r.pairedFields.isNone && r.cases.isEmpty do
    throw "a native region needs a private noncopyable record from its declaring module"
  if address == extent then throw "a region's address and count must be distinct fields"
  let wordField := fun (field : String) => do
    let some i := r.fields.findIdx? (fun f => f.name == field && f.ty == .word)
      | throw s!"region field '{name}.{field}' must be a word"
    pure i
  let base ← wordField address
  if extent == "1" then return (base,base)
  return (base, ← wordField extent)

def Param.objectTypes : Param → List Ty
  | .callback slots => slots.filterMap (fun s => (methodParam s).objectType?)
  | p => p.objectType?.toList

end Vive.Core.Foreign
