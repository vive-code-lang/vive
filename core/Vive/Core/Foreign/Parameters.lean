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

/-- Assembly receives a checked pointer and element count for these operands. -/
def assemblyView (ty : Ty) := ty.isByteView || ty == .slice .bytes

/-- Private providers take live words and whole buffer descriptors by value.
    Vacant slots point to staged outputs of the declared type. -/
inductive Param where
  | wordIn | wordOut | bufferIn | bufferOut | readBytes | writeBytes
  | objectIn (ty : Ty) | objectOut (ty : Ty)
  | objectRef (ty : Ty) | objectSlice (ty : Ty)
  | recordOut (fields : List String)
  | callback (slots : List (Ty × Bool))
  | objectEdit (ty : Ty) | objectView (ty : Ty) | storeIn (ty : Ty)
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
  match s.ty, recordResult with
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

def receiverStore? : Ty × MethodMode → Option Ty
  | (.ref t, .output) => if isStore t then some t else none
  | _ => none

/-- The caller needs a carrier for private products, including arrays
    whose elements have a private layout. -/
def privateObject (records : List Record) : Ty → Bool
  | .named n _ => (records.find? (·.name == n)).any (fun r => !r.reprC && r.vtable.isEmpty)
  | .array _ e => privateObject records e
  | t => !t.isScalar

def privateLoan? (records : List Record) : Ty × MethodMode → Option Ty
  | (t@(.named ..), .edit) => if privateObject records t then some t else none
  | (.ref t, .output) =>
    if (t matches .named .. | .array ..) && privateObject records t then some t else none
  | _ => none

def receiverHandle? (records : List Record) (slot : Ty × MethodMode) : Option Ty :=
  if slot.2 == .output then receiverStore? slot <|> privateLoan? records slot else none

def firstOwnerEdit? (records : List Record) (leaf : NativeLeaf) (args : List Slot) : Option Nat :=
  if leaf matches .indirect _ then
    args.findIdx? fun s => s.methodMode == .edit && (privateLoan? records (s.ty,.edit)).isSome
  else none

/-- Edits which let a host re-enter a checked worker with custody of the value. -/
def editsStore (records : List Record) (s : Slot) : Bool :=
  s.methodMode == .edit && (isStore s.ty || (privateLoan? records (s.ty,.edit)).isSome)

def takesStore (s : Slot) := isStore s.ty && s.methodMode == .input

/-- An open method that gives or receives a handle needs the same
    disposer as each host entry for that storage type. -/
def hostStores (records : List Record) (d : Proc) : List Ty :=
  if d.nativeLeaf matches some (.indirect _) then
    (d.args.filterMap fun s =>
      if takesStore s then some s.ty else
        receiverStore? (s.ty,s.methodMode) <|> privateLoan? records (s.ty,s.methodMode)).eraseDups
  else []

def methodParam : Ty × MethodMode → Param
  | (.view true t, .edit) => .objectView t
  | (ty, .edit) => .objectEdit ty
  | (ty, .output) => if ty == .word then .wordOut else .objectOut ty
  | (ty, .input) => if isStore ty then .storeIn ty else param {name := "", ty, live := true}

def callbackParams (slots : List (Ty × Bool)) : List Param :=
  slots.map fun (ty,live) => param {name := "",ty,live}

def Param.objectTypes : Param → List Ty
  | .callback slots => (callbackParams slots).filterMap Param.objectType?
  | p => p.objectType?.toList

end Vive.Core.Foreign
