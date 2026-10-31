import Vive.IEEE.Format

/-! Value types and source declarations before instruction resolution. -/
namespace Vive.Values

abbrev Result := Except String

inductive Ty where
  | word | octet | fp (p : IEEE.Precision) | owner | span | bytes | mutbytes | var (name : String) | named (name : String) (args : List Ty)
  | buf (elem : Ty) | slots (elem : Ty) | compact (elem : Ty)
  | ref (elem : Ty) | slice (elem : Ty)
  deriving Repr, Inhabited

namespace Ty

mutual
  /-- Nominal arguments participate in equality even when absent from the record fields. -/
  def beq : Ty → Ty → Bool
    | .word, .word | .octet, .octet | .owner, .owner | .span, .span | .bytes, .bytes | .mutbytes, .mutbytes => true
    | .fp x, .fp y => decide (x = y)
    | .var x, .var y => x == y
    | .named x xs, .named y ys => x == y && beqArgs xs ys
    | .buf x, .buf y | .slots x, .slots y | .compact x, .compact y | .ref x, .ref y | .slice x, .slice y => beq x y
    | _, _ => false
  def beqArgs : List Ty → List Ty → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqArgs xs ys
    | _, _ => false
end

theorem beq_iff (a b : Ty) : beq a b = true ↔ a = b := by
  induction a using Ty.rec (motive_2 := fun xs => ∀ ys, beqArgs xs ys = true ↔ xs = ys) generalizing b
  case nil ys => cases ys <;> simp [beqArgs]
  case cons _ _ _ _ ys => cases ys <;> simp_all [beqArgs]
  all_goals cases b <;> simp_all [beq]

instance : BEq Ty := ⟨beq⟩

instance : LawfulBEq Ty where
  eq_of_beq h := (beq_iff _ _).mp h
  rfl := (beq_iff _ _).mpr rfl

end Ty

/-- Substitute parameter names simultaneously; a caller's arguments are already
    in its own scope. Do not substitute into an inserted argument again. -/
def Ty.subst (t : Ty) (bindings : List (String × Ty)) : Ty := match t with
  | .var n => (bindings.lookup n).getD t
  | .named n args => .named n (args.map (fun a => a.subst bindings))
  | .buf e => .buf (e.subst bindings)
  | .slots e => .slots (e.subst bindings)
  | .compact e => .compact (e.subst bindings)
  | .ref e => .ref (e.subst bindings)
  | .slice e => .slice (e.subst bindings)
  | s => s

partial def Ty.spelling : Ty → String
  | .fp p => p.spelling
  | .word => "word" | .octet => "u8" | .owner => "owner" | .span => "span"
  | .bytes => "bytes" | .mutbytes => "mutbytes" | .var n => n
  | .named n [] => n
  | .named n args => n ++ "<" ++ String.intercalate "," (args.map Ty.spelling) ++ ">"
  | .buf e => "buffer<" ++ e.spelling ++ ">"
  | .slots e => "slots<" ++ e.spelling ++ ">"
  | .compact e => "compact<" ++ e.spelling ++ ">"
  | .ref e => "ref<" ++ e.spelling ++ ">"
  | .slice e => "slice<" ++ e.spelling ++ ">"

/-- Plain scalars may be overwritten and carry no disposal obligation. -/
def Ty.isScalar : Ty → Bool
  | .word | .octet | .fp _ => true
  | _ => false

/-- Byte views borrow external storage for the duration of their call. -/
def Ty.isByteView : Ty → Bool
  | .bytes | .mutbytes => true
  | _ => false

/-- Public input views have a fixed-width element representation at the C boundary. -/
def Ty.isHostView (t : Ty) : Bool := t == .span || t.isByteView

def Ty.isBorrowed : Ty → Bool
  | .span | .bytes | .mutbytes | .ref _ | .slice _ => true
  | _ => false

/-- Borrowed slots own no storage. Abstract type parameters may own storage. -/
def Ty.owns : Ty → Bool
  | .word | .octet | .fp _ | .span | .bytes | .mutbytes | .ref _ | .slice _ => false
  | _ => true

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

structure Record where
  name : String
  fields : List Field
  params : List String := []
  origin : String := ""
  isPrivate : Bool := false
  isResource : Bool := false
  isHostOwned : Bool := false
  hostBinding : Option HostOwnedBinding := none
  /-- The declaring module permits this sealed value to cross a worker boundary. -/
  mobile : Bool := false
  /-- Fields clients may project through a shared reference to a private record. -/
  readableFields : List String := []
  /-- An owned local record can require an exact shared view for its lifetime. -/
  anchor : Option Ty := none
  /-- A scoped wrapper owns the position for this specific field of its root. -/
  anchorField : Option String := none
  /-- Fields that carry two independently scoped positions, in root order. -/
  pairedFields : Option (String × String) := none
  deriving Repr, Inhabited

def Record.fieldsAt (r : Record) (args : List Ty) : List Field :=
  r.fields.map fun f => { f with ty := f.ty.subst (r.params.zip args) }

/-- A host value has no source representation. Only the declaring module can open
    private records and resources. -/
def Record.canOpenFrom (r : Record) (origin : Option String) : Bool :=
  !r.isHostOwned && (!(r.isPrivate || r.isResource) || origin == some r.origin)

def Record.canReadFieldFrom (r : Record) (origin : Option String) (field : String) : Bool :=
  r.canOpenFrom origin || (!r.isHostOwned && r.readableFields.contains field)

def Record.hasOrderProjection (r : Record) : Bool := r.fields.any (·.isOrderField)

def Record.orderFieldsAt (r : Record) (args : List Ty) : List Field :=
  let fields := r.fieldsAt args
  if r.hasOrderProjection then fields.filter (·.isOrderField) else fields

/-- A structural permission either finishes here, follows a store's element,
    or collects obligations from the fields of a nominal specialization. -/
inductive ParamStep where
  | done (params : List String := [])
  | element (ty : Ty)
  | fields (members : List Field)

/-- An active nominal specialization has already contributed its fields on this
    path. A regular recursive edge therefore adds no duplicate obligations. -/
def Ty.collectParams (step : Ty → Option ParamStep) (t : Ty) (active : List Ty := []) : Option (List String) := do
  match ← step t with
  | .done params => return params
  | .element e => e.collectParams step active
  | .fields fields =>
    if active.contains t then return []
    return (← fields.mapM fun f => f.ty.collectParams step (t :: active)).flatten.eraseDups
partial_fixpoint

/-- Disposing a polymorphic value requires disposal of the parameters it
    contains. A declared resource has no implicit disposer. -/
def Ty.dropParams (rs : List Record) (ty : Ty) : Option (List String) :=
  ty.collectParams fun
    | .word | .octet | .fp _ | .owner | .span | .bytes | .mutbytes | .ref _ | .slice _ => some (.done [])
    | .var n => some (.done [n])
    | .buf e | .slots e | .compact e => some (.element e)
    | .named name args => do
      let r ← rs.find? (·.name == name)
      if r.isResource then none else if r.isHostOwned then do
        discard r.hostBinding
        return .done []
      else return .fields (r.fieldsAt args)

def Ty.hostOwnedBinding (rs : List Record) : Ty → Option HostOwnedBinding
  | .named name [] => (rs.find? (·.name == name)).bind (·.hostBinding)
  | _ => none

/-- Store descriptors do not embed their element payload in the descriptor. -/
partial def Ty.embedsHostOwned (rs : List Record) : Ty → Bool
  | .named name args =>
    match rs.find? (·.name == name) with
    | none => false
    | some r => r.isHostOwned || (r.fieldsAt args).any (fun f => f.ty.embedsHostOwned rs)
  | _ => false

/-- Program-owned immutable bytes, interned alongside the checked procedures. -/
structure ByteLiteral where
  data : Array UInt8
  region : Nat := 0
  deriving Repr, Inhabited

/-- Immutable descriptors available in a local slot at procedure entry. -/
inductive ByteSource where
  | literal (value : ByteLiteral)
  | input (index : Nat)
  deriving Repr, Inhabited

structure Slot extends Field where
  live : Bool := false
  loanFrom : Option String := none
  /-- Further possible origins of a returned shared loan. Each stays live. -/
  otherOrigins : List String := []
  /-- The exact second view of a paired scoped position. -/
  secondView : Option String := none
  byteSource : Option ByteSource := none
  deriving Repr, Inhabited

def Slot.byteLiteral (slot : Slot) : Option ByteLiteral :=
  match slot.byteSource with | some (.literal b) => some b | _ => none

def ByteSource.admitted (args : List Slot) : ByteSource → Bool
  | .literal _ => true
  | .input i => (args[i]?).any fun s => s.ty == .bytes && s.live

/-- Width of a scalar operation or of a table element. -/
inductive WordWidth where | u8 | u16 | u32 | u64
  deriving BEq, Repr, Inhabited

def WordWidth.bits : WordWidth → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64

def WordWidth.parseBits : String → Result WordWidth
  | "8" => pure .u8 | "16" => pure .u16 | "32" => pure .u32 | "64" => pure .u64
  | s => throw s!"expected a static word width of 8, 16, 32 or 64, got '{s}'"

/-- Interpret the low bits as a signed integer, shift toward negative infinity
    and encode the result in a full word. The count is reduced modulo the width. -/
def WordWidth.signedShift (width : WordWidth) (raw count : UInt64) : UInt64 := Id.run do
  let modulus := 2 ^ width.bits
  let value := raw.toNat % modulus
  let signed : Int := if value < modulus / 2 then .ofNat value else Int.ofNat value - .ofNat modulus
  let shifted := signed / Int.ofNat (2 ^ (count.toNat % width.bits))
  return (shifted % Int.ofNat (2^64)).toNat.toUInt64

/-- Immutable unsigned words supplied by a literal table declaration. -/
structure WordTable where
  width : WordWidth
  words : Array UInt64
  deriving Repr, Inhabited

structure Line where
  location : String
  words : List String
  /-- Call arguments resolved in their lexical source scope, before a nominal
      record and a procedure parameter can collapse to the same spelling. -/
  resolvedCall : Option (List Ty) := none
  literalTable : Option WordTable := none
  deriving Repr, Inhabited

/-- Native code may cache the ordinary result for inputs `0 .. count - 1`.
    Preserve the author’s name and location through private specialization. -/
structure TableSpec where
  count : Nat
  width : WordWidth
  sourceName : String := ""
  location : String := ""
  deriving Repr, Inhabited

def TableSpec.maxCount : Nat := 65536

def TableSpec.checkCount (n : Nat) : Result Unit :=
  unless n > 0 && n ≤ maxCount do throw s!"table count must be between 1 and {maxCount}"

inductive ByteLayout where
  | u8 | u16le | u16be | u24le | u24be | u32le | u32be | u48le | u48be | u64le | u64be
  deriving BEq, Repr, Inhabited

def ByteLayout.bytes : ByteLayout → Nat
  | .u8 => 1 | .u16le | .u16be => 2 | .u24le | .u24be => 3
  | .u32le | .u32be => 4 | .u48le | .u48be => 6 | .u64le | .u64be => 8

def ByteLayout.maxValue (layout : ByteLayout) : UInt64 :=
  0xffffffffffffffff >>> ((8 - layout.bytes) * 8).toUInt64

def ByteLayout.bigEndian : ByteLayout → Bool
  | .u16be | .u24be | .u32be | .u48be | .u64be => true | _ => false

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
inductive ForeignMode where | localCall | threadSafe | transport | noescape
  deriving Repr, Inhabited, BEq

/-- Private bounds slots for a child of the backing in slot zero. Only
    exclusive-slice lowering installs these on a bounded worker. -/
structure ChildWindow where
  first : Nat
  count : Nat
  deriving Repr, Inhabited

structure Proc where
  name : String
  params : List String
  args : List Slot
  locals : List Slot
  yes : List String
  no : List String
  labels : List (String × Nat)
  body : Array Line
  location : String
  origin : String := ""
  isPrivate : Bool := false
  keyParams : List String := []
  orderParams : List String := []
  tabulate : Option TableSpec := none
  byteMap : Option MapSpec := none
  /-- Live words whose source bindings hold private copies. -/
  valueInputs : List String := []
  /-- Fresh scalar formals built in private locals and committed on success. -/
  stagedResults : List String := []
  /-- A private, word-only C leaf. Its ABI, ordinary exit occupancy and lack
      of foreign unwinding are trusted assumptions, not a checked body. -/
  foreignSymbol : Option String := none
  foreignMode : ForeignMode := .localCall
  /-- Its sole type parameter ranges over the two IEEE precisions. -/
  floatFamily : Bool := false
  /-- A source signature whose implementation is selected by concrete type arguments. -/
  isMethod : Bool := false
  childWindows : List ChildWindow := []
  deriving Repr, Inhabited

def Proc.threadSafeForeign (p : Proc) : Bool := p.foreignMode matches .threadSafe | .transport

def Proc.slots (p : Proc) := p.args ++ p.locals

def floatFamilyDomain : List IEEE.Precision := [.binary32, .binary64]

/-- Source identifiers cannot contain the separator in a concrete private implementation name. -/
def Proc.floatInstanceName (d : Proc) (precision : IEEE.Precision) : String :=
  d.name ++ "@" ++ precision.spelling

/-- Initially vacant formals keep their original parameter indices. -/
def vacantParams (args : List (Slot × Nat)) := args.filter fun (s, _) => !s.live

def Proc.liveOnExit (d : Proc) (ok : Bool) (s : Slot) : Bool :=
  (if ok then d.yes else d.no).contains s.name

/-- An initially vacant formal returned on success alone. -/
def Proc.isFreshSuccessResult (d : Proc) (s : Slot) : Bool :=
  !s.live && d.liveOnExit true s && !d.liveOnExit false s

/-- Host views are input capabilities. Each vacant word parameter is returned
    on success, in declaration order. An empty result list exposes the status alone. -/
def Proc.hostEntryResults (d : Proc) : Result (List (Slot × Nat)) := do
  if d.isPrivate then throw "a private value procedure cannot be a host entry"
  unless d.params.isEmpty && d.args.all (fun a => a.ty == .word || (a.ty.isHostView && a.live)) do
    throw "value entry needs a non-generic procedure with word or borrowed word/byte views"
  let outputs := vacantParams d.args.zipIdx
  for (output, _) in outputs do
    unless d.liveOnExit true output do throw s!"value entry result '{output.name}' must be live on success"
  return outputs

def Proc.hostEntryResult (d : Proc) : Result Nat := do
  let [(_, i)] ← d.hostEntryResults | throw "value entry needs exactly one vacant word result"
  return i

def Proc.wordEntryResult (d : Proc) : Result Nat := do
  if d.isPrivate then throw "a private value procedure cannot be a host entry"
  unless d.params.isEmpty && d.args.all (·.ty == .word) do
    throw "value entry needs a non-generic procedure with only word arguments"
  d.hostEntryResult

structure MethodBinding where
  method : String
  types : List Ty
  target : String
  origin : String
  location : String
  deriving Repr, Inhabited

/-- A signature requires a binding. An ordinary generic keeps its checked body
    for every tuple without a binding. All tuples here are concrete. -/
structure ProcedureBindings where
  hasDefault : Bool
  targets : List (List Ty × String) := []
  deriving Repr, Inhabited

abbrev MethodTable := List (String × ProcedureBindings)

def MethodTable.target? (methods : MethodTable) (name : String) (types : List Ty) : Option String :=
  (methods.lookup name).bind (·.targets.lookup types)

structure Program where
  records : List Record := []
  procs : List Proc := []
  bindings : List MethodBinding := []
  deriving Repr, Inhabited

end Vive.Values
