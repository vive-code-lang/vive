import Vive.IEEE.Format
import Vive.BitCount

/-! Typed value procedures specialize at compile time. Native buffers store
    one concrete element layout and own exactly their initialized prefix. -/
namespace Vive.Values

abbrev Result := Except String

inductive Ty where
  | word | fp (p : IEEE.Precision) | owner | span | bytes | mutbytes | var (name : String) | named (name : String) (args : List Ty)
  | buf (elem : Ty) | slots (elem : Ty) | compact (elem : Ty)
  | ref (elem : Ty) | slice (elem : Ty)
  deriving Repr, Inhabited

namespace Ty

mutual
  /-- Nominal arguments participate in equality even when absent from the record fields. -/
  def beq : Ty → Ty → Bool
    | .word, .word | .owner, .owner | .span, .span | .bytes, .bytes | .mutbytes, .mutbytes => true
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
partial def Ty.subst (t : Ty) (bindings : List (String × Ty)) : Ty := match t with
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
  | .word => "word" | .owner => "owner" | .span => "span"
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
  | .word | .fp _ => true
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
  | .word | .fp _ | .span | .bytes | .mutbytes | .ref _ | .slice _ => false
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

/-- Disposing a polymorphic value requires disposal of the parameters it
    contains. A declared resource has no implicit disposer. -/
partial def Ty.dropParams (rs : List Record) : Ty → Option (List String)
  | .word | .fp _ | .owner | .span | .bytes | .mutbytes | .ref _ | .slice _ => some []
  | .var n => some [n]
  | .buf elem | .slots elem | .compact elem => elem.dropParams rs
  | .named name args => do
    let r ← rs.find? (·.name == name)
    if r.isResource then none else if r.isHostOwned then do
      discard r.hostBinding
      return []
    else
      return (← (r.fieldsAt args).mapM fun f => f.ty.dropParams rs).flatten.eraseDups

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

structure Slot extends Field where
  live : Bool := false
  loanFrom : Option String := none
  /-- Further possible origins of a returned shared loan. Each stays live. -/
  otherOrigins : List String := []
  /-- The exact second view of a paired scoped position. -/
  secondView : Option String := none
  byteLiteral : Option ByteLiteral := none
  deriving Repr, Inhabited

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
  /-- A private, word-only C leaf. Its ABI, ordinary exit occupancy and lack
      of foreign unwinding are trusted assumptions, not a checked body. -/
  foreignSymbol : Option String := none
  foreignMode : ForeignMode := .localCall
  /-- Its sole type parameter ranges over the two IEEE precisions. -/
  floatFamily : Bool := false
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

structure Program where
  records : List Record := []
  procs : List Proc := []
  deriving Repr, Inhabited

inductive Arg where | lit (n : UInt64) | reg (i : Nat)
  deriving Repr, Inhabited, DecidableEq
/-- A byte actual narrowed relative to its caller's view for one synchronous call. -/
structure CallWindow where
  position : Nat
  start : Arg
  count : Arg
  deriving Repr, Inhabited

inductive Bin where | add | sub | mul | mulHi | xor | shl | shr | band | bor | order | ashr (width : WordWidth)
  deriving Repr, Inhabited
inductive Cmp where | eq | lt | le
  deriving Repr, Inhabited

def Bin.eval (f : Bin) (a b : UInt64) : UInt64 := match f with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .mulHi => UInt64.ofNat (a.toNat * b.toNat / 2^64)
  | .xor => a ^^^ b | .shl => a <<< (b % 64) | .shr => a >>> (b % 64) | .band => a &&& b | .bor => a ||| b
  | .order => if a < b then 0 else if a == b then 1 else 2
  | .ashr width => width.signedShift a b

def Cmp.eval (f : Cmp) (a b : UInt64) : Bool := match f with
  | .eq => a == b | .lt => a < b | .le => a ≤ b

inductive RefRelation where
  | compare | equal
  deriving BEq, Repr, Inhabited

/-- An FP instruction fixes the precision and the arity of each register read.
    Only word inputs accept integer literals. -/
inductive ScalarInstr where
  | fromBits (p : IEEE.Precision) (a : Arg)
  | bits (p : IEEE.Precision) (a : Nat)
  | ofWord (p : IEEE.Precision) (a : Arg)
  | convert (src dst : IEEE.Precision) (a : Nat)
  | neg (p : IEEE.Precision) (a : Nat)
  | sqrt (p : IEEE.Precision) (a : Nat)
  | binary (p : IEEE.Precision) (op : IEEE.Binary) (a b : Nat)
  | fma (p : IEEE.Precision) (a b c : Nat)
  deriving Repr, Inhabited

def ScalarInstr.inputs : ScalarInstr → List Nat
  | .fromBits _ (.reg i) | .ofWord _ (.reg i) => [i]
  | .fromBits _ (.lit _) | .ofWord _ (.lit _) => []
  | .bits _ i | .convert _ _ i | .neg _ i | .sqrt _ i => [i]
  | .binary _ _ a b => [a,b]
  | .fma _ a b c => [a,b,c]

def ScalarInstr.arithmetic : ScalarInstr → Bool
  | .fromBits .. | .bits .. | .neg .. => false
  | .ofWord .. | .convert .. | .sqrt .. | .binary .. | .fma .. => true

inductive Op where
  /-- Dispatch admission for an elaborated pair of checked, disjoint worker calls. -/
  | joinStart
  | scalar (dst : Nat) (instr : ScalarInstr)
  | set (dst : Nat) (a : Arg)
  | countZeros (side : BitEnd) (dst : Nat) (value : Arg)
  | bin (fn : Bin) (dst : Nat) (a b : Arg)
  /-- Read both words before writing either result. A zero divisor leaves both slots unchanged. -/
  | divmod (quotient remainder : Nat) (dividend divisor : Arg)
  | cmp (fn : Cmp) (a b : Arg)
  | select (fn : Cmp) (dst : Nat) (a b yes no : Arg)
  | lookup (index : Nat) (table : WordTable)
  | move (src dst : Nat)
  | drop (i : Nat)
  | pack (dst : Nat) (fields : List Nat)
  | unpack (src : Nat) (fields : List Nat)
  | alloc (dst : Nat) (size : Arg)
  | fromWords (dst : Nat) (values : List Arg)
  | store (owner : Nat) (index val : Arg)
  | load (dst owner : Nat) (index : Arg)
  | byteLoad (dst view : Nat) (index : Arg) (layout : ByteLayout)
  | byteStore (view : Nat) (index value : Arg) (layout : ByteLayout)
  | openSpan (dst source : Nat) (start count : Arg)
  | openSlice (dst source : Nat) (start count : Arg)
  | borrowLocal (dst source : Nat)
  | borrowCell (dst store : Nat) (index : Arg)
  | borrowField (dst source field : Nat)
  | readRef (dst source : Nat)
  | relateRefs (relation : RefRelation) (dst a b : Nat)
  | init (dst : Nat) (capacity : Arg)
  | reserve (buf : Nat) (capacity : Arg)
  | shrinkTo (buf : Nat) (floor : Arg)
  | len (dst buf : Nat) | capacity (dst buf : Nat)
  | put (buf elem : Nat) | take (buf elem : Nat)
  | exchange (buf : Nat) (index : Arg) (elem : Nat)
  | swap (buf : Nat) (left right : Arg)
  | copyWithin (buf : Nat) (first stop dest : Arg)
  | extendWithin (buf : Nat) (first stop : Arg)
  | reverseRange (buf : Nat) (first count : Arg)
  | copyFromSlice (buf : Nat) (first stop : Arg) (source : Nat)
  | appendSlice (buf source : Nat)
  | compactOpen (dst buf : Nat) (start : Arg) | compactClose (dst cursor : Nat)
  | compactNext (cursor dst : Nat) | compactNextBack (cursor dst : Nat) | compactKeep (cursor elem : Nat) | compactLast (dst cursor : Nat)
  | releaseEmpty (store : Nat)
  | sinit (dst : Nat) (capacity : Arg)
  | slen (dst table : Nat) | scap (dst table : Nat)
  | smask (dst table : Nat) (start : Arg)
  | sfind (dst table : Nat) (start limit : Arg)
  | shas (table : Nat) (index : Arg)
  | sput (table : Nat) (index : Arg) (elem : Nat)
  | stake (table : Nat) (index : Arg) (elem : Nat)
  | smove (source : Nat) (fromIndex : Arg) (target : Nat) (toIndex : Arg)
  | smoveWithin (table : Nat) (first stop dest : Arg)
  | hash (dst key : Nat) | hashRef (dst key : Nat) | equal (a b : Nat) | compareKeys (dst a b : Nat)
  | call (name : String) (types : List Ty) (args : List Nat) (windows : List CallWindow := [])
  deriving Repr, Inhabited

/-- Only these operations require the source to name both continuations. -/
def Op.mayFail : Op → Bool
  | .compactOpen _ _ (.lit n) => n != 0
  | .compactOpen _ _ (.reg _) => true
  | .scalar _ (.fromBits .binary32 _) => true
  | .joinStart | .cmp .. | .divmod .. | .lookup .. | .alloc .. | .fromWords .. | .store .. | .load .. | .byteLoad .. | .byteStore ..
  | .openSpan .. | .openSlice .. | .borrowCell .. | .init .. | .reserve .. | .shrinkTo ..
  | .put .. | .take .. | .exchange .. | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin .. | .copyFromSlice .. | .appendSlice .. | .releaseEmpty .. | .sinit .. | .shas .. | .sput .. | .stake ..
  | .compactClose .. | .compactNext .. | .compactNextBack .. | .compactKeep .. | .compactLast .. | .smove .. | .smoveWithin .. | .equal .. | .call .. => true
  | _ => false

/-- A reflexive key comparison lowers directly to its success edge. The
    operand must still be live when the source instruction is checked. -/
def Op.canTakeFailure (op : Op) : Bool := match op with
  | .equal a b => a != b
  | _ => op.mayFail

inductive Instr where
  | step (op : Op) (yes no : Nat) | jump (pc : Nat) | ret (ok : Bool) | fault
  deriving Repr, Inhabited

/-- Label each local successor, keeping success before failure even when both target the same PC. -/
@[inline, simp] def Instr.mapEdges (i : Instr) (unchanged : α) (step : Bool → Op → α) : List (Nat × α) :=
  match i with
  | .jump dst => [(dst, unchanged)]
  | .step op yes no => [(yes, step true op), (no, step false op)]
  | .ret _ | .fault => []

structure CheckedProc where
  decl : Proc
  code : Array Instr
  /-- Live owning slots before each instruction; an exceptional call releases
      only the caller's unpassed slots because its callee owns the rest. -/
  unwind : Array (List Nat) := #[]
  deriving Repr, Inhabited
structure Checked where
  records : List Record
  procs : List CheckedProc
  byteData : Array (Array UInt8) := #[]
  deriving Repr, Inhabited

/-- Find the first named declaration in source order. The concrete name projection
    specializes into the list walk. -/
@[inline] def findDecl? (decls : List α) (nameOf : α → String) (name : String) : Option α :=
  decls.findM? (m := Id) fun decl => nameOf decl == name

/-- The first procedure with this name in declaration order. -/
def Checked.findProc? (p : Checked) (name : String) : Option CheckedProc :=
  findDecl? p.procs (·.decl.name) name

@[simp] theorem Checked.findProc?_eq (p : Checked) (name : String) :
    p.findProc? name = p.procs.find? (·.decl.name == name) :=
  List.findM?_id _ _

end Vive.Values
