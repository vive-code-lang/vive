import Vive.Analysis.Reachable
import Vive.Core.Result
import Vive.Core.IR.LoanOrigin
import Vive.Core.IR.Assembly
import Vive.HostView.IR
import Vive.Core.IR.Word
import Vive.Core.IR.Grants
import Vive.Core.IR.FieldIdentity
import Vive.Std.Manifest
import Vive.IEEE.Format

/-! Value types and source declarations before instruction resolution. -/
namespace Vive.Core

inductive Ty where
  | host (kind : HostView.Kind)
  | boolean | word | octet | fp (p : IEEE.Precision) | owner | span | bytes | mutbytes | var (name : String) | named (name : String) (args : List Ty)
  | buf (elem : Ty) | slots (elem : Ty) | compact (elem : Ty)
  | ref (elem : Ty) | slice (elem : Ty)
  deriving Repr, Inhabited

namespace Ty

mutual
  /-- Nominal arguments participate in equality even when absent from the record fields. -/
  def beq : Ty → Ty → Bool
    | .boolean, .boolean | .word, .word | .octet, .octet | .owner, .owner | .span, .span | .bytes, .bytes | .mutbytes, .mutbytes => true
    | .host x, .host y => decide (x = y)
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

/-- Only the outer constructor and immediate names enter a lookup key. Exact
    equality still distinguishes nested type arguments. -/
def headHash : Ty → UInt64
  | .host h => mixHash 0 (hash h.spelling)
  | .boolean => 1 | .word => 2 | .octet => 3 | .fp .binary32 => 4 | .fp .binary64 => 5
  | .owner => 6 | .span => 7 | .bytes => 8 | .mutbytes => 9
  | .var n => mixHash 10 (hash n) | .named n _ => mixHash 11 (hash n)
  | .buf _ => 12 | .slots _ => 13 | .compact _ => 14 | .ref _ => 15 | .slice _ => 16

instance : Hashable Ty where
  hash t := match t with
    | .named _ args => args.foldl (fun h a => mixHash h a.headHash) t.headHash
    | .buf e | .slots e | .compact e | .ref e | .slice e => mixHash t.headHash e.headHash
    | _ => t.headHash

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
  | .boolean => "bool" | .host h => h.spelling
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

/-- The type observed through one shared reference or directly in a place. -/
def Ty.referent : Ty → Ty
  | .ref t => t
  | t => t

/-- Plain scalars may be overwritten and carry no disposal obligation. -/
def Ty.isScalar : Ty → Bool
  | .boolean | .word | .octet | .fp _ => true
  | _ => false

def Ty.isHostBorrow : Ty → Bool
  | .host _ => true
  | _ => false

/-- Byte views borrow external storage for the duration of their call. -/
def Ty.isByteView : Ty → Bool
  | .bytes | .mutbytes => true
  | _ => false

/-- Public input views have a fixed-width element representation at the C boundary. -/
def Ty.isMemoryView (t : Ty) : Bool := t == .span || t.isByteView

def Ty.isLoan : Ty → Bool
  | .ref _ | .slice _ | .span | .bytes | .mutbytes => true
  | _ => false

def Ty.isBorrowed : Ty → Bool
  | .host _ => true
  | .span | .bytes | .mutbytes | .ref _ | .slice _ => true
  | _ => false

/-- Borrowed slots own no storage. Abstract type parameters may own storage. -/
def Ty.owns : Ty → Bool
  | .host _ | .boolean | .word | .octet | .fp _ | .span | .bytes | .mutbytes | .ref _ | .slice _ => false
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

/-- Uses that need no runtime method or destructor. Each can be exported independently. -/
inductive ValueUse where
  | duplicate | forget
  deriving BEq, DecidableEq, Repr, Inhabited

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

def ParamStep.children (step : Ty → Option ParamStep) (t : Ty) : Except String (List Ty) :=
  match step t with
  | none => .error ""
  | some (.done _) => .ok []
  | some (.element e) => .ok [e]
  | some (.fields fs) => .ok (fs.map Field.ty)

def ParamStep.parameters (step : Ty → Option ParamStep) (t : Ty) : List String :=
  match step t with | some (.done ps) => ps | _ => []

/-- Visit each reachable nominal specialization once, in field order.
    A recursive edge contributes no additional leaf or requirement. -/
def Ty.collectParams (step : Ty → Option ParamStep) (t : Ty) : Option (List String) :=
  match step t with
  | none => none
  | some (.done ps) => some ps
  | _ => (Analysis.Reachable.reachableFromRoots [t] (ParamStep.children step)).toOption.map
      fun nodes => (nodes.flatMap (ParamStep.parameters step)).eraseDups

def Ty.useParams (records : List Record) (use : ValueUse) (t : Ty) : Option (List String) :=
  t.collectParams fun
    | .boolean | .word | .octet | .fp _ | .host _ => some (.done [])
    | .var n => some (.done [n])
    | .named name args => do
      let r ← records.find? (·.name == name)
      guard (r.derives.contains use && !r.isResource && !r.isHostOwned &&
        r.anchor.isNone && r.pairedFields.isNone)
      return .fields (r.fieldsAt args)
    | _ => none

/-- Disposing a polymorphic value requires disposal of the parameters it
    contains. A declared resource has no implicit disposer. -/
def Ty.dropStep (rs : List Record) : Ty → Option ParamStep
    | .host _ | .boolean | .word | .octet | .fp _ | .owner | .span | .bytes | .mutbytes | .ref _ | .slice _ => some (.done [])
    | .var n => some (.done [n])
    | .buf e | .slots e | .compact e => some (.element e)
    | .named name args => do
      let r ← rs.find? (·.name == name)
      if r.isResource then none else if r.isHostOwned then do
        discard r.hostBinding
        return .done []
      else return .fields (r.fieldsAt args)

def Ty.dropParams (rs : List Record) (ty : Ty) := ty.collectParams (Ty.dropStep rs)

def Ty.hostOwnedBinding (rs : List Record) : Ty → Option HostOwnedBinding
  | .named name [] => (rs.find? (·.name == name)).bind (·.hostBinding)
  | _ => none

/-- Store descriptors do not embed their element payload in the descriptor. -/
def Ty.embedsHostOwned (rs : List Record) (t : Ty) : Bool :=
  (t.collectParams fun
    | .named name args =>
      match rs.find? (·.name == name) with
      | some r => if r.isHostOwned then none else some (.fields (r.fieldsAt args))
      | none => some (.done [])
    | _ => some (.done [])).isNone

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

/-- A physical formal can back a distinct body-visible binding. This identity
    survives specialization after the entry copy has already been emitted. -/
inductive FormalBinding where
  | value (source : String)
  | result (source : String)
  deriving Repr, Inhabited

def FormalBinding.name : FormalBinding → String
  | .value source | .result source => source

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

def Slot.canForget (s : Slot) : Bool :=
  s.derivedForget.isSome || (s.ty.useParams [] .forget).isSome

def Slot.resolveUses (records : List Record) (s : Slot) : Slot :=
  {s with derivedForget := if s.ty matches .named .. then s.ty.useParams records .forget else none}

def Slot.byteLiteral (slot : Slot) : Option ByteLiteral :=
  match slot.byteSource with | some (.literal b) => some b | _ => none

/-- An incoming shared reference cannot be rebound or consumed. Passing its
    pointer by value keeps the address and lifetime of the original object. -/
def Slot.sharedReferenceInput (s : Slot) : Bool :=
  s.live && s.origins.isNone && (s.ty matches .ref _)

def ByteSource.admitted (args : List Slot) : ByteSource → Bool
  | .literal _ => true
  | .input i => (args[i]?).any fun s => s.ty == .bytes && s.live

export IR (WordWidth)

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
  grantCut : Option IR.GrantCut := none
  totalFork : Bool := false
  tailCall : Bool := false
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

def AmbientOp.operation? (spelling : String) : Option AmbientOp := do
  let [ty, name] := spelling.splitOn "." | none
  let p : IEEE.Precision ← match ty with
    | "f32" => some .binary32
    | "f64" => some .binary64
    | _ => none
  match name with
  | "from_u32" => some (.fromU32 p)
  | "from_i32" => some (.fromI32 p)
  | "from_u64" => some (.fromU64 p)
  | "from_i64" => some (.fromI64 p)
  | "from_f16_bits" | "to_f16_bits" | "native_from_f16_bits" | "native_to_f16_bits" =>
    guard (p == .binary32)
    let evaluation := if name.startsWith "native_" then CastEvaluation.driverInline else .strict
    return if name.endsWith "from_f16_bits" then .fromBinary16Bits evaluation else .toBinary16Bits evaluation
  | "from_f32" => if p == .binary64 then some (.convert .binary32 p) else none
  | "from_f64" => if p == .binary32 then some (.convert .binary64 p) else none
  | "add" => some (.binary p .add)
  | "sub" => some (.binary p .sub)
  | "mul" => some (.binary p .mul)
  | "div" => some (.binary p .div)
  | "mul_add" => some (.expression p (.binary .add (.binary .mul (.input 0) (.input 1)) (.input 2)))
  | "lt" => some (.compare p .lt)
  | "le" => some (.compare p .le)
  | "gt" => some (.compare p .gt)
  | "ge" => some (.compare p .ge)
  | "eq" => some (.compare p .eq)
  | "ne" => some (.compare p .ne)
  | "sqrt" => some (.sqrt p)
  | "fma" => some (.fma p)
  | "rint" => some (.rint p)
  | "trunc_i32" => some (.truncI32 p)
  | "trunc_i64" => some (.truncI64 p)
  | "trunc_u32" => some (.truncU32 p)
  | "trunc_u64" => some (.truncU64 p)
  | _ =>
    if let some fn := IEEE.mathIndex? IEEE.integerMath name then
      some (.expressionCall p (.mathInteger fn (.input 0)) .nativeCall)
    else if let some fn := IEEE.mathIndex? IEEE.unaryMath name then
      some (.expression p (.math1 fn (.input 0)))
    else if let some fn := IEEE.mathIndex? IEEE.binaryMath name then
      some (.expression p (.math2 fn (.input 0) (.input 1)))
    else none

def AmbientOp.regionExpression? : AmbientOp → Option (IEEE.Precision × IEEE.Expression)
  | .expressionCall p formula .region | .expressionCall p formula .orderedRegion => do
    guard ((← formula.resultType.toOption) == .number)
    return (p,formula)
  | _ => none

/-- The source requests iteration-order evaluation for a native region. -/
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
  fp : Bool
  parallel : Bool
  workerSafe : Bool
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
  | assembly (variants : List Assembly.Variant)
  | ambient (op : AmbientOp)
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
  /-- Public package identity when the implementation can move between source files. -/
  linkageOrigin : Option String := none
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
  foreignMode : ForeignMode := .localCall
  /-- Its sole type parameter ranges over the two IEEE precisions. -/
  floatFamily : Bool := false
  /-- A source signature whose implementation is selected by concrete type arguments. -/
  isMethod : Bool := false
  policyDefault : Bool := false
  childWindows : List ChildWindow := []
  imports : List Vive.Std.Library := []
  capabilities : IR.CapabilityFrame := {}
  cold : Bool := false
  deriving Repr, Inhabited

def Proc.foreignSymbol (p : Proc) : Option String :=
  match p.nativeLeaf with
  | some (.external name) => some name
  | _ => none

def Proc.needsHost (p : Proc) : Bool := p.nativeLeaf matches some (.external _) | some (.ambient _)

def Proc.threadSafeForeign (p : Proc) : Bool := p.foreignMode matches .threadSafe | .transport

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

/-- An initially vacant formal returned on success alone. -/
def Proc.isFreshSuccessResult (d : Proc) (s : Slot) : Bool :=
  !s.live && d.liveOnExit true s && !d.liveOnExit false s

/-- A host can bind only the exposed, unbranded slots of a public procedure. -/
def Proc.checkHostEntry (d : Proc) (exposed : List Slot) : Result Unit := do
  if d.isPrivate then throw s!"'{d.name}': a private procedure cannot be a host entry"
  if exposed.any (·.brand.isSome) then
    throw s!"'{d.name}': host arguments and results must be raw slots; wrap the frame in a public procedure"

/-- The checked exits select scalar results from vacant formal slots in declaration order. -/
def Proc.hostEntryResults (d : Proc) (borrowOwner := false) : Result (List (Slot × Nat)) := do
  d.checkHostEntry d.args
  if d.args.any (fun a => !a.live && a.ty.isHostBorrow) then throw "borrowed host values cannot escape as results"
  unless d.params.isEmpty && d.args.all (fun a => a.ty == .word || a.ty == .boolean ||
      ((a.ty.isMemoryView || a.ty.isHostBorrow || (borrowOwner && a.ty == .owner)) && a.live)) do
    throw "host entry requires concrete scalar results and scalar or borrowed inputs"
  return vacantParams d.args.zipIdx

/-- The C status ABI publishes scalar results on success. -/
def Proc.hostSuccessResults (d : Proc) : Result (List (Slot × Nat)) := do
  let outputs ← d.hostEntryResults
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
  target : String
  origin : String
  location : String
  deriving Repr, Inhabited

/-- A signature requires a binding. An ordinary generic keeps its checked body
    for every tuple without a binding. Exact tuples precede a nominal policy’s open implementation. -/
structure ProcedureBindings where
  hasDefault : Bool
  targets : List (List Ty × String) := []
  receivers : List (Ty × String) := []
  deriving Repr, Inhabited

def ProcedureBindings.receiverTarget? (b : ProcedureBindings) (types : List Ty) : Option String :=
  if b.hasDefault then none else types.head?.bind fun receiver => b.receivers.lookup receiver

abbrev MethodTable := List (String × ProcedureBindings)

def MethodTable.target? (methods : MethodTable) (name : String) (types : List Ty) : Option String :=
  (methods.lookup name).bind (·.targets.lookup types)

structure Program where
  records : List Record := []
  procs : List Proc := []
  bindings : List MethodBinding := []
  deriving Repr, Inhabited

end Vive.Core
