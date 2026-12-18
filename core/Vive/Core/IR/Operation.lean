-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Bank
import Vive.Std.Operations
import Vive.Core.IR.Instruction
import Vive.Core.IR.Literal
import Vive.Core.IR.Object
import Vive.Core.IR.ResidentCall
import Vive.BitCount

/-! Resolved instructions and checked value procedures. -/
namespace Vive.Core

export IR (Arg Cmp)

/-- Retain the position of each operand until specialization supplies
    the representation and the bounds of an integer or float. -/
inductive OpenArg (S : Type) where
  | reg (slot : S)
  | value (n : Int)
  | endpoint (upper : Bool)
  deriving Repr, Inhabited, DecidableEq

def OpenArg.reg? : OpenArg S → Option S
  | .reg i => some i
  | _ => none

def OpenArg.reads (args : List (OpenArg S)) : List S :=
  args.filterMap OpenArg.reg?

@[inline] def OpenArg.traverse [inst : Monad m] (f : S → m T) : OpenArg S → m (OpenArg T)
  | .reg i => return .reg (← f i)
  | .value n => pure (.value n)
  | .endpoint upper => pure (.endpoint upper)

def OpenArg.map (f : S → T) (a : OpenArg S) : OpenArg T :=
  Id.run (a.traverse (m := Id) f)

inductive FloatFn where
  | bits | fromBits | ofInt | convert | neg | sqrt | add | sub | mul | div | fma
  deriving Repr, Inhabited, DecidableEq

def FloatFn.ofName? : String → Option FloatFn
  | "fp.bits" => some .bits
  | "fp.from_bits" => some .fromBits
  | "fp.of_word" => some .ofInt
  | "fp.convert" => some .convert
  | "fp.neg" => some .neg
  | "fp.sqrt" => some .sqrt
  | "fp.add" => some .add
  | "fp.sub" => some .sub
  | "fp.mul" => some .mul
  | "fp.div" => some .div
  | "fp.fma" => some .fma
  | _ => none

def FloatFn.arity : FloatFn → Nat
  | .add | .sub | .mul | .div => 2
  | .fma => 3
  | _ => 1

def FloatFn.takesLiteral (fn : FloatFn) := fn matches .ofInt | .fromBits

def Ty.admitsFloat (t : Ty) := t matches .fp _ | .var _

def IntFn.floatSource? : IntFn → Ty → Option IEEE.Precision
  | .cast,.fp p => some p
  | _,_ => none

def IntFn.admitsSource (fn : IntFn) (ty : Ty) := ty.admitsInteger || (fn.floatSource? ty).isSome

/-- Register and immediate types needed before the precision is selected.
    Only bit interchange and numeric conversion can change the input type. -/
def FloatFn.accepts (fn : FloatFn) (dst : Ty) (args : List (OpenArg Ty)) : Bool :=
  let input := if fn == .fromBits then Ty.word
    else (args.findSome? OpenArg.reg?).getD (if fn == .ofInt then .word else dst)
  let compatible := match fn with
    | .ofInt => input.admitsInteger
    | .fromBits => true
    | .convert | .bits => input.admitsFloat
    | _ => input.admitsFloat && input == dst
  (args.length == fn.arity || (fn == .fromBits && args.length == 2)) &&
    (if fn == .bits then dst == .word else dst.admitsFloat) &&
    compatible && args.all fun
      | .reg ty => ty == input
      | .value n => fn.takesLiteral && 0 ≤ n && n < UInt64.size
      | .endpoint _ => false

inductive OpenFn where
  | integer (fn : IntFn)
  | floating (fn : FloatFn)
  deriving Repr, Inhabited

def OpenFn.checked : OpenFn → Bool
  | .integer fn => fn.checked
  | .floating fn => fn == .fromBits

abbrev Bin := IR.Bin

/-- Start and count use the descriptor's units. Stride gives the bytes per unit. -/
structure CallRange (Word : Type) where
  position : Nat
  start : Word
  count : Word
  stride : Nat := 1
  deriving Repr, Inhabited

abbrev CallWindow := CallRange Arg

/-- Select one window from a series of equal widths. Pitch is a signed byte
    displacement; rows and index are unsigned. -/
structure WindowSeries (Word : Type) where
  pitch : Word
  rows : Word
  index : Word
  deriving Repr, Inhabited

/-- A bounded byte reborrow, optionally indexed into a regular series. -/
structure WindowBorrow (Slot Word : Type) where
  dst : Slot
  source : Slot
  start : Word
  count : Word
  series? : Option (WindowSeries Word) := none
  deriving Repr, Inhabited

inductive RefRelation where
  | compare | equal
  deriving BEq, Repr, Inhabited

/-- A path starts at a local object or at the object designated by a reference.
    Store the innermost field first so that nested projections share their prefixes. -/
structure PlacePath where
  indirect : Bool := false
  fieldsRev : List Nat := []
  deriving BEq, Repr, Inhabited

def PlacePath.extend (base : PlacePath) (fieldsRev : List Nat) : PlacePath :=
  {base with fieldsRev := fieldsRev ++ base.fieldsRev}

/-- A visible variant can be inspected without taking its active payload.
    The flag records whether the slot is a shared reference. -/
def Ty.tagAccess? (t : Ty) (lookup : String → Option Record) (origin : String) : Option Bool := do
  let .named name _ := t.referent | none
  let r ← lookup name
  guard (!r.isHostOwned && !r.cases.isEmpty && (r.canOpenFrom (some origin) || r.openCases))
  return t matches .ref _

open scoped Vive.Operand in
with_operand_fields ScalarInstr
/-- A typed register expression fixes its operand kinds and arity. -/
inductive ScalarOp (Slot Word : Type) where
  | integer (op : IntOp) (a b : Word)
  | copy (src : Slot)
  | project (src : Slot) (path : PlacePath)
  | tag (src : Slot) (borrowed : Bool)
  | boolSet (value : Bool)
  | boolXor (a b : Slot)
  | wordOfBool (src : Slot)
  | octetOfWord (a : Word)
  | wordOfOctet (a : Slot)
  | fromBits (p : IEEE.Precision) (a : Word)
  | bits (p : IEEE.Precision) (a : Slot)
  | ofInt (p : IEEE.Precision) (rep : IntRep) (a : Word)
  | toInt (p : IEEE.Precision) (dst : IntDomain) (a : Slot)
  | convert (src dst : IEEE.Precision) (a : Slot)
  | neg (p : IEEE.Precision) (a : Slot)
  | sqrt (p : IEEE.Precision) (a : Slot)
  | binary (p : IEEE.Precision) (op : IEEE.Binary) (a b : Slot)
  | fma (p : IEEE.Precision) (a b c : Slot)
  deriving Repr, Inhabited

abbrev ScalarInstr := ScalarOp Nat Arg

local macro_rules
| `(scalarReads ($op:term)) => Operand.inputs ScalarOp.fieldRoles op

def ScalarOp.inputs (op : ScalarInstr) : List Nat := scalarReads (op)

/-- Precision of the result when evaluation can change IEEE status. -/
@[inline] def ScalarOp.arithmeticPrecision? : ScalarOp S W → Option IEEE.Precision
  | .ofInt p .. | .convert _ p _ | .sqrt p _ | .binary p .. | .fma p .. => some p
  | .integer .. | .toInt .. | .copy .. | .project .. | .tag .. | .boolSet .. | .boolXor .. | .wordOfBool ..
  | .octetOfWord .. | .wordOfOctet .. | .fromBits .. | .bits .. | .neg .. => none

def ScalarOp.arithmetic (op : ScalarOp S W) : Bool := op.arithmeticPrecision?.isSome

/-- The IEEE scalar instructions, including bit interchange and sign change. -/
def ScalarOp.floating : ScalarOp S W → Bool
  | .fromBits .. | .bits .. | .neg .. => true
  | op => op.arithmetic

open scoped Vive.Operand in
with_operand_fields ObjectOp
/-- A byte-backed typed view never exposes a typed pointer into its region. -/
inductive ObjectOp (Slot Word : Type) where
  | fill (write.dst elem : Slot) (count : Nat)
  | view (write.dst address.src : Slot) (first count : Word) (layout : ObjectShape.Opening)
  | project (write.dst address.src : Slot) (index : Word) (projection : ObjectShape.Projection)
  | read (write.dst src : Slot) (index : Word) (shape : ObjectShape)
  | write (update.dst : Slot) (index : Word) (src : Slot) (shape : ObjectShape)
  | openPrefix (write.dst take.src : Slot) (count : Nat)
  | closePrefix (write.dst take.src : Slot) (count : Nat)
  | pushPrefix (update.home take.item : Slot) (count : Nat)
  | popPrefix (update.home write.item : Slot)
  | beginPrefix (write.dst : Slot) (count : Nat)
  | reborrow (write.dst address.src : Slot)
  deriving Repr, Inhabited

local macro_rules
| `(objectDestination ($op:term)) => Operand.onFields ObjectOp.fieldRoles op fun _ fields => do
  let some (_,dst) := fields.find? (fun (role,_) => role == `write || role == `update) | Lean.Macro.throwUnsupported
  return dst
| `(objectWrites ($op:term)) => Operand.onFields ObjectOp.fieldRoles op fun name fields =>
  if name == `write then `([]) else Operand.slotList true fields

def ObjectOp.destination (op : ObjectOp S W) : S := objectDestination (op)

/-- A typed store updates its backing region and retains the descriptor slot. -/
def ObjectOp.slotWrites (op : ObjectOp S W) : List S := objectWrites (op)

open scoped Vive.Operand in
with_operand_fields DestinationOp
/-- A reservation is an affine index bound to an exact view of an immovable arena. -/
inductive DestinationOp (Slot Word : Type) where
  | prepare (write.pool : Slot) (capacity : Word)
  | claim (write.ticket address.view : Slot) (index : Word)
  -- The ticket identifies the receiver by its declared slot name.
  | fill (address.view take.ticket take.item : Slot)
  | cancel (address.view take.ticket : Slot)
  | finish (write.output take.pool : Slot)
  deriving Repr, Inhabited, DecidableEq

open scoped Vive.Operand in
with_operand_fields Op
inductive Operation (Slot Word : Type) where
  | destination (op : DestinationOp Slot Word)
  | object (access : ObjectOp Slot Word)
  /-- Dispatch admission for an elaborated pair of checked, disjoint worker calls. -/
  | joinStart
  | boolEq (a b : Slot)
  | host (op : HostView.Operation Slot Word)
  | protocol (op : Vive.Std.ProtocolOp Slot)
  | bank (op : IR.BankOp Slot Word)
  | clear (clear.slot : Slot)
  | lend (write.view address.root : Slot) (count : LoanExtent) (elem : Ty)
  | restore (conditional.root view : Slot) (count : LoanExtent) (elem : Ty) (edit : Bool)
  | endLoans (clear.loans : List Slot)
  | choice
  | scalar (write.dst : Slot) (instr : ScalarOp Slot Word)
  | set (write.dst : Slot) (a : Word)
  | countZeros (side : BitEnd) (write.dst : Slot) (value : Word)
  | bin (fn : Bin) (write.dst : Slot) (a b : Word)
  /-- Read both words before writing either result. A zero divisor leaves both slots unchanged. -/
  | divmod (write.quotient write.remainder : Slot) (dividend divisor : Word)
  | cmp (fn : Cmp) (a b : Word)
  | select (fn : Cmp) (write.dst : Slot) (a b yes no : Word)
  | lookup (update.index : Slot) (table : WordTable)
  | move (take.src write.dst : Slot)
  | drop (take.i : Slot)
  | pack (write.dst : Slot) (take.fields : List Slot)
  | unpack (take.src : Slot) (write.fields : List Slot)
  | inject (write.dst : Slot) (tag : Nat) (take.fields : List Slot)
  | caseOf (conditional.src : Slot) (tag : Nat) (write.fields : List Slot) (borrowed : Bool)
  | alloc (write.dst : Slot) (size : Word)
  | fromWords (write.dst : Slot) (values : List Word)
  | store (update.owner : Slot) (index val : Word)
  | load (write.dst owner : Slot) (index : Word)
  | byteLoad (write.dst view : Slot) (index : Word) (layout : ByteLayout)
  /-- Read a field of an owned, shared octet slice without reinterpreting its allocation. -/
  | octetLoad (write.dst view : Slot) (index : Word) (layout : ByteLayout)
  | octetFind (write.dst view needle : Slot) (reverse : Bool)
  | byteStore (update.view : Slot) (index value : Word) (layout : ByteLayout)
  | openWindow (_ : WindowBorrow Slot Word)
  | openSpan (write.dst address.source : Slot) (start count : Word)
  | openSlice (write.dst address.source : Slot) (start count : Word)
  | equalViews (write.dst left right : Slot)
  | borrow (write.dst address.source : Slot) (path : PlacePath)
  | borrowCell (write.dst address.store : Slot) (index : Word)
  | relateRefs (relation : RefRelation) (write.dst a b : Slot)
  | cellNew (write.dst take.item : Slot)
  | cellTake (take.src write.item : Slot)
  /-- Transfer the allocation between an initialized cell and a singleton buffer. -/
  | cellStorage (write.dst take.src : Slot) (narrow : Bool)
  | exchangeField (update.table : Slot) (index : Word) (field : Nat) (update.item : Slot)
  | init (write.dst : Slot) (capacity : Word)
  | reserve (update.buf : Slot) (capacity : Word)
  | shrinkTo (update.buf : Slot) (floor : Word)
  | len (write.dst buf : Slot) | capacity (write.dst buf : Slot)
  | put (update.buf take.elem : Slot) | take (update.buf write.elem : Slot)
  | exchange (update.buf : Slot) (index : Word) (update.elem : Slot)
  | swap (update.buf : Slot) (left right : Word)
  | copyWithin (update.buf : Slot) (first stop dest : Word)
  | extendWithin (update.buf : Slot) (first stop : Word)
  | reverseRange (update.buf : Slot) (first count : Word)
  | copyFromSlice (update.buf : Slot) (first stop : Word) (source : Slot)
  /-- An explicit first index may replace residents. Without one, only
      the vacant suffix up to the requested end is initialized. -/
  | fillRange (update.buf : Slot) (first : Option Word) (stop : Word) (seed : Slot)
  | appendSlice (update.buf source : Slot)
  | compactOpen (write.dst take.buf : Slot) (start : Word) | compactClose (write.dst take.cursor : Slot)
  | compactNext (update.cursor write.dst : Slot) | compactNextBack (update.cursor write.dst : Slot) | compactKeep (update.cursor take.elem : Slot) | compactLast (write.dst address.cursor : Slot)
  | releaseEmpty (take.store : Slot)
  | sinit (write.dst : Slot) (capacity : Word)
  | slen (write.dst table : Slot) | scap (write.dst table : Slot)
  | smask (write.dst table : Slot) (start : Word)
  | sfind (write.dst table : Slot) (start limit : Word)
  | shas (table : Slot) (index : Word)
  | sput (update.table : Slot) (index : Word) (take.elem : Slot)
  | stake (update.table : Slot) (index : Word) (write.elem : Slot)
  | smove (update.source : Slot) (fromIndex : Word) (update.target : Slot) (toIndex : Word)
  | smoveWithin (update.table : Slot) (first stop dest : Word)
  | srotate (update.table : Slot) (first cut stop : Word)
  -- Structural keys become call actuals. The helper requires the original
  -- available home, and reflexive equality depends on its identity.
  | hash (write.dst address.key : Slot) | hashRef (write.dst key : Slot) | equal (address.a address.b : Slot) | compareKeys (write.dst address.a address.b : Slot)
  | call (name : String) (types : List Ty) (actual.args : List Slot) (windows : List (CallRange Word))
  /-- Reads, refusal edge and literal requirements of a polymorphic scalar
      operation. Specialization resolves it in the selected representation. -/
  | openScalar (write.dst : Slot) (fn : OpenFn) (args : List (OpenArg Slot))
  deriving Repr, Inhabited

abbrev Op := Operation Nat Arg

/-- Read a value from its typed place. A direct word keeps its SSA assignment. -/
def Op.readPlace (dst src : Nat) (ty : Ty) (path : PlacePath) : Op :=
  if path.indirect || !path.fieldsRev.isEmpty then .scalar dst (.project src path)
  else if ty == .word then .set dst (.reg src) else .scalar dst (.copy src)

/-- Operations that accept explicit refusal propagation, even if an operand rules it out. -/
def Operation.mayFail : Op → Bool
  | .destination op => (op matches .prepare .. | .claim ..)
  | .object op => !(op matches .fill .. | .beginPrefix .. | .openPrefix .. | .reborrow ..)
  | .boolEq .. | .caseOf .. | .openWindow .. => true
  | .host op => op.mayFail
  | .cellStorage _ _ narrow => narrow
  | .compactOpen _ _ (.lit n) => n != 0
  | .compactOpen _ _ (.reg _) => true
  | .scalar _ (.integer op ..) => op.fn.checked
  | .openScalar _ fn .. => fn.checked
  | .scalar _ (.toInt ..) | .scalar _ (.octetOfWord _) | .scalar _ (.fromBits .binary32 _) => true
  | .protocol (.channel (.close _)) | .protocol (.publication .read)
  | .protocol (.transaction (.finish _)) | .protocol (.transaction (.invoke .abandon)) => false
  | .bank (.restore ..) | .bank (.views ..) | .bank (.copy ..) => true
  | .protocol .. | .choice | .joinStart | .cmp .. | .divmod .. | .lookup .. | .alloc .. | .fromWords .. | .store .. | .load .. | .byteLoad .. | .octetLoad .. | .octetFind .. | .byteStore ..
  | .openSpan .. | .openSlice .. | .borrowCell .. | .cellNew .. | .exchangeField .. | .init .. | .reserve .. | .shrinkTo ..
  | .put .. | .take .. | .exchange .. | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin .. | .copyFromSlice .. | .fillRange .. | .appendSlice .. | .releaseEmpty .. | .sinit .. | .shas .. | .sput .. | .stake ..
  | .compactClose .. | .compactNext .. | .compactNextBack .. | .compactKeep .. | .compactLast .. | .smove .. | .smoveWithin .. | .srotate .. | .equal .. | .call .. => true
  | _ => false

def ScalarInstr.canTakeFailure : ScalarInstr → Bool
  | .fromBits .binary32 (.lit n) => !(n.toNat < 2^32)
  | .octetOfWord (.lit n) => !(n.toNat < 256)
  | .toInt .. | .fromBits .binary32 _ => true
  | .integer op .. => op.fn.checked
  | .octetOfWord _ => true
  | _ => false

/-- Feasible failure edges after inspecting literal operands and reflexive equality.
    Checking still requires the source operands to be live. -/
def Operation.canTakeFailure (op : Op) : Bool := match op with
  | .scalar _ f => ScalarInstr.canTakeFailure f
  | .openScalar _ (.floating .fromBits) (.value narrow :: _) => !(narrow < 2^32)
  | .equal a b => a != b
  | .divmod _ _ _ (.lit divisor) => divisor == 0
  | _ => op.mayFail

abbrev Instr := IR.Instruction Op

namespace Instr
export IR.Instruction (jump ret fault)
@[inline] abbrev mapEdges (i : Instr) (unchanged : α) (step : Bool → Op → α) :=
  IR.Instruction.mapEdges i unchanged step
/-- Feasible ordinary edges before data-flow refinement. -/
def edges (ins : Instr) (keep : α) (transfer : Op → Bool → α) : List (Nat × α) :=
  match ins with
  | .jump pc => [(pc, keep)]
  | .step op yes no =>
    (yes, transfer op true) :: (if op.canTakeFailure then [(no, transfer op false)] else [])
  | .ret _ | .fault => []

def successors (ins : Instr) := (ins.edges () fun _ _ => ()).map Prod.fst

private def targets : Instr → List Nat
  | .jump dst => [dst]
  | .step op yes no => if op.canTakeFailure then [yes,no] else [yes]
  | _ => []

@[csimp] private theorem successors_eq_targets : successors = targets := by
  funext ins
  cases ins with
  | step op yes no => cases h : op.canTakeFailure <;> simp [successors, edges, targets, h]
  | _ => rfl

end Instr

namespace ScalarInstr
export ScalarOp (inputs arithmetic)
end ScalarInstr

namespace Op
export Operation (mayFail canTakeFailure)
end Op

def Operation.lend? : Operation S W → Option (S × S)
  | .lend v s .. => some (v,s)
  | _ => none

def Operation.restore? : Operation S W → Option (S × S)
  | .restore s v .. => some (v,s)
  | _ => none

end Vive.Core
