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

@[specialize inst] def OpenArg.traverse [inst : Monad m] (f : S → m T) : OpenArg S → m (OpenArg T)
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

namespace ScalarInstr
export ScalarOp (copy boolSet boolXor wordOfBool octetOfWord wordOfOctet fromBits bits ofInt toInt convert neg sqrt binary fma)
end ScalarInstr

def ScalarOp.inputs : ScalarInstr → List Nat
  | .integer _ a b => [a,b].filterMap fun | .reg i => some i | _ => none
  | .copy i | .project i _ | .tag i _ | .wordOfBool i => [i]
  | .boolSet _ => []
  | .boolXor a b => [a,b]
  | .octetOfWord (.reg i) | .fromBits _ (.reg i) | .ofInt _ _ (.reg i) => [i]
  | .octetOfWord (.lit _) | .fromBits _ (.lit _) | .ofInt _ _ (.lit _) => []
  | .wordOfOctet i | .bits _ i | .toInt _ _ i | .convert _ _ i | .neg _ i | .sqrt _ i => [i]
  | .binary _ _ a b => [a,b]
  | .fma _ a b c => [a,b,c]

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

/-- A byte-backed typed view never exposes a typed pointer into its region. -/
inductive ObjectOp (Slot Word : Type) where
  | fill (dst elem : Slot) (count : Nat)
  | view (dst src : Slot) (first count : Word) (layout : ObjectShape.Opening)
  | project (dst src : Slot) (index : Word) (projection : ObjectShape.Projection)
  | read (dst src : Slot) (index : Word) (shape : ObjectShape)
  | write (dst : Slot) (index : Word) (src : Slot) (shape : ObjectShape)
  | openPrefix (dst src : Slot) (count : Nat)
  | closePrefix (dst src : Slot) (count : Nat)
  | pushPrefix (home item : Slot) (count : Nat)
  | popPrefix (home item : Slot)
  | beginPrefix (dst : Slot) (count : Nat)
  | reborrow (dst src : Slot)
  deriving Repr, Inhabited

def ObjectOp.destination : ObjectOp S W → S
  | .reborrow dst _
  | .fill dst .. | .view dst .. | .project dst .. | .read dst .. | .write dst ..
  | .beginPrefix dst .. | .openPrefix dst .. | .closePrefix dst .. | .pushPrefix dst .. | .popPrefix dst .. => dst

/-- A typed store updates its backing region and retains the descriptor slot. -/
def ObjectOp.slotWrites : ObjectOp S W → List S
  | .write .. => []
  | .openPrefix dst src _ | .closePrefix dst src _
  | .pushPrefix dst src _ | .popPrefix dst src => [dst,src]
  | op => [op.destination]

/-- A reservation is an affine index bound to an exact view of an immovable arena. -/
inductive DestinationOp (Slot Word : Type) where
  | prepare (pool : Slot) (capacity : Word)
  | claim (ticket view : Slot) (index : Word)
  | fill (view ticket item : Slot)
  | cancel (view ticket : Slot)
  | finish (output pool : Slot)
  deriving Repr, Inhabited, DecidableEq

-- Capture the constructor names and field counts for the equality proof.
-- Keep the constructor table out of executable startup.
local syntax "with_operation_constructors " command : command
set_option compiler.extract_closed false in
macro_rules
| `(with_operation_constructors $d:command) => do
  let `(inductive $name:ident $_params:bracketedBinder* where
      $[$[$_doc:docComment]? | $ids:ident $[($xs:ident* : $_ty)]*]*
      deriving $_classes:ident,*) := d
    | Lean.Macro.throwErrorAt d "expected explicit field binders"
  let names := ids.zipWith (fun id fields =>
    (id.getId.toString, fields.foldl (fun n group => n + group.size) 0)) xs
  `(
    $d:command
    namespace $name
    set_option compiler.extract_closed false in
    scoped macro "operation_cases%" : term => return Lean.quote $(Lean.quote names)
    end $name)

with_operation_constructors
inductive Operation (Slot Word : Type) where
  | destination (op : DestinationOp Slot Word)
  | object (access : ObjectOp Slot Word)
  /-- Dispatch admission for an elaborated pair of checked, disjoint worker calls. -/
  | joinStart
  | boolEq (a b : Slot)
  | host (op : HostView.Operation Slot Word)
  | protocol (op : Vive.Std.ProtocolOp Slot)
  | bank (op : IR.BankOp Slot Word)
  | clear (slot : Slot)
  | lend (view root : Slot) (count : LoanExtent) (elem : Ty)
  | restore (root view : Slot) (count : LoanExtent) (elem : Ty) (edit : Bool)
  | endLoans (loans : List Slot)
  | choice
  | scalar (dst : Slot) (instr : ScalarOp Slot Word)
  | set (dst : Slot) (a : Word)
  | countZeros (side : BitEnd) (dst : Slot) (value : Word)
  | bin (fn : Bin) (dst : Slot) (a b : Word)
  /-- Read both words before writing either result. A zero divisor leaves both slots unchanged. -/
  | divmod (quotient remainder : Slot) (dividend divisor : Word)
  | cmp (fn : Cmp) (a b : Word)
  | select (fn : Cmp) (dst : Slot) (a b yes no : Word)
  | lookup (index : Slot) (table : WordTable)
  | move (src dst : Slot)
  | drop (i : Slot)
  | pack (dst : Slot) (fields : List Slot)
  | unpack (src : Slot) (fields : List Slot)
  | inject (dst : Slot) (tag : Nat) (fields : List Slot)
  | caseOf (src : Slot) (tag : Nat) (fields : List Slot) (borrowed : Bool)
  | alloc (dst : Slot) (size : Word)
  | fromWords (dst : Slot) (values : List Word)
  | store (owner : Slot) (index val : Word)
  | load (dst owner : Slot) (index : Word)
  | byteLoad (dst view : Slot) (index : Word) (layout : ByteLayout)
  /-- Read a field of an owned, shared octet slice without reinterpreting its allocation. -/
  | octetLoad (dst view : Slot) (index : Word) (layout : ByteLayout)
  | octetFind (dst view needle : Slot) (reverse : Bool)
  | byteStore (view : Slot) (index value : Word) (layout : ByteLayout)
  | openWindow (_ : WindowBorrow Slot Word)
  | openSpan (dst source : Slot) (start count : Word)
  | openSlice (dst source : Slot) (start count : Word)
  | equalViews (dst left right : Slot)
  | borrow (dst source : Slot) (path : PlacePath)
  | borrowCell (dst store : Slot) (index : Word)
  | relateRefs (relation : RefRelation) (dst a b : Slot)
  | cellNew (dst item : Slot)
  | cellTake (src item : Slot)
  /-- Transfer the allocation between an initialized cell and a singleton buffer. -/
  | cellStorage (dst src : Slot) (narrow : Bool)
  | exchangeField (table : Slot) (index : Word) (field : Nat) (item : Slot)
  | init (dst : Slot) (capacity : Word)
  | reserve (buf : Slot) (capacity : Word)
  | shrinkTo (buf : Slot) (floor : Word)
  | len (dst buf : Slot) | capacity (dst buf : Slot)
  | put (buf elem : Slot) | take (buf elem : Slot)
  | exchange (buf : Slot) (index : Word) (elem : Slot)
  | swap (buf : Slot) (left right : Word)
  | copyWithin (buf : Slot) (first stop dest : Word)
  | extendWithin (buf : Slot) (first stop : Word)
  | reverseRange (buf : Slot) (first count : Word)
  | copyFromSlice (buf : Slot) (first stop : Word) (source : Slot)
  /-- An explicit first index may replace residents. Without one, only
      the vacant suffix up to the requested end is initialized. -/
  | fillRange (buf : Slot) (first : Option Word) (stop : Word) (seed : Slot)
  | appendSlice (buf source : Slot)
  | compactOpen (dst buf : Slot) (start : Word) | compactClose (dst cursor : Slot)
  | compactNext (cursor dst : Slot) | compactNextBack (cursor dst : Slot) | compactKeep (cursor elem : Slot) | compactLast (dst cursor : Slot)
  | releaseEmpty (store : Slot)
  | sinit (dst : Slot) (capacity : Word)
  | slen (dst table : Slot) | scap (dst table : Slot)
  | smask (dst table : Slot) (start : Word)
  | sfind (dst table : Slot) (start limit : Word)
  | shas (table : Slot) (index : Word)
  | sput (table : Slot) (index : Word) (elem : Slot)
  | stake (table : Slot) (index : Word) (elem : Slot)
  | smove (source : Slot) (fromIndex : Word) (target : Slot) (toIndex : Word)
  | smoveWithin (table : Slot) (first stop dest : Word)
  | srotate (table : Slot) (first cut stop : Word)
  | hash (dst key : Slot) | hashRef (dst key : Slot) | equal (a b : Slot) | compareKeys (dst a b : Slot)
  | call (name : String) (types : List Ty) (args : List Slot) (windows : List (CallRange Word))
  /-- Reads, refusal edge and literal requirements of a polymorphic scalar
      operation. Specialization resolves it in the selected representation. -/
  | openScalar (dst : Slot) (fn : OpenFn) (args : List (OpenArg Slot))
  deriving Repr, Inhabited

abbrev Op := Operation Nat Arg

namespace Op
export Operation (joinStart boolEq host protocol bank clear endLoans choice scalar set countZeros bin divmod cmp select lookup move drop pack unpack inject caseOf openWindow alloc fromWords store load byteLoad octetLoad octetFind byteStore openSpan openSlice equalViews borrow borrowCell relateRefs cellNew cellTake cellStorage exchangeField init reserve shrinkTo len capacity put take exchange swap copyWithin extendWithin reverseRange copyFromSlice fillRange appendSlice compactOpen compactClose compactNext compactNextBack compactKeep compactLast releaseEmpty sinit slen scap smask sfind shas sput stake smove smoveWithin srotate hash hashRef equal compareKeys call)
end Op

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
