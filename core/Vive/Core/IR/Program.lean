import Vive.Core.IR.Bank
import Vive.Std.Operations
import Vive.Core.IR.Procedure
import Vive.Core.IR.Declarations
import Vive.Core.IR.ResidentCall
import Vive.BitCount

/-! Resolved instructions and checked value procedures. -/
namespace Vive.Core

export IR (Arg Cmp)

abbrev Bin := IR.Bin

/-- A byte actual narrowed relative to its caller's view for one synchronous call. -/
structure CallWindow where
  position : Nat
  start : Arg
  count : Arg
  deriving Repr, Inhabited

inductive RefRelation where
  | compare | equal
  deriving BEq, Repr, Inhabited

/-- A typed register expression fixes its operand kinds and arity. -/
inductive ScalarInstr where
  | copy (src : Nat)
  | boolSet (value : Bool)
  | boolXor (a b : Nat)
  | wordOfBool (src : Nat)
  | octetOfWord (a : Arg)
  | wordOfOctet (a : Nat)
  | readOctet (ref : Nat)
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
  | .copy i | .wordOfBool i => [i]
  | .boolSet _ => []
  | .boolXor a b => [a,b]
  | .octetOfWord (.reg i) | .fromBits _ (.reg i) | .ofWord _ (.reg i) => [i]
  | .octetOfWord (.lit _) | .fromBits _ (.lit _) | .ofWord _ (.lit _) => []
  | .wordOfOctet i | .readOctet i | .bits _ i | .convert _ _ i | .neg _ i | .sqrt _ i => [i]
  | .binary _ _ a b => [a,b]
  | .fma _ a b c => [a,b,c]

def ScalarInstr.arithmetic : ScalarInstr → Bool
  | .copy .. | .boolSet .. | .boolXor .. | .wordOfBool .. => false
  | .octetOfWord .. | .wordOfOctet .. | .readOctet .. | .fromBits .. | .bits .. | .neg .. => false
  | .ofWord .. | .convert .. | .sqrt .. | .binary .. | .fma .. => true

inductive Op where
  /-- Dispatch admission for an elaborated pair of checked, disjoint worker calls. -/
  | joinStart
  | boolEq (a b : Nat)
  | host (op : HostView.Op)
  | protocol (op : Vive.Std.Operation)
  | bank (op : IR.Bank)
  | clear (slot : Nat)
  | choice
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
  /-- Read a field of an owned, shared octet slice without reinterpreting its allocation. -/
  | octetLoad (dst view : Nat) (index : Arg) (layout : ByteLayout)
  | octetFind (dst view needle : Nat) (reverse : Bool)
  | byteStore (view : Nat) (index value : Arg) (layout : ByteLayout)
  | openSpan (dst source : Nat) (start count : Arg)
  | openSlice (dst source : Nat) (start count : Arg)
  | equalWordSlices (dst left right : Nat)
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
  | srotate (table : Nat) (first cut stop : Arg)
  | hash (dst key : Nat) | hashRef (dst key : Nat) | equal (a b : Nat) | compareKeys (dst a b : Nat)
  | call (name : String) (types : List Ty) (args : List Nat) (windows : List CallWindow)
  deriving Repr, Inhabited

/-- Only these operations require the source to name both continuations. -/
def Op.mayFail : Op → Bool
  | .boolEq .. => true
  | .host op => op.mayFail
  | .compactOpen _ _ (.lit n) => n != 0
  | .compactOpen _ _ (.reg _) => true
  | .scalar _ (.octetOfWord _) | .scalar _ (.fromBits .binary32 _) => true
  | .protocol (.channel (.close _)) | .protocol (.publication .read)
  | .protocol (.transaction (.finish _)) | .protocol (.transaction (.invoke .abandon)) => false
  | .bank (.restore ..) | .bank (.views ..) | .bank (.copy ..) => true
  | .protocol .. | .choice | .joinStart | .cmp .. | .divmod .. | .lookup .. | .alloc .. | .fromWords .. | .store .. | .load .. | .byteLoad .. | .octetLoad .. | .octetFind .. | .byteStore ..
  | .openSpan .. | .openSlice .. | .borrowCell .. | .init .. | .reserve .. | .shrinkTo ..
  | .put .. | .take .. | .exchange .. | .swap .. | .reverseRange .. | .copyWithin .. | .extendWithin .. | .copyFromSlice .. | .appendSlice .. | .releaseEmpty .. | .sinit .. | .shas .. | .sput .. | .stake ..
  | .compactClose .. | .compactNext .. | .compactNextBack .. | .compactKeep .. | .compactLast .. | .smove .. | .smoveWithin .. | .srotate .. | .equal .. | .call .. => true
  | _ => false

/-- Failure is unreachable for a reflexive key comparison or division by a
    nonzero literal. Checking still requires the source operands to be live. -/
def Op.canTakeFailure (op : Op) : Bool := match op with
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

end Instr

structure CheckedProc extends IR.Procedure Proc Op where
  /-- Live owning slots before each instruction; an exceptional call releases
      only the caller's unpassed slots because its callee owns the rest. -/
  unwind : Array (List Nat) := #[]
  /-- Bit i records that slot i is occupied on entry to the block. -/
  occupied : Array Nat := #[]
  deriving Repr, Inhabited
structure Checked where
  records : List Record
  procs : List CheckedProc
  byteData : Array (Array UInt8) := #[]
  methods : MethodTable := []
  /-- Private resident workers issued by exclusive-slice lowering. -/
  residentEdits : List (String × ResidentCall) := []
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

def Checked.entry (p : Checked) (name : String) : Result CheckedProc :=
  (p.findProc? name).elim (.error (if name == "main" then "expected a main procedure" else s!"unknown procedure '{name}'")) pure

end Vive.Core
