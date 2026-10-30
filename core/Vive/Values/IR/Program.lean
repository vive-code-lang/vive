import Vive.Values.IR.Declarations
import Vive.Values.IR.ResidentCall
import Vive.BitCount

/-! Resolved instructions and checked value procedures. -/
namespace Vive.Values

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
  | .octetOfWord (.reg i) | .fromBits _ (.reg i) | .ofWord _ (.reg i) => [i]
  | .octetOfWord (.lit _) | .fromBits _ (.lit _) | .ofWord _ (.lit _) => []
  | .wordOfOctet i | .readOctet i | .bits _ i | .convert _ _ i | .neg _ i | .sqrt _ i => [i]
  | .binary _ _ a b => [a,b]
  | .fma _ a b c => [a,b,c]

def ScalarInstr.arithmetic : ScalarInstr → Bool
  | .octetOfWord .. | .wordOfOctet .. | .readOctet .. | .fromBits .. | .bits .. | .neg .. => false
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
  | call (name : String) (types : List Ty) (args : List Nat) (windows : List CallWindow := [])
  deriving Repr, Inhabited

/-- Only these operations require the source to name both continuations. -/
def Op.mayFail : Op → Bool
  | .compactOpen _ _ (.lit n) => n != 0
  | .compactOpen _ _ (.reg _) => true
  | .scalar _ (.octetOfWord _) | .scalar _ (.fromBits .binary32 _) => true
  | .joinStart | .cmp .. | .divmod .. | .lookup .. | .alloc .. | .fromWords .. | .store .. | .load .. | .byteLoad .. | .octetLoad .. | .octetFind .. | .byteStore ..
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

end Vive.Values
