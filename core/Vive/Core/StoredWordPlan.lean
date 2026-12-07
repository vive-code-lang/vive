import Vive.Analysis.FrameJoin
import Vive.Core.RangeFacts
import Vive.Core.IR.Comparison

/-! Propagate inclusive unsigned bounds through the checked CFG. Both indexed
    reads and narrow stores can use what every incoming path proves. -/
namespace Vive.Core.StoredWord

abbrev Bounds := Array Nat

def wordMax : Nat := 0xffffffffffffffff

/-- Positive entries store the exclusive upper bound. Zero represents the
    whole word space, so unknown slots stay immediate values in the solver. -/
def encode (cap : Nat) := if cap < wordMax then cap+1 else 0
def decode : Nat → Nat
  | 0 => wordMax
  | n+1 => n

def width (n : Nat) := if n = 0 then 0 else n.log2 + 1

def argBound (facts : Bounds) : Arg → Nat
  | .lit k => k.toNat
  | .reg i => decode (facts[i]?.getD 0)

/-- The common scalar transfer takes inclusive bounds and any exact operands.
    Frame, lane and call analyses keep their own representations. -/
def binaryUpper (fn : Bin) (left right : Option UInt64) (x y : Nat) : Nat :=
  match fn with
  | .band => min x y
  | .bor | .xor => 2^(width (max x y)) - 1
  | .add => min wordMax (x + y)
  | .mul => min wordMax (x * y)
  | .mulHi => x * y / 2^64
  | .sub => match left with
    | some k => if y ≤ k.toNat then x else wordMax
    | none => wordMax
  | .shl => match right with
    | some k => min wordMax (x <<< (k.toNat % 64))
    | none => wordMax
  | .shr => match right with
    | some k => x >>> (k.toNat % 64)
    | none => x
  | .order => 2
  | _ => wordMax

def binBound (facts : Bounds) (fn : Bin) (a b : Arg) : Nat :=
  let literal := fun | .lit k => some k | .reg _ => none
  binaryUpper fn (literal a) (literal b) (argBound facts a) (argBound facts b)

/-- The two result arms are the operands of an unsigned minimum. Exchanging
    only those arms recognizes the corresponding maximum. -/
def selectsMin (cmp : Cmp) (x y yes no : Arg) : Bool :=
  match cmp with
  | .lt | .le => yes == x && no == y
  | _ => false

/-- Compute the changed word once. Unlisted words keep their bounds exactly
    when the instruction's write summary says they survive that edge. -/
def learned (facts : Bounds) (op : Op) (ok : Bool) : Option (Nat × Nat) :=
  match op with
  | .cmp cmp (.lit k) (.reg j) => some (j,min (argBound facts (.reg j)) ((cmp.edge ok).flip.upperBound k.toNat))
  | .cmp cmp (.reg j) (.lit k) => some (j,min (argBound facts (.reg j)) ((cmp.edge ok).upperBound k.toNat))
  | .set d a => some (d,argBound facts a)
  | .countZeros _ d _ => some (d,64)
  | .bin fn d a b => some (d,binBound facts fn a b)
  | .select cmp d x y yes no =>
    let a := argBound facts yes
    let b := argBound facts no
    some (d, if selectsMin cmp x y yes no then min a b else max a b)
  | .scalar d (.integer op _ _) =>
    if (op.fn matches .set | .cast | .bits) && !op.src.signed && op.dst == .word
    then some (d,op.src.upper.toNat) else none
  | .byteLoad d _ _ layout => if ok then some (d,layout.maxValue.toNat) else none
  | _ => none

def forget (facts : Bounds) : List Nat → Bounds
  | [] => facts
  | i :: rest => forget (facts.setIfInBounds i 0) rest

def transfer (facts : Bounds) (op : Op) (ok : Bool) : Bounds :=
  let kept := match Range.writtenSlots ok op with
    | some slots => forget facts slots
    | none => Array.replicate facts.size 0
  match learned facts op ok with
  | some (dst,cap) => kept.setIfInBounds dst (encode cap)
  | none => kept

/-- Propagate caller-provided bounds through successful operations to the returned word. -/
def resultBound (facts : Bounds) (ops : List Op) : Nat :=
  argBound (ops.foldl (fun bounds op => transfer bounds op true) facts) (.reg 0)

/-- Widen at backedges so an unknown counter cannot grow one unit per lap. -/
def loopBound (cap : Nat) : Nat :=
  if cap = 0 then 0 else if cap ≤ 1 then 1 else if cap ≤ 3 then 3
  else if cap ≤ 7 then 7 else if cap ≤ 15 then 15 else if cap ≤ 0xff then 0xff
  else if cap ≤ 0xffff then 0xffff else if cap ≤ 0xffffff then 0xffffff
  else if cap ≤ 0xffffffff then 0xffffffff else if cap ≤ 0xffffffffffff then 0xffffffffffff
  else wordMax

def arrival (pc dst : Nat) (facts : Bounds) : Bounds :=
  if dst ≤ pc then facts.map (fun code => if code == 0 then 0 else encode (loopBound (code-1))) else facts

def edges (p : CheckedProc) (pc : Nat) (facts : Bounds) : List (Nat × Bounds) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,arrival pc dst facts)]
  | some (.step op yes no) => [(yes,arrival pc yes (transfer facts op true)),(no,arrival pc no (transfer facts op false))]
  | _ => []

def entry (p : CheckedProc) : Bounds := Array.replicate p.decl.slots.length 0
def join (left right : Bounds) : Bounds :=
  Analysis.FrameJoin.zipWith (fun a b => if a == 0 || b == 0 then 0 else max a b)
    (fun old b => if b != 0 && (old () == 0 || b < old ()) then some (old ()) else none)
    (by
      intro a b
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Bool.or_eq_true,decide_eq_true_eq]
      split <;> split <;> simp only [Option.getD_some,Option.getD_none] <;> omega) left right

structure Certificate (p : CheckedProc) where
  table : Array (Option Bounds)
  closed : Analysis.forward p.code.size (entry p) join (edges p) = some table

abbrev Plan (p : CheckedProc) := Option (Certificate p)

def Plan.bound? (plan : Plan p) (pc slot : Nat) : Option Nat :=
  plan.bind fun c => (c.table[pc]?).join.bind (fun facts => (facts[slot]?).map decode)

def Plan.upper? (plan : Plan p) (pc : Nat) : Arg → Option Nat
  | .lit k => some k.toNat
  | .reg i => plan.bound? pc i

def minimum : Arg → UInt64
  | .lit n => n | .reg _ => 0

def ceiling (cap : Nat) : UInt64 := (min cap wordMax).toUInt64

/-- Query the same edge-sensitive certificate used for narrow stores. A register
    has no positive lower bound in this domain; an immediate is exact. -/
def Plan.comparison? (plan : Plan p) (pc : Nat) (cmp : Cmp) (x y : Arg) : Option Bool := do
  let hi := fun a => (plan.upper? pc a).map ceiling
  cmp.onIntervals (minimum x) (← hi x) (minimum y) (← hi y)

def Plan.admits (plan : Plan p) (pc : Nat) (arg : Arg) (layout : ByteLayout) : Bool :=
  match arg with
  | .reg slot => (plan.bound? pc slot).any (· ≤ layout.maxValue.toNat)
  | _ => false

/-- A read-only counted loop can use a fixed extent for a computed table index.
    The induction slot's own accesses already have a strided plan. -/
private def readsTable (p : CheckedProc) (head counter first finish : Nat) : Bool := Id.run do
  unless first == head+1 && head+3 < finish && finish ≤ p.code.size do return false
  let some (.jump back) := p.code[finish-1]? | return false
  unless back == head do return false
  for pc in [first:finish-1] do
    if let some (.step (.byteLoad _ _ (.reg index) _) ..) := p.code[pc]? then
      if index != counter then return true
  return false

private def needed (p : CheckedProc) : Bool := Id.run do
  let mut shifted := false
  let mut loaded := false
  for pc in [:p.code.size] do
    match p.code[pc]? with
    | some (.step (.byteStore _ _ (.reg _) layout) ..) =>
      if layout.bytes < 8 then return true
    | some (.step (.cmp .lt (.reg counter) _) first finish) =>
      if readsTable p pc counter first finish then return true
    | some (.step (.byteLoad _ _ _ layout) ..) =>
      if layout.bytes ≤ 4 then loaded := true
    | some (.step (.bin .shr ..) ..) => shifted := true
    | _ => pure ()
  return shifted && loaded

def analyze (p : CheckedProc) (inspectAll := false) : Plan p := do
  guard (inspectAll || needed p)
  match closed : Analysis.forward p.code.size (entry p) join (edges p) with
  | some table => return ⟨table,closed⟩
  | none => none

/-- Word bounds for a pass that can use the retained positions of calls.
    All other edges, including their widening, use the ordinary analysis. -/
def heldEdges (writes : String → List Nat → List Nat) (p : CheckedProc) (pc : Nat)
    (facts : Bounds) : List (Nat × Bounds) :=
  match p.code[pc]? with
  | some (.step (.call name _ args _) yes no) =>
    let next := forget facts (writes name args)
    [(yes,arrival pc yes next),(no,arrival pc no next)]
  | _ => edges p pc facts

def retainedBounds (writes : String → List Nat → List Nat) (p : CheckedProc) :=
  Analysis.forward p.code.size (entry p) join (heldEdges writes p)

end Vive.Core.StoredWord
