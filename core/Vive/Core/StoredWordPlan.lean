import Vive.Core.CallFrame.Model
import Vive.Core.StoredWord.Frame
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

def Frame.upper (row : Frame) : Arg → Nat
  | .lit k => k.toNat
  | .reg i => decode ((row.get? i).getD 0)

def binBound (facts : Frame) (fn : Bin) (a b : Arg) : Nat :=
  let literal := fun | .lit k => some k | .reg _ => none
  binaryUpper fn (literal a) (literal b) (Frame.upper facts a) (Frame.upper facts b)

/-- The two result arms are the operands of an unsigned minimum. Exchanging
    only those arms recognizes the corresponding maximum. -/
def selectsMin (cmp : Cmp) (x y yes no : Arg) : Bool :=
  match cmp with
  | .lt | .le => yes == x && no == y
  | _ => false

/-- Compute the changed word once. Unlisted words keep their bounds exactly
    when the instruction's write summary says they survive that edge. -/
def learned (facts : Frame) (op : Op) (ok : Bool) : Option (Nat × Nat) :=
  match op with
  | .cmp cmp (.lit k) (.reg j) => some (j,min (Frame.upper facts (.reg j)) ((cmp.edge ok).flip.upperBound k.toNat))
  | .cmp cmp (.reg j) (.lit k) => some (j,min (Frame.upper facts (.reg j)) ((cmp.edge ok).upperBound k.toNat))
  | .cmp cmp (.reg i) (.reg j) =>
    let rel := cmp.edge ok
    let x := Frame.upper facts (.reg i)
    let y := Frame.upper facts (.reg j)
    if rel.impliesLE && y < x then some (i,y)
    else if rel.flip.impliesLE && x < y then some (j,x)
    else none
  | .set d a => some (d,Frame.upper facts a)
  | .countZeros _ d _ => some (d,64)
  | .bin fn d a b => some (d,binBound facts fn a b)
  | .divmod q r a (.lit k) =>
    if ok && q != r then some (q,Frame.upper facts a / k.toNat) else none
  | .select cmp d x y yes no =>
    let a := Frame.upper facts yes
    let b := Frame.upper facts no
    some (d, if selectsMin cmp x y yes no then min a b else max a b)
  | .scalar d (.integer op _ _) =>
    if (op.fn matches .set | .cast | .bits) && !op.src.signed && op.dst == .word
    then some (d,op.src.upper.toNat) else none
  | .byteLoad d _ _ layout => if ok then some (d,layout.maxValue.toNat) else none
  | _ => none

def forget (facts : Frame) : List Nat → Frame
  | [] => facts
  | i :: rest => forget (facts.put i 0) rest

def transfer (facts : Frame) (op : Op) (ok : Bool) : Frame :=
  let kept := match Range.writtenSlots ok op with
    | some slots => forget facts slots
    | none => .unknown facts.size
  match learned facts op ok with
  | some (dst,cap) => kept.put dst (encode cap)
  | none => kept

/-- Propagate caller-provided bounds through successful operations to the returned word. -/
def resultBound (facts : Frame) (ops : List Op) : Nat :=
  Frame.upper (ops.foldl (fun bounds op => transfer bounds op true) facts) (.reg 0)

/-- Widen at backedges so an unknown counter cannot grow one unit per lap. -/
def loopBound (cap : Nat) : Nat :=
  if cap = 0 then 0 else if cap ≤ 1 then 1 else if cap ≤ 3 then 3
  else if cap ≤ 7 then 7 else if cap ≤ 15 then 15 else if cap ≤ 0xff then 0xff
  else if cap ≤ 0xffff then 0xffff else if cap ≤ 0xffffff then 0xffffff
  else if cap ≤ 0xffffffff then 0xffffffff else if cap ≤ 0xffffffffffff then 0xffffffffffff
  else wordMax

private def widen (code : Nat) : Option Nat :=
  let raised := encode (loopBound (code - 1))
  if raised == code then none else some raised

/-- A state reached by a sole forward edge replaces the previous value of
    that edge. Alternative predecessors must join, and backedges can widen. -/
def merge (inputs : Array Nat) (pc dst : Nat) (old incoming : Frame) :=
  if dst ≤ pc then Frame.merge widen old incoming
  else if inputs[dst]? == some 1 then incoming else Frame.join old incoming

@[inline] def outcomes (ins : Option Instr) (facts : α) (next : Op → Bool → α) : List (Nat × α) :=
  match ins with
  | some (.jump dst) => [(dst,facts)]
  | some (.step op yes no) =>
    (yes,next op true) :: (if CallFrame.canRefuse op then [(no,next op false)] else [])
  | _ => []

private def inputs (code : Array Instr) : Array Nat := Id.run do
  let mut counts := Array.replicate code.size 0
  for ins in code do
    for (dst,_) in outcomes (some ins) () (fun _ _ => ()) do
      counts := counts.modify dst (·+1)
  return counts

def edges (p : CheckedProc) (pc : Nat) (facts : Frame) :=
  outcomes p.code[pc]? facts (transfer facts)

def entry (p : CheckedProc) : Frame := .unknown p.decl.slots.length

abbrev Flow := Nat → Frame → List (Nat × Frame)

structure Certificate (p : CheckedProc) (step : Flow := edges p) where
  table : Array (Option Frame)
  closed : Analysis.closed (entry p) Frame.join step table = true

/-- Widen growing bounds while solving. Check the result against each
    ordinary edge independently of the worklist's merge policy. -/
def solve (p : CheckedProc) (step : Flow) : Option (Certificate p step) := do
  let table ← (Analysis.iterate p.code.size (entry p) (merge (inputs p.code)) step).2
  if h : Analysis.closed (entry p) Frame.join step table then some ⟨table,h⟩ else none

abbrev Plan (p : CheckedProc) := Option (Certificate p)

def Plan.bound? (plan : Plan p) (pc slot : Nat) : Option Nat :=
  plan.bind fun c => (c.table[pc]?).join.bind (fun facts => (facts.get? slot).map decode)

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

/-- Visit each instruction once, even inside nested loops. At a loop
    header we need the next load indexed by a slot other than its cursor,
    and the next scaling of that cursor. For loads it suffices to remember
    the nearest index and the first load with a different index. -/
private def needed (p : CheckedProc) : Bool := Id.run do
  let size := p.code.size
  let mut shifted := false
  let mut narrow := false
  let mut index := 0
  let mut load := size
  let mut other := size
  let mut scale : Array Nat := #[]
  for offset in [:size] do
    let pc := size - 1 - offset
    match p.code[pc]? with
    | some (.step (.byteStore _ _ (.reg _) layout) ..) =>
      if layout.bytes < 8 then return true
    | some (.step (.byteLoad _ _ atIndex layout) ..) =>
      if layout.bytes ≤ 4 then narrow := true
      if let .reg i := atIndex then
        if index != i then other := load
        index := i
        load := pc
    | some (.step (.bin .shr ..) ..) => shifted := true
    | some (.step (.bin .mulHi _ (.reg i) (.lit _)) ..)
    | some (.step (.bin .mulHi _ (.lit _) (.reg i)) ..) =>
      if scale.isEmpty then scale := Array.replicate p.decl.slots.length size
      scale := scale.set! i pc
    | some (.step (.cmp .lt (.reg i) _) first finish) =>
      if first == pc+1 && pc+3 < finish then
        let last := finish-1
        if let some (.jump back) := p.code[last]? then
          let table := if index == i then other else load
          if back == pc && (table < last || (scale[i]?.getD size) < last) then return true
    | _ => pure ()
  return shifted && narrow

def analyze (p : CheckedProc) (inspectAll := false) : Plan p := do
  guard (inspectAll || needed p)
  solve p (edges p)

/-- Word bounds for a pass that can use the retained positions of calls.
    All other edges use the ordinary transfer. -/
def heldEdges (writes : String → List Nat → List Nat) (p : CheckedProc) (pc : Nat)
    (facts : Frame) : List (Nat × Frame) :=
  match p.code[pc]? with
  | some (.step (.call name _ args _) yes no) =>
    let next := forget facts (writes name args)
    [(yes,next),(no,next)]
  | _ => edges p pc facts

def retainedBounds (writes : String → List Nat → List Nat) (p : CheckedProc) :=
  (solve p (heldEdges writes p)).map (·.table)

end Vive.Core.StoredWord
