import Vive.Values.RangeFacts

/-! Propagate inclusive unsigned bounds through the checked CFG. Both indexed
    reads and narrow stores can use what every incoming path proves. -/
namespace Vive.Values.StoredWord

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

def upper (cmp : Cmp) (literalLeft ok : Bool) (k : Nat) : Nat :=
  match cmp,literalLeft,ok with
  | .eq,_,true | .le,false,true | .lt,true,false => k
  | .lt,false,true | .le,true,false => k-1
  | _,_,_ => wordMax

def binBound (facts : Bounds) (fn : Bin) (a b : Arg) : Nat :=
  let x := argBound facts a
  let y := argBound facts b
  match fn with
  | .band => min x y
  | .bor | .xor => 2^(width (max x y)) - 1
  | .add => min wordMax (x + y)
  | .mul => min wordMax (x * y)
  | .sub => match a with
    | .lit k => if y ≤ k.toNat then x else wordMax
    | .reg _ => wordMax
  | .shl => match b with
    | .lit k => min wordMax (x <<< (k.toNat % 64))
    | .reg _ => wordMax
  | .shr => match b with
    | .lit k => x >>> (k.toNat % 64)
    | .reg _ => x
  | .order => 2
  | _ => wordMax

/-- Compute the changed word once. Unlisted words keep their bounds exactly
    when the instruction's write summary says they survive that edge. -/
def learned (facts : Bounds) (op : Op) (ok : Bool) : Option (Nat × Nat) :=
  match op with
  | .cmp cmp (.lit k) (.reg j) => some (j,min (argBound facts (.reg j)) (upper cmp true ok k.toNat))
  | .cmp cmp (.reg j) (.lit k) => some (j,min (argBound facts (.reg j)) (upper cmp false ok k.toNat))
  | .set d a => some (d,argBound facts a)
  | .bin fn d a b => some (d,binBound facts fn a b)
  | .select _ d _ _ a b => some (d,max (argBound facts a) (argBound facts b))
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
  left.zipWith (fun a b => if a == 0 || b == 0 then 0 else max a b) right

structure Certificate (p : CheckedProc) where
  table : Array (Option Bounds)
  closed : Optimize.forward p.code.size (entry p) join (edges p) = some table

abbrev Plan (p : CheckedProc) := Option (Certificate p)

def Plan.bound? (plan : Plan p) (pc slot : Nat) : Option Nat :=
  plan.bind fun c => (c.table[pc]?).join.bind (fun facts => (facts[slot]?).map decode)

def Plan.upper? (plan : Plan p) (pc : Nat) : Arg → Option Nat
  | .lit k => some k.toNat
  | .reg i => plan.bound? pc i

def Plan.admits (plan : Plan p) (pc : Nat) (arg : Arg) (layout : ByteLayout) : Bool :=
  match arg with
  | .reg slot => (plan.bound? pc slot).any (· ≤ layout.maxValue.toNat)
  | _ => false

private def passesToCall (p : CheckedProc) (next dst : Nat) : Bool :=
  match p.code[next]? with
  | some (.step (.call _ _ actual _) ..) => actual.contains dst
  | _ => false

/-- Expose the upper zero bits of a copied argument at its checked call site. -/
def Plan.narrowsCopy (plan : Plan p) (pc next dst src : Nat) : Bool :=
  passesToCall p next dst && (plan.bound? pc src).any (· < 2^32)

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
  let mut masked := false
  let mut copiedToCall := false
  for pc in [:p.code.size] do
    match p.code[pc]? with
    | some (.step (.byteStore _ _ (.reg _) layout) ..) =>
      if layout.bytes < 8 then return true
    | some (.step (.cmp .lt (.reg counter) _) first finish) =>
      if readsTable p pc counter first finish then return true
    | some (.step (.byteLoad _ _ _ layout) ..) =>
      if layout.bytes ≤ 4 then loaded := true
    | some (.step (.bin .shr ..) ..) => shifted := true
    | some (.step (.bin .band _ (.lit k) _) ..) | some (.step (.bin .band _ _ (.lit k)) ..) =>
      if k.toNat < 2^32 then masked := true
    | some (.step (.set dst (.reg _)) next _) =>
      if passesToCall p next dst then copiedToCall := true
    | _ => pure ()
  return shifted && loaded || copiedToCall && (loaded || masked)

def analyze (p : CheckedProc) : Plan p := do
  guard (needed p)
  match closed : Optimize.forward p.code.size (entry p) join (edges p) with
  | some table => return ⟨table,closed⟩
  | none => none

end Vive.Values.StoredWord
