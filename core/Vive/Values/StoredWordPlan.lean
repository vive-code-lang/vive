import Vive.Values.RangeFacts

/-! Propagate unsigned word widths through the checked CFG. A narrow byte
    store can omit its value check when every incoming path proves the fit. -/
namespace Vive.Values.StoredWord

abbrev Widths := Array Nat

def width (n : Nat) := if n = 0 then 0 else n.log2 + 1

def argWidth (facts : Widths) : Arg → Nat
  | .lit k => width k.toNat
  | .reg i => facts[i]?.getD 64

def upper (cmp : Cmp) (literalLeft ok : Bool) (k : Nat) : Nat :=
  match cmp,literalLeft,ok with
  | .eq,_,true | .le,false,true | .lt,true,false => k
  | .lt,false,true | .le,true,false => k-1
  | _,_,_ => 2^64-1

def binWidth (facts : Widths) (fn : Bin) (a b : Arg) : Nat :=
  let x := argWidth facts a
  let y := argWidth facts b
  match fn with
  | .band => min x y
  | .bor | .xor => max x y
  | .add => min 64 (max x y + 1)
  | .mul => min 64 (x + y)
  | .sub => match a with
    | .lit k => if 2^y - 1 ≤ k.toNat then x else 64
    | .reg _ => 64
  | .shl => match b with
    | .lit k => min 64 (x + k.toNat % 64)
    | .reg _ => 64
  | .shr => match b with
    | .lit k => x - k.toNat % 64
    | .reg _ => x
  | .order => 2
  | _ => 64

/-- Compute the changed word once. Unlisted words keep their bounds exactly
    when the instruction's write summary says they survive that edge. -/
def learned (facts : Widths) (op : Op) (ok : Bool) : Option (Nat × Nat) :=
  match op with
  | .cmp cmp (.lit k) (.reg j) => some (j,min (argWidth facts (.reg j)) (width (upper cmp true ok k.toNat)))
  | .cmp cmp (.reg j) (.lit k) => some (j,min (argWidth facts (.reg j)) (width (upper cmp false ok k.toNat)))
  | .set d a => some (d,argWidth facts a)
  | .bin fn d a b => some (d,binWidth facts fn a b)
  | .select _ d _ _ a b => some (d,max (argWidth facts a) (argWidth facts b))
  | _ => none

def transfer (facts : Widths) (op : Op) (ok : Bool) : Widths :=
  let new := learned facts op ok
  let writes := Range.writtenSlots ok op
  facts.mapIdx fun slot prior =>
    let kept := if writes.any (!·.contains slot) then prior else 64
    match new with
    | some (dst,w) => if dst == slot then w else kept
    | none => kept

/-- A counter with an unknown trip count can otherwise increase its width by
    one bit each lap. Round on backedges at the supported field widths. -/
def loopWidth (w : Nat) : Nat :=
  if w ≤ 4 then w else if w ≤ 8 then 8 else if w ≤ 16 then 16 else if w ≤ 24 then 24
  else if w ≤ 32 then 32 else if w ≤ 48 then 48 else max 64 w

def arrival (pc dst : Nat) (facts : Widths) : Widths :=
  if dst ≤ pc then facts.map loopWidth else facts

def edges (p : CheckedProc) (pc : Nat) (facts : Widths) : List (Nat × Widths) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,arrival pc dst facts)]
  | some (.step op yes no) => [(yes,arrival pc yes (transfer facts op true)),(no,arrival pc no (transfer facts op false))]
  | _ => []

def entry (p : CheckedProc) : Widths := Array.replicate p.decl.slots.length 64
def join (left right : Widths) : Widths := left.zipWith max right

structure Certificate (p : CheckedProc) where
  table : Array (Option Widths)
  closed : Optimize.forward p.code.size (entry p) join (edges p) = some table

abbrev Plan (p : CheckedProc) := Option (Certificate p)

def Plan.bits? (plan : Plan p) (pc slot : Nat) : Option Nat :=
  plan.bind fun c => (c.table[pc]?).join.bind (·[slot]?)

def Plan.upper? (plan : Plan p) (pc : Nat) : Arg → Option Nat
  | .lit k => some k.toNat
  | .reg i => (plan.bits? pc i).map fun w => 2^w - 1

def Plan.admits (plan : Plan p) (pc : Nat) (arg : Arg) (layout : ByteLayout) : Bool :=
  match arg with
  | .reg slot => (plan.bits? pc slot).any (· ≤ 8 * layout.bytes)
  | _ => false

def analyze (p : CheckedProc) : Plan p := do
  guard (p.code.any fun instr => match instr with
    | .step (.byteStore _ _ (.reg _) layout) .. => layout.bytes < 8
    | _ => false)
  match closed : Optimize.forward p.code.size (entry p) join (edges p) with
  | some table => return ⟨table,closed⟩
  | none => none

end Vive.Values.StoredWord
