import Vive.Values.RangeFacts

/-! Track upper bounds from unsigned comparisons and bitmasks until the word
    changes. A join keeps the larger of its incoming bounds. -/
namespace Vive.Values.StoredWord

def top : Nat := 2^64

def upper (cmp : Cmp) (literalLeft ok : Bool) (k : Nat) : Nat :=
  match cmp,literalLeft,ok with
  | .eq,_,true | .le,false,true | .lt,true,false => k
  | .lt,false,true | .le,true,false => k-1
  | _,_,_ => top

def preserve (slot : Nat) (op : Op) (ok : Bool) (cap : Nat) :=
  if ((⟨slot,slot,slot⟩ : Range.Rule).effect ok op).sameLimit then cap else top

def argUpper : Arg → Nat
  | .lit k => k.toNat
  | .reg _ => top

/-- An AND result cannot exceed either operand. -/
def maskUpper (a b : Arg) := min (argUpper a) (argUpper b)

def transfer (slot : Nat) (op : Op) (ok : Bool) (cap : Nat) : Nat :=
  let kept := preserve slot op ok cap
  match op with
  | .cmp cmp (.lit k) (.reg j) => if j == slot then min kept (upper cmp true ok k.toNat) else kept
  | .cmp cmp (.reg j) (.lit k) => if j == slot then min kept (upper cmp false ok k.toNat) else kept
  | .bin .band j a b => if j == slot then min kept (maskUpper a b) else kept
  | _ => kept

def edges (p : CheckedProc) (slot pc cap : Nat) : List (Nat × Nat) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,cap)]
  | some (.step op yes no) => [(yes,transfer slot op true cap),(no,transfer slot op false cap)]
  | _ => []

structure Certificate (p : CheckedProc) where
  slot : Nat
  table : Array (Option Nat)
  closed : Optimize.forward p.code.size top max (edges p slot) = some table

def Certificate.admits (c : Certificate p) (pc slot : Nat) (layout : ByteLayout) : Bool :=
  slot == c.slot && (c.table[pc]?).join.any (· ≤ layout.maxValue.toNat)

abbrev Plan (p : CheckedProc) := List (Certificate p)

def Plan.admits (plan : Plan p) (pc : Nat) (arg : Arg) (layout : ByteLayout) : Bool :=
  match arg with
  | .reg slot => plan.any (·.admits pc slot layout)
  | .lit _ => false

/-- Solve only for narrow stores whose word has a literal comparison or mask.
    One table covers all the word's uses and field layouts. -/
def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut bounded : Std.HashSet Nat := {}
  let mut stores : Std.HashMap Nat (List (Nat × ByteLayout)) := {}
  for pc in [:p.code.size] do
    match p.code[pc]! with
    | .step (.cmp _ (.reg j) (.lit _)) .. | .step (.cmp _ (.lit _) (.reg j)) .. =>
      bounded := bounded.insert j
    | .step (.bin .band j a b) .. =>
      if maskUpper a b < top then bounded := bounded.insert j
    | .step (.byteStore _ _ (.reg j) layout) .. =>
      if layout.bytes < 8 then stores := stores.alter j fun prior => (pc,layout) :: prior.getD []
    | _ => pure ()
  let mut plan := []
  for (slot,sites) in stores.toList do
    if bounded.contains slot then
      match closed : Optimize.forward p.code.size top max (edges p slot) with
      | some table =>
        let c : Certificate p := ⟨slot,table,closed⟩
        if sites.any (fun (pc,layout) => c.admits pc slot layout) then plan := c :: plan
      | none => pure ()
  return plan

end Vive.Values.StoredWord
