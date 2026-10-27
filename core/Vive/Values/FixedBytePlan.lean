import Vive.Values.RangeFacts

/-! A comparison against a measured view length can establish a minimum
    extent for later literal byte accesses. Each candidate view has one
    forward analysis, shared by all of its checked offsets and layouts. -/
namespace Vive.Values.FixedBytes

structure Facts where
  minimum : Nat := 0
  measured : List Nat := []
  deriving DecidableEq, Inhabited

def intersect (a b : Facts) : Facts :=
  ⟨min a.minimum b.minimum,a.measured.filter b.measured.contains⟩

def preserve (view : Nat) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  let effect := fun j => (⟨view,j,j⟩ : Range.Rule).effect ok op
  if (effect 0).sameLength then
    ⟨f.minimum,f.measured.filter fun j => (effect j).sameLimit⟩
  else {}

/-- The minimum value of a word on one edge of an unsigned literal comparison. -/
def threshold (cmp : Cmp) (literalLeft ok : Bool) (k : Nat) : Nat :=
  match cmp,literalLeft,ok with
  | .eq,_,true | .le,true,true | .lt,false,false => k
  | .lt,true,true | .le,false,false => k+1
  | _,_,_ => 0

def observe (f : Facts) (slot n : Nat) : Facts :=
  if f.measured.contains slot then {f with minimum := max f.minimum n} else f

def transfer (view : Nat) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  let next := preserve view op ok f
  match op with
  | .len d src =>
    if src == view && d != view then {next with measured := next.measured.insert d} else next
  | .set d (.reg j) =>
    if d != view && f.measured.contains j then {next with measured := next.measured.insert d} else next
  | .cmp cmp (.lit k) (.reg j) => observe next j (threshold cmp true ok k.toNat)
  | .cmp cmp (.reg j) (.lit k) => observe next j (threshold cmp false ok k.toNat)
  | _ => next

def edges (p : CheckedProc) (view pc : Nat) (f : Facts) : List (Nat × Facts) :=
  match p.code[pc]? with
  | some (.jump dst) => [(dst,f)]
  | some (.step op yes no) => [(yes,transfer view op true f),(no,transfer view op false f)]
  | _ => []

structure Certificate (p : CheckedProc) where
  view : Nat
  table : Array (Option Facts)
  closed : Optimize.forward p.code.size {} intersect (edges p view) = some table

def Certificate.admits (c : Certificate p) (pc view stop : Nat) : Bool :=
  view == c.view && (c.table[pc]?).join.any (stop ≤ ·.minimum)

abbrev Plan (p : CheckedProc) := List (Certificate p)

def Plan.admits (plan : Plan p) (pc view stop : Nat) : Bool :=
  plan.any (·.admits pc view stop)

/-- Scan the procedure once before solving. Views without a length measurement
    or a literal access do not produce a dataflow problem. -/
def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut measured : Std.HashSet Nat := {}
  let mut uses : Std.HashMap Nat (List (Nat × Nat)) := {}
  let mut literalTest := false
  for pc in [:p.code.size] do
    match p.code[pc]! with
    | .step (.len _ view) .. => measured := measured.insert view
    | .step (.cmp _ (.reg _) (.lit _)) .. | .step (.cmp _ (.lit _) (.reg _)) .. => literalTest := true
    | .step (.byteLoad _ view (.lit i) layout) .. | .step (.byteStore view (.lit i) _ layout) .. =>
      uses := uses.alter view fun prior => (pc,i.toNat+layout.bytes) :: prior.getD []
    | _ => pure ()
  if !literalTest then return []
  let mut plans := []
  for (view,accesses) in uses.toList do
    if measured.contains view then
      match closed : Optimize.forward p.code.size {} intersect (edges p view) with
      | some table =>
        let c : Certificate p := ⟨view,table,closed⟩
        if accesses.any (fun (pc,stop) => c.admits pc view stop) then plans := c :: plans
      | none => pure ()
  return plans

end Vive.Values.FixedBytes
