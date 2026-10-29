import Vive.Values.ByteMargins
import Vive.Values.RangeFacts

/-! A single forward analysis per measured byte view tracks its minimum length
    and how much of it remains after a known word offset. -/
namespace Vive.Values.FixedBytes

structure Facts where
  minimum : Nat := 0
  room : Margins := []
  lower : Margins := []
  deriving DecidableEq, Inhabited

def intersect (a b : Facts) : Facts :=
  ⟨min a.minimum b.minimum,a.room.intersect b.room, a.lower.intersect b.lower⟩

def preserve (view : Nat) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  let effect := fun j => (⟨view,j,j⟩ : Range.Rule).effect ok op
  if (effect 0).sameLength then
    let stable := fun (p : Nat × Nat) => (effect p.1).sameLimit
    ⟨f.minimum,f.room.filter stable,f.lower.filter stable⟩
  else {}

/-- The minimum value of a word on one edge of an unsigned literal comparison. -/
def threshold (cmp : Cmp) (literalLeft ok : Bool) (k : Nat) : Nat :=
  match cmp,literalLeft,ok with
  | .eq,_,true | .le,true,true | .lt,false,false => k
  | .lt,true,true | .le,false,false => k+1
  | .eq,_,false => if k == 0 then 1 else 0
  | _,_,_ => 0

def observe (f : Facts) (slot n : Nat) : Facts :=
  let minimum := (f.room.lookup slot).elim f.minimum fun room => max f.minimum (n + room)
  if n == 0 then {f with minimum} else
    {f with minimum, lower := f.lower.write slot (max n ((f.lower.lookup slot).getD 0))}

def assignRoom (f : Facts) (dst k : Nat) : Facts := {f with room := f.room.write dst k}

def transfer (view : Nat) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  let next := preserve view op ok f
  match op with
  | .len d src => if src == view && d != view then assignRoom next d 0 else next
  | .set d (.reg j) =>
    if d == view then next else (f.room.lookup j).elim next fun k => assignRoom next d k
  | .bin .sub d (.reg j) (.lit width) =>
    if d == view || width.toNat > (f.lower.lookup j).getD 0 then next
    else (f.room.lookup j).elim next fun k => assignRoom next d (k + width.toNat)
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

def Certificate.admitsIndex (c : Certificate p) (pc view i width : Nat) : Bool :=
  view == c.view && (c.table[pc]?).join.any fun f => (f.room.lookup i).any (width ≤ ·)

abbrev Plan (p : CheckedProc) := List (Certificate p)

def Plan.admits (plan : Plan p) (pc view stop : Nat) : Bool :=
  plan.any (·.admits pc view stop)

def Plan.admitsIndex (plan : Plan p) (pc view i width : Nat) : Bool :=
  plan.any (·.admitsIndex pc view i width)

/-- Only subtracting a literal can establish a positive margin for a register.
    Ordinary fixed offsets use the same table. -/
def analyze (p : CheckedProc) : Plan p := Id.run do
  let mut measured : Std.HashSet Nat := {}
  let mut uses : Std.HashMap Nat (List (Nat × Arg × Nat)) := {}
  let mut literalTest := false
  let mut subtract := false
  let mut possible : Std.HashSet Nat := {}
  for pc in [:p.code.size] do
    match p.code[pc]! with
    | .step (.len _ view) .. => measured := measured.insert view
    | .step (.cmp _ (.reg _) (.lit _)) .. | .step (.cmp _ (.lit _) (.reg _)) .. => literalTest := true
    | .step (.bin .sub d (.reg _) (.lit k)) .. =>
      possible := possible.insert d
      if k != 0 then subtract := true
    | .step (.set d (.reg _)) .. => possible := possible.insert d
    | .step (.byteLoad _ view i layout) .. | .step (.byteStore view i _ layout) .. =>
      uses := uses.alter view fun prior => (pc,i,layout.bytes) :: prior.getD []
    | _ => pure ()
  if !literalTest then return []
  let mut plans := []
  for (view,accesses) in uses.toList do
    let canBenefit := accesses.any fun (_,i,_) => match i with
      | .lit _ => true
      | .reg j => subtract && possible.contains j
    if measured.contains view && canBenefit then
      match closed : Optimize.forward p.code.size {} intersect (edges p view) with
      | some table =>
        let c : Certificate p := ⟨view,table,closed⟩
        let used := accesses.any fun (pc,i,width) => match i with
          | .lit k => c.admits pc view (k.toNat+width)
          | .reg j => c.admitsIndex pc view j width
        if used then plans := c :: plans
      | none => pure ()
  return plans

end Vive.Values.FixedBytes
