import Vive.Values.ByteMargins
import Vive.Values.RangeFacts

/-! Transfer and join for the minimum length and remaining extent of a byte view. -/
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

end Vive.Values.FixedBytes
