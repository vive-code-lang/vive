import Vive.Core.IR.Comparison
import Vive.Core.ByteMargins
import Vive.Core.RangeFacts

/-! Transfer and join for the minimum length and remaining extent of a byte view. -/
namespace Vive.Core.FixedBytes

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

def observe (f : Facts) (slot n : Nat) : Facts :=
  let minimum := (f.room.lookup slot).elim f.minimum fun room => max f.minimum (n + room)
  if n == 0 then {f with minimum} else
    {f with minimum, lower := f.lower.write slot (max n ((f.lower.lookup slot).getD 0))}

def assignRoom (f : Facts) (dst k : Nat) : Facts := {f with room := f.room.write dst k}

def transfer (view : Nat) (op : Op) (ok : Bool) (f : Facts) : Facts :=
  let next := preserve view op ok f
  match op with
  | .openWindow d _ _ (.lit n) =>
    if ok && d == view then {minimum := n.toNat} else next
  | .openWindow d _ _ (.reg n) =>
    if ok && d == view && d != n then assignRoom {minimum := (f.lower.lookup n).getD 0} n 0 else next
  | .len d src => if src == view && d != view then assignRoom next d 0 else next
  | .set d (.reg j) =>
    if d == view then next else (f.room.lookup j).elim next fun k => assignRoom next d k
  | .bin .sub d (.reg j) (.lit width) =>
    if d == view || width.toNat > (f.lower.lookup j).getD 0 then next
    else (f.room.lookup j).elim next fun k => assignRoom next d (k + width.toNat)
  | .cmp cmp (.lit k) (.reg j) => observe next j ((cmp.edge ok).flip.lowerBound k.toNat)
  | .cmp cmp (.reg j) (.lit k) => observe next j ((cmp.edge ok).lowerBound k.toNat)
  | _ => next

end Vive.Core.FixedBytes
