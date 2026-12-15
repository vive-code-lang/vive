import Vive.System.Rules
import Vive.System.ViewRuntime
import Vive.Language.Runtime
import Vive.BitCount

namespace Vive.System

abbrev State := List Row

def shape (x : State) : Ctx := x.map (Val.kind ∘ Row.val)
def banks (x : State) := x.map Row.bank
def initial (n : Nat) : State := (List.range n).map Row.empty

def trailingZeros (v : Word) : Word :=
  BitEnd.low.count v

def getWord? (x : State) (i : Nat) : Option Word := do
  let r ← x[i]?
  match r.val with | .word v => some v | _ => none

def _root_.Vive.Core.IR.Arg.eval (x : State) : Arg → Option Word
  | .lit v => some v
  | .reg i => getWord? x i

def putWord (x : State) (i : Nat) (v : Word) := x.modify i fun r => {r with val := .word v}

def putValue (x : State) (i : Nat) (v : Val) := x.modify i fun r => {r with val := v}

def overwrite (writes : List (Nat × Val)) (x : State) :=
  writes.foldl (fun r (i,v) => putValue r i v) x

def VariantOp.writes (x : State) : VariantOp → Option (Bool × List (Nat × Val))
  | .inject dst arms tag ids => do
    let val ← variant? arms tag (← ids.mapM (getWord? x))
    return (true,ids.map (·,.vacant) ++ [(dst,.variant val)])
  | .openArm src tag ids => do
    let .variant v := (← x[src]?).val | none
    if v.tag.toNat != tag then return (false,[])
    guard (ids.length == v.payload.length)
    return (true,(src,.vacant)::ids.zip (v.payload.map .word))
  | .copy i d => do return (true,[(d,(← x[i]?).val)])
  | .clear ids => some (true,ids.map (·,.vacant))

def VariantOp.exec (x : State) (v : VariantOp) : Option (Bool × State) :=
  (v.writes x).map fun (b,updates) => (b,overwrite updates x)

/-- The raw machine checks runtime representations and actual array bounds. A valid
owner with a bad dynamic index takes the error edge; a bad tag or absent owner faults. -/
def exec (op : Op) (x : State) (env : Bool) : Option (Bool × State) := do
  match op with
  | .variant v => v.exec x
  | .set d a =>
    let _ ← x[d]?
    return (true, putWord x d (← a.eval x))
  | .ctz d a =>
    let _ ← x[d]?
    return (true, putWord x d (trailingZeros (← a.eval x)))
  | .bin f d a b =>
    let _ ← x[d]?
    return (true, putWord x d (f.eval (← a.eval x) (← b.eval x)))
  | .test c a b => return (c.eval (← a.eval x) (← b.eval x), x)
  | .allocate d n =>
    let len ← n.eval x
    let r ← x[d]?
    if env then return (true, x.set d (← r.alloc? len.toNat)) else return (false, x)
  | .grow s n =>
    let len ← n.eval x
    let r ← x[s]?
    if r.val.kind != .owner then none
    else if env then return (true, x.set s (← r.grow? len.toNat)) else return (false, x)
  | .load d s i =>
    let idx ← i.eval x
    let r ← x[s]?
    if r.val.kind != .owner then none
    else match r.read? idx.toNat with
      | some v => return (true, putWord x d v)
      | none => return (false, x)
  | .store s i a =>
    let idx ← i.eval x
    let v ← a.eval x
    let r ← x[s]?
    if r.val.kind != .owner then none
    else match r.write? idx.toNat v with
      | some out => return (true, x.set s out)
      | none => return (false, x)
  | .copy d offset s start count =>
    let dst ← x[d]?
    let src ← x[s]?
    let di ← offset.eval x
    let si ← start.eval x
    let n ← count.eval x
    if dst.val.kind != .owner || src.val.kind != .owner then none
    else match dst.copy? src di.toNat si.toNat n.toNat with
      | some out => return (true, x.set d out)
      | none => return (false, x)
  | .move s d =>
    let src ← x[s]?
    let dst ← x[d]?
    return (true, (x.set s {dst with val := .vacant}).set d src)
  | .release s =>
    let r ← x[s]?
    return (true, x.set s (← r.close?))
  | .clear s =>
    let r ← x[s]?
    return (true, x.set s {r with val := .vacant})
  | .cleanup => return (true, x.map Row.kill)
  | .save s a =>
    let r ← x[s]?
    return (true, x.set s (r.save (← a.eval x)))
  | .restore d s =>
    let r ← x[s]?
    match r.restore? with
    | none => return (false, x)
    | some (v, out) => return (true, putWord (x.set s out) d v)
  | .views s p =>
    let r ← x[s]?
    if r.val.kind != .owner then none
    else match runView? p r env with
      | some out => return (true, x.set s out)
      | none => return (false, x)

def runtime : Language.Runtime State Op Cut Bool Unit where
  prim op x _ e := (exec op x e).map (fun (b, y) => .next b y ())
  split := divide
  join _ a b := some (a ++ b)

structure Rep (d : List Nat) (t : Ctx) (x : State) : Prop where
  typed : shape x = t
  bankPerm : (banks x).Perm d
  unique : d.Nodup
  accounted : ∀ r ∈ x, Accounted r

end Vive.System
