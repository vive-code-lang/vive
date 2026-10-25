import Vive.Language
import Vive.SystemViewCheck

namespace Vive.System

inductive Kind where | vacant | word | owner
  deriving DecidableEq, Repr

abbrev Ctx := List Kind
abbrev State := List Row
abbrev Cut := Nat

def Val.kind : Val → Kind
  | .vacant => .vacant
  | .word _ => .word
  | .owner .. => .owner

def shape (x : State) : Ctx := x.map (Val.kind ∘ Row.val)
def banks (x : State) := x.map Row.bank
def initial (n : Nat) : State := (List.range n).map Row.empty

inductive Arg where | lit (v : Word) | reg (i : Nat)
  deriving Repr

inductive Bin where | add | sub | mul | band | bxor | shr | shl
  deriving Repr
inductive Cmp where | eq | lt | le
  deriving Repr

def Bin.eval : Bin → Word → Word → Word
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .band => (· &&& ·)
  | .bxor => (· ^^^ ·)
  | .shr => fun a b => a >>> (b % 64)
  | .shl => fun a b => a <<< (b % 64)

def trailingZeros (v : Word) : Word :=
  if v == 0 then 64 else (v &&& (0 - v)).toNat.log2.toUInt64

def Cmp.eval : Cmp → Word → Word → Bool
  | .eq => (· == ·)
  | .lt => fun a b => decide (a < b)
  | .le => fun a b => decide (a ≤ b)

def getWord? (x : State) (i : Nat) : Option Word := do
  let r ← x[i]?
  match r.val with | .word v => some v | _ => none

def Arg.eval (x : State) : Arg → Option Word
  | .lit v => some v
  | .reg i => getWord? x i

def Arg.typed (t : Ctx) : Arg → Bool
  | .lit _ => true
  | .reg i => t[i]? == some .word

inductive Op where
  | set (dst : Nat) (value : Arg)
  | ctz (dst : Nat) (value : Arg)
  | bin (fn : Bin) (dst : Nat) (a b : Arg)
  | test (cmp : Cmp) (a b : Arg)
  | allocate (dst : Nat) (length : Arg)
  | grow (slot : Nat) (length : Arg)
  | load (dst slot : Nat) (index : Arg)
  | store (slot : Nat) (index value : Arg)
  | copy (dst : Nat) (offset : Arg) (src : Nat) (start count : Arg)
  | move (src dst : Nat)
  | release (slot : Nat)
  | clear (slot : Nat)
  | cleanup
  | save (slot : Nat) (value : Arg)
  | restore (dst slot : Nat)
  | views (slot : Nat) (body : Memory.Program)
  deriving Repr

def writable (t : Ctx) (i : Nat) := t[i]?.any (· != .owner)
def present (t : Ctx) (i : Nat) := t[i]?.isSome

def checkOp (op : Op) (t : Ctx) : Option (Option Ctx × Option Ctx) :=
  let yes (s : Ctx) := (some s, none)
  let both (s : Ctx) := (some s, some t)
  match op with
  | .set d a => if writable t d && a.typed t then some (yes (t.set d .word)) else none
  | .ctz d a => if writable t d && a.typed t then some (yes (t.set d .word)) else none
  | .bin _ d a b => if writable t d && a.typed t && b.typed t then some (yes (t.set d .word)) else none
  | .test _ a b => if a.typed t && b.typed t then some (both t) else none
  | .allocate d n => if t[d]? == some .vacant && n.typed t then some (both (t.set d .owner)) else none
  | .grow s n => if t[s]? == some .owner && n.typed t then some (both t) else none
  | .load d s i => if writable t d && t[s]? == some .owner && i.typed t then some (both (t.set d .word)) else none
  | .store s i a => if t[s]? == some .owner && i.typed t && a.typed t then some (both t) else none
  | .copy d offset s start count =>
    if t[d]? == some .owner && t[s]? == some .owner && offset.typed t && start.typed t && count.typed t
      then some (both t) else none
  | .move s d => do
    let k ← t[s]?
    if k != .vacant && t[d]? == some .vacant then some (yes ((t.set s .vacant).set d k)) else none
  | .release s => if t[s]? == some .owner then some (yes (t.set s .vacant)) else none
  | .clear s => if writable t s then some (yes (t.set s .vacant)) else none
  | .cleanup => some (yes (t.map fun _ => .vacant))
  | .save s a => if present t s && a.typed t then some (yes t) else none
  | .restore d s => if writable t d && present t s then some (both (t.set d .word)) else none
  | .views s p => if t[s]? == some .owner && viewStructuralOK p then some (both t) else none

def putWord (x : State) (i : Nat) (v : Word) := x.modify i fun r => {r with val := .word v}

/-- The raw machine checks runtime representations and actual array bounds. A valid
owner with a bad dynamic index takes the error edge; a bad tag or absent owner faults. -/
def exec (op : Op) (x : State) (env : Bool) : Option (Bool × State) := do
  match op with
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

def divide (n : Nat) (xs : List α) : Option (List α × List α) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

def rules : Language.Rules Ctx Op Cut where
  prim := checkOp
  split := divide
  join _ a b := some (a ++ b)
  fits := (· == ·)

def runtime : Language.Runtime State Op Cut Bool Unit where
  prim op x _ e := (exec op x e).map (fun (b, y) => .next b y ())
  split := divide
  join _ a b := some (a ++ b)

structure Rep (d : List Nat) (t : Ctx) (x : State) : Prop where
  typed : shape x = t
  bankPerm : (banks x).Perm d
  unique : d.Nodup
  accounted : ∀ r ∈ x, Accounted r

/-- Territories consist of bank names. Fresh allocations in either child use
epochs in its own banks. Splitting does not duplicate the issuer of any identity. -/
def Family (_ : Cut) (d left right : List Nat) : Prop := d.Perm (left ++ right) ∧ d.Nodup

def model : Language.Model (List Nat) Ctx State Cut Unit where
  rep d t x _ := Rep d t x
  world _ := True
  family := Family
  acts _ _ _ := True
  tolerates _ _ _ := True

end Vive.System
