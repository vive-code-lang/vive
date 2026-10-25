import Colang.QueuePool

/-! A runtime-sized collection of independently addressed FIFOs. A pool owner
can grow it in its own task, split transmit and receive ends, and temporarily
lend a transmit end to two scoped producers. Weak keys carry no authority.
Every data operation checks the key against the concrete pool.
-/
namespace Colang.Channels

open Channel (Rights Side Queue)
open Language (Effect)

inductive Ty where
  | owned (ends : Rights)
  | borrowedTx
  deriving Repr, DecidableEq

def Ty.rights : Ty → Rights | .owned r => r | .borrowedTx => .sender
def Ty.borrowed : Ty → Bool | .owned _ => false | .borrowedTx => true

structure Domain where
  rights : Rights
  borrowed : Bool := false
  deriving Repr, DecidableEq

inductive Cut where
  | ends (mask : Rights)
  | shareTx | reborrowTx
  deriving Repr, DecidableEq

structure Local where
  channel : Channel.Local
  key : Option Key := none
  absent : Bool := false
  word : UInt64 := 0
  deriving Repr, DecidableEq

def start : Local := {channel := Channel.start}

structure Event where
  count : Nat := 0
  index : Nat := 0
  word : UInt64 := 0
  ioOK : Bool := true
  deriving Repr, DecidableEq

inductive Op where
  | grow | renew | inputWord
  | select (slot : Option Nat)
  | use (key : Key)
  | send (blocking : Bool)
  | recv (blocking : Bool)
  | missing
  | close (side : Side)
  deriving Repr, DecidableEq

abbrev Arms := Option Ty × Option Ty
def yes (t : Ty) : Option Arms := some (some t, none)
def either (t : Ty) : Option Arms := some (some t, some t)

def checkOp : Op → Ty → Option Arms
  | .grow, t | .renew, t => if t = .owned .both then yes t else none
  | .select _, t | .use _, t | .inputWord, t => yes t
  | .missing, t => either t
  | .send _, t => if t.rights.tx then either t else none
  | .recv _, t => if t.rights.rx then either t else none
  | .close s, .owned r => if r.has s then yes (.owned (r.drop s)) else none
  | .close _, .borrowedTx => none

def rules : Language.Rules Ty Op Cut where
  prim := checkOp
  fits := (· == ·)
  split
    | .ends mask, .owned r => some (.owned (r.left mask), .owned (r.right mask))
    | .shareTx, .owned r => if r = .sender then some (.borrowedTx,.borrowedTx) else none
    | .reborrowTx, .borrowedTx => some (.borrowedTx,.borrowedTx)
    | _, _ => none
  join
    | .ends _, .owned l, .owned r => some (.owned (l.union r))
    | .shareTx, .borrowedTx, .borrowedTx => some (.owned .sender)
    | .reborrowTx, .borrowedTx, .borrowedTx => some .borrowedTx
    | _, _, _ => none

def selected (x : Local) (p : Pool) : Option (Nat × Queue) := do
  let key ← x.key
  let i ← p.resolve key
  return (i, ← p.queues[i]?)

def atQueue (capacity : Nat) (op : Channel.Op) (x : Local) (p : Pool) (e : Event) :
    Option (Effect Local Pool) := match selected x p with
  | none => some (.next false {x with absent := true} p)
  | some (i,q) => (Channel.raw capacity op x.channel q e.ioOK).map fun
    | .wait => .wait
    | .next b y v => .next b {x with channel := y, absent := false} (p.install i v)

def raw (capacity : Nat) : Op → Local → Pool → Event → Option (Effect Local Pool)
  | .grow, x, p, e => some (.next true x (p.grow e.count))
  | .renew, x, p, e => some (.next true x (p.renew e.count))
  | .select slot, x, p, e => some (.next true {x with key := some (p.key (slot.getD e.index))} p)
  | .use key, x, p, _ => some (.next true {x with key := some key} p)
  | .inputWord, x, p, e => some (.next true {x with word := e.word} p)
  | .missing, x, p, _ => some (.next x.absent x p)
  | .send block, x, p, e => atQueue capacity (.send block (.word x.word)) x p e
  | .recv block, x, p, e => atQueue capacity (.recv block .word) x p e
  | .close side, x, p, _ =>
    if x.channel.owned.has side && p.ends.has side then
      some (.next true {x with channel := {x.channel with owned := x.channel.owned.drop side, status := .ok}}
        (p.close side))
    else none

def runtime (capacity : Nat) : Language.Runtime Local Op Cut Event Pool where
  prim := raw capacity
  split
    | .ends mask, x =>
      some ({x with channel := {x.channel with owned := x.channel.owned.left mask}},
            {x with channel := {x.channel with owned := x.channel.owned.right mask}})
    | .shareTx, x | .reborrowTx, x => some (x,x)
  join
    | .ends _, x, y => some {y with channel := {y.channel with owned := x.channel.owned.union y.channel.owned}}
    | .shareTx, _, y | .reborrowTx, _, y => some y

def shell (p : Pool) : Queue := {ends := p.ends}

def Fits (d : Domain) (t : Ty) (x : Local) (p : Pool) : Prop :=
  d.borrowed = t.borrowed ∧ Channel.Fits .word d.rights t.rights x.channel (shell p)

def Family : Cut → Domain → Domain → Domain → Prop
  | .ends mask, d, l, r =>
    d.borrowed = false ∧ l = ⟨d.rights.left mask, false⟩ ∧ r = ⟨d.rights.right mask, false⟩
  | .shareTx, d, l, r =>
    d.borrowed = false ∧ d.rights.tx = true ∧ l = {d with borrowed := true} ∧ r = l
  | .reborrowTx, d, l, r => d.borrowed = true ∧ d.rights.tx = true ∧ l = d ∧ r = d

def closeRights (d : Domain) : Rights := if d.borrowed then {} else d.rights

def Acts (d : Domain) (p q : Pool) : Prop := Channel.Acts (closeRights d) (shell p) (shell q)
def Tolerates (d : Domain) (p q : Pool) : Prop := Channel.Tolerates d.rights (shell p) (shell q)

def model (capacity origin : Nat) : Language.Model Domain Ty Local Cut Pool where
  rep := Fits
  world p := Valid .word capacity p ∧ p.origin = origin
  family := Family
  acts := Acts
  tolerates := Tolerates

abbrev PrimitiveLaw (capacity origin : Nat) :=
  ∀ {op t outs d x p e}, rules.prim op t = some outs → Fits d t x p →
    (model capacity origin).world p → (runtime capacity).prim op x p e = some .wait ∨
    ∃ b y q u, (runtime capacity).prim op x p e = some (.next b y q) ∧
      Language.pick outs b = some u ∧ Fits d u y q ∧ (model capacity origin).world q ∧ Acts d p q

end Colang.Channels
