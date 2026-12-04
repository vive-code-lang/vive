-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Storage

/-! The within-buffer helpers evaluate ordered unsigned comparisons
before entering the branch that performs a memory transfer. A
section identifies the exact source, destination and count in bytes. -/
namespace Vive.C.Resources.Transfer

inductive Mode where
  | copy | extend
  deriving Repr,DecidableEq

inductive Variable where
  | first | stop | dest | len | cap
  deriving Repr,DecidableEq

structure Input where
  first : UInt64
  stop : UInt64
  dest : UInt64
  storage : Storage

def Input.get (i : Input) : Variable → UInt64
  | .first => i.first
  | .stop => i.stop
  | .dest => i.dest
  | .len => i.storage.len.toUInt64
  | .cap => i.storage.capacity.toUInt64

inductive Quantity where
  | one (x : Variable)
  | diff (a b : Variable)
  deriving Repr,DecidableEq

def Quantity.eval (i : Input) : Quantity → UInt64
  | .one x => i.get x
  | .diff a b => i.get a - i.get b

structure Body where
  mode : Mode
  comparisons : List (Quantity × Quantity)
  dst : Variable
  src : Variable
  amount : Quantity
  deriving Repr,DecidableEq

def expected : Mode → Body
  | .copy => ⟨.copy,[(.one .first,.one .stop),(.one .stop,.one .len),(.one .dest,.one .len),
      (.diff .stop .first,.diff .len .dest)],.dest,.first,.diff .stop .first⟩
  | .extend => ⟨.extend,[(.one .first,.one .stop),(.one .stop,.one .len),
      (.diff .stop .first,.diff .cap .len)],.len,.first,.diff .stop .first⟩

def Body.accepts (b : Body) (i : Input) :=
  !b.comparisons.any (fun (l,r) => decide (l.eval i > r.eval i))

inductive Intrinsic where
  | memcpy | memmove
  deriving DecidableEq,Repr

structure Section where
  op : Intrinsic
  src : Nat
  dst : Nat
  bytes : Nat
  deriving DecidableEq,Repr

structure Effect where
  len : Nat
  transfer : Option Section
  deriving DecidableEq,Repr

def Body.execute (b : Body) (i : Input) (stride : UInt64) : Option Effect := do
  guard (b.accepts i)
  let n := b.amount.eval i
  let size := i.get .len
  let bytes := fun op => Section.mk op ((i.get b.src)*stride).toNat ((i.get b.dst)*stride).toNat (n*stride).toNat
  match b.mode with
  | .copy =>
    if i.first != i.stop && i.first != i.dest then return ⟨size.toNat,some (bytes .memmove)⟩
    return ⟨size.toNat,none⟩
  | .extend =>
    if n != 0 then return ⟨(size+n).toNat,some (bytes .memcpy)⟩
    return ⟨size.toNat,none⟩

def Input.count (i : Input) := i.stop.toNat-i.first.toNat

def accepts (m : Mode) (i : Input) :=
  i.first.toNat ≤ i.stop.toNat ∧ i.stop.toNat ≤ i.storage.len ∧
    match m with
    | .copy => i.dest.toNat+i.count ≤ i.storage.len
    | .extend => i.storage.len+i.count ≤ i.storage.capacity

instance : Decidable (accepts mode input) := by cases mode <;> unfold accepts <;> infer_instance

def action (mode : Mode) (i : Input) (w : Nat) : Effect :=
  match mode with
  | .copy =>
    if i.first = i.stop ∨ i.first = i.dest then ⟨i.storage.len,none⟩
    else ⟨i.storage.len,some ⟨.memmove,i.first.toNat*w,i.dest.toNat*w,i.count*w⟩⟩
  | .extend =>
    if i.count = 0 then ⟨i.storage.len,none⟩
    else ⟨i.storage.len+i.count,some ⟨.memcpy,i.first.toNat*w,i.storage.len*w,i.count*w⟩⟩

def plan (mode : Mode) (i : Input) (w : Nat) : Option Effect :=
  if accepts mode i then some (action mode i w) else none

end Vive.C.Resources.Transfer
