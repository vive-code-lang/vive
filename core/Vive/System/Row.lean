-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.System.SlotKind

/-! A heap row records the payload in one bank, its allocation history
and the scalar stack used by recursive calls. -/

namespace Vive.System

abbrev Word := UInt64

structure Variant where
  arms : List Nat
  tag : UInt64
  payload : List UInt64
  live : arms[tag.toNat]? = some payload.length
  deriving DecidableEq, Repr

def variant? (arms : List Nat) (tag : UInt64) (payload : List UInt64) : Option Variant :=
  if live : arms[tag.toNat]? = some payload.length then some ⟨arms,tag,payload,live⟩ else none

inductive Val where
  | vacant
  | word (v : Word)
  | variant (v : Variant)
  | owner (epoch : Nat) (cells : Array Word)
  deriving DecidableEq, Repr

def Val.kind : Val → Kind
  | .vacant => .vacant
  | .word _ => .word
  | .owner .. => .owner
  | .variant v => .variant v.arms

def Val.liveEpochs : Val → List Nat
  | .owner e _ => [e]
  | _ => []

structure Row where
  bank : Nat
  next : Nat
  val : Val
  receipts : List Nat
  saved : List Word := []
  deriving DecidableEq, Repr

def Row.empty (bank : Nat) : Row := ⟨bank, 0, .vacant, [], []⟩

def Accounted (r : Row) : Prop :=
  (r.val.liveEpochs ++ r.receipts).Perm (List.range r.next)

/-- Raw allocation overwrites the destination. A source check must rule out
    losing a previous owner. Allocation success is the only outcome here. -/
def Row.alloc? (r : Row) (n : Nat) : Option Row :=
  some { r with next := r.next + 1, val := .owner r.next (Array.replicate n 0) }

def Row.kill (r : Row) : Row :=
  { r with val := .vacant, receipts := r.val.liveEpochs ++ r.receipts, saved := [] }

def Row.close? (r : Row) : Option Row :=
  match r.val with
  | .owner .. => some {r.kill with saved := r.saved}
  | _ => none

/-- Save a scalar for a recursive call. The stack contains no owners. -/
def Row.save (r : Row) (value : Word) : Row := { r with saved := value :: r.saved }

def Row.restore? (r : Row) : Option (Word × Row) :=
  match r.saved with
  | [] => none
  | w :: tail => some (w, {r with saved := tail})

def Row.read? (r : Row) (i : Nat) : Option Word :=
  match r.val with
  | .owner _ cells => cells[i]?
  | _ => none

def Row.write? (r : Row) (i : Nat) (w : Word) : Option Row :=
  match r.val with
  | .owner e cells =>
    if i < cells.size then some { r with val := .owner e (cells.setIfInBounds i w) }
    else none
  | _ => none

/-- Extend one owned region with zero words. Its bank, epoch and existing prefix are unchanged. -/
def Row.grow? (r : Row) (n : Nat) : Option Row :=
  match r.val with
  | .owner e cells => some {r with val := .owner e (cells ++ Array.replicate (n - cells.size) 0)}
  | _ => none

/-- Snapshot the source before writing, including when both slots denote the same owner. -/
def Row.copy? (dst src : Row) (d s n : Nat) : Option Row :=
  match dst.val, src.val with
  | .owner e a, .owner _ b =>
    if d + n ≤ a.size ∧ s + n ≤ b.size then
      some {dst with val := .owner e (a.extract 0 d ++ b.extract s (s+n) ++ a.extract (d+n) a.size)}
    else none
  | _, _ => none

def Row.acquired (r : Row) : List (Nat × Nat) :=
  (List.range r.next).map (Prod.mk r.bank)

def Row.tracked (r : Row) : List (Nat × Nat) :=
  (r.val.liveEpochs ++ r.receipts).map (Prod.mk r.bank)

def Row.terminalIds (r : Row) : List (Nat × Nat) :=
  r.receipts.map (Prod.mk r.bank)

end Vive.System
