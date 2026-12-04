-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Operations

/-!
# Logical bank counter and live pair descriptors

A descriptor is identified by its dynamic scope. Direct reservations
update the counter independently of the mutex that guards descriptor
claims. Claiming a cleared descriptor returns its installed base.
-/
namespace Vive.C.Service.Runtime.Banking

open Banks (Pair)

structure Store where
  next : UInt64
  pairs : Nat → Pair

def Store.bump (s : Store) (count : Nat) := {s with next := (fetchAdd s.next count).2}

def Store.put (s : Store) (key : Nat) (value : Pair) :=
  {s with pairs := fun i => if key = i then value else s.pairs i}

@[simp] theorem Store.read (s : Store) (k v) : (s.put k v).pairs k = v := by simp [put]
@[simp] theorem Store.outside (s : Store) (v) (ne : k ≠ j) : (s.put k v).pairs j = s.pairs j := by simp [put,ne]
@[simp] theorem Store.next_put (s : Store) (k v) : (s.put k v).next = s.next := rfl
@[simp] theorem Store.read_bump (s : Store) (n k) : (s.bump n).pairs k = s.pairs k := rfl
@[simp] theorem Store.put_bump (s : Store) (n k p) : (s.put k p).bump n = (s.bump n).put k p := rfl

@[simp] theorem Store.current (s : Store) (k) : s.put k (s.pairs k) = s := by
  unfold put
  have eq : (fun i => if k = i then s.pairs k else s.pairs i) = s.pairs := by
    funext i
    split <;> simp_all
  rw [eq]

@[simp] theorem Store.twice (s : Store) (k a b) : (s.put k a).put k b = s.put k b := by
  simp only [put,Store.mk.injEq,true_and]
  funext i
  split <;> simp_all

inductive Event where
  | reserve (lane count : Nat) (first : UInt64)
  | claim (lane key count : Nat) (first : UInt64)
  | reply (lane key : Nat) (first : UInt64)
  deriving DecidableEq, Repr

def Event.count : Event → Nat
  | .reserve _ n _ | .claim _ _ n _ => n
  | .reply .. => 0

def Event.first : Event → UInt64
  | .reserve _ _ v | .claim _ _ _ v | .reply _ _ v => v

def Claim.runAt (code : Claim) (s : Store) (key : Nat) :=
  let r := code.run (s.pairs key) s.next
  (r.value,{s.put key r.pair with next := r.next})

def Issued (code : Claim) (s : Store) (e : Event) (z : Store) : Prop :=
  match e with
  | .reserve _ n value => value = s.next ∧ z = s.bump n
  | .claim _ key n value => n = (s.pairs key).pending ∧ code.runAt s key = (value,z)
  | .reply _ key value => s.pairs key = ⟨0,value⟩ ∧ s = z

theorem active (open_ : (s.pairs k).pending ≠ 0) :
    Claim.standard.runAt s k = (s.next,(s.bump (s.pairs k).pending).put k ⟨0,s.next⟩) := by
  simp [Claim.runAt,standard,Pair.claim,open_,Store.bump,Store.put,fetchAdd]

theorem passive (closed : (s.pairs k).pending = 0) : Claim.standard.runAt s k = ((s.pairs k).first,s) := by
  simp [Claim.runAt,standard,Pair.claim,closed]

theorem cleared {p : Pair} (h : p.pending = 0) : p = ⟨0,p.first⟩ := by
  cases p; cases h; rfl

end Vive.C.Service.Runtime.Banking
