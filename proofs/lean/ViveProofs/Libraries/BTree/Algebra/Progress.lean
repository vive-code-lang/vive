-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Ranks
import ViveProofs.Libraries.BTree.Relations.Cost

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

def Kind.number : Kind → UInt64
  | .union => 0
  | .intersection => 1
  | .difference => 2
  | .symmetric => 3

inductive Origin where | left (i : Nat) | right (j : Nat)
  deriving DecidableEq

def Origin.key (t : Trees) : Origin → Value
  | .left i => t.a.key i
  | .right j => t.b.key j

def Origin.real (t : Trees) : Origin → Prop
  | .left i => t.leftIn i
  | .right j => t.rightIn j

def output (t : Trees) (o : Option Origin) := o.map (Value.reference ∘ Origin.key t)

structure Limits where
  lo : Nat
  hi : Nat

def count (yes : Bool) := if yes then 1 else 0

structure Weight (x y : Limits) (yes : Bool) : Prop where
  lo : x.lo ≤ y.lo + count yes
  hi : y.hi + count yes ≤ x.hi

theorem Weight.trans (a : Weight x y false) (b : Weight y z k) : Weight x z k := by
  obtain ⟨h,j⟩ := a
  change x.lo ≤ y.lo at h
  change y.hi ≤ x.hi at j
  exact ⟨Nat.le_trans h b.lo,Nat.le_trans b.hi j⟩

structure Report where
  members : Keys
  bounds : Limits

def settled : Report := ⟨nil,0,0⟩

/-- The semantic effect of one public call. A successful call selects
    an original resident at the least outstanding key, removes exactly
    that equivalence class and accounts for it in the size bounds.
    Refusal means the outstanding set was already empty. -/
def Effect (t : Trees) (src dst : Report) : Option Origin → Prop
  | none => src.members = nil ∧ src.bounds.lo = 0
  | some x => x.real t ∧ Visit t.a.order (x.key t) true src.members dst.members ∧ Weight src.bounds dst.bounds true

theorem Effect.skip (same : x.members = y.members) (less : Weight x.bounds y.bounds false)
    (step : Effect t y z out) : Effect t x z out := by
  cases out with
  | none =>
    have h : x.bounds.lo ≤ y.bounds.lo := less.lo
    exact ⟨same.trans step.1,Nat.eq_zero_of_le_zero (by simpa [step.2] using h)⟩
  | some i => exact ⟨step.1,by rw [same];exact step.2.1,less.trans step.2.2⟩

def Kind.bounds (k : Kind) (n m : Nat) : Limits := match k with
  | .union => ⟨max n m,n+m⟩
  | .intersection => ⟨0,min n m⟩
  | .difference => ⟨n-m,n⟩
  | .symmetric => ⟨0,n+m⟩

def pending (t : Trees) (k : Kind) (i j : Nat) : Report := ⟨combines t k i j,k.bounds (count_ t.a i) (count_ t.b j)⟩

/-- Bound changes count emitted items, including silent cancellations
    of equal heads in symmetric difference. -/
theorem Kind.left (k : Kind) (lo : i < t.a.n) :
    Weight (pending t k i j).bounds (pending t k (i+1) j).bounds (k.admit true false) := by
  cases k <;> constructor <;> simp [pending,bounds,admit,count,count_] <;> omega

theorem Kind.right (k : Kind) (hi : j < t.b.n) :
    Weight (pending t k i j).bounds (pending t k i (j+1)).bounds (k.admit false true) := by
  cases k <;> constructor <;> simp [pending,bounds,admit,count,count_] <;> omega

theorem Kind.both (k : Kind) (lo : i < t.a.n) (hi : j < t.b.n) :
    Weight (pending t k i j).bounds (pending t k (i+1) (j+1)).bounds (k.admit true true) := by
  cases k <;> constructor <;> simp [pending,bounds,admit,count,count_] <;> omega

def search (t : Trees) (w : Bool) (i : Nat) : Report := ⟨seeking t w i,0,count_ t.a i⟩

theorem search_spend {t : Trees} (lt : i < t.a.n) : Weight (search t w i).bounds (search t w (i+1)).bounds show_ := by
  cases show_ <;> constructor <;> simp [search,count,count_] <;> omega

end Algebra

end ViveProofs.Libraries.BTree
