-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Body

/-! A successful reserved insertion consumes the incoming item. No
    resident is copied, released, lost or moved outside the allocation. -/
namespace Vive.Core.Reference.Library.Collection.Dense.Insert
open Machine

def insertAt (xs : Array α) (i : Nat) (x : α) :=
  (xs.toList.take i ++ x :: xs.toList.drop i).toArray

theorem last (xs : Array α) (x : α) : insertAt xs xs.size x = xs.push x := by
  simp [insertAt,←Array.length_toList,←Array.push_toList]

private theorem carry (xs : List α) (i : Nat) (hit : i < xs.length) (x : α) :
    (xs.set i x).take (i+1) ++ xs[i] :: (xs.set i x).drop (i+1) = xs.take i ++ x :: xs.drop i := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons w xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have lt : i < xs.length := by simpa using hit
      simpa using congrArg (w :: ·) (ih i lt)

/-- Moving one resident into the carried slot preserves the entire intended sequence. -/
theorem carried {xs : Array α} (hit : i < xs.size) (x : α) :
    insertAt (xs.set i x) (i+1) xs[i] = insertAt xs i x := by
  have eq := carry xs.toList i (by simpa) x
  simp only [insertAt,Array.toList_set]
  rw [←eq];rfl

structure Request where
  cap : Nat
  items : Array Value
  fit : cap < 2^64
  valid : items.size ≤ cap
  index : UInt64
  item : Value
  policy : RunPolicy
  mem : Memory

def slots (cap : Nat) (xs : Array Value) (index : Option UInt64) (item : Option Value) : Slots :=
  match index with
  | none => #[some (.buffer cap xs),item]
  | some i => #[some (.buffer cap xs),word i,item]

def spec (indexed : Bool) (r : Request) : Adapter.Call :=
  let index := if indexed then some r.index else none
  let i := if indexed then r.index.toNat else r.items.size
  let before := slots r.cap r.items index (some r.item)
  if i ≤ r.items.size ∧ r.items.size < r.cap then
    ⟨before,r.mem,r.policy,r.items.size-i,true,slots r.cap (insertAt r.items i r.item) index none,r.mem⟩
  else ⟨before,r.mem,r.policy,0,false,before,r.mem⟩

def pushCode : List Instr := [.step (.put 0 1) 1 2,.ret true,.ret false]

def push? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec false) p q) := do
  let h ← body? q pushCode 0
  return ⟨⟨2,0⟩,fun r => by
    let before := slots r.cap r.items none r.item
    have append_ := put_at (policy:=r.policy) (mem:=r.mem)
      (show liveAt before 0 = .ok (.buffer r.cap r.items) from rfl) (show liveAt before 1 = .ok r.item from rfl)
    by_cases room : r.items.size < r.cap <;>
      simp only [spec,Bool.false_eq_true,↓reduceIte,Nat.le_refl,true_and,room,Adapter.Call.runs,
        Adapter.Cost.bound,Nat.zero_mul,Nat.add_zero,frame,entry_vacant_locals h.down.vacant,last] at *
    · exact ⟨_,(step (h.down.site 0) append_).trans (ret (h.down.site 1)),rfl⟩
    · exact ⟨_,(step (h.down.site 0) append_).trans (ret (h.down.site 2)),rfl⟩⟩
end Vive.Core.Reference.Library.Collection.Dense.Insert
