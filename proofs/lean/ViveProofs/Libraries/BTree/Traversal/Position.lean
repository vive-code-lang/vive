-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Tape
import ViveProofs.Libraries.BTree.Handle
import ViveProofs.Libraries.BTree.Model.Position

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

def visit (v : Arena) (r : UInt64) (k : Nat) : Option Nat :=
  if r = 0 then (if k < v.n then some k else none)
  else if k = 0 then none else some (k-1)

def handleAt (v : Arena) (r : UInt64) (k : Nat) := ((visit v r k).map (handle v.toStore)).getD 0

def after (v : Arena) (r : UInt64) (k : Nat) := ((visit v r k).map (past r)).getD k

theorem live {v : Arena} (bound : k ≤ v.n) (selected : visit v r k = some i) : i < v.n ∧ k = at_ r i := by
  by_cases forward : r = 0 <;> simp [visit,at_,forward] at selected ⊢ <;> omega

theorem active {v : Arena} (lt : i < v.n) : visit v r (at_ r i) = some i := by
  by_cases forward : r = 0 <;> simp [visit,at_,forward,lt]

theorem spent {v : Arena} (bound : k ≤ v.n) (selected : visit v r k = none) : k = limit v r := by
  by_cases forward : r = 0 <;> simp [visit,limit,rest,forward] at selected ⊢ <;> omega

theorem after_le {v : Arena} (bound : k ≤ v.n) : after v r k ≤ v.n := by
  cases eq : visit v r k with
  | none => simpa [after,eq]
  | some i =>
    have lt := (live bound eq).1
    rw [after,eq]
    change past r i ≤ v.n
    unfold past
    split <;> omega

theorem handle_ok {v : Arena} (bound : k ≤ v.n) : handleAt v r k < UInt64.size := by
  cases eq : visit v r k with
  | none => simp [handleAt,eq,UInt64.size]
  | some i => simpa [handleAt,eq] using handle_fit v.toStore (live bound eq).1

theorem next_pos {v : Arena} (lt : i < v.n) : after v r (at_ r i) = past r i := by simp [after,active lt]
theorem lookup {v : Arena} (lt : i < v.n) : handleAt v r (at_ r i) = handle v.toStore i := by simp [handleAt,active lt]

@[simp] theorem end_visit (v : Arena) (r : UInt64) : visit v r (limit v r) = none := by
  by_cases f : r = 0 <;> simp [visit,limit,rest,f]

def region (v : Arena) (r : UInt64) (n : Nat) : Region := ⟨v,r,0,n⟩
abbrev Current (v : Arena) (r : UInt64) (t : Tape) (k : Nat) := (region v r t.path.size).Ready t k

structure Prepared (v : Arena) (r : UInt64) (t : Tape) (k : Nat) : Prop where
  bound : k ≤ v.n
  ready : Current v r t (after v r k)

theorem Current.empty {path : Indices} (fit : path.size < UInt64.size) : Current v r ⟨path,0⟩ (limit v r) :=
  ⟨fit,Nat.le_refl _,.empty (Nat.zero_le _)⟩

theorem Current.spent {v : Arena} {t : Tape} (x : Current v r t k) (no : visit v r k = none) : t.used = 0 :=
  x.stack.at_floor.mpr (Traversal.spent x.stack.bound no)

theorem Current.transfer {v : Arena} {a b : Tape} (ready : (region v r a.path.size).Ready b k)
    (same : a.path.Same b.path) : Current v r b k := by
  unfold Current
  rw [same.size]
  exact ready

def Tape.value (s : Tape) := Value.record [.owner s.path.id_ s.path.table,.word s.used.toUInt64]

end Traversal

end ViveProofs.Libraries.BTree
