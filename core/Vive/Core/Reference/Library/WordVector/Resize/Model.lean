-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordVector.Capacity.Model
import Vive.Core.Reference.Library.WordVector.Cursor.Buffer

/-! Resize retains a prefix or appends copies of a word. Only growth
    requests capacity, through the same policy as public reserve. -/
namespace Vive.Core.Reference.Library.WordVector

namespace Resize
open Adapter

def target (r : Request) := r.a.toNat
def count (r : Request) := target r-r.vec.len
def copies (r : Request) := List.replicate (count r) r.b
def ask (r : Request) := {r with a := (count r).toUInt64}
def allot (r : Request) := Capacity.Operation.reserve.result (ask r)
def extended (r : Request) := (allot r).vec.extend (copies r)
def shorter (r : Request) := r.vec.front (target r)

inductive Change where | same | truncate | denied | grow
  deriving DecidableEq

def classify (r : Request) :=
  if r.vec.len < target r then if (allot r).ok then Change.grow else .denied
  else if r.vec.len = target r then .same else .truncate
def outcome (r : Request) : Change → Capacity.Outcome
  | .same => Capacity.stay r true
  | .truncate => ⟨true,shorter r,r.mem⟩
  | .denied => ⟨false,(allot r).vec,(allot r).mem⟩
  | .grow => ⟨true,extended r,(allot r).mem⟩
def result (r : Request) := outcome r (classify r)
def work (r : Request) := if r.vec.len < target r then count r else r.vec.len-target r

def spec (r : Request) :=
  let o := result r
  r.call .two (some o.vec) o.ok 0 o.mem (work r)
abbrev Certificate (p : Checked) (proc : CheckedProc) := Mutation .two spec p proc

theorem same (r : Request) : (allot r).vec.items = r.vec.items := (Capacity.Operation.reserve.preserves (ask r)).items
theorem valid (r : Request) : (allot r).vec.Valid := (Capacity.Operation.reserve.preserves (ask r)).valid
theorem size (r : Request) : (allot r).vec.len = r.vec.len := congrArg Array.size (same r)
theorem enough (h : (allot r).ok) : r.vec.len + count r ≤ (allot r).vec.cap := by
  have bound := r.a.toNat_lt
  have fits : count r < 2^64 := by unfold count target; omega
  have room : Capacity.required (ask r) ≤ (allot r).vec.cap := Capacity.reserved h
  simpa [Capacity.required,ask,UInt64.toNat_ofNat_of_lt' fits] using room

theorem refused (r : Request) (no : (result r).ok = false) :
    (result r).vec = r.vec ∧ (result r).mem.held = r.mem.held ∧ r.vec.len < target r := by
  unfold result classify at *
  split
  · rename_i grow
    split
    · rename_i ok; simp [grow,ok,outcome] at no
    · rename_i bad
      have h : (allot r).ok = false := Bool.eq_false_iff.mpr bad
      obtain ⟨v,m⟩ := (Capacity.Operation.reserve.preserves (ask r)).refusal h
      exact ⟨v,m,grow⟩
  · rename_i short; simp [short] at no
    split at no <;> contradiction

theorem shrunk (r : Request) (lt : target r ≤ r.vec.len) :
    result r = ⟨true,shorter r,r.mem⟩ := by
  unfold result classify
  rw [if_neg (Nat.not_lt.mpr lt)]
  split
  · rename_i eq
    rw [shorter,Buffer.front_large (Nat.le_of_eq eq)]
    rfl
  · rfl

theorem resized (r : Request) (ok : (result r).ok) :
    let v := (result r).vec
    v.Valid ∧ v.len = target r ∧ v.items.toList = r.vec.items.toList.take (target r) ++ copies r := by
  by_cases grow : r.vec.len < target r
  · have yes : (allot r).ok := by by_cases h : (allot r).ok <;> simp_all [result,classify,outcome]
    simp only [result,classify,grow,yes,↓reduceIte,outcome,extended]
    have cap := enough yes
    have all : r.vec.items.toList.length ≤ target r := Nat.le_of_lt grow
    exact ⟨(valid r).extend _ (by simpa [size,copies] using cap),
      by simp [size,copies,count]; omega,by rw [Buffer.extend_items,same,List.take_of_length_le all]⟩
  · have le : target r ≤ r.vec.len := Nat.le_of_not_gt grow
    rw [shrunk r le]
    exact ⟨r.valid.front _,by simp [shorter,Nat.min_eq_left le],by simp [shorter,copies,count,Nat.sub_eq_zero_of_le le]⟩

end Resize

end Vive.Core.Reference.Library.WordVector
