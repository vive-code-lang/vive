-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Image
import Vive.Core.Reference.Library.WordDeque.Arithmetic
import Vive.Core.Reference.Library.WordDeque.Metrics
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! The public rotation validates the requested count, then changes
    only the head for a full ring or moves the shorter side across
    the vacant interval. No allocation participates. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Rotate
open Adapter

abbrev n (r : Request α) := r.a.toNat
def enabled (r : Request α) := n r ≤ r.deq.len
instance (r : Request α) : Decidable (enabled r) := inferInstanceAs (Decidable (_ ≤ _))
def rest (r : Request α) := r.deq.len - n r
def amount (q : Operation) (r : Request α) (dir : Operation) := if q = dir then n r else rest r
def short (q : Operation) (r : Request α) := amount q r .left ≤ amount q r .right
instance (q : Operation) (r : Request α) : Decidable (short q r) := inferInstanceAs (Decidable (_ ≤ _))

inductive Route where | invalid | skip | full | sparse (side : Operation) (bulk : Bool)
  deriving DecidableEq
def route (q : Operation) (r : Request α) :=
  if ¬enabled r then Route.invalid else if n r = 0 then .skip else if r.deq.cap = r.deq.len then .full
  else .sparse (if short q r then .left else .right) (decide (12 ≤ min (amount q r .left) (amount q r .right)))

variable {q dir : Operation} {r : Request α}

def Holds (q : Operation) (r : Request α) : Route → Prop
  | .invalid => ¬ enabled r
  | .skip => enabled r ∧ n r = 0
  | .full => enabled r ∧ n r ≠ 0 ∧ r.deq.cap = r.deq.len
  | .sparse dir _ => enabled r ∧ n r ≠ 0 ∧ r.deq.len < r.deq.cap ∧ (dir = .left ↔ short q r)

theorem holds (h : route q r = s) : Holds q r s := by
  rw [←h]
  have len := r.valid.bound
  unfold route
  split
  · assumption
  · rename_i ok
    have can : enabled r := Classical.byContradiction ok
    split
    · exact ⟨can,by assumption⟩
    · rename_i nz
      split
      · exact ⟨can,nz,by assumption⟩
      · have space : r.deq.len < r.deq.cap := by omega
        exact ⟨can,nz,space,by split <;> simp_all⟩

theorem chosen (h : route q r = .sparse dir b) :
    min (amount q r .left) (amount q r .right) = amount q r dir := by
  have side := (holds h).2.2.2
  cases dir
  · exact Nat.min_eq_left (side.mp rfl)
  · apply Nat.min_eq_right
    have no : ¬short q r := by intro yes;have := side.mpr yes;contradiction
    unfold short at no; omega

theorem large (h : route q r = .sparse dir b) :
    decide (12 ≤ min (amount q r .left) (amount q r .right)) = b := by
  unfold route at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  exact (Route.sparse.inj h).2

theorem enters (h : route q r = s) : enabled r ↔ s ≠ .invalid := by
  have ok := holds h
  cases s <;> simp [Holds] at ok <;> simp_all

theorem amount_le (h : enabled r) : amount q r dir ≤ r.deq.len := by
  unfold amount; split
  · exact h
  · exact Nat.sub_le ..

def Operation.work (q : Operation) (r : Request α) := match route q r with | .sparse dir _ => amount q r dir | _ => 0
def Operation.result (q : Operation) (r : Request α) := match route q r with
  | .invalid | .skip => r.deq
  | .full => turn .left r.deq (amount q r .left)
  | .sparse dir _ => turn dir r.deq (amount q r dir)

private theorem equivalent (q dir : Operation) (r : Request α) (h : enabled r) :
    (turn dir r.deq (amount q r dir)).items = q.list r.deq.items (n r) := by
  rw [←asList q r.deq.items h]
  change cut r.deq.items (dir.cut r.deq.len (amount q r dir)) = cut _ (q.cut r.deq.len (n r))
  have le := h
  unfold enabled at le
  cases q <;> cases dir <;> simp [Operation.cut,amount,rest,Nat.sub_sub_self le]

theorem Operation.properties (q : Operation) (r : Request α) :
    let v := q.result r
    v.Valid ∧ v.cap = r.deq.cap ∧ v.len = r.deq.len ∧
      (if enabled r then v.items = q.list r.deq.items (n r) else v = r.deq) := by
  dsimp only
  unfold result
  cases t : route q r
  · have no : ¬enabled r := holds t
    exact ⟨r.valid,rfl,rfl,by rw [if_neg no]⟩
  · obtain ⟨h,z⟩ := holds t
    refine ⟨r.valid,rfl,rfl,?_⟩
    rw [if_pos h,z]; cases q <;> simp [Operation.list]
  all_goals
    have h : enabled r := (holds t).1
    rw [if_pos h]
    exact ⟨valid _ r.valid (amount_le h),rfl,length ..,equivalent _ _ r h⟩

theorem Operation.cost (q : Operation) (r : Request α) :
    q.work r = if r.deq.cap = r.deq.len then 0 else min (n r) (rest r) := by
  unfold work route
  by_cases enabled_ : enabled r
  · by_cases zero_ : n r = 0
    · simp [enabled_,zero_]
    by_cases all : r.deq.cap = r.deq.len
    · simp [enabled_,zero_,all]
    · simp only [enabled_,not_true_eq_false,zero_,all,↓reduceIte]
      cases q <;> simp [short,amount] <;> split <;> simp_all <;> omega
  · have no : rest r = 0 := by unfold rest enabled at *; omega
    simp [enabled_,no]

theorem Operation.full (q : Operation) (r : Request α) (h : r.deq.cap = r.deq.len) :
    (q.result r).image.storage = r.deq.image.storage := by
  unfold result
  cases e : route q r
  · rfl
  · rfl
  · exact Rotate.full r.valid h _ (amount_le (holds e).1)
  · have := (holds e).2.2.1; omega

def Operation.spec (q : Operation) (r : Request α) :=
  r.call false .one (some (q.result r).owner) (if enabled r then some 0 else none) r.mem (q.work r)
abbrev Certificate (p : Checked) (proc : CheckedProc) (q : Operation) := ScalarCall false .one (q.spec (α:=UInt64)) p proc

end Rotate

end Vive.Core.Reference.Library.WordDeque
