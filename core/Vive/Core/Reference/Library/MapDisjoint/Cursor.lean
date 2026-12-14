-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Restored

/-! The first traversal checks positions without moving a resident.
    The second traversal starts only once every replacement is available. -/
namespace Vive.Core.Reference.Library.MapDisjoint
open Sparse.Occupancy (total)

structure Cursor extends Request where
  i : Nat
  bound : i ≤ batch.keys.size
  saved : Slots

inductive Visit where
  | done | hole | hit
  deriving DecidableEq
inductive Phase where
  | start (same : Bool) | check (v : Visit) | missing | fill (v : Visit)
  deriving DecidableEq
def phases : List Phase :=
  [.start false,.start true,.check .done,.check .hole,.check .hit,.missing,.fill .done,.fill .hole,.fill .hit]
theorem covers (k : Phase) : k ∈ phases := by
  cases k
  case missing => decide
  all_goals rename_i a; cases a <;> decide

namespace Cursor
variable (x : Cursor)
def width := x.batch.keys.size
def more := x.i < x.width
def ticket := (x.batch.ticket x.i).getD ⟨0,0,.word 0⟩
def value := (x.batch.replacement x.i).getD (.word 0)
def original := x.batch.ticket x.i = some x.ticket
def supplied := x.batch.replacement x.i = some x.value
def counts := total x.batch.keys = total x.batch.values
def passed := x.counts ∧ ∀ j < x.i, x.batch.available j
def at_ : Visit → Prop
  | .done => x.i = x.width
  | .hole => x.more ∧ x.batch.ticket x.i = none
  | .hit => x.more ∧ x.original ∧ x.supplied

def matches_ : Phase → Prop
  | .start b => (total x.batch.keys == total x.batch.values)=b
  | .check k => x.passed ∧ x.at_ k
  | .missing => x.passed ∧ x.more ∧ x.original ∧ x.batch.replacement x.i=none
  | .fill k => x.batch.Ready x.i ∧ x.at_ k

def begin_ (r : Request) (s : Slots) : Cursor := ⟨r,0,Nat.zero_le _,s⟩
def next (h : x.more) (s : Slots) : Cursor := ⟨x.toRequest,x.i+1,h,s⟩
def fill (h : x.at_ .hit) (s : Slots) : Cursor :=
  ⟨{x.toRequest with batch := x.batch.install x.i x.ticket x.value, valid := x.valid.install h.2.1},
    x.i+1,by rw [Batch.width];exact h.1,s⟩

theorem index : x.i.toUInt64.toNat = x.i := UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt x.bound x.valid.keysFit)
theorem classify : (∃ v, x.at_ v) ∨ (x.more ∧ x.original ∧ x.batch.replacement x.i=none) := by
  by_cases more : x.more
  · cases a : x.batch.ticket x.i with
    | none => exact .inl ⟨.hole,more,a⟩
    | some t =>
      have hit : x.original := by simp [original,ticket,a]
      cases b : x.batch.replacement x.i with
      | none => exact .inr ⟨more,hit,rfl⟩
      | some v => exact .inl ⟨.hit,more,hit,by simp [supplied,value,b]⟩
  exact .inl ⟨.done,Nat.le_antisymm x.bound (Nat.le_of_not_gt more)⟩

theorem available (v : Visit) (valid : x.at_ v) (h : x.more) : x.batch.available x.i := by
  cases v
  · exact (Nat.ne_of_lt h valid).elim
  · simp [Batch.available,valid.2]
  · simp [Batch.available,show x.batch.replacement x.i=some x.value from valid.2.2]

theorem checked (pass : x.passed) (v : Visit) (valid : x.at_ v) (h : x.more) (s) : (x.next h s).passed :=
  ⟨pass.1,fun j lt => by
    change j < x.i+1 at lt
    by_cases now : j=x.i
    · subst j;exact x.available v valid h
    exact pass.2 j (by omega)⟩

theorem refused (a : x.original) (b : x.batch.replacement x.i=none) : x.batch.aligned=false := by
  cases e:x.batch.aligned
  · rfl
  · obtain ⟨_,got⟩ := Batch.supplied e a
    rw [b] at got;contradiction

theorem ready (s : x.batch.Ready x.i) : ∃ v, x.matches_ (.fill v) := by
  rcases x.classify with ⟨v,h⟩ | ⟨_,a,b⟩
  · exact ⟨v,s,h⟩
  · have := s.aligned;rw [x.refused a b] at this;contradiction
end Cursor

abbrev Group (k : Phase) := {x : Cursor // x.matches_ k}
def start (r : Request) : Sigma Group := ⟨.start _,Cursor.begin_ r #[],rfl⟩
end Vive.Core.Reference.Library.MapDisjoint
