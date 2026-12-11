-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Ownership
import Vive.Core.Reference.Provider.Shared.Port

namespace Vive.Core.Reference.Provider.Shared

/-- A typed resident in the bank or at an observed transfer. -/
def Typed (records : List Record) (item : Ty × Value) := stored records (.buf item.1) item.2

def Stock (records : List Record) (b : Bank) : Prop :=
  ∀ key, ∀ x ∈ (b key).contents, Typed records x

inductive Ledger (records : List Record) : Bank → List Posting → Bank → Prop where
  | empty : Ledger records b [] b
  | exchange (move : posting.moves b mid)
      (typed : ∀ key, ∀ x ∈ posting.sentAt key, Typed records x)
      (rest : Ledger records mid later c) : Ledger records b (posting :: later) c

theorem Ledger.append (xs : Ledger records a first b) (ys : Ledger records b last c) :
    Ledger records a (first ++ last) c := by
  induction xs with
  | empty => exact ys
  | exchange move typed _ ih => exact .exchange move typed (ih ys)

def sent (xs : List Posting) (key : UInt64) := xs.flatMap (·.sentAt key)
def received (xs : List Posting) (key : UInt64) := xs.flatMap (·.receivedAt key)

/-- Ordered equality of complete descriptors per resource, stronger
    than equality of counts. It permits disjoint transfers to interleave
    and permits a worker to edit a value before sending it back. -/
theorem Ledger.balanced (log : Ledger records b events c) (key : UInt64) :
    (b key).contents ++ sent events key = received events key ++ (c key).contents := by
  induction log with
  | empty => simp [sent,received]
  | exchange move _ _ ih =>
    unfold sent received at *
    rw [List.flatMap_cons,List.flatMap_cons,← List.append_assoc,Posting.balanced move key,List.append_assoc,ih,List.append_assoc]

theorem Ledger.typed (log : Ledger records b events c) (ready : Stock records b) :
    Stock records c ∧ ∀ key, ∀ x ∈ received events key, Typed records x := by
  have delivered : ∀ key, ∀ x ∈ sent events key, Typed records x := by
    clear ready
    induction log with
    | empty => simp [sent]
    | exchange _ typed _ ih =>
      intro key x member
      rcases List.mem_append.mp member with first|later
      · exact typed key x first
      · exact ih key x later
  have result (key) (x) (member : x ∈ received events key ++ (c key).contents) : Typed records x := by
    rw [← log.balanced key] at member
    exact (List.mem_append.mp member).elim (ready key x) (delivered key x)
  exact ⟨fun k x h => result k x (List.mem_append.mpr (.inr h)),
         fun k x h => result k x (List.mem_append.mpr (.inl h))⟩

/-- Other handles cannot alter an outstanding loan, even across an
    arbitrary number of successful transfers. -/
theorem Ledger.elsewhere (log : Ledger records b events c) (away : key ∉ events.map Posting.key) :
    c key = b key := by
  induction log with
  | empty => rfl
  | exchange move _ _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at away
    rw [ih away.2]
    obtain ⟨_,_,rfl⟩ := move
    simp [install,Ne.symm away.1]

/-- Until an unlock on this handle, a sibling can neither receive
    the same buffer nor close the cell. The type survives the lease. -/
theorem Ledger.next_release {posted : Posting} (log : Ledger records b events c) (held : b key = .held elem)
    (first : events.find? (·.key == key) = some posted) : posted.role = .release ∧ posted.element = elem := by
  induction log with
  | empty => contradiction
  | @exchange mid later after before item move _ _ ih =>
    obtain ⟨cell,step,rfl⟩ := move
    by_cases hit : item.key = key
    · simp [hit] at first
      subst posted
      rw [hit,held] at step
      cases role : item.role <;> cases value : item.sent <;> simp [takeStep,role,value] at step
      exact ⟨rfl,step.1.symm⟩
    · exact ih (by simp [install,hit,held]) (by simpa [hit] using first)

end Vive.Core.Reference.Provider.Shared
