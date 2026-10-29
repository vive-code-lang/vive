-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Reference.Primitive

namespace Vive.Values.MapResidents.Partitions

/-- A proof-model name for one live backing allocation and a physical slot. -/
structure Cell where
  root : Nat
  slot : Nat
  deriving DecidableEq

/-- The outstanding set is logical state. No representation is prescribed for
    source programs or generated code. The cursor may skip empty positions. -/
structure Cursor where
  next : Nat
  stop : Nat
  held : List Nat

def Valid (s : Cursor) : Prop :=
  s.next ≤ s.stop ∧ s.held.Nodup ∧ ∀ i ∈ s.held, i < s.next

inductive Event where
  | issue (cell : Cell)
  | settle (cell : Cell)

inductive Step (root : Nat) : Cursor → Event → Cursor → Prop where
  | issue (start : s.next ≤ i) (inside : i < s.stop) :
      Step root s (.issue ⟨root,i⟩) {s with next := i+1, held := i :: s.held}
  | settle (live : i ∈ s.held) :
      Step root s (.settle ⟨root,i⟩) {s with held := s.held.erase i}

/-- The existing slots.find reference primitive supplies the concrete index.
    An arbitrary nonempty search may skip holes but cannot return to a
    previously issued position. Its conversion to a machine word is exact. -/
theorem issue_from_find (s : Cursor) (cells : Array (Option Reference.Value))
    (limit : UInt64) (extent : s.stop = limit.toNat)
    (found : IndexedBuffer.findOccupied cells s.next s.stop ≠ s.stop) :
    let i := IndexedBuffer.findOccupied cells s.next s.stop
    i.toUInt64.toNat = i ∧ cells[i]?.join.isSome = true ∧
      Step root s (.issue ⟨root,i⟩) {s with next := i+1, held := i :: s.held} := by
  obtain ⟨lo,hi,resident⟩ := (IndexedBuffer.findOccupied_spec cells s.next s.stop).1.resolve_left found
  have inside := Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)
  have fits : IndexedBuffer.findOccupied cells s.next s.stop < 2^64 := by
    have := UInt64.toNat_lt limit
    omega
  exact ⟨by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt fits], resident, .issue lo inside⟩

theorem Step.valid (step : Step root s event t) (valid : Valid s) : Valid t := by
  obtain ⟨extent, distinct, earlier⟩ := valid
  cases step with
  | issue start inside =>
    dsimp only [Valid]
    refine ⟨by omega, List.nodup_cons.mpr ⟨?_,distinct⟩,?_⟩
    · intro old
      have := earlier _ old
      omega
    · intro j present
      rcases List.mem_cons.mp present with rfl | prior
      · omega
      · have := earlier _ prior; omega
  | settle live =>
    exact ⟨extent, distinct.erase _, fun _ member => earlier _ (List.mem_of_mem_erase member)⟩

theorem Step.monotone (step : Step root s event t) : s.next ≤ t.next := by
  cases step with
  | issue lo hi => change _ ≤ _+1; omega
  | settle _ => exact Nat.le_refl _

inductive Steps (root : Nat) : Cursor → Cursor → Prop where
  | nil : Steps root s s
  | cons (one : Step root s e t) (rest : Steps root t u) : Steps root s u

theorem Steps.monotone (steps : Steps root s t) : s.next ≤ t.next := by
  induction steps with
  | nil => exact Nat.le_refl _
  | cons one _ ih => exact Nat.le_trans one.monotone ih

/-- Two successful issues in the same session identify different physical
    slots, regardless of how many other entries are issued or returned. -/
theorem distinct_issues (first : Step root s (.issue a) t) (between : Steps root t u)
    (second : Step root u (.issue b) v) : a.root = root ∧ b.root = root ∧ a.slot < b.slot := by
  cases first with
  | issue start inside =>
    have progressed := between.monotone
    cases second with
    | issue low high =>
      refine ⟨rfl,rfl,?_⟩
      simp only at progressed ⊢
      omega

theorem cannot_settle_other_root (other : cell.root ≠ root) : ¬Step root s (.settle cell) t := by
  intro step
  cases step
  exact other rfl

theorem cannot_settle_absent (absent : cell.slot ∉ s.held) : ¬Step root s (.settle cell) t := by
  intro step
  cases step with | settle live => exact absent live

/-- Applied to the real indexed-storage cell representation, simultaneous
    completed replacements can commit in either order. -/
theorem issued_writes_commute (first : Step root s (.issue a) t) (between : Steps root t u)
    (second : Step root u (.issue b) v) (cells : Array (Option Reference.Value))
    (x y : Reference.Value) :
    (cells.set! a.slot (some x)).set! b.slot (some y) =
      (cells.set! b.slot (some y)).set! a.slot (some x) := by
  exact Array.setIfInBounds_comm _ _ (Nat.ne_of_lt (distinct_issues first between second).2.2)

def CanReturn (s : Cursor) : Prop := s.held = []

theorem outstanding_prevents_return (outstanding : i ∈ s.held) : ¬CanReturn s := by
  intro empty
  rw [show s.held = [] from empty] at outstanding
  exact List.not_mem_nil outstanding

/-- A sparse table can yield two cells together. Returning the first does not
    invalidate the second, and settling both allows an early cursor close. -/
theorem two_at_once (root : Nat) :
    Step root ⟨0,8,[]⟩ (.issue ⟨root,2⟩) ⟨3,8,[2]⟩ ∧
    Step root ⟨3,8,[2]⟩ (.issue ⟨root,5⟩) ⟨6,8,[5,2]⟩ ∧
    Step root ⟨6,8,[5,2]⟩ (.settle ⟨root,2⟩) ⟨6,8,[5]⟩ ∧
    Step root ⟨6,8,[5]⟩ (.settle ⟨root,5⟩) ⟨6,8,[]⟩ ∧ CanReturn ⟨6,8,[]⟩ :=
  ⟨.issue (by decide) (by decide), .issue (by decide) (by decide),
    .settle (by decide), .settle (by decide), rfl⟩

end Vive.Values.MapResidents.Partitions

#print axioms Vive.Values.MapResidents.Partitions.Step.valid
#print axioms Vive.Values.MapResidents.Partitions.issue_from_find
#print axioms Vive.Values.MapResidents.Partitions.distinct_issues
#print axioms Vive.Values.MapResidents.Partitions.issued_writes_commute
#print axioms Vive.Values.MapResidents.Partitions.cannot_settle_other_root
#print axioms Vive.Values.MapResidents.Partitions.cannot_settle_absent
#print axioms Vive.Values.MapResidents.Partitions.outstanding_prevents_return
#print axioms Vive.Values.MapResidents.Partitions.two_at_once
