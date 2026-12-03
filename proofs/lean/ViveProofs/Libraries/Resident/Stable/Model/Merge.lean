-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Model.Region

namespace ViveProofs.Libraries.Resident.Stable

open IndexedSort

/-- The two unread tails of a merge. -/
def Pending (mid stop i j k : Nat) := In i mid k ∨ In j stop k

structure Progress (ord : Order Nat) (src dst : IndexMap) (first mid stop i j k : Nat) : Prop where
  i_low : first ≤ i
  i_high : i ≤ mid
  j_low : mid ≤ j
  j_high : j ≤ stop
  cursor : k+mid = i+j
  written : Segment ord dst first k first stop
  before : ∀ a, In first k a → ∀ b, Pending mid stop i j b → Earlier ord (dst a) (src b)

namespace Progress

variable {first mid stop i j k : Nat} {ord : Order Nat} {src dst : IndexMap}
  (pair : Pair ord src first mid stop) (h : Progress ord src dst first mid stop i j k)

include pair in
theorem initial : Progress ord src dst first mid stop first mid first :=
  ⟨Nat.le_refl _,pair.lo,Nat.le_refl _,pair.hi,rfl,.empty,by intro _ h; unfold In at h; omega⟩

include h in
theorem output : first ≤ k ∧ k ≤ stop := by
  have := h.cursor
  have := h.i_low
  have := h.i_high
  have := h.j_low
  have := h.j_high
  omega

include h in
theorem room (more : i < mid ∨ j < stop) : k < stop := by
  have := h.cursor
  have := h.i_high
  have := h.j_high
  omega

include h in
theorem pending (hit : Pending mid stop i j a) : In first stop a := by
  have := h.i_low
  have := h.i_high
  have := h.j_low
  have := h.j_high
  unfold Pending In at hit
  unfold In
  omega

include h in
theorem done (empty : mid ≤ i ∧ stop ≤ j) : Run ord dst first stop := by
  have := h.cursor
  have := h.i_high
  have := h.j_high
  have eq : k = stop := by omega
  simpa [eq] using h.written

include pair h in
theorem emit (hit : Pending mid stop i j a)
    (least : ∀ b, Pending mid stop i j b → ord.le (src a) (src b))
    (rest : ∀ b, Pending mid stop i' j' b → Pending mid stop i j b ∧ a ≠ b)
    (next : i'+j' = i+j+1 ∧ first ≤ i' ∧ i' ≤ mid ∧ mid ≤ j' ∧ j' ≤ stop)
    (write : table k = src a) (kept : ∀ z, z < k → table z = dst z) :
    Progress ord src table first mid stop i' j' (k+1) := by
  have := h.cursor
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩
  · refine (h.written.congr fun z lt => kept z lt.2).emit (by rw [write]; exact pair.from_ (h.pending hit)) ?_
    intro z low; rw [kept z low.2,write]; exact h.before z low a hit
  · intro z hz b next_
    obtain ⟨hb,diff⟩ := rest b next_
    by_cases last : z = k
    · subst z; rw [write]; exact ⟨least b hb, pair.distinct (h.pending hit) (h.pending hb) diff⟩
    · have before : In first k z := by unfold In at *; omega
      rw [kept z before.2]
      exact h.before z before b hb

include pair h in
theorem left (active : i < mid) (pick : j < stop → ord.le (src i) (src j))
    (write : table k = src i) (kept : ∀ z, z < k → table z = dst z) :
    Progress ord src table first mid stop (i+1) j (k+1) := by
  have l := h.i_low
  have r := h.j_low
  have up := h.j_high
  refine emit pair h (.inl ⟨Nat.le_refl _,active⟩) ?_ ?_ (by omega) write kept
  · intro a select
    rcases select with ⟨b,e⟩ | ⟨b,e⟩
    · exact pair.left.sorted i a l b e
    · exact ord.trans (pick (by omega)) (pair.right.sorted j a r b e)
  · intro b select; unfold Pending In at *; omega

include pair h in
theorem right (active : j < stop) (pick : i < mid → ord.le (src j) (src i))
    (write : table k = src j) (kept : ∀ z, z < k → table z = dst z) :
    Progress ord src table first mid stop i (j+1) (k+1) := by
  have l := h.i_low
  have r := h.j_low
  have up := h.i_high
  refine emit pair h (.inr ⟨Nat.le_refl _,active⟩) ?_ ?_ (by omega) write kept
  · intro a select
    rcases select with ⟨b,e⟩ | ⟨b,e⟩
    · exact ord.trans (pick (by omega)) (pair.left.sorted i a l b e)
    · exact pair.right.sorted j a r b e
  · intro b select; unfold Pending In at *; omega

end Progress

end ViveProofs.Libraries.Resident.Stable
