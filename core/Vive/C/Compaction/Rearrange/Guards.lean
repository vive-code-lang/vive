-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Rearrange.Calls
import Vive.Core.Reference.Library.Rearrange.RotateEntry

/-! The first three tests establish the exact range conditions. The
next two bypass the calls when either part is empty. -/
namespace Vive.C.Compaction.Rearrange
variable {s : State α} {b : Buffer α}

abbrev valid (n i k j : Nat) := i ≤ k ∧ k ≤ j ∧ j ≤ n

def inspected (s : State α) (b : Buffer α) := write s s4 b.len

theorem Triple.inspected (h : Triple s b i k j) : Triple (inspected s b) b i k j := by
  obtain ⟨x,y,z,t⟩ := h
  constructor <;> simp [Rearrange.inspected,write,ready,holds,a0,a1,a2,a3,s4] at * <;> assumption

structure Widths (n i k j : Nat) : Prop where
  first : i < UInt64.size
  middle : k < UInt64.size
  last : j < UInt64.size
  length : n < UInt64.size

variable {h : Rotation lookup w e}

private theorem first (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (tail : Publishes w lookup (if i ≤ k then "L2" else "L10") (inspected s b) ok n out) :
    Publishes w lookup w.entry s ok (n+2) out := by
  have next := tail.before (pc := "L1") h.form.fetch (through input.inspected.first input.inspected.middle fit.first fit.middle)
  rw [h.form.entry]
  exact next.before h.form.fetch (size input.live)

private theorem second (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j) (le : i ≤ k)
    (tail : Publishes w lookup (if k ≤ j then "L3" else "L10") (inspected s b) ok n out) :
    Publishes w lookup w.entry s ok (n+3) out := by
  apply first h input fit
  rw [if_pos le]
  exact tail.before h.form.fetch (through input.inspected.middle input.inspected.last fit.middle fit.last)

private theorem third (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (left : i ≤ k) (right : k ≤ j)
    (tail : Publishes w lookup (if j ≤ b.len then "L4" else "L10") (inspected s b) ok n out) :
    Publishes w lookup w.entry s ok (n+4) out := by
  apply second h input fit left
  rw [if_pos right]
  exact tail.before h.form.fetch (through (y_ := s4) input.inspected.last (by simp [holds,inspected,write]) fit.last fit.length)

abbrev refusal := Core.Reference.Library.Rearrange.Rotate.refusal

theorem Rotation.refuses (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (bad : ¬valid b.len i k j) : Publishes w lookup w.entry s false (refusal i k j) b := by
  have done_ : Publishes w lookup "L10" (inspected s b) false 1 b := .ret h.form.fetch input.inspected.live
  unfold refusal Core.Reference.Library.Rearrange.Rotate.refusal
  split
  · rename_i l
    split
    · rename_i r
      apply third (n := 1) h input fit l r
      have err : ¬ j ≤ b.len := fun ok => bad ⟨l,r,ok⟩
      rwa [if_neg err]
    · rename_i r
      apply second (n := 1) h input fit l
      rwa [if_neg r]
  · rename_i l
    apply first (n := 1) h input fit
    rwa [if_neg l]

private theorem fourth (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (good : valid b.len i k j)
    (tail : Publishes w lookup (if i = k then "L9" else "L5") (inspected s b) true n out) :
    Publishes w lookup w.entry s true (n+5) out := by
  apply third h input fit good.1 good.2.1
  rw [if_pos good.2.2]
  exact tail.before h.form.fetch (same input.inspected.first input.inspected.middle fit.first fit.middle)

private theorem fifth (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (good : valid b.len i k j) (left : i ≠ k)
    (tail : Publishes w lookup (if k = j then "L9" else "L6") (inspected s b) true n out) :
    Publishes w lookup w.entry s true (n+6) out := by
  apply fourth h input fit good
  rw [if_neg left]
  exact tail.before h.form.fetch (same input.inspected.middle input.inspected.last fit.middle fit.last)

theorem Rotation.skip (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (good : valid b.len i k j) (same_ : i = k ∨ k = j) :
    Publishes w lookup w.entry s true (if i = k then 6 else 7) b := by
  have done_ : Publishes w lookup "L9" (inspected s b) true 1 b := .ret h.form.fetch input.inspected.live
  split
  · rename_i l
    apply fourth (n := 1) h input fit good
    rwa [if_pos l]
  · rename_i l
    apply fifth (n := 1) h input fit good l
    rwa [if_pos (same_.resolve_left l)]

theorem Rotation.enter (h : Rotation lookup w e) (input : Triple s b i k j) (fit : Widths b.len i k j)
    (good : valid b.len i k j) (left : i ≠ k) (right : k ≠ j)
    (tail : Publishes w lookup "L6" (inspected s b) true n out) :
    Publishes w lookup w.entry s true (n+6) out := by
  apply fifth h input fit good left
  rwa [if_neg right]

end Vive.C.Compaction.Rearrange
