-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Primitive.Eval
import Vive.Core.IR.Comparison.Proof
import Vive.Core.Range.Restoration

/-! Words and storage extents observed by the range analyses. -/
namespace Vive.Core.Range
open Reference

def word (s : Slots) (i : Nat) : Nat := ((readArg s (.reg i)).toOption.getD 0).toNat

/-- Every admitted storage reports its accessible extent in elements. A missing
    descriptor imposes no bound on a machine word. -/
def extent (s : Slots) (i : Nat) := ((OwnerHeaders.header s i).map Prod.snd).getD (2^64)

theorem word_eq {s t : Slots} (same : s[i]? = t[i]?) : word s i = word t i := by
  simp [word,readArg,liveAt,same]

theorem extent_eq {s t : Slots} (same : s[i]? = t[i]?) : extent s i = extent t i := by
  simp [extent,OwnerHeaders.header,OwnerHeaders.tag,liveAt,same]

theorem seen (h : readArg s (.reg i) = .ok v) : word s i = v.toNat := by
  simp [word,h,Except.toOption]

theorem cmp_values (raw : runOp policy s m (.cmp cmp a b) = .ok out) :
    out.slots = s ∧ ∃ x y, readArg s a = .ok x ∧ readArg s b = .ok y ∧ out.ok = cmp.eval x y := by
  obtain ⟨x,left,more⟩ := Result.bind_ok raw
  obtain ⟨y,right,done⟩ := Result.bind_ok more
  cases done
  exact ⟨rfl,x,y,left,right,rfl⟩

theorem strict_reads {cmp : Cmp} (left : readArg s a = .ok x) (right : readArg s b = .ok y)
    (hit : (cmp.edge (cmp.eval x y)).strictOperands? a b = some (lo,hi)) :
    ∃ l h, readArg s lo = .ok l ∧ readArg s hi = .ok h ∧ l.toNat < h.toNat :=
  IR.WordRelation.strict_sound (read := fun a x => readArg s a = .ok x)
    left right (cmp.edge_sound x y) hit

theorem set_word_le {s : Slots} (d : Nat) (w : UInt64) :
    word (s.set! d (some (.word w))) d ≤ w.toNat := by
  by_cases hd : d < s.size
  · simp [word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd,
      bind,Except.bind,pure,Except.pure,Except.toOption]
  · simp [word,readArg,liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self,hd,
      bind,Except.bind,pure,Except.pure,Except.toOption]

private theorem header_measured (seen : OwnerHeaders.header s i = some h) :
    readLength s i = .ok h.2 := by
  cases found : liveAt s i with
  | error => simp [OwnerHeaders.header,OwnerHeaders.tag,found,Except.toOption] at seen
  | ok value =>
    cases value <;> simp [OwnerHeaders.header,OwnerHeaders.tag,found,Except.toOption] at seen
    all_goals try (cases seen; simp [readLength,found,bind,Except.bind,pure,Except.pure])
    case reference value =>
      cases value <;> simp at seen
      cases seen; simp [readLength,found,bind,Except.bind,pure,Except.pure]

theorem measured_le (raw : readLength s source = .ok n) : n.toUInt64.toNat ≤ extent s source := by
  cases seen : OwnerHeaders.header s source with
  | none =>
    simp only [extent,seen,Option.map_none,Option.getD_none]
    exact Nat.le_of_lt (UInt64.toNat_lt _)
  | some h =>
    have same := header_measured seen
    rw [raw] at same
    have len := Except.ok.inj same
    simp only [extent,seen,Option.map_some,Option.getD_some]
    change n.toUInt64.toNat ≤ h.2
    rw [← len]
    exact Nat.mod_le ..

theorem extent_words (words : readWords s i = .ok xs) : extent s i = xs.size := by
  cases found : liveAt s i with
  | error => simp [readWords,found,bind,Except.bind] at words
  | ok value =>
    cases value <;> simp [extent,OwnerHeaders.header,OwnerHeaders.tag,readWords,found,bind,Except.bind,pure,Except.pure,Except.toOption] at words ⊢
    all_goals try (subst xs; simp [Array.toSubarray,Subarray.size])
    case reference value =>
      cases value <;> simp [bind,Except.bind,pure,Except.pure] at words ⊢
      subst xs; simp [Array.toSubarray,Subarray.size]

theorem owner_extent {s : Slots} (h : liveAt s i = .ok (.owner ownerId cells)) :
    extent s i = cells.size := by
  simp [extent,OwnerHeaders.header,OwnerHeaders.tag,h,Except.toOption]

theorem store_length (stored : liveAt s d = .ok (.owner ownerId cells)) (j : Nat) :
    extent (s.set! d (some (.owner ownerId (cells.set! k v)))) j = extent s j := by
  by_cases same : j = d
  · subst j
    have hd : d < s.size := by
      by_cases h : d < s.size
      · exact h
      · simp [liveAt,Array.getElem?_eq_none (Nat.le_of_not_gt h)] at stored
    have updated : liveAt (s.set! d (some (.owner ownerId (cells.set! k v)))) d = .ok (.owner ownerId (cells.set! k v)) := by
      simp [liveAt,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt hd]
    rw [owner_extent updated,owner_extent stored]
    simp [Array.set!_eq_setIfInBounds]
  · exact extent_eq (set_other d _ j (by simpa using same))

end Vive.Core.Range
