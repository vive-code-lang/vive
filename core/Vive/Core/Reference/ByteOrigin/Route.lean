-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Entry

namespace Vive.Core.Reference.ByteOrigin
open FrameOccupancy.Composition (source_slot)
variable {p : Checked} {q : CheckedProc} {s t : Slots} {i j k : Nat} {v : ByteView} {x : Option Value}

theorem Present.set (h : Present (s.set! i x)[j]! v) : (j = i ∧ Present x v) ∨ (j ≠ i ∧ Present s[j]! v) := by
  by_cases eq : j = i
  · subst j
    obtain ⟨val,at_,src⟩ := h
    have bound := Ownership.inFrame at_
    simp [Array.set!_eq_setIfInBounds] at bound
    simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,bound] at at_
    exact .inl ⟨rfl,_,at_,src⟩
  · rw [Ownership.set_other _ _ (Ne.symm eq)] at h
    exact .inr ⟨eq,h⟩

theorem Present.cleared (h : Present (s.set! i none)[j]! v) : j ≠ i ∧ Present s[j]! v := by
  rcases h.set with ⟨_,_,bad,_⟩ | old
  · contradiction
  · exact old

theorem Present.moved (h : Present (moveArgs s ids)[j]! v) : j ∉ ids ∧ Present s[j]! v := by
  rw [Ownership.move_at] at h
  split at h
  · obtain ⟨_,bad,_⟩ := h; contradiction
  · exact ⟨by assumption,h⟩

theorem Present.view (h : Present (some (.byteView w)) v) : v = w := by cases h.spec; rfl

def Routed (s t : Slots) (i : Nat) (from_ : List Nat) :=
  ∀ v, Present t[i]! v → ∃ j ∈ from_, Derived s[j]! v

theorem Routed.kept (same : t[i]? = s[i]?) : Routed s t i [i] := by
  intro v present
  refine ⟨i,by simp,.same ?_⟩
  simpa only [CallInventory.value_eq_join,same] using present

theorem Routed.ended (s : Slots) (ids : List Nat) (i : Nat) : Routed s (moveArgs s ids) i (if i ∈ ids then [] else [i]) := by
  intro v have_
  obtain ⟨outside,old⟩ := have_.moved
  exact ⟨i,by simp [outside],.same old⟩

theorem Routed.cleared (s : Slots) (j i : Nat) : Routed s (s.set! j none) i (if i = j then [] else [i]) := by
  intro v seen
  obtain ⟨outside,old⟩ := seen.cleared
  exact ⟨i,by simp [outside],.same old⟩

theorem Routed.move (had : s[j]! = x) :
    Routed s ((s.set! j none).set! k x) i (if i = k then [j] else if i = j then [] else [i]) := by
  intro v seen
  rcases seen.set with ⟨eq,here⟩|⟨outside,old⟩
  · exact ⟨j,by simp [eq],.same (had.symm ▸ here)⟩
  · obtain ⟨off,here⟩ := old.cleared
    exact ⟨i,by simp [outside,off],.same here⟩

theorem readView (read : readByteView s i = .ok v) : s[i]! = some (.byteView v) := by
  obtain ⟨item,slot,seen⟩ := Result.bind_ok read
  cases item <;> cases seen
  exact source_slot slot

theorem Within.window (range : ByteView.window parent offset count = some child) : Within parent child := by
  obtain ⟨same,lo,hi⟩ := ByteView.window_within range
  exact ⟨same,lo,hi⟩

theorem Routed.window (ran : runOp policy s m (.openWindow win) = .ok out) :
    Routed s out.slots i (if out.ok && i == win.dst then [win.source] else [i]) := by
  obtain ⟨dst,src,x,n,series⟩ := win
  obtain ⟨v,read,next⟩ := Result.bind_ok ran
  obtain ⟨_,_,next⟩ := Result.bind_ok next
  obtain ⟨first,_,done⟩ := Result.bind_ok next
  split at done <;> cases done
  · rename_i child range _
    cases first <;> try contradiction
    intro w present
    rcases present.set with ⟨chosen,here⟩ | ⟨other,old⟩
    · cases here.view
      exact ⟨src,by simp [chosen],v,Present.here (readView read),.window range⟩
    · exact ⟨i,by simp [other],.same old⟩
  · exact .kept rfl

end Vive.Core.Reference.ByteOrigin
