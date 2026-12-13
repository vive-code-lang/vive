-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Entry

namespace Vive.Core.Reference.ByteOrigin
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
  rw [moveArgs_value] at h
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

theorem Routed.window (ran : runOp policy s m (.openWindow win) = .ok out) :
    Routed s out.slots i (if out.ok && i == win.dst then [win.source] else [i]) := by
  rcases Interleaving.Hosted.window_effect ran with ⟨bad,same⟩ | ⟨u,v,ok,read,write,inside⟩
  · simp only [bad,Bool.false_and,Bool.false_eq_true,↓reduceIte,same]
    exact .kept rfl
  rw [ok,write]
  intro w present
  rcases present.set with ⟨chosen,here⟩ | ⟨other,old⟩
  · cases here.view
    exact ⟨_,by simp [chosen],u,.here read,inside⟩
  · exact ⟨i,by simp [other],.same old⟩

end Vive.Core.Reference.ByteOrigin
