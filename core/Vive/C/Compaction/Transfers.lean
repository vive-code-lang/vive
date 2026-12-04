-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Storage

/-! Index and storage updates for the C compaction operations. The front
read creates a hole and the back read shortens the initialized interval.
A keep writes exactly one hole. A close transfers the same allocation. -/
namespace Vive.C.Compaction.Cursor
variable {s : Cursor α} {cap : Nat} {c d : Core.Compaction α}

def advance (s : Cursor α) := {s with read := s.read + 1}
def retreat (s : Cursor α) := {s with storage := {s.storage with len := s.storage.len - 1}}
def keep (s : Cursor α) (x : α) := {s with
  storage := {s.storage with data := s.storage.data.write s.kept x}, kept := s.kept + 1}
def close (s : Cursor α) := {s.storage with len := s.storage.len - (s.read - s.kept)}
def finish (s : Cursor α) := {s.storage with len := s.kept}

theorem Models.next (h : s.Models cap c) (taken : c.next = some (x,d)) :
    s.read < s.storage.len ∧ s.storage.data s.read = some x ∧ s.advance.Models cap d := by
  obtain ⟨k,n,u,rfl⟩ := c.as_mk
  cases u with
  | nil => simp at taken
  | cons y ys =>
    simp only [Core.Compaction.next_cons,Option.some.injEq,Prod.mk.injEq] at taken
    obtain ⟨rfl,rfl⟩ := taken
    obtain ⟨capacity,kept,read,len,room,front,back⟩ := h
    simp only [Core.Compaction.unread_mk,List.length_cons,Span] at *
    refine ⟨by omega,back.1,capacity,kept,?_,?_,room,front,?_⟩
    · simp [advance,read,Nat.add_assoc]
    · simp [advance,len]; omega
    · simpa [advance] using back.2

theorem Models.nextBack (h : s.Models cap c) (taken : c.nextBack = some (x,d)) :
    s.read < s.storage.len ∧ s.storage.data (s.storage.len-1) = some x ∧ s.retreat.Models cap d := by
  obtain ⟨k,n,u,rfl⟩ := c.as_mk
  cases last : u.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp last] at taken
    simp [Core.Compaction.nextBack] at taken
  | some y =>
    obtain ⟨ys,rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [Core.Compaction.nextBack_append] at taken
    cases taken
    obtain ⟨capacity,kept,read,len,room,front,back⟩ := h
    simp only [Core.Compaction.unread_mk,List.length_append,List.length_singleton] at len
    rw [Core.Compaction.unread_mk,Span.append] at back
    have atLast : s.storage.len-1 = s.read+ys.length := by omega
    refine ⟨by omega,atLast ▸ back.2.1,capacity,kept,read,?_,?_,front,?_⟩
    · simp [retreat,atLast]
    · simp only [retreat]; omega
    · simpa [retreat] using back.1

theorem Models.keep (h : s.Models cap c) (stored : c.keep x = some d) :
    s.kept < s.read ∧ (s.keep x).Models cap d := by
  unfold Core.Compaction.keep at stored
  split at stored
  · contradiction
  cases stored
  have lt : s.kept < s.read := by have := h.read_eq; omega
  refine ⟨lt,h.cap_eq,?_,?_,h.len_eq,h.room,?_,?_⟩
  · simp [Cursor.keep,h.kept_eq]
  · simp only [Cursor.keep]; have := h.read_eq; omega
  · simpa [Cursor.keep,h.kept_eq] using h.front.push (x := x)
  · exact h.back.outside (.inl lt)

theorem Models.last (h : s.Models cap c) (peeked : c.kept.back? = some x) :
    s.kept ≠ 0 ∧ s.storage.data (s.kept-1) = some x := by
  have hit : c.kept.toList[s.kept-1]? = some x := by simpa [h.kept_eq,Array.back?] using peeked
  have inside := (List.getElem?_eq_some_iff.mp hit).1
  simp only [Array.length_toList,←h.kept_eq] at inside
  exact ⟨by omega,by simpa using h.front.cell hit⟩

theorem Models.close (h : s.Models cap c) (closed : c.close = some xs) :
    (s.kept = s.read ∨ s.read = s.storage.len) ∧ s.close.Models cap xs := by
  unfold Core.Compaction.close at closed
  split at closed
  next rule =>
    cases closed
    have ke := h.kept_eq
    have rd := h.read_eq
    have len := h.len_eq
    have room := h.room
    rw [Core.Compaction.pending_size] at rule
    refine ⟨by omega,h.cap_eq,?_,?_,?_⟩
    · simp [Cursor.close,Core.Compaction.finish,Core.Compaction.contents]; omega
    · simp only [Cursor.close]; omega
    · simp only [Cursor.close,Core.Compaction.finish,Core.Compaction.contents,List.toList_toArray,Span.append]
      refine ⟨h.front,?_⟩
      rcases rule with contiguous | empty
      · simpa [rd,ke,contiguous] using h.back
      · simp [List.length_eq_zero_iff.mp empty,Span]
  next => contradiction

theorem Models.finish (h : s.Models cap c) (empty : c.unread = []) : s.finish = s.close := by
  have ord := h.order
  have len := h.len_eq
  simp only [empty,List.length_nil,Nat.add_zero] at len
  have same : s.storage.len - (s.read - s.kept) = s.kept := by omega
  simp [Cursor.finish,Cursor.close,same]

end Vive.C.Compaction.Cursor
