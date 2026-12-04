-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Compaction

/-! The cursor and the buffer carry the same allocation. Each live cell is
readable as a typed value. The gap and spare capacity may contain stale
values, indeterminate storage or padding. -/
namespace Vive.C.Compaction

abbrev Cells (α : Type) := Nat → Option α

def Cells.write (cells : Cells α) (i : Nat) (x : α) : Cells α :=
  fun j => if i = j then some x else cells j

def Span (cells : Cells α) (start : Nat) : List α → Prop
  | [] => True
  | x::xs => cells start = some x ∧ Span cells (start+1) xs

@[simp] theorem Span.append {cells : Cells α} (xs ys : List α) (at_ : Nat) :
    Span cells at_ (xs ++ ys) ↔ Span cells at_ xs ∧ Span cells (at_ + xs.length) ys := by
  induction xs generalizing at_ with
  | nil => simp [Span]
  | cons x xs ih => simp [Span,ih,and_assoc,Nat.add_assoc,Nat.add_comm 1]

theorem Span.cell (span : Span cells start xs) (hit : xs[i]? = some x) :
    cells (start+i) = some x := by
  induction xs generalizing i start with
  | nil => simp at hit
  | cons y ys ih =>
    cases i with
    | zero => cases hit; exact span.1
    | succ i => simpa [Nat.add_assoc,Nat.add_comm 1] using ih span.2 hit

theorem Span.outside {cells : Cells α} (span : Span cells start xs)
    (away : i < start ∨ start + xs.length ≤ i) : Span (cells.write i x) start xs := by
  induction xs generalizing start with
  | nil => exact trivial
  | cons y ys ih =>
    simp only [List.length_cons] at away
    exact ⟨by simpa [Cells.write,show i ≠ start by omega] using span.1,ih span.2 (by omega)⟩

theorem Span.push {cells : Cells α} (span : Span cells 0 xs) :
    Span (cells.write xs.length x) 0 (xs ++ [x]) := by
  rw [append]
  exact ⟨span.outside (by omega),by simp [Span,Cells.write]⟩

structure Buffer (α : Type) where
  base : Nat
  data : Cells α
  len : Nat
  cap : Nat

structure Cursor (α : Type) where
  storage : Buffer α
  kept : Nat
  read : Nat

structure Buffer.Models (b : Buffer α) (cap : Nat) (xs : Array α) : Prop where
  cap_eq : b.cap = cap
  size : b.len = xs.size
  room : b.len ≤ b.cap
  live : Span b.data 0 xs.toList

structure Cursor.Models (s : Cursor α) (cap : Nat) (c : Core.Compaction α) : Prop where
  cap_eq : s.storage.cap = cap
  kept_eq : s.kept = c.kept.size
  read_eq : s.read = s.kept + c.holes
  len_eq : s.storage.len = s.read + c.unread.length
  room : s.storage.len ≤ s.storage.cap
  front : Span s.storage.data 0 c.kept.toList
  back : Span s.storage.data s.read c.unread

def Buffer.openAt (b : Buffer α) (start : Nat) : Cursor α := ⟨b,start,start⟩

variable {cap : Nat} {b : Buffer α} {s : Cursor α}

theorem Buffer.Models.openAt (h : b.Models cap xs) (fit : start ≤ b.len) :
    (b.openAt start).Models cap (.startAt xs start) := by
  have inside : start ≤ xs.size := h.size ▸ fit
  have parts := h.live
  rw [← List.take_append_drop start xs.toList,Span.append] at parts
  simp only [List.length_take,Array.length_toList,Nat.min_eq_left inside,Nat.zero_add] at parts
  exact ⟨h.cap_eq,(Core.Compaction.startAt_kept_size _ _ inside).symm,rfl,
    by simp [Buffer.openAt,Core.Compaction.startAt,h.size]; omega,h.room,
    by simpa [Buffer.openAt,Core.Compaction.startAt] using parts.1,
    by simpa [Buffer.openAt,Core.Compaction.startAt] using parts.2⟩

namespace Cursor

theorem Models.order (h : s.Models cap c) :
    s.kept ≤ s.read ∧ s.read ≤ s.storage.len ∧ s.storage.len ≤ cap := by
  obtain ⟨_,_,_,_,_,_,_⟩ := h
  omega

theorem Models.unread (h : s.Models cap c) : s.storage.len - s.read = c.pending.size := by
  rw [h.len_eq,Core.Compaction.pending_size]; omega

end Cursor
end Vive.C.Compaction
