-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Worker
import ViveProofs.Renderer.Views.Pointers
import ViveProofs.Renderer.Workers.Storage

/-! The C frame has one typed object per declaration. A live source
    scalar has the same value in its C object. A byte descriptor uses
    the original allocation and offset, with an optional null pointer
    for an empty operand. Vacant source slots require no C read. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Interleaving
open C.Views (Vars)

inductive Holds (m : Reference.Memory) : Reference.Value → C.Views.Value → Prop where
  | loan : Holds m (.reference (.word x)) (.loan home x)
  | word : Holds m (.word x) (.word x)
  | view (encoded : Encodes d v) (backed : Backed m v) : Holds m (.byteView v) (.view d)

structure Storage (n : Nat) (m : Reference.Memory) (s : Reference.Slots) (c : C.Views.Slots) : Prop where
  width : s.size = n
  size : c.size = n
  has : ∀ {i : Nat} {v}, s[i]? = some (some v) → ∃ u, c[i]? = some (some u) ∧ Holds m v u

namespace Storage
variable {i n : Nat} {s : Reference.Slots} {c : C.Views.Slots} {m : Reference.Memory}

theorem atWord (h : Storage n m s c) (held : s[i]? = some (some (.word x))) :
    c[i]? = some (some (.word x)) := by
  obtain ⟨_,c,eq⟩ := h.has held
  cases eq
  exact c

theorem word (h : Storage n m s c) (read : readArg s (.reg i) = .ok x) : C.Views.readWord c i = some x := by
  obtain ⟨v,live,e⟩ := Result.bind_ok read
  cases v <;> cases e
  simp [C.Views.readWord,h.atWord (Workers.live_cell live)]

theorem view (h : Storage n m s c) (read : readByteView s i = .ok v) :
    ∃ d, C.Views.readView c i = some d ∧ Encodes d v ∧ Backed m v := by
  obtain ⟨value,live,e⟩ := Result.bind_ok read
  cases value <;> cases e
  obtain ⟨_,c,eq⟩ := h.has (Workers.live_cell live)
  cases eq with
  | view enc backed => exact ⟨_,by simp [C.Views.readView,c],enc,backed⟩

theorem length {len : Nat} (h : Storage n m s c) (read : readLength s i = .ok len) :
    ∃ d, C.Views.readView c i = some d ∧ d.len = len.toUInt64 := by
  obtain ⟨value,live,e⟩ := Result.bind_ok read
  obtain ⟨_,c,eq⟩ := h.has (Workers.live_cell live)
  cases eq with
  | word => contradiction
  | loan => contradiction
  | @view d v enc backed =>
    cases e
    exact ⟨d,by simp [C.Views.readView,c],by rw [←enc.length]; simp⟩

theorem release (h : Storage n m s c) (live : liveAt s i = .ok v) : Reference.release v m = m := by
  obtain ⟨_,_,eq⟩ := h.has (Workers.live_cell live)
  cases eq <;> simp [Reference.release]

theorem clear (h : Storage n m s c) (i) : Storage n m (s.set! i none) c := by
  refine ⟨by simp [h.width],h.size,?_⟩
  intro j v found
  by_cases eq : i = j
  · subst j
    have bound : i < s.size := by simpa using (Array.getElem?_eq_some_iff.mp found).1
    simp [bound] at found
  · apply h.has
    simpa [eq] using found

theorem inherit (h : Storage n m s c) : Storage n m s (C.Views.inherit c) := by
  refine ⟨h.width,by simpa using h.size,?_⟩
  intro i v got
  obtain ⟨u,held,align⟩ := h.has got
  refine ⟨u.inherit,by simp [C.Views.inherit,held],?_⟩
  cases align with
  | loan => exact .loan
  | word => exact .word
  | view enc back => exact .view enc back

theorem updated (h : Storage n m s c) (bound : i < n) (eq : Holds m v u) :
    Storage n m (s.set! i (some v)) (c.set! i (some u)) := by
  refine ⟨by simp [h.width],by simp [h.size],?_⟩
  intro j w found
  by_cases same : i = j
  · subst j
    simp [bound,h.width] at found
    subst w
    exact ⟨_,by simp [bound,h.size],eq⟩
  · simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same] at found ⊢
    exact h.has found

theorem after (h : Storage n m s c) (edit : Confined range m m') : Storage n m' s c := by
  refine ⟨h.width,h.size,?_⟩
  intro i v at_
  obtain ⟨u,pos,cell⟩ := h.has at_
  refine ⟨u,pos,?_⟩
  cases cell with
  | loan => exact .loan
  | word => exact .word
  | view enc bound => exact .view enc (bound.imp_right edit.valid)

theorem enter (h : Storage n m s c) (v : VacantLocals q k) :
    Storage (n+k) m (entrySlots q s) (c ++ Array.replicate k none) := by
  rw [entry_vacant_locals v]
  refine ⟨by simp [h.width],by simp [h.size],?_⟩
  intro i val hit
  by_cases left : i < n
  · rw [Array.getElem?_append_left (by rwa [h.width])] at hit
    rw [Array.getElem?_append_left (by rwa [h.size])]
    exact h.has hit
  · rw [Array.getElem?_append_right (by rw [h.width]; omega),Array.getElem?_replicate] at hit
    split at hit <;> cases hit

end Storage
end ViveProofs.Renderer.Views
