-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Window
import Vive.Core.Reference.Library.WordDeque.Image.Update

/-! Compare sparse images in logical coordinates. Moving the head by
    an offset preserves circular distance, including a complete turn. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Ring
variable {v : Ring α}

theorem Valid.inj (h : v.Valid) (a : i < v.cap) (b : j < v.cap) : v.pos i = v.pos j ↔ i = j := by
  constructor
  · intro e; rw [←h.index a,←h.index b,e]
  · rintro rfl; rfl

theorem Valid.distance (h : v.Valid) (d : k ≤ v.cap) (lt : i < v.cap) :
    Cycle.distance v.cap (v.pos k) (v.pos i) = Cycle.distance v.cap k i := by
  have small := h.inside (by omega)
  unfold Cycle.distance pos Cycle.after
  split <;> split <;> split <;> split <;> omega

theorem Valid.same {s t : Image α} (h : v.Valid) (sc : s.cap = v.cap) (tc : t.cap = v.cap)
    (len : s.count = t.count) (match_ : ∀ i < v.cap, s.cell (v.pos i) = t.cell (v.pos i)) :
    s.storage = t.storage := by
  apply Image.congr_storage (sc.trans tc.symm) len
  intro p lt
  rw [sc] at lt
  have low := h.inside (by omega)
  have idx : v.offset p < v.cap := Cycle.distance_lt low lt
  have eq : v.pos (v.offset p) = p := Cycle.after_distance low lt
  rw [←eq]; exact match_ _ idx

variable {words : List α}

def shift (v : Ring α) (d : Nat) (words : List α) := {v with head := v.pos d, items := words}
theorem Valid.shift (h : v.Valid) (d : n ≤ v.cap) (live : words.length ≤ v.cap) : (v.shift n words).Valid :=
  ⟨h.fits,h.headed d,live⟩

theorem Valid.shifted (h : v.Valid) (d : n ≤ v.cap) (lt : i < v.cap) :
    (v.shift n words).image.cell (v.pos i) = words[Cycle.distance v.cap n i]? := by
  simp only [image,Ring.shift,offset,h.distance d lt]

variable {s : Image α}

theorem Valid.written (h : v.Valid) (idx : j < v.cap) (lt : i < v.cap) :
    (s.write n (v.pos j) w).cell (v.pos i) = if j = i then w else s.cell (v.pos i) := by
  simp only [Image.cell_write,h.inj idx lt]
theorem Valid.taken (h : v.Valid) (idx : j < v.cap) (lt : i < v.cap) :
    (s.take (v.pos j)).cell (v.pos i) = if j = i then none else s.cell (v.pos i) := h.written idx lt
theorem Valid.moved (h : v.Valid) (src : a < v.cap) (dst : b < v.cap) (lt : i < v.cap) :
    (s.move (v.pos a) (v.pos b)).cell (v.pos i) =
      if b = i then s.cell (v.pos a) else if a = i then none else s.cell (v.pos i) := by
  simp only [Image.move,h.written dst lt,h.written src lt]

theorem Valid.physical_word (h : v.Valid) (idx : i < v.cap) : (v.pos i).toUInt64.toNat = v.pos i :=
  UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (h.position idx) h.word)

theorem get_eq {v : Ring α} (lt : i < v.len) : v.items[i]? = some (v.get i) := by
  rw [get,getElem?_pos v.items i lt]; rfl
end Ring

end Vive.Core.Reference.Library.WordDeque
