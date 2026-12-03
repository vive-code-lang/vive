-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Program

namespace Vive.C.Objects
variable {src dst : ByteArray} {from_ to_ i n : Nat}

@[simp] theorem memcpy_size : (memcpy src dst from_ to_ n).size = dst.size := by
  simp [memcpy, ByteArray.size]

theorem memcpy_in (hit : i < n) (read : from_+i < src.size) (write : to_+i < dst.size) :
    (memcpy src dst from_ to_ n).data[to_+i]? = src.data[from_+i]? := by
  rw [memcpy, Array.getElem?_mapIdx]
  rw [getElem?_pos dst.data _ write, Option.map_some', if_pos (by omega), Nat.add_sub_cancel_left,
    getElem!_pos src _ read, getElem?_pos src.data _ read]
  rfl

theorem memcpy_out (miss : ¬(to_ ≤ i ∧ i < to_+n)) :
    (memcpy src dst from_ to_ n).data[i]? = dst.data[i]? := by
  rw [memcpy, Array.getElem?_mapIdx]
  simp [miss]

def covered (steps : List Access) (base i : Nat) :=
  ∃ a ∈ steps, base+a.offset ≤ i ∧ i < base+a.offset+a.atom.width

@[simp] theorem transfers_size : (transfers steps src dst from_ to_).size = dst.size := by
  induction steps generalizing dst with
  | nil => rfl
  | cons a steps ih => exact ih.trans memcpy_size

theorem transfers_out (miss : ¬covered steps to_ i) :
    (transfers steps src dst from_ to_).data[i]? = dst.data[i]? := by
  unfold transfers
  apply List.foldlRecOn (motive := fun bytes : ByteArray => bytes.data[i]? = dst.data[i]?)
  · rfl
  · intro acc same a hit
    exact (memcpy_out (fun h => miss ⟨a,hit,h⟩)).trans same

theorem transfers_in (hit : covered steps to_ (to_+i))
    (read : from_+i < src.size) (write : to_+i < dst.size) :
    (transfers steps src dst from_ to_).data[to_+i]? = src.data[from_+i]? := by
  induction steps generalizing dst with
  | nil => cases hit with | intro a h => cases h.1
  | cons a steps ih =>
    let next := memcpy src dst (from_+a.offset) (to_+a.offset) a.atom.width
    change (transfers steps src next from_ to_).data[to_+i]? = _
    by_cases later : covered steps to_ (to_+i)
    · exact ih later (by simpa [next] using write)
    rw [transfers_out later]
    obtain ⟨b,h,lo,hi⟩ := hit
    rcases List.mem_cons.mp h with eq | other
    · subst b
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a.offset ≤ i by omega)
      simp only [←Nat.add_assoc] at read write ⊢
      exact memcpy_in (by omega) read write
    · exact False.elim (later ⟨b,other,lo,hi⟩)

end Vive.C.Objects
