-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Storage

/-! A push initializes exactly one physical cell. A pop returns the
last resident and shortens the initialized prefix. Retired homes
can contain arbitrary old bytes. -/
namespace ViveProofs.Renderer.BufferEnd
open Vive.C.Compaction

def append (b : Buffer α) (v : α) := {b with data := b.data.write b.len v, len := b.len+1}
def shorten (b : Buffer α) := {b with len := b.len-1}

theorem appended {b : Buffer α} (m : b.Models cap xs) (room : xs.size < cap) (v : α) :
    (append b v).Models cap (xs.push v) := by
  refine ⟨m.cap_eq,by simp [append,m.size],?_,?_⟩
  · simp only [append,m.size,m.cap_eq]
    omega
  · simpa [append,m.size] using m.live.push (x := v)

theorem removed {b : Buffer α} (m : b.Models cap xs) (held : xs.back? = some v) :
    0 < b.len ∧ b.data (b.len-1) = some v ∧ (shorten b).Models cap xs.pop := by
  have last : xs.toList.getLast? = some v := by simpa using held
  obtain ⟨ys,eq⟩ := List.getLast?_eq_some_iff.mp last
  have n : b.len = ys.length + 1 := by rw [m.size,← Array.length_toList,eq]; simp
  have ready := m.live
  rw [eq,Span.append,Nat.zero_add] at ready
  refine ⟨by omega,by simpa [n] using ready.2.1,m.cap_eq,by simp [shorten,m.size],?_,?_⟩
  · have := m.room
    simp only [shorten]
    omega
  · simpa [shorten,eq] using ready.1

theorem empty {b : Buffer α} (m : b.Models cap xs) (vacant : xs.back? = none) : b.len = 0 := by
  have last : xs.toList.getLast? = none := by simpa using vacant
  have eq := List.getLast?_eq_none_iff.mp last
  rw [m.size,← Array.length_toList,eq]; rfl

end ViveProofs.Renderer.BufferEnd
