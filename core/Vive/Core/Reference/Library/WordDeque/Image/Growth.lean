-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Image.Update

/-! Extension leaves all original physical slots in place and adds
    vacant slots. It requests exactly the difference in capacities. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Image
def extend (s : Image α) (cap : Nat) := {s with cap,cell := fun p => if p < s.cap then s.cell p else none}
@[simp] theorem extend_cell (s : Image α) (n i) : (s.extend n).cell i = if i < s.cap then s.cell i else none := rfl
theorem extend_cells (s : Image α) (le : s.cap ≤ n) :
    (s.extend n).cells = IndexedBuffer.extend s.cells n none := by
  unfold IndexedBuffer.extend
  apply Array.ext
  · simp [extend]; omega
  · intro i a b
    have lt : i < (s.extend n).cap := by simpa using a
    rw [atIndex _ _ lt,extend_cell]
    by_cases before : i < s.cap
    · simp only [Array.getElem_append,size,before,↓reduceDIte,↓reduceIte,atIndex s i before]
    · simp only [Array.getElem_append,size,before,↓reduceDIte,↓reduceIte,Array.getElem_replicate]; rfl

variable {s : Image α}
def allocated (s : Image α) (policy : RunPolicy) (m : Memory) (n : Nat) := Reference.request policy m (n-s.cap)
theorem grow {cap : Arg} (h : liveAt f i = .ok s.storage) (a : Address f cap n) (lt : s.cap < n) :
    runOp policy f m (.reserve i cap) =
      .ok (let (ok,after) := s.allocated policy m n
           ⟨ok,if ok then f.set! i (some (s.extend n).storage) else f,after⟩) := by
  obtain ⟨k,arg,eq⟩ := a
  simp only [runOp,h,arg,storage,Value.growth,eq,size,Nat.not_le.mpr lt,↓reduceIte,bind,Except.bind,pure,Except.pure,
    allocated,extend_cells s (Nat.le_of_lt lt)]
  cases Reference.request policy m (n-s.cap) with
  | mk ok mem => cases ok <;> rfl
end Image

end Vive.Core.Reference.Library.WordDeque
