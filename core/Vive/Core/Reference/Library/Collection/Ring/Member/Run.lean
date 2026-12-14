-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Request

/-! Geometry shared by both membership proofs and ordered search. -/
namespace Vive.Core.Reference.Library.Collection.Ring

structure Run (ring : Data) where
  offset : Nat
  base : Nat
  size : Nat
  logical : offset + size ≤ ring.len
  physical : base + size ≤ ring.cap
  position : ∀ i, i < size → ring.bucket (offset+i) = base+i

namespace Request
variable (r : Request)

def front : Run r.ring where
  offset := 0
  base := r.ring.head
  size := r.ring.first
  logical := by unfold Data.first; omega
  physical := by have := r.valid.head_le; unfold Data.first; omega
  position i h := by simpa using r.valid.front i h

def back : Run r.ring where
  offset := r.ring.first
  base := 0
  size := r.ring.second
  logical := by unfold Data.second Data.first; omega
  physical := by have := r.valid.length; unfold Data.second; omega
  position i h := by simpa using r.valid.back i h

end Request

namespace Member.Scan
def code (equal : String) : List Instr :=
  [.step (.bin .add 6 (.reg 2) (.reg 3)) 1 1,
   .step (.set 8 (.reg 2)) 2 2,
   .step (.cmp .lt (.reg 8) (.reg 6)) 3 13,
   .step (.set 7 (.reg 8)) 4 4,
   .step (.borrowCell 5 0 (.reg 8)) 5 15,
   .step (.set 4 (.lit 1)) 6 6,
   .step (.call equal [] [5,1,4] []) 7 7,
   .step (.drop 5) 8 8,
   .step (.cmp .eq (.reg 4) (.lit 1)) 9 10,
   .ret true,
   .step (.drop 4) 11 11,
   .step (.bin .add 8 (.reg 8) (.lit 1)) 12 12,
   .jump 2,
   .step (.set 4 (.lit 0)) 14 14,
   .ret true,.ret false]
end Member.Scan
end Vive.Core.Reference.Library.Collection.Ring
