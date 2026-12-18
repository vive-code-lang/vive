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
  [.step (.bin .add 5 (.reg 2) (.reg 3)) 1 1,
   .step (.set 7 (.reg 2)) 2 2,
   .step (.cmp .lt (.reg 7) (.reg 5)) 3 12,
   .step (.set 6 (.reg 7)) 4 4,
   .step (.borrowCell 8 0 (.reg 7)) 5 14,
   .step (.set 9 (.lit 1)) 6 6,
   .step (.call equal [] [8,1,9] []) 15 15,
   .step (.cmp .eq (.reg 9) (.lit 1)) 8 10,
   .step (.scalar 4 (.boolSet true)) 9 9,
   .ret true,
   .step (.bin .add 7 (.reg 7) (.lit 1)) 11 11,
   .jump 2,
   .step (.scalar 4 (.boolSet false)) 13 13,
   .ret true,.ret false,.step (.endLoans [8]) 7 7]
end Member.Scan
end Vive.Core.Reference.Library.Collection.Ring
