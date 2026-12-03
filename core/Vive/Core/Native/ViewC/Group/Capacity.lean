-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Available

namespace Vive.Core.Native.ViewC.Group
open C.Views.Capacity (Tests)
variable {p : Checked}

structure CapacityCheck (f : Member p texts) (c : C.Views.Capacity) (j : Nat) where
  place : C.Scalar.Place
  tests : Tests
  proposed : C.Views.Capacity.propose c.guard_ = some (place,tests)
  test_ : c.guard_ = tests.expr place
  safe : tests.safe
  distinct : c.trip.yes ≠ c.trip.no
  bound : C.Views.word? f.worker.vars place = some j
  limit : FirstLimit f j
  views : ∀ v ∈ tests.views, Available f v

def capacityCheck? (f : Member p texts) (c : C.Views.Capacity) (j : Nat) : Option (CapacityCheck f c j) :=
  match proposed : C.Views.Capacity.propose c.guard_ with
  | none => none
  | some (place,tests) => do
    if h : c.guard_ = tests.expr place ∧ tests.safe ∧ c.trip.yes ≠ c.trip.no ∧ C.Views.word? f.worker.vars place = some j then
      let limit ← firstLimit? f j
      let views ← availableAll? f tests.views
      return ⟨place,tests,proposed,h.1,h.2.1,h.2.2.1,h.2.2.2,limit.down,views.down⟩
    none

end Vive.Core.Native.ViewC.Group
