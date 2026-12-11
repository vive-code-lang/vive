-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Views

namespace ViveProofs.Objects

open Vive.Core Reference

/-- Some byte storage decodes to this value with the given shape. -/
def Window.Loaded (sh : ObjectShape) (v : Value) := ∃ data x, readObject sh data x = some v

namespace Product

abbrev Part (fs : List ObjectShape) := {s // s ∈ fs} × Nat

def slots (align : Nat) (fs : List ObjectShape) : List (Part fs) :=
  fs.attach.zip (ObjectShape.product align fs).layout.offsets

abbrev shape (f : Part fs) := f.1.val

end Product

end ViveProofs.Objects
