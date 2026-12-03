-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Owners.Model
import Vive.C.Owners.Allocation

/-! Optional explicit clears on a newly acquired native buffer.
Each store targets a nonempty interval of whole words. -/
namespace Vive.C.Mapped.Owners

open Vive.C.Owners.Allocation (Store clearWords)

structure Setup where
  flavor : Flavor
  stores : List Store := []
  deriving Repr, DecidableEq, Inhabited

def Setup.valid (mode : Setup) (n : Nat) := ∀ s ∈ mode.stores, s.range.1 < s.range.2 ∧ s.range.2 ≤ n

instance : Decidable (Setup.valid mode n) := by unfold Setup.valid; infer_instance

def Setup.apply (mode : Setup) (b : Buffer) : Buffer := {b with data := mode.stores.foldl clearWords b.data}

end Vive.C.Mapped.Owners
