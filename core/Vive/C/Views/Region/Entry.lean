-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Dispatch
import Vive.C.Scalar.Target.Unit

/-!
# Locate a guarded reduction in one emitted translation unit

The receipt retains the complete definition, the actual initial
dispatch and the byte-extent comparison of the two helpers. It
identifies the symbol of the enclosing worker.
-/

namespace Vive.C.Views.Region

structure Entry (unit : TranslationUnit) (sym : String) where
  text : String
  included : text ∈ unit.definitions
  binding : Binding text
  named : binding.symbol = sym
  agrees : binding.kernel.Agrees

abbrev Entry.kernel (e : Entry u s) := e.binding.kernel

def locate (u : TranslationUnit) (sym : String) : Option (Entry u sym) :=
  u.definitions.attach.findSome? fun ⟨text,member⟩ => do
    let b ← binding text
    if eligible : b.symbol = sym ∧ b.kernel.Agrees then return ⟨text,member,b,eligible.1,eligible.2⟩
    none

end Vive.C.Views.Region
