-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Numbered identifiers for locals, labels and exported procedures. -/
namespace Vive.Surface.NameSupply

def candidate (stem : String) (i : Nat) := stem ++ toString i

/-- Start from the shared serial and stop at the first unused name.
    The caller advances the serial once past the returned index. -/
@[specialize] def first (occupied : String → Bool) (stem : String) (serial : Nat) : Nat × String :=
  let name := candidate stem serial
  if occupied name then first occupied stem (serial+1) else (serial,name)
partial_fixpoint

end Vive.Surface.NameSupply
