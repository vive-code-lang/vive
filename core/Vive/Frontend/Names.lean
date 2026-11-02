-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Frontend

abbrev Result := Except String

def nameIndex (kind name : String) (names : List String) : Result Nat :=
  (names.findIdx? (· == name)).elim (.error s!"unknown {kind} '{name}'") .ok

end Vive.Frontend
