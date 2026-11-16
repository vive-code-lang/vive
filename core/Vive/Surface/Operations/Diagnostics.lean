-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json

namespace Vive.Surface.Operations.Diagnostics

/-- Carry structured repair details across the source loader's string error boundary.
    JSON escapes control characters, including the record separator itself. -/
private def separator := String.singleton (Char.ofNat 30)

def withDetails (message : String) (details : Lean.Json) := message ++ separator ++ details.compress

def separateDetails (message : String) : String × Option Lean.Json :=
  match message.splitOn separator with
  | [header,payload] => match Lean.Json.parse payload with
    | .ok data => (header,some data)
    | _ => (message,none)
  | _ => (message,none)

end Vive.Surface.Operations.Diagnostics
