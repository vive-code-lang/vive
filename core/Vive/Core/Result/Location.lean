-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

namespace Vive.Core

/-- Preserve an existing diagnostic at this location. -/
def problemAt (loc : String) (r : Result α) : Result α :=
  r.mapError (fun msg => if msg.startsWith (loc ++ ":") then msg else s!"{loc}: {msg}")

/-- Attach the declaration location to a local check. -/
def Check.atSource (loc : String) (r : Result α) : Result α :=
  r.mapError fun msg => s!"{loc}: {msg}"

theorem Check.atSource_ok (hit : atSource loc run = .ok x) : run = .ok x := by
  cases run <;> first | contradiction | exact hit

end Vive.Core
