-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Types

namespace Vive.Surface

abbrev FunctionIndex := Std.HashMap String CheckedFunction

/-- Use the resolved name, including generated workers, in every caller's lookup table. -/
def checkedIndex (functions : Array CheckedFunction) : FunctionIndex :=
  functions.foldl (fun a f => a.insert f.decl.name.text f) {}

end Vive.Surface
