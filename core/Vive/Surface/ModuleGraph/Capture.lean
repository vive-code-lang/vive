-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Lean.Data.Json.FromToJson

/-! A physical source can retain the lexical paths of a Surface module
    and the defining names of its lowered procedures. -/
namespace Vive.Surface

/-- A saved logical-to-physical mapping keeps symbolic links reproducible after the source tree moves. -/
structure ModuleCapture where
  entry : String
  logicalFiles : Array (String × String)
  deriving Inhabited, Lean.FromJson, Lean.ToJson

namespace Frontend

/-- The defining file and spelling of procedures renamed during lexical linking. -/
abbrev AuthoredNames := Std.HashMap String (String × String)

structure LinkedModule where
  unit : Source.Module
  authoredNames : AuthoredNames

end Frontend
end Vive.Surface
