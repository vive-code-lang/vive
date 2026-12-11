-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveKeySource
import Vive.Core.Keys.Generation
import Vive.Frontend
import Vive.Source.Embedded

/-! Load the embedded key library on the first request for a worker. -/
namespace Vive.Core.Keys

/-- The embedded key library has the same lexical imports as its file form. -/
def keyFiles (source : String) : Result Vive.Source.Files :=
  Vive.Source.Files.embedded [("std/splitmix64.vive",splitmix64Source),("std/structural_keys.vive",source)]

/-- Capturing the source keeps parsing inside the first request for key procedures. -/
private def library (source : String) : Thunk (Result Program) := Thunk.mk fun _ =>
  (fun d => recipes d.program) <$> (keyFiles source >>= Vive.Frontend.fromFiles)

/-- Generate the concrete key closure in its supplied dependency order. -/
def generate (records : List Record) (requests : List (Kind × Ty)) (name : Kind → Ty → String)
    (helperName : String → String) : Result (List Proc) :=
  generateFrom (library structuralKeySource) records requests name helperName

end Vive.Core.Keys
