-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Motion.Execution
import Vive.C.Objects.Public.Invoke
import Vive.C.Preprocessor.Projection

namespace Vive.C.Objects.Motion
open Preprocessor (Settings Defines)
open Machine (Slots Bases)

def workerAt (cfg : Settings) (defs : Defines) (u : TranslationUnit) (sym : String)
    (base : Bases) (fuel : Nat) (s : Slots) (m : Memory) :=
  match Preprocessor.Projection.source cfg defs u with
  | none => Machine.Status.undefined
  | some selected => run selected sym base fuel s m

def publicAt (cfg : Settings) (defs : Defines) (u : TranslationUnit) (sym : String)
    (s : Public.Arguments) (base : Bases) (m : Memory) (fuel : Nat) (helpers := Views.Helpers.specified) :=
  match Preprocessor.Projection.source cfg defs u with
  | none => Public.Status.undefined
  | some selected => Public.run selected sym s base m fuel helpers (engine := run)

end Vive.C.Objects.Motion
