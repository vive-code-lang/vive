-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Statement

namespace Vive.C

/-- C declarations precede definitions. A public entry and its private workers
    belong to the same unit, so the caller chooses the symbol and the linkage. -/
structure TranslationUnit where
  declarations : List String
  definitions : List String

def TranslationUnit.render (unit : TranslationUnit) : String :=
  String.intercalate "\n\n" (unit.declarations ++ unit.definitions) ++ "\n"

end Vive.C
