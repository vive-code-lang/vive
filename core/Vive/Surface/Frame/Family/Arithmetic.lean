-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.TypePolicy

/-! Read module arithmetic directives. -/
namespace Vive.Surface.Frame

def arithmeticMode? (line : Substring) : Option Source.ArithmeticMode :=
  if !FamilyDirective.starts line "arithmetic" then none else
    match Source.lineTokens line with
    | "arithmetic" :: policy => Source.ArithmeticMode.parse? policy
    | _ => none

end Vive.Surface.Frame
