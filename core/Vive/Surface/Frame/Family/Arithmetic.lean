-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LineLexer
import Vive.Surface.Frame.Family.Directive
import Vive.Surface.Frame.TypePolicy

/-! Read and emit module arithmetic directives. -/
namespace Vive.Surface.Frame

def arithmeticMode? (line : Substring) : Option Source.ArithmeticMode :=
  if FamilyDirective.starts line "defaults" then
    (Logical.defaultsPolicy line.toString).toOption
  else if !FamilyDirective.starts line "arithmetic" then none else
    match Source.lineTokens line with
    | "arithmetic" :: policy => Source.ArithmeticMode.parse? policy
    | _ => none

def arithmeticLine (mode : Source.ArithmeticMode) := "arithmetic " ++ mode.text

end Vive.Surface.Frame
