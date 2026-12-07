-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Block
import Vive.Surface.Frame.TypePolicy

/-! Read and emit module arithmetic directives. -/
namespace Vive.Surface.Frame

def arithmeticMode? (line : Substring) : Option Source.ArithmeticMode :=
  if FamilyDirective.starts line "defaults" then
    (Logical.readTypePolicy "<source>" 1 line.toString).toOption.map Prod.snd
  else if !FamilyDirective.starts line "arithmetic" then none else
    match Source.lineTokens line with
    | "arithmetic" :: policy => Source.ArithmeticMode.parse? policy
    | _ => none

def arithmeticLine (mode : Source.ArithmeticMode) := "arithmetic " ++ mode.text

end Vive.Surface.Frame
