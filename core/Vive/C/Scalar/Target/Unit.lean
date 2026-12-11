-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.TranslationUnit
import Vive.C.Scalar.Function
import Vive.C.Scalar.Target.Reader
import Vive.Source.Rows

/-! Specialize the target-dependent definitions of an emitted unit.
    The declarations are available to their own helper readers.
    The existing function reader handles its attribute groups and
    loop hints before reading control-flow directives. -/
namespace Vive.C.Scalar.Preprocessor

/-- Look for a matching directive without materializing the worker's
    lines. Each grammar receives the original indentation. -/
def hasDirective (accept : String → Bool) (text : String) :=
  Source.Rows.any text fun row => row.trimLeft.front == '#' && accept row.toString

def switches := hasDirective (opening · |>.isSome)

def select (fast : Bool) (text : String) : Option String := do
  unless switches text do return text
  let source ← Lexer.functionSource text
  let tree ← read (source.splitOn "\n")
  return String.intercalate "\n" (tree.val.active fast)

def interpret (fast : Bool) (text : String) : Option String := do
  unless switches text do return text
  let source ← Lexer.functionSource text
  Header.preprocessing (condition fast) [] [] (source.splitOn "\n")

def compile (selectText : String → Option String) (u : TranslationUnit) : Option TranslationUnit := do
  return {u with definitions := ← u.definitions.mapM selectText}

def specialize (fast : Bool) := compile (select fast)

def active (macros : Macros) := compile (interpret (speed macros))

def sensitive (u : TranslationUnit) := u.definitions.any switches

end Vive.C.Scalar.Preprocessor
