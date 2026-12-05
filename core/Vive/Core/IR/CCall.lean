-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier

namespace Vive.Core.Foreign

/-- Foreign procedures and host destructors are named directly in generated C11. -/
def isCSymbol (name : String) : Bool :=
  let keywords := ["auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline", "int",
    "long", "register", "restrict", "return", "short", "signed", "sizeof", "static",
    "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while",
    "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary",
    "_Noreturn", "_Static_assert", "_Thread_local"]
  Identifier.valid name && !keywords.contains name

def isCBase (name : String) : Bool :=
  isCSymbol name || ["char", "void", "short", "int", "long", "unsigned", "signed", "float", "double"].contains name

/-- One entry per logical input. A view keeps its length even when the pointer is cast. -/
inductive CInput where
  | arg
  | ptr (base : String) (isConst : Bool)
  | lenptr (base : String)
  deriving Repr, BEq, Inhabited, DecidableEq

inductive CResult where
  | value | zero | nonnull | nullable | nonnegative | void
  deriving Repr, BEq, Inhabited, DecidableEq

def CResult.spelling : CResult → String
  | .value => "value" | .zero => "zero"
  | .nonnull => "nonnull" | .nullable => "nullable"
  | .nonnegative => "nonnegative" | .void => "void"

def CResult.ofName? (name : String) : Option CResult :=
  ([.value, .zero, .nonnull, .nullable, .nonnegative, .void] : List CResult).find? (·.spelling == name)

/-- The native header supplies the declaration. Vive supplies the checked mapping to its two exits. -/
structure CCall where
  inputs : List CInput
  result : CResult
  deriving Repr, BEq, Inhabited, DecidableEq

end Vive.Core.Foreign
