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

/-- An indirect call derives its scalar result from the frame. For an
    object pointer the declaration supplies the exact C type. -/
inductive FunctionResult where
  | native
  | scalar (name : String)
  | pointer (base : String) (isConst : Bool)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Hints describe parameters in C order. A fresh pointer consumes no live input. -/
inductive CInput where
  | arg
  | address (returns : FunctionResult)
  | data (base : String) (isConst : Bool)
  | ptr (base : String) (isConst : Bool)
  | lenptr (base : String)
  | outptr (base : String)
  deriving Repr, BEq, Inhabited, DecidableEq

inductive CResult where
  | value | zero | nonnull | nullable | nonnegative | void | endAt (view : String)
  deriving Repr, BEq, Inhabited, DecidableEq

def CResult.spelling : CResult → String
  | .endAt _ => "end"
  | .value => "value" | .zero => "zero"
  | .nonnull => "nonnull" | .nullable => "nullable"
  | .nonnegative => "nonnegative" | .void => "void"

def CResult.ofName? (name : String) : Option CResult :=
  ([.value, .zero, .nonnull, .nullable, .nonnegative, .void] : List CResult).find? (·.spelling == name)

/-- With a function address, the first live input designates the callee.
    Argument hints start at the first input passed to C. -/
structure CCall where
  inputs : List CInput
  result : CResult
  deriving Repr, BEq, Inhabited, DecidableEq

def CCall.function? (abi : CCall) : Option FunctionResult :=
  match abi.inputs with
  | .address ret :: _ => some ret
  | _ => none

end Vive.Core.Foreign
