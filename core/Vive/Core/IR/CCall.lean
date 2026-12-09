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

/-- An addressed call may infer its return type. A local passed by
    address needs the exact scalar or pointer type named in the header. -/
inductive CType where
  | native
  | scalar (name : String)
  | pointer (base : String) (isConst : Bool)
  deriving Repr, BEq, Inhabited, DecidableEq

/-- Hints describe parameters in C order. A fresh pointer consumes no live input. -/
inductive CInput where
  | arg
  | address (returns : CType)
  | data (base : String) (isConst : Bool)
  | ptr (base : String) (isConst : Bool)
  | lenptr (base : String)
  | cell (ty : CType) (seeded : Bool)
  | fnptr (name : String)
  | outMember (base field : String)
  deriving Repr, BEq, Inhabited, DecidableEq

inductive CResult where
  | value | zero | nonzero | nonnull | nullable | nonnegative | void | endAt (view : String) | threadLocal | globalCell
  deriving Repr, BEq, Inhabited, DecidableEq

def CResult.spelling : CResult → String
  | .endAt _ => "end"
  | .threadLocal => "thread_local"
  | .globalCell => "global"
  | .value => "value" | .zero => "zero" | .nonzero => "nonzero"
  | .nonnull => "nonnull" | .nullable => "nullable"
  | .nonnegative => "nonnegative" | .void => "void"

def CResult.isCell (mode : CResult) := mode == .threadLocal || mode == .globalCell

def CResult.ofName? (name : String) : Option CResult :=
  ([.value, .zero, .nonzero, .nonnull, .nullable, .nonnegative, .void, .threadLocal, .globalCell] : List CResult).find? (·.spelling == name)

/-- With a function address, the first live input designates the callee.
    Argument hints start at the first input passed to C. -/
structure CCall where
  inputs : List CInput
  result : CResult
  deriving Repr, BEq, Inhabited, DecidableEq

def CCall.function? (abi : CCall) : Option CType :=
  match abi.inputs with
  | .address ret :: _ => some ret
  | _ => none

/-- A header read denotes a single C name. It never introduces a linker symbol.
    The physical provider spelling keeps the operation and name together. -/
inductive HeaderRead where
  | member | constant | address | defined | size | alignment
  deriving DecidableEq

def HeaderRead.mark : HeaderRead → String
  | .member => "." | .constant => "const:" | .address => "address:"
  | .defined => "defined:" | .size => "sizeof:" | .alignment => "alignof:"

def HeaderRead.parse? (symbol : String) : Option (HeaderRead × String) := do
  let kind ← ([.member, .constant, .address, .defined, .size, .alignment] : List HeaderRead).find?
    (fun k => symbol.startsWith k.mark)
  return (kind, symbol.drop kind.mark.length)

end Vive.Core.Foreign
