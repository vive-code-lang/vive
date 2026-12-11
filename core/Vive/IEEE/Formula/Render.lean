-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Formula

/-! C scalar spellings and parenthesized expression emission. -/
namespace Vive.IEEE

def Precision.cType : Precision → String
  | .binary32 => "float" | .binary64 => "double"

def InputKind.cType : InputKind → String
  | .fp p => p.cType
  | .i32 => "int32_t" | .u32 => "uint32_t" | .i64 => "int64_t" | .u64 => "uint64_t"

def Expression.render (p : Precision) (input : Nat → String) (bits : UInt64 → String) (e : Expression) : String :=
  String.join (tokens e [])
where
  tokens : Expression → List String → List String
    | .input i, rest => input i :: rest
    | .convertInput _ i, rest => ("((" ++ p.cType ++ ")(" ++ input i ++ "))") :: rest
    | .bits n, rest => bits n :: rest
    | .neg a, rest => "(-" :: tokens a (")" :: rest)
    | .mathExponent fn a i, rest =>
      (mathSymbol exponentMath[fn] p ++ "(") :: tokens a (", " :: input i :: ")" :: rest)
    | .mathInteger fn a, rest => (mathSymbol integerMath[fn] p ++ "(") :: tokens a (")" :: rest)
    | .math1 fn a, rest => (mathSymbol unaryMath[fn] p ++ "(") :: tokens a (")" :: rest)
    | .math2 fn a b, rest => (mathSymbol binaryMath[fn] p ++ "(") :: tokens a (", " :: tokens b (")" :: rest))
    | .binary op a b, rest => "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (")" :: rest))
    | .logicalNot a, rest => "(!" :: tokens a (")" :: rest)
    | .compare op a b, rest => "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (")" :: rest))
    | .logical op a b, rest => "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (")" :: rest))
    | .select op a b yes no, rest =>
      "(" :: tokens a ((" " ++ op.symbol ++ " ") :: tokens b (" ? " :: tokens yes (" : " :: tokens no (")" :: rest))))
    | .conditional c yes no, rest => "(" :: tokens c (" ? " :: tokens yes (" : " :: tokens no (")" :: rest)))

end Vive.IEEE
