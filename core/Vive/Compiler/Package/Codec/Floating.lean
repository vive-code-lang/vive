-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Tree
import Vive.Compiler.Package.Codec.Width
import Vive.IEEE.Formula

/-! Floating-point expressions shared by native providers and instructions. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec

deriving instance ToJson, FromJson for IEEE.Precision
deriving instance ToJson, FromJson for IEEE.Binary
deriving instance ToJson, FromJson for IEEE.Comparison
deriving instance ToJson, FromJson for IEEE.Logical
deriving instance ToJson, FromJson for IEEE.InputKind
deriving instance ToJson for IEEE.Expression

namespace Compiler.Package.TreeCodec

def expression : Reader IEEE.Expression where
  alternatives := ["neg","input","bits","logicalNot","mathInteger","convertInput","math1","mathExponent",
    "math2","binary","compare","logical","conditional","select"]
  literal _ := none
  payload read tag p :=
    let child := fun key => p.child key read
    match tag with
    | "input" => return .input (← p.get "index")
    | "convertInput" => return .convertInput (← p.get "source") (← p.get "index")
    | "bits" => return .bits (← p.get "value")
    | "neg" => return .neg (← child "arg")
    | "math1" => return .math1 (← p.get "fn") (← child "arg")
    | "mathExponent" => return .mathExponent (← p.get "fn") (← child "arg") (← p.get "exponent")
    | "mathInteger" => return .mathInteger (← p.get "fn") (← child "arg")
    | "math2" => return .math2 (← p.get "fn") (← child "lhs") (← child "rhs")
    | "binary" => return .binary (← p.get "op") (← child "lhs") (← child "rhs")
    | "compare" => return .compare (← p.get "op") (← child "lhs") (← child "rhs")
    | "logical" => return .logical (← p.get "op") (← child "lhs") (← child "rhs")
    | "logicalNot" => return .logicalNot (← child "arg")
    | "select" => return .select (← p.get "op") (← child "lhs") (← child "rhs") (← child "yes") (← child "no")
    | "conditional" => return .conditional (← child "condition") (← child "yes") (← child "no")
    | _ => none

instance : FromJson IEEE.Expression := ⟨expression.read⟩

end Compiler.Package.TreeCodec
end Vive
