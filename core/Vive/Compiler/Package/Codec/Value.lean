-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Type
import Vive.Compiler.Package.Codec.Width
import Vive.Core.IR.Object
import Vive.IEEE.Formula
import Vive.Memory.Syntax

/-! Structured package codecs for recursive native metadata and memory instructions. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec
deriving instance ToJson, FromJson for IEEE.Binary
deriving instance ToJson, FromJson for IEEE.Comparison
deriving instance ToJson, FromJson for IEEE.Logical
deriving instance ToJson, FromJson for IEEE.InputKind
deriving instance ToJson for IEEE.Expression
deriving instance ToJson, FromJson for Memory.Span
deriving instance ToJson, FromJson for Memory.Mode
deriving instance ToJson, FromJson for Memory.Loan
deriving instance ToJson, FromJson for Memory.Action
deriving instance ToJson, FromJson for Memory.Instr
deriving instance ToJson for Memory.Program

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

def program : Reader Memory.Program where
  alternatives := ["access","seq","fork"]
  literal | "skip" => some .skip | _ => none
  payload read tag p :=
    let child := fun key => p.child key read
    match tag with
    | "access" => return .access (← p.get "op")
    | "seq" => return .seq (← child "first") (← child "second")
    | "fork" => return .fork (← p.get "a") (← child "left") (← p.get "b") (← child "right")
    | _ => none

instance : FromJson Memory.Program := ⟨program.read⟩

def writeShape : Core.ObjectShape → Json
  | .scalar ty => object "scalar" [("ty",toJson ty)]
  | .array count elem => object "array" [("count",toJson count),("element",writeShape elem)]
  | .product alignment fields =>
    let values := fields.attach.toArray.map fun f => writeShape f.val
    object "product" [("alignment",toJson alignment),("fields",.arr values)]
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

instance : ToJson Core.ObjectShape := ⟨writeShape⟩

def shape : Reader Core.ObjectShape where
  alternatives := ["scalar","product","array"]
  literal _ := none
  payload read tag p :=
    let child := fun key => p.child key read
    match tag with
    | "scalar" => return .scalar (← p.get "ty")
    | "array" => return .array (← p.get "count") (← child "element")
    | "product" => return .product (← p.get "alignment") (← (← p.field "fields").arguments read)
    | _ => none

instance : FromJson Core.ObjectShape := ⟨shape.read⟩

end Compiler.Package.TreeCodec
end Vive
