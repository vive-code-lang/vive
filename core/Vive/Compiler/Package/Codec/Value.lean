-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Codec.Type
import Vive.Core.IR.Object
import Vive.Memory.Syntax

/-! Structured package codecs for recursive native metadata and memory instructions. -/
namespace Vive
open Lean
open scoped Compiler.Package.TreeCodec Compiler.Package.WordCodec
deriving instance ToJson, FromJson for Memory.Span
deriving instance ToJson, FromJson for Memory.Mode
deriving instance ToJson, FromJson for Memory.Loan
deriving instance ToJson, FromJson for Memory.Action
deriving instance ToJson, FromJson for Memory.Instr
deriving instance ToJson for Memory.Program

namespace Compiler.Package.TreeCodec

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
