-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

/-! Built-in type names shared by the source and declaration readers. -/
namespace Vive.Core

def TypeExpr.builtinAtom (n : String) : Option Ty :=
  if n.front == 'i' || n.front == 'u' then IntRep.byName? (fun r => .ofIntDomain (.full r)) n
  else match n with
    | "word" => some .word | "bool" => some .boolean | "str" => some (.host .text)
    | "f32" => some (.fp .binary32) | "f64" => some (.fp .binary64)
    | "owner" => some .owner | "span" => some .span
    | "bytes" => some .bytes | "mutbytes" => some .mutbytes
    | _ => none

def TypeExpr.builtinUnary : String → Option (Ty → Ty)
  | "view" => some (.view false) | "mutview" => some (.view true)
  | "destinations" => some .destinations | "destination" => some .destination
  | "cell" => some .cell | "buffer" => some .buf | "slots" => some .slots
  | "compact" => some .compact | "ref" => some .ref | "slice" => some Ty.sharedSlice
  | "mutslice" => some fun t => .named "mutslice" [t]
  | _ => none

def reservedTypeName (name : String) :=
  (TypeExpr.builtinAtom name).isSome || name == "array" || name == "range" || (TypeExpr.builtinUnary name).isSome

/-- Built-in numeric type names are reserved in the procedure namespace.
    A user-defined type alias still participates in ordinary lookup. -/
def primitiveConversion (name : String) :=
  name != "bool" && (TypeExpr.builtinAtom name).any (·.isScalar)

def checkProcedureName (name : String) : Except String Unit := do
  if primitiveConversion name then throw s!"'{name}' names a primitive numeric conversion. Rename the function."

end Vive.Core
