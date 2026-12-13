-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.HostView.CBinding
import Vive.Identifier

namespace Vive.HostView.C

open Core

private def identifier (name : String) : String :=
  if Identifier.valid name && !name.startsWith "esc_" then name else
    "esc_" ++ String.intercalate "_" (name.toList.map fun c => toString c.toNat)

def tag (namePrefix name : String) := namePrefix ++ "host_" ++ identifier name

def member (name : String) := "field_" ++ identifier name

def recordType (namePrefix name : String) (binding : Option Binding := none) : String :=
  (binding.bind (·.typeName? name)).getD ("struct " ++ tag namePrefix name)

def elementType (namePrefix : String) (elem : Element) (binding : Option Binding) : String :=
  match elem with
  | .text => "vv_bytes"
  | .record name => recordType namePrefix name binding

def ctype (namePrefix : String) (kind : Kind) (binding : Option Binding := none) : String :=
  match kind with
  | .text => "vv_bytes" | .slice _ => "vv_slice"
  | .record name => "const " ++ recordType namePrefix name binding ++ " *"

/-- Use the provider's header for bound types. Generated records store nested
    record references as borrowed pointers, including recursive schemas. -/
def declarations (namePrefix : String) (records : List Record) (binding : Option Binding := none) : List String :=
  let headers := binding.toList.flatMap fun b => b.headers.map fun h => "#include \"" ++ h ++ "\""
  headers ++ records.filterMap fun r => do
    guard ((binding.bind (·.typeName? r.name)).isNone)
    let name := tag namePrefix r.name
    let fields := r.fields.map fun f =>
      let ty := match f.ty with | .host h => ctype namePrefix h binding | .boolean => "bool" | _ => "uint64_t"
      s!"  {ty} {member f.name};"
    let includeGuard := "VIVE_DECL_" ++ name
    return String.intercalate "\n" (["#ifndef " ++ includeGuard, "#define " ++ includeGuard, "struct " ++ name ++ " {"] ++
      (if fields.isEmpty then ["  unsigned char reserved;"] else fields) ++ ["};", "#endif"])

private def pathExpr (src path : String) : String :=
  if path == "self" then "(*(" ++ src ++ "))" else "(" ++ src ++ ")->" ++ path

/-- Extents crossing a C entry. Compare the addressable owners of a record's
    fields and the storage reached by each immediate counted descriptor with
    the other arguments. The caller supplies initialized pointees. -/
structure Footprint where
  invalid : List String
  ranges : List String

def footprint? (binding : Binding) (schema : List Record) (record src : String) : Option Footprint := do
  let r ← schema.find? (·.name == record)
  let owners := binding.owners[record]?
  let counted := r.fields.filterMap fun field => do
    let f ← binding.field? record field.name
    let .count n := f.access | none
    return (pathExpr src f.path, pathExpr src n)
  guard (owners.isSome || !counted.isEmpty)
  let invalid := counted.map fun (data,n) =>
    s!"({n} != 0 && !({n} > 0)) || (uintmax_t){n} > SIZE_MAX / sizeof({data}[0])"
  let objects := (owners.getD ["self"]).map fun owner =>
    let value := pathExpr src owner
    s!"&{value}, sizeof({value})"
  let ranges := counted.map fun (data,n) => s!"{data}, (size_t){n} * sizeof({data}[0])"
  return ⟨invalid, objects ++ ranges⟩

private def descriptor (ty : Ty) (data count : String) : String :=
  let init := if ty == .host .text then "(vv_bytes){(const uint8_t *)" else "(vv_slice){"
  init ++ data ++ ", " ++ count ++ "}"

def readField (src record field : String) (ty : Ty) (binding : Option Binding) : String :=
  match binding.bind (·.field? record field) with
  | none => s!"{src}->{member field}"
  | some f =>
    let value := pathExpr src f.path
    match f.access with
    | .value => if ty == .word then "(uint64_t)" ++ value else value
    | .address => "&" ++ value
    | .count n => descriptor ty value ("(size_t)" ++ pathExpr src n)
    | .array => descriptor ty value ("sizeof(" ++ value ++ ") / sizeof(" ++ value ++ "[0])")

/-- Taking the address of an array preserves its bound-independent array type
    for C11 generic selection. The counted form also accepts pointers. -/
private def pointsTo (value : String) (types : List String) (array := false) : String :=
  let expr := if array then "&" ++ value else value
  let shape := if array then " (*)[]" else " *"
  let select := fun qualifier =>
    let cases := types.map fun t => qualifier ++ t ++ shape ++ ": 1"
    "_Generic(" ++ expr ++ ", " ++ String.intercalate ", " cases ++ ", default: 0)"
  select "" ++ " || " ++ select "const "

/-- Bitwise operands must be integers, including bit-fields and enumeration
    values. Integer promotion makes sizeof valid on narrow bit-fields. -/
private def fitsWord (value : String) : String :=
  "sizeof(" ++ value ++ " | 0) <= sizeof(uint64_t)"

/-- C determines the field and element types in unevaluated expressions before
    a projection erases the element pointer to construct a slice descriptor. -/
def projectionChecks (namePrefix : String) (records : List Record) (binding : Option Binding) : List String := Id.run do
  let some b := binding | return []
  let mut checks := #[]
  for r in records do
    let src := "(const " ++ recordType namePrefix r.name binding ++ " *)0"
    for field in r.fields do
      let some f := b.field? r.name field.name | continue
      let value := pathExpr src f.path
      let array := f.access matches .array
      let test := match field.ty with
        | .host .text => pointsTo value ["char", "signed char", "unsigned char"] array
        | .host (.slice elem) => pointsTo value [elementType namePrefix elem binding] array
        | .host (.record name) =>
          let ptr := if f.access matches .address then "&" ++ value else value
          pointsTo ptr [recordType namePrefix name binding]
        | _ => fitsWord value
      let name := String.intercalate "." (((f.record.splitOn ".") ++ [field.name]).map identifier)
      checks := checks.push s!"_Static_assert({test}, \"incompatible C projection for {name}\");"
      if let .count n := f.access then
        checks := checks.push s!"_Static_assert({fitsWord (pathExpr src n)}, \"invalid C count for {name}\");"
  return checks.toList

end Vive.HostView.C
