-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.HostEntry
import Vive.Core.Native.Object
import Vive.HostView.Rust

/-! Public inline data in a synchronous Rust binding. -/
namespace Vive.Core.Native.BorrowedABI
open HostView

structure Values where
  names : Std.HashMap Ty String := {}
  rust : List String := []

/-- Both the private FFI frame and the public product declarations sit
    one module below the shared array wrapper. -/
private def valueType (names : Std.HashMap Ty String) (scope array : String) : Ty → String
  | .array n elem => array ++ "<" ++ valueType names scope array elem ++ s!", {n}>"
  | t@(.named ..) => scope ++ names[t]!
  | t => Object.rustType t

def Values.ty (v : Values) := valueType v.names "values::" "super::Array"
def Values.outer (v : Values) := valueType v.names "values::" "Array"

def inlineType : Ty → Ty
  | .slice e | .view _ e | .ref e => e
  | t => if t.isByteView then .octet else t

def inlineValue? (ty : Ty) : Option Ty :=
  let t := inlineType ty
  if t.isScalar || t == .bytes || ty.isHostBorrow || ty.isMemoryView || ty == .owner then none else some t

private def declaration (names : Std.HashMap Ty String) (r : Record) (args : List Ty) : String := Id.run do
  let name := names[Ty.named r.name args]!
  let member := valueType names "" "super::Array"
  if !r.cases.isEmpty then
    let tag := (variantTagTypes r.cases.length).2
    let repr := (if r.fields.isEmpty then "" else "C, ") ++ tag
    let arms := (r.casesAt args).map fun (key,fs) =>
      let payload := if fs.isEmpty then "" else
        "(" ++ String.intercalate ", " (fs.map fun (f,_) => member f.ty) ++ ")"
      Rust.associated key ++ payload
    return "#[repr(" ++ repr ++ ")] pub enum " ++ name ++ " { " ++ String.intercalate ", " arms ++ " }"
  let align := r.alignment.elim "" fun a => s!", align({a})"
  let fields := (r.fieldsAt args).map fun f => "pub " ++ Rust.associated f.name ++ ": " ++ member f.ty
  let product := "#[repr(C" ++ align ++ ")] pub struct " ++ name
  if fields.isEmpty then return "#[derive(Default)] " ++ product ++ " { _unused: u8 }"
  return product ++ " { " ++ String.intercalate ", " fields ++ " }"

private def rustValues (records : List Record) (types : List Ty) (label : String → String) : Values := Id.run do
  let array := if types.any (· matches .array ..) then
    ["#[derive(Clone, Copy, Debug)] #[repr(C)] pub struct Array<T, const N: usize> { pub data: [T; N] }"] else []
  let nominals := types.filterMap fun t => match t with
    | .named id args => some (id,args)
    | _ => none
  -- Qualify specializations with the same source names used for their fields.
  let spell := {Naming.symbolSpellings with
    nominal := Naming.symbolSpellings.nominal ∘ label
    integer := fun d => Naming.symbolSpellings.integer (match d with
      | .fixed n r => .fixed (label n) r
      | .interval n a b => .interval (label n) a b
      | t => t) }
  let mut counts : Std.HashMap String Nat := {}
  for (id,_) in nominals do
    let n := label id
    counts := counts.insert n (counts.getD n 0 + 1)
  let names := Std.HashMap.ofList (nominals.map fun (id,args) =>
    let t := Ty.named id args
    let n := label id
    (t, Rust.associated (if counts[n]! == 1 then n else t.spell spell)))
  let rs : Analysis.NameIndex (Option Record) := if nominals.tail.isEmpty then
    ⟨fun id => records.find? (·.name == id)⟩ else .first Record.name records
  let declarations := nominals.map fun (id,args) =>
    "#[derive(Clone, Copy, Debug)] " ++ declaration names (rs.get id).get! args
  return {names, rust := array ++
    ["#[allow(non_camel_case_types, non_snake_case)] pub mod values {"] ++ declarations ++ ["}"]}

/-- Check each specialization as it enters the binding's dependency order. -/
def Values.layouts (records : List Record) (input : Bool) (roots : List Ty) : Result (List Ty) := do
  if roots.isEmpty then return []
  let step := Foreign.headerStep (Foreign.snapshotRecords records input) false (snapshot := true)
  match Analysis.Postorder.ofRoots roots (ParamStep.children step) with
  | .ok (types,_) => return types
  | .error _ =>
    throw (if input then "a value input needs constructible, copyable fields"
      else "a value result needs public, copyable fields")

/-- Only the Rust declarations need source labels. -/
def Values.prepare (p : Checked) (inputs roots : List Ty) :
    Result (List Ty × ((String → String) → Values)) := do
  if roots.isEmpty && inputs.isEmpty then return ([],fun _ => {})
  let incoming ← Values.layouts p.records true inputs
  let returned ← Values.layouts p.records false roots
  let types := Analysis.unique ((incoming ++ returned).filter (!·.isScalar))
  return (types, rustValues p.records types)

end Vive.Core.Native.BorrowedABI
