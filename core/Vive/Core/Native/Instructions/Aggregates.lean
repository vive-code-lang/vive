-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.CaseFields
import Vive.Core.Native.Edges
import Vive.Core.Native.ObjectAccess
import Vive.Core.Native.Target

/-! Transfer ordered fields between frame slots and aggregate storage. -/
namespace Vive.Core.Native
open Vive.C (Statement go)

private def Emitter.productTransfers (e : Emitter) (base : Nat) (fields : List Nat)
    (transfer : Nat → Ty → String → String) : Result (List String) := do
  let ty ← e.typeAt base
  let place := e.place base
  let labels := e.layout.labels ty
  fields.mapIdxM fun j i => do
    let path := if ty matches .array .. then s!".data[{j}]" else "." ++ labels.field j
    return transfer i (← e.typeAt i) (place ++ path)

def Emitter.packProduct (e : Emitter) (pc : Nat) (edges : Edges) (dst : Nat) (fields : List Nat) :
    Result Statement := do
  if e.recordFields.contains dst then return go edges.yes
  let init? := Object.zero? e pc dst edges.yes
  if let some init := init? then
    if dst >= e.argumentCount then return init
  let rows ← e.productTransfers dst fields fun i ty member =>
    let value := if Object.zeroField e pc i then s!"VV_ZERO({e.layout.ctype ty})" else e.place i
    e.layout.transfer ty member value
  let stores := edges.success (if rows.isEmpty then e.place dst ++ ".unused = 0;" else String.intercalate " " rows)
  -- An unoptimized compound literal can require another record on the stack.
  return init?.elim stores (fun init => Statement.target Target.speed init stores)

def Emitter.unpackProduct (e : Emitter) (edges : Edges) (src : Nat) (fields : List Nat) :
    Result Statement := do
  if e.recordFields.contains src then return go edges.yes
  let rows ← e.productTransfers src fields fun i ty member => e.layout.transfer ty (e.place i) member
  return edges.success (String.intercalate " " rows)

inductive VariantStep where
  | inject
  | caseOf (borrowed : Bool) (decision : Option Bool)

def Emitter.variantStep (e : Emitter) (edges : Edges) (slot tag : Nat) (fields : List Nat)
    (action : VariantStep) : Result Statement := do
  let ty ← e.typeAt slot
  let .named name args := ty.referent | throw "expected variant"
  let some variant := e.graph.records.find? (·.name == name) | throw s!"unknown variant '{name}'"
  let place := e.storagePlace slot ty
  let copies := fun (transfer : Ty → String → String → String) =>
    let labels := e.layout.labels ty
    String.intercalate " " <| fields.zipWith (fun i (f,j) =>
      transfer f.ty (place ++ "." ++ labels.field j) (e.place i)) (variant.caseFields args tag)
  let read := fun (borrowed : Bool) => copies fun t member target =>
    if borrowed then target ++ " = &" ++ member ++ ";" else e.layout.transfer t target member
  match action with
  | .inject => return edges.success (e.layout.setTag ty.referent tag place ++ copies e.layout.transfer)
  | .caseOf borrowed (some true) => return edges.success (read borrowed)
  | .caseOf _ (some false) => return go edges.no
  | .caseOf borrowed none =>
    return edges.guarded (e.layout.tag ty.referent place ++ " == " ++ toString tag) (read borrowed)

end Vive.Core.Native
