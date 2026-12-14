-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.CaseFields
import Vive.Core.Native.Edges
import Vive.Core.Native.ObjectAccess
import Vive.Core.Native.Target

/-! Transfer ordered fields between frame slots and aggregate storage. -/
namespace Vive.Core.Native
open Vive.C (Statement go)

/-- GCC can copy a wrapped cursor twice per visit. Exposing the nested
    product fields lets it keep them in registers. Follow one product
    chain, leaving branches, unions and foreign objects intact. -/
private partial def Emitter.wrappedMove? (e : Emitter) (ty : Ty) (dst src : String)
    (outer := true) : Option String := do
  let .named name args := ty | none
  let r ← e.graph.findRecord? name
  guard (!r.reprC && !r.isHostOwned && r.vtable.isEmpty && r.cases.isEmpty && !r.fields.isEmpty)
  let fields := r.fieldsAt args
  let children := fields.countP (fun f => f.ty matches .named ..)
  guard (children == 1 || (!outer && children == 0))
  let labels := e.layout.labels ty
  return String.intercalate " " <| fields.zipIdx.map fun (f,i) =>
    let suffix := "." ++ labels.field i
    let dst := dst ++ suffix
    let src := src ++ suffix
    (e.wrappedMove? f.ty dst src false).getD (e.layout.transfer f.ty dst src)

private def Emitter.productTransfers (e : Emitter) (edges : Edges) (base : Nat)
    (fields : List Nat) (packAt : Option Nat) : Result Statement := do
  let ty ← e.typeAt base
  let place := e.place base
  if packAt.isSome && fields.isEmpty then return edges.success (place ++ ".unused = 0;")
  let labels := e.layout.labels ty
  let wrapper := (ty matches .named ..) && (fields matches [_])
  let mut rows := []
  for (i,j) in fields.zipIdx do
    let path := if ty matches .array .. then s!".data[{j}]" else "." ++ labels.field j
    let member := place ++ path
    let t ← e.typeAt i
    let zero := packAt.any fun pc => Object.zeroField e pc i
    let slot := if zero then s!"VV_ZERO({e.layout.ctype t})" else e.place i
    let (dst,src) := if packAt.isSome then (member,slot) else (slot,member)
    let whole := e.layout.transfer t dst src
    if wrapper && !zero && !whole.isEmpty then
      if let some parts := e.wrappedMove? t dst src then
        -- Clang optimizes the whole assignment better on the same loops.
        return .target (Target.speed ++ " && defined(__GNUC__) && !defined(__clang__)")
          (edges.success parts) (edges.success whole)
    rows := whole :: rows
  return edges.success (String.intercalate " " rows.reverse)

def Emitter.packProduct (e : Emitter) (pc : Nat) (edges : Edges) (dst : Nat) (fields : List Nat) :
    Result Statement := do
  if e.recordFields.contains dst then return go edges.yes
  let init? := Object.zero? e pc dst edges.yes
  if let some init := init? then
    if dst >= e.argumentCount then return init
  let stores ← e.productTransfers edges dst fields (some pc)
  -- An unoptimized compound literal can require another record on the stack.
  return init?.elim stores (fun init => Statement.target Target.speed init stores)

def Emitter.unpackProduct (e : Emitter) (edges : Edges) (src : Nat) (fields : List Nat) :
    Result Statement := do
  if e.recordFields.contains src then return go edges.yes
  e.productTransfers edges src fields none

inductive VariantStep where
  | inject
  | caseOf (borrowed : Bool) (decision : Option Bool)

def Emitter.variantStep (e : Emitter) (edges : Edges) (slot tag : Nat) (fields : List Nat)
    (action : VariantStep) : Result Statement := do
  let ty ← e.typeAt slot
  let .named name args := ty.referent | throw "expected variant"
  let some variant := e.graph.findRecord? name | throw s!"unknown variant '{name}'"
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
