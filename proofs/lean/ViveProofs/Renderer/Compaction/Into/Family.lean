-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Compaction.Into

/-! Locate the seven consuming operations for one element and wrapper
type in a single translation unit. -/
namespace ViveProofs.Renderer.Compaction.Into
open Vive Compiler.Rendered.Compaction.Into
open Core

structure Site (g : Checked) (l : Native.Lowering) (ty : Types) (k : Kind) where
  name : String
  image : Image g l name
  method : image.input.kind = k
  element : image.input.types.element = ty.element
  wrapper : image.input.types.wrapper = ty.wrapper

abbrev Row (g : Checked) (l : Native.Lowering) := Σ name,Image g l name

def Site.read? (ty : Types) (k : Kind) (row : Row g l) : Option (Site g l ty k) :=
  if h : row.2.input.kind = k ∧ row.2.input.types.element = ty.element ∧ row.2.input.types.wrapper = ty.wrapper
  then some ⟨row.1,row.2,h.1,h.2.1,h.2.2⟩ else none

structure Family (g : Checked) (l : Native.Lowering) (ty : Types) where
  start : Site g l ty .begin_
  take : (back : Bool) → Site g l ty (.query (.pop back))
  count : Site g l ty (.query .length)
  view : Site g l ty .view
  helper : String
  finish : Site g l ty (.recover helper)
  free : Site g l ty .release

private def recovery? (ty : Types) (row : Row g l) : Option (Σ name,Site g l ty (.recover name)) := do
  let .recover fn := row.2.input.kind | none
  return ⟨fn,← Site.read? ty (.recover fn) row⟩

def Family.read? (ty : Types) (rows : List (Row g l)) : Option (Family g l ty) := do
  let get := fun k => rows.findSome? (Site.read? ty k)
  let start ← get .begin_
  let front ← get (.query (.pop false))
  let back ← get (.query (.pop true))
  let count ← get (.query .length)
  let view ← get .view
  let ⟨sym,helper⟩ ← rows.findSome? (recovery? ty)
  let free ← get .release
  return ⟨start,(fun b => match b with | false => front | true => back),count,view,sym,helper,free⟩

/-- Successful readers from the same lowering identify the very same
emitted product even when the methods have different symbols. -/
theorem Site.product (a : Site g l ty m) (b : Site g l ty n) : a.image.product.unit = b.image.product.unit :=
  Except.ok.inj (a.image.product.issued.symm.trans b.image.product.issued)

end ViveProofs.Renderer.Compaction.Into
