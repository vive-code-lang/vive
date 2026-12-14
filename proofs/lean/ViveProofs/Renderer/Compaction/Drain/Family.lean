-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Compaction.Drain.Methods
import ViveProofs.Renderer.Compaction.Drain.Open

/-! All six primary drain methods in one translation unit, with
two further workers available for disposable element types. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive Core Compiler.Rendered.Compaction.Drain

structure Site (g : Checked) (l : Native.Lowering) (ty : Types) (k : Kind) where
  name : String
  image : Image g l name
  method : image.input.kind = k
  types : image.input.types = ty

abbrev Row (g : Checked) (l : Native.Lowering) := Σ name,Image g l name

def Site.read? (ty : Types) (k : Kind) (row : Row g l) : Option (Site g l ty k) :=
  if h : row.2.input.kind = k ∧ row.2.input.types = ty then some ⟨row.1,row.2,h.1,h.2⟩ else none

structure Family (g : Checked) (l : Native.Lowering) (ty : Types) where
  start : Site g l ty .begin_
  pop : (back : Bool) → Site g l ty (.pop back)
  count : Site g l ty .count
  view : Site g l ty .view
  recover : Site g l ty .finish

def Family.read? (ty : Types) (rows : List (Row g l)) : Option (Family g l ty) := do
  let get := fun k => rows.findSome? (Site.read? ty k)
  let start ← get .begin_
  let front ← get (.pop false)
  let back ← get (.pop true)
  let count ← get .count
  let view ← get .view
  let finish ← get .finish
  return ⟨start,(fun b => match b with | false => front | true => back),count,view,finish⟩

abbrev Disposable (g : Checked) (l : Native.Lowering) (ty : Types) := Site g l ty .close

abbrev Finalizer (g : Checked) (l : Native.Lowering) (ty : Types) := Site g l ty .discard

def disposable? (ty : Types) (rows : List (Row g l)) : Option (Disposable g l ty) := rows.findSome? (Site.read? ty .close)
def finalizer? (ty : Types) (rows : List (Row g l)) : Option (Finalizer g l ty) := rows.findSome? (Site.read? ty .discard)

theorem Site.product (a : Site g l ty m) (b : Site g l ty n) : a.image.product.unit = b.image.product.unit :=
  Except.ok.inj (a.image.product.issued.symm.trans b.image.product.issued)

end ViveProofs.Renderer.Compaction.Drain
