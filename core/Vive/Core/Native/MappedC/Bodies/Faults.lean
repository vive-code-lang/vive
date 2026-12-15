-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Group
import Vive.Core.Declarations.Linked
import Vive.Core.Reference.FrameOccupancy.Composition.Reader

/-! A negative status runs passive cleanup in the worker and each
suspended caller. Ordinary groups keep their no-fault guarantee. -/
namespace Vive.Core.Native.MappedC.Bodies.Faults
open Vive.C.Mapped
open Reference.FrameOccupancy

inductive Bound : Context → Nat → Instr → Body.Block → Prop where
  | fault : Bound w pc .fault (.negative drops)

def reader : Extension.Reader Bound := fun _ _ i b =>
  match i,b with
  | .fault,.negative _ => some ⟨.fault⟩
  | _,_ => none

def passive (rs : List Record) (p : CheckedProc) :=
  p.decl.slots.all fun slot => decide (slot.ty.useParams rs .forget = some [])

def traps (w : Body.Function) := w.blocks.any (fun (_,b) => b matches .negative _)

def routes (u : Inventory) (w : Context) : Body.Block → Bool
  | .call site => !(Body.find u.unit site.symbol).any traps || Body.handles w.worker site
  | _ => true

def supports (u : Inventory) (w : Context) :=
  (!traps w.worker || passive u.graph.records w.proc) && w.worker.blocks.all (routes u w ∘ Prod.snd)

structure Image (graph : Checked) (name symbol : String) (unit_ : Vive.C.TranslationUnit) where
  group : Group (unitInventory graph unit_) (name,symbol) Bound
  exits : group.keys.all (fun k => ((unitInventory graph unit_).lookup k).any (supports (unitInventory graph unit_)))
  frame : Composition.Certificate graph.declarations graph name

def inspect (graph : Checked) (name symbol : String) (unit_ : Vive.C.TranslationUnit) :
    Result (Image graph name symbol unit_) := do
  let u := unitInventory graph unit_
  let g ← group u (name,symbol) Bound reader
  if ok : g.keys.all (fun k => (u.lookup k).any (supports u)) then
    let .ok f := Composition.certify graph.declarations graph name
      | throw "negative worker return needs a typed frame"
    return ⟨g,ok,f⟩
  else throw "negative worker status requires passive cleanup in every caller"

end Vive.Core.Native.MappedC.Bodies.Faults
