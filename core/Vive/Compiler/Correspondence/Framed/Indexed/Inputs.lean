-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Framed.Indexed.Prepare
import Vive.Core.Check.Flow
import Vive.Core.Reference.FrameOccupancy.Composition.Frames
import Vive.Core.Reference.FrameOccupancy.Ready.Operands
import Vive.Core.Declarations.Linked

/-! The active frame realizes these slot facts. At the position
    following operand evaluation they identify the entire set of
    inputs for a typed view assignment, before any projection. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core Reference
open FrameOccupancy.Composition (Rows state factsAt WordOperand)

def states (graph : Checked) (q : CheckedProc) : Rows :=
  ((Check.flowStates graph.declarations q.decl q.code graph.withoutErr (CallFrame.infer graph)).toOption.getD #[])

structure Sites (p : Frame.Order.Program) (q : CheckedProc) where
  pcs : Frame.Order.Positions p q
  checks : Frame.Lifetime.Checks p q
  rows : Thunk Rows
  flow : rows.get = Indexed.states p.graph q

abbrev Sites.states (sites : Sites p q) := sites.rows.get

def Sites.ofPositions (pcs : Frame.Order.Positions p q) (checks : Frame.Lifetime.Checks p q) : Sites p q :=
  ⟨pcs,checks,deferredIndex (fun _ => Indexed.states p.graph q),rfl⟩

def Sites.homes (sites : Sites p q) := sites.pcs.homes.val

theorem Sites.known (sites : Sites p q) (pc : Nat) : sites.homes pc = Frame.Homes.known q pc :=
  congrFun sites.pcs.homes.property pc

def Sites.each (table : Sites p q) (label : Nat) (claim : Nat → Prop) (get : ∀ i, Result (PLift (claim i))) :
    Result (PLift (∀ pc, Frame.Order.Reached p q label pc → claim pc)) := do
  let all ← Certification.all get (table.pcs.lookup label)
  return ⟨fun pc h => all.down pc ((table.pcs.reached label pc).mpr h)⟩

abbrev Usable (a : Assignment) (graph : Checked) (q : CheckedProc) (rows : Rows) (pc root : Nat) :=
  (state rows pc).size = q.decl.slots.length →
    let facts := factsAt graph.records q.decl rows pc
    facts[root]!.fits .bytes ∧ facts[a.item]!.present = some true ∧ ∀ i ∈ a.indices, WordOperand facts i.value.saved

def Supplied (a : Assignment) (slots : Slots) (root : Nat) :=
  (∃ v, readByteView slots root = .ok v) ∧ (∃ item, liveAt slots a.item = .ok item) ∧
    ∀ i ∈ a.indices, ∃ n, readArg slots i.value.saved = .ok n

end Vive.Compiler.Correspondence.Framed.Indexed
