-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Compiler.Correspondence.Framed.Indexed.Prepare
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
  states : Rows
  flow : states = Indexed.states p.graph q

def sites (p : Frame.Order.Program) (q : CheckedProc) : Result (Sites p q) := do
  return ⟨←Frame.Order.positions p q, states p.graph q,rfl⟩

private def verify (index : Nat) (claim : Nat → Prop) (get : ∀ i, Result (PLift (claim i))) :
    (sites : List (Nat × Nat)) → Result (PLift (∀ pc, (index,pc) ∈ sites → claim pc))
  | [] => .ok ⟨by simp⟩
  | (i,pc)::sites => do
    let tail_ ← verify index claim get sites
    if h : index = i then
      let at_ ← get pc
      return ⟨by
        intro k mem
        rcases List.mem_cons.mp mem with same|seen
        · cases (Prod.mk.inj same).2
          exact at_.down
        · exact tail_.down _ seen⟩
    else return ⟨fun k mem => tail_.down k ((List.mem_cons.mp mem).resolve_left (fun eq => h (Prod.mk.inj eq).1))⟩

def Sites.each (table : Sites p q) (label : Nat) (claim : Nat → Prop) (get : ∀ i, Result (PLift (claim i))) :
    Result (PLift (∀ pc, Frame.Order.Reached p q label pc → claim pc)) := do
  let all ← verify label claim get table.pcs.val
  return ⟨fun pc h => all.down pc ((table.pcs.property label pc).mpr h)⟩

abbrev Usable (a : Assignment) (graph : Checked) (q : CheckedProc) (rows : Rows) (pc root : Nat) :=
  (state rows pc).size = q.decl.slots.length →
    let facts := factsAt graph.records q.decl rows pc
    facts[root]!.fits .bytes ∧ facts[a.item]!.present = some true ∧ ∀ i ∈ a.indices, WordOperand facts i.value.saved

def Supplied (a : Assignment) (slots : Slots) (root : Nat) :=
  (∃ v, readByteView slots root = .ok v) ∧ (∃ item, liveAt slots a.item = .ok item) ∧
    ∀ i ∈ a.indices, ∃ n, readArg slots i.value.saved = .ok n

open FrameOccupancy

theorem Usable.operands {g : Checked} {q : CheckedProc} {pc : Nat} {slots : Slots}
    (h : Usable a g q (states g q) pc receiver) (size : slots.size = q.decl.slots.length)
    (cert : Composition.Certificate g.declarations g name hosted) (resolved : g.findProc? name = some top)
    (ok : Composition.Inputs g.records top.decl args)
    (path : Provider.Current g policy (Composition.Supply g.records) top (entrySlots top args) ⟨q,pc,slots⟩ ks) :
    Supplied a slots receiver := by
  obtain ⟨rows,found,realizes,_,held⟩ := Composition.suppliedCurrent cert resolved ok path
  rw [states,found] at h
  obtain ⟨v,x,indices⟩ := h (realizes.size_eq.trans size)
  exact ⟨held.byteView v,held.live x,fun i mem => held.word (indices i mem)⟩

end Vive.Compiler.Correspondence.Framed.Indexed
