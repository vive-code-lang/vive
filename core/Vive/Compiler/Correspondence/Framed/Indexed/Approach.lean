-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition
import Vive.Compiler.Correspondence.Framed.Indexed.Inputs
import Vive.Core.Reference.FrameOccupancy.Ready

/-! Several physical positions can implement one lexical boundary.
    Follow inserted control transfers and record rearrangements to
    the instruction that consumes the operands. -/
namespace Vive.Compiler.Correspondence.Framed.Indexed
open Core Reference FrameOccupancy

abbrev Runnable (g : Checked) (q : CheckedProc) (pc : Nat) (op : Op) (rows : Composition.Rows) :=
  (Composition.state rows pc).size = q.decl.slots.length →
    Composition.Ready g.records (Composition.factsAt g.records q.decl rows pc) op

inductive Approach (p : Frame.Order.Program) (q : CheckedProc) (site : Nat) (claim : Nat → Prop) : Nat → Prop where
  | here (result : claim pc) : Approach p q site claim pc
  | jump (hit : q.code[pc]? = some (.jump dst)) (at_ : Frame.Order.Reached p q site dst)
      (rest : Approach p q site claim dst) : Approach p q site claim pc
  | transfer (hit : q.code[pc]? = some (.step op dst dst)) (aux : Frame.Order.emitted p q site op = true)
      (ready : Runnable p.graph q pc op (states p.graph q)) (at_ : Frame.Order.Reached p q site dst)
      (rest : Approach p q site claim dst) :
      Approach p q site claim pc

private def nextSite (table : Sites p q) (site pc : Nat) : Result (PLift (Frame.Order.Reached p q site pc)) :=
  if hit : (site,pc) ∈ table.pcs.val then .ok ⟨(table.pcs.property site pc).mp hit⟩
  else .error "the transfer leaves the lexical lookup"

def approach (p : Frame.Order.Program) (q : CheckedProc) (t : Sites p q) (site : Nat)
    (claim : Nat → Prop) (get : ∀ pc, Result (PLift (claim pc))) :
    Nat → (pc : Nat) → Result (PLift (Approach p q site claim pc))
  | 0,_ => .error "cycle before the indexed operation"
  | fuel+1,pc =>
    match loc : q.code[pc]? with
    | some (.jump dst) => do
      let rest ← approach p q t site claim get fuel dst
      return ⟨.jump loc (← nextSite t site dst).down rest.down⟩
    | some (.step op dst n) => do
      if aux : n = dst ∧ Frame.Order.allowed p.script site op = true then
        if ready : Runnable p.graph q pc op t.states then
          let rest ← approach p q t site claim get fuel dst
          have at_ : q.code[pc]? = some (.step op dst dst) := by rwa [aux.1] at loc
          have permitted := Frame.Order.emitted_iff.mpr ⟨aux.2,_,_,Array.mem_toList.mpr (Array.mem_of_getElem? at_)⟩
          return ⟨.transfer at_ permitted (t.flow ▸ ready) (← nextSite t site dst).down rest.down⟩
        else throw s!"unavailable operand before indexed operation at {pc}"
      else return ⟨.here (←get pc).down⟩
    | _ => .error s!"missing indexed operation at {pc}"

end Vive.Compiler.Correspondence.Framed.Indexed
