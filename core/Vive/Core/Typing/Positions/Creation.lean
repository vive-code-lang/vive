-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Parents

/-! Every operation that creates a position obtains its declared
    descriptors live and outside the operands consumed by the same transfer. -/
namespace Vive.Core.Typing

variable {g : Env} {op : Op} {f : Frame} {i j : Nat} {src : Roots}

def Needed (f : Frame) (op : Op) (j : Nat) := Holds f j true ∧ (.take,j) ∉ (operands op).1

theorem PositionWrite.parents (scope_ : PositionScope g) (old : Positioned g f)
    (types : HasOperands g op) (reads : Reads g f op) (open_ : OpenFields g op)
    (write : PositionWrite op i) (owns : (g.ty i).isLoan = false) (root : g.roots i = some src)
    (parent : j ∈ src.roots) : Needed f op j := by
  have loan := (scope_.signature.parent scope_.layout (roots_bound root) owns root parent).2
  have shape := types.1
  have duty := reads.2.2.2
  cases write with
  | @claim _ view idx =>
    have addr : (.address,view) ∈ (operands (.destination (.claim i view idx))).1 := by
      cases idx <;> exact .head _
    have ticket : Ticket g i view := shape
    cases Option.some.inj (root.symm.trans (ticket.parent scope_.signature scope_.layout (types.2.1 _ addr)))
    cases List.mem_singleton.mp parent
    refine ⟨(reads.2.1 _ addr).1,fun port => ?_⟩
    have edit := take_edit port
    delta_facts at edit
  | pack | inject =>
    have first_ := (duty.1 _ (Option.mem_toList.mpr root)).1 _ parent
    refine ⟨first_.1,fun port => first_.2 ?_⟩
    simpa [group] using take_edit port
  | @move a _ =>
    have input : (.take,a) ∈ (operands (.move a i)).1 := .tail _ (.head _)
    have before := old.move scope_.signature (types.2.1 _ input) shape.2.1 owns root (duty _ (Option.mem_toList.mpr root))
    refine ⟨before j parent,fun port => ?_⟩
    have edit := take_edit port
    delta_facts at edit
    rw [edit,←shape.2.1,owns] at loan
    contradiction
  | unpack field | branch field =>
    refine ⟨Product.opened duty open_ field owns root parent,fun port => ?_⟩
    have edit := take_edit port
    simp [group] at edit
    subst j
    first | rw [fields_own shape.2] at loan | rw [payload_owns shape.2] at loan
    contradiction

theorem Assignment.parents (scope_ : PositionScope g) (old : Positioned g f)
    (types : HasOperands g op) (reads : Reads g f op) (open_ : OpenFields g op) (copy : NoScopedCopies g op)
    (edit : Assignment g f op ok i v) (owns : (g.ty i).isLoan = false) (root : g.roots i = some src)
    (occupied_ : occupied v) (parent : j ∈ src.roots) : Needed f op j := by
  cases edit with
  | called arg _ =>
    obtain ⟨d,found,app⟩ := types.1
    simp only [found,Option.getD_some] at arg
    have supplied := (reads.arguments found).position scope_.signature scope_.nominals (scope_.headers _ _ found)
      app arg owns root j parent
    refine ⟨supplied,fun port => ?_⟩
    have taken := take_edit port
    simp at taken
  | write port =>
    have issued := position_write scope_.signature scope_.nominals copy types.1 owns root port
    exact issued.parents scope_ old types reads open_ owns root parent
  | cleanup | clear => contradiction
  | take _ => rw [takeState_empty] at occupied_; contradiction

end Vive.Core.Typing
