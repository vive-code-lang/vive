-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Selection
import Vive.Core.IR.ReadMap

/-! A source meaning in a fixed physical frame lowers back to the
    instructions, operands and edges used to construct that frame. -/
namespace Vive.Compiler.Correspondence.Selection
open Core

private theorem identity (op : Op) : op.mapOperands (fun _ i => i) id = op := by
  cases op <;> try rfl
  case' destination op | object op | host op | protocol op | bank op => cases op <;> try rfl
  case scalar d expr => cases expr <;> rfl
  case openWindow w => cases w; rename_i d src start count series; cases series <;> rfl
  all_goals simp [Id.run, Operation.mapOperands, Operation.traverse, List.mapM_id]

theorem physical_code : (physical d xs cleanup occupancy).code = xs := by
  let place := fun (_ : IR.Role) (i : Nat) => SSA.Binding.place ⟨i⟩
  let word := fun a : Arg => match a with | .reg i => SSA.Word.load ⟨i⟩ | .lit n => SSA.Word.literal n
  let mapped := fun ins : Instr => match ins with
    | .step op yes no => IR.Instruction.step (op.mapOperands place word) yes no
    | .jump dst => .jump dst | .ret ok => .ret ok | .fault => .fault
  let lift := fun i => ({instruction := mapped i} : SSA.Site)
  have slots (s : SSA.Site) : (fun role i => s.lowerBinding role (place role i)) = fun _ i => i := by
    funext role i
    cases role <;> rfl
  have args (s : SSA.Site) : s.lowerWord ∘ word = id := by
    funext a
    cases a <;> rfl
  have same : SSA.Site.lower ∘ lift = id := by
    funext ins
    cases ins <;> try rfl
    rename_i op y z
    let s := lift (.step op y z)
    change IR.Instruction.step ((op.mapOperands place word).mapOperands s.lowerBinding s.lowerWord) y z = _
    rw [Operation.mapOperands_comp, slots, args, identity]
    rfl
  change (xs.map lift).map SSA.Site.lower = xs
  rw [Array.map_map, same, Array.map_id]

end Vive.Compiler.Correspondence.Selection
