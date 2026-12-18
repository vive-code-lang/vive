-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Requirements.Permissions
import Vive.Core.Typing.Allocation.Windows

/-! A value copied directly or projected from a place has the
    structural duplicate permission for its destination type. -/
namespace Vive.Core.Check.OperandScope
open Typing

def Copies (g : Env) : Op → Prop
  | .scalar i (.copy _) | .scalar i (.project ..) => Requirements.Valid g.records .duplicate (g.ty i)
  | _ => True

theorem Copies.valid (h : Copies g (.scalar i e)) (grant : (.duplicate,t) ∈ usedBy g (.scalar i e)) : Requirements.Valid g.records .duplicate t := by
  cases e <;> try contradiction
  all_goals cases (Prod.mk.inj (List.mem_singleton.mp grant)).2; exact h

theorem Copies.remap (copies : Copies g op) (r : ReadMap) : Copies g (r.operation op) := by
  cases op <;> try exact copies
  case scalar _ expr => cases expr <;> exact copies
  all_goals try trivial
  all_goals rename_i inner; cases inner <;> trivial

theorem copies_place (valid : Requirements.Valid g.records .duplicate (g.ty dst)) : Copies g (Op.readPlace dst src t path) := by
  unfold Op.readPlace
  split
  · exact valid
  split <;> first | trivial | exact valid

end Vive.Core.Check.OperandScope
