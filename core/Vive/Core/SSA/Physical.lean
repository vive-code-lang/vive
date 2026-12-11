-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.IR
import Vive.Core.IR.ReadMap

/-! A graph for executing an already allocated frame during translation
    validation. Its reads refer to physical slot numbers. -/
namespace Vive.Core.SSA

private def place (_ : IR.Role) (i : Nat) := Binding.place ⟨i⟩

private def word : Arg → Word
  | .reg i => .load ⟨i⟩
  | .lit n => .literal n

private def mapped : Core.Instr → SSA.Instr
  | .step op y n => .step (op.mapOperands place word) y n
  | .jump dst => .jump dst
  | .ret ok => .ret ok
  | .fault => .fault

private def raw (i : Core.Instr) : Site := {instruction := mapped i}

private theorem exact_read (s : Site) : (fun role i => s.lowerBinding role (place role i)) = (fun _ => id) := by
  funext r i; cases r <;> rfl

private theorem exact_word (s : Site) : s.lowerWord ∘ word = id := by
  funext a; cases a <;> rfl

private theorem exact_instruction (i : Core.Instr) : (raw i).lower = i := by
  cases i <;> try rfl
  rename_i op y n
  let site := raw (.step op y n)
  change IR.Instruction.step ((op.mapOperands place word).mapOperands site.lowerBinding site.lowerWord) y n = _
  rw [Operation.mapOperands_comp,exact_read,exact_word,Operation.mapOperands_identity]

/-- The source instructions already are the allocation. Only the SSA
    sites have to be built for translation validation. -/
def physical (code : Array Core.Instr) (calls : Signatures := {}) :=
  have lowered : code = (code.map raw).map Site.lower := by
    rw [Array.map_map,show Site.lower ∘ raw = id from funext exact_instruction,Array.map_id]
  Graph.allocated (code.map raw) code lowered #[] #[] #[] calls

theorem physical_frame (code : Array Core.Instr) (calls : Signatures) : (physical code calls).frame = code := rfl

end Vive.Core.SSA
