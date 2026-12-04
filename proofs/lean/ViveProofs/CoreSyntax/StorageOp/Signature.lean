-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Forms

/-! The opcode and arity select a candidate signature from the
    catalog. Satisfying that signature establishes a full form. -/
namespace ViveProofs.CoreSyntax.StorageOp

def candidate (key : String) (count : Nat) : Option Family :=
  (sections.flatMap Section.families).find? fun f =>
    f.verbs.contains key && (f.extra.isSome || f.args.length == count)

def Operands (key : String) (args : List String) :=
  match candidate key args.length with
  | some f => Fits f.args f.extra args
  | none => False

theorem form_of_operands (h : Operands key args) : Form (key::args) := by
  unfold Operands at h
  split at h
  · rename_i f eq
    unfold candidate at eq
    obtain ⟨section_,known,mem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some eq)
    have hit := List.find?_some eq
    exact ⟨section_,known,f,mem,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hit).1,h⟩
  · exact h.elim

end ViveProofs.CoreSyntax.StorageOp
