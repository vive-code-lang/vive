-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.StorageOp.Cases
import ViveProofs.CoreSyntax.StorageOp.Forms

/-! Match an opcode and arity in the grammar sections handled by
    a reader. A matching signature witnesses a full catalog form. -/
namespace ViveProofs.CoreSyntax.StorageOp

private def candidate (domain : List Section) (key : String) (count : Nat) : Option Family :=
  (domain.flatMap Section.families).find? fun f =>
    f.verbs.contains key && (f.extra.isSome || f.args.length == count)

def Operands (domain : List Section) (key : String) (args : List String) :=
  match candidate domain key args.length with
  | some f => Fits f.args f.extra args
  | none => False

private theorem selected_section (h : Operands domain key args) :
    ∃ section_ ∈ domain, section_.accepts (key::args) := by
  unfold Operands at h
  split at h
  · rename_i f eq
    unfold candidate at eq
    obtain ⟨section_,inside,mem⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some eq)
    have hit := List.find?_some eq
    exact ⟨section_,inside,f,mem,List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp hit).1,h⟩
  · exact h.elim

theorem form_of_operands (known : domain ⊆ sections) (h : Operands domain key args) : Form (key::args) := by
  obtain ⟨section_,mem,accepted⟩ := selected_section h
  exact ⟨section_,known mem,accepted⟩

theorem accepts_of_operands (h : Operands [section_] key args) : section_.accepts (key::args) := by
  obtain ⟨_,mem,accepted⟩ := selected_section h
  rwa [List.mem_singleton.mp mem] at accepted

macro "form_cases " spec:ident " in " groups:ident,+ " on " ws:ident " as " h:ident : tactic =>
  `(tactic|
    (have domain : [$groups,*] ⊆ sections := by simp [sections,moreOps]
     rcases ($ws:ident) with _ | ⟨k,t⟩
     · exact False.elim
     operand_cases $spec on k as $h
     all_goals apply form_of_operands domain))

end ViveProofs.CoreSyntax.StorageOp
