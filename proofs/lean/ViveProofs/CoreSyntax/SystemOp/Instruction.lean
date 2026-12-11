-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Decode.Words
import ViveProofs.CoreSyntax.SystemOp.Meaning
import ViveProofs.CoreSyntax.SystemOp.Family

/-- No System operation is an immediate branch, return or fault. -/
private def controls := ["return","branch","jump","fault"]

namespace ViveProofs.CoreSyntax.SystemOp
open Vive.Core

private theorem ordinary (c : Command) : c.opcode ∉ controls := by
  have table : ((families.flatMap Family.verbs).any controls.contains) = false := by decide
  have mem : c.opcode ∈ families.flatMap Family.verbs := List.mem_flatMap.mpr ⟨_,c.member,c.verb⟩
  have no := List.any_eq_false.mp table _ mem
  simpa using no

private theorem not_direct (c : Command) (tail : List String) : ¬Decode.Direct (c.words ++ tail) := by
  have fast {ws : List String} (d : Decode.Direct ws) : ws.headD "" ∈ controls := by
    obtain ⟨_,h⟩ := d
    cases h <;> simp [controls]
  exact fun h => ordinary c (fast h)

theorem instruction_iff (c : Command) (cut : CoreSyntax.Cut Decode.operand line.words c.words edge.words)
    (source : line.literalTable = none) :
    Check.resolveLine p s labels size pc line none = .ok ins ↔
      ∃ op, Meaning s c op ∧ Decode.Connected labels size pc op edge ins := by
  have plain : ¬Decode.Direct line.words := by rw [cut.source]; exact not_direct c _
  rw [Decode.operand_iff plain cut]
  have off : Vive.Source.LayoutQuery.fromOp? (c.words.headD "") = none := by
    have table : ∀ k ∈ families.flatMap Family.verbs, Vive.Source.LayoutQuery.fromOp? k = none := by decide
    exact table c.opcode (List.mem_flatMap.mpr ⟨_,c.member,c.verb⟩)
  simp only [source,Decode.Primitive,Decode.unmeasured off,resolve_iff]

end ViveProofs.CoreSyntax.SystemOp
