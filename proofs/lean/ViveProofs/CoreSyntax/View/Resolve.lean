-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.View.Dispatch
import ViveProofs.CoreSyntax.Decode.Words

namespace ViveProofs.CoreSyntax
open Vive.Core

/-- A complete physical views instruction, with its operands separated
    from a continuation and no materialized literal table. -/
theorem view_instruction_iff (cut : Cut Decode.operand line.words ("views" :: owner :: args) edge.words)
    (source : line.literalTable = none) :
    Check.resolveLine p s labels size pc line none = .ok ins ↔
      ∃ slot tree, Index (s.decl.slots.map (·.name)) owner slot ∧ View.Form args tree ∧
        Decode.Connected labels size pc (.bank (.views slot tree)) edge ins := by
  have plain : ¬Decode.Direct line.words := by
    have head : line.words.head? = some "views" := by rw [cut.source]; rfl
    rintro ⟨_,h⟩
    generalize line.words = raw at head h
    cases h <;> simp at head
  rw [Decode.operand_iff plain cut]
  have off : Vive.Source.LayoutQuery.fromOp? (("views" :: owner :: args).headD "") = none := rfl
  simp only [source,Decode.Primitive,Decode.unmeasured off,resolve_views_iff]
  constructor
  · rintro ⟨_,⟨_,_,index,h,rfl⟩,edge_⟩
    exact ⟨_,_,index,h,edge_⟩
  · rintro ⟨_,_,index,h,edge_⟩
    exact ⟨_,⟨_,_,index,h,rfl⟩,edge_⟩

end ViveProofs.CoreSyntax
