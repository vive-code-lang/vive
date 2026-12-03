-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Operations.BodySyntax
import ViveProofs.Parser.Declarations.Sentinel

/-! Project a complete, validated private operation to its retained
source tokens. Only the operation reader's appended end marker is
removed. -/
namespace ViveProofs.Parser.Operations
open Vive.Surface (Token)
open Grammar (Derives Supplies)
open Declarations (Terminated excludesSentinel closed_segment)

private theorem marked (clean : ∀ tok ∈ ts.toList, tok.text ≠ "<eof>") :
    Terminated (start path ts).tokens := by
  constructor
  · simp [start]
  · intro i tok at_
    by_cases last : i = ts.size
    · simp [start,last] at at_
      simp [start,last,←at_]
    · have at' : ts[i]? = some tok := by simpa [start,Array.getElem?_push,last] using at_
      have member : tok ∈ ts.toList := List.mem_iff_getElem?.mpr ⟨i,by simpa using at'⟩
      simp [start,last,clean tok member]

theorem Captured.derives (h : Captured path ts op) (valid : ValidDeclaration op)
    (rules : Supplies g operationShapes) (safe : excludesSentinel g)
    (clean : ∀ tok ∈ ts.toList, tok.text ≠ "<eof>") :
    Derives g Grammar.Lexical.vocabulary (.ref "declaration") ts.toList := by
  obtain ⟨t,decl,eof⟩ := h
  have plain : PlainNames (start path ts) := by
    intro n h
    simpa [Named,Vive.Surface.Cursor.hasPlace,start] using h
  have syn := decl.syntax valid rules plain
  simpa [start] using (closed_segment syn safe rfl eof (marked clean)).2

end ViveProofs.Parser.Operations
