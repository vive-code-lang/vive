-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Trees
import ViveProofs.Parser.Operations.Slice

/-! Every value module with validated private operations has a
    derivation in the paired S0 grammar. The derivation includes the
    complete role continuations in the original token stream. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Decl ParsedModule parseModule)
open Grammar (Derives Supplies)
open Grammar.Lexical (vocabulary)
open Operations (Retains Validated)

private theorem immediate (h : Unframed d.value) (none_ : ¬∃ ts, Retains d ts) : OrdinaryValue d.value := by
  cases eq : d.value <;> try trivial
  case function fn =>
    cases body : fn.body <;> simp [OrdinaryValue,Immediate,body]
    case framed => simp [eq,Unframed,body] at h
    case operation => exact none_ ⟨_,fn,eq,body⟩

theorem ModuleForm.checked (h : ModuleForm parserBodies path .source (start path ts) m t)
    (unframed : WithoutFrames m.declarations.toList) (ops : Validated path m) (ok : ProgramRules g)
    (blocks : Blocks g (start path ts)) (marked : Terminated ts) :
    t.pos+1 = ts.size ∧ Derives g vocabulary (.ref "program") ts.toList.dropLast := by
  have forms : Supplies g declShapes := fun n r mem => ok.shapes n r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem))
  have view : ∀ d ∈ m.declarations.toList, ProjectionAt g path (start path ts) d := by
    intro d member u v span item
    have plain := unframed d member
    by_cases body : ∃ ts, Retains d ts
    · obtain ⟨raw,retains⟩ := body
      have term : Terminated u.tokens := by rw [span.tokens]; exact marked
      exact ⟨item.span plain,item.checkedOperation retains (Array.mem_toList.mp member) ops ok.operations ok.sentinel term⟩
    · exact projection_plain (immediate plain body) forms blocks start_plain rfl span item
  have form := h.project start_plain ok.shapes view
  exact closed_segment (form.grant (ok.shapes "program" (.ref "value-program") (by simp [programShapes])))
    ok.sentinel rfl h.eof marked

theorem SourceModule.checked (tree : SourceModule path text .source m) (ops : Validated path m)
    (rules : ProgramRules g) : Grammar.Lexer.Syntax g "program" path text (readerProfile path text) := by
  obtain ⟨ts,t,input,ast⟩ := tree
  obtain ⟨item,unframed⟩ := (module_tree (source_ordinary input)).mpr ast
  have derives := item.checked unframed ops rules (source_blocks rules input) (terminated input)
  exact Grammar.Lexer.sentence_iff.mp (reader_sentence input rules.closed derives.2)

theorem parseModule_checked (read : parseModule path text = .ok m)
    (ops : Vive.Surface.Operations.checkModule path m catalog options = .ok units)
    (unframed : WithoutFrames m.declarations.toList) (rules : ProgramRules g) :
    Grammar.Lexer.Syntax g "program" path text (readerProfile path text) :=
  (parseModule_tree_iff.mp ⟨read,unframed⟩).checked (Operations.validated ops) rules

end ViveProofs.Parser.Declarations
