-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Trees
import ViveProofs.Parser.Frames.ValueDecl

/-! Complete value-reader relation on original text, including physical
    procedures exposed as values. Frame body lowering occurs at the
    frame stage specified by Frames.Framed. All other declaration
    bodies use the independent syntax judgments. -/
namespace ViveProofs.Parser.Declarations
open Vive.Surface (Token Cursor ModuleRole ParsedModule parseModule)
open Grammar.Lexer (ParserInput)

theorem Terminated.at (h : Terminated s.tokens) (word : (token s).text ≠ "<eof>") : Frames.Live s := by
  apply Frames.live_of_end h
  by_cases here : s.pos < s.tokens.size
  · exact here
  have past := Array.getElem?_eq_none (show s.tokens.size ≤ s.pos by omega)
  have last := h.back
  cases e : s.tokens.back? <;> simp [e] at last
  simp [token,past,Array.back!_eq_back?,e,last] at word

theorem frame_meaning (h : Terminated ts) : FrameMeaning Frames.Framed (fun _ => True) ts := by
  refine ⟨fun _ => trivial,?_,fun f => f.span⟩
  intro path s name v t eq proc
  have ready := (show Terminated s.tokens from eq.symm ▸ h).at (by simp [proc.1])
  simpa only [parserBodies,and_true] using (Frames.framed_iff (path := path) (v := (name,v)) (t := t) ready)

def completeBodies := treeBodies Frames.Framed

theorem item_complete (ctx : Parser.Ordinary s) (h : Terminated s.tokens) :
    Item parserBodies path role s d t ↔ Item completeBodies path role s d t := by
  simpa only [completeBodies,and_true] using item_tree (path := path) (role := role) (d := d) (t := t) ctx (frame_meaning h)

theorem Item.completeSpan (read : Item completeBodies path role s d t)
    (ctx : Parser.Ordinary s) (marked : Terminated s.tokens) : Span s t :=
  ((item_complete ctx marked).mpr read).supportedSpan (frame_meaning marked) trivial

theorem complete_iff (ctx : Parser.Ordinary s) (h : Terminated s.tokens) :
    ModuleForm parserBodies path role s m t ↔ ModuleForm completeBodies path role s m t := by
  simpa [completeBodies] using module_meaning (path := path) (role := role) (output := m) (t := t) ctx (frame_meaning h)

def Document (path text : String) (role : ModuleRole) (result : ParsedModule) :=
  ∃ ts t, ParserInput path text false ts ∧ ModuleForm completeBodies path role (start path ts) result t

theorem parseModule_document_iff : parseModule path text role = .ok m ↔ Document path text role m := by
  rw [source_iff]
  constructor
  · rintro ⟨ts,t,input,read⟩
    exact ⟨ts,t,input,(complete_iff (source_ordinary input) (terminated input)).mp read⟩
  · rintro ⟨ts,t,input,tree⟩
    exact ⟨ts,t,input,(complete_iff (source_ordinary input) (terminated input)).mpr tree⟩

theorem Document.unique (h : Document path text role m) (k : Document path text role n) : m = n :=
  Except.ok.inj ((parseModule_document_iff.mpr h).symm.trans (parseModule_document_iff.mpr k))

theorem Document.value_iff (h : Document path text role m) :
    SourceModule path text role m ↔ WithoutFrames m.declarations.toList := by
  rw [←parseModule_tree_iff,parseModule_document_iff]
  simp [h]

end ViveProofs.Parser.Declarations
