-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Declarations.Ranges
import ViveProofs.Parser.Modules.Graph
import ViveProofs.Effects.Package.Manifest.Origin

/-! The source text read for an acquired implementation file is the
    text seen by its parser. A public value definition occupies a
    definite interval in that text, also in a mixed source file. -/
namespace ViveProofs.Effects.Package.Manifest
open Vive.Surface Vive.Surface.Package
open ViveProofs.Parser.Declarations (ValueDefinition Closing parseModule_document_iff)
open ViveProofs.Parser.Modules (Context readModuleParts_iff)
open Grammar.Lexer (Window)
variable {M : Type → Type} [Monad M] [MonadExceptOf IO.Error M] {o : Observation M}

theorem Admitted.file (h : Admitted o r b) (mem : e ∈ b.events) (got : e.file.parsed = some u) :
    o.Returns (r.read e.file.disk) (e.path,e.file.contents) ∧ Read true e.file.disk e.path e.file.contents u := by
  obtain ⟨⟨mode,file⟩,_,name,src⟩ := h.events.arrays.mem_right (show e ∈ b.events.toArray by simpa using mem)
  rw [name]
  cases mode
  · cases got.symm.trans src.2
  · exact ⟨src.1,src.2.read got⟩

theorem Captured.file_read (h : Captured o pkg ordinary specs docs trace i) (mem : file ∈ i.units) (has : file.parsed = some u) :
    ∃ path, o.Returns (trace.access.read file.disk) (path,file.contents) ∧ Read true file.disk path file.contents u := by
  obtain ⟨b,stored,e,event,rfl⟩ := h.file_iff.mp mem
  exact ⟨_,(h.catalog.admitted b stored).file event has⟩

def Extent (text : String) (d : Decl) :=
  d.span.1.text = "pub" ∧ Closing d.value d.span.2 ∧ Window (.atPosition 1 1) text.toList d.span.1 d.span.2

theorem mixed_window (read : readModuleParts file text path role = .ok parts)
    (mem : d ∈ parts.values.declarations) (pub : d.isPublic) (body : ValueDefinition d.value) : Extent text d := by
  cases readModuleParts_iff.mp read with
  | explicit_ => simp [ViveProofs.Parser.Modules.interfaceOf] at mem
  | paired _ input form =>
    have ctx := Context.ofMixed input
    obtain ⟨src,_,span,item,_⟩ := form.member ctx mem
    have range := item.range (ctx.next span).ordinary (ctx.next span).marked pub body
    rw [span.tokens] at range
    obtain ⟨open_,close_,i,j,lt,start,stop⟩ := range
    exact ⟨open_,close_,(Grammar.Lexer.Scan.windows input).window lt start stop close_.real⟩

theorem Read.window (src : Read body file path text u) (mem : d ∈ u.declarations) (pub : d.isPublic) (stmt : ValueDefinition d.value) :
    Extent text d := by
  cases body
  · exact (parseModule_document_iff.mp src).window mem pub stmt
  rcases src with normal|⟨_,mixed⟩
  · exact (parseModule_document_iff.mp normal).window mem pub stmt
  · exact mixed_window mixed mem pub stmt

end ViveProofs.Effects.Package.Manifest
