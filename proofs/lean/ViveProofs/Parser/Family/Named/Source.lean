-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Named.Call
import ViveProofs.Parser.Family.Block.Capture

/-! Character-level syntax for a definition header or a use. The
    closing parenthesis or brace consumes the last ordinary token of the
    complete mixed scan of the physical line. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.DeclarationFamily (readLine header application)

namespace Declared

theorem header_iff : readLine (header stmts) path row lineNum = .ok pair ↔ Document (Signature stmts false) path row lineNum pair :=
  readLine_iff signature_iff

theorem definition_read : readLine (Frame.DeclarationFamily.reader kind assembly exported) path row n = .ok out ↔
    Document (Definition kind assembly exported) path row n out :=
  readLine_iff definition_iff

theorem application_iff : application path row lineNum fs stmts = .ok out ↔ Document (UseSpec fs stmts) path row lineNum out :=
  readLine_iff call_iff

theorem Document.distinct (h : Document (Signature statements assembly) path row lineNum pair) : (pair.2.map (·.key)).toList.Nodup := by
  obtain ⟨_,_,_,sig,_⟩ := h
  exact sig.distinct

/-- A provider is either in the directly bound scope or in a
    declaring module's lexical table. -/
def Present (fs : Frame.TemplateScope) (name : String) (d : Frame.DeclarationFamily) :=
  fs.lookup? name = some d ∨
    ∃ (file : String) (bindings : Frame.DeclarationFamilies), fs.definitions[file]? = some bindings ∧ bindings[name]? = some d

private theorem selected {fs : Frame.TemplateScope} (hit : fs.at? path origin target = some d) :
    Present fs target d := by
  unfold Frame.TemplateScope.at? at hit
  dsimp only at hit
  split at hit
  · exact .inl hit
  obtain ⟨_,found,used⟩ := Option.bind_eq_some.mp hit
  exact .inr ⟨_,_,found,used⟩

theorem Document.resolves (h : Document (Application source fs statements) path row lineNum out) :
    Present fs out.name out.family ∧ out.family.statements = statements := by
  obtain ⟨_,_,_,call,_⟩ := h
  have lookup := Application.resolves call
  obtain ⟨_,_,_,_,_,_,tag,_⟩ := call
  exact ⟨selected lookup,tag⟩

theorem Document.root (h : Document (UseSpec fs statements) path row lineNum out) :
    fs.lookup? out.name = some out.family := by
  obtain ⟨_,_,_,call,_⟩ := h
  simpa [Frame.TemplateScope.at?, Frame.TemplateScope.supplier?] using Application.resolves call

def origin (r : Frame.ExpandedRow) :=
  let site := r.origin.atCall
  if site.file.isSome || site.fragment.isSome || !site.caller.isEmpty then some site else none

theorem invocation_iff : Frame.DeclarationFamily.invoke path r fs kind = .ok u ↔
    Document (Application (origin r) fs kind) path r.text r.origin.number u :=
  readLine_iff call_under

end Declared

end ViveProofs.Parser.Family
