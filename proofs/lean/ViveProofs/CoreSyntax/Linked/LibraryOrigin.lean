-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Linked.QualifiedImport
import ViveProofs.Diagnostics.Captured.Read
import ViveProofs.CoreSyntax.File.Immediate.Imports
import ViveProofs.CoreSyntax.Protocol.Source

/-! The compiler's stock library scope has source declarations in
    the same file. A capability observed on any procedure boundary
    therefore has an indexed import in that file, either a literal
    declaration or a selection in a lexical import group. -/
namespace ViveProofs.CoreSyntax.Linked
open Vive.Source (Declaration)
open Vive.Source.Rows (Row all)
open Vive.Std (Library)
open ViveProofs.Diagnostics.Captured (Textual)

namespace Libraries

def At (text : String) (ws : List String) :=
  ∃ r : Row, (all text)[r.number-1]? = some r ∧ File.Authored text r ∧ Unicode.Sentence r.slice.toString.toList ws

private theorem tag {d : Declaration} (h : Reference names lib d.header.words) : d.words.head? = some "import" := by
  unfold Declaration.words
  generalize d.header.words = ws at h ⊢
  cases h with
  | direct => simp
  | alias _ ref form => cases form <;> rcases ref with rfl | rfl | rfl <;> simp

private theorem literal (input : Textual files path text) (parse : Diagnostics.Captured.parseAt files path text = .ok m)
    (member : d ∈ m.declarations.toList) (kind : d.words.head? = some "import") : At text d.header.words := by
  obtain ⟨_,_,cache,read⟩ := parseAt_original input parse
  obtain ⟨_,_,doc⟩ := File.Document.exists text
  have immediate : ¬File.Immediate.Block d := by simp [File.Immediate.Block,kind]
  obtain ⟨r,site⟩ := File.Immediate.site input.format cache doc read member immediate
  have hdr := site.stable (by simp [File.Immediate.StableTag,File.Names.Stable]) kind
  have idx := site.index
  rw [←doc.all,hdr] at idx
  refine ⟨r,by simpa [File.header,File.headerAt,File.located] using idx,site.position,?_⟩
  have source : d.header.words = Vive.Source.visibleHeader (File.written r) := by rw [hdr]; rfl
  rw [Header.stable_words source kind (by simp)]
  exact (site.position.words _).mp site.position.written

private theorem reference {files : Vive.Source.Files} (read_ : files.moduleAt path text = .ok m)
    (scope_ : Scope m libs) (need : lib ∈ libs) :
    ∃ raw, Diagnostics.Captured.parseAt files path text = .ok raw ∧
      ∃ d ∈ raw.declarations.toList, Reference files.names[path]? lib d.header.words := by
  obtain ⟨raw,parse,_,ok,same⟩ := Diagnostics.Captured.moduleAt_linked read_
  obtain ⟨d,mem,hit⟩ := scope_.member.mp need
  rw [same] at mem
  exact ⟨raw,parse,relinked ok mem hit⟩

/-- Trace the library through file aliases to the exact authored
    row or import group that issued its header. -/
theorem authored (input : Diagnostics.Captured.Unexpanded files path text) (read_ : files.moduleAt path text = .ok m)
    (scope_ : Scope m libs) (need : lib ∈ libs) :
    ∃ ws, File.Immediate.ImportAt text path ws ∧ Reference files.names[path]? lib ws := by
  obtain ⟨raw,parse,d,member,ref⟩ := reference read_ scope_ need
  obtain ⟨_,_,cache,run⟩ := input.parse parse
  have kind := tag ref
  have single : ¬File.Immediate.Block d := by simp [File.Immediate.Block,kind]
  have origin := File.Immediate.publication input.raw cache run member single
  exact ⟨_,origin.imported kind,ref⟩

theorem source (input : Textual files path text) (read_ : files.moduleAt path text = .ok m)
    (scope_ : Scope m libs) (need : lib ∈ libs) :
    ∃ ws, At text ws ∧ Reference files.names[path]? lib ws := by
  obtain ⟨raw,parse,d₀,member,ref⟩ := reference read_ scope_ need
  exact ⟨_,literal input parse member (tag ref),ref⟩

theorem unqualified (input : Textual files path text) (read_ : files.moduleAt path text = .ok m)
    (plain : files.names[path]? = none) (scope_ : Scope m libs) (need : lib ∈ libs) :
    At text ["import",lib.name] := by
  obtain ⟨ws,at_,ref⟩ := source input read_ scope_ need
  rw [plain] at ref
  rwa [ref.literal] at at_

end Libraries

def UsesGrant (g : Vive.Core.IR.Grants) : Library → Prop
  | .channel => g.ends.tx || g.ends.rx
  | .publication => g.publication.isSome
  | .transaction => g.transaction.isSome

theorem required_iff : Protocol.Required libs g ↔ ∀ lib, UsesGrant g lib → lib ∈ libs := by
  constructor
  · intro h lib
    cases lib
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h; exact ⟨h .channel,h .publication,h .transaction⟩

def UsesProtocol (f : Vive.Core.IR.CapabilityFrame) (lib : Library) :=
  UsesGrant f.entry lib ∨ UsesGrant f.yes lib ∨ UsesGrant f.no lib

theorem AuthoredWorker.imported (w : AuthoredWorker ms v m d p) (uses_ : UsesProtocol p.capabilities lib) :
    lib ∈ p.imports := by
  obtain ⟨entry,yes,no⟩ := w.authority.imported
  rw [w.typed.lexical.2.2.2.2.2.2]
  rcases uses_ with t | t | t
  · exact required_iff.mp entry _ t
  · exact required_iff.mp yes _ t
  · exact required_iff.mp no _ t

theorem AuthoredWorker.required (w : AuthoredWorker ms v m d p) (input : Textual files path text)
    (read_ : files.moduleAt path text = .ok m) (needs : UsesProtocol p.capabilities lib) :
    ∃ ws, Libraries.At text ws ∧ Libraries.Reference files.names[path]? lib ws :=
  Libraries.source input read_ w.libraries (w.imported needs)

end ViveProofs.CoreSyntax.Linked
