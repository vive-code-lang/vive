-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Mention
import ViveProofs.CoreSyntax.File.Position
import ViveProofs.CoreSyntax.File.Owner

/-! Authored intervals of frame declarations in physical Core text.
    Each member, grant and state has a lexical witness in a specific
    original row, including its physical ordinal and UTF-8 interval. -/
namespace ViveProofs.CoreSyntax.Schemas
open Vive.FrameSyntax (Frame)
open Vive.Source (Declaration Line)
open Vive.Source.Rows (Row all)

def Original (text : String) (file : Option String) (f : Frame) :=
  ∃ rows stop d, File.Document text rows stop ∧ File.FrameSite file rows d ∧ Declared (file.getD "") d (lexicalFrame f)

theorem Declared.block (h : Declared path d f) : File.FrameBlock d := by
  obtain ⟨spec,shape,_⟩ := h
  exact ⟨_,_,shape⟩

theorem in_source (site : File.FrameSite file rows d) (h : Declared path d f) :
    Declared path d (lexicalFrame f) := by
  have raw : d.sourceName? = none := by
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := site
    rfl
  obtain ⟨spec,form,visible,body⟩ := h
  have label : f.name = f.key := by simpa [raw] using body.header.1
  have same : lexicalFrame f = f := congrArg (fun n => {f with key := n}) label
  rw [same]
  exact ⟨spec,form,visible,body⟩

theorem declared_file (format : File.direct text) (cache : File.Original prep)
    (parse : Vive.Source.parseCore text file imports prep = .ok m) (member : d ∈ m.declarations.toList)
    (decl : Declared (m.file.getD "") d f) : Original text file f := by
  obtain ⟨rows,stop,doc,region⟩ := File.frame_site format cache parse member decl.block
  rw [File.parseCore_path format cache parse] at decl
  exact ⟨_,_,d,doc,region,in_source region decl⟩

theorem from_source (format : File.standalone text) (parse : Vive.Source.parse text file = .ok m)
    (done : Vive.Frontend.Layouts.frames [m] = .ok fs) (mem : f ∈ fs) : Original text file f := by
  obtain ⟨mod_,module_,d,member,decl⟩ := (frames_iff.mp done).origin mem
  cases List.mem_singleton.mp module_
  rw [File.standalone_parse format] at parse
  exact declared_file (File.standalone_direct format) .none parse member decl

def Located (text : String) (rule : List String → Prop) :=
  ∃ r : Row, (all text)[r.number-1]? = some r ∧ File.Authored text r ∧
    ∃ ws, Unicode.Sentence r.slice.toString.toList ws ∧ rule ws

private theorem located {rule : List String → Prop} (doc : File.Document text rows stop) (row : File.At text file rows line)
    (check : rule line.words) : Located text rule := by
  obtain ⟨r,at_,src,rfl⟩ := row
  refine ⟨r,?_,src,File.written r,(Unicode.tokens_iff _).mp rfl,check⟩
  rw [←doc.all] at at_
  simpa [File.lineAt,File.located] using at_

private theorem in_body (doc : File.Document text rows stop) (site : File.FrameSite file rows d)
    (write : Mentions d.body.toList rule) : Located text rule := by
  obtain ⟨line,mem,mention⟩ := write
  obtain ⟨_,_,_,_,at_⟩ := site.positions doc
  exact located doc (at_ _ mem).1 mention

theorem Original.exposure (src : Original text file f) (visible : n ∈ f.exposed) : Located text (Exposes n) := by
  obtain ⟨_,_,_,doc,site,decl⟩ := src
  exact in_body doc site (decl.exposes.mp visible)

theorem Original.state (src : Original text file f) (request : (s,ns) ∈ f.states) : Located text (StatesAs s ns) := by
  obtain ⟨_,_,_,doc,site,decl⟩ := src
  exact in_body doc site (decl.named.mp request)

def Heading (n : String) (fs ws : List String) := ws = "frame"::n::fs ∨ ws = "policy"::"frame"::n::fs

theorem heading (frame : (d : Declaration).words = "frame"::n::fs) (shared : !d.isPrivate) :
    Heading n fs d.header.words := by
  unfold Declaration.isPrivate at shared
  unfold Declaration.words at frame
  unfold Heading
  generalize d.header.words = words at *
  split at frame <;> simp_all

def SourceHeading (n : String) (fs ws : List String) :=
  Heading n fs ws ∨ ws = "pub" :: "frame" :: n :: fs

theorem source_heading (site : File.FrameSite file rows d) (eq : File.authoredLayout d = File.headerAt file r)
    (shape : Heading name fields d.header.words) :
    (File.authoredLayout d).words = File.written r ∧ SourceHeading name fields (File.written r) := by
  have form : d.words = "frame"::name::fields := by
    rcases shape with h|h <;> simp [Declaration.words,h]
  cases pub : d.exported
  · simp only [File.authoredLayout,pub,Bool.false_eq_true,if_false] at eq ⊢
    have same : d.header.words = File.written r :=
      Header.stable_words (congrArg Line.words eq) (congrArg List.head? form) (by simp)
    exact ⟨same,.inl (same ▸ shape)⟩
  · let raw : Declaration := {header := File.authoredLayout d}
    have words : raw.header.words = "pub" :: "frame" :: name :: fields := by
      simp only [raw,File.authoredLayout,pub,if_true]
      change "pub" :: d.header.words = _
      rw [site.published_words pub,form]
    have kind : raw.words.head? = some "pub" := by simp [Declaration.words,words]
    have same := Header.stable_words (d := raw) (congrArg Line.words eq) kind (by simp)
    exact ⟨same,.inr (same.symm.trans words)⟩

theorem published_iff (site : File.FrameSite file rows d)
    (eq : File.authoredLayout d = File.headerAt file r) (shape : Heading n fs d.header.words) :
    d.exported ↔ (File.written r).head? = some "pub" := by
  rw [←(source_heading site eq shape).1]
  cases pub : d.exported
  · rcases shape with h|h <;> simp [File.authoredLayout,pub,h]
  · simp [File.authoredLayout,pub,Line.words,Vive.Source.Instruction.words]

theorem Original.header (src : Original text file f) :
    ∃ spec, Located text (SourceHeading f.name spec) ∧ Layouts.Matches Spells spec f.fields := by
  obtain ⟨rows,stop,d,doc,site,spec,form,public_,body⟩ := src
  obtain ⟨r,idx,auth,eq⟩ := (site.positions doc).1
  refine ⟨spec,⟨r,?_,auth,File.written r,(Unicode.tokens_iff _).mp rfl,(source_heading site eq (heading form public_)).2⟩,body.header.2.2⟩
  rw [←doc.all,eq] at idx
  simpa [File.headerAt,File.located] using idx

theorem Original.member {i : Nat} (src : Original text file f) (hit : f.fields[i]? = some x) :
    ∃ specs token, Located text (SourceHeading f.name specs) ∧ specs[i]? = some token ∧ Spells token x := by
  obtain ⟨specs,row,ordered⟩ := src.header
  obtain ⟨w,at_,spell⟩ := ordered.index hit
  exact ⟨specs,w,row,at_,spell⟩

end ViveProofs.CoreSyntax.Schemas

