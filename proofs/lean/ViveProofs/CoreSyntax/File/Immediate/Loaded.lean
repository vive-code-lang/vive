-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Immediate.Site
import ViveProofs.CoreSyntax.Linked.CapturedFields

/-! A loaded physical file can have ordinary imports and a prepared
    reader. The lexical header sites are exact in the absence of
    type/name substitution and a replacement interface or expansion. -/
namespace ViveProofs.CoreSyntax.File.Immediate
open Vive.Source (Files FrameSource)
open Vive.Surface.Frame (TypeNames)
open ViveProofs.Diagnostics

def originalCache (p : Option FrameSource) :=
  (p.getD {}).expansion.isNone && (p.getD {}).interfaces.isEmpty

theorem original_cache (ok : originalCache p) : Original p := by
  obtain ⟨e,empty⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Option.isNone_iff_eq_none.mp e,fun _ => Std.HashMap.getElem?_of_isEmpty empty⟩

def originalImports (files : Files) (path : String) :=
  match files.frameImports[path]? with
  | none => true
  | some imports => originalCache files.preparedFrames[path]? &&
      (scope (some path) imports files.preparedFrames[path]?).calls.nominals.isEmpty

def originalFile (files : Files) (path text : String) :=
  standalone text && files.frames[path]?.isNone && files.surfaceModules[path]?.isNone &&
    files.names[path]?.isNone && originalImports files path

theorem textual (ok : originalFile files path text) : Captured.Textual files path text := by
  simp only [originalFile,Bool.and_eq_true,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨format,frame⟩,brace⟩,_⟩,imports⟩ := ok
  refine ⟨⟨frame,brace⟩,format,?_⟩
  cases e : files.frameImports[path]? with
  | none => exact .inl rfl
  | some _ =>
    simp only [originalImports,e,Bool.and_eq_true] at imports
    exact .inr (original_cache imports.1)

private theorem noSubstitution (empty : (env : TypeNames).isEmpty) : env.declaration d = d := by
  simp [TypeNames.declaration,Id.run,empty]

private theorem Published.identity (p : Published types line d) (empty : types.isEmpty) : Published {} line d := by
  cases p with
  | raw plain =>
    rw [noSubstitution empty] at plain ⊢
    exact .raw plain
  | indexed kind s =>
    rw [noSubstitution empty]
    exact .indexed kind s

private theorem originalSite (src : Site env text file rows d r) (empty : env.isEmpty) : Site {} text file rows d r :=
  ⟨src.index,src.position,src.produced.identity empty⟩

private theorem parsed (fmt : standalone text) (imports : originalImports files path)
    (read : Captured.parseAt files path text = .ok m) (mem : d ∈ m.declarations.toList) (single : ¬Block d) :
    ∃ r, Here text (some path) d r := by
  unfold originalImports at imports
  unfold Captured.parseAt at read
  cases h : files.frameImports[path]? <;> rw [h] at read imports
  · exact here fmt read mem single
  · obtain ⟨raw,empty⟩ := Bool.and_eq_true_iff.mp imports
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    have direct_ := (Bool.and_eq_true_iff.mp fmt).2
    obtain ⟨r,pos⟩ := site direct_ (original_cache raw) doc read mem single
    exact ⟨r,rows,stop,doc,originalSite pos empty⟩

theorem loaded (fmt : originalFile files path text) (read : files.moduleAt path text = .ok m)
    (mem : d ∈ m.declarations.toList) (single : ¬Block d) : ∃ r, Here text (some path) d r := by
  simp only [originalFile,Bool.and_eq_true,Option.isNone_iff_eq_none] at fmt
  obtain ⟨⟨⟨⟨format,noFrame⟩,noBrace⟩,names⟩,imports⟩ := fmt
  obtain ⟨src,lex,rfl⟩ := Captured.moduleAt_linked ⟨noFrame,noBrace⟩ read
  simp only [Captured.relink,names,Option.elim_none] at mem
  exact parsed format imports lex mem single

theorem Here.index (h : Here text file d r) : (Vive.Source.Rows.all text)[d.header.number-1]? = some r := by
  obtain ⟨_,_,doc,site⟩ := h
  rw [←doc.all] at site
  simpa using site.index

end ViveProofs.CoreSyntax.File.Immediate
