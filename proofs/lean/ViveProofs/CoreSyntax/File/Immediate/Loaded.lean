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
  (p.getD {}).expansion.isNone && (p.getD {}).localTypes.aliases.isEmpty && (p.getD {}).interfaces.isEmpty

theorem original_cache (ok : originalCache p) : Original p := by
  obtain ⟨names,empty⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,aliases⟩ := Bool.and_eq_true_iff.mp names
  exact ⟨Option.isNone_iff_eq_none.mp e,Array.isEmpty_iff.mp aliases,fun _ => Std.HashMap.getElem?_of_isEmpty empty⟩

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

/-- Recover the exact declaration array of the original physical
    reader, along with its prepared source and its nominal scope. -/
theorem original_reader (fmt : originalFile files path text) (read : files.moduleAt path text = .ok m) :
    ∃ imports prep raw, direct text ∧ Original prep ∧ (scope (some path) imports prep).calls.nominals.isEmpty ∧
      Vive.Source.parseCore text (some path) imports prep = .ok raw ∧ m.declarations = raw.declarations := by
  simp only [originalFile,Bool.and_eq_true,Option.isNone_iff_eq_none] at fmt
  obtain ⟨⟨⟨⟨format,noFrame⟩,noBrace⟩,names⟩,imports⟩ := fmt
  obtain ⟨source,parsed,rfl⟩ := Captured.moduleAt_linked ⟨noFrame,noBrace⟩ read
  have ds : (Captured.relink files path source).declarations = source.declarations := by simp [Captured.relink,names]
  have physical := (Bool.and_eq_true_iff.mp format).2
  unfold originalImports at imports
  unfold Captured.parseAt at parsed
  cases h : files.frameImports[path]? <;> rw [h] at parsed imports
  · rw [parse_standalone format] at parsed
    exact ⟨{},none,_,physical,Original.none,rfl,parsed,ds⟩
  · obtain ⟨raw,empty⟩ := Bool.and_eq_true_iff.mp imports
    exact ⟨_,_,_,physical,original_cache raw,empty,parsed,ds⟩

theorem loaded (fmt : originalFile files path text) (read : files.moduleAt path text = .ok m)
    (mem : d ∈ m.declarations.toList) (single : ¬Block d) : ∃ r, Here text (some path) d r := by
  obtain ⟨_,_,_,physical,cache,empty,parsed,decls⟩ := original_reader fmt read
  obtain ⟨rows,stop,doc⟩ := Document.exists text
  obtain ⟨r,pos⟩ := site physical cache doc parsed (decls ▸ mem) single
  exact ⟨r,rows,stop,doc,originalSite pos empty⟩

theorem loaded_procedure (fmt : originalFile files path text) (read : files.moduleAt path text = .ok m)
    (mem : d ∈ m.declarations.toList) (kind : ProcedureBlock d) :
    ∃ rows stop, Document text rows stop ∧ File.Site (some path) rows d := by
  obtain ⟨_,_,_,physical,cache,empty,parsed,decls⟩ := original_reader fmt read
  obtain ⟨rows,stop,doc,d₀,src,eq⟩ := procedure_named physical cache parsed (decls ▸ mem) kind
  rw [noSubstitution empty] at eq
  simp only [TypeNames.coreBody,Id.run,empty,if_true] at eq
  exact ⟨rows,stop,doc,eq ▸ src⟩

theorem Here.index (h : Here text file d r) : (Vive.Source.Rows.all text)[d.header.number-1]? = some r := by
  obtain ⟨_,_,doc,site⟩ := h
  rw [←doc.all] at site
  simpa using site.index

end ViveProofs.CoreSyntax.File.Immediate
