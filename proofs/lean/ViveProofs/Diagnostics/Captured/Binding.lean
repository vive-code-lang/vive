-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Captured.Physical
import ViveProofs.CoreSyntax.File.Names.Original
import ViveProofs.Parser.Family.Loader.Cache
import ViveProofs.Parser.Family.Loader.Interface

/-! Lexical binding and frame preparation preserve the raw document and its physical rows. -/
namespace ViveProofs.Diagnostics.Captured
open Vive.Core

open Vive.Source
open Parser.Family.Lines.Projection (Books init)

def native (docs : Texts) (key : String) := ∀ t, (key,t) ∈ docs → CoreSyntax.File.direct t

def PhysicalKey (docs : Texts) (key : String) := ∀ t, (key,t) ∈ docs → needsFrameImports t = false

private theorem revised (edit : Parser.Family.Loader.Updated raw final_) (original : CoreSyntax.File.Original (some raw)) :
    CoreSyntax.File.Original (some final_) := by
  refine ⟨edit.expansion.trans original.1,?_,?_⟩
  · intro n
    change final_.headers[n]? = none
    cases found : final_.headers[n]? with
    | none => rfl
    | some h =>
      obtain ⟨_,old,_⟩ := edit.header found
      have absent : raw.headers[n]? = none := original.2.1 n
      rw [absent] at old
      cases old
  · cases edit <;> exact original.2.2

/-- Regenerating headers preserves the original rows of a physical file,
    even if its dependencies use logical declarations or templates. -/
theorem binding_cache {start : Files} (physical : PhysicalKey start.texts key)
    (cache : CoreSyntax.File.Original start.preparedFrames[key]?) (rows : Books codes)
    (run : start.bindFrameImports focus calls sym ty codes templates retain = .ok out) :
    CoreSyntax.File.Original out.preparedFrames[key]? := by
  obtain ⟨_,install,keep|fresh⟩ := Parser.Family.Loader.bound run
  · rw [keep.2,(named install).2.1]
    exact cache
  cases hit : out.preparedFrames[key]? with
  | none => exact .none
  | some p =>
    obtain ⟨_,plan,build,cached,_⟩ := fresh
    obtain ⟨i,here,raw,⟨file,ready⟩,edit⟩ := cached key p hit
    have origin := Parser.Family.Loader.planned build rows i here
    have member := origin.present
    rw [(named install).1,file] at member
    unfold ExpandedSource.headers at ready
    rw [origin.expansion] at ready
    exact revised edit (.ofPhysical (physical i.source member) ready)

open Parser.Family.Loader in
/-- Without an import scope, reading a bound file gives the same module
    or diagnostic as reading the original text. -/
theorem binding_plain {start : Files} (source : (path,text) ∈ start.texts)
    (run : start.bindFrameImports focus seed sym ty codes templates retain = .ok out)
    (absent : out.frameImports[path]? = none) : parseAt out path text = parseCore text (some path) := by
  apply parseAt_plain absent
  cases need : needsFrameImports text
  · rfl
  obtain ⟨files,names,choice⟩ := Parser.Family.Loader.bound run
  have called : path ∈ callers files focus seed :=
    List.mem_filterMap.mpr ⟨(path,text),by rwa [(named names).1],by simp [need]⟩
  rcases choice with ⟨empty,_⟩ | ⟨_,plan,built,_,p,base,calls,views⟩
  · rw [empty] at called; contradiction
  have keys : plan.scopes.map Prod.fst = callers files focus seed := by
    unfold Files.planHeaders at built
    obtain ⟨_,_,built⟩ := Result.bind_ok built
    obtain ⟨_,_,built⟩ := Result.bind_ok built
    cases Except.ok.inj built
    simp [List.map_map,Function.comp_def]
  have issued := published p base plan seed (start.symbolsFor sym) path
  rw [←lexical _ calls path,←views,keys,if_pos called,absent] at issued
  cases issued

theorem binding_unexpanded {start : Files} (physical : PhysicalKey start.texts key)
    (cache : CoreSyntax.File.Original start.preparedFrames[key]?) (source : (key,text) ∈ start.texts)
    (rows : Books codes) (run : start.bindFrameImports focus calls sym ty codes templates retain = .ok out) :
    Unexpanded out key text :=
  ⟨physical text source,.inr (binding_cache physical cache rows run)⟩

theorem binding_preserves {start : Files} {key : String} (direct : native start.texts key)
    (cache : CoreSyntax.File.Original start.preparedFrames[key]?)
    (fmt : CoreSyntax.File.direct text) (bind_ : Files.bindFrameImports start focus calls sym ty = .ok out) :
    Textual out key text := by
  have raw : PhysicalKey start.texts key := by
    intro t hit
    simpa using (Bool.and_eq_true_iff.mp (direct t hit)).1
  exact ⟨fmt,.inr (binding_cache raw cache init bind_)⟩

end ViveProofs.Diagnostics.Captured
