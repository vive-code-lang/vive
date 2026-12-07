-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Plain
import ViveProofs.CoreSyntax.File.Group

/-! Character-level grammar of a standalone physical Core module. The
    view of each row is a contiguous piece of the authored source, with
    its ordinal, words and owning declaration. Initial procedure
    signatures use Header.Declared. Offset tables delegate their closing
    expansion to the production table builder. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source

def Physical (source : String) (file : Option String) (m : Module) :=
  ∃ rows stop, Document source rows stop ∧
    Read (Transition file) rows (Draft.close {file}) (Draft.close m)

private theorem projected (doc : Document text rows stop) (file : Option String) :
    (∃ b, Read (Block (bodyContext file {} {} false)) rows (initial file (initialShapes {} {})) b ∧ draft b = Draft.close m) ↔
      Read (Transition file) rows (Draft.close {file}) (Draft.close m) := by
  refine Read.project_iff (f := draft) ?_
  intro row mem a z
  simp only [Block,empty_names]
  exact transition_iff (Stream.authored doc (Text.Suffix.start text) row mem) a

theorem declaration_rows_iff (h : direct source) (doc : Document source rows stop) :
    parseCore source file = .ok m ↔ Read (Transition file) rows (Draft.close {file}) (Draft.close m) := by
  rw [parseCore_iff h doc,←projected doc]
  simp only [draft,Draft.close,Draft.mk.injEq]
  constructor
  · rintro ⟨b,s,off,eq⟩; exact ⟨b,s,eq,off⟩
  · rintro ⟨b,s,eq,off⟩; exact ⟨b,s,off,eq⟩

theorem source_iff (h : direct source) : parseCore source file = .ok m ↔ Physical source file m := by
  constructor
  · intro read
    obtain ⟨rows,last,doc⟩ := Document.exists source
    exact ⟨rows,last,doc,(declaration_rows_iff h doc).mp read⟩
  · rintro ⟨_,_,doc,run⟩
    exact (declaration_rows_iff h doc).mpr run

def standalone (src : String) := !Vive.Surface.Frame.isModule src && !isSurface src && direct src

/-- File-format dispatch has selected standalone physical Core. -/
theorem parse_iff (h : standalone source) : Vive.Source.parse source file = .ok m ↔ Physical source file m := by
  simp only [standalone,Bool.and_eq_true,Bool.not_eq_true'] at h
  simpa [Vive.Source.parse,h.1.1,h.1.2] using (source_iff (m := m) (file := file) h.2)

def certify (source : String) (file : Option String := none) :
    Except String {m : Module // Physical source file m ∧ Vive.Source.parse source file = .ok m} := do
  if yes : standalone source then
    match input : Vive.Source.parse source file with
    | .ok m => return ⟨m,(parse_iff yes).mp input,rfl⟩
    | .error why => throw why
  else throw "expected a physical Core module"

end ViveProofs.CoreSyntax.File
