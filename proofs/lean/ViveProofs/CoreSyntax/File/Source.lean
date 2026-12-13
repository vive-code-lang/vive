-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Effect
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
    (∃ b, Read (Block (bodyContext file {} {})) rows (initial file (initialShapes {} {})) b ∧ draft b = Draft.close m) ↔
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

/-- A physical file whose authored rows are already the lexical input. -/
def standalone (source : String) :=
  let view := Vive.Source.Comments.inspect source
  (view.ranges.isEmpty && view.error?.isNone) && direct source

theorem standalone_direct (h : standalone text) : direct text :=
  (Bool.and_eq_true_iff.mp h).2

theorem standalone_parse (h : standalone text) : Vive.Source.parse text file = parseCore text file := by
  obtain ⟨empty,ok⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have clean := Option.isNone_iff_eq_none.mp ok
  simp [Vive.Source.parse,Vive.Source.Comments.read,Vive.Source.Comments.State.render,clean,empty,bind,Except.bind]

theorem parse_iff (h : standalone source) : Vive.Source.parse source file = .ok m ↔ Physical source file m := by
  rw [standalone_parse h,source_iff (standalone_direct h)]

/-- Physical declarations at their exact source positions, allowing
    line or block comments between words. -/
def Rendered (raw : String) (file : Option String) (m : Module) :=
  let view := Vive.Source.Comments.inspect raw
  view.error? = none ∧ Physical (view.render raw) file m ∧
    Comments.Render 0 view.ranges.toList raw.toList (view.render raw).toList

theorem rendered_iff (raw : String) (h : direct ((Vive.Source.Comments.inspect raw).render raw)) :
    Vive.Source.parse raw file = .ok m ↔ Rendered raw file m := by
  simp only [Rendered,Vive.Source.parse,Vive.Source.Comments.read]
  cases why : (Vive.Source.Comments.inspect raw).error?
  · simp [why,bind,Except.bind,source_iff h]
    exact fun _ => Comments.view raw
  · simp [why,bind,Except.bind]

def certify (source : String) (file : Option String := none) :
    Except String {m : Module // Rendered source file m ∧ Vive.Source.parse source file = .ok m} := do
  if yes : direct ((Vive.Source.Comments.inspect source).render source) then
    match input : Vive.Source.parse source file with
    | .ok m => return ⟨m,(rendered_iff source yes).mp input,rfl⟩
    | .error why => throw why
  else throw "expected a physical Core module"

end ViveProofs.CoreSyntax.File
