-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Selection.Site
import ViveProofs.CoreSyntax.File.Index

/-! A whole-file certificate checks every visible physical indexed
    call on its original row against the compiler's returned graph.
    Targets and arguments are matched by their authored names. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core
open Vive.Source (Dispatch statement lineTokens)
open Vive.Source.Rows (all)
open Unicode (Sentence)

def AtWords (g : Checked) (loc : String) (ws : List String) :=
  ¬Indexed ws ∨ ∃ d, Reads ws d ∧ Site g loc d

private def ready (g : Checked) (loc : String) (ws : List String) :=
  match Dispatch.parse? ws with
  | .ok (some d) => present g loc d
  | .ok none => true
  | .error _ => false

private theorem ready_iff : ready g loc ws ↔ AtWords g loc ws := by
  simp only [AtWords,←none_iff,←parse_iff,←present_iff,ready]
  cases Dispatch.parse? ws with
  | error _ => simp
  | ok o => cases o <;> simp

theorem AtWords.site (v : AtWords g loc ws) (h : Reads ws d) : Site g loc d := by
  rcases v with nod | ⟨d',found,ok⟩
  · have p := none_iff.mpr nod
    rw [parse_iff.mpr h] at p
    cases p
  · cases Option.some.inj (Except.ok.inj ((parse_iff.mpr h).symm.trans (parse_iff.mpr found)))
    exact ok

def Complete (g : Checked) (file text : String) :=
  ∀ rows stop, File.Document text rows stop → ∀ row ∈ rows,
    ∀ ws, Sentence row.slice.toString.toList ws → AtWords g s!"{file}:{row.number}" (statement ws).2

def covers (g : Checked) (file text : String) :=
  (all text).toList.all fun r =>
    ready g s!"{file}:{r.number}" (statement (lineTokens r.slice)).2

theorem covers_iff : covers g file text ↔ Complete g file text := by
  simp only [covers,List.all_eq_true,ready_iff]
  constructor
  · intro h rows stop doc r at_ ws src
    rw [doc.all] at h
    have spelled := ((doc.authored (Text.Suffix.start _) r at_).words _).mpr src
    rw [←spelled]
    exact h r at_
  · intro h row at_
    obtain ⟨_,stop,doc⟩ := File.Document.exists text
    rw [doc.all] at at_
    have spelled := ((doc.authored (Text.Suffix.start _) row at_).words _).mp rfl
    exact h _ stop doc row at_ _ spelled

theorem Complete.site (complete : Complete g file text)
    (at_ : (all text)[i]? = some row)
    (words : Sentence row.slice.toString.toList ws) (hit : Reads (statement ws).2 d) :
    Site g s!"{file}:{i+1}" d := by
  have number := (File.lookup at_).1
  obtain ⟨rows,stop,doc⟩ := File.Document.exists text
  rw [←number]
  have inRows : row ∈ rows := by
    rw [←doc.all,Array.mem_toList]
    exact Array.mem_iff_getElem?.mpr ⟨i,at_⟩
  exact (complete rows stop doc row inRows ws words).site hit

end ViveProofs.CoreSyntax.Dispatch.Selection
