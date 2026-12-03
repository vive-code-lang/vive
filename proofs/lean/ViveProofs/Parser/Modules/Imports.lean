-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Modules.Trace
import ViveProofs.Parser.Modules.Places

/-! Named and file imports share one leading section. A quoted import
    contributes its physical file entry. A named import also contributes
    an alias entry to a mixed module. -/
namespace ViveProofs.Parser.Modules
open Vive.Surface (Cursor Token ImportDecl)
open Vive.Surface.Frame (Pending Entry)
open Vive.Surface.Parser (importStep readImports)
open Declarations (Series initialPlaces import_iff)
open Frames.Entries (Batch)

def quoted (mixed : Bool) (s : Cursor) := mixed && (token s 1).text.startsWith "\""

def namedEntries (mixed : Bool) (file : Option String) (s : Cursor) (d : ImportDecl) : List Entry :=
  if mixed then [{declaration := {header := Frames.Directives.line file s ["import",d.path.text,"as",d.alias.text]}}]
  else []

inductive Import (mixed : Bool) (file : Option String) (s : Cursor) : Event ImportDecl → Cursor → Prop
  | named (ordinary : ¬quoted mixed s) (read : Declarations.Import s d t) :
      Import mixed file s ⟨some d,namedEntries mixed file s d⟩ t
  | external_ (use_ : quoted mixed s) (read : Batch file true s xs t) :
      Import mixed file s ⟨none,xs⟩ t

theorem Import.span (h : Import mixed file s x t) : Span s t := by
  cases h with
  | named _ read => exact read.span
  | external_ _ batch => exact batch.span

def Ready (file : Option String) (p : Pending) (s : Cursor) := p.unit.file = file ∧ Context s

private theorem expanded (ok : Ready file p s) : Reads (importStep file mixed p) s (val,q) t ↔
    ((quoted mixed s ∧ ∃ xs, Batch file true s xs t ∧ val = none ∧ p.addEntries xs = q) ∨
      (¬quoted mixed s ∧ ∃ d, Declarations.Import s d t ∧ val = some d ∧ p.addEntries (namedEntries mixed file s d) = q)) := by
  cases mixed <;> simp [importStep,quoted,namedEntries,declaration_iff ok.2.marked,ok.1,
    import_iff,reads_ite,Pending.addEntries,Frames.Directives.line,and_assoc,exists_and_left]
  all_goals simp only [eq_comm,and_assoc,and_comm,and_left_comm,exists_and_left,exists_and_right]

theorem importStep_iff (ok : Ready file p s) : Reads (importStep file mixed p) s (val,q) t ↔
    ∃ event, Import mixed file s event t ∧ event.value = val ∧ publish p event q := by
  rw [expanded ok]
  constructor
  · rintro (⟨yes,_,entry,rfl,e⟩ | ⟨no,_,read,rfl,e⟩)
    · exact ⟨_,.external_ yes entry,rfl,e⟩
    · exact ⟨_,.named no read,rfl,e⟩
  · rintro ⟨_,h,rfl,e⟩
    cases h with
    | external_ yes entry => exact .inl ⟨yes,_,entry,rfl,e⟩
    | named no read => exact .inr ⟨no,_,read,rfl,e⟩

private theorem interpretation : Interpretation (fun s => (token s).text == "import") (importStep file mixed)
    (Ready file) (Import mixed file) Event.value publish := by
  constructor
  · intro _ _ _ _ _ h _
    exact importStep_iff h
  · rintro _ _ _ _ _ ready read rfl
    exact ⟨(Frames.Entries.files ..).1.trans ready.1,ready.2.next read.span⟩

abbrev Imports (mixed : Bool) (file : Option String) := Series (fun s => (token s).text = "import") (Import mixed file)

def Imported (mixed : Bool) (file : Option String) (s : Cursor) (ds : Array ImportDecl) (p : Pending) (t : Cursor) :=
  ∃ events, Imports mixed file s events t ∧ values events = ds.toList ∧ (initialPlaces file).addEntries (places events) = p

theorem imported_iff (ok : Context s) : Reads (readImports file mixed) s (ds,p) t ↔ Imported mixed file s ds p t := by
  unfold readImports
  rw [trace_iff interpretation ⟨rfl,ok⟩]
  simp only [Imported,beq_iff_eq,publish_iff,values,Imports,initialPlaces]

theorem Imported.span (h : Imported mixed file s ds p t) : Span s t := by
  obtain ⟨_,rows,_⟩ := h
  exact rows.span (fun x => x.span)

theorem Imported.ready (h : Imported mixed file s ds p t) (ok : Context s) : Ready file p t := by
  refine ⟨?_,ok.next h.span⟩
  obtain ⟨_,_,_,rfl⟩ := h
  exact (Frames.Entries.files ..).1

end ViveProofs.Parser.Modules
