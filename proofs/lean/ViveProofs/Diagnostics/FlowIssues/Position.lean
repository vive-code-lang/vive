-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.FlowIssues.Admission
import ViveProofs.Diagnostics.Signatures.Bound

/-! The source position of the first failing linked body before any signature expansion. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Admission
open Signatures (OriginSite)

/-- An initial loan may carry a caller-supplied declaration location
    on the slot itself. Record the exact slot and rejected root. -/
inductive Explicit (b : BoundBodies) (env : Imports) (d : Proc) (msg loc : String) : Prop where
  | loan (ok : resolveBody b.source (Diagnostics.Cache.calls b env) b.methods d = .ok raw)
      (bad : Invalid (prepared (b.batch env) raw).input msg) (site : bad.slot.location = some loc)

private theorem entry_site (d : Proc) (s : Slot) (why : String) :
    (initialText d s why).startsWith (s.location.getD d.location ++ ":") := by
  apply (Text.startsWith_iff ..).mpr
  refine ⟨(' ' :: (s!"{why} (initial loan of '{s.name}' in procedure '{d.sourceName}')").data),?_⟩
  simp [initialText,String.append,String.data]
  rfl

private theorem ins_site (row : Line) (why name label_ : String) :
    (s!"{row.location}: {why} ({name}/{label_}: {String.intercalate " " row.words})").startsWith (row.location ++ ":") := by
  apply (Text.startsWith_iff ..).mpr
  refine ⟨(' ' :: (s!"{why} ({name}/{label_}: {String.intercalate " " row.words})").data),?_⟩
  simp [String.append,String.data]
  rfl

def Addressed (sources : List Proc) (b : BoundBodies) (env : Imports) (d : Proc) (msg : String) :=
  ∃ loc, msg.startsWith (loc ++ ":") ∧ (OriginSite sources loc ∨ Explicit b env d msg loc)

theorem Rejection.addressed (r : Rejection b env d msg) (made : Signatures.Issued sources deps d) :
    Addressed (sources ++ deps) b env d msg := by
  cases r with
  | resolve _ err =>
    rcases SourceRows.located err with hdr|⟨i,row,hit,pos⟩
    · exact ⟨_,hdr,.inl (made.site (.inl rfl))⟩
    · exact ⟨_,pos,.inl (made.site (.inr ⟨i,row,hit,rfl⟩))⟩
  | @flow raw ok _ err =>
    cases err with
    | entry bad hdr =>
      have pos := entry_site (prepared (b.batch env) raw).input bad.slot bad.reason
      rw [←bad.display] at pos
      cases where_ : bad.slot.location with
      | none =>
        simp only [where_,Option.getD_none,hdr] at pos
        exact ⟨_,pos,.inl (made.site (.inl rfl))⟩
      | some loc =>
        simp only [where_,Option.getD_some] at pos
        exact ⟨_,pos,.inr (.loan ok bad where_)⟩
    | instruction _ row _ source _ _ exact_ =>
      exact ⟨_,exact_ ▸ ins_site row _ _ _,.inl (made.site (.source source))⟩

/-- Locate the text of the first rejected declaration in the checker
    input, including source headers and rows of imported adapters. -/
theorem rejected_site (ready : bindBodies p concrete env none = .ok b)
    (bad : prepareBindings p concrete env none excluded = .error msg) :
    ∃ i, Bindings.First b env none excluded i msg ∧ ∃ d, b.locals[i]? = some d ∧ Rejection b env d msg ∧
      Addressed (p.procs ++ Signatures.imports env) b env d msg := by
  obtain ⟨i,first,d,hit,why⟩ := preparation ready bad
  exact ⟨i,first,d,hit,why,why.addressed (Signatures.inventory ready d (List.mem_of_getElem? hit))⟩

theorem fromFiles_site (capture : files.modules = .ok modules) (decls : Vive.Frontend.declarations modules = .ok ds)
    (ready : bindBodies ds.program false {} none = .ok b) (bad : prepareBindings ds.program false {} none {} = .error msg) :
    Vive.Compiler.fromFiles files = .error msg ∧
      ∃ i, Bindings.First b {} none {} i msg ∧ ∃ d, b.locals[i]? = some d ∧ Rejection b {} d msg ∧
        Addressed ds.program.procs b {} d msg := by
  obtain ⟨i,first,d,hit,why,pos⟩ := rejected_site ready bad
  refine ⟨Bindings.fromFiles capture decls rfl ready first,i,first,d,hit,why,?_⟩
  simpa [Signatures.imports] using pos

end ViveProofs.Diagnostics.FlowIssues
