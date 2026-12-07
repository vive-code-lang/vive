-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Mixed.Call
import ViveProofs.Text.Prefix

/-! The mixed preamble adds dependency entries. Every physical procedure is contributed by a declaration after the preamble. -/
namespace ViveProofs.Inference.Origins.Mixed

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open ViveProofs.Parser
open ViveProofs.Parser.Modules (Imports Imported places)
open ViveProofs.Parser.Frames.Entries (Batch DeclarationsBatch Group Selected Directive Visibility Mobile)
open Vive.Surface.Frame (Pending Entry)

def NoWorker (p : Pending) := ∀ d ∈ p.unit.declarations, d.procedure = none

private theorem directive (h : Directive file marks s x t) (kw : Frames.Directives.ungroupedImport s) :
    x.declaration.procedure = none := by
  cases h with
  | raw head _ => exact head.raw
  | foreign head marker _ =>
    cases head with
    | dep _ read => cases read; change some "import" = some "foreign" at marker; simp at marker
    | formed other => exact (other kw).elim

private theorem group (g : Group file vis b s xs t) (kw : (token s).text = "import") (next_ : (token s 1).text ≠ "(") :
    ∀ x ∈ xs, x.declaration.procedure = none := by
  cases g with
  | interface_ impossible => simp [Frames.Entries.isInterface,kw] at impossible
  | single _ h =>
    simp [Selected,kw] at h
    exact List.forall_mem_cons.mpr ⟨directive h ⟨kw,next_⟩,by simp⟩

private theorem batch (read : Batch file true s xs t) (kw : (token s).text = "import") (next_ : (token s 1).text ≠ "(") :
    ∀ x ∈ xs, x.declaration.procedure = none := by
  have ordinary : ¬Vive.Surface.Frame.Logical.implicitHeader s.tokens s.pos := by
    cases hit : s.tokens[s.pos]? <;> simp [token,hit] at kw <;> simp [Frame.Logical.implicitHeader,hit,kw]
  simp [Batch,kw] at read
  rw [DeclarationsBatch,if_neg ordinary] at read
  obtain ⟨_,_,vis,b,_,mob,h⟩ := read
  simp [Visibility,kw] at vis
  cases vis.2
  cases b <;> simp [Mobile,kw] at mob
  cases mob
  exact group h kw next_

private theorem one (h : Modules.Import mixed file s e t) (kw : (token s).text = "import") :
    ∀ x ∈ e.entries, x.declaration.procedure = none := by
  cases h with
  | named =>
    cases mixed <;> simp [Modules.namedEntries]
  | external_ quoted read =>
    apply batch read kw
    intro same
    have pref : "(".startsWith "\"" := by
      simpa only [same] using (Bool.and_eq_true_iff.mp quoted).2
    obtain ⟨xs,eq⟩ := (ViveProofs.Text.startsWith_iff ..).mp pref
    change ['('] = '"' :: xs at eq
    simp at eq

private theorem all (h : Imports mixed file s xs t) : ∀ x ∈ places xs, x.declaration.procedure = none := by
  induction h with
  | stop => simp [places]
  | next kw e _ ih =>
    intro x mem
    rcases List.mem_append.mp mem with a|b
    · exact one e kw x a
    · exact ih x b

theorem empty_imports (h : Imported mixed file s ds p t) : NoWorker p := by
  obtain ⟨_,imports_,_,rfl⟩ := h
  intro d mem
  have got := Array.mem_toList.mpr mem
  rw [Frames.Entries.added] at got
  obtain ⟨e,seen,rfl⟩ := List.mem_map.mp got
  exact all imports_ e seen

end ViveProofs.Inference.Origins.Mixed
