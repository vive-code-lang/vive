-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Frames.Module

/-! Every successful place entry finishes at a semicolon or closing
    brace. In a complete physical module the cursor therefore sits
    exactly on the unique lexer sentinel after the last entry. -/
namespace ViveProofs.Parser.Frames
open Vive.Surface (Cursor)
open Declarations (Terminated)

inductive Closing : Cursor → Prop
  | semi (h : (token u).text = ";") : Closing (advance u)
  | brace (h : (token u).text = "}") : Closing (advance u)

private theorem after (tag : (token u).text ≠ "<eof>") (end_ : Terminated (advance u).tokens) : Live (advance u) :=
  (show Terminated u.tokens from end_).at tag |>.take tag

theorem Closing.live (h : Closing t) (ok : Terminated t.tokens) : Live t := by
  cases h with
  | semi tag => exact after (by simp [tag]) ok
  | brace tag => exact after (by simp [tag]) ok

theorem Body.close (h : Body s ts t) : Closing t := by
  obtain ⟨_,end_,rfl⟩ := h.2.1.close (by decide)
  exact .brace end_

theorem Procedure.close (h : Procedure file s d t) : Closing t := by
  cases h with | parsed _ _ _ _ _ _ _ _ body => exact body.close

theorem Directives.Directive.close (h : Directives.Directive file mods s d t) : Closing t := by
  cases h with
  | dep _ spec => cases spec with | decl _ _ _ stop => exact .semi stop
  | formed _ _ _ body =>
    cases body with
    | absent stop => exact .semi stop
    | rows _ _ right => exact .brace right

theorem Nominals.Members.close (h : Nominals.Members kind s fields t) : Closing t := by
  obtain ⟨_,_,_,_,right,rfl,_⟩ := h
  exact .brace right

theorem Nominals.Decl.close (h : Nominals.Decl file mods s d t) : Closing t := by
  obtain ⟨_,_,_,_,body,_⟩ := h
  unfold Nominals.Definition at body
  split at body
  · obtain ⟨_,_,_,_,stop,rfl,_⟩ := body
    exact .semi stop
  split at body
  · obtain ⟨_,fields,_⟩ := body
    exact fields.close
  split at body
  · obtain ⟨_,_,_,_,fields,_⟩ := body
    exact fields.close
  · obtain ⟨_,_,_,_,_,_,_,fields,_⟩ := body
    exact fields.close

theorem Interfaces.Group.close (h : Interfaces.Group commas r s xs t) : Closing t := by
  obtain ⟨_,_,_,right,rfl⟩ := h
  exact .brace right

theorem Interfaces.Protocol.close (h : Interfaces.Protocol scope file vis s ds t) : Closing t := by
  obtain ⟨_,_,_,_,_,_,_,g,_⟩ := h
  exact g.close

theorem Interfaces.Form.close (h : Interfaces.Form scope file priv s ds t) : Closing t := by
  unfold Interfaces.Form at h
  split at h
  · exact h.close
  · obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,g,_⟩,_⟩ := h
    exact g.close
  · unfold Interfaces.Dynamic at h
    split at h
    · obtain ⟨_,methods,_⟩ := h
      exact methods.close
    · obtain ⟨_,_,_,_,_,_,_,_,g | ⟨stop,_,rfl⟩,_⟩ := h
      · exact g.close
      · exact .semi stop
  · contradiction

namespace Entries

theorem Logical.close (h : Logical file mods s x t) : Closing t := by
  cases h with
  | provider _ _ stop => exact .semi stop
  | procedure _ _ body =>
    unfold Tail at body
    split at body
    · obtain ⟨_,raw,_⟩ := body
      exact raw.close
    · rw [←body.2.2]; exact .semi body.1

theorem Selected.close (h : Selected file vis mob s x t) : Closing t := by
  unfold Selected at h
  dsimp only at h
  split at h
  · exact h.close
  split at h
  · exact h.close
  split at h
  · obtain ⟨_,d,_⟩ := h; exact d.close
  split at h
  · obtain ⟨_,d,_⟩ := h; exact d.close
  · cases h with
    | raw d => exact d.close
    | foreign d => exact d.close

theorem Batch.close (h : Batch file value s xs t) : Closing t := by
  unfold Batch at h
  split at h
  · obtain ⟨_,_,_,_,_,stop,_,rfl⟩ := h
    exact .semi stop
  unfold DeclarationsBatch at h
  split at h
  · obtain ⟨_,g,_⟩ := h; exact g.close
  obtain ⟨_,_,_,_,_,_,g⟩ := h
  cases g with
  | interface_ _ ds => exact ds.close
  | single _ x => exact x.close

end Entries

theorem Batches.close (h : Batches file value s xs t) (start : Closing s) : Closing t := by
  induction h with
  | stop => exact start
  | next _ batch _ ih => exact ih batch.close

theorem Module.end_ (h : Module file s n out t) : Closing t ∧ (token t).text = "<eof>" := by
  obtain ⟨_,_,_,_,_,semi,sec⟩ := h
  refine ⟨?_,sec.eof⟩
  obtain ⟨_,rows,_⟩ := sec
  exact rows.close (.semi semi)

theorem Closing.last (h : Closing t) (ok : Terminated t.tokens) (eof : (token t).text = "<eof>") :
    t.pos + 1 = t.tokens.size := by
  have here := (h.live ok).inside
  exact (ok.index (Array.getElem?_eq_getElem here)).mp (by simpa [token,here] using eof)

theorem Module.position (h : Module file s n out t) (ok : Terminated s.tokens) : t.pos + 1 = s.tokens.size := by
  rw [←h.span.tokens]
  exact h.end_.1.last (h.span.tokens.symm ▸ ok) h.end_.2

theorem Document.complete (h : Document path text file n out) :
    ∃ ts t, MixedInput path text ts ∧ Module file {path,tokens := ts} n out t ∧ t.pos+1 = ts.size := by
  obtain ⟨ts,t,lexed,read⟩ := h
  exact ⟨ts,t,lexed,read,read.position lexed.terminated⟩

end ViveProofs.Parser.Frames
