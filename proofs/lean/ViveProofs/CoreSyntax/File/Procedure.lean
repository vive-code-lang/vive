-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Source

/-! Source provenance of ordinary procedures. A physical opening row
    initializes exactly the parsed procedure header. The closing row
    publishes the pending procedure without changing its body. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

def ProcedureBlock (d : Declaration) := d.words.head? = some "proc"

def written (r : Row) := tokens r.slice.toString

def lineAt (file : Option String) (r : Row) := located file r (written r)

theorem Words.start (words : Words none r ws) : written r = ws := Unicode.tokens_iff _ |>.mpr words

theorem Words.body (words : Words (some d) r ws) (proc : ProcedureBlock d) : written r = ws := by
  change d.words.head? = some "proc" at proc
  simp only [Words,ordinary,Option.any_some,proc] at words
  exact (Unicode.tokens_iff _).mpr words

@[simp] theorem extended_isProc : ProcedureBlock (extended d line) ↔ ProcedureBlock d := by rfl

private theorem same (p : Procedure) (line : Line) : (annotated line p).words = (header line).words := rfl

def Declared (line : Line) (d : Declaration) := ∃ p, d = annotated line p ∧ Header.Declared line.words p

theorem Open.owner (h : Open line s z) (clear : s.owner = none)
    (active : z.owner = some d) (proc : ProcedureBlock d) : Declared line d := by
  simp only [Open] at h
  split at h
  case h_1 | h_2 => obtain ⟨_,_,rfl⟩ := h; simp [Draft.pushed,clear] at active
  case h_3 =>
    obtain ⟨p,sig,rfl⟩ := h
    exact ⟨p,(Option.some.inj active).symm,sig⟩
  case h_4 =>
    obtain ⟨_,rfl⟩ := h
    cases Option.some.inj active
    simp_all [ProcedureBlock,Draft.opened]
  case h_5 | h_6 =>
    cases h
    cases Option.some.inj active
    simp_all [ProcedureBlock,Draft.opened]
  case h_7 => cases h; simp [Draft.pushed,clear] at active

theorem Open.members (h : Open line s z) (mem : d ∈ z.module_.declarations.toList) (proc : ProcedureBlock d) :
    d ∈ s.module_.declarations.toList := by
  simp only [Open] at h
  split at h
  case h_1 | h_2 =>
    obtain ⟨_,_,rfl⟩ := h
    simp only [Draft.pushed,Array.push, List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with m | rfl
    · exact m
    · simp_all [ProcedureBlock,same]
  case h_3 => obtain ⟨_,_,rfl⟩ := h; exact mem
  case h_4 => obtain ⟨_,rfl⟩ := h; exact mem
  case h_5 | h_6 => cases h; exact mem
  case h_7 =>
    cases h
    simp only [Draft.pushed,Array.push, List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with m | rfl
    · exact m
    · unfold ProcedureBlock at proc
      cases e : (header line).words <;> simp_all

theorem finish_members (h : Blocks.finishBlock m owner = .ok z)
    (member : d ∈ z.declarations.toList) (proc : ProcedureBlock d) :
    d ∈ m.declarations.toList ∨ d = owner := by
  unfold Blocks.finishBlock at h
  split at h
  · obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok h
    cases done
    simp only [Array.push, List.concat_eq_append,List.mem_append,List.mem_singleton] at member
    rcases member with (old | rfl) | rfl
    · exact .inl old
    all_goals
      cases e : owner.isPrivate <;> simp [ProcedureBlock,Declaration.words,Line.words,Instruction.words,e] at proc
  · cases h
    simpa using member

end ViveProofs.CoreSyntax.File
