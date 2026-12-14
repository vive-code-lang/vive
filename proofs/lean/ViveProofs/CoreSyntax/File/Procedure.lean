-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Source

/-! Source provenance of ordinary procedures. A physical opening row
    initializes exactly the parsed procedure header. The closing row
    publishes the pending procedure without changing its body. -/
namespace ViveProofs.CoreSyntax.File
open Vive.Source
open Rows (Row)

def ProcedureBlock (d : Declaration) := d.words.head? = some "proc"

def FrameBlock (d : Declaration) := ∃ n fields, d.words = "frame"::n::fields

def NamedBlock (d : Declaration) := ProcedureBlock d ∨ FrameBlock d

theorem FrameBlock.head (h : FrameBlock d) : d.words.head? = some "frame" := by
  obtain ⟨_,_,eq⟩ := h
  rw [eq]; rfl

theorem NamedBlock.head (h : NamedBlock d) : d.words.head? = some "proc" ∨ d.words.head? = some "frame" := h.imp id FrameBlock.head

def written (r : Row) := tokens r.slice.toString

def lineAt (file : Option String) (r : Row) := located file r (written r)

def headerAt (file : Option String) (r : Row) := located file r (visibleHeader (written r))

theorem Words.start (words : Words none r ws) : visibleHeader (written r) = ws := by
  obtain ⟨raw,read,rfl⟩ := words
  exact congrArg visibleHeader ((Unicode.tokens_iff _).mpr read)

theorem Words.named (words : Words (some d) r ws) (kind : NamedBlock d) : written r = ws := by
  rcases kind.head with top | top <;>
    simp only [Words,ordinary,Option.any_some,top] at words <;> exact (Unicode.tokens_iff _).mpr words

theorem Words.body (words : Words (some d) r ws) (proc : ProcedureBlock d) : written r = ws := words.named (.inl proc)

@[simp] theorem extended_isProc : ProcedureBlock (extended d line) ↔ ProcedureBlock d := by rfl

private theorem same (p : Procedure) (line : Line) :
    ProcedureBlock (annotated line p) ↔ ProcedureBlock (layout line) := by
  rcases layout_shape line with eq | ⟨_,_,raw,eq⟩
  · rw [eq];rfl
  rw [eq]
  simp only [ProcedureBlock,annotated,Declaration.words,raw]
  simp [Line.words,Instruction.words]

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
  case h_5 =>
    obtain ⟨_,_,rfl⟩ := h
    cases Option.some.inj active
    rw [same] at proc
    simp_all [ProcedureBlock,Draft.opened]
  case h_6 => cases h; simp [Draft.pushed,clear] at active

theorem Open.members (h : Open line s z) (mem : d ∈ z.module_.declarations.toList) (proc : ProcedureBlock d) :
    d ∈ s.module_.declarations.toList := by
  simp only [Open] at h
  split at h
  case h_1 | h_2 =>
    obtain ⟨_,_,rfl⟩ := h
    simp only [Draft.pushed,Array.push, List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with m | rfl
    · exact m
    · rw [same] at proc
      simp_all [ProcedureBlock]
  case h_3 | h_5 => obtain ⟨_,_,rfl⟩ := h; exact mem
  case h_4 => obtain ⟨_,rfl⟩ := h; exact mem
  case h_6 =>
    cases h
    simp only [Draft.pushed,Array.push, List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
    rcases mem with m | rfl
    · exact m
    · unfold ProcedureBlock at proc
      cases e : (layout line).words <;> simp_all

theorem finish_named (h : Blocks.finishBlock m owner = .ok z)
    (member : d ∈ z.declarations.toList) (kind : NamedBlock d) :
    d ∈ m.declarations.toList ∨ d = owner := by
  unfold Blocks.finishBlock at h
  split at h
  · obtain ⟨_,_,done⟩ := Vive.Core.Result.bind_ok h
    cases done
    simp only [Array.push, List.concat_eq_append,List.mem_append,List.mem_singleton] at member
    rcases member with (old | rfl) | rfl
    · exact .inl old
    all_goals
      have head := kind.head
      cases e : owner.isPrivate <;> simp [Declaration.words,Line.words,Instruction.words,e] at head
  · cases h
    simpa using member

theorem finish_members (h : Blocks.finishBlock m owner = .ok z)
    (member : d ∈ z.declarations.toList) (proc : ProcedureBlock d) : d ∈ m.declarations.toList ∨ d = owner :=
  finish_named h member (.inl proc)

end ViveProofs.CoreSyntax.File
