-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Original
import ViveProofs.Diagnostics.Captured.Rebound

/-! Renaming procedure targets preserves every checked schema
    header and clause. Their opcodes carry no target operand. -/
namespace ViveProofs.CoreSyntax.Schemas.Linked
open Vive.Source (Line Instruction statement)
open Vive.Source.Targets (mapApplications indices)
open ViveProofs.Diagnostics.Captured (opcode command)

def Keyword (s : String) := s ∈ ["frame","policy","expose","state"]
def Inert (ws : List String) := ∃ k, Keyword k ∧ ws.head? = some k

theorem heading_inert (h : Heading name fs ws) : Inert ws := by
  rcases h with rfl | rfl
  · exact ⟨"frame",by simp [Keyword],rfl⟩
  · exact ⟨"policy",by simp [Keyword],rfl⟩

private theorem clause (h : Clause f ws g) : Inert ws := by
  cases h with
  | expose => exact ⟨"expose",by simp [Keyword],rfl⟩
  | state => exact ⟨"state",by simp [Keyword],rfl⟩

private theorem clauses (h : Clauses f lines g) : ∀ line ∈ lines, Inert line.words := by
  induction h with
  | done => simp
  | more one _ ih => exact List.forall_mem_cons.mpr ⟨clause one,ih⟩

theorem metadata (h : Declared path d f) : Inert d.header.words ∧ ∀ line ∈ d.body.toList, Inert line.words := by
  obtain ⟨_,form,shared,_,_,cs,_⟩ := h
  exact ⟨heading_inert (heading form shared),clauses cs⟩

private theorem untouched {words : List String} (off : Keyword k) (head : words.head? = some k) : indices words = [] := by
  obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp head
  simp only [Keyword,List.mem_cons,List.not_mem_nil,or_false] at off
  rcases off with rfl | rfl | rfl | rfl <;> rfl

private theorem first {ws : List String} (kw : Keyword k) (head : ws.head? = some k) : opcode ws = some k := by
  obtain ⟨_,rfl⟩ := List.head?_eq_some_iff.mp head
  have no : ':' ∉ k.toList := by
    simp only [Keyword,List.mem_cons,List.not_mem_nil,or_false] at kw
    rcases kw with rfl | rfl | rfl | rfl <;> decide
  simp only [opcode,command,CoreSyntax.Body.statement_plain no,List.head?_cons]

private theorem no_target (fn : String → Id String) (no : indices (statement words).2 = []) :
    (mapApplications words fn).run = words := by
  unfold mapApplications
  cases e : statement words
  simp [e] at no
  simp [no,Id.run]

theorem rebound (h : Inert (Diagnostics.Captured.rebind g l).words) :
    Diagnostics.Captured.rebind g l = l := by
  obtain ⟨k,kw,head⟩ := h
  have orig := (Diagnostics.Captured.rebind_same l g).op.symm.trans (first kw head)
  cases kind : l.content with
  | text ws =>
    have old : opcode ws = some k := by simpa [Line.words,kind,Instruction.words] using orig
    have same := untouched kw old
    change indices (statement ws).2 = [] at same
    simp only [Diagnostics.Captured.rebind,kind,no_target _ same]
    rw [←kind]
  | supplied c =>
    simp [opcode,command,Line.words,kind,Instruction.words,Call.Supplied.statement,Call.Supplied.body] at orig
    rw [←orig] at kw
    simp [Keyword] at kw
    rcases kw with h|h|h|h <;> exact ((Call.Supplied.direct c.mode).different _ (by decide) (by decide) h).elim
  | invoke c =>
    simp [opcode,command,Line.words,kind,Instruction.words,CoreSyntax.Body.statement_plain (by decide : ':' ∉ "call".toList)] at orig
    simp [Keyword,←orig] at kw

end ViveProofs.CoreSyntax.Schemas.Linked
