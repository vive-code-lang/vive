-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Frame.Original
import ViveProofs.Diagnostics.Captured.Targets

/-! Renaming procedure targets preserves every checked schema
    header and clause. Their opcodes carry no target operand. -/
namespace ViveProofs.CoreSyntax.Schemas.Linked
open Vive.Source (Line Instruction statement)
open Vive.Source.Targets (mapInstruction mapApplications indices)
open ViveProofs.Diagnostics.Captured (instruction opcode command)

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

private theorem original (fn : String → Id String) (after_ : Inert (mapInstruction ins fn).run.words) :
    (mapInstruction ins fn).run = ins := by
  obtain ⟨k,kw,head⟩ := after_
  cases ins with
  | supplied c =>
    have orig := (instruction (.supplied c) fn).op.symm.trans (first kw head)
    simp [opcode,command,Instruction.words,Call.Supplied.statement,Call.Supplied.body] at orig
    rw [←orig] at kw
    simp [Keyword] at kw
    rcases kw with h|h|h|h <;> exact ((Call.Supplied.direct c.mode).different _ (by decide) (by decide) h).elim
  | invoke c =>
    have e : "call" = k := Option.some.inj head
    simp [Keyword,←e] at kw
  | text ws =>
    have old := (instruction (.text ws) fn).op.symm.trans (first kw head)
    have same := untouched kw old
    change indices (statement ws).2 = [] at same
    change Instruction.text (Id.run (mapApplications ws _)) = _
    rw [no_target _ same]

def rename (fn : String → Id String) (ln : Line) := {ln with content := (mapInstruction ln.content fn).run}

theorem line (ok : Inert (rename fn ln).words) : rename fn ln = ln := by
  unfold rename
  rw [original fn ok]

theorem lines {rs : Array Line} (ok : ∀ ln ∈ (rs.map (rename fn)).toList, Inert ln.words) : rs.map (rename fn) = rs := by
  have same : rs.toList.map (rename fn) = rs.toList.map id := by
    apply List.map_congr_left
    intro x mem
    exact line (ok _ (by rw [Array.toList_map]; exact List.mem_map_of_mem mem))
  rw [List.map_id_fun,←Array.toList_map] at same
  exact Array.toList_inj.mp same

end ViveProofs.CoreSyntax.Schemas.Linked
