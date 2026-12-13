-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.File.Immediate.Dispatch
import ViveProofs.CoreSyntax.File.Plain

/-! During a physical read, the current owner has a block kind.
    Each completed one-line declaration has a publishing source row. -/
namespace ViveProofs.CoreSyntax.File.Immediate
open Vive.Source (Declaration Module Line Instruction)
open Vive.Source.Rows (Row)
open Vive.Source.Blocks (State)
open Vive.Surface.Frame (TypeNames)
open Vive.Core.Result (bind_ok)

def Origin (types : TypeNames) (file : Option String) (rows : List Row) (d : Declaration) :=
  ∃ r ∈ rows, Published types (headerAt file r) d

private structure History (types : TypeNames) (file : Option String) (seen : List Row) (s : State) : Prop where
  owner : ∀ d, s.current = some d → Block d
  result : ∀ d ∈ s.result.declarations.toList, ¬Block d → Origin types file seen d

private theorem History.next (h : History types file seen s) (auth : Authored text r)
    (next : s.read types file r = .ok t) : History types file (seen ++ [r]) t := by
  have old (d) (mem : d ∈ s.result.declarations.toList) (single : ¬Block d) : Origin types file (seen ++ [r]) d := by
    obtain ⟨row,prior,pub⟩ := h.result d mem single
    exact ⟨row,List.mem_append_left _ prior,pub⟩
  unfold State.read at next
  obtain ⟨ws,words,eq⟩ := (line_iff (current := s.current) (file := file) auth).mp rfl
  rw [eq] at next
  unfold State.add at next
  by_cases empty : ws = []
  · simp only [located,Line.words,Instruction.words,empty,List.isEmpty_nil,if_true,pure,Except.pure,Except.ok.injEq] at next
    subst t
    exact ⟨h.owner,old⟩
  have full : (located file r ws).words.isEmpty = false := by change ws.isEmpty = false; simpa
  simp only [full,Bool.false_eq_true,if_false] at next
  cases cur : s.current with
  | none =>
    rw [cur] at words next
    rw [←words.start] at next
    simp only [pure_bind,bind_pure] at next
    obtain ⟨block,added⟩ := dispatch cur (line := headerAt file r) next
    refine ⟨block,?_⟩
    intro d mem single
    rcases added d mem with m | pub
    · exact old d m single
    · exact ⟨r,by simp,pub⟩
  | some active =>
    rw [cur] at next
    simp only [beq_iff_eq] at next
    change (if ws = ["end"] then _ else _) = _ at next
    split at next
    · obtain ⟨_,done,eq⟩ := bind_ok next
      cases eq
      exact ⟨by simp,fun d mem single => old d (finished done ((h.owner _ cur).rewritten _) mem single) single⟩
    · cases next
      refine ⟨?_,old⟩
      intro d hit
      cases Option.some.inj hit
      exact (h.owner active cur).extended

private theorem History.read (h : History ctx.calls.nominals ctx.file seen s) (all : ∀ r ∈ rows, Authored text r)
    (run : Read (File.Block ctx) rows s t) : History ctx.calls.nominals ctx.file (seen ++ rows) t := by
  induction run generalizing seen with
  | done => simpa
  | more step _ ih =>
    obtain ⟨source,rest⟩ := List.forall_mem_cons.mp all
    simpa using ih (h.next source step) rest

theorem origin (physical : direct text) (cache : Original prepared) (doc : Document text rows stop)
    (read : Vive.Source.parseCore text file imports prepared = .ok m) (mem : d ∈ m.declarations.toList) (single : ¬Block d) :
    Origin (scope file imports prepared).calls.nominals file rows d := by
  obtain ⟨_,b,steps,_,rfl⟩ := (parseCore_plain physical cache doc).mp read
  let ctx := scope file imports prepared
  have init shapes : History ctx.calls.nominals ctx.file [] (initial file shapes) := ⟨by simp [initial],by simp [initial]⟩
  exact ((init _).read (Stream.authored doc (Text.Suffix.start text)) steps).result d mem single

end ViveProofs.CoreSyntax.File.Immediate
