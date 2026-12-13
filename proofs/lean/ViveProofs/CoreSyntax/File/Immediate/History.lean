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

structure Inventory (known : Declaration → Prop) (s : State) : Prop where
  owner : ∀ d, s.current = some d → Block d
  result : ∀ d ∈ s.result.declarations.toList, ¬Block d → known d

theorem Inventory.initial : Inventory known (File.initial file shapes) := ⟨by simp [File.initial],by simp [File.initial]⟩

theorem Inventory.next (h : Inventory known s) (auth : Authored text r)
    (publishes : ∀ d, Published types (headerAt file r) d → known d)
    (next : s.read types file r = .ok t) : Inventory known t := by
  unfold State.read at next
  obtain ⟨ws,words,eq⟩ := (line_iff (current := s.current) (file := file) auth).mp rfl
  rw [eq] at next
  dsimp only at next
  split at next
  · cases next
  unfold State.add at next
  by_cases empty : ws = []
  · simp only [located,Line.words,Instruction.words,empty,List.isEmpty_nil,if_true,pure,Except.pure,Except.ok.injEq] at next
    subst t
    exact ⟨h.owner,h.result⟩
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
    · exact h.result d m single
    · exact publishes d pub
  | some active =>
    rw [cur] at next
    simp only [beq_iff_eq] at next
    change (if ws = ["end"] then _ else _) = _ at next
    split at next
    · obtain ⟨_,done,eq⟩ := bind_ok next
      cases eq
      exact ⟨by simp,fun d mem single => h.result d (finished done ((h.owner _ cur).rewritten _) mem single) single⟩
    · cases next
      refine ⟨?_,h.result⟩
      intro d hit
      cases Option.some.inj hit
      exact (h.owner active cur).extended

private theorem Inventory.read (h : Inventory known s) (all : ∀ r ∈ rows, Authored text r ∧
    ∀ d, Published ctx.calls.nominals (headerAt ctx.file r) d → known d)
    (run : Read (File.Block ctx) rows s t) : Inventory known t := by
  induction run with
  | done => exact h
  | more step _ ih =>
    obtain ⟨⟨source,pub⟩,rest⟩ := List.forall_mem_cons.mp all
    exact ih (h.next source pub step) rest

theorem origin (physical : direct text) (cache : Original prepared) (doc : Document text rows stop)
    (read : Vive.Source.parseCore text file imports prepared = .ok m) (mem : d ∈ m.declarations.toList) (single : ¬Block d) :
    Origin (scope file imports prepared).calls.nominals file rows d := by
  obtain ⟨_,b,steps,_,rfl⟩ := (parseCore_plain physical cache doc).mp read
  refine (Inventory.read (text := text) (known := Origin _ _ rows) .initial ?_ steps).result d mem single
  intro r hit
  exact ⟨Stream.authored doc (Text.Suffix.start text) r hit,fun _ pub => ⟨r,hit,pub⟩⟩

end ViveProofs.CoreSyntax.File.Immediate
