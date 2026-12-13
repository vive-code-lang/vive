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

private theorem Inventory.dedent (h : Inventory known s) (r : Row) : Inventory known (s.dedent r) := by
  unfold State.dedent
  split
  · rename_i d cur
    split
    · refine ⟨by simp,?_⟩
      intro x mem single
      simp only [State.publish,Array.push,List.concat_eq_append,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact h.result _ old single
      · exact (single (h.owner _ cur)).elim
    · exact h
  · exact h

theorem Inventory.next {ctx : Vive.Source.Bodies.Context} (h : Inventory known s) (auth : Authored text r)
    (publishes : ∀ d, Published ctx.calls.nominals (headerAt ctx.file r) d → known d)
    (next : s.read ctx.calls.nominals ctx.file r = .ok t) : Inventory known t := by
  obtain ⟨b,run,rfl⟩ := ((issueRow_iff _).mp next).2
  apply Inventory.dedent
  obtain ⟨line,issued,next⟩ := bind_ok run
  unfold State.add at next
  by_cases empty : line.words.isEmpty
  · simp only [empty,if_true,pure,Except.pure,Except.ok.injEq] at next
    subst b
    exact ⟨h.owner,h.result⟩
  simp only [if_neg empty] at next
  cases cur : s.current with
  | none =>
    rw [cur] at issued next
    change Except.ok _ = Except.ok _ at issued
    obtain ⟨ws,words,eq⟩ := (line_iff (current := none) (file := ctx.file) auth).mp (Except.ok.inj issued)
    rw [eq] at next
    rw [←words.start] at next
    simp only [pure_bind,bind_pure] at next
    obtain ⟨block,added⟩ := dispatch cur (line := headerAt ctx.file r) next
    refine ⟨block,?_⟩
    intro d mem single
    rcases added d mem with m | pub
    · exact h.result d m single
    · exact publishes d pub
  | some active =>
    rw [cur] at next
    simp only [beq_iff_eq] at next
    change (if line.words = ["end"] then _ else _) = _ at next
    split at next
    · split at next
      · simp [Line.problem,bind,Except.bind] at next
      simp only [pure_bind] at next
      obtain ⟨_,done,eq⟩ := bind_ok next
      cases eq
      exact ⟨by simp,fun d mem single => h.result d (finished done ((h.owner _ cur).rewritten _) mem single) single⟩
    · cases next
      refine ⟨?_,h.result⟩
      intro d hit
      cases Option.some.inj hit
      exact (h.owner active cur).extended

private theorem Inventory.read (h : Inventory known s) (empty : ctx.sites = #[]) (all : ∀ r ∈ rows, Authored text r ∧
    ∀ d, Published ctx.calls.nominals (headerAt ctx.file r) d → known d)
    (run : Read (File.Block ctx) rows s t) : Inventory known t := by
  induction run with
  | done => exact h
  | more step _ ih =>
    obtain ⟨⟨source,pub⟩,rest⟩ := List.forall_mem_cons.mp all
    exact ih (h.next source pub (step.original empty)) rest

theorem origin (physical : direct text) (cache : Original prepared) (doc : Document text rows stop)
    (read : Vive.Source.parseCore text file imports prepared = .ok m) (mem : d ∈ m.declarations.toList) (single : ¬Block d) :
    Origin (scope file imports prepared).calls.nominals file rows d := by
  obtain ⟨_,b,steps,_,rfl⟩ := (parseCore_plain physical cache doc).mp read
  have empty : (scope file imports prepared).sites = #[] := by simp [scope,Vive.Source.bodyContext,cache.1]
  refine (Inventory.read (text := text) (known := Origin _ _ rows) .initial empty ?_ steps).result d mem single
  intro r hit
  exact ⟨Stream.authored doc (Text.Suffix.start text) r hit,fun _ pub => ⟨r,hit,pub⟩⟩

end ViveProofs.CoreSyntax.File.Immediate
