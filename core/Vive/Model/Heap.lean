import Vive.Model.Certificate
import Vive.System

namespace Vive.Model.Heap

open Vive.Language

abbrev Checked := Model.Certificate System.rules

/-- A library may return an owner. At the CLI boundary no caller exists to
    receive one, so either exit has to discharge or transfer every owner. -/
structure Executable (p : Checked) where
  mainId : Nat
  decl : Language.Proc System.Ctx System.Op Nat
  lookup : p.core[mainId]? = some decl
  startsVacant : ∀ k ∈ decl.entry, k = .vacant
  closesOwners : ∀ b, System.Kind.owner ∉ Language.pick decl.exits b

def Executable.start {p : Checked} (exe : Executable p) : Machine System.State System.Cut :=
  .active exe.mainId 0 (System.initial exe.decl.entry.length)

/-- The image here is the actual instruction stream resolved from the input
    text. The acquisition history is observed on raw scheduler events. -/
theorem executable_safe {p : Checked} (exe : Executable p) (schedule : List (Turn Bool)) :
    ∃ m, run System.runtime p.image exe.start () schedule = some (m, ()) ∧
      System.ForkSafe m ∧
      ((System.allRows m).flatMap System.Row.tracked).Perm (System.history p.image exe.start schedule) ∧
      ((System.allRows m).flatMap System.Row.tracked).Nodup ∧
      ((System.unwind m).flatMap System.Row.terminalIds).Perm (System.history p.image exe.start schedule) ∧
      ((System.unwind m).flatMap System.Row.terminalIds).Nodup ∧
      ∀ b x, m.result? = some (b,x) →
        System.Rep (List.range exe.decl.entry.length) (pick exe.decl.exits b) x ∧
        (x.flatMap System.Row.terminalIds).Perm (System.history p.image exe.start schedule) ∧
        (x.flatMap System.Row.terminalIds).Nodup := by
  have entry := List.eq_replicate_of_mem exe.startsVacant
  have safe := System.checked_program p.admitted exe.lookup exe.decl.entry.length entry schedule
  obtain ⟨m, ran, perm, unique, apart, cancelled, once, finished⟩ := safe
  refine ⟨m, ran, apart, perm, unique, cancelled, once, ?_⟩
  intro b x stop
  obtain ⟨rep, close⟩ := finished b x stop
  exact ⟨rep, close (exe.closesOwners b)⟩

end Vive.Model.Heap
