-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.View

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}

/-- Admissible individual responses. The label may select
    both a waiting decision and any offered output words. -/
abbrev Family (α : Type) := α → Poller Unit

def Selects (F : Family α) (g : Poller σ) := ∀ {leaf args m x val y}, g leaf args m x = .ok (val,y) →
  ∃ a, F a leaf args m () = .ok (val,())

def Recordable (F : Family α) := ∀ a, Portable (F a)

variable [Inhabited α] {F : Family α} {g : Poller σ}

def tape (F : Family α) : Poller (List α) := fun leaf args mem xs =>
  (F (xs.headD default) leaf args mem ()).map fun pair => (pair.1,xs.tail)

theorem reading : tape F leaf args m s = .ok (v,k) ↔
    F (s.headD default) leaf args m () = .ok (v,()) ∧ k = s.tail := by
  unfold tape
  cases F _ _ _ _ () with
  | error => simp [Except.map]
  | ok value =>
    obtain ⟨_,⟨⟩⟩ := value
    simp [Except.map,eq_comm]

theorem selects (F : Family α) : Selects F (tape F) :=
  fun run => ⟨_,(reading.mp run).1⟩

theorem no_errors (s : ∀ a, NoErrors (F a)) : NoErrors (tape F) := by
  intro leaf args m xs
  unfold tape
  have ok := s (xs.headD default) leaf args m ()
  cases run : F _ _ _ _ () <;> rw [run] at ok
  · contradiction
  · rfl

theorem recordable (s : Recordable F) : Portable (tape F) := by
  intro leaf args m xs n
  unfold tape
  rw [s (xs.headD default) leaf args m () n]
  cases F _ _ _ _ () <;> rfl

omit [Inhabited α] in
theorem service_of (law : Selects F g) (members : ∀ a, Supplies p names (driver (F a)) (F a)) :
    Supplies p names (driver g) g where
  linked := driver.linked _
  replies := by
    intro n mem q found has args m xs out k run ready
    obtain ⟨key,leaf⟩ := Option.isSome_iff_exists.mp has
    have sel : Machine.findProc p n = .ok q := by rw [Machine.findProc,found]
    rw [driver.linked _ sel leaf] at run
    obtain ⟨a,run⟩ := law run
    have all := (members a).replies
    exact all n mem q found has args m () out () ((driver.linked _ sel leaf).symm ▸ run) ready
  words := by
    intro name spec found xs m s val z fit run
    obtain ⟨a,ok⟩ := law run
    exact (members a).words found fit ok

structure Valid (F : Family α) (p : Checked) (names : List String) : Prop where
  memory : Recordable F
  succeeds : ∀ a, NoErrors (F a)
  members : ∀ a, Supplies p names (driver (F a)) (F a)

theorem Valid.service (h : Valid F p names) : Supplies p names (driver (tape F)) (tape F) := service_of (g := tape F) (F := F) (selects F) h.members

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
