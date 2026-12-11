-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Certificate
import Vive.Core.IR.ControlFlow

namespace Vive.Core.Reference.BankLifetime
namespace Unsaved

open System (Row)
open Scheduler (Task Activation overlay physical_at)
variable {q : CheckedProc} {rs : Array Row} {a : Activation} {t : Task} {i : Nat}

/-- Without an earlier save, a restore takes the refusal edge. -/
def successors : Instr → List Nat
  | .step (.bank (.restore ..)) _ n => [n]
  | ins => ins.successors

def visits (q : CheckedProc) := (Vive.ControlFlow.reachable q.code.size fun i => successors q.code[i]!).toOption.getD #[]

def includes (size : Nat) (seen : Array Bool) (i : Nat) := i < size && seen[i]!
abbrev here (q : CheckedProc) := includes q.code.size (visits q)

def simple : Op → Bool
  | .drop .. | .choice => true
  | op => ordinary op || (destinations op).isSome

def permitted (size : Nat) (seen : Array Bool) (y n : Nat) : Op → Bool
  | .bank (.restore ..) => includes size seen n
  | op => simple op && includes size seen y && includes size seen n

def permits (size : Nat) (seen : Array Bool) : Instr → Bool
  | .step op y n => permitted size seen y n op
  | .jump y => includes size seen y
  | .ret _ | .fault => true

def routes (q : CheckedProc) (seen : Array Bool) :=
  includes q.code.size seen 0 ∧ ∀ i : Fin q.code.size, seen[i.val]! → permits q.code.size seen q.code[i.val]
instance (q seen) : Decidable (routes q seen) := by unfold routes; infer_instance

/-- Reachable instructions cannot issue banks or save words. Checking
    a graph with restore refusal edges can rule out an allocation even
    when the literal body contains an issuer. -/
abbrev BeforeSave (q : CheckedProc) := routes q (visits q)

theorem BeforeSave.at (h : BeforeSave q) (loc : here q i) (site : q.code[i]? = some ins) :
    permits q.code.size (visits q) ins := by
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp site
  exact h.2 ⟨i,inside⟩ (Bool.and_eq_true_iff.mp loc).2

def Empty (row : Row) := row.next = 0 ∧ row.saved = []
def Initial (rs : Array Row) := ∀ (i : Nat) row, rs[i]? = some row → Empty row

theorem Initial.boot : Initial (BankLifetime.start base q args grants).banks := by
  intro i row at_
  rw [initial_name at_]
  exact ⟨rfl,rfl⟩

theorem Initial.closed (initial : Initial rs) (j : Nat) : Initial (rs.set! j (rs[j]!.close?.getD rs[j]!)) := by
  intro i row at_
  by_cases eq : j = i
  · subst j
    have bound := (Array.getElem?_eq_some_iff.mp at_).1
    simp [Array.set!_eq_setIfInBounds] at bound
    have old := initial i _ (getElem?_pos rs i bound)
    simp [Array.set!_eq_setIfInBounds,bound] at at_
    subst row
    rw [getElem!_pos rs i bound]
    cases value : rs[i].val <;> simpa [Empty,Row.close?,Row.kill,value] using old
  · simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne eq] at at_
    exact initial i row at_

theorem Initial.physical (initial : Initial rs) (ss : Slots) : Initial (Scheduler.physical ss rs).toArray := by
  intro i row at_
  simp only [List.getElem?_toArray,physical_at] at at_
  obtain ⟨r,slot,rfl⟩ := Option.map_eq_some.mp at_
  unfold overlay
  split <;> exact initial i r slot

inductive State (q : CheckedProc) : Task → Prop
  | active {a : Activation} (proc : a.frame.proc = q) (stack : a.stack = []) (loc : here q a.frame.pc)
      (banks : Initial a.banks) : State q (.active a)
  | done (banks : Initial rows) : State q (.returned (.returned ok slots) held rows)
  | fault : State q (.returned (.fault e) held rows)

private theorem unissued (h : Initial rs) (resident : (Table.frame ss rs).Occurs c) : c.row.next = 0 := by
  obtain ⟨i,found⟩ := resident
  exact (h i c.row (Table.frame_get.mp found).2.1).1

theorem State.raw (s : State q t) : ¬(positions t).Stamped key := by
  rintro ⟨r,slot,_,bound⟩
  cases s with
  | fault => obtain ⟨_,impossible⟩ := slot; contradiction
  | done rows => have := unissued rows slot; omega
  | active _ stack _ rows =>
    rcases Table.pair_occurs.mp slot with current|saved
    · have := unissued rows current
      omega
    · rw [stack] at saved
      obtain ⟨_,impossible⟩ := saved
      contradiction

end Unsaved

end Vive.Core.Reference.BankLifetime
