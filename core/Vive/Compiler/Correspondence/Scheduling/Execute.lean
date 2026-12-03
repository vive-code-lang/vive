-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Scheduling.Visit
import Vive.Compiler.Correspondence.Scheduling.Observation

/-! The built-in runner starts both programs with the same bank
    allocation and original grants. It checks for completion before
    each tick and publishes the same per-bank release receipts. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference
open Scheduler (Activation Task World Outcome)

private def AdvanceLoop (R : α → α → Prop) : ForInStep α → ForInStep α → Prop
  | .done a,.done b | .yield a,.yield b => R a b
  | _,_ => False

private theorem loop {α : Type} {a b : α} {R : α → α → Prop} {f g : Nat → α → Result (ForInStep α)}
    (ticks : List Nat) (start : R a b)
    (moves : ∀ tick s t, R s t → Results (AdvanceLoop R) (f tick s) (g tick t)) :
    Results R (forIn ticks a f) (forIn ticks b g) := by
  induction ticks generalizing a b with
  | nil => exact start
  | cons i rest ih =>
    rw [List.forIn_cons,List.forIn_cons]
    apply (moves i a b start).bind
    intro s t pair
    cases s <;> cases t <;> first | exact pair | contradiction | exact ih pair

private abbrev State := MProd (Option Outcome) (MProd Task World)

private def TogetherLoop (p : Checked) (ns : List String) (s t : State) :=
  s.fst.map output = t.fst.map output ∧ Tasks p ns s.snd.fst t.snd.fst ∧ s.snd.snd = t.snd.snd

private theorem runResults (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    Results (fun x y => output x = output y) (Scheduler.execute p a args grants cfg policy fuel m)
      (Scheduler.execute q b args grants cfg policy fuel m) := by
  have site := cert.root one two
  unfold Scheduler.execute
  rw [site.body.header.locals]
  generalize Scheduler.privateBanks _ _ _ = initial
  obtain ⟨banks,world⟩ := initial
  dsimp only
  rw [Std.Range.forIn_eq_forIn_range',Std.Range.forIn_eq_forIn_range']
  apply Results.bind (R := TogetherLoop p cert.names)
  · apply loop
    · exact ⟨rfl,site.start _ _ _,rfl⟩
    · rintro i ⟨exit,worker,u⟩ ⟨out,other,v⟩ ⟨same,tasks,worlds⟩
      change u = v at worlds
      subst v
      dsimp only at tasks ⊢
      have visit := step (cfg := cfg) (policy := policy) (tick := i) (w := u) cert tasks
      have parked := tasks
      cases tasks
      case fault => exact ⟨rfl,.fault,rfl⟩
      case ret => exact ⟨rfl,.ret,rfl⟩
      all_goals
        simp only [pure_bind]
        split
        · exact ⟨rfl,parked,rfl⟩
        · apply visit.bind
          rintro ⟨_,_⟩ ⟨_,_⟩ ⟨trees,ws⟩
          exact ⟨rfl,trees,ws⟩
  · rintro ⟨x,_⟩ ⟨y,_⟩ ⟨same,_⟩
    cases x <;> cases y <;> first | rfl | contradiction | exact Option.some.inj same

/-- Equality for the actual round-robin runner at every fuel budget,
    including an exhaustion error. Synchronous faults retain their
    unwound state, with source location text erased. -/
theorem execute (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    (Scheduler.execute p a args grants cfg policy fuel m).map output =
      (Scheduler.execute q b args grants cfg policy fuel m).map output :=
  (runResults cert one two).projection output output (fun _ _ h => h)

end Vive.Compiler.Correspondence.Scheduling
