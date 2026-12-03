-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.Check.Dispatch

/-! Joined providers create forwarding workers and rewrite only call-target rows. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open SourceRows (All loop)

private abbrev Names := Std.HashMap (String × String) String

private abbrev Outer := MProd Names (MProd (Array Proc) (Array Proc))

private def Workers (ds : List Proc) (s : Outer) := Links ds s.2.1.toList ∧ Links ds s.2.2.toList

private abbrev Inner := MProd (Array Line) (MProd Names (Array Proc))

private def Calls (srcs : List Proc) (d : Proc) (s : Inner) :=
  All (Preserved d) s.1 ∧ Links srcs s.2.2.toList

private theorem push {arr : Array Proc} (before : Links srcs arr.toList) (next : Linked srcs d) :
    Links srcs (arr.push d).toList := by simp [before,next]

private theorem update {lines : Array Line} (before : All (Preserved d) lines)
    (extra : multiple line.words) : All (Preserved d) (lines.set! n line) := by
  intro row mem fault
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit <;> try contradiction
    cases Option.some.inj hit
    simp [fault,multiple] at extra
  · exact before _ (Array.mem_of_getElem? hit) fault

private theorem nested {step : α → Inner → Result (ForInStep Inner)}
    (before : Calls srcs d init) (run : forIn (xs : List α) init step = .ok out)
    (each : ∀ x v result, Calls srcs d v → step x v = .ok result → ControlFlow.Yields (Calls srcs d) result) :
    Calls srcs d out :=
  loop (Calls srcs d) run before (by
    intro x _ v prior
    unfold Result.Ensures
    exact fun y read => each x v y prior read)

theorem providers (ok : parallelProviders p hs = .ok out) : Links p.procs out.procs := by
  simp only [parallelProviders,pure_bind,Std.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try {cases Except.ok.inj ok; exact Links.refl _}
  split at ok <;> try {cases Except.ok.inj ok; exact Links.refl _}
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨names,edited,workers⟩,scan,ok⟩ := Result.bind_ok ok
  have all := loop (Workers p.procs) scan ⟨Links.empty,Links.empty⟩ (by
    rintro d mem ⟨keys,ds,ws⟩ ⟨earlier,helpers⟩
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok
      exact ⟨push earlier (.original mem),helpers⟩
    obtain ⟨⟨rows,newKeys,newWorkers⟩,read,ok⟩ := Result.bind_ok ok
    have swapped := nested (srcs := p.procs) (d := d) ⟨(Retains.refl d).rows,helpers⟩ read (by
      intro pc v next prior step
      repeat' first
        | cases Except.ok.inj step; exact prior
        | split at step
      obtain ⟨_,calls,step⟩ := Result.bind_ok step
      cases Except.ok.inj step
      apply nested prior calls
      rintro n ⟨arr,names,ws⟩ result ⟨body,workers⟩ one
      dsimp only at one
      repeat' first
        | (cases Except.ok.inj one
           first
             | exact ⟨body,workers⟩
             | exact ⟨update body rfl,workers⟩
             | exact ⟨update body rfl,push workers (.ordinary (ordinary rfl))⟩)
        | obtain ⟨_,_,one⟩ := Result.bind_ok one
        | simp only [pure_bind] at one
        | split at one)
    cases Except.ok.inj ok
    exact ⟨push earlier (.derived d mem ⟨⟨rfl,rfl,rfl⟩,swapped.1⟩),swapped.2⟩)
  cases Except.ok.inj ok
  simpa [Workers] using all

end ViveProofs.Diagnostics.Signatures
