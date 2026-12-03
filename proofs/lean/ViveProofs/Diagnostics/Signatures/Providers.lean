-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import Vive.Core.Check.Dispatch

/-! Joined providers create forwarding workers and rewrite only call-target rows. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open SourceRows (All loop)

private abbrev Names := Std.HashMap (String × String) String

private abbrev Outer := MProd Names (MProd (Array Proc) (Array Proc))

private def Workers (ds deps : List Proc) (s : Outer) := Inventory ds deps s.2.1.toList ∧ Inventory ds deps s.2.2.toList

private abbrev Inner := MProd (Array Line) (MProd Names (Array Proc))

private def Calls (srcs deps : List Proc) (d : Proc) (s : Inner) :=
  All (Positioned d) s.1 ∧ Inventory srcs deps s.2.2.toList

private theorem push {arr : Array Proc} (before : Inventory srcs deps arr.toList) (next : Issued srcs deps d) :
    Inventory srcs deps (arr.push d).toList := by simp [before,next]

private theorem update {lines : Array Line} (before : All (Positioned d) lines)
    (loc : Position d line.location) (extra : multiple line.words) : All (Positioned d) (lines.set! n line) := by
  intro row mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit <;> try contradiction
    cases Option.some.inj hit
    exact .new loc (by intro bad; simp [bad,multiple] at extra)
  · exact before _ (Array.mem_of_getElem? hit)

private theorem position {n : Nat} (op : d.body[n]!.words = "call" :: spelling :: rest) : Position d d.body[n]!.location := by
  by_cases inside : n < d.body.size
  · rw [getElem!_pos d.body n inside]
    exact .row (Array.getElem_mem _)
  rw [getElem!_neg d.body n inside] at op
  contradiction

private theorem nested {step : α → Inner → Result (ForInStep Inner)}
    (before : Calls srcs deps d init) (run : forIn (xs : List α) init step = .ok out)
    (each : ∀ x v result, Calls srcs deps d v → step x v = .ok result → ControlFlow.Yields (Calls srcs deps d) result) :
    Calls srcs deps d out :=
  loop (Calls srcs deps d) run before (by
    intro x _ v prior
    unfold Result.Ensures
    exact fun y read => each x v y prior read)

theorem forwarded (ok : parallelProviders p hs = .ok out) : Inventory p.procs deps out.procs := by
  simp only [parallelProviders,pure_bind,Std.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try {cases Except.ok.inj ok; exact Inventory.refl _}
  split at ok <;> try {cases Except.ok.inj ok; exact Inventory.refl _}
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨names,edited,workers⟩,scan,ok⟩ := Result.bind_ok ok
  have all := loop (Workers p.procs deps) scan ⟨Inventory.empty,Inventory.empty⟩ (by
    rintro d mem ⟨keys,ds,ws⟩ ⟨earlier,helpers⟩
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok
      exact ⟨push earlier (.original mem),helpers⟩
    obtain ⟨⟨rows,newKeys,newWorkers⟩,read,ok⟩ := Result.bind_ok ok
    have swapped := nested (deps := deps) (srcs := p.procs) (d := d) ⟨(Retains.refl d).positions,helpers⟩ read (by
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
             | (have loc : Position d d.body[n]!.location := position (by assumption)
                refine ⟨update body loc rfl,?_⟩
                first
                | exact workers
                | exact push workers (Adapter.issued (.fixed rfl rfl) (.original d (List.mem_append_left _ mem) loc))))
        | obtain ⟨_,_,one⟩ := Result.bind_ok one
        | simp only [pure_bind] at one
        | split at one)
    cases Except.ok.inj ok
    exact ⟨push earlier (.retained d mem ⟨⟨rfl,rfl,rfl⟩,swapped.1⟩),swapped.2⟩)
  cases Except.ok.inj ok
  simpa [Workers] using all

theorem providers (ok : parallelProviders p hs = .ok out) : Links p.procs out.procs :=
  (forwarded (deps := []) ok).links

end ViveProofs.Diagnostics.Signatures
