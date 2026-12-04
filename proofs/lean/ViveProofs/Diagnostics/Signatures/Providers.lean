-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Inventory
import ViveProofs.Diagnostics.Captured.Targets
import Vive.Core.Check.Dispatch

/-! Joined providers create forwarding workers and rewrite only call-target rows. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

open SourceRows (All loop)

/-- A provider adapter is introduced at a particular input call.
    The ordinary workers retain their individual source rows. -/
inductive Forward (inputs : List Proc) (q : Proc) : Prop
  | retained (d : Proc) (mem : d ∈ inputs) (source : Retains d q)
  | adapter (d : Proc) (mem : d ∈ inputs) (source : Position d q.location) (made : Adapter q)

theorem Forward.source (has : Forward inputs q) (loc : Position q site) : ∃ d ∈ inputs, Position d site := by
  cases has with
  | retained d mem source => exact ⟨d,mem,source.position loc⟩
  | adapter d mem source made => rw [made.uniform.site loc]; exact ⟨d,mem,source⟩

theorem Forward.issued (has : Forward inputs q) : Issued inputs deps q := by
  cases has with
  | retained d mem source => exact .retained d mem source
  | adapter d mem source made => exact made.issued (.original d (List.mem_append_left _ mem) source)

def Family (inputs workers : List Proc) := ∀ q ∈ workers, Forward inputs q

private theorem Family.refl (ds : List Proc) : Family ds ds := fun q mem => .retained q mem (.refl q)
private theorem Family.empty : Family ds [] := by simp [Family]

private abbrev Names := Std.HashMap (String × String) String

private abbrev Outer := MProd Names (MProd (Array Proc) (Array Proc))

private def Workers (ds : List Proc) (s : Outer) := Family ds s.2.1.toList ∧ Family ds s.2.2.toList

private abbrev Inner := MProd (Array Line) (MProd Names (Array Proc))

private def Calls (srcs : List Proc) (d : Proc) (s : Inner) :=
  All (Positioned d) s.1 ∧ Family srcs s.2.2.toList

private theorem push {arr : Array Proc} (before : Family srcs arr.toList) (next : Forward srcs d) :
    Family srcs (arr.push d).toList := by simpa [Family,or_imp,forall_and] using And.intro before next

private theorem update {lines : Array Line} (before : All (Positioned d) lines)
    (loc : Position d line.location) (extra : line.words ≠ ["fault"]) : All (Positioned d) (lines.set! n line) := by
  intro row mem
  obtain ⟨i,hit⟩ := Array.mem_iff_getElem?.mp mem
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hit
  split at hit
  · split at hit <;> try contradiction
    cases Option.some.inj hit
    exact .new loc extra
  · exact before _ (Array.mem_of_getElem? hit)

private theorem redirected {line : Line} (source : line.words = "call" :: target :: args) (name : String) :
    (retargetWorker name line).words ≠ ["fault"] := by
  intro fault
  have kept : Captured.Same line.words (retargetWorker name line).words :=
    Captured.instruction _ (fun _ => pure name)
  have bad : Captured.command (retargetWorker name line).words = ["fault"] := by
    rw [fault]
    simp [Captured.command,CoreSyntax.Body.statement_plain (w:="fault") (by decide)]
  have eq := kept.explicit_ bad
  simp [source,fault] at eq

private theorem position {n : Nat} (op : d.body[n]!.words = "call" :: spelling :: rest) : Position d d.body[n]!.location := by
  by_cases inside : n < d.body.size
  · rw [getElem!_pos d.body n inside]
    exact .row (Array.getElem_mem _)
  rw [getElem!_neg d.body n inside] at op
  contradiction

private theorem nested {step : α → Inner → Result (ForInStep Inner)}
    (before : Calls srcs d init) (run : forIn (xs : List α) init step = .ok out)
    (each : ∀ x v result, Calls srcs d v → step x v = .ok result → ControlFlow.Yields (Calls srcs d) result) :
    Calls srcs d out :=
  loop (Calls srcs d) run before (by
    intro x _ v prior
    unfold Result.Ensures
    exact fun y read => each x v y prior read)

structure ProviderResult (p out : Program) : Prop where
  family : Family p.procs out.procs
  bindings : out.bindings = p.bindings

theorem providerResult (ok : parallelProviders p hs = .ok out) : ProviderResult p out := by
  simp only [parallelProviders,pure_bind,Std.Range.forIn_eq_forIn_range'] at ok
  split at ok <;> try {cases Except.ok.inj ok; exact ⟨Family.refl _,rfl⟩}
  split at ok <;> try {cases Except.ok.inj ok; exact ⟨Family.refl _,rfl⟩}
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨_,_,ok⟩ := Result.bind_ok ok
  obtain ⟨⟨names,edited,workers⟩,scan,ok⟩ := Result.bind_ok ok
  have all := loop (Workers p.procs) scan ⟨Family.empty,Family.empty⟩ (by
    rintro d mem ⟨keys,ds,ws⟩ ⟨earlier,helpers⟩
    unfold Result.Ensures
    intro out ok
    dsimp only at ok
    split at ok
    · cases Except.ok.inj ok
      exact ⟨push earlier (.retained d mem (.refl d)),helpers⟩
    obtain ⟨⟨rows,newKeys,newWorkers⟩,read,ok⟩ := Result.bind_ok ok
    have swapped := nested (srcs := p.procs) (d := d) ⟨(Retains.refl d).positions,helpers⟩ read (by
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
                refine ⟨update body loc (redirected (by assumption) _),?_⟩
                first
                | exact workers
                | exact push workers (.adapter d mem loc (.fixed rfl rfl))))
        | obtain ⟨_,_,one⟩ := Result.bind_ok one
        | simp only [pure_bind] at one
        | split at one)
    cases Except.ok.inj ok
    exact ⟨push earlier (.retained d mem ⟨⟨rfl,rfl,rfl⟩,swapped.1⟩),swapped.2⟩)
  cases Except.ok.inj ok
  refine ⟨?_,rfl⟩
  simpa [Workers,Family,or_imp,forall_and] using all

theorem forwarded (ok : parallelProviders p hs = .ok out) : Inventory p.procs deps out.procs :=
  fun q mem => ((providerResult ok).family q mem).issued

theorem providers (ok : parallelProviders p hs = .ok out) : Links p.procs out.procs :=
  (forwarded (deps := []) ok).links

end ViveProofs.Diagnostics.Signatures
