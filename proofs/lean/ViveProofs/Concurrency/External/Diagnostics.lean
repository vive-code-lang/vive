-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.History

/-! Errors on a finite worker order are attributable to a failed
    foreign call or an earlier supplied value that violates its
    contract. On traces of valid values, the request and error
    string identify the precise failing turn. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type} {e : Session σ} {driver : Driver σ} {s : State σ}

abbrev Failed (e : Session σ) (driver : Driver σ)
    (t : Task) (s : State σ) (ticks : List Nat) (msg : String) :=
  Boundary e driver t s ticks (fun r host => r.reply driver host = .error msg)

abbrev Broken (e : Session σ) (driver : Driver σ)
    (t : Task) (s : State σ) (ticks : List Nat) :=
  Boundary e driver t s ticks (fun r host => Rejects e driver host r)

theorem Failed.reports (fail : Failed e driver t s ticks msg) :
    e.run driver t s ticks = .error msg := by
  obtain ⟨before,i,_,_,⟨w,host⟩,_,rfl,history,found,reply⟩ := fail
  apply history.failed
  cases interaction found with
  | call _ uses =>
    rw [Session.next,Session.step,uses,reply]
    rfl

theorem Valid.outcome (start : Valid e t s) (ticks : List Nat) :
    (∃ u z, History e driver t s ticks u z) ∨
      (∃ msg, Failed e driver t s ticks msg) ∨ Broken e driver t s ticks := by
  rcases start.traverse ticks (driver := driver) with good | ⟨xs,i,ys,u,z,r,j,h,seen,fail⟩
  · exact .inl good
  rcases Request.invalid fail with ⟨msg,err⟩ | broken
  · exact .inr (.inl ⟨msg,xs,i,ys,u,z,r,j,h,seen,err⟩)
  · exact .inr (.inr ⟨xs,i,ys,u,z,r,j,h,seen,broken⟩)

theorem Valid.error (start : Valid e t s) (bad : e.run driver t s ticks = .error why) :
    Failed e driver t s ticks why ∨ Broken e driver t s ticks := by
  rcases start.outcome ticks (driver := driver) with ⟨_,_,good⟩ | ⟨_,fail⟩ | wrong
  · cases bad.symm.trans good.run
  · cases bad.symm.trans (Failed.reports fail)
    exact .inl fail
  · exact .inr wrong

def CheckedPrefix (e : Session σ) (driver : Driver σ)
    (t : Task) (s : State σ) (ts : List Nat) (property : Request → σ → Prop) :=
  ∀ {xs i ys u z r}, ts = xs++i::ys → e.run driver t s xs = .ok (u,z) →
    e.inspect i u z.1 = .ok (u,z.1,some r) → property r z.2

abbrev Compliant (e : Session σ) (driver : Driver σ)
    (t : Task) (s : State σ) (ticks : List Nat) :=
  CheckedPrefix e driver t s ticks (fun r host => ¬Rejects e driver host r)

abbrev Supplied (e : Session σ) (driver : Driver σ)
    (t : Task) (s : State σ) (ticks : List Nat) :=
  CheckedPrefix e driver t s ticks (fun r host => r.delivers e driver host)

private theorem Compliant.excludes (h : Compliant e driver t s ticks) : ¬Broken e driver t s ticks := by
  rintro ⟨_,_,_,_,_,_,eq,run,inspect,bad⟩
  exact h eq run.run inspect bad

theorem Valid.error_iff (start : Valid e t s) (clean : Compliant e driver t s ticks) :
    e.run driver t s ticks = .error why ↔ Failed e driver t s ticks why :=
  ⟨fun bad => (start.error bad).resolve_right (Compliant.excludes clean),Failed.reports⟩

theorem Valid.history (start : Valid e t s) (h : Supplied e driver t s ticks) :
    ∃ u z, History e driver t s ticks u z := by
  rcases start.traverse ticks (driver := driver) with yes | ⟨_,_,_,_,_,_,eq,run,see,bad⟩
  · exact yes
  · exact (bad (h eq run.run see)).elim

theorem History.take {a : List Nat} (h : History e driver t s (a++b) u z) :
    ∃ v n, History e driver t s a v n ∧ History e driver v n b u z := by
  induction a generalizing t s with
  | nil => exact ⟨t,s,.empty,h⟩
  | cons _ _ ih =>
    cases h with
    | step clean one more =>
      obtain ⟨_,_,head,rest⟩ := ih more
      exact ⟨_,_,.step clean one head,rest⟩

theorem History.supplied (h : History e driver t s ticks u z) : Supplied e driver t s ticks := by
  intro xs i ys v w r same prior seen
  subst ticks
  obtain ⟨_,_,first,rest⟩ := h.take
  cases first.run.symm.trans prior
  cases rest with
  | step clean ran more =>
    cases interaction seen with
    | call _ uses =>
      rw [Session.step,uses] at ran
      cases reply : r.reply driver w.2 <;> simp only [reply,Except.map] at ran
      · contradiction
      rename_i out
      exact ⟨out.1,out.2,reply,clean _ _ _ seen reply⟩

theorem Valid.supplied_iff (start : Valid e t s) : Supplied e driver t s ticks ↔
    ∃ u z, History e driver t s ticks u z :=
  ⟨start.history,fun ⟨_,_,h⟩ => h.supplied⟩

theorem Valid.runs (start : Valid e t s) (h : Supplied e driver t s ticks) :
    ∃ u z, e.run driver t s ticks = .ok (u,z) ∧ Valid e u z := by
  obtain ⟨u,z,history⟩ := start.history h
  exact ⟨u,z,history.run,history.valid start⟩

def closed (p : Checked) (names : List String) :=
  names.all fun name => (p.findProc? name).all fun q => q.decl.nativeLeaf.isNone

theorem Valid.closed (start : Valid e t s) (internal : External.closed e.program e.names) : Supplied e driver t s ticks := by
  rcases start.traverse ticks (driver := driver) with ⟨_,_,history⟩ | ⟨_,i,_,_,_,_,_,before,seen,_⟩
  · exact history.supplied
  obtain ⟨_,_,_,_,⟨q,⟨n,mem,found⟩,native,_⟩,_⟩ := ((before.valid start).next i).offered seen
  have no := List.all_eq_true.mp internal n mem
  rw [found] at no
  cases h : q.decl.nativeLeaf <;> simp_all

end ViveProofs.Concurrency.External
