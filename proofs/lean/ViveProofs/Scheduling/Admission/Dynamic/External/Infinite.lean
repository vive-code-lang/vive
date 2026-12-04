-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Split
import ViveProofs.Scheduling.Admission.Dynamic.External.Terminal
import ViveProofs.Scheduling.Admission.Dynamic.Endless

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (Converges)
open Vive.Compiler.Correspondence.Scheduling (phase driven Diverges)

theorem Exact.finite (h : Exact e b n out x) : ¬ e.endless b := by
  apply Session.bounded (n := n)
  intro ticks len
  obtain ⟨_,_,_,path,_⟩ := h.ready (Nat.le_of_eq len.symm)
  exact ⟨_,_,_,path,by cases out <;> intro bad <;> cases bad⟩

theorem finished_at {e : Session σ} (path : e.path b ticks task z r) (ends : phase task ≠ .live) :
    ∃ stop_, Finished e b ticks stop_ (z.1.memory,r,z.2) := by
  cases task <;> try contradiction
  exact ⟨_,_,_,z.1,path,rfl⟩

theorem NoErrors.accepts (reply : NoErrors poll) (linked : Linked p d poll) : Runnable.Accepts p names d := by
  intro q reg has args _ m h
  obtain ⟨n,_,hit⟩ := reg
  have found : Machine.findProc p n = .ok q := by rw [Machine.findProc,hit]
  obtain ⟨_,leaf⟩ := Option.isSome_iff_exists.mp has
  rw [linked found leaf]
  exact reply _ _ _ _

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d) (law : c.Separated xs) (fit : aligned c.proc xs)

include c ok service yes law fit

omit yes in
theorem never {x : Store σ} (no : ¬Converges (source src pol (settled poll)) name xs x) :
    (c.session d cfg pol xs x.1 x.2.2).Never x.2.1 := by
  intro _ _ _ _ path
  apply Classical.byContradiction
  intro ended
  obtain ⟨_,done⟩ := finished_at path ended
  obtain ⟨v,_,returned_,_⟩ := c.terminal ok service law fit (x := x) done
  exact no ⟨v,_,returned_⟩

theorem absent_iff {x : Store σ} : ¬Converges (source src pol (settled poll)) name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).endless x.2.1 := by
  constructor
  · intro no
    exact (Session.Never.always (c.never ok service law fit no) (c.available fit service.replies yes) id).endless
  · rintro inf ⟨_,_,done⟩
    obtain ⟨_,_,_,time,_⟩ := (c.exact_iff (cfg := cfg) ok service law).mp done
    exact time.finite inf

omit yes

theorem enabled {x : Store σ} (never_ : ¬∃ msg, Diagnostic src pol poll name xs x msg) :
    (c.session d cfg pol xs x.1 x.2.2).Enabled x.2.1 := by
  intro ticks t w z past i
  cases step : (c.session d cfg pol xs x.1 x.2.2).step i w t z with
  | ok pair => exact ⟨pair.1,pair.2,rfl⟩
  | error msg => exact (never_ ⟨msg,(c.error_iff ok service law fit).mpr ⟨ticks,i,t,w,z,past,step⟩⟩).elim

theorem ongoing {x : Store σ} (inf : Infinite src pol poll name xs x) :
    (c.session d cfg pol xs x.1 x.2.2).Forever x.2.1 order :=
  Session.Never.driven (c.never ok service law fit inf.unfinished)
    (c.enabled ok service law fit (fun ⟨_,bad⟩ => inf.diagnostic bad)) order

theorem failed_finite {x : Store σ} (err : Diagnostic src pol poll name xs x msg) :
    ¬(c.session d cfg pol xs x.1 x.2.2).endless x.2.1 := by
  obtain ⟨n,at_⟩ := (c.error_time (cfg := cfg) ok service law fit).mp err
  rintro ⟨path,grants,init,src_,raw⟩
  obtain ⟨ts,len,run⟩ := raw.prefix n
  rw [init,src_] at run
  obtain ⟨_,i,go,_⟩ := raw n
  obtain ⟨_,_,_,past,bad⟩ := at_ ts len i
  obtain ⟨eq,same⟩ := Prod.mk.inj (past.unique run)
  obtain ⟨mem,stream⟩ := Prod.mk.inj same
  rw [eq,mem,stream] at bad
  cases bad.symm.trans go

/-- An infinite live hosted path exists precisely when
    the source has an infinite execution or reaches a single
    provider invocation whose polls never deliver a reply. -/
theorem infinite_iff {x : Store σ} : Infinite src pol poll name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).endless x.2.1 := by
  constructor
  · exact fun inf => (c.ongoing (order := id) ok service law fit inf).endless
  · intro inf
    apply (infinite_cases c.toSequential ok fit service.words).mpr
    refine ⟨?_,fun ⟨_,bad⟩ => c.failed_finite ok service law fit bad inf⟩
    rintro ⟨_,_,done⟩
    obtain ⟨_,_,_,time,_⟩ := (c.exact_iff (cfg := cfg) ok service law).mp done
    exact time.finite inf

theorem forever_iff {x : Store σ} : Infinite src pol poll name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).Forever x.2.1 order :=
  ⟨c.ongoing ok service law fit,fun h => (c.infinite_iff ok service law fit).mpr h.endless⟩

/-- A physical voter can cause infinite execution exactly
    when some source stream diverges or waits indefinitely. -/
theorem possible_iff :
    (∃ b, Infinite src pol poll name xs (m,b,h)) ↔
      ∃ vote, Diverges (driven d p cfg pol vote) (c.session d cfg pol xs m h).begin_ := by
  rw [Dynamic.diverges_iff]
  exact exists_congr fun b => c.infinite_iff (x := (m,b,h)) ok service law fit

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
