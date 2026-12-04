-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Status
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
  (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d) (law : independent p) (fit : aligned c.proc xs)

include c ok service yes law fit

theorem never {x : Store σ} (no : ¬Converges (source src pol (settled poll)) name xs x) :
    (c.session d cfg pol xs x.1 x.2.2).Never x.2.1 := by
  intro _ _ _ _ path
  apply Classical.byContradiction
  intro ended
  obtain ⟨_,done⟩ := finished_at path ended
  obtain ⟨v,_,returned_,_⟩ := c.terminal ok service yes law fit (x := x) done
  exact no ⟨v,_,returned_⟩

theorem absent_iff {x : Store σ} : ¬Converges (source src pol (settled poll)) name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).endless x.2.1 := by
  constructor
  · intro no
    exact (Session.Never.always (c.never ok service yes law fit no) (c.available fit service.replies yes) id).endless
  · rintro inf ⟨_,_,done⟩
    obtain ⟨_,_,_,time,_⟩ := (c.exact_iff (cfg := cfg) ok service yes law).mp done
    exact time.finite inf

variable (reply : NoErrors poll)
omit yes
include reply

/-- An infinite live hosted path exists precisely when
    the source has an infinite execution or reaches a single
    provider invocation whose polls never deliver a reply. -/
theorem infinite_iff {x : Store σ} : Infinite src pol poll name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).endless x.2.1 :=
  (incomplete_iff c.toSequential ok fit service.words reply).symm.trans (c.absent_iff ok service (reply.accepts service.linked) law fit)

theorem forever_iff {x : Store σ} : Infinite src pol poll name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).Forever x.2.1 order := by
  constructor
  · intro h
    have no := (incomplete_iff c.toSequential ok fit service.words reply).mpr h
    have yes : Runnable.Accepts p c.names d := reply.accepts service.linked
    exact Session.Never.always (c.never ok service yes law fit no) (c.available fit service.replies yes) order
  · exact fun h => (c.infinite_iff ok service law fit reply).mpr h.endless

/-- A physical voter can cause infinite execution exactly
    when some source stream diverges or waits indefinitely. -/
theorem possible_iff :
    (∃ b, Infinite src pol poll name xs (m,b,h)) ↔
      ∃ vote, Diverges (driven d p cfg pol vote) (c.session d cfg pol xs m h).begin_ := by
  rw [Dynamic.diverges_iff]
  exact exists_congr fun b => c.infinite_iff (x := (m,b,h)) ok service law fit reply

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
