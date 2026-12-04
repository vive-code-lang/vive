-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Priority
import ViveProofs.Scheduling.Admission.Dynamic.External.Infinite
import ViveProofs.Scheduling.Admission.Dynamic.ProgressOrder

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Correspondence.Scheduling (Diverges driven phase)
open Lexical.SmallStep (Converges)

namespace Ballots
variable {e : Session σ}

theorem order_iff (model : Model e poll) (free : Movable e poll) (order : Nat → Nat) :
    (∃ b, e.endless b) ↔ ∃ b, e.Forever b order := by
  constructor
  · rintro ⟨bits,path,grants,init,first_,ok⟩
    apply Order.compact.mpr
    intro n
    obtain ⟨ts,size,prefix_⟩ := ok.prefix n
    rw [init,first_] at prefix_
    have live : Live e ts := ⟨bits,_,_,_,prefix_,(ok n).1⟩
    exact living model free live ((Order.size (schedule := order)).trans size.symm)
  · exact fun ⟨_,go⟩ => ⟨_,go.endless⟩

end Ballots

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (fit : aligned c.proc xs)

include c ok service fit

/-- The left-priority scheduler runs indefinitely precisely
    when the source runs indefinitely or polls one supplier
    forever. It consults the very same stream of proposals. -/
theorem forever_left {x : Store σ} : Infinite src pol poll name xs x ↔
    (c.session d cfg pol xs x.1 x.2.2).Forever x.2.1 (fun _ => 0) := by
  rw [Order.continues,infinite_cases c.toSequential ok fit service.words]
  let e := c.session d cfg pol xs x.1 x.2.2
  constructor
  · rintro ⟨no,safe⟩ n t s r path_
    constructor
    · apply Classical.byContradiction
      intro stop_
      obtain ⟨tag,done⟩ := finished_at (e := e) path_ stop_
      obtain ⟨v,answer⟩ := c.left_terminal ok service fit (x := x) done
      exact no ⟨v,_,answer⟩
    · cases run : e.step 0 s t r with
      | ok y => exact ⟨y,rfl⟩
      | error msg => exact (safe ⟨msg,(c.first_error ok service fit).mpr ⟨n,t,s,r,path_,run⟩⟩).elim
  · intro all
    constructor
    · rintro ⟨v,z,value⟩
      obtain ⟨_,_,_,⟨_,_,_,done,_⟩,_⟩ := (c.left_iff (cfg := cfg) ok service).mp value
      have bad := (all done).1
      cases bad
    · rintro ⟨msg,bad⟩
      obtain ⟨_,_,_,_,run,stop_⟩ := (c.first_error (cfg := cfg) ok service fit).mp bad
      obtain ⟨_,step_⟩ := (all run).2
      cases step_.symm.trans stop_

variable (layout : c.Shareable xs poll)
include layout

/-- Suitable admission streams exist on every prescribed order
    if some worker execution is infinite. -/
theorem infinite_choice (order : Nat → Nat) : (∃ b, Infinite src pol poll name xs (m,b,h)) ↔
    ∃ b, (c.session d cfg pol xs m h).Forever b order := by
  let e := c.session d cfg pol xs m h
  have routes := Ballots.order_iff (e := e) (c.coupled fit service) (Ballots.mobility c fit service layout.2 layout.1)
  rw [←routes order,routes (fun _ => 0)]
  exact exists_congr fun b => c.forever_left (x := (m,b,h)) ok service fit

theorem may_diverge : (∃ b, Infinite src pol poll name xs (m,b,h)) ↔
    ∃ vote, Diverges (driven d p cfg pol vote) (c.session d cfg pol xs m h).begin_ := by
  rw [Dynamic.diverges_iff,c.infinite_choice (cfg := cfg) ok service fit layout id]
  exact (Ballots.order_iff (c.coupled fit service) (Ballots.mobility c fit service layout.2 layout.1) id).symm

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
