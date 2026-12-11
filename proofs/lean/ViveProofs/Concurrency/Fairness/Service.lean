-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Fairness.Period
import ViveProofs.Concurrency.External.Audit

/-! # Service of an individual worker

    While a particular live subtree awaits its first turn, other
    workers may progress, finish or launch children. The subtree
    itself retains its entire frame tree. A finite order covering
    its assigned residue reaches that turn, unless an earlier
    provider call fails or returns an inadmissible reply. -/
namespace ViveProofs.Concurrency.Fairness
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Compiler.Correspondence.Scheduling
open Routing (subtree clean)

open External (State Session Valid History Honors Supplied Plan Needs Credit)
open Hosted (Driver)
open Runnable (boot)

variable {σ : Type} {e : Session σ} {d : Driver σ} {s : State σ}

structure Ready (e : Session σ) (d : Driver σ) (t : Task) (start : State σ) : Prop where
  valid : Valid e t start
  tree : ∀ {ticks u z}, History e d t start ticks u z → phase u = .live → clean u

theorem Ready.after (ready : Ready e d t s) (taken : History e d t s ticks u z) : Ready e d u z :=
  ⟨taken.valid ready.valid, fun more live => ready.tree (taken.append more) live⟩

theorem initial {c : External.Plan p name src} {bond : σ → Credit} (need : Needs c.method p c.root args mem (bond host)) :
    Ready (c.environment cfg policy allow bond) d (boot c.root args mem).1 ((boot c.root args mem).2,host) := by
  refine ⟨c.starts bond host args mem need cfg policy allow,?_⟩
  rintro ticks u ⟨w,after⟩ h live
  rcases c.record need h with ⟨sites,_⟩ | ⟨_,_,_,_,stop⟩
  · exact Routing.activeTree sites
  · cases stop; contradiction

/-- The interval before a particular subtree is selected. -/
inductive Skipped (e : Session σ) (d : Driver σ) (path : List Bool) (child : Task) :
    Task → State σ → List Nat → Task → State σ → Prop where
  | empty (here : subtree path t = some child) : Skipped e d path child t start [] t start
  | step (here : subtree path t = some child) (other : ¬Picks i path t) (ok : Honors e d i t start)
      (ran : e.step d i t start = .ok (v,next)) (more : Skipped e d path child v next ticks u z) :
      Skipped e d path child t start (i::ticks) u z

theorem Skipped.still (before : Skipped e d path child t s ticks u z) : subtree path u = some child := by
  induction before <;> assumption

theorem Skipped.history (before : Skipped e d path child t s ticks u z) : History e d t s ticks u z := by
  induction before with
  | empty => exact .empty
  | step _ _ ok ran _ ih => exact .step ok ran ih

def Served (e : Session σ) (d : Driver σ) (path : List Bool) (child t : Task) (start : State σ) (ticks : List Nat) :=
  ∃ before i rest u z, ticks = before++i::rest ∧ Skipped e d path child t start before u z ∧ Picks i path u

def Interrupted (e : Session σ) (d : Driver σ) (path : List Bool) (child t : Task) (start : State σ) (ticks : List Nat) :=
  ∃ before i rest u z r, ticks = before++i::rest ∧ Skipped e d path child t start before u z ∧
    ¬Picks i path u ∧ e.inspect i u z.1 = .ok (u,z.1,some r) ∧ ¬r.delivers e d z.2

theorem Ready.service (ready : Ready e d t s) (here : subtree path t = some child) (live : phase child = .live)
    (cover : Covers path ticks) : Served e d path child t s ticks ∨ Interrupted e d path child t s ticks := by
  induction ticks generalizing t s with
  | nil => obtain ⟨_,bad,_⟩ := cover; contradiction
  | cons i tail ih =>
    by_cases pick : Picks i path t
    · exact .inl ⟨[],i,tail,t,s,rfl,.empty here,pick⟩
    have safe := ready.tree .empty (Routing.onPath here live)
    have more : Covers path tail := by
      obtain ⟨n,hit,eq⟩ := cover
      rcases List.mem_cons.mp hit with rfl | h
      · exact (pick (selects safe here live eq)).elim
      · exact ⟨n,h,eq⟩
    rcases (ready.valid.next i).choice (driver := d) with ⟨u,z,ok,ran⟩ | ⟨r,seen,bad⟩
    · have same := untouched pick safe here live ran
      rcases ih (ready.after (.step ok ran .empty)) same more with
        ⟨xs,j,ys,w,n,rfl,h,picked⟩ | ⟨xs,j,ys,w,n,r,rfl,h,missed,obs,bad⟩
      · exact .inl ⟨i::xs,j,ys,w,n,rfl,.step here pick ok ran h,picked⟩
      · exact .inr ⟨i::xs,j,ys,w,n,r,rfl,.step here pick ok ran h,missed,obs,bad⟩
    · exact .inr ⟨[],i,tail,t,s,r,rfl,.empty here,pick,seen,bad⟩

theorem Ready.serves (ready : Ready e d t s) (here : subtree path t = some child) (live : phase child = .live)
    (cover : Covers path ticks) (answers : Supplied e d t s ticks) : Served e d path child t s ticks := by
  rcases ready.service here live cover with done | ⟨_,_,_,_,_,_,eq,before,_,seen,bad⟩
  · exact done
  · exact (bad (answers eq before.history.run seen)).elim

end ViveProofs.Concurrency.Fairness
