-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Typed.Join
import Vive.C.Sync.TaskPair.Typed.Progress
import Vive.Core.Reference.Interleaving.Segments.Terminal

/-! Exact progress condition at a successful source launch. The primary needs its countdown plus one even priority when the argument is zero. Otherwise there are no required selections. A prefix which falls short leaves the actual scheduler at a suspended join, excluding a return at that time or any earlier turn. -/
namespace Vive.C.Sync.TaskPair.Typed

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Core.Reference Interleaving
open Core.Reference.Library.Adapter (Payload Symbol Number)
open Source (Input Obj Field Frame Demand Head Cursor field demand demands Ref Actors)
open Runtime (State Installed driver)
open Segments (Clock span)
variable {p : Core.Checked} {c : Config} {z : Bool} {x : Sample z} {r : Ref p}
open Source (Move Play priority index)
variable {tm t : Timer p} {nodes : List (Node (Head p))} {last : Last c z}
open Source (Permit Events)
open Scheduler (World Activation)
variable {lib : Installed text} {e : Runtime.Choices} {h k : State} {w : World} {cfg : Segments.Options} {admit : Permit}
variable {pl : PlanAt r c z}
open Segments (middle)
variable {pick : Option UInt64} {arg : UInt64} {clk : Clock} {pol : Core.RunPolicy}

def Returns (lib : Installed text) (e : Runtime.Choices) (p : Core.Checked) (q : Core.CheckedProc) (cfg : Segments.Options)
    (pol : Core.RunPolicy) (banks : Array System.Row) (w : World) (h : State) (admit : Permit) (arg : UInt64) (clk : Clock) :=
  ∃ n stop held bs v, Hosted.run (driver lib e) p cfg pol (entry q arg banks) (w,h) (span clk 0 n) admit = .ok (.returned stop held bs,v)

theorem Gate.necessary (gate : Gate pl lib e x cfg banks w h (span clk 0 m) admit a v k)
    (permit : x.runtime.policy.admitParallel && admit (clk m) a)
    (ret : Returns lib e p r.body cfg x.runtime.policy banks w h admit x.arg clk) :
    Enough (begin_ z pl.fork) clk (m+1) := by
  obtain ⟨n,stop,held,bs,next,returned⟩ := ret
  let ticks := span clk (m+1) n
  by_cases ok : (needed (begin_ z pl.fork)).Sublist (ticks.map priority)
  · exact ⟨n,ok⟩
  · obtain ⟨u,rs,tour,_⟩ := Closed.delayed pl.closure.transitions pl.closure.first_ ok
    obtain ⟨_,_,_,parked,_⟩ := gate.participates permit tour
    have end_ := Segments.persists returned (show n ≤ m+(n+1) by omega)
    rw [middle,Nat.zero_add,parked] at end_
    cases end_

theorem Gate.completes (gate : Gate pl lib e x cfg banks w h (span clk 0 m) admit a v k)
    (free : h.words x.keys.token = none) (started : x.runtime.policy.admitParallel && admit (clk m) a)
    (enough_ : Enough (begin_ z pl.fork) clk (m+1)) :
    ∃ n tries, ResultAt lib e p r.body cfg x.runtime.policy banks w h (span clk 0 n) admit x.arg
      (some (c.result x.arg)) (notes x.keys (opening ++ reactions z tries ++ retiring)) := by
  obtain ⟨u,tries,tm,tour,end_⟩ := pl.runs enough_
  let j := m+1+u
  have out := gate.launched (jt := clk j) free started tour end_ clk (j+1)
  refine ⟨m+((u+(pl.joined.route.length+1))+1),tries,?_⟩
  rw [middle,middle,Nat.zero_add]
  simpa only [List.append_assoc,List.cons_append] using out

def Timely (plan : Plan r c) (lib : Installed text) (e : Runtime.Choices) (cfg : Segments.Options)
    (pol : Core.RunPolicy) (banks : Array System.Row) (w : World) (h : State) (admit : Permit) (arg : UInt64) (clk : Clock) :=
  let pl := plan (zero arg)
  let m := pl.opened.length
  ∀ key a v k, Gate pl lib e (sample arg (some key) pol w.memory) cfg banks w h (span clk 0 m) admit a v k →
    (pol.admitParallel && admit (clk m) a) = true → Enough (begin_ (zero arg) pl.fork) clk (m+1)

theorem timely (plan : Plan r c) (ret : Returns lib e p r.body cfg pol banks w h admit arg clk) :
    Timely plan lib e cfg pol banks w h admit arg clk :=
  fun _ _ _ _ gate permit => gate.necessary permit ret

theorem fair (plan : Plan r c) (f : Source.Fair clk) : Timely plan lib e cfg pol banks w h admit arg clk :=
  fun _ _ _ _ _ _ => enough f _ _

theorem quiet (plan : Plan r c) (nonzero : arg ≠ 0) : Timely plan lib e cfg pol banks w h admit arg clk := by
  intro key a v k gate permit
  apply enough_quiet
  change Phase.start (zero arg) ≠ Phase.waiting
  simp [Phase.start,zero,nonzero]

theorem admitted (plan : Plan r c) (enable : pol.admitParallel) (allow : ∀ tick a, admit tick a)
    (allocated : Source.choice e h 0 = some key) (free : Fresh h.words (some key)) :
    Timely plan lib e cfg pol banks w h admit arg clk ↔
      Enough (begin_ (zero arg) (plan (zero arg)).fork) clk ((plan (zero arg)).opened.length + 1) := by
  constructor
  · intro prompt
    let x := sample arg (some key) pol w.memory
    obtain ⟨a,v,k,gate⟩ := (plan (zero arg)).arriving (x := x) (lib := lib) (cfg := cfg) (banks := banks)
      (w := w) (admit := admit) rfl allocated (free key rfl) clk
    exact prompt key a v k gate (by simp [enable,allow])
  · exact fun h _ _ _ _ _ _ => h

end Vive.C.Sync.TaskPair.Typed
