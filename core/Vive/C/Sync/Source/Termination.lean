-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Joined
import Vive.C.Sync.Source.Fair

/-! A fair priority stream finishes a checked source cancellation handshake on the actual hosted scheduler. The initial request and any reached second allocation must fail or return a fresh non-null key. Launch admission is arbitrary. The returned status and value, every received primitive, original reference memory and physical allocation table are included in the conclusion. -/
namespace Vive.C.Sync.Source

open Core.Reference Interleaving
open Segments (span Clock)
open Scheduler (World Activation)
open Runtime (Installed Choices State driver)
open Native (Recipe Keys notes Fresh)
open Joined (Config)
variable {p : Core.Checked} {proc : Ref p} {x : Input} {c : Config} {lib : Installed text} {e : Choices}
  {w : World} {h : State} {cfg : Segments.Options} {admit : Permit}

private theorem middle : span clk i (n+(m+1)) = span clk i n ++ clk (i+n) :: span clk (i+n+1) m := by
  rw [Segments.span_add,Segments.span_more]

variable {pl : Plan proc c seed} {clk : Clock} {i : Nat}

theorem Gate.fair (gate : Gate pl lib e x cfg banks w h (span clk i n) admit a v k)
    (free : Fresh h.words x.keys) (active : c.active seed) (fair_ : Fair clk)
    (permit : x.policy.admitParallel && admit (clk (i+n)) a) :
    ∃ m xs, Joined.Journal (x.keys.pair c) seed .entry xs ∧
      ResultAt lib e proc cfg x.policy banks w h (span clk i m) admit (some c.final_)
        (notes x.keys (Recipe.opening seed) ++ (xs ++ notes x.keys (Recipe.after_ c))) := by
  let j := i+n+1
  obtain ⟨u,rs,tm,tour,end_⟩ := Closed.fair pl.closure.transitions fair_ j (start pl.fork) pl.closure.first_
  let next_ := j+u
  have out := gate.launched (jt := clk next_) free active permit tour end_ clk (next_+1)
  refine ⟨n+((u+(pl.joined.route.length+1))+1),_,tour.story end_.1 x.keys,?_⟩
  rw [middle,middle]; exact out

theorem Plan.fair (pl : Plan proc c seed) (active : c.active seed) (alloc : Admissible lib e h seed)
    (fair_ : Fair clk) (i : Nat) :
    ∃ n val xs, Joined.Result c seed xs val ∧ ResultAt lib e proc cfg policy banks w h (span clk i n) admit val xs := by
  obtain ⟨alloc_,k,log,table⟩ := alloc.starts c
  cases alloc_ with
  | denied => exact ⟨_,_,_,.denied,pl.direct pl.denied log table clk i⟩
  | undone t _ _ => exact ⟨_,_,_,.undone,pl.direct pl.undone log table clk i⟩
  | acquired keys free _ _ =>
    let x := context keys policy w
    obtain ⟨a,v,pref⟩ := pl.arriving (cfg := cfg) (banks := banks) (policy := policy) (admit := admit) (w := w) log table clk i
    let j := i+pl.opened.length
    cases choice_ : policy.admitParallel && admit (clk j) a
    · have out := pref.refused free choice_ clk (j+1)
      exact ⟨pl.opened.length+(pl.refused.route.length+1),_,_,.refused free.different,by rw [middle]; exact out⟩
    · obtain ⟨n,xs,order,done_⟩ := pref.fair free active fair_ choice_
      exact ⟨n,_,_,.launched free.different order,done_⟩

theorem Plan.round_robin (pl : Plan proc c seed) (active : c.active seed) (alloc : Admissible lib e h seed) :
    ∃ n val xs, Joined.Result c seed xs val ∧ ResultAt lib e proc cfg policy banks w h (List.range n) admit val xs := by
  obtain ⟨n,v,xs,r,run⟩ := pl.fair (cfg := cfg) (policy := policy) (banks := banks) (w := w) (admit := admit) active alloc roundRobin 0
  exact ⟨n,v,xs,r,by simpa [span,List.range_eq_range'] using run⟩

end Vive.C.Sync.Source
