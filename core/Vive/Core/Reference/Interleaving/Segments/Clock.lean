-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Delay

/-! Give a finite instruction sequence from an arbitrary infinite stream of scheduler priorities. Splitting an interval or adjoining two finite runs has the same effect as running the whole interval at once. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Scheduler (World)
abbrev Clock := Nat → Nat
def span (clk : Clock) (i n : Nat) := (List.range' i n).map clk

theorem span_more : span clk i (n+1) = clk i :: span clk (i+1) n := rfl

theorem span_add : span clk i (n+k) = span clk i n ++ span clk (i+n) k := by
  unfold span
  rw [←List.range'_append,Nat.one_mul,List.map_append]

theorem followed {d : Hosted.Driver σ} {initial final_ : World × σ}
    (a : Hosted.run d p cfg policy t initial xs admit = .ok (u,mid))
    (b : Hosted.run d p cfg policy u mid ys admit = .ok (v,final_)) :
    Hosted.run d p cfg policy t initial (xs ++ ys) admit = .ok (v,final_) := by
  induction xs generalizing t initial with
  | nil => cases a; exact b
  | cons tick xs ih =>
    obtain ⟨⟨_,_⟩,step_,tail⟩ := Result.bind_ok a
    simp only [List.cons_append,Hosted.run,step_,bind,Except.bind]
    exact ih tail

theorem adjoining {d : Hosted.Driver σ} {initial final_ : World × σ}
    (a : Hosted.run d p cfg policy t initial (span clk i n) admit = .ok (u,mid))
    (b : Hosted.run d p cfg policy u mid (span clk (i+n) k) admit = .ok (v,final_)) :
    Hosted.run d p cfg policy t initial (span clk i (n+k)) admit = .ok (v,final_) := by
  rw [span_add]
  exact followed a b

theorem Delay.until {w : World} (ready : Delay p policy mem P n t) (memory : w.memory = mem) (clk : Clock) (i : Nat) :
    ∃ u v, Hosted.run d p cfg policy t (w,h) (span clk i n) admit = .ok (u,v,h) ∧ v.memory = mem ∧ P u := by
  induction n generalizing t w i with
  | zero => exact ⟨t,w,rfl,memory,ready⟩
  | succ n ih =>
    obtain ⟨_,_,next,m,tail⟩ := ready.take (d := d) (h := h) (cfg := cfg) (tick := clk i) (permit := admit (clk i)) memory
    obtain ⟨u,v,end_,rest⟩ := ih tail m (i+1)
    refine ⟨u,v,?_,rest⟩
    simp only [span_more,Hosted.run,next,bind,Except.bind]
    exact end_

end Vive.Core.Reference.Interleaving.Segments
