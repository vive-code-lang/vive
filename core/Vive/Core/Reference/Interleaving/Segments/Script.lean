-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Segments.Request
import Vive.Core.Reference.Interleaving.Segments.Clock

/-! A checked series of external requests bracketed by pure scheduler segments. The replies determine the actual staged paths. Every priority sequence of the certified length reaches the indicated head, preserving the reference memory. -/
namespace Vive.Core.Reference.Interleaving.Segments

open Scheduler (World Activation)
open Library.Adapter (Env Reader)
variable {p : Checked} {W V I : Type} {env : Library.Adapter.World I W V} {a : Activation} {w : World}

inductive Supplies (d : Hosted.Driver σ) (e : Env W V) : List (Request W V) → σ → σ → Prop where
  | nil : Supplies d e [] h h
  | cons (reply : r.replied e d h j) (rest : Supplies d e rs j k) : Supplies d e (r::rs) h k

inductive Script (env : Library.Adapter.World I W V) : Head p W V → List (Request W V) → Head p W V → Nat → Prop where
  | nil : Script env head [] head 0
  | cons (z : Pointed env head r) (tail : Script env z.next.head rs last n) :
      Script env head (r::rs) last (z.next.length+1+n)

variable {d : Hosted.Driver σ} {h k : σ} {rs : List (Request W V)}

theorem Pointed.runs {head : Head p W V} (z : Pointed env head r) (reply : r.replied (env x) d h k)
    (cur : head.at (env x) t) (m : w.memory = (env x).memory 0) (clk : Clock) (i : Nat) :
    ∃ u v, Hosted.run d p cfg (env x).policy t (w,h) (span clk i (z.next.length+1)) admit = .ok (u,v,k) ∧
      v.memory = (env x).memory 0 ∧ z.next.head.at (env x) u := by
  obtain ⟨_,_,rfl,step_,path⟩ := z.replies _ (cfg := cfg) (permit := admit (clk i)) cur m reply
  obtain ⟨u,v,pref,rest⟩ := Delay.until (d := d) (h := k) (cfg := cfg) (admit := admit) path m clk (i+1)
  refine ⟨u,v,?_,rest⟩
  simp only [span_more,Hosted.run,Hosted.step,Scheduler.visit,step_,bind,Except.bind]
  exact pref

theorem Script.runs {head last : Head p W V} (ok : Script env head rs last n) (issued : Supplies d (env x) rs h k)
    (cur : head.at (env x) t) (m : w.memory = (env x).memory 0) (clk : Clock) (i : Nat) :
    ∃ u v, Hosted.run d p cfg (env x).policy t (w,h) (span clk i n) admit = .ok (u,v,k) ∧
      v.memory = (env x).memory 0 ∧ last.at (env x) u := by
  induction ok generalizing i w h t with
  | nil => cases issued; exact ⟨t,w,rfl,m,cur⟩
  | cons z _ ih =>
    cases issued with
    | cons first_ more =>
      obtain ⟨_,_,pref,mem,matches_⟩ := z.runs (cfg := cfg) (admit := admit) first_ cur m clk i
      obtain ⟨u,v,result,after_⟩ := ih more matches_ mem (i+(z.next.length+1))
      exact ⟨u,v,adjoining pref result,after_⟩

structure Route (env : Library.Adapter.World I W V) (head : Head p W V) (rs : List (Request W V)) where
  last : Head p W V
  length : Nat
  script : Script env head rs last length

def route? [DecidableEq W] [DecidableEq V] (read_ : Reader env p) (head : Head p W V) :
    (rs : List (Request W V)) → Option (Route env head rs)
  | [] => some ⟨head,0,.nil⟩
  | r::rs => do
    let step_ ← post read_ head r
    let rest ← route? read_ step_.next.head rs
    return ⟨rest.last,step_.next.length+1+rest.length,.cons step_ rest.script⟩

structure Path (env : Library.Adapter.World I W V) (c : Cursor p W V) (rs : List (Request W V)) where
  start : Segment env c
  rest : Route env start.head rs

def path? [DecidableEq W] [DecidableEq V] (read_ : Reader env p) (c : Cursor p W V) (rs : List (Request W V)) :
    Option (Path env c rs) := do
  let start := walk read_ c
  return ⟨start,← route? read_ start.head rs⟩

namespace Path
variable {c : Cursor p W V} (path : Path env c rs)
def last := path.rest.last
def length := path.start.length + path.rest.length

theorem runs (supplies : Supplies d (env x) rs h k) (cur : c.at (env x) a) (m : w.memory = (env x).memory 0)
    (clk : Clock) (i : Nat) :
    ∃ u v, Hosted.run d p cfg (env x).policy (.active a) (w,h) (span clk i path.length) admit = .ok (u,v,k) ∧
      v.memory = (env x).memory 0 ∧ path.last.at (env x) u := by
  obtain ⟨_,_,pre,mem,end_⟩ := Delay.until (d := d) (cfg := cfg) (admit := admit) (h := h) (path.start.sound x a cur) m clk i
  obtain ⟨u,v,out,ready⟩ := path.rest.script.runs (cfg := cfg) (admit := admit) supplies end_ mem clk (i+path.start.length)
  exact ⟨u,v,adjoining pre out,ready⟩
end Path

end Vive.Core.Reference.Interleaving.Segments
