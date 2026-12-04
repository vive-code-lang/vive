-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Moves
import Vive.C.Sync.Native.Sequence

/-! Construct a concrete list of instruction priorities for any permitted interaction journal. Before each requested primitive the designated worker receives exactly the remaining number of its private turns. Once the journal ends, flushing both private return paths makes the caller’s join ready. -/
namespace Vive.C.Sync.Source

open Joined (Side Phase Journal)
open Native (Recipe Keys notes)
variable {p : Core.Checked} {nodes : List (Node p)} {x : Keys} {t : Timer p}

theorem Timer.again (v : Timer p) : (v.set s n).set s k = v.set s k := by
  unfold Timer.set
  congr 1
  funext side
  split <;> simp_all

theorem Timer.self (v : Timer p) : v.set s (v.wait_ s) = v := by
  cases v
  unfold Timer.set
  congr 1
  funext side
  split <;> simp_all

theorem Action.direct (one : Action cfg seed t side u rs) : Tour cfg seed t [index side] rs u := by
  have chosen : t.choose (priority (index side)) = side := by rw [choice_eq,t.chose one.active]
  have step_ : Action cfg seed t (t.choose (priority (index side))) u rs := by rw [chosen]; exact one
  simpa using Tour.next step_ .nil

theorem flush (t : Timer p) (s : Side) : Tour cfg seed t (List.replicate (t.wait_ s) (index s)) [] (t.set s 0) := by
  generalize h : t.wait_ s = n
  induction n generalizing t with
  | zero => rw [←h,Timer.self,h]; exact .nil
  | succ k ih =>
    have one := (Action.local_ (cfg := cfg) (seed := seed) h).direct
    have rest := ih (t.set s k) (by simp)
    simpa [Timer.again,List.replicate_succ] using one.append rest

private theorem settled (graph : Closed cfg seed last nodes) (mem : t.node ∈ nodes) (phase : t.phase = .done) :
    ∃ ticks u, Tour cfg seed t ticks [] u ∧ Arrived u last := by
  have l := flush (cfg := cfg) (seed := seed) t .left
  have r := flush (cfg := cfg) (seed := seed) (t.set .left 0) .right
  have team : t.node.team = last.team p := by simpa [finished,phase] using (graph _ mem).1
  exact ⟨_,_,l.append r,phase,team,rfl,rfl⟩

private theorem call (graph : Closed cfg seed last nodes) (mem : t.node ∈ nodes)
    (op : Joined.predict (x.pair cfg) seed t.phase side = some (n,phase)) :
    ∃ ticks r u, Tour cfg seed t ticks [r] u ∧ u.phase = phase ∧ r.note x = n := by
  have pred := Recipe.predicts x t.phase side (c := cfg) (seed := seed)
  rw [op] at pred
  obtain ⟨⟨r,k⟩,turn,values⟩ := Option.map_eq_some'.mp pred
  cases values
  let at_ := t.set side 0
  have same : at_.node ∈ nodes := mem
  obtain ⟨z,took,_⟩ := graph.call same turn
  have dispatch := (Action.event (t := at_) (side := side) (by simp [at_]) turn took).direct
  exact ⟨_,_,_,(flush t side).append dispatch,rfl,rfl⟩

private theorem replay (graph : Closed cfg seed last nodes) (story : Journal (x.pair cfg) seed a xs)
    (mem : t.node ∈ nodes) (phase : t.phase = a) :
    ∃ ticks rs u, Tour cfg seed t ticks rs u ∧ Arrived u last ∧ notes x rs = xs := by
  induction story generalizing t with
  | done =>
    obtain ⟨ticks,u,tour,end_⟩ := settled graph mem phase
    exact ⟨ticks,[],u,tour,end_,rfl⟩
  | step side chosen _ ih =>
    obtain ⟨_,r,v,one,next_,note⟩ := call (t := t) graph mem (phase ▸ chosen)
    obtain ⟨_,rs,w,rest,arrived,log⟩ := ih (one.stays graph mem) next_
    exact ⟨_,r::rs,w,one.append rest,arrived,by simpa [notes,note] using log⟩

theorem Closed.replay (graph : Closed cfg seed last nodes) (mem : t.node ∈ nodes)
    (story : Journal (x.pair cfg) seed t.phase xs) :
    ∃ ticks rs u, Tour cfg seed t ticks rs u ∧ Arrived u last ∧ notes x rs = xs :=
  Source.replay graph story mem rfl

private theorem predicts (x : Keys) (pred : Recipe.forecast c seed s side = some (r,phase)) :
    Joined.predict (x.pair c) seed s side = some (r.note x,phase) := by rw [←Recipe.predicts,pred]; rfl

theorem Tour.story (tour : Tour cfg seed t ticks rs u) (ended : u.phase = .done) (x : Keys) :
    Journal (x.pair cfg) seed t.phase (notes x rs) := by
  induction tour with
  | nil => rw [ended]; exact .done
  | next one _ ih =>
    cases one with
    | local_ _ => exact ih ended
    | event _ expected _ =>
      exact .step _ (predicts x expected) (ih ended)

end Vive.C.Sync.Source
