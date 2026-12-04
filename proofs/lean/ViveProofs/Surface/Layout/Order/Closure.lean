-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Order.State

/-! Each visit reduces the number of uncached names. At the end
    the installed layouts are precisely the well-founded vertices. -/
namespace ViveProofs.Surface.Layout.Order
open Vive.Surface Vive.Surface.Layout Vive.Surface.Layout.Values

theorem finite_walk (h : Indexed e idx) (unique : Distinct e) (s : State e env.layouts q i) :
    ∃ xs last final_, Walk idx.parents env q i xs last final_ := by
  by_cases live : i < q.ready.size
  · let k := q.ready[i]
    have moved := s.advance h unique live (measure env k)
    obtain ⟨_,_,_,tail⟩ := finite_walk (env := install env k) h unique moved
    exact ⟨_,_,_,.step live tail⟩
  · exact ⟨_,_,_,.stop (by omega)⟩
termination_by missing env.layouts (names e)
decreasing_by
  have size := missing_insert (s.fresh live) (names e) (measure env q.ready[i])
  have pos := List.count_pos_iff.mpr ((vertex _).mpr (s.available live).1)
  change missing (env.layouts.insert q.ready[i] (measure env q.ready[i])) (names e) < _
  omega

theorem Walk.completed (w : Walk ps env q i xs last final_) (links : ps = idx.parents)
    (h : Indexed e idx) (unique : Distinct e) (s : State e env.layouts q i) :
    State e last.layouts final_ final_.ready.size := by
  subst ps
  induction w with
  | stop end_ => rw [Nat.le_antisymm end_ s.cursor]; exact s
  | step live _ ih => exact ih (s.advance h unique live _)

def Safe (e : TypeEnv) (ls : LayoutTable) := ∀ k ∈ ls, Acc (Dependency e) k

theorem State.safe (h : State e ls q i) (w : Safe e ls) (live : i < q.ready.size) (v) :
    Safe e (ls.insert q.ready[i] v) := by
  intro k mem
  rw [Std.HashMap.mem_insert,beq_iff_eq] at mem
  rcases mem with rfl|m
  · exact Acc.intro _ fun c dep => w c ((h.available live).2 c dep)
  · exact w _ m

theorem Walk.safe (w : Walk ps env q i xs last final_) (links : ps = idx.parents)
    (h : Indexed e idx) (unique : Distinct e) (s : State e env.layouts q i) (closed : Safe e env.layouts) :
    Safe e last.layouts := by
  subst ps
  induction w with
  | stop _ => exact closed
  | step live _ ih => exact ih (s.advance h unique live _) (s.safe closed live _)

theorem State.acyclic (h : State e ls q q.ready.size) (safe : Safe e ls) :
    k ∈ ls ↔ Vertex e k ∧ Acc (Dependency e) k := by
  have stopped (n) := h.stop (k := n) (Nat.le_refl _)
  constructor
  · intro mem
    exact ⟨((stopped k).mp mem).1,safe _ mem⟩
  rintro ⟨key,acc⟩
  induction acc with
  | intro k _ ih => exact (stopped k).mpr ⟨key,fun c dep => ih c dep dep.vertex⟩

/-- The visit sequence never repeats a name. Every occurrence of a
    dependency is in the previously processed portion of the sequence. -/
def Topological (e : TypeEnv) (prior : List String) : List String → Prop
  | [] => True
  | k :: xs => Vertex e k ∧ k ∉ prior ∧ (∀ c, Dependency e c k → c ∈ prior) ∧ Topological e (k :: prior) xs

theorem Topological.fresh (h : Topological e pre xs) (mem : k ∈ xs) : k ∉ pre := by
  induction xs generalizing pre with
  | nil => cases mem
  | cons x _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact h.2.1
    · exact fun seen => ih h.2.2.2 mem (.tail _ seen)

theorem Topological.once (h : Topological e pre xs) : xs.Nodup := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih =>
    have tail : Topological e (x::pre) xs := h.2.2.2
    exact List.nodup_cons.mpr ⟨fun m => tail.fresh m (.head _),ih tail⟩

theorem Walk.ordered (w : Walk ps env q i xs last final_) (links : ps = idx.parents)
    (h : Indexed e idx) (unique : Distinct e) (s : State e env.layouts q i)
    (prior : ∀ k, k ∈ env.layouts ↔ k ∈ pre) : Topological e pre xs := by
  subst ps
  induction w generalizing pre with
  | stop _ => trivial
  | step live _ ih =>
    obtain ⟨v,deps⟩ := s.available live
    refine ⟨v,fun old => s.fresh live ((prior _).mpr old),fun c d => (prior _).mp (deps c d),
      ih (s.advance h unique live _) ?_⟩
    intro k
    simp only [install,Std.HashMap.mem_insert,beq_iff_eq,prior,List.mem_cons]
    rw [eq_comm]

/-- On the actual graph, iteration reaches exactly the declarations
    whose by-value dependencies have finite expansions. -/
structure Closure (e : TypeEnv) (idx : Index) (xs : List String) (last : TypeEnv) (final_ : Queue) : Prop where
  walk : Walk idx.parents (valueTypes e) idx.queue 0 xs last final_
  order : Topological e [] xs
  state : State e last.layouts final_ final_.ready.size
  cache : ∀ n, n ∈ last.layouts ↔ Vertex e n ∧ Acc (Dependency e) n

theorem closure (index_ : Indexed (valueTypes e) idx) (unique : Distinct e) :
    ∃ xs last final_, Closure e idx xs last final_ := by
  have idx_ : Indexed e idx := ⟨index_.legal,index_.pending,index_.ready,index_.links⟩
  have start := idx_.start unique
  obtain ⟨xs,last,q,walk⟩ := finite_walk (env := valueTypes e) idx_ unique start
  have stop := walk.completed rfl idx_ unique start
  have safe := walk.safe rfl idx_ unique start (by simp [Safe,valueTypes])
  exact ⟨xs,last,q,walk,walk.ordered rfl idx_ unique start (by simp [valueTypes]),stop,fun n => stop.acyclic safe⟩

theorem Closure.visited (h : Closure e idx xs last final_) : n ∈ xs ↔ Vertex e n ∧ Acc (Dependency e) n := by
  rw [←h.cache n,h.walk.cache]
  simp [valueTypes]

end ViveProofs.Surface.Layout.Order
