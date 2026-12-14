-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Layouts.Inference.Flow

/-! Inferred types have finite derivations. The worklist preserves
    the initial assignments and reaches a saturated graph. When
    competing derivations agree at every slot, lookup and derivation
    are equivalent and independent of the initial queue order. -/
namespace ViveProofs.CoreSyntax.Layouts.Inference
open Vive.Frontend.Layouts (Facts Graph Job Pending SlotId)
open Std

inductive Derives (g : Graph) (seed : Facts) : Job → Prop where
  | declared (start : Known seed job) : Derives g seed job
  | next (prior : Derives g seed job) (link : Flow g job out) : Derives g seed out

def Coherent (g : Graph) (seed : Facts) :=
  ∀ k t u, Derives g seed (k,t) → Derives g seed (k,u) → t = u

def Sound (g : Graph) (seed facts : Facts) := ∀ job, Known facts job → Derives g seed job

def Backed (q : Pending) := ∀ j ∈ q.work, Known q.facts j

structure Frontier (g : Graph) (seed : Facts) (q : Pending) : Prop where
  keep : Extends seed q.facts
  sound : Sound g seed q.facts
  queued : Backed q
  ready : ∀ j dst, Known q.facts j → Flow g j dst → j ∈ q.work ∨ Present q.facts dst.1

theorem seed_list (seed : Facts) (job : Job) : job ∈ seed.toList ↔ Known seed job := by
  cases job
  exact HashMap.mem_toList_iff_getElem?_eq_some

theorem Frontier.initial (order : ∀ j, j ∈ work ↔ Known seed j) (g : Graph) : Frontier g seed ⟨seed,work⟩ :=
  ⟨fun _ h => h,fun _ => .declared,fun j e => (order j).mp e,fun j _ h _ => .inl ((order j).mpr h)⟩

theorem Backed.step (h : Backed ⟨facts,job::todo⟩) (g : Graph) : Backed (g.propagate job ⟨facts,todo⟩) := by
  have move := propagate g ⟨facts,todo⟩ job
  intro j mem
  rcases move.backed j mem with old | hit
  · exact move.keeps j (h j (.tail _ old))
  · exact hit

theorem Frontier.next (h : Frontier g seed ⟨facts,job::todo⟩) : Frontier g seed (g.propagate job ⟨facts,todo⟩) := by
  have move := propagate g ⟨facts,todo⟩ job
  have here := h.sound job (h.queued job (.head _))
  refine ⟨fun j k => move.keeps j (h.keep j k),?_,h.queued.step g,?_⟩
  · intro j hit
    rcases move.added j hit with old | ⟨source,_⟩
    · exact h.sound _ old
    · exact .next here source
  · intro j dst hit link
    rcases move.added j hit with old | ⟨_,queued⟩
    · rcases h.ready _ _ old link with pending | present
      · rcases List.mem_cons.mp pending with rfl | rest
        · exact .inr (move.covers _ link)
        · exact .inl (move.pending j rest)
      · exact .inr (move.keeps.present present)
    · exact .inl queued

structure Closure (g : Graph) (seed out : Facts) : Prop where
  keep : Extends seed out
  sound : Sound g seed out
  completeKeys : ∀ j dst, Known out j → Flow g j dst → Present out dst.1

theorem walk_spec (g : Graph) (h : Frontier g seed q) : Closure g seed (g.walk q) := by
  induction q using Vive.Frontend.Layouts.Graph.walk.induct g with
  | case1 facts =>
    rw [Graph.walk]
    exact ⟨h.keep,h.sound,fun j k x y => (h.ready j k x y).resolve_left (by simp)⟩
  | case2 facts job todo ih => rw [Graph.walk]; exact ih h.next

theorem close_eq_walk (g : Graph) (seed : Facts) : g.close seed = g.walk ⟨seed,seed.toList⟩ := by
  unfold Graph.close
  split
  · rename_i empty
    obtain ⟨a,e⟩ := Bool.and_eq_true_iff.mp empty
    have no_step (job : Job) (q : Pending) : g.propagate job q = q := by
      cases job
      simp [Graph.propagate,HashMap.getElem?_of_isEmpty a,HashMap.getElem?_of_isEmpty e,Pending.offer]
    generalize seed.toList = work
    induction work with
    | nil => rw [Graph.walk]
    | cons job tail ih => rw [Graph.walk,no_step,←ih]
  · rfl

theorem close_spec (g : Graph) (seed : Facts) : Closure g seed (g.close seed) := by
  rw [close_eq_walk]
  exact walk_spec g (.initial (seed_list _) g)

theorem Closure.known_iff (h : Closure g seed out) (ok : Coherent g seed) : Known out j ↔ Derives g seed j := by
  constructor
  · exact h.sound j
  · intro derivation
    induction derivation with
    | declared e => exact h.keep _ e
    | @next src dst prior edge ih =>
      obtain ⟨u,lookup⟩ := h.completeKeys _ _ ih edge
      have eq : u = dst.2 := ok _ _ _ (h.sound _ lookup) (.next prior edge)
      rw [eq] at lookup
      exact lookup

theorem close_iff (ok : Coherent g seed) : (g.close seed)[k]? = some t ↔ Derives g seed (k,t) :=
  (close_spec ..).known_iff (j := (k,t)) ok

theorem unique (c : Closure g seed x) (d : Closure g seed y) (ok : Coherent g seed) (k : SlotId) :
    x[k]? = y[k]? := by
  have each (t : String) : x[k]? = some t ↔ y[k]? = some t :=
    (c.known_iff (j := (k,t)) ok).trans (d.known_iff ok).symm
  cases lhs : x[k]?
  · cases rhs : y[k]?
    · rfl
    · have := (each _).mpr rhs
      rw [lhs] at this; cases this
  · exact ((each _).mp lhs).symm

theorem order_independent (ok : Coherent g seed) (order : ∀ j, j ∈ work ↔ Known seed j) (k : SlotId) :
    (g.walk ⟨seed,work⟩)[k]? = (g.close seed)[k]? :=
  unique (walk_spec g (.initial order g)) (close_spec ..) ok k

end ViveProofs.CoreSyntax.Layouts.Inference
