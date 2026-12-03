-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.CallClosure

/-! A path starts at a root and follows procedures through named
    calls. The graph specifies a local validity condition and which
    names each reachable procedure supplies to the next graph. -/

namespace ViveProofs.Inference.Templates.Purity

open Vive.Surface Vive.Surface.Elaboration

open CallClosure (Index Names)

structure Graph (α : Type) where
  index : Index α
  valid : α → Prop
  calls : α → String → Prop
  supplies : α → String → Prop

inductive Path (g : Graph α) (base : String → Prop) (seen : Names) : String → Prop where
  | root (start : base k) (fresh : k ∉ seen) : Path g base seen k
  | follow (before : Path g base seen k) (hit : g.index[k]? = some v)
      (edge : g.calls v n) (fresh : n ∉ seen) : Path g base seen n

abbrev Reach (g : Graph α) (base : String → Prop) := Path g base {}
abbrev Active (g : Graph α) (seen : Names) (pending : List String) := Path g (· ∈ pending) seen

def Legal (g : Graph α) (scope : String → Prop) :=
  ∀ k, scope k → ∃ v, g.index[k]? = some v ∧ g.valid v

def Supplied (g : Graph α) (scope : String → Prop) (k : String) :=
  ∃ n v, scope n ∧ g.index[n]? = some v ∧ g.supplies v k

theorem predicate {f g : String → Prop} (same : ∀ k, f k ↔ g k) : f = g :=
  funext (fun k => propext (same k))

variable {g : Graph α} {seen : Names} {k n : String} {xs ys : List String}

theorem unseeded : Active g seen [] = (fun _ => False) := by
  apply predicate
  intro key
  rw [iff_false]
  intro h
  induction h with
  | root impossible _ => cases impossible
  | follow _ _ _ _ ih => exact ih

theorem skip (visited : k ∈ seen) : Active g seen (k::xs) = Active g seen xs := by
  apply predicate
  intro key
  constructor
  · intro h
    induction h with
    | root mem fresh =>
      rcases List.mem_cons.mp mem with rfl | rest
      · contradiction
      · exact .root rest fresh
    | follow _ hit edge fresh ih => exact .follow ih hit edge fresh
  · intro h
    induction h with
    | root mem fresh => exact .root (List.mem_cons_of_mem _ mem) fresh
    | follow _ hit edge fresh ih => exact .follow ih hit edge fresh

theorem first (fresh : k ∉ seen) : Active g seen (k::xs) k := .root List.mem_cons_self fresh

/-- Removing the first vertex and adding its direct successors to the
    roots leaves exactly the other reachable vertices. This covers
    cyclic paths and repeated roots. -/
theorem advance (fresh : k ∉ seen) (hit : g.index[k]? = some v)
    (scheduled : ∀ n, n ∈ ys ↔ n ∈ xs ∨ g.calls v n) :
    Active g seen (k::xs) = (fun n => n = k ∨ Active g (seen.insert k) ys n) := by
  have earlier {m : String} (unused : m ∉ seen.insert k) : m ∉ seen :=
    fun mem => unused (by simp [Std.HashSet.mem_insert,mem])
  have other {m : String} (unused : m ∉ seen) (ne : m ≠ k) : m ∉ seen.insert k := by
    simp [Std.HashSet.mem_insert,unused,Ne.symm ne]
  apply predicate
  intro key
  constructor
  · intro path
    induction path with
    | @root m mem unused =>
      by_cases eq : m = k
      · exact .inl eq
      have old := (List.mem_cons.mp mem).resolve_left eq
      exact .inr (.root ((scheduled _).mpr (.inl old)) (other unused eq))
    | @follow a w m _ val edge unused ih =>
      by_cases eq : m = k
      · exact .inl eq
      apply Or.inr
      rcases ih with rfl | path
      · cases Option.some.inj (val.symm.trans hit)
        exact .root ((scheduled _).mpr (.inr edge)) (other unused eq)
      · exact .follow path val edge (other unused eq)
  · rintro (rfl | path)
    · exact first fresh
    induction path with
    | root mem unused =>
      rcases (scheduled _).mp mem with old | next
      · exact .root (List.mem_cons_of_mem _ old) (earlier unused)
      · exact .follow (first fresh) hit next (earlier unused)
    | follow _ val edge unused ih => exact .follow ih val edge (earlier unused)

theorem legal_cons (hit : g.index[k]? = some v) (scope : String → Prop) :
    Legal g (fun n => n = k ∨ scope n) ↔ g.valid v ∧ Legal g scope := by
  constructor
  · intro good
    obtain ⟨_,lookup,valid⟩ := good k (.inl rfl)
    cases Option.some.inj (lookup.symm.trans hit)
    exact ⟨valid,fun _ mem => good _ (.inr mem)⟩
  · rintro ⟨h,rest⟩ n (rfl | old)
    · exact ⟨_,hit,h⟩
    · exact rest _ old

theorem supplies_cons (hit : g.index[k]? = some v) (scope : String → Prop) :
    Supplied g (fun n => n = k ∨ scope n) n ↔ g.supplies v n ∨ Supplied g scope n := by
  constructor
  · rintro ⟨m,w,mem,lookup,edge⟩
    rcases mem with rfl | old
    · cases Option.some.inj (lookup.symm.trans hit)
      exact .inl edge
    · exact .inr ⟨_,_,old,lookup,edge⟩
  · rintro (edge | ⟨_,_,old,lookup,edge⟩)
    · exact ⟨_,_,.inl rfl,hit,edge⟩
    · exact ⟨_,_,.inr old,lookup,edge⟩

end ViveProofs.Inference.Templates.Purity
