-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Enumeration.Cover

namespace ViveProofs.Scheduling.Admission.Dynamic.Enumeration
open Vive.Core Reference

open Dynamic.History (pack unfold_pack)

abbrev Rows (α : Type) := List (List Bool × α)
abbrev Read (α : Type) := List Bool → Option α

/-- Explore only pending decisions. A leaf retains its exact
    list of proposed votes and its computation's output. -/
def scan (f : Read α) (depth : Nat) (pre : List Bool) : Option (Rows α) :=
  match f pre,depth with
  | some out,_ => some [(pre,out)]
  | none,0 => none
  | none,n+1 => do
    let l ← scan f n (pre ++ [false])
    let r ← scan f n (pre ++ [true])
    return l ++ r

def Listed (rows : Rows α) (xs : List Bool) := ∃ v, (xs,v) ∈ rows

structure Inventory (f : Read α) (pre : List Bool) (rows : Rows α) : Prop where
  hits : ∀ {xs v}, (xs,v) ∈ rows → f xs = some v
  cover : Covers (Listed rows) pre
  extends_ : ∀ xs ∈ rows.map Prod.fst, ∃ tail, xs = pre ++ tail
  distinct : (rows.map Prod.fst).Nodup

private theorem single {f : Read α} (h : f pre = some v) : Inventory f pre [(pre,v)] := by
  refine ⟨fun mem => ?_,.done ⟨_,List.mem_cons_self⟩,by simp,by simp⟩
  cases List.mem_singleton.mp mem
  exact h

private theorem pair (l : Inventory f (pre ++ [false]) ls) (r : Inventory f (pre ++ [true]) rs) :
    Inventory f pre (ls ++ rs) where
  hits := fun pos => (List.mem_append.mp pos).elim l.hits r.hits
  cover := .fork (l.cover.mono (fun _ ⟨_,h⟩ => ⟨_,List.mem_append_left _ h⟩))
    (r.cover.mono (fun _ ⟨_,h⟩ => ⟨_,List.mem_append_right _ h⟩))
  extends_ := by
    intro xs member
    rw [List.map_append,List.mem_append] at member
    rcases member with a | b
    · obtain ⟨ys,rfl⟩ := l.extends_ xs a
      exact ⟨false::ys,by simp⟩
    · obtain ⟨ys,rfl⟩ := r.extends_ xs b
      exact ⟨true::ys,by simp⟩
  distinct := by
    rw [List.map_append,List.Nodup,List.pairwise_append]
    refine ⟨l.distinct,r.distinct,?_⟩
    intro x hx y hy
    obtain ⟨_,rfl⟩ := l.extends_ x hx
    obtain ⟨_,rfl⟩ := r.extends_ y hy
    simp

theorem inventory (h : scan f n pre = some xs) : Inventory f pre xs := by
  induction n generalizing pre xs with
  | zero =>
    rw [scan.eq_def] at h
    cases val : f pre <;> simp only [val] at h
    · contradiction
    cases h; exact single val
  | succ n ih =>
    rw [scan.eq_def] at h
    cases val : f pre <;> simp only [val] at h
    · cases a : scan f n (pre ++ [false]) <;> simp only [a,bind,Option.bind] at h
      · contradiction
      cases b : scan f n (pre ++ [true]) <;> simp only [b] at h
      · contradiction
      cases h
      exact pair (ih a) (ih b)
    · cases h; exact single val

def Stable (f : Nat → Read α) (xs : List Bool) := ∃ k, ∀ n ≥ k, (f n xs).isSome

private theorem finish {f : Read α} (ok : (f pre).isSome) (d : Nat) : (scan f d pre).isSome := by
  obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp ok
  cases d <;> simp [scan,eq]

theorem ample (tree : Covers (Stable f) pre) :
    ∃ cap, ∀ fuel ≥ cap, ∀ depth ≥ cap, (scan (f fuel) depth pre).isSome := by
  induction tree with
  | done h =>
    obtain ⟨k,ok⟩ := h
    exact ⟨k,fun _ ge d _ => finish (ok _ ge) d⟩
  | @fork pre _ _ il ir =>
    obtain ⟨k,left⟩ := il
    obtain ⟨m,right⟩ := ir
    refine ⟨k+m+1,fun fuel enough depth room => ?_⟩
    cases depth with
    | zero => omega
    | succ d =>
      obtain ⟨_,a⟩ := Option.isSome_iff_exists.mp (left fuel (by omega) d (by omega))
      obtain ⟨_,b⟩ := Option.isSome_iff_exists.mp (right fuel (by omega) d (by omega))
      cases v : f fuel pre <;> simp [scan,v,a,b]

end ViveProofs.Scheduling.Admission.Dynamic.Enumeration
