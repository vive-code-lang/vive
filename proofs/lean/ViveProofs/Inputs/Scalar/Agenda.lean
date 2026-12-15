-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Schedule
import ViveProofs.Lists

/-! Every visited formal has all successors marked. Once the queue
    empties, the visited list is a closed inventory. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Formal Frontier)
open ScalarInputs.Frontier
open CallFrame.Scheduling (Synced)

def ClosedUnder (f : Formal → List Formal) (xs : List Formal) := ∀ k ∈ xs, f k ⊆ xs

def Closed (g : Checked) := ClosedUnder (children g)

def Capacity (g : Checked) := (ScalarInputs.Forwarding.direct g).bound.get

private theorem scanned (edges : Formal → List Formal) (pool : List Formal) (closed : ClosedUnder edges pool)
    (n : Nat) (q : Frontier) (seen : List Formal) (bound : pool.length ≤ n + seen.length)
    (ok : Synced q seen) (root : r ∈ q.2) (valid : ∀ i ∈ q.2, i ∈ pool)
    (done : ∀ i ∈ seen, ∀ j ∈ edges i, j ∈ q.2) :
    let found := (walk edges n q seen).1
    r ∈ found ∧ found ⊆ pool ∧ ClosedUnder edges found := by
  have stopped {s : List Formal} {m : Std.HashSet Formal} (mark : Synced ([],m) s)
      (start : r ∈ m) (valid : ∀ i ∈ m, i ∈ pool) (done : ∀ i ∈ s, ∀ j ∈ edges i, j ∈ m) :
      r ∈ s ∧ s ⊆ pool ∧ ClosedUnder edges s := by
    have held (i) : i ∈ m ↔ i ∈ s := by simpa using mark.queued i
    exact ⟨(held r).mp start,fun {_} hi => valid _ ((held _).mpr hi),fun i hi _ hj => (held _).mp (done i hi _ hj)⟩
  induction n generalizing q seen with
  | zero =>
    obtain ⟨todo,known⟩ := q
    have sub : seen ++ todo ⊆ pool := fun {_} hit => valid _ ((ok.queued _).mpr hit)
    have len := (Lists.perm_of_bounded_subset ok.distinct sub (by simp; omega)).length_eq
    have exhausted : todo = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at len; omega)
    subst todo
    exact stopped ok root valid done
  | succ n ih =>
    obtain ⟨todo,known⟩ := q
    cases todo with
    | nil => exact stopped ok root valid done
    | cons k todo =>
      obtain ⟨next,marked,_⟩ := ok.visit.batch (edges k)
      refine ih _ _ (by simp; omega) next ((marked _).mpr (.inr root)) ?_ ?_
      · intro i hit
        rcases (marked i).mp hit with child | old
        · exact closed k (valid k ((ok.queued k).mpr (by simp))) child
        · exact valid _ old
      · intro i at_ j child
        apply (marked j).mpr
        rcases List.mem_cons.mp at_ with rfl | old
        · exact .inl child
        · exact .inr (done _ old _ child)

theorem walkWithin (pool : List Formal) (limit : pool.length ≤ Capacity g) (root : k ∈ pool) (closed : ClosedUnder edges pool) :
    let selected := (walk edges (Capacity g) ([k],.ofList [k]) []).1
    k ∈ selected ∧ selected ⊆ pool ∧ ClosedUnder edges selected :=
  scanned _ _ closed _ _ [] limit (Synced.initial (by simp)) (by simp) (by simpa) (by simp)

theorem within (pool : List Formal) (limit : pool.length ≤ Capacity g) (root : k ∈ pool) (closed : Closed g pool) :
    let selected := ScalarInputs.forwardingPlan g k
    k ∈ selected ∧ selected ⊆ pool ∧ Closed g selected :=
  walkWithin pool limit root closed

end ViveProofs.Inputs.Scalar
