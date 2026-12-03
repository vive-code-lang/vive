-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Scalar.Schedule

/-! Positions already seen or pending are never enqueued again.
    A finite closed inventory bounds the number of pops. -/
namespace ViveProofs.Inputs.Scalar
open Vive.Core
open ScalarInputs (Formal)

def queued (seen todo extra : List Formal) := extra.foldl (enqueue seen) todo

private theorem one : a ∈ enqueue seen todo k ↔ a ∈ todo ∨ (a = k ∧ a ∉ seen) := by
  unfold enqueue
  by_cases found : k ∈ seen
  · simp [found]; exact fun e h => (h (e.symm ▸ found)).elim
  by_cases prior : k ∈ todo
  · simp [found,prior]; exact fun e _ => e.symm ▸ prior
  simp only [List.contains_iff_mem,Bool.or_eq_true,found,prior,or_self,if_false,List.mem_cons]
  by_cases eq : a = k <;> simp [eq,found]

theorem present : k ∈ queued seen todo xs ↔ k ∈ todo ∨ k ∈ xs ∧ k ∉ seen := by
  unfold queued
  induction xs generalizing todo with
  | nil => simp
  | cons x rest ih => rw [List.foldl_cons,ih,one,List.mem_cons,or_assoc,or_and_right]

def Fresh (seen todo : List Formal) := todo.Nodup ∧ ∀ j ∈ todo, j ∉ seen

private theorem add (fresh : Fresh seen todo) : Fresh seen (enqueue seen todo k) := by
  unfold enqueue
  split
  · exact fresh
  · rename_i none_
    simp only [Bool.or_eq_true,List.contains_iff_mem,not_or] at none_
    exact ⟨List.nodup_cons.mpr ⟨none_.2,fresh.1⟩,List.forall_mem_cons.mpr ⟨none_.1,fresh.2⟩⟩

private theorem enqueued (extra : List Formal) (ok : Fresh seen todo) : Fresh seen (queued seen todo extra) := by
  induction extra generalizing todo with
  | nil => exact ok
  | cons x xs ih => exact ih (add ok)

private theorem pop (fresh : Fresh seen (k::todo)) : Fresh (k::seen) todo :=
  ⟨(List.nodup_cons.mp fresh.1).2,fun j m h => (List.mem_cons.mp h).elim
    (fun e => (List.nodup_cons.mp fresh.1).1 (e ▸ m)) (fresh.2 j (by simp [m]))⟩

private def ClosedExcept (g : Checked) (allowed done : List Formal) :=
  ∀ k ∈ allowed, ∀ j ∈ children g k, j ∈ allowed ∨ j ∈ done

private structure Scan (g : Checked) (allowed todo seen result : List Formal) : Prop where
  prior : seen ⊆ result
  todo : todo ⊆ result
  keys : ∀ k ∈ result, k ∈ allowed ∨ k ∈ seen
  used : ∀ k ∈ result, k ∉ seen → children g k ⊆ result

private theorem stopped : Scan g allowed [] seen seen :=
  ⟨fun {_} m => m,by simp,fun _ m => .inr m,fun _ m no => (no m).elim⟩

private theorem resume (yes : k ∈ pool) (scan : Scan g (pool.erase k)
    (queued (k::seen) todo (children g k)) (k::seen) result) : Scan g pool (k::todo) seen result := by
  refine ⟨fun {_} m => scan.prior (.tail _ m),?_,?_,?_⟩
  · intro j m
    rcases List.mem_cons.mp m with rfl|rest
    · exact scan.prior (.head _)
    · exact scan.todo (present.mpr (.inl rest))
  · intro j m
    rcases scan.keys j m with old|prev
    · exact .inl (List.mem_of_mem_erase old)
    · rcases List.mem_cons.mp prev with rfl|x
      · exact .inl yes
      · exact .inr x
  · intro j m no
    by_cases eq : j = k
    · subst j
      intro x child
      by_cases in_ : x ∈ k::seen
      · exact scan.prior in_
      · exact scan.todo (present.mpr (.inr ⟨child,in_⟩))
    · exact scan.used j m (by simp [eq,no])

private theorem scanned (g : Checked) (fuel : Nat) (pool todo seen : List Formal)
    (budget : pool.length ≤ fuel) (inc : todo ⊆ pool) (closed : ClosedExcept g pool seen) (fresh : Fresh seen todo) :
    Scan g pool todo seen (collect g fuel todo seen) := by
  induction fuel generalizing pool todo seen with
  | zero =>
    have eq : pool = [] := List.length_eq_zero_iff.mp (by omega)
    subst pool
    cases todo
    · exact stopped
    · have bad := inc (.head _); cases bad
  | succ n ih =>
    cases todo
    · exact stopped
    rename_i k t
    have yes := inc (List.mem_cons_self (a := k))
    have len : (pool.erase k).length ≤ n := by rw [List.length_erase_of_mem yes]; omega
    have closed' : ClosedExcept g (pool.erase k) (k::seen) := by
      intro j m x child
      by_cases e : x = k
      · exact .inr (by simp [e])
      rcases closed j (List.mem_of_mem_erase m) x child with old|done
      · exact .inl ((List.mem_erase_of_ne e).mpr old)
      · exact .inr (.tail _ done)
    have fresh' := enqueued (children g k) (pop fresh)
    have inc' : queued (k::seen) t (children g k) ⊆ pool.erase k := by
      intro j m
      have miss := fresh'.2 j m
      simp only [List.mem_cons,not_or] at miss
      apply (List.mem_erase_of_ne miss.1).mpr
      rcases present.mp m with old|⟨step,_⟩
      · exact inc (.tail _ old)
      · exact (closed k yes j step).resolve_right miss.2
    rw [step]
    exact resume yes (ih _ _ _ len inc' closed' fresh')

def Closed (g : Checked) (xs : List Formal) := ∀ k ∈ xs, children g k ⊆ xs

def Capacity (g : Checked) := (ScalarInputs.Forwarding.direct g).bound.get

theorem within (pool : List Formal) (limit : pool.length ≤ Capacity g) (root : k ∈ pool) (closed : Closed g pool) :
    let selected := ScalarInputs.forwardingPlan g k
    k ∈ selected ∧ selected ⊆ pool ∧ Closed g selected := by
  have scan := scanned g (Capacity g) pool [k] [] limit
    (fun {_} m => (List.mem_singleton.mp m).symm ▸ root) (fun i hi _ step => .inl (closed i hi step)) (by simp [Fresh])
  exact ⟨scan.todo (.head _),fun {_} m => (scan.keys _ m).resolve_right (by simp),fun j m => scan.used j m (by simp)⟩

end ViveProofs.Inputs.Scalar
