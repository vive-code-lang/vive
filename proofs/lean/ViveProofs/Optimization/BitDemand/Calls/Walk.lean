-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Network

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

def next (e : Edges) (x : String) := e.callers.getD x [] ++ e.callees.getD x []

inductive Walk (e : Edges) : Members → List String → Members → Prop where
  | done : Walk e seen [] seen
  | repeat_ : x ∈ seen → Walk e seen xs out → Walk e seen (x :: xs) out
  | expand : x ∉ seen → Walk e (seen.insert x) (next e x ++ xs) out → Walk e seen (x :: xs) out

private def domain (m : Names) := m.toList.flatMap Prod.snd
private def options (e : Edges) := domain e.callers ++ domain e.callees

private theorem links (m : Names) (x : String) : m.getD x [] ⊆ domain m := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : m[x]? with
  | none => simp
  | some ys =>
    exact fun _ hit => List.mem_flatMap.mpr ⟨(x,ys),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h,hit⟩

private theorem offered (e : Edges) (x : String) : next e x ⊆ options e := by
  intro _ hit
  rcases List.mem_append.mp hit with h|h
  · exact List.mem_append_left _ (links _ _ h)
  · exact List.mem_append_right _ (links _ _ h)

private def unseen (a : Members) : List String → Nat
  | [] => 0
  | name :: rest => if name ∈ a then unseen a rest else unseen a rest + 1

private theorem less (names : List String) : unseen (a.insert x) names ≤ unseen a names := by
  induction names with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    simp only [unseen,Std.HashSet.mem_insert,beq_iff_eq]
    by_cases has : n ∈ a <;> simp [has,ih]
    split <;> omega

private theorem fewer (mem : x ∈ names) (fresh : x ∉ a) : unseen (a.insert x) names < unseen a names := by
  induction mem with
  | head ns => simpa [unseen,fresh] using Nat.lt_succ_of_le (less (a := a) (x := x) ns)
  | tail n _ ih =>
    simp only [unseen,Std.HashSet.mem_insert,beq_iff_eq]
    by_cases has : n ∈ a <;> simp [has,ih]
    split <;> omega

private theorem search (e : Edges) (names : List String) (fit : options e ⊆ names)
    (seen : Members) (todo : List String) (in_ : todo ⊆ names) : Walk e seen todo (connected e seen todo) := by
  match todo with
  | [] => rw [connected]; exact .done
  | x :: xs =>
    have tail_ : xs ⊆ names := fun _ m => in_ (.tail _ m)
    rw [connected]
    split
    · rename_i has
      exact .repeat_ has (search e names fit seen xs tail_)
    · rename_i absent
      have mem := in_ (.head xs)
      have valid : next e x ++ xs ⊆ names := List.append_subset.mpr ⟨fun _ h => fit (offered e x h),tail_⟩
      exact .expand absent (search e names fit (seen.insert x) (next e x ++ xs) valid)
termination_by (unseen seen names,todo.length)
decreasing_by
  · exact Prod.Lex.left _ _ (fewer mem (by assumption))
  · exact Prod.Lex.right _ (by simp)

theorem walk (e : Edges) (seen : Members) (todo : List String) : Walk e seen todo (connected e seen todo) :=
  search e (options e ++ todo) (fun _ h => List.mem_append_left _ h) seen todo (fun _ h => List.mem_append_right _ h)

end ViveProofs.Optimization.BitDemand.Calls
