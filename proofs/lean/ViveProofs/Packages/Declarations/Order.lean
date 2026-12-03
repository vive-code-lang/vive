-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Names

/-! The position and value of a shared declaration are determined
    by its first occurrence in the ordered sequence of inputs. -/
namespace ViveProofs.Packages.Declarations
open Vive.Core
variable {α : Type} {key : α → String}

def find (key : α → String) (items : List α) (n : String) := items.find? (fun x => key x == n)

theorem present {xs : List α} : (find key xs n).isSome ↔ n ∈ xs.map key := by
  simp [find,List.mem_map]

theorem snoc {xs : List α} : find key (xs++[x]) n = (find key xs n).or (if key x = n then some x else none) := by
  simp only [find,List.find?_append]
  by_cases h : key x = n <;> simp [h]

def fresh (key : α → String) (seen : List α) : List α → List α
  | [] => []
  | x :: xs =>
    let ys := fresh key (seen++[x]) xs
    if (find key seen (key x)).isSome then ys else x :: ys

def ordered (key : α → String) (items : List α) := fresh key [] items

private theorem first {xs : List α} (pre : List α) (n) :
    find key (fresh key pre xs) n = if (find key pre n).isSome then none else find key xs n := by
  induction xs generalizing pre with
  | nil => simp [fresh,find]
  | cons x xs ih =>
    have later := ih (pre++[x])
    rw [snoc] at later
    simp only [fresh]
    by_cases is_ : key x = n
    · subst n
      cases h : find key pre (key x)
      · simp [find]
      · simpa [h] using later
    · have same : find key (fresh key (pre++[x]) xs) n = if (find key pre n).isSome then none else find key xs n := by
        simpa [is_] using later
      cases find key pre (key x) <;> simpa [find,is_] using same

private theorem keys (xs : List α) (prior : List α) : ((fresh key prior xs).map key).Nodup := by
  induction xs generalizing prior with
  | nil => simp [fresh]
  | cons x xs ih =>
    simp only [fresh]
    split
    · exact ih _
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih _⟩
    have here : (find key (prior++[x]) (key x)).isSome := present.mpr (by simp)
    rw [←present,first,if_pos here]
    simp

theorem lookup : find key (ordered key xs) n = find key xs n := first [] n

theorem distinct : ((ordered key xs).map key).Nodup := keys xs []

theorem included : x ∈ ordered key xs ↔ find key xs (key x) = some x := by
  rw [←lookup]
  refine ⟨fun h => ?_,List.mem_of_find?_eq_some⟩
  simpa [find,findDecl?,List.findM?_id] using findDecl?_named distinct h

theorem member {x : α} (m : x ∈ ordered key xs) : x ∈ xs := List.mem_of_find?_eq_some (included.mp m)

end ViveProofs.Packages.Declarations
