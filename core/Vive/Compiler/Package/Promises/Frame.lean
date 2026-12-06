-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean.Data.Json.Basic

/-! Compare public frame descriptions by value. Objects are visited
    in key order, independently of their tree's balancing decisions. -/
namespace Vive.Compiler.Package.Promises
open Lean

abbrev Tree := RBNode String (fun _ => Json)

def fields (t : Tree) := t.fold (fun xs k v => (k,v) :: xs) []

theorem field_size (t : Tree) (row : String × Json) (h : row ∈ fields t) : sizeOf row.2 < sizeOf (Json.obj t) := by
  have visit (tree : Tree) (initial : List (String × Json))
      (hit : row ∈ tree.fold (fun xs k v => (k,v) :: xs) initial) :
      row ∈ initial ∨ sizeOf row.2 < sizeOf tree := by
    induction tree generalizing initial with
    | leaf => left; exact hit
    | node color left k v right ihL ihR =>
      rcases ihR _ hit with m|bound
      · rcases List.mem_cons.mp m with rfl|prior
        · right; simp; omega
        · rcases ihL _ prior with present|bound
          · left; exact present
          · right; simp; omega
      · right; simp; omega
  rcases visit t [] h with empty|bound
  · cases empty
  · simp; omega

/-- The two tails keep the original comparison function. Only its
    membership proof changes as they advance. -/
def together {all : List α} (test : (x : α) → x ∈ all → α → Bool) :
    (xs ys : List α) → (xs ⊆ all) → Bool
  | [], [], _ => true
  | x :: xs, y :: ys, sub => test x (sub (by simp)) y &&
      together test xs ys (fun _ h => sub (List.mem_cons_of_mem _ h))
  | _, _, _ => false

def same (x y : Json) : Bool :=
  match x, y with
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => together (fun v _ w => same v w) a.toList b.toList (List.Subset.refl _)
  | .obj a, .obj b => together (fun r _ s => r.1 == s.1 && same r.2 s.2) (fields a) (fields b) (List.Subset.refl _)
  | _, _ => false
termination_by sizeOf x
decreasing_by
  · simp_wf
    have h := Array.sizeOf_lt_of_mem (show v ∈ a by simpa using ‹v ∈ a.toList›)
    omega
  · apply field_size
    assumption

private theorem sameRows {all : List α} (test : (x : α) → x ∈ all → α → Bool)
    (xs : List α) (sub : xs ⊆ all) (ok : ∀ x h, test x h x) : together test xs xs sub = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [together, Bool.and_eq_true]
    exact ⟨ok _ _, ih _⟩

theorem same_self (x : Json) : same x x = true := by
  cases x <;> simp [same]
  case arr xs => exact sameRows _ _ _ fun v _ => same_self v
  case obj xs => exact sameRows _ _ _ fun r _ => by simp [same_self r.2]
termination_by sizeOf x
decreasing_by
  · simp_wf
    have := Array.sizeOf_lt_of_mem (show v ∈ elems by simpa using ‹v ∈ elems.toList›)
    omega
  · apply field_size
    assumption

end Vive.Compiler.Package.Promises
