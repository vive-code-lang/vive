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

def together : (xs ys : List α) → ((x : α) → x ∈ xs → α → Bool) → Bool
  | [], [], _ => true
  | x::xs, y::ys, test => test x (by simp) y && together xs ys (fun k h => test k (by simp [h]))
  | _, _, _ => false

def same (x y : Json) : Bool :=
  match x, y with
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b
  | .str a, .str b => a == b
  | .arr a, .arr b => together a.toList b.toList (fun v _ w => same v w)
  | .obj a, .obj b => together (fields a) (fields b) (fun r _ s => r.1 == s.1 && same r.2 s.2)
  | _, _ => false
termination_by sizeOf x
decreasing_by
  · simp_wf
    have h := Array.sizeOf_lt_of_mem (show v ∈ a by simpa using ‹v ∈ a.toList›)
    omega
  · apply field_size
    assumption

end Vive.Compiler.Package.Promises
