-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

namespace Vive.Surface.Elaboration.CallClosure

abbrev Index (α : Type) := Std.HashMap String α
abbrev Names := Std.HashSet String

/-- Visit a procedure, pushing its successors onto the current stack
    and collecting references to entries of the next graph. -/
abbrev Visit (α : Type) := α → List String → Names → Except String (List String × Names)

private def unseen (index : Index α) (seen : Names) :=
  index.keys.filter fun name => !seen.contains name

private theorem fewer (index : Index α) (seen : Names) (name : String)
    (known : index[name]? = some v) (fresh : ¬seen.contains name) :
    (unseen index (seen.insert name)).length < (unseen index seen).length := by
  let keep := fun k => !(name == k)
  have has : index[name]?.isSome := by simp [known]
  have mem : name ∈ index := by simpa using has
  have h : name ∈ unseen index seen := by simp [unseen,Std.HashMap.mem_keys,mem,fresh]
  have eq : unseen index (seen.insert name) = (unseen index seen).filter keep := by
    simp [unseen,keep,List.filter_filter,Std.HashSet.contains_insert,Bool.not_or]
  rw [eq]
  refine Nat.lt_of_le_of_ne (List.length_filter_le ..) ?_
  intro same
  have := List.length_filter_eq_length_iff.mp same name h
  simp [keep] at this

/-- Each distinct procedure is inspected once, including in a recursive
    group. A new visit decreases the number of unvisited indexed
    procedures. Skipping a duplicate shortens the stack. -/
def walk (index : Index α) (visit : Visit α) (seen : Names) (pending : List String) (roots : Names) :
    Except String Names :=
  match pending with
  | [] => .ok roots
  | name :: rest =>
    if seen.contains name then walk index visit seen rest roots
    else
      match _known : index[name]? with
      | none => .error s!"missing checked template callee {name}"
      | some v =>
        match visit v rest roots with
        | .error e => .error e
        | .ok (next, out) => walk index visit (seen.insert name) next out
termination_by ((unseen index seen).length,pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ (fewer index seen name _known (by assumption))

end Vive.Surface.Elaboration.CallClosure
