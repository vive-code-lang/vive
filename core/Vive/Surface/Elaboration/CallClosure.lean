-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unseen

namespace Vive.Surface.Elaboration.CallClosure

abbrev Index (α : Type) := Std.HashMap String α
abbrev Names := Std.HashSet String

/-- Visit a procedure, pushing its successors onto the current stack
    and collecting references to entries of the next graph. -/
abbrev Visit (α : Type) := α → List String → Names → Except String (List String × Names)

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
termination_by ((Analysis.unseen index.keys seen).length,pending.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · have mem : name ∈ index.keys := by
      simp [Std.HashMap.mem_keys,Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,_known]
    exact Prod.Lex.left _ _ (Analysis.unseen_insert_lt mem (by assumption))

end Vive.Surface.Elaboration.CallClosure
