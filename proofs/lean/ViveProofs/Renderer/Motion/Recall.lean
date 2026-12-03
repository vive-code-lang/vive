-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import ViveProofs.Renderer.Motion.Facts

/-! An occurrence of a cached load may stand for its recorded
    expression. That substitution preserves the whole assignment. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {p : Plan} {n : Need}

theorem recalled (facts : Facts n a s) (e : Expr) :
    (n.expand e).eval (get a s) = e.eval (get a s) := by
  unfold Need.expand
  split
  next key =>
    split
    next m found =>
      obtain ⟨_,at_,rhs⟩ := facts.saved m (List.mem_of_find?_eq_some found)
      have eq : m.key = key := by simpa using List.find?_some found
      rw [←eq]
      exact rhs.trans (load at_).symm
    next => rfl
  next => rfl

theorem body (facts : Facts n a s) (f : Fragment) : (n.body f).exec a s = f.exec a s := by
  unfold Need.body
  split
  next dst e l =>
    have eq := recalled facts e
    unfold get at eq
    simp only [Fragment.exec,executeWith,List.foldr,Action.exec,eq]
  next => rfl

end ViveProofs.Renderer.Motion
