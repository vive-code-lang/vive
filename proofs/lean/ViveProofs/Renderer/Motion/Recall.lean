-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan
import ViveProofs.Renderer.Motion.Alternates

/-! An occurrence of a cached load may stand for its recorded
    expression. That substitution preserves the whole assignment. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {p : Plan} {n : Need}

theorem recalled (facts : Facts n a s) (e : Expr) :
    value (n.expand want e) (get a s) = value e (get a s) := by
  unfold Need.expand
  split
  · rfl
  split
  next key =>
    split
    next m found =>
      have hit := List.mem_of_find?_eq_some found
      exact (projected facts hit).trans (congrArg (Option.map Number.val) (previous facts found))
    next => rfl
  next => rfl

theorem body (facts : Facts n a s) (f : Fragment) : (n.body want f).exec a s = f.exec a s := by
  unfold Need.body
  split
  next dst e l =>
    let k := fun i : Int => ((State.enter [] s).write a dst i).bind fun st => some (Exit.mk l st.store)
    change (((n.expand want e).eval (get a s)).bind (fun x => k x.val)) = (e.eval (get a s)).bind (fun x => k x.val)
    have eq := congrArg (Option.bind · k) (recalled (want := want) facts e)
    simpa only [value,Option.bind_map,Function.comp_def] using eq
  next => rfl

end ViveProofs.Renderer.Motion
