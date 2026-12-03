-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Scope.References

/-! In a larger worker frame, the enclosing function's original
    declarations occupy a prefix of the local address space. -/
namespace Vive.C.Scalar.Scoped
variable {h c : Worker}

def frame (inner outer : Worker) : View :=
  ⟨inner.address,outer.address,if inner.vars = outer.vars then fun _ => true else (· < outer.vars.length)⟩

abbrev Extends (inner outer : Worker) :=
  inner.params = outer.params ∧ outer.vars <+: inner.vars

theorem identity (w : Worker) : (frame w w).Contains b := by
  have valid : ∀ p, (frame w w).Inside p := by simp [View.Inside,frame]
  have allowed : ∀ o, (frame w w).Allows o := by intro o; cases o with
    | outer p => exact valid p
    | temp _ => exact .intro
  cases b with
  | ret => exact .intro
  | call => exact fun _ _ => valid _
  | transfer => exact fun _ _ _ _ => allowed _

end Vive.C.Scalar.Scoped
