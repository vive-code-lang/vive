-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Scope.References

/-! In a larger worker frame, the enclosing function's original
    declarations occupy a prefix of the local address space. -/
namespace Vive.C.Scalar.Scoped
variable {h c : Worker}

def frame (inner outer : Worker) : View :=
  ⟨inner.address,outer.address,(· < outer.vars.length)⟩

abbrev Extends (inner outer : Worker) :=
  inner.params = outer.params ∧ outer.vars <+: inner.vars

end Vive.C.Scalar.Scoped
