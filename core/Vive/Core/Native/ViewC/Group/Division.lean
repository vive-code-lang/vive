-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Division
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Native.ScalarC.Division

/-! Match both operand snapshots and the actual destinations to
    the logical divmod. A retained zero check names the source
    refusal edge. Its omission requires a known nonzero divisor. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Worker Division)
open C.Views.Control (Attached)
open ScalarC.Workers.Division (check)

def zeroEdge (w : Worker) (arg : Arg) (fail : Nat) : Option String → Prop
  | none => check arg = .known
  | some l => Attached w l fail

instance : Decidable (zeroEdge w arg fail test_) := by cases test_ <;> unfold zeroEdge <;> infer_instance

def placed (projected : Bool) (w : Worker) (i : Nat) : Option C.Scalar.Place → Prop
  | some p => C.Views.number? w.vars p = some i ∧ (projected = false → C.Views.word32 w.vars i = false)
  | none => w.params.length ≤ i ∧ ¬C.Views.namedAt w.vars i

instance : Decidable (placed projected w i p) := by cases p <;> unfold placed <;> infer_instance

abbrev Divides (plan : ScalarC.Workers.Bounds proc) (pc : Nat) (projected : Bool) (w : Worker) (q r : Nat) (x y : Arg) (yes no : Nat) (t : Division) :=
  ScalarC.Workers.Division.Precision (plan.get.upper? pc) t.narrow x y ∧
    ViewC.reads w.vars x t.left ∧ ViewC.reads w.vars y t.right ∧
    placed projected w q t.quotient ∧ placed projected w r t.remainder ∧
    Attached w t.finish yes ∧ zeroEdge w y no t.zero

end Vive.Core.Native.ViewC.Group
