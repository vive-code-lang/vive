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

abbrev Divides (w : Worker) (q r : Nat) (x y : Arg) (yes no : Nat) (t : Division) :=
  ViewC.reads w.vars x t.left ∧ ViewC.reads w.vars y t.right ∧
    t.quotient.bind (C.Views.word? w.vars) = some q ∧ t.remainder.bind (C.Views.word? w.vars) = some r ∧
    Attached w t.finish yes ∧ zeroEdge w y no t.zero

end Vive.Core.Native.ViewC.Group
