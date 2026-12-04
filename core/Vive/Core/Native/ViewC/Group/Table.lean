-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Calculation
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Native.ScalarC.Tables

/-! Check the array initializer, subscript, and both C edges of
    an in-place literal table lookup in a mixed worker. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Worker Guarded)
open C.Views.Control (Attached)
open ScalarC.Workers (outside table)

def subscript (g : Guarded) := C.Scalar.Expr.load (.outer g.dst)

abbrev Indexes (w : Worker) (i : Nat) (t : WordTable) (yes no : Nat) (g : Guarded) :=
  C.Views.word? w.vars g.dst = some i ∧ t.words.size < 2^64 ∧
    g.condition = outside (subscript g) t.words.size ∧ g.expr = .index (table t) (subscript g) ∧
    Attached w g.finish yes ∧ Attached w g.refusal no

end Vive.Core.Native.ViewC.Group
