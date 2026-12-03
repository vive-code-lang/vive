-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing
import Vive.Core.Optimize.WordProducts

/-! Associate a captured C product with its two source operations
    in either order. Validate the two operand homes, both destinations
    and the continuation after the second instruction. -/
namespace Vive.Core.Native.ViewC.Group

abbrev Produces (w : C.Views.Worker) (x y : Arg) (p : WordProducts.Pair) (t : C.Views.Product) :=
  ViewC.reads w.vars x t.left ∧ ViewC.reads w.vars y t.right ∧
    C.Views.word? w.vars t.high = some p.high ∧ C.Views.word? w.vars t.low = some p.low ∧
    C.Views.Control.Attached w t.finish p.finish

end Vive.Core.Native.ViewC.Group
