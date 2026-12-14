-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ProductKey.Layout
import Vive.Core.Reference.Library.ProductKey.Scalar

namespace Vive.Core.Reference.Library.PackedKey
open ProductKey

def layout : Layout Key where
  fields := [⟨OwnerKey.Key,Key.data⟩,⟨Scalar,fun x => ⟨x.size⟩⟩]
  stored _ := rfl
  fold _ _ := rfl
  units x := by change x.data.cells.size=x.data.cells.size+(0+0);rfl
  same x y := by
    change decide (x.size::x.data.cells.toList=y.size::y.data.cells.toList)=
      (decide (x.data.cells.toList=y.data.cells.toList) && (decide ([x.size]=[y.size]) && true))
    apply Bool.eq_iff_iff.mpr
    simp [and_comm]

instance : ContentKey.Operations Key := layout.operations

end Vive.Core.Reference.Library.PackedKey
