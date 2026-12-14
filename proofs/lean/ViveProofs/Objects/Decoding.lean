-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Declarations
import Vive.Core.Reference.ObjectCodec.Path

namespace ViveProofs.Objects

open Vive.Core Reference

/-- Some byte storage decodes to this value with the given shape. -/
def Window.Loaded (sh : ObjectShape) (v : Value) := ∃ data x, readObject sh data x = some v

theorem Window.Loaded.field {i : Nat} (read : Loaded (.product align fs) x) (site : fs[i]? = some sh) :
    ∃ items v, x = .record items ∧ items[i]? = some v ∧ Loaded sh v := by
  obtain ⟨data,base,read⟩ := read
  obtain ⟨_,_,parent,item,child⟩ := (ObjectCodec.read_form read).part (ObjectCodec.product_index site)
  exact ⟨_,_,parent,item,data,_,ObjectCodec.read_form_iff.mpr child⟩

end ViveProofs.Objects
