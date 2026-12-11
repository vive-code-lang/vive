-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames

namespace Vive.Core.Check.Ordinals

/-- Capture one ordinal reader for a traversal of a procedure. A body
    with no slot reads never materializes the index. -/
abbrev shared (d : Proc) := direct d

@[noinline] private def indexed (d : Proc) : Ordinals d :=
  let slots := d.indexedSlots
  ⟨fun i => slots.get[i]!,funext (indexedSlot d)⟩

@[csimp] private theorem shared_eq : shared = indexed :=
  funext fun d => (eq_direct (indexed d)).symm

end Vive.Core.Check.Ordinals
