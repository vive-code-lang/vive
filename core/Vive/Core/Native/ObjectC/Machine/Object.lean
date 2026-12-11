-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Execution
import Vive.Core.Native.ObjectC.Machine.Supply
import Vive.Core.Native.ObjectC.Machine.Publication

namespace Vive.Core.Native.ObjectC.Machine
open Reference
open C.Objects.Machine (Datum Block)
variable {ctx : Scope} {m : Memory} {c : Cells} {slots : Slots}

/-- Instantiate the typed statement theorem with the actual C
    variable store. Each publication restores the relation for the
    next reached label, including the newly derived descriptor. -/
theorem Store.object (st : Match ctx base m slots c) (kind : ctx.object op) (ready : Inspectable op)
    (parsed : expected ctx.homes op yes no whole = some cmd)
    (run : runOp policy slots m (.object op) = .ok effect) :
    Follows ctx base m c (some op.destination) effect yes no ((Block.object cmd).eval ctx.vars c m.regions base) := by
  let f := fun (_ : Datum) => Value.word 0
  have args := st.supply (f := f) kind parsed run
  obtain ⟨_,actual,matched⟩ := (ObjectC.execute args ready parsed).reference run
  rw [project,←C.Objects.Command.natural] at actual
  obtain ⟨raw,ran,rfl⟩ := Option.map_eq_some'.mp actual
  have end_ := st.result kind ready run raw matched
  simpa only [Block.eval,C.Objects.Machine.object,ran,Option.some_bind] using end_

end Vive.Core.Native.ObjectC.Machine
