import Vive.Values.Reference.Machine
import Vive.Values.Optimize.StructuredLoop.Plan

namespace Vive.Values.StructuredLoop

open Reference Reference.Machine

/-- The native loop retests the actual current word on every entry and backedge. -/
theorem Loop.header_step (loop : Loop p) (seen : readArg slots (.reg loop.index) = .ok i) :
    advance prog policy ⟨p,loop.head,slots⟩ stack mem =
      .ok (.next ⟨p,if i < loop.limit then loop.head+1 else loop.finish,slots⟩ stack mem) := by
  have literal : readArg slots (.lit loop.limit) = .ok loop.limit := rfl
  have effect : runOp policy slots mem (.cmp .lt (.reg loop.index) (.lit loop.limit)) =
      .ok ⟨Cmp.lt.eval i loop.limit,slots,mem⟩ := by
    simp [runOp,seen,literal,bind,Except.bind,pure,Except.pure]
  by_cases inside : i < loop.limit <;>
    simp [advance,loop.header,effect,Cmp.eval,inside,bind,Except.bind,pure,Except.pure]

/-- Continue reaches the same header with every slot, continuation and byte intact. -/
theorem Loop.back_step (loop : Loop p) :
    advance prog policy ⟨p,loop.finish-1,slots⟩ stack mem =
      .ok (.next ⟨p,loop.head,slots⟩ stack mem) := by
  simp [advance,loop.back,bind,Except.bind,pure,Except.pure]

end Vive.Values.StructuredLoop
