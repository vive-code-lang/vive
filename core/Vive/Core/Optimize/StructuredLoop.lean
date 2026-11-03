import Vive.Core.Reference.Machine
import Vive.Core.Optimize.StructuredLoop.Plan
import Vive.Core.Optimize.Loops.LapProof

namespace Vive.Core.StructuredLoop

open Reference Reference.Machine

/-- The native loop retests the actual current word on every entry and backedge. -/
theorem Loop.header_step (loop : Loop p) (seen : readArg slots (.reg loop.index) = .ok i)
    (bound : readArg slots loop.limit = .ok stop) :
    advance prog policy ⟨p,loop.head,slots⟩ stack mem =
      .ok (.next ⟨p,if i < stop then loop.first else loop.finish,slots⟩ stack mem) := by
  have effect : runOp policy slots mem (.cmp .lt (.reg loop.index) loop.limit) =
      .ok ⟨IR.Cmp.lt.eval i stop,slots,mem⟩ := by
    simp [runOp,seen,bound,bind,Except.bind,pure,Except.pure]
  by_cases inside : i < stop <;>
    simp [advance,loop.header,effect,IR.Cmp.eval,inside,bind,Except.bind,pure,Except.pure]

/-- Continue reaches the same header with every slot, continuation and byte intact. -/
theorem Loop.back_step (loop : Loop p) :
    advance prog policy ⟨p,loop.latch,slots⟩ stack mem =
      .ok (.next ⟨p,loop.head,slots⟩ stack mem) := by
  simp [advance,loop.back,bind,Except.bind,pure,Except.pure]

abbrev ShortTrip.Returns (trip : ShortTrip p) (policy : RunPolicy) (entry final : Slots) :=
  Loops.Runs p policy trip.head (trip.pcs ++ [trip.latch]) entry final

theorem ShortTrip.completed (trip : ShortTrip p) (walk : trip.Returns policy entry final)
    (seen : readArg entry (.reg trip.index) = .ok i) (bound : readArg entry trip.limit = .ok stop) :
    readArg final (.reg trip.index) = .ok (UInt64.ofNat (i.toNat+1)) ∧
    readArg final trip.limit = .ok stop := by
  have counter := trip.advances.follow walk seen
  have frame := walk.kept trip.stable
  refine ⟨by simpa [UInt64.ofNat_add] using counter,?_⟩
  simpa [trip.atBound,readArg,liveAt,frame] using bound

/-- If the first copy continued, the second copy reaches the limit exactly,
    including when the limit is the maximum word. -/
theorem ShortTrip.secondExit (i stop : UInt64) (active : i < stop)
    (short : (stop-i).toNat ≤ 2) (second : UInt64.ofNat (i.toNat+1) < stop) :
    UInt64.ofNat ((UInt64.ofNat (i.toNat+1)).toNat+1) = stop := by
  have lt := UInt64.lt_iff_toNat_lt.mp active
  have max : stop.toNat < 2^64 := stop.toNat_lt_size
  have first : i.toNat+1 < 2^64 := by omega
  rw [UInt64.lt_iff_toNat_lt,UInt64.toNat_ofNat_of_lt' first] at second
  rw [UInt64.toNat_sub_of_le stop i (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt))] at short
  rw [UInt64.toNat_ofNat_of_lt' first]
  have last : i.toNat+1+1 = stop.toNat := by omega
  simp [last]

/-- The jump after a completed second copy has the same outcome, slots and
    memory as running the original header on that actual state. -/
theorem ShortTrip.afterSecond (trip : ShortTrip p)
    (first : trip.Returns policy entry middle)
    (second : trip.Returns policy middle final)
    (seen : readArg entry (.reg trip.index) = .ok i) (bound : readArg entry trip.limit = .ok stop)
    (active : i < stop) (short : (stop-i).toNat ≤ 2)
    (again : UInt64.ofNat (i.toNat+1) < stop) :
    advance prog policy ⟨p,trip.head,final⟩ stack mem =
      .ok (.next ⟨p,trip.finish,final⟩ stack mem) := by
  obtain ⟨next,limit⟩ := trip.completed first seen bound
  obtain ⟨last,limit'⟩ := trip.completed second next limit
  rw [secondExit i stop active short again] at last
  simpa using trip.toLoop.header_step (prog := prog) (policy := policy) (stack := stack)
    (mem := mem) last limit'

end Vive.Core.StructuredLoop
