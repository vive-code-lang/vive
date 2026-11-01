import Vive.Values.Reference.Machine
import Vive.Values.Optimize.StructuredLoop.Plan
import Vive.Values.FixedGroupBounds

namespace Vive.Values.StructuredLoop

open Reference Reference.Machine

/-- The native loop retests the actual current word on every entry and backedge. -/
theorem Loop.header_step (loop : Loop p) (seen : readArg slots (.reg loop.index) = .ok i)
    (bound : readArg slots loop.limit = .ok stop) :
    advance prog policy ⟨p,loop.head,slots⟩ stack mem =
      .ok (.next ⟨p,if i < stop then loop.head+1 else loop.finish,slots⟩ stack mem) := by
  have effect : runOp policy slots mem (.cmp .lt (.reg loop.index) loop.limit) =
      .ok ⟨IR.Cmp.lt.eval i stop,slots,mem⟩ := by
    simp [runOp,seen,bound,bind,Except.bind,pure,Except.pure]
  by_cases inside : i < stop <;>
    simp [advance,loop.header,effect,IR.Cmp.eval,inside,bind,Except.bind,pure,Except.pure]

/-- Continue reaches the same header with every slot, continuation and byte intact. -/
theorem Loop.back_step (loop : Loop p) :
    advance prog policy ⟨p,loop.finish-1,slots⟩ stack mem =
      .ok (.next ⟨p,loop.head,slots⟩ stack mem) := by
  simp [advance,loop.back,bind,Except.bind,pure,Except.pure]

/-- Source steps from the body until its next visit to the header.
    An exit in the middle of a lap never reaches either cloned backedge. -/
inductive ShortTrip.Returns (trip : ShortTrip p) (policy : RunPolicy) (final : Slots) :
    Nat → Slots → Prop where
  | back (after : trip.head < pc) (before : pc < trip.finish)
      (step : Range.RawStep p policy pc s trip.head final) : Returns trip policy final pc s
  | next (after : trip.head < pc) (before : pc < trip.finish)
      (inside : trip.head < dst ∧ dst < trip.finish) (step : Range.RawStep p policy pc s dst t)
      (tail : Returns trip policy final dst t) : Returns trip policy final pc s

private theorem ShortTrip.follow (trip : ShortTrip p) (walk : trip.Returns policy final pc s)
    (phaseAt : (trip.lap.phases[pc]?).join = some phase)
    (seen : readArg s (.reg trip.index) = .ok (UInt64.ofNat (base+phase))) :
    readArg final (.reg trip.index) = .ok (UInt64.ofNat (base+1)) ∧ final[trip.bound]? = s[trip.bound]? := by
  induction walk generalizing phase with
  | back after before step =>
    obtain ⟨next,read,ends⟩ := trip.lap.body_step after before phaseAt seen step (Or.inl rfl)
    simp only [if_pos rfl] at ends
    rw [ends,trip.unit] at read
    exact ⟨read,
      FixedGroups.stable_step trip.frame after before step (Or.inl rfl)⟩
  | next after before inside step _ ih =>
    obtain ⟨next,read,phase'⟩ := trip.lap.body_step after before phaseAt seen step (Or.inr inside)
    rw [if_neg (Nat.ne_of_gt inside.1)] at phase'
    obtain ⟨result,frame⟩ := ih phase' read
    exact ⟨result,frame.trans (FixedGroups.stable_step trip.frame after before step (Or.inr inside))⟩

/-- A completed copy advances the actual source counter and preserves the
    value against which both copies were admitted. -/
theorem ShortTrip.completed (trip : ShortTrip p) (walk : trip.Returns policy final (trip.head+1) s)
    (seen : readArg s (.reg trip.index) = .ok i) (bound : readArg s trip.limit = .ok stop) :
    readArg final (.reg trip.index) = .ok (UInt64.ofNat (i.toNat+1)) ∧
    readArg final trip.limit = .ok stop := by
  obtain ⟨counter,frame⟩ := trip.follow (base := i.toNat) walk trip.lap.first (by simpa using seen)
  refine ⟨counter,?_⟩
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
    (first : trip.Returns policy middle (trip.head+1) entry)
    (second : trip.Returns policy final (trip.head+1) middle)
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

end Vive.Values.StructuredLoop
