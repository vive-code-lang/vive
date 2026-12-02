import Vive.Core.Optimize.CountedAccess
import Vive.Core.Optimize.Loops.LapProof
import Vive.Core.StoredWordBounds

namespace Vive.Core.CountedAccess
open Reference

def Loop.active (loop : Loop proc ranges) (s : Slots) := ∃ i n,
  readArg s (.reg loop.index) = .ok i ∧ readArg s loop.limit = .ok n ∧ i < n

/-- Completed original laps on the successful spine. Other outcomes transfer
    to their original checked continuations, outside this version. -/
inductive Laps (loop : Loop proc ranges) (policy : RunPolicy) (entry : Slots) :
    Nat → Slots → Prop where
  | start : Laps loop policy entry 0 entry
  | next : Laps loop policy entry j s → loop.active s →
      Loops.Runs proc policy loop.head loop.body s t → Laps loop policy entry (j+1) t

private theorem Laps.word {loop : Loop proc ranges} (laps : Laps loop policy entry j s)
    (advance : Loops.Advances proc slot loop.head loop.body stride)
    (start : readArg entry (.reg slot) = .ok base) :
    readArg s (.reg slot) = .ok (UInt64.ofNat (base.toNat + j * stride.toNat)) := by
  induction laps with
  | start => simpa using start
  | next _ _ ran ih =>
    have h := advance.follow ran ih
    simpa [Nat.succ_mul,← Nat.add_assoc,UInt64.ofNat_add] using h

private theorem Laps.kept {loop : Loop proc ranges} (laps : Laps loop policy entry j s)
    (stable : Loops.keeps proc slot loop.head loop.body = true) : s[slot]? = entry[slot]? := by
  induction laps with
  | start => rfl
  | next _ _ ran ih => exact (ran.kept stable).trans ih

private theorem Laps.limit (laps : Laps loop policy entry j s) : readArg s loop.limit = readArg entry loop.limit := by
  induction laps with
  | start => rfl
  | next _ _ ran ih => exact (ran.keptArg loop.trip.stable).trans ih

private theorem Laps.active_count {start stop : UInt64} (laps : Laps loop policy entry j s) (test : loop.active s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (begins : start.toNat ≤ stop.toNat) (within : j ≤ stop.toNat - start.toNat) :
    j < stop.toNat - start.toNat := by
  obtain ⟨i,n,atIndex,atLimit,less⟩ := test
  rw [laps.word loop.trip.advances control] at atIndex
  rw [laps.limit,limit] at atLimit
  cases atIndex
  cases atLimit
  have fits : start.toNat + j < UInt64.size := Nat.lt_of_le_of_lt (by omega) stop.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at less
  rw [show (1 : UInt64).toNat = 1 from rfl,Nat.mul_one,UInt64.toNat_ofNat_of_lt' fits] at less
  omega

private theorem Laps.count {start stop : UInt64} (laps : Laps loop policy entry j s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (begins : start.toNat ≤ stop.toNat) : j ≤ stop.toNat - start.toNat := by
  induction laps with
  | start => exact Nat.zero_le _
  | next prev active _ ih => exact prev.active_count active control limit begins ih

def Need.Satisfied (entry : Slots) (count : Nat) : Need → Prop
  | .extent view bytes => bytes ≤ Range.extent entry view
  | .cursor view slot stride => ∃ base, readArg entry (.reg slot) = .ok base ∧
      base.toNat ≤ Range.extent entry view ∧ count ≤ (Range.extent entry view - base.toNat) / stride

/-- The entire checked field fits after any completed laps and the actual
    prefix reaching this field. The proof uses instruction order from the CFG,
    including multi-byte fields, nonzero base offsets and coalesced exits. -/
theorem Field.on_visit (loop : Loop proc ranges) (field : Field proc ranges loop.head loop.body)
    (visited : Analysis.Visit (RawStep proc policy) init field.pc s)
    (laps : Laps loop policy entry j current) (test : loop.active current)
    (before : Loops.Runs proc policy field.pc (loop.body.take field.ordinal) current s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (active : start.toNat < stop.toNat) (guard : field.need.Satisfied entry (stop.toNat-start.toNat))
    (address : readArg s field.index = .ok offset) : offset.toNat + field.layout.bytes ≤ Range.extent s field.view := by
  have stable := before.kept (Loops.keeps_take field.atPC field.stable)
  rw [Range.extent_eq (stable.trans (laps.kept field.stable))]
  cases cover : field.coverage with
  | fixed cap known =>
    have bound := ranges.upper_on_visit visited known address
    simp [Field.need,cover,Need.Satisfied] at guard
    omega
  | strided slot atSlot stride phase lap prefixChange fits =>
    simp [Field.need,cover,Need.Satisfied] at guard
    obtain ⟨base,atEntry,room,span⟩ := guard
    have visited := laps.active_count test control limit (Nat.le_of_lt active)
      (laps.count control limit (Nat.le_of_lt active))
    have observed := prefixChange.follow before (laps.word lap atEntry)
    rw [atSlot,observed] at address
    cases address
    have enough := FixedGroups.field_fits j (stop.toNat-start.toNat) stride.toNat phase.toNat field.layout.bytes
      (Range.extent entry field.view - base.toNat) visited fits (FixedGroups.quotient_extent _ _ _ span)
    have word : UInt64.ofNat (base.toNat+j*stride.toNat+phase.toNat) =
        UInt64.ofNat (base.toNat+j*stride.toNat) + phase := by simp [UInt64.ofNat_add]
    rw [← word,UInt64.toNat_ofNat']
    have low := Nat.mod_le (base.toNat+j*stride.toNat+phase.toNat) UInt64.size
    change (base.toNat+j*stride.toNat+phase.toNat) % UInt64.size + field.layout.bytes ≤ _
    omega

theorem Field.in_bounds (loop : Loop proc ranges) (field : Field proc ranges loop.head loop.body)
    (reach : Reachable program policy root args initial proc field.pc s)
    (laps : Laps loop policy entry j current) (test : loop.active current)
    (before : Loops.Runs proc policy field.pc (loop.body.take field.ordinal) current s)
    (control : readArg entry (.reg loop.index) = .ok start) (limit : readArg entry loop.limit = .ok stop)
    (active : start.toNat < stop.toNat) (guard : field.need.Satisfied entry (stop.toNat-start.toNat))
    (address : readArg s field.index = .ok offset) : offset.toNat + field.layout.bytes ≤ Range.extent s field.view := by
  obtain ⟨_,h⟩ := reach.history
  exact Field.on_visit loop field h.toRaw laps test before control limit active guard address

end Vive.Core.CountedAccess
