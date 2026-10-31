import Vive.Values.Optimize.CountedAccess
import Vive.Values.FixedGroupBounds
import Vive.Values.StoredWordBounds

namespace Vive.Values.CountedAccess
open Reference FixedGroups

private def Aligned (lap : Lap proc head finish slot) (base j pc : Nat) (s : Slots) : Prop :=
  ∃ phase, (if pc = head then some 0 else (lap.phases[pc]?).join) = some phase ∧
    readArg s (.reg slot) = .ok (UInt64.ofNat (base + j*lap.stride + phase))

private theorem at_header (lap : Lap proc head finish slot) :
    Aligned lap base j head s ↔ readArg s (.reg slot) = .ok (UInt64.ofNat (base+j*lap.stride)) := by
  simp [Aligned]

private theorem at_first (lap : Lap proc head finish slot) :
    Aligned lap base j (head+1) s ↔ readArg s (.reg slot) = .ok (UInt64.ofNat (base+j*lap.stride)) := by
  unfold Aligned
  rw [if_neg (show head+1 ≠ head by omega),lap.first]
  simp

private theorem body_aligned (lap : Lap proc head finish slot) (after : head < pc) (before : pc < finish)
    (aligned : Aligned lap base j pc s) (raw : Range.RawStep proc policy pc s dst t)
    (continues : dst = head ∨ head < dst ∧ dst < finish) :
    Aligned lap base (if dst = head then j+1 else j) dst t := by
  obtain ⟨phase,atPC,read⟩ := aligned
  rw [if_neg (Nat.ne_of_gt after)] at atPC
  obtain ⟨next,updated,atDst⟩ := lap.body_step after before atPC read raw continues
  by_cases back : dst = head
  · subst dst
    have stride : next = lap.stride := by simpa using atDst
    rw [stride] at updated
    simp only [if_pos rfl,at_header]
    simpa [Nat.add_mul,Nat.add_assoc] using updated
  · simp only [if_neg back] at atDst ⊢
    exact ⟨next,by simpa [back] using atDst,updated⟩

private theorem header_frame (loop : Loop proc ranges)
    (raw : Range.RawStep proc policy loop.head s dst t) : t = s := by
  cases raw with
  | jump hit => rw [loop.header] at hit <;> cases hit
  | windowRefused hit => rw [loop.header] at hit <;> cases hit
  | call hit _ _ => rw [loop.header] at hit <;> cases hit
  | op hit ran => rw [loop.header] at hit; cases hit; exact (Range.cmp_values ran).1

private theorem unchanged (loop : Loop proc ranges) (frame : stable proc loop.head loop.finish slot = true)
    (walk : Walk proc policy loop.head loop.finish entry pc s) : s[slot]? = entry[slot]? := by
  induction walk with
  | start => rfl
  | @next pc s dst t prior raw inLoop ih =>
    rcases prior.region with atHead | ⟨after,before⟩
    · subst pc
      rw [header_frame loop raw,ih]
    · exact (stable_step frame after before raw inLoop).trans ih

private theorem bound_read (loop : Loop proc ranges) (walk : Walk proc policy loop.head loop.finish entry pc s) :
    readArg s loop.bound = readArg entry loop.bound := by
  cases h : loop.bound with
  | lit => rfl
  | reg slot =>
    have frame : stable proc loop.head loop.finish slot = true := by simpa [h,stableArg] using loop.boundFrame
    simp [readArg,liveAt,unchanged loop frame walk]

/-- The nth visit preserves the actual starting cursor, including nonzero
    starts. Every step uses a checked source edge, even a refused operation. -/
private theorem visits (loop : Loop proc ranges) (lap : Lap proc loop.head loop.finish slot)
    (walk : Walk proc policy loop.head loop.finish entry pc s)
    (control : readArg entry (.reg loop.control) = .ok start) (limit : readArg entry loop.bound = .ok stop)
    (index : readArg entry (.reg slot) = .ok base) (active : start.toNat < stop.toNat) :
    ∃ j, j ≤ stop.toNat - start.toNat ∧ (pc ≠ loop.head → j < stop.toNat - start.toNat) ∧
      Aligned loop.counter start.toNat j pc s ∧ Aligned lap base.toNat j pc s := by
  induction walk with
  | start =>
    exact ⟨0,Nat.zero_le _,fun h => False.elim (h rfl),by simpa [at_header] using control,by simpa [at_header] using index⟩
  | @next pc s dst t prior raw inLoop ih =>
    obtain ⟨j,within,entered,countAt,indexAt⟩ := ih
    rcases prior.region with atHead | ⟨after,before⟩
    · subst pc
      have atLimit := (bound_read loop prior).trans limit
      have outside := loop.exitAfter
      obtain ⟨rfl,rfl,less⟩ := header_step loop.header ((at_header _).mp countAt) atLimit raw
        (by rcases inLoop with h | h <;> omega) (Nat.lt_of_lt_of_le loop.nonempty outside)
      have fit : start.toNat+j < UInt64.size := Nat.lt_of_le_of_lt (by omega) stop.toNat_lt
      rw [loop.unit,Nat.mul_one,UInt64.toNat_ofNat_of_lt' fit] at less
      exact ⟨j,within,fun _ => by omega,(at_first _).mpr ((at_header _).mp countAt),
        (at_first _).mpr ((at_header _).mp indexAt)⟩
    · have inside := entered (Nat.ne_of_gt after)
      refine ⟨if dst = loop.head then j+1 else j,?_,?_,body_aligned loop.counter after before countAt raw inLoop,
        body_aligned lap after before indexAt raw inLoop⟩
      · split <;> omega
      · intro away; simpa [away] using inside

/-- The two checks emitted before a strided loop subtract only after the base
    fits and divide only by a positive checked stride. -/
def Need.Satisfied (entry : Slots) (count : Nat) : Need → Prop
  | .extent view bytes => bytes ≤ Range.extent entry view
  | .cursor view slot stride => ∃ base, readArg entry (.reg slot) = .ok base ∧
      base.toNat ≤ Range.extent entry view ∧ count ≤ (Range.extent entry view - base.toNat) / stride

/-- On the version selected by the entry guard, every selected field's complete
    byte extent fits at its source instruction. This also covers multi-byte
    fields and nonzero base offsets. -/
theorem Field.in_bounds (loop : Loop proc ranges) (field : Field proc ranges loop.head loop.finish)
    (reach : Reachable program policy root args initial proc field.pc s)
    (walk : Walk proc policy loop.head loop.finish entry field.pc s) (after : loop.head < field.pc)
    (control : readArg entry (.reg loop.control) = .ok start) (limit : readArg entry loop.bound = .ok stop)
    (active : start.toNat < stop.toNat) (guard : field.need.Satisfied entry (stop.toNat-start.toNat))
    (address : readArg s field.index = .ok offset) : offset.toNat + field.layout.bytes ≤ Range.extent s field.view := by
  have same := Range.extent_eq (unchanged loop field.stable walk)
  rw [same]
  cases cover : field.coverage with
  | fixed cap known =>
    have bound := ranges.upper_bound reach known address
    change (Field.need field).Satisfied _ _ at guard
    simp [Field.need,cover,Need.Satisfied] at guard
    omega
  | strided slot atSlot lap phase atPC fits =>
    simp [Field.need,cover,Need.Satisfied] at guard
    obtain ⟨base,atEntry,room,span⟩ := guard
    obtain ⟨j,_,entered,_,whereAt⟩ := visits loop lap walk control limit atEntry active
    obtain ⟨phase',observed,read⟩ := whereAt
    rw [if_neg (Nat.ne_of_gt after),atPC] at observed
    cases observed
    rw [atSlot,read] at address
    cases address
    have enough := field_fits j (stop.toNat-start.toNat) lap.stride phase field.layout.bytes
      (Range.extent entry field.view - base.toNat) (entered (Nat.ne_of_gt after)) fits (quotient_extent _ _ _ span)
    have low := Nat.mod_le (base.toNat+j*lap.stride+phase) UInt64.size
    rw [UInt64.toNat_ofNat']
    change (base.toNat+j*lap.stride+phase) % UInt64.size + field.layout.bytes ≤ Range.extent entry field.view
    omega

end Vive.Values.CountedAccess
