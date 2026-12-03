-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Body
import Vive.Core.Reference.ObjectCodec.Unique

namespace Vive.Core.Native.ObjectC
open Vive.C.Objects Reference Reference.ObjectCodec
open Interleaving.Objects (MemberByte)
variable {s : ObjectShape} {from_ to_ : Nat} {src dst : ByteArray}

/-- Every scalar memcpy or test acts within the object's footprint. -/
theorem footprint {s : ObjectShape} (ok : aligned s) (call : a ∈ schedule s base) :
    base ≤ a.offset ∧ a.offset + a.atom.width ≤ base+s.layout.size := by
  by_cases agg : composite s
  · obtain ⟨c,k,part,step⟩ := (nested agg).mp call
    have end_ := ((geometry ok).2.part part).2
    have limits := footprint (aligned_part ok part) step
    omega
  · cases s with
    | scalar =>
      simp only [single, List.mem_singleton] at call
      subst a
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | array | product => contradiction
termination_by sizeOf s
decreasing_by exact smaller part

/-- A memberwise copy touches exactly the scalar bytes, including
    across nested arrays and structures with trailing padding. -/
theorem coverage {s : ObjectShape} (ok : aligned s) : covered (schedule s off) base pos ↔ MemberByte pos s (base+off) := by
  by_cases agg : composite s
  · constructor
    · rintro ⟨a,call,hit⟩
      obtain ⟨c,k,part,step⟩ := (nested agg).mp call
      have mark := (coverage (aligned_part ok part)).mp ⟨a,step,hit⟩
      exact member ok part (by simpa [Nat.add_assoc] using mark)
    · intro mark
      obtain ⟨c,k,part,hit⟩ := member_part mark agg
      rw [Nat.add_assoc] at hit
      obtain ⟨a,step,loc⟩ := (coverage (aligned_part ok part)).mpr hit
      exact ⟨a,(nested agg).mpr ⟨c,k,part,step⟩,loc⟩
  · cases s with
    | scalar t =>
      rw [single]
      constructor
      · rintro ⟨a,call,lo,hi⟩
        cases List.mem_singleton.mp call
        exact .scalar lo hi
      · exact fun h => ⟨_,.head _,h.inside⟩
    | array | product => contradiction
termination_by sizeOf s
decreasing_by all_goals exact smaller part

theorem moved (ok : aligned s) (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (hit : MemberByte i s 0) : ((block s).copy src dst from_ to_).data[to_+i]? = src.data[from_+i]? := by
  have range := hit.inside
  exact transfers_in ((coverage ok).mpr (shiftMember hit to_)) (by omega) (by omega)

theorem update (ok : aligned s) (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (source : Image kind (fetch src) s from_ v) :
    Update kind s to_ v dst ((block s).copy src dst from_ to_) := by
  constructor
  · exact source.move ok (fun _ hit _ prev => (moved ok input output hit).trans prev)
  · exact fun _ miss => transfers_out (fun touched => miss ((coverage ok).mp touched))

/-- Executing the C member stores produces the same entire allocation
    as writing the logical value through the typed reference operation. -/
theorem copied (ok : aligned s) (input : from_+s.layout.size ≤ src.size) (output : to_+s.layout.size ≤ dst.size)
    (source : Image Pattern (fetch src) s from_ v) :
    (block s).copy src dst from_ to_ = writeObject s dst to_ v :=
  ((encode_iff ok (source.forget 0) output).mpr (update ok input output source)).symm

end Vive.Core.Native.ObjectC
