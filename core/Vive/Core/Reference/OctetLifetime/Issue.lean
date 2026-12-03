-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Return
import Vive.Core.Reference.FrameOccupancy.Moving
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization

namespace Vive.Core.Reference.OctetLifetime
open FrameOccupancy.Composition (OctetSource)
variable {m n : Memory} {s : Slots} {src i : Nat} {v : ByteView} {data : ByteArray}

/-- The materialized bytes represent the initialized part of the
    source buffer, shared buffer reference, or slice. -/
def Contents (source : Value) (data : ByteArray) : Prop :=
  ∃ cells, OctetSource source cells ∧ data.data.map Value.octet = IndexedBuffer.materialize cells

private def push (xs : ByteArray) (cell : Value) : Result ByteArray := do
  let .octet x := cell | throw "reference: expected octet"
  return xs.push x

private theorem fold {cells : List Value} (run : cells.foldlM push initial = .ok data) :
    (data.data.map Value.octet).toList = (initial.data.map Value.octet).toList ++ cells := by
  induction cells generalizing initial with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,write,rest⟩ := Result.bind_ok run
    unfold push at write
    split at write <;> cases write
    simpa [ByteArray.push,List.append_assoc] using ih rest

private theorem copied {cells : Subarray Value}
    (run : cells.foldlM push (ByteArray.emptyWithCapacity cells.size) = .ok data) :
    data.data.map Value.octet = IndexedBuffer.materialize cells := by
  unfold Subarray.foldlM at run
  rw [Array.foldlM_start_stop,←Array.foldlM_toList] at run
  exact Array.toList_inj.mp (by simpa [IndexedBuffer.materialize,ByteArray.emptyWithCapacity] using fold run)

/-- The successful operation witnesses both the source and the
    fresh, whole-region descriptor, independent of the input typing. -/
theorem lent (raw : lendOctets s m src = .ok (v,n)) :
    ∃ value data, liveAt s src = .ok value ∧ Contents value data ∧ v = ⟨m.regions.size,0,data.size⟩ ∧
      n = {m with regions := m.regions.push data} := by
  obtain ⟨value,read,rest⟩ := Result.bind_ok raw
  dsimp only at rest
  split at rest <;> try contradiction
  all_goals
    simp only [pure_bind] at rest
    obtain ⟨data,plain,done⟩ := Result.bind_ok rest
    cases done
    refine ⟨_,data,read,?_,rfl,rfl⟩
  · exact ⟨_,.buffer,copied plain⟩
  · exact ⟨_,.shared,copied plain⟩
  · exact ⟨_,.slice,copied plain⟩

theorem issue (raw : runOp policy s m (.lendOctets i src) = .ok out) :
    ∃ value data, s[src]! = some value ∧ Contents value data ∧
      out = ⟨true,s.set! i (some (.byteView ⟨m.regions.size,0,data.size⟩)),{m with regions := m.regions.push data}⟩ := by
  obtain ⟨⟨_,_⟩,loan,done⟩ := Result.bind_ok raw
  cases done
  obtain ⟨v,data,read,cells,rfl,rfl⟩ := lent loan
  exact ⟨v,data,FrameOccupancy.Composition.source_slot read,cells,rfl⟩

/-- The restored buffer has the exact original capacity and length,
    with the contents read at the point of retirement. -/
theorem Restoration.edited {initial : ByteArray} (before : Contents value initial)
    (sameLength : data.size = initial.size) (edit : Restoration data true value output) :
    ∃ cap cells, value = .buffer cap cells ∧ cells.size = data.size ∧
      output = .buffer cap (data.data.map Value.octet) := by
  cases edit
  obtain ⟨_,source,bytes⟩ := before
  cases source
  have eq := congrArg Array.size bytes
  simp [IndexedBuffer.materialize,Array.toSubarray] at eq
  exact ⟨_,_,rfl,eq.symm.trans sameLength.symm,rfl⟩

end Vive.Core.Reference.OctetLifetime
