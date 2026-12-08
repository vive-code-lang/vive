-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Return
import Vive.Core.Reference.FrameOccupancy.Host
import Vive.Core.Reference.FrameOccupancy.Moving
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization

namespace Vive.Core.Reference.OctetLifetime
open FrameOccupancy.Composition (OctetSource)
variable {m n : Memory} {s : Slots} {src i : Nat} {v : ByteView} {data : ByteArray}

/-- The materialized bytes represent the initialized part of the
    source buffer, shared buffer reference, or slice. -/
def Contents (source : Value) (data : ByteArray) : Prop :=
  ∃ cells, OctetSource source cells ∧ data.data.map Value.octet = IndexedBuffer.materialize cells

private theorem fold {cells : List Value} (run : cells.foldlM pushOctet initial = .ok data) :
    (data.data.map Value.octet).toList = (initial.data.map Value.octet).toList ++ cells := by
  induction cells generalizing initial with
  | nil => cases run; simp
  | cons x xs ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,write,rest⟩ := Result.bind_ok run
    unfold pushOctet at write
    split at write <;> cases write
    simpa [ByteArray.push,List.append_assoc] using ih rest

private theorem copied {cells : Subarray Value}
    (run : cells.foldlM pushOctet (ByteArray.emptyWithCapacity cells.size) = .ok data) :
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

/-- Issuance retains exactly the live source's selected cells and leaves the
    region store unchanged. This holds even for an empty slice. -/
theorem issueShared (raw : runOp policy s m (.host (.shareBytes i src)) = .ok out) :
    ∃ value cells, ∃ bytes : ByteArray, liveAt s src = .ok value ∧
      FrameOccupancy.Composition.SharedSource value cells ∧
      bytes.data.map Value.octet = IndexedBuffer.materialize cells ∧
      out = ⟨true,s.set! i (some (.byteView ⟨.immutable bytes.data,0,bytes.size⟩)),m⟩ := by
  obtain ⟨value,view,live,made,rfl⟩ := FrameOccupancy.Composition.shared_issued raw
  unfold sharedOctets at made
  split at made <;> try contradiction
  all_goals
    simp only [pure_bind] at made
    obtain ⟨bytes,read,done⟩ := Result.bind_ok made
    cases done
    exact ⟨_,_,bytes,live,by constructor,copied read,rfl⟩

/-- A window into immutable storage stays valid in every region store. -/
theorem sharedWindow (region : v.region = .immutable payload) (valid : Interleaving.valid m v)
    (opened : v.window offset count = some child) :
    child.region = .immutable payload ∧ Interleaving.valid n child := by
  obtain ⟨same,_,limit⟩ := ByteView.window_within opened
  exact ⟨same.trans region,(valid_immutable (same.trans region)).mpr
    (Nat.le_trans limit ((valid_immutable region).mp valid))⟩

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
