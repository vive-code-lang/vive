-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Layout
import Vive.Core.Reference.Loans

/-! Extracting a homogeneous scalar slice preserves its exact ordered
    contents, including an empty interval and a nonzero starting index. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

private theorem collect {step : β → α → Result β} {project : β → Array α} (xs : List α) (s : β)
    (ok : ∀ x ∈ xs, ∀ s, ∃ t, step s x = .ok t ∧ project t = (project s).push x) :
    ∃ t, xs.foldlM step s = .ok t ∧ (project t).toList = (project s).toList ++ xs := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨m,appended,write⟩ := ok x (by simp) s
    obtain ⟨t,last,eq⟩ := ih m (fun y hit => ok y (by simp [hit]))
    exact ⟨t,by rw [List.foldlM_cons,appended]; exact last,by simp [eq,write,List.append_assoc]⟩

private theorem materialized {xs : Subarray Value} {step : β → Value → Result β} {project : β → Array Value}
    (empty_ : project s = #[])
    (ok : ∀ x ∈ xs.array, ∀ s, ∃ t, step s x = .ok t ∧ project t = (project s).push x) :
    ∃ t, xs.foldlM step s = .ok t ∧ project t = IndexedBuffer.materialize xs := by
  unfold Subarray.foldlM IndexedBuffer.materialize
  rw [Array.foldlM_start_stop,← Array.foldlM_toList]
  obtain ⟨t,ran,eq⟩ := collect (project := project) (step := step) (xs.array.extract xs.start xs.stop).toList s (by
    intro item hit
    obtain ⟨i,h,rfl⟩ := Array.mem_extract_iff_getElem.mp (Array.mem_toList_iff.mp hit)
    exact ok _ (Array.getElem_mem _))
  exact ⟨t,ran,Array.toList_inj.mp (by simpa [empty_] using eq)⟩

private theorem packed (cells : Subarray Value) (typed : ∀ item ∈ cells.array, Shaped rs .octet item) :
    ∃ data : ByteArray, cells.foldlM pushOctet (ByteArray.emptyWithCapacity cells.size) = .ok data ∧
      data.data.map Value.octet = IndexedBuffer.materialize cells :=
  materialized (xs := cells) (s := ByteArray.emptyWithCapacity cells.size)
    (project := fun xs : ByteArray => xs.data.map Value.octet) (step := pushOctet) rfl (by
      intro item h xs
      cases typed item h with
      | octet => exact ⟨_,rfl,by simp [ByteArray.push]⟩)

/-- The object codec of a typed octet buffer represents every initialized element. -/
theorem octetBuffer_exact (read : liveAt slots i = .ok (.buffer cap xs))
    (typed : ∀ item ∈ xs, Shaped rs .octet item) :
    ∃ data : ByteArray, lendElements slots m i (.buffer (.scalar .octet)) .octet =
      .ok (⟨m.regions.size,0,data.size⟩,{m with regions := m.regions.push data}) ∧ data.data.map Value.octet = xs := by
  obtain ⟨bs,_,same⟩ := packed (rs := rs) xs.toSubarray (by simpa [Array.toSubarray] using typed)
  have eq : bs.data.map Value.octet = xs := by simpa [IndexedBuffer.materialize,Array.toSubarray] using same
  exact ⟨bs,ElementLoan.lendOctetBuffer bs (eq.symm ▸ read),eq⟩

inductive SharedSource : Value → Subarray Value → Prop where
  | cursor : SharedSource (.compact cap c) c.pending.toArray.toSubarray
  | cursorRef : SharedSource (.reference (.compact cap c)) c.pending.toArray.toSubarray
  | ownedArray : SharedSource (.record fields) fields.toArray.toSubarray
  | ownedBuffer : SharedSource (.buffer cap values) values.toSubarray
  | array : SharedSource (.reference (.record fields)) fields.toArray.toSubarray
  | buffer : SharedSource (.reference (.buffer cap values)) values.toSubarray
  | slice : SharedSource (.slice values first stop) (values.toSubarray first stop)

/-- The reader and the shared storage relation select the same subarray. -/
theorem SharedSource.elements_iff {v : Value} {failure : String} :
    v.elements failure = .ok cells ↔ SharedSource v cells := by
  constructor
  · intro h
    cases v <;> try { cases h <;> constructor }
    case reference v => cases v <;> cases h <;> constructor
  · intro h; cases h <;> rfl

/-- A read-only projection carries precisely the selected octets. -/
theorem sharedOctets_exact (source : SharedSource v cells)
    (typed : ∀ item ∈ cells.array, Shaped rs .octet item) :
    ∃ data : ByteArray, sharedOctets v = .ok ⟨.immutable data,0,data.size⟩ ∧
      data.data.map Value.octet = IndexedBuffer.materialize cells := by
  obtain ⟨data,ran,eq⟩ := packed cells typed
  refine ⟨data,?_,eq⟩
  rw [sharedOctets,SharedSource.elements_iff.mpr source]
  simp only [bind,Except.bind,pure,Except.pure,ran]

end Vive.Core.Reference.FrameOccupancy.Composition
