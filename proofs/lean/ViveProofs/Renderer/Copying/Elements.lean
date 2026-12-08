-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Bytes
import Vive.C.Objects.Copy
import Vive.Core.Reference.ObjectCodec.Memory
import Vive.Core.Reference.ObjectCodec.Plain

/-! On fitted, disjoint ranges the parsed copy helper agrees with
ordered element stores. These facts cover bytes and the checked operations
at a reached index. Selection of the loop, slot lifetimes, pointer validity
and control flow are separate obligations. Overlap, insufficient extent or
a non-plain element requires the original checked path. -/
namespace ViveProofs.Renderer.Copying
open Vive.Core Reference ObjectCodec
open Vive.C.Objects (memcpy memcpy_in memcpy_out)
open Interleaving.Objects (scale)

variable {s : ObjectShape} {input output : ByteArray} {src dst k : Nat}

/-- The destination bytes after copying the first k elements. -/
def takeElements (s : ObjectShape) (input output : ByteArray) (src dst k : Nat) :=
  memcpy input output src dst (k*s.layout.size)

theorem take_zero : takeElements s input output src dst 0 = output := by
  apply bytesEqual
  intro i
  exact memcpy_out (by simp)

theorem prefix_update (ok : aligned s) (plain : s.bytePlain)
    (source : src+(k+1)*s.layout.size ≤ input.size)
    (target : dst+(k+1)*s.layout.size ≤ output.size)
    (value : Image Pattern (fetch input) s (src+k*s.layout.size) item) :
    Update Pattern s (dst+k*s.layout.size) item
      (takeElements s input output src dst k) (takeElements s input output src dst (k+1)) := by
  simp only [takeElements,Nat.succ_mul] at source target ⊢
  constructor
  · apply value.move ok
    intro i hit b old
    have := hit.inside
    simp only [fetch,Nat.add_assoc] at old ⊢
    rw [memcpy_in (by omega) (by omega) (by omega),old]
  · intro i miss
    by_cases earlier : dst ≤ i ∧ i < dst+k*s.layout.size
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le earlier.1
      rw [memcpy_in (by omega) (by omega) (by omega),memcpy_in (by omega) (by omega) (by omega)]
    have outside : ¬(dst+k*s.layout.size ≤ i ∧ i < dst+k*s.layout.size+s.layout.size) :=
      fun h => miss (plain_member ok plain h.1 h.2)
    rw [memcpy_out (by omega),memcpy_out earlier]

/-- The entire prefix agrees with the ordered fold of Reference
    stores at offsets 0, size, 2 * size, ... from the destination. -/
theorem ordered_elements (ok : aligned s) (plain : s.bytePlain)
    (source : src+count*s.layout.size ≤ input.size)
    (target : dst+count*s.layout.size ≤ output.size)
    (values : Image Pattern (fetch input) (.array count s) src (.record xs)) :
    takeElements s input output src dst count = encodeParts output dst (parts (.array count s)) xs := by
  let row := ObjectShape.array count s
  have shape : aligned row := by simpa [row,aligned] using ok
  have unrestricted : row.bytePlain := by simpa [row,ObjectShape.bytePlain] using plain
  have width : row.layout.size = count*s.layout.size := by simp [row,ObjectShape.layout]
  have updated := prefix_update (input := input) (output := output) (src := src) (dst := dst)
    (k := 0) (item := .record xs) shape unrestricted
    (by simpa [width] using source) (by simpa [width] using target) (by simpa using values)
  simp only [take_zero,Nat.zero_mul,Nat.add_zero] at updated
  have wrote := (encode_iff shape (values.forget 0) (by simpa [width] using target)).mpr updated
  cases values with
  | fields many len _ =>
    rw [encode_parts many len] at wrote
    simpa [takeElements,width] using wrote.symm

/-- The ordered stores of one stable, uniformly encoded value implement
    memset on the fitted destination range. Uniformity concerns every byte
    of the initialized object. The repeated array exists only in the proof. -/
theorem ordered_fill {byte : UInt8} (ok : aligned s) (plain : s.bytePlain)
    (value : Image Pattern (fetch input) s src item)
    (uniform : ∀ j < s.layout.size, input.data[src+j]? = some byte)
    (target : dst+count*s.layout.size ≤ output.size) :
    (encodeParts output dst (parts (.array count s)) (List.replicate count item)).data[i]? =
      if Inside (count*s.layout.size) dst i then some byte else output.data[i]? := by
  let repeated : ByteArray := ⟨Array.replicate (count*s.layout.size) byte⟩
  have room : repeated.size = count*s.layout.size := by simp [repeated,ByteArray.size]
  have at_ (j : Nat) (lt : j < count*s.layout.size) : repeated.data[j]? = some byte := by
    simp [repeated,lt]
  have image : Image Pattern (fetch repeated) (.array count s) 0 (.record (List.replicate count item)) := by
    refine .fields rfl (by simp [parts]) ?_
    intro t pos v pair
    obtain ⟨slot,cell⟩ := List.of_mem_zip pair
    obtain ⟨k,inside,eq⟩ := List.mem_map.mp slot
    cases eq
    rw [(List.mem_replicate.mp cell).2, Nat.zero_add]
    apply value.move ok
    intro j hit b old
    have low := hit.inside
    have limit := Nat.mul_le_mul_right s.layout.size (show k+1 ≤ count from List.mem_range.mp inside)
    rw [Nat.succ_mul] at limit
    exact (at_ _ (by omega)).trans ((uniform j (by omega)).symm.trans old)
  rw [←ordered_elements ok plain (by simp [room]) target image, takeElements]
  split
  · rename_i hit
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hit.1
    unfold Inside at hit
    rw [memcpy_in (by omega) (by omega) (by omega),Nat.zero_add,at_ j (by omega)]
  · exact memcpy_out (by assumption)

/-- A view supplies its own values by decoding the source bytes. -/
theorem ordered_reads (ok : aligned s) (plain : s.bytePlain)
    (source : src+count*s.layout.size ≤ input.size)
    (target : dst+count*s.layout.size ≤ output.size) :
    ∃ xs, decodeParts input src (parts (.array count s)) = some xs ∧
      takeElements s input output src dst count = encodeParts output dst (parts (.array count s)) xs := by
  let row := ObjectShape.array count s
  have shape : aligned row := by simpa [row,aligned] using ok
  have fit : src+row.layout.size ≤ input.size := by simpa [row,ObjectShape.layout] using source
  have ready := plain_read shape (by simpa [row,ObjectShape.bytePlain] using plain) fit
  have many : composite row := rfl
  rw [decode_parts many,Option.isSome_map'] at ready
  obtain ⟨xs,read⟩ := Option.isSome_iff_exists.mp ready
  have stored : Stored input row src (.record xs) := representation shape fit (by rw [decode_parts many,read]; rfl)
  exact ⟨xs,read,ordered_elements ok plain source target stored.raw⟩

/-- At each index, the real checked store advances the prefix by exactly one
    element. A slice supplies the pattern of its selected initialized value. -/
theorem store_step (ok : aligned s) (plain : s.bytePlain) (index : readArg slots idx = .ok i)
    (view : readByteView slots d = .ok v) (backing : Interleaving.valid m (scale v s.layout.size))
    (inside : i.toNat < v.length) (external : v.external) (position : address s v i.toNat = dst+k*s.layout.size)
    (before : m.regions[v.region]! = takeElements s input output src dst k)
    (source : src+(k+1)*s.layout.size ≤ input.size)
    (get : liveAt slots tmp = .ok item)
    (value : Image Pattern (fetch input) s (src+k*s.layout.size) item) :
    runOp policy slots m (.object (.write d idx tmp s)) =
      .ok ⟨true,slots,{m with regions := v.region.set m.regions (takeElements s input output src dst (k+1))}⟩ := by
  have fit := room backing inside
  rw [position,before] at fit
  have target : dst+(k+1)*s.layout.size ≤ output.size := by
    simpa [takeElements,Nat.succ_mul,Nat.add_assoc] using fit
  apply (writing ok backing view index get (value.forget 0)).mpr
  rw [Writing,if_pos (And.intro inside external),position,before]
  exact ⟨_,prefix_update ok plain source target value,rfl⟩

/-- A view reads the same element even when the previous destination writes
    are in the same allocation, provided they have left this interval intact. -/
theorem view_step (ok : aligned s) (plain : s.bytePlain) (index : readArg slots idx = .ok i)
    (view : readByteView slots a = .ok v) (backing : Interleaving.valid m (scale v s.layout.size))
    (inside : i.toNat < v.length)
    (same : ∀ j < s.layout.size, (m.regions[v.region]!).data[address s v i.toNat+j]? =
      input.data[src+k*s.layout.size+j]?) :
    ∃ item, runOp policy slots m (.object (.read tmp a idx s)) = .ok ⟨true,slots.set! tmp (some item),m⟩ ∧
      Stored input s (src+k*s.layout.size) item := by
  have fit := room backing inside
  obtain ⟨item,decoded⟩ := Option.isSome_iff_exists.mp (plain_read ok plain fit)
  have stored := representation ok fit decoded
  refine ⟨item,(reading ok backing view index).mpr (.inl ⟨item,⟨inside,stored⟩,rfl⟩),stored.move ok ?_⟩
  intro j hit b h
  have := hit.inside
  exact (same j (by omega)).symm.trans h

theorem source_stable (sep : Disjoint (count*s.layout.size) src dst) (hit : k < count)
    (lane : j < s.layout.size) :
    (takeElements s input input src dst k).data[src+k*s.layout.size+j]? = input.data[src+k*s.layout.size+j]? := by
  have bound := Nat.mul_le_mul_right s.layout.size (show k+1 ≤ count from hit)
  rw [Nat.succ_mul] at bound
  unfold Disjoint at sep
  exact memcpy_out (by omega)

/-- A Reference slice holds logical values. To use store_step, supply
    initialized storage with the low-bit pattern of each selected value.
    A slot's declared type alone does not establish this premise. -/
theorem slice_step (index : readArg slots idx = .ok i)
    (slice : liveAt slots a = .ok (.slice cells lo hi))
    (inside : i.toNat < (cells.toSubarray lo hi).size) (home : ref_ < slots.size) :
    let item := (cells.toSubarray lo hi)[i.toNat]
    let held := slots.set! ref_ (some (.reference item))
    runOp policy slots m (.borrowCell ref_ a idx) = .ok ⟨true,held,m⟩ ∧
    runOp policy held m (.scalar tmp (.project ref_ ⟨true,[]⟩)) = .ok ⟨true,held.set! tmp (some item),m⟩ := by
  let v := (cells.toSubarray lo hi)[i.toNat]
  constructor
  · simp [runOp,index,slice,bind,Except.bind,pure,Except.pure,getElem?_pos (cells.toSubarray lo hi) i.toNat inside,v]
  have at_ : liveAt (slots.set! ref_ (some (.reference v))) ref_ = .ok (.reference v) := by
    simp [liveAt,Array.set!_eq_setIfInBounds,home]
  simp only [v] at at_
  simp only [runOp,scalarResult,readPlace,readRoot,at_,readFields,bind,Except.bind,pure,Except.pure,
    if_true,List.reverse_nil,List.foldlM_nil]

/-- At every byte of the destination allocation, the parsed runtime
    vv_copy_disjoint helper advances the prefix to count elements.
    Source and destination may occupy different allocations. -/
theorem linked_elements (parsed : Vive.C.Copying.Checked header)
    (fits : count*s.layout.size ≤ maxSize)
    (source : src+count*s.layout.size ≤ input.size)
    (target : dst+count*s.layout.size ≤ output.size)
    (sep : Disjoint (count*s.layout.size) from_ (base+dst))
    (heap : Nat → UInt8)
    (loaded : ∀ j < count*s.layout.size, input.data[src+j]? = some (heap (from_+j)))
    (initial : ∀ j < output.size, output.data[j]? = some (heap (base+j)))
    (at_ : i < output.size) :
    (Vive.C.Copying.read header).map (fun h => h.bytes maxSize (count*s.layout.size) from_ (base+dst) heap (base+i)) =
      (takeElements s input output src dst count).data[i]? := by
  have outcome := congrArg (Option.map (fun h => h (base+i))) (bytes parsed fits sep heap)
  simp only [Option.map_map,Function.comp_def,Option.map_some'] at outcome
  rw [outcome]
  unfold copied takeElements
  by_cases hit : dst ≤ i ∧ i < dst+count*s.layout.size
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hit.1
    rw [if_pos (by unfold Inside; omega),
      memcpy_in (by omega) (by omega) (Nat.lt_of_lt_of_le hit.2 target), loaded j (by omega)]
    rw [show base + (dst+j) - (base+dst) = j by omega]
  · rw [if_neg (by unfold Inside; omega),memcpy_out hit,initial _ at_]

end ViveProofs.Renderer.Copying
