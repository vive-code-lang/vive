-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Model
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization
import Vive.Core.Reference.Library.Bytes.Order.Guard.Loop

namespace Vive.Core.Reference.Library.BytePool
open FrameOccupancy.Composition

def Entry.lo (e : Entry) := e.start.toNat
def Entry.hi (e : Entry) := e.lo+e.size.toNat
def Entry.within (e : Entry) (p : Pool) := e.hi≤p.bytes.size
def Entry.bytes (e : Entry) (p : Pool) := p.bytes.extract e.lo e.hi
def Entry.image (e : Entry) (p : Pool) : ByteView := ⟨.immutable (e.bytes p),0,e.size.toNat⟩
def Entry.slice (e : Entry) (p : Pool) := Value.slice (p.bytes.map Value.octet) e.lo e.hi

namespace Entry
variable {p : Pool} {e : Entry} (h : e.within p)
include h

theorem selected : p.spelling e=some (e.slice p) := if_pos h

theorem size_bytes : (e.bytes p).size=e.size.toNat := by
  unfold bytes within hi at *
  rw [Array.size_extract,Nat.min_eq_left h];omega

theorem shared : sharedOctets (e.slice p)=.ok (e.image p) := by
  let s := (p.bytes.map Value.octet).toSubarray e.lo e.hi
  have room : e.hi≤p.bytes.size := h
  have le : e.lo≤e.hi := Nat.le_add_right ..
  have bounds : s.array=p.bytes.map Value.octet ∧ s.start=e.lo ∧ s.stop=e.hi := by
    simp [s,Array.toSubarray,room,le]
  have typed : ∀ v ∈ s.array,Shaped [] .octet v := by
    rw [bounds.1];intro v hv
    obtain ⟨_,_,rfl⟩ := Array.mem_map.mp hv
    exact .octet
  obtain ⟨data,got,cells⟩ := sharedOctets_exact (v:=e.slice p) .slice typed
  change data.data.map Value.octet=IndexedBuffer.materialize s at cells
  rw [IndexedBuffer.materialize,bounds.1,bounds.2.1,bounds.2.2,←Array.map_extract] at cells
  have same : data.data=e.bytes p := by
    change data.data.map Value.octet=(e.bytes p).map Value.octet at cells
    refine Array.ext (by simpa using congrArg Array.size cells) ?_
    intro i hi hi'
    have seen := congrArg (fun xs => xs[i]?) cells
    simpa [hi,hi'] using seen
  have length : data.size=e.size.toNat := by change data.data.size=_;rw [same,size_bytes h]
  rw [same,length] at got
  exact got

theorem at_ (m : Memory) (i : Nat) (lt : i<e.size.toNat) :
    Bytes.byte m (e.image p) i=p.bytes[e.lo+i]! := by
  have seen : i<(e.bytes p).size := by rw [size_bytes h];exact lt
  have inside : e.lo+i<p.bytes.size := by unfold within hi at h;omega
  unfold Bytes.byte image
  simp only [Nat.zero_add]
  have region : ByteRegion.valid m.regions (.immutable (e.bytes p)) := True.intro
  rw [getElem!_pos m.regions _ region]
  change (⟨e.bytes p⟩ : ByteArray)[i]! = p.bytes[e.lo+i]!
  rw [getElem!_pos (⟨e.bytes p⟩ : ByteArray) i seen,getElem!_pos p.bytes (e.lo+i) inside]
  exact Array.getElem_extract seen

end Entry

end Vive.Core.Reference.Library.BytePool
