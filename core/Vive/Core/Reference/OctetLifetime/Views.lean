-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Machine

namespace Vive.Core.Reference.OctetLifetime
open Interleaving (valid)
variable {p : Checked} {q : CheckedProc} {f : Machine.Frame} {m n : Memory} {i j : Nat}

def elementWidth (q : CheckedProc) (i : Nat) :=
  (elements? q i).elim 1 (fun a => (a.1.element a.2).layout.size)

private theorem physical_length (q : CheckedProc) (i : Nat) (v : ByteView) :
    (physical q i v).length = v.length * elementWidth q i := by
  cases h : elements? q i <;> simp [physical,elementWidth,h]

/-- Each actual view prepared from the same loan shares one region
    and is bounded by the materialized source interval. -/
theorem Session.prepared (session : Session p post base f ks m) (member : i ∈ active f.proc f.pc)
    (prep : prepareCall f.slots ids ws = .ok (some (actual,parents)))
    (units : ∀ w ∈ ws, w.position = j → w.stride ≤ elementWidth f.proc i)
    (formal : ids[j]? = some i) (picked : actual[j]? = some (some (.byteView child))) :
    ∃ v parent original, Lent f.proc f.slots i v parent original ∧ child.region = v.region ∧
      child.start + (physical f.proc i child).length ≤ original.size ∧ valid m (physical f.proc i child) ∧ valid m child := by
  obtain ⟨v,parent,bytes,loan,backed⟩ := session.live member
  obtain ⟨outer,src,part⟩ := prepare_byte_view prep formal picked units
  cases Option.some.inj (src.symm.trans loan.descriptor)
  have region : child.region = v.region := part.region
  have bound : child.start + (physical f.proc i child).length ≤ bytes.size := by
    have size := part.upper
    simp only [ByteOrigin.extent_length] at size
    simpa [loan.length,physical_length,ByteOrigin.extent,loan.start] using size
  obtain ⟨data,read,len⟩ := backed
  have found : (store m).held child.region = some data := by rw [region]; exact read
  have length := loan.length
  have enough := physical_ge (q := f.proc) (i := i) (v := child)
  exact ⟨_,_,_,loan,region,bound,valid_held found (by change child.start + _ ≤ _; omega),
    valid_held found (by omega)⟩

theorem Recovered.shared (h : Recovered q s m i extent elem false out) :
    out.slots = s ∧ ∃ view, s[i]! = some (.byteView view) ∧ Reclaimed m out.mem view.region ∧ ¬valid out.mem view := by
  obtain ⟨v,_,_,_,loan,_,_,done,slots⟩ := h
  exact ⟨slots,v,loan.descriptor,done,done.expired⟩

theorem Recovered.exclusive (h : Recovered q s m i (.buffer (.scalar .octet)) .octet true out)
    (kind : elements? q i = some (.buffer (.scalar .octet),.octet)) :
    ∃ view cap cells data, s[i]! = some (.byteView view) ∧ s[source q i]! = some (.buffer cap cells) ∧
      (store m).held view.region = some data ∧ data.size = cells.size ∧
      out.slots[source q i]! = some (.buffer cap (data.data.map Value.octet)) ∧
      Reclaimed m out.mem view.region ∧ ¬valid out.mem view := by
  obtain ⟨v,parent,original,bytes,loan,read,len,done,item,decoded,slots⟩ := h
  obtain ⟨cap,cells,_,rfl,_⟩ := ElementLoan.buffer_restored decoded
  have size : cells.size = bytes.size := by
    have image := loan.snapshot
    rw [Snapshot,kind] at image
    obtain ⟨_,_,shape,payload⟩ := image
    cases shape
    rw [len,payload,Backing.object_extent]
    simp [ObjectShape.layout,LoanExtent.element,ByteArray.size]
    exact (Nat.mul_one _).symm
  cases Option.some.inj (decoded.symm.trans (ElementLoan.restoreOctetBuffer bytes size))
  refine ⟨v,cap,cells,bytes,loan.descriptor,loan.source,read,size.symm,?_,done,done.expired⟩
  rw [slots]
  have inside := Ownership.inFrame loan.source
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inside]

theorem unmarked (free : m.vacantRegions.isEmpty) : (store m).Packed := by
  refine ⟨?_,Std.HashSet.contains_of_isEmpty free⟩
  intro i yes
  have no : (store m).snd.contains i = false := Std.HashSet.contains_of_isEmpty free
  rw [no] at yes; contradiction

end Vive.Core.Reference.OctetLifetime
