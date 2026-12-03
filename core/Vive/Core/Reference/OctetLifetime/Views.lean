-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.OctetLifetime.Machine

namespace Vive.Core.Reference.OctetLifetime
open Interleaving (valid)
variable {p : Checked} {q : CheckedProc} {f : Machine.Frame} {m n : Memory} {i j : Nat}

/-- Each actual view prepared from the same loan shares one region
    and is bounded by the materialized source interval. -/
theorem Session.prepared (session : Session p post base f ks m) (member : i ∈ active f.proc f.pc)
    (prep : prepareCall f.slots ids ws = .ok (some (actual,parents)))
    (formal : ids[j]? = some i) (picked : actual[j]? = some (some (.byteView child))) :
    ∃ v parent original, Lent f.proc f.slots i v parent original ∧ child.region = v.region ∧
      child.start + child.length ≤ original.size ∧ valid m child := by
  obtain ⟨v,parent,bytes,loan,backed⟩ := session.live member
  obtain ⟨outer,src,region,_,size⟩ := prepare_byte_view prep formal picked
  cases Option.some.inj (src.symm.trans loan.descriptor)
  have zero := loan.start
  have extent := loan.length
  refine ⟨_,_,_,loan,region,by omega,Backing.argument prep formal picked ?_⟩
  intro _ read
  cases Option.some.inj (read.symm.trans loan.descriptor)
  exact backed.valid zero

theorem Recovered.shared (h : Recovered q s m i false out) :
    out.slots = s ∧ ∃ view, s[i]! = some (.byteView view) ∧ Reclaimed m out.mem view.region ∧ ¬valid out.mem view := by
  obtain ⟨v,parent,initial,data,value,loan,_,_,restore,slots,done⟩ := h
  cases restore
  refine ⟨?_,v,loan.descriptor,done,done.expired⟩
  rw [slots,←loan.source]
  have inside := Ownership.inFrame loan.source
  rw [getElem!_pos s (source q i) inside]
  simp [Array.set!_eq_setIfInBounds,Array.setIfInBounds,inside]

theorem Recovered.exclusive (h : Recovered q s m i true out) :
    ∃ view cap cells data, s[i]! = some (.byteView view) ∧ s[source q i]! = some (.buffer cap cells) ∧
      (store m).read view.region = some data ∧ data.size = cells.size ∧
      out.slots[source q i]! = some (.buffer cap (data.data.map Value.octet)) ∧
      Reclaimed m out.mem view.region ∧ ¬valid out.mem view := by
  obtain ⟨v,parent,original,bytes,_,loan,read,len,restore,slots,done⟩ := h
  obtain ⟨cap,cells,rfl,extent,rfl⟩ := restore.edited loan.snapshot len
  refine ⟨v,cap,cells,bytes,loan.descriptor,loan.source,read,extent.symm,?_,done,done.expired⟩
  rw [slots]
  have inside := Ownership.inFrame loan.source
  simp [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,inside]

theorem unmarked (free : m.vacantRegions.isEmpty) : (store m).Packed := by
  refine ⟨?_,Std.HashSet.contains_of_isEmpty free⟩
  intro i yes
  have no : (store m).snd.contains i = false := Std.HashSet.contains_of_isEmpty free
  rw [no] at yes; contradiction

end Vive.Core.Reference.OctetLifetime
