-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Access
import Vive.Core.Reference.ObjectCodec.Lens

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (Inputs View)
open ScalarC (homes)
variable {env : Inputs Value} {m : Memory} {v : View} {i : UInt64}

theorem inside (h : i < v.length) : ¬ i ≥ v.length :=
  fun ge => Nat.not_le.mpr (UInt64.lt_iff_toNat_lt.mp h) (UInt64.le_iff_toNat_le.mp ge)

def Returns (c : Certificate e (.read d a idx s) y n text) (env : Inputs Value) (m : Memory) (x : Value) :=
  ∃ p data, (homes e).place d = some p ∧ data.size = s.layout.size ∧ Stored data s 0 x ∧
    c.run env m = some (C.Objects.assign m.regions y p (.inline data))

theorem Certificate.returned (c : Certificate e (.read d a idx s) y n text)
    (access : Addressed e env a idx v i) (live : Resident m v s.layout.size)
    (found : ValueAt s m (logical v) i.toNat x) : Returns c env m x := by
  obtain ⟨p,place⟩ := Option.isSome_iff_exists.mp c.destination
  have hit : i < v.length := UInt64.lt_iff_toNat_lt.mpr found.1
  have sel := (accepts c.format live hit).mp found
  let data := loaded c.whole s m v i env.uninitialized
  refine ⟨p,data,place,?_,?_,?_⟩
  · simp [data,loaded]
  · apply representation c.format.1 (by simp [data,loaded])
    exact (temporary_decode c.format.1 (live.room hit)).trans sel
  · rw [c.load access place,pull c.format live (inside hit),sel]; rfl

theorem Certificate.missing (c : Certificate e (.read d a idx s) y n text)
    (access : Addressed e env a idx v i) (live : Resident m v s.layout.size)
    (absent : ¬∃ x, ValueAt s m (logical v) i.toNat x) :
    c.run env m = some (C.Objects.refuse m.regions n) := by
  obtain ⟨p,place⟩ := Option.isSome_iff_exists.mp c.destination
  rw [c.load access place]
  by_cases out : i ≥ v.length
  · simp [C.Objects.read,out]
  rw [pull c.format live out]
  cases sample_ : sample m v s i with
  | none => rfl
  | some x => exact False.elim (absent ⟨x,(accepts c.format live (outside out)).mpr sample_⟩)

theorem Certificate.receive (c : Certificate e (.read d a idx s) y n text)
    (access : Addressed e env a idx v i) (live : Resident m v s.layout.size) :
    Returns c env m x ↔ ValueAt s m (logical v) i.toNat x := by
  refine ⟨?_,c.returned access live⟩
  rintro ⟨p,data,_,_,value,ran⟩
  by_cases exists_ : ∃ x, ValueAt s m (logical v) i.toNat x
  · obtain ⟨z,found⟩ := exists_
    obtain ⟨p',data',_,_,item,same⟩ := c.returned access live found
    rw [ran] at same
    cases same
    cases Option.some.inj (item.decoded.symm.trans value.decoded)
    exact found
  · rw [c.missing access live exists_] at ran
    cases ran

theorem Certificate.stored (c : Certificate e (.write a idx src s) y n text)
    (access : Addressed e env a idx v i) (live : Resident m v s.layout.size) (hit : i < v.length)
    (value : Supplied e env src s x) :
    c.run env m = some ⟨true,y,none,(rewritten s m (logical v) i.toNat x).regions⟩ := by
  obtain ⟨p,place,val⟩ := value
  rw [c.push access place,ObjectC.push c.format live (inside hit) val]
  rfl

theorem Certificate.outside (c : Certificate e (.write a idx src s) y n text)
    (access : Addressed e env a idx v i) (miss : i ≥ v.length) :
    c.run env m = some (C.Objects.refuse m.regions n) := by
  obtain ⟨_,home,_⟩ := Option.bind_eq_some.mp access.view
  obtain ⟨_,at_,_⟩ := Option.bind_eq_some.mp access.index
  have h := c.agrees
  simp only [expected,home,at_,bind,Option.bind] at h
  obtain ⟨p,place,_⟩ := Option.bind_eq_some.mp h
  rw [c.push access place]
  simp [C.Objects.write,miss]

theorem Supplied.writable (h : Supplied e env src s x) : Writable s x := by
  obtain ⟨_,_,incoming⟩ := h
  obtain ⟨_,_,_,item⟩ := incoming.materialized
  exact item.forget 0

end Vive.Core.Native.ObjectC
