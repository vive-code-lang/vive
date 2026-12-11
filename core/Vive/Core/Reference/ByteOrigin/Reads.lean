-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Schedule
import Vive.Core.CopyBytes.Access

namespace Vive.Core.Reference.ByteOrigin
open Interleaving
variable {f : Machine.Frame} {i : Nat} {m : Memory} {v : ByteView}

/-- Every lane of a fitting field has a physical byte in the same
    occupied region. This includes fields read at a nonzero offset. -/
def Addressed (m : Memory) (v : ByteView) (index size : Nat) :=
  ∃ data, ((OctetLifetime.store m).held v.region = some data ∨ v.region = .immutable data.data) ∧
    ∀ lane < size, v.start+index+lane < data.size

theorem addressed (backed : valid m v) (fit : index+size ≤ v.length) : Addressed m v index size := by
  cases eq : v.region with
  | stored id =>
    obtain ⟨data,had,room⟩ := (OctetLifetime.valid_iff eq).mp backed
    exact ⟨data,.inl (by simp [eq,OctetLifetime.Store.held,ByteRegion.stored?,had]),fun _ _ => by omega⟩
  | immutable xs =>
    have room := (OctetLifetime.valid_immutable eq).mp backed
    exact ⟨⟨xs⟩,.inr eq,fun _ _ => by simpa [ByteArray.size] using (show _ < xs.size by omega)⟩

theorem Reads.sources (proof : Reads f m) (site : f.proc.code[f.pc]? = some (.step op y n))
    (slot : i ∈ uses op) (read : readByteView f.slots i = .ok v) : valid m v :=
  proof site i slot v (Present.here (readByteView_iff.mp read))

theorem Reads.load (proof : Reads f m) (site : f.proc.code[f.pc]? = some (.step (.byteLoad dst src j order) y n))
    (descriptor : readByteView f.slots src = .ok v) (index : readArg f.slots j = .ok addr)
    (fits : addr.toNat+order.bytes ≤ v.length) :
    Addressed m v addr.toNat order.bytes ∧
      runOp policy f.slots m (.byteLoad dst src j order) =
        .ok ⟨true,f.slots.set! dst (some (.word (v.wordAt m addr.toNat order))),m⟩ := by
  have valid := proof.sources site (List.mem_singleton.mpr rfl) descriptor
  exact ⟨addressed valid fits,EqualFields.run_field descriptor index fits⟩

theorem Reads.store (proof : Reads f m) (site : f.proc.code[f.pc]? = some (.step (.byteStore dst j value order) y n))
    (descriptor : readByteView f.slots dst = .ok v) (index : readArg f.slots j = .ok addr)
    (stored : readArg f.slots value = .ok word)
    (fits : addr.toNat+order.bytes ≤ v.length) (size : word ≤ order.maxValue) (external : v.external) :
    let mem := RepeatedStores.writeField v m addr.toNat word order
    Addressed m v addr.toNat order.bytes ∧
      runOp policy f.slots m (.byteStore dst j value order) = .ok ⟨true,f.slots,mem⟩ ∧ Confined (covers v) m mem := by
  have valid := proof.sources site (List.mem_singleton.mpr rfl) descriptor
  exact ⟨addressed valid fits,RepeatedStores.run_store_field descriptor index stored fits size external,Interleaving.field _ valid fits⟩

theorem Reads.textEq (proof : Reads f m) (site : f.proc.code[f.pc]? = some (.step (.host (.textEq i j)) y n))
    (left : readByteView f.slots i = .ok a) (right : readByteView f.slots j = .ok b) : valid m a ∧ valid m b := by
  have reads : uses (.host (.textEq i j)) = [j,i] := rfl
  exact ⟨proof.sources site (by simp [reads]) left,proof.sources site (by simp [reads]) right⟩

/-- At creation an object descriptor's element count is scaled by
    its layout size. The entire byte range lies in the source region. -/
theorem Reads.objectView {layout : ObjectShape.Layout} (proof : Reads f m)
    (site : f.proc.code[f.pc]? = some (.step (.object (.view dst src off count ⟨layout,.fromBytes⟩)) y n))
    (ran : runOp policy f.slots m (.object (.view dst src off count ⟨layout,.fromBytes⟩)) = .ok out) :
    out.slots = f.slots ∨ ∃ parent child, readByteView f.slots src = .ok parent ∧
      out.slots = f.slots.set! dst (some (.byteView child)) ∧ Within parent (Objects.scale child layout.size) ∧
      valid out.mem (Objects.scale child layout.size) := by
  rcases Objects.openedRange ran with same | ⟨p,c,read,write,region,lower,upper⟩
  · exact .inl same
  change c.start + c.length * layout.size ≤ p.start + p.length * 1 at upper
  rw [Nat.mul_one] at upper
  have valid := proof.sources site (List.mem_singleton.mpr rfl) read
  have within : Within p (Objects.scale c layout.size) := ⟨region,lower,upper⟩
  have effect := Reference.Backing.extents ran rfl rfl
  exact .inr ⟨p,c,read,write,within,effect.backed (within.backed valid)⟩

end Vive.Core.Reference.ByteOrigin
