-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Edit

namespace Vive.Core.Native.ObjectC
open Reference Reference.ObjectCodec
open C.Objects (Inputs View)
variable {env : Inputs Value} {m : Memory} {v left right : View} {i j k : UInt64}
variable {a : Resolution records outer elem p s k₁} {b : Resolution records outer other q t k₂}

theorem Lens.untouched (l : Lens a m v i root left) (r : Lens b m v i root right)
    (h : j.toNat < p.count) (g : k.toNat < q.count) (value : Writable s x)
    (apart : siblings (k₁.indices j.toNat) (k₂.indices k.toNat)) :
    sample (rewritten s m (logical left) j.toNat x) right t k = sample m right t k := by
  have same : q.parent = p.parent := Except.ok.inj (b.source.symm.trans a.source)
  have path := b.element g
  rw [same] at path
  have stable := (a.element h).unaffected path l.value.layout apart (room l.value.region l.value.value.1) value
  have eq : right.region = left.region := r.region.trans l.region.symm
  simp only [sample,bytes,eq]
  rw [←ByteRegion.get_stored (regions:=(rewritten s m (logical left) j.toNat x).regions)]
  rw [show ByteRegion.stored left.region = (logical left).region from rfl,rewritten_region (v:=logical left) l.resident.valid.1 rfl]
  rw [l.address,r.address,a.address,b.address,same]
  rw [l.region]
  exact stable

/-- A C store through one member view preserves the logical result
    of a C load through a sibling. The supplied carrier may have any
    bit pattern, even one rejected by a later read of the parent. -/
theorem Lens.sibling (l : Lens a m v i root left) (r : Lens b m v i root right)
    (h : j.toNat < p.count) (g : k.toNat < q.count) (apart : siblings (k₁.indices j.toNat) (k₂.indices k.toNat))
    (set_ : Certificate e (.write dst idx src s) y n first) (put : Addressed e env dst idx left j)
    (supply : Supplied e env src s x)
    (get : Certificate w (.read target input arg t) yes no second) (from_ : Addressed w env' input arg right k) :
    ∃ after_, Saved set_ env m after_ ∧ ∀ val, Returns get env' after_ val ↔ Returns get env' m val := by
  refine ⟨_,l.saved set_ put h supply,?_⟩
  intro val
  rw [get.receive from_ r.resident.edited,get.receive from_ r.resident,accepts get.format r.resident.edited (r.hit g),
    accepts get.format r.resident (r.hit g),l.untouched r h g supply.writable apart]

/-- Both orders of the emitted stores reach their respective
    success labels and produce the same complete allocation table.
    The path condition follows from divergent field names or from
    different indices of one projected array. -/
theorem Lens.commute (l : Lens a m v i root left) (r : Lens b m v i root right)
    (h : j.toNat < p.count) (g : k.toNat < q.count) (apart : siblings (k₁.indices j.toNat) (k₂.indices k.toNat))
    (first : Certificate e (.write dst idx src s) y n text₁) (put : Addressed e env dst idx left j)
    (supply : Supplied e env src s x)
    (second : Certificate w (.write target arg item t) yes no text₂) (send : Addressed w env' target arg right k)
    (more : Supplied w env' item t z) :
    ∃ m₁ m₂ final, Saved first env m m₁ ∧ Saved second env' m m₂ ∧
      Saved second env' m₁ final ∧ Saved first env m₂ final := by
  let m₁ := rewritten s m (logical left) j.toNat x
  let m₂ := rewritten t m (logical right) k.toNat z
  have same : rewritten s m₂ (logical left) j.toNat x = rewritten t m₁ (logical right) k.toNat z := by
    unfold m₁ m₂
    rw [l.address,r.address]
    exact l.value.interchange b h g apart supply.writable more.writable
  refine ⟨m₁,m₂,rewritten t m₁ (logical right) k.toNat z,l.saved first put h supply,r.saved second send g more,
    second.stored send r.resident.edited (r.hit g) more,?_⟩
  rw [←same]
  exact first.stored put l.resident.edited (l.hit h) supply

end Vive.Core.Native.ObjectC
