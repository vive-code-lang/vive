-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteIO.Signed
import Vive.Core.Reference.Library.ByteIO.Field

/-! Byte-field read and write are inverses on backed, representable
    fields, including signed halfwords and shifted windows. -/
namespace Vive.Core.Reference.Library.ByteIO

def Width.accepts (w : Width) (x : UInt64) := match w with
  | .u16 => x.toNat < 2^16
  | .u32 => x.toNat < 2^32
  | .i16 => Signed.valid x

private theorem valid_wire (w : Width) (little : Bool) (x : UInt64) :
    visible w x=x ∧ wire w x ≤ (layout w little).maxValue ↔ w.accepts x := by
  cases w with
  | u16 =>
    have max : (layout .u16 little).maxValue.toNat=65535 := by cases little <;> decide
    change x=x ∧ x ≤ _ ↔ x.toNat < 65536
    rw [UInt64.le_iff_toNat_le,max]
    exact ⟨fun h => by omega,fun h => ⟨rfl,by omega⟩⟩
  | u32 =>
    have max : (layout .u32 little).maxValue.toNat=4294967295 := by cases little <;> decide
    change x=x ∧ x ≤ _ ↔ x.toNat < 4294967296
    rw [UInt64.le_iff_toNat_le,max]
    exact ⟨fun h => by omega,fun h => ⟨rfl,by omega⟩⟩
  | i16 =>
    have max : (layout .i16 little).maxValue.toNat=65535 := by cases little <;> decide
    change extend x=x ∧ wire .i16 x ≤ _ ↔ Signed.valid x
    rw [UInt64.le_iff_toNat_le,max,Signed.low,←Signed.accepts]
    exact ⟨And.left,fun h => ⟨h,by omega⟩⟩
theorem accepted (x : Update) (f : Format) : x.valid f ↔ x.toProbe.fits f ∧ f.width.accepts x.value ∧ x.view.external := by
  rw [←valid_wire f.width (!f.dynamic || x.order == 0)]
  simp only [Update.valid,Probe.layout,Update.field,and_assoc,and_left_comm]
theorem revised (x : Update) (ready : x.valid f) (live : Bytes.Backed x.mem x.view) :
    Bytes.Edited (Field.window x.view x.offset.toNat (x.toProbe.layout f)) x.mem (x.commit f)
      (Field.encoded (x.toProbe.layout f) (x.field f)) :=
  Field.edit live _ ready.2.1 ready.2.2.2 _
def following (x : Update) (f : Format) := {x.toProbe with mem := x.commit f}
def received (p : Probe) (f : Format) : Update := ⟨p,visible f.width (p.payload f)⟩
private theorem restore (w : Width) (x : UInt64) : visible w (wire w x)=visible w x := by
  cases w <;> first | rfl | exact Signed.inverse x
private theorem stable (w : Width) (x : UInt64) : visible w (visible w x)=visible w x := by
  cases w <;> first | rfl | exact Signed.repeated x
private theorem restored (w : Width) (little : Bool) (x : UInt64) (fit : x≤(layout w little).maxValue) :
    wire w (visible w x)=x := by
  cases w <;> try rfl
  apply Signed.restored
  have max : (layout .i16 little).maxValue.toNat=65535 := by cases little <;> decide
  rw [UInt64.le_iff_toNat_le,max] at fit
  omega

theorem read_after_write (x : Update) (ready : x.valid f) (live : Bytes.Backed x.mem x.view) :
    (following x f).read f=some x.value := by
  have fits : (following x f).fits f := ready.2.1
  have eq : (following x f).payload f=x.field f := Field.read_after_write live _ ready.2.1 ready.2.2.2 ready.2.2.1
  rw [Probe.read,if_pos fits,eq,Update.field,restore,ready.1]
private theorem raw (p : Probe) (f : Format) : (received p f).field f = p.payload f :=
  restored _ _ _ (CopyBytes.value_fits ..)
theorem writable (p : Probe) (fit : p.fits f) (ext : p.view.external) : (received p f).valid f := by
  refine ⟨stable _ _,fit,?_,ext⟩
  rw [raw]; exact CopyBytes.value_fits ..
theorem write_after_read (p : Probe) (fit : p.fits f) (live : Bytes.Backed p.mem p.view) :
    (received p f).commit f=p.mem := by
  rw [Update.commit,raw]
  exact Field.write_after_read live _ fit

end Vive.Core.Reference.Library.ByteIO
