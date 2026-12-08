-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Packed.Write
import Vive.Core.Reference.Library.Adapter.Payload

/-! A public fixed-width field at an arbitrary byte offset. For a
    variable format the order argument selects little endian at zero
    and big endian otherwise. Signed values use a sign-extended word. -/
namespace Vive.Core.Reference.Library.ByteIO

inductive Width where
  | u16 | u32 | i16
  deriving DecidableEq
structure Format where
  width : Width
  dynamic : Bool
  deriving DecidableEq
def layout (w : Width) (little : Bool) :=
  match w with
  | .u32 => if little then ByteLayout.u32le else .u32be
  | _ => if little then ByteLayout.u16le else .u16be
def extend (x : UInt64) := IR.WordWidth.signedShift .u16 x 0
def visible (w : Width) (x : UInt64) := if w = .i16 then extend x else x
def wire (w : Width) (x : UInt64) := if w = .i16 then extend x &&& 65535 else x
structure Probe where
  view : ByteView
  offset : UInt64
  order : UInt64
  mem : Memory
  policy : RunPolicy
def Probe.layout (p : Probe) (f : Format) := ByteIO.layout f.width (!f.dynamic || p.order == 0)
def Probe.fits (p : Probe) (f : Format) := p.offset.toNat + (p.layout f).bytes ≤ p.view.length
instance (p : Probe) (f : Format) : Decidable (p.fits f) := inferInstanceAs (Decidable (_ ≤ _ : Prop))
def Probe.payload (p : Probe) (f : Format) := p.view.wordAt p.mem p.offset.toNat (p.layout f)
def Probe.read (p : Probe) (f : Format) := if p.fits f then some (visible f.width (p.payload f)) else none
def Probe.frame (p : Probe) (f : Format) (v : Option UInt64) : Slots :=
  if f.dynamic then #[some (.byteView p.view),word p.offset,word p.order,v.map Value.word]
  else #[some (.byteView p.view),word p.offset,v.map Value.word]
def reading (f : Format) (p : Probe) : Adapter.Call :=
  let out := p.read f
  ⟨p.frame f none,p.mem,p.policy,0,out.isSome,p.frame f out,p.mem⟩

structure Update extends Probe where value : UInt64
def Update.field (x : Update) (f : Format) := wire f.width x.value
def Update.valid (x : Update) (f : Format) :=
  visible f.width x.value = x.value ∧ x.toProbe.fits f ∧ x.field f ≤ (x.toProbe.layout f).maxValue ∧ x.view.external
instance (x : Update) (f : Format) : Decidable (x.valid f) := by unfold Update.valid; infer_instance
def Update.commit (x : Update) (f : Format) := RepeatedStores.writeField x.view x.mem x.offset.toNat (x.field f) (x.toProbe.layout f)
def Update.frame (x : Update) (f : Format) : Slots :=
  if f.dynamic && f.width = .i16 then #[some (.byteView x.view),word x.offset,word x.value,word x.order]
  else x.toProbe.frame f (some x.value)
def writing (f : Format) (x : Update) : Adapter.Call :=
  let fields := x.frame f
  ⟨fields,x.mem,x.policy,0,decide (x.valid f),fields,if x.valid f then x.commit f else x.mem⟩

end Vive.Core.Reference.Library.ByteIO
