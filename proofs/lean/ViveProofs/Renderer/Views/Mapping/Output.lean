-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Mapping.Load
import ViveProofs.Renderer.Views.Packed.Guards

/-! Replay the checked or unchecked whole-element store. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping C.Views.Program
open Core.Reference (Memory ByteView)
open ByteCopy (Locals board)
variable {find : Resolver} {w : Worker} {p : Plan} {s : Slots} {j : Job} {ks : List Saved}
variable {src dst : ByteView} {m : Memory} {t : Locals} {i : Nat}
variable (c : Check find w p) (a : Inputs w s p j) (b : Bounds p j src dst)
variable (span : Window j src dst m) (at_ : Cursor p t i) (more : i < j.size p)

def written (p : Plan) (dst : ByteView) (m : Memory) (i : Nat) (x : UInt64) :=
  Core.RepeatedStores.writeField dst m (hi p i) x p.target

include b span more in
theorem output (host : C.ByteIO.Host) (v : UInt64) :
    p.save host j m.regions i v = some (written p dst m i v).regions := by
  have fit := b.fitsWrite more
  have represent := offset span.dest (by omega : hi p i ≤ dst.length)
  change C.Views.Packed.store _ _ _ (hi p i).toUInt64 _ _ _ = _
  rw [Packed.store span.dest span.output (by rw [represent]; exact fit),represent]
  rfl

include c a b span more in
theorem storeStep (pos : t.written = (hi p i).toUInt64) (seen : t.sample = atom x) :
    Steps find w s ks 1 (c.route.label (p.call+1)) t m.regions
      (if fits (c.route.bound p) x then c.route.label (p.call+2) else p.binding.site.no)
      t (if fits (c.route.bound p) x then (written p dst m i x).regions else m.regions) := by
  have idx := integer (ByteCopy.writing c.places a.toInputs t)
  have val := sampled c a t seen
  have value := integer val
  unfold ByteCopy.access at idx val value
  have view := ByteCopy.output c.places a.toInputs t
  have fail : c.route.site.no = p.binding.site.no := by rw [c.callee.2.1]
  apply ByteCopy.motion c.steps.1 (by unfold store; split <;> rfl)
  by_cases byte : p.target = .u8
  · have room := b.fitsWrite more
    rw [byte] at room
    have hit : hi p i < dst.length := room
    have round := offset span.dest (Nat.le_of_lt hit)
    have wb := span.dest.store (span.output.nonempty hit) (by rw [round];exact hit : (hi p i).toUInt64.toNat < dst.length) x.toUInt8
    rw [round] at wb
    have same : Core.Reference.Library.Bytes.write m dst (hi p i) x.toUInt8 = written p dst m i x := by
      have mod_ : (x % 256).toUInt8 = x.toUInt8 := by
        apply UInt8.toNat_inj.mp
        simp [UInt64.toNat_mod]
      simp [written,byte,mod_,Core.Reference.Library.Bytes.write,Core.RepeatedStores.writeField,
        Core.ByteLayout.bytes,Core.ByteLayout.shiftAt,Core.CopyBytes.writeBytes]
    have check := condition (asWord val).bound
    unfold ByteAccess.Parsing.small at check
    cases mode : c.route.checked <;> by_cases ok : x ≤ 255 <;>
      simp [store,byte,mode,Transfer.Operands.fits,Block.eval,C.Views.access,enabled,idx,pos,value,view,
        wb,same,check,Route.bound,fits,show Core.ByteLayout.u8.maxValue = 255 by decide,ok,fail]
  · have wb := output b span more C.Views.Packed.portable x
    change C.Views.Packed.store _ _ _ (hi p i).toUInt64 0 p.target x = _ at wb
    let get := lookup w.vars (board w s t)
    have field : C.Views.value (C.Views.Packed.locals get (hi p i).toUInt64 none) (Counted.operand c.route.sample) = some x := value
    have local_ : Workers.WordVal (C.Views.Packed.locals get (hi p i).toUInt64 (some x)) (.load (.temp 1)) x := rfl
    have check := condition (Packed.above local_ (literal p.target.maxValue))
    unfold get at field check
    cases mode : c.route.checked <;> by_cases ok : x ≤ p.target.maxValue <;>
      simp [store,byte,mode,Block.eval,C.Views.packed,C.Views.Packed.arg,C.Views.Packed.failure,
        C.Views.Packed.apply,idx,pos,view,field,check,wb,Route.bound,fits,←UInt64.not_le,ok,fail]

end ViveProofs.Renderer.Views.Mapping
