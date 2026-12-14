-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Access

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

private theorem atSrc (c : Cursor) : eval c input=(c.x.cell c.j).toUInt64 :=
  (UInt64.ofNat_add ..).symm
private theorem afterSrc (c : Cursor) : eval c (input+1)=(c.x.cell (c.j+1)).toUInt64 := by
  change eval c input+1=_
  rw [atSrc];exact (UInt64.ofNat_add ..).symm
private theorem atDst (c : Cursor) : eval c output=(c.x.slot c.j).toUInt64 :=
  (UInt64.ofNat_add ..).symm

def load (k : tree.Leaf) (f : Frame) (m dst src_ : Nat) arg :
    Option (Adapter.Effect (world k) (.load dst src_ arg) f m) := do
  if src : f.object? src_=some (.ref (.atom .source)) then
    if h : k.out=.setup true ∧ f.number? arg=some (.ref readSlot) then
      return ⟨true,f.set! dst (num (var .left)),m,fun r=>by
        obtain ⟨ok,first_,more⟩:=setup_ r h.1
        have cells:=(r.val.x.srcFits ok more).1
        have value : eval r.val (var .left)=r.val.x.src.data.cells[r.val.x.cell 0]! := by
          change r.val.x.left r.val.j=r.val.x.left 0;rw [first_]
        exact loadPacket (world k r) _ src rfl h.2 (srcSlot _ ok) cells value⟩
    if h : k.out=.each false true ∧ f.number? arg=some (.ref input) then
      return ⟨true,f.set! dst (num (var .left)),m,fun r=>by
        obtain ⟨ok,lt,_⟩:=inside r h.1
        exact loadPacket (world k r) _ src rfl h.2 (atSrc _) (r.val.x.srcFits ok lt).1 rfl⟩
    if h : k.out=.each true true ∧ f.number? arg=some (.ref (input+1)) then
      return ⟨true,f.set! dst (num (var .right)),m,fun r=>by
        obtain ⟨ok,lt,shift⟩:=inside r h.1
        have cells:=(r.val.x.srcFits ok lt).2 (of_decide_eq_true shift)
        exact loadPacket (world k r) _ src rfl h.2 (afterSrc _) cells rfl⟩
  none

private def value (b : Bool) := if b then merged else var .left
private theorem selected (r : Given k) (h : k.out=.each b true) :
    eval r.val (value b)=r.val.x.middle r.val.j := by
  have shift:=(inside r h).2.2
  cases b
  · have z : r.val.x.amount=0 := by have:=of_decide_eq_false shift;omega
    rw [r.val.x.moved,if_pos z];rfl
  · exact moving _ (of_decide_eq_true shift)

private theorem write (r : Given k) {f : Frame} (path : k.out=.each b true)
    (dst : f.object? dst_=some (.atom .here)) (pos : f.number? index=some (.ref output))
    (data : f.number? wire=some (.ref (value b))) :
    runOp policy ((world k r).slots f) m (.store dst_ index wire)=
      .ok ⟨true,(world k r).slots (f.set! dst_ (store .after)),m⟩ := by
  let c:=r.val
  let x:=c.x
  let buf:=(x.copy c.j).data
  let slot:=x.slot c.j
  obtain ⟨ok,lt,_⟩:=inside r path
  have fits : slot<buf.cells.size := by
    change x.slot c.j<(x.copy c.j).data.cells.size
    rw [(x.keep c.j).1];exact x.destFits ok (x.whole lt).1
  have small : slot<2^64 := Nat.lt_trans fits buf.fits
  have loc : liveAt ((world k r).slots f) dst_=.ok (.owner buf.id buf.cells) := (world k r).held dst
  have idx : readArg ((world k r).slots f) index=.ok slot.toUInt64 := by
    rw [←atDst c];exact (world k r).arg pos
  have val : readArg ((world k r).slots f) wire=.ok (x.middle c.j) := by
    rw [←selected r path];exact (world k r).arg data
  simp only [runOp,loc,idx,val,bind,Except.bind,pure,Except.pure,UInt64.toNat_ofNat_of_lt' small,
    if_neg (Nat.not_le_of_lt fits),Env.put];rfl

def update (k : tree.Leaf) (f : Frame) (m dst : Nat) arg wire :
    Option (Adapter.Effect (world k) (.store dst arg wire) f m) :=
  match path : k.out with
  | .each b true =>
    if h : f.object? dst=some (.atom .here) ∧ f.number? arg=some (.ref output) ∧
        f.number? wire=some (.ref (value b)) then
      some ⟨true,f.set! dst (store .after),m,fun r=>write r path h.1 h.2.1 h.2.2⟩
    else none
  | _=>none
end Vive.Core.Reference.Library.PackedKey.Copy
