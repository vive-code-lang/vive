-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Piece

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter
namespace Valid
variable {c : Cursor} {s : Side} {v : Piece} (h : Valid c s v)
include h
theorem indexWord : v.origin.toUInt64.toNat=v.origin := by
  have:=h.source;have:=c.x.src.size.toNat_lt
  exact UInt64.toNat_ofNat_of_lt' (show v.origin<2^64 by omega)
theorem sizeWord : v.n.toUInt64.toNat=v.n := by
  have:=h.fits;exact UInt64.toNat_ofNat_of_lt' (show v.n<2^64 by omega)
def input : Span.Input :=
  ⟨⟨c.x.src,c.x.srcSized,v.origin.toUInt64,c.x.policy,c.x.mem⟩,v.n.toUInt64,by rw [h.sizeWord];exact h.usable,
    by change v.origin.toUInt64.toNat+v.n.toUInt64.toNat≤_;rw [h.indexWord,h.sizeWord];exact h.source⟩
theorem loaded : h.input.value=eval c s.fragment := by
  change Span.read c.x.src v.origin.toUInt64.toNat v.n.toUInt64.toNat=_
  rw [h.indexWord,h.sizeWord,h.wire]
def output : Blend.Input :=
  ⟨c.store s.before,v.index,v.skip,v.n,eval c s.fragment,h.target,h.usable,h.fits,c.x.policy,c.x.mem⟩
end Valid

def Side.read (s : Side) (out : Slot) := #[owner,num s.origin,num s.width,out]
def Side.write (s : Side) (k : Store) := #[store k,num s.index,num s.skip,num s.width,num s.fragment]
private theorem value (c : Cursor) (f : F) : (values c).value (num f)=word (eval c f) := number c c.saved f
private theorem readRow (h : Valid c s v) (w : Slot) :
    (values c).slots (s.read w)=h.input.args ((values c).value w) := by
  simp only [Side.read,Env.slots,List.map_toArray,List.map_cons,List.map_nil,value,h.origin,h.width];rfl
private theorem writeRow (h : Valid c s v) (k : Store) :
    (values c).slots (s.write k)=h.output.args (c.store k) := by
  simp only [Side.write,Env.slots,List.map_toArray,List.map_cons,List.map_nil,value,h.index,h.skip,h.width];rfl

private def worker (p : Checked) (k : tree.Leaf) (s : Side) (side : k.out=s.phase) :
    Summarize (world k) p := fun q f m => do
  if take : f=s.read .vacant then
    let a ← Span.certify? p q
    return ⟨true,s.read (num s.fragment),m,a.cost,false,fun r=>by
      let h:=part r side
      unfold entry;dsimp only
      change Returns p _ _ (Machine.frame _ ((values r.val).slots f)) _ true ((values r.val).slots _) _
      rw [take,readRow h,readRow h,value,←h.loaded]
      exact a.executes h.input,by intro no;contradiction⟩
  if write : f=s.write s.before then
    let a ← Blend.certify? p q
    return ⟨true,s.write s.after,m,a.cost,false,fun r=>by
      let h:=part r side
      unfold entry;dsimp only
      change Returns p _ _ (Machine.frame _ ((values r.val).slots f)) _ true ((values r.val).slots _) _
      rw [write,writeRow h,writeRow h,h.result]
      exact a.executes h.output,by intro no;contradiction⟩
  none

def fragments (p : Checked) (k : tree.Leaf) : Summarize (world k) p :=
  match h : k.out with
  | .head b true => worker p k (.head b) h
  | .tail true => worker p k .tail h
  | _=>fun _ _ _=>none

end Vive.Core.Reference.Library.PackedKey.Copy
