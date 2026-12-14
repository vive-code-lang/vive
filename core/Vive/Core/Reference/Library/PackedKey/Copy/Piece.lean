-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.PackedKey.Copy.Access

namespace Vive.Core.Reference.Library.PackedKey.Copy
open Adapter

inductive Side where | head (short : Bool) | tail
  deriving DecidableEq
namespace Side
def phase : Side→Phase | .head b=>.head b true | .tail=>.tail true
def origin : Side→F | .head _=>start | .tail=>var .limit-var .tail
def index : Side→F | .head _=>at_ >>> 3 | .tail=>var .target+var .groups
def skip : Side→F | .head _=>offset | .tail=>0
def width : Side→F | .head b=>Copy.head b | .tail=>var .tail
def fragment : Side→F | .head _=>var .leading | .tail=>var .trailing
def before : Side→Store | .head _=>.dest | .tail=>.here
def after : Side→Store | .head _=>.front | .tail=>.result
end Side

structure Piece where
  origin : Nat
  index : Nat
  skip : Nat
  n : Nat
def piece (x : Input) : Side→Piece
  | .head _=>⟨x.from_,x.at_/8,x.at_%8,x.head⟩
  | .tail=>⟨x.srcEnd-x.tail,x.slot x.groups,0,x.tail⟩

structure Valid (c : Cursor) (side : Side) (v : Piece) : Prop where
  usable : 0<v.n
  source : v.origin+v.n≤c.x.src.size.toNat
  target : v.index<(c.store side.before).data.cells.size
  fits : v.skip+v.n≤8
  origin : eval c side.origin=v.origin.toUInt64
  index : eval c side.index=v.index.toUInt64
  skip : eval c side.skip=v.skip.toUInt64
  width : eval c side.width=v.n.toUInt64
  wire : eval c side.fragment=Span.read c.x.src v.origin v.n
  result : c.store side.after=(c.store side.before).blend v.index v.skip v.n (eval c side.fragment)

private theorem leadingPiece (r : Given k) (h : k.out=.head b true) :
    Valid r.val (.head b) (piece r.val.x (.head b)) := by
  let c:=r.val
  let x:=c.x
  obtain ⟨go,short,nz⟩:=prefix_ r h
  have fits : x.from_+x.head≤x.src.size.toNat := by
    have bound : x.from_+x.n≤x.src.size.toNat:=go.1
    have:=x.sizes.1;omega
  refine ⟨nz,fits,x.headFits go nz,x.sizes.2.1,UInt64.ofNat_toNat.symm,?_,off c,?_,rfl,?_⟩
  · change x.index>>>3=(x.index.toNat/8).toUInt64
    simpa using Extent.groups _ x.index.toNat_lt
  · rw [←short];exact leading c
  · change x.front=_
    rw [Input.front,if_neg (Nat.ne_of_gt nz)];rfl

private theorem trailingPiece (r : Given k) (h : k.out=.tail true) :
    Valid r.val .tail (piece r.val.x .tail) := by
  let c:=r.val
  let x:=c.x
  obtain ⟨go,end_,nz⟩:=suffix r h
  have sizes:=x.last nz
  have low : x.tail≤x.srcEnd := by unfold Input.srcEnd;omega
  have fits : x.srcEnd-x.tail+x.tail≤x.src.size.toNat := by rw [Nat.sub_add_cancel low];exact go.1
  have have_ : c.store .here=x.body := by change x.copy c.j=x.copy x.groups;rw [end_]
  have target : x.slot x.groups<(c.store .here).data.cells.size := by
    rw [have_,Input.body,(x.keep _).1];exact x.tailFits go nz
  refine ⟨nz,fits,target,by change 0+x.tail≤8;omega,(UInt64.ofNat_sub low).symm,
    (UInt64.ofNat_add ..).symm,rfl,rfl,rfl,?_⟩
  change x.finish=(c.store .here).blend (x.slot x.groups) 0 x.tail x.trailing
  rw [have_,Input.finish,if_neg (Nat.ne_of_gt nz)]

theorem part {side : Side} (r : Given k) (h : k.out=side.phase) : Valid r.val side (piece r.val.x side) := by
  cases side
  · exact leadingPiece r h
  · exact trailingPiece r h
end Vive.Core.Reference.Library.PackedKey.Copy
