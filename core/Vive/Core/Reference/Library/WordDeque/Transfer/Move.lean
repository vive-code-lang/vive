-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Transfer.Model
import Vive.Core.Reference.Library.WordDeque.RingAdvance

namespace Vive.Core.Reference.Library.WordDeque.Transfer.Run
open Vive.Core Reference Library WordDeque
variable (r : Run)
def from_ (i) := r.src.pos (r.cut+i)
def to_ (i) := r.dst.pos (r.dst.len+i)
abbrev first_ := r.src.head+r.cut
abbrev end_ := r.dst.head+r.dst.len
def slots (fromTable toTable : Value) : Slots :=
  #[some fromTable,word r.first_.toUInt64,some toTable,word r.end_.toUInt64,word r.count.toUInt64]
def args := r.slots r.src.image.storage r.dst.image.storage
def output := r.slots r.rest.image.storage r.joined.image.storage
theorem fits : r.count<2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) r.origin.length

theorem transfer (a : i<r.count) (distinct : x≠y) (src : Image.Holds f x (r.donor i))
    (dst : Image.Holds f y (r.dest i).image)
    (read : readArg f u=.ok (r.from_ i).toUInt64) (write : readArg f w=.ok (r.to_ i).toUInt64) :
    runOp pol f m (.smove x u y w)=.ok ⟨true,
      (f.set! x (some (r.donor (i+1)).storage)).set! y (some (r.dest (i+1)).image.storage),m⟩ := by
  have low := Nat.lt_of_lt_of_le (r.source a) r.origin.bound
  have room := r.space a
  have source := (r.donor i).read (r.from_ i) (r.origin.position low)
  have target := (r.dest i).image.read (r.to_ i) (r.target.position room)
  rw [←r.cleared a,←r.filled a]
  unfold from_ to_ at *
  simp only [runOp,src.indexed,dst.indexed,read,write,bind,Except.bind,r.origin.physical_word low,
    r.target.physical_word room,source,target,r.live a,r.vacant a,Option.map,Option.join,
    beq_iff_eq,if_neg distinct,Image.take,Image.put,Image.storage,Image.write_cells,Image.count_write];rfl

theorem wrap_src : DequeRead.wrapped r.first_.toUInt64 r.src.cap.toUInt64 = (r.from_ 0).toUInt64 :=
  r.origin.wrap r.cut (Nat.le_trans r.inside r.origin.bound)
theorem wrap_dst : DequeRead.wrapped r.end_.toUInt64 r.dst.cap.toUInt64 = (r.to_ 0).toUInt64 :=
  r.target.wrap r.dst.len r.target.bound
end Vive.Core.Reference.Library.WordDeque.Transfer.Run
