-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Terms

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part.Term
variable {α : Type} [Resident α] (r : Run α)

private theorem size_left : eval r (size .left) = (width .left r.deq r.rest).toUInt64 := by
  have cap_ : r.deq.cap < UInt64.size := r.valid.word
  have a := r.spare
  have b := r.fits
  have i := r.valid.inside (by omega)
  have j : toPos .left r.deq < r.deq.cap := r.valid.position r.spare
  change Function.min.eval r.rest.toUInt64
    (r.deq.cap.toUInt64 - Function.max.eval r.deq.head.toUInt64 (eval r (other .left))) = _
  rw [tail,maximum (by omega) (by omega), word_sub (by omega),
    minimum (by omega) (by omega),left_width r.valid]

private theorem size_right (pos : 0 < r.rest) : eval r (size .right) = (width .right r.deq r.rest).toUInt64 := by
  have cap_ : r.deq.cap < UInt64.size := r.valid.word
  have a := r.spare
  have b := r.fits
  have i : fromPos .right r.deq < r.deq.cap := r.valid.position (by change r.deq.len-1 < _;omega)
  have j : toPos .right r.deq < r.deq.cap := r.valid.position (space .right r.spare).2
  change Function.min.eval r.rest.toUInt64
    (Function.min.eval (eval r (other .right)) (eval r prior) + (1:Nat).toUInt64) = _
  rw [last r (by omega),previous,←end_ r.deq,minimum (by omega) (by omega), ←UInt64.ofNat_add,
    minimum (by omega) (by omega),right_width]

theorem amount (x : Input α (.move d)) : eval x.val (size d) = x.val.chunk.toUInt64 := by
  rw [Run.chunk,x.property.2]
  cases d
  · exact size_left x.val
  · exact size_right x.val x.property.1

theorem reaches (x : Input α (.move d)) :
    let s := x.val
    let v := s.deq
    let n := s.chunk
    eval s (first d) = (src d v n).toUInt64 ∧ eval s (stop d) = (src d v n+n).toUInt64 ∧
    eval s (dest d) = (dst d v n).toUInt64 ∧ eval s (next d) = s.moved.head.toUInt64 := by
  let s := x.val
  let v := s.deq
  let n := s.chunk
  have d_ : s.dir=d := x.property.2
  have w : eval s (size d) = n.toUInt64 := amount x
  have lin : Straight d v n := live x
  have fit : n ≤ v.len := lin.fits
  change eval s (first d) = (src d v n).toUInt64 ∧ eval s (stop d) = (src d v n+n).toUInt64 ∧
    eval s (dest d) = (dst d v n).toUInt64 ∧ eval s (next d) = (turn s.dir v n).head.toUInt64
  rw [d_]
  cases d
  · have a : src .left v n = v.head := s.valid.pos_zero
    have u : eval s (stop .left) = (v.head+n).toUInt64 := by
      change v.head.toUInt64 + eval s (size .left) = _
      rw [w,←UInt64.ofNat_add]
    rw [a]
    refine ⟨rfl,u,tail s,?_⟩
    change DequeRead.wrapped (eval s (stop .left)) v.cap.toUInt64 = (v.pos n).toUInt64
    rw [u];exact s.valid.wrap n (Nat.le_trans fit s.valid.bound)
  · have eq : n=width .right v s.rest := by unfold n Run.chunk;rw [d_]
    obtain ⟨_,a,b⟩ := width_le .right v s.rest
    rw [←eq] at a b
    obtain ⟨lo,hi⟩ := right (v:=v) s.valid lin.positive fit lin.spare a b
    change n ≤ fromPos .right v+1 at a
    change n ≤ toPos .right v+1 at b
    have low := lin.positive
    have u : eval s (stop .right) = (fromPos .right v+1).toUInt64 := by
      change eval s (other .right) + (1:Nat).toUInt64 = _
      rw [last s (show 0 < v.len by omega),←UInt64.ofNat_add]
    have target : eval s (dest .right) = (dst .right v n).toUInt64 := by
      change eval s prior + (1:Nat).toUInt64 - eval s (size .right) = _
      rw [previous,←end_,w,←UInt64.ofNat_add,word_sub b,hi]
    refine ⟨?_,?_,target,target⟩
    · change eval s (stop .right) - eval s (size .right) = _
      rw [u,w,word_sub a,lo]
    · rw [lo,Nat.sub_add_cancel a,u]

end Vive.Core.Reference.Library.WordDeque.Rotate.Part.Term
