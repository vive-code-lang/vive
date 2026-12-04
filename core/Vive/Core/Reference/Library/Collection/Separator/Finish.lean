-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Separator.Probe

/-! Finishing at a delimiter drops exactly that resident
    from the sequence of windows. The last capped output
    keeps every resident in the surviving interval. -/
namespace Vive.Core.Reference.Library.Collection

namespace Separator

namespace Scan
variable (s : Scan)
local notation "r" => s.env
private def pieceLo := if s.hit && s.back then Plan.pos+1 else Plan.lo
private def pieceHi := if s.hit && !s.back then Plan.pos else Plan.hi
private def outLo := if s.hit then (if s.back then Plan.lo else Plan.pos+1) else Plan.hi
private def outHi := if s.hit && s.back then Plan.pos else Plan.hi
private def left := if s.hit then Plan.left-Plan.cap else 0
private def dest := Plan.slice s.pieceLo s.pieceHi s.outLo s.outHi s.left
private def next := tuple [Plan.inner s.outLo s.outHi s.left]
private def window := part Sequence.view s.pieceLo (s.pieceHi-s.pieceLo)
theorem within : s.piece.valid ∧ s.piece.source=s.bounds.source := by
  have := s.valid
  have := s.bounds.covers
  by_cases v : s.hit
  · have := s.matched v
    unfold piece Bounds.piece
    rw [if_pos v];split <;> simp [Boundary.Window.valid] <;> omega
  · rw [piece,if_neg v];exact ⟨s.bounds.valid,rfl⟩
private theorem one (v : s.hit) : index r (Plan.pos+1)=s.pos+1 := by
  have := s.matched v
  have := s.bounds.fits
  rw [Laws.add _ (by rw [pos_,Laws.atOne];omega),pos_,Laws.atOne]
private theorem reduce : index r (Plan.left-Plan.cap)=s.bounds.left-flag s.bounds.cap := by
  have cap : index r Plan.cap=flag s.bounds.cap := Fields.cap
  have left : index r Plan.left=s.bounds.left := Fields.left
  have e := s.active
  have f : flag s.bounds.cap≤1 := by cases s.bounds.cap <;> decide
  rw [Laws.sub _ (by rw [cap,left];exact Nat.le_trans f e),cap,left]
private theorem positions :
    index r s.pieceLo=s.piece.low ∧ index r s.pieceHi=s.piece.high ∧
    index r s.outLo=s.out.low ∧ index r s.outHi=s.out.high ∧ index r s.left=s.out.left := by
  have lo : index r Plan.lo=s.bounds.low := Fields.lo
  have hi : index r Plan.hi=s.bounds.high := Fields.hi
  by_cases v : s.hit
  · have e := s.one v
    simp only [pieceLo,pieceHi,outLo,outHi,left,piece,out,Bounds.drop,Bounds.piece,v,Bool.true_and,↓reduceIte,dif_pos]
    cases d : s.back <;> simp [lo,hi,s.pos_,e,s.reduce]
  · simp [pieceLo,pieceHi,outLo,outHi,left,piece,out,Bounds.stop,v,lo,hi]
private theorem size : index r (s.pieceHi-s.pieceLo)=s.piece.high-s.piece.low := by
  obtain ⟨a,z,_⟩ := s.positions
  rw [Laws.sub _ (by rw [a,z];exact s.within.1.1),a,z]
private theorem end_ : index r s.pieceLo+index r (s.pieceHi-s.pieceLo)=s.piece.high := by
  rw [s.positions.1,s.size,Nat.add_sub_of_le s.within.1.1]
private theorem chose : s.dest.eval (Question.test r)=⟨true,[Plan.source,none,s.next,s.window],[]⟩ := by
  have test : Question.test r (.range Sequence.view s.pieceLo (s.pieceHi-s.pieceLo)) := by
    change decide (index r s.pieceLo+index r (s.pieceHi-s.pieceLo)≤s.bounds.source.data.size)=true
    rw [end_,←s.within.2];exact decide_eq_true s.within.1.2
  simp only [dest,Plan.slice,Adapter.Diagram.eval,test,↓reduceIte];rfl
private theorem view : value r s.window=s.piece.descriptor := by
  obtain ⟨a,_,_⟩ := s.positions
  let b := s.bounds.source.data
  change Value.slice b.array (b.start+index r s.pieceLo) (b.start+index r s.pieceLo+index r (s.pieceHi-s.pieceLo))=_
  rw [Nat.add_assoc,s.end_,a,Boundary.Window.descriptor,s.within.2]
private theorem retained : value r s.next=s.out.role := by
  have rev_ : s.out.reverse=s.bounds.reverse := by unfold out;split <;> rfl
  have cap_ : s.out.cap=s.bounds.cap := by unfold out;split <;> rfl
  obtain ⟨_,_,a,b,n⟩ := s.positions
  simp only [next,Plan.inner,Plan.bounds,Iterator.tuple_value,List.map_cons,List.map_nil,Boundary.Fields.valueOf,
    Function.comp_def,a,b,n,Bounds.role,Bounds.token,rev_,cap_]
  have cap : index r Plan.cap=flag s.bounds.cap := Fields.cap
  have rev : index r Plan.reverse=flag s.bounds.reverse := by
    change (flag s.bounds.reverse).toUInt64.toNat=_;cases s.bounds.reverse <;>rfl
  rw [rev,cap];rfl
private theorem selected : Plan.finish.answer r=(if s.stopped then s.dest else Plan.bad).eval (Question.test r) := by
  unfold Plan.finish Contract.answer Scan.env
  rw [Fields.matched]
  by_cases a : s.hit
  · rw [if_pos a,if_pos (show s.stopped from .inl a),Fields.dir]
    simp only [dest,pieceLo,pieceHi,outLo,outHi,left,a,↓reduceIte]
    cases s.back <;> rfl
  · have whole : s.dest=Plan.whole := by simp [dest,pieceLo,pieceHi,outLo,outHi,left,a,Plan.whole]
    rw [if_neg a,Fields.last,whole]
    by_cases b : s.bounds.last
    · rw [if_pos b,if_pos (show s.stopped from .inr (.inl b))]
    · rw [if_neg b,Fields.dir,Fields.done_ s.valid.2]
      simp [stopped,a,b]
theorem finished : Plan.finish.spec r=s.finish := by
  by_cases h : s.stopped
  · simp only [Contract.spec,selected,if_pos h,finish,chose,interpret,List.map_cons,Option.map,view,retained];rfl
  · simp only [Contract.spec,selected,if_neg h,finish];rfl
end Scan
def finish? := Delegate.lift Scan.finish Scan.env Scan.finished
end Separator

end Vive.Core.Reference.Library.Collection
