-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Chunks.Geometry

/-! Creating either orientation computes a valid chunk layout from
    the quotient and remainder. Exact cursors retain the fixed short
    interval outside their set of full-width chunks. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
open Laws
open Collection (length)
open Sequence (view buffer)
open Adapter (Diagram)
open Geometry (Bounds)
open Rows (grid)
variable {r : Input}

def decode (r : Input) (t : Token Scalar) : Bounds :=
  ⟨index r t.first,index r t.stop,index r t.size,index r t.short,index r t.count,index r t.reverse⟩
def encode (t : Bounds) := Value.record [.word t.first.toUInt64,.word t.stop.toUInt64,.word t.size.toUInt64,
    .word t.short.toUInt64,.word t.count.toUInt64,.word t.reverse.toUInt64]
def bounds (r : Input) := decode r current
theorem indexed (r : Input) (t : Token Scalar) : value r t.terms=encode (decode r t) := by
  simp [Token.terms,encode,decode,index]
def eval (r : Input) (x : Tree α) := x.eval (Question.test r)
def positive (r : Input) := 0 < index r Rows.width
def initial (r : Input) (s : Source) (rev exact_ : Bool) := Geometry.start (grid r s) rev exact_

theorem extra_eq (s : Source) (h : bounded s r) :
    index r (eval r (extra (length s))) = if (grid r s).short=0 then 0 else 1 := by
  simp only [eval,extra,Diagram.eval,Laws.eq,Rows.tail s h,atZero,decide_eq_true_eq]
  split <;> rfl

private theorem safe (s : Source) (fit : bounded s r) (w : positive r) :
    index r (Rows.floor (length s))+index r (eval r (extra (length s))) < 2^64 := by
  have occ : (grid r s).count ≤ (grid r s).area := Nat.le_mul_of_pos_right _ w
  have part := (grid r s).partition
  have limit : (grid r s).total<2^64 := fit
  rw [Rows.quotient s fit,extra_eq s fit]; split <;> omega

theorem start_eq (s : Source) (fit : bounded s r) (w : positive r) (rev exact_ : Bool) :
    decode r (eval r (start (length s) rev exact_))=initial r s rev exact_ := by
  have add := Laws.add r (safe s fit w)
  have eq := extra_eq s fit
  unfold eval at eq add
  have bits : index r Rows.width=(grid r s).width := rfl
  have len : index r (length s)=(grid r s).total := atLength r s fit
  have p : (grid r s).short+(grid r s).area=(grid r s).total := (Nat.add_comm ..).trans (grid r s).partition
  cases exact_ <;> cases rev <;>
    simp only [eval,start,initial,Geometry.start,Bool.false_eq_true,↓reduceIte,Diagram.eval_bind,Diagram.eval,
      decode,Rows.Grid.begin,sign,Geometry.sign,atZero,atOne,bits,len,add,eq,Rows.quotient s fit,Rows.tail s fit,Rows.whole s fit,p] <;>
    simp

def sharedResult (r : Input) (rev exact_ : Bool) :=
  if index r Rows.width=0 then none else some [encode (initial r view rev exact_)]
theorem shared_exact (fit : bounded view r) :
    (shared rev exact_).spec r=observed r [store view,bits Rows.width] 1 (sharedResult r rev exact_) := by
  unfold shared sharedResult
  rw [read]
  by_cases z : index r Rows.width=0
  · simp [Diagram.eval,z,no]
  · have ready := start_eq view fit (Nat.pos_of_ne_zero z) rev exact_
    unfold eval at ready
    simp [Diagram.eval,Diagram.eval_bind,z,yes,indexed,ready]

def packed (r : Input) (rev exact_ : Bool) :=
  let t := initial r buffer rev exact_
  let inner := if exact_ then {t with short:=0} else t
  let owner := Value.record [buffer.encode r,encode inner]
  let g := grid r buffer
  if exact_ then Value.record [owner,.word (g.rest rev).toUInt64,.word g.short.toUInt64] else owner
@[simp] theorem stored (r : Input) (s : Source) : value r (store s)=s.encode r := rfl
private theorem wholeWord (s : Source) (h : bounded s r) :
    evaluate r (length s - Rows.rem (length s))=(grid r s).area.toUInt64 := by
  simpa [index] using congrArg Nat.toUInt64 (Rows.whole s h)
private theorem tailWord (s : Source) (h : bounded s r) :
    evaluate r (Rows.rem (length s))=(grid r s).short.toUInt64 := by
  simpa [index] using congrArg Nat.toUInt64 (Rows.tail s h)
private theorem noShort (r : Input) (t : Token Scalar) :
    decode r {t with short:=0}={decode r t with short:=0} := rfl
theorem pack_eq (fit : bounded buffer r) (ready : decode r t=initial r buffer rev exact_) :
    value r (own (length buffer) t rev exact_) = packed r rev exact_ := by
  cases exact_ <;> cases rev <;>
    simp only [own,wrap,packed,Bool.false_eq_true,↓reduceIte,Iterator.tuple_value,List.map_cons,List.map_nil,
      Rows.Grid.rest,stored,evalBits,indexed,noShort,ready,wholeWord buffer fit,tailWord buffer fit] <;> rfl

def ownerResult (r : Input) (rev exact_ : Bool) : Adapter.Call :=
  let ok := decide (index r Rows.width≠0)
  let w := some (Value.word (evaluate r Rows.width))
  let args := #[some (buffer.encode r),w,none]
  ⟨args,r.mem,r.policy,0,ok,if ok then #[none,w,some (packed r rev exact_)] else args,r.mem⟩
theorem owned_exact (fit : bounded buffer r) : (owned rev exact_).spec r=ownerResult r rev exact_ := by
  unfold Contract.spec Contract.answer owned ownerResult
  by_cases z : index r Rows.width=0
  · simp [Diagram.eval,z,refuse,interpret]
  · have ready := start_eq buffer fit (Nat.pos_of_ne_zero z) rev exact_
    unfold eval at ready
    simp [Diagram.eval,Diagram.eval_bind,success,z,interpret,pack_eq fit ready]
end Chunks

end Vive.Core.Reference.Library.Collection
