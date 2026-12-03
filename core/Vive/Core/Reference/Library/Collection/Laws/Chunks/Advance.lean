-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Laws.Chunks.Init

/-! The scalar width calculation picks the logical full or short
    chunk. Its starting offset and updated endpoints agree with
    the natural-number partition even at the end of storage. -/
namespace Vive.Core.Reference.Library.Collection

namespace Chunks
open Laws
open Sequence (view)
open Adapter (Diagram)
variable {r : Input} {back exact_ : Bool}
abbrev valid (r : Input) (e : Bool) := Geometry.Valid (bounds r) (view.len r) e
abbrev live (r : Input) := 0<(bounds r).count
abbrev forward (r : Input) := Geometry.forward (bounds r)
abbrev width_ (r : Input) := Geometry.width (bounds r)
abbrev offset (r : Input) := Geometry.offset (bounds r)
abbrev post (r : Input) := Geometry.after (bounds r)

@[simp] theorem front (r : Input) : index r current.first=(bounds r).first := rfl
@[simp] theorem stop (r : Input) : index r current.stop=(bounds r).stop := rfl
@[simp] theorem widthValue (r : Input) : index r Rows.width=(bounds r).size := rfl
@[simp] theorem pending (r : Input) : index r current.short=(bounds r).short := rfl
@[simp] theorem count (r : Input) : index r current.count=(bounds r).count := rfl
@[simp] theorem reverse (r : Input) : index r current.reverse=(bounds r).reverse := rfl
def chosen (r : Input) (back exact_ : Bool) := eval r (size back exact_)

private theorem room (h : valid r e) : index r (current.stop-current.first)=Geometry.remaining (bounds r) :=
  Laws.sub r h.order
theorem pick_eq (h : valid r exact_) (nz : live r) : index r (chosen r back exact_)=width_ r back exact_ := by
  rw [width_,h.computed nz]
  have val := room h
  cases exact_ <;> cases back <;>
    by_cases zero : (bounds r).short=0 <;> by_cases small : Geometry.remaining (bounds r)<(bounds r).size <;>
    simp [chosen,eval,size,Diagram.eval,Geometry.pending,val,zero,small] <;> omega

theorem direction (r : Input) (back : Bool) :
    Question.test r (.cmp .eq (current.reverse ^^^ sign back) 0)=forward r back := by
  have x : evaluate r (current.reverse ^^^ sign back) = evaluate r current.reverse ^^^ evaluate r (sign back) :=
    Adapter.Formula.evalWith_binary ..
  apply Bool.eq_iff_iff.mpr
  change ((evaluate r (current.reverse ^^^ sign back) == 0)=true) ↔ _
  simp only [x,beq_iff_eq,UInt64.xor_eq_zero_iff,forward,Geometry.forward,decide_eq_true_eq]
  rw [←UInt64.toNat_inj]
  cases back <;> rfl

theorem origin (h : valid r exact_) (nz : live r) (n : Scalar) (eq : index r n=width_ r back exact_) :
    index r (range (forward r back) n)=offset r back exact_ := by
  have le := (h.interval (back:=back) nz).2.2
  change width_ r back exact_ ≤ (bounds r).stop-(bounds r).first at le
  have sub := Laws.sub r (a:=current.stop) (b:=n) (by rw [eq,stop]; omega)
  unfold offset Geometry.offset range
  by_cases f : forward r back <;> simp [forward] at f <;> simp [forward,f,sub,eq]

theorem less (nz : live r) : index r (current.count-1)=(bounds r).count-1 := Laws.sub r nz
theorem lastEq (nz : live r) : Question.test r (.cmp .eq (current.count-1) 0)=decide ((bounds r).count=1) := by
  simp [less nz]; unfold live at nz; omega

theorem update_eq (h : valid r exact_) (nz : live r) (n : Scalar) (eq : index r n=width_ r back exact_) :
    decode r (after (forward r back) back exact_ (decide ((bounds r).count=1)) n)=post r back exact_ := by
  have le := (h.interval (back:=back) nz).2.2
  have order := h.order
  have fit : (bounds r).stop < 2^64 := (evaluate r current.stop).toNat_lt
  change width_ r back exact_ ≤ (bounds r).stop-(bounds r).first at le
  have sub := Laws.sub r (a:=current.stop) (b:=n) (by rw [eq,stop]; omega)
  have add := Laws.add r (a:=current.first) (b:=n) (by rw [eq,front]; omega)
  have size_ : index r current.size=(bounds r).size := rfl
  have rem : index r (if exact_ || !(back || decide ((bounds r).count=1)) then current.short else 0) =
      Geometry.short (bounds r) back exact_ := by
    cases exact_ <;> cases back <;> by_cases z : (bounds r).count=1 <;>
      simp [Geometry.short,Geometry.residual,Geometry.takeShort,z]
  unfold post Geometry.after after update
  by_cases f : Geometry.forward (bounds r) back <;>
    simp only [forward,f,Bool.false_eq_true,↓reduceIte,decode,add,sub,eq,front,stop,size_,rem,less nz,reverse]
end Chunks

end Vive.Core.Reference.Library.Collection
