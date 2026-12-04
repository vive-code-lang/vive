-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF16.Plan
import Vive.Core.Reference.Library.UTF16.Surrogate

/-! A selected supplementary scalar supplies the two surrogate
    digits. The high surrogate is emitted immediately and the
    low surrogate remains in the cursor. -/
namespace Vive.Core.Reference.Library.UTF16

open Collection (Input Scalar index evaluate)
open Collection.Stages
structure Packet (r : Input) (start extra x : Nat) (p : Plan.Packet) : Prop where
  pos : index r p.pos=start
  spare : index r p.spare=extra
  value : index r p.value=x
variable {r : Input}
theorem emitted (i u b : Scalar) (a : index r i=j) (hold : index r u=x) (unit_ : index r b=y) (h : y<65536) :
    Continues r (Plan.emit i u b) (Packet r j x y) := by
  refine ⟨⟨i,u,b⟩,?_,a,hold,unit_⟩
  rw [Plan.emit,accepts_eq,unit_,if_pos h]; rfl
private theorem delta (a : index r x=y) (wide : 65536≤y) : index r (Plan.relative x)=y-65536 := by
  have h : index r 65536≤index r x := by rw [a]; exact wide
  rw [Plan.relative,Collection.Laws.sub _ h,a]; rfl
theorem first_ (a : index r x=y) (valid : UTF8.unicode y) (wide : 65536≤y) :
    index r (Plan.high x)=high y := by
  let top : Scalar := .bin .shr (Plan.relative x) 10
  have shift : index r top=index r (Plan.relative x)/1024 := Endian.shifting (n:=10) (by decide) _
  have tag : index r 55296=55296 := rfl
  rw [delta a wide] at shift
  have fit := (digits valid wide).1.2
  unfold high at fit ⊢
  change index r (top+55296)=_
  rw [Collection.Laws.add _ (by rw [shift,tag]; omega),shift,tag]; omega
theorem second_ (a : index r x=y) (wide : 65536≤y) :
    index r (Plan.low x)=low y := by
  let q := UTF8.Characters.Plan.band (Plan.relative x) 1023
  have mask : index r q=index r (Plan.relative x)%1024 := by
    rw [index,show evaluate r q=evaluate r (Plan.relative x) &&& 1023 from rfl,UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 10
  have tag : index r 56320=56320 := rfl
  rw [delta a wide] at mask
  change index r (q+56320)=_
  rw [Collection.Laws.add _ (by rw [mask,tag]; omega),mask,tag]; unfold low; omega
theorem converted (d : UTF8.Characters.decoded r i x p) (v : UTF8.unicode x) (empty : index r Plan.hold=0) :
    Continues r (Plan.convert p) (Packet r i (pending x) (initial x)) := by
  have test : Collection.Question.test r (.cmp .le 65536 p.2)=decide (65536≤x) := by rw [Collection.Laws.le,d.2]; rfl
  have fit := bounded v
  by_cases small : x<65536
  · apply false_ (test.trans (decide_eq_false (Nat.not_le.mpr small)))
    simp only [pending,initial,small,↓reduceIte]
    exact emitted _ _ _ d.1 empty d.2 small
  · have wide := Nat.le_of_not_gt small
    apply true_ (test.trans (decide_eq_true wide))
    simp only [pending,initial,small,↓reduceIte] at fit ⊢
    exact emitted _ _ _ d.1 (second_ d.2 wide) (first_ d.2 v wide) fit

end Vive.Core.Reference.Library.UTF16
