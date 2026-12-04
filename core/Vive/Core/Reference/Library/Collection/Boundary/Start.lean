-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Fields

/-! Opening a partition covers the complete slice. Hints count the
    possible groups, and starting a scan requires a nonempty window. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

open Plan (left right)
open Adapter (Diagram)
variable (w : Window) (m : Mode) (back : Bool)
def Window.initial (w : Window) := w.input false ⟨0,false⟩
theorem opening (s : Slice) : Plan.open_.spec s.all.initial = open_ s := rfl

theorem hints (v : w.valid) : Plan.hint.spec w.initial=hint w := by
  unfold Window.initial
  let i := w.input false ⟨0,false⟩
  have lo : index i left=w.low := Fields.left_ v
  have hi : index i right=w.high := Fields.right_ v
  have size : index i (right-left)=w.length := (Laws.sub i (by rw [lo,hi]; exact v.1)).trans (by rw [lo,hi]; rfl)
  have bits_ : value i (bits (right-left))=word w.length := (Fields.bitsAt ..).trans (congrArg word size)
  change Plan.hint.spec i=_
  unfold Plan.hint
  rw [Laws.read]
  by_cases eq : w.length=0 <;>
    simp [Diagram.eval,size,eq,hint,yes,Laws.observed,interpret,fill,bits_,Slice.call] <;> simp [i] <;> rfl

def startAt (m : Mode) (back : Bool) := if back then right-1 else if m=.inclusive then left else left+1
theorem startAt_exact (v : w.valid) (live : 0<w.length) :
    index w.initial (startAt m back)=w.at_ back (first m back).size := by
  have lt : w.low<w.high := by unfold Window.length at live; omega
  have lo : index w.initial left=w.low := Fields.left_ v
  have hi : index w.initial right=w.high := Fields.right_ v
  have up := Nat.lt_of_le_of_lt v.2 w.source.fits
  have add := Laws.add (a:=left) (b:=1) w.initial (by rw [lo,Laws.atOne]; omega)
  have sub := Laws.sub (a:=right) (b:=1) w.initial (by rw [hi,Laws.atOne]; omega)
  cases back <;> cases m <;> simp [startAt,Window.at_,first,limit,add,sub,lo,hi]
theorem begin_exact (v : w.valid) : (Plan.begin_ m back).spec w.initial = begin_ w m back := by
  have lo : index w.initial left=w.low := Fields.left_ v
  have hi : index w.initial right=w.high := Fields.right_ v
  have same : (w.low=w.high) = (w.length=0) := by unfold Window.length; have := v.1; apply propext; omega
  let token := Plan.scan (startAt m back) (if back then 1 else 0) 0
  change (Contract.mk _ (.branch (.cmp .eq left right) _ (success [_,none,some token]))).spec _=_
  by_cases h : w.length=0
  · simp [Contract.spec,Contract.answer,Diagram.eval,lo,hi,same,h,refuse,begin_]; rfl
  · have site := startAt_exact w m back v (by omega)
    have out : value w.initial token = w.scan back (first m back) := by
      unfold token Plan.scan
      rw [Fields.valueOf]
      simp only [List.map_cons,List.map_nil,Function.comp_apply,site,lo,hi,Laws.atZero]
      cases back <;> rfl
    simp [Contract.spec,Contract.answer,Diagram.eval,lo,hi,same,h,success,begin_,interpret,out]; rfl
end Boundary

end Vive.Core.Reference.Library.Collection
