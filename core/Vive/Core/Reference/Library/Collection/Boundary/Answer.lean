-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Boundary.Fields

/-! Continuing consumes one more resident. An inclusive forward
    separator becomes the final resident of its published prefix. -/
namespace Vive.Core.Reference.Library.Collection

namespace Boundary

open Plan (cut)
open Adapter (Diagram)
variable {w : Window} {back : Bool} {p : Point} {x : UInt64}
local notation "r" => (w.input back p x)
private def site (m : Mode) (back hit : Bool) : Scalar :=
  if hit then (if m=.inclusive && !back then cut+1 else cut) else if back then cut-1 else cut+1
private theorem chosen (m : Mode) :
    let hit := stopped m x
    (Plan.response m).answer r = (Plan.decided (site m back hit) hit).eval (Question.test r) := by
  have same : (x.toNat=0)=(x=0) := propext (UInt64.toNat_inj (a:=x) (b:=0))
  cases m <;> by_cases h : x=0 <;>
    simp [Contract.answer,Plan.response,Diagram.eval,Fields.direction,same,h,site,stopped] <;> cases back <;> rfl
theorem move (v : w.valid) (live : p.size<w.length) :
    index r (if back then cut-1 else cut+1)=w.at_ back (p.size+1) := by
  have here : index r cut=w.at_ back p.size := Fields.cut_ v (Nat.le_of_lt live)
  have fit := Nat.lt_of_le_of_lt v.2 w.source.fits
  unfold Window.length at live
  cases back
  · simp only [Bool.false_eq_true,↓reduceIte,Window.at_] at here ⊢
    rw [Laws.add _ (by rw [here,Laws.atOne]; omega),here,Laws.atOne]; omega
  · simp only [↓reduceIte,Window.at_] at here ⊢
    rw [Laws.sub _ (by rw [here,Laws.atOne]; omega),here,Laws.atOne]; omega
private theorem position (v : w.valid) (live : p.size<w.length) (m : Mode) :
    index r (site m back (stopped m x))=w.at_ back (answer m back p x).size := by
  by_cases h : stopped m x
  · simp only [site,answer,h,↓reduceIte,target]
    cases back <;> cases m <;> simp [limit,Fields.cut_ v (Nat.le_of_lt live)]; exact move (back:=false) v live
  · simpa [site,answer,h] using move (back:=back) (x:=x) v live
@[simp] theorem hit (m : Mode) : (answer m back p x).hit=stopped m x := by unfold answer; split <;> simp_all
theorem response_exact (v : w.valid) (live : p.size<w.length) (m : Mode) :
    (Plan.response m).spec r = respond w m back p x := by
  let i := site m back (stopped m x)
  have pos_ : index r i=w.at_ back (answer m back p x).size := position v live m
  have out : value r (Plan.scan i Plan.rev (if stopped m x then 1 else 0)) =
      w.scan back (answer m back p x) := by
    unfold Plan.scan
    rw [Fields.valueOf]
    simp only [List.map_cons,List.map_nil,Function.comp_apply,pos_,Fields.left_ v,Fields.right_ v,Fields.dir,
      Window.scan,Window.state,hit]
    cases stopped m x <;> rfl
  unfold Contract.spec
  rw [chosen]
  unfold i at out
  simp [Plan.decided,Plan.response,success,Diagram.eval,interpret,Slice.call,respond,out]
end Boundary

end Vive.Core.Reference.Library.Collection
