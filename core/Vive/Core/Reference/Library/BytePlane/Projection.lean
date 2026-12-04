-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePlane.Open

/-! Logical rows crop the validated readable row at relative
    offset zero, retaining its physical base even at width zero. -/
namespace Vive.Core.Reference.Library.BytePlane

namespace Reader
open Collection
def request (r : BytePlane.Request) := assign r.toSource r.y
def slots (out : Option Term) := [some data,some (shape true),some (bits idx),out]
def entire := grid true idx
def crop := Region.range entire 0 width
def inspect (full : Bool) : Contract :=
  let no := refuse (slots none)
  let yes (p : Region) := success (slots (some p.term))
  ⟨slots none,.branch entire.question
    (if full then yes entire else .branch crop.question (yes crop) no) no⟩
variable (r : BytePlane.Request)
private theorem one : entire.borrow (request r)=r.shape.physical r.view r.y := rfl
private theorem two : crop.borrow (request r)=((r.shape.physical r.view r.y).getD default).window 0 r.shape.width.toNat := rfl
private theorem found (v : Region) :
    interpret (request r) (slots (some v.term)) = r.args (Bytes.view ((v.borrow (request r)).getD default)) := rfl
theorem answer (full : Bool) : (inspect full).spec (request r)=fetch full r := by
  simp only [inspect,Contract.spec,Contract.answer,Adapter.Diagram.eval,Region.ready,one,fetch,Shape.row,success,refuse]
  cases h : r.shape.physical r.view r.y
  · rfl
  · rename_i p
    cases full
    · simp only [Bool.false_eq_true,Option.isSome,↓reduceIte,Adapter.Diagram.eval,Region.ready,two,h,Option.getD,Option.bind]
      cases e : p.window 0 r.shape.width.toNat
      · rfl
      · simp only [Option.isSome,↓reduceIte,found,two,h,Option.getD,e]
        rfl
    · simp only [Option.isSome,↓reduceIte,Adapter.Diagram.eval,found,one,h]
      rfl
def read? (full : Bool) := Delegate.lift (c:=inspect full) (fetch full) request (answer · full)
end Reader

end Vive.Core.Reference.Library.BytePlane
