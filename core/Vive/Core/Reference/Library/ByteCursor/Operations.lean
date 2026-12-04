-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCursor.Open

/-! Forking duplicates the interval. Committing consumes the trial
    on success and retains both positions when either endpoint
    would widen the live interval. -/
namespace Vive.Core.Reference.Library.ByteCursor

namespace Reader
open Collection
def copied := readOnly [data,main] 1 (yes [main])
def copy? := Delegate.lift (c:=copied) ByteCursor.fork state (fun _ => rfl)
def distance := readOnly [data,main] 1 (yes [bits (hi-lo)])
def measure? := Delegate.lift (c:=distance) ByteCursor.count state (fun _ => rfl)
def original := fill [data,main,trial]
def merged := [some data,some trial,none]
def saved : Contract :=
  let no := refuse original
  ⟨original,.branch (.cmp .le lo a) (.branch (.cmp .le z hi) (success merged) no) no⟩
private theorem merged_ (r : Trial) : saved.spec (pending r) = ByteCursor.commit r := by
  have f : Question.test (pending r) (.cmp .le lo a)=decide (r.range.first≤r.part.first) := rfl
  have b : Question.test (pending r) (.cmp .le z hi)=decide (r.part.stop≤r.range.stop) := rfl
  by_cases first : r.range.first≤r.part.first <;> by_cases last : r.part.stop≤r.range.stop <;>
    simp only [Contract.spec,Contract.answer,saved,Adapter.Diagram.eval,success,refuse,f,b,first,last,
      ByteCursor.commit,Interval.encloses,decide_true,decide_false,Bool.false_eq_true,true_and,false_and,↓reduceIte] <;> rfl
def commit? := Delegate.lift (c:=saved) ByteCursor.commit pending merged_

def used (back move : Bool) :=
  if move then (if back then pair lo (hi-width) else pair (lo+width) hi) else main
def slots (back move : Bool) := fill [data,used back move,bits width]
def enough := Question.cmp .le width (hi-lo)
def offset (back : Bool) := if back then hi-width else lo
def child (back : Bool) : Term := .atom (.bytePart src (offset back) width)
def advance (back : Bool) : Contract :=
  let before := slots back false
  ⟨before,.branch enough (success (slots back true)) (refuse before)⟩
def window (back move : Bool) : Contract :=
  let before := slots back false ++ [none]
  let no := refuse before
  ⟨before,.branch enough (.branch (.fits src (offset back) width)
    (success (slots back move ++ [some (child back)])) no) no⟩
private theorem possible (r : ByteCursor.Request) : Question.test (request r) enough=decide (r.range.room r.width) := rfl
private theorem position (r : ByteCursor.Request) (back) : evaluate (request r) (offset back)=r.pos back := by
  cases back <;> rfl
private theorem rendered (r : ByteCursor.Request) (back move) :
    interpret (request r) (slots back move)=r.args back move := by cases back <;> cases move <;> rfl
theorem consumed (r : ByteCursor.Request) (back) : (advance back).spec (request r)=consume back r := by
  by_cases room : r.range.room r.width <;>
    simp only [Contract.spec,Contract.answer,advance,success,refuse,Adapter.Diagram.eval,possible,consume,room,
      decide_true,decide_false,Bool.false_eq_true,↓reduceIte,rendered] <;> rfl
def consume? (back) := Delegate.lift (c:=advance back) (consume back) request (consumed · back)
private def view (r : ByteCursor.Request) (back : Bool) := r.view.window (r.pos back).toNat r.width.toNat
private theorem inside (r : ByteCursor.Request) (back) :
    Question.test (request r) (.fits src (offset back) width)=(view r back).isSome := by
  simp only [Question.test,index,position]
  change decide ((r.pos back).toNat+r.width.toNat≤r.view.length)=_
  unfold view ByteView.window
  split <;> simp_all
private theorem fields_ (r : ByteCursor.Request) (back move) (t) :
    interpret (request r) (slots back move ++ [t]) = r.fields back move (t.map (value (request r))) := by
  cases back <;> cases move <;> rfl
private theorem value_ (r : ByteCursor.Request) (back) :
    value (request r) (child back)=Value.byteView ((view r back).getD default) := by cases back <;> rfl
theorem observed (r : ByteCursor.Request) (back move) : (window back move).spec (request r)=bytes back move r := by
  have piece : r.piece back = if r.range.room r.width then view r back else none := rfl
  by_cases valid : r.range.room r.width <;> cases hv : view r back <;>
    simp only [Contract.spec,Contract.answer,window,success,refuse,possible,inside,valid,
      Adapter.Diagram.eval,bytes,piece,decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
      fields_,Option.map,value_,hv,Option.isSome,Option.getD,Bool.and_true,Bool.and_false] <;> rfl
def read? (back move) := Delegate.lift (c:=window back move) (bytes back move) request (observed · back move)
end Reader

end Vive.Core.Reference.Library.ByteCursor
