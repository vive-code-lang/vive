-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteIO.Reader

/-! The writer checks the signed representation, selects the byte
    format, and commits one complete field. Each failing path ends
    before its first memory effect. -/
namespace Vive.Core.Reference.Library.ByteIO

namespace Writer
open Collection
open Reader (raw source pos order choose chosen)
abbrev input (r : Update) := Reader.input r.toProbe r.value
def args (f : Format) : Fields :=
  if f.dynamic && f.width = .i16 then fill [store source,bits pos,bits raw,bits order]
  else Reader.fields f (some raw)
def check (w : Width) (pass fail : Tree Outcome) :=
  if w = .i16 then .branch (.cmp .eq (Reader.sign w raw) raw) pass fail else pass
def field (f : Format) (l : ByteLayout) := FieldWrite.mk source pos (Reader.packed f.width raw) l
def apply (f : Format) : Contract :=
  let slots := args f
  let miss := refuse slots
  let put (layout : ByteLayout) :=
    let update := field f layout
    Adapter.Diagram.branch (.writable update) (success slots [.write update]) miss
  ⟨slots,check f.width (choose f put) miss⟩

theorem rendered (r : Update) (f : Format) : interpret (input r) (args f)=r.frame f := by
  rcases f with ⟨w,_|_⟩ <;> cases w <;> rfl
theorem checked (r : Update) (w : Width) (yes no) :
    (check w yes no).eval (Question.test (input r)) =
      if visible w r.value=r.value then yes.eval (Question.test (input r)) else no.eval (Question.test (input r)) := by
  cases w
  · simp [visible,check]
  · simp [visible,check]
  · change (if extend r.value == r.value then _ else _) = if extend r.value = r.value then _ else _
    simp
private def writable (r : Update) (f : Format) := r.toProbe.fits f ∧ r.field f ≤ (r.toProbe.layout f).maxValue ∧ r.view.external
local instance (r : Update) (f : Format) : Decidable (writable r f) := by unfold writable; infer_instance
private theorem valid (r : Update) (f : Format) : r.valid f ↔ visible f.width r.value=r.value ∧ writable r f := Iff.rfl
private theorem ready (r : Update) (f : Format) :
    Question.test (input r) (.writable (field f (r.toProbe.layout f))) = decide (writable r f) := by
  simp only [Question.test,field,FieldWrite.ready,Reader.packed_eq]
  rfl
private theorem commit (r : Update) (f : Format) :
    (Action.write (field f (r.toProbe.layout f))).apply (input r) (input r).mem = r.commit f := by
  simp only [Action.apply,FieldWrite.apply,field,Reader.packed_eq]
  rfl
private theorem select_ (r : Update) (f : Format) (g) :
    (choose f g).eval (Question.test (input r)) = (g (r.toProbe.layout f)).eval (Question.test (input r)) :=
  chosen r.toProbe r.value f g
theorem writes (f : Format) (r : Update) : (apply f).spec (input r)=writing f r := by
  unfold apply
  simp only [Contract.spec,Contract.answer,checked,select_,ready,success,refuse,Adapter.Diagram.eval]
  by_cases sign : visible f.width r.value=r.value <;> by_cases fits : writable r f <;>
    simp only [writing,valid,sign,fits,true_and,false_and,decide_true,decide_false,
      Bool.false_eq_true,↓reduceIte,rendered,List.foldl_cons,List.foldl_nil,commit] <;> rfl
def write? (f : Format) := Delegate.lift (c:=apply f) (writing f) input (writes f)
end Writer

end Vive.Core.Reference.Library.ByteIO
