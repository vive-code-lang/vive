-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Iteration.Formula
import ViveProofs.Renderer.Views.Iteration.State

/-! Reading the private suffix gives the computed value of the
    checked ordinary expression at exactly this source ordinal.
    Substitution preserves each operand and continuation. -/
namespace ViveProofs.Renderer.Views.Iteration
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Native.ViewC.Iteration Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc)
open C.Views.Iteration (place)
open Workers (WordVal)
open C.Views (Block)

theorem loaded (h : C.Views.readWord cs (vars.length+i) = some v) :
    WordVal (C.Views.lookup vars cs) (place i) v := by
  simp [WordVal,Eval,C.Scalar.Expr.eval,place,C.Views.lookup,h,C.Views.integerCell,word_range]

include typed cur in
theorem reload (read : ViewC.Iteration.Reads f pc loc z e) :
    C.Views.value (C.Views.lookup f.worker.vars cs) (place (z+2)) = C.Views.value (C.Views.lookup f.worker.vars cs) e := by
  cases read with
  | @make r expr selected term model found =>
    obtain ⟨entry,i,x,y,k,tr⟩ := cur.ordinals.counted r selected.1 cur.live selected.2.1
    obtain ⟨j,last⟩ := tr.opened.finalTest
    have h := Renderer.Views.Ordinal.ordinal r.audit tr.opened last tr.size tr.path
    obtain ⟨v,val,eq⟩ := computed typed cur (known h.describes) model term
    have slot := tr.cells selected.2.2.1
    have q : (frame r.lanes entry i k)[z+2]? = some v := by
      simp [frame,fields,found,projected,←equal eq]
    exact (integer (loaded (slot _ _ q))).trans (integer val).symm

include typed cur in
theorem alias {b a : Block} (rule : Alias f pc loc b a) : b.eval f.worker.vars cs heap = a.eval f.worker.vars cs heap := by
  cases rule with
  | @memo pos expr site read =>
    have same := reload typed cur read
    cases site <;> simp only [ViewC.Iteration.Site.bind,Block.eval,C.Views.packed,C.Views.access,same] <;> rfl

end ViveProofs.Renderer.Views.Iteration
