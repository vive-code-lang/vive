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
    have val := calculated typed cur (known h.describes) model term
    have slot := tr.cells selected.2.2.1
    have q : (frame r.lanes entry i k)[z+2]? = some (evaluated entry i expr) := by
      simp [frame,fields,found]
    exact (integer (loaded (slot _ _ q))).trans (integer val).symm

include typed cur in
private theorem fittedHigh {k : UInt64} (area : Selected f loc pc r) (term : ViewC.Group.Preheader.Term f pc false e)
    (index : Computes f.worker.vars ((r.audit.rows.getD pc {}).fields.lookup ·) e lane)
    (active : (r.audit.rows.getD pc {}).active || r.spec.trip.postTest)
    (span : r.spec.windows.any (fun w => decide (w.position = lane.scale k.toNat))) (pos : 0 < k.toNat) :
    WordVal (C.Views.lookup f.worker.vars cs) (C.Scalar.WordExpressions.wordBinary .mulHi e (.literal .u64 k.toNat)) 0 := by
  obtain ⟨entry,i,x,y,n,tr⟩ := cur.ordinals.counted r area.1 cur.live area.2.1
  obtain ⟨j,last⟩ := tr.opened.finalTest
  have h := Renderer.Views.Ordinal.ordinal r.audit tr.opened last tr.size tr.path
  obtain ⟨w,member,eq⟩ := List.any_eq_true.mp span
  obtain ⟨lo,hi,top⟩ := (tr.opened.windows w member).address w (h.visit last active)
  simp only [of_decide_eq_true eq,Lane.scale,Renderer.Views.Ordinal.plus,Renderer.Views.Ordinal.constant,Int.zero_add] at lo hi
  obtain ⟨v,val,same⟩ := computed typed cur (known h.describes) index term
  have nonneg := Int.nonneg_of_mul_nonneg_right lo (show (0:Int) < k.toNat by omega)
  have smaller := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ k.toNat by omega) nonneg
  have exact_ := same.exact_ nonneg (by omega)
  have value_ : Renderer.Views.Ordinal.number lane entry i = (v.toNat:Int) := by omega
  rw [value_,←Int.natCast_mul] at hi
  have fits : v.toNat*k.toNat < 2^64 := by rw [Nat.mul_comm]; omega
  have zero : IR.Bin.mulHi.eval v k = 0 := by simp [IR.Bin.eval,Nat.div_eq_of_lt fits]
  rw [←zero]
  exact Product.high (Product.full val (eval_literal (word_range k)))

include typed cur in
theorem alias {b a : Block} (rule : Alias f pc loc b a) : b.eval f.worker.vars cs heap = a.eval f.worker.vars cs heap := by
  cases rule with
  | @memo pos expr site read =>
    have same := reload typed cur read
    cases site <;> simp only [ViewC.Iteration.Site.bind,Block.eval,C.Views.packed,C.Views.access,same] <;> rfl
  | high area term index active span pos =>
    have val := fittedHigh typed cur area term index active span pos
    simp only [Block.eval,integer val]
    rfl

end ViveProofs.Renderer.Views.Iteration
