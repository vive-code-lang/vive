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
variable {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open C.Views.Iteration (place)
open Workers (WordVal)
open C.Views (Block)

theorem loaded (h : C.Views.readWord cs (vars.length+i) = some v) :
    WordVal (C.Views.lookup vars cs) (place i) v := by
  simp [WordVal,Eval,C.Scalar.Expr.eval,place,C.Views.lookup,h,C.Views.integerCell,word_range]

private theorem indexed {at_ : ViewC.Iteration.Position} {i : Nat} {get : C.Scalar.Lookup}
    (step : at_.progress src = some dst)
    (base : WordVal get (place (at_.cell+2)) (evaluated entry i src))
    (clock : WordVal get (place 0) i.toUInt64) :
    WordVal get at_.expression (evaluated entry i dst) := by
  unfold ViewC.Iteration.Position.progress at step
  unfold ViewC.Iteration.Position.expression
  split at step
  · rename_i zero
    cases step
    simpa [zero] using base
  · rename_i nz
    split at step <;> try contradiction
    rename_i fixed
    cases src with
    | binary op x y => simp [ViewC.Iteration.Field.progress,nz] at step
    | affine x =>
      cases step
      have fixed : x.step = 0 := by simpa [ViewC.Iteration.Field.fixed] using fixed
      have k := eval_literal (get := get) (word_range at_.stride)
      have times := (eval_binary .mul clock k).trans (Words.mul i.toUInt64 at_.stride)
      have sum := (eval_binary .add base times).trans (Words.add _ _)
      have laps : Renderer.Views.Ordinal.Same (i.toUInt64.toNat:Int) i := by
        unfold Renderer.Views.Ordinal.Same
        rw [UInt64.toNat_ofNat']
        omega
      have joined := (congruent (Renderer.Views.Ordinal.number x entry i)).add (laps.scale at_.stride)
      rw [UInt64.mul_comm at_.stride i.toUInt64] at joined
      have val : evaluated entry i (.affine x) + i.toUInt64*at_.stride =
          evaluated entry i (.affine {x with step := at_.stride.toNat}) := by
        apply equal
        simpa [evaluated,projected,Renderer.Views.Ordinal.number,fixed,Int.mul_comm] using joined
      simpa [nz,val] using sum

include typed cur in
theorem reload (read : ViewC.Iteration.Reads f pc loc z e) :
    C.Views.value (C.Views.lookup f.worker.vars cs) z.expression = C.Views.value (C.Views.lookup f.worker.vars cs) e := by
  cases read with
  | @make r expr selected term model found =>
    obtain ⟨entry,i,x,y,k,tr⟩ := cur.ordinals.counted r selected.1 cur.live selected.2.1
    obtain ⟨j,last⟩ := tr.opened.finalTest
    have h := Renderer.Views.Ordinal.ordinal r.audit tr.opened last tr.size tr.path
    have val := calculated typed cur (known h.describes) model term
    have slot := tr.cells selected.2.2.1
    obtain ⟨memo,home,step⟩ := Option.bind_eq_some.mp found
    have q : (frame r.lanes entry i k)[z.cell+2]? = some (evaluated entry i memo) := by
      simp [frame,fields,home]
    have cell := indexed step (loaded (slot _ _ q)) (loaded (slot 0 i.toUInt64 rfl))
    exact (integer cell).trans (integer val).symm

include typed cur in
private theorem scaled (ok : Scaled f pc loc e k) :
    ∃ v, WordVal (C.Views.lookup f.worker.vars cs) e v ∧ 0 < k.toNat ∧ v.toNat*k.toNat < 2^64 := by
  cases ok
  rename_i r lane area term index active span pos
  obtain ⟨entry,i,x,y,n,tr⟩ := cur.ordinals.counted r area.1 cur.live area.2.1
  obtain ⟨j,last⟩ := tr.opened.finalTest
  have h := Renderer.Views.Ordinal.ordinal r.audit tr.opened last tr.size tr.path
  obtain ⟨w,member,eq⟩ := List.any_eq_true.mp span
  obtain ⟨base,room,top⟩ := (tr.opened.windows w member).address w (h.visit last active)
  obtain ⟨lo,hi⟩ := Renderer.Views.Ordinal.offset_bound eq base
  simp only [Lane.scale,Renderer.Views.Ordinal.plus,Renderer.Views.Ordinal.constant,Int.zero_add] at lo hi
  obtain ⟨v,val,same⟩ := computed typed cur (known h.describes) index term
  have nonneg := Int.nonneg_of_mul_nonneg_right lo (show (0:Int) < k.toNat by omega)
  have smaller := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ k.toNat by omega) nonneg
  have exact_ := same.exact_ nonneg (by omega)
  have value_ : Renderer.Views.Ordinal.number lane entry i = (v.toNat:Int) := by omega
  rw [value_,←Int.natCast_mul] at hi
  exact ⟨v,val,pos,by rw [Nat.mul_comm]; omega⟩

include typed cur in
theorem alias {b a : Block} (rule : Alias f pc loc b a) : b.eval f.worker.vars cs heap = a.eval f.worker.vars cs heap := by
  cases rule with
  | direct => rfl
  | @memo pos expr site read =>
    have same := reload typed cur read
    cases site <;> simp only [ViewC.Iteration.Site.bind,Block.eval,C.Views.packed,C.Views.access,same] <;> rfl
  | @high e k _ _ fits =>
    obtain ⟨v,val,_,small⟩ := scaled typed cur fits
    have zero : IR.Bin.mulHi.eval v k = 0 := by simp [IR.Bin.eval,Nat.div_eq_of_lt small]
    have result : WordVal (C.Views.lookup f.worker.vars cs)
        (C.Scalar.WordExpressions.wordBinary .mulHi e (.literal .u64 k.toNat)) 0 := by
      rw [←zero]
      exact Product.high (Product.full val (eval_literal (word_range k)))
    simp only [Block.eval,integer result]
    rfl
  | @bound e k _ _ n fits ok =>
    obtain ⟨v,val,pos,small⟩ := scaled typed cur fits
    have le := Nat.le_trans ((Nat.le_div_iff_mul_le pos).mpr (Nat.le_pred_of_lt small)) ok
    have test_ := condition ((asWord val).le (asWord (eval_literal (word_range n))))
    simp [Block.eval,test_,UInt64.le_iff_toNat_le,le]

end ViveProofs.Renderer.Views.Iteration
