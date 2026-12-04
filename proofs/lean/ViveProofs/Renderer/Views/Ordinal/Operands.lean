-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Trips
import Vive.Core.Native.ViewC.Ordinal.Entry
import ViveProofs.Renderer.Views.Preheader.Terms
import Vive.Core.Optimize.ElisionProof

/-! The guard reads the current word or extent from the same
    physical home as its source observation. The local lap
    variable is separate from those homes. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive Core Reference Native ViewC.Group Native.ViewC.Ordinal Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open Vive.Core.Native.ViewC.Group.Preheader (Term)
open Vive.Core.Optimizer.Elision (values Form)
open Renderer.Views.Preheader (context retained viewPos)
open Workers (WordVal)
variable {counts : Option UInt64}

private theorem wordPlace {key : C.Scalar.Place} (slot : C.Views.word? vars key = some i) (other : key ≠ .name "laps") :
    place? vars key = some (.term (.word i)) := by
  unfold place?
  split
  · simp [C.Views.word?,C.Views.number?] at slot
  · simp [slot,other]

include typed cur in
theorem observe (term : Term f pc counts.isSome e) (shape : form? f.worker.vars e = some form) :
    ∃ x, WordVal (context f cs counts) e x ∧ form.eval (Optimizer.Elision.values s) = x.toNat := by
  cases term <;> try contradiction
  case literal x =>
    cases shape
    exact ⟨x,eval_literal (word_range x),by simp⟩
  case slot key i slot ne occ =>
    rw [form?,wordPlace slot ne] at shape
    cases shape
    obtain ⟨_,val,kind⟩ := fromMask typed cur occ
    cases kind with
    | @word x =>
      have input : readArg s (.reg i) = .ok x := by simp [readArg,liveAt,val,bind,Except.bind,pure,Except.pure]
      have copy_ : readArg (representedBy mode s) (.reg i) = .ok x := by
        simpa only [readArg,liveAt,visible slot] using input
      exact ⟨x,retained (cell slot (cur.storage.wideWord slot copy_)) ne,Optimizer.Elision.operand input⟩
  case extent key i slot occ =>
    simp only [form?,place?,slot,Option.map_some] at shape
    cases shape
    obtain ⟨d,v,read,source,enc,_⟩ := presentView typed cur occ
    have live : liveAt s i = .ok (.byteView v) := by rw [liveAt,←CallInventory.value_eq_join,source]
    refine ⟨d.len,retained (sizeField (viewPos slot read)) (by simp),?_⟩
    simp [Optimizer.Elision.values,(Optimizer.Elision.Storage.bytes live).extent,enc.length]

end ViveProofs.Renderer.Views.Ordinal
