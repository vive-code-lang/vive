-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Preheader
import ViveProofs.Renderer.Views.Group.Occupancy
import ViveProofs.Renderer.Words.Division

/-! Evaluate available source operands and the newly initialized
    private count using the typed C scalar interpreter. -/
namespace ViveProofs.Renderer.Views.Preheader
open Vive Vive.C.Views Vive.C.Views.Preheader

open Vive.Core Reference Native ViewC.Group Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open ViewC.Group.Preheader (Term relation)
open Workers (WordVal)
open C.Scalar (Lookup)
variable {get : Lookup} {counts : Option UInt64}

abbrev context (f : Member p texts) (cs : C.Views.Slots) (k : Option UInt64) := local_ (C.Views.lookup f.worker.vars cs) k

theorem retained (v : WordVal get (.load (.outer key)) x) (distinct : key ≠ .name "laps") :
    WordVal (local_ get k) (.load (.outer key)) x := by
  simpa [WordVal,Eval,C.Scalar.Expr.eval,local_,distinct] using v

theorem viewPos (key : C.Views.view? vars p_ = some i) (held : C.Views.readView slots i = some v) :
    C.Views.getView vars slots p_ = some v := by simp [C.Views.getView,key,held]

include typed cur in
theorem valueOf (h : Term f pc counts.isSome e) : ∃ x, WordVal (context f cs counts) e x := by
  induction h with
  | literal x => exact ⟨x,eval_literal (word_range x)⟩
  | laps hit =>
    cases counts
    · contradiction
    · rename_i k
      exact ⟨k,rfl⟩
  | slot pos ne read =>
    obtain ⟨x,val⟩ := presentWord typed cur read pos
    exact ⟨x,retained (cell pos val) ne⟩
  | extent pos read =>
    obtain ⟨d,_,val,_⟩ := presentView typed cur read
    have ptr := viewPos pos val
    exact ⟨d.len,retained (sizeField ptr) (by simp)⟩
  | shift _ k ih =>
    obtain ⟨x,a⟩ := ih
    have e : WordVal (context f cs counts) (.literal .u64 k.toNat) k := eval_literal (word_range k)
    exact ⟨_,(eval_binary .shl a (Words.eval_masked e)).trans (Words.shl x k)⟩
  | div _ k nz ih =>
    obtain ⟨x,a⟩ := ih
    have e : WordVal (context f cs counts) (.literal .u64 k.toNat) k := eval_literal (word_range k)
    exact ⟨_,(eval_binary .div a e).trans (Words.Division.quotient nz)⟩
  | add _ _ a b =>
    obtain ⟨x,l⟩ := a
    obtain ⟨y,r⟩ := b
    exact ⟨x+y,(eval_binary .add l r).trans (Words.add x y)⟩
  | sub _ _ a b =>
    obtain ⟨x,l⟩ := a
    obtain ⟨y,r⟩ := b
    exact ⟨x-y,(eval_binary .sub l r).trans (Words.sub x y)⟩
  | mul _ _ a b =>
    obtain ⟨x,l⟩ := a
    obtain ⟨y,r⟩ := b
    exact ⟨x*y,(eval_binary .mul l r).trans (Words.mul x y)⟩

private theorem compare (cmp : relation op) (a : WordVal get l x) (b : WordVal get r y) :
    ∃ t, Renderer.Test get (.binary op l r) t := by
  unfold Renderer.Test
  rw [eval_binary op a b]
  cases op <;> first | contradiction | exact ⟨_,rfl⟩

include typed cur in
theorem pred (h : ViewC.Group.Preheader.Test f pc counts.isSome e) : ∃ v, Renderer.Test (context f cs counts) e v := by
  induction h with
  | compare rel a b =>
    obtain ⟨_,l⟩ := valueOf typed cur a
    obtain ⟨_,r⟩ := valueOf typed cur b
    exact compare rel l r
  | both _ _ a b =>
    obtain ⟨_,l⟩ := a
    obtain ⟨_,r⟩ := b
    exact ⟨_,eval_and l r⟩

end ViveProofs.Renderer.Views.Preheader
