-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Preheader.Terms
import ViveProofs.Renderer.Views.Group.Order

/-! Once the preceding guards succeed, a count either rejects or
    provides a defined unsigned word. Every accepted runtime arm
    initializes its destination, including a zero-length trip. -/
namespace ViveProofs.Renderer.Views.Preheader
open Vive Vive.C.Views Vive.C.Views.Preheader

open Vive.Core Reference Native ViewC.Group Renderer.Views.Group
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)
open C.Scalar.Ordered (CountParams)
open ViewC.Group.Preheader (valid)
open C.Scalar.Ordered.Trips

private def emits (out : C.Scalar.Ordered.Runtime.Outcome) := out.admitted = false ∨ ∃ k, out.value = some k

private theorem published_ (s x : UInt64) (p : CountParams) (k : UInt64) : emits (C.Scalar.Ordered.Trips.finish s x p k) := by
  unfold C.Scalar.Ordered.Trips.finish C.Scalar.Ordered.Trips.published
  split
  · exact .inl rfl
  · exact .inr ⟨_,rfl⟩

private theorem ready_ (s e : UInt64) (p : CountParams) : emits (C.Scalar.Ordered.Trips.result s e p) := by
  unfold C.Scalar.Ordered.Trips.result
  split
  · exact .inl rfl
  · rename_i _ x _
    unfold complete
    cases candidate x e p
    · exact .inl rfl
    · exact published_ ..

include typed cur in
theorem measured (ok : valid f pc n) : ∃ k, C.Views.Preheader.count standard (context f cs none) n = some k := by
  cases n with
  | inline x y =>
    obtain ⟨a,left⟩ := valueOf (counts:=none) typed cur ok.1
    obtain ⟨b,right⟩ := valueOf (counts:=none) typed cur ok.2
    have v := integer (estimate_value left right)
    change C.Views.value _ (C.Scalar.Ordered.distance x y) = _ at v
    rw [C.Views.Preheader.count,v]
    exact ⟨_,rfl⟩
  | runtime x y config =>
    obtain ⟨a,left⟩ := valueOf (counts:=none) typed cur ok.1
    obtain ⟨b,right⟩ := valueOf (counts:=none) typed cur ok.2.1
    let out := C.Scalar.Ordered.Trips.result a b config
    have ready : emits out := ready_ ..
    simp only [C.Views.Preheader.count,integer left,integer right,standard,bind,Option.bind]
    change ∃ k, (if out.admitted then out.value.bind fun v => some (some v) else some none) = some k
    by_cases active : out.admitted
    · obtain ⟨v,val⟩ := ready.resolve_left (by simp [active])
      exact ⟨some v,by simp [active,val]⟩
    · exact ⟨none,by rw [if_neg active]⟩

include typed cur in
/-- The C branch tests only the emitted conditions. Reading the
    distance from its successor cannot affect either edge. -/
theorem direct_choose (ready : valid f pc (.inline hi lo)) :
    (Dispatch.direct terms hi lo dst).choose (C.Views.lookup f.worker.vars cs) =
      (every (test (context f cs none)) terms).map (fun b => if b then dst.yes else dst.no) := by
  obtain ⟨k,defined⟩ := measured typed cur ready
  obtain ⟨w,distance,_⟩ := Option.map_eq_some.mp defined
  unfold Dispatch.choose Guard.eval Dispatch.direct
  dsimp only [context] at *
  cases e : every (test (local_ (C.Views.lookup f.worker.vars cs) none)) terms with
  | none => simp [e]
  | some b => cases b <;> simp [e,C.Views.Preheader.count,distance,every]

end ViveProofs.Renderer.Views.Preheader
