-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.Replay
import ViveProofs.Renderer.Views.Group.Lanes
import ViveProofs.Renderer.Views.Group.Relocate
import Vive.Core.Native.ViewC.SpanCopy.Inputs

/-! Source occupancy supplies both spans at the fast edge of
    a lane-count copy. Its prefix is implemented by the linked
    ordered helper and rejoins the physical scalar path. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (resolve ordinary openSpanCopy)
variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)

include typed cur in
private theorem region (ok : ViewC.SpanCopy.Ready f pc plan) (d : Bool) :
    ∃ span : C.Views.SpanCopy.Span, C.Views.readView cs (ok.shape.slots.toFields.side d) = some span.data ∧
      Lanes.limit f.worker.vars cs (plan.side d).base = some span.offset ∧
      (0 < span.data.len.toNat → ∃ base, Relocate.Covered span.data base m.regions) := by
  have sets : ViewC.SpanCopy.windows f pc ok.shape d := by
    cases d
    · exact ok.inputs.2.2.1
    · exact ok.inputs.2.2.2
  obtain ⟨data,v,get,_,enc,back⟩ := presentView typed cur sets.1
  obtain ⟨offset,valid⟩ := stopWord typed cur sets.2
  exact ⟨⟨data,offset⟩,get,valid,liveView enc back⟩

include typed cur in
theorem suppliedSpans (ok : ViewC.SpanCopy.Ready f pc plan) :
    ∃ j, SpanCopy.At ok.shape.slots cs j j.first ∧ (j.test plan → ∃ ptr, SpanCopy.Covers j ptr m.regions) := by
  obtain ⟨x,begin_⟩ := presentWord typed cur ok.inputs.1 ok.shape.slots.positions.1
  obtain ⟨n,limit⟩ := stopWord typed cur ok.inputs.2.1
  obtain ⟨r,view,left,src⟩ := region typed cur ok false
  obtain ⟨d,output,right,dst⟩ := region typed cur ok true
  let j := C.Views.SpanCopy.Job.mk x n r d
  have spec : SpanCopy.At ok.shape.slots cs j j.first := by
    refine ⟨cur.storage.physical,begin_,limit,?_,?_⟩
    · intro b; cases b <;> assumption
    · intro b; cases b <;> assumption
  refine ⟨j,spec,?_⟩
  intro taken
  have fits := (SpanCopy.fits taken).areas
  have count := SpanCopy.progress taken
  have pos (target) : 0 < (j.side target).data.len.toNat := by
    have len := fits target
    unfold SpanCopy.Space at len
    omega
  obtain ⟨s,safe⟩ := src (pos false)
  obtain ⟨t,safe'⟩ := dst (pos true)
  exact ⟨fun b => if b then t else s,by intro b; cases b <;> assumption⟩

include typed cur in
theorem spanCopyLinked (ok : ViewC.SpanCopy.Ready f pc plan) (code : C.Copying.Ordered.Checked clang header)
    (initial : Renderer.Copying.Allocations.Mirror addresses m.regions flat) :
    ∃ j, plan.capture f.worker.vars cs = some j ∧ (j.test plan → ∃ heap out, j.history m.regions j.skip = some heap ∧
      C.Copying.Ordered.invoke header clang helpers (SpanCopy.arguments j addresses j.skip) flat = some out ∧
      Renderer.Copying.Allocations.Mirror addresses heap out) := by
  obtain ⟨job,h,ok⟩ := suppliedSpans typed cur ok
  refine ⟨job,h.capture rfl,?_⟩
  intro yes
  obtain ⟨ptr,alive⟩ := ok yes
  exact SpanCopy.invoked code alive initial yes

include typed cur in
theorem spanCopy (ok : ViewC.SpanCopy.Ready f pc plan) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.fallback,cs,m.regions⟩ ls)
      (openSpanCopy (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  obtain ⟨job,h,live⟩ := suppliedSpans typed cur ok
  rw [openSpanCopy,h.capture rfl]
  by_cases yes : job.test plan
  · obtain ⟨ptr,alive⟩ := live yes
    obtain ⟨out,heap,run_,seq⟩ := SpanCopy.replay ok.shape ok.len h alive yes
    simp only [yes,↓reduceIte,run_,ok.len]
    have size := SpanCopy.progress yes
    let len := job.count.toNat*ok.shape.length
    have pos : 0<len := Nat.mul_pos (by omega) (SpanCopy.positive ok.shape)
    have done : SpanCopy.Tour f.worker plan cs m.regions (len-1+1) out heap :=
      (show len = len-1+1 by omega) ▸ seq
    have trail := (done.pass (find:=resolve unit.definitions) (ks:=ls)).rest
    rw [SpanCopy.head ok.shape] at trail
    exact .fused trail
  · simp only [yes,Bool.false_eq_true,↓reduceIte]
    exact .standard .same

end ViveProofs.Renderer.Views.Group
