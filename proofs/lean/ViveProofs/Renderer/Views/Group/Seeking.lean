-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.Rows
import ViveProofs.Renderer.Views.Seeking.Repeated
import ViveProofs.Renderer.Views.Seeking.Capture
import ViveProofs.Renderer.Views.Group.Lanes
import Vive.Core.Native.ViewC.Seeking.Inputs

/-! After one ordinary lap, the next physical invocation of
    the prelude skips exactly one fewer byte. Both invocations
    continue at the same test or search exit with the same slots. -/
namespace ViveProofs.Renderer.Views.Group
open Vive Vive.Core Reference Native ViewC.Group
open C.Views.Program (resolve ordinary advance openSeeking finishSeeking charge Passage)

/-- At the first rejected byte the rendered worker jumps past the
    scalar comparison. Check the full path to that physical exit. -/
private theorem stopped {get : C.Views.Program.Resolver} {bound : UInt64}
    {w : C.Views.Worker} {p : C.Views.Seeking.Plan} {k : C.Views.Seeking.Shape w p}
    (h : Seeking.At k cs a i bound key) (live : Lanes.Readable a heap)
    (done_ : p.query.scan key a heap i (C.Views.Seeking.space i bound a) = some 0) :
    Adjustment get arity (ordinary get w ⟨p.direct,cs,heap⟩ ls)
      (finishSeeking get w ⟨p.direct,cs,heap⟩ ls C.Views.Packed.portable p) := by
  cases edge : p.exit? with
  | none => simp only [finishSeeking,edge]; exact .standard .same
  | some l =>
    simp only [finishSeeking,edge,h.toAt.descriptor,integer h.toAt.index,integer h.toAt.stopAt]
    by_cases room : i < bound ∧ i < a.len
    · obtain ⟨x,read⟩ := Option.isSome_iff_exists.mp (live i room.2)
      have stop := Seeking.rejected room done_ read
      have walk := k.miss l edge
      let first := C.Views.Frame.mk p.direct cs heap
      let last := C.Views.Frame.mk l (Seeking.temp k cs x) heap
      have trail : Passage get C.Views.Packed.portable (C.Views.Seeking.finalCost w p l)
          (.go w first ls) (.go w last ls) :=
        Lanes.path h.toAt room.1 room.2 read (Seeking.missed h stop) walk
      simp only [if_pos room,read,Option.bind,Paint.storeSlot k.valid.2.1 h.toAt.ix]
      cases count : C.Views.Seeking.finalCost w p l with
      | zero => rw [count] at walk; cases walk
      | succ n =>
        rw [count] at trail
        rw [←Lanes.opens k.steps]
        exact Adjustment.fused trail.rest
    · rw [if_neg room]
      exact .standard .same

variable {p : Checked} {unit : C.TranslationUnit} {extraRule : ExternalRule p unit.definitions} {cfg : Fields p root}
    {im : Image p root sym unit cfg extraRule} {f : Member p unit.definitions} {mode : Option (ViewC.Projection.Body cfg f)}
variable (typed : Core.Typing.WellTyped p root notes) (cur : Current im notes policy scope m f start pc s cs loc mode)

include typed cur in
theorem seeking (ok : ViewC.Seeking.Ready f pc plan) :
    Adjustment (resolve unit.definitions) im.definition.worker.params.length
      (ordinary (resolve unit.definitions) f.worker ⟨plan.direct,cs,m.regions⟩ ls)
      (openSeeking (resolve unit.definitions) f.worker ⟨loc,cs,m.regions⟩ ls C.Views.Packed.portable plan) := by
  let get := resolve unit.definitions
  let w := f.worker
  let host := C.Views.Packed.portable
  let cost := C.Views.Seeking.cost w plan
  obtain ⟨a,view,ready⟩ := readableView typed cur ok.inputs.1
  obtain ⟨i,got⟩ := presentWord typed cur ok.inputs.2.1 ok.shape.valid.1
  obtain ⟨limit,hi⟩ := stopWord typed cur ok.inputs.2.2.1
  obtain ⟨key,needle⟩ := stopWord typed cur ok.inputs.2.2.2
  have h : Seeking.At ok.shape cs a i limit key := ⟨⟨cur.storage.physical,got,hi,view,by simp⟩,needle⟩
  rcases Seeking.captured h ready with ⟨zero,no⟩ | ⟨n,out,x,bound,fit,load,accepted,first,next⟩
  · rw [openSeeking,zero]; exact stopped h ready no
  let final := C.Views.Frame.mk plan.direct out m.regions
  let resume := charge final (finishSeeking get w final ls host plan) cost n
  let initial := C.Views.Frame.mk plan.direct cs m.regions
  let mid := C.Views.Frame.mk plan.head (Seeking.written ok.shape cs x (i+1)) m.regions
  have once : Passage get host cost (.go w initial ls) (.go w mid ls) :=
    Lanes.path h.toAt bound fit load (Seeking.chosen h accepted) ok.shape.steps
  have invoked : advance get w mid ls = resume := by
    unfold w mid
    simp only [C.Views.Program.advance,ok.head,openSeeking,next]
    rfl
  have last : Passage get host 1 (.go w mid ls) resume := by
    refine .step ?_ ?_
    · intro site eq
      change f.worker.fetch plan.head = _ at eq
      rw [ok.head] at eq
      cases eq
    · change Passage _ _ _ (advance get w mid ls) _
      rw [invoked]; exact .done
  have whole : Passage get host (cost+1) (.go w initial ls) resume := by
    rw [Nat.add_comm]
    exact once.then_ last
  have trace : Passage get host cost (ordinary get w initial ls) resume := by
    rw [←Lanes.opens ok.shape.steps]
    exact whole.rest
  rw [openSeeking,first]
  exact .deliver trace .same

end ViveProofs.Renderer.Views.Group
