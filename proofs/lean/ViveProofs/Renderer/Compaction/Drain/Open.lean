-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Product
import Vive.C.Compaction.Drain.Open

/-! The selected Core constructor rotates the residents and creates a
cursor. The complete C call chain produces that same logical cursor
with both positions initially at the end of the surviving residents. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive
open Core.Reference (Value)
open Core.Reference.Library.Rearrange (Input)
open Core.Reference.Library.VectorDrain (cursor outside selected beginSteps)
open C.Compaction.Rearrange (Pair Frame)
open Compiler.Rendered.Compaction.Drain (Image)
open C.Compaction.Drain (output)
variable (im : Image g l name) {b : C.Compaction.Buffer Value}

structure Initial (b : C.Compaction.Buffer Value) (x : Input) (c : C.Compaction.Cursor Value) : Prop where
  model : c.Models x.cap (cursor x)
  frame : Frame x.first.toNat x.xs.length b c.storage
  position : c.kept = (outside x).length ∧ c.read = (outside x).length

private theorem opened (x : Input) (valid : x.valid)
    (model : t.Models x.cap (outside x ++ selected x).toArray)
    (frame_ : Frame x.first.toNat x.xs.length b t) :
    Initial b x (t.openAt (x.xs.length-(x.stop.toNat-x.first.toNat))) := by
  have sum := Core.Reference.Library.VectorDrain.lengths x valid
  have count_ : (selected x).length = x.stop.toNat-x.first.toNat := Core.Reference.Library.Rearrange.width x.xs valid.2
  have pos : x.xs.length-(x.stop.toNat-x.first.toNat) = (outside x).length := by omega
  rw [pos]
  have hi : (outside x).length ≤ t.len := by rw [model.size]; simp
  have retained := model.openAt hi
  refine ⟨?_,frame_,rfl,rfl⟩
  simpa [Core.Compaction.startAt,cursor] using retained

theorem begin_ (kind : im.input.kind = .begin_) (x : Input) (model : b.Models x.cap x.xs.toArray)
    (args : Pair s b x.first.toNat x.stop.toNat) :
    let call := Core.Reference.Library.VectorDrain.begin_ x
    call.runs g im.input.proc (beginSteps x) ∧
      ∃ post, im.worker.Completes im.lookup im.worker.entry s ⟨call.ok,post,beginSteps x,[]⟩ ∧
        if x.valid then ∃ c, post output = some (.cursor c) ∧ Initial b x c
        else post C.Compaction.Rearrange.a0 = some (.buffer b) ∧ post output = s output := by
  dsimp only
  refine ⟨(im.body kind).counted x,?_⟩
  have target := (im.implements kind).body
  have len : b.len = x.xs.length := by simpa using model.size
  have bound : b.len < UInt64.size := by rw [len]; exact x.fits
  by_cases valid : x.valid
  · obtain ⟨post,t,run_,out,layout,frame_⟩ := target.accepts args model (by rwa [len]) bound
    rw [len] at run_ out layout frame_
    rw [Core.Reference.Library.VectorDrain.rearranged] at layout
    simp only [beginSteps,Core.Reference.Library.VectorDrain.begin_,if_pos valid,decide_eq_true valid]
    exact ⟨post,run_,_,out,opened x valid layout frame_⟩
  · obtain ⟨post,run_,out⟩ := target.refuses args ⟨x.first.toNat_lt,x.stop.toNat_lt,bound,bound⟩ (by rwa [len])
    rw [len] at run_
    simp only [beginSteps,Core.Reference.Library.VectorDrain.begin_,if_neg valid,decide_eq_false valid]
    exact ⟨post,run_,out⟩

end ViveProofs.Renderer.Compaction.Drain
