-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Rendered.Compaction.Drain.Product
import Vive.C.Compaction.Rearrange.Rotate
import Vive.Core.Reference.Library.Rearrange.Budgets

/-! The allocation supplying the interpreted residents is the
allocation the C worker returns. The synthesis checks the type
of every fieldwise swap, in addition to its entire control flow. -/
namespace ViveProofs.Renderer.Compaction.Drain
open Vive
open Core.Reference (Value)
open Core.Reference.Library.Rearrange (Input Split reversed rotated reverseSteps rotateSteps)
open Compiler.Rendered.Compaction.Drain (Image)
open C.Compaction.Rearrange (Pair Triple Publishes Frame)
variable (im : Image g l name) {b : C.Compaction.Buffer Value}

theorem reverseWhen (im : Image g l name skipped) (kind : im.input.kind = .reverse) (x : Input) (model : b.Models x.cap x.xs.toArray)
    (args : Pair s b x.first.toNat x.stop.toNat) (known : skipped = true → x.first.toNat ≤ x.stop.toNat) :
    let call := Core.Reference.Library.Rearrange.reverse x
    let n := reverseSteps x
    call.runs g im.input.proc n ∧ ∃ out, Publishes im.worker im.lookup im.worker.entry s call.ok n out ∧
      Frame x.first.toNat x.stop.toNat b out ∧
      (if x.valid then out.Models x.cap (reversed x.xs x.first.toNat x.stop.toNat).toArray else out = b) := by
  have f := (im.implements kind).body.down
  have size : b.len = x.xs.length := by simpa using model.size
  have bound : b.len < UInt64.size := size ▸ x.fits
  dsimp only
  refine ⟨(im.body kind).down.runs x,?_⟩
  unfold Core.Reference.Library.Rearrange.reverse reverseSteps
  by_cases ok : x.valid
  · simp only [if_pos ok,decide_eq_true ok]
    obtain ⟨t,run_,actual,frame_⟩ := f.accepts (lookup := im.lookup) args model ok bound
    exact ⟨t,run_,frame_,actual⟩
  · simp only [if_neg ok,decide_eq_false ok]
    exact ⟨b,f.refusesWhen known args x.first.toNat_lt x.stop.toNat_lt bound (by rwa [size]),.refl _,rfl⟩

theorem reverse (kind : im.input.kind = .reverse) (x : Input) (model : b.Models x.cap x.xs.toArray)
    (args : Pair s b x.first.toNat x.stop.toNat) :
    let call := Core.Reference.Library.Rearrange.reverse x
    let n := reverseSteps x
    call.runs g im.input.proc n ∧ ∃ out, Publishes im.worker im.lookup im.worker.entry s call.ok n out ∧
      Frame x.first.toNat x.stop.toNat b out ∧
      (if x.valid then out.Models x.cap (reversed x.xs x.first.toNat x.stop.toNat).toArray else out = b) :=
  reverseWhen im kind x model args (by simp)

theorem rotate (kind : im.input.kind = .rotate) (x : Split) (model : b.Models x.cap x.xs.toArray)
    (args : Triple s b x.first.toNat x.middle.toNat x.stop.toNat) :
    let call := Core.Reference.Library.Rearrange.rotate x
    let n := rotateSteps x
    call.runs g im.input.proc n ∧ ∃ out, Publishes im.worker im.lookup im.worker.entry s call.ok n out ∧
      Frame x.first.toNat x.stop.toNat b out ∧
      (if x.region.ordered x.xs.length then out.Models x.cap (rotated x.xs x.first.toNat x.middle.toNat x.stop.toNat).toArray
        else out = b) := by
  have f := (im.implements kind).body
  have size : b.len = x.xs.length := by simpa using model.size
  have bound : b.len < UInt64.size := size ▸ x.fits
  dsimp only
  refine ⟨(im.body kind).runs x,?_⟩
  unfold Core.Reference.Library.Rearrange.rotate rotateSteps
  by_cases ok : x.region.ordered x.xs.length
  · simp only [if_pos ok,decide_eq_true ok]
    obtain ⟨t,run_,actual,frame_⟩ := f.accepts args model ok bound
    exact ⟨t,run_,frame_,actual⟩
  · simp only [if_neg ok,decide_eq_false ok]
    have fit : C.Compaction.Rearrange.Widths b.len x.first.toNat x.middle.toNat x.stop.toNat :=
      ⟨x.first.toNat_lt,x.middle.toNat_lt,x.stop.toNat_lt,bound⟩
    exact ⟨b,f.refuses args fit (by rwa [size]),.refl _,rfl⟩

end ViveProofs.Renderer.Compaction.Drain
