-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Callbacks.Client.Public

/-! The selected source client and its complete emitted C export compute the same weighted sum and row count on every backed byte range. This proof includes both C workers implementing the closure, the C provider loop, all adapter calls, address preflight and the final eight-byte write. -/
namespace ViveProofs.Protocols.Callbacks.Client

open Vive Core Core.Reference
open Vive.Core.Reference.Library
open C.Views (Descriptor Admitted)
open C.Callback.Lines (Ready)
open Renderer.Views (Encodes Backed)
open Renderer.Views.ABI (Caller Objects)
namespace Measure

variable (b : Image .score files req root hostText)
variable {m : Memory} {d : Descriptor} {v : ByteView} {h : Caller} {limit : UInt64}

def result (m : Memory) (v : ByteView) (lim : UInt64) : Option UInt64 :=
  VisitLines.Score.result b.certificate.plan.config lim (VisitLines.views m v)

def receipt (m : Memory) (v : ByteView) (d : Descriptor) (lim : UInt64) :=
  let c := b.certificate.plan.config
  let parts := VisitLines.views m v
  C.Callback.Lines.Score.answer c b.certificate.channel.image.adapter.worker.name d lim
    (C.Callback.Lines.Score.rows c lim parts) (C.Callback.Lines.Score.total c lim parts)

variable (enc : Encodes d v) (live : Backed m v) (given : h.inputs = [.view d,.word limit])
variable (fuel : Ready b.certificate.product.output.unit n)

include enc live given fuel in
theorem call :
    called b.certificate.wrapper.wrapper hostText b.certificate.product.output.unit h m.regions n = some (receipt b m v d limit) := by
  have model : C.Callback.Lines.Score.Client b.certificate.plan.config b.certificate.channel.toPort b.certificate.wrapper.wrapper.target :=
    b.certificate.paths
  have ran := model.run (l := b.certificate.channel) fuel b.certificate.plan.callback (limit := limit) (reads enc live) {}
  have name_ := b.certificate.channel.image.aligned.outer.1
  rw [receipt,name_]
  simp only [called,C.Views.Public.Wrapper.modes,b.certificate.form.1,b.certificate.form.2.1,given]
  exact ran

theorem exposed :
    finish b.certificate.wrapper.wrapper (receipt b m v d limit) h m.regions =
      delivered b.certificate.wrapper.wrapper h m.regions (result b m v limit) := by
  unfold receipt result
  rw [← C.Callback.Lines.Score.formula]
  simp only [finish,C.Callback.Lines.Score.answer,b.certificate.form.1]
  generalize C.Callback.Lines.Score.total _ _ _ = total
  cases total <;> cases status_ : b.certificate.wrapper.wrapper.status
  all_goals simp [C.Callback.Status.code,C.Callback.Status.ofBool,C.Scalar.StatusTest.accepts,delivered,Renderer.Views.ABI.decline,b.certificate.wrapper.result]
  all_goals rfl

variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable (allowed : Admitted h.addresses b.certificate.wrapper.wrapper.regions) (dst : Objects h 1 m.regions)
include enc live given fuel rt allowed dst

theorem published :
    Written h m.regions (invoke hostText b.certificate.product.output clang header macros h m.regions n) (result b m v limit) := by
  rw [entered rt macros b.certificate.wrapper b.certificate.form.2.2.1 allowed (call b enc live given fuel),exposed]
  exact written b.certificate.wrapper.result (by simp [b.certificate.form.2.1]) allowed dst _

/-- The source runner is instantiated with its own checked handler. The C
    side uses only the supplied C texts and compiled unit. The conclusion
    identifies the source return, memory, callback journal and native result. -/
theorem equivalent (policy : RunPolicy) (log : List VisitLines.Turn) :
    let s := b.certificate
    let expected := result b m v limit
    Transfer.Replays (s.plan.binding.driver policy s.plan.callback.bound) s.product.program policy s.root
      (VisitLines.Score.operands v limit) m log expected.isSome (VisitLines.Score.resultSlots v limit expected)
      (log ++ (VisitLines.Score.initial s.plan.config limit m v).turns) ∧
    Written h m.regions (invoke hostText s.product.output clang header macros h m.regions n) expected :=
  ⟨b.certificate.plan.replay (Nat.le_refl _), published b enc live given fuel rt macros allowed dst⟩

end Measure

end ViveProofs.Protocols.Callbacks.Client
