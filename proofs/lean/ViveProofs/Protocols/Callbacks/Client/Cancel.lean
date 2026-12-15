-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Callbacks.Client.Public

/-! The empty input produces a successful zero on both sides. Every nonempty input triggers the selected source fault on its first line. The C provider, trampoline and workers propagate it through the negative status channel, and the public result object retains all its previous bytes. -/
namespace ViveProofs.Protocols.Callbacks.Client

open Vive Core Core.Reference
open Vive.Core.Reference.Library
open C.Views (Descriptor Admitted)
open C.Callback.Lines (Ready)
open Renderer.Views (Encodes Backed)
open Renderer.Views.ABI (Caller Objects)
namespace Cancel

variable (b : Image .cancel files req root hostText)
variable {m : Memory} {d : Descriptor} {v : ByteView} {h : Caller}

def result (v : ByteView) : Option UInt64 := if v.length = 0 then some 0 else none

def receipt (v : ByteView) (d : Descriptor) :=
  C.Callback.Lines.Cancel.answer b.certificate.channel.image.adapter.worker.name d
    (C.Callback.Lines.Cancel.status v) b.certificate.plan.fallback 0

variable (enc : Encodes d v) (live : Backed m v) (given : h.inputs = [.view d])
variable (fuel : Ready b.certificate.product.output.unit n)

include enc live given fuel in
theorem call :
    called b.certificate.wrapper.wrapper hostText b.certificate.product.output.unit h m.regions n = some (receipt b v d) := by
  have model : C.Callback.Lines.Cancel.Client b.certificate.channel.toPort b.certificate.wrapper.wrapper.target b.certificate.plan.fallback :=
    b.certificate.paths
  have ran := model.run (l := b.certificate.channel) fuel b.certificate.plan.trigger (reads enc live) {}
  have name_ := b.certificate.channel.image.aligned.outer.1
  rw [receipt,name_]
  simp only [called,C.Views.Public.Wrapper.modes,b.certificate.form.1,b.certificate.form.2.1,given]
  exact ran

theorem exposed :
    finish b.certificate.wrapper.wrapper (receipt b v d) h m.regions =
      delivered b.certificate.wrapper.wrapper h m.regions (result v) := by
  unfold receipt result
  rw [finish,b.certificate.form.2.2.2 rfl,b.certificate.form.1]
  by_cases empty : v.length = 0
  · rw [C.Callback.Lines.Cancel.status,if_pos empty,if_pos empty]; rfl
  rw [C.Callback.Lines.Cancel.status,if_neg empty,if_neg empty]
  change Renderer.Views.ABI.Result.returned (Renderer.Views.ABI.decline b.certificate.wrapper.wrapper) m.regions = _
  simp [Renderer.Views.ABI.decline,b.certificate.wrapper.result,delivered]

variable (rt : C.Views.Runtime.Checked clang header) (macros : C.Scalar.Helpers)
variable (allowed : Admitted h.addresses b.certificate.wrapper.wrapper.regions) (dst : Objects h 1 m.regions)
include enc live given fuel rt allowed dst

theorem published :
    Written h m.regions (invoke hostText b.certificate.product.output clang header macros h m.regions n) (result v) := by
  rw [entered rt macros b.certificate.wrapper b.certificate.form.2.2.1 allowed (call b enc live given fuel),exposed]
  exact written b.certificate.wrapper.result (by simp [b.certificate.form.2.1]) allowed dst _

theorem equivalent (policy : RunPolicy) (log : List VisitLines.Turn) :
    VisitLines.Cancel.ResultOf b.certificate.plan policy 2 v m log ∧
    Written h m.regions (invoke hostText b.certificate.product.output clang header macros h m.regions n) (result v) :=
  ⟨b.certificate.plan.replay (n := 0) v m log,published b enc live given fuel rt macros allowed dst⟩

end Cancel

end ViveProofs.Protocols.Callbacks.Client
