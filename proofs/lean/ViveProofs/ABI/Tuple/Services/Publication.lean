-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Rendered.Services
import ViveProofs.ABI.Tuple.Services.Entry
import ViveProofs.ABI.Tuple.Profiles
import ViveProofs.Renderer.Hosted

/-! A worker result identifies the public packet by its initialized
    physical slots. Reuse the tuple's fields and ordered store
    proof with the stateful worker publication. -/
namespace ViveProofs.ABI.Tuple.Services
open Vive.C.Scalar
open Vive.Compiler.ValueABI (entryArgs Words)
open Vive.Compiler.ValueABI.Rendered.Services (Call)
variable {w : Words} (c : Call src tgt root n k style action)

abbrev worker := c.certified.chain.image.root.worker
abbrev adapter := c.public_.adapter
abbrev storage (w : Words) := (worker c).storage (args w n)

theorem found : Worker.resolve c.product.unit.definitions (adapter c).target = some (worker c) :=
  Renderer.Groups.root_resolved c.certified.chain.image

theorem inputs (w : Words) : Renderer.Optimization.Inputs c.certified.chain (entryArgs n (n+k) w) := word_inputs c.original w

theorem initial (w : Words) : Renderer.Hosted.Initial c.certified (storage c w) (entryArgs n (n+k) w) :=
  ⟨initialized c.body w,aligned_as c.public_.shape c.body c.certified.chain.image.root.entry.2.1 w⟩

theorem allowed (ranges : DestinationsOK (adapter c) dst) : Entered (adapter c) (args w n) dst := by
  refine ⟨?_,(range_decision _ c.public_.shape.ranges).mpr ranges⟩
  rw [adapter,c.public_.shape.checks]; rfl

theorem published (objects : Objects (adapter c) dst caller) (ranges : DestinationsOK (adapter c) dst)
    (pub_ : Renderer.Hosted.Represents c.certified obs ok dest) :
    Receipt style dst caller n k ((adapter c).finish dst caller (.returned ok dest)) obs := by
  obtain ⟨slots,rfl,stored,supplied⟩ := pub_
  rw [c.frame.1]
  cases ok
  · exact Shape.refused c.public_.shape
  obtain ⟨all,sent⟩ := publish_as c.public_ c.body objects ranges supplied stored (fun _ _ => rfl)
  exact ⟨_,represented all,sent⟩

end ViveProofs.ABI.Tuple.Services
