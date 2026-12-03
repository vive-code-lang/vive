-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Possibilities

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Scheduling.Lexical (arguments)

namespace Catalog
variable (c : Catalog src compiled root target)

def unrestricted := c.choices.attach.all fun id => (c.instances id.val id.property).unrestricted

theorem any_memory (free : c.unrestricted) : c.memory xs mem := by
  intro id hit
  apply Lexical.Certificate.any_memory
  exact List.all_eq_true.mp free ⟨id,hit⟩ (by simp)

theorem with_memory (apart : Hosted.ExclusiveArgs c.original.graph.records c.worker (arguments c.worker xs)) : c.memory xs mem := by
  intro id yes
  let cert := c.instances id yes
  change cert.memory xs mem
  apply Lexical.Certificate.separate cert
  rw [Instance.worker cert]
  simpa [arguments,Mask.graph,Hosted.ExclusiveArgs,Hosted.Divided,Hosted.Incompatible,Schedule.descriptor] using apart

end Catalog

end ViveProofs.Scheduling.Admission
