-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Possibilities

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

variable {α : Type} [Origin α] {src : Result α}

open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Scheduling.Lexical (arguments)

namespace Catalog
variable (c : Catalog src compiled root target nominal)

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

/-- Each gate variant was checked against the same lexical
    declaration. Caller input domains are independent of which
    grant the host denies. -/
theorem assumptions_iff : c.assumptions xs mem ↔
    Lexical.Domains nominal c.original.lexical.entry.defn.decl xs ∧ c.memory xs mem := by
  have same i h : (c.instances i h).lexical.entry.defn = c.original.lexical.entry.defn :=
    Option.some.inj ((c.instances i h).lexical.entry.body.symm.trans c.original.lexical.entry.body)
  constructor
  · intro ok
    have d := (Lexical.requirements.mp (ok none List.mem_cons_self)).1
    rw [same] at d
    exact ⟨d,fun i h => (Lexical.requirements.mp (ok i h)).2⟩
  · rintro ⟨d,m⟩ i h
    apply Lexical.requirements.mpr
    rw [same]
    exact ⟨d,m i h⟩

theorem typed {c : Catalog src compiled root target true} (inputs : c.original.lexical.entry.defn.decl.accepts xs)
    (free : c.unrestricted) : c.assumptions xs mem :=
  c.assumptions_iff.mpr ⟨fun _ => inputs,c.any_memory free⟩

end Catalog

end ViveProofs.Scheduling.Admission
