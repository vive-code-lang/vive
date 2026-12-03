-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Possibilities

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Scheduling.Lexical (arguments)

private theorem fit_index {q : CheckedProc} {i : Nat} (h : Schedule.descriptor q i) : i < q.decl.args.length := by
  by_cases ok : i < q.decl.args.length
  · exact ok
  · have abs : q.decl.args[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt ok)
    simp [Schedule.descriptor,abs] at h

/-- A single editable input needs no address-separation premise
    when each other supplied formal is a value. -/
def isolated (q : CheckedProc) := decide (∀ i j : Fin q.decl.args.length, Hosted.Incompatible q i.val q j.val → i = j)

private theorem separated (ok : isolated q) : Hosted.ExclusiveArgs rs q slots := by
  intro i j ne inc _ _ _ _ _ _
  obtain ⟨pair_,r⟩ := Bool.and_eq_true_iff.mp inc
  obtain ⟨l,_⟩ := Bool.and_eq_true_iff.mp pair_
  have key := of_decide_eq_true ok ⟨i,fit_index l⟩ ⟨j,fit_index r⟩ inc
  exact ((ne.resolve_left Bool.false_ne_true) (congrArg Fin.val key)).elim

namespace Catalog
variable (c : Catalog src compiled root target)

def unrestricted := c.choices.attach.all fun id => (c.instances id.val id.property).unrestricted

theorem any_memory (free : c.unrestricted) : c.memory xs mem := by
  intro id hit
  apply Lexical.Certificate.any_memory
  exact List.all_eq_true.mp free ⟨id,hit⟩ (by simp)

theorem with_memory (apart : Hosted.ExclusiveArgs c.original.graph.records c.worker (arguments c.worker xs))
    (filled : Interference.Occupied mem) : c.memory xs mem := by
  intro id yes
  let cert := c.instances id yes
  change cert.memory xs mem
  apply Lexical.Certificate.separate cert _ filled
  rw [Instance.worker cert]
  simpa [arguments,Mask.graph,Hosted.ExclusiveArgs,Hosted.Divided,Hosted.Incompatible,Schedule.descriptor] using apart

theorem occupied (ok : isolated c.worker) (filled : Interference.Occupied mem) : c.memory xs mem :=
  c.with_memory (separated ok) filled

theorem fresh (ok : isolated c.worker) (init : mem.vacantRegions = {}) : c.memory xs mem :=
  c.occupied ok (.host init)

end Catalog

end ViveProofs.Scheduling.Admission
